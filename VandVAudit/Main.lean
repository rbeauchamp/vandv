module

import Lean

open Lean

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def globallyForbiddenConstNames : List Name :=
  [ ``sorryAx,
    ``IO, ``BaseIO, ``EIO, ``EST, ``IO.RealWorld,
    ``dbgTrace, ``dbgTraceVal, ``dbgTraceIfShared,
    `Lean.ofReduceBool, `Lean.trustCompiler ]

def panicConstNames : List Name :=
  [ ``panic, ``panicCore, ``panicWithPosWithDecl, `panicWithPos,
    ``List.head!, ``Option.get!, ``List.getLast!, ``Array.back!,
    `getElem!, `GetElem!.getElem!, `List.get!, `Array.get! ]

def isPanicHelperName (name : Name) : Bool :=
  if panicConstNames.contains name then true
  else
    match name with
    | .str _ s => s.endsWith "!"
    | _ => false

def forbiddenConstNames : List Name :=
  globallyForbiddenConstNames ++ panicConstNames

def isStdlibModule (modName : Name) : Bool :=
  let root := modName.getRoot
  root == `Init || root == `Std

def isAllowedCoreModule (modName : Name) : Bool :=
  let root := modName.getRoot
  root == `VandVCore || root == `Init || root == `Std

def checkImportedModuleRoots (modNames : Array Name) : List String := Id.run do
  let mut errs : List String := []
  for modName in modNames do
    if !isAllowedCoreModule modName then
      errs := errs ++ [s!"forbidden imported module `{modName}` in core environment (allowed roots: VandVCore, Init, Std)"]
  errs

def isStdlibConst (env : Environment) (name : Name) : Bool :=
  match env.constants.map₁.findConstModIdxCached? name with
  | some idx =>
    match env.header.moduleNames[idx]? with
    | some modName => isStdlibModule modName
    | none => false
  | none => false

def isInductiveName (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.inductInfo _) => true
  | _ => false

def isCompilerCtorIdx (env : Environment) (name : Name) : Bool :=
  match name with
  | .str parent "ctorIdx" =>
    isInductiveName env parent &&
    Compiler.getImplementedBy? env name == some (.str name "_impl")
  | .str (.str parent "ctorIdx") "_impl" =>
    isInductiveName env parent
  | _ => false

def isCompilerSafeRecAux (env : Environment) (name : Name) : Bool :=
  match name with
  | .str parent "_unsafe_rec" =>
    match env.find? parent with
    | some (.defnInfo d) => d.safety == .safe
    | _ => false
  | _ => false

def checkConstInfo (name : Name) (cinfo : ConstantInfo)
    (hasImplementedBy : Bool) (hasExtern : Bool)
    (isCompilerCtorAux : Bool := false) (isCompilerRecAux : Bool := false) : List String := Id.run do
  let mut errs : List String := []
  match cinfo with
  | .axiomInfo _ =>
    errs := errs ++ [s!"forbidden custom axiom declared in core: {name}"]
  | .defnInfo d =>
    if d.safety != .safe && !isCompilerCtorAux && !isCompilerRecAux then
      errs := errs ++ [s!"forbidden non-safe ({reprStr d.safety}) definition in core: {name}"]
  | .opaqueInfo o =>
    if o.isUnsafe then
      errs := errs ++ [s!"forbidden unsafe opaque declaration in core: {name}"]
    else
      errs := errs ++ [s!"forbidden opaque/partial declaration in core: {name}"]
  | _ =>
    if cinfo.isUnsafe then
      errs := errs ++ [s!"forbidden unsafe declaration in core: {name}"]
  if hasImplementedBy && !isCompilerCtorAux then
    errs := errs ++ [s!"forbidden @[implemented_by] attribute in core: {name}"]
  if hasExtern then
    errs := errs ++ [s!"forbidden @[extern] attribute in core: {name}"]
  errs

def checkReferencedConst (owner : Name) (used : Name) (usedIsAxiom : Bool)
    (checkPanic : Bool := true) : Option String :=
  if globallyForbiddenConstNames.contains used then
    some s!"forbidden core reference `{used}` reachable from `{owner}`"
  else if checkPanic && isPanicHelperName used then
    some s!"forbidden panicking helper `{used}` reachable from `{owner}`"
  else if usedIsAxiom && !allowedAxioms.contains used then
    some s!"forbidden axiom `{used}` reachable from `{owner}`"
  else
    none

def pushUsedConstants
    (ci : ConstantInfo)
    (owner : Name)
    (callerIsNonStdlib : Bool)
    (visited : NameSet)
    (directChecked : NameSet)
    (stack : List (Name × Name × Bool)) : NameSet × NameSet × List (Name × Name × Bool) := Id.run do
  let mut vis := visited
  let mut dchk := directChecked
  let mut stk := stack
  let addName := fun (n : Name) (st : NameSet × NameSet × List (Name × Name × Bool)) =>
    let (v, d, s) := st
    if callerIsNonStdlib then
      if d.contains n then (v, d, s)
      else (v.insert n, d.insert n, (owner, n, true) :: s)
    else
      if v.contains n then (v, d, s)
      else (v.insert n, d, (owner, n, false) :: s)
  for c in ci.type.getUsedConstants do
    (vis, dchk, stk) := addName c (vis, dchk, stk)
  if let some v := ci.value? (allowOpaque := true) then
    for c in v.getUsedConstants do
      (vis, dchk, stk) := addName c (vis, dchk, stk)
  match ci with
  | .inductInfo ind =>
    for c in ind.ctors do
      (vis, dchk, stk) := addName c (vis, dchk, stk)
  | .recInfo rec =>
    for rule in rec.rules do
      for c in rule.rhs.getUsedConstants do
        (vis, dchk, stk) := addName c (vis, dchk, stk)
  | _ => pure ()
  (vis, dchk, stk)

def auditRootsCore
    (find? : Name → Option ConstantInfo)
    (hasImpl : Name → Bool)
    (hasExt : Name → Bool)
    (isCtorAux : Name → Bool)
    (isRecAux : Name → Bool)
    (isStdlib : Name → Bool)
    (roots : List Name)
    (maxFuel : Nat := 500000) : List String := Id.run do
  let mut errs : List String := []
  let mut visited : NameSet := {}
  let mut directChecked : NameSet := {}
  let mut expanded : NameSet := {}
  let mut stack : List (Name × Name × Bool) := []
  for rootName in roots do
    match find? rootName with
    | none =>
      errs := errs ++ [s!"missing constant in environment: {rootName}"]
    | some rootInfo =>
      if !isStdlib rootName then
        errs := errs ++ checkConstInfo rootName rootInfo
          (hasImpl rootName) (hasExt rootName) (isCtorAux rootName) (isRecAux rootName)
      else if isPanicHelperName rootName then
        errs := errs ++ [s!"forbidden panicking helper `{rootName}` audited as root"]
      if !expanded.contains rootName then
        visited := visited.insert rootName
        expanded := expanded.insert rootName
        (visited, directChecked, stack) :=
          pushUsedConstants rootInfo rootName true visited directChecked stack
  let mut fuel : Nat := maxFuel
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => pure ()
    | (owner, cur, fromNonStdlib) :: rest =>
      stack := rest
      match find? cur with
      | none =>
        if globallyForbiddenConstNames.contains cur || (fromNonStdlib && isPanicHelperName cur) then
          errs := errs ++ [s!"forbidden core reference `{cur}` reachable from `{owner}`"]
      | some ci =>
        let isAx := match ci with | .axiomInfo _ => true | _ => false
        if let some msg := checkReferencedConst owner cur isAx fromNonStdlib then
          errs := errs ++ [msg]
        let curIsNonStdlib := !isStdlib cur
        if !expanded.contains cur then
          expanded := expanded.insert cur
          if cur != owner && curIsNonStdlib then
            errs := errs ++ checkConstInfo cur ci
              (hasImpl cur) (hasExt cur) (isCtorAux cur) (isRecAux cur)
          (visited, directChecked, stack) :=
            pushUsedConstants ci owner curIsNonStdlib visited directChecked stack
  if !stack.isEmpty then
    errs := errs ++ [s!"audit traversal fuel exhausted ({stack.length} constants remaining)"]
  errs

def auditRootsInEnv (env : Environment) (roots : List Name) (maxFuel : Nat := 500000) : List String :=
  auditRootsCore
    (fun n => env.find? n)
    (fun n => (Compiler.getImplementedBy? env n).isSome)
    (fun n => isExtern env n)
    (fun n => isCompilerCtorIdx env n)
    (fun n => isCompilerSafeRecAux env n)
    (fun n => isStdlibConst env n)
    roots
    maxFuel

def auditConstantInEnv (env : Environment) (rootName : Name) (maxFuel : Nat := 500000) : List String :=
  auditRootsInEnv env [rootName] maxFuel

def runSelfTests (initEnv : Environment) : Except String Unit := do
  let dummyType := Expr.const `Unit []
  let dummyVal := Expr.const `Unit.unit []
  let mkDef (name : Name) (safety : DefinitionSafety) (val : Expr := dummyVal) : ConstantInfo :=
    .defnInfo
      { name := name
        levelParams := []
        type := dummyType
        value := val
        hints := .abbrev
        safety := safety }
  let axInfo (name : Name) : ConstantInfo :=
    .axiomInfo
      { name := name
        levelParams := []
        type := dummyType
        isUnsafe := false }
  if (checkConstInfo `VandVCore.BadAxiom (axInfo `VandVCore.BadAxiom) false false).isEmpty then
    throw "self-test failed: axiomInfo was not rejected"
  if (checkConstInfo `VandVCore.UnsafeDef (mkDef `VandVCore.UnsafeDef .unsafe) false false).isEmpty then
    throw "self-test failed: unsafe def was not rejected"
  if (checkConstInfo `VandVCore.PartialDef (mkDef `VandVCore.PartialDef .partial) false false).isEmpty then
    throw "self-test failed: partial def was not rejected"
  let partialOpaque : ConstantInfo :=
    .opaqueInfo
      { name := `VandVCore.PartialOpaque
        levelParams := []
        type := dummyType
        value := dummyVal
        isUnsafe := false
        all := [`VandVCore.PartialOpaque] }
  if (checkConstInfo `VandVCore.PartialOpaque partialOpaque false false).isEmpty then
    throw "self-test failed: opaque/partial declaration was not rejected"
  if (checkConstInfo `VandVCore.ImplDef (mkDef `VandVCore.ImplDef .safe) true false).isEmpty then
    throw "self-test failed: implemented_by was not rejected"
  if (checkConstInfo `VandVCore.ExternDef (mkDef `VandVCore.ExternDef .safe) false true).isEmpty then
    throw "self-test failed: extern was not rejected"
  if !(checkConstInfo `VandVCore.CleanDef (mkDef `VandVCore.CleanDef .safe) false false).isEmpty then
    throw "self-test failed: clean safe def was falsely rejected"
  for badName in forbiddenConstNames do
    let isAx := badName == ``sorryAx
    if (checkReferencedConst `VandVCore.Probe badName isAx).isNone then
      throw s!"self-test failed: forbidden ref `{badName}` was not rejected"
  if (checkReferencedConst `VandVCore.Probe `CustomEvilAxiom true).isNone then
    throw "self-test failed: custom axiom reference was not rejected"
  if (checkReferencedConst `VandVCore.Probe ``propext true).isSome then
    throw "self-test failed: standard propext axiom was falsely rejected"
  if (checkReferencedConst `VandVCore.Probe ``Classical.choice true).isSome then
    throw "self-test failed: standard Classical.choice axiom was falsely rejected"
  if (checkReferencedConst `VandVCore.Probe ``Quot.sound true).isSome then
    throw "self-test failed: standard Quot.sound axiom was falsely rejected"
  if (checkReferencedConst `VandVCore.Probe `Nat false).isSome then
    throw "self-test failed: standard Nat reference was falsely rejected"
  if !isStdlibModule `Init || !isStdlibModule `Init.Prelude || !isStdlibModule `Std || !isStdlibModule `Std.Data then
    throw "self-test failed: stdlib module classification rejected stdlib module"
  if isStdlibModule `Lean || isStdlibModule `Lean.Expr || isStdlibModule `Lake || isStdlibModule `Lake.DSL ||
     isStdlibModule `VandVCore || isStdlibModule `VandVCore.Version || isStdlibModule `VandVShell ||
     isStdlibModule `VandVCLI || isStdlibModule `Helper then
    throw "self-test failed: stdlib module classification accepted non-stdlib module"
  if !(checkImportedModuleRoots #[`Init, `Init.Prelude, `Std.Data, `VandVCore, `VandVCore.Version]).isEmpty then
    throw "self-test failed: allowed core module roots were falsely rejected"
  for badMods in
    [ #[`Init, `VandVCore, `Lean],
      #[`Init, `VandVCore, `Lean.Expr],
      #[`Init, `VandVCore, `Lake],
      #[`Init, `VandVCore, `Lake.DSL],
      #[`Init, `VandVCore, `VandVShell],
      #[`Init, `VandVCore, `VandVCLI],
      #[`Init, `VandVCore, `ExternalPkg.Foo] ] do
    if (checkImportedModuleRoots badMods).isEmpty then
      throw s!"self-test failed: forbidden module root in {reprStr badMods} was not rejected"
  let privPrefix : Name := Name.num (Name.mkStr3 "_private" "VandVCore" "Version") 0
  let privBadName : Name := Name.str (Name.str privPrefix "VandVCore") "privBad"
  let privPanicName : Name := Name.str (Name.str privPrefix "VandVCore") "privPanic"
  let privCleanName : Name := Name.str (Name.str privPrefix "VandVCore") "privClean"
  let lookupTable : List (Name × ConstantInfo) :=
    [ (`VandVCore.CallsHelper, mkDef `VandVCore.CallsHelper .safe (Expr.const `Helper.hide [])),
      (`Helper.hide, mkDef `Helper.hide .safe (Expr.const `Helper.evil [])),
      (`Helper.evil, axInfo `Helper.evil),
      (`VandVCore.CallsPriv, mkDef `VandVCore.CallsPriv .safe (Expr.const privBadName [])),
      (privBadName, mkDef privBadName .safe (Expr.const ``sorryAx [])),
      (`VandVCore.CallsPrivPanic, mkDef `VandVCore.CallsPrivPanic .safe (Expr.const privPanicName [])),
      (privPanicName, mkDef privPanicName .safe (Expr.const ``List.head! [])),
      (``List.head!, mkDef ``List.head! .safe (Expr.const ``panicWithPosWithDecl [])),
      (``panicWithPosWithDecl, mkDef ``panicWithPosWithDecl .safe dummyVal),
      (`VandVCore.CleanRoot, mkDef `VandVCore.CleanRoot .safe (Expr.const privCleanName [])),
      (privCleanName, mkDef privCleanName .safe (Expr.const ``propext [])),
      (``propext, axInfo ``propext),
      (``sorryAx, axInfo ``sorryAx),
      (`VandVCore.ChainA, mkDef `VandVCore.ChainA .safe (Expr.const `VandVCore.ChainB [])),
      (`VandVCore.ChainB, mkDef `VandVCore.ChainB .safe (Expr.const `VandVCore.ChainC [])),
      (`VandVCore.ChainC, mkDef `VandVCore.ChainC .safe dummyVal) ]
  let fakeFind (n : Name) : Option ConstantInfo :=
    (lookupTable.find? (fun p => p.1 == n)).map (·.2)
  let fakeIsStdlib (n : Name) : Bool :=
    n == ``propext || n == ``sorryAx || n == ``List.head! || n == ``panicWithPosWithDecl
  let runFake (root : Name) (fuel : Nat := 1000) : List String :=
    auditRootsCore fakeFind (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) fakeIsStdlib [root] fuel
  if (runFake `VandVCore.CallsHelper).isEmpty then
    throw "self-test failed: transitive non-VandVCore helper axiom was not rejected"
  if (runFake `VandVCore.CallsPriv).isEmpty then
    throw "self-test failed: transitive _private.* sorryAx reference was not rejected"
  if (runFake `VandVCore.CallsPrivPanic).isEmpty then
    throw "self-test failed: transitive _private.* -> List.head! panic helper was not rejected"
  let fuelErrs := runFake `VandVCore.ChainA 1
  if !fuelErrs.any (fun e => (e.splitOn "fuel exhausted").length > 1) then
    throw s!"self-test failed: fuel exhaustion did not fail closed (got {reprStr fuelErrs})"
  if !(runFake `VandVCore.CleanRoot).isEmpty then
    throw "self-test failed: clean transitive _private.* -> propext chain was falsely rejected"
  if !isStdlibConst initEnv ``List.head! then
    throw "self-test failed: isStdlibConst rejected real Init constant List.head!"
  if isStdlibConst initEnv `VandVCore.Probe._boxed then
    throw "self-test failed: isStdlibConst misclassified non-stdlib _boxed name as stdlib"
  let extraProbe : Name := `Nat.add._boxed
  let extraInGetModIdx : Bool :=
    match initEnv.getModuleIdxFor? extraProbe with
    | some idx =>
      match initEnv.header.moduleNames[idx]? with
      | some modName => isStdlibModule modName
      | none => false
    | none => false
  if !extraInGetModIdx then
    throw s!"self-test witness stale: expected `{extraProbe}` in Init importedExtraConsts via getModuleIdxFor?"
  if isStdlibConst initEnv extraProbe then
    throw s!"self-test failed: isStdlibConst classified codegen extra constant `{extraProbe}` as stdlib"
  if (auditConstantInEnv initEnv ``List.head!).isEmpty then
    throw "self-test failed: real stdlib List.head! was not rejected"
  if (auditConstantInEnv initEnv ``Option.get!).isEmpty then
    throw "self-test failed: real stdlib Option.get! was not rejected"
  if !isExtern initEnv ``Nat.add then
    throw "self-test failed: isExtern did not detect real Init @[extern] Nat.add"
  if !(Compiler.getImplementedBy? initEnv ``withPtrAddr).isSome then
    throw "self-test failed: getImplementedBy? did not detect real Init @[implemented_by] withPtrAddr"
  pure ()

def resolveExtraSearchPaths : IO SearchPath := do
  let mut paths : SearchPath := []
  let appDir ← IO.appDir
  let siblingLib := (appDir / ".." / "lib" / "lean").normalize
  if ← siblingLib.pathExists then
    paths := paths ++ [siblingLib]
  let cwd ← IO.currentDir
  let localLib := (cwd / ".lake" / "build" / "lib" / "lean").normalize
  if (← localLib.pathExists) && !paths.contains localLib then
    paths := paths ++ [localLib]
  return paths

def importCoreWithAllPrivate (rootMod : Name) : IO (Except String Environment) := do
  let mut requested : Array Name := #[rootMod]
  let mut fuel : Nat := 64
  while fuel > 0 do
    fuel := fuel - 1
    let imports := requested.map fun m => { module := m, importAll := true : Import }
    let env ← importModules imports {}
    let rootErrs := checkImportedModuleRoots env.header.moduleNames
    if !rootErrs.isEmpty then
      return .ok env
    let mut next : Array Name := requested
    for modName in env.header.moduleNames do
      if !isStdlibModule modName && !next.contains modName then
        next := next.push modName
    if next.size == requested.size then
      return .ok env
    requested := next
  return .error "module import closure fuel exhausted while loading VandVCore"

public def main (args : List String) : IO UInt32 := do
  if args == ["--self-test"] then
    initSearchPath (← findSysroot) (← resolveExtraSearchPaths)
    let initEnv ← importModules #[{ module := `Init }] {}
    match runSelfTests initEnv with
    | .ok () =>
      IO.println "vandv-audit --self-test: all environment guard, traversal, and fuel probes passed"
      return 0
    | .error msg =>
      IO.eprintln s!"vandv-audit --self-test FAILED: {msg}"
      return 1
  if !args.isEmpty then
    IO.eprintln "Usage: vandv-audit [--self-test]"
    return 2
  initSearchPath (← findSysroot) (← resolveExtraSearchPaths)
  let env ← match ← importCoreWithAllPrivate `VandVCore with
    | .ok e => pure e
    | .error msg =>
      IO.eprintln s!"vandv-audit FAILED: {msg}"
      return 1
  let mut checkedModules : Nat := 0
  let mut roots : Array Name := #[]
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  for h : idx in [:modNames.size] do
    let modName := modNames[idx]
    if !isStdlibModule modName then
      checkedModules := checkedModules + 1
      if h2 : idx < modData.size then
        for cname in modData[idx].constNames do
          roots := roots.push cname
  let checkedConsts := roots.size
  if checkedModules == 0 || checkedConsts == 0 then
    IO.eprintln "vandv-audit FAILED: zero non-stdlib modules/constants inspected"
    return 1
  let rootErrors := checkImportedModuleRoots modNames
  let errors := rootErrors ++ auditRootsInEnv env roots.toList
  if !errors.isEmpty then
    for err in errors do
      IO.eprintln s!"Error: {err}"
    return 1
  IO.println s!"vandv-audit: verified {checkedConsts} constants across {checkedModules} non-stdlib modules (zero sorry/axiom/unsafe/partial/IO/panic)"
  return 0
