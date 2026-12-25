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

def isAllowedProductionModule (modName : Name) : Bool :=
  let root := modName.getRoot
  root == `VandVCore || root == `VandVShell || root == `VandVCLI || root == `VandVFFI ||
    root == `Init || root == `Std

def checkImportedModuleRoots (modNames : Array Name) : List String := Id.run do
  let mut errs : List String := []
  for modName in modNames do
    if !isAllowedCoreModule modName then
      errs := errs ++ [s!"forbidden imported module `{modName}` in core environment (allowed roots: VandVCore, Init, Std)"]
  errs

def checkProductionImportedModuleRoots (modNames : Array Name) : List String := Id.run do
  let mut errs : List String := []
  for modName in modNames do
    if !isAllowedProductionModule modName then
      errs := errs ++ [s!"forbidden imported module `{modName}` in production environment (allowed roots: VandVCore, VandVShell, VandVCLI, VandVFFI, Init, Std)"]
  errs

def checkProductionCoreCoverage (coreModNames : Array Name) (prodModNames : Array Name) : List String := Id.run do
  let mut errs : List String := []
  for modName in prodModNames do
    if modName.getRoot == `VandVCore && !coreModNames.contains modName then
      errs := errs ++ [s!"unaudited core module `{modName}` reachable from production target"]
  errs

def stripLeanSuffix? (fileName : String) : Option String :=
  let chars := fileName.toList
  if fileName.endsWith ".lean" && chars.length > 5 then
    some (String.ofList (chars.take (chars.length - 5)))
  else
    none

def constModuleOf? (env : Environment) (name : Name) : Option Name :=
  match env.constants.map₁.findConstModIdxCached? name with
  | some idx => env.header.moduleNames[idx]?
  | none => none

def isStdlibConst (env : Environment) (name : Name) : Bool :=
  match constModuleOf? env name with
  | some modName => isStdlibModule modName
  | none => false

def isVerifiedUnsafeRecCore
    (find? : Name → Option ConstantInfo)
    (moduleOf? : Name → Option Name)
    (hasImpl : Name → Bool)
    (hasExt : Name → Bool)
    (hasInit : Name → Bool)
    (name : Name) : Bool :=
  match Lean.Compiler.isUnsafeRecName? name, find? name, moduleOf? name with
  | some base, some (.defnInfo d), some modName =>
    d.safety == .partial &&
      !hasImpl name && !hasExt name && !hasInit name &&
      match find? base, moduleOf? base with
      | some (.defnInfo b), some baseMod =>
        baseMod == modName && b.safety == .safe &&
          !hasImpl base && !hasExt base && !hasInit base
      | _, _ => false
  | _, _, _ => false

def stripForalls : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .forallE _ _ b _ => stripForalls k b
  | _ + 1, _ => none

def stripIndTypeGo (env : Environment) :
    Nat → LocalContext → Array Expr → Expr → Option (List Expr × Level)
  | 0, lctx, _, e =>
    match e with
    | .sort u => some ([], u)
    | _ =>
      match Lean.Kernel.whnf env lctx e with
      | .ok (.sort u) => some ([], u)
      | _ => none
  | k + 1, lctx, fvars, e =>
    match (match e with
      | .forallE _ _ _ _ => some e
      | _ =>
        match Lean.Kernel.whnf env lctx e with
        | .ok w => some w
        | .error _ => none) with
    | some (.forallE nm d b bi) =>
      let fid := FVarId.mk (.num .anonymous fvars.size)
      let lctx' := lctx.mkLocalDecl fid nm d bi
      let fvar : Expr := .fvar fid
      match stripIndTypeGo env k lctx' (fvars.push fvar) (b.instantiate1 fvar) with
      | some (ds, u) => some (d.headBeta.abstract fvars :: ds, u)
      | none => none
    | _ => none

def stripIndType (env : Environment) (n : Nat) (e : Expr) : Option (List Expr × Level) :=
  stripIndTypeGo env n {} #[] e

def stripForallsWithDomains : List Expr → Expr → Option Expr
  | [], e => some e
  | d :: ds, .forallE _ td b _ =>
    if td == d then stripForallsWithDomains ds b else none
  | _ :: _, _ => none

def stripLamsWithDomains : List Expr → Expr → Option Expr
  | [], e => some e
  | d :: ds, .lam _ vd b _ =>
    if vd == d then stripLamsWithDomains ds b else none
  | _ :: _, _ => none

def stripLamMatchingForall : Nat → Expr → Expr → Option (Expr × Expr)
  | 0, v, t => some (v, t)
  | k + 1, .lam _ vd vb _, .forallE _ td tb _ =>
    if vd == td.headBeta then stripLamMatchingForall k vb tb else none
  | _ + 1, _, _ => none

def bvarList : Nat → Nat → List Expr
  | 0, _ => []
  | n + 1, offset => .bvar (n + offset) :: bvarList n offset

def liftIdxDomains (shift : Nat) : Nat → List Expr → List Expr
  | _, [] => []
  | depth, d :: ds => d.liftLooseBVars depth shift :: liftIdxDomains shift (depth + 1) ds

def checkCasesOn (env : Environment) (ind : Name) (indInfo : InductiveVal) : Bool :=
  match env.find? (.str ind "casesOn"), Lean.mkCasesOnImp env.toKernelEnv ind with
  | some (.defnInfo cv), .ok (.defnDecl d) =>
    cv.safety == .safe && d.levelParams.length > indInfo.levelParams.length &&
      cv.levelParams == d.levelParams && cv.type == d.type && cv.value == d.value
  | _, _ => false

def checkCtorAlts (env : Environment) (ind : Name) (np ni : Nat) :
    List Name → List Expr → Bool
  | [], [] => true
  | c :: cs, alt :: alts =>
    match env.find? c with
    | some (.ctorInfo cInfo) =>
      cInfo.induct == ind &&
        match stripForalls np cInfo.type with
        | some cRest =>
          let cInst := cRest.instantiateRev (bvarList np (ni + 1)).toArray
          match stripLamMatchingForall cInfo.numFields alt cInst with
          | some (.lit (.natVal cidx), _) =>
            cidx == cInfo.cidx && checkCtorAlts env ind np ni cs alts
          | _ => false
        | none => false
    | _ => false
  | _, _ => false

def isCtorIdxDef (env : Environment) (ind : Name) (indInfo : InductiveVal) (d : DefinitionVal) :
    Bool :=
  let np := indInfo.numParams
  let ni := indInfo.numIndices
  let n := np + ni
  let us := indInfo.levelParams.map Level.param
  !indInfo.isUnsafe && indInfo.numCtors != 1 && !Lean.Compiler.LCNF.isRuntimeBuiltinType ind &&
    d.safety == .safe && d.levelParams == indInfo.levelParams &&
    checkCasesOn env ind indInfo &&
    match stripIndType env n indInfo.type with
    | some (doms, u) =>
      let discrTy := Lean.mkAppN (.const ind us) (bvarList n 0).toArray
      let expectedDoms := doms ++ [discrTy]
      let motiveDiscrTy :=
        Lean.mkAppN (.const ind us) ((bvarList np (ni + 1 + ni) ++ bvarList ni 0).toArray)
      let motiveDoms := liftIdxDomains (ni + 1) 0 (doms.drop np) ++ [motiveDiscrTy]
      u.normalize != .zero &&
        stripForallsWithDomains expectedDoms d.type == some (.const `Nat []) &&
        match stripLamsWithDomains expectedDoms d.value with
        | some body =>
          let args := body.getAppArgs.toList
          body.getAppFn == .const (Name.str ind "casesOn") (.succ .zero :: us) &&
            match args.drop np with
            | motive :: rest2 =>
              match rest2.drop ni with
              | discr :: alts =>
                args.take np == bvarList np (ni + 1) &&
                  stripLamsWithDomains motiveDoms motive == some (.const `Nat []) &&
                  rest2.take ni == bvarList ni 1 &&
                  discr == .bvar 0 &&
                  checkCtorAlts env ind np ni indInfo.ctors alts
              | [] => false
            | [] => false
        | none => false
    | none => false

def isCtorIdxImpl (env : Environment) (ind : Name) (indInfo : InductiveVal)
    (dDef d : DefinitionVal) : Bool :=
  let n := indInfo.numParams + indInfo.numIndices
  let us := indInfo.levelParams.map Level.param
  !indInfo.isUnsafe && indInfo.numCtors != 1 && !Lean.Compiler.LCNF.isRuntimeBuiltinType ind &&
    d.safety == .unsafe &&
    d.levelParams == indInfo.levelParams && d.levelParams == dDef.levelParams &&
    d.type == dDef.type &&
    match stripIndType env n indInfo.type with
    | some (doms, u) =>
      let discrTy := Lean.mkAppN (.const ind us) (bvarList n 0).toArray
      let expectedDoms := doms ++ [discrTy]
      let expectedValDoms := doms.map Expr.headBeta ++ [discrTy]
      u.normalize != .zero &&
        stripForallsWithDomains expectedDoms d.type == some (.const `Nat []) &&
        match stripLamsWithDomains expectedValDoms d.value with
        | some (.app (.app (.const `getObjTagNat [uTag]) tyArg) (.bvar 0)) =>
          uTag == u && tyArg == Lean.mkAppN (.const ind us) (bvarList n 1).toArray
        | _ => false
    | none => false

def isVerifiedCtorIdxPair (env : Environment) (ind : Name) : Bool :=
  let defName := Name.str ind "ctorIdx"
  let implName := Name.str defName "_impl"
  isStdlibConst env `getObjTagNat &&
    match constModuleOf? env ind, constModuleOf? env defName, constModuleOf? env implName,
      env.find? ind, env.find? defName, env.find? implName with
    | some indMod, some defMod, some implMod,
      some (.inductInfo indInfo), some (.defnInfo dDef), some (.defnInfo dImpl) =>
      defMod == indMod && implMod == indMod &&
        Compiler.getImplementedBy? env defName == some implName &&
        !isExtern env defName &&
        (Lean.getInitFnNameFor? env defName).isNone &&
        (Compiler.getImplementedBy? env implName).isNone &&
        !isExtern env implName &&
        (Lean.getInitFnNameFor? env implName).isNone &&
        isCtorIdxDef env ind indInfo dDef &&
        isCtorIdxImpl env ind indInfo dDef dImpl
    | _, _, _, _, _, _ => false

def isVerifiedCtorIdxDef (env : Environment) (name : Name) : Bool :=
  match name with
  | .str ind "ctorIdx" => isVerifiedCtorIdxPair env ind
  | _ => false

def isVerifiedCtorIdxImpl (env : Environment) (name : Name) : Bool :=
  match name with
  | .str (.str ind "ctorIdx") "_impl" => isVerifiedCtorIdxPair env ind
  | _ => false

def isVerifiedUnsafeRec (env : Environment) (name : Name) : Bool :=
  isVerifiedUnsafeRecCore
    (fun n => env.find? n)
    (fun n => constModuleOf? env n)
    (fun n => (Compiler.getImplementedBy? env n).isSome)
    (fun n => isExtern env n)
    (fun n => (Lean.getInitFnNameFor? env n).isSome)
    name

def checkConstInfo (name : Name) (cinfo : ConstantInfo)
    (hasImplementedBy : Bool) (hasExtern : Bool) (hasInit : Bool := false)
    (allowPartialUnsafeRec : Bool := false)
    (allowImplementedByCtorIdx : Bool := false)
    (allowUnsafeCtorIdxImpl : Bool := false) : List String := Id.run do
  let mut errs : List String := []
  match cinfo with
  | .axiomInfo _ =>
    errs := errs ++ [s!"forbidden custom axiom declared in core: {name}"]
  | .defnInfo d =>
    if d.safety != .safe then
      let allowedPartial := d.safety == .partial && allowPartialUnsafeRec
      let allowedUnsafe := d.safety == .unsafe && allowUnsafeCtorIdxImpl
      if !allowedPartial && !allowedUnsafe then
        errs := errs ++ [s!"forbidden non-safe ({reprStr d.safety}) definition in core: {name}"]
  | .opaqueInfo o =>
    if o.isUnsafe then
      errs := errs ++ [s!"forbidden unsafe opaque declaration in core: {name}"]
    else
      errs := errs ++ [s!"forbidden opaque/partial declaration in core: {name}"]
  | _ =>
    if cinfo.isUnsafe then
      errs := errs ++ [s!"forbidden unsafe declaration in core: {name}"]
  if (Lean.Compiler.isUnsafeRecName? name).isSome && !allowPartialUnsafeRec then
    errs := errs ++ [s!"forbidden forged _unsafe_rec declaration in core: {name}"]
  if hasImplementedBy && !allowImplementedByCtorIdx then
    errs := errs ++ [s!"forbidden @[implemented_by] attribute in core: {name}"]
  if hasExtern then
    errs := errs ++ [s!"forbidden @[extern] attribute in core: {name}"]
  if hasInit then
    errs := errs ++ [s!"forbidden @[init]/@[builtin_init] attribute in core: {name}"]
  errs

def checkReferencedConst (owner : Name) (used : Name) (usedIsAxiom : Bool)
    (usedIsUnsafe : Bool := false) (checkPanic : Bool := true) : Option String :=
  if globallyForbiddenConstNames.contains used then
    some s!"forbidden core reference `{used}` reachable from `{owner}`"
  else if usedIsUnsafe then
    some s!"forbidden unsafe reference `{used}` reachable from `{owner}`"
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
    (stack : List (Name × Name × Bool × Bool))
    (directFromVerifiedCtorImpl : Bool := false) :
    NameSet × NameSet × List (Name × Name × Bool × Bool) := Id.run do
  let mut vis := visited
  let mut dchk := directChecked
  let mut stk := stack
  let addName := fun (n : Name) (st : NameSet × NameSet × List (Name × Name × Bool × Bool)) =>
    let (v, d, s) := st
    if callerIsNonStdlib then
      if directFromVerifiedCtorImpl && n == `getObjTagNat then
        (v, d, (owner, n, true, true) :: s)
      else if d.contains n then (v, d, s)
      else (v.insert n, d.insert n, (owner, n, true, false) :: s)
    else
      if v.contains n then (v, d, s)
      else (v.insert n, d, (owner, n, false, false) :: s)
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
    (isStdlib : Name → Bool)
    (roots : List Name)
    (maxFuel : Nat := 500000)
    (hasInit : Name → Bool := fun _ => false)
    (isVerifiedRec : Name → Bool := fun _ => false)
    (isVerifiedCtorDef : Name → Bool := fun _ => false)
    (isVerifiedCtorImpl : Name → Bool := fun _ => false) : List String := Id.run do
  let mut errs : List String := []
  let mut visited : NameSet := {}
  let mut directChecked : NameSet := {}
  let mut expanded : NameSet := {}
  let mut stack : List (Name × Name × Bool × Bool) := []
  for rootName in roots do
    match find? rootName with
    | none =>
      errs := errs ++ [s!"missing constant in environment: {rootName}"]
    | some rootInfo =>
      if !expanded.contains rootName then
        if !isStdlib rootName then
          errs := errs ++ checkConstInfo rootName rootInfo (hasImpl rootName) (hasExt rootName)
            (hasInit rootName) (isVerifiedRec rootName) (isVerifiedCtorDef rootName)
            (isVerifiedCtorImpl rootName)
        else
          let rootIsAx := match rootInfo with | .axiomInfo _ => true | _ => false
          if let some msg := checkReferencedConst rootName rootName rootIsAx rootInfo.isUnsafe true then
            errs := errs ++ [msg]
        visited := visited.insert rootName
        expanded := expanded.insert rootName
        (visited, directChecked, stack) :=
          pushUsedConstants rootInfo rootName true visited directChecked stack
            (!isStdlib rootName && isVerifiedCtorImpl rootName)
  let mut fuel : Nat := maxFuel
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => pure ()
    | (owner, cur, fromNonStdlib, directFromVerifiedCtorImpl) :: rest =>
      stack := rest
      let exemptTag := fromNonStdlib && directFromVerifiedCtorImpl && cur == `getObjTagNat && isStdlib cur
      match find? cur with
      | none =>
        if globallyForbiddenConstNames.contains cur || (fromNonStdlib && isPanicHelperName cur) then
          errs := errs ++ [s!"forbidden core reference `{cur}` reachable from `{owner}`"]
        else if fromNonStdlib then
          errs := errs ++ [s!"missing constant `{cur}` reachable from `{owner}`"]
      | some ci =>
        if !exemptTag then
          let isAx := match ci with | .axiomInfo _ => true | _ => false
          if let some msg := checkReferencedConst owner cur isAx ci.isUnsafe fromNonStdlib then
            errs := errs ++ [msg]
          let curIsNonStdlib := !isStdlib cur
          if !expanded.contains cur then
            expanded := expanded.insert cur
            if cur != owner && curIsNonStdlib then
              errs := errs ++ checkConstInfo cur ci (hasImpl cur) (hasExt cur)
                (hasInit cur) (isVerifiedRec cur) (isVerifiedCtorDef cur)
                (isVerifiedCtorImpl cur)
            (visited, directChecked, stack) :=
              pushUsedConstants ci owner curIsNonStdlib visited directChecked stack false
  if !stack.isEmpty then
    errs := errs ++ [s!"audit traversal fuel exhausted ({stack.length} constants remaining)"]
  errs

def auditRootsInEnv (env : Environment) (roots : List Name) (maxFuel : Nat := 500000) : List String :=
  auditRootsCore
    (fun n => env.find? n)
    (fun n => (Compiler.getImplementedBy? env n).isSome)
    (fun n => isExtern env n)
    (fun n => isStdlibConst env n)
    roots
    maxFuel
    (fun n => (Lean.getInitFnNameFor? env n).isSome)
    (fun n => isVerifiedUnsafeRec env n)
    (fun n => isVerifiedCtorIdxDef env n)
    (fun n => isVerifiedCtorIdxImpl env n)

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
  let mkInduct (name : Name) (isUnsafe : Bool) : ConstantInfo :=
    .inductInfo
      { name := name
        levelParams := []
        type := dummyType
        numParams := 0
        numIndices := 0
        all := [name]
        ctors := []
        numNested := 0
        isRec := false
        isUnsafe := isUnsafe
        isReflexive := false }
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
  let partialOpaqueErrs := checkConstInfo `VandVCore.PartialOpaque partialOpaque false false
  if !partialOpaqueErrs.any (fun e => (e.splitOn "opaque/partial").length > 1) then
    throw s!"self-test failed: opaque/partial declaration was not rejected (got {reprStr partialOpaqueErrs})"
  let unsafeOpaque : ConstantInfo :=
    .opaqueInfo
      { name := `VandVCore.UnsafeOpaque
        levelParams := []
        type := dummyType
        value := dummyVal
        isUnsafe := true
        all := [`VandVCore.UnsafeOpaque] }
  let unsafeOpaqueErrs := checkConstInfo `VandVCore.UnsafeOpaque unsafeOpaque false false
  if !unsafeOpaqueErrs.any (fun e => (e.splitOn "unsafe opaque").length > 1) then
    throw s!"self-test failed: unsafe opaque declaration was not rejected (got {reprStr unsafeOpaqueErrs})"
  let unsafeInductErrs := checkConstInfo `VandVCore.UnsafeInduct (mkInduct `VandVCore.UnsafeInduct true) false false
  if !unsafeInductErrs.any (fun e => (e.splitOn "forbidden unsafe declaration").length > 1) then
    throw s!"self-test failed: non-defn unsafe declaration was not rejected (got {reprStr unsafeInductErrs})"
  if !(checkConstInfo `VandVCore.SafeInduct (mkInduct `VandVCore.SafeInduct false) false false).isEmpty then
    throw "self-test failed: clean safe inductive declaration was falsely rejected"
  if (checkConstInfo `VandVCore.ImplDef (mkDef `VandVCore.ImplDef .safe) true false).isEmpty then
    throw "self-test failed: implemented_by was not rejected"
  if (checkConstInfo `VandVCore.ExternDef (mkDef `VandVCore.ExternDef .safe) false true).isEmpty then
    throw "self-test failed: extern was not rejected"
  if (checkConstInfo `VandVCore.InitDef (mkDef `VandVCore.InitDef .safe) false false true).isEmpty then
    throw "self-test failed: @[init] was not rejected"
  if (checkConstInfo `VandVCore.CleanDef._unsafe_rec (mkDef `VandVCore.CleanDef._unsafe_rec .unsafe) false false).isEmpty then
    throw "self-test failed: _unsafe_rec bypass was not rejected"
  if (checkConstInfo `VandVCore.CleanDef._unsafe_rec (mkDef `VandVCore.CleanDef._unsafe_rec .safe) false false).isEmpty then
    throw "self-test failed: forged safe _unsafe_rec was not rejected"
  if !(checkConstInfo `VandVCore.CleanDef._unsafe_rec (mkDef `VandVCore.CleanDef._unsafe_rec .partial) false false false true false false).isEmpty then
    throw "self-test failed: verified partial _unsafe_rec was falsely rejected"
  if (checkConstInfo `VandVCore.S.ctorIdx (mkDef `VandVCore.S.ctorIdx .safe) true false).isEmpty then
    throw "self-test failed: ctorIdx implemented_by bypass was not rejected"
  if !(checkConstInfo `VandVCore.S.ctorIdx (mkDef `VandVCore.S.ctorIdx .safe) true false false false true false).isEmpty then
    throw "self-test failed: verified ctorIdx was falsely rejected"
  if (checkConstInfo `VandVCore.S.ctorIdx._impl (mkDef `VandVCore.S.ctorIdx._impl .unsafe) false false).isEmpty then
    throw "self-test failed: ctorIdx._impl unsafe bypass was not rejected"
  if !(checkConstInfo `VandVCore.S.ctorIdx._impl (mkDef `VandVCore.S.ctorIdx._impl .unsafe) false false false false false true).isEmpty then
    throw "self-test failed: verified ctorIdx._impl was falsely rejected"
  if !(checkConstInfo `VandVCore.CleanDef (mkDef `VandVCore.CleanDef .safe) false false).isEmpty then
    throw "self-test failed: clean safe def was falsely rejected"
  for badName in forbiddenConstNames do
    let isAx := badName == ``sorryAx
    if (checkReferencedConst `VandVCore.Probe badName isAx).isNone then
      throw s!"self-test failed: forbidden ref `{badName}` was not rejected"
  if (checkReferencedConst `VandVCore.Probe `VandVCore.customBang! false false true).isNone then
    throw "self-test failed: panic suffix '!' outside panicConstNames was not rejected"
  if (checkReferencedConst `VandVCore.Probe `Stdlib.unsafeHelper false true false).isNone then
    throw "self-test failed: usedIsUnsafe stdlib reference was not rejected"
  if (checkReferencedConst `VandVCore.Probe ``sorryAx true false false).isNone then
    throw "self-test failed: globally forbidden sorryAx was not rejected when checkPanic=false"
  if (checkReferencedConst `VandVCore.Probe ``IO false false false).isNone then
    throw "self-test failed: globally forbidden IO was not rejected when checkPanic=false"
  if (checkReferencedConst `VandVCore.Probe `CustomEvilAxiom true false false).isNone then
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
      #[`Init, `VandVCore, `VandVFFI],
      #[`Init, `VandVCore, `VandVCLI],
      #[`Init, `VandVCore, `VandVAudit],
      #[`Init, `VandVCore, `ExternalPkg.Foo] ] do
    if (checkImportedModuleRoots badMods).isEmpty then
      throw s!"self-test failed: forbidden core module root in {reprStr badMods} was not rejected"
  if !(checkProductionImportedModuleRoots
        #[`Init, `Init.Prelude, `Std.Data, `VandVCore, `VandVCore.Version,
          `VandVShell, `VandVShell.Runtime, `VandVShell.Posix, `VandVFFI.Posix,
          `VandVCLI, `VandVCLI.Main]).isEmpty then
    throw "self-test failed: allowed production module roots were falsely rejected"
  for badProdMods in
    [ #[`Init, `VandVShell, `Lean],
      #[`Init, `VandVShell, `Lean.Expr],
      #[`Init, `VandVCLI, `Lake],
      #[`Init, `VandVCLI, `Lake.DSL],
      #[`Init, `VandVCLI.Main, `VandVAudit],
      #[`Init, `VandVCLI.Main, `VandVAudit.Main],
      #[`Init, `VandVCLI, `Regula],
      #[`Init, `VandVShell, `ExternalPkg.Foo] ] do
    if (checkProductionImportedModuleRoots badProdMods).isEmpty then
      throw s!"self-test failed: forbidden production module root in {reprStr badProdMods} was not rejected"
  if !(checkProductionCoreCoverage #[`VandVCore, `VandVCore.Version] #[`VandVCore, `VandVCore.Version, `VandVShell]).isEmpty then
    throw "self-test failed: covered core module in production closure was falsely rejected"
  if (checkProductionCoreCoverage #[`VandVCore, `VandVCore.Version] #[`VandVCore, `VandVCore.Bypass, `VandVShell]).isEmpty then
    throw "self-test failed: unaudited core module reachable from production was not rejected"
  if stripLeanSuffix? "Bypass.lean" != some "Bypass" ||
     stripLeanSuffix? ".lean" != none ||
     stripLeanSuffix? "README.md" != none then
    throw "self-test failed: stripLeanSuffix? misclassified filename"
  let privPrefix : Name := Name.num (Name.mkStr3 "_private" "VandVCore" "Version") 0
  let privBadName : Name := Name.str (Name.str privPrefix "VandVCore") "privBad"
  let privPanicName : Name := Name.str (Name.str privPrefix "VandVCore") "privPanic"
  let privCleanName : Name := Name.str (Name.str privPrefix "VandVCore") "privClean"
  let stdlibUnsafeOp : ConstantInfo :=
    .opaqueInfo
      { name := `Stdlib.unsafeOp
        levelParams := []
        type := dummyType
        value := dummyVal
        isUnsafe := true
        all := [`Stdlib.unsafeOp] }
  let lookupTable : List (Name × ConstantInfo) :=
    [ (`Unit, mkInduct `Unit false),
      (`Unit.unit, mkDef `Unit.unit .safe dummyType),
      (`VandVCore.CallsHelper, mkDef `VandVCore.CallsHelper .safe (Expr.const `Helper.hide [])),
      (`Helper.hide, mkDef `Helper.hide .safe (Expr.const `Helper.evil [])),
      (`Helper.evil, axInfo `Helper.evil),
      (`VandVCore.CallsPriv, mkDef `VandVCore.CallsPriv .safe (Expr.const privBadName [])),
      (privBadName, mkDef privBadName .safe (Expr.const ``sorryAx [])),
      (`VandVCore.CallsPrivPanic, mkDef `VandVCore.CallsPrivPanic .safe (Expr.const privPanicName [])),
      (privPanicName, mkDef privPanicName .safe (Expr.const ``List.head! [])),
      (``List.head!, mkDef ``List.head! .safe (Expr.const ``panicWithPosWithDecl [])),
      (``panicWithPosWithDecl, mkDef ``panicWithPosWithDecl .safe dummyVal),
      (`VandVCore.CallsCustomBang, mkDef `VandVCore.CallsCustomBang .safe (Expr.const `Stdlib.customBang! [])),
      (`Stdlib.customBang!, mkDef `Stdlib.customBang! .safe dummyVal),
      (`VandVCore.CallsStdlibSorry, mkDef `VandVCore.CallsStdlibSorry .safe (Expr.const `Stdlib.hidesSorry [])),
      (`Stdlib.hidesSorry, mkDef `Stdlib.hidesSorry .safe (Expr.const ``sorryAx [])),
      (`VandVCore.CallsStdlibMissingIO, mkDef `VandVCore.CallsStdlibMissingIO .safe (Expr.const `Stdlib.hidesIO [])),
      (`Stdlib.hidesIO, mkDef `Stdlib.hidesIO .safe (Expr.const ``IO [])),
      (`VandVCore.CallsStdlibUnsafe, mkDef `VandVCore.CallsStdlibUnsafe .safe (Expr.const `Stdlib.unsafeOp [])),
      (`Stdlib.unsafeOp, stdlibUnsafeOp),
      (`VandVCore.CallsMissing, mkDef `VandVCore.CallsMissing .safe (Expr.const `VandVCore.DoesNotExist [])),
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
    n == `Unit || n == `Unit.unit || n == ``propext || n == ``sorryAx ||
    n == ``List.head! || n == ``panicWithPosWithDecl ||
    n == `Stdlib.customBang! || n == `Stdlib.hidesSorry ||
    n == `Stdlib.hidesIO || n == `Stdlib.unsafeOp
  let runFake (root : Name) (fuel : Nat := 1000) : List String :=
    auditRootsCore fakeFind (fun _ => false) (fun _ => false) fakeIsStdlib [root] fuel
  if (runFake `VandVCore.CallsHelper).isEmpty then
    throw "self-test failed: transitive non-VandVCore helper axiom was not rejected"
  if (runFake `VandVCore.CallsPriv).isEmpty then
    throw "self-test failed: transitive _private.* sorryAx reference was not rejected"
  if (runFake `VandVCore.CallsPrivPanic).isEmpty then
    throw "self-test failed: transitive _private.* -> List.head! panic helper was not rejected"
  let customBangErrs := runFake `VandVCore.CallsCustomBang
  if !customBangErrs.any (fun e => (e.splitOn "panicking helper").length > 1) then
    throw s!"self-test failed: suffix '!' reference was not rejected (got {reprStr customBangErrs})"
  let stdlibSorryErrs := runFake `VandVCore.CallsStdlibSorry
  if !stdlibSorryErrs.any (fun e => (e.splitOn "forbidden core reference").length > 1) then
    throw s!"self-test failed: fromNonStdlib=false globally forbidden sorryAx was not rejected (got {reprStr stdlibSorryErrs})"
  let stdlibMissingIOErrs := runFake `VandVCore.CallsStdlibMissingIO
  if !stdlibMissingIOErrs.any (fun e => (e.splitOn "forbidden core reference").length > 1) then
    throw s!"self-test failed: fromNonStdlib=false missing globally forbidden IO was not rejected (got {reprStr stdlibMissingIOErrs})"
  let stdlibUnsafeErrs := runFake `VandVCore.CallsStdlibUnsafe
  if !stdlibUnsafeErrs.any (fun e => (e.splitOn "forbidden unsafe reference").length > 1) then
    throw s!"self-test failed: stdlib ci.isUnsafe reference was not rejected (got {reprStr stdlibUnsafeErrs})"
  let missingRefErrs := runFake `VandVCore.CallsMissing
  if !missingRefErrs.any (fun e => (e.splitOn "missing constant").length > 1) then
    throw s!"self-test failed: missing non-stdlib reference did not fail closed (got {reprStr missingRefErrs})"
  let fuelErrs := runFake `VandVCore.ChainA 1
  if !fuelErrs.any (fun e => (e.splitOn "fuel exhausted").length > 1) then
    throw s!"self-test failed: fuel exhaustion did not fail closed (got {reprStr fuelErrs})"
  let cleanErrs := runFake `VandVCore.CleanRoot
  if !cleanErrs.isEmpty then
    throw s!"self-test failed: clean transitive _private.* -> propext chain was falsely rejected (got {reprStr cleanErrs})"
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
  match initEnv.find? ``unsafeCast with
  | some ci =>
    if !ci.isUnsafe || !isStdlibConst initEnv ``unsafeCast then
      throw "self-test witness stale: expected real Init unsafeCast to be unsafe stdlib constant"
  | none =>
    throw "self-test witness stale: expected real Init unsafeCast in Init environment"
  let realUnsafeCastErrs := auditConstantInEnv initEnv ``unsafeCast
  if !realUnsafeCastErrs.any (fun e => (e.splitOn "forbidden unsafe reference").length > 1) then
    throw s!"self-test failed: real stdlib unsafeCast was not rejected (got {reprStr realUnsafeCastErrs})"
  let realPtrAddrErrs := auditConstantInEnv initEnv ``ptrAddrUnsafe
  if !realPtrAddrErrs.any (fun e => (e.splitOn "forbidden unsafe reference").length > 1) then
    throw s!"self-test failed: real stdlib ptrAddrUnsafe was not rejected (got {reprStr realPtrAddrErrs})"
  let overlayFind (n : Name) : Option ConstantInfo :=
    if n == `VandVCore.CallsRealUnsafeCast then
      some (mkDef `VandVCore.CallsRealUnsafeCast .safe (Expr.const ``unsafeCast []))
    else
      initEnv.find? n
  let overlayUnsafeErrs :=
    auditRootsCore
      overlayFind
      (fun n => (Compiler.getImplementedBy? initEnv n).isSome)
      (fun n => isExtern initEnv n)
      (fun n => isStdlibConst initEnv n)
      [`VandVCore.CallsRealUnsafeCast]
      10000
  if !overlayUnsafeErrs.any (fun e => (e.splitOn "forbidden unsafe reference").length > 1) then
    throw s!"self-test failed: core def referencing real Init unsafeCast was not rejected (got {reprStr overlayUnsafeErrs})"
  if !isExtern initEnv ``Nat.add then
    throw "self-test failed: isExtern did not detect real Init @[extern] Nat.add"
  if !(Compiler.getImplementedBy? initEnv ``withPtrAddr).isSome then
    throw "self-test failed: getImplementedBy? did not detect real Init @[implemented_by] withPtrAddr"
  if !isVerifiedCtorIdxDef initEnv `Except.ctorIdx || !isVerifiedCtorIdxImpl initEnv `Except.ctorIdx._impl then
    throw "self-test failed: real Init Except.ctorIdx/Except.ctorIdx._impl verified pair was falsely rejected"
  if !Lean.Compiler.LCNF.isRuntimeBuiltinType `Nat then
    throw "self-test witness stale: expected Nat to be a runtime builtin type"
  if isVerifiedCtorIdxPair initEnv `Nat then
    throw "self-test failed: runtime builtin Nat was falsely accepted as ctorIdx pair"
  if isVerifiedCtorIdxPair initEnv `Unit then
    throw "self-test failed: 1-ctor inductive Unit was falsely accepted as ctorIdx pair"
  match initEnv.find? `Except, initEnv.find? `Except.ctorIdx, initEnv.find? `Except.ctorIdx._impl with
  | some (.inductInfo exInd), some (.defnInfo exDef), some (.defnInfo exImpl) =>
    if !isCtorIdxDef initEnv `Except exInd exDef then
      throw "self-test failed: real Init Except.ctorIdx failed isCtorIdxDef"
    if !isCtorIdxImpl initEnv `Except exInd exDef exImpl then
      throw "self-test failed: real Init Except.ctorIdx._impl failed isCtorIdxImpl"
    if isCtorIdxDef initEnv `Except exInd { exDef with value := dummyVal } then
      throw "self-test failed: tampered ctorIdx definition body was falsely accepted"
    if isCtorIdxDef initEnv `Except { exInd with isUnsafe := true } exDef then
      throw "self-test failed: unsafe inductive ctorIdx definition was falsely accepted"
    if isCtorIdxImpl initEnv `Except exInd exDef { exImpl with value := dummyVal } then
      throw "self-test failed: tampered ctorIdx._impl body was falsely accepted"
    if isCtorIdxImpl initEnv `Except exInd exDef { exImpl with safety := .safe } then
      throw "self-test failed: non-unsafe ctorIdx._impl was falsely accepted"
    if isCtorIdxImpl initEnv `Except { exInd with isUnsafe := true } exDef exImpl then
      throw "self-test failed: unsafe inductive ctorIdx._impl was falsely accepted"
  | _, _, _ =>
    throw "self-test witness stale: expected real Init Except/Except.ctorIdx/Except.ctorIdx._impl"
  let opaqueBaseInfo : ConstantInfo :=
    .opaqueInfo
      { name := `VandVCore.OpaqueBase
        levelParams := []
        type := dummyType
        value := dummyVal
        isUnsafe := false
        all := [`VandVCore.OpaqueBase] }
  let recTable : List (Name × ConstantInfo × Name) :=
    [ (`VandVCore.GoodFn, mkDef `VandVCore.GoodFn .safe, `VandVCore.ModA),
      (`VandVCore.GoodFn._unsafe_rec, mkDef `VandVCore.GoodFn._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.UnsafeRec, mkDef `VandVCore.UnsafeRec .safe, `VandVCore.ModA),
      (`VandVCore.UnsafeRec._unsafe_rec, mkDef `VandVCore.UnsafeRec._unsafe_rec .unsafe, `VandVCore.ModA),
      (`VandVCore.MissingBase._unsafe_rec, mkDef `VandVCore.MissingBase._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.PartialBase, mkDef `VandVCore.PartialBase .partial, `VandVCore.ModA),
      (`VandVCore.PartialBase._unsafe_rec, mkDef `VandVCore.PartialBase._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.OpaqueBase, opaqueBaseInfo, `VandVCore.ModA),
      (`VandVCore.OpaqueBase._unsafe_rec, mkDef `VandVCore.OpaqueBase._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.CrossModBase, mkDef `VandVCore.CrossModBase .safe, `VandVCore.ModB),
      (`VandVCore.CrossModBase._unsafe_rec, mkDef `VandVCore.CrossModBase._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.ImplBase, mkDef `VandVCore.ImplBase .safe, `VandVCore.ModA),
      (`VandVCore.ImplBase._unsafe_rec, mkDef `VandVCore.ImplBase._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.ExtBase, mkDef `VandVCore.ExtBase .safe, `VandVCore.ModA),
      (`VandVCore.ExtBase._unsafe_rec, mkDef `VandVCore.ExtBase._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.InitBase, mkDef `VandVCore.InitBase .safe, `VandVCore.ModA),
      (`VandVCore.InitBase._unsafe_rec, mkDef `VandVCore.InitBase._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.ImplRec, mkDef `VandVCore.ImplRec .safe, `VandVCore.ModA),
      (`VandVCore.ImplRec._unsafe_rec, mkDef `VandVCore.ImplRec._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.ExtRec, mkDef `VandVCore.ExtRec .safe, `VandVCore.ModA),
      (`VandVCore.ExtRec._unsafe_rec, mkDef `VandVCore.ExtRec._unsafe_rec .partial, `VandVCore.ModA),
      (`VandVCore.InitRec, mkDef `VandVCore.InitRec .safe, `VandVCore.ModA),
      (`VandVCore.InitRec._unsafe_rec, mkDef `VandVCore.InitRec._unsafe_rec .partial, `VandVCore.ModA) ]
  let recFind (n : Name) : Option ConstantInfo :=
    (recTable.find? (fun p => p.1 == n)).map (·.2.1)
  let recMod (n : Name) : Option Name :=
    (recTable.find? (fun p => p.1 == n)).map (·.2.2)
  let recCheck (n : Name) : Bool :=
    isVerifiedUnsafeRecCore recFind recMod
      (fun m => m == `VandVCore.ImplBase || m == `VandVCore.ImplRec._unsafe_rec)
      (fun m => m == `VandVCore.ExtBase || m == `VandVCore.ExtRec._unsafe_rec)
      (fun m => m == `VandVCore.InitBase || m == `VandVCore.InitRec._unsafe_rec)
      n
  if !recCheck `VandVCore.GoodFn._unsafe_rec then
    throw "self-test failed: valid same-module safe-base _unsafe_rec was falsely rejected"
  for forgedRec in
    [ `VandVCore.UnsafeRec._unsafe_rec,
      `VandVCore.MissingBase._unsafe_rec,
      `VandVCore.PartialBase._unsafe_rec,
      `VandVCore.OpaqueBase._unsafe_rec,
      `VandVCore.CrossModBase._unsafe_rec,
      `VandVCore.ImplBase._unsafe_rec,
      `VandVCore.ExtBase._unsafe_rec,
      `VandVCore.InitBase._unsafe_rec,
      `VandVCore.ImplRec._unsafe_rec,
      `VandVCore.ExtRec._unsafe_rec,
      `VandVCore.InitRec._unsafe_rec ] do
    if recCheck forgedRec then
      throw s!"self-test failed: forged _unsafe_rec `{forgedRec}` was falsely accepted"
  let implWithSneakyDep : ConstantInfo :=
    .defnInfo
      { name := `VandVCore.TWithDep.ctorIdx._impl
        levelParams := []
        type := Expr.const `VandVCore.SneakyDep []
        value := Expr.const `getObjTagNat []
        hints := .abbrev
        safety := .unsafe }
  let implWithSneakyStdDep : ConstantInfo :=
    .defnInfo
      { name := `VandVCore.TWithStdDep.ctorIdx._impl
        levelParams := []
        type := Expr.const `VandVCore.SneakyDepViaStd []
        value := Expr.const `getObjTagNat []
        hints := .abbrev
        safety := .unsafe }
  let tagTable : List (Name × ConstantInfo) :=
    [ (`Unit, mkInduct `Unit false),
      (`getObjTagNat, mkDef `getObjTagNat .unsafe dummyVal),
      (`Stdlib.wrapsTag, mkDef `Stdlib.wrapsTag .safe (Expr.const `getObjTagNat [])),
      (`VandVCore.T.ctorIdx._impl, mkDef `VandVCore.T.ctorIdx._impl .unsafe (Expr.const `getObjTagNat [])),
      (`VandVCore.TWithDep.ctorIdx._impl, implWithSneakyDep),
      (`VandVCore.SneakyDep, mkDef `VandVCore.SneakyDep .safe (Expr.const `getObjTagNat [])),
      (`VandVCore.TWithStdDep.ctorIdx._impl, implWithSneakyStdDep),
      (`VandVCore.SneakyDepViaStd, mkDef `VandVCore.SneakyDepViaStd .safe (Expr.const `Stdlib.wrapsTag [])),
      (`VandVCore.SneakyDirectTag, mkDef `VandVCore.SneakyDirectTag .safe (Expr.const `getObjTagNat [])),
      (`VandVCore.SneakyTransitiveTag, mkDef `VandVCore.SneakyTransitiveTag .safe (Expr.const `Stdlib.wrapsTag [])),
      (`VandVCore.SneakyCallsImpl, mkDef `VandVCore.SneakyCallsImpl .safe (Expr.const `VandVCore.T.ctorIdx._impl [])) ]
  let tagFind (n : Name) : Option ConstantInfo :=
    (tagTable.find? (fun p => p.1 == n)).map (·.2)
  let tagIsStdlib (n : Name) : Bool :=
    n == `Unit || n == `getObjTagNat || n == `Stdlib.wrapsTag
  let tagIsImpl (n : Name) : Bool :=
    n == `VandVCore.T.ctorIdx._impl ||
      n == `VandVCore.TWithDep.ctorIdx._impl ||
      n == `VandVCore.TWithStdDep.ctorIdx._impl
  let tagCleanErrs :=
    auditRootsCore tagFind (fun _ => false) (fun _ => false) tagIsStdlib
      [`VandVCore.T.ctorIdx._impl] 1000 (fun _ => false) (fun _ => false) (fun _ => false) tagIsImpl
  if !tagCleanErrs.isEmpty then
    throw s!"self-test failed: verified ctorIdx._impl calling stdlib getObjTagNat was falsely rejected (got {reprStr tagCleanErrs})"
  let tagTransitiveDepErrs :=
    auditRootsCore tagFind (fun _ => false) (fun _ => false) tagIsStdlib
      [`VandVCore.TWithDep.ctorIdx._impl] 1000
      (fun _ => false) (fun _ => false) (fun _ => false) tagIsImpl
  if !tagTransitiveDepErrs.any (fun e => (e.splitOn "forbidden unsafe reference").length > 1 && (e.splitOn "getObjTagNat").length > 1) then
    throw s!"self-test failed: transitive non-stdlib dependency of verified ctorIdx._impl calling getObjTagNat was not rejected (got {reprStr tagTransitiveDepErrs})"
  let tagTransitiveStdDepErrs :=
    auditRootsCore tagFind (fun _ => false) (fun _ => false) tagIsStdlib
      [`VandVCore.TWithStdDep.ctorIdx._impl] 1000
      (fun _ => false) (fun _ => false) (fun _ => false) tagIsImpl
  if !tagTransitiveStdDepErrs.any (fun e => (e.splitOn "forbidden unsafe reference").length > 1 && (e.splitOn "getObjTagNat").length > 1) then
    throw s!"self-test failed: transitive stdlib-wrapped getObjTagNat from dependency of verified ctorIdx._impl was not rejected (got {reprStr tagTransitiveStdDepErrs})"
  let tagDirectSneakyErrs :=
    auditRootsCore tagFind (fun _ => false) (fun _ => false) tagIsStdlib
      [`VandVCore.T.ctorIdx._impl, `VandVCore.SneakyDirectTag] 1000
      (fun _ => false) (fun _ => false) (fun _ => false) tagIsImpl
  if !tagDirectSneakyErrs.any (fun e => (e.splitOn "SneakyDirectTag").length > 1) then
    throw s!"self-test failed: direct getObjTagNat call after verified ctorIdx._impl was not rejected (got {reprStr tagDirectSneakyErrs})"
  let tagTransitiveSneakyErrs :=
    auditRootsCore tagFind (fun _ => false) (fun _ => false) tagIsStdlib
      [`VandVCore.T.ctorIdx._impl, `VandVCore.SneakyTransitiveTag] 1000
      (fun _ => false) (fun _ => false) (fun _ => false) tagIsImpl
  if !tagTransitiveSneakyErrs.any (fun e => (e.splitOn "SneakyTransitiveTag").length > 1) then
    throw s!"self-test failed: transitive getObjTagNat call after verified ctorIdx._impl was not rejected (got {reprStr tagTransitiveSneakyErrs})"
  let tagCallsImplErrs :=
    auditRootsCore tagFind (fun _ => false) (fun _ => false) tagIsStdlib
      [`VandVCore.T.ctorIdx._impl, `VandVCore.SneakyCallsImpl] 1000
      (fun _ => false) (fun _ => false) (fun _ => false) tagIsImpl
  if !tagCallsImplErrs.any (fun e => (e.splitOn "SneakyCallsImpl").length > 1) then
    throw s!"self-test failed: direct call to ctorIdx._impl from core function was not rejected (got {reprStr tagCallsImplErrs})"
  let tagNonStdlibErrs :=
    auditRootsCore tagFind (fun _ => false) (fun _ => false) (fun n => n == `Unit)
      [`VandVCore.T.ctorIdx._impl] 1000
      (fun _ => false) (fun _ => false) (fun _ => false) tagIsImpl
  if tagNonStdlibErrs.isEmpty then
    throw "self-test failed: non-stdlib getObjTagNat was falsely exempted for ctorIdx._impl"
  pure ()

def resolveExtraSearchPathsFrom (appDir cwd : System.FilePath) : IO SearchPath := do
  let candidates : List System.FilePath :=
    [ (appDir / ".." / "lib" / "lean").normalize,
      (appDir / ".." / ".." / ".." / "csrc" / ".lake" / "build" / "lib" / "lean").normalize,
      (cwd / ".lake" / "build" / "lib" / "lean").normalize,
      (cwd / "csrc" / ".lake" / "build" / "lib" / "lean").normalize ]
  let mut paths : SearchPath := []
  for p in candidates do
    if (← p.isDir) && !paths.contains p then
      paths := paths ++ [p]
  return paths

def resolveExtraSearchPaths : IO SearchPath := do
  resolveExtraSearchPathsFrom (← IO.appDir) (← IO.currentDir)

def statNoFollow (p : System.FilePath) : IO (Option IO.FS.Metadata) := do
  try
    return some (← p.symlinkMetadata)
  catch _ =>
    return none

def discoverModulesUnderRoot (baseDir : System.FilePath) (rootMod : Name)
    (maxEntries : Nat := 10000) : IO (Except String (Array Name)) := do
  let rootNameStr := rootMod.toString
  let rootFile := baseDir / (rootNameStr ++ ".lean")
  match ← statNoFollow rootFile with
  | none =>
    return .error s!"missing root module file `{rootFile}`"
  | some md =>
    if md.type == .symlink then
      return .error s!"refusing symlink module file `{rootFile}`"
    if md.type != .file then
      return .error s!"expected regular file at `{rootFile}`"
  let mut discovered : Array Name := #[rootMod]
  let subDir := baseDir / rootNameStr
  match ← statNoFollow subDir with
  | none =>
    return .ok discovered
  | some md =>
    if md.type == .symlink then
      return .error s!"refusing symlink module directory `{subDir}`"
    if md.type != .dir then
      return .error s!"expected directory at `{subDir}`"
  let mut stack : List (System.FilePath × Name) := [(subDir, rootMod)]
  let mut fuel : Nat := maxEntries
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => pure ()
    | (dir, modPrefix) :: rest =>
      stack := rest
      let rawEntries ← dir.readDir
      let entries := rawEntries.qsort (fun a b => a.fileName < b.fileName)
      for entry in entries do
        if fuel == 0 then
          return .error s!"module discovery fuel exhausted under `{rootNameStr}/`"
        fuel := fuel - 1
        match ← statNoFollow entry.path with
        | none =>
          return .error s!"unreadable filesystem entry `{entry.path}`"
        | some emd =>
          if emd.type == .symlink then
            return .error s!"refusing symlink under `{rootNameStr}/`: `{entry.path}`"
          else if emd.type == .dir then
            stack := (entry.path, .str modPrefix entry.fileName) :: stack
          else if emd.type == .file then
            if let some stem := stripLeanSuffix? entry.fileName then
              discovered := discovered.push (.str modPrefix stem)
          else
            return .error s!"refusing non-regular entry under `{rootNameStr}/`: `{entry.path}`"
  if !stack.isEmpty then
    return .error s!"module discovery fuel exhausted under `{rootNameStr}/`"
  return .ok (discovered.qsort (fun a b => a.toString < b.toString))

def runIOSelfTests : IO (Except String Unit) := do
  let tmpDir ← IO.FS.createTempDir
  try
    IO.FS.createDirAll (tmpDir / "VandVCore" / "Sub")
    IO.FS.writeFile (tmpDir / "VandVCore.lean") "module\n"
    IO.FS.writeFile (tmpDir / "VandVCore" / "Version.lean") "module\n"
    IO.FS.writeFile (tmpDir / "VandVCore" / "Bypass.lean") "module\n"
    IO.FS.writeFile (tmpDir / "VandVCore" / "Sub" / "Hidden.lean") "module\n"
    match ← discoverModulesUnderRoot tmpDir `VandVCore with
    | .error msg =>
      return .error s!"self-test failed: discoverModulesUnderRoot rejected valid tree: {msg}"
    | .ok mods =>
      let expected : Array Name := #[`VandVCore, `VandVCore.Bypass, `VandVCore.Sub.Hidden, `VandVCore.Version]
      if mods != expected then
        return .error s!"self-test failed: discoverModulesUnderRoot mismatch (expected {reprStr expected}, got {reprStr mods})"
    match ← discoverModulesUnderRoot tmpDir `VandVShell with
    | .ok mods =>
      return .error s!"self-test failed: missing root module file did not fail closed (got {reprStr mods})"
    | .error msg =>
      if (msg.splitOn "missing root module file").length <= 1 then
        return .error s!"self-test failed: unexpected error for missing root module file: {msg}"
    let badLink := tmpDir / "VandVCore" / "BadLink.lean"
    let lnOut ← IO.Process.output { cmd := "ln", args := #["-s", "/nonexistent-vandv-target", badLink.toString] }
    if lnOut.exitCode != 0 then
      return .error s!"self-test setup failed: could not create symlink probe: {lnOut.stderr}"
    match ← discoverModulesUnderRoot tmpDir `VandVCore with
    | .ok mods =>
      return .error s!"self-test failed: symlink under VandVCore/ was not rejected (got {reprStr mods})"
    | .error msg =>
      if (msg.splitOn "refusing symlink").length <= 1 then
        return .error s!"self-test failed: unexpected error for symlink under VandVCore/: {msg}"
    let spRepo := tmpDir / "sp-repo"
    let spEmpty := tmpDir / "sp-empty"
    let spAppDir := spRepo / ".lake" / "build" / "bin"
    let spRootLib := spRepo / ".lake" / "build" / "lib" / "lean"
    let spFfiLib := spRepo / "csrc" / ".lake" / "build" / "lib" / "lean"
    IO.FS.createDirAll spAppDir
    IO.FS.createDirAll spRootLib
    IO.FS.createDirAll spFfiLib
    IO.FS.createDirAll spEmpty
    let byApp ← resolveExtraSearchPathsFrom spAppDir spEmpty
    let wantAppRoot := (spAppDir / ".." / "lib" / "lean").normalize
    let wantAppFfi := (spAppDir / ".." / ".." / ".." / "csrc" / ".lake" / "build" / "lib" / "lean").normalize
    if byApp != [wantAppRoot, wantAppFfi] then
      return .error s!"self-test failed: appDir search path resolution mismatch (expected {reprStr [wantAppRoot, wantAppFfi]}, got {reprStr byApp})"
    let byCwd ← resolveExtraSearchPathsFrom spEmpty spRepo
    let wantCwdRoot := spRootLib.normalize
    let wantCwdFfi := spFfiLib.normalize
    if byCwd != [wantCwdRoot, wantCwdFfi] then
      return .error s!"self-test failed: cwd search path resolution mismatch (expected {reprStr [wantCwdRoot, wantCwdFfi]}, got {reprStr byCwd})"
    let byNone ← resolveExtraSearchPathsFrom spEmpty spEmpty
    if !byNone.isEmpty then
      return .error s!"self-test failed: empty search path resolution returned non-empty {reprStr byNone}"
    return .ok ()
  finally
    IO.FS.removeDirAll tmpDir

def importClosureWithAllPrivate
    (rootMods : Array Name)
    (label : String)
    (checkRoots : Array Name → List String) : IO (Except String Environment) := do
  if rootMods.isEmpty then
    return .error s!"zero root modules discovered for {label}"
  let mut requested : Array Name := rootMods
  let mut fuel : Nat := 64
  while fuel > 0 do
    fuel := fuel - 1
    let imports := requested.map fun m => { module := m, importAll := true : Import }
    let env ←
      try
        importModules imports {}
      catch e =>
        return .error s!"failed to load {label} modules {reprStr requested}: {e}"
    let rootErrs := checkRoots env.header.moduleNames
    if !rootErrs.isEmpty then
      return .ok env
    let mut next : Array Name := requested
    for modName in env.header.moduleNames do
      if !isStdlibModule modName && !next.contains modName then
        next := next.push modName
    if next.size == requested.size then
      return .ok env
    requested := next
  return .error s!"module import closure fuel exhausted while loading {label}"

public def main (args : List String) : IO UInt32 := do
  if args == ["--self-test"] then
    initSearchPath (← findSysroot) (← resolveExtraSearchPaths)
    let initEnv ← importModules #[{ module := `Init }] {}
    match runSelfTests initEnv with
    | .error msg =>
      IO.eprintln s!"vandv-audit --self-test FAILED: {msg}"
      return 1
    | .ok () => pure ()
    match ← runIOSelfTests with
    | .error msg =>
      IO.eprintln s!"vandv-audit --self-test FAILED: {msg}"
      return 1
    | .ok () =>
      IO.println "vandv-audit --self-test: all environment guard, traversal, scope-boundary, and fuel probes passed"
      return 0
  if !args.isEmpty then
    IO.eprintln "Usage: vandv-audit [--self-test]"
    return 2
  initSearchPath (← findSysroot) (← resolveExtraSearchPaths)
  let cwd ← IO.currentDir
  let coreMods ← match ← discoverModulesUnderRoot cwd `VandVCore with
    | .ok mods => pure mods
    | .error msg =>
      IO.eprintln s!"vandv-audit FAILED: {msg}"
      return 1
  let shellMods ← match ← discoverModulesUnderRoot cwd `VandVShell with
    | .ok mods => pure mods
    | .error msg =>
      IO.eprintln s!"vandv-audit FAILED: {msg}"
      return 1
  let cliMods ← match ← discoverModulesUnderRoot cwd `VandVCLI with
    | .ok mods => pure mods
    | .error msg =>
      IO.eprintln s!"vandv-audit FAILED: {msg}"
      return 1
  if !cliMods.contains `VandVCLI.Main then
    IO.eprintln "vandv-audit FAILED: required production entry module `VandVCLI.Main` not discovered"
    return 1
  let coreEnv ← match ← importClosureWithAllPrivate coreMods "VandVCore" checkImportedModuleRoots with
    | .ok e => pure e
    | .error msg =>
      IO.eprintln s!"vandv-audit FAILED: {msg}"
      return 1
  let mut checkedCoreModules : Nat := 0
  let mut roots : Array Name := #[]
  let coreModNames := coreEnv.header.moduleNames
  let coreModData := coreEnv.header.moduleData
  for h : idx in [:coreModNames.size] do
    let modName := coreModNames[idx]
    if !isStdlibModule modName then
      checkedCoreModules := checkedCoreModules + 1
      if h2 : idx < coreModData.size then
        for cname in coreModData[idx].constNames do
          roots := roots.push cname
  let mut missingCoreMods : List String := []
  for expectedMod in coreMods do
    if !coreModNames.contains expectedMod then
      missingCoreMods := missingCoreMods ++ [s!"discovered core module `{expectedMod}` was not loaded in core environment"]
  let checkedConsts := roots.size
  if checkedCoreModules == 0 || checkedConsts == 0 then
    IO.eprintln "vandv-audit FAILED: zero non-stdlib core modules/constants inspected"
    return 1
  let prodTargetMods := shellMods ++ cliMods
  let prodEnv ← match ← importClosureWithAllPrivate prodTargetMods "production targets" checkProductionImportedModuleRoots with
    | .ok e => pure e
    | .error msg =>
      IO.eprintln s!"vandv-audit FAILED: {msg}"
      return 1
  let prodModNames := prodEnv.header.moduleNames
  let mut missingProdMods : List String := []
  for expectedMod in prodTargetMods do
    if !prodModNames.contains expectedMod then
      missingProdMods := missingProdMods ++ [s!"discovered production module `{expectedMod}` was not loaded in production environment"]
  let mut checkedProdModules : Nat := 0
  for modName in prodModNames do
    let root := modName.getRoot
    if root == `VandVShell || root == `VandVCLI then
      checkedProdModules := checkedProdModules + 1
  if checkedProdModules == 0 then
    IO.eprintln "vandv-audit FAILED: zero production shell/CLI modules inspected"
    return 1
  let coreRootErrors := checkImportedModuleRoots coreModNames
  let coreConstErrors := auditRootsInEnv coreEnv roots.toList
  let prodRootErrors := checkProductionImportedModuleRoots prodModNames
  let prodCoverageErrors := checkProductionCoreCoverage coreModNames prodModNames
  let errors :=
    missingCoreMods ++ coreRootErrors ++ coreConstErrors ++
    missingProdMods ++ prodRootErrors ++ prodCoverageErrors
  if !errors.isEmpty then
    for err in errors do
      IO.eprintln s!"Error: {err}"
    return 1
  IO.println s!"vandv-audit: verified {checkedConsts} core constants across {checkedCoreModules} core modules and {checkedProdModules} shell/CLI production modules (Init/Std-only, zero sorry/axiom/unsafe/partial/IO/panic)"
  return 0
