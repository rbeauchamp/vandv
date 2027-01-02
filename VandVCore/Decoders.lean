module

public import VandVCore.Events
public import VandVCore.Json
public import VandVCore.Yaml

namespace VandVCore

@[expose] public section

inductive BoundaryPayload where
  | unreadable (detail : String)
  | content (raw : String)
  deriving @[expose] Repr, @[expose] DecidableEq

def mapExcept {α β ε : Type} (f : α → Except ε β) : List α → Except ε (List β)
  | [] => .ok []
  | x :: xs =>
    match f x with
    | .error err => .error err
    | .ok y =>
      match mapExcept f xs with
      | .error err => .error err
      | .ok ys => .ok (y :: ys)

def allExcept {α ε : Type} (f : α → Except ε Unit) : List α → Except ε Unit
  | [] => .ok ()
  | x :: xs =>
    match f x with
    | .error err => .error err
    | .ok () => allExcept f xs

def hasPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, s :: ss => p == s && hasPrefixChars ps ss

def strStartsWith (s pre : String) : Bool :=
  hasPrefixChars pre.toList s.toList

def parsePositiveDigits (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | _ =>
    let rec go : List Char → Nat → Option Nat
      | [], acc => if acc > 0 then some acc else none
      | c :: rest, acc =>
        if isAsciiDigit c then
          go rest (acc * 10 + (c.toNat - '0'.toNat))
        else
          none
    go cs 0

def splitLeadingDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if isAsciiDigit c then
      let (ds, tail) := splitLeadingDigits rest
      (c :: ds, tail)
    else
      ([], c :: rest)

def parseMemoryMiB (field raw : String) : Except DecodeError Nat :=
  let t := trimStr raw
  if t.isEmpty || hasForbiddenControl t false then
    .error (.schemaViolation field "memory bound must be a positive integer with unit (e.g. 8GiB, 512MiB)")
  else
    let (digits, unitChars) := splitLeadingDigits t.toList
    match parsePositiveDigits digits with
    | none =>
      .error (.schemaViolation field s!"invalid memory bound magnitude: {raw}")
    | some n =>
      let unit := String.ofList unitChars
      match unit with
      | "KiB" => .ok (max 1 ((n + 1023) / 1024))
      | "KB" => .ok (max 1 ((n * 1000 + 1048575) / 1048576))
      | "MiB" => .ok n
      | "MB" => .ok (max 1 ((n * 1000000 + 1048575) / 1048576))
      | "GiB" => .ok (n * 1024)
      | "GB" => .ok (max 1 ((n * 1000000000 + 1048575) / 1048576))
      | "TiB" => .ok (n * 1024 * 1024)
      | "TB" => .ok (max 1 ((n * 1000000000000 + 1048575) / 1048576))
      | "" =>
        .error (.schemaViolation field s!"bare memory number without unit is forbidden: {raw}")
      | _ =>
        .error (.schemaViolation field s!"unsupported memory unit in '{raw}' (expected KiB/MiB/GiB/TiB/KB/MB/GB/TB)")

def parseDurationSec (field raw : String) : Except DecodeError Nat :=
  let t := trimStr raw
  if t.isEmpty || hasForbiddenControl t false then
    .error (.schemaViolation field "duration must be a positive integer with unit (s, m, or h)")
  else
    let (digits, unitChars) := splitLeadingDigits t.toList
    match parsePositiveDigits digits with
    | none =>
      .error (.schemaViolation field s!"invalid duration magnitude: {raw}")
    | some n =>
      let secRes : Except DecodeError Nat :=
        match String.ofList unitChars with
        | "s" => .ok n
        | "m" => .ok (n * 60)
        | "h" => .ok (n * 3600)
        | _ =>
          .error (.schemaViolation field s!"unsupported duration unit in '{raw}' (expected s, m, or h)")
      match secRes with
      | .error err => .error err
      | .ok sec =>
        if sec * 1000 > maxDurationMs then
          .error (.schemaViolation field s!"duration '{raw}' exceeds maximum supported bound ({maxDurationMs}ms)")
        else
          .ok sec

def defaultAutoFixBudgets : AutoFixBudgets :=
  { review := 0, verify := 3, lint := 3, document := 3 }

def defaultNoSurfaceFastPath : NoSurfaceFastPathSpec :=
  { enabled := false, allowPaths := [], requireReason := false }

def maxAutoFixBudget : Nat := 20
def maxFastPathAllowPaths : Nat := 64

def yamlFindEntry (entries : List (String × YamlValue)) (key : String) : Option YamlValue :=
  (entries.find? (fun p => p.1 == key)).map Prod.snd

def checkYamlAllowedKeys
    (entries : List (String × YamlValue))
    (allowed : List String)
    (classifyUnknown : String → YamlValue → DecodeError) : Except DecodeError Unit :=
  allExcept
    (fun (k, v) =>
      if allowed.contains k then .ok ()
      else .error (classifyUnknown k v))
    entries

def decodeYamlOptionalBool (entries : List (String × YamlValue)) (key field : String) (defaultVal : Bool) :
    Except DecodeError Bool :=
  match yamlFindEntry entries key with
  | none | some .null => .ok defaultVal
  | some (.bool b) => .ok b
  | some _ => .error (.schemaViolation field s!"expected boolean for '{field}'")

def decodeYamlOptionalNonEmptyString (entries : List (String × YamlValue)) (key field : String)
    (allowNewlineTab : Bool) : Except DecodeError (Option String) :=
  match yamlFindEntry entries key with
  | none | some .null => .ok none
  | some (.str s) =>
    let t := trimStr s
    if t.isEmpty then
      .error (.emptyValue field)
    else if hasForbiddenControl t allowNewlineTab then
      .error (.controlCharacters field)
    else
      .ok (some t)
  | some _ => .error (.schemaViolation field s!"expected string for '{field}'")

def decodeYamlOptionalNat (entries : List (String × YamlValue)) (key field : String) :
    Except DecodeError (Option Nat) :=
  match yamlFindEntry entries key with
  | none | some .null => .ok none
  | some (.int (Int.ofNat n)) => .ok (some n)
  | some _ => .error (.schemaViolation field s!"expected non-negative integer for '{field}'")

def decodeYamlStringSeq (field : String) (v : YamlValue) (allowNewlineTab : Bool) :
    Except DecodeError (List String) :=
  match v with
  | .null => .ok []
  | .seq items =>
    mapExcept
      (fun item =>
        match item with
        | .str s =>
          let t := trimStr s
          if t.isEmpty then .error (.emptyValue field)
          else if hasForbiddenControl t allowNewlineTab then .error (.controlCharacters field)
          else .ok t
        | _ => .error (.schemaViolation field s!"expected string entry in '{field}'"))
      items
  | _ => .error (.schemaViolation field s!"expected sequence of strings for '{field}'")

def decodeYamlOptionalStringSeq (entries : List (String × YamlValue)) (key field : String)
    (allowNewlineTab : Bool) : Except DecodeError (List String) :=
  match yamlFindEntry entries key with
  | none => .ok []
  | some v => decodeYamlStringSeq field v allowNewlineTab

def decodeYamlAutoFixBudgetField (entries : List (String × YamlValue)) (key field : String)
    (defaultVal : Nat) : Except DecodeError Nat :=
  match decodeYamlOptionalNat entries key field with
  | .error err => .error err
  | .ok none => .ok defaultVal
  | .ok (some n) =>
    if n <= maxAutoFixBudget then .ok n
    else .error (.schemaViolation field s!"auto_fix budget for '{field}' exceeds cap {maxAutoFixBudget}: {n}")

def classifyRepoUnknownKey (prefixPath key : String) (val : YamlValue) : DecodeError :=
  let fullKey := if prefixPath.isEmpty then key else prefixPath ++ "." ++ key
  if fullKey == "test" then
    .unknownConfigKey "test"
      "legacy v1 'test.*' key is removed in vandv; run 'vandv migrate config' to migrate to 'verify.*'"
  else if fullKey == "commands.test" then
    .unknownConfigKey "commands.test"
      "legacy v1 'commands.test' key is removed in vandv; run 'vandv migrate config' to rename it to 'commands.verify'"
  else if fullKey == "auto_fix.test" then
    .unknownConfigKey "auto_fix.test"
      "legacy v1 'auto_fix.test' key is removed in vandv; run 'vandv migrate config' to rename it to 'auto_fix.verify'"
  else if fullKey == "auto_fix.ci" then
    .unknownConfigKey "auto_fix.ci"
      "retired key 'auto_fix.ci' is removed in vandv (blocking forge CI always parks fail-closed as forgeCIBlocking); run 'vandv migrate config' to remove it"
  else if fullKey == "lint.covered_by_test" then
    .unknownConfigKey "lint.covered_by_test"
      "legacy v1 'lint.covered_by_test' key is removed in vandv; run 'vandv migrate config' to rename it to 'lint.covered_by_verify'"
  else if fullKey == "heavy_steps.test" then
    .unknownConfigKey "heavy_steps.test"
      "legacy v1 'heavy_steps.test' key is removed in vandv; run 'vandv migrate config' to rename it to 'heavy_steps.verify'"
  else if fullKey == "build_outputs" then
    .unknownConfigKey "build_outputs"
      "legacy v1 'build_outputs' (buildseed) is retired in vandv; run 'vandv migrate config' or move caching into 'commands.prepare'"
  else if key == "daemon" || strStartsWith key "daemon" || key == "ipc" || strStartsWith key "ipc" then
    .unknownConfigKey fullKey
      s!"legacy v1 daemon/IPC key '{fullKey}' is retired in zero-daemon vandv; run 'vandv migrate config' to remove it"
  else if fullKey == "ci" then
    match val with
    | .map ciEntries =>
      match yamlFindEntry ciEntries "release_after_checks_pass" with
      | some _ =>
        .unknownConfigKey "ci.release_after_checks_pass"
          "legacy v1 'ci.release_after_checks_pass' is retired because vandv always exits cleanly at checks-passed; run 'vandv migrate config'"
      | none =>
        .unknownConfigKey "ci"
          "legacy v1 'ci.*' configuration is retired in vandv; run 'vandv migrate config'"
    | _ =>
      .unknownConfigKey "ci"
        "legacy v1 'ci.*' configuration is retired in vandv; run 'vandv migrate config'"
  else if fullKey == "jev" then
    .unknownConfigKey "jev"
      "legacy v1 'jev' key is retired in vandv; run 'vandv migrate config'"
  else
    .unknownConfigKey fullKey
      s!"unknown .vandv.yaml key '{fullKey}' rejected fail-closed; run 'vandv migrate config' if migrating from v1"

def decodeYamlCommandsSection (entries : List (String × YamlValue)) :
    Except DecodeError TrustedCommands :=
  match yamlFindEntry entries "commands" with
  | none | some .null => .ok ⟨none, none, none, none⟩
  | some (.map cmdEntries) =>
    match checkYamlAllowedKeys cmdEntries ["prepare", "verify", "lint", "format"] (classifyRepoUnknownKey "commands") with
    | .error err => .error err
    | .ok () =>
      match decodeYamlOptionalNonEmptyString cmdEntries "prepare" "commands.prepare" true with
      | .error err => .error err
      | .ok prep =>
        match decodeYamlOptionalNonEmptyString cmdEntries "verify" "commands.verify" true with
        | .error err => .error err
        | .ok ver =>
          match decodeYamlOptionalNonEmptyString cmdEntries "lint" "commands.lint" true with
          | .error err => .error err
          | .ok lnt =>
            match decodeYamlOptionalNonEmptyString cmdEntries "format" "commands.format" true with
            | .error err => .error err
            | .ok fmt => .ok ⟨prep, ver, lnt, fmt⟩
  | some _ => .error (.schemaViolation "commands" "expected YAML mapping for 'commands'")

def decodeYamlPathInstructionRule (item : YamlValue) : Except DecodeError PathInstructionRule :=
  match item with
  | .map ruleEntries =>
    match checkYamlAllowedKeys ruleEntries ["path", "instructions"] (classifyRepoUnknownKey "review.path_instructions") with
    | .error err => .error err
    | .ok () =>
      match decodeYamlOptionalNonEmptyString ruleEntries "path" "review.path_instructions.path" false with
      | .error err => .error err
      | .ok none => .error (.emptyValue "review.path_instructions.path")
      | .ok (some glob) =>
        match decodeYamlOptionalNonEmptyString ruleEntries "instructions" "review.path_instructions.instructions" true with
        | .error err => .error err
        | .ok none => .error (.emptyValue "review.path_instructions.instructions")
        | .ok (some instr) => .ok { glob := glob, instructions := instr }
  | _ => .error (.schemaViolation "review.path_instructions" "expected YAML mapping for path instruction rule")

def decodeYamlReviewSection (entries : List (String × YamlValue)) :
    Except DecodeError (Nat × List PathInstructionRule) :=
  match yamlFindEntry entries "review" with
  | none | some .null => .ok (3, [])
  | some (.map revEntries) =>
    match checkYamlAllowedKeys revEntries ["max_fix_rounds", "path_instructions"] (classifyRepoUnknownKey "review") with
    | .error err => .error err
    | .ok () =>
      match decodeYamlOptionalNat revEntries "max_fix_rounds" "review.max_fix_rounds" with
      | .error err => .error err
      | .ok rounds? =>
        let rounds := rounds?.getD 3
        match yamlFindEntry revEntries "path_instructions" with
        | none | some .null => .ok (rounds, [])
        | some (.seq rules) =>
          match mapExcept decodeYamlPathInstructionRule rules with
          | .error err => .error err
          | .ok decoded => .ok (rounds, decoded)
        | some _ => .error (.schemaViolation "review.path_instructions" "expected sequence for 'review.path_instructions'")
  | some _ => .error (.schemaViolation "review" "expected YAML mapping for 'review'")

def decodeYamlDocumentSection (entries : List (String × YamlValue)) :
    Except DecodeError (Option String) :=
  match yamlFindEntry entries "document" with
  | none | some .null => .ok none
  | some (.map docEntries) =>
    match checkYamlAllowedKeys docEntries ["instructions"] (classifyRepoUnknownKey "document") with
    | .error err => .error err
    | .ok () => decodeYamlOptionalNonEmptyString docEntries "instructions" "document.instructions" true
  | some _ => .error (.schemaViolation "document" "expected YAML mapping for 'document'")

def decodeYamlFastPathSection (verEntries : List (String × YamlValue)) :
    Except DecodeError NoSurfaceFastPathSpec :=
  match yamlFindEntry verEntries "no_surface_fast_path" with
  | none | some .null => .ok defaultNoSurfaceFastPath
  | some (.map fpEntries) =>
    match checkYamlAllowedKeys fpEntries ["mode", "allow_paths", "require_reason"]
      (classifyRepoUnknownKey "verify.no_surface_fast_path") with
    | .error err => .error err
    | .ok () =>
      match decodeYamlOptionalNonEmptyString fpEntries "mode" "verify.no_surface_fast_path.mode" false with
      | .error err => .error err
      | .ok mode? =>
        match asciiLower (mode?.getD "off") with
        | "off" =>
          let allowPresent :=
            match yamlFindEntry fpEntries "allow_paths" with
            | none | some .null => false
            | some _ => true
          let reasonPresent :=
            match yamlFindEntry fpEntries "require_reason" with
            | none | some .null => false
            | some _ => true
          if allowPresent then
            .error (.schemaViolation "verify.no_surface_fast_path.allow_paths"
              "allow_paths is only valid when mode is 'exhaustive-deterministic'")
          else if reasonPresent then
            .error (.schemaViolation "verify.no_surface_fast_path.require_reason"
              "require_reason is only valid when mode is 'exhaustive-deterministic'")
          else
            .ok defaultNoSurfaceFastPath
        | "exhaustive-deterministic" =>
          match decodeYamlOptionalStringSeq fpEntries "allow_paths" "verify.no_surface_fast_path.allow_paths" false with
          | .error err => .error err
          | .ok allowPaths =>
            if allowPaths.isEmpty then
              .error (.emptyCollection "verify.no_surface_fast_path.allow_paths")
            else if allowPaths.length > maxFastPathAllowPaths then
              .error (.tooLong "verify.no_surface_fast_path.allow_paths" allowPaths.length maxFastPathAllowPaths)
            else
              match yamlFindEntry fpEntries "require_reason" with
              | none | some .null =>
                .error (.emptyValue "verify.no_surface_fast_path.require_reason")
              | some (.bool true) =>
                .ok { enabled := true, allowPaths := allowPaths, requireReason := true }
              | some (.bool false) =>
                .error (.schemaViolation "verify.no_surface_fast_path.require_reason"
                  "require_reason cannot be false under exhaustive-deterministic mode")
              | some _ =>
                .error (.schemaViolation "verify.no_surface_fast_path.require_reason"
                  "expected boolean true for 'verify.no_surface_fast_path.require_reason'")
        | other =>
          .error (.schemaViolation "verify.no_surface_fast_path.mode"
            s!"unknown no_surface_fast_path mode: {other}")
  | some _ =>
    .error (.schemaViolation "verify.no_surface_fast_path" "expected YAML mapping for 'verify.no_surface_fast_path'")

def decodeYamlTestsAsEvidenceSection (verEntries : List (String × YamlValue)) :
    Except DecodeError TestsAsEvidencePolicy :=
  match yamlFindEntry verEntries "tests_as_evidence" with
  | none | some .null => .ok .allow
  | some (.map taeEntries) =>
    match checkYamlAllowedKeys taeEntries ["policy", "list_command", "list_timeout_sec"]
      (classifyRepoUnknownKey "verify.tests_as_evidence") with
    | .error err => .error err
    | .ok () =>
      match decodeYamlOptionalNonEmptyString taeEntries "policy" "verify.tests_as_evidence.policy" false with
      | .error err => .error err
      | .ok pol? =>
        match decodeYamlOptionalNonEmptyString taeEntries "list_command" "verify.tests_as_evidence.list_command" true with
        | .error err => .error err
        | .ok listCmd? =>
          match decodeYamlOptionalNat taeEntries "list_timeout_sec" "verify.tests_as_evidence.list_timeout_sec" with
          | .error err => .error err
          | .ok timeout? =>
            match timeout? with
            | some 0 =>
              .error (.schemaViolation "verify.tests_as_evidence.list_timeout_sec"
                "list_timeout_sec must be positive")
            | _ =>
              match asciiLower (pol?.getD "allow") with
              | "allow" =>
                if listCmd?.isSome || timeout?.isSome then
                  .error (.schemaViolation "verify.tests_as_evidence"
                    "list_command and list_timeout_sec are only valid when policy is 'forbid'")
                else
                  .ok .allow
              | "forbid" => .ok (.forbid listCmd? timeout?)
              | other =>
                .error (.schemaViolation "verify.tests_as_evidence.policy"
                  s!"unknown tests_as_evidence policy: {other}")
  | some _ =>
    .error (.schemaViolation "verify.tests_as_evidence" "expected YAML mapping for 'verify.tests_as_evidence'")

structure DecodedVerifySection where
  instructions : Option String
  maxFixRounds : Nat
  noSurface : NoSurfacePolicy
  noSurfaceFastPath : NoSurfaceFastPathSpec
  openClaims : OpenClaimsPolicy
  allowApproveOverFailure : Bool
  testsAsEvidence : TestsAsEvidencePolicy
  deriving @[expose] Repr, @[expose] DecidableEq

def defaultDecodedVerifySection : DecodedVerifySection :=
  { instructions := none
    maxFixRounds := 3
    noSurface := .park
    noSurfaceFastPath := defaultNoSurfaceFastPath
    openClaims := .allow
    allowApproveOverFailure := false
    testsAsEvidence := .allow }

def decodeYamlVerifySection (entries : List (String × YamlValue)) :
    Except DecodeError DecodedVerifySection :=
  match yamlFindEntry entries "verify" with
  | none | some .null => .ok defaultDecodedVerifySection
  | some (.map verEntries) =>
    match checkYamlAllowedKeys verEntries
      ["instructions", "max_fix_rounds", "no_surface", "no_surface_fast_path",
       "open_claims", "allow_approve_over_failure", "tests_as_evidence"]
      (classifyRepoUnknownKey "verify") with
    | .error err => .error err
    | .ok () =>
      match decodeYamlOptionalNonEmptyString verEntries "instructions" "verify.instructions" true with
      | .error err => .error err
      | .ok instr? =>
        match decodeYamlOptionalNat verEntries "max_fix_rounds" "verify.max_fix_rounds" with
        | .error err => .error err
        | .ok rounds? =>
          match decodeYamlOptionalNonEmptyString verEntries "no_surface" "verify.no_surface" false with
          | .error err => .error err
          | .ok noSurfRaw? =>
            let noSurfRes : Except DecodeError NoSurfacePolicy :=
              match asciiLower (noSurfRaw?.getD "park") with
              | "park" => .ok .park
              | "proceed" => .ok .proceed
              | other => .error (.schemaViolation "verify.no_surface" s!"unknown policy: {other}")
            match noSurfRes with
            | .error err => .error err
            | .ok noSurf =>
              match decodeYamlFastPathSection verEntries with
              | .error err => .error err
              | .ok fastPath =>
                match decodeYamlOptionalNonEmptyString verEntries "open_claims" "verify.open_claims" false with
                | .error err => .error err
                | .ok openRaw? =>
                  let openRes : Except DecodeError OpenClaimsPolicy :=
                    match asciiLower (openRaw?.getD "allow") with
                    | "allow" => .ok .allow
                    | "park" => .ok .park
                    | other => .error (.schemaViolation "verify.open_claims" s!"unknown policy: {other}")
                  match openRes with
                  | .error err => .error err
                  | .ok openPol =>
                    match decodeYamlOptionalBool verEntries "allow_approve_over_failure"
                      "verify.allow_approve_over_failure" false with
                    | .error err => .error err
                    | .ok allowApprove =>
                      match decodeYamlTestsAsEvidenceSection verEntries with
                      | .error err => .error err
                      | .ok tae =>
                        .ok
                          { instructions := instr?
                            maxFixRounds := rounds?.getD 3
                            noSurface := noSurf
                            noSurfaceFastPath := fastPath
                            openClaims := openPol
                            allowApproveOverFailure := allowApprove
                            testsAsEvidence := tae }
  | some _ => .error (.schemaViolation "verify" "expected YAML mapping for 'verify'")

def decodeYamlLintSection (entries : List (String × YamlValue)) : Except DecodeError Bool :=
  match yamlFindEntry entries "lint" with
  | none | some .null => .ok false
  | some (.map lintEntries) =>
    match checkYamlAllowedKeys lintEntries ["covered_by_verify"] (classifyRepoUnknownKey "lint") with
    | .error err => .error err
    | .ok () => decodeYamlOptionalBool lintEntries "covered_by_verify" "lint.covered_by_verify" false
  | some _ => .error (.schemaViolation "lint" "expected YAML mapping for 'lint'")

structure DecodedPrSection where
  templatePath : Option String
  baseBranchOverride : Option String
  publishIntent : Bool
  minimalAppendix : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

def defaultDecodedPrSection : DecodedPrSection :=
  { templatePath := none
    baseBranchOverride := none
    publishIntent := true
    minimalAppendix := false }

def decodeYamlPrSection (entries : List (String × YamlValue)) (prTemplateRegularBlob : Bool) :
    Except DecodeError DecodedPrSection :=
  match yamlFindEntry entries "pr" with
  | none | some .null => .ok defaultDecodedPrSection
  | some (.map prEntries) =>
    match checkYamlAllowedKeys prEntries ["template", "base_branch", "publish_intent", "appendix"]
      (classifyRepoUnknownKey "pr") with
    | .error err => .error err
    | .ok () =>
      match decodeYamlOptionalNonEmptyString prEntries "template" "pr.template" false with
      | .error err => .error err
      | .ok tpl? =>
        let tplChecked : Except DecodeError (Option String) :=
          match tpl? with
          | none => .ok none
          | some p =>
            if !prTemplateRegularBlob then
              .error (.invalidBlobPath s!"pr.template '{p}' is not a verified regular blob on the trusted default branch")
            else
              .ok (some p)
        match tplChecked with
        | .error err => .error err
        | .ok validTpl? =>
          match decodeYamlOptionalNonEmptyString prEntries "base_branch" "pr.base_branch" false with
          | .error err => .error err
          | .ok base? =>
            match decodeYamlOptionalBool prEntries "publish_intent" "pr.publish_intent" true with
            | .error err => .error err
            | .ok pubIntent =>
              match decodeYamlOptionalNonEmptyString prEntries "appendix" "pr.appendix" false with
              | .error err => .error err
              | .ok app? =>
                match asciiLower (app?.getD "full") with
                | "full" =>
                  .ok { templatePath := validTpl?, baseBranchOverride := base?, publishIntent := pubIntent, minimalAppendix := false }
                | "minimal" =>
                  .ok { templatePath := validTpl?, baseBranchOverride := base?, publishIntent := pubIntent, minimalAppendix := true }
                | other =>
                  .error (.schemaViolation "pr.appendix" s!"unknown pr.appendix mode: {other}")
  | some _ => .error (.schemaViolation "pr" "expected YAML mapping for 'pr'")

def decodeYamlRebaseSection (entries : List (String × YamlValue))
    (classifyUnknown : String → YamlValue → DecodeError) :
    Except DecodeError RebaseStrategy :=
  match yamlFindEntry entries "rebase" with
  | none | some .null => .ok .rebase
  | some (.map rebEntries) =>
    match checkYamlAllowedKeys rebEntries ["strategy"] classifyUnknown with
    | .error err => .error err
    | .ok () =>
      match decodeYamlOptionalNonEmptyString rebEntries "strategy" "rebase.strategy" false with
      | .error err => .error err
      | .ok strat? =>
        match asciiLower (strat?.getD "rebase") with
        | "rebase" => .ok .rebase
        | "merge" => .ok .merge
        | other => .error (.schemaViolation "rebase.strategy" s!"unrecognized strategy: {other}")
  | some _ => .error (.schemaViolation "rebase" "expected YAML mapping for 'rebase'")

def decodeYamlAutoFixSection (entries : List (String × YamlValue))
    (classifyUnknown : String → YamlValue → DecodeError) : Except DecodeError AutoFixBudgets :=
  match yamlFindEntry entries "auto_fix" with
  | none | some .null => .ok defaultAutoFixBudgets
  | some (.map afEntries) =>
    match checkYamlAllowedKeys afEntries ["review", "verify", "lint", "document"] classifyUnknown with
    | .error err => .error err
    | .ok () =>
      match decodeYamlAutoFixBudgetField afEntries "review" "auto_fix.review" 0 with
      | .error err => .error err
      | .ok rev =>
        match decodeYamlAutoFixBudgetField afEntries "verify" "auto_fix.verify" 3 with
        | .error err => .error err
        | .ok ver =>
          match decodeYamlAutoFixBudgetField afEntries "lint" "auto_fix.lint" 3 with
          | .error err => .error err
          | .ok lnt =>
            match decodeYamlAutoFixBudgetField afEntries "document" "auto_fix.document" 3 with
            | .error err => .error err
            | .ok doc =>
              .ok { review := rev, verify := ver, lint := lnt, document := doc }
  | some _ => .error (.schemaViolation "auto_fix" "expected YAML mapping for 'auto_fix'")

def decodeYamlHeavyStepEntry (pair : String × YamlValue) : Except DecodeError HeavyStepSpec :=
  let (rawName, val) := pair
  let stepName := trimStr rawName
  if stepName == "test" then
    .error (classifyRepoUnknownKey "heavy_steps" "test" val)
  else if !isStrictToken stepName maxIdentifierBytes then
    .error (.invalidIdentifier "heavy_steps" s!"invalid heavy step name: {rawName}")
  else
    match val with
    | .map stepEntries =>
      match checkYamlAllowedKeys stepEntries ["memory", "limit", "timeout"]
        (classifyRepoUnknownKey ("heavy_steps." ++ stepName)) with
      | .error err => .error err
      | .ok () =>
        match decodeYamlOptionalNonEmptyString stepEntries "memory" ("heavy_steps." ++ stepName ++ ".memory") false with
        | .error err => .error err
        | .ok none => .error (.emptyValue ("heavy_steps." ++ stepName ++ ".memory"))
        | .ok (some memRaw) =>
          match parseMemoryMiB ("heavy_steps." ++ stepName ++ ".memory") memRaw with
          | .error err => .error err
          | .ok memMiB =>
            let limField := "heavy_steps." ++ stepName ++ ".limit"
            match decodeYamlOptionalNonEmptyString stepEntries "limit" limField false with
            | .error err => .error err
            | .ok none => .error (.emptyValue limField)
            | .ok (some limRaw) =>
              if limRaw.utf8ByteSize > maxHeavyStepLimitBytes then
                .error (.tooLong limField limRaw.utf8ByteSize maxHeavyStepLimitBytes)
              else
                let toField := "heavy_steps." ++ stepName ++ ".timeout"
                match decodeYamlOptionalNonEmptyString stepEntries "timeout" toField false with
                | .error err => .error err
                | .ok none =>
                  .ok { stepName := stepName, estimatedMemMiB := memMiB, limit := some limRaw, timeoutMs := none }
                | .ok (some toRaw) =>
                  match parseDurationSec toField toRaw with
                  | .error err => .error err
                  | .ok toSec =>
                    .ok
                      { stepName := stepName
                        estimatedMemMiB := memMiB
                        limit := some limRaw
                        timeoutMs := some (toSec * 1000) }
    | _ => .error (.schemaViolation ("heavy_steps." ++ stepName) "expected YAML mapping for heavy step entry")

def decodeYamlHeavyStepsSection (entries : List (String × YamlValue)) :
    Except DecodeError ShellResourceHints :=
  match yamlFindEntry entries "heavy_steps" with
  | none | some .null => .ok { heavySteps := [] }
  | some (.map hsEntries) =>
    match mapExcept decodeYamlHeavyStepEntry hsEntries with
    | .error err => .error err
    | .ok steps =>
      let stepNames := steps.map (·.stepName)
      if stepNames.eraseDups.length != stepNames.length then
        .error (.duplicateIdentifier "heavy_steps" "duplicate heavy step name after trimming")
      else
        .ok { heavySteps := steps }
  | some _ => .error (.schemaViolation "heavy_steps" "expected YAML mapping for 'heavy_steps'")

structure RepoConfigTrustContext where
  fromTrustedDefaultBranch : Bool
  repo : RepoId
  trustedDefaultBranch : String
  trustedCommitSha : CommitSha
  configDigest : PolicyDigest
  prTemplateRegularBlob : Bool := false
  deriving DecidableEq

structure DecodedRepoConfig where
  policy : TrustedPolicySnapshot
  resourceHints : ShellResourceHints
  verifyInstructions : Option String
  documentInstructions : Option String
  deriving DecidableEq

def repoConfigAllowedTopKeys : List String :=
  [ "allow_repo_commands",
    "disable_project_settings",
    "no_ci",
    "ignore_patterns",
    "protected_paths",
    "commands",
    "review",
    "document",
    "verify",
    "lint",
    "pr",
    "rebase",
    "auto_fix",
    "heavy_steps",
    "chronic_churn_threshold" ]

def decodeRepoConfigEntries (ctx : RepoConfigTrustContext) (entries : List (String × YamlValue)) :
    Except DecodeError DecodedRepoConfig :=
  match checkYamlAllowedKeys entries repoConfigAllowedTopKeys (classifyRepoUnknownKey "") with
  | .error err => .error err
  | .ok () =>
    match decodeYamlOptionalBool entries "allow_repo_commands" "allow_repo_commands" false with
    | .error err => .error err
    | .ok allowCmds =>
      match decodeYamlOptionalBool entries "disable_project_settings" "disable_project_settings" false with
      | .error err => .error err
      | .ok disProj =>
        match decodeYamlOptionalBool entries "no_ci" "no_ci" false with
        | .error err => .error err
        | .ok noCi =>
          match decodeYamlOptionalStringSeq entries "ignore_patterns" "ignore_patterns" false with
          | .error err => .error err
          | .ok ignores =>
            match decodeYamlOptionalStringSeq entries "protected_paths" "protected_paths" false with
            | .error err => .error err
            | .ok protPaths =>
              match decodeYamlCommandsSection entries with
              | .error err => .error err
              | .ok cmds =>
                match decodeYamlReviewSection entries with
                | .error err => .error err
                | .ok (revRounds, pathInstrs) =>
                  match decodeYamlDocumentSection entries with
                  | .error err => .error err
                  | .ok docInstr =>
                    match decodeYamlVerifySection entries with
                    | .error err => .error err
                    | .ok ver =>
                      match decodeYamlLintSection entries with
                      | .error err => .error err
                      | .ok lintCov =>
                        match decodeYamlPrSection entries ctx.prTemplateRegularBlob with
                        | .error err => .error err
                        | .ok pr =>
                          match decodeYamlRebaseSection entries (classifyRepoUnknownKey "rebase") with
                          | .error err => .error err
                          | .ok rebStrat =>
                            match decodeYamlAutoFixSection entries (classifyRepoUnknownKey "auto_fix") with
                            | .error err => .error err
                            | .ok afBudgets =>
                              match decodeYamlHeavyStepsSection entries with
                              | .error err => .error err
                              | .ok hints =>
                                match decodeYamlOptionalNat entries "chronic_churn_threshold" "chronic_churn_threshold" with
                                | .error err => .error err
                                | .ok thresh? =>
                                  let threshold := thresh?.getD defaultChronicChurnThreshold
                                  match TrustedPolicySnapshot.construct
                                    ctx.fromTrustedDefaultBranch
                                    ctx.repo
                                    ctx.trustedDefaultBranch
                                    ctx.trustedCommitSha
                                    ctx.configDigest
                                    allowCmds
                                    cmds
                                    ver.testsAsEvidence
                                    ver.noSurface
                                    ver.noSurfaceFastPath
                                    ver.openClaims
                                    ver.allowApproveOverFailure
                                    revRounds
                                    ver.maxFixRounds
                                    ignores
                                    pathInstrs
                                    lintCov
                                    pr.templatePath
                                    pr.baseBranchOverride
                                    pr.publishIntent
                                    pr.minimalAppendix
                                    protPaths
                                    noCi
                                    disProj
                                    rebStrat
                                    afBudgets
                                    threshold with
                                  | .error err => .error err
                                  | .ok policy =>
                                    .ok
                                      { policy := policy
                                        resourceHints := hints
                                        verifyInstructions := ver.instructions
                                        documentInstructions := docInstr }

def decodeRepoConfigYaml (ctx : RepoConfigTrustContext) (payload : BoundaryPayload) :
    Except DecodeError DecodedRepoConfig :=
  match payload with
  | .unreadable detail => .error (.unreadablePayload "repo_config" detail)
  | .content raw =>
    if !ctx.fromTrustedDefaultBranch then
      .error .untrustedPolicySource
    else
      match parseYaml raw with
      | .error err => .error (.schemaViolation "repo_config" err.format)
      | .ok .null => decodeRepoConfigEntries ctx []
      | .ok (.map entries) => decodeRepoConfigEntries ctx entries
      | .ok _ => .error (.schemaViolation "repo_config" "top-level .vandv.yaml must be a YAML mapping")

inductive HarnessKind where
  | auto
  | antigravity
  deriving @[expose] Repr, @[expose] DecidableEq

structure HarnessConfig where
  model : Option String
  effort : Option String
  pathOverride : Option String
  argsOverride : List String
  deriving @[expose] Repr, @[expose] DecidableEq

structure HeavyWorkConfig where
  memoryReserveMiB : Option Nat
  defaultTimeoutSec : Option Nat
  deriving @[expose] Repr, @[expose] DecidableEq

structure GlobalConfig where
  harness : HarnessKind
  antigravity : HarnessConfig
  publishIntent : Bool
  heavyWork : HeavyWorkConfig
  githubDraftPullRequests : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

def defaultGlobalConfig : GlobalConfig :=
  { harness := .auto
    antigravity := { model := none, effort := none, pathOverride := none, argsOverride := [] }
    publishIntent := true
    heavyWork := { memoryReserveMiB := none, defaultTimeoutSec := none }
    githubDraftPullRequests := false }

def classifyGlobalUnknownKey (prefixPath key : String) (val : YamlValue) : DecodeError :=
  let fullKey := if prefixPath.isEmpty then key else prefixPath ++ "." ++ key
  if key == "daemon" || strStartsWith key "daemon" || key == "ipc" || strStartsWith key "ipc" then
    .unknownConfigKey fullKey
      s!"retired daemon/IPC key '{fullKey}' is forbidden in zero-daemon vandv; remove it or run 'vandv migrate config'"
  else if fullKey == "jev" then
    .unknownConfigKey "jev"
      "retired 'jev' configuration is forbidden in vandv; remove it or run 'vandv migrate config'"
  else if fullKey == "log_level" then
    .unknownConfigKey "log_level"
      "retired global key 'log_level' is removed in vandv; remove it or run 'vandv migrate config'"
  else if fullKey == "auto_fix" || fullKey == "review" || fullKey == "verify" || fullKey == "rebase" then
    .unknownConfigKey fullKey
      s!"retired global policy-overlap key '{fullKey}' is removed in vandv; configure '{fullKey}' in trusted default-branch .vandv.yaml or run 'vandv migrate config'"
  else if fullKey == "ci" then
    match val with
    | .map ciEntries =>
      match yamlFindEntry ciEntries "release_after_checks_pass" with
      | some _ =>
        .unknownConfigKey "ci.release_after_checks_pass"
          "retired 'ci.release_after_checks_pass' is forbidden in vandv (exiting at checks-passed is always active)"
      | none =>
        .unknownConfigKey "ci"
          "retired v1 'ci.*' global configuration is forbidden in vandv; run 'vandv migrate config'"
    | _ =>
      .unknownConfigKey "ci"
        "retired v1 'ci.*' global configuration is forbidden in vandv; run 'vandv migrate config'"
  else if fullKey == "test" || fullKey == "auto_fix.test" then
    .unknownConfigKey fullKey
      s!"legacy v1 '{fullKey}' key is removed in vandv; run 'vandv migrate config' to migrate to 'verify'"
  else if fullKey == "build_outputs" || fullKey == "update" || fullKey == "eval" ||
          fullKey == "quota_routing" || fullKey == "acpx_path" || fullKey == "acp_registry_overrides" ||
          fullKey == "forgejo_axi_path" || fullKey == "forge_profiles" || fullKey == "provider_plugins" ||
          fullKey == "gate_reconcile_interval" || fullKey == "gate_reconcile_timeout" || fullKey == "ci_timeout" then
    .unknownConfigKey fullKey
      s!"retired v1 global key '{fullKey}' is forbidden in vandv; run 'vandv migrate config'"
  else if fullKey == "intent.enabled" || fullKey == "intent.threshold" ||
          fullKey == "intent.slack_days" || fullKey == "intent.disabled_readers" then
    .unknownConfigKey fullKey
      s!"retired transcript-intent key '{fullKey}' is forbidden in vandv; only 'intent.publish_intent' is supported"
  else if fullKey == "agent_config.antigravity.quota_provider" then
    .unknownConfigKey fullKey
      "retired 'quota_provider' key is forbidden in vandv"
  else
    .unknownConfigKey fullKey
      s!"unknown global config key '{fullKey}' rejected fail-closed"

def globalConfigAllowedTopKeys : List String :=
  [ "agent",
    "agent_config",
    "agent_path_override",
    "agent_args_override",
    "intent",
    "heavy_work",
    "providers" ]

def decodeGlobalHarnessKind (entries : List (String × YamlValue)) : Except DecodeError HarnessKind :=
  match decodeYamlOptionalNonEmptyString entries "agent" "agent" false with
  | .error err => .error err
  | .ok none => .ok .auto
  | .ok (some s) =>
    match asciiLower s with
    | "auto" => .ok .auto
    | "antigravity" => .ok .antigravity
    | other =>
      .error (.schemaViolation "agent"
        s!"unsupported or retired harness '{other}' (expected 'auto' or 'antigravity')")

def decodeGlobalAgentConfig (entries : List (String × YamlValue)) :
    Except DecodeError (Option String × Option String) :=
  match yamlFindEntry entries "agent_config" with
  | none | some .null => .ok (none, none)
  | some (.map acEntries) =>
    match checkYamlAllowedKeys acEntries ["antigravity"] (classifyGlobalUnknownKey "agent_config") with
    | .error err => .error err
    | .ok () =>
      match yamlFindEntry acEntries "antigravity" with
      | none | some .null => .ok (none, none)
      | some (.map agEntries) =>
        match checkYamlAllowedKeys agEntries ["model", "effort"]
          (classifyGlobalUnknownKey "agent_config.antigravity") with
        | .error err => .error err
        | .ok () =>
          match decodeYamlOptionalNonEmptyString agEntries "model" "agent_config.antigravity.model" false with
          | .error err => .error err
          | .ok model? =>
            match decodeYamlOptionalNonEmptyString agEntries "effort" "agent_config.antigravity.effort" false with
            | .error err => .error err
            | .ok effort? => .ok (model?, effort?)
      | some _ => .error (.schemaViolation "agent_config.antigravity" "expected YAML mapping")
  | some _ => .error (.schemaViolation "agent_config" "expected YAML mapping for 'agent_config'")

def decodeGlobalPathOverride (entries : List (String × YamlValue)) :
    Except DecodeError (Option String) :=
  match yamlFindEntry entries "agent_path_override" with
  | none | some .null => .ok none
  | some (.map poEntries) =>
    match checkYamlAllowedKeys poEntries ["antigravity"] (classifyGlobalUnknownKey "agent_path_override") with
    | .error err => .error err
    | .ok () => decodeYamlOptionalNonEmptyString poEntries "antigravity" "agent_path_override.antigravity" false
  | some _ => .error (.schemaViolation "agent_path_override" "expected YAML mapping")

def decodeGlobalArgsOverride (entries : List (String × YamlValue)) :
    Except DecodeError (List String) :=
  match yamlFindEntry entries "agent_args_override" with
  | none | some .null => .ok []
  | some (.map aoEntries) =>
    match checkYamlAllowedKeys aoEntries ["antigravity"] (classifyGlobalUnknownKey "agent_args_override") with
    | .error err => .error err
    | .ok () => decodeYamlOptionalStringSeq aoEntries "antigravity" "agent_args_override.antigravity" false
  | some _ => .error (.schemaViolation "agent_args_override" "expected YAML mapping")

def decodeGlobalIntentSection (entries : List (String × YamlValue)) : Except DecodeError Bool :=
  match yamlFindEntry entries "intent" with
  | none | some .null => .ok true
  | some (.map intEntries) =>
    match checkYamlAllowedKeys intEntries ["publish_intent"] (classifyGlobalUnknownKey "intent") with
    | .error err => .error err
    | .ok () => decodeYamlOptionalBool intEntries "publish_intent" "intent.publish_intent" true
  | some _ => .error (.schemaViolation "intent" "expected YAML mapping for 'intent'")

def decodeGlobalHeavyWorkSection (entries : List (String × YamlValue)) :
    Except DecodeError HeavyWorkConfig :=
  match yamlFindEntry entries "heavy_work" with
  | none | some .null => .ok { memoryReserveMiB := none, defaultTimeoutSec := none }
  | some (.map hwEntries) =>
    match checkYamlAllowedKeys hwEntries ["memory_reserve", "default_timeout"]
      (classifyGlobalUnknownKey "heavy_work") with
    | .error err => .error err
    | .ok () =>
      match decodeYamlOptionalNonEmptyString hwEntries "memory_reserve" "heavy_work.memory_reserve" false with
      | .error err => .error err
      | .ok memRaw? =>
        let memRes : Except DecodeError (Option Nat) :=
          match memRaw? with
          | none => .ok none
          | some r =>
            match parseMemoryMiB "heavy_work.memory_reserve" r with
            | .error err => .error err
            | .ok m => .ok (some m)
        match memRes with
        | .error err => .error err
        | .ok memMiB? =>
          match decodeYamlOptionalNonEmptyString hwEntries "default_timeout" "heavy_work.default_timeout" false with
          | .error err => .error err
          | .ok toRaw? =>
            let toRes : Except DecodeError (Option Nat) :=
              match toRaw? with
              | none => .ok none
              | some r =>
                match parseDurationSec "heavy_work.default_timeout" r with
                | .error err => .error err
                | .ok s => .ok (some s)
            match toRes with
            | .error err => .error err
            | .ok toSec? => .ok { memoryReserveMiB := memMiB?, defaultTimeoutSec := toSec? }
  | some _ => .error (.schemaViolation "heavy_work" "expected YAML mapping for 'heavy_work'")

def decodeGlobalProvidersSection (entries : List (String × YamlValue)) : Except DecodeError Bool :=
  match yamlFindEntry entries "providers" with
  | none | some .null => .ok false
  | some (.map provEntries) =>
    match checkYamlAllowedKeys provEntries ["github"] (classifyGlobalUnknownKey "providers") with
    | .error err => .error err
    | .ok () =>
      match yamlFindEntry provEntries "github" with
      | none | some .null => .ok false
      | some (.map ghEntries) =>
        match checkYamlAllowedKeys ghEntries ["draft_pull_requests"]
          (classifyGlobalUnknownKey "providers.github") with
        | .error err => .error err
        | .ok () =>
          decodeYamlOptionalBool ghEntries "draft_pull_requests" "providers.github.draft_pull_requests" false
      | some _ => .error (.schemaViolation "providers.github" "expected YAML mapping for 'providers.github'")
  | some _ => .error (.schemaViolation "providers" "expected YAML mapping for 'providers'")

def decodeGlobalConfigEntries (entries : List (String × YamlValue)) :
    Except DecodeError GlobalConfig :=
  match checkYamlAllowedKeys entries globalConfigAllowedTopKeys (classifyGlobalUnknownKey "") with
  | .error err => .error err
  | .ok () =>
    match decodeGlobalHarnessKind entries with
    | .error err => .error err
    | .ok harness =>
      match decodeGlobalAgentConfig entries with
      | .error err => .error err
      | .ok (model?, effort?) =>
        match decodeGlobalPathOverride entries with
        | .error err => .error err
        | .ok pathOv? =>
          match decodeGlobalArgsOverride entries with
          | .error err => .error err
          | .ok argsOv =>
            match decodeGlobalIntentSection entries with
            | .error err => .error err
            | .ok pubIntent =>
              match decodeGlobalHeavyWorkSection entries with
              | .error err => .error err
              | .ok hw =>
                match decodeGlobalProvidersSection entries with
                | .error err => .error err
                | .ok draftPr =>
                  .ok
                    { harness := harness
                      antigravity :=
                        { model := model?
                          effort := effort?
                          pathOverride := pathOv?
                          argsOverride := argsOv }
                      publishIntent := pubIntent
                      heavyWork := hw
                      githubDraftPullRequests := draftPr }

def decodeGlobalConfigYaml (payload : BoundaryPayload) : Except DecodeError GlobalConfig :=
  match payload with
  | .unreadable detail => .error (.unreadablePayload "global_config" detail)
  | .content raw =>
    match parseYaml raw with
    | .error err => .error (.schemaViolation "global_config" err.format)
    | .ok .null => .ok defaultGlobalConfig
    | .ok (.map entries) => decodeGlobalConfigEntries entries
    | .ok _ => .error (.schemaViolation "global_config" "top-level global config must be a YAML mapping")

structure RawChangeEntry where
  changeId : String
  intent : String
  authorsAndFixers : List String
  deriving @[expose] Repr, @[expose] DecidableEq

structure RawGateEntryRequest where
  repoId : String
  changeSetId : String
  runId : String
  branch : String
  defaultBranch : String
  submittedHeadSha : String
  repoOwners : List String
  humanOnlyGovernance : Bool
  changes : List RawChangeEntry
  nestedGateContext : Bool
  closingRefs : List String := []
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeActorList (field : String) (raws : List String) : Except DecodeError (NonEmptyList ActorId) :=
  match mapExcept ActorId.parse raws with
  | .error err => .error err
  | .ok parsed =>
    match NonEmptyList.ofList? parsed.eraseDups with
    | some nel => .ok nel
    | none => .error (.emptyCollection field)

def decodeClosingRefs (raws : List String) : Except DecodeError (List String) :=
  match mapExcept
    (fun raw =>
      let t := trimStr raw
      if isStrictToken t maxTrackingRefBytes then .ok t
      else .error (.invalidIdentifier "closing_ref" s!"invalid --closes reference: {raw}"))
    raws with
  | .error err => .error err
  | .ok refs => .ok refs.eraseDups

def decodeChangeRecord (repo : RepoId) (rc : RawChangeEntry) : Except DecodeError ChangeRecord :=
  match ChangeId.parse rc.changeId with
  | .error err => .error err
  | .ok cid =>
    match NonVacuousIntent.parse rc.intent with
    | .error err => .error err
    | .ok intent =>
      match decodeActorList "change.authors_and_fixers" rc.authorsAndFixers with
      | .error err => .error err
      | .ok authors =>
        .ok { changeId := cid, repo := repo, intent := intent, authorsAndFixers := authors }

def decodeGateEntryRequest (raw : RawGateEntryRequest) : Except DecodeError GateEntryRequest :=
  if raw.nestedGateContext then
    .error .nestedGateContextForbidden
  else
    match RepoId.parse raw.repoId with
    | .error err => .error err
    | .ok repo =>
      match ChangeSetId.parse raw.changeSetId with
      | .error err => .error err
      | .ok csId =>
        match RunId.parse raw.runId with
        | .error err => .error err
        | .ok runId =>
          match BranchRef.parse raw.branch raw.defaultBranch with
          | .error err => .error err
          | .ok branch =>
            match CommitSha.parse raw.submittedHeadSha with
            | .error err => .error err
            | .ok headSha =>
              match decodeActorList "repo_owners" raw.repoOwners with
              | .error err => .error err
              | .ok owners =>
                let ownership : RepoOwnership := ⟨repo, owners, raw.humanOnlyGovernance⟩
                match decodeClosingRefs raw.closingRefs with
                | .error err => .error err
                | .ok closingRefs =>
                  match mapExcept (decodeChangeRecord repo) raw.changes with
                  | .error err => .error err
                  | .ok decodedChanges =>
                    let cids := decodedChanges.map (·.changeId)
                    if cids.eraseDups.length != cids.length then
                      .error (.duplicateIdentifier "changes" "duplicate change_id in changeset entry")
                    else
                      match NonEmptyList.ofList? decodedChanges with
                      | none => .error (.emptyCollection "changes")
                      | some nel =>
                        .ok
                          { repo := repo
                            changeSetId := csId
                            runId := runId
                            branch := branch
                            changes := nel
                            ownership := ownership
                            submittedHead := headSha
                            closingRefs := closingRefs }

structure RawGitStatusPayload where
  readable : Bool
  hasInProgressGitOp : Bool
  porcelainEntries : List String
  hasUntracked : Bool
  hasAssumeUnchangedOrSkipWorktree : Bool
  hasDirtySubmodule : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeGitCleanliness (raw : RawGitStatusPayload) : Except DecodeError WorktreeCleanliness :=
  if !raw.readable then
    .error (.unreadablePayload "git_status" "unreadable git status output cannot be treated as clean")
  else if raw.hasInProgressGitOp then
    .ok .inProgressGitOp
  else if raw.hasDirtySubmodule then
    .ok .dirtySubmodule
  else if raw.hasAssumeUnchangedOrSkipWorktree then
    .ok .assumeUnchangedOrSkipWorktree
  else if !raw.porcelainEntries.isEmpty then
    .ok .dirtyUncommitted
  else if raw.hasUntracked then
    .ok .untrackedFiles
  else
    .ok .clean

def computeTrustedReviewablePaths (policy : TrustedPolicySnapshot) (allChangedPaths : List String) : List String :=
  allChangedPaths.filter fun p =>
    !policy.ignorePatterns.any (fun pat => pathMatchesGlob pat p)

def matchPathInstructions (policy : TrustedPolicySnapshot) (allChangedPaths : List String) : List PathInstructionRule :=
  policy.pathInstructions.filter fun rule =>
    allChangedPaths.any (fun p => pathMatchesGlob rule.glob p)

def matchProtectedPaths (policy : TrustedPolicySnapshot) (modifiedPaths : List String) : List String :=
  (modifiedPaths.filter fun p =>
    policy.protectedPaths.any (fun pat => pathMatchesGlob pat p)).eraseDups

def noSurfaceFastPathQualifies (policy : TrustedPolicySnapshot) (allChangedPaths : List String) : Bool :=
  policy.noSurfaceFastPath.enabled &&
  !allChangedPaths.isEmpty &&
  !policy.noSurfaceFastPath.allowPaths.isEmpty &&
  allChangedPaths.all fun p =>
    policy.noSurfaceFastPath.allowPaths.any (fun pat => pathMatchesGlob pat p)

structure RawPrePushSafetyFacts where
  proposedHeadSha : String
  expectedRemoteHeadSha : Option String
  isAncestorOfTarget : Bool
  hasIdenticalTreePreserved : Bool
  isExactSubmittedOrLastPushedHead : Bool
  archiveRef : String
  gitStatus : RawGitStatusPayload
  deriving @[expose] Repr, @[expose] DecidableEq

def isAcceptedSubmittedOrLastPushedHead
    (proposedHead : CommitSha)
    (expectedRemoteHead : Option CommitSha)
    (acceptedSubmittedHeads : List CommitSha)
    (lastPushedHead : Option CommitSha) : Bool :=
  match expectedRemoteHead with
  | none => acceptedSubmittedHeads.contains proposedHead || lastPushedHead == some proposedHead
  | some remoteHead => acceptedSubmittedHeads.contains remoteHead || lastPushedHead == some remoteHead

def decodePrePushSafetyPlan (raw : RawPrePushSafetyFacts) : Except DecodeError PrePushSafetyPlan :=
  match CommitSha.parse raw.proposedHeadSha with
  | .error err => .error err
  | .ok proposed =>
    let expectedRes : Except DecodeError (Option CommitSha) :=
      match raw.expectedRemoteHeadSha with
      | none => .ok none
      | some s =>
        match CommitSha.parse s with
        | .error err => .error err
        | .ok sha => .ok (some sha)
    match expectedRes with
    | .error err => .error err
    | .ok expected =>
      match decodeGitCleanliness raw.gitStatus with
      | .error err => .error err
      | .ok cleanliness =>
        let containment : Option ContainmentEvidence :=
          if raw.isAncestorOfTarget then some .ancestorOfTarget
          else if raw.hasIdenticalTreePreserved then some .identicalTreePreserved
          else if raw.isExactSubmittedOrLastPushedHead then some .exactSubmittedOrLastPushedHead
          else none
        PrePushSafetyPlan.construct
          proposed
          expected
          containment
          raw.archiveRef
          cleanliness

structure RawPreEntryContainmentFacts where
  submittedHeadSha : String
  remoteHeadSha : Option String
  remoteIsAncestorOfSubmitted : Bool
  remoteIsAncestorOfDefaultBase : Bool
  hasIdenticalTree : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

def decodePreEntryContainment (raw : RawPreEntryContainmentFacts) :
    Except DecodeError PreEntryContainmentVerdict :=
  match CommitSha.parse raw.submittedHeadSha with
  | .error err => .error err
  | .ok submitted =>
    match raw.remoteHeadSha with
    | none => .ok (.contained .noRemoteBranch)
    | some remoteRaw =>
      match CommitSha.parse remoteRaw with
      | .error err => .error err
      | .ok remote =>
        if remote == submitted then
          .ok (.contained .exactMatch)
        else if raw.remoteIsAncestorOfSubmitted then
          .ok (.contained .remoteAncestorOfSubmitted)
        else if raw.remoteIsAncestorOfDefaultBase then
          .ok (.contained .remoteAncestorOfDefaultBase)
        else if raw.hasIdenticalTree then
          .ok (.contained .identicalTree)
        else
          .ok (.diverged submitted remote)

def decodePrePushSafetyPlanForRun
    (proposedHead : CommitSha)
    (expectedRemoteHead : Option CommitSha)
    (acceptedSubmittedHeads : List CommitSha)
    (lastPushedHead : Option CommitSha)
    (isAncestorOfTarget : Bool)
    (hasIdenticalTreePreserved : Bool)
    (archiveRef : String)
    (gitStatus : RawGitStatusPayload) : Except DecodeError PrePushSafetyPlan :=
  match decodeGitCleanliness gitStatus with
  | .error err => .error err
  | .ok cleanliness =>
    let containment : Option ContainmentEvidence :=
      if isAncestorOfTarget then some .ancestorOfTarget
      else if hasIdenticalTreePreserved then some .identicalTreePreserved
      else if isAcceptedSubmittedOrLastPushedHead proposedHead expectedRemoteHead acceptedSubmittedHeads lastPushedHead then
        some .exactSubmittedOrLastPushedHead
      else none
    PrePushSafetyPlan.construct
      proposedHead
      expectedRemoteHead
      containment
      archiveRef
      cleanliness

structure RawNeutralizationEnvProbe where
  disableProjectSettings : Bool
  turnKind : AgentTurnKind
  hasIsolatedEmptyCwd : Bool
  cwdInsideTargetRepo : Bool
  ancestorEntries : List String
  usesCheckoutOverlay : Bool
  isResumedSession : Bool
  hasNonAllowlistedFlag : Bool
  targetWorktreeRel : String
  allowlistedFlags : List String
  deriving DecidableEq

def decodeAgentNeutralizationProbe (raw : RawNeutralizationEnvProbe) :
    Except DecodeError NeutralizationDecision :=
  let detected := detectForbiddenWorkspaceMarkers raw.ancestorEntries
  decideAgentNeutralization
    { disableProjectSettings := raw.disableProjectSettings
      turnKind := raw.turnKind
      hasIsolatedEmptyCwd := raw.hasIsolatedEmptyCwd
      cwdInsideTargetRepo := raw.cwdInsideTargetRepo
      ancestorHasWorkspaceMarker := !detected.isEmpty
      detectedAncestorMarkers := detected
      usesCheckoutOverlay := raw.usesCheckoutOverlay
      isResumedSession := raw.isResumedSession
      hasNonAllowlistedFlag := raw.hasNonAllowlistedFlag
      targetWorktreeRel := raw.targetWorktreeRel
      allowlistedFlags := raw.allowlistedFlags }

def jsonObjectStrict (boundary : String) (v : JsonValue) (allowed : List String) :
    Except DecodeError (List (String × JsonValue)) :=
  match v.rejectUnknownKeys allowed with
  | .ok entries => .ok entries
  | .error msg => .error (.schemaViolation boundary msg)

def jsonFindEntry (entries : List (String × JsonValue)) (key : String) : Option JsonValue :=
  (entries.find? (fun p => p.1 == key)).map Prod.snd

def jsonReqString (entries : List (String × JsonValue)) (key field : String) :
    Except DecodeError String :=
  match jsonFindEntry entries key with
  | some (.str s) => .ok s
  | some _ => .error (.schemaViolation field s!"expected JSON string for '{field}'")
  | none => .error (.schemaViolation field s!"missing required JSON field '{field}'")

def jsonOptString (entries : List (String × JsonValue)) (key field : String) :
    Except DecodeError (Option String) :=
  match jsonFindEntry entries key with
  | none | some .null => .ok none
  | some (.str s) => .ok (some s)
  | some _ => .error (.schemaViolation field s!"expected JSON string or null for '{field}'")

def jsonReqBool (entries : List (String × JsonValue)) (key field : String) :
    Except DecodeError Bool :=
  match jsonFindEntry entries key with
  | some (.bool b) => .ok b
  | some _ => .error (.schemaViolation field s!"expected JSON boolean for '{field}'")
  | none => .error (.schemaViolation field s!"missing required JSON field '{field}'")

def jsonOptBool (entries : List (String × JsonValue)) (key field : String) (defaultVal : Bool) :
    Except DecodeError Bool :=
  match jsonFindEntry entries key with
  | none | some .null => .ok defaultVal
  | some (.bool b) => .ok b
  | some _ => .error (.schemaViolation field s!"expected JSON boolean for '{field}'")

def jsonReqStringArray (entries : List (String × JsonValue)) (key field : String) :
    Except DecodeError (List String) :=
  match jsonFindEntry entries key with
  | some (.arr items) =>
    mapExcept
      (fun item =>
        match item with
        | .str s => .ok s
        | _ => .error (.schemaViolation field s!"expected JSON string element in '{field}'"))
      items
  | some _ => .error (.schemaViolation field s!"expected JSON array for '{field}'")
  | none => .error (.schemaViolation field s!"missing required JSON array '{field}'")

def jsonOptStringArray (entries : List (String × JsonValue)) (key field : String) :
    Except DecodeError (List String) :=
  match jsonFindEntry entries key with
  | none | some .null => .ok []
  | some (.arr items) =>
    mapExcept
      (fun item =>
        match item with
        | .str s => .ok s
        | _ => .error (.schemaViolation field s!"expected JSON string element in '{field}'"))
      items
  | some _ => .error (.schemaViolation field s!"expected JSON array for '{field}'")

def parseBoundaryJson (boundary : String) (payload : BoundaryPayload) :
    Except DecodeError JsonValue :=
  match payload with
  | .unreadable detail => .error (.unreadablePayload boundary detail)
  | .content raw =>
    match parseJson raw with
    | .error err => .error (.schemaViolation boundary err.format)
    | .ok val => .ok val

structure RawForgePR where
  prRef : String
  branch : String
  baseBranch : String
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeForgePRLookup (branch : BranchRef) (prs : List RawForgePR) :
    Except DecodeError (Option ForgePRInfo) :=
  let matched := prs.filter fun p => BranchRef.stripHeadsPrefix (trimStr p.branch) == branch.branch
  match matched with
  | [] => .ok none
  | [p] =>
    match PullRequestRef.parse p.prRef with
    | .error err => .error err
    | .ok ref =>
      let base := BranchRef.stripHeadsPrefix (trimStr p.baseBranch)
      if !isStrictToken base maxIdentifierBytes then
        .error (.invalidIdentifier "forge_pr.base_branch" "invalid base branch from forge")
      else
        .ok (some { prRef := ref, branch := branch.branch, liveBaseBranch := base })
  | _ =>
    .error (.schemaViolation "forge_pr_lookup" s!"ambiguous duplicate PRs for branch {branch.branch}")

def decodeRawForgePRJson (v : JsonValue) : Except DecodeError RawForgePR :=
  match jsonObjectStrict "forge_pr" v ["pr_ref", "branch", "base_branch"] with
  | .error err => .error err
  | .ok entries =>
    match jsonReqString entries "pr_ref" "forge_pr.pr_ref" with
    | .error err => .error err
    | .ok prRef =>
      match jsonReqString entries "branch" "forge_pr.branch" with
      | .error err => .error err
      | .ok branch =>
        match jsonReqString entries "base_branch" "forge_pr.base_branch" with
        | .error err => .error err
        | .ok baseBranch => .ok { prRef := prRef, branch := branch, baseBranch := baseBranch }

def decodeForgePRListJson (branch : BranchRef) (payload : BoundaryPayload) :
    Except DecodeError (Option ForgePRInfo) :=
  match parseBoundaryJson "forge_pr_list" payload with
  | .error err => .error err
  | .ok (.arr items) =>
    match mapExcept decodeRawForgePRJson items with
    | .error err => .error err
    | .ok prs => decodeForgePRLookup branch prs
  | .ok _ => .error (.schemaViolation "forge_pr_list" "expected JSON array of pull requests")

def resolveEffectiveBaseBranch (policy : TrustedPolicySnapshot) (livePr : Option ForgePRInfo) : String :=
  match livePr with
  | some pr => pr.liveBaseBranch
  | none => policy.prBaseBranchOverride.getD policy.trustedDefaultBranch

structure RawForgeCheck where
  name : String
  appName : String
  status : String
  isReviewBotApp : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

structure ForgeCIAccum where
  failedRev : List String
  pending : Bool
  reviewBotParked : Option String
  deriving @[expose] Repr, @[expose] DecidableEq

def classifyForgeChecks : List RawForgeCheck → ForgeCIAccum → Except DecodeError ForgeCIAccum
  | [], acc => .ok acc
  | chk :: rest, acc =>
    let name := trimStr chk.name
    if name.isEmpty then
      .error (.schemaViolation "forge_check.name" "empty check name")
    else
      let app := trimStr chk.appName
      let isBot := !app.isEmpty && chk.isReviewBotApp
      match asciiLower (trimStr chk.status) with
      | "pass" | "success" | "neutral" | "skipped" =>
        classifyForgeChecks rest acc
      | "pending" | "queued" | "in_progress" =>
        classifyForgeChecks rest { acc with pending := true }
      | "fail" | "failure" | "error" | "timed_out" | "action_required" =>
        if isBot then
          classifyForgeChecks rest { acc with reviewBotParked := some app }
        else
          classifyForgeChecks rest { acc with failedRev := name :: acc.failedRev }
      | other =>
        .error (.schemaViolation "forge_check.status" s!"unknown check status: {other}")

def decodeForgeCIStatus (policy : TrustedPolicySnapshot) (headShaRaw : String)
    (checks : List RawForgeCheck) : Except DecodeError ForgeCIOutcome :=
  match CommitSha.parse headShaRaw with
  | .error err => .error err
  | .ok headSha =>
    if checks.isEmpty then
      if policy.noCi then .ok (.noCiConfigured headSha)
      else .ok (.emptyChecksRefused headSha)
    else
      match classifyForgeChecks checks { failedRev := [], pending := false, reviewBotParked := none } with
      | .error err => .error err
      | .ok acc =>
        match acc.reviewBotParked with
        | some bot => .ok (.reviewBotParked headSha bot)
        | none =>
          match NonEmptyList.ofList? acc.failedRev.reverse with
          | some nel => .ok (.checksFailed headSha nel)
          | none =>
            if acc.pending then .ok (.checksPending headSha)
            else .ok (.checksPassed headSha)

def decodeRawForgeCheckJson (v : JsonValue) : Except DecodeError RawForgeCheck :=
  match jsonObjectStrict "forge_check" v ["name", "app_name", "status", "is_review_bot_app"] with
  | .error err => .error err
  | .ok entries =>
    match jsonReqString entries "name" "forge_check.name" with
    | .error err => .error err
    | .ok name =>
      match jsonOptString entries "app_name" "forge_check.app_name" with
      | .error err => .error err
      | .ok app? =>
        match jsonReqString entries "status" "forge_check.status" with
        | .error err => .error err
        | .ok status =>
          match jsonOptBool entries "is_review_bot_app" "forge_check.is_review_bot_app" false with
          | .error err => .error err
          | .ok isBot =>
            .ok { name := name, appName := app?.getD "", status := status, isReviewBotApp := isBot }

def decodeForgeCIStatusJson (policy : TrustedPolicySnapshot) (payload : BoundaryPayload) :
    Except DecodeError ForgeCIOutcome :=
  match parseBoundaryJson "forge_ci_status" payload with
  | .error err => .error err
  | .ok val =>
    match jsonObjectStrict "forge_ci_status" val ["head_sha", "checks"] with
    | .error err => .error err
    | .ok entries =>
      match jsonReqString entries "head_sha" "forge_ci_status.head_sha" with
      | .error err => .error err
      | .ok headShaRaw =>
        match jsonFindEntry entries "checks" with
        | some (.arr checkVals) =>
          match mapExcept decodeRawForgeCheckJson checkVals with
          | .error err => .error err
          | .ok checks => decodeForgeCIStatus policy headShaRaw checks
        | some _ => .error (.schemaViolation "forge_ci_status.checks" "expected JSON array for 'checks'")
        | none => .error (.schemaViolation "forge_ci_status.checks" "missing required JSON array 'checks'")

structure RawRootCause where
  stage : String
  summary : String
  deriving @[expose] Repr, @[expose] DecidableEq

structure RawSpecificScope where
  kind : String
  value : String
  existsInRepo : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeSpecificScope (raw : RawSpecificScope) : Except DecodeError SpecificScope :=
  match asciiLower (trimStr raw.kind) with
  | "repo-file" => SpecificScope.parseRepoFile raw.value raw.existsInRepo
  | "package-dir" => SpecificScope.parsePackageDir raw.value raw.existsInRepo
  | "known-rule" => SpecificScope.parseKnownRule raw.value
  | other => .error (.invalidScope s!"unknown specific scope kind: {other}")

structure RawGateFinding where
  findingId : String
  runId : String
  category : String
  description : String
  defectClass : Option String
  scope : Option RawSpecificScope
  attributedChanges : List String
  rootCauses : List RawRootCause
  contentKey : String
  repairIntroduced : Bool
  ruleFixTargetRepo : Option String
  flakeSource : String
  carriesRiskAccept : Bool
  carriesClosure : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeRootCauseEntry (rc : RawRootCause) : Except DecodeError RootCause :=
  match SDLCStage.parse (asciiLower (trimStr rc.stage)) with
  | .error err => .error err
  | .ok st => RootCause.construct st rc.summary

def isCatchAllUnclassifiedRule : KnownRuleId → Bool
  | .docFactualAccuracy => true
  | .goVet
  | .staticcheck
  | .exhaustive
  | .leanNoSorry
  | .leanAuditPurity
  | .leanNoComments
  | .regulaStandardLogical
  | .shellcheck
  | .hygieneBoundary
  | .trustedConfigBoundary
  | .protectedPathBoundary
  | .neutralizationBoundary
  | .pushSafetyBoundary
  | .verifyClaimContract
  | .reviewCoverageContract => false

def decodeFreshFindingSource (repo : RepoId) (cls? : Option DefectClass) (sc? : Option SpecificScope) :
    Except DecodeError DefectSource :=
  match cls?, sc? with
  | none, some (.knownRule r) =>
    if isCatchAllUnclassifiedRule r then
      .error (.invalidScope
        s!"unclassified finding cannot use catch-all scope '{r.wireName}'; use repo-file or package-dir for file-specific documentation findings")
    else
      DefectSource.construct repo none (some (.knownRule r))
  | none, some (.repoFile p) => DefectSource.construct repo none (some (.repoFile p))
  | none, some (.packageDir d) => DefectSource.construct repo none (some (.packageDir d))
  | none, none => DefectSource.construct repo none none
  | some cls, sc => DefectSource.construct repo (some cls) sc

def decodeGateFinding (repo : RepoId) (raw : RawGateFinding) : Except DecodeError GateFinding :=
  match FindingId.parse raw.findingId with
  | .error err => .error err
  | .ok fid =>
    match RunId.parse raw.runId with
    | .error err => .error err
    | .ok rid =>
      let desc := trimStr raw.description
      if desc.isEmpty || hasForbiddenControl desc true then
        .error (.emptyValue "finding.description")
      else
        match asciiLower (trimStr raw.category) with
        | "confirmed-defect" =>
          if raw.carriesRiskAccept || raw.carriesClosure ||
             raw.ruleFixTargetRepo.isSome || !raw.flakeSource.isEmpty then
            .error (.schemaViolation "finding.confirmed_defect"
              "confirmed defect cannot carry risk acceptance, closure, rule_fix_target_repo, or flake_source")
          else
            let clsRes : Except DecodeError (Option DefectClass) :=
              match raw.defectClass with
              | none => .ok none
              | some c =>
                let tc := trimStr c
                if tc.isEmpty then .ok none
                else
                  match DefectClass.parse tc with
                  | .error err => .error err
                  | .ok cls => .ok (some cls)
            match clsRes with
            | .error err => .error err
            | .ok cls? =>
              let scRes : Except DecodeError (Option SpecificScope) :=
                match raw.scope with
                | none => .ok none
                | some rs =>
                  match decodeSpecificScope rs with
                  | .error err => .error err
                  | .ok sc => .ok (some sc)
              match scRes with
              | .error err => .error err
              | .ok sc? =>
                match decodeFreshFindingSource repo cls? sc? with
                | .error err => .error err
                | .ok src =>
                  match mapExcept ChangeId.parse raw.attributedChanges with
                  | .error err => .error err
                  | .ok cids =>
                    match NonEmptyList.ofList? cids with
                    | none => .error (.emptyCollection "finding.attributed_changes")
                    | some cidNel =>
                      let occ := OccurrenceKey.normalize cidNel
                      match mapExcept decodeRootCauseEntry raw.rootCauses with
                      | .error err => .error err
                      | .ok rcs =>
                        match NonEmptyList.ofList? rcs with
                        | none => .error (.emptyCollection "finding.root_causes")
                        | some rcNel =>
                          let ckey := trimStr raw.contentKey
                          if ckey.isEmpty || hasForbiddenControl ckey false then
                            .error (.emptyValue "finding.content_key")
                          else
                            .ok (.confirmedDefect
                              { findingId := fid
                                runId := rid
                                source := src
                                attributedChanges := occ
                                rootCauses := rcNel
                                contentKey := ckey
                                description := desc
                                repairIntroduced := raw.repairIntroduced })
        | "refuted-false-positive" =>
          if raw.carriesRiskAccept || raw.carriesClosure || raw.defectClass.isSome ||
             raw.scope.isSome || !raw.attributedChanges.isEmpty || !raw.rootCauses.isEmpty ||
             !raw.contentKey.isEmpty || raw.repairIntroduced || !raw.flakeSource.isEmpty then
            .error (.schemaViolation "finding.refuted_false_positive"
              "false positive cannot carry target-code risk acceptance, defect metadata, or flake fields")
          else
            match raw.ruleFixTargetRepo with
            | none => .ok (.refutedFalsePositive fid rid desc none)
            | some t =>
              match RepoId.parse t with
              | .error err => .error err
              | .ok targetRepo => .ok (.refutedFalsePositive fid rid desc (some targetRepo))
        | "non-blocking-observation" =>
          if raw.carriesRiskAccept || raw.carriesClosure || raw.defectClass.isSome ||
             raw.scope.isSome || !raw.attributedChanges.isEmpty || !raw.rootCauses.isEmpty ||
             !raw.contentKey.isEmpty || raw.repairIntroduced ||
             raw.ruleFixTargetRepo.isSome || !raw.flakeSource.isEmpty then
            .error (.schemaViolation "finding.non_blocking_observation"
              "non-blocking observation carries zero defect risk; accepted risks must be confirmed-defect")
          else
            .ok (.nonBlockingObservation fid rid desc)
        | "infrastructure-flake" =>
          if raw.carriesRiskAccept || raw.carriesClosure || raw.defectClass.isSome ||
             raw.scope.isSome || !raw.attributedChanges.isEmpty || !raw.rootCauses.isEmpty ||
             !raw.contentKey.isEmpty || raw.repairIntroduced ||
             raw.ruleFixTargetRepo.isSome then
            .error (.schemaViolation "finding.infrastructure_flake"
              "infrastructure flake cannot carry defect source or closure")
          else
            let fsrc := trimStr raw.flakeSource
            if fsrc.isEmpty || hasForbiddenControl fsrc true then
              .error (.emptyValue "finding.flake_source")
            else
              .ok (.infrastructureFlake fid rid fsrc desc)
        | other =>
          .error (.schemaViolation "finding.category" s!"unknown finding category: {other}")

def decodeRawRootCauseJson (v : JsonValue) : Except DecodeError RawRootCause :=
  match jsonObjectStrict "finding.root_cause" v ["stage", "summary"] with
  | .error err => .error err
  | .ok entries =>
    match jsonReqString entries "stage" "finding.root_cause.stage" with
    | .error err => .error err
    | .ok stage =>
      match jsonReqString entries "summary" "finding.root_cause.summary" with
      | .error err => .error err
      | .ok summary => .ok { stage := stage, summary := summary }

def decodeRawSpecificScopeJson (pathExistsInRepo : String → Bool) (v : JsonValue) :
    Except DecodeError RawSpecificScope :=
  match jsonObjectStrict "finding.scope" v ["kind", "value"] with
  | .error err => .error err
  | .ok entries =>
    match jsonReqString entries "kind" "finding.scope.kind" with
    | .error err => .error err
    | .ok kind =>
      match jsonReqString entries "value" "finding.scope.value" with
      | .error err => .error err
      | .ok val =>
        .ok { kind := kind, value := val, existsInRepo := pathExistsInRepo val }

def findingJsonAllowedKeys : List String :=
  [ "finding_id",
    "run_id",
    "category",
    "description",
    "defect_class",
    "scope",
    "attributed_changes",
    "root_causes",
    "content_key",
    "repair_introduced",
    "rule_fix_target_repo",
    "flake_source",
    "carries_risk_accept",
    "carries_closure" ]

def decodeRawGateFindingJson (pathExistsInRepo : String → Bool) (v : JsonValue) :
    Except DecodeError RawGateFinding :=
  match jsonObjectStrict "finding" v findingJsonAllowedKeys with
  | .error err => .error err
  | .ok entries =>
    match jsonReqString entries "finding_id" "finding.finding_id" with
    | .error err => .error err
    | .ok findingId =>
      match jsonReqString entries "run_id" "finding.run_id" with
      | .error err => .error err
      | .ok runId =>
        match jsonReqString entries "category" "finding.category" with
        | .error err => .error err
        | .ok category =>
          match jsonReqString entries "description" "finding.description" with
          | .error err => .error err
          | .ok description =>
            match jsonOptString entries "defect_class" "finding.defect_class" with
            | .error err => .error err
            | .ok defectClass =>
              let scopeRes : Except DecodeError (Option RawSpecificScope) :=
                match jsonFindEntry entries "scope" with
                | none | some .null => .ok none
                | some sv =>
                  match decodeRawSpecificScopeJson pathExistsInRepo sv with
                  | .error err => .error err
                  | .ok sc => .ok (some sc)
              match scopeRes with
              | .error err => .error err
              | .ok scope? =>
                match jsonOptStringArray entries "attributed_changes" "finding.attributed_changes" with
                | .error err => .error err
                | .ok attrChanges =>
                  let rcsRes : Except DecodeError (List RawRootCause) :=
                    match jsonFindEntry entries "root_causes" with
                    | none | some .null => .ok []
                    | some (.arr rcItems) => mapExcept decodeRawRootCauseJson rcItems
                    | some _ => .error (.schemaViolation "finding.root_causes" "expected JSON array")
                  match rcsRes with
                  | .error err => .error err
                  | .ok rcs =>
                    match jsonOptString entries "content_key" "finding.content_key" with
                    | .error err => .error err
                    | .ok contentKey? =>
                      match jsonOptBool entries "repair_introduced" "finding.repair_introduced" false with
                      | .error err => .error err
                      | .ok repairIntro =>
                        match jsonOptString entries "rule_fix_target_repo" "finding.rule_fix_target_repo" with
                        | .error err => .error err
                        | .ok ruleTarget? =>
                          match jsonOptString entries "flake_source" "finding.flake_source" with
                          | .error err => .error err
                          | .ok flakeSrc? =>
                            match jsonOptBool entries "carries_risk_accept" "finding.carries_risk_accept" false with
                            | .error err => .error err
                            | .ok riskAcc =>
                              match jsonOptBool entries "carries_closure" "finding.carries_closure" false with
                              | .error err => .error err
                              | .ok closureFlag =>
                                .ok
                                  { findingId := findingId
                                    runId := runId
                                    category := category
                                    description := description
                                    defectClass := defectClass
                                    scope := scope?
                                    attributedChanges := attrChanges
                                    rootCauses := rcs
                                    contentKey := contentKey?.getD ""
                                    repairIntroduced := repairIntro
                                    ruleFixTargetRepo := ruleTarget?
                                    flakeSource := flakeSrc?.getD ""
                                    carriesRiskAccept := riskAcc
                                    carriesClosure := closureFlag }

def decodeGateFindingJson (repo : RepoId) (pathExistsInRepo : String → Bool) (v : JsonValue) :
    Except DecodeError GateFinding :=
  match decodeRawGateFindingJson pathExistsInRepo v with
  | .error err => .error err
  | .ok raw => decodeGateFinding repo raw

structure RawReviewOutput where
  readable : Bool
  headSha : String
  reviewedPaths : List String
  allChangedPaths : List String
  findings : List RawGateFinding
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeReviewOutput (policy : TrustedPolicySnapshot) (raw : RawReviewOutput) :
    Except DecodeError ReviewStepReport :=
  if !raw.readable then
    .error (.unreadablePayload "review_output" "unreadable review payload fails closed")
  else
    match CommitSha.parse raw.headSha with
    | .error err => .error err
    | .ok sha =>
      match mapExcept (decodeGateFinding policy.repo) raw.findings with
      | .error err => .error err
      | .ok findings =>
        ReviewStepReport.construct policy sha raw.reviewedPaths raw.allChangedPaths findings

def decodeReviewOutputJson
    (policy : TrustedPolicySnapshot)
    (allChangedPaths : List String)
    (pathExistsInRepo : String → Bool)
    (payload : BoundaryPayload) : Except DecodeError ReviewStepReport :=
  match parseBoundaryJson "review_output" payload with
  | .error err => .error err
  | .ok val =>
    match jsonObjectStrict "review_output" val ["head_sha", "reviewed_paths", "findings"] with
    | .error err => .error err
    | .ok entries =>
      match jsonReqString entries "head_sha" "review_output.head_sha" with
      | .error err => .error err
      | .ok headShaRaw =>
        match jsonReqStringArray entries "reviewed_paths" "review_output.reviewed_paths" with
        | .error err => .error err
        | .ok reviewedPaths =>
          match jsonFindEntry entries "findings" with
          | some (.arr findingVals) =>
            match mapExcept (decodeRawGateFindingJson pathExistsInRepo) findingVals with
            | .error err => .error err
            | .ok rawFindings =>
              decodeReviewOutput policy
                { readable := true
                  headSha := headShaRaw
                  reviewedPaths := reviewedPaths
                  allChangedPaths := allChangedPaths
                  findings := rawFindings }
          | some _ => .error (.schemaViolation "review_output.findings" "expected JSON array for 'findings'")
          | none => .error (.schemaViolation "review_output.findings" "missing required JSON array 'findings'")

def parsePass1AutoEditKind (raw : String) : Except DecodeError Pass1AutoEditKind :=
  match asciiLower (trimStr raw) with
  | "document-factual-defect" => .ok .documentFactualDefect
  | "lint-factual-defect" => .ok .lintFactualDefect
  | "deterministic-mechanical-format" => .ok .deterministicMechanicalFormat
  | other => .error (.schemaViolation "document_output.auto_edit_kind" s!"unknown pass-1 auto-edit kind: {other}")

structure RawDocumentOutput where
  readable : Bool
  headSha : String
  findings : List RawGateFinding
  autoEditKind : Option String
  modifiedPaths : List String
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeDocumentOutput (policy : TrustedPolicySnapshot) (raw : RawDocumentOutput) :
    Except DecodeError DocumentStepReport :=
  if !raw.readable then
    .error (.unreadablePayload "document_output" "unreadable document payload fails closed")
  else
    match CommitSha.parse raw.headSha with
    | .error err => .error err
    | .ok sha =>
      match mapExcept (decodeGateFinding policy.repo) raw.findings with
      | .error err => .error err
      | .ok findings =>
        let kindRes : Except DecodeError (Option Pass1AutoEditKind) :=
          match raw.autoEditKind with
          | none => .ok none
          | some k =>
            match parsePass1AutoEditKind k with
            | .error err => .error err
            | .ok pk => .ok (some pk)
        match kindRes with
        | .error err => .error err
        | .ok kind? =>
          match mapExcept
            (fun p =>
              let t := trimStr p
              if t.isEmpty then .error (.emptyValue "document_output.modified_paths")
              else if hasForbiddenControl t false then .error (.controlCharacters "document_output.modified_paths")
              else .ok t)
            raw.modifiedPaths with
          | .error err => .error err
          | .ok normMods =>
            match kind? with
            | none =>
              if !normMods.isEmpty then
                .error (.schemaViolation "document_output"
                  "modified_paths must be empty when auto_edit_kind is absent")
              else
                .ok { headSha := sha, findings := findings, autoEditKind := none, modifiedPaths := [] }
            | some k =>
              if normMods.isEmpty then
                .error (.emptyCollection "document_output.modified_paths")
              else if k.emitsConfirmedDefect && !findings.any GateFinding.isConfirmedDefect then
                .error (.schemaViolation "document_output"
                  "factual pass-1 auto-edit must emit at least one confirmed-defect finding")
              else if !k.emitsConfirmedDefect && findings.any GateFinding.isConfirmedDefect then
                .error (.schemaViolation "document_output"
                  "deterministic mechanical format cannot emit confirmed-defect findings")
              else
                .ok { headSha := sha, findings := findings, autoEditKind := some k, modifiedPaths := normMods }

def decodeDocumentOutputJson
    (policy : TrustedPolicySnapshot)
    (pathExistsInRepo : String → Bool)
    (payload : BoundaryPayload) : Except DecodeError DocumentStepReport :=
  match parseBoundaryJson "document_output" payload with
  | .error err => .error err
  | .ok val =>
    match jsonObjectStrict "document_output" val
      ["head_sha", "findings", "auto_edit_kind", "modified_paths"] with
    | .error err => .error err
    | .ok entries =>
      match jsonReqString entries "head_sha" "document_output.head_sha" with
      | .error err => .error err
      | .ok headShaRaw =>
        match jsonFindEntry entries "findings" with
        | some (.arr findingVals) =>
          match mapExcept (decodeRawGateFindingJson pathExistsInRepo) findingVals with
          | .error err => .error err
          | .ok rawFindings =>
            match jsonOptString entries "auto_edit_kind" "document_output.auto_edit_kind" with
            | .error err => .error err
            | .ok kind? =>
              match jsonOptStringArray entries "modified_paths" "document_output.modified_paths" with
              | .error err => .error err
              | .ok modPaths =>
                decodeDocumentOutput policy
                  { readable := true
                    headSha := headShaRaw
                    findings := rawFindings
                    autoEditKind := kind?
                    modifiedPaths := modPaths }
        | some _ => .error (.schemaViolation "document_output.findings" "expected JSON array for 'findings'")
        | none => .error (.schemaViolation "document_output.findings" "missing required JSON array 'findings'")

structure RawVerifyClaim where
  status : String
  live : Bool
  evidenceOrReason : String
  trackedBy : Option String
  trackedByBlobExistsAtHead : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeVerifyClaim (raw : RawVerifyClaim) : Except DecodeError VerifyClaimStatus :=
  let text := trimStr raw.evidenceOrReason
  if text.isEmpty || hasForbiddenControl text true then
    .error (.emptyValue "verify_claim.evidence_or_reason")
  else
    match asciiLower (trimStr raw.status) with
    | "pass" =>
      if !raw.live then
        .error (.verifyVerdictClaimMismatch "pass claim must be live")
      else if raw.trackedBy.isSome then
        .error (.verifyVerdictClaimMismatch "only open claims may carry tracked_by")
      else
        .ok (.pass text)
    | "fail" =>
      if !raw.live then
        .error (.verifyVerdictClaimMismatch "fail claim must be live")
      else if raw.trackedBy.isSome then
        .error (.verifyVerdictClaimMismatch "only open claims may carry tracked_by")
      else
        .ok (.fail text)
    | "machine-checked" =>
      if raw.live || raw.trackedBy.isSome then
        .error (.verifyVerdictClaimMismatch "machine-checked claim cannot be live or carry tracked_by")
      else
        .ok (.machineChecked text)
    | "argued" =>
      if raw.live || raw.trackedBy.isSome then
        .error (.verifyVerdictClaimMismatch "argued claim cannot be live or carry tracked_by")
      else
        .ok (.argued text)
    | "assumed" =>
      if raw.live || raw.trackedBy.isSome then
        .error (.verifyVerdictClaimMismatch "assumed claim cannot be live or carry tracked_by")
      else
        .ok (.assumed text)
    | "open" =>
      if raw.live then
        .error (.verifyVerdictClaimMismatch "open claim cannot be live")
      else
        match raw.trackedBy with
        | none => .ok (.openClaim text none)
        | some p =>
          match VerifiedBlobPath.parse p raw.trackedByBlobExistsAtHead with
          | .error err => .error err
          | .ok vp => .ok (.openClaim text (some vp))
    | "untested" =>
      .error (.verifyVerdictClaimMismatch
        "untested claim rejected to correction turn, never silently converted to open")
    | other =>
      .error (.schemaViolation "verify_claim.status" s!"unknown claim status: {other}")

structure RawVerifyOutput where
  readable : Bool
  headSha : String
  verdict : String
  inconclusiveReason : Option String
  claims : List RawVerifyClaim
  findings : List RawGateFinding
  unexpectedTestsDetected : Bool := false
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeVerifyOutput (policy : TrustedPolicySnapshot) (raw : RawVerifyOutput) :
    Except DecodeError VerifyStepReport :=
  if !raw.readable then
    .error (.unreadablePayload "verify_output" "unreadable verify payload fails closed")
  else
    match CommitSha.parse raw.headSha with
    | .error err => .error err
    | .ok sha =>
      match mapExcept decodeVerifyClaim raw.claims with
      | .error err => .error err
      | .ok claims =>
        match mapExcept (decodeGateFinding policy.repo) raw.findings with
        | .error err => .error err
        | .ok findings =>
          let hasFailClaim := claims.any VerifyClaimStatus.isFail
          let hasLivePassFail := claims.any VerifyClaimStatus.isLivePassOrFail
          let hasConfirmedDefect := findings.any GateFinding.isConfirmedDefect
          let forbidTests :=
            match policy.testsAsEvidence with
            | .forbid _ _ => true
            | .allow => false
          let verdictRes : Except DecodeError VerifyVerdict :=
            match asciiLower (trimStr raw.verdict) with
            | "go" =>
              if hasFailClaim then
                .error (.verifyVerdictClaimMismatch "fail claim rejected under go verdict")
              else if hasConfirmedDefect then
                .error (.verifyVerdictClaimMismatch "confirmed-defect finding rejected under go verdict")
              else if forbidTests && raw.unexpectedTestsDetected then
                .error (.verifyVerdictClaimMismatch
                  "go verdict refused when unexpected tests exist under tests_as_evidence: forbid")
              else
                match NonEmptyList.ofList? claims with
                | none => .error (.verifyVerdictClaimMismatch "empty claim list rejected under go verdict")
                | some nel => VerifyVerdict.mkGo nel
            | "no-go" =>
              if !hasConfirmedDefect then
                .error .verifyNoGoMissingConcreteDefect
              else
                .ok (.noGo claims)
            | "inconclusive" =>
              if hasFailClaim then
                .error (.verifyVerdictClaimMismatch "fail claim rejected under inconclusive verdict")
              else
                let r := trimStr (raw.inconclusiveReason.getD "verify verdict inconclusive")
                if r.isEmpty then .error (.emptyValue "verify.inconclusive_reason")
                else if hasForbiddenControl r true then .error (.controlCharacters "verify.inconclusive_reason")
                else .ok (.inconclusive r)
            | "no-surface" =>
              if hasLivePassFail then
                .error (.verifyVerdictClaimMismatch "no-surface verdict cannot contain live pass/fail claims")
              else if hasConfirmedDefect then
                .error (.verifyVerdictClaimMismatch "confirmed-defect finding rejected under no-surface verdict")
              else if forbidTests && raw.unexpectedTestsDetected then
                .error (.verifyVerdictClaimMismatch
                  "no-surface verdict refused when unexpected tests exist under tests_as_evidence: forbid")
              else
                .ok (.noSurface claims)
            | other =>
              .error (.schemaViolation "verify.verdict" s!"unknown verify verdict: {other}")
          match verdictRes with
          | .error err => .error err
          | .ok verdict =>
            .ok
              { headSha := sha
                verdict := verdict
                findings := findings
                unexpectedTestsDetected := raw.unexpectedTestsDetected }

def decodeRawVerifyClaimJson (trackedByExistsAtHead : String → Bool) (v : JsonValue) :
    Except DecodeError RawVerifyClaim :=
  match jsonObjectStrict "verify_claim" v ["status", "live", "evidence_or_reason", "tracked_by"] with
  | .error err => .error err
  | .ok entries =>
    match jsonReqString entries "status" "verify_claim.status" with
    | .error err => .error err
    | .ok status =>
      match jsonReqBool entries "live" "verify_claim.live" with
      | .error err => .error err
      | .ok live =>
        match jsonReqString entries "evidence_or_reason" "verify_claim.evidence_or_reason" with
        | .error err => .error err
        | .ok ev =>
          match jsonOptString entries "tracked_by" "verify_claim.tracked_by" with
          | .error err => .error err
          | .ok tracked? =>
            let existsFlag := match tracked? with | some p => trackedByExistsAtHead p | none => false
            .ok
              { status := status
                live := live
                evidenceOrReason := ev
                trackedBy := tracked?
                trackedByBlobExistsAtHead := existsFlag }

def decodeVerifyOutputJson
    (policy : TrustedPolicySnapshot)
    (unexpectedTestsDetected : Bool)
    (pathExistsInRepo : String → Bool)
    (trackedByExistsAtHead : String → Bool)
    (payload : BoundaryPayload) : Except DecodeError VerifyStepReport :=
  match parseBoundaryJson "verify_output" payload with
  | .error err => .error err
  | .ok val =>
    match jsonObjectStrict "verify_output" val
      ["head_sha", "verdict", "inconclusive_reason", "claims", "findings"] with
    | .error err => .error err
    | .ok entries =>
      match jsonReqString entries "head_sha" "verify_output.head_sha" with
      | .error err => .error err
      | .ok headShaRaw =>
        match jsonReqString entries "verdict" "verify_output.verdict" with
        | .error err => .error err
        | .ok verdict =>
          match jsonOptString entries "inconclusive_reason" "verify_output.inconclusive_reason" with
          | .error err => .error err
          | .ok inconc? =>
            match jsonFindEntry entries "claims" with
            | some (.arr claimVals) =>
              match mapExcept (decodeRawVerifyClaimJson trackedByExistsAtHead) claimVals with
              | .error err => .error err
              | .ok rawClaims =>
                match jsonFindEntry entries "findings" with
                | some (.arr findingVals) =>
                  match mapExcept (decodeRawGateFindingJson pathExistsInRepo) findingVals with
                  | .error err => .error err
                  | .ok rawFindings =>
                    decodeVerifyOutput policy
                      { readable := true
                        headSha := headShaRaw
                        verdict := verdict
                        inconclusiveReason := inconc?
                        claims := rawClaims
                        findings := rawFindings
                        unexpectedTestsDetected := unexpectedTestsDetected }
                | some _ => .error (.schemaViolation "verify_output.findings" "expected JSON array for 'findings'")
                | none => .error (.schemaViolation "verify_output.findings" "missing required JSON array 'findings'")
            | some _ => .error (.schemaViolation "verify_output.claims" "expected JSON array for 'claims'")
            | none => .error (.schemaViolation "verify_output.claims" "missing required JSON array 'claims'")

structure RawIdempotencyKey where
  repoId : String
  runId : String
  seqNo : Nat
  tag : String
  deriving @[expose] Repr, @[expose] DecidableEq

def decodeIdempotencyKey (raw : RawIdempotencyKey) : Except DecodeError IdempotencyKey :=
  IdempotencyKey.decode raw.repoId raw.runId raw.seqNo raw.tag

structure RawPersistedAuthority where
  repoId : String
  actorId : String
  principal : String
  origin : String
  wasOwnerAuthority : Bool
  deriving @[expose] Repr, @[expose] DecidableEq

def decodePersistedAuthority (raw : RawPersistedAuthority) :
    Except DecodeError PersistedAuthorityRecord :=
  match RepoId.parse raw.repoId with
  | .error err => .error err
  | .ok repo =>
    match ActorId.parse raw.actorId with
    | .error err => .error err
    | .ok actor =>
      match Principal.parse (asciiLower (trimStr raw.principal)) with
      | .error err => .error err
      | .ok principal =>
        let originRes : Except DecodeError ResponseOrigin :=
          match asciiLower (trimStr raw.origin) with
          | "explicit-interactive" => .ok .explicitInteractive
          | "unattended-automation" => .ok .unattendedAutomation
          | other => .error (.rehydrationError s!"unknown persisted origin: {other}")
        match originRes with
        | .error err => .error err
        | .ok origin =>
          match principal, origin, raw.wasOwnerAuthority with
          | .humanOwner, .explicitInteractive, true
          | .authorizedOwnerCoordinator, .explicitInteractive, true
          | .independentChecker, _, false =>
            .ok
              { repo := repo
                actor := actor
                principal := principal
                origin := origin
                wasOwnerAuthority := raw.wasOwnerAuthority }
          | _, _, _ =>
            .error (.rehydrationError
              "corrupt persisted authority record: invalid principal/origin/owner-authority combination")

def hasActiveShippedException (defects : List ChangeDefect) : Bool :=
  defects.any fun d =>
    match d.instanceClosure with
    | some (.scopedShippedException _ _ _ _) => true
    | _ => false

def hasBranchRunOverride (br : BranchRunState) : Bool :=
  hasActiveShippedException br.defects || br.ciOverrideRationale.isSome

def lookupLedgerAuthors (ledger : RepoLedger) (occ : OccurrenceKey)
    (extraChanges : List ChangeRecord := []) : List ActorId :=
  let fromLedger :=
    (ledger.changeAuthors.filter fun p => occ.contains p.1).flatMap fun p => p.2.toList
  let fromExtra :=
    (extraChanges.filter fun c => occ.contains c.changeId).flatMap fun c => c.authorsAndFixers.toList
  (fromLedger ++ fromExtra).eraseDups

def validateSnapshotAuthority
    (ownership : RepoOwnership)
    (rec : PersistedAuthorityRecord)
    (requireOwner : Bool)
    (authorsAndFixers : List ActorId)
    (forElimination : Bool)
    (context : String) : Except RehydrationError Unit :=
  if rec.repo != ownership.repo then
    .error (.crossRepoEntry ownership.repo rec.repo)
  else
    match rec.principal, rec.origin, rec.wasOwnerAuthority with
    | .humanOwner, .explicitInteractive, true =>
      if !ownership.hasOwner rec.actor then
        .error (.persistedAuthorityInvalid s!"{context}: actor is not an authorized repository owner")
      else if forElimination && authorsAndFixers.contains rec.actor then
        .error (.persistedAuthorityInvalid
          s!"{context}: authoring human owner cannot self-certify upstream elimination")
      else
        .ok ()
    | .authorizedOwnerCoordinator, .explicitInteractive, true =>
      if !ownership.hasOwner rec.actor then
        .error (.persistedAuthorityInvalid s!"{context}: coordinator actor is not an authorized repository owner")
      else if ownership.humanOnlyGovernance then
        .error (.persistedAuthorityInvalid s!"{context}: coordinator forbidden under human-only governance")
      else if authorsAndFixers.contains rec.actor then
        .error (.persistedAuthorityInvalid s!"{context}: coordinator author/fixer conflict")
      else
        .ok ()
    | .independentChecker, _, false =>
      if requireOwner then
        .error (.persistedAuthorityInvalid s!"{context}: explicit owner provenance required")
      else if authorsAndFixers.contains rec.actor then
        .error (.persistedAuthorityInvalid s!"{context}: checker author/fixer conflict")
      else
        .ok ()
    | _, _, _ =>
      .error (.persistedAuthorityInvalid s!"{context}: invalid principal/origin/owner-authority provenance")

def validateOccurrenceInLedgerAuthors
    (ledger : RepoLedger)
    (occ : OccurrenceKey)
    (context : String) : Except RehydrationError Unit :=
  allExcept
    (fun cid =>
      if ledger.changeAuthors.any (fun p => p.1 == cid) then .ok ()
      else .error (.invalidSnapshotState
        s!"{context}: missing ledger.changeAuthors entry for {cid.value} in snapshot"))
    occ.changes.toList

def validateSnapshotDefect
    (ledger : RepoLedger)
    (extraChanges : List ChangeRecord)
    (d : ChangeDefect) : Except RehydrationError Unit :=
  if d.source.repo != ledger.repo then
    .error (.crossRepoEntry ledger.repo d.source.repo)
  else
    match ledger.sm1.find? (fun r => r.source == d.source) with
    | none =>
      .error (.invalidSnapshotState s!"missing SM1 record for defect source {d.source.render} in snapshot")
    | some sm1Rec =>
      match validateOccurrenceInLedgerAuthors ledger d.attributedChanges "defect.attributedChanges" with
      | .error err => .error err
      | .ok () =>
        let authors := lookupLedgerAuthors ledger d.attributedChanges extraChanges
        let instRes : Except RehydrationError Unit :=
          match d.instanceClosure with
          | none | some .fixedBeforeLanding => .ok ()
          | some (.scopedShippedException r approvedBy _ attrChanges) =>
            if r != ledger.repo then
              .error (.crossRepoEntry ledger.repo r)
            else if !d.attributedChanges.changes.all (fun c => attrChanges.contains c) then
              .error (.invalidSnapshotState
                "scoped shipped exception does not cover defect attributedChanges in snapshot")
            else
              match validateOccurrenceInLedgerAuthors ledger attrChanges "scopedShippedException.attributedChanges" with
              | .error err => .error err
              | .ok () =>
                let excAuthors := (authors ++ lookupLedgerAuthors ledger attrChanges extraChanges).eraseDups
                validateSnapshotAuthority ledger.ownership approvedBy true excAuthors false
                  "scopedShippedException.approvedBy"
        match instRes with
        | .error err => .error err
        | .ok () =>
          match d.systemicClosure with
          | none => .ok ()
          | some sc =>
            if sc.source != d.source then
              .error (.invalidSnapshotState "systemic closure source mismatch in snapshot")
            else if sm1Rec.state == .defectDetected then
              .error (.invalidSnapshotState
                s!"defect {d.defectId.value} carries systemicClosure while SM1 state is defectDetected in snapshot")
            else
              match sc with
              | .eliminatedUpstream _ _ certifiedBy _ =>
                validateSnapshotAuthority ledger.ownership certifiedBy false authors true
                  "systemicClosure.eliminatedUpstream.certifiedBy"
              | .deferredWithinBounds _ _ certifiedBy =>
                validateSnapshotAuthority ledger.ownership certifiedBy false authors false
                  "systemicClosure.deferredWithinBounds.certifiedBy"
              | .ownerAcceptedRisk _ acceptedBy _ =>
                validateSnapshotAuthority ledger.ownership acceptedBy true authors false
                  "systemicClosure.ownerAcceptedRisk.acceptedBy"

def requiresClosedDefectsForPhase : SM2Phase → Bool
  | .awaitingEffect _ (.afterPublishFacts _)
  | .awaitingEffect _ (.afterPrePushAttestation _ _ _)
  | .awaitingEffect _ (.afterPush _ _ _)
  | .awaitingEffect _ (.afterPublishPR _)
  | .awaitingEffect _ (.afterCleanup (.cleanPass _ _))
  | .awaitingEffect _ (.afterCleanup (.passedWithClosure _ _ _))
  | .awaitingCI _ _
  | .parkedForOwner _ (.resumePublish _)
  | .parkedForOwner _ (.resumeCI _ _)
  | .parkedForOwner _ (.resumeCleanup (.cleanPass _ _))
  | .parkedForOwner _ (.resumeCleanup (.passedWithClosure _ _ _))
  | .cleanPass _ _
  | .passedWithClosure _ _ _ => true
  | _ => false

def allowStagedClosuresInPhase : SM2Phase → Bool
  | .awaitingEffect _ (.afterResweepWorktree _ _ _ _)
  | .awaitingEffect _ (.afterRepairCommit _ _ _)
  | .awaitingEffect _ (.afterRebase _ _)
  | .awaitingEffect _ (.afterVerifyUpstreamCommit _ _ _ _ _ _ _)
  | .sweeping _ _ _
  | .firstPrinciplesRCA _ _ _
  | .parkedForOwner _ (.clearVerifyNoSurface _ _)
  | .parkedForOwner _ (.resumeWorktreePrepare _)
  | .parkedForOwner _ (.resumeResweepPrepare _ _ _ _)
  | .parkedForOwner _ (.resumeTwoPartClosure _ _)
  | .parkedForOwner _ (.resumeSweepStep _ _ _) => true
  | _ => false

def activeAuthorsForSourceInSnapshot
    (snap : Snapshot)
    (ledger : RepoLedger)
    (src : DefectSource) : List ActorId :=
  let fromActive :=
    (snap.state.branchRuns.filter fun br => !br.phase.isTerminal).flatMap fun br =>
      (br.defects.filter fun d => d.source == src).flatMap fun d =>
        lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)
  let fromEjected :=
    (ledger.ejectedDefects.filter fun d => d.source == src).flatMap fun d =>
      lookupLedgerAuthors ledger d.attributedChanges []
  (fromActive ++ fromEjected).eraseDups

def eliminationAuthorsForSourceInSnapshot
    (snap : Snapshot)
    (ledger : RepoLedger)
    (src : DefectSource)
    (sm1? : Option SM1Record := ledger.sm1.find? (fun r => r.source == src)) : List ActorId :=
  let active := activeAuthorsForSourceInSnapshot snap ledger src
  let fromSeen :=
    match sm1? with
    | some r => r.seenOccurrences.toList.flatMap (fun occ => lookupLedgerAuthors ledger occ)
    | none => []
  (active ++ fromSeen).eraseDups

def defectsAuthorsForSource
    (snap : Snapshot)
    (ledger : RepoLedger)
    (src : DefectSource)
    (pred : ChangeDefect → Bool) : List ActorId :=
  let fromEjected :=
    (ledger.ejectedDefects.filter fun d => d.source == src && pred d).flatMap fun d =>
      lookupLedgerAuthors ledger d.attributedChanges []
  let fromBranches :=
    snap.state.branchRuns.flatMap fun br =>
      (br.defects.filter fun d => d.source == src && pred d).flatMap fun d =>
        lookupLedgerAuthors ledger d.attributedChanges (br.changes ++ br.ejectedChanges)
  (fromEjected ++ fromBranches).eraseDups

def validateSnapshotSM1Record (snap : Snapshot) (ledger : RepoLedger) (r : SM1Record) :
    Except RehydrationError Unit :=
  if r.source.repo != ledger.repo then
    .error (.crossRepoEntry ledger.repo r.source.repo)
  else
    let seenList := r.seenOccurrences.toList
    if seenList.eraseDups.length != seenList.length then
      .error (.invalidSnapshotState
        s!"duplicate OccurrenceKey in sm1.seenOccurrences for {r.source.render} in snapshot")
    else
      match allExcept (fun occ => validateOccurrenceInLedgerAuthors ledger occ "sm1.seenOccurrences")
        seenList with
      | .error err => .error err
      | .ok () =>
        let sourceAuthors := eliminationAuthorsForSourceInSnapshot snap ledger r.source (some r)
        let stateRes : Except RehydrationError Unit :=
          match r.state with
          | .defectDetected => .ok ()
          | .deferredExpired _ trigger =>
            match trigger with
            | .recurrenceOnDistinctChange newOcc =>
              validateOccurrenceInLedgerAuthors ledger newOcc "sm1.deferredExpired.recurrenceOnDistinctChange"
            | .repairIntroducedDefect occ =>
              validateOccurrenceInLedgerAuthors ledger occ "sm1.deferredExpired.repairIntroducedDefect"
            | .chronicChurnBreach _ _ => .ok ()
          | .eliminationFalsified _ falsifyingOcc =>
            validateOccurrenceInLedgerAuthors ledger falsifyingOcc "sm1.eliminationFalsified.falsifyingOccurrence"
          | .eliminatedUpstream _ certifiedBy _ =>
            validateSnapshotAuthority ledger.ownership certifiedBy false sourceAuthors true
              "sm1.eliminatedUpstream.certifiedBy"
          | .deferredActive _ certifiedBy originOcc =>
            if seenList != [originOcc] || r.repairIntroducedCount > 0 || r.isChronicChurnActive then
              .error (.invalidSnapshotState
                s!"sm1.deferredActive violates deferral-expiry irreversibility for {r.source.render} in snapshot")
            else
              validateSnapshotAuthority ledger.ownership certifiedBy false sourceAuthors false
                "sm1.deferredActive.certifiedBy"
          | .ownerAcceptedRisk acceptedBy _ =>
            let acceptedAuthors :=
              (sourceAuthors ++
                defectsAuthorsForSource snap ledger r.source fun d =>
                  match d.systemicClosure with
                  | some (.ownerAcceptedRisk _ acc _) => acc.actor == acceptedBy.actor
                  | _ => false).eraseDups
            validateSnapshotAuthority ledger.ownership acceptedBy true acceptedAuthors false
              "sm1.ownerAcceptedRisk.acceptedBy"
          | .reopenedByOwner priorAcceptedBy reopenedBy _ =>
            let priorAcceptedAuthors :=
              (sourceAuthors ++
                defectsAuthorsForSource snap ledger r.source fun d =>
                  match d.systemicClosure with
                  | some (.ownerAcceptedRisk _ acc _) => acc.actor == priorAcceptedBy.actor
                  | _ => false).eraseDups
            let reopenAuthors :=
              (sourceAuthors ++
                defectsAuthorsForSource snap ledger r.source fun d =>
                  match d.systemicClosure with
                  | some (.ownerAcceptedRisk _ acc _) =>
                    acc.actor == priorAcceptedBy.actor || acc.actor == reopenedBy.actor
                  | _ => false).eraseDups
            match validateSnapshotAuthority ledger.ownership priorAcceptedBy true priorAcceptedAuthors false
              "sm1.reopenedByOwner.priorAcceptedBy" with
            | .error err => .error err
            | .ok () =>
              validateSnapshotAuthority ledger.ownership reopenedBy true reopenAuthors false
                "sm1.reopenedByOwner.reopenedBy"
        match stateRes with
        | .error err => .error err
        | .ok () =>
          match r.watermark with
          | none => .ok ()
          | some wm =>
            if wm.source != r.source then
              .error (.invalidSnapshotState "watermark source mismatch in snapshot")
            else if wm.acknowledgedCount > r.totalDistinctOccurrences then
              .error (.invalidSnapshotState "watermark acknowledgedCount exceeds seen occurrences")
            else
              let wmAuthors :=
                (sourceAuthors ++
                  defectsAuthorsForSource snap ledger r.source fun d =>
                    match d.systemicClosure with
                    | some (.ownerAcceptedRisk _ acc _) => acc.actor == wm.acknowledgedBy.actor
                    | some (.eliminatedUpstream _ _ cert _) => cert.actor == wm.acknowledgedBy.actor
                    | _ => false).eraseDups
              validateSnapshotAuthority ledger.ownership wm.acknowledgedBy true wmAuthors false
                "sm1.watermark.acknowledgedBy"

def validateSnapshotChangeRecord (ledger : RepoLedger) (c : ChangeRecord) :
    Except RehydrationError Unit :=
  if c.repo != ledger.repo then
    .error (.crossRepoEntry ledger.repo c.repo)
  else
    match ledger.changeAuthors.find? (fun p => p.1 == c.changeId) with
    | none =>
      .error (.invalidSnapshotState s!"missing ledger.changeAuthors entry for {c.changeId.value} in snapshot")
    | some (_, recorded) =>
      allExcept
        (fun a =>
          if recorded.contains a then .ok ()
          else .error (.invalidSnapshotState s!"author {a.value} missing from monotonic ledger.changeAuthors in snapshot"))
        c.authorsAndFixers.toList

def validateSnapshotBranchDefect (ledger : RepoLedger) (br : BranchRunState)
    (brAllChanges : List ChangeRecord) (d : ChangeDefect) : Except RehydrationError Unit :=
  match allExcept
    (fun cid =>
      if br.sweptChanges.contains cid then .ok ()
      else .error (.invalidSnapshotState s!"defect {d.defectId.value} attributed to unswept change {cid.value} in snapshot"))
    d.attributedChanges.changes.toList with
  | .error err => .error err
  | .ok () => validateSnapshotDefect ledger brAllChanges d

def validateSnapshotStagedProposal (snap : Snapshot) (ledger : RepoLedger) (br : BranchRunState)
    (brAllChanges : List ChangeRecord) (p : PersistedClosureProposal) : Except RehydrationError Unit :=
  match br.defects.find? (fun d => d.defectId == p.defectId) with
  | none =>
    .error (.invalidSnapshotState "staged closure references unknown active defect in snapshot")
  | some d =>
    let requireOwner :=
      (match p.instanceAction with
        | .requestScopedShippedException _ => true
        | .fixedBeforeLanding => false) ||
      (match p.systemicAction with
        | .requestOwnerAcceptedRisk _ => true
        | _ => false) ||
      p.churnAck.isSome
    let forElim :=
      match p.systemicAction with
      | .proposeEliminatedUpstream _ _ => true
      | _ => false
    let sourceWide :=
      forElim ||
      p.churnAck.isSome ||
      (match p.systemicAction with
        | .requestOwnerAcceptedRisk _ | .proposeDeferredWithinBounds _ => true
        | _ => false)
    let baseAuthors :=
      if sourceWide then
        (eliminationAuthorsForSourceInSnapshot snap ledger d.source ++
          lookupLedgerAuthors ledger d.attributedChanges brAllChanges).eraseDups
      else
        lookupLedgerAuthors ledger d.attributedChanges brAllChanges
    let authors :=
      match p.fixerActor with
      | some fx => (fx :: baseAuthors).eraseDups
      | none => baseAuthors
    validateSnapshotAuthority ledger.ownership p.certifierRecord requireOwner authors forElim
      "stagedClosures.certifierRecord"

def validateSnapshotPhaseConsistency (ledger : RepoLedger) (br : BranchRunState)
    (expectedOverride : Bool) : Except RehydrationError Unit :=
  let closedCheck : Except RehydrationError Unit :=
    if !requiresClosedDefectsForPhase br.phase then
      .ok ()
    else if !br.stagedClosures.isEmpty then
      .error (.invalidSnapshotState "stagedClosures must be empty in publish/CI/terminal phase")
    else
      allExcept
        (fun d =>
          if !d.isClosed then
            .error (.invalidSnapshotState s!"unclosed defect {d.defectId.value} forbidden in publish/CI/terminal phase")
          else
            match ledger.sm1.find? (fun r => r.source == d.source) with
            | none =>
              .error (.invalidSnapshotState s!"missing SM1 record for {d.source.render} in publish/CI/terminal phase")
            | some sm1Rec =>
              if sm1Rec.state == .defectDetected then
                .error (.invalidSnapshotState
                  s!"closed defect {d.defectId.value} incompatible with SM1 defectDetected state in publish/CI/terminal phase")
              else
                .ok ())
        br.defects
  match closedCheck with
  | .error err => .error err
  | .ok () =>
    match br.phase with
    | .parkedForOwner _ (.clearVerifyNoSurface _ rem) =>
      if !rem.contains .lint then
        .error (.invalidSnapshotState "parked clearVerifyNoSurface snapshot missing required .lint step in pendingRecheck")
      else
        .ok ()
    | .cleanPass _ _
    | .awaitingEffect _ (.afterCleanup (.cleanPass _ _))
    | .parkedForOwner _ (.resumeCleanup (.cleanPass _ _)) =>
      if !br.defects.isEmpty || expectedOverride then
        .error (.invalidSnapshotState "cleanPass phase inconsistent with active defects/override in snapshot")
      else
        .ok ()
    | .passedWithClosure _ _ ov
    | .awaitingEffect _ (.afterCleanup (.passedWithClosure _ _ ov))
    | .parkedForOwner _ (.resumeCleanup (.passedWithClosure _ _ ov)) =>
      if (br.defects.isEmpty && !expectedOverride) || ov != expectedOverride then
        .error (.invalidSnapshotState "passedWithClosure inconsistent with active defects/override in snapshot")
      else
        .ok ()
    | _ => .ok ()

def validatePendingEffectCommand (ledger : RepoLedger) (br : BranchRunState) :
    EffectCommand → Except RehydrationError Unit
  | .loadTrustedPolicy r _ =>
    if r != ledger.repo then .error (.crossRepoEntry ledger.repo r) else .ok ()
  | .prepareWorktree rid r _ _
  | .prepareResweepWorktree rid r _ _ _ =>
    if r != ledger.repo then .error (.crossRepoEntry ledger.repo r)
    else if rid != br.runId then .error (.invalidSnapshotState "pendingEffect command runId mismatch in snapshot")
    else .ok ()
  | .invokeNeutralizedAgent spec =>
    if spec.runId != br.runId then .error (.invalidSnapshotState "pendingEffect command runId mismatch in snapshot")
    else .ok ()
  | .runTrustedCommand rid _ _ =>
    if rid != br.runId then .error (.invalidSnapshotState "pendingEffect command runId mismatch in snapshot")
    else .ok ()
  | .verifyUpstreamCommit rid r src _ _ =>
    if r != ledger.repo then .error (.crossRepoEntry ledger.repo r)
    else if src.repo != ledger.repo then .error (.crossRepoEntry ledger.repo src.repo)
    else if rid != br.runId then .error (.invalidSnapshotState "pendingEffect command runId mismatch in snapshot")
    else .ok ()
  | .preparePublishFacts rid r _ _ =>
    if r != ledger.repo then .error (.crossRepoEntry ledger.repo r)
    else if rid != br.runId then .error (.invalidSnapshotState "pendingEffect command runId mismatch in snapshot")
    else .ok ()
  | .writePrePushAttestation rid _ _
  | .pushWithSafety rid _
  | .publishPullRequest rid _ _ _ _
  | .pollForgeCI rid _ _
  | .cleanupWorktree rid _ =>
    if rid != br.runId then .error (.invalidSnapshotState "pendingEffect command runId mismatch in snapshot")
    else .ok ()

def validatePendingEffectCompatibility
    (tag : EffectTag)
    (cmd : EffectCommand)
    (tgt : EffectResumeTarget) : Except RehydrationError Unit :=
  match tag, cmd, tgt with
  | .loadPolicy, .loadTrustedPolicy _ _, .afterPolicyLoad => .ok ()
  | .prepareWorktree, .prepareWorktree _ _ _ _, .afterWorktreePrepare => .ok ()
  | .prepareResweep, .prepareResweepWorktree _ _ _ _ _, .afterResweepWorktree _ _ _ _ => .ok ()
  | .sweepRebase, .runTrustedCommand _ .rebase _, .afterRebase _ _ => .ok ()
  | .repairCommit, .invokeNeutralizedAgent spec, .afterRepairCommit _ _ _ =>
    match spec.turnKind with
    | .fixerRepair _ _ => .ok ()
    | _ => .error (.invalidSnapshotState "pendingEffect repairCommit command must use fixerRepair turnKind")
  | .verifyUpstreamCommit, .verifyUpstreamCommit _ _ _ _ _, .afterVerifyUpstreamCommit _ _ _ _ _ _ _ => .ok ()
  | .preparePublishFacts, .preparePublishFacts _ _ _ _, .afterPublishFacts _ => .ok ()
  | .prePushAttest, .writePrePushAttestation _ _ _, .afterPrePushAttestation _ _ _ => .ok ()
  | .pushSafety, .pushWithSafety _ _, .afterPush _ _ _ => .ok ()
  | .publishPr, .publishPullRequest _ _ _ _ _, .afterPublishPR _ => .ok ()
  | .cleanupWorktree, .cleanupWorktree _ _, .afterCleanup _ => .ok ()
  | _, _, _ =>
    .error (.invalidSnapshotState
      s!"pendingEffect tag/command/target mismatch in snapshot ({tag.wireName})")

def validateSnapshotCustody (custody : Option WorktreeCustodyState) :
    Except RehydrationError Unit :=
  match custody with
  | none | some (.userOwned _) | some (.custodyReturned _ _) => .ok ()
  | some (.pipelineOwned wtId _ _ _)
  | some (.pushInProgress wtId _ _ _)
  | some (.strandedRecoverable wtId _ _ _) =>
    let trimmed := trimStr wtId
    if trimmed.isEmpty || hasForbiddenControl wtId false then
      .error (.invalidSnapshotState "custody worktreeId must be non-empty without control characters in snapshot")
    else
      .ok ()

def validateSnapshotBranchRun (snap : Snapshot) (ledger : RepoLedger) (br : BranchRunState) :
    Except RehydrationError Unit :=
  if br.changes.isEmpty then
    .error (.invalidSnapshotState "branchRun must contain at least one ChangeRecord in snapshot")
  else
    let polRes : Except RehydrationError Unit :=
      match br.policy with
      | none => .ok ()
      | some pol =>
        if pol.repo != ledger.repo then
          .error (.crossRepoEntry ledger.repo pol.repo)
        else if pol.trustedDefaultBranch != br.branch.defaultBranch then
          .error (.invalidSnapshotState "policy trustedDefaultBranch mismatch in snapshot")
        else
          .ok ()
    match polRes with
    | .error err => .error err
    | .ok () =>
      let brAllChanges := br.changes ++ br.ejectedChanges
      let brAllChangeIds := brAllChanges.map (·.changeId)
      if brAllChangeIds.eraseDups.length != brAllChangeIds.length then
        .error (.invalidSnapshotState
          "duplicate or overlapping changeId across branchRun changes and ejectedChanges in snapshot")
      else
        match allExcept (validateSnapshotChangeRecord ledger) brAllChanges with
        | .error err => .error err
        | .ok () =>
          match allExcept (validateSnapshotBranchDefect ledger br brAllChanges) br.defects with
          | .error err => .error err
          | .ok () =>
            match allExcept
              (fun k =>
                if k.repo != ledger.repo then .error (.crossRepoEntry ledger.repo k.repo)
                else if k.runId != br.runId then .error (.invalidSnapshotState "settledEffect runId mismatch in snapshot")
                else if k.seqNo > snap.state.seqNo then .error (.nonMonotonicSequence snap.state.seqNo k.seqNo)
                else .ok ())
              br.settledEffects with
            | .error err => .error err
            | .ok () =>
              let pendingRes : Except RehydrationError Unit :=
                match br.phase with
                | .awaitingEffect p tgt =>
                  if p.idempotencyKey.repo != ledger.repo then
                    .error (.crossRepoEntry ledger.repo p.idempotencyKey.repo)
                  else if p.idempotencyKey.runId != br.runId then
                    .error (.invalidSnapshotState "pendingEffect runId mismatch in snapshot")
                  else if p.idempotencyKey.seqNo > snap.state.seqNo then
                    .error (.nonMonotonicSequence snap.state.seqNo p.idempotencyKey.seqNo)
                  else if br.settledEffects.contains p.idempotencyKey then
                    .error (.invalidSnapshotState "pendingEffect idempotencyKey already settled in snapshot")
                  else
                    match validatePendingEffectCommand ledger br p.command with
                    | .error err => .error err
                    | .ok () =>
                      match validatePendingEffectCompatibility p.idempotencyKey.tag p.command tgt with
                      | .error err => .error err
                      | .ok () =>
                        match tgt with
                        | .afterVerifyUpstreamCommit src _ _ certRec churnAck _ _ =>
                          if src.repo != ledger.repo then
                            .error (.crossRepoEntry ledger.repo src.repo)
                          else if !ledger.sm1.any (fun r => r.source == src) then
                            .error (.invalidSnapshotState
                              s!"missing SM1 record for {src.render} in afterVerifyUpstreamCommit")
                          else
                            let elimAuthors := eliminationAuthorsForSourceInSnapshot snap ledger src
                            validateSnapshotAuthority ledger.ownership certRec churnAck.isSome elimAuthors true
                              "afterVerifyUpstreamCommit.certRec"
                        | _ => .ok ()
                | _ => .ok ()
              match pendingRes with
              | .error err => .error err
              | .ok () =>
                let stagedRes : Except RehydrationError Unit :=
                  if br.stagedClosures.isEmpty then
                    .ok ()
                  else if !allowStagedClosuresInPhase br.phase then
                    .error (.invalidSnapshotState "non-empty stagedClosures forbidden in snapshot phase")
                  else
                    let stagedIds := br.stagedClosures.map (·.defectId)
                    if stagedIds.eraseDups.length != stagedIds.length then
                      .error (.invalidSnapshotState "duplicate defectId in stagedClosures in snapshot")
                    else
                      allExcept (validateSnapshotStagedProposal snap ledger br brAllChanges) br.stagedClosures
                match stagedRes with
                | .error err => .error err
                | .ok () =>
                  let expectedOverride := hasBranchRunOverride br
                  if br.passedWithOverride != expectedOverride then
                    .error (.invalidSnapshotState
                      "passedWithOverride inconsistent with active defects/CI override in snapshot")
                  else
                    match validateSnapshotCustody br.custody with
                    | .error err => .error err
                    | .ok () => validateSnapshotPhaseConsistency ledger br expectedOverride

def validateSnapshotGateEscape (ledger : RepoLedger) (esc : GateEscape) :
    Except RehydrationError Unit :=
  if esc.repo != ledger.repo then
    .error (.crossRepoEntry ledger.repo esc.repo)
  else if esc.source.repo != ledger.repo then
    .error (.crossRepoEntry ledger.repo esc.source.repo)
  else if !ledger.passedChangeSets.contains esc.originChangeSetId then
    .error (.invalidSnapshotState "gate escape references unpassed ChangeSet in snapshot")
  else
    validateOccurrenceInLedgerAuthors ledger esc.attributedChanges "gateEscape.attributedChanges"

def formatOwnershipDiagnosticSummary (o : RepoOwnership) : String :=
  let ownersStr := String.intercalate ", " (o.owners.toList.map (·.value))
  s!"owners=[{ownersStr}], human_only_governance={o.humanOnlyGovernance}"

def formatSnapshotOwnershipMismatch (expectedOwnership persistedOwnership : RepoOwnership) : String :=
  let base :=
    s!"snapshot ownership does not match expected repository ownership: expected {formatOwnershipDiagnosticSummary expectedOwnership}; persisted {formatOwnershipDiagnosticSummary persistedOwnership}"
  if expectedOwnership.humanOnlyGovernance && !persistedOwnership.humanOnlyGovernance then
    base ++ " (omit --human-only unless this repository uses human-only governance)"
  else
    base

def validatePersistedSnapshot (expectedOwnership : RepoOwnership) (snap : Snapshot) :
    Except RehydrationError Snapshot :=
  if snap.schemaVersion != currentSchemaVersion then
    .error (.invalidSnapshotState s!"unsupported schema version {snap.schemaVersion}, expected {currentSchemaVersion}")
  else if snap.repo != expectedOwnership.repo then
    .error (.crossRepoEntry expectedOwnership.repo snap.repo)
  else
    let ledger := snap.state.ledger
    if ledger.repo != expectedOwnership.repo then
      .error (.crossRepoEntry expectedOwnership.repo ledger.repo)
    else if ledger.ownership != expectedOwnership then
      .error (.persistedAuthorityInvalid (formatSnapshotOwnershipMismatch expectedOwnership ledger.ownership))
    else if snap.state.seqNo != snap.snapshotSeq then
      .error (.nonMonotonicSequence snap.snapshotSeq snap.state.seqNo)
    else
      let branchNames := snap.state.branchRuns.map (·.branch.branch)
      if branchNames.eraseDups.length != branchNames.length then
        .error (.invalidSnapshotState "duplicate branch entry in snapshot branchRuns")
      else
        let runIds := snap.state.branchRuns.map (·.runId)
        if runIds.eraseDups.length != runIds.length then
          .error (.invalidSnapshotState "duplicate runId in snapshot branchRuns")
        else
          let nonTerminalChanges :=
            (snap.state.branchRuns.filter fun br => !br.phase.isTerminal).flatMap fun br =>
              br.changes.map (·.changeId)
          if nonTerminalChanges.eraseDups.length != nonTerminalChanges.length then
            .error (.invalidSnapshotState "changeId active in multiple non-terminal branchRuns in snapshot")
          else
            let ledgerAuthorKeys := ledger.changeAuthors.map (·.1)
            if ledgerAuthorKeys.eraseDups.length != ledgerAuthorKeys.length then
              .error (.invalidSnapshotState "duplicate changeId in ledger.changeAuthors in snapshot")
            else
              let sm1Sources := ledger.sm1.map (·.source)
              if sm1Sources.eraseDups.length != sm1Sources.length then
                .error (.invalidSnapshotState "duplicate DefectSource in sm1 table in snapshot")
              else
                match allExcept (validateSnapshotSM1Record snap ledger) ledger.sm1 with
                | .error err => .error err
                | .ok () =>
                  let allDefects := ledger.ejectedDefects ++ snap.state.branchRuns.flatMap (·.defects)
                  let allDefectIds := allDefects.map (·.defectId)
                  if allDefectIds.eraseDups.length != allDefectIds.length then
                    .error (.invalidSnapshotState "duplicate defectId across branchRuns and ejectedDefects in snapshot")
                  else
                    match allExcept (validateSnapshotDefect ledger []) ledger.ejectedDefects with
                    | .error err => .error err
                    | .ok () =>
                      match allExcept (validateSnapshotBranchRun snap ledger) snap.state.branchRuns with
                      | .error err => .error err
                      | .ok () =>
                        match allExcept (validateSnapshotGateEscape ledger) ledger.gateEscapes with
                        | .error err => .error err
                        | .ok () => .ok snap

def maxExplicitPRTitleChars : Nat := 256
def maxSynthesizedPRTitleChars : Nat := 72

def conventionalCommitTypes : List String :=
  [ "feat", "fix", "docs", "style", "refactor", "perf",
    "test", "build", "ci", "chore", "revert" ]

def isConventionalPrefixChars (cs : List Char) : Bool :=
  match cs.reverse with
  | ':' :: beforeColonRev =>
    let body :=
      match beforeColonRev with
      | '!' :: restRev => restRev.reverse
      | _ => beforeColonRev.reverse
    let typeChars := body.takeWhile isAsciiLetter
    let typeName := String.ofList typeChars
    if typeChars.isEmpty || !conventionalCommitTypes.contains typeName then false
    else
      match body.drop typeChars.length with
      | [] => true
      | '(' :: afterOpen =>
        match afterOpen.reverse with
        | ')' :: scopeRev =>
          !scopeRev.isEmpty && scopeRev.all (fun c =>
            isAsciiLetter c || isAsciiDigit c || c == '-' || c == '_' || c == '/' || c == '.' || c == ',')
        | _ => false
      | _ => false
  | _ => false

def isConventionalPrefixToken (tok : String) : Bool :=
  isConventionalPrefixChars tok.toList

def isTrailingTitleSeparator (c : Char) : Bool :=
  c == ',' || c == ';' || c == ':' || c == '-' || c == '/' ||
  c == '+' || c == '&' || c == '|' || c == '(' || c == '[' || c == '{' ||
  isUnicodeWhitespace c

def trimWhitespaceChars (cs : List Char) : List Char :=
  let noLead := cs.dropWhile isUnicodeWhitespace
  (noLead.reverse.dropWhile isUnicodeWhitespace).reverse

def trimTrailingTitleSeparatorsChars (cs : List Char) : List Char :=
  (cs.reverse.dropWhile isTrailingTitleSeparator).reverse

def trimTrailingTitleSeparators (s : String) : String :=
  String.ofList (trimTrailingTitleSeparatorsChars s.toList)

def splitLinesChars (cs : List Char) : List (List Char) :=
  let rec go (xs : List Char) (curRev : List Char) (accRev : List (List Char)) : List (List Char) :=
    match xs with
    | [] => (curRev.reverse :: accRev).reverse
    | '\r' :: '\n' :: rest => go rest [] (curRev.reverse :: accRev)
    | '\r' :: rest => go rest [] (curRev.reverse :: accRev)
    | '\n' :: rest => go rest [] (curRev.reverse :: accRev)
    | c :: rest => go rest (c :: curRev) accRev
  go cs [] []

def splitWordsChars (cs : List Char) : List (List Char) :=
  let rec go (xs : List Char) (curRev : List Char) (accRev : List (List Char)) : List (List Char) :=
    match xs with
    | [] =>
      let acc' := if curRev.isEmpty then accRev else curRev.reverse :: accRev
      acc'.reverse
    | c :: rest =>
      if isUnicodeWhitespace c then
        let acc' := if curRev.isEmpty then accRev else curRev.reverse :: accRev
        go rest [] acc'
      else
        go rest (c :: curRev) accRev
  go cs [] []

def joinWithSpaceChars : List (List Char) → List Char
  | [] => []
  | [w] => w
  | w :: rest => w ++ (' ' :: joinWithSpaceChars rest)

def hasConventionalCommitSubjectChars (cs : List Char) : Bool :=
  match splitWordsChars (trimWhitespaceChars cs) with
  | w0 :: w1 :: rest =>
    isConventionalPrefixChars w0 &&
    (w1 :: rest).any (fun w => !(trimTrailingTitleSeparatorsChars w).isEmpty)
  | _ => false

def hasConventionalCommitSubject (line : String) : Bool :=
  hasConventionalCommitSubjectChars line.toList

def countLeadingCharCore (c : Char) : List Char → Nat
  | [] => 0
  | x :: xs => if x == c then 1 + countLeadingCharCore c xs else 0

def isMarkdownHeadingPrefixChars (cs : List Char) : Bool :=
  let trimmed := trimWhitespaceChars cs
  let hashes := countLeadingCharCore '#' trimmed
  if hashes >= 1 && hashes <= 6 then
    match trimmed.drop hashes with
    | [] => true
    | c :: _ => isUnicodeWhitespace c
  else
    false

def isMarkdownHeadingPrefix (line : String) : Bool :=
  isMarkdownHeadingPrefixChars line.toList

def stripTrailingAtxHashesChars (cs : List Char) : List Char :=
  let trimmed := trimWhitespaceChars cs
  let rev := trimmed.reverse
  let trailHashes := countLeadingCharCore '#' rev
  if trailHashes == 0 then
    trimmed
  else
    match rev.drop trailHashes with
    | [] => []
    | c :: rest =>
      if isUnicodeWhitespace c then
        trimWhitespaceChars (c :: rest).reverse
      else
        trimmed

def stripMarkdownHeadingPrefixChars (cs : List Char) : List Char :=
  let trimmed := trimWhitespaceChars cs
  let hashes := countLeadingCharCore '#' trimmed
  if hashes >= 1 && hashes <= 6 then
    match trimmed.drop hashes with
    | [] => []
    | c :: rest =>
      if isUnicodeWhitespace c then
        stripTrailingAtxHashesChars rest
      else
        trimmed
  else
    trimmed

def stripMarkdownHeadingPrefix (line : String) : String :=
  String.ofList (stripMarkdownHeadingPrefixChars line.toList)

def isInternalGateCommitSubject (subj : String) : Bool :=
  let cleaned := trimStr subj
  cleaned == "style(vandv): mechanical format normalization" ||
  cleaned == "fix(vandv): pass-1 lint repair" ||
  strStartsWith cleaned "fix(vandv): repair "

def isTitleLineBreakChar (c : Char) : Bool :=
  c == '\n' || c == '\r' || c.val == 0x2028 || c.val == 0x2029

def hasTitleLineBreak (raw : String) : Bool :=
  raw.toList.any isTitleLineBreakChar

def decodeExplicitPRTitle (field raw : String) : Except DecodeError String :=
  if hasTitleLineBreak raw then
    .error (.schemaViolation field s!"'{field}' must be single-line")
  else if hasForbiddenControl raw false then
    .error (.controlCharacters field)
  else
    let trimmed := trimStr raw
    if trimmed.isEmpty then
      .error (.emptyValue field)
    else if trimmed.length > maxExplicitPRTitleChars then
      .error (.tooLong field trimmed.length maxExplicitPRTitleChars)
    else
      .ok trimmed

def decodePRNarrativeDraftTitle (field raw : String) : Except DecodeError String :=
  match decodeExplicitPRTitle field raw with
  | .error err => .error err
  | .ok validated =>
    if isMarkdownHeadingPrefix validated then
      .error (.schemaViolation field s!"'{field}' must not start with a Markdown heading marker ('#')")
    else
      .ok validated

def stripUnclosedDelimitersChars (cs : List Char) : List Char :=
  let rec go (xs : List Char) (idx : Nat) (stack : List (Char × Nat)) : List (Char × Nat) :=
    match xs with
    | [] => stack
    | c :: rest =>
      match stack with
      | ('"', _) :: tail =>
        if c == '"' then go rest (idx + 1) tail
        else go rest (idx + 1) stack
      | ('`', _) :: tail =>
        if c == '`' then go rest (idx + 1) tail
        else go rest (idx + 1) stack
      | _ =>
        if c == '(' then go rest (idx + 1) ((')', idx) :: stack)
        else if c == '[' then go rest (idx + 1) ((']', idx) :: stack)
        else if c == '{' then go rest (idx + 1) (('}', idx) :: stack)
        else if c == '"' || c == '`' then go rest (idx + 1) ((c, idx) :: stack)
        else if c == ')' || c == ']' || c == '}' then
          match stack with
          | (expected, _) :: tail =>
            if c == expected then go rest (idx + 1) tail
            else go rest (idx + 1) stack
          | [] => go rest (idx + 1) stack
        else
          go rest (idx + 1) stack
  let remaining := go cs 0 []
  match remaining.reverse with
  | [] => cs
  | (_, earliestIdx) :: _ => cs.take earliestIdx

def stripUnclosedDelimiters (s : String) : String :=
  String.ofList (stripUnclosedDelimitersChars s.toList)

def asciiLowerCharCore (c : Char) : Char :=
  if 'A' <= c && c <= 'Z' then Char.ofNat (c.toNat + 32) else c

def trailingTitleConnectorWords : List String :=
  [ "a", "an", "and", "as", "at", "but", "by", "for", "from",
    "in", "instead", "into", "of", "on", "or", "over", "per",
    "that", "the", "to", "under", "via", "with", "without" ]

def isTrailingTitleConnectorChars (cs : List Char) : Bool :=
  trailingTitleConnectorWords.contains (String.ofList (cs.map asciiLowerCharCore))

def stripTrailingConnectorsAndSepsChars (cs : List Char) : List Char :=
  let rec go (revWords : List (List Char)) : List (List Char) :=
    match revWords with
    | [] => []
    | w :: rest =>
      let wClean := trimTrailingTitleSeparatorsChars w
      if wClean.isEmpty || isTrailingTitleConnectorChars wClean then
        go rest
      else
        wClean :: rest
  let trimmed := trimTrailingTitleSeparatorsChars cs
  let words := splitWordsChars trimmed
  trimTrailingTitleSeparatorsChars (joinWithSpaceChars (go words.reverse).reverse)

def firstCleanTitleChars (cs : List Char) : List Char :=
  match (splitLinesChars cs).findSome? (fun line =>
    let stripped := stripMarkdownHeadingPrefixChars line
    let cleaned := joinWithSpaceChars (splitWordsChars stripped)
    if cleaned.isEmpty then none else some cleaned) with
  | some line => line
  | none => []

def firstCleanTitleLine (raw : String) : String :=
  String.ofList (firstCleanTitleChars raw.toList)

def takeWordsCharsWithinLimit (maxLen : Nat) (words : List (List Char)) : List (List Char) :=
  let rec go (accRev : List (List Char)) (curLen : Nat) : List (List Char) → List (List Char)
    | [] => accRev.reverse
    | w :: rest =>
      let wLen := w.length
      let added := if accRev.isEmpty then wLen else curLen + 1 + wLen
      if added <= maxLen then
        go (w :: accRev) added rest
      else
        accRev.reverse
  go [] 0 words

def cleanTruncatedSegmentChars (seg : List Char) : List Char :=
  let noUnclosed := stripUnclosedDelimitersChars seg
  let noTrailSep := trimTrailingTitleSeparatorsChars noUnclosed
  let noConnectors := stripTrailingConnectorsAndSepsChars noTrailSep
  if !noConnectors.isEmpty then
    noConnectors
  else
    noTrailSep

def truncateTitleChars (cleaned : List Char) (maxLen : Nat) : List Char :=
  if cleaned.length <= maxLen then
    cleaned
  else
    let words := splitWordsChars cleaned
    let kept := takeWordsCharsWithinLimit maxLen words
    let hardCut := cleaned.take maxLen
    match kept with
    | [] => hardCut
    | [onlyWord] =>
      if isConventionalPrefixChars onlyWord then hardCut
      else
        let trimmed := trimTrailingTitleSeparatorsChars (stripUnclosedDelimitersChars onlyWord)
        if trimmed.isEmpty then onlyWord else trimmed
    | w0 :: rest =>
      if isConventionalPrefixChars w0 then
        let rawSubj := joinWithSpaceChars rest
        let cleanedSubj := cleanTruncatedSegmentChars rawSubj
        if !cleanedSubj.isEmpty then
          w0 ++ (' ' :: cleanedSubj)
        else
          let fallbackSubj := trimTrailingTitleSeparatorsChars rawSubj
          if fallbackSubj.isEmpty then hardCut
          else w0 ++ (' ' :: fallbackSubj)
      else
        let joined := joinWithSpaceChars kept
        let cleanedJoined := cleanTruncatedSegmentChars joined
        if !cleanedJoined.isEmpty then
          cleanedJoined
        else
          let fallbackJoined := trimTrailingTitleSeparatorsChars joined
          if fallbackJoined.isEmpty then joined else fallbackJoined

def sanitizeSingleLineTitle (raw : String) (fallback : String) (maxLen : Nat := maxSynthesizedPRTitleChars) : String :=
  let cleaned := firstCleanTitleChars raw.toList
  if !cleaned.isEmpty then
    String.ofList (truncateTitleChars cleaned maxLen)
  else
    let fbClean := firstCleanTitleChars fallback.toList
    if fbClean.isEmpty then
      String.ofList (truncateTitleChars "feat: update branch".toList maxLen)
    else
      String.ofList (truncateTitleChars fbClean maxLen)

def resolvePRTitlePure
    (titleOverride? : Option String)
    (draftTitle? : Option String)
    (headCommitSubject? : Option String)
    (firstIntent : String)
    (fallback : String)
    (maxLen : Nat := maxSynthesizedPRTitleChars) : String :=
  match titleOverride? with
  | some ov => ov
  | none =>
    match draftTitle? with
    | some dt => sanitizeSingleLineTitle dt fallback maxLen
    | none =>
      let intentChars := firstCleanTitleChars firstIntent.toList
      if !hasConventionalCommitSubjectChars intentChars then
        match headCommitSubject? with
        | some rawSubj =>
          let cleanSubjChars := joinWithSpaceChars (splitWordsChars (trimWhitespaceChars rawSubj.toList))
          if !hasTitleLineBreak rawSubj && !isMarkdownHeadingPrefix rawSubj &&
             hasConventionalCommitSubjectChars cleanSubjChars then
            sanitizeSingleLineTitle (String.ofList cleanSubjChars) fallback maxLen
          else
            sanitizeSingleLineTitle firstIntent fallback maxLen
        | none =>
          sanitizeSingleLineTitle firstIntent fallback maxLen
      else
        sanitizeSingleLineTitle firstIntent fallback maxLen

end

end VandVCore
