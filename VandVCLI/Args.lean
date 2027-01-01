module

public import VandVShell.Admit
public import VandVShell.Custody

@[expose] public section

namespace VandVCLI

def exitOk : UInt32 := 0
def exitFailed : UInt32 := 1
def exitUsage : UInt32 := 2
def exitParked : UInt32 := 10
def exitContention : UInt32 := 11

def unifiedSubcommands : List String :=
  [ "init",
    "admit-push",
    "run",
    "respond",
    "status",
    "logs",
    "sync",
    "abort",
    "eject-change",
    "gate-escape",
    "stats",
    "doctor",
    "admit",
    "gc",
    "migrate",
    "capabilities" ]

def cliUsageText : String :=
  "Usage: vandv <command> [options]\n\n" ++
  "Commands:\n" ++
  "  vandv --version | -V\n" ++
  "  vandv --help | -h\n" ++
  "  vandv capabilities [--json]\n" ++
  "  vandv init [--repo <path>] [--remote <name>] [--upstream <name>] [--default-branch <name>] [--json]\n" ++
  "  vandv admit-push [--repo-id <id>] [--default-branch <name>] [--gate-dir <path>] [--json]\n" ++
  "  vandv run (--intent <text> | --intent-file <path>) [--title <text>] [--change <spec>]... [--closes <ref>]...\n" ++
  "            [--branch <b|current>] [--repo <path>] [--remote <name>] [--default-branch <name>]\n" ++
  "            [--author <actor>]... [--owner <actor>]... [--human-only] [--json]\n" ++
  "  vandv respond [--run <id>] [--branch <b|current>] [--action fix|approve|abort|retry]\n" ++
  "                [--two-part-proposal <json>]... [--two-part-proposals-file <path>]\n" ++
  "                [--owner-resolution <json>]... [--owner-resolutions-file <path>]\n" ++
  "                [--reason <text>] [--fixer <actor>] [--external]\n" ++
  "                [--actor <actor>] [--owner <actor>]... [--principal human-owner|authorized-owner-coordinator]\n" ++
  "                [--human-only] [--repo <path>] [--remote <name>] [--default-branch <name>] [--json]\n" ++
  "  vandv status ([--branch <b|current>] [--run <id>] | --all) [--repo <path>] [--remote <name>] [--json]\n" ++
  "  vandv logs [--run <id>] [--branch <b|current>] [--repo <path>] [--all] [--json]\n" ++
  "  vandv sync [--recover | --keep-local | --adopt-published] [--branch <b|current>] [--repo <path>]\n" ++
  "             [--remote <name>] [--default-branch <name>] [--owner <actor>]... [--human-only] [--json]\n" ++
  "  vandv abort [--run <id>] [--branch <b|current>] --reason <text> [--repo <path>]\n" ++
  "              [--remote <name>] [--default-branch <name>] [--actor <actor>] [--owner <actor>]...\n" ++
  "              [--principal human-owner|authorized-owner-coordinator] [--human-only] [--json]\n" ++
  "  vandv eject-change --change <id> [--run <id>] [--branch <b|current>] --reason <text> [--repo <path>]\n" ++
  "                     [--remote <name>] [--default-branch <name>] [--actor <actor>] [--owner <actor>]...\n" ++
  "                     [--principal human-owner|authorized-owner-coordinator] [--human-only] [--json]\n" ++
  "  vandv gate-escape --defect <id> --commit <sha> --reason <text> [--changeset <id>] [--change <id>]...\n" ++
  "                    [--defect-class <class>] [--scope <kind:value>] [--repo <path>]\n" ++
  "                    [--remote <name>] [--default-branch <name>] [--owner <actor>]... [--human-only] [--json]\n" ++
  "  vandv stats --fv [--repo <path>] [--json]\n" ++
  "  vandv doctor [--repo <path>] [--json]\n" ++
  "  vandv admit status [--json]\n" ++
  "  vandv admit --memory <size> --limit <policy> [--timeout-ms <ms> | --timeout <dur>] -- <cmd...>\n" ++
  "  vandv gc [--retention-ms <ms>] [--repo <path>] [--remote <name>] [--json]\n" ++
  "  vandv migrate db --from <v1-db> [--dry-run] [--owner <actor>]... [--as-of-ms <ms>] [--json]\n" ++
  "  vandv migrate config --from <repo-or-file> [--write] [--json]\n\n" ++
  "Ownership & Principal Notes:\n" ++
  "  --principal human-owner|authorized-owner-coordinator selects the Fork 4 caller principal.\n" ++
  "  --owner and --human-only assert repo-level ownership; omit both on initialized repos to adopt\n" ++
  "  persisted ownership (inspect via 'vandv status --json'; explicit mismatch fails closed)."

def isPrintableAscii (c : Char) : Bool :=
  32 ≤ c.toNat && c.toNat ≤ 126

def sanitizeTerminalText (s : String) : String :=
  String.ofList (s.toList.map fun c => if isPrintableAscii c then c else '?')

structure InitOptions where
  repoPath : Option String := none
  gateRemote : String := "gate"
  upstreamRemote : String := "origin"
  defaultBranch : Option String := none
  json : Bool := false
  deriving @[expose] DecidableEq

structure AdmitPushOptions where
  repoId : Option String := none
  defaultBranch : Option String := none
  gateDir : Option String := none
  json : Bool := false
  deriving @[expose] DecidableEq

structure RunOptions where
  intent : Option String := none
  intentFile : Option String := none
  title : Option String := none
  changes : List String := []
  closes : List String := []
  branch : Option String := none
  repoPath : Option String := none
  remote : String := "origin"
  defaultBranch : Option String := none
  authors : List String := []
  owners : List String := []
  humanOnly : Bool := false
  json : Bool := false
  deriving @[expose] DecidableEq

inductive RespondAction where
  | fixAction
  | approveAction
  | abortAction
  | retryAction
  deriving @[expose] DecidableEq

structure RespondOptions where
  runId : Option String := none
  branch : Option String := none
  repoPath : Option String := none
  remote : String := "origin"
  defaultBranch : Option String := none
  action : Option RespondAction := none
  twoPartProposals : List String := []
  twoPartProposalsFile : Option String := none
  ownerResolutions : List String := []
  ownerResolutionsFile : Option String := none
  reason : Option String := none
  fixer : Option String := none
  externalFix : Bool := false
  actor : Option String := none
  owners : List String := []
  humanOnly : Bool := false
  principal : Option VandVCore.Principal := none
  json : Bool := false
  deriving @[expose] DecidableEq

inductive StatusSelector where
  | single (branch : Option String := none) (runId : Option String := none)
  | allNonTerminal
  deriving @[expose] DecidableEq

structure StatusOptions where
  selector : StatusSelector := .single none none
  repoPath : Option String := none
  remote : String := "origin"
  json : Bool := false
  deriving @[expose] DecidableEq

inductive StatusScopeState where
  | unspecified
  | single (branch : Option String) (runId : Option String)
  | allNonTerminal
  deriving @[expose] DecidableEq

structure StatusParseState where
  scope : StatusScopeState := .unspecified
  repoPath : Option String := none
  remote : String := "origin"
  json : Bool := false
  deriving @[expose] DecidableEq

structure LogsOptions where
  runId : Option String := none
  branch : Option String := none
  repoPath : Option String := none
  remote : String := "origin"
  showAll : Bool := false
  json : Bool := false
  deriving @[expose] DecidableEq

structure SyncOptions where
  mode : VandVShell.Custody.SyncRecoveryMode := .recover
  branch : Option String := none
  repoPath : Option String := none
  remote : String := "origin"
  defaultBranch : Option String := none
  owners : List String := []
  humanOnly : Bool := false
  json : Bool := false
  deriving @[expose] DecidableEq

structure AbortOptions where
  runId : Option String := none
  branch : Option String := none
  reason : String := ""
  repoPath : Option String := none
  remote : String := "origin"
  defaultBranch : Option String := none
  actor : Option String := none
  owners : List String := []
  humanOnly : Bool := false
  principal : Option VandVCore.Principal := none
  json : Bool := false
  deriving @[expose] DecidableEq

structure EjectChangeOptions where
  changeId : String := ""
  runId : Option String := none
  branch : Option String := none
  reason : String := ""
  repoPath : Option String := none
  remote : String := "origin"
  defaultBranch : Option String := none
  actor : Option String := none
  owners : List String := []
  humanOnly : Bool := false
  principal : Option VandVCore.Principal := none
  json : Bool := false
  deriving @[expose] DecidableEq

structure GateEscapeOptions where
  defectId : String := ""
  commitSha : String := ""
  reason : String := ""
  changeSetId : Option String := none
  changes : List String := []
  defectClass : Option String := none
  scope : Option String := none
  repoPath : Option String := none
  remote : String := "origin"
  defaultBranch : Option String := none
  owners : List String := []
  humanOnly : Bool := false
  json : Bool := false
  deriving @[expose] DecidableEq

structure StatsOptions where
  fv : Bool := false
  repoPath : Option String := none
  remote : String := "origin"
  json : Bool := false
  deriving @[expose] DecidableEq

structure DoctorOptions where
  repoPath : Option String := none
  remote : String := "origin"
  defaultBranch : Option String := none
  json : Bool := false
  deriving @[expose] DecidableEq

structure GcOptions where
  retentionMs : Option Nat := none
  repoPath : Option String := none
  remote : String := "origin"
  json : Bool := false
  deriving @[expose] DecidableEq

structure MigrateDbOptions where
  fromPath : Option String := none
  dryRun : Bool := false
  owners : List String := []
  asOfMs : Option Nat := none
  json : Bool := false
  deriving @[expose] DecidableEq

structure MigrateConfigOptions where
  fromPath : Option String := none
  write : Bool := false
  json : Bool := false
  deriving @[expose] DecidableEq

inductive Command where
  | version
  | help
  | capabilities (json : Bool)
  | init (opts : InitOptions)
  | admitPush (opts : AdmitPushOptions)
  | run (opts : RunOptions)
  | respond (opts : RespondOptions)
  | status (opts : StatusOptions)
  | logs (opts : LogsOptions)
  | sync (opts : SyncOptions)
  | abort (opts : AbortOptions)
  | ejectChange (opts : EjectChangeOptions)
  | gateEscape (opts : GateEscapeOptions)
  | stats (opts : StatsOptions)
  | doctor (opts : DoctorOptions)
  | admit (action : VandVShell.Admit.AdmitCliAction)
  | gc (opts : GcOptions)
  | migrateDb (opts : MigrateDbOptions)
  | migrateConfig (opts : MigrateConfigOptions)
  deriving @[expose] DecidableEq

def Command.wantsJson : Command → Bool
  | .version | .help => false
  | .capabilities j => j
  | .init o => o.json
  | .admitPush o => o.json
  | .run o => o.json
  | .respond o => o.json
  | .status o => o.json
  | .logs o => o.json
  | .sync o => o.json
  | .abort o => o.json
  | .ejectChange o => o.json
  | .gateEscape o => o.json
  | .stats o => o.json
  | .doctor o => o.json
  | .admit (.status j) => j
  | .admit (.run _ _ _ _ _) => false
  | .gc o => o.json
  | .migrateDb o => o.json
  | .migrateConfig o => o.json

def isHelpFlag (s : String) : Bool :=
  s == "--help" || s == "-h"

def splitFirstEqChars : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '=' :: rest, accRev => some (accRev.reverse, rest)
  | c :: rest, accRev => splitFirstEqChars rest (c :: accRev)

def splitFlagEq (arg : String) : Option (String × String) :=
  match arg.toList with
  | '-' :: '-' :: rest =>
    match splitFirstEqChars rest [] with
    | some (k, v) => some (String.ofList ('-' :: '-' :: k), String.ofList v)
    | none => none
  | _ => none

def isWaitFlag (arg : String) : Bool :=
  match arg.toList with
  | '-' :: '-' :: 'w' :: 'a' :: 'i' :: 't' :: [] => true
  | '-' :: '-' :: 'w' :: 'a' :: 'i' :: 't' :: '=' :: _ => true
  | _ => false

def checkForbiddenFlag (arg : String) : Except String Unit :=
  if isWaitFlag arg then
    .error "'--wait' polling flag does not exist in vandv; 'vandv run' executes synchronously in the foreground"
  else
    .ok ()

def parseCheckStepName (raw : String) : Except String VandVCore.CheckStep :=
  match VandVCore.asciiLower (VandVCore.trimStr raw) with
  | "rebase" => .ok .rebase
  | "review" => .ok .review
  | "document" => .ok .document
  | "verify" => .ok .verify
  | "lint" => .ok .lint
  | other => .error s!"unknown step '{sanitizeTerminalText other}' (expected rebase|review|document|verify|lint)"

def parseRespondAction (raw : String) : Except String RespondAction :=
  match VandVCore.asciiLower (VandVCore.trimStr raw) with
  | "fix" => .ok .fixAction
  | "approve" => .ok .approveAction
  | "abort" => .ok .abortAction
  | "retry" => .ok .retryAction
  | other => .error s!"unknown --action '{sanitizeTerminalText other}' (expected fix|approve|abort|retry)"

def parseOwnerPrincipal (raw : String) : Except String VandVCore.Principal :=
  match VandVCore.trimStr raw with
  | "human-owner" => .ok .humanOwner
  | "authorized-owner-coordinator" => .ok .authorizedOwnerCoordinator
  | other => .error s!"unsupported --principal '{sanitizeTerminalText other}' (expected human-owner|authorized-owner-coordinator)"

def parseBranchFlag (raw : String) : Option String :=
  let t := VandVCore.trimStr raw
  if t.isEmpty || t == "current" then none else some t

def parseStrictNatArg (flagName raw : String) : Except String Nat :=
  let t := VandVCore.trimStr raw
  match VandVShell.Admit.parseStrictNat t with
  | some n => .ok n
  | none => .error s!"{flagName} expects a non-negative integer, got '{sanitizeTerminalText raw}'"

inductive FlagKind (α : Type) where
  | boolFlag (apply : α → Except String α)
  | valueFlag (needMsg : String) (apply : α → String → Except String α)

def parseFlagLoop {α : Type}
    (cmdName : String)
    (classify : String → Option (FlagKind α))
    (finalize : α → Except String Command) :
    List String → α → Except String Command
  | [], st => finalize st
  | arg :: rest, st =>
    if isHelpFlag arg then
      .ok .help
    else
      match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () =>
        let (flagName, inlineVal?) :=
          match splitFlagEq arg with
          | some (k, v) => (k, some v)
          | none => (arg, none)
        match classify flagName with
        | some (.boolFlag apply) =>
          match inlineVal? with
          | some _ => .error s!"flag '{sanitizeTerminalText flagName}' does not take a value"
          | none =>
            match apply st with
            | .error e => .error e
            | .ok st' => parseFlagLoop cmdName classify finalize rest st'
        | some (.valueFlag needMsg apply) =>
          match inlineVal? with
          | some val =>
            match apply st val with
            | .error e => .error e
            | .ok st' => parseFlagLoop cmdName classify finalize rest st'
          | none =>
            match rest with
            | val :: tail =>
              match apply st val with
              | .error e => .error e
              | .ok st' => parseFlagLoop cmdName classify finalize tail st'
            | [] => .error s!"{flagName} requires {needMsg}"
        | none =>
          .error s!"unexpected argument '{sanitizeTerminalText arg}' for {cmdName}"

def scanJsonFlagWith {α : Type} (classify : String → Option (FlagKind α)) : List String → Bool
  | [] => false
  | "--" :: _ => false
  | arg :: rest =>
    if arg == "--json" then
      true
    else
      match splitFlagEq arg with
      | some _ => scanJsonFlagWith classify rest
      | none =>
        match classify arg with
        | some (.valueFlag _ _) =>
          match rest with
          | _ :: tail => scanJsonFlagWith classify tail
          | [] => false
        | _ => scanJsonFlagWith classify rest

def classifyCapabilitiesFlag : String → Option (FlagKind Bool)
  | "--json" => some (.boolFlag fun j => if j then .error "duplicate --json flag" else .ok true)
  | _ => none

def classifyInitFlag : String → Option (FlagKind InitOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with gateRemote := v })
  | "--upstream" => some (.valueFlag "a name" fun o v => .ok { o with upstreamRemote := v })
  | "--default-branch" => some (.valueFlag "a branch name" fun o v => .ok { o with defaultBranch := some v })
  | _ => none

def classifyAdmitPushFlag : String → Option (FlagKind AdmitPushOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--repo-id" => some (.valueFlag "a value" fun o v => .ok { o with repoId := some v })
  | "--default-branch" => some (.valueFlag "a branch name" fun o v => .ok { o with defaultBranch := some v })
  | "--gate-dir" => some (.valueFlag "a path" fun o v => .ok { o with gateDir := some v })
  | _ => none

def classifyRunFlag : String → Option (FlagKind RunOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--human-only" => some (.boolFlag fun o => .ok { o with humanOnly := true })
  | "--intent" => some (.valueFlag "text" fun o v =>
      if o.intent.isSome then .error "duplicate --intent flag" else .ok { o with intent := some v })
  | "--intent-file" => some (.valueFlag "a path" fun o v =>
      if o.intentFile.isSome then .error "duplicate --intent-file flag" else .ok { o with intentFile := some v })
  | "--title" => some (.valueFlag "a single-line PR title" fun o v =>
      if o.title.isSome then .error "duplicate --title flag" else .ok { o with title := some v })
  | "--change" => some (.valueFlag "a spec" fun o v => .ok { o with changes := o.changes ++ [v] })
  | "--closes" => some (.valueFlag "an issue reference" fun o v => .ok { o with closes := o.closes ++ [v] })
  | "--branch" => some (.valueFlag "a branch name or 'current'" fun o v => .ok { o with branch := parseBranchFlag v })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | "--default-branch" => some (.valueFlag "a branch name" fun o v => .ok { o with defaultBranch := some v })
  | "--author" => some (.valueFlag "an actor id" fun o v => .ok { o with authors := o.authors ++ [v] })
  | "--owner" => some (.valueFlag "an actor id" fun o v => .ok { o with owners := o.owners ++ [v] })
  | _ => none

def classifyRespondFlag : String → Option (FlagKind RespondOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--external" => some (.boolFlag fun o => .ok { o with externalFix := true })
  | "--human-only" => some (.boolFlag fun o => .ok { o with humanOnly := true })
  | "--run" => some (.valueFlag "a run id" fun o v => .ok { o with runId := some v })
  | "--branch" => some (.valueFlag "a branch name or 'current'" fun o v => .ok { o with branch := parseBranchFlag v })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | "--default-branch" => some (.valueFlag "a branch name" fun o v => .ok { o with defaultBranch := some v })
  | "--action" => some (.valueFlag "fix|approve|abort|retry" fun o v =>
      if o.action.isSome then .error "duplicate --action flag"
      else match parseRespondAction v with
        | .error e => .error e
        | .ok act => .ok { o with action := some act })
  | "--two-part-proposal" => some (.valueFlag "JSON" fun o v =>
      .ok { o with twoPartProposals := o.twoPartProposals ++ [v] })
  | "--two-part-proposals-file" => some (.valueFlag "a path" fun o v =>
      .ok { o with twoPartProposalsFile := some v })
  | "--owner-resolution" => some (.valueFlag "JSON" fun o v =>
      .ok { o with ownerResolutions := o.ownerResolutions ++ [v] })
  | "--owner-resolutions-file" => some (.valueFlag "a path" fun o v =>
      .ok { o with ownerResolutionsFile := some v })
  | "--reason" => some (.valueFlag "text" fun o v => .ok { o with reason := some v })
  | "--fixer" => some (.valueFlag "an actor id" fun o v => .ok { o with fixer := some v })
  | "--actor" => some (.valueFlag "an actor id" fun o v => .ok { o with actor := some v })
  | "--owner" => some (.valueFlag "an actor id" fun o v => .ok { o with owners := o.owners ++ [v] })
  | "--principal" => some (.valueFlag "human-owner|authorized-owner-coordinator" fun o v =>
      match parseOwnerPrincipal v with
      | .error e => .error e
      | .ok p => .ok { o with principal := some p })
  | _ => none

def classifyStatusFlag : String → Option (FlagKind StatusParseState)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--all" => some (.boolFlag fun o =>
      match o.scope with
      | .unspecified | .allNonTerminal => .ok { o with scope := .allNonTerminal }
      | .single _ _ => .error "--all cannot be combined with --branch or --run")
  | "--branch" => some (.valueFlag "a branch name or 'current'" fun o v =>
      match o.scope with
      | .unspecified => .ok { o with scope := .single (parseBranchFlag v) none }
      | .single _ rid => .ok { o with scope := .single (parseBranchFlag v) rid }
      | .allNonTerminal => .error "--all cannot be combined with --branch or --run")
  | "--run" => some (.valueFlag "a run id" fun o v =>
      match o.scope with
      | .unspecified => .ok { o with scope := .single none (some v) }
      | .single br _ => .ok { o with scope := .single br (some v) }
      | .allNonTerminal => .error "--all cannot be combined with --branch or --run")
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | _ => none

def classifyLogsFlag : String → Option (FlagKind LogsOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--all" => some (.boolFlag fun o => .ok { o with showAll := true })
  | "--run" => some (.valueFlag "a run id" fun o v => .ok { o with runId := some v })
  | "--branch" => some (.valueFlag "a branch name or 'current'" fun o v => .ok { o with branch := parseBranchFlag v })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | _ => none

def classifySyncFlag : String → Option (FlagKind (SyncOptions × Bool))
  | "--json" => some (.boolFlag fun (o, m) => .ok ({ o with json := true }, m))
  | "--recover" => some (.boolFlag fun (o, m) =>
      if m then .error "sync mode flags (--recover, --keep-local, --adopt-published) are mutually exclusive"
      else .ok ({ o with mode := .recover }, true))
  | "--keep-local" => some (.boolFlag fun (o, m) =>
      if m then .error "sync mode flags (--recover, --keep-local, --adopt-published) are mutually exclusive"
      else .ok ({ o with mode := .keepLocal }, true))
  | "--adopt-published" => some (.boolFlag fun (o, m) =>
      if m then .error "sync mode flags (--recover, --keep-local, --adopt-published) are mutually exclusive"
      else .ok ({ o with mode := .adoptPublished }, true))
  | "--branch" => some (.valueFlag "a branch name or 'current'" fun (o, m) v => .ok ({ o with branch := parseBranchFlag v }, m))
  | "--repo" => some (.valueFlag "a path" fun (o, m) v => .ok ({ o with repoPath := some v }, m))
  | "--remote" => some (.valueFlag "a name" fun (o, m) v => .ok ({ o with remote := v }, m))
  | "--default-branch" => some (.valueFlag "a branch name" fun (o, m) v => .ok ({ o with defaultBranch := some v }, m))
  | "--owner" => some (.valueFlag "an actor id" fun (o, m) v => .ok ({ o with owners := o.owners ++ [v] }, m))
  | "--human-only" => some (.boolFlag fun (o, m) => .ok ({ o with humanOnly := true }, m))
  | _ => none

def classifyAbortFlag : String → Option (FlagKind AbortOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--run" => some (.valueFlag "a run id" fun o v => .ok { o with runId := some v })
  | "--branch" => some (.valueFlag "a branch name or 'current'" fun o v => .ok { o with branch := parseBranchFlag v })
  | "--reason" => some (.valueFlag "text" fun o v => .ok { o with reason := v })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | "--default-branch" => some (.valueFlag "a branch name" fun o v => .ok { o with defaultBranch := some v })
  | "--actor" => some (.valueFlag "an actor id" fun o v => .ok { o with actor := some v })
  | "--owner" => some (.valueFlag "an actor id" fun o v => .ok { o with owners := o.owners ++ [v] })
  | "--human-only" => some (.boolFlag fun o => .ok { o with humanOnly := true })
  | "--principal" => some (.valueFlag "human-owner|authorized-owner-coordinator" fun o v =>
      match parseOwnerPrincipal v with
      | .error e => .error e
      | .ok p => .ok { o with principal := some p })
  | _ => none

def classifyEjectChangeFlag : String → Option (FlagKind EjectChangeOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--change" => some (.valueFlag "a change id" fun o v => .ok { o with changeId := v })
  | "--run" => some (.valueFlag "a run id" fun o v => .ok { o with runId := some v })
  | "--branch" => some (.valueFlag "a branch name or 'current'" fun o v => .ok { o with branch := parseBranchFlag v })
  | "--reason" => some (.valueFlag "text" fun o v => .ok { o with reason := v })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | "--default-branch" => some (.valueFlag "a branch name" fun o v => .ok { o with defaultBranch := some v })
  | "--actor" => some (.valueFlag "an actor id" fun o v => .ok { o with actor := some v })
  | "--owner" => some (.valueFlag "an actor id" fun o v => .ok { o with owners := o.owners ++ [v] })
  | "--human-only" => some (.boolFlag fun o => .ok { o with humanOnly := true })
  | "--principal" => some (.valueFlag "human-owner|authorized-owner-coordinator" fun o v =>
      match parseOwnerPrincipal v with
      | .error e => .error e
      | .ok p => .ok { o with principal := some p })
  | _ => none

def classifyGateEscapeFlag : String → Option (FlagKind GateEscapeOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--defect" => some (.valueFlag "a defect id" fun o v => .ok { o with defectId := v })
  | "--commit" => some (.valueFlag "a 40-hex commit sha" fun o v => .ok { o with commitSha := v })
  | "--reason" => some (.valueFlag "text" fun o v => .ok { o with reason := v })
  | "--changeset" => some (.valueFlag "a changeset id" fun o v => .ok { o with changeSetId := some v })
  | "--change" => some (.valueFlag "a change id" fun o v => .ok { o with changes := o.changes ++ [v] })
  | "--defect-class" => some (.valueFlag "a defect class" fun o v => .ok { o with defectClass := some v })
  | "--scope" => some (.valueFlag "a scope value" fun o v => .ok { o with scope := some v })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | "--default-branch" => some (.valueFlag "a branch name" fun o v => .ok { o with defaultBranch := some v })
  | "--owner" => some (.valueFlag "an actor id" fun o v => .ok { o with owners := o.owners ++ [v] })
  | "--human-only" => some (.boolFlag fun o => .ok { o with humanOnly := true })
  | _ => none

def classifyStatsFlag : String → Option (FlagKind StatsOptions)
  | "--fv" => some (.boolFlag fun o => .ok { o with fv := true })
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | _ => none

def classifyDoctorFlag : String → Option (FlagKind DoctorOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | "--default-branch" => some (.valueFlag "a branch name" fun o v => .ok { o with defaultBranch := some v })
  | _ => none

def classifyGcFlag : String → Option (FlagKind GcOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--retention-ms" => some (.valueFlag "milliseconds" fun o v =>
      match parseStrictNatArg "--retention-ms" v with
      | .error e => .error e
      | .ok ms => .ok { o with retentionMs := some ms })
  | "--repo" => some (.valueFlag "a path" fun o v => .ok { o with repoPath := some v })
  | "--remote" => some (.valueFlag "a name" fun o v => .ok { o with remote := v })
  | _ => none

def classifyMigrateDbFlag : String → Option (FlagKind MigrateDbOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--dry-run" => some (.boolFlag fun o => .ok { o with dryRun := true })
  | "--from" => some (.valueFlag "a v1 SQLite database path" fun o v =>
      if o.fromPath.isSome then .error "duplicate --from flag for migrate db"
      else .ok { o with fromPath := some v })
  | "--owner" => some (.valueFlag "an actor id" fun o v =>
      .ok { o with owners := o.owners ++ [v] })
  | "--as-of-ms" => some (.valueFlag "epoch milliseconds" fun o v =>
      if o.asOfMs.isSome then .error "duplicate --as-of-ms flag for migrate db"
      else match parseStrictNatArg "--as-of-ms" v with
        | .error e => .error e
        | .ok ms => .ok { o with asOfMs := some ms })
  | _ => none

def classifyMigrateConfigFlag : String → Option (FlagKind MigrateConfigOptions)
  | "--json" => some (.boolFlag fun o => .ok { o with json := true })
  | "--write" => some (.boolFlag fun o => .ok { o with write := true })
  | "--from" => some (.valueFlag "a repository directory or config file path" fun o v =>
      if o.fromPath.isSome then .error "duplicate --from flag for migrate config"
      else .ok { o with fromPath := some v })
  | _ => none

def parseMigrateArgs : List String → Except String Command
  | [] => .error "migrate requires a subcommand ('db' or 'config')"
  | "db" :: rest =>
    parseFlagLoop "migrate db" classifyMigrateDbFlag
      (fun opts =>
        match opts.fromPath with
        | none => .error "migrate db requires --from <v1-db>"
        | some p =>
          if (VandVCore.trimStr p).isEmpty then .error "migrate db requires non-empty --from <v1-db>"
          else .ok (.migrateDb opts))
      rest {}
  | "config" :: rest =>
    parseFlagLoop "migrate config" classifyMigrateConfigFlag
      (fun opts =>
        match opts.fromPath with
        | none => .error "migrate config requires --from <repo-or-file>"
        | some p =>
          if (VandVCore.trimStr p).isEmpty then .error "migrate config requires non-empty --from <repo-or-file>"
          else .ok (.migrateConfig opts))
      rest {}
  | arg :: _ =>
    if isHelpFlag arg then .ok .help
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unknown migrate subcommand '{sanitizeTerminalText arg}' (expected 'db' or 'config')"

def normalizeAdmitTimeoutMs : List String → Except String (List String)
  | [] => .ok []
  | "--" :: rest => .ok ("--" :: rest)
  | "--timeout-ms" :: val :: rest =>
    match parseStrictNatArg "--timeout-ms" val with
    | .error e => .error e
    | .ok 0 => .error "--timeout-ms must be positive"
    | .ok n =>
      match normalizeAdmitTimeoutMs rest with
      | .error e => .error e
      | .ok tail => .ok ("--timeout" :: s!"{n}ms" :: tail)
  | ["--timeout-ms"] => .error "--timeout-ms requires milliseconds"
  | "--memory" :: val :: rest =>
    match normalizeAdmitTimeoutMs rest with
    | .error e => .error e
    | .ok tail => .ok ("--memory" :: val :: tail)
  | "--limit" :: val :: rest =>
    match normalizeAdmitTimeoutMs rest with
    | .error e => .error e
    | .ok tail => .ok ("--limit" :: val :: tail)
  | "--timeout" :: val :: rest =>
    match normalizeAdmitTimeoutMs rest with
    | .error e => .error e
    | .ok tail => .ok ("--timeout" :: val :: tail)
  | arg :: rest =>
    if arg.startsWith "--timeout-ms=" then
      let val := (arg.dropPrefix "--timeout-ms=").toString
      match parseStrictNatArg "--timeout-ms" val with
      | .error e => .error e
      | .ok 0 => .error "--timeout-ms must be positive"
      | .ok n =>
        match normalizeAdmitTimeoutMs rest with
        | .error e => .error e
        | .ok tail => .ok ("--timeout" :: s!"{n}ms" :: tail)
    else
      match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () =>
        match normalizeAdmitTimeoutMs rest with
        | .error e => .error e
        | .ok tail => .ok (arg :: tail)

def scanAdmitHelpFlag : List String → Bool
  | [] => false
  | "--" :: _ => false
  | "--memory" :: _ :: rest => scanAdmitHelpFlag rest
  | "--limit" :: _ :: rest => scanAdmitHelpFlag rest
  | "--timeout" :: _ :: rest => scanAdmitHelpFlag rest
  | "--timeout-ms" :: _ :: rest => scanAdmitHelpFlag rest
  | arg :: rest =>
    if isHelpFlag arg then true
    else scanAdmitHelpFlag rest

def parseAdmitSubArgs (args : List String) : Except String Command :=
  if scanAdmitHelpFlag args then
    .ok .help
  else
    match normalizeAdmitTimeoutMs args with
    | .error e => .error e
    | .ok norm =>
      match VandVShell.Admit.parseAdmitArgs norm with
      | .ok act => .ok (.admit act)
      | .error e => .error e.format

def scanJsonFlagAdmit : List String → Bool
  | [] => false
  | "--" :: _ => false
  | "--json" :: _ => true
  | "--memory" :: _ :: rest => scanJsonFlagAdmit rest
  | "--limit" :: _ :: rest => scanJsonFlagAdmit rest
  | "--timeout" :: _ :: rest => scanJsonFlagAdmit rest
  | "--timeout-ms" :: _ :: rest => scanJsonFlagAdmit rest
  | _ :: rest => scanJsonFlagAdmit rest

def scanJsonBeforeDashDash : List String → Bool
  | [] => false
  | "--" :: _ => false
  | "--json" :: _ => true
  | _ :: rest => scanJsonBeforeDashDash rest

def wantsJsonOnError : List String → Bool
  | "capabilities" :: rest => scanJsonFlagWith classifyCapabilitiesFlag rest
  | "init" :: rest => scanJsonFlagWith classifyInitFlag rest
  | "admit-push" :: rest => scanJsonFlagWith classifyAdmitPushFlag rest
  | "run" :: rest => scanJsonFlagWith classifyRunFlag rest
  | "respond" :: rest => scanJsonFlagWith classifyRespondFlag rest
  | "status" :: rest => scanJsonFlagWith classifyStatusFlag rest
  | "logs" :: rest => scanJsonFlagWith classifyLogsFlag rest
  | "sync" :: rest => scanJsonFlagWith classifySyncFlag rest
  | "abort" :: rest => scanJsonFlagWith classifyAbortFlag rest
  | "eject-change" :: rest => scanJsonFlagWith classifyEjectChangeFlag rest
  | "gate-escape" :: rest => scanJsonFlagWith classifyGateEscapeFlag rest
  | "stats" :: rest => scanJsonFlagWith classifyStatsFlag rest
  | "doctor" :: rest => scanJsonFlagWith classifyDoctorFlag rest
  | "gc" :: rest => scanJsonFlagWith classifyGcFlag rest
  | "migrate" :: "db" :: rest => scanJsonFlagWith classifyMigrateDbFlag rest
  | "migrate" :: "config" :: rest => scanJsonFlagWith classifyMigrateConfigFlag rest
  | "migrate" :: rest => scanJsonBeforeDashDash rest
  | "admit" :: rest => scanJsonFlagAdmit rest
  | args => scanJsonBeforeDashDash args

def parseArgs : List String → Except String Command
  | [] => .error "missing command (run 'vandv --help' for usage)"
  | ["--version"] | ["-V"] => .ok .version
  | ["--help"] | ["-h"] => .ok .help
  | "capabilities" :: rest =>
    parseFlagLoop "capabilities" classifyCapabilitiesFlag (fun j => .ok (.capabilities j)) rest false
  | "init" :: rest =>
    parseFlagLoop "init" classifyInitFlag (fun o => .ok (.init o)) rest {}
  | "admit-push" :: rest =>
    parseFlagLoop "admit-push" classifyAdmitPushFlag (fun o => .ok (.admitPush o)) rest {}
  | "run" :: rest =>
    parseFlagLoop "run" classifyRunFlag
      (fun o =>
        if o.intent.isSome && o.intentFile.isSome then
          .error "--intent and --intent-file are mutually exclusive"
        else
          match o.title with
          | none => .ok (.run o)
          | some rawTitle =>
            match VandVCore.decodeExplicitPRTitle "--title" rawTitle with
            | .ok cleanTitle => .ok (.run { o with title := some cleanTitle })
            | .error (.emptyValue _) => .error "--title must not be empty"
            | .error (.controlCharacters _) => .error "--title must not contain ASCII control characters"
            | .error (.tooLong _ actual limit) =>
              .error s!"--title exceeds maximum length of {limit} characters ({actual})"
            | .error (.schemaViolation _ detail) => .error detail
            | .error other => .error s!"invalid --title: {reprStr other}")
      rest {}
  | "respond" :: rest =>
    parseFlagLoop "respond" classifyRespondFlag
      (fun o =>
        if o.action.isNone && o.twoPartProposals.isEmpty && o.twoPartProposalsFile.isNone &&
           o.ownerResolutions.isEmpty && o.ownerResolutionsFile.isNone then
          .error "respond requires --action, --two-part-proposal(s), or --owner-resolution(s)"
        else if o.action.isSome && (!o.ownerResolutions.isEmpty || o.ownerResolutionsFile.isSome) then
          .error "--action cannot be combined with --owner-resolution or --owner-resolutions-file"
        else if o.action.isSome && (!o.twoPartProposals.isEmpty || o.twoPartProposalsFile.isSome) then
          .error "--action cannot be combined with --two-part-proposal or --two-part-proposals-file"
        else
          .ok (.respond o))
      rest {}
  | "status" :: rest =>
    parseFlagLoop "status" classifyStatusFlag
      (fun o =>
        let sel :=
          match o.scope with
          | .unspecified => .single none none
          | .single br rid => .single br rid
          | .allNonTerminal => .allNonTerminal
        .ok (.status { selector := sel, repoPath := o.repoPath, remote := o.remote, json := o.json }))
      rest {}
  | "logs" :: rest =>
    parseFlagLoop "logs" classifyLogsFlag (fun o => .ok (.logs o)) rest {}
  | "sync" :: rest =>
    parseFlagLoop "sync" classifySyncFlag (fun (o, _) => .ok (.sync o)) rest ({}, false)
  | "abort" :: rest =>
    parseFlagLoop "abort" classifyAbortFlag
      (fun o =>
        if (VandVCore.trimStr o.reason).isEmpty then .error "abort requires non-empty --reason <text>"
        else .ok (.abort o))
      rest {}
  | "eject-change" :: rest =>
    parseFlagLoop "eject-change" classifyEjectChangeFlag
      (fun o =>
        if (VandVCore.trimStr o.changeId).isEmpty then .error "eject-change requires --change <id>"
        else if (VandVCore.trimStr o.reason).isEmpty then .error "eject-change requires non-empty --reason <text>"
        else .ok (.ejectChange o))
      rest {}
  | "gate-escape" :: rest =>
    parseFlagLoop "gate-escape" classifyGateEscapeFlag
      (fun o =>
        if (VandVCore.trimStr o.defectId).isEmpty then .error "gate-escape requires --defect <id>"
        else if (VandVCore.trimStr o.commitSha).isEmpty then .error "gate-escape requires --commit <sha>"
        else if (VandVCore.trimStr o.reason).isEmpty then .error "gate-escape requires non-empty --reason <text>"
        else .ok (.gateEscape o))
      rest {}
  | "stats" :: rest =>
    parseFlagLoop "stats" classifyStatsFlag
      (fun o => if !o.fv then .error "stats requires --fv" else .ok (.stats o))
      rest {}
  | "doctor" :: rest =>
    parseFlagLoop "doctor" classifyDoctorFlag (fun o => .ok (.doctor o)) rest {}
  | "admit" :: rest => parseAdmitSubArgs rest
  | "gc" :: rest =>
    parseFlagLoop "gc" classifyGcFlag (fun o => .ok (.gc o)) rest {}
  | "migrate" :: rest => parseMigrateArgs rest
  | "axi" :: _ =>
    .error "subcommand 'axi' does not exist; vandv uses one unified CLI with '--json' for structured output"
  | "daemon" :: _ | "update" :: _ | "tui" :: _ | "wizard" :: _ =>
    .error "daemon/update/TUI/wizard commands are intentionally absent in zero-daemon headless vandv"
  | arg :: _ =>
    match checkForbiddenFlag arg with
    | .error msg => .error msg
    | .ok () => .error s!"unknown command '{sanitizeTerminalText arg}' (run 'vandv --help' for usage)"

theorem parseArgs_version : parseArgs ["--version"] = .ok .version := rfl

theorem parseArgs_versionShort : parseArgs ["-V"] = .ok .version := rfl

theorem parseArgs_help : parseArgs ["--help"] = .ok .help := rfl

theorem parseArgs_helpShort : parseArgs ["-h"] = .ok .help := rfl

theorem parseArgs_helpSubcommand_rejected : (parseArgs ["help"]).isOk = false := rfl

theorem parseArgs_helpTopicSubcommand_rejected : (parseArgs ["help", "run"]).isOk = false := rfl

theorem parseArgs_capabilitiesJson :
    parseArgs ["capabilities", "--json"] = .ok (.capabilities true) := rfl

theorem parseArgs_empty_isError : (parseArgs []).isOk = false := rfl

theorem parseArgs_unknown_isError : (parseArgs ["--unknown"]).isOk = false := rfl

theorem parseArgs_wait_rejected : (parseArgs ["run", "--wait", "--intent", "fix"]).isOk = false := rfl

theorem parseArgs_axi_rejected : (parseArgs ["axi", "status"]).isOk = false := rfl

theorem parseArgs_daemon_rejected : (parseArgs ["daemon", "start"]).isOk = false := rfl

theorem parseArgs_respond_actionAndResolution_rejected :
    (parseArgs ["respond", "--action", "fix", "--owner-resolution", "{\"kind\":\"retry-parked-step\"}"]).isOk = false := rfl

theorem parseArgs_respond_actionAndProposal_rejected :
    (parseArgs ["respond", "--action", "fix", "--two-part-proposal", "{}"]).isOk = false := rfl

theorem parseArgs_run_intentEqValueNotSplit :
    parseArgs ["run", "--intent", "--foo=--json"] =
      .ok (.run { intent := some "--foo=--json", json := false }) := rfl

theorem parseArgs_run_inlineEqIntentValue :
    parseArgs ["run", "--intent=--foo=--json"] =
      .ok (.run { intent := some "--foo=--json", json := false }) := rfl

theorem parseArgs_abort_reasonWithDashEq :
    parseArgs ["abort", "--reason", "--flag=val failed"] =
      .ok (.abort { reason := "--flag=val failed" }) := rfl

theorem normalizeAdmitTimeoutMs_limitValueWaitPreserved :
    normalizeAdmitTimeoutMs ["--memory", "1MiB", "--limit", "--wait", "--", "true"] =
      .ok ["--memory", "1MiB", "--limit", "--wait", "--", "true"] := rfl

theorem wantsJsonOnError_ignoresOptionValue :
    wantsJsonOnError ["run", "--intent", "--json", "--bad"] = false := rfl

theorem wantsJsonOnError_ignoresAdmitChildArg :
    wantsJsonOnError ["admit", "--memory", "1MiB", "--limit", "1", "--", "echo", "--json"] = false := rfl

theorem wantsJsonOnError_detectsFlagPosition :
    wantsJsonOnError ["run", "--intent", "ok", "--bad", "--json"] = true := rfl

theorem parseOwnerPrincipal_shorthandRejected :
    (parseOwnerPrincipal "coordinator").isOk = false := rfl

theorem parseArgs_admit_help : parseArgs ["admit", "--help"] = .ok .help := rfl

theorem parseArgs_admit_statusHelp : parseArgs ["admit", "status", "--help"] = .ok .help := rfl

theorem parseArgs_admit_midHelp : parseArgs ["admit", "--memory", "1GiB", "-h"] = .ok .help := rfl

theorem scanAdmitHelpFlag_childHelpNotIntercepted :
    scanAdmitHelpFlag ["--memory", "1MiB", "--limit", "1", "--", "echo", "--help"] = false := rfl

theorem scanAdmitHelpFlag_optionValueNotIntercepted :
    scanAdmitHelpFlag ["--memory", "--help", "--limit", "1", "--", "true"] = false := rfl

theorem parseArgs_migrate_db_help :
    parseArgs ["migrate", "db", "--from", "v1.db", "--help"] = .ok .help := rfl

theorem parseArgs_migrate_db_inlineEq :
    parseArgs ["migrate", "db", "--from=--json", "--dry-run"] =
      .ok (.migrateDb { fromPath := some "--json", dryRun := true }) := rfl

theorem wantsJsonOnError_migrate_ignoresOptionValue :
    wantsJsonOnError ["migrate", "db", "--from", "--json", "--bad"] = false := rfl

theorem wantsJsonOnError_migrate_detectsFlag :
    wantsJsonOnError ["migrate", "config", "--from", ".", "--bad", "--json"] = true := rfl

theorem parseArgs_run_title_ok :
    parseArgs ["run", "--intent", "Synthesize PR titles", "--title", "  fix(cli): add --title flag  "] =
      .ok (.run { intent := some "Synthesize PR titles", title := some "fix(cli): add --title flag" }) := rfl

theorem parseArgs_run_title_inlineEq_ok :
    parseArgs ["run", "--intent", "Synthesize PR titles", "--title=fix(cli): inline title"] =
      .ok (.run { intent := some "Synthesize PR titles", title := some "fix(cli): inline title" }) := rfl

theorem parseArgs_run_title_empty_rejected :
    (parseArgs ["run", "--intent", "ok", "--title", "   "]).isOk = false := rfl

theorem parseArgs_run_title_multiline_rejected :
    (parseArgs ["run", "--intent", "ok", "--title", "line1\nline2"]).isOk = false := rfl

theorem parseArgs_run_title_control_rejected :
    (parseArgs ["run", "--intent", "ok", "--title", "bad\ttitle"]).isOk = false := rfl

theorem parseArgs_run_title_duplicate_rejected :
    (parseArgs ["run", "--intent", "ok", "--title", "a", "--title", "b"]).isOk = false := rfl

theorem wantsJsonOnError_run_title_ignoresOptionValue :
    wantsJsonOnError ["run", "--title", "--json", "--bad"] = false := rfl

theorem parseArgs_status_all_ok :
    parseArgs ["status", "--all"] = .ok (.status { selector := .allNonTerminal }) := rfl

theorem parseArgs_status_all_repo_remote_json_ok :
    parseArgs ["status", "--all", "--repo", "/tmp/r", "--remote", "upstream", "--json"] =
      .ok (.status { selector := .allNonTerminal, repoPath := some "/tmp/r", remote := "upstream", json := true }) := rfl

theorem parseArgs_status_all_branch_rejected :
    (parseArgs ["status", "--all", "--branch", "feat/x"]).isOk = false := rfl

theorem parseArgs_status_branch_all_rejected :
    (parseArgs ["status", "--branch", "feat/x", "--all"]).isOk = false := rfl

theorem parseArgs_status_all_branchCurrent_rejected :
    (parseArgs ["status", "--all", "--branch", "current"]).isOk = false := rfl

theorem parseArgs_status_branchCurrent_all_rejected :
    (parseArgs ["status", "--branch", "current", "--all"]).isOk = false := rfl

theorem parseArgs_status_all_run_rejected :
    (parseArgs ["status", "--all", "--run", "run-1"]).isOk = false := rfl

theorem parseArgs_status_run_all_rejected :
    (parseArgs ["status", "--run", "run-1", "--all"]).isOk = false := rfl

theorem parseArgs_status_all_inlineValue_rejected :
    (parseArgs ["status", "--all=true"]).isOk = false := rfl

theorem wantsJsonOnError_status_all_conflict_detectsJson :
    wantsJsonOnError ["status", "--all", "--branch", "feat/x", "--json"] = true := rfl

theorem wantsJsonOnError_status_ignoresBranchValue :
    wantsJsonOnError ["status", "--branch", "--json", "--all"] = false := rfl

theorem parseArgs_gc_repo_remote_ok :
    parseArgs ["gc", "--retention-ms", "0", "--repo", ".", "--remote", "upstream", "--json"] =
      .ok (.gc { retentionMs := some 0, repoPath := some ".", remote := "upstream", json := true }) := rfl

theorem wantsJsonOnError_gc_ignoresOptionValues :
    wantsJsonOnError ["gc", "--repo", "--json", "--remote", "--json", "--bad"] = false := rfl

end VandVCLI
