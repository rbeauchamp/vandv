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
    "capabilities" ]

def cliUsageText : String :=
  "Usage: vandv <command> [options]\n\n" ++
  "Commands:\n" ++
  "  vandv --version | -V\n" ++
  "  vandv --help | -h\n" ++
  "  vandv capabilities [--json]\n" ++
  "  vandv init [--repo <path>] [--remote <name>] [--upstream <name>] [--default-branch <name>] [--json]\n" ++
  "  vandv admit-push [--repo-id <id>] [--default-branch <name>] [--gate-dir <path>] [--json]\n" ++
  "  vandv run (--intent <text> | --intent-file <path>) [--change <spec>]... [--closes <ref>]...\n" ++
  "            [--branch <b|current>] [--repo <path>] [--remote <name>] [--default-branch <name>] [--json]\n" ++
  "  vandv respond [--run <id>] [--branch <b|current>] [--action fix|approve|abort|retry]\n" ++
  "                [--two-part-proposal <json>]... [--two-part-proposals-file <path>]\n" ++
  "                [--owner-resolution <json>]... [--owner-resolutions-file <path>]\n" ++
  "                [--instructions <text>] [--reason <text>] [--repo <path>] [--json]\n" ++
  "  vandv status [--branch <b|current>] [--run <id>] [--repo <path>] [--json]\n" ++
  "  vandv logs [--run <id>] [--branch <b|current>] [--repo <path>] [--all] [--json]\n" ++
  "  vandv sync [--recover | --keep-local | --adopt-published] [--branch <b|current>] [--repo <path>] [--json]\n" ++
  "  vandv abort [--run <id>] [--branch <b|current>] --reason <text> [--repo <path>] [--json]\n" ++
  "  vandv eject-change --change <id> [--run <id>] [--branch <b|current>] --reason <text> [--repo <path>] [--json]\n" ++
  "  vandv gate-escape --defect <id> --commit <sha> --reason <text> [--changeset <id>] [--change <id>]...\n" ++
  "                    [--defect-class <class>] [--scope <kind:value>] [--repo <path>] [--json]\n" ++
  "  vandv stats --fv [--repo <path>] [--json]\n" ++
  "  vandv doctor [--repo <path>] [--json]\n" ++
  "  vandv admit status [--json]\n" ++
  "  vandv admit --memory <size> --limit <policy> [--timeout-ms <ms> | --timeout <dur>] -- <cmd...>\n" ++
  "  vandv gc [--retention-ms <ms>] [--json]"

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
  changes : List String := []
  closes : List String := []
  branch : Option String := none
  repoPath : Option String := none
  remote : String := "origin"
  defaultBranch : Option String := none
  runId : Option String := none
  changeSetId : Option String := none
  authors : List String := []
  owners : List String := []
  humanOnly : Bool := false
  title : Option String := none
  summary : Option String := none
  publishIntent : Bool := true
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
  instructions : Option String := none
  reason : Option String := none
  fixer : Option String := none
  step : Option VandVCore.CheckStep := none
  externalFix : Bool := false
  cleanupRetry : Bool := false
  actor : Option String := none
  owners : List String := []
  humanOnly : Bool := false
  principal : Option VandVCore.Principal := none
  json : Bool := false
  deriving @[expose] DecidableEq

structure StatusOptions where
  branch : Option String := none
  runId : Option String := none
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
  destinationChangeSetId : Option String := none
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
  json : Bool := false
  deriving @[expose] DecidableEq

inductive Command where
  | version
  | help (topic : Option String)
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
  deriving @[expose] DecidableEq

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

def expandEqFlags : List String → List String
  | [] => []
  | "--" :: rest => "--" :: rest
  | arg :: rest =>
    match splitFlagEq arg with
    | some (k, v) => k :: v :: expandEqFlags rest
    | none => arg :: expandEqFlags rest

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
  match VandVCore.asciiLower (VandVCore.trimStr raw) with
  | "human-owner" | "human" => .ok .humanOwner
  | "authorized-owner-coordinator" | "coordinator" => .ok .authorizedOwnerCoordinator
  | other => .error s!"unsupported --principal '{sanitizeTerminalText other}' (expected human-owner|authorized-owner-coordinator)"

def parseBranchFlag (raw : String) : Option String :=
  let t := VandVCore.trimStr raw
  if t.isEmpty || t == "current" then none else some t

def parseStrictNatArg (flagName raw : String) : Except String Nat :=
  let t := VandVCore.trimStr raw
  match VandVShell.Admit.parseStrictNat t with
  | some n => .ok n
  | none => .error s!"{flagName} expects a non-negative integer, got '{sanitizeTerminalText raw}'"

def parseCapabilitiesArgs : List String → Bool → Except String Command
  | [], json => .ok (.capabilities json)
  | "--json" :: rest, false => parseCapabilitiesArgs rest true
  | "--json" :: _, true => .error "duplicate --json flag"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "capabilities"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for capabilities"

def parseInitArgsLoop : List String → InitOptions → Except String Command
  | [], opts => .ok (.init opts)
  | "--json" :: rest, opts => parseInitArgsLoop rest { opts with json := true }
  | "--repo" :: val :: rest, opts => parseInitArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts => parseInitArgsLoop rest { opts with gateRemote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | "--upstream" :: val :: rest, opts => parseInitArgsLoop rest { opts with upstreamRemote := val }
  | ["--upstream"], _ => .error "--upstream requires a name"
  | "--default-branch" :: val :: rest, opts => parseInitArgsLoop rest { opts with defaultBranch := some val }
  | ["--default-branch"], _ => .error "--default-branch requires a branch name"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "init"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for init"

def parseAdmitPushArgsLoop : List String → AdmitPushOptions → Except String Command
  | [], opts => .ok (.admitPush opts)
  | "--json" :: rest, opts => parseAdmitPushArgsLoop rest { opts with json := true }
  | "--repo-id" :: val :: rest, opts => parseAdmitPushArgsLoop rest { opts with repoId := some val }
  | ["--repo-id"], _ => .error "--repo-id requires a value"
  | "--default-branch" :: val :: rest, opts => parseAdmitPushArgsLoop rest { opts with defaultBranch := some val }
  | ["--default-branch"], _ => .error "--default-branch requires a branch name"
  | "--gate-dir" :: val :: rest, opts => parseAdmitPushArgsLoop rest { opts with gateDir := some val }
  | ["--gate-dir"], _ => .error "--gate-dir requires a path"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "admit-push"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for admit-push"

def parseRunArgsLoop : List String → RunOptions → Except String Command
  | [], opts =>
    if opts.intent.isSome && opts.intentFile.isSome then
      .error "--intent and --intent-file are mutually exclusive"
    else
      .ok (.run opts)
  | "--json" :: rest, opts => parseRunArgsLoop rest { opts with json := true }
  | "--human-only" :: rest, opts => parseRunArgsLoop rest { opts with humanOnly := true }
  | "--no-publish-intent" :: rest, opts => parseRunArgsLoop rest { opts with publishIntent := false }
  | "--intent" :: val :: rest, opts =>
    if opts.intent.isSome then .error "duplicate --intent flag"
    else parseRunArgsLoop rest { opts with intent := some val }
  | ["--intent"], _ => .error "--intent requires text"
  | "--intent-file" :: val :: rest, opts =>
    if opts.intentFile.isSome then .error "duplicate --intent-file flag"
    else parseRunArgsLoop rest { opts with intentFile := some val }
  | ["--intent-file"], _ => .error "--intent-file requires a path"
  | "--change" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with changes := opts.changes ++ [val] }
  | ["--change"], _ => .error "--change requires a spec"
  | "--closes" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with closes := opts.closes ++ [val] }
  | ["--closes"], _ => .error "--closes requires an issue reference"
  | "--branch" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with branch := parseBranchFlag val }
  | ["--branch"], _ => .error "--branch requires a branch name or 'current'"
  | "--repo" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with remote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | "--default-branch" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with defaultBranch := some val }
  | ["--default-branch"], _ => .error "--default-branch requires a branch name"
  | "--run-id" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with runId := some val }
  | ["--run-id"], _ => .error "--run-id requires a value"
  | "--changeset-id" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with changeSetId := some val }
  | ["--changeset-id"], _ => .error "--changeset-id requires a value"
  | "--author" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with authors := opts.authors ++ [val] }
  | ["--author"], _ => .error "--author requires an actor id"
  | "--owner" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with owners := opts.owners ++ [val] }
  | ["--owner"], _ => .error "--owner requires an actor id"
  | "--title" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with title := some val }
  | ["--title"], _ => .error "--title requires text"
  | "--summary" :: val :: rest, opts =>
    parseRunArgsLoop rest { opts with summary := some val }
  | ["--summary"], _ => .error "--summary requires text"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "run"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for run"

def parseRespondArgsLoop : List String → RespondOptions → Except String Command
  | [], opts =>
    if opts.action.isNone && opts.twoPartProposals.isEmpty && opts.twoPartProposalsFile.isNone &&
       opts.ownerResolutions.isEmpty && opts.ownerResolutionsFile.isNone then
      .error "respond requires --action, --two-part-proposal(s), or --owner-resolution(s)"
    else if opts.action.isSome && (!opts.ownerResolutions.isEmpty || opts.ownerResolutionsFile.isSome) then
      .error "--action cannot be combined with --owner-resolution or --owner-resolutions-file"
    else
      .ok (.respond opts)
  | "--json" :: rest, opts => parseRespondArgsLoop rest { opts with json := true }
  | "--external" :: rest, opts => parseRespondArgsLoop rest { opts with externalFix := true }
  | "--cleanup" :: rest, opts => parseRespondArgsLoop rest { opts with cleanupRetry := true }
  | "--run" :: val :: rest, opts => parseRespondArgsLoop rest { opts with runId := some val }
  | ["--run"], _ => .error "--run requires a run id"
  | "--branch" :: val :: rest, opts => parseRespondArgsLoop rest { opts with branch := parseBranchFlag val }
  | ["--branch"], _ => .error "--branch requires a branch name or 'current'"
  | "--repo" :: val :: rest, opts => parseRespondArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts => parseRespondArgsLoop rest { opts with remote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | "--default-branch" :: val :: rest, opts => parseRespondArgsLoop rest { opts with defaultBranch := some val }
  | ["--default-branch"], _ => .error "--default-branch requires a branch name"
  | "--action" :: val :: rest, opts =>
    if opts.action.isSome then .error "duplicate --action flag"
    else match parseRespondAction val with
      | .error e => .error e
      | .ok act => parseRespondArgsLoop rest { opts with action := some act }
  | ["--action"], _ => .error "--action requires fix|approve|abort|retry"
  | "--two-part-proposal" :: val :: rest, opts =>
    parseRespondArgsLoop rest { opts with twoPartProposals := opts.twoPartProposals ++ [val] }
  | ["--two-part-proposal"], _ => .error "--two-part-proposal requires JSON"
  | "--two-part-proposals-file" :: val :: rest, opts =>
    parseRespondArgsLoop rest { opts with twoPartProposalsFile := some val }
  | ["--two-part-proposals-file"], _ => .error "--two-part-proposals-file requires a path"
  | "--owner-resolution" :: val :: rest, opts =>
    parseRespondArgsLoop rest { opts with ownerResolutions := opts.ownerResolutions ++ [val] }
  | ["--owner-resolution"], _ => .error "--owner-resolution requires JSON"
  | "--owner-resolutions-file" :: val :: rest, opts =>
    parseRespondArgsLoop rest { opts with ownerResolutionsFile := some val }
  | ["--owner-resolutions-file"], _ => .error "--owner-resolutions-file requires a path"
  | "--instructions" :: val :: rest, opts =>
    parseRespondArgsLoop rest { opts with instructions := some val }
  | ["--instructions"], _ => .error "--instructions requires text"
  | "--reason" :: val :: rest, opts =>
    parseRespondArgsLoop rest { opts with reason := some val }
  | ["--reason"], _ => .error "--reason requires text"
  | "--fixer" :: val :: rest, opts =>
    parseRespondArgsLoop rest { opts with fixer := some val }
  | ["--fixer"], _ => .error "--fixer requires an actor id"
  | "--step" :: val :: rest, opts =>
    match parseCheckStepName val with
    | .error e => .error e
    | .ok st => parseRespondArgsLoop rest { opts with step := some st }
  | ["--step"], _ => .error "--step requires rebase|review|document|verify|lint"
  | "--actor" :: val :: rest, opts =>
    parseRespondArgsLoop rest { opts with actor := some val }
  | ["--actor"], _ => .error "--actor requires an actor id"
  | "--owner" :: val :: rest, opts =>
    parseRespondArgsLoop rest { opts with owners := opts.owners ++ [val] }
  | ["--owner"], _ => .error "--owner requires an actor id"
  | "--human-only" :: rest, opts =>
    parseRespondArgsLoop rest { opts with humanOnly := true }
  | "--principal" :: val :: rest, opts =>
    match parseOwnerPrincipal val with
    | .error e => .error e
    | .ok p => parseRespondArgsLoop rest { opts with principal := some p }
  | ["--principal"], _ => .error "--principal requires human-owner|authorized-owner-coordinator"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "respond"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for respond"

def parseStatusArgsLoop : List String → StatusOptions → Except String Command
  | [], opts => .ok (.status opts)
  | "--json" :: rest, opts => parseStatusArgsLoop rest { opts with json := true }
  | "--branch" :: val :: rest, opts => parseStatusArgsLoop rest { opts with branch := parseBranchFlag val }
  | ["--branch"], _ => .error "--branch requires a branch name or 'current'"
  | "--run" :: val :: rest, opts => parseStatusArgsLoop rest { opts with runId := some val }
  | ["--run"], _ => .error "--run requires a run id"
  | "--repo" :: val :: rest, opts => parseStatusArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts => parseStatusArgsLoop rest { opts with remote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "status"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for status"

def parseLogsArgsLoop : List String → LogsOptions → Except String Command
  | [], opts => .ok (.logs opts)
  | "--json" :: rest, opts => parseLogsArgsLoop rest { opts with json := true }
  | "--all" :: rest, opts => parseLogsArgsLoop rest { opts with showAll := true }
  | "--run" :: val :: rest, opts => parseLogsArgsLoop rest { opts with runId := some val }
  | ["--run"], _ => .error "--run requires a run id"
  | "--branch" :: val :: rest, opts => parseLogsArgsLoop rest { opts with branch := parseBranchFlag val }
  | ["--branch"], _ => .error "--branch requires a branch name or 'current'"
  | "--repo" :: val :: rest, opts => parseLogsArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts => parseLogsArgsLoop rest { opts with remote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "logs"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for logs"

def parseSyncArgsLoop : List String → SyncOptions → Bool → Except String Command
  | [], opts, _ => .ok (.sync opts)
  | "--json" :: rest, opts, modeSet => parseSyncArgsLoop rest { opts with json := true } modeSet
  | "--recover" :: rest, opts, modeSet =>
    if modeSet then .error "sync mode flags (--recover, --keep-local, --adopt-published) are mutually exclusive"
    else parseSyncArgsLoop rest { opts with mode := .recover } true
  | "--keep-local" :: rest, opts, modeSet =>
    if modeSet then .error "sync mode flags (--recover, --keep-local, --adopt-published) are mutually exclusive"
    else parseSyncArgsLoop rest { opts with mode := .keepLocal } true
  | "--adopt-published" :: rest, opts, modeSet =>
    if modeSet then .error "sync mode flags (--recover, --keep-local, --adopt-published) are mutually exclusive"
    else parseSyncArgsLoop rest { opts with mode := .adoptPublished } true
  | "--branch" :: val :: rest, opts, modeSet =>
    parseSyncArgsLoop rest { opts with branch := parseBranchFlag val } modeSet
  | ["--branch"], _, _ => .error "--branch requires a branch name or 'current'"
  | "--repo" :: val :: rest, opts, modeSet =>
    parseSyncArgsLoop rest { opts with repoPath := some val } modeSet
  | ["--repo"], _, _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts, modeSet =>
    parseSyncArgsLoop rest { opts with remote := val } modeSet
  | ["--remote"], _, _ => .error "--remote requires a name"
  | "--default-branch" :: val :: rest, opts, modeSet =>
    parseSyncArgsLoop rest { opts with defaultBranch := some val } modeSet
  | ["--default-branch"], _, _ => .error "--default-branch requires a branch name"
  | "--owner" :: val :: rest, opts, modeSet =>
    parseSyncArgsLoop rest { opts with owners := opts.owners ++ [val] } modeSet
  | ["--owner"], _, _ => .error "--owner requires an actor id"
  | "--human-only" :: rest, opts, modeSet =>
    parseSyncArgsLoop rest { opts with humanOnly := true } modeSet
  | arg :: _, _, _ =>
    if isHelpFlag arg then .ok (.help (some "sync"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for sync"

def parseAbortArgsLoop : List String → AbortOptions → Except String Command
  | [], opts =>
    if (VandVCore.trimStr opts.reason).isEmpty then .error "abort requires non-empty --reason <text>"
    else .ok (.abort opts)
  | "--json" :: rest, opts => parseAbortArgsLoop rest { opts with json := true }
  | "--run" :: val :: rest, opts => parseAbortArgsLoop rest { opts with runId := some val }
  | ["--run"], _ => .error "--run requires a run id"
  | "--branch" :: val :: rest, opts => parseAbortArgsLoop rest { opts with branch := parseBranchFlag val }
  | ["--branch"], _ => .error "--branch requires a branch name or 'current'"
  | "--reason" :: val :: rest, opts => parseAbortArgsLoop rest { opts with reason := val }
  | ["--reason"], _ => .error "--reason requires text"
  | "--repo" :: val :: rest, opts => parseAbortArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts => parseAbortArgsLoop rest { opts with remote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | "--default-branch" :: val :: rest, opts => parseAbortArgsLoop rest { opts with defaultBranch := some val }
  | ["--default-branch"], _ => .error "--default-branch requires a branch name"
  | "--actor" :: val :: rest, opts =>
    parseAbortArgsLoop rest { opts with actor := some val }
  | ["--actor"], _ => .error "--actor requires an actor id"
  | "--owner" :: val :: rest, opts =>
    parseAbortArgsLoop rest { opts with owners := opts.owners ++ [val] }
  | ["--owner"], _ => .error "--owner requires an actor id"
  | "--human-only" :: rest, opts =>
    parseAbortArgsLoop rest { opts with humanOnly := true }
  | "--principal" :: val :: rest, opts =>
    match parseOwnerPrincipal val with
    | .error e => .error e
    | .ok p => parseAbortArgsLoop rest { opts with principal := some p }
  | ["--principal"], _ => .error "--principal requires human-owner|authorized-owner-coordinator"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "abort"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for abort"

def parseEjectChangeArgsLoop : List String → EjectChangeOptions → Except String Command
  | [], opts =>
    if (VandVCore.trimStr opts.changeId).isEmpty then .error "eject-change requires --change <id>"
    else if (VandVCore.trimStr opts.reason).isEmpty then .error "eject-change requires non-empty --reason <text>"
    else .ok (.ejectChange opts)
  | "--json" :: rest, opts => parseEjectChangeArgsLoop rest { opts with json := true }
  | "--change" :: val :: rest, opts => parseEjectChangeArgsLoop rest { opts with changeId := val }
  | ["--change"], _ => .error "--change requires a change id"
  | "--run" :: val :: rest, opts => parseEjectChangeArgsLoop rest { opts with runId := some val }
  | ["--run"], _ => .error "--run requires a run id"
  | "--branch" :: val :: rest, opts => parseEjectChangeArgsLoop rest { opts with branch := parseBranchFlag val }
  | ["--branch"], _ => .error "--branch requires a branch name or 'current'"
  | "--reason" :: val :: rest, opts => parseEjectChangeArgsLoop rest { opts with reason := val }
  | ["--reason"], _ => .error "--reason requires text"
  | "--destination-changeset" :: val :: rest, opts =>
    parseEjectChangeArgsLoop rest { opts with destinationChangeSetId := some val }
  | ["--destination-changeset"], _ => .error "--destination-changeset requires a changeset id"
  | "--repo" :: val :: rest, opts => parseEjectChangeArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts => parseEjectChangeArgsLoop rest { opts with remote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | "--default-branch" :: val :: rest, opts => parseEjectChangeArgsLoop rest { opts with defaultBranch := some val }
  | ["--default-branch"], _ => .error "--default-branch requires a branch name"
  | "--actor" :: val :: rest, opts =>
    parseEjectChangeArgsLoop rest { opts with actor := some val }
  | ["--actor"], _ => .error "--actor requires an actor id"
  | "--owner" :: val :: rest, opts =>
    parseEjectChangeArgsLoop rest { opts with owners := opts.owners ++ [val] }
  | ["--owner"], _ => .error "--owner requires an actor id"
  | "--human-only" :: rest, opts =>
    parseEjectChangeArgsLoop rest { opts with humanOnly := true }
  | "--principal" :: val :: rest, opts =>
    match parseOwnerPrincipal val with
    | .error e => .error e
    | .ok p => parseEjectChangeArgsLoop rest { opts with principal := some p }
  | ["--principal"], _ => .error "--principal requires human-owner|authorized-owner-coordinator"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "eject-change"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for eject-change"

def parseGateEscapeArgsLoop : List String → GateEscapeOptions → Except String Command
  | [], opts =>
    if (VandVCore.trimStr opts.defectId).isEmpty then .error "gate-escape requires --defect <id>"
    else if (VandVCore.trimStr opts.commitSha).isEmpty then .error "gate-escape requires --commit <sha>"
    else if (VandVCore.trimStr opts.reason).isEmpty then .error "gate-escape requires non-empty --reason <text>"
    else .ok (.gateEscape opts)
  | "--json" :: rest, opts => parseGateEscapeArgsLoop rest { opts with json := true }
  | "--defect" :: val :: rest, opts => parseGateEscapeArgsLoop rest { opts with defectId := val }
  | ["--defect"], _ => .error "--defect requires a defect id"
  | "--commit" :: val :: rest, opts => parseGateEscapeArgsLoop rest { opts with commitSha := val }
  | ["--commit"], _ => .error "--commit requires a 40-hex commit sha"
  | "--reason" :: val :: rest, opts => parseGateEscapeArgsLoop rest { opts with reason := val }
  | ["--reason"], _ => .error "--reason requires text"
  | "--changeset" :: val :: rest, opts => parseGateEscapeArgsLoop rest { opts with changeSetId := some val }
  | ["--changeset"], _ => .error "--changeset requires a changeset id"
  | "--change" :: val :: rest, opts =>
    parseGateEscapeArgsLoop rest { opts with changes := opts.changes ++ [val] }
  | ["--change"], _ => .error "--change requires a change id"
  | "--defect-class" :: val :: rest, opts =>
    parseGateEscapeArgsLoop rest { opts with defectClass := some val }
  | ["--defect-class"], _ => .error "--defect-class requires a defect class"
  | "--scope" :: val :: rest, opts =>
    parseGateEscapeArgsLoop rest { opts with scope := some val }
  | ["--scope"], _ => .error "--scope requires a scope value"
  | "--repo" :: val :: rest, opts => parseGateEscapeArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts => parseGateEscapeArgsLoop rest { opts with remote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | "--default-branch" :: val :: rest, opts => parseGateEscapeArgsLoop rest { opts with defaultBranch := some val }
  | ["--default-branch"], _ => .error "--default-branch requires a branch name"
  | "--owner" :: val :: rest, opts =>
    parseGateEscapeArgsLoop rest { opts with owners := opts.owners ++ [val] }
  | ["--owner"], _ => .error "--owner requires an actor id"
  | "--human-only" :: rest, opts =>
    parseGateEscapeArgsLoop rest { opts with humanOnly := true }
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "gate-escape"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for gate-escape"

def parseStatsArgsLoop : List String → StatsOptions → Except String Command
  | [], opts =>
    if !opts.fv then .error "stats requires --fv"
    else .ok (.stats opts)
  | "--fv" :: rest, opts => parseStatsArgsLoop rest { opts with fv := true }
  | "--json" :: rest, opts => parseStatsArgsLoop rest { opts with json := true }
  | "--repo" :: val :: rest, opts => parseStatsArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts => parseStatsArgsLoop rest { opts with remote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "stats"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for stats"

def parseDoctorArgsLoop : List String → DoctorOptions → Except String Command
  | [], opts => .ok (.doctor opts)
  | "--json" :: rest, opts => parseDoctorArgsLoop rest { opts with json := true }
  | "--repo" :: val :: rest, opts => parseDoctorArgsLoop rest { opts with repoPath := some val }
  | ["--repo"], _ => .error "--repo requires a path"
  | "--remote" :: val :: rest, opts => parseDoctorArgsLoop rest { opts with remote := val }
  | ["--remote"], _ => .error "--remote requires a name"
  | "--default-branch" :: val :: rest, opts => parseDoctorArgsLoop rest { opts with defaultBranch := some val }
  | ["--default-branch"], _ => .error "--default-branch requires a branch name"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "doctor"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for doctor"

def parseGcArgsLoop : List String → GcOptions → Except String Command
  | [], opts => .ok (.gc opts)
  | "--json" :: rest, opts => parseGcArgsLoop rest { opts with json := true }
  | "--retention-ms" :: val :: rest, opts =>
    match parseStrictNatArg "--retention-ms" val with
    | .error e => .error e
    | .ok ms => parseGcArgsLoop rest { opts with retentionMs := some ms }
  | ["--retention-ms"], _ => .error "--retention-ms requires milliseconds"
  | arg :: _, _ =>
    if isHelpFlag arg then .ok (.help (some "gc"))
    else match checkForbiddenFlag arg with
      | .error msg => .error msg
      | .ok () => .error s!"unexpected argument '{sanitizeTerminalText arg}' for gc"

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

def parseAdmitSubArgs (args : List String) : Except String Command :=
  match args with
  | [arg] =>
    if isHelpFlag arg then .ok (.help (some "admit"))
    else
      match normalizeAdmitTimeoutMs args with
      | .error e => .error e
      | .ok norm =>
        match VandVShell.Admit.parseAdmitArgs norm with
        | .ok act => .ok (.admit act)
        | .error e => .error e.format
  | _ =>
    match normalizeAdmitTimeoutMs args with
    | .error e => .error e
    | .ok norm =>
      match VandVShell.Admit.parseAdmitArgs norm with
      | .ok act => .ok (.admit act)
      | .error e => .error e.format

def parseArgs : List String → Except String Command
  | [] => .error "missing command (run 'vandv --help' for usage)"
  | ["--version"] | ["-V"] => .ok .version
  | ["--help"] | ["-h"] | ["help"] => .ok (.help none)
  | ["help", topic] => .ok (.help (some topic))
  | "capabilities" :: rest => parseCapabilitiesArgs (expandEqFlags rest) false
  | "init" :: rest => parseInitArgsLoop (expandEqFlags rest) {}
  | "admit-push" :: rest => parseAdmitPushArgsLoop (expandEqFlags rest) {}
  | "run" :: rest => parseRunArgsLoop (expandEqFlags rest) {}
  | "respond" :: rest => parseRespondArgsLoop (expandEqFlags rest) {}
  | "status" :: rest => parseStatusArgsLoop (expandEqFlags rest) {}
  | "logs" :: rest => parseLogsArgsLoop (expandEqFlags rest) {}
  | "sync" :: rest => parseSyncArgsLoop (expandEqFlags rest) {} false
  | "abort" :: rest => parseAbortArgsLoop (expandEqFlags rest) {}
  | "eject-change" :: rest => parseEjectChangeArgsLoop (expandEqFlags rest) {}
  | "gate-escape" :: rest => parseGateEscapeArgsLoop (expandEqFlags rest) {}
  | "stats" :: rest => parseStatsArgsLoop (expandEqFlags rest) {}
  | "doctor" :: rest => parseDoctorArgsLoop (expandEqFlags rest) {}
  | "admit" :: rest => parseAdmitSubArgs rest
  | "gc" :: rest => parseGcArgsLoop (expandEqFlags rest) {}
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

theorem parseArgs_help : parseArgs ["--help"] = .ok (.help none) := rfl

theorem parseArgs_helpShort : parseArgs ["-h"] = .ok (.help none) := rfl

theorem parseArgs_capabilitiesJson :
    parseArgs ["capabilities", "--json"] = .ok (.capabilities true) := rfl

theorem parseArgs_empty_isError : (parseArgs []).isOk = false := rfl

theorem parseArgs_unknown_isError : (parseArgs ["--unknown"]).isOk = false := rfl

theorem parseArgs_wait_rejected : (parseArgs ["run", "--wait", "--intent", "fix"]).isOk = false := rfl

theorem parseArgs_axi_rejected : (parseArgs ["axi", "status"]).isOk = false := rfl

theorem parseArgs_daemon_rejected : (parseArgs ["daemon", "start"]).isOk = false := rfl

theorem parseArgs_respond_actionAndResolution_rejected :
    (parseArgs ["respond", "--action", "fix", "--owner-resolution", "{\"kind\":\"retry-parked-step\"}"]).isOk = false := rfl

end VandVCLI
