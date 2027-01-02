module

import VandVCore
import VandVCLI.Context

open VandVCore
open VandVShell.Posix

def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"CliTest FAILED: {msg}")

def requireTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    failTest label

def expectCliOk {α ε : Type} [Repr ε] (label : String) (r : Except ε α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => failTest s!"{label}: unexpected error {reprStr e}"

def expectJson (label raw : String) : IO JsonValue :=
  match parseJson raw with
  | .ok v => pure v
  | .error e => failTest s!"{label}: invalid JSON ({e.format}): {raw}"

def expectObj (label : String) (v : JsonValue) : IO (List (String × JsonValue)) :=
  match v.asObject? with
  | some es => pure es
  | none => failTest s!"{label}: expected JSON object, got {renderJson v}"

def expectField (label : String) (es : List (String × JsonValue)) (k : String) : IO JsonValue :=
  match jsonFindEntry es k with
  | some v => pure v
  | none => failTest s!"{label}: missing field '{k}'"

def expectStrField (label : String) (es : List (String × JsonValue)) (k : String) : IO String := do
  match ← expectField label es k with
  | .str s => pure s
  | other => failTest s!"{label}.{k}: expected string, got {renderJson other}"

def expectBoolField (label : String) (es : List (String × JsonValue)) (k : String) : IO Bool := do
  match ← expectField label es k with
  | .bool b => pure b
  | other => failTest s!"{label}.{k}: expected bool, got {renderJson other}"

def expectArrField (label : String) (es : List (String × JsonValue)) (k : String) : IO (List JsonValue) := do
  match ← expectField label es k with
  | .arr xs => pure xs
  | other => failTest s!"{label}.{k}: expected array, got {renderJson other}"

def expectNatField (label : String) (es : List (String × JsonValue)) (k : String) : IO Nat := do
  match ← expectField label es k with
  | .num n =>
    if n.exponent == 0 && n.mantissa >= 0 then pure n.mantissa.toNat
    else failTest s!"{label}.{k}: expected nat, got {renderJson (.num n)}"
  | other => failTest s!"{label}.{k}: expected number, got {renderJson other}"

def hasSubstring (haystack needle : String) : Bool :=
  needle.isEmpty || (haystack.splitOn needle).length > 1

def pathExists (p : String) : IO Bool :=
  System.FilePath.pathExists (System.FilePath.mk p)

def writeFile0600 (path content : String) : IO Unit := do
  let fp := System.FilePath.mk path
  if let some parent := fp.parent then
    IO.FS.createDirAll parent
  if ← pathExists path then
    IO.FS.removeFile fp
  match ← openFile0600 path true true with
  | .error e => failTest s!"openFile0600 {path}: {reprStr e}"
  | .ok fd =>
    let _ ← closeFd fd
  IO.FS.writeFile fp content
  IO.setAccessRights fp { user := { read := true, write := true }, group := {}, other := {} }

def writeExecutable (path content : String) : IO Unit := do
  let fp := System.FilePath.mk path
  if let some parent := fp.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile fp content
  IO.setAccessRights fp
    { user := { read := true, write := true, execution := true }
      group := { read := true, execution := true }
      other := { read := true, execution := true } }

def writeText (path content : String) : IO Unit := do
  let fp := System.FilePath.mk path
  if let some parent := fp.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile fp content

structure CliEnv where
  vandvBin : String
  ptyRunner : String
  workDir : String
  cleanDir : String
  hostileTmp : String
  fakeCliAgy : String
  fakeDriverGh : String
  fakeBaseGh : String

def runProc
    (cmd : String)
    (args : Array String)
    (cwd? : Option String := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output
    { cmd := cmd
      args := args
      cwd := cwd?.map System.FilePath.mk
      env := env }

def runVandv
    (ce : CliEnv)
    (args : Array String)
    (vandvHome : String)
    (cwd? : Option String := none)
    (extraEnv : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  runProc ce.vandvBin args cwd?
    (#[("VANDV_HOME", some vandvHome)] ++ extraEnv)

def runVandvPty
    (ce : CliEnv)
    (args : Array String)
    (vandvHome : String)
    (cwd? : Option String := none)
    (extraEnv : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  runProc ce.ptyRunner (#[ce.vandvBin] ++ args) cwd?
    (#[("VANDV_HOME", some vandvHome)] ++ extraEnv)

def runGitRaw
    (dir : String)
    (args : Array String)
    (extraEnv : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  runProc "git" (#["-C", dir] ++ args) none
    (#[ ("GIT_CONFIG_NOSYSTEM", some "1")
      , ("GIT_CONFIG_GLOBAL", some "/dev/null")
      , ("GIT_TERMINAL_PROMPT", some "0")
      , ("GIT_DIR", none)
      , ("GIT_WORK_TREE", none)
      , ("GIT_OBJECT_DIRECTORY", none)
      , ("GIT_ALTERNATE_OBJECT_DIRECTORIES", none) ] ++ extraEnv)

def runGitChecked (dir : String) (args : Array String) : IO String := do
  let out ← runGitRaw dir args
  if out.exitCode != 0 then
    failTest s!"git {args} in {dir} exited {out.exitCode}: {out.stderr}"
  return trimStr out.stdout

def defaultRepoYaml : String :=
  "allow_repo_commands: true\n" ++
  "disable_project_settings: true\n" ++
  "no_ci: false\n" ++
  "commands:\n" ++
  "  verify: \"sh -c 'test -f src/app.txt && echo CLI_VERIFY_OK'\"\n" ++
  "  lint: \"true\"\n"

def initTestRepoPair (base label yamlContent : String) : IO (String × String × String) := do
  let root := base ++ "/" ++ label
  let remoteDir := root ++ "/origin.git"
  let srcDir := root ++ "/src"
  IO.FS.createDirAll (System.FilePath.mk remoteDir)
  IO.FS.createDirAll (System.FilePath.mk srcDir)
  let r1 ← runProc "git" #["init", "-q", "--bare", "-b", "main", remoteDir] none
    #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null")]
  requireTrue s!"{label} bare init" (r1.exitCode == 0)
  let r2 ← runProc "git" #["init", "-q", "-b", "main", srcDir] none
    #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null")]
  requireTrue s!"{label} src init" (r2.exitCode == 0)
  let _ ← runGitChecked srcDir #["config", "user.name", "Test Owner"]
  let _ ← runGitChecked srcDir #["config", "user.email", "owner@example.invalid"]
  let _ ← runGitChecked srcDir #["config", "commit.gpgsign", "false"]
  let _ ← runGitChecked srcDir #["remote", "add", "origin", remoteDir]
  writeText (srcDir ++ "/.vandv.yaml") yamlContent
  writeText (srcDir ++ "/src/app.txt") "initial=true\n"
  writeText (srcDir ++ "/docs/guide.md") "# Guide\n"
  let _ ← runGitChecked srcDir #["add", "-A"]
  let _ ← runGitChecked srcDir #["commit", "-q", "-m", "chore: initial repo setup"]
  let _ ← runGitChecked srcDir #["push", "-q", "-u", "origin", "main"]
  let mainSha ← runGitChecked srcDir #["rev-parse", "HEAD"]
  return (remoteDir, srcDir, mainSha)

def checkoutFeatureBranch (srcDir branchName fileRel fileContent msg : String) : IO String := do
  let _ ← runGitChecked srcDir #["checkout", "-q", "main"]
  let _ ← runGitChecked srcDir #["checkout", "-q", "-b", branchName]
  writeText (srcDir ++ "/" ++ fileRel) fileContent
  let _ ← runGitChecked srcDir #["add", "-A"]
  let _ ← runGitChecked srcDir #["commit", "-q", "-m", msg]
  runGitChecked srcDir #["rev-parse", "HEAD"]

def mkPassingGraphQLJson : String :=
  renderJson (.obj [
    ("data", .obj [
      ("repository", .obj [
        ("object", .obj [
          ("statusCheckRollup", .obj [
            ("contexts", .obj [
              ("nodes", .arr [
                .obj [
                  ("__typename", .str "CheckRun"),
                  ("name", .str "verify"),
                  ("status", .str "COMPLETED"),
                  ("conclusion", .str "SUCCESS"),
                  ("checkSuite", .obj [("app", .obj [("slug", .str "github-actions")])])
                ]
              ]),
              ("pageInfo", .obj [
                ("hasNextPage", .bool false),
                ("endCursor", .str "")
              ])
            ])
          ])
        ])
      ])
    ])
  ])

def setupFakeHarnessForHome
    (ce : CliEnv)
    (vandvHome fakeAgyDir ghStateDir remoteDir binDir scenario : String) : IO String := do
  IO.FS.createDirAll (System.FilePath.mk fakeAgyDir)
  IO.FS.createDirAll (System.FilePath.mk ghStateDir)
  IO.FS.createDirAll (System.FilePath.mk binDir)
  writeText (fakeAgyDir ++ "/scenario") scenario
  writeText (ghStateDir ++ "/graphql.json") mkPassingGraphQLJson
  let agyWrapper := binDir ++ "/fake-agy-wrapped"
  writeExecutable agyWrapper
    ("#!/bin/sh\nset -eu\n" ++
     "export VANDV_DRIVER_FAKE_DIR='" ++ fakeAgyDir ++ "'\n" ++
     "export VANDV_FAKE_AGY_MODEL='gemini-4-neon-xhigh'\n" ++
     "exec '" ++ ce.fakeCliAgy ++ "' \"$@\"\n")
  let ghShim := binDir ++ "/gh"
  writeExecutable ghShim
    ("#!/bin/sh\nset -eu\n" ++
     "export FAKE_GH_STATE_DIR='" ++ ghStateDir ++ "'\n" ++
     "export FAKE_DRIVER_REMOTE_REPO='" ++ remoteDir ++ "'\n" ++
     "export FAKE_DRIVER_BASE_GH='" ++ ce.fakeBaseGh ++ "'\n" ++
     "exec '" ++ ce.fakeDriverGh ++ "' \"$@\"\n")
  let cfgYaml :=
    "agent_config:\n" ++
    "  antigravity:\n" ++
    "    model: gemini-4-neon-xhigh\n" ++
    "    effort: xhigh\n" ++
    "agent_path_override:\n" ++
    "  antigravity: \"" ++ agyWrapper ++ "\"\n"
  writeFile0600 (vandvHome ++ "/config.yaml") cfgYaml
  let curPath := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
  return binDir ++ ":" ++ curPath

def assertWatchdogRunShape (label : String) (runEs : List (String × JsonValue)) : IO Unit := do
  let _ ← expectField label runEs "id"
  let _ ← expectField label runEs "branch"
  let _ ← expectStrField label runEs "status"
  let _ ← expectStrField label runEs "liveness"
  let _ ← expectBoolField label runEs "parked"
  let _ ← expectBoolField label runEs "awaiting_agent"
  let _ ← expectBoolField label runEs "has_gate"
  let steps ← expectArrField label runEs "active_steps"
  for st in steps do
    let ses ← expectObj s!"{label}.active_steps[]" st
    let _ ← expectStrField s!"{label}.step" ses "step"
    let _ ← expectStrField s!"{label}.step" ses "status"
    let _ ← expectNatField s!"{label}.step" ses "active_seconds"
    let _ ← expectNatField s!"{label}.step" ses "round_active_seconds"
    let _ ← expectNatField s!"{label}.step" ses "round"
    let _ ← expectNatField s!"{label}.step" ses "fix_round"
    let _ ← expectNatField s!"{label}.step" ses "fix_budget"
    let _ ← expectField s!"{label}.step" ses "last_activity"

def testSuite1BinaryAndUsageSurface (ce : CliEnv) : IO Unit := do
  match ← lstatPath ce.vandvBin with
  | .error e => failTest s!"lstat vandv binary failed: {reprStr e}"
  | .ok st =>
    requireTrue "vandv binary is regular file" (st.kind == .file)
    requireTrue s!"vandv binary size {st.size} <= 10485760" (st.size <= 10485760)
    IO.println s!"vandv-cli-test: binary size = {st.size} bytes (limit 10485760)"

  let coldHome := ce.workDir ++ "/suite1-absent-home"
  let vOut ← runVandv ce #["--version"] coldHome (some ce.cleanDir)
  requireTrue "--version exit 0" (vOut.exitCode == 0)
  requireTrue "--version exact text" (trimStr vOut.stdout == VandVCore.versionLine)
  let vShort ← runVandv ce #["-V"] coldHome (some ce.cleanDir)
  requireTrue "-V exit 0" (vShort.exitCode == 0 && trimStr vShort.stdout == VandVCore.versionLine)

  let hOut ← runVandv ce #["--help"] coldHome (some ce.cleanDir)
  requireTrue "--help exit 0" (hOut.exitCode == 0 && hasSubstring hOut.stdout "vandv run")
  for flagTok in ["--author", "--owner", "--human-only", "--actor", "--principal", "--fixer", "--external", "| --all)", "vandv migrate db", "vandv migrate config", "Ownership & Principal Notes:", "vandv status --json"] do
    requireTrue s!"--help documents {flagTok}" (hasSubstring hOut.stdout flagTok)
  let hShort ← runVandv ce #["-h"] coldHome (some ce.cleanDir)
  requireTrue "-h exit 0" (hShort.exitCode == 0)
  for (hLabel, hArgs) in
      [ ("admit --help", #["admit", "--help"])
      , ("admit status --help", #["admit", "status", "--help"])
      , ("admit --memory 1GiB -h", #["admit", "--memory", "1GiB", "-h"]) ] do
    let ahOut ← runVandv ce hArgs coldHome (some ce.cleanDir)
    requireTrue s!"{hLabel} exit 0 with usage" (ahOut.exitCode == 0 && hasSubstring ahOut.stdout "vandv admit")

  let capsJsonOut ← runVandv ce #["capabilities", "--json"] coldHome (some ce.cleanDir)
  requireTrue "capabilities --json exit 0" (capsJsonOut.exitCode == 0)
  let capsVal ← expectJson "capabilities" capsJsonOut.stdout
  let capsEs ← expectObj "capabilities" capsVal
  requireTrue "capabilities no_daemon true" (← expectBoolField "caps" capsEs "no_daemon")
  requireTrue "capabilities stage_and_prompt_hook true" (← expectBoolField "caps" capsEs "stage_and_prompt_hook")
  requireTrue "capabilities concurrency_mode fail-fast" ((← expectStrField "caps" capsEs "concurrency_mode") == "fail-fast")
  let cmds ← expectArrField "caps" capsEs "commands"
  requireTrue "capabilities exposes >= 15 commands" (cmds.length >= 15)

  let capsToon ← runVandv ce #["capabilities"] coldHome (some ce.cleanDir)
  requireTrue "capabilities TOON exit 0" (capsToon.exitCode == 0 && hasSubstring capsToon.stdout "no_daemon: true")

  let badInvocations : List (String × Array String) :=
    [ ("no-args", #[])
    , ("wait-flag", #["run", "--wait", "--intent", "valid intent"])
    , ("axi-tree", #["axi", "status"])
    , ("daemon-cmd", #["daemon", "start"])
    , ("update-cmd", #["update"])
    , ("tui-cmd", #["tui"])
    , ("wizard-cmd", #["wizard"])
    , ("help-subcommand", #["help"])
    , ("help-topic-subcommand", #["help", "run"])
    , ("removed-no-publish-intent", #["run", "--no-publish-intent", "--intent", "valid"])
    , ("removed-run-id", #["run", "--run-id", "run-1", "--intent", "valid"])
    , ("removed-instructions", #["respond", "--action", "fix", "--instructions", "text"])
    , ("removed-cleanup", #["respond", "--action", "retry", "--cleanup"])
    , ("removed-destination-changeset", #["eject-change", "--change", "c1", "--reason", "r", "--destination-changeset", "cs-1"])
    , ("shorthand-principal", #["abort", "--reason", "why", "--principal", "coordinator"])
    , ("abort-empty-reason", #["abort", "--reason", "   "])
    , ("stats-missing-fv", #["stats"])
    , ("respond-action-and-resolution", #["respond", "--action", "fix", "--owner-resolution", "{\"kind\":\"retry-parked-step\"}"])
    , ("respond-action-and-proposal", #["respond", "--action", "fix", "--two-part-proposal", "{}"])
    , ("status-all-branch", #["status", "--all", "--branch", "feat/x"])
    , ("status-branch-all", #["status", "--branch", "feat/x", "--all"])
    , ("status-all-branch-current", #["status", "--all", "--branch", "current"])
    , ("status-branch-current-all", #["status", "--branch", "current", "--all"])
    , ("status-all-run", #["status", "--all", "--run", "run-1"])
    , ("status-run-all", #["status", "--run", "run-1", "--all"])
    , ("status-all-inline-val", #["status", "--all=true"]) ]
  for (label, args) in badInvocations do
    let out ← runVandv ce args coldHome (some ce.cleanDir)
    requireTrue s!"{label} exits 2 (got {out.exitCode})" (out.exitCode == 2)
  let statusAllConflictJson ← runVandv ce #["status", "--all", "--branch", "feat/x", "--json"] coldHome (some ce.cleanDir)
  requireTrue s!"status --all --branch --json exits 2 (got {statusAllConflictJson.exitCode})"
    (statusAllConflictJson.exitCode == 2)
  let statusAllConflictEs ← expectObj "statusAllConflictJson"
    (← expectJson "statusAllConflictJson" statusAllConflictJson.stdout)
  requireTrue "statusAllConflictJson ok=false" (!(← expectBoolField "statusAllConflictJson" statusAllConflictEs "ok"))
  requireTrue "statusAllConflictJson exit_code=2" ((← expectNatField "statusAllConflictJson" statusAllConflictEs "exit_code") == 2)
  requireTrue "statusAllConflictJson error explains exclusivity"
    (hasSubstring (← expectStrField "statusAllConflictJson" statusAllConflictEs "error")
      "--all cannot be combined with --branch or --run")
  let eqValErr ← runVandv ce #["run", "--intent", "--foo=--json", "--bogus-flag"] coldHome (some ce.cleanDir)
  requireTrue s!"eqValErr exits 2 (got {eqValErr.exitCode})" (eqValErr.exitCode == 2)
  requireTrue "eqValErr does not treat --json inside --intent value as --json flag"
    (!(trimStr eqValErr.stdout).startsWith "{")
  requireTrue "eqValErr reports unexpected --bogus-flag instead of splitting --foo=--json"
    (hasSubstring eqValErr.stderr "unexpected argument '--bogus-flag'")
  let dashEqReason ← runVandv ce #["abort", "--reason", "--flag=val failed", "--bogus-flag"] coldHome (some ce.cleanDir)
  requireTrue s!"dashEqReason exits 2 (got {dashEqReason.exitCode})" (dashEqReason.exitCode == 2)
  requireTrue "dashEqReason preserves --flag=val value without splitting"
    (hasSubstring dashEqReason.stderr "unexpected argument '--bogus-flag'")
  requireTrue "suite1 did not materialize absent VANDV_HOME" (!(← pathExists coldHome))
  IO.println "CliTest Suite 1 (binary size, usage surface, forbidden flags): OK"

def measureWarmLatencyMs (ce : CliEnv) (args : Array String) (vandvHome cwd : String) (iters : Nat) :
    IO (Nat × Nat × Nat) := do
  let _ ← runVandv ce args vandvHome (some cwd)
  let mut samples : List Nat := []
  for _ in List.range iters do
    let t0 ← IO.monoMsNow
    let out ← runVandv ce args vandvHome (some cwd)
    let t1 ← IO.monoMsNow
    requireTrue s!"latency probe {args} exit 0" (out.exitCode == 0)
    samples := samples ++ [t1 - t0]
  let sorted := samples.mergeSort (· <= ·)
  let minMs := sorted.head?.getD 0
  let maxMs := sorted.reverse.head?.getD 0
  let medMs := sorted[sorted.length / 2]?.getD 0
  return (minMs, medMs, maxMs)

def testSuite2ColdZeroFileCreationAndLatency (ce : CliEnv) : IO Unit := do
  let (_, coldRepoDir, _) ← initTestRepoPair ce.workDir "suite2-cold-repo" defaultRepoYaml
  let coldHome := ce.workDir ++ "/never-created-vandv-home"
  requireTrue "coldHome absent initially" (!(← pathExists coldHome))

  let roCommands : List (String × Array String) :=
    [ ("--version", #["--version"])
    , ("-V", #["-V"])
    , ("--help", #["--help"])
    , ("-h", #["-h"])
    , ("capabilities", #["capabilities"])
    , ("capabilities --json", #["capabilities", "--json"])
    , ("status", #["status"])
    , ("status --json", #["status", "--json"])
    , ("status --all", #["status", "--all"])
    , ("status --all --json", #["status", "--all", "--json"])
    , ("logs", #["logs"])
    , ("logs --json", #["logs", "--json"])
    , ("stats --fv", #["stats", "--fv"])
    , ("stats --fv --json", #["stats", "--fv", "--json"])
    , ("doctor", #["doctor"])
    , ("doctor --json", #["doctor", "--json"])
    , ("admit status", #["admit", "status"])
    , ("admit status --json", #["admit", "status", "--json"])
    , ("gc --json", #["gc", "--json"]) ]

  for cwd in [ce.cleanDir, coldRepoDir] do
    for (label, args) in roCommands do
      let out ← runVandv ce args coldHome (some cwd)
      requireTrue s!"cold-RO '{label}' in {cwd} exit 0 (stderr={out.stderr})" (out.exitCode == 0)
      requireTrue s!"cold-RO '{label}' in {cwd} created 0 files in absent VANDV_HOME" (!(← pathExists coldHome))

  let stOut ← runVandv ce #["status", "--json"] coldHome (some coldRepoDir)
  let stVal ← expectJson "cold status" stOut.stdout
  let stEs ← expectObj "cold status" stVal
  requireTrue "cold status ownership is null" ((← expectField "cold status" stEs "ownership") == .null)
  let runVal ← expectField "cold status" stEs "run"
  let runEs ← expectObj "cold status.run" runVal
  assertWatchdogRunShape "cold-status" runEs
  requireTrue "cold status liveness=idle" ((← expectStrField "cold-status" runEs "liveness") == "idle")
  requireTrue "cold status has_gate=false" (!(← expectBoolField "cold-status" runEs "has_gate"))
  requireTrue "cold status parked=false" (!(← expectBoolField "cold-status" runEs "parked"))
  requireTrue "cold status awaiting_agent=false" (!(← expectBoolField "cold-status" runEs "awaiting_agent"))
  requireTrue "cold status active_steps empty" ((← expectArrField "cold-status" runEs "active_steps").isEmpty)
  let nonRepoStOut ← runVandv ce #["status", "--json"] coldHome (some ce.cleanDir)
  requireTrue "cold non-repo status exit 0" (nonRepoStOut.exitCode == 0)
  let nonRepoStEs ← expectObj "cold non-repo status" (← expectJson "cold non-repo status" nonRepoStOut.stdout)
  requireTrue "cold non-repo status ownership is null" ((← expectField "cold non-repo status" nonRepoStEs "ownership") == .null)
  let coldToonOut ← runVandv ce #["status"] coldHome (some coldRepoDir)
  requireTrue "cold TOON status exit 0" (coldToonOut.exitCode == 0 && hasSubstring coldToonOut.stdout "ownership: null")
  let coldAllRepoOut ← runVandv ce #["status", "--all", "--json"] coldHome (some coldRepoDir)
  requireTrue "cold status --all in repo exit 0" (coldAllRepoOut.exitCode == 0)
  let coldAllRepoEs ← expectObj "cold status --all repo" (← expectJson "cold status --all repo" coldAllRepoOut.stdout)
  requireTrue "cold status --all in repo sets non-empty repo string"
    (!(← expectStrField "cold status --all repo" coldAllRepoEs "repo").isEmpty)
  requireTrue "cold status --all in repo cold_missing_home=true"
    (← expectBoolField "cold status --all repo" coldAllRepoEs "cold_missing_home")
  requireTrue "cold status --all in repo runs empty"
    ((← expectArrField "cold status --all repo" coldAllRepoEs "runs").isEmpty)
  let coldAllGlobalOut ← runVandv ce #["status", "--all", "--json"] coldHome (some ce.cleanDir)
  requireTrue "cold status --all outside repo exit 0" (coldAllGlobalOut.exitCode == 0)
  let coldAllGlobalEs ← expectObj "cold status --all global" (← expectJson "cold status --all global" coldAllGlobalOut.stdout)
  requireTrue "cold status --all outside repo sets repo=null"
    ((← expectField "cold status --all global" coldAllGlobalEs "repo") == .null)
  requireTrue "cold status --all outside repo cold_missing_home=true"
    (← expectBoolField "cold status --all global" coldAllGlobalEs "cold_missing_home")
  requireTrue "cold status --all outside repo runs empty"
    ((← expectArrField "cold status --all global" coldAllGlobalEs "runs").isEmpty)
  let coldAllToonOut ← runVandv ce #["status", "--all"] coldHome (some ce.cleanDir)
  requireTrue "cold status --all TOON exit 0"
    (coldAllToonOut.exitCode == 0 &&
     hasSubstring coldAllToonOut.stdout "repo: null" &&
     hasSubstring coldAllToonOut.stdout "cold_missing_home: true" &&
     hasSubstring coldAllToonOut.stdout "runs[0]:")
  requireTrue "coldHome still absent after cold status ownership checks" (!(← pathExists coldHome))

  let docOut ← runVandv ce #["doctor", "--json"] coldHome (some coldRepoDir)
  let docVal ← expectJson "cold doctor" docOut.stdout
  let docEs ← expectObj "cold doctor" docVal
  let checks ← expectArrField "cold doctor" docEs "checks"
  requireTrue "cold doctor returned checks" (!checks.isEmpty)
  requireTrue "coldHome still absent after checks" (!(← pathExists coldHome))

  let gcOut ← runVandv ce #["gc", "--json"] coldHome (some coldRepoDir)
  let gcEs ← expectObj "cold gc" (← expectJson "cold gc" gcOut.stdout)
  requireTrue "cold gc reports cold_missing_home=true" (← expectBoolField "cold gc" gcEs "cold_missing_home")
  let coldLogsOut ← runVandv ce #["logs", "--json"] coldHome (some coldRepoDir)
  let coldLogsEs ← expectObj "cold logs" (← expectJson "cold logs" coldLogsOut.stdout)
  requireTrue "cold logs reports cold_missing_home=true" (← expectBoolField "cold logs" coldLogsEs "cold_missing_home")
  requireTrue "cold logs status is null" ((← expectField "cold logs" coldLogsEs "status") == .null)
  requireTrue "cold logs parked is false" (!(← expectBoolField "cold logs" coldLogsEs "parked"))
  requireTrue "cold logs parking_reasons empty" ((← expectArrField "cold logs" coldLogsEs "parking_reasons").isEmpty)
  requireTrue "cold logs defects empty" ((← expectArrField "cold logs" coldLogsEs "defects").isEmpty)
  requireTrue "coldHome still absent after cold gc and cold logs" (!(← pathExists coldHome))

  let (vMin, vMed, vMax) ← measureWarmLatencyMs ce #["--version"] coldHome coldRepoDir 5
  let (sMin, sMed, sMax) ← measureWarmLatencyMs ce #["status", "--json"] coldHome coldRepoDir 5
  IO.println s!"vandv-cli-test latency (diagnostic): --version min/med/max={vMin}/{vMed}/{vMax}ms, status --json min/med/max={sMin}/{sMed}/{sMax}ms"
  requireTrue "coldHome still absent after latency probes" (!(← pathExists coldHome))
  IO.println "CliTest Suite 2 (cold zero-file creation & warm latency diagnostics): OK"

def testSuite3InitAndStageAndPromptHook (ce : CliEnv) : IO Unit := do
  let (_, srcDir, _) ← initTestRepoPair ce.workDir "suite3-hook-repo" defaultRepoYaml
  let vandvHome := ce.workDir ++ "/suite3-home"

  let initOut ← runVandv ce #["init", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"vandv init exit 0 (stdout={initOut.stdout}, stderr={initOut.stderr})" (initOut.exitCode == 0)
  let initEs ← expectObj "init" (← expectJson "init" initOut.stdout)
  requireTrue "init ok=true" (← expectBoolField "init" initEs "ok")
  requireTrue "init gate_remote=gate" ((← expectStrField "init" initEs "gate_remote") == "gate")
  let gateRepo ← expectStrField "init" initEs "gate_repo"
  let wtRepo ← expectStrField "init" initEs "worktree_repo"
  let hookPath ← expectStrField "init" initEs "hook_path"

  match ← lstatPath vandvHome with
  | .ok st => requireTrue "VANDV_HOME mode 0700" (st.kind == .dir && st.mode == 0o700)
  | .error e => failTest s!"lstat VANDV_HOME: {reprStr e}"
  match ← lstatPath hookPath with
  | .ok st => requireTrue "pre-receive hook mode 0700" (st.kind == .file && st.mode == 0o700)
  | .error e => failTest s!"lstat hook: {reprStr e}"
  requireTrue "bare worktree repo exists" (← pathExists wtRepo)
  let gateRemoteUrl ← runGitChecked srcDir #["remote", "get-url", "gate"]
  requireTrue "gate remote points to gate_repo" (gateRemoteUrl == gateRepo)

  let initAgain ← runVandv ce #["init", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  requireTrue "vandv init is idempotent" (initAgain.exitCode == 0)
  let clobberOrigin ← runVandv ce #["init", "--repo", srcDir, "--remote", "origin", "--json"] vandvHome (some ce.cleanDir)
  requireTrue "vandv init refuses clobbering existing origin remote" (clobberOrigin.exitCode != 0)
  requireTrue "clobberOrigin error mentions refusing to overwrite existing remote"
    (hasSubstring (clobberOrigin.stdout ++ clobberOrigin.stderr) "refusing to overwrite existing remote")

  let docOut ← runVandv ce #["doctor", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  let docEs ← expectObj "post-init doctor" (← expectJson "post-init doctor" docOut.stdout)
  requireTrue "post-init doctor healthy=true" (← expectBoolField "post-init doctor" docEs "healthy")
  let checks ← expectArrField "post-init doctor" docEs "checks"
  let hookCheckOk := checks.any fun c =>
    match c.asObject? with
    | some ces => jsonFindEntry ces "name" == some (.str "gate_hook") && jsonFindEntry ces "status" == some (.str "ok")
    | none => false
  requireTrue "doctor reports gate_hook=ok after init" hookCheckOk

  let pushMain ← runGitRaw srcDir #["push", "gate", "main"] #[("VANDV_HOME", some vandvHome)]
  requireTrue "pre-receive rejects default branch push" (pushMain.exitCode != 0)
  requireTrue "default branch push error mentions main"
    (hasSubstring (pushMain.stderr ++ pushMain.stdout) "default branch")

  let featSha ← checkoutFeatureBranch srcDir "feat/hook-stage" "src/app.txt" "hook=1\n" "feat: stage hook test"
  let nestedPush ← runGitRaw srcDir #["push", "gate", "feat/hook-stage"]
    #[("VANDV_HOME", some vandvHome), ("VANDV_AGENT_TURN", some "1")]
  requireTrue "pre-receive rejects nested VANDV_AGENT_TURN push" (nestedPush.exitCode != 0)
  requireTrue "nestedPush error mentions nested gate and VANDV_AGENT_TURN"
    (hasSubstring (nestedPush.stderr ++ nestedPush.stdout) "nested gate" &&
     hasSubstring (nestedPush.stderr ++ nestedPush.stdout) "VANDV_AGENT_TURN")

  let fakeNoMistakesBin := ce.cleanDir ++ "/no-mistakes"
  let ptyBytes ← IO.FS.readBinFile (System.FilePath.mk ce.ptyRunner)
  IO.FS.writeBinFile (System.FilePath.mk fakeNoMistakesBin) ptyBytes
  IO.setAccessRights (System.FilePath.mk fakeNoMistakesBin)
    { user := { read := true, write := true, execution := true }
      group := { read := true, execution := true }
      other := { read := true, execution := true } }
  let nestedAncPush ← runProc fakeNoMistakesBin
    #["--no-pty", "git", "push", "gate", "feat/hook-stage"] (some srcDir)
    #[ ("VANDV_HOME", some vandvHome)
     , ("GIT_CONFIG_NOSYSTEM", some "1")
     , ("GIT_CONFIG_GLOBAL", some "/dev/null")
     , ("GIT_TERMINAL_PROMPT", some "0") ]
  let nestedAncCombined := nestedAncPush.stderr ++ nestedAncPush.stdout
  requireTrue "pre-receive rejects real no-mistakes process ancestry" (nestedAncPush.exitCode != 0)
  requireTrue s!"real no-mistakes ancestry error mentions ancestor pid and (no-mistakes) (got: {nestedAncCombined})"
    (hasSubstring nestedAncCombined "nested gate ancestor process pid" &&
     hasSubstring nestedAncCombined "(no-mistakes)")

  let spacedWrapDir := ce.cleanDir ++ "/space wrap dir"
  IO.FS.createDirAll (System.FilePath.mk spacedWrapDir)
  let hookPushEnv : Array (String × Option String) :=
    #[ ("VANDV_HOME", some vandvHome)
     , ("GIT_CONFIG_NOSYSTEM", some "1")
     , ("GIT_CONFIG_GLOBAL", some "/dev/null")
     , ("GIT_TERMINAL_PROMPT", some "0") ]
  for wrapName in ["vandv", "no-mistakes"] do
    let wrapScript := spacedWrapDir ++ "/" ++ wrapName
    writeText wrapScript "#!/bin/sh\n\"$@\"\n"
    IO.setAccessRights (System.FilePath.mk wrapScript)
      { user := { read := true, write := true, execution := true }
        group := { read := true, execution := true }
        other := { read := true, execution := true } }
    let assertNestedAncestry (lbl : String) (out : IO.Process.Output) : IO Unit := do
      let combined := out.stderr ++ out.stdout
      requireTrue s!"pre-receive rejects {lbl} {wrapName} ancestry (exit={out.exitCode}, out={combined})"
        (out.exitCode != 0)
      requireTrue s!"{lbl} {wrapName} ancestry error mentions ancestor pid and ({wrapName}) (got: {combined})"
        (hasSubstring combined "nested gate ancestor process pid" &&
         hasSubstring combined s!"({wrapName})")
    let nestedShellPush ← runProc "/bin/sh"
      #[wrapScript, "git", "push", "gate", "feat/hook-stage"] (some srcDir) hookPushEnv
    assertNestedAncestry "shell-wrapped" nestedShellPush
    let nestedEmptyArgv0Push ← runProc "/bin/bash"
      #["-c", "exec -a '' /bin/bash -o pipefail \"$1\" git push gate feat/hook-stage", "_", wrapScript] (some srcDir) hookPushEnv
    assertNestedAncestry "empty-argv0 bash -o pipefail" nestedEmptyArgv0Push
    let nestedBashExtglobPush ← runProc "/bin/bash"
      #["-O", "extglob", wrapScript, "git", "push", "gate", "feat/hook-stage"] (some srcDir) hookPushEnv
    assertNestedAncestry "bash -O extglob" nestedBashExtglobPush
    let nestedShPlusPush ← runProc "/bin/sh"
      #["+", "-e", wrapScript, "git", "push", "gate", "feat/hook-stage"] (some srcDir) hookPushEnv
    assertNestedAncestry "sh + -e" nestedShPlusPush
    let nestedEnvSQuotedPush ← runProc "/usr/bin/env"
      #["-S", s!"FOO='\\' # ' /bin/sh + -e '{wrapScript}' git push gate feat/hook-stage"] (some srcDir) hookPushEnv
    assertNestedAncestry "env -S escaped-quote sh + -e" nestedEnvSQuotedPush
    let chunk1kCli := String.ofList (List.replicate 1024 'b')
    let mut pad100kCli := ""
    for _ in List.range 100 do
      pad100kCli := pad100kCli ++ chunk1kCli
    let nestedHugeArgvPush ← runProc "/bin/bash"
      #["--rcfile", pad100kCli, "--rcfile", pad100kCli, "--rcfile", pad100kCli,
        wrapScript, "git", "push", "gate", "feat/hook-stage"] (some srcDir) hookPushEnv
    assertNestedAncestry ">300KiB bash --rcfile x3" nestedHugeArgvPush
    if System.Platform.isOSX then
      for zFlag in ["-O", "-oerrexit", "-ocorrectall", "+"] do
        let nestedZshPush ← runProc "/bin/zsh"
          #[zFlag, wrapScript, "git", "push", "gate", "feat/hook-stage"] (some srcDir) hookPushEnv
        assertNestedAncestry s!"zsh {zFlag}" nestedZshPush
      for (kLbl, kArgs) in
        [ ("ksh ++", #["++", wrapScript, "git", "push", "gate", "feat/hook-stage"]),
          ("ksh -o -o errexit", #["-o", "-o", "errexit", wrapScript, "git", "push", "gate", "feat/hook-stage"]),
          ("ksh +o -o errexit", #["+o", "-o", "errexit", wrapScript, "git", "push", "gate", "feat/hook-stage"]),
          ("ksh -c +c", #["-c", "+c", wrapScript, "git", "push", "gate", "feat/hook-stage"]),
          ("ksh -ec +c", #["-ec", "+c", wrapScript, "git", "push", "gate", "feat/hook-stage"]) ] do
        let nestedKshPush ← runProc "/bin/ksh" kArgs (some srcDir) hookPushEnv
        assertNestedAncestry kLbl nestedKshPush

  let benignShWrap := spacedWrapDir ++ "/benign-sh-wrapper"
  writeText benignShWrap "#!/bin/sh\n\"$@\"\n"
  IO.setAccessRights (System.FilePath.mk benignShWrap)
    { user := { read := true, write := true, execution := true }
      group := { read := true, execution := true }
      other := { read := true, execution := true } }
  let benignShPush ← runProc "/bin/sh"
    #[benignShWrap, "git", "push", "gate", "HEAD:refs/heads/feat/hook-benign-sh"] (some srcDir) hookPushEnv
  requireTrue s!"pre-receive allows benign sh wrapper push (exit={benignShPush.exitCode}, out={benignShPush.stderr ++ benignShPush.stdout})"
    (benignShPush.exitCode == 0 &&
     hasSubstring (benignShPush.stderr ++ benignShPush.stdout) "Run 'vandv run'")

  let benignPyWrap := spacedWrapDir ++ "/benign-py-wrapper.py"
  writeText benignPyWrap "import subprocess, sys\nsys.exit(subprocess.call(sys.argv[1:]))\n"
  let benignPyPush ← runProc "python3"
    #[benignPyWrap, "git", "push", "gate", "HEAD:refs/heads/feat/hook-benign-py"] (some srcDir) hookPushEnv
  requireTrue s!"pre-receive allows benign python3 wrapper push (exit={benignPyPush.exitCode}, out={benignPyPush.stderr ++ benignPyPush.stdout})"
    (benignPyPush.exitCode == 0 &&
     hasSubstring (benignPyPush.stderr ++ benignPyPush.stdout) "Run 'vandv run'")

  for (bsLbl, bsCmd, bsArgv, bsExpect) in
    [ ("env -S FOO=1\\_-Svandv", "/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\_-Svandv"], "(vandv)"),
      ("env -S FOO=1\\v-Svandv", "/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\v-Svandv"], "(vandv)"),
      ("env -S FOO=1\\_-Sno-mistakes", "/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\_-Sno-mistakes"], "(no-mistakes)"),
      ("env -S-Svandv", "/usr/bin/env", #["/usr/bin/env", "-S-Svandv"], "(vandv)"),
      ("env -S FOO=1\\t\"va\"\"ndv\"", "/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\t\"va\"\"ndv\""], "(vandv)"),
      ("ruby -K-rvandv", "/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-K-rvandv"], "(vandv)"),
      ("ruby -K-rno-mistakes", "/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-K-rno-mistakes"], "(no-mistakes)") ] do
    let res := VandVCLI.Context.evaluateNestedGateContext 42 []
      [ { pid := 42, ppid := 10, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "admit-push"] }
      , { pid := 10, ppid := 1, command := bsCmd, argv := bsArgv }
      , { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      true
    match res with
    | some msg =>
      requireTrue s!"evaluateNestedGateContext {bsLbl} mentions ancestor pid and {bsExpect} (got: {msg})"
        (hasSubstring msg "nested gate ancestor process pid" && hasSubstring msg bsExpect)
    | none => failTest s!"evaluateNestedGateContext {bsLbl} was not rejected fail-closed"

  let pushFeat ← runGitRaw srcDir #["push", "gate", "feat/hook-stage"] #[("VANDV_HOME", some vandvHome)]
  requireTrue s!"pre-receive stages feature branch (stderr={pushFeat.stderr})" (pushFeat.exitCode == 0)
  requireTrue "pre-receive prints stage-and-prompt message"
    (hasSubstring (pushFeat.stderr ++ pushFeat.stdout) "Run 'vandv run'")
  let stagedOid ← runGitChecked gateRepo #["rev-parse", "refs/heads/feat/hook-stage"]
  requireTrue "staged ref matches pushed commit" (stagedOid == featSha)
  requireTrue "stage-and-prompt hook did not spawn background run DB"
    (!(← pathExists (vandvHome ++ "/state.sqlite3")))

  writeText (srcDir ++ "/src/app.txt") "hook=rewritten\n"
  let _ ← runGitChecked srcDir #["add", "-A"]
  let _ ← runGitChecked srcDir #["commit", "--amend", "-q", "-m", "feat: rewritten history"]
  let forcePush ← runGitRaw srcDir #["push", "--force", "gate", "feat/hook-stage"]
    #[("VANDV_HOME", some vandvHome)]
  requireTrue "pre-receive rejects non-fast-forward ancestry push" (forcePush.exitCode != 0)
  requireTrue "non-fast-forward error mentions ancestry"
    (hasSubstring (forcePush.stderr ++ forcePush.stdout) "ancestry")

  let rewrittenSha ← runGitChecked srcDir #["rev-parse", "HEAD"]
  let graftFile := gateRepo ++ "/info/grafts"
  writeText graftFile s!"{rewrittenSha} {featSha}\n"
  try
    let graftDefaultPush ← runGitRaw srcDir #["push", "--force", "gate", "feat/hook-stage"]
      #[("VANDV_HOME", some vandvHome)]
    requireTrue "pre-receive ignores info/grafts forgery" (graftDefaultPush.exitCode != 0)
    requireTrue "info/grafts forgery rejected as ancestry error"
      (hasSubstring (graftDefaultPush.stderr ++ graftDefaultPush.stdout) "ancestry")
    let graftEnvPush ← runGitRaw srcDir #["push", "--force", "gate", "feat/hook-stage"]
      #[("VANDV_HOME", some vandvHome), ("GIT_GRAFT_FILE", some graftFile)]
    requireTrue "pre-receive ignores ambient GIT_GRAFT_FILE forgery" (graftEnvPush.exitCode != 0)
    requireTrue "ambient GIT_GRAFT_FILE forgery rejected as ancestry error"
      (hasSubstring (graftEnvPush.stderr ++ graftEnvPush.stdout) "ancestry")
  finally
    try IO.FS.removeFile (System.FilePath.mk graftFile) catch _ => pure ()

  let initRepoId ← expectStrField "init" initEs "repo"
  let bogusSha := "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef"
  let noGateDirChild ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["admit-push", "--repo-id", initRepoId, "--default-branch", "main", "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := #[("VANDV_HOME", some vandvHome)]
      stdin := .piped
      stdout := .piped
      stderr := .piped }
  noGateDirChild.stdin.putStr s!"{nullCommitShaStr} {bogusSha} refs/heads/feat/bogus-no-gatedir\n"
  noGateDirChild.stdin.flush
  let (_, noGateDirChild2) ← noGateDirChild.takeStdin
  let noGateOut ← noGateDirChild2.stdout.readToEnd
  let noGateErr ← noGateDirChild2.stderr.readToEnd
  let noGateRc ← noGateDirChild2.wait
  requireTrue "admit-push without --gate-dir still verifies commit existence via resolved gateDir"
    (noGateRc != 0 && hasSubstring (noGateOut ++ noGateErr) "not a valid commit")

  let badTmpChild ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["admit-push", "--repo-id", initRepoId, "--default-branch", "main", "--gate-dir", gateRepo, "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := #[("VANDV_HOME", some vandvHome), ("TMPDIR", some "relative/tmp")]
      stdin := .piped
      stdout := .piped
      stderr := .piped }
  badTmpChild.stdin.putStr s!"{nullCommitShaStr} {featSha} refs/heads/feat/rel-tmp\n"
  badTmpChild.stdin.flush
  let (_, badTmpChild2) ← badTmpChild.takeStdin
  let badTmpOut ← badTmpChild2.stdout.readToEnd
  let badTmpErr ← badTmpChild2.stderr.readToEnd
  let badTmpRc ← badTmpChild2.wait
  requireTrue "admit-push rejects relative TMPDIR"
    (badTmpRc != 0 && hasSubstring (badTmpOut ++ badTmpErr) "invalid TMPDIR")

  let hostileGateDir := ce.workDir ++ "/suite3-hostile-gate.git"
  let hgInit ← runProc "git" #["init", "-q", "--bare", hostileGateDir] none
    #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null")]
  requireTrue "hostile gate bare init" (hgInit.exitCode == 0)
  let prevCfg ← IO.FS.readFile (System.FilePath.mk (hostileGateDir ++ "/config"))
  writeText (hostileGateDir ++ "/config") (prevCfg ++ "\n[core]\n\tfsmonitor = /bin/true\n")
  let hostileGateChild ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["admit-push", "--repo-id", initRepoId, "--default-branch", "main", "--gate-dir", hostileGateDir, "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := #[("VANDV_HOME", some vandvHome)]
      stdin := .piped
      stdout := .piped
      stderr := .piped }
  hostileGateChild.stdin.putStr s!"{nullCommitShaStr} {featSha} refs/heads/feat/hostile-gate\n"
  hostileGateChild.stdin.flush
  let (_, hostileGateChild2) ← hostileGateChild.takeStdin
  let hgOut ← hostileGateChild2.stdout.readToEnd
  let hgErr ← hostileGateChild2.stderr.readToEnd
  let hgRc ← hostileGateChild2.wait
  requireTrue "admit-push scans --gate-dir config via Git.resolveAndScanRepo"
    (hgRc != 0 && hasSubstring (hgOut ++ hgErr) "dangerousConfigKey")

  let (_, injSrc, _) ← initTestRepoPair ce.workDir "suite3-inj-repo" defaultRepoYaml
  let injHome := ce.workDir ++ "/suite3-home-$(touch pwned_in_gate)"
  let injInit ← runVandv ce #["init", "--repo", injSrc, "--json"] injHome (some ce.cleanDir)
  requireTrue s!"metachar VANDV_HOME init exit 0 (stdout={injInit.stdout}, stderr={injInit.stderr})"
    (injInit.exitCode == 0)
  let injInitEs ← expectObj "inj init" (← expectJson "inj init" injInit.stdout)
  let injGateRepo ← expectStrField "inj init" injInitEs "gate_repo"
  let injSha ← checkoutFeatureBranch injSrc "feat/inj" "src/app.txt" "inj=1\n" "feat: injection test"
  let injPush ← runGitRaw injSrc #["push", "gate", "feat/inj"] #[("VANDV_HOME", none)]
  requireTrue s!"unset-VANDV_HOME push with metachar home succeeds (stderr={injPush.stderr})" (injPush.exitCode == 0)
  requireTrue "unset-VANDV_HOME push prints prompt"
    (hasSubstring (injPush.stderr ++ injPush.stdout) "Run 'vandv run'")
  let injStaged ← runGitChecked injGateRepo #["rev-parse", "refs/heads/feat/inj"]
  requireTrue "inj staged ref matches" (injStaged == injSha)
  requireTrue "no command injection file in gate repo" (!(← pathExists (injGateRepo ++ "/pwned_in_gate")))
  requireTrue "no command injection file in src repo" (!(← pathExists (injSrc ++ "/pwned_in_gate")))
  requireTrue "no command injection file in work dir" (!(← pathExists (ce.workDir ++ "/pwned_in_gate")))
  IO.println "CliTest Suite 3 (vandv init & stage-and-prompt pre-receive hook + metachar safety): OK"

def waitForFile (path : String) (maxAttempts : Nat) : IO Bool := do
  for _ in List.range maxAttempts do
    if ← pathExists path then
      return true
    IO.sleep 25
  return false

def testSuite4RunStatusLogsStatsEscapeGc (ce : CliEnv) : IO Unit := do
  let (remoteDir, srcDir, _) ← initTestRepoPair ce.workDir "suite4-clean-repo" defaultRepoYaml
  let vandvHome := ce.workDir ++ "/suite4-home"
  let fakeAgyDir := ce.workDir ++ "/suite4-agy"
  let ghStateDir := ce.workDir ++ "/suite4-gh"
  let binDir := ce.workDir ++ "/suite4-bin"

  let initOut ← runVandv ce #["init", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite4 init exit 0 (stderr={initOut.stderr})" (initOut.exitCode == 0)
  let pathWithGh ← setupFakeHarnessForHome ce vandvHome fakeAgyDir ghStateDir remoteDir binDir "clean-pass"

  let missingBranchRun ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/does-not-exist", "--intent", "Attempt run on missing branch", "--json"]
    vandvHome (some ce.cleanDir) #[("TMPDIR", some ce.cleanDir), ("PATH", some pathWithGh)]
  requireTrue "vandv run refuses nonexistent --branch instead of falling back to HEAD" (missingBranchRun.exitCode != 0)
  requireTrue "missingBranchRun error mentions refs/heads/feat/does-not-exist"
    (hasSubstring (missingBranchRun.stdout ++ missingBranchRun.stderr) "refs/heads/feat/does-not-exist")
  let missingBranchSt ← runVandv ce #["status", "--repo", srcDir, "--branch", "feat/does-not-exist", "--json"]
    vandvHome (some ce.cleanDir)
  let missingRunEs ← expectObj "missing branch status.run"
    (← expectField "missing branch status" (← expectObj "missing branch status" (← expectJson "missing branch status" missingBranchSt.stdout)) "run")
  requireTrue "nonexistent branch remains idle" ((← expectStrField "missing branch" missingRunEs "liveness") == "idle")

  let _ ← checkoutFeatureBranch srcDir "feat/hostile-tmp" "src/app.txt" "hostile=true\n" "feat: hostile tmpdir check"
  let hostileRun ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/hostile-tmp", "--intent", "Attempt run under hostile TMPDIR", "--json"]
    vandvHome (some ce.cleanDir)
    #[("TMPDIR", some ce.hostileTmp), ("PATH", some pathWithGh)]
  requireTrue "vandv run fails closed under contaminated hostile TMPDIR" (hostileRun.exitCode != 0)
  requireTrue "contaminated TMPDIR never launched fake agy" (!(← pathExists (fakeAgyDir ++ "/count_review")))

  let featSha ← checkoutFeatureBranch srcDir "feat/clean-flow" "src/app.txt" "clean=true\n" "feat: clean flow"

  let runBaseEnv : Array (String × Option String) :=
    #[ ("VANDV_HOME", some vandvHome)
     , ("TMPDIR", some ce.cleanDir)
     , ("PATH", some pathWithGh) ]

  writeText (fakeAgyDir ++ "/pause_on_review") "1"
  let child ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["run", "--repo", srcDir, "--branch", "feat/clean-flow",
                "--intent", "Implement clean feature with full gate verification",
                "--closes", "#42", "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := runBaseEnv
      stdin := .null
      stdout := .piped
      stderr := .piped }
  let entered ← waitForFile (fakeAgyDir ++ "/review_entered") 400
  if !entered then
    try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/pause_on_review")) catch _ => pure ()
    let o ← child.stdout.readToEnd
    let e ← child.stderr.readToEnd
    let rc ← child.wait
    failTest s!"background vandv run never reached paused review turn (rc={rc}, stdout={o}, stderr={e})"

  let liveStOut ← runVandv ce #["status", "--repo", srcDir, "--branch", "feat/clean-flow", "--json"]
    vandvHome (some ce.cleanDir) #[("TMPDIR", some ce.cleanDir)]
  let liveContend ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/clean-flow", "--intent", "Live contending run", "--json"]
    vandvHome (some ce.cleanDir) #[("TMPDIR", some ce.cleanDir), ("PATH", some pathWithGh)]

  try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/pause_on_review")) catch _ => pure ()
  let primaryStdout ← child.stdout.readToEnd
  let primaryStderr ← child.stderr.readToEnd
  let primaryExit ← child.wait

  requireTrue s!"live status exit 0 (stderr={liveStOut.stderr})" (liveStOut.exitCode == 0)
  let liveStEs ← expectObj "live status" (← expectJson "live status" liveStOut.stdout)
  requireTrue "live status lock_state=held" ((← expectStrField "live status" liveStEs "lock_state") == "held")
  let liveRunEs ← expectObj "live status.run" (← expectField "live status" liveStEs "run")
  assertWatchdogRunShape "live-working" liveRunEs
  requireTrue "live status liveness=working" ((← expectStrField "live-working" liveRunEs "liveness") == "working")
  requireTrue "live status awaiting_agent=true" (← expectBoolField "live-working" liveRunEs "awaiting_agent")
  requireTrue "live status has_gate=true" (← expectBoolField "live-working" liveRunEs "has_gate")
  let liveSteps ← expectArrField "live-working" liveRunEs "active_steps"
  requireTrue "live status has 1 active step" (liveSteps.length == 1)
  let firstStepEs ← expectObj "live-step" (liveSteps.head?.getD .null)
  requireTrue "live active_steps[0].step=review" ((← expectStrField "live-step" firstStepEs "step") == "review")

  requireTrue s!"live contention exits 11 (got {liveContend.exitCode})" (liveContend.exitCode == 11)

  requireTrue s!"primary vandv run exits 0 (got {primaryExit}, stderr={primaryStderr}, stdout={primaryStdout})"
    (primaryExit == 0)
  let runResEs ← expectObj "primary run" (← expectJson "primary run" primaryStdout)
  requireTrue "primary run outcome=checks-passed" ((← expectStrField "primary run" runResEs "outcome") == "checks-passed")
  let rcptEs ← expectObj "primary receipt" (← expectField "primary run" runResEs "receipt")
  requireTrue "primary receipt passed=true" (← expectBoolField "primary receipt" rcptEs "passed")

  let termStOut ← runVandv ce #["status", "--repo", srcDir, "--branch", "feat/clean-flow", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue "terminal status --json exit 0" (termStOut.exitCode == 0)
  let termRunEs ← expectObj "term status.run"
    (← expectField "term status" (← expectObj "term status" (← expectJson "term status" termStOut.stdout)) "run")
  assertWatchdogRunShape "terminal-status" termRunEs
  requireTrue "terminal status liveness=terminal" ((← expectStrField "terminal-status" termRunEs "liveness") == "terminal")
  requireTrue "terminal status active_steps empty" ((← expectArrField "terminal-status" termRunEs "active_steps").isEmpty)

  let toonOut ← runVandv ce #["status", "--repo", srcDir, "--branch", "feat/clean-flow"]
    vandvHome (some ce.cleanDir)
  requireTrue "terminal status TOON exit 0" (toonOut.exitCode == 0)
  requireTrue "terminal status TOON not JSON object" (!(trimStr toonOut.stdout).startsWith "{")
  requireTrue "terminal status TOON has liveness: terminal" (hasSubstring toonOut.stdout "liveness: terminal")

  let logsOut ← runVandv ce #["logs", "--repo", srcDir, "--branch", "feat/clean-flow", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"logs --json exit 0 (stderr={logsOut.stderr})" (logsOut.exitCode == 0)
  let logsEs ← expectObj "logs" (← expectJson "logs" logsOut.stdout)
  let entries ← expectArrField "logs" logsEs "entries"
  requireTrue "logs returned non-empty journal entries" (!entries.isEmpty)

  let logsOtherBr ← runVandv ce #["logs", "--repo", srcDir, "--branch", "feat/no-runs-yet", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"logs unmatched branch exit 0 (stderr={logsOtherBr.stderr})" (logsOtherBr.exitCode == 0)
  let logsOtherEs ← expectObj "logs other branch" (← expectJson "logs other branch" logsOtherBr.stdout)
  let otherEntries ← expectArrField "logs other branch" logsOtherEs "entries"
  requireTrue "logs unmatched branch returns empty entries instead of dumping repo" otherEntries.isEmpty
  requireTrue "logs unmatched branch run_id is null"
    ((← expectField "logs other branch" logsOtherEs "run_id") == .null)

  let logsAll ← runVandv ce #["logs", "--repo", srcDir, "--all", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue "logs --all exit 0" (logsAll.exitCode == 0)
  let logsAllEntries ← expectArrField "logs --all" (← expectObj "logs --all" (← expectJson "logs --all" logsAll.stdout)) "entries"
  requireTrue "logs --all returns repo journal entries" (!logsAllEntries.isEmpty)

  let statsOut ← runVandv ce #["stats", "--fv", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"stats --fv --json exit 0 (stderr={statsOut.stderr})" (statsOut.exitCode == 0)
  let statsEs ← expectObj "stats" (← expectJson "stats" statsOut.stdout)
  let lifeEs ← expectObj "stats.lifetime" (← expectField "stats" statsEs "lifetime")
  let _ ← expectObj "stats.window_7d" (← expectField "stats" statsEs "window_7d")
  let _ ← expectObj "stats.window_30d" (← expectField "stats" statsEs "window_30d")
  requireTrue "stats lifetime total_passed_changesets >= 1" ((← expectNatField "life" lifeEs "total_passed_changesets") >= 1)
  requireTrue "stats lifetime pass1_clean_changesets >= 1" ((← expectNatField "life" lifeEs "pass1_clean_changesets") >= 1)
  requireTrue "stats lifetime gate_escape_count == 0" ((← expectNatField "life" lifeEs "gate_escape_count") == 0)

  let badEscOut ← runVandv ce
    #["gate-escape", "--repo", srcDir, "--defect", "esc-bad-scope", "--commit", featSha,
      "--scope", "file:does/not/exist.txt", "--reason", "Invalid nonexistent path scope", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"gate-escape refuses nonexistent file scope with exit 2 (got {badEscOut.exitCode})"
    (badEscOut.exitCode == 2)
  requireTrue "badEscOut error mentions invalidScope and does/not/exist.txt"
    (hasSubstring (badEscOut.stdout ++ badEscOut.stderr) "invalidScope" &&
     hasSubstring (badEscOut.stdout ++ badEscOut.stderr) "does/not/exist.txt")

  let _ ← runGitChecked srcDir #["commit", "--allow-empty", "-q", "-m", "chore: empty commit for escape scope test"]
  let emptySha ← runGitChecked srcDir #["rev-parse", "HEAD"]
  let emptyEscOut ← runVandv ce
    #["gate-escape", "--repo", srcDir, "--defect", "esc-empty-commit", "--commit", emptySha,
      "--reason", "Empty commit cannot fabricate synthetic hygiene scope", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"gate-escape fails closed on empty commit without --scope/--defect-class (got {emptyEscOut.exitCode})"
    (emptyEscOut.exitCode == 2)
  requireTrue "emptyEscOut error mentions cannot derive existing repo file scope"
    (hasSubstring (emptyEscOut.stdout ++ emptyEscOut.stderr) "cannot derive existing repo file scope")

  let badSyncOut ← runVandv ce
    #["sync", "--recover", "--repo", srcDir, "--branch", "feat/clean-flow",
      "--owner", "wrong-owner-mismatch", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue "sync fails closed on DB ownership/rehydration error instead of degrading to userOwned"
    (badSyncOut.exitCode != 0)
  requireTrue "badSyncOut mentions failed reading persisted custody state"
    (hasSubstring (badSyncOut.stdout ++ badSyncOut.stderr) "failed reading persisted custody state")

  let (_, wtCfgSrc, _) ← initTestRepoPair ce.workDir "suite4-wtcfg-repo" defaultRepoYaml
  let _ ← runGitChecked wtCfgSrc #["config", "core.repositoryformatversion", "1"]
  let _ ← runGitChecked wtCfgSrc #["config", "extensions.worktreeConfig", "true"]
  let baseCfg ← IO.FS.readFile (System.FilePath.mk (wtCfgSrc ++ "/.git/config"))
  writeText (wtCfgSrc ++ "/.git/config")
    (baseCfg ++ "\n[Remote  \"origin\"]\n\tURL = https://github.com:443/org/base.git # primary\n")
  writeText (wtCfgSrc ++ "/.git/config.worktree")
    "[remote \"origin\"]\n\turl = https://github.com:443/org/override.git ; worktree override\n"
  let wtCfgSt ← runVandv ce #["status", "--repo", wtCfgSrc, "--json"] (ce.workDir ++ "/suite4-wtcfg-absent-home") (some ce.cleanDir)
  requireTrue s!"worktreeConfig status exit 0 (stderr={wtCfgSt.stderr})" (wtCfgSt.exitCode == 0)
  let wtCfgEs ← expectObj "wtcfg status" (← expectJson "wtcfg status" wtCfgSt.stdout)
  requireTrue "worktreeConfig last-wins remote URL with :port resolved to org/override"
    ((← expectStrField "wtcfg status" wtCfgEs "repo") == "org/override")

  writeText (wtCfgSrc ++ "/.git/config.worktree")
    "[remote \"origin\"]\n\turl = https://github.com/org/override/extra.git\n"
  let extraSegSt ← runVandv ce #["status", "--repo", wtCfgSrc, "--json"] (ce.workDir ++ "/suite4-wtcfg-absent-home") (some ce.cleanDir)
  requireTrue "extra-segment remote URL status exit 0" (extraSegSt.exitCode == 0)
  let extraSegEs ← expectObj "extraSeg status" (← expectJson "extraSeg status" extraSegSt.stdout)
  requireTrue "extra-segment https URL does not match org/override"
    ((← expectStrField "extraSeg status" extraSegEs "repo").startsWith "local/")

  writeText (wtCfgSrc ++ "/.git/config.worktree")
    "[remote \"origin\"]\n\turl = git@github.com:org/override/extra.git\n"
  let extraScpSt ← runVandv ce #["status", "--repo", wtCfgSrc, "--json"] (ce.workDir ++ "/suite4-wtcfg-absent-home") (some ce.cleanDir)
  requireTrue "extra-segment scp remote URL status exit 0" (extraScpSt.exitCode == 0)
  let extraScpEs ← expectObj "extraScp status" (← expectJson "extraScp status" extraScpSt.stdout)
  requireTrue "extra-segment scp URL does not match org/override"
    ((← expectStrField "extraScp status" extraScpEs "repo").startsWith "local/")

  let escOut ← runVandv ce
    #["gate-escape", "--repo", srcDir, "--defect", "esc-cli-1", "--commit", featSha,
      "--reason", "Post-merge boundary condition escaped initial review", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"gate-escape exit 0 (stderr={escOut.stderr}, stdout={escOut.stdout})" (escOut.exitCode == 0)
  let escEs ← expectObj "gate-escape" (← expectJson "gate-escape" escOut.stdout)
  requireTrue "gate-escape count=1" ((← expectNatField "gate-escape" escEs "gate_escape_count") == 1)

  let statsAfter ← runVandv ce #["stats", "--fv", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  let lifeAfter ← expectObj "stats2.lifetime"
    (← expectField "stats2" (← expectObj "stats2" (← expectJson "stats2" statsAfter.stdout)) "lifetime")
  requireTrue "stats reflects gate_escape_count=1" ((← expectNatField "life2" lifeAfter "gate_escape_count") == 1)

  let gcOut ← runVandv ce #["gc", "--retention-ms", "0", "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"gc exit 0 (stderr={gcOut.stderr})" (gcOut.exitCode == 0)
  let gcEs ← expectObj "gc" (← expectJson "gc" gcOut.stdout)
  let reaped ← expectArrField "gc" gcEs "reaped_lock_files"
  requireTrue "gc reaped terminal run lock" (!reaped.isEmpty)
  IO.println "CliTest Suite 4 (hostile TMPDIR refusal, live working status/contention, clean pass, logs, stats, gate-escape, gc): OK"

def testSuite5ParkedRespondAbortEject (ce : CliEnv) : IO Unit := do
  let (remoteDir, srcDir, _) ← initTestRepoPair ce.workDir "suite5-parked-repo" defaultRepoYaml
  let vandvHome := ce.workDir ++ "/suite5-home"
  let fakeAgyDir := ce.workDir ++ "/suite5-agy"
  let ghStateDir := ce.workDir ++ "/suite5-gh"
  let binDir := ce.workDir ++ "/suite5-bin"

  let initOut ← runVandv ce #["init", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite5 init exit 0 (stderr={initOut.stderr})" (initOut.exitCode == 0)
  let pathWithGh ← setupFakeHarnessForHome ce vandvHome fakeAgyDir ghStateDir remoteDir binDir "rca-blind-keep-standing-on-detected"
  let cleanEnv : Array (String × Option String) := #[("TMPDIR", some ce.cleanDir), ("PATH", some pathWithGh)]

  let _ ← checkoutFeatureBranch srcDir "feat/parked-flow" "src/app.txt" "needs_validation=1\n" "feat: parked flow"
  let parkOut ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/parked-flow",
      "--intent", "Add input handler requiring boundary validation",
      "--author", "author-carol", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"parked run exits 10 (got {parkOut.exitCode}, stdout={parkOut.stdout}, stderr={parkOut.stderr})"
    (parkOut.exitCode == 10)
  let parkEs ← expectObj "parked run" (← expectJson "parked run" parkOut.stdout)
  requireTrue "parked outcome=parked" ((← expectStrField "parked" parkEs "outcome") == "parked")
  let wtDir ← expectStrField "parked" parkEs "worktree_dir"

  let parkedStOut ← runVandv ce #["status", "--repo", srcDir, "--branch", "feat/parked-flow", "--json"]
    vandvHome (some ce.cleanDir)
  let parkedRunEs ← expectObj "parked status.run"
    (← expectField "parked status" (← expectObj "parked status" (← expectJson "parked status" parkedStOut.stdout)) "run")
  assertWatchdogRunShape "parked-status" parkedRunEs
  requireTrue "parked status liveness=parked" ((← expectStrField "parked-status" parkedRunEs "liveness") == "parked")
  requireTrue "parked status parked=true" (← expectBoolField "parked-status" parkedRunEs "parked")

  let parkedRunId ← expectStrField "parked" parkEs "run_id"
  let parkedLogsOut ← runVandv ce #["logs", "--repo", srcDir, "--branch", "feat/parked-flow", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"parked logs --json exit 0 (stderr={parkedLogsOut.stderr})" (parkedLogsOut.exitCode == 0)
  let parkedLogsEs ← expectObj "parked logs" (← expectJson "parked logs" parkedLogsOut.stdout)
  requireTrue "parked logs status=parked" ((← expectStrField "parked logs" parkedLogsEs "status") == "parked")
  requireTrue "parked logs parked=true" (← expectBoolField "parked logs" parkedLogsEs "parked")
  let parkedLogReasons ← expectArrField "parked logs" parkedLogsEs "parking_reasons"
  requireTrue "parked logs exposes non-empty parking_reasons" (!parkedLogReasons.isEmpty)
  let parkedDefects ← expectArrField "parked logs" parkedLogsEs "defects"
  requireTrue s!"parked logs exposes 1 defect (got {parkedDefects.length})" (parkedDefects.length == 1)
  let def0Es ← expectObj "parked logs.defects[0]" (parkedDefects.head?.getD .null)
  requireTrue "parked logs defect_id=def-f-rev-1" ((← expectStrField "def0" def0Es "defect_id") == "def-f-rev-1")
  requireTrue "parked logs defect run_id matches" ((← expectStrField "def0" def0Es "run_id") == parkedRunId)
  requireTrue "parked logs defect source contains unvalidated-boundary-input@file:src/app.txt"
    (hasSubstring (← expectStrField "def0" def0Es "source") "unvalidated-boundary-input@file:src/app.txt")
  requireTrue "parked logs defect description matches"
    ((← expectStrField "def0" def0Es "description") == "unvalidated boundary input in src/app.txt")
  requireTrue "parked logs defect status=open" ((← expectStrField "def0" def0Es "status") == "open")
  requireTrue "parked logs defect instance_closure=null" ((← expectField "def0" def0Es "instance_closure") == .null)
  requireTrue "parked logs defect systemic_closure=null" ((← expectField "def0" def0Es "systemic_closure") == .null)
  let def0Causes ← expectArrField "def0" def0Es "root_causes"
  requireTrue "parked logs defect has root_causes" (!def0Causes.isEmpty)
  let parkedEntries ← expectArrField "parked logs" parkedLogsEs "entries"
  let hasReviewDefectDetail := parkedEntries.any fun e =>
    match e.asObject? with
    | some ees =>
      jsonFindEntry ees "kind" == some (.str "review-step-reported") &&
      match jsonFindEntry ees "detail" with
      | some (.str det) => hasSubstring det "f-rev-1" && hasSubstring det "unvalidated boundary input in src/app.txt"
      | _ => false
    | none => false
  requireTrue "parked logs entries carry actionable review defect detail" hasReviewDefectDetail

  let ctxSuite5 ← expectCliOk "suite5 resolveRepoContextFast"
    (← VandVCLI.Context.resolveRepoContextFast srcDir "origin")
  let parsedParkedRid ← expectCliOk "suite5 parse parkedRunId" (RunId.parse parkedRunId)
  let runKeySuite5 ← expectCliOk "suite5 runLockKey" (VandVShell.Locks.runLockKey ctxSuite5.repoId parsedParkedRid)
  let secretTok := "gh" ++ "p_1234567890abcdef1234567890"
  let ghoTok := "gh" ++ "o_1234567890abcdef1234567890"
  let ghuTok := "gh" ++ "u_1234567890abcdef1234567890"
  let ghsTok := "gh" ++ "s_1234567890abcdef1234567890"
  let ghrTok := "gh" ++ "r_1234567890abcdef1234567890"
  let akiaTok := "AK" ++ "IA0123456789ABCDEF"
  let asiaTok := "AS" ++ "IA0123456789ABCDEF"
  let xoxoTok := "xo" ++ "xo-1234567890-abcdef"
  let xoxsTok := "xo" ++ "xs-1234567890-abcdef"
  let safeNonSlack := "xo" ++ "xx-1234567890"
  let privKeyBlock :=
    "-----" ++ "BEGIN " ++ "RSA " ++ "PRIVATE" ++ " " ++ "KEY" ++ "-----\n" ++
    "SECRET_KEY_BODY_SHOULD_BE_STRIPPED\n" ++
    "-----END RSA " ++ "PRIVATE" ++ " " ++ "KEY-----"
  let encPrivKeyBlock :=
    "-----" ++ "BEGIN " ++ "ENCRYPTED " ++ "PRIVATE" ++ " " ++ "KEY" ++ "-----\n" ++
    "SECRET_ENC_KEY_BODY_SHOULD_BE_STRIPPED\n" ++
    "-----END ENCRYPTED " ++ "PRIVATE" ++ " " ++ "KEY-----"
  let pgpPrivKeyBlock :=
    "-----" ++ "BEGIN " ++ "PGP " ++ "PRIVATE" ++ " " ++ "KEY BLOCK" ++ "-----\n" ++
    "SECRET_PGP_KEY_BODY_SHOULD_BE_STRIPPED\n" ++
    "-----END PGP " ++ "PRIVATE" ++ " " ++ "KEY BLOCK-----"
  let bareKeyLine := "bare header " ++ "BEGIN " ++ "DSA " ++ "PRIVATE" ++ " " ++ "KEY" ++ " mention"
  let secretArtPath := vandvHome ++ "/artifacts/run-" ++ runKeySuite5 ++ ".verify.log"
  writeFile0600 secretArtPath
    s!"token={secretTok} prefixed=pfx_{secretTok} o={ghoTok} u={ghuTok} s={ghsTok} r={ghrTok} aws={akiaTok} aws2=aws-{akiaTok} sts={asiaTok} slacko={xoxoTok} slacks={xoxsTok}\n{privKeyBlock}\n{encPrivKeyBlock}\n{pgpPrivKeyBlock}\n{bareKeyLine}\nASIA ASIAN {safeNonSlack} after-secret-line\n"
  let redactLogsOut ← runVandv ce #["logs", "--repo", srcDir, "--branch", "feat/parked-flow", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue "redacted logs --json exit 0" (redactLogsOut.exitCode == 0)
  requireTrue "logs --json never leaks github pat token" (!hasSubstring redactLogsOut.stdout secretTok)
  requireTrue "logs --json never leaks github oauth token" (!hasSubstring redactLogsOut.stdout ghoTok)
  requireTrue "logs --json never leaks github user token" (!hasSubstring redactLogsOut.stdout ghuTok)
  requireTrue "logs --json never leaks github server token" (!hasSubstring redactLogsOut.stdout ghsTok)
  requireTrue "logs --json never leaks github refresh token" (!hasSubstring redactLogsOut.stdout ghrTok)
  requireTrue "logs --json never leaks aws key token" (!hasSubstring redactLogsOut.stdout akiaTok)
  requireTrue "logs --json never leaks aws sts asia token" (!hasSubstring redactLogsOut.stdout asiaTok)
  requireTrue "logs --json never leaks slack xoxo token" (!hasSubstring redactLogsOut.stdout xoxoTok)
  requireTrue "logs --json never leaks slack xoxs token" (!hasSubstring redactLogsOut.stdout xoxsTok)
  requireTrue "logs --json preserves safe non-secret ASIA/xoxx prose"
    (hasSubstring redactLogsOut.stdout "ASIA ASIAN" &&
     hasSubstring redactLogsOut.stdout safeNonSlack)
  requireTrue "logs --json never leaks rsa private key body" (!hasSubstring redactLogsOut.stdout "SECRET_KEY_BODY_SHOULD_BE_STRIPPED")
  requireTrue "logs --json never leaks encrypted private key body" (!hasSubstring redactLogsOut.stdout "SECRET_ENC_KEY_BODY_SHOULD_BE_STRIPPED")
  requireTrue "logs --json never leaks pgp private key body" (!hasSubstring redactLogsOut.stdout "SECRET_PGP_KEY_BODY_SHOULD_BE_STRIPPED")
  requireTrue "logs --json emits redaction markers and preserves safe lines after bare header"
    (hasSubstring redactLogsOut.stdout "[REDACTED]" &&
     hasSubstring redactLogsOut.stdout "[REDACTED_PRIVATE_KEY]" &&
     hasSubstring redactLogsOut.stdout "after-secret-line")
  try IO.FS.removeFile (System.FilePath.mk secretArtPath) catch _ => pure ()

  let runLockPath := vandvHome ++ "/locks/run-" ++ runKeySuite5 ++ ".lock"
  let runLockBackup := vandvHome ++ "/locks/run-" ++ runKeySuite5 ++ ".lock.bak"
  let outsideTarget := ce.workDir ++ "/suite5-outside-symlink-target.txt"
  writeText outsideTarget "outside\n"
  let hadRunLock ← pathExists runLockPath
  if hadRunLock then
    let mvOut ← runProc "mv" #[runLockPath, runLockBackup]
    requireTrue s!"suite5 backup run lock succeeded (exit={mvOut.exitCode})" (mvOut.exitCode == 0)
  let lnOut ← runProc "ln" #["-s", outsideTarget, runLockPath]
  requireTrue s!"suite5 symlink run lock created (exit={lnOut.exitCode})" (lnOut.exitCode == 0)
  let symLogsOut ← runVandv ce #["logs", "--repo", srcDir, "--branch", "feat/parked-flow", "--json"]
    vandvHome (some ce.cleanDir)
  try IO.FS.removeFile (System.FilePath.mk runLockPath) catch _ => pure ()
  if hadRunLock then
    let restoreOut ← runProc "mv" #[runLockBackup, runLockPath]
    requireTrue s!"suite5 restore run lock succeeded (exit={restoreOut.exitCode})" (restoreOut.exitCode == 0)
  requireTrue s!"logs --json fails closed on symlinked run lock (exit={symLogsOut.exitCode})"
    (symLogsOut.exitCode != 0)
  requireTrue s!"logs --json symlink error reports probe failure (out={symLogsOut.stdout ++ symLogsOut.stderr})"
    (hasSubstring (symLogsOut.stdout ++ symLogsOut.stderr) "logs liveness probe failed")

  let contendParked ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/parked-flow",
      "--intent", "Overlapping run on parked branch",
      "--author", "author-carol", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"contending run on parked branch exits 11 (got {contendParked.exitCode})"
    (contendParked.exitCode == 11)

  let blockedPush ← runGitRaw srcDir #["push", "gate", "feat/parked-flow"] #[("VANDV_HOME", some vandvHome)]
  requireTrue "admit-push blocks push to branch with parked run" (blockedPush.exitCode != 0)
  requireTrue "blockedPush error mentions non-terminal run and parked"
    (hasSubstring (blockedPush.stderr ++ blockedPush.stdout) "non-terminal run" &&
     hasSubstring (blockedPush.stderr ++ blockedPush.stdout) "parked")
  let blockedPushUnset ← runGitRaw srcDir #["push", "gate", "feat/parked-flow"] #[("VANDV_HOME", none)]
  requireTrue "admit-push with unset VANDV_HOME uses hook fallback and blocks parked branch"
    (blockedPushUnset.exitCode != 0)
  requireTrue "blockedPushUnset error mentions non-terminal run and parked"
    (hasSubstring (blockedPushUnset.stderr ++ blockedPushUnset.stdout) "non-terminal run" &&
     hasSubstring (blockedPushUnset.stderr ++ blockedPushUnset.stdout) "parked")

  let nonTtyResp ← runVandv ce
    #["respond", "--repo", srcDir, "--branch", "feat/parked-flow",
      "--action", "fix", "--actor", "owner-alice", "--owner", "owner-alice",
      "--fixer", "owner-alice", "--reason", "Applied external boundary check", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue "non-TTY respond fails closed under Fork 4" (nonTtyResp.exitCode != 0)
  requireTrue "non-TTY respond mentions nonInteractiveTtyRequired"
    (hasSubstring (nonTtyResp.stdout ++ nonTtyResp.stderr) "nonInteractiveTtyRequired")

  let fakeNoMistakesBin := ce.cleanDir ++ "/no-mistakes"
  let ancTtyResp ← runProc fakeNoMistakesBin
    #[ce.vandvBin, "respond", "--repo", srcDir, "--branch", "feat/parked-flow",
      "--action", "fix", "--actor", "owner-alice", "--owner", "owner-alice",
      "--fixer", "owner-alice", "--reason", "Blocked by real no-mistakes ancestry", "--json"]
    (some ce.cleanDir) (#[("VANDV_HOME", some vandvHome)] ++ cleanEnv)
  requireTrue "PTY respond under real no-mistakes parent fails closed under Fork 4" (ancTtyResp.exitCode != 0)
  requireTrue "PTY respond under real no-mistakes parent mentions agentProcessAncestryDetected"
    (hasSubstring (ancTtyResp.stdout ++ ancTtyResp.stderr) "agentProcessAncestryDetected")

  writeText (wtDir ++ "/src/app.txt") "needs_validation=1\nvalidated_boundary=true\n"
  let _ ← runGitChecked wtDir #["add", "-A"]
  let _ ← runGitChecked wtDir
    #["-c", "user.name=Test Owner", "-c", "user.email=owner@example.invalid",
      "-c", "commit.gpgsign=false", "commit", "-q", "-m", "fix: apply external boundary check"]

  let ptyResp ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/parked-flow",
      "--action", "fix", "--external", "--actor", "owner-alice", "--owner", "owner-alice",
      "--fixer", "owner-alice", "--reason", "Applied external boundary validation in gate worktree", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"PTY respond --action fix --external sweeps clean and parks on two-part closure (got {ptyResp.exitCode}, stdout={ptyResp.stdout}, stderr={ptyResp.stderr})"
    (ptyResp.exitCode == 10)
  requireTrue "PTY respond fix-external requires missingTwoPartClosure"
    (hasSubstring ptyResp.stdout "missingTwoPartClosure")

  let closureProposalJson :=
    "{\"defect_id\":\"def-f-rev-1\",\"instance_action\":\"fixed-before-landing\"," ++
    "\"systemic_action\":\"deferred-within-bounds\",\"bounds\":[{\"kind\":\"proportionality\"}]," ++
    "\"fixer_actor\":\"owner-alice\"}"
  let ptyClose ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/parked-flow",
      "--two-part-proposal", closureProposalJson,
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"PTY respond --two-part-proposal drives to exit 0 (got {ptyClose.exitCode}, stdout={ptyClose.stdout}, stderr={ptyClose.stderr})"
    (ptyClose.exitCode == 0)
  let respEs ← expectObj "pty close" (← expectJson "pty close" ptyClose.stdout)
  requireTrue "PTY respond outcome=checks-passed" ((← expectStrField "pty close" respEs "outcome") == "checks-passed")
  let prNarrativePrompt ← IO.FS.readFile (System.FilePath.mk (fakeAgyDir ++ "/prompt_pr_narrative_1.txt"))
  requireTrue "cross-process respond --two-part-proposal seeds persisted verify claims into PR narrative prompt"
    (hasSubstring prNarrativePrompt "verdict: go" &&
     hasSubstring prNarrativePrompt "commands.verify passed with exit 0" &&
     !hasSubstring prNarrativePrompt "(no verify step claims recorded for this head)")

  let closedLogsOut ← runVandv ce #["logs", "--repo", srcDir, "--branch", "feat/parked-flow", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue "closed logs --json exit 0" (closedLogsOut.exitCode == 0)
  let closedLogsEs ← expectObj "closed logs" (← expectJson "closed logs" closedLogsOut.stdout)
  requireTrue "closed logs status=terminal" ((← expectStrField "closed logs" closedLogsEs "status") == "terminal")
  requireTrue "closed logs parked=false" (!(← expectBoolField "closed logs" closedLogsEs "parked"))
  requireTrue "closed logs parking_reasons empty" ((← expectArrField "closed logs" closedLogsEs "parking_reasons").isEmpty)
  let closedDefects ← expectArrField "closed logs" closedLogsEs "defects"
  requireTrue "closed logs exposes closed defect" (closedDefects.length == 1)
  let closedDefEs ← expectObj "closed logs.defects[0]" (closedDefects.head?.getD .null)
  requireTrue "closed logs defect status=closed" ((← expectStrField "closed def0" closedDefEs "status") == "closed")
  requireTrue "closed logs defect instance_closure=fixed-before-landing"
    ((← expectStrField "closed def0" closedDefEs "instance_closure") == "fixed-before-landing")
  requireTrue "closed logs defect systemic_closure=deferred-within-bounds"
    ((← expectStrField "closed def0" closedDefEs "systemic_closure") == "deferred-within-bounds")

  let corruptHome := ce.workDir ++ "/suite5-corrupt-logs-home"
  let cpOut ← runProc "cp" #["-pR", vandvHome, corruptHome]
  requireTrue s!"suite5 copy home for corrupt-snapshot logs test succeeded (exit={cpOut.exitCode})"
    (cpOut.exitCode == 0)
  let corruptStore ← expectCliOk "suite5 open corruptHome store"
    (← VandVShell.Store.openReadWrite corruptHome VandVShell.Store.defaultDbFileName {})
  let _ ← expectCliOk "suite5 inject corrupt snapshot row"
    (← VandVShell.Store.execSql corruptStore.db
      "INSERT OR REPLACE INTO snapshots (repo, seq_no, schema_version, policy_digest, snapshot_json, created_at_ms) VALUES (?1, 9999, 2, NULL, '{corrupt', 1)"
      #[.text ctxSuite5.repoId.value])
  let _ ← corruptStore.close
  let corruptLogsOut ← runVandv ce #["logs", "--repo", srcDir, "--branch", "feat/parked-flow", "--json"]
    corruptHome (some ce.cleanDir)
  requireTrue s!"logs --json fails closed on corrupt snapshot JSON (exit={corruptLogsOut.exitCode})"
    (corruptLogsOut.exitCode != 0)
  requireTrue s!"logs --json corrupt snapshot reports logs read failed (out={corruptLogsOut.stdout ++ corruptLogsOut.stderr})"
    (hasSubstring (corruptLogsOut.stdout ++ corruptLogsOut.stderr) "logs read failed")

  try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/count_review")) catch _ => pure ()
  let _ ← checkoutFeatureBranch srcDir "feat/abort-flow" "src/app.txt" "abort_case=1\n" "feat: abort flow"
  let parkAbort ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--intent", "Experiment to be aborted by owner",
      "--author", "author-carol", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"abort fixture parks with exit 10 (got {parkAbort.exitCode})" (parkAbort.exitCode == 10)

  let badScopeResJson :=
    "{\"kind\":\"owner-accepted-risk\",\"source\":{\"defect_class\":\"unvalidated-boundary-input\"," ++
    "\"scope\":{\"kind\":\"repo-file\",\"value\":\"does/not/exist.txt\"}}," ++
    "\"rationale\":\"Attempted acceptance on nonexistent file path\"}"
  let badScopeResp ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--owner-resolution", badScopeResJson,
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"owner-resolution object scope refuses nonexistent file (got {badScopeResp.exitCode})"
    (badScopeResp.exitCode == 2)
  requireTrue "badScopeResp mentions invalidScope and does/not/exist.txt"
    (hasSubstring (badScopeResp.stdout ++ badScopeResp.stderr) "invalidScope" &&
     hasSubstring (badScopeResp.stdout ++ badScopeResp.stderr) "does/not/exist.txt")

  let badScopeStrResJson :=
    "{\"kind\":\"owner-accepted-risk\",\"source\":\"unvalidated-boundary-input@file:does/not/exist.txt\"," ++
    "\"rationale\":\"Attempted acceptance on nonexistent string scope path\"}"
  let badScopeStrResp ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--owner-resolution", badScopeStrResJson,
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"owner-resolution string scope refuses nonexistent file (got {badScopeStrResp.exitCode})"
    (badScopeStrResp.exitCode == 2)
  requireTrue "badScopeStrResp mentions invalidScope and does/not/exist.txt"
    (hasSubstring (badScopeStrResp.stdout ++ badScopeStrResp.stderr) "invalidScope" &&
     hasSubstring (badScopeStrResp.stdout ++ badScopeStrResp.stderr) "does/not/exist.txt")

  let unknownKeyRes ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--owner-resolution", "{\"kind\":\"abort-run\",\"reason\":\"valid reason\",\"extra\":1}",
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue "owner-resolution rejects unknown object key"
    (unknownKeyRes.exitCode == 2 && hasSubstring (unknownKeyRes.stdout ++ unknownKeyRes.stderr) "unknown JSON key")

  let badTypeRes ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--owner-resolution", "{\"kind\":\"direct-repair\",\"fixer_actor\":123}",
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue "owner-resolution rejects non-string fixer_actor"
    (badTypeRes.exitCode == 2 && hasSubstring (badTypeRes.stdout ++ badTypeRes.stderr) "expected JSON string")

  let legacyAliasRes ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--owner-resolution", "{\"action\":\"abort-run\",\"reason\":\"legacy alias\"}",
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue "owner-resolution rejects legacy action key alias" (legacyAliasRes.exitCode == 2)

  let flatSourceRes ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--owner-resolution", "{\"kind\":\"owner-accepted-risk\",\"defect_class\":\"unvalidated-boundary-input\",\"rationale\":\"flat source without source key\"}",
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue "owner-resolution rejects flat source without explicit source field" (flatSourceRes.exitCode == 2)

  let badPropKey ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--two-part-proposal", "{\"defect_id\":\"def-1\",\"instance_action\":\"fixed-before-landing\",\"systemic_action\":\"keep-standing\",\"bogus\":true}",
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"two-part-proposal rejects unknown object key with exit 2 (got {badPropKey.exitCode})"
    (badPropKey.exitCode == 2 && hasSubstring (badPropKey.stdout ++ badPropKey.stderr) "unknown JSON key")

  let badPropNonTty ← runVandv ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--two-part-proposal", "{\"defect_id\":\"def-1\",\"instance_action\":\"fixed-before-landing\",\"systemic_action\":\"keep-standing\",\"bogus\":true}",
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"non-TTY malformed two-part-proposal fails with exit 2 before lease/auth (got {badPropNonTty.exitCode})"
    (badPropNonTty.exitCode == 2 && hasSubstring (badPropNonTty.stdout ++ badPropNonTty.stderr) "unknown JSON key")

  let badPropFixer ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--two-part-proposal", "{\"defect_id\":\"def-1\",\"instance_action\":\"fixed-before-landing\",\"systemic_action\":\"keep-standing\",\"fixer_actor\":42}",
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"two-part-proposal rejects non-string fixer_actor with exit 2 (got {badPropFixer.exitCode})"
    (badPropFixer.exitCode == 2 && hasSubstring (badPropFixer.stdout ++ badPropFixer.stderr) "expected JSON string")

  let abortOut ← runVandvPty ce
    #["abort", "--repo", srcDir, "--branch", "feat/abort-flow",
      "--actor", "owner-alice", "--owner", "owner-alice",
      "--reason", "Owner aborting superseded experiment", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"PTY abort exits 0 (got {abortOut.exitCode}, stdout={abortOut.stdout}, stderr={abortOut.stderr})"
    (abortOut.exitCode == 0)
  let abortEs ← expectObj "abort" (← expectJson "abort" abortOut.stdout)
  requireTrue "abort ok=true" (← expectBoolField "abort" abortEs "ok")

  try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/count_review")) catch _ => pure ()
  let _ ← checkoutFeatureBranch srcDir "feat/abort-res-flow" "src/app.txt" "abort_res=1\n" "feat: abort via owner-resolution"
  let parkAbortRes ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/abort-res-flow",
      "--intent", "Experiment to be aborted via structured owner-resolution",
      "--author", "author-carol", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"abort-res fixture parks with exit 10 (got {parkAbortRes.exitCode})" (parkAbortRes.exitCode == 10)

  let abortResJson := "{\"kind\":\"abort-run\",\"reason\":\"Owner canceling via structured owner-resolution\"}"
  let abortResOut ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/abort-res-flow",
      "--owner-resolution", abortResJson,
      "--actor", "owner-alice", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"PTY respond --owner-resolution abort-run exits 0 (got {abortResOut.exitCode}, stdout={abortResOut.stdout}, stderr={abortResOut.stderr})"
    (abortResOut.exitCode == 0)

  try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/count_review")) catch _ => pure ()
  let _ ← checkoutFeatureBranch srcDir "feat/eject-flow" "src/app.txt" "eject_case=1\n" "feat: eject flow"
  let parkEject ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/eject-flow",
      "--change", "chg-keep=Primary change to keep in gate",
      "--change", "chg-drop=Secondary change to eject externally",
      "--author", "author-carol", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"eject fixture parks with exit 10 (got {parkEject.exitCode})" (parkEject.exitCode == 10)

  let ejectOut ← runVandvPty ce
    #["eject-change", "--repo", srcDir, "--branch", "feat/eject-flow",
      "--change", "chg-drop", "--actor", "owner-alice", "--owner", "owner-alice",
      "--reason", "Moving secondary change out of this gate run", "--json"]
    vandvHome (some ce.cleanDir) cleanEnv
  requireTrue s!"PTY eject-change exits 0 (got {ejectOut.exitCode}, stdout={ejectOut.stdout}, stderr={ejectOut.stderr})"
    (ejectOut.exitCode == 0)
  let ejectEs ← expectObj "eject" (← expectJson "eject" ejectOut.stdout)
  requireTrue "eject ok=true" (← expectBoolField "eject" ejectEs "ok")
  requireTrue "eject id=chg-drop" ((← expectStrField "eject" ejectEs "ejected_change_id") == "chg-drop")
  IO.println "CliTest Suite 5 (parked exit 10, contention 11, Fork 4 non-TTY refusal, PTY respond/abort/eject-change): OK"

def testSuite6SyncAndAdmit (ce : CliEnv) : IO Unit := do
  let (_, srcDir, _) ← initTestRepoPair ce.workDir "suite6-sync-repo" defaultRepoYaml
  let vandvHome := ce.workDir ++ "/suite6-home"
  let initOut ← runVandv ce #["init", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite6 init exit 0 (stderr={initOut.stderr})" (initOut.exitCode == 0)
  let _ ← checkoutFeatureBranch srcDir "feat/sync-flow" "src/app.txt" "sync=1\n" "feat: sync test"

  let mismatchSync ← runVandv ce #["sync", "--recover", "--repo", srcDir, "--branch", "feat/nonexistent", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue "sync refuses branch that does not match checked-out branch"
    (mismatchSync.exitCode != 0 &&
     hasSubstring (mismatchSync.stdout ++ mismatchSync.stderr) "does not match requested")

  let unpubAdopt ← runVandv ce #["sync", "--adopt-published", "--repo", srcDir, "--branch", "feat/sync-flow", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue "sync --adopt-published fails closed when branch is unpublished" (unpubAdopt.exitCode != 0)
  requireTrue "sync --adopt-published refusal mentions unpublishedHeadRefused"
    (hasSubstring (unpubAdopt.stdout ++ unpubAdopt.stderr) "unpublishedHeadRefused")

  let _ ← runGitChecked srcDir #["push", "-q", "origin", "feat/sync-flow"]
  for (flag, expectedMode) in [("--recover", "recover"), ("--keep-local", "keep-local"), ("--adopt-published", "adopt-published")] do
    let sOut ← runVandv ce #["sync", flag, "--repo", srcDir, "--branch", "feat/sync-flow", "--json"]
      vandvHome (some ce.cleanDir)
    requireTrue s!"sync {flag} exit 0 (stderr={sOut.stderr}, stdout={sOut.stdout})" (sOut.exitCode == 0)
    let sEs ← expectObj s!"sync {flag}" (← expectJson s!"sync {flag}" sOut.stdout)
    requireTrue s!"sync mode={expectedMode}" ((← expectStrField "sync" sEs "mode") == expectedMode)

  let admOk ← runVandv ce
    #["admit", "--memory", "1MiB", "--limit", "1", "--timeout-ms", "5000", "--", "/bin/sh", "-c", "echo admitted-ok"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"admit ok exits 0 (got {admOk.exitCode}, stderr={admOk.stderr})" (admOk.exitCode == 0)
  requireTrue "admit ok stdout" (trimStr admOk.stdout == "admitted-ok")

  let admWaitLimit ← runVandv ce
    #["admit", "--memory", "1MiB", "--limit", "--wait", "--timeout-ms", "5000", "--", "/bin/sh", "-c", "echo --json"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"admit --limit --wait passes value and child --json (got {admWaitLimit.exitCode}, stderr={admWaitLimit.stderr})"
    (admWaitLimit.exitCode == 0 && trimStr admWaitLimit.stdout == "--json")

  let admChildHelp ← runVandv ce
    #["admit", "--memory", "1MiB", "--limit", "1", "--timeout-ms", "5000", "--", "/bin/sh", "-c", "printf '%s\\n' \"$1\"", "sh", "--help"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"admit passes child --help after -- unchanged (got {admChildHelp.exitCode}, stdout={admChildHelp.stdout}, stderr={admChildHelp.stderr})"
    (admChildHelp.exitCode == 0 && trimStr admChildHelp.stdout == "--help")

  let adm42 ← runVandv ce
    #["admit", "--memory", "1MiB", "--limit", "1", "--timeout-ms", "5000", "--", "/bin/sh", "-c", "exit 42"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"admit preserves child exit 42 (got {adm42.exitCode})" (adm42.exitCode == 42)

  let admSt ← runVandv ce #["admit", "status", "--json"] vandvHome (some ce.cleanDir)
  requireTrue "admit status --json exits 0" (admSt.exitCode == 0)
  let _ ← expectObj "admit status" (← expectJson "admit status" admSt.stdout)
  IO.println "CliTest Suite 6 (sync recovery modes & standalone admit wrapper): OK"

def testSuite7DeadRunLivenessAndCoordSeparation (ce : CliEnv) : IO Unit := do
  let (remoteDir, srcDir, _) ← initTestRepoPair ce.workDir "suite7-dead-repo" defaultRepoYaml
  let vandvHome := ce.workDir ++ "/suite7-home"
  let fakeAgyDir := ce.workDir ++ "/suite7-agy"
  let ghStateDir := ce.workDir ++ "/suite7-gh"
  let binDir := ce.workDir ++ "/suite7-bin"

  let initOut ← runVandv ce #["init", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite7 init exit 0 (stderr={initOut.stderr})" (initOut.exitCode == 0)
  let pathWithGh ← setupFakeHarnessForHome ce vandvHome fakeAgyDir ghStateDir remoteDir binDir "clean-pass"
  let _ ← checkoutFeatureBranch srcDir "feat/dead-run" "src/app.txt" "dead=1\n" "feat: dead run test"

  let runBaseEnv : Array (String × Option String) :=
    #[ ("VANDV_HOME", some vandvHome)
     , ("TMPDIR", some ce.cleanDir)
     , ("PATH", some pathWithGh) ]
  writeText (fakeAgyDir ++ "/pause_on_review") "1"
  let child ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["run", "--repo", srcDir, "--branch", "feat/dead-run",
                "--intent", "Run to be SIGKILLed mid-review for dead-liveness and coordinator-conflict checks",
                "--author", "coord-bob", "--owner", "owner-alice", "--owner", "coord-bob", "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := runBaseEnv
      stdin := .null
      stdout := .piped
      stderr := .piped }
  let entered ← waitForFile (fakeAgyDir ++ "/review_entered") 400
  if !entered then
    try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/pause_on_review")) catch _ => pure ()
    let _ ← child.kill
    let _ ← child.wait
    failTest "suite7 background run never reached review_entered"
  child.kill
  let _ ← child.wait
  try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/pause_on_review")) catch _ => pure ()

  let deadSt ← runVandv ce #["status", "--repo", srcDir, "--branch", "feat/dead-run", "--json"]
    vandvHome (some ce.cleanDir)
  requireTrue s!"dead status exit 0 (stderr={deadSt.stderr})" (deadSt.exitCode == 0)
  let deadRunEs ← expectObj "dead status.run"
    (← expectField "dead status" (← expectObj "dead status" (← expectJson "dead status" deadSt.stdout)) "run")
  assertWatchdogRunShape "dead-status" deadRunEs
  requireTrue "dead status liveness=dead" ((← expectStrField "dead-status" deadRunEs "liveness") == "dead")
  requireTrue "dead status status=dead" ((← expectStrField "dead-status" deadRunEs "status") == "dead")
  requireTrue "dead status awaiting_agent=false" (!(← expectBoolField "dead-status" deadRunEs "awaiting_agent"))
  requireTrue "dead status parked=false" (!(← expectBoolField "dead-status" deadRunEs "parked"))

  let coordConflict ← runVandvPty ce
    #["respond", "--repo", srcDir, "--branch", "feat/dead-run",
      "--action", "retry", "--principal", "authorized-owner-coordinator",
      "--actor", "coord-bob", "--owner", "owner-alice", "--owner", "coord-bob", "--json"]
    vandvHome (some ce.cleanDir) #[("TMPDIR", some ce.cleanDir), ("PATH", some pathWithGh)]
  requireTrue "dead-run retry refuses coordinator who authored the run" (coordConflict.exitCode != 0)
  requireTrue "dead-run retry mentions authorFixerConflict"
    (hasSubstring (coordConflict.stdout ++ coordConflict.stderr) "authorFixerConflict")
  IO.println "CliTest Suite 7 (dead-run awaiting_agent=false & Fork 4 coordinator-author conflict): OK"

def seedMultiOwnerSnapshot
    (vandvHome : String)
    (repo : RepoId)
    (ownerNames : List String)
    (humanOnly : Bool) : IO RepoOwnership := do
  let ownersNel ← expectCliOk "seed owners" (decodeActorList "owners" ownerNames)
  let ownership : RepoOwnership :=
    { repo := repo, owners := ownersNel, humanOnlyGovernance := humanOnly }
  let store ← expectCliOk "seed store openReadWrite"
    (← VandVShell.Store.openReadWrite vandvHome VandVShell.Store.defaultDbFileName {})
  try
    let initState := VandVCore.init ownership
    let _ ← expectCliOk "seed writeSnapshotCheckpoint"
      (← VandVShell.Store.writeSnapshotCheckpoint store initState 1000)
    return ownership
  finally
    let _ ← store.close

def setupArgLoggingFakeHarness
    (ce : CliEnv)
    (vandvHome fakeAgyDir ghStateDir remoteDir binDir scenario extraConfigYaml : String) : IO String := do
  IO.FS.createDirAll (System.FilePath.mk fakeAgyDir)
  IO.FS.createDirAll (System.FilePath.mk ghStateDir)
  IO.FS.createDirAll (System.FilePath.mk binDir)
  writeText (fakeAgyDir ++ "/scenario") scenario
  writeText (ghStateDir ++ "/graphql.json") mkPassingGraphQLJson
  let agyWrapper := binDir ++ "/fake-agy-wrapped"
  writeExecutable agyWrapper
    ("#!/bin/sh\nset -eu\n" ++
     "printf '%s\\n' \"$@\" >> '" ++ fakeAgyDir ++ "/agy_args.log'\n" ++
     "export VANDV_DRIVER_FAKE_DIR='" ++ fakeAgyDir ++ "'\n" ++
     "export VANDV_FAKE_AGY_MODEL='gemini-4-neon-xhigh'\n" ++
     "exec '" ++ ce.fakeCliAgy ++ "' \"$@\"\n")
  let ghShim := binDir ++ "/gh"
  writeExecutable ghShim
    ("#!/bin/sh\nset -eu\n" ++
     "export FAKE_GH_STATE_DIR='" ++ ghStateDir ++ "'\n" ++
     "export FAKE_DRIVER_REMOTE_REPO='" ++ remoteDir ++ "'\n" ++
     "export FAKE_DRIVER_BASE_GH='" ++ ce.fakeBaseGh ++ "'\n" ++
     "exec '" ++ ce.fakeDriverGh ++ "' \"$@\"\n")
  let cfgYaml :=
    "agent_config:\n" ++
    "  antigravity:\n" ++
    "    model: gemini-4-neon-xhigh\n" ++
    "    effort: xhigh\n" ++
    "agent_path_override:\n" ++
    "  antigravity: \"" ++ agyWrapper ++ "\"\n" ++
    extraConfigYaml
  writeFile0600 (vandvHome ++ "/config.yaml") cfgYaml
  let curPath := (← IO.getEnv "PATH").getD "/usr/bin:/bin"
  return binDir ++ ":" ++ curPath

def testSuite8RuntimeTimeoutsAndPersistedOwnership (ce : CliEnv) : IO Unit := do
  let (remoteTm, srcTm, _) ← initTestRepoPair ce.workDir "suite8-timeout-repo" defaultRepoYaml
  let ctxTm ← expectCliOk "suite8 resolveRepoContextFast timeout"
    (← VandVCLI.Context.resolveRepoContextFast srcTm "origin")
  let homeTm := ce.workDir ++ "/suite8-timeout-home"
  let agyTm := ce.workDir ++ "/suite8-timeout-agy"
  let ghTm := ce.workDir ++ "/suite8-timeout-gh"
  let binTm := ce.workDir ++ "/suite8-timeout-bin"

  let coldAbsentHome := ce.workDir ++ "/suite8-cold-absent-home"
  requireTrue "suite8 coldAbsentHome absent initially" (!(← pathExists coldAbsentHome))
  let coldPersisted ← expectCliOk "suite8 loadPersistedOwnershipReadOnly absent"
    (← VandVCLI.Context.loadPersistedOwnershipReadOnly coldAbsentHome ctxTm.repoId)
  requireTrue "suite8 loadPersistedOwnershipReadOnly absent returns none" coldPersisted.isNone
  requireTrue "suite8 loadPersistedOwnershipReadOnly absent creates 0 files" (!(← pathExists coldAbsentHome))
  let _ ← expectCliOk "suite8 resolveOwnership absent"
    (← VandVCLI.Context.resolveOwnership coldAbsentHome ctxTm.repoId [] false)
  requireTrue "suite8 resolveOwnership absent creates 0 files" (!(← pathExists coldAbsentHome))
  let _ ← expectCliOk "suite8 resolveActorAndOwnership absent"
    (← VandVCLI.Context.resolveActorAndOwnership coldAbsentHome ctxTm.repoId none [] false)
  requireTrue "suite8 resolveActorAndOwnership absent creates 0 files" (!(← pathExists coldAbsentHome))
  let coldEmptyHome := ce.workDir ++ "/suite8-cold-empty-home"
  let _ ← expectCliOk "suite8 mkdir coldEmptyHome" (← mkdir0700 coldEmptyHome true)
  let emptyPersisted ← expectCliOk "suite8 loadPersistedOwnershipReadOnly no-db"
    (← VandVCLI.Context.loadPersistedOwnershipReadOnly coldEmptyHome ctxTm.repoId)
  requireTrue "suite8 loadPersistedOwnershipReadOnly no-db returns none" emptyPersisted.isNone
  requireTrue "suite8 loadPersistedOwnershipReadOnly no-db creates 0 db files"
    (!(← pathExists (coldEmptyHome ++ "/state.sqlite3")))

  let defDrvCfg ← expectCliOk "suite8 buildDriverConfig default"
    (← VandVCLI.Context.buildDriverConfig homeTm ctxTm defaultGlobalConfig)
  requireTrue s!"suite8 default admitConfig.defaultTimeoutMs == 1800000 (got {defDrvCfg.admitConfig.defaultTimeoutMs})"
    (defDrvCfg.admitConfig.defaultTimeoutMs == 1800000)
  requireTrue s!"suite8 default repoCommandTimeoutMs == 1800000 (got {defDrvCfg.repoCommandTimeoutMs})"
    (defDrvCfg.repoCommandTimeoutMs == 1800000)
  requireTrue s!"suite8 default agentTimeoutMs == 1800000 (got {defDrvCfg.agentTimeoutMs})"
    (defDrvCfg.agentTimeoutMs == 1800000)
  requireTrue s!"suite8 default ciPollIntervalMs == 15000 (got {defDrvCfg.ciPollIntervalMs})"
    (defDrvCfg.ciPollIntervalMs == 15000)
  requireTrue s!"suite8 default maxDriverSteps == 512 (got {defDrvCfg.maxDriverSteps})"
    (defDrvCfg.maxDriverSteps == 512)

  let customCfgPath := ce.workDir ++ "/suite8-custom-config.yaml"
  writeFile0600 customCfgPath "heavy_work:\n  default_timeout: 45m\n"
  let customGcfg ← expectCliOk "suite8 loadGlobalConfig 45m"
    (← VandVShell.Agent.loadGlobalConfig customCfgPath)
  let customDrvCfg ← expectCliOk "suite8 buildDriverConfig 45m"
    (← VandVCLI.Context.buildDriverConfig homeTm ctxTm customGcfg)
  requireTrue s!"suite8 45m admitConfig.defaultTimeoutMs == 2700000 (got {customDrvCfg.admitConfig.defaultTimeoutMs})"
    (customDrvCfg.admitConfig.defaultTimeoutMs == 2700000)
  requireTrue s!"suite8 45m repoCommandTimeoutMs == 2700000 (got {customDrvCfg.repoCommandTimeoutMs})"
    (customDrvCfg.repoCommandTimeoutMs == 2700000)
  requireTrue s!"suite8 45m agentTimeoutMs == 2700000 (got {customDrvCfg.agentTimeoutMs})"
    (customDrvCfg.agentTimeoutMs == 2700000)
  requireTrue s!"suite8 45m ciPollIntervalMs == 15000 (got {customDrvCfg.ciPollIntervalMs})"
    (customDrvCfg.ciPollIntervalMs == 15000)
  requireTrue s!"suite8 45m maxDriverSteps == 512 (got {customDrvCfg.maxDriverSteps})"
    (customDrvCfg.maxDriverSteps == 512)

  let zeroGcfg : GlobalConfig :=
    { defaultGlobalConfig with heavyWork := { memoryReserveMiB := none, defaultTimeoutSec := some 0 } }
  match ← VandVCLI.Context.buildDriverConfig homeTm ctxTm zeroGcfg with
  | .ok _ => failTest "suite8 expected buildDriverConfig to reject zero default_timeout"
  | .error msg =>
    requireTrue s!"suite8 zero timeout error mentions heavy_work.default_timeout (got {msg})"
      (hasSubstring msg "heavy_work.default_timeout" && hasSubstring msg "must be positive")

  let overflowGcfg : GlobalConfig :=
    { defaultGlobalConfig with heavyWork := { memoryReserveMiB := none, defaultTimeoutSec := some 100000000 } }
  match ← VandVCLI.Context.buildDriverConfig homeTm ctxTm overflowGcfg with
  | .ok _ => failTest "suite8 expected buildDriverConfig to reject out-of-range default_timeout"
  | .error msg =>
    requireTrue s!"suite8 overflow timeout error mentions heavy_work.default_timeout (got {msg})"
      (hasSubstring msg "heavy_work.default_timeout")

  let initTm ← runVandv ce #["init", "--repo", srcTm, "--json"] homeTm (some ce.cleanDir)
  requireTrue s!"suite8 timeout init exit 0 (stderr={initTm.stderr})" (initTm.exitCode == 0)
  let pathTmDef ← setupArgLoggingFakeHarness ce homeTm agyTm ghTm remoteTm binTm "clean-pass" ""
  let _ ← checkoutFeatureBranch srcTm "feat/timeout-default" "src/app.txt" "timeout_default=1\n" "feat: default timeout check"
  let runDefTm ← runVandv ce
    #["run", "--repo", srcTm, "--branch", "feat/timeout-default",
      "--intent", "Verify compiled vandv passes default 1800s timeout to agent", "--json"]
    homeTm (some ce.cleanDir) #[("TMPDIR", some ce.cleanDir), ("PATH", some pathTmDef)]
  requireTrue s!"suite8 default-timeout run exits 0 (got {runDefTm.exitCode}, stdout={runDefTm.stdout}, stderr={runDefTm.stderr})"
    (runDefTm.exitCode == 0)
  let argsDefLog ← IO.FS.readFile (System.FilePath.mk (agyTm ++ "/agy_args.log"))
  requireTrue s!"suite8 default-timeout agy received --print-timeout 1800s (got {argsDefLog})"
    (hasSubstring argsDefLog "--print-timeout\n1800s\n")

  try IO.FS.removeFile (System.FilePath.mk (agyTm ++ "/agy_args.log")) catch _ => pure ()
  let pathTmCustom ← setupArgLoggingFakeHarness ce homeTm agyTm ghTm remoteTm binTm "clean-pass"
    "heavy_work:\n  default_timeout: 45m\n"
  let _ ← checkoutFeatureBranch srcTm "feat/timeout-custom" "src/app.txt" "timeout_custom=1\n" "feat: custom 45m timeout check"
  let runCustTm ← runVandv ce
    #["run", "--repo", srcTm, "--branch", "feat/timeout-custom",
      "--intent", "Verify compiled vandv propagates heavy_work.default_timeout 45m as 2700s", "--json"]
    homeTm (some ce.cleanDir) #[("TMPDIR", some ce.cleanDir), ("PATH", some pathTmCustom)]
  requireTrue s!"suite8 custom-timeout run exits 0 (got {runCustTm.exitCode}, stdout={runCustTm.stdout}, stderr={runCustTm.stderr})"
    (runCustTm.exitCode == 0)
  let argsCustLog ← IO.FS.readFile (System.FilePath.mk (agyTm ++ "/agy_args.log"))
  requireTrue s!"suite8 custom-timeout agy received --print-timeout 2700s (got {argsCustLog})"
    (hasSubstring argsCustLog "--print-timeout\n2700s\n")

  let (remoteOwn, srcOwn, _) ← initTestRepoPair ce.workDir "suite8-owners-repo" defaultRepoYaml
  let homeOwn := ce.workDir ++ "/suite8-owners-home"
  let agyOwn := ce.workDir ++ "/suite8-owners-agy"
  let ghOwn := ce.workDir ++ "/suite8-owners-gh"
  let binOwn := ce.workDir ++ "/suite8-owners-bin"
  let initOwn ← runVandv ce #["init", "--repo", srcOwn, "--json"] homeOwn (some ce.cleanDir)
  requireTrue s!"suite8 owners init exit 0 (stderr={initOwn.stderr})" (initOwn.exitCode == 0)
  let pathOwn ← setupFakeHarnessForHome ce homeOwn agyOwn ghOwn remoteOwn binOwn "clean-pass"
  let ctxOwn ← expectCliOk "suite8 resolveRepoContextFast owners"
    (← VandVCLI.Context.resolveRepoContextFast srcOwn "origin")
  let seededOwn ← seedMultiOwnerSnapshot homeOwn ctxOwn.repoId ["repo-owner", "owner-alice"] false
  let loadedOwn? ← expectCliOk "suite8 loadPersistedOwnershipReadOnly seeded"
    (← VandVCLI.Context.loadPersistedOwnershipReadOnly homeOwn ctxOwn.repoId)
  requireTrue "suite8 loaded persisted ownership matches seeded multi-owner snapshot"
    (loadedOwn? == some seededOwn)
  let stOwnJsonOut ← runVandv ce #["status", "--repo", srcOwn, "--json"] homeOwn (some ce.cleanDir)
  requireTrue s!"suite8 status --json on initialized human_only=false repo exits 0 (stderr={stOwnJsonOut.stderr})"
    (stOwnJsonOut.exitCode == 0)
  let stOwnEs ← expectObj "suite8 status own" (← expectJson "suite8 status own" stOwnJsonOut.stdout)
  let stOwnField ← expectObj "suite8 status own.ownership" (← expectField "suite8 status own" stOwnEs "ownership")
  let stOwnList ← expectArrField "suite8 status own.ownership" stOwnField "owners"
  requireTrue s!"suite8 status ownership.owners matches seeded list (got {renderJson (.arr stOwnList)})"
    (stOwnList == [.str "repo-owner", .str "owner-alice"])
  requireTrue "suite8 status ownership.human_only_governance=false"
    (!(← expectBoolField "suite8 status own.ownership" stOwnField "human_only_governance"))
  let stOwnToonOut ← runVandv ce #["status", "--repo", srcOwn] homeOwn (some ce.cleanDir)
  requireTrue s!"suite8 status TOON renders ownership cleanly (got {stOwnToonOut.stdout})"
    (stOwnToonOut.exitCode == 0 &&
     hasSubstring stOwnToonOut.stdout "ownership:" &&
     hasSubstring stOwnToonOut.stdout "owners[2]: repo-owner,owner-alice" &&
     hasSubstring stOwnToonOut.stdout "human_only_governance: false")

  let envOtherUser : Array (String × Option String) :=
    #[ ("TMPDIR", some ce.cleanDir)
     , ("PATH", some pathOwn)
     , ("USER", some "other-dev")
     , ("LOGNAME", some "other-dev") ]

  let _ ← checkoutFeatureBranch srcOwn "feat/adopted-clean" "src/app.txt" "adopted=1\n" "feat: adopted multi-owner clean run"
  let runAdopted ← runVandv ce
    #["run", "--repo", srcOwn, "--branch", "feat/adopted-clean",
      "--intent", "Run gate with omitted --owner against pre-seeded multi-owner snapshot", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue s!"suite8 run with omitted --owner exits 0 (got {runAdopted.exitCode}, stdout={runAdopted.stdout}, stderr={runAdopted.stderr})"
    (runAdopted.exitCode == 0)
  let runAdoptedEs ← expectObj "suite8 runAdopted" (← expectJson "suite8 runAdopted" runAdopted.stdout)
  requireTrue "suite8 runAdopted outcome=checks-passed"
    ((← expectStrField "suite8 runAdopted" runAdoptedEs "outcome") == "checks-passed")
  let rehydAfterRun ← expectCliOk "suite8 rehydrate after adopted run"
    (← VandVShell.Store.withReadOnlyStore homeOwn VandVShell.Store.defaultDbFileName fun ro =>
      VandVShell.Store.rehydrateRepoStateReadOnly ro seededOwn)
  let adoptedBr ← match findBranchRunByBranch? rehydAfterRun "feat/adopted-clean" with
    | some br => pure br
    | none => failTest "suite8 adopted run not recorded on feat/adopted-clean"
  let adoptedAuthors := (adoptedBr.changes.flatMap fun c => c.authorsAndFixers.toList.map (·.value))
  requireTrue s!"suite8 omitted --author kept default actor other-dev (got {reprStr adoptedAuthors})"
    (adoptedAuthors == ["other-dev"])

  let syncAdopted ← runVandv ce
    #["sync", "--adopt-published", "--repo", srcOwn, "--branch", "feat/adopted-clean", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue s!"suite8 sync --adopt-published with omitted --owner exits 0 (got {syncAdopted.exitCode}, stdout={syncAdopted.stdout}, stderr={syncAdopted.stderr})"
    (syncAdopted.exitCode == 0)
  let syncAdoptedEs ← expectObj "suite8 syncAdopted" (← expectJson "suite8 syncAdopted" syncAdopted.stdout)
  requireTrue "suite8 syncAdopted mode=adopt-published"
    ((← expectStrField "suite8 syncAdopted" syncAdoptedEs "mode") == "adopt-published")

  let syncWrongOwn ← runVandv ce
    #["sync", "--adopt-published", "--repo", srcOwn, "--branch", "feat/adopted-clean",
      "--owner", "wrong-owner", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue "suite8 sync with explicit wrong --owner fails closed" (syncWrongOwn.exitCode != 0)
  requireTrue s!"suite8 syncWrongOwn reports snapshot ownership mismatch (got {syncWrongOwn.stdout} {syncWrongOwn.stderr})"
    (hasSubstring (syncWrongOwn.stdout ++ syncWrongOwn.stderr) "snapshot ownership does not match expected repository ownership")

  let _ ← checkoutFeatureBranch srcOwn "feat/adopted-wrong" "src/app.txt" "wrong_own=1\n" "feat: wrong owner refusal check"
  let syncRecAdopted ← runVandv ce
    #["sync", "--recover", "--repo", srcOwn, "--branch", "feat/adopted-wrong", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue s!"suite8 sync --recover with omitted --owner exits 0 (got {syncRecAdopted.exitCode}, stdout={syncRecAdopted.stdout}, stderr={syncRecAdopted.stderr})"
    (syncRecAdopted.exitCode == 0)
  let syncRecEs ← expectObj "suite8 syncRecAdopted" (← expectJson "suite8 syncRecAdopted" syncRecAdopted.stdout)
  requireTrue "suite8 syncRecAdopted mode=recover"
    ((← expectStrField "suite8 syncRecAdopted" syncRecEs "mode") == "recover")
  let runWrongOwn ← runVandv ce
    #["run", "--repo", srcOwn, "--branch", "feat/adopted-wrong",
      "--intent", "Run with explicit mismatched --owner must fail closed",
      "--owner", "wrong-owner", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue "suite8 run with explicit wrong --owner fails closed" (runWrongOwn.exitCode != 0)
  let runWrongOwnOut := runWrongOwn.stdout ++ runWrongOwn.stderr
  requireTrue s!"suite8 runWrongOwn reports actionable expected vs persisted owners without spurious --human-only hint (got {runWrongOwnOut})"
    (hasSubstring runWrongOwnOut "snapshot ownership does not match expected repository ownership" &&
     hasSubstring runWrongOwnOut "owners=[wrong-owner]" &&
     hasSubstring runWrongOwnOut "owners=[repo-owner, owner-alice]" &&
     hasSubstring runWrongOwnOut "human_only_governance=false" &&
     !hasSubstring runWrongOwnOut "omit --human-only")

  let runWrongHo ← runVandv ce
    #["run", "--repo", srcOwn, "--branch", "feat/adopted-wrong",
      "--intent", "Run with explicit mismatched --human-only must fail closed",
      "--human-only", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue "suite8 run with explicit mismatched --human-only fails closed" (runWrongHo.exitCode != 0)
  let runWrongHoOut := runWrongHo.stdout ++ runWrongHo.stderr
  requireTrue s!"suite8 runWrongHo reports actionable snapshot ownership mismatch and omit --human-only hint (got {runWrongHoOut})"
    (hasSubstring runWrongHoOut "snapshot ownership does not match expected repository ownership" &&
     hasSubstring runWrongHoOut "human_only_governance=true" &&
     hasSubstring runWrongHoOut "human_only_governance=false" &&
     hasSubstring runWrongHoOut "omit --human-only")

  writeText (agyOwn ++ "/scenario") "review-defect-then-clean"
  try IO.FS.removeFile (System.FilePath.mk (agyOwn ++ "/count_review")) catch _ => pure ()
  let _ ← checkoutFeatureBranch srcOwn "feat/adopted-parked" "src/app.txt" "parked_own=1\n" "feat: parked multi-owner run"
  let parkAdopted ← runVandv ce
    #["run", "--repo", srcOwn, "--branch", "feat/adopted-parked",
      "--intent", "Park run under adopted multi-owner snapshot",
      "--author", "author-carol", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue s!"suite8 parked run with omitted --owner exits 10 (got {parkAdopted.exitCode}, stdout={parkAdopted.stdout}, stderr={parkAdopted.stderr})"
    (parkAdopted.exitCode == 10)

  let unauthRespond ← runVandvPty ce
    #["respond", "--repo", srcOwn, "--branch", "feat/adopted-parked",
      "--action", "fix", "--actor", "unauthorized-bob",
      "--reason", "Unauthorized respond with omitted --owner must fail Fork 4", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue "suite8 unauthorized respond with omitted --owner fails closed" (unauthRespond.exitCode != 0)
  requireTrue s!"suite8 unauthorized respond fails on Fork 4 unauthorizedPrincipal (got {unauthRespond.stdout} {unauthRespond.stderr})"
    (hasSubstring (unauthRespond.stdout ++ unauthRespond.stderr) "authError" &&
     hasSubstring (unauthRespond.stdout ++ unauthRespond.stderr) "unauthorizedPrincipal" &&
     hasSubstring (unauthRespond.stdout ++ unauthRespond.stderr) "unauthorized-bob")

  let unauthAbort ← runVandvPty ce
    #["abort", "--repo", srcOwn, "--branch", "feat/adopted-parked",
      "--actor", "unauthorized-bob",
      "--reason", "Unauthorized abort with omitted --owner must fail Fork 4", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue "suite8 unauthorized abort with omitted --owner fails closed" (unauthAbort.exitCode != 0)
  requireTrue s!"suite8 unauthorized abort fails on Fork 4 unauthorizedPrincipal (got {unauthAbort.stdout} {unauthAbort.stderr})"
    (hasSubstring (unauthAbort.stdout ++ unauthAbort.stderr) "authError" &&
     hasSubstring (unauthAbort.stdout ++ unauthAbort.stderr) "unauthorizedPrincipal" &&
     hasSubstring (unauthAbort.stdout ++ unauthAbort.stderr) "unauthorized-bob")

  let abortWrongHo ← runVandvPty ce
    #["abort", "--repo", srcOwn, "--branch", "feat/adopted-parked",
      "--actor", "owner-alice", "--principal", "human-owner", "--human-only",
      "--reason", "Aborting persisted human_only=false repo with --human-only must fail closed", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue "suite8 abort with mismatched --human-only fails closed" (abortWrongHo.exitCode != 0)
  let abortWrongHoOut := abortWrongHo.stdout ++ abortWrongHo.stderr
  requireTrue s!"suite8 abortWrongHo reports actionable mismatch with human_only_governance and omit --human-only hint (got {abortWrongHoOut})"
    (hasSubstring abortWrongHoOut "snapshot ownership does not match expected repository ownership" &&
     hasSubstring abortWrongHoOut "owners=[repo-owner, owner-alice]" &&
     hasSubstring abortWrongHoOut "human_only_governance=true" &&
     hasSubstring abortWrongHoOut "human_only_governance=false" &&
     hasSubstring abortWrongHoOut "omit --human-only")

  let authAbort ← runVandvPty ce
    #["abort", "--repo", srcOwn, "--branch", "feat/adopted-parked",
      "--actor", "owner-alice", "--principal", "human-owner",
      "--reason", "Authorized owner aborting with omitted --owner and --human-only", "--json"]
    homeOwn (some ce.cleanDir) envOtherUser
  requireTrue s!"suite8 authorized abort with omitted --owner exits 0 (got {authAbort.exitCode}, stdout={authAbort.stdout}, stderr={authAbort.stderr})"
    (authAbort.exitCode == 0)
  let authAbortEs ← expectObj "suite8 authAbort" (← expectJson "suite8 authAbort" authAbort.stdout)
  requireTrue "suite8 authAbort ok=true" (← expectBoolField "suite8 authAbort" authAbortEs "ok")

  let homeCorruptSt := ce.workDir ++ "/suite8-corrupt-status-home"
  let _ ← seedMultiOwnerSnapshot homeCorruptSt ctxOwn.repoId ["repo-owner", "owner-alice"] false
  let corruptStore ← expectCliOk "suite8 open corrupt status store"
    (← VandVShell.Store.openReadWrite homeCorruptSt VandVShell.Store.defaultDbFileName {})
  try
    let _ ← expectCliOk "suite8 corrupt snapshot_json"
      (← VandVShell.Store.execSql corruptStore.db
        "UPDATE snapshots SET snapshot_json = ?1 WHERE repo = ?2"
        #[.text "{corrupt", .text ctxOwn.repoId.value])
  finally
    let _ ← corruptStore.close
  let corruptStOut ← runVandv ce #["status", "--repo", srcOwn, "--json"] homeCorruptSt (some ce.cleanDir)
  requireTrue "suite8 status fails closed on corrupt persisted ownership snapshot" (corruptStOut.exitCode != 0)
  requireTrue s!"suite8 corrupt status error mentions failed reading persisted ownership (got {corruptStOut.stdout} {corruptStOut.stderr})"
    (hasSubstring (corruptStOut.stdout ++ corruptStOut.stderr) "failed reading persisted ownership")

  let (remoteHo, srcHo, _) ← initTestRepoPair ce.workDir "suite8-humanonly-repo" defaultRepoYaml
  let homeHo := ce.workDir ++ "/suite8-humanonly-home"
  let agyHo := ce.workDir ++ "/suite8-humanonly-agy"
  let ghHo := ce.workDir ++ "/suite8-humanonly-gh"
  let binHo := ce.workDir ++ "/suite8-humanonly-bin"
  let initHo ← runVandv ce #["init", "--repo", srcHo, "--json"] homeHo (some ce.cleanDir)
  requireTrue s!"suite8 humanOnly init exit 0 (stderr={initHo.stderr})" (initHo.exitCode == 0)
  let pathHo ← setupFakeHarnessForHome ce homeHo agyHo ghHo remoteHo binHo "review-defect-then-clean"
  let ctxHo ← expectCliOk "suite8 resolveRepoContextFast humanOnly"
    (← VandVCLI.Context.resolveRepoContextFast srcHo "origin")
  let _ ← seedMultiOwnerSnapshot homeHo ctxHo.repoId ["repo-owner", "owner-alice"] true
  let stHoJsonOut ← runVandv ce #["status", "--repo", srcHo, "--json"] homeHo (some ce.cleanDir)
  requireTrue s!"suite8 status --json on initialized human_only=true repo exits 0 (stderr={stHoJsonOut.stderr})"
    (stHoJsonOut.exitCode == 0)
  let stHoEs ← expectObj "suite8 status ho" (← expectJson "suite8 status ho" stHoJsonOut.stdout)
  let stHoField ← expectObj "suite8 status ho.ownership" (← expectField "suite8 status ho" stHoEs "ownership")
  let stHoList ← expectArrField "suite8 status ho.ownership" stHoField "owners"
  requireTrue s!"suite8 status humanOnly ownership.owners matches seeded list (got {renderJson (.arr stHoList)})"
    (stHoList == [.str "repo-owner", .str "owner-alice"])
  requireTrue "suite8 status ownership.human_only_governance=true"
    (← expectBoolField "suite8 status ho.ownership" stHoField "human_only_governance")
  let envHo : Array (String × Option String) :=
    #[ ("TMPDIR", some ce.cleanDir)
     , ("PATH", some pathHo)
     , ("USER", some "other-dev")
     , ("LOGNAME", some "other-dev") ]
  let _ ← checkoutFeatureBranch srcHo "feat/ho-parked" "src/app.txt" "ho_parked=1\n" "feat: human-only governance check"
  let parkHo ← runVandv ce
    #["run", "--repo", srcHo, "--branch", "feat/ho-parked",
      "--intent", "Park run under persisted humanOnlyGovernance snapshot",
      "--author", "author-carol", "--json"]
    homeHo (some ce.cleanDir) envHo
  requireTrue s!"suite8 humanOnly run with omitted flags exits 10 (got {parkHo.exitCode}, stdout={parkHo.stdout}, stderr={parkHo.stderr})"
    (parkHo.exitCode == 10)
  let coordHo ← runVandvPty ce
    #["abort", "--repo", srcHo, "--branch", "feat/ho-parked",
      "--actor", "owner-alice", "--principal", "authorized-owner-coordinator",
      "--reason", "Coordinator must fail under persisted humanOnlyGovernance", "--json"]
    homeHo (some ce.cleanDir) envHo
  requireTrue "suite8 coordinator fails closed under persisted humanOnlyGovernance" (coordHo.exitCode != 0)
  requireTrue s!"suite8 coordinator failure mentions humanOnlyGovernanceRequired (got {coordHo.stdout} {coordHo.stderr})"
    (hasSubstring (coordHo.stdout ++ coordHo.stderr) "humanOnlyGovernanceRequired")
  let humanHo ← runVandvPty ce
    #["abort", "--repo", srcHo, "--branch", "feat/ho-parked",
      "--actor", "owner-alice",
      "--reason", "Human owner aborting under persisted humanOnlyGovernance", "--json"]
    homeHo (some ce.cleanDir) envHo
  requireTrue s!"suite8 human owner abort under persisted humanOnlyGovernance exits 0 (got {humanHo.exitCode}, stdout={humanHo.stdout}, stderr={humanHo.stderr})"
    (humanHo.exitCode == 0)

  let (remoteJrn, srcJrn, _) ← initTestRepoPair ce.workDir "suite8-journal-own-repo" defaultRepoYaml
  let homeJrn := ce.workDir ++ "/suite8-journal-own-home"
  let agyJrn := ce.workDir ++ "/suite8-journal-own-agy"
  let ghJrn := ce.workDir ++ "/suite8-journal-own-gh"
  let binJrn := ce.workDir ++ "/suite8-journal-own-bin"
  let initJrn ← runVandv ce #["init", "--repo", srcJrn, "--json"] homeJrn (some ce.cleanDir)
  requireTrue s!"suite8 journal-own init exit 0 (stderr={initJrn.stderr})" (initJrn.exitCode == 0)
  let pathJrn ← setupFakeHarnessForHome ce homeJrn agyJrn ghJrn remoteJrn binJrn "review-defect-then-clean"
  let envJrn : Array (String × Option String) :=
    #[ ("TMPDIR", some ce.cleanDir)
     , ("PATH", some pathJrn)
     , ("USER", some "other-dev")
     , ("LOGNAME", some "other-dev") ]
  let _ ← checkoutFeatureBranch srcJrn "feat/journal-parked" "src/app.txt" "jrn_parked=1\n" "feat: early journal multi-owner check"
  let parkJrn ← runVandv ce
    #["run", "--repo", srcJrn, "--branch", "feat/journal-parked",
      "--intent", "Park run with explicit multi-owner prior to first snapshot",
      "--author", "author-carol", "--owner", "repo-owner", "--owner", "owner-alice", "--json"]
    homeJrn (some ce.cleanDir) envJrn
  requireTrue s!"suite8 early-journal parked run exits 10 (got {parkJrn.exitCode}, stdout={parkJrn.stdout}, stderr={parkJrn.stderr})"
    (parkJrn.exitCode == 10)
  let ctxJrn ← expectCliOk "suite8 resolveRepoContextFast journal-own"
    (← VandVCLI.Context.resolveRepoContextFast srcJrn "origin")
  let (jrnSnap?, jrnEntries) ← expectCliOk "suite8 inspect early-journal store"
    (← VandVShell.Store.withReadOnlyStore homeJrn VandVShell.Store.defaultDbFileName fun ro =>
      VandVShell.Store.withReadTx ro.db do
        match ← VandVShell.Store.loadLatestSnapshotFromDb ro.db ctxJrn.repoId with
        | .error e => return .error e
        | .ok snap? =>
          match ← VandVShell.Store.loadJournalEntriesFromDb ro.db ctxJrn.repoId 0 with
          | .error e => return .error e
          | .ok entries => return .ok (snap?, entries))
  requireTrue "suite8 early-journal store has no snapshot yet" jrnSnap?.isNone
  requireTrue "suite8 early-journal store has non-empty journal entries" (!jrnEntries.isEmpty)
  let expectedJrnOwners ← expectCliOk "suite8 expected journal owners"
    (decodeActorList "owners" ["repo-owner", "owner-alice"])
  let expectedJrnOwn : RepoOwnership :=
    { repo := ctxJrn.repoId, owners := expectedJrnOwners, humanOnlyGovernance := false }
  let loadedJrnOwn? ← expectCliOk "suite8 loadPersistedOwnershipReadOnly early-journal"
    (← VandVCLI.Context.loadPersistedOwnershipReadOnly homeJrn ctxJrn.repoId)
  requireTrue "suite8 loadPersistedOwnershipReadOnly early-journal matches parked multi-owner set"
    (loadedJrnOwn? == some expectedJrnOwn)
  let stJrnJsonOut ← runVandv ce #["status", "--repo", srcJrn, "--branch", "feat/journal-parked", "--json"] homeJrn (some ce.cleanDir)
  requireTrue s!"suite8 early-journal status --json exits 0 (stderr={stJrnJsonOut.stderr})"
    (stJrnJsonOut.exitCode == 0)
  let stJrnEs ← expectObj "suite8 status jrn" (← expectJson "suite8 status jrn" stJrnJsonOut.stdout)
  let stJrnField ← expectObj "suite8 status jrn.ownership" (← expectField "suite8 status jrn" stJrnEs "ownership")
  let stJrnList ← expectArrField "suite8 status jrn.ownership" stJrnField "owners"
  requireTrue s!"suite8 early-journal status ownership.owners matches parked multi-owner set (got {renderJson (.arr stJrnList)})"
    (stJrnList == [.str "repo-owner", .str "owner-alice"])
  requireTrue "suite8 early-journal status ownership.human_only_governance=false"
    (!(← expectBoolField "suite8 status jrn.ownership" stJrnField "human_only_governance"))
  let unauthJrn ← runVandvPty ce
    #["abort", "--repo", srcJrn, "--branch", "feat/journal-parked",
      "--actor", "unauthorized-bob",
      "--reason", "Unauthorized abort against early journal must fail Fork 4", "--json"]
    homeJrn (some ce.cleanDir) envJrn
  requireTrue "suite8 early-journal unauthorized abort fails closed" (unauthJrn.exitCode != 0)
  requireTrue s!"suite8 early-journal unauthorized abort mentions unauthorizedPrincipal (got {unauthJrn.stdout} {unauthJrn.stderr})"
    (hasSubstring (unauthJrn.stdout ++ unauthJrn.stderr) "authError" &&
     hasSubstring (unauthJrn.stdout ++ unauthJrn.stderr) "unauthorizedPrincipal" &&
     hasSubstring (unauthJrn.stdout ++ unauthJrn.stderr) "unauthorized-bob")
  let authJrn ← runVandvPty ce
    #["abort", "--repo", srcJrn, "--branch", "feat/journal-parked",
      "--actor", "owner-alice",
      "--reason", "Authorized abort against early journal with omitted --owner", "--json"]
    homeJrn (some ce.cleanDir) envJrn
  requireTrue s!"suite8 early-journal authorized abort exits 0 (got {authJrn.exitCode}, stdout={authJrn.stdout}, stderr={authJrn.stderr})"
    (authJrn.exitCode == 0)

  IO.println "CliTest Suite 8 (runtime timeouts, buildDriverConfig wiring, persisted ownership & Fork 4): OK"

def testSuite9ConfigWiringParityAndDeletedKeys (ce : CliEnv) : IO Unit := do
  let (remoteCfg, srcCfg, mainShaStr) ← initTestRepoPair ce.workDir "suite9-cfg-repo" defaultRepoYaml
  let ctxCfg ← expectCliOk "suite9 resolveRepoContextFast"
    (← VandVCLI.Context.resolveRepoContextFast srcCfg "origin")
  let mainSha ← expectCliOk "suite9 mainSha" (CommitSha.parse mainShaStr)

  let deletedGlobalCases : List (String × String) :=
    [ ("log_level", "log_level: debug\n")
    , ("auto_fix", "auto_fix:\n  review: 2\n")
    , ("review", "review:\n  max_fix_rounds: 5\n")
    , ("verify", "verify:\n  max_fix_rounds: 5\n")
    , ("rebase", "rebase:\n  strategy: merge\n") ]
  for (keyName, rawYaml) in deletedGlobalCases do
    match decodeGlobalConfigYaml (.content rawYaml) with
    | .error (.unknownConfigKey k _) =>
      requireTrue s!"suite9 decodeGlobalConfigYaml rejects '{keyName}' (got key '{k}')" (k == keyName)
    | other =>
      failTest s!"suite9 expected decodeGlobalConfigYaml to reject deleted global key '{keyName}', got {reprStr other}"
    let badHome := ce.workDir ++ "/suite9-bad-global-" ++ keyName
    writeFile0600 (badHome ++ "/config.yaml") rawYaml
    let admitBad ← runVandv ce #["admit", "status", "--json"] badHome (some ce.cleanDir)
    requireTrue s!"suite9 live CLI admit status rejects deleted global key '{keyName}' (exit={admitBad.exitCode}, out={admitBad.stdout}, err={admitBad.stderr})"
      (admitBad.exitCode != 0 &&
       hasSubstring (admitBad.stdout ++ admitBad.stderr) "unknownConfigKey" &&
       hasSubstring (admitBad.stdout ++ admitBad.stderr) keyName)
    let docBad ← runVandv ce #["doctor", "--repo", srcCfg, "--json"] badHome (some ce.cleanDir)
    requireTrue s!"suite9 live CLI doctor reports deleted global key '{keyName}' as failure (out={docBad.stdout}, err={docBad.stderr})"
      (docBad.exitCode != 0 &&
       hasSubstring (docBad.stdout ++ docBad.stderr) "unknownConfigKey" &&
       hasSubstring (docBad.stdout ++ docBad.stderr) keyName)

  match decodeGlobalConfigYaml (.content "heavy_work:\n  default_timeout: 999999h\n") with
  | .error (.schemaViolation f _) =>
    requireTrue s!"suite9 decodeGlobalConfigYaml rejects > maxDurationMs default_timeout (field={f})"
      (f == "heavy_work.default_timeout")
  | other =>
    failTest s!"suite9 expected schemaViolation for heavy_work.default_timeout > maxDurationMs, got {reprStr other}"

  let digCi ← expectCliOk "suite9 digest auto_fix.ci" (PolicyDigest.parse (VandVShell.Locks.sha256Hex "auto_fix:\n  ci: 3\n"))
  let repoTrustCtx : RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo := ctxCfg.repoId
      trustedDefaultBranch := "main"
      trustedCommitSha := mainSha
      configDigest := digCi
      prTemplateRegularBlob := false }
  match decodeRepoConfigYaml repoTrustCtx (.content "auto_fix:\n  ci: 3\n") with
  | .error (.unknownConfigKey k _) =>
    requireTrue s!"suite9 decodeRepoConfigYaml rejects deleted repo key auto_fix.ci (got '{k}')" (k == "auto_fix.ci")
  | .error err =>
    failTest s!"suite9 expected decodeRepoConfigYaml to reject auto_fix.ci, got {reprStr err}"
  | .ok _ =>
    failTest "suite9 expected decodeRepoConfigYaml to reject auto_fix.ci, got ok"

  let homeWire := ce.workDir ++ "/suite9-wire-home"
  let agyWire := ce.workDir ++ "/suite9-wire-agy"
  let ghWire := ce.workDir ++ "/suite9-wire-gh"
  let binWire := ce.workDir ++ "/suite9-wire-bin"
  let initWire ← runVandv ce #["init", "--repo", srcCfg, "--json"] homeWire (some ce.cleanDir)
  requireTrue s!"suite9 init exit 0 (stderr={initWire.stderr})" (initWire.exitCode == 0)

  let extraWireA :=
    "agent: antigravity\n" ++
    "agent_args_override:\n" ++
    "  antigravity:\n" ++
    "    - \"--disable-slash-commands\"\n" ++
    "intent:\n" ++
    "  publish_intent: false\n" ++
    "heavy_work:\n" ++
    "  memory_reserve: 4GiB\n" ++
    "  default_timeout: 25m\n" ++
    "providers:\n" ++
    "  github:\n" ++
    "    draft_pull_requests: true\n"
  let pathWireA ← setupArgLoggingFakeHarness ce homeWire agyWire ghWire remoteCfg binWire "clean-pass" extraWireA
  let gcfgA ← expectCliOk "suite9 loadGlobalConfig full active config"
    (← VandVShell.Agent.loadGlobalConfig (homeWire ++ "/config.yaml"))
  let drvCfgA ← expectCliOk "suite9 buildDriverConfig full active config"
    (← VandVCLI.Context.buildDriverConfig homeWire ctxCfg gcfgA)
  requireTrue s!"suite9 harness.name == antigravity (got {drvCfgA.harness.name})"
    (drvCfgA.harness.name == "antigravity")
  requireTrue "suite9 callerPublishIntent == false" (!drvCfgA.callerPublishIntent)
  requireTrue "suite9 reservePolicy == fixedBytes 4GiB"
    (drvCfgA.admitConfig.reservePolicy == .fixedBytes (4096 * 1048576))
  requireTrue s!"suite9 admit defaultTimeoutMs == 1500000 (got {drvCfgA.admitConfig.defaultTimeoutMs})"
    (drvCfgA.admitConfig.defaultTimeoutMs == 1500000)
  requireTrue s!"suite9 repoCommandTimeoutMs == 1500000 (got {drvCfgA.repoCommandTimeoutMs})"
    (drvCfgA.repoCommandTimeoutMs == 1500000)
  requireTrue s!"suite9 agentTimeoutMs == 1500000 (got {drvCfgA.agentTimeoutMs})"
    (drvCfgA.agentTimeoutMs == 1500000)

  let admitStOut ← runVandv ce #["admit", "status", "--json"] homeWire (some ce.cleanDir)
  requireTrue s!"suite9 admit status exits 0 (stderr={admitStOut.stderr})" (admitStOut.exitCode == 0)
  let admitStEs ← expectObj "suite9 admit status" (← expectJson "suite9 admit status" admitStOut.stdout)
  requireTrue "suite9 live admit status reserve_bytes == 4GiB"
    ((← expectNatField "suite9 admit status" admitStEs "reserve_bytes") == 4096 * 1048576)
  requireTrue "suite9 live admit status default_timeout_ms == 1500000"
    ((← expectNatField "suite9 admit status" admitStEs "default_timeout_ms") == 1500000)

  let docWire ← runVandv ce #["doctor", "--repo", srcCfg, "--json"] homeWire (some ce.cleanDir)
    #[("PATH", some pathWireA)]
  requireTrue s!"suite9 doctor exits 0 with custom agent_path_override (out={docWire.stdout}, err={docWire.stderr})"
    (docWire.exitCode == 0 && hasSubstring docWire.stdout (binWire ++ "/fake-agy-wrapped"))

  let intentTokenA := "Suppress-Intent-Token-Suite9-Alpha"
  let _ ← checkoutFeatureBranch srcCfg "feat/suite9-wire-a" "src/app.txt" "wire_a=1\n" "feat: exercise all global config keys"
  let runWireA ← runVandv ce
    #["run", "--repo", srcCfg, "--branch", "feat/suite9-wire-a",
      "--intent", s!"Verify {intentTokenA} is omitted when global publish_intent is false", "--json"]
    homeWire (some ce.cleanDir) #[("TMPDIR", some ce.cleanDir), ("PATH", some pathWireA)]
  requireTrue s!"suite9 run A exits 0 (got {runWireA.exitCode}, out={runWireA.stdout}, err={runWireA.stderr})"
    (runWireA.exitCode == 0)
  let argsLogA ← IO.FS.readFile (System.FilePath.mk (agyWire ++ "/agy_args.log"))
  requireTrue s!"suite9 agy received --model gemini-4-neon-xhigh (got {argsLogA})"
    (hasSubstring argsLogA "--model\ngemini-4-neon-xhigh\n")
  requireTrue s!"suite9 agy received --effort xhigh (got {argsLogA})"
    (hasSubstring argsLogA "--effort\nxhigh\n")
  requireTrue s!"suite9 agy received --disable-slash-commands from agent_args_override (got {argsLogA})"
    (hasSubstring argsLogA "--disable-slash-commands\n")
  requireTrue s!"suite9 agy received --print-timeout 1500s from heavy_work.default_timeout (got {argsLogA})"
    (hasSubstring argsLogA "--print-timeout\n1500s\n")
  let ghLogA ← IO.FS.readFile (System.FilePath.mk (ghWire ++ "/invocations.log"))
  requireTrue s!"suite9 gh pr create received --draft from providers.github.draft_pull_requests (got {ghLogA})"
    (hasSubstring ghLogA "pr create" && hasSubstring ghLogA "--draft")
  let prJsonA ← expectObj "suite9 pr_77.json" (← expectJson "suite9 pr_77.json"
    (← IO.FS.readFile (System.FilePath.mk (ghWire ++ "/pr_77.json"))))
  let prBodyA ← expectStrField "suite9 pr_77.json" prJsonA "body"
  requireTrue s!"suite9 PR body omitted Owner Intent when intent.publish_intent=false (got {prBodyA})"
    (!hasSubstring prBodyA "## Intent" && !hasSubstring prBodyA intentTokenA)

  try IO.FS.removeFile (System.FilePath.mk (agyWire ++ "/agy_args.log")) catch _ => pure ()
  try IO.FS.removeFile (System.FilePath.mk (ghWire ++ "/invocations.log")) catch _ => pure ()
  let extraWireB :=
    "agent: auto\n" ++
    "intent:\n" ++
    "  publish_intent: true\n" ++
    "providers:\n" ++
    "  github:\n" ++
    "    draft_pull_requests: false\n"
  let pathWireB ← setupArgLoggingFakeHarness ce homeWire agyWire ghWire remoteCfg binWire "clean-pass" extraWireB
  let gcfgB ← expectCliOk "suite9 loadGlobalConfig auto + publish_intent true"
    (← VandVShell.Agent.loadGlobalConfig (homeWire ++ "/config.yaml"))
  let drvCfgB ← expectCliOk "suite9 buildDriverConfig auto"
    (← VandVCLI.Context.buildDriverConfig homeWire ctxCfg gcfgB)
  requireTrue "suite9 agent:auto harness.name == antigravity" (drvCfgB.harness.name == "antigravity")
  requireTrue "suite9 callerPublishIntent == true" drvCfgB.callerPublishIntent
  let intentTokenB := "Publish-Intent-Token-Suite9-Beta"
  let _ ← checkoutFeatureBranch srcCfg "feat/suite9-wire-b" "src/app.txt" "wire_b=1\n" "feat: exercise publish_intent true and draft false"
  let runWireB ← runVandv ce
    #["run", "--repo", srcCfg, "--branch", "feat/suite9-wire-b",
      "--intent", s!"Verify {intentTokenB} appears when global publish_intent is true", "--json"]
    homeWire (some ce.cleanDir) #[("TMPDIR", some ce.cleanDir), ("PATH", some pathWireB)]
  requireTrue s!"suite9 run B exits 0 (got {runWireB.exitCode}, out={runWireB.stdout}, err={runWireB.stderr})"
    (runWireB.exitCode == 0)
  let ghLogB ← IO.FS.readFile (System.FilePath.mk (ghWire ++ "/invocations.log"))
  requireTrue s!"suite9 gh pr create omitted --draft when draft_pull_requests=false (got {ghLogB})"
    (hasSubstring ghLogB "pr create" && !hasSubstring ghLogB "--draft")
  let prJsonB ← expectObj "suite9 pr_78.json" (← expectJson "suite9 pr_78.json"
    (← IO.FS.readFile (System.FilePath.mk (ghWire ++ "/pr_78.json"))))
  let prBodyB ← expectStrField "suite9 pr_78.json" prJsonB "body"
  requireTrue s!"suite9 PR body published Owner Intent when intent.publish_intent=true (got {prBodyB})"
    (hasSubstring prBodyB "## Intent" && hasSubstring prBodyB intentTokenB)

  IO.println "CliTest Suite 9 (100% GlobalConfig runtime wiring parity & 6 deleted key boundary probes): OK"

def testSuite10PreEntryRemoteContainmentAndMidRunDiagnostics (ce : CliEnv) : IO Unit := do
  let (remoteDir, srcDir, mainSha) ← initTestRepoPair ce.workDir "suite10-preflight-repo" defaultRepoYaml
  let vandvHome := ce.workDir ++ "/suite10-home"
  let coldHome := ce.workDir ++ "/suite10-cold-home"
  let fakeAgyDir := ce.workDir ++ "/suite10-agy"
  let ghStateDir := ce.workDir ++ "/suite10-gh"
  let binDir := ce.workDir ++ "/suite10-bin"
  let extDir := ce.workDir ++ "/suite10-ext-clone"

  let cloneRes ← runProc "git" #["clone", "-q", remoteDir, extDir] none
    #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null")]
  requireTrue s!"suite10 clone extDir ok (stderr={cloneRes.stderr})" (cloneRes.exitCode == 0)
  let _ ← runGitChecked extDir #["config", "user.name", "External Teammate"]
  let _ ← runGitChecked extDir #["config", "user.email", "ext@example.invalid"]
  let _ ← runGitChecked extDir #["config", "commit.gpgsign", "false"]

  let initOut ← runVandv ce #["init", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite10 init exit 0 (stderr={initOut.stderr})" (initOut.exitCode == 0)
  let pathWithGh ← setupFakeHarnessForHome ce vandvHome fakeAgyDir ghStateDir remoteDir binDir "clean-pass"
  let runEnv : Array (String × Option String) :=
    #[("TMPDIR", some ce.cleanDir), ("PATH", some pathWithGh)]

  let _ ← runGitChecked extDir #["checkout", "-q", "-b", "feat/s10-diverged", mainSha]
  writeText (extDir ++ "/src/ext_diverged.txt") "remote_diverged=1\n"
  let _ ← runGitChecked extDir #["add", "-A"]
  let _ ← runGitChecked extDir #["commit", "-q", "-m", "feat: remote diverged commit"]
  let divRemoteSha ← runGitChecked extDir #["rev-parse", "HEAD"]
  let _ ← runGitChecked extDir #["push", "-q", "origin", "feat/s10-diverged"]

  let divSubmittedSha ← checkoutFeatureBranch srcDir "feat/s10-diverged"
    "src/app.txt" "local_diverged=1\n" "feat: local diverged commit"

  let coldDivOut ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s10-diverged",
      "--intent", "Fail fast on pre-diverged remote branch before creating cold VANDV_HOME", "--json"]
    coldHome (some ce.cleanDir) runEnv
  requireTrue s!"suite10 cold pre-diverged run exits 1 (got {coldDivOut.exitCode}, out={coldDivOut.stdout}, err={coldDivOut.stderr})"
    (coldDivOut.exitCode == 1)
  let coldDivEs ← expectObj "suite10 coldDiv" (← expectJson "suite10 coldDiv" coldDivOut.stdout)
  requireTrue "suite10 coldDiv ok=false" (!(← expectBoolField "suite10 coldDiv" coldDivEs "ok"))
  requireTrue "suite10 coldDiv exit_code=1" ((← expectNatField "suite10 coldDiv" coldDivEs "exit_code") == 1)
  let coldDivErr ← expectStrField "suite10 coldDiv" coldDivEs "error"
  requireTrue s!"suite10 coldDiv error names branch/SHAs/recovery (got {coldDivErr})"
    (hasSubstring coldDivErr "branch=feat/s10-diverged" &&
     hasSubstring coldDivErr ("submitted_head=" ++ divSubmittedSha) &&
     hasSubstring coldDivErr ("remote_head=" ++ divRemoteSha) &&
     hasSubstring coldDivErr "merge 'origin/feat/s10-diverged'" &&
     hasSubstring coldDivErr "fresh branch" &&
     hasSubstring coldDivErr "vandv sync")
  requireTrue "suite10 cold pre-diverged refusal created zero VANDV_HOME files" (!(← pathExists coldHome))

  let initDivOut ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s10-diverged",
      "--intent", "Fail fast on pre-diverged remote branch before SQLite run entry", "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite10 initialized pre-diverged run exits 1 (got {initDivOut.exitCode}, out={initDivOut.stdout}, err={initDivOut.stderr})"
    (initDivOut.exitCode == 1)
  let initDivEs ← expectObj "suite10 initDiv" (← expectJson "suite10 initDiv" initDivOut.stdout)
  let initDivErr ← expectStrField "suite10 initDiv" initDivEs "error"
  requireTrue s!"suite10 initDiv error names exact SHAs (got {initDivErr})"
    (hasSubstring initDivErr "branch=feat/s10-diverged" &&
     hasSubstring initDivErr ("submitted_head=" ++ divSubmittedSha) &&
     hasSubstring initDivErr ("remote_head=" ++ divRemoteSha))
  requireTrue "suite10 pre-diverged refusal launched zero agent turns"
    (!(← pathExists (fakeAgyDir ++ "/count_review")))
  let divStOut ← runVandv ce #["status", "--repo", srcDir, "--branch", "feat/s10-diverged", "--json"]
    vandvHome (some ce.cleanDir)
  let divRunEs ← expectObj "suite10 div status.run"
    (← expectField "suite10 div status" (← expectObj "suite10 div status" (← expectJson "suite10 div status" divStOut.stdout)) "run")
  requireTrue "suite10 pre-diverged branch status remains idle with id=null"
    ((← expectStrField "suite10 div status" divRunEs "liveness") == "idle" &&
     (← expectField "suite10 div status" divRunEs "id") == .null)
  let divLogsOut ← runVandv ce #["logs", "--repo", srcDir, "--branch", "feat/s10-diverged", "--json"]
    vandvHome (some ce.cleanDir)
  let divLogsEntries ← expectArrField "suite10 div logs"
    (← expectObj "suite10 div logs" (← expectJson "suite10 div logs" divLogsOut.stdout)) "entries"
  requireTrue "suite10 pre-diverged refusal created zero SQLite journal entries" divLogsEntries.isEmpty

  let _ ← checkoutFeatureBranch srcDir "feat/s10-fresh"
    "src/app.txt" "fresh_s10=1\n" "feat: fresh remote branch passes preflight"
  let runFresh ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s10-fresh",
      "--intent", "Verify fresh non-existent remote branch proceeds cleanly", "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite10 fresh branch exits 0 (got {runFresh.exitCode}, out={runFresh.stdout}, err={runFresh.stderr})"
    (runFresh.exitCode == 0)

  let _ ← checkoutFeatureBranch srcDir "feat/s10-ff"
    "src/app.txt" "ff_v1=1\n" "feat: initial remote commit for fast-forward check"
  let _ ← runGitChecked srcDir #["push", "-q", "origin", "feat/s10-ff"]
  writeText (srcDir ++ "/src/app.txt") "ff_v2=1\n"
  let _ ← runGitChecked srcDir #["add", "-A"]
  let _ ← runGitChecked srcDir #["commit", "-q", "-m", "feat: fast-forward child commit"]
  let runFf ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s10-ff",
      "--intent", "Verify fast-forward ancestor remote branch proceeds cleanly", "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite10 fast-forward branch exits 0 (got {runFf.exitCode}, out={runFf.stdout}, err={runFf.stderr})"
    (runFf.exitCode == 0)

  let _ ← checkoutFeatureBranch srcDir "feat/s10-same-tree"
    "src/app.txt" "same_tree_s10=1\n" "feat: initial commit before identical-tree amend"
  let _ ← runGitChecked srcDir #["push", "-q", "origin", "feat/s10-same-tree"]
  let _ ← runGitChecked srcDir #["commit", "--amend", "-q", "-m", "feat: reworded commit with identical tree"]
  let runTree ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s10-same-tree",
      "--intent", "Verify identical-tree rebased/amended branch proceeds cleanly", "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite10 identical-tree branch exits 0 (got {runTree.exitCode}, out={runTree.stdout}, err={runTree.stderr})"
    (runTree.exitCode == 0)

  let _ ← runGitChecked extDir #["checkout", "-q", "-b", "feat/s10-merged", mainSha]
  writeText (extDir ++ "/docs/s10_merged.md") "already merged into main\n"
  let _ ← runGitChecked extDir #["add", "-A"]
  let _ ← runGitChecked extDir #["commit", "-q", "-m", "feat: prior branch commit merged into main"]
  let _ ← runGitChecked extDir #["push", "-q", "origin", "feat/s10-merged"]
  let _ ← runGitChecked extDir #["checkout", "-q", "main"]
  let _ ← runGitChecked extDir #["merge", "--no-ff", "-q", "-m", "merge feat/s10-merged into main", "feat/s10-merged"]
  let _ ← runGitChecked extDir #["push", "-q", "origin", "main"]
  let _ ← checkoutFeatureBranch srcDir "feat/s10-merged"
    "src/app.txt" "merged_rework_s10=1\n" "feat: local work after prior remote merged into origin/main"
  let runMerged ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s10-merged",
      "--intent", "Verify remote already merged into default branch proceeds cleanly", "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite10 remote-merged-into-main branch exits 0 (got {runMerged.exitCode}, out={runMerged.stdout}, err={runMerged.stderr})"
    (runMerged.exitCode == 0)

  writeText (fakeAgyDir ++ "/scenario") "review-defect-then-clean"
  try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/count_review")) catch _ => pure ()
  let _ ← runGitChecked srcDir #["fetch", "-q", "origin", "main"]
  let originMainSha ← runGitChecked srcDir #["rev-parse", "FETCH_HEAD"]
  let _ ← runGitChecked srcDir #["checkout", "-q", "-b", "feat/s10-parked-div", originMainSha]
  writeText (srcDir ++ "/src/app.txt") "parked_div_s10=1\n"
  let _ ← runGitChecked srcDir #["add", "-A"]
  let _ ← runGitChecked srcDir #["commit", "-q", "-m", "feat: parked branch before remote divergence"]
  let parkDiv ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s10-parked-div",
      "--intent", "Park run to test FailFast exit 11 precedence over pre-entry divergence",
      "--author", "author-s10", "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite10 parked branch exits 10 (got {parkDiv.exitCode}, out={parkDiv.stdout}, err={parkDiv.stderr})"
    (parkDiv.exitCode == 10)
  let _ ← runGitChecked extDir #["checkout", "-q", "-b", "feat/s10-parked-div", originMainSha]
  writeText (extDir ++ "/src/ext_parked_div.txt") "remote_parked_div=1\n"
  let _ ← runGitChecked extDir #["add", "-A"]
  let _ ← runGitChecked extDir #["commit", "-q", "-m", "feat: diverged push while local run parked"]
  let _ ← runGitChecked extDir #["push", "-q", "origin", "feat/s10-parked-div"]
  let contendDiv ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s10-parked-div",
      "--intent", "Contending run on parked diverged branch must preserve FailFast exit 11", "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite10 parked diverged branch preserves FailFast exit 11 (got {contendDiv.exitCode}, out={contendDiv.stdout}, err={contendDiv.stderr})"
    (contendDiv.exitCode == 11)

  writeText (fakeAgyDir ++ "/scenario") "clean-pass"
  try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/review_entered")) catch _ => pure ()
  let _ ← runGitChecked srcDir #["checkout", "-q", "-b", "feat/s10-midrun-div", originMainSha]
  writeText (srcDir ++ "/src/app.txt") "midrun_div_s10=1\n"
  let _ ← runGitChecked srcDir #["add", "-A"]
  let _ ← runGitChecked srcDir #["commit", "-q", "-m", "feat: fresh branch that diverges mid-sweep"]
  let midSubSha ← runGitChecked srcDir #["rev-parse", "HEAD"]
  writeText (fakeAgyDir ++ "/pause_on_review") "1"
  let midChild ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["run", "--repo", srcDir, "--branch", "feat/s10-midrun-div",
                "--intent", "Verify mid-run remote divergence still parks with proposed_head and remote_head SHAs",
                "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := #[("VANDV_HOME", some vandvHome), ("TMPDIR", some ce.cleanDir), ("PATH", some pathWithGh)]
      stdin := .null
      stdout := .piped
      stderr := .piped }
  let midEntered ← waitForFile (fakeAgyDir ++ "/review_entered") 400
  if !midEntered then
    try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/pause_on_review")) catch _ => pure ()
    let o ← midChild.stdout.readToEnd
    let e ← midChild.stderr.readToEnd
    let rc ← midChild.wait
    failTest s!"suite10 mid-run child never reached paused review (rc={rc}, out={o}, err={e})"
  let _ ← runGitChecked extDir #["checkout", "-q", "-b", "feat/s10-midrun-div", originMainSha]
  writeText (extDir ++ "/src/ext_midrun.txt") "midrun_remote_div=1\n"
  let _ ← runGitChecked extDir #["add", "-A"]
  let _ ← runGitChecked extDir #["commit", "-q", "-m", "feat: concurrent mid-run diverged remote push"]
  let midRemSha ← runGitChecked extDir #["rev-parse", "HEAD"]
  let _ ← runGitChecked extDir #["push", "-q", "origin", "feat/s10-midrun-div"]
  let liveContendDiv ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s10-midrun-div",
      "--intent", "Contending run on live working diverged branch must preserve FailFast exit 11", "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite10 live working diverged branch preserves FailFast exit 11 (got {liveContendDiv.exitCode}, out={liveContendDiv.stdout}, err={liveContendDiv.stderr})"
    (liveContendDiv.exitCode == 11)
  try IO.FS.removeFile (System.FilePath.mk (fakeAgyDir ++ "/pause_on_review")) catch _ => pure ()
  let midStdout ← midChild.stdout.readToEnd
  let midStderr ← midChild.stderr.readToEnd
  let midExit ← midChild.wait
  requireTrue s!"suite10 mid-run divergence parks exit 10 (got {midExit}, out={midStdout}, err={midStderr})"
    (midExit == 10)
  let midEs ← expectObj "suite10 midRun" (← expectJson "suite10 midRun" midStdout)
  requireTrue "suite10 midRun outcome=parked" ((← expectStrField "suite10 midRun" midEs "outcome") == "parked")
  let midStEs ← expectObj "suite10 midRun.status" (← expectField "suite10 midRun" midEs "status")
  let midReasons ← expectArrField "suite10 midRun.status" midStEs "parking_reasons"
  let midReasonsStr := renderJson (.arr midReasons)
  requireTrue s!"suite10 midRun parking_reasons report missingContainmentEvidence + SHAs (got {midReasonsStr})"
    (hasSubstring midReasonsStr "pushSafetyBlocked" &&
     hasSubstring midReasonsStr "missingContainmentEvidence" &&
     hasSubstring midReasonsStr ("proposed_head=" ++ midSubSha) &&
     hasSubstring midReasonsStr ("remote_head=" ++ midRemSha))

  IO.println "CliTest Suite 10 (pre-entry remote containment preflight, FailFast exit 11 precedence & mid-run SHA diagnostics): OK"

def testSuite11PRTitleOverrideAndSynthesis (ce : CliEnv) : IO Unit := do
  let (remoteDir, srcDir, _) ← initTestRepoPair ce.workDir "suite11-title" defaultRepoYaml
  let coldHome := ce.workDir ++ "/suite11-cold-home"
  let vandvHome := ce.workDir ++ "/suite11-home"
  let fakeAgyDir := ce.workDir ++ "/suite11-agy"
  let ghStateDir := ce.workDir ++ "/suite11-gh"
  let binDir := ce.workDir ++ "/suite11-bin"

  let helpOut ← runVandv ce #["--help"] coldHome (some ce.cleanDir)
  requireTrue "suite11 --help lists --title <text>"
    (helpOut.exitCode == 0 && hasSubstring helpOut.stdout "[--title <text>]")

  let leakHomeTitle := "fix(cli): path /" ++ "Users" ++ "/alice/work"
  let leakTokTitle := "fix(cli): token " ++ "gh" ++ "p_1234567890abcdef1234567890abcdef1234"
  let leakRunTitle := "fix(cli): internal run-123456"
  for (label, titleArgs, expectedSub) in
      [ ("empty", #["--title", ""], "must not be empty")
      , ("whitespace", #["--title", "   "], "must not be empty")
      , ("multiline", #["--title", "line1\nline2"], "must be single-line")
      , ("control-tab", #["--title", "bad\ttitle"], "control characters")
      , ("duplicate", #["--title", "feat: first", "--title", "feat: second"], "duplicate --title")
      , ("leak-home", #["--title", leakHomeTitle], "machine-local home directory path")
      , ("leak-token", #["--title", leakTokTitle], "credential token pattern")
      , ("leak-run-id", #["--title", leakRunTitle], "internal run-* identifier") ] do
    let badOut ← runVandv ce
      (#["run", "--repo", srcDir, "--intent", "Validate --title refusal"] ++ titleArgs ++ #["--json"])
      coldHome (some ce.cleanDir)
    requireTrue s!"suite11 {label} exits 2 (got {badOut.exitCode}, out={badOut.stdout}, err={badOut.stderr})"
      (badOut.exitCode == 2)
    let badEs ← expectObj s!"suite11 {label}" (← expectJson s!"suite11 {label}" badOut.stdout)
    requireTrue s!"suite11 {label} ok=false" (!(← expectBoolField s!"suite11 {label}" badEs "ok"))
    requireTrue s!"suite11 {label} exit_code=2" ((← expectNatField s!"suite11 {label}" badEs "exit_code") == 2)
    let badErr ← expectStrField s!"suite11 {label}" badEs "error"
    requireTrue s!"suite11 {label} mentions '{expectedSub}' (got {badErr})"
      (hasSubstring badErr expectedSub)
  requireTrue "suite11 invalid/leaky --title created zero cold VANDV_HOME files" (!(← pathExists coldHome))

  let initOut ← runVandv ce #["init", "--repo", srcDir, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite11 init exit 0 (stderr={initOut.stderr})" (initOut.exitCode == 0)
  let pathWithGh ← setupFakeHarnessForHome ce vandvHome fakeAgyDir ghStateDir remoteDir binDir "clean-pass"
  let runEnv : Array (String × Option String) :=
    #[("TMPDIR", some ce.cleanDir), ("PATH", some pathWithGh)]

  let mdIntentFile := ce.workDir ++ "/suite11-md-intent.md"
  writeText mdIntentFile
    "# Markdown Heading That Should Not Become PR Title\n\nDetailed intent description explaining the change.\n"
  let refsIntentFile := ce.workDir ++ "/suite11-refs-intent.md"
  writeText refsIntentFile
    "# Fix PR Title Synthesis for Long Prose Lines Across Gate Runs (Refs #77 and details)\n\nExtra context.\n"

  let _ ← checkoutFeatureBranch srcDir "feat/s11-explicit-title"
    "src/app.txt" "s11_explicit=1\n" "feat(driver): commit subject overridden by --title"
  let runExplicit ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s11-explicit-title",
      "--intent-file", mdIntentFile,
      "--title", "fix(cli): explicit PR title from --title flag",
      "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite11 explicit --title exits 0 (got {runExplicit.exitCode}, out={runExplicit.stdout}, err={runExplicit.stderr})"
    (runExplicit.exitCode == 0)
  let prExplicitEs ← expectObj "suite11 explicit pr_77.json"
    (← expectJson "suite11 explicit pr_77.json" (← IO.FS.readFile (System.FilePath.mk (ghStateDir ++ "/pr_77.json"))))
  let prExplicitTitle ← expectStrField "suite11 explicit pr_77.json" prExplicitEs "title"
  requireTrue s!"suite11 explicit --title published verbatim (got {reprStr prExplicitTitle})"
    (prExplicitTitle == "fix(cli): explicit PR title from --title flag")

  let _ ← checkoutFeatureBranch srcDir "feat/s11-head-cc"
    "src/app.txt" "s11_head_cc=1\n" "fix(driver,cli): synthesize PR title from HEAD subject"
  let runHeadCc ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s11-head-cc",
      "--intent-file", mdIntentFile, "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite11 HEAD CC synthesis exits 0 (got {runHeadCc.exitCode}, out={runHeadCc.stdout}, err={runHeadCc.stderr})"
    (runHeadCc.exitCode == 0)
  let prHeadEs ← expectObj "suite11 head-cc pr_78.json"
    (← expectJson "suite11 head-cc pr_78.json" (← IO.FS.readFile (System.FilePath.mk (ghStateDir ++ "/pr_78.json"))))
  let prHeadTitle ← expectStrField "suite11 head-cc pr_78.json" prHeadEs "title"
  requireTrue s!"suite11 Markdown --intent-file inherits HEAD CC subject (got {reprStr prHeadTitle})"
    (prHeadTitle == "fix(driver,cli): synthesize PR title from HEAD subject")

  let _ ← checkoutFeatureBranch srcDir "feat/s11-fallback-clean"
    "src/app.txt" "s11_fallback=1\n" "WIP non-conventional commit subject"
  let runFallback ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s11-fallback-clean",
      "--intent-file", refsIntentFile, "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite11 sanitized fallback exits 0 (got {runFallback.exitCode}, out={runFallback.stdout}, err={runFallback.stderr})"
    (runFallback.exitCode == 0)
  let prFbEs ← expectObj "suite11 fallback pr_79.json"
    (← expectJson "suite11 fallback pr_79.json" (← IO.FS.readFile (System.FilePath.mk (ghStateDir ++ "/pr_79.json"))))
  let prFbTitle ← expectStrField "suite11 fallback pr_79.json" prFbEs "title"
  requireTrue s!"suite11 non-CC fallback strips # heading and dangling (Refs (got {reprStr prFbTitle})"
    (prFbTitle == "Fix PR Title Synthesis for Long Prose Lines Across Gate Runs")

  writeText (fakeAgyDir ++ "/scenario") "pr-narrative-with-title"
  let _ ← checkoutFeatureBranch srcDir "feat/s11-draft-title"
    "src/app.txt" "s11_draft_title=1\n" "WIP draft title commit"
  let runDraft ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/s11-draft-title",
      "--intent-file", mdIntentFile, "--json"]
    vandvHome (some ce.cleanDir) runEnv
  requireTrue s!"suite11 PRNarrativeDraft.title exits 0 (got {runDraft.exitCode}, out={runDraft.stdout}, err={runDraft.stderr})"
    (runDraft.exitCode == 0)
  let prDraftEs ← expectObj "suite11 draft pr_80.json"
    (← expectJson "suite11 draft pr_80.json" (← IO.FS.readFile (System.FilePath.mk (ghStateDir ++ "/pr_80.json"))))
  let prDraftTitle ← expectStrField "suite11 draft pr_80.json" prDraftEs "title"
  requireTrue s!"suite11 PRNarrativeDraft.title published cleanly (got {reprStr prDraftTitle})"
    (prDraftTitle == "feat(driver): synthesized title from PRNarrativeDraft")

  IO.println "CliTest Suite 11 (--title override, fail-closed hygiene refusal, HEAD CC synthesis & Markdown/Refs fallback): OK"

def testSuite12AuthorResweepEndToEnd (ce : CliEnv) : IO Unit := do
  let yamlZeroAutoFix :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 0\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo CLI_RESWEEP_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remoteRes, srcRes, _) ← initTestRepoPair ce.workDir "suite9-resweep-repo" yamlZeroAutoFix
  let homeRes := ce.workDir ++ "/suite9-resweep-home"
  let agyRes := ce.workDir ++ "/suite9-resweep-agy"
  let ghRes := ce.workDir ++ "/suite9-resweep-gh"
  let binRes := ce.workDir ++ "/suite9-resweep-bin"
  let initRes ← runVandv ce #["init", "--repo", srcRes, "--json"] homeRes (some ce.cleanDir)
  requireTrue s!"suite9 init exit 0 (stderr={initRes.stderr})" (initRes.exitCode == 0)
  let pathRes ← setupFakeHarnessForHome ce homeRes agyRes ghRes remoteRes binRes "review-defect-then-clean"
  let envRes : Array (String × Option String) :=
    #[ ("TMPDIR", some ce.cleanDir), ("PATH", some pathRes) ]

  let h1 ← checkoutFeatureBranch srcRes "feat/cli-resweep" "src/app.txt" "buggy=true\n" "feat: trigger review defect"
  let run1 ← runVandv ce
    #["run", "--repo", srcRes, "--branch", "feat/cli-resweep",
      "--intent", "Fix boundary handling cleanly without fabricating SM1 recurrence",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeRes (some ce.cleanDir) envRes
  requireTrue s!"suite9 run 1 exits 10 parked (got {run1.exitCode}, stdout={run1.stdout}, stderr={run1.stderr})"
    (run1.exitCode == 10)
  let run1Es ← expectObj "suite9 run1" (← expectJson "suite9 run1" run1.stdout)
  let run1Id ← expectStrField "suite9 run1" run1Es "run_id"
  requireTrue "suite9 run 1 outcome is parked" ((← expectStrField "suite9 run1" run1Es "outcome") == "parked")
  let run1StatusEs ← expectObj "suite9 run1.status" (← expectField "suite9 run1" run1Es "status")
  let run1Reasons ← expectArrField "suite9 run1.status" run1StatusEs "parking_reasons"
  requireTrue s!"suite9 run 1 parked on autoFixBudgetExhausted (got {renderJson (.arr run1Reasons)})"
    (hasSubstring (renderJson (.arr run1Reasons)) "autoFixBudgetExhausted")

  let runSame ← runVandv ce
    #["run", "--repo", srcRes, "--branch", "feat/cli-resweep",
      "--intent", "Fix boundary handling cleanly without fabricating SM1 recurrence",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeRes (some ce.cleanDir) envRes
  requireTrue s!"suite9 unchanged HEAD fails closed with exit 11 (got {runSame.exitCode}, stdout={runSame.stdout})"
    (runSame.exitCode == 11 && hasSubstring (runSame.stdout ++ runSame.stderr) "branchHasNonTerminalRun")

  writeText (srcRes ++ "/src/app.txt") "buggy=false\nfixed_by_author=true\n"
  let _ ← runGitChecked srcRes #["add", "-A"]
  let _ ← runGitChecked srcRes #["commit", "-q", "-m", "fix: author fixes review defect locally"]
  let h2 ← runGitChecked srcRes #["rev-parse", "HEAD"]
  requireTrue "suite9 HEAD advanced" (h2 != h1)

  let run2 ← runVandv ce
    #["run", "--repo", srcRes, "--branch", "feat/cli-resweep",
      "--intent", "Fix boundary handling cleanly without fabricating SM1 recurrence",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeRes (some ce.cleanDir) envRes
  requireTrue s!"suite9 run 2 after local fix exits 0 without PTY (got {run2.exitCode}, stdout={run2.stdout}, stderr={run2.stderr})"
    (run2.exitCode == 0)
  let run2Es ← expectObj "suite9 run2" (← expectJson "suite9 run2" run2.stdout)
  requireTrue "suite9 run 2 reused incumbent run_id" ((← expectStrField "suite9 run2" run2Es "run_id") == run1Id)
  requireTrue "suite9 run 2 outcome checks-passed" ((← expectStrField "suite9 run2" run2Es "outcome") == "checks-passed")
  let run2ReceiptEs ← expectObj "suite9 run2.receipt" (← expectField "suite9 run2" run2Es "receipt")
  requireTrue "suite9 run 2 receipt passed at h2 without override"
    ((← expectBoolField "suite9 receipt" run2ReceiptEs "passed") &&
     !(← expectBoolField "suite9 receipt" run2ReceiptEs "passed_with_override") &&
     (← expectStrField "suite9 receipt" run2ReceiptEs "validated_head") == h2)

  let statsOut ← runVandv ce #["stats", "--fv", "--repo", srcRes, "--json"] homeRes (some ce.cleanDir) envRes
  requireTrue s!"suite9 stats --fv exits 0 (stderr={statsOut.stderr})" (statsOut.exitCode == 0)
  let statsEs ← expectObj "suite9 stats" (← expectJson "suite9 stats" statsOut.stdout)
  let lifeEs ← expectObj "suite9 stats.lifetime" (← expectField "suite9 stats" statsEs "lifetime")
  let w7Es ← expectObj "suite9 stats.window_7d" (← expectField "suite9 stats" statsEs "window_7d")
  let w30Es ← expectObj "suite9 stats.window_30d" (← expectField "suite9 stats" statsEs "window_30d")
  requireTrue "suite9 lifetime FV has 1 change, 1 rework round, 1 active deferral, 0 expired"
    ((← expectNatField "suite9 life" lifeEs "total_changes_observed") == 1 &&
     (← expectNatField "suite9 life" lifeEs "total_fix_rework_rounds") == 1 &&
     (← expectNatField "suite9 life" lifeEs "standing_deferred_active_count") == 1 &&
     (← expectNatField "suite9 life" lifeEs "standing_deferred_expired_count") == 0)
  requireTrue "suite9 7d/30d FV windows have 1 change and 1 rework round"
    ((← expectNatField "suite9 w7" w7Es "changes_entered") == 1 &&
     (← expectNatField "suite9 w7" w7Es "fix_rework_rounds") == 1 &&
     (← expectNatField "suite9 w30" w30Es "changes_entered") == 1 &&
     (← expectNatField "suite9 w30" w30Es "fix_rework_rounds") == 1)

  let logsOut ← runVandv ce #["logs", "--repo", srcRes, "--branch", "feat/cli-resweep", "--json"] homeRes (some ce.cleanDir) envRes
  requireTrue s!"suite9 logs exits 0 (stderr={logsOut.stderr})" (logsOut.exitCode == 0)
  requireTrue "suite9 logs records author-resweep journal event"
    (hasSubstring logsOut.stdout "\"kind\":\"author-resweep\"")
  let repoStrRes ← expectStrField "suite9 life" lifeEs "repo"
  let repoObjRes ← match RepoId.parse repoStrRes with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"suite9 repoId parse failed: {reprStr e}")
  let pathsRes ← match VandVShell.Driver.resolveDriverPaths homeRes repoObjRes with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"suite9 resolveDriverPaths failed: {e.describe}")
  let cliArchRefs ← runGitChecked pathsRes.bareGateDir #["for-each-ref", "--format=%(refname) %(objectname)", "refs/vandv/archive/"]
  requireTrue s!"suite9 pre-resweep archive ref points to h1 (refs={cliArchRefs})"
    (hasSubstring cliArchRefs "pre-resweep" && hasSubstring cliArchRefs h1)

  let (remDirty, srcDirty, _) ← initTestRepoPair ce.workDir "suite9-dirty-repo" yamlZeroAutoFix
  let homeDirty := ce.workDir ++ "/suite9-dirty-home"
  let agyDirty := ce.workDir ++ "/suite9-dirty-agy"
  let ghDirty := ce.workDir ++ "/suite9-dirty-gh"
  let binDirty := ce.workDir ++ "/suite9-dirty-bin"
  let initDirty ← runVandv ce #["init", "--repo", srcDirty, "--json"] homeDirty (some ce.cleanDir)
  requireTrue s!"suite9 dirty init exit 0 (stderr={initDirty.stderr})" (initDirty.exitCode == 0)
  let pathDirty ← setupFakeHarnessForHome ce homeDirty agyDirty ghDirty remDirty binDirty "review-defect-then-clean"
  let envDirty : Array (String × Option String) :=
    #[ ("TMPDIR", some ce.cleanDir), ("PATH", some pathDirty) ]
  let hd1 ← checkoutFeatureBranch srcDirty "feat/cli-dirty" "src/app.txt" "cli_dirty=true\n" "feat: trigger dirty wt test"
  let dr1 ← runVandv ce
    #["run", "--repo", srcDirty, "--branch", "feat/cli-dirty",
      "--intent", "Verify CLI author re-sweep refuses dirty pipeline worktree without clobbering",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeDirty (some ce.cleanDir) envDirty
  requireTrue s!"suite9 dirty run 1 exits 10 (got {dr1.exitCode})" (dr1.exitCode == 10)
  let dr1Es ← expectObj "suite9 dirty run1" (← expectJson "suite9 dirty run1" dr1.stdout)
  let dr1WtDir ← expectStrField "suite9 dirty run1" dr1Es "worktree_dir"
  writeText (dr1WtDir ++ "/cli_uncommitted.txt") "keep-this-file\n"
  writeText (srcDirty ++ "/src/app.txt") "cli_dirty=false\n"
  let _ ← runGitChecked srcDirty #["add", "-A"]
  let _ ← runGitChecked srcDirty #["commit", "-q", "-m", "fix: local commit with dirty pipeline wt"]
  let drConf ← runVandv ce
    #["run", "--repo", srcDirty, "--branch", "feat/cli-dirty",
      "--intent", "Verify CLI authorFixerConflict rejects before touching worktree",
      "--owner", "owner-alice", "--author", "vandv-checker", "--json"]
    homeDirty (some ce.cleanDir) envDirty
  requireTrue s!"suite9 actor conflict fails closed (got {drConf.exitCode}, out={drConf.stdout}, err={drConf.stderr})"
    (drConf.exitCode != 0 && hasSubstring (drConf.stdout ++ drConf.stderr) "authorFixerConflict")
  requireTrue "suite9 actor conflict left worktree HEAD untouched at hd1"
    ((← runGitChecked dr1WtDir #["rev-parse", "HEAD"]) == hd1)
  let dr2 ← runVandv ce
    #["run", "--repo", srcDirty, "--branch", "feat/cli-dirty",
      "--intent", "Verify CLI author re-sweep refuses dirty pipeline worktree without clobbering",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeDirty (some ce.cleanDir) envDirty
  requireTrue s!"suite9 dirty run 2 exits 10 with pushSafetyBlocked (got {dr2.exitCode}, out={dr2.stdout})"
    (dr2.exitCode == 10 && hasSubstring dr2.stdout "pushSafetyBlocked")
  requireTrue "suite9 dirty untracked file survived untouched on disk"
    ((← IO.FS.readFile (System.FilePath.mk (dr1WtDir ++ "/cli_uncommitted.txt"))) == "keep-this-file\n")
  requireTrue "suite9 dirty worktree HEAD stayed at hd1"
    ((← runGitChecked dr1WtDir #["rev-parse", "HEAD"]) == hd1)

  writeText (agyRes ++ "/scenario") "repeat-defect-expire"
  try IO.FS.removeFile (System.FilePath.mk (agyRes ++ "/count_review")) catch _ => pure ()
  let _ ← checkoutFeatureBranch srcRes "feat/cli-expired" "src/app.txt" "recur_bug=true\n" "feat: trigger deferredExpired"
  let exp1 ← runVandv ce
    #["run", "--repo", srcRes, "--branch", "feat/cli-expired",
      "--intent", "Verify deferredExpired stays fail-closed on author re-sweep",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeRes (some ce.cleanDir) envRes
  requireTrue s!"suite9 deferredExpired run 1 exits 10 with deferredExpired (got {exp1.exitCode}, stdout={exp1.stdout})"
    (exp1.exitCode == 10 && hasSubstring exp1.stdout "deferredExpired")
  writeText (srcRes ++ "/src/app.txt") "recur_bug=false\n"
  let _ ← runGitChecked srcRes #["add", "-A"]
  let _ ← runGitChecked srcRes #["commit", "-q", "-m", "fix: commit on deferredExpired branch"]
  let exp2 ← runVandv ce
    #["run", "--repo", srcRes, "--branch", "feat/cli-expired",
      "--intent", "Verify deferredExpired stays fail-closed on author re-sweep",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeRes (some ce.cleanDir) envRes
  requireTrue s!"suite9 deferredExpired refuses author resweep with exit 11 (got {exp2.exitCode}, stdout={exp2.stdout})"
    (exp2.exitCode == 11 && hasSubstring (exp2.stdout ++ exp2.stderr) "branchHasNonTerminalRun")

  let (remExt, srcExt, _) ← initTestRepoPair ce.workDir "suite9-external-repo" defaultRepoYaml
  let homeExt := ce.workDir ++ "/suite9-external-home"
  let agyExt := ce.workDir ++ "/suite9-external-agy"
  let ghExt := ce.workDir ++ "/suite9-external-gh"
  let binExt := ce.workDir ++ "/suite9-external-bin"
  let initExt ← runVandv ce #["init", "--repo", srcExt, "--json"] homeExt (some ce.cleanDir)
  requireTrue s!"suite9 external init exit 0 (stderr={initExt.stderr})" (initExt.exitCode == 0)
  let pathExt ← setupFakeHarnessForHome ce homeExt agyExt ghExt remExt binExt "review-defect-then-clean"
  let envExt : Array (String × Option String) :=
    #[ ("TMPDIR", some ce.cleanDir), ("PATH", some pathExt) ]
  let _ ← checkoutFeatureBranch srcExt "feat/cli-ext" "src/app.txt" "ext_bug=true\n" "feat: trigger externalFixRequired"
  let ext1 ← runVandv ce
    #["run", "--repo", srcExt, "--branch", "feat/cli-ext",
      "--intent", "Verify externalFixRequired refuses non-owner author re-sweep",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeExt (some ce.cleanDir) envExt
  requireTrue s!"suite9 externalFixRequired run 1 exits 10 with externalFixRequired (got {ext1.exitCode}, stdout={ext1.stdout})"
    (ext1.exitCode == 10 && hasSubstring ext1.stdout "externalFixRequired")
  writeText (srcExt ++ "/src/app.txt") "ext_bug=false\n"
  let _ ← runGitChecked srcExt #["add", "-A"]
  let _ ← runGitChecked srcExt #["commit", "-q", "-m", "fix: commit on externalFixRequired branch"]
  let ext2 ← runVandv ce
    #["run", "--repo", srcExt, "--branch", "feat/cli-ext",
      "--intent", "Verify externalFixRequired refuses non-owner author re-sweep",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeExt (some ce.cleanDir) envExt
  requireTrue s!"suite9 externalFixRequired refuses author resweep with exit 11 (got {ext2.exitCode}, stdout={ext2.stdout})"
    (ext2.exitCode == 11 && hasSubstring (ext2.stdout ++ ext2.stderr) "branchHasNonTerminalRun")

  let (remReb, srcReb, _) ← initTestRepoPair ce.workDir "suite10-rebase-resweep-repo" yamlZeroAutoFix
  let homeReb := ce.workDir ++ "/suite10-rebase-home"
  let agyReb := ce.workDir ++ "/suite10-rebase-agy"
  let ghReb := ce.workDir ++ "/suite10-rebase-gh"
  let binReb := ce.workDir ++ "/suite10-rebase-bin"
  let initReb ← runVandv ce #["init", "--repo", srcReb, "--json"] homeReb (some ce.cleanDir)
  requireTrue s!"suite10 rebase init exit 0 (stderr={initReb.stderr})" (initReb.exitCode == 0)
  let pathReb ← setupFakeHarnessForHome ce homeReb agyReb ghReb remReb binReb "review-defect-then-clean"
  let envReb : Array (String × Option String) :=
    #[ ("TMPDIR", some ce.cleanDir), ("PATH", some pathReb) ]
  let hReb1 ← checkoutFeatureBranch srcReb "feat/cli-reb-resweep" "src/app.txt" "reb_bug=true\n" "feat: initial H1 before main advances"
  let _ ← runGitChecked srcReb #["checkout", "-q", "main"]
  writeText (srcReb ++ "/upstream_cli_m2.txt") "cli_m2=true\n"
  let _ ← runGitChecked srcReb #["add", "-A"]
  let _ ← runGitChecked srcReb #["commit", "-q", "-m", "chore: advance main M2"]
  let _ ← runGitChecked srcReb #["push", "-q", "origin", "main"]
  let _ ← runGitChecked srcReb #["checkout", "-q", "feat/cli-reb-resweep"]
  let rebRun1 ← runVandv ce
    #["run", "--repo", srcReb, "--branch", "feat/cli-reb-resweep",
      "--intent", "Verify unchanged local HEAD fails closed after sweepRebase and pushed H2 publishes after rebase",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeReb (some ce.cleanDir) envReb
  requireTrue s!"suite10 rebase run 1 exits 10 (got {rebRun1.exitCode}, out={rebRun1.stdout}, err={rebRun1.stderr})"
    (rebRun1.exitCode == 10)
  let rebSame ← runVandv ce
    #["run", "--repo", srcReb, "--branch", "feat/cli-reb-resweep",
      "--intent", "Verify unchanged local HEAD fails closed after sweepRebase and pushed H2 publishes after rebase",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeReb (some ce.cleanDir) envReb
  requireTrue s!"suite10 unchanged local HEAD after rebase exits 11 (got {rebSame.exitCode}, out={rebSame.stdout})"
    (rebSame.exitCode == 11 && hasSubstring (rebSame.stdout ++ rebSame.stderr) "branchHasNonTerminalRun")
  writeText (srcReb ++ "/src/app.txt") "reb_bug=false\n"
  let _ ← runGitChecked srcReb #["add", "-A"]
  let _ ← runGitChecked srcReb #["commit", "-q", "-m", "fix: author resweep H2 pushed before M3"]
  let hReb2 ← runGitChecked srcReb #["rev-parse", "HEAD"]
  requireTrue "suite10 rebase hReb2 != hReb1" (hReb2 != hReb1)
  let _ ← runGitChecked srcReb #["push", "-q", "origin", "feat/cli-reb-resweep"]
  let _ ← runGitChecked srcReb #["checkout", "-q", "main"]
  writeText (srcReb ++ "/upstream_cli_m3.txt") "cli_m3=true\n"
  let _ ← runGitChecked srcReb #["add", "-A"]
  let _ ← runGitChecked srcReb #["commit", "-q", "-m", "chore: advance main M3"]
  let _ ← runGitChecked srcReb #["push", "-q", "origin", "main"]
  let _ ← runGitChecked srcReb #["checkout", "-q", "feat/cli-reb-resweep"]
  let rebRun2 ← runVandv ce
    #["run", "--repo", srcReb, "--branch", "feat/cli-reb-resweep",
      "--intent", "Verify unchanged local HEAD fails closed after sweepRebase and pushed H2 publishes after rebase",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeReb (some ce.cleanDir) envReb
  requireTrue s!"suite10 pushed resweep H2 rebased onto M3 exits 0 (got {rebRun2.exitCode}, out={rebRun2.stdout}, err={rebRun2.stderr})"
    (rebRun2.exitCode == 0)
  let rebRun2Es ← expectObj "suite10 rebRun2" (← expectJson "suite10 rebRun2" rebRun2.stdout)
  let rebReceiptEs ← expectObj "suite10 rebRun2.receipt" (← expectField "suite10 rebRun2" rebRun2Es "receipt")
  let rebValHead ← expectStrField "suite10 rebRun2.receipt" rebReceiptEs "validated_head"
  requireTrue "suite10 rebRun2 passed with rebased validated_head != hReb2"
    ((← expectBoolField "suite10 rebRun2.receipt" rebReceiptEs "passed") && rebValHead != hReb2)

  IO.println "CliTest Suite 12 (author re-sweep end-to-end, FV metrics & reserved-pause fail-closed): OK"

def assertStatusAllEntryShape
    (label : String)
    (entryVal : JsonValue) : IO (List (String × JsonValue)) := do
  let es ← expectObj label entryVal
  let _ ← expectStrField label es "repo"
  let _ ← expectStrField label es "run_id"
  let _ ← expectField label es "branch"
  let _ ← expectField label es "changeset_id"
  let st ← expectStrField label es "status"
  let lv ← expectStrField label es "liveness"
  requireTrue s!"{label} status==liveness and non-terminal (got {st}/{lv})"
    (st == lv && (st == "working" || st == "parked" || st == "dead"))
  let _ ← expectBoolField label es "parked"
  let _ ← expectBoolField label es "awaiting_agent"
  let _ ← expectBoolField label es "has_gate"
  let ls ← expectStrField label es "lock_state"
  requireTrue s!"{label} lock_state valid (got {ls})"
    (ls == "missing" || ls == "held" || ls == "unlocked")
  let _ ← expectBoolField label es "reprobed"
  let _ ← expectArrField label es "active_steps"
  let _ ← expectArrField label es "pending_recheck"
  let _ ← expectNatField label es "open_defect_count"
  let _ ← expectBoolField label es "passed_with_override"
  let _ ← expectField label es "awaiting_effect_key"
  let _ ← expectArrField label es "parking_reasons"
  let ownVal ← expectField label es "ownership"
  match ownVal with
  | .null => pure ()
  | other =>
    let ownEs ← expectObj s!"{label}.ownership" other
    let owners ← expectArrField s!"{label}.ownership" ownEs "owners"
    requireTrue s!"{label}.ownership.owners non-empty" (!owners.isEmpty)
    let _ ← expectBoolField s!"{label}.ownership" ownEs "human_only_governance"
  return es

def testSuite13StatusAllNonTerminal (ce : CliEnv) : IO Unit := do
  let (remoteA, srcA, _) ← initTestRepoPair ce.workDir "suite13-repo-a" defaultRepoYaml
  let (remoteB, srcB, _) ← initTestRepoPair ce.workDir "suite13-repo-b" defaultRepoYaml
  let vandvHome := ce.workDir ++ "/suite13-home"
  let agyA := ce.workDir ++ "/suite13-agy-a"
  let ghA := ce.workDir ++ "/suite13-gh-a"
  let binA := ce.workDir ++ "/suite13-bin-a"
  let agyB := ce.workDir ++ "/suite13-agy-b"
  let ghB := ce.workDir ++ "/suite13-gh-b"
  let binB := ce.workDir ++ "/suite13-bin-b"

  let initA ← runVandv ce #["init", "--repo", srcA, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite13 init repoA exit 0 (stderr={initA.stderr})" (initA.exitCode == 0)
  let initB ← runVandv ce #["init", "--repo", srcB, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite13 init repoB exit 0 (stderr={initB.stderr})" (initB.exitCode == 0)
  let ctxA ← expectCliOk "suite13 ctxA" (← VandVCLI.Context.resolveRepoContextFast srcA "origin")
  let ctxB ← expectCliOk "suite13 ctxB" (← VandVCLI.Context.resolveRepoContextFast srcB "origin")
  requireTrue "suite13 repoA != repoB" (ctxA.repoId != ctxB.repoId)

  let noDbRepoOut ← runVandv ce #["status", "--all", "--repo", srcA, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite13 status --all without DB exits 0 (stderr={noDbRepoOut.stderr})" (noDbRepoOut.exitCode == 0)
  let noDbRepoEs ← expectObj "suite13 noDbRepo" (← expectJson "suite13 noDbRepo" noDbRepoOut.stdout)
  requireTrue "suite13 noDbRepo repo matches repoA" ((← expectStrField "suite13 noDbRepo" noDbRepoEs "repo") == ctxA.repoId.value)
  requireTrue "suite13 noDbRepo cold_missing_home=false" (!(← expectBoolField "suite13 noDbRepo" noDbRepoEs "cold_missing_home"))
  requireTrue "suite13 noDbRepo runs empty" ((← expectArrField "suite13 noDbRepo" noDbRepoEs "runs").isEmpty)
  requireTrue "suite13 status --all did not create state.sqlite3"
    (!(← pathExists (vandvHome ++ "/state.sqlite3")))

  let pathA ← setupFakeHarnessForHome ce vandvHome agyA ghA remoteA binA "clean-pass"
  let envA : Array (String × Option String) := #[("TMPDIR", some ce.cleanDir), ("PATH", some pathA)]

  let _ ← checkoutFeatureBranch srcA "feat/s13-terminal" "src/app.txt" "s13_term=1\n" "feat: terminal run excluded from status --all"
  let termRun ← runVandv ce
    #["run", "--repo", srcA, "--branch", "feat/s13-terminal",
      "--intent", "Complete clean pass so terminal runs are excluded by status --all",
      "--author", "author-carol", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) envA
  requireTrue s!"suite13 terminal run exits 0 (got {termRun.exitCode}, out={termRun.stdout}, err={termRun.stderr})"
    (termRun.exitCode == 0)

  let allTermRepoOut ← runVandv ce #["status", "--all", "--repo", srcA, "--json"] vandvHome (some ce.cleanDir)
  requireTrue "suite13 all-terminal single-repo status --all exits 0" (allTermRepoOut.exitCode == 0)
  let allTermRepoEs ← expectObj "suite13 allTermRepo" (← expectJson "suite13 allTermRepo" allTermRepoOut.stdout)
  requireTrue "suite13 all-terminal single-repo returns empty runs"
    ((← expectArrField "suite13 allTermRepo" allTermRepoEs "runs").isEmpty)
  let allTermGlobalOut ← runVandv ce #["status", "--all", "--json"] vandvHome (some ce.cleanDir)
  requireTrue "suite13 all-terminal multi-repo status --all exits 0" (allTermGlobalOut.exitCode == 0)
  let allTermGlobalEs ← expectObj "suite13 allTermGlobal" (← expectJson "suite13 allTermGlobal" allTermGlobalOut.stdout)
  requireTrue "suite13 all-terminal multi-repo repo=null and runs empty"
    ((← expectField "suite13 allTermGlobal" allTermGlobalEs "repo") == .null &&
     (← expectArrField "suite13 allTermGlobal" allTermGlobalEs "runs").isEmpty)

  writeText (agyA ++ "/scenario") "review-defect-then-clean"
  try IO.FS.removeFile (System.FilePath.mk (agyA ++ "/count_review")) catch _ => pure ()
  let _ ← checkoutFeatureBranch srcA "feat/s13-parked" "src/app.txt" "s13_parked=1\n" "feat: parked run for status --all"
  let parkA ← runVandv ce
    #["run", "--repo", srcA, "--branch", "feat/s13-parked",
      "--intent", "Park a run on repo A for status --all coverage",
      "--author", "author-carol", "--owner", "owner-alice", "--json"]
    vandvHome (some ce.cleanDir) envA
  requireTrue s!"suite13 repoA parked run exits 10 (got {parkA.exitCode}, out={parkA.stdout}, err={parkA.stderr})"
    (parkA.exitCode == 10)
  let parkARunId ← expectStrField "suite13 parkA" (← expectObj "suite13 parkA" (← expectJson "suite13 parkA" parkA.stdout)) "run_id"

  writeText (agyA ++ "/scenario") "clean-pass"
  try IO.FS.removeFile (System.FilePath.mk (agyA ++ "/count_review")) catch _ => pure ()
  try IO.FS.removeFile (System.FilePath.mk (agyA ++ "/review_entered")) catch _ => pure ()
  let _ ← checkoutFeatureBranch srcA "feat/s13-dead" "src/app.txt" "s13_dead=1\n" "feat: crashed dead run for status --all"
  writeText (agyA ++ "/pause_on_review") "1"
  let deadChild ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["run", "--repo", srcA, "--branch", "feat/s13-dead",
                "--intent", "Crash mid-review to test dead detection in status --all",
                "--author", "author-carol", "--owner", "owner-alice", "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := #[("VANDV_HOME", some vandvHome), ("TMPDIR", some ce.cleanDir), ("PATH", some pathA)]
      stdin := .null
      stdout := .piped
      stderr := .piped }
  let deadEntered ← waitForFile (agyA ++ "/review_entered") 400
  if !deadEntered then
    try IO.FS.removeFile (System.FilePath.mk (agyA ++ "/pause_on_review")) catch _ => pure ()
    let _ ← deadChild.kill
    let _ ← deadChild.wait
    failTest "suite13 deadChild never reached review_entered"
  deadChild.kill
  let _ ← deadChild.wait
  try IO.FS.removeFile (System.FilePath.mk (agyA ++ "/pause_on_review")) catch _ => pure ()

  let _ ← seedMultiOwnerSnapshot vandvHome ctxB.repoId ["repo-owner", "owner-alice"] true
  let pathB ← setupFakeHarnessForHome ce vandvHome agyB ghB remoteB binB "review-defect-then-clean"
  let envB : Array (String × Option String) := #[("TMPDIR", some ce.cleanDir), ("PATH", some pathB)]
  let _ ← checkoutFeatureBranch srcB "feat/s13-b-parked" "src/app.txt" "s13_b_parked=1\n" "feat: repoB human-only parked run"
  let parkB ← runVandv ce
    #["run", "--repo", srcB, "--branch", "feat/s13-b-parked",
      "--intent", "Park run on repo B under human-only governance",
      "--author", "author-carol", "--json"]
    vandvHome (some ce.cleanDir) envB
  requireTrue s!"suite13 repoB parked run exits 10 (got {parkB.exitCode}, out={parkB.stdout}, err={parkB.stderr})"
    (parkB.exitCode == 10)
  let parkBRunId ← expectStrField "suite13 parkB" (← expectObj "suite13 parkB" (← expectJson "suite13 parkB" parkB.stdout)) "run_id"

  let pathA2 ← setupFakeHarnessForHome ce vandvHome agyA ghA remoteA binA "clean-pass"
  try IO.FS.removeFile (System.FilePath.mk (agyA ++ "/review_entered")) catch _ => pure ()
  let _ ← checkoutFeatureBranch srcA "feat/s13-working" "src/app.txt" "s13_working=1\n" "feat: live working run for status --all"
  writeText (agyA ++ "/pause_on_review") "1"
  let workChild ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["run", "--repo", srcA, "--branch", "feat/s13-working",
                "--intent", "Hold live working run during status --all probe",
                "--author", "author-carol", "--owner", "owner-alice", "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := #[("VANDV_HOME", some vandvHome), ("TMPDIR", some ce.cleanDir), ("PATH", some pathA2)]
      stdin := .null
      stdout := .piped
      stderr := .piped }
  let workEntered ← waitForFile (agyA ++ "/review_entered") 400
  if !workEntered then
    try IO.FS.removeFile (System.FilePath.mk (agyA ++ "/pause_on_review")) catch _ => pure ()
    let _ ← workChild.kill
    let _ ← workChild.wait
    failTest "suite13 workChild never reached review_entered"

  let repoAAllOut ← runVandv ce #["status", "--all", "--repo", srcA, "--json"] vandvHome (some ce.cleanDir)
  let multiAllOut ← runVandv ce #["status", "--all", "--json"] vandvHome (some ce.cleanDir)
  let cwdBAllOut ← runVandv ce #["status", "--all", "--json"] vandvHome (some srcB)
  let multiToonOut ← runVandv ce #["status", "--all"] vandvHome (some ce.cleanDir)

  try IO.FS.removeFile (System.FilePath.mk (agyA ++ "/pause_on_review")) catch _ => pure ()
  let workStdout ← workChild.stdout.readToEnd
  let workStderr ← workChild.stderr.readToEnd
  let workExit ← workChild.wait
  requireTrue s!"suite13 workChild finished exit 0 (got {workExit}, out={workStdout}, err={workStderr})"
    (workExit == 0)

  requireTrue s!"suite13 repoA status --all exits 0 (stderr={repoAAllOut.stderr})" (repoAAllOut.exitCode == 0)
  let repoAAllEs ← expectObj "suite13 repoAAll" (← expectJson "suite13 repoAAll" repoAAllOut.stdout)
  requireTrue "suite13 repoAAll repo matches repoA"
    ((← expectStrField "suite13 repoAAll" repoAAllEs "repo") == ctxA.repoId.value)
  requireTrue "suite13 repoAAll cold_missing_home=false"
    (!(← expectBoolField "suite13 repoAAll" repoAAllEs "cold_missing_home"))
  let repoARuns ← expectArrField "suite13 repoAAll" repoAAllEs "runs"
  requireTrue s!"suite13 repoAAll returns 3 non-terminal runs (got {repoARuns.length}: {repoAAllOut.stdout})"
    (repoARuns.length == 3)
  let mut deadRunIdStr := ""
  let mut repoABranches : List String := []
  for (rv, idx) in repoARuns.zipIdx do
    let res ← assertStatusAllEntryShape s!"suite13 repoA.runs[{idx}]" rv
    let br ← expectStrField s!"suite13 repoA.runs[{idx}]" res "branch"
    repoABranches := repoABranches ++ [br]
    let st ← expectStrField s!"suite13 repoA.runs[{idx}]" res "status"
    let ls ← expectStrField s!"suite13 repoA.runs[{idx}]" res "lock_state"
    let pk ← expectBoolField s!"suite13 repoA.runs[{idx}]" res "parked"
    let aw ← expectBoolField s!"suite13 repoA.runs[{idx}]" res "awaiting_agent"
    let ownEs ← expectObj s!"suite13 repoA.runs[{idx}].ownership" (← expectField s!"suite13 repoA.runs[{idx}]" res "ownership")
    requireTrue s!"suite13 repoA.runs[{idx}] ownership.owners==[owner-alice]"
      ((← expectArrField "own" ownEs "owners") == [.str "owner-alice"])
    requireTrue s!"suite13 repoA.runs[{idx}] human_only_governance==false"
      (!(← expectBoolField "own" ownEs "human_only_governance"))
    if br == "feat/s13-dead" then
      deadRunIdStr ← expectStrField "dead" res "run_id"
      requireTrue "suite13 dead entry status=dead, lock_state=unlocked, parked=false, awaiting_agent=false"
        (st == "dead" && ls == "unlocked" && !pk && !aw)
    else if br == "feat/s13-parked" then
      requireTrue "suite13 parked entry run_id, status=parked, lock_state=unlocked, parked=true, reasons non-empty"
        ((← expectStrField "parked" res "run_id") == parkARunId &&
         st == "parked" && ls == "unlocked" && pk && !aw &&
         !(← expectArrField "parked" res "parking_reasons").isEmpty)
    else if br == "feat/s13-working" then
      let steps ← expectArrField "working" res "active_steps"
      requireTrue "suite13 working entry status=working, lock_state=held, awaiting_agent=true, 1 active step"
        (st == "working" && ls == "held" && !pk && aw && steps.length == 1)
    else
      failTest s!"suite13 unexpected branch '{br}' in repoA status --all"
  requireTrue "suite13 deadRunIdStr populated" (!deadRunIdStr.isEmpty)
  requireTrue s!"suite13 repoA branches deterministically sorted (got {reprStr repoABranches})"
    (repoABranches == ["feat/s13-dead", "feat/s13-parked", "feat/s13-working"])

  requireTrue s!"suite13 multi-repo status --all exits 0 (stderr={multiAllOut.stderr})" (multiAllOut.exitCode == 0)
  let multiAllEs ← expectObj "suite13 multiAll" (← expectJson "suite13 multiAll" multiAllOut.stdout)
  requireTrue "suite13 multiAll repo=null" ((← expectField "suite13 multiAll" multiAllEs "repo") == .null)
  let multiRuns ← expectArrField "suite13 multiAll" multiAllEs "runs"
  requireTrue s!"suite13 multiAll returns 4 non-terminal runs across 2 repos (got {multiRuns.length})"
    (multiRuns.length == 4)
  let mut sawRepoB := false
  for (rv, idx) in multiRuns.zipIdx do
    let res ← assertStatusAllEntryShape s!"suite13 multi.runs[{idx}]" rv
    let rRepo ← expectStrField "multi" res "repo"
    let ownEs ← expectObj "multi.own" (← expectField "multi" res "ownership")
    if rRepo == ctxB.repoId.value then
      sawRepoB := true
      requireTrue "suite13 multi repoB entry matches parked run and human_only=true ownership"
        ((← expectStrField "multi.b" res "run_id") == parkBRunId &&
         (← expectStrField "multi.b" res "branch") == "feat/s13-b-parked" &&
         (← expectStrField "multi.b" res "status") == "parked" &&
         (← expectArrField "multi.b.own" ownEs "owners") == [.str "repo-owner", .str "owner-alice"] &&
         (← expectBoolField "multi.b.own" ownEs "human_only_governance"))
    else
      requireTrue s!"suite13 multi repoA entry repo matches (got {rRepo})" (rRepo == ctxA.repoId.value)
      requireTrue "suite13 multi repoA ownership human_only=false"
        ((← expectArrField "multi.a.own" ownEs "owners") == [.str "owner-alice"] &&
         !(← expectBoolField "multi.a.own" ownEs "human_only_governance"))
  requireTrue "suite13 multiAll included repoB entry" sawRepoB

  requireTrue s!"suite13 cwd=srcB status --all exits 0 (stderr={cwdBAllOut.stderr})" (cwdBAllOut.exitCode == 0)
  let cwdBAllEs ← expectObj "suite13 cwdBAll" (← expectJson "suite13 cwdBAll" cwdBAllOut.stdout)
  requireTrue "suite13 cwdBAll scoped to repoB" ((← expectStrField "suite13 cwdBAll" cwdBAllEs "repo") == ctxB.repoId.value)
  requireTrue "suite13 cwdBAll returns exactly 1 run" ((← expectArrField "suite13 cwdBAll" cwdBAllEs "runs").length == 1)

  requireTrue s!"suite13 multi-repo TOON exit 0 (out={multiToonOut.stdout})"
    (multiToonOut.exitCode == 0 &&
     !(trimStr multiToonOut.stdout).startsWith "{" &&
     hasSubstring multiToonOut.stdout "repo: null" &&
     hasSubstring multiToonOut.stdout "runs[4]:" &&
     hasSubstring multiToonOut.stdout "status: working" &&
     hasSubstring multiToonOut.stdout "status: parked" &&
     hasSubstring multiToonOut.stdout "status: dead" &&
     hasSubstring multiToonOut.stdout "owners[2]: repo-owner,owner-alice" &&
     hasSubstring multiToonOut.stdout "human_only_governance: true" &&
     hasSubstring multiToonOut.stdout "human_only_governance: false")

  let postWorkAOut ← runVandv ce #["status", "--all", "--repo", srcA, "--json"] vandvHome (some ce.cleanDir)
  requireTrue "suite13 post-completion status --all exits 0" (postWorkAOut.exitCode == 0)
  let postWorkARuns ← expectArrField "suite13 postWorkA"
    (← expectObj "suite13 postWorkA" (← expectJson "suite13 postWorkA" postWorkAOut.stdout)) "runs"
  requireTrue s!"suite13 completed working run excluded from status --all (got {postWorkARuns.length})"
    (postWorkARuns.length == 2)

  let deadRid ← expectCliOk "suite13 parse deadRunIdStr" (RunId.parse deadRunIdStr)
  let deadLockName ← expectCliOk "suite13 deadLockFileName" (VandVShell.Locks.runLockFileName ctxA.repoId deadRid)
  let deadLockPath := vandvHome ++ "/locks/" ++ deadLockName
  IO.FS.removeFile (System.FilePath.mk deadLockPath)
  let missingLockAllOut ← runVandv ce #["status", "--all", "--repo", srcA, "--json"] vandvHome (some ce.cleanDir)
  requireTrue s!"suite13 missing-lock status --all exits 0 (stderr={missingLockAllOut.stderr})"
    (missingLockAllOut.exitCode == 0)
  let missingLockRuns ← expectArrField "suite13 missingLockAll"
    (← expectObj "suite13 missingLockAll" (← expectJson "suite13 missingLockAll" missingLockAllOut.stdout)) "runs"
  let deadMissingEntry ← match missingLockRuns.find? fun rv =>
      match rv.asObject? with
      | some es => jsonFindEntry es "branch" == some (.str "feat/s13-dead")
      | none => false with
    | some v => expectObj "suite13 deadMissingEntry" v
    | none => failTest "suite13 deadMissingEntry not found"
  requireTrue "suite13 missing-lock dead run reports status=dead, lock_state=missing, reprobed=true"
    ((← expectStrField "deadMissing" deadMissingEntry "status") == "dead" &&
     (← expectStrField "deadMissing" deadMissingEntry "liveness") == "dead" &&
     (← expectStrField "deadMissing" deadMissingEntry "lock_state") == "missing" &&
     (← expectBoolField "deadMissing" deadMissingEntry "reprobed"))
  requireTrue "suite13 missing-lock status --all created 0 lock files" (!(← pathExists deadLockPath))

  let corruptSnapHome := ce.workDir ++ "/suite13-corrupt-snap-home"
  let cpSnap ← runProc "cp" #["-pR", vandvHome, corruptSnapHome]
  requireTrue s!"suite13 copy corruptSnapHome ok (exit={cpSnap.exitCode})" (cpSnap.exitCode == 0)
  let csStore ← expectCliOk "suite13 open corruptSnapHome"
    (← VandVShell.Store.openReadWrite corruptSnapHome VandVShell.Store.defaultDbFileName {})
  try
    let _ ← expectCliOk "suite13 corrupt repoB snapshot_json"
      (← VandVShell.Store.execSql csStore.db
        "UPDATE snapshots SET snapshot_json = ?1 WHERE repo = ?2"
        #[.text "{corrupt", .text ctxB.repoId.value])
  finally
    let _ ← csStore.close
  let corruptSingleOut ← runVandv ce #["status", "--all", "--repo", srcB, "--json"] corruptSnapHome (some ce.cleanDir)
  requireTrue s!"suite13 single-repo status --all exits 1 on corrupt snapshot (got {corruptSingleOut.exitCode})"
    (corruptSingleOut.exitCode == 1)
  let corruptSingleEs ← expectObj "suite13 corruptSingle" (← expectJson "suite13 corruptSingle" corruptSingleOut.stdout)
  requireTrue "suite13 single-repo corrupt snapshot JSON error reports codec failure"
    (!(← expectBoolField "corruptSingle" corruptSingleEs "ok") &&
     (← expectNatField "corruptSingle" corruptSingleEs "exit_code") == 1 &&
     hasSubstring (← expectStrField "corruptSingle" corruptSingleEs "error") "failed reading persisted ownership" &&
     hasSubstring (← expectStrField "corruptSingle" corruptSingleEs "error") "codec")
  let corruptMultiOut ← runVandv ce #["status", "--all", "--json"] corruptSnapHome (some ce.cleanDir)
  requireTrue s!"suite13 multi-repo status --all exits 1 on corrupt snapshot (got {corruptMultiOut.exitCode})"
    (corruptMultiOut.exitCode == 1)
  let corruptMultiEs ← expectObj "suite13 corruptMulti" (← expectJson "suite13 corruptMulti" corruptMultiOut.stdout)
  requireTrue "suite13 multi-repo corrupt snapshot JSON error reports codec failure"
    (!(← expectBoolField "corruptMulti" corruptMultiEs "ok") &&
     (← expectNatField "corruptMulti" corruptMultiEs "exit_code") == 1 &&
     hasSubstring (← expectStrField "corruptMulti" corruptMultiEs "error") "failed reading persisted ownership" &&
     hasSubstring (← expectStrField "corruptMulti" corruptMultiEs "error") "codec")

  let corruptIdleHome := ce.workDir ++ "/suite13-corrupt-idle-home"
  let _ ← seedMultiOwnerSnapshot corruptIdleHome ctxB.repoId ["repo-owner"] false
  let ciStore ← expectCliOk "suite13 open corruptIdleHome"
    (← VandVShell.Store.openReadWrite corruptIdleHome VandVShell.Store.defaultDbFileName {})
  try
    let _ ← expectCliOk "suite13 corrupt idle snapshot_json"
      (← VandVShell.Store.execSql ciStore.db
        "UPDATE snapshots SET snapshot_json = ?1 WHERE repo = ?2"
        #[.text "{corrupt", .text ctxB.repoId.value])
  finally
    let _ ← ciStore.close
  let corruptIdleOut ← runVandv ce #["status", "--all", "--repo", srcB, "--json"] corruptIdleHome (some ce.cleanDir)
  requireTrue s!"suite13 scoped status --all with 0 non-terminal runs exits 1 on corrupt snapshot (got {corruptIdleOut.exitCode})"
    (corruptIdleOut.exitCode == 1)
  let corruptIdleEs ← expectObj "suite13 corruptIdle" (← expectJson "suite13 corruptIdle" corruptIdleOut.stdout)
  requireTrue "suite13 corruptIdle JSON error reports codec failure"
    (!(← expectBoolField "corruptIdle" corruptIdleEs "ok") &&
     (← expectNatField "corruptIdle" corruptIdleEs "exit_code") == 1 &&
     hasSubstring (← expectStrField "corruptIdle" corruptIdleEs "error") "failed reading persisted ownership" &&
     hasSubstring (← expectStrField "corruptIdle" corruptIdleEs "error") "codec")

  let corruptIdxHome := ce.workDir ++ "/suite13-corrupt-idx-home"
  let cpIdx ← runProc "cp" #["-pR", vandvHome, corruptIdxHome]
  requireTrue s!"suite13 copy corruptIdxHome ok (exit={cpIdx.exitCode})" (cpIdx.exitCode == 0)
  let cIdxStore ← expectCliOk "suite13 open corruptIdxHome"
    (← VandVShell.Store.openReadWrite corruptIdxHome VandVShell.Store.defaultDbFileName {})
  try
    let _ ← expectCliOk "suite13 corrupt run_status_index status_json"
      (← VandVShell.Store.execSql cIdxStore.db
        "UPDATE run_status_index SET status_json = ?1 WHERE repo = ?2 AND run_id = ?3"
        #[.text "{corrupt", .text ctxA.repoId.value, .text parkARunId])
  finally
    let _ ← cIdxStore.close
  let corruptIdxOut ← runVandv ce #["status", "--all", "--repo", srcA, "--json"] corruptIdxHome (some ce.cleanDir)
  requireTrue s!"suite13 status --all exits 1 on corrupt run_status_index status_json (got {corruptIdxOut.exitCode})"
    (corruptIdxOut.exitCode == 1)
  let corruptIdxEs ← expectObj "suite13 corruptIdx" (← expectJson "suite13 corruptIdx" corruptIdxOut.stdout)
  requireTrue "suite13 corruptIdx JSON error reports codec failure"
    (!(← expectBoolField "corruptIdx" corruptIdxEs "ok") &&
     (← expectNatField "corruptIdx" corruptIdxEs "exit_code") == 1 &&
     hasSubstring (← expectStrField "corruptIdx" corruptIdxEs "error") "status probe failed" &&
     hasSubstring (← expectStrField "corruptIdx" corruptIdxEs "error") "codec")

  let symLockHome := ce.workDir ++ "/suite13-symlock-home"
  let cpSym ← runProc "cp" #["-pR", vandvHome, symLockHome]
  requireTrue s!"suite13 copy symLockHome ok (exit={cpSym.exitCode})" (cpSym.exitCode == 0)
  let outsideTgt := ce.workDir ++ "/suite13-outside-target.txt"
  writeText outsideTgt "outside\n"
  let parkARid ← expectCliOk "suite13 parse parkARunId" (RunId.parse parkARunId)
  let parkALockName ← expectCliOk "suite13 parkALockName" (VandVShell.Locks.runLockFileName ctxA.repoId parkARid)
  let symParkLockPath := symLockHome ++ "/locks/" ++ parkALockName
  try IO.FS.removeFile (System.FilePath.mk symParkLockPath) catch _ => pure ()
  let lnSym ← runProc "ln" #["-s", outsideTgt, symParkLockPath]
  requireTrue s!"suite13 ln symlink lock ok (exit={lnSym.exitCode})" (lnSym.exitCode == 0)
  let symLockOut ← runVandv ce #["status", "--all", "--repo", srcA, "--json"] symLockHome (some ce.cleanDir)
  requireTrue s!"suite13 status --all exits 1 on symlinked run lock (got {symLockOut.exitCode})"
    (symLockOut.exitCode == 1)
  let symLockEs ← expectObj "suite13 symLock" (← expectJson "suite13 symLock" symLockOut.stdout)
  requireTrue "suite13 symLock JSON error reports symlinkRefused"
    (!(← expectBoolField "symLock" symLockEs "ok") &&
     (← expectNatField "symLock" symLockEs "exit_code") == 1 &&
     hasSubstring (← expectStrField "symLock" symLockEs "error") "status probe failed" &&
     hasSubstring (← expectStrField "symLock" symLockEs "error") "symlinkRefused")

  let (remoteC, srcC, _) ← initTestRepoPair ce.workDir "suite13-early-repo-c" defaultRepoYaml
  let earlyHome := ce.workDir ++ "/suite13-early-home"
  let agyC := ce.workDir ++ "/suite13-agy-c"
  let ghC := ce.workDir ++ "/suite13-gh-c"
  let binC := ce.workDir ++ "/suite13-bin-c"
  let initC ← runVandv ce #["init", "--repo", srcC, "--json"] earlyHome (some ce.cleanDir)
  requireTrue s!"suite13 init repoC exit 0 (stderr={initC.stderr})" (initC.exitCode == 0)
  let pathC ← setupFakeHarnessForHome ce earlyHome agyC ghC remoteC binC "review-defect-then-clean"
  let _ ← checkoutFeatureBranch srcC "feat/s13-early" "src/app.txt" "s13_early=1\n" "feat: early journal ownership"
  let parkC ← runVandv ce
    #["run", "--repo", srcC, "--branch", "feat/s13-early",
      "--intent", "Park run before first snapshot to verify early-journal ownership in status --all",
      "--author", "author-carol", "--owner", "repo-owner", "--owner", "owner-alice", "--human-only", "--json"]
    earlyHome (some ce.cleanDir) #[("TMPDIR", some ce.cleanDir), ("PATH", some pathC)]
  requireTrue s!"suite13 early-journal parkC exits 10 (got {parkC.exitCode})" (parkC.exitCode == 10)
  let ctxC ← expectCliOk "suite13 ctxC" (← VandVCLI.Context.resolveRepoContextFast srcC "origin")
  let earlySnap? ← expectCliOk "suite13 verify no snapshot yet"
    (← VandVShell.Store.withReadOnlyStore earlyHome VandVShell.Store.defaultDbFileName fun ro =>
      VandVShell.Store.loadLatestSnapshotFromDb ro.db ctxC.repoId)
  requireTrue "suite13 early-journal repoC has no snapshot yet" earlySnap?.isNone
  let earlyAllOut ← runVandv ce #["status", "--all", "--repo", srcC, "--json"] earlyHome (some ce.cleanDir)
  requireTrue s!"suite13 early-journal status --all exits 0 (stderr={earlyAllOut.stderr})" (earlyAllOut.exitCode == 0)
  let earlyRuns ← expectArrField "suite13 earlyAll"
    (← expectObj "suite13 earlyAll" (← expectJson "suite13 earlyAll" earlyAllOut.stdout)) "runs"
  requireTrue "suite13 early-journal status --all returns 1 run" (earlyRuns.length == 1)
  let earlyRun0 ← assertStatusAllEntryShape "suite13 early.runs[0]" (earlyRuns.head?.getD .null)
  let earlyOwnEs ← expectObj "suite13 early.own" (← expectField "suite13 early" earlyRun0 "ownership")
  requireTrue "suite13 early-journal ownership matches [repo-owner, owner-alice] + human_only=true"
    ((← expectArrField "early.own" earlyOwnEs "owners") == [.str "repo-owner", .str "owner-alice"] &&
     (← expectBoolField "early.own" earlyOwnEs "human_only_governance"))

  let (saMin, saMed, saMax) ← measureWarmLatencyMs ce #["status", "--all", "--json"] vandvHome ce.cleanDir 5
  IO.println s!"vandv-cli-test latency (status --all): min/med/max={saMin}/{saMed}/{saMax}ms"
  requireTrue s!"suite13 warm status --all --json median {saMed}ms < 50ms" (saMed < 50)
  IO.println "CliTest Suite 13 (status --all cold-RO, single/multi-repo, working/parked/dead, TOCTOU, ownership parity, corrupt fail-closed): OK"

def testSuite14OrphanGcArchiveBeforeReap (ce : CliEnv) : IO Unit := do
  let yamlZeroAutoFix :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 0\n" ++
    "  verify: 0\n" ++
    "  lint: 0\n" ++
    "  document: 0\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo CLI_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remDir, srcDir, _) ← initTestRepoPair ce.workDir "suite14-orphan-gc-repo" yamlZeroAutoFix
  let coldHome := ce.workDir ++ "/suite14-cold-home"
  let coldGc ← runVandv ce #["gc", "--repo", srcDir, "--remote", "origin", "--json"] coldHome (some ce.cleanDir)
  requireTrue s!"suite14 cold gc --repo exit 0 (stderr={coldGc.stderr})" (coldGc.exitCode == 0)
  let coldEs ← expectObj "suite14 cold gc" (← expectJson "suite14 cold gc" coldGc.stdout)
  requireTrue "suite14 cold gc reports cold_missing_home=true" (← expectBoolField "suite14 cold gc" coldEs "cold_missing_home")
  requireTrue "suite14 cold gc reports empty reaped_orphan_runs" ((← expectArrField "suite14 cold gc" coldEs "reaped_orphan_runs").isEmpty)
  requireTrue "suite14 cold gc created 0 files in absent VANDV_HOME" (!(← pathExists coldHome))

  let home := ce.workDir ++ "/suite14-home"
  let agyDir := ce.workDir ++ "/suite14-agy"
  let ghDir := ce.workDir ++ "/suite14-gh"
  let binDir := ce.workDir ++ "/suite14-bin"
  let initOut ← runVandv ce #["init", "--repo", srcDir, "--json"] home (some ce.cleanDir)
  requireTrue s!"suite14 init exit 0 (stderr={initOut.stderr})" (initOut.exitCode == 0)
  let pathVal ← setupFakeHarnessForHome ce home agyDir ghDir remDir binDir "review-defect-then-clean"
  let envRun : Array (String × Option String) := #[("TMPDIR", some ce.cleanDir), ("PATH", some pathVal)]

  let hDel ← checkoutFeatureBranch srcDir "feat/cli-orphan-del" "src/app.txt" "orphan_del=1\n" "feat: parked branch to delete"
  let _ ← runGitChecked srcDir #["push", "-q", "origin", "feat/cli-orphan-del"]
  let runDel ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/cli-orphan-del",
      "--intent", "Park cleanly on review defect to test archive-before-reap orphan GC",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    home (some ce.cleanDir) envRun
  requireTrue s!"suite14 parked run exits 10 (got {runDel.exitCode}, out={runDel.stdout}, err={runDel.stderr})"
    (runDel.exitCode == 10)
  let runDelEs ← expectObj "suite14 runDel" (← expectJson "suite14 runDel" runDel.stdout)
  let runDelId ← expectStrField "suite14 runDel" runDelEs "run_id"
  let runDelWt ← expectStrField "suite14 runDel" runDelEs "worktree_dir"
  requireTrue "suite14 parked worktree exists" (← pathExists runDelWt)

  let stAllBefore ← runVandv ce #["status", "--all", "--repo", srcDir, "--json"] home (some ce.cleanDir)
  requireTrue s!"suite14 status --all before reap exit 0 (stderr={stAllBefore.stderr})" (stAllBefore.exitCode == 0)
  let stAllBeforeRuns ← expectArrField "suite14 status --all before" (← expectObj "suite14 status --all before" (← expectJson "suite14 status --all before" stAllBefore.stdout)) "runs"
  requireTrue s!"suite14 status --all before lists 1 parked run (got {stAllBeforeRuns.length})" (stAllBeforeRuns.length == 1)
  let stAllBeforeObj ← match stAllBeforeRuns.head? with
    | some v => expectObj "suite14 status --all before[0]" v
    | none => failTest "suite14 status --all before missing entry"
  requireTrue "suite14 status --all before run_id matches runDelId"
    ((← expectStrField "suite14 status --all before[0]" stAllBeforeObj "run_id") == runDelId)

  let statsBeforeOut ← runVandv ce #["stats", "--fv", "--repo", srcDir, "--json"] home (some ce.cleanDir)
  requireTrue "suite14 stats before exit 0" (statsBeforeOut.exitCode == 0)
  let statsBeforeJson ← expectJson "suite14 stats before" statsBeforeOut.stdout

  let gcActive ← runVandv ce #["gc", "--repo", srcDir, "--remote", "origin", "--retention-ms", "0", "--json"] home (some ce.cleanDir)
  requireTrue s!"suite14 gc active exit 0 (stderr={gcActive.stderr})" (gcActive.exitCode == 0)
  let gcActiveEs ← expectObj "suite14 gc active" (← expectJson "suite14 gc active" gcActive.stdout)
  requireTrue "suite14 active-branch parked run not reaped" ((← expectArrField "suite14 gc active" gcActiveEs "reaped_orphan_runs").isEmpty)
  requireTrue "suite14 active-branch parked run reported in skipped_active_branch"
    ((← expectArrField "suite14 gc active" gcActiveEs "skipped_active_branch").contains (.str runDelId))
  requireTrue "suite14 active-branch worktree preserved" (← pathExists runDelWt)

  let gcBare ← runVandv ce #["gc", "--retention-ms", "0", "--json"] home (some ce.cleanDir)
  requireTrue s!"suite14 bare gc outside repo exit 0 (stderr={gcBare.stderr})" (gcBare.exitCode == 0)
  let gcBareEs ← expectObj "suite14 bare gc" (← expectJson "suite14 bare gc" gcBare.stdout)
  requireTrue "suite14 bare gc skips parked run fail-closed in skipped_unverifiable"
    ((← expectArrField "suite14 bare gc" gcBareEs "skipped_unverifiable").contains (.str runDelId))

  let _ ← runGitChecked srcDir #["checkout", "-q", "main"]
  let _ ← runGitChecked srcDir #["branch", "-D", "feat/cli-orphan-del"]
  let _ ← runGitChecked srcDir #["push", "-q", "origin", "--delete", "feat/cli-orphan-del"]

  let gcBadRemote ← runVandv ce #["gc", "--repo", srcDir, "--remote", "offline-nonexistent", "--json"] home (some ce.cleanDir)
  requireTrue s!"suite14 bad remote gc exit 0 (stderr={gcBadRemote.stderr})" (gcBadRemote.exitCode == 0)
  let gcBadEs ← expectObj "suite14 bad remote gc" (← expectJson "suite14 bad remote gc" gcBadRemote.stdout)
  requireTrue "suite14 unconfigured remote gc fails closed in skipped_unverifiable"
    ((← expectArrField "suite14 bad remote gc" gcBadEs "skipped_unverifiable").contains (.str runDelId))

  let _ ← runGitChecked srcDir #["remote", "add", "offline-broken", ce.workDir ++ "/nonexistent-offline-remote.git"]
  let gcBrokenRemote ← runVandv ce #["gc", "--repo", srcDir, "--remote", "offline-broken", "--json"] home (some ce.cleanDir)
  requireTrue s!"suite14 broken remote gc exit 0 (stderr={gcBrokenRemote.stderr})" (gcBrokenRemote.exitCode == 0)
  let gcBrokenEs ← expectObj "suite14 broken remote gc" (← expectJson "suite14 broken remote gc" gcBrokenRemote.stdout)
  requireTrue "suite14 unreachable remote gc fails closed in skipped_unverifiable"
    ((← expectArrField "suite14 broken remote gc" gcBrokenEs "skipped_unverifiable").contains (.str runDelId))
  let _ ← runGitChecked srcDir #["remote", "remove", "offline-broken"]

  writeText (runDelWt ++ "/untracked-orphan.txt") "dirty file\n"
  let gcDirty ← runVandv ce #["gc", "--repo", srcDir, "--remote", "origin", "--json"] home (some ce.cleanDir)
  requireTrue s!"suite14 dirty gc exit 0 (stderr={gcDirty.stderr})" (gcDirty.exitCode == 0)
  let gcDirtyEs ← expectObj "suite14 dirty gc" (← expectJson "suite14 dirty gc" gcDirty.stdout)
  requireTrue "suite14 dirty worktree skipped in skipped_dirty_or_moved"
    ((← expectArrField "suite14 dirty gc" gcDirtyEs "skipped_dirty_or_moved").contains (.str runDelId))
  requireTrue "suite14 dirty worktree preserved on disk" (← pathExists runDelWt)

  IO.FS.removeFile (System.FilePath.mk (runDelWt ++ "/untracked-orphan.txt"))
  let gcReap ← runVandv ce #["gc", "--repo", srcDir, "--remote", "origin", "--json"] home (some ce.cleanDir)
  requireTrue s!"suite14 clean deleted-branch gc exit 0 (stderr={gcReap.stderr})" (gcReap.exitCode == 0)
  let gcReapEs ← expectObj "suite14 gc reap" (← expectJson "suite14 gc reap" gcReap.stdout)
  let reapedArr ← expectArrField "suite14 gc reap" gcReapEs "reaped_orphan_runs"
  requireTrue s!"suite14 gc reap reaped 1 orphan run (got {reapedArr.length})" (reapedArr.length == 1)
  let reapedObj ← match reapedArr.head? with
    | some v => expectObj "suite14 reaped[0]" v
    | none => failTest "suite14 missing reaped[0]"
  requireTrue "suite14 reaped run_id matches" ((← expectStrField "suite14 reaped[0]" reapedObj "run_id") == runDelId)
  requireTrue "suite14 reaped trigger=branch-deleted" ((← expectStrField "suite14 reaped[0]" reapedObj "trigger") == "branch-deleted")
  requireTrue "suite14 reaped worktree_removed=true" (← expectBoolField "suite14 reaped[0]" reapedObj "worktree_removed")
  let archRef ← expectStrField "suite14 reaped[0]" reapedObj "archive_ref"
  requireTrue "suite14 archive_ref starts with refs/vandv/archive/" (archRef.startsWith "refs/vandv/archive/")
  requireTrue "suite14 worktree removed from disk" (!(← pathExists runDelWt))

  let ctx ← expectCliOk "suite14 ctx" (← VandVCLI.Context.resolveRepoContextFast srcDir "origin")
  let repoKey ← expectCliOk "suite14 repoKey" (VandVShell.Locks.repoLockKey ctx.repoId)
  let bareDir := home ++ "/repos/" ++ repoKey ++ ".git"
  let archSha ← runGitChecked bareDir #["rev-parse", "--verify", archRef]
  requireTrue s!"suite14 archive ref points to exact submittedHead ({archSha} vs {hDel})" (archSha == hDel)

  let stAfter ← runVandv ce #["status", "--repo", srcDir, "--branch", "feat/cli-orphan-del", "--json"] home (some ce.cleanDir)
  requireTrue "suite14 status after exit 0" (stAfter.exitCode == 0)
  let stRun ← expectObj "suite14 status.run" (← expectField "suite14 status" (← expectObj "suite14 status" (← expectJson "suite14 status" stAfter.stdout)) "run")
  requireTrue "suite14 reaped run is now terminal" ((← expectStrField "suite14 status.run" stRun "status") == "terminal")

  let stAllAfter ← runVandv ce #["status", "--all", "--repo", srcDir, "--json"] home (some ce.cleanDir)
  requireTrue s!"suite14 status --all after reap exit 0 (stderr={stAllAfter.stderr})" (stAllAfter.exitCode == 0)
  let stAllAfterRuns ← expectArrField "suite14 status --all after" (← expectObj "suite14 status --all after" (← expectJson "suite14 status --all after" stAllAfter.stdout)) "runs"
  requireTrue s!"suite14 status --all excludes reaped orphan run (got {stAllAfterRuns.length})" stAllAfterRuns.isEmpty

  let statsAfterOut ← runVandv ce #["stats", "--fv", "--repo", srcDir, "--json"] home (some ce.cleanDir)
  requireTrue "suite14 stats after exit 0" (statsAfterOut.exitCode == 0)
  let statsAfterJson ← expectJson "suite14 stats after" statsAfterOut.stdout
  requireTrue "suite14 FV stats & SM1 standing counts 100% unchanged after orphan GC" (statsAfterJson == statsBeforeJson)

  let pathMoved ← setupFakeHarnessForHome ce home (ce.workDir ++ "/suite14-agy-moved") ghDir remDir (ce.workDir ++ "/suite14-bin-moved") "review-defect-then-clean"
  let envMoved : Array (String × Option String) := #[("TMPDIR", some ce.cleanDir), ("PATH", some pathMoved)]
  let _ ← checkoutFeatureBranch srcDir "feat/cli-orphan-moved" "src/app.txt" "orphan_moved=1\n" "feat: parked branch with moved worktree"
  let _ ← runGitChecked srcDir #["push", "-q", "origin", "feat/cli-orphan-moved"]
  let runMoved ← runVandv ce
    #["run", "--repo", srcDir, "--branch", "feat/cli-orphan-moved",
      "--intent", "Park cleanly then commit inside worktree to verify moved HEAD skip",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    home (some ce.cleanDir) envMoved
  requireTrue s!"suite14 moved run exits 10 (got {runMoved.exitCode})" (runMoved.exitCode == 10)
  let runMovedEs ← expectObj "suite14 runMoved" (← expectJson "suite14 runMoved" runMoved.stdout)
  let runMovedId ← expectStrField "suite14 runMoved" runMovedEs "run_id"
  let runMovedWt ← expectStrField "suite14 runMoved" runMovedEs "worktree_dir"
  writeText (runMovedWt ++ "/src/app.txt") "orphan_moved=2\n"
  let _ ← runGitChecked runMovedWt #["add", "-A"]
  let _ ← runGitChecked runMovedWt #["-c", "user.name=Fixer", "-c", "user.email=fixer@example.invalid", "-c", "commit.gpgsign=false", "commit", "-q", "-m", "fix: unpreserved commit"]
  let _ ← runGitChecked srcDir #["checkout", "-q", "main"]
  let _ ← runGitChecked srcDir #["branch", "-D", "feat/cli-orphan-moved"]
  let _ ← runGitChecked srcDir #["push", "-q", "origin", "--delete", "feat/cli-orphan-moved"]
  let gcMoved ← runVandv ce #["gc", "--repo", srcDir, "--remote", "origin", "--json"] home (some ce.cleanDir)
  requireTrue "suite14 moved gc exit 0" (gcMoved.exitCode == 0)
  let gcMovedEs ← expectObj "suite14 gcMoved" (← expectJson "suite14 gcMoved" gcMoved.stdout)
  requireTrue "suite14 moved worktree skipped in skipped_dirty_or_moved"
    ((← expectArrField "suite14 gcMoved" gcMovedEs "skipped_dirty_or_moved").contains (.str runMovedId))
  requireTrue "suite14 moved worktree preserved on disk" (← pathExists runMovedWt)

  let stAllMoved ← runVandv ce #["status", "--all", "--repo", srcDir, "--json"] home (some ce.cleanDir)
  requireTrue "suite14 status --all after skipped moved run exit 0" (stAllMoved.exitCode == 0)
  let stAllMovedRuns ← expectArrField "suite14 status --all moved" (← expectObj "suite14 status --all moved" (← expectJson "suite14 status --all moved" stAllMoved.stdout)) "runs"
  requireTrue s!"suite14 status --all still shows 1 skipped moved run (got {stAllMovedRuns.length})" (stAllMovedRuns.length == 1)
  let stAllMovedObj ← match stAllMovedRuns.head? with
    | some v => expectObj "suite14 status --all moved[0]" v
    | none => failTest "suite14 status --all moved missing entry"
  requireTrue "suite14 status --all moved run_id matches runMovedId"
    ((← expectStrField "suite14 status --all moved[0]" stAllMovedObj "run_id") == runMovedId)

  let (remHo, srcHo, _) ← initTestRepoPair ce.workDir "suite14-ho-repo" yamlZeroAutoFix
  let homeHo := ce.workDir ++ "/suite14-ho-home"
  let agyHo := ce.workDir ++ "/suite14-ho-agy"
  let ghHo := ce.workDir ++ "/suite14-ho-gh"
  let binHo := ce.workDir ++ "/suite14-ho-bin"
  let initHo ← runVandv ce #["init", "--repo", srcHo, "--json"] homeHo (some ce.cleanDir)
  requireTrue s!"suite14 ho init exit 0 (stderr={initHo.stderr})" (initHo.exitCode == 0)
  let pathHo ← setupFakeHarnessForHome ce homeHo agyHo ghHo remHo binHo "review-defect-then-clean"
  let envHo : Array (String × Option String) := #[("TMPDIR", some ce.cleanDir), ("PATH", some pathHo)]
  let hHo ← checkoutFeatureBranch srcHo "feat/cli-orphan-ho" "src/app.txt" "orphan_ho=1\n" "feat: human-only parked branch"
  let _ ← runGitChecked srcHo #["push", "-q", "origin", "feat/cli-orphan-ho"]
  let runHo ← runVandv ce
    #["run", "--repo", srcHo, "--branch", "feat/cli-orphan-ho",
      "--intent", "Verify uniform archive-before-reap orphan GC under human_only_governance",
      "--owner", "owner-alice", "--human-only", "--author", "author-dev", "--json"]
    homeHo (some ce.cleanDir) envHo
  requireTrue s!"suite14 ho run exits 10 (got {runHo.exitCode}, out={runHo.stdout})" (runHo.exitCode == 10)
  let runHoEs ← expectObj "suite14 runHo" (← expectJson "suite14 runHo" runHo.stdout)
  let runHoId ← expectStrField "suite14 runHo" runHoEs "run_id"
  let runHoWt ← expectStrField "suite14 runHo" runHoEs "worktree_dir"
  let _ ← runGitChecked srcHo #["checkout", "-q", "main"]
  let _ ← runGitChecked srcHo #["branch", "-D", "feat/cli-orphan-ho"]
  let _ ← runGitChecked srcHo #["push", "-q", "origin", "--delete", "feat/cli-orphan-ho"]
  let gcHoToon ← runVandv ce #["gc", "--repo", srcHo, "--remote", "origin"] homeHo (some ce.cleanDir)
  requireTrue s!"suite14 ho TOON gc exit 0 (stderr={gcHoToon.stderr})" (gcHoToon.exitCode == 0)
  requireTrue s!"suite14 ho TOON renders reaped_orphan_runs table (got {gcHoToon.stdout})"
    (hasSubstring gcHoToon.stdout "reaped_orphan_runs[1]{" &&
     hasSubstring gcHoToon.stdout runHoId &&
     hasSubstring gcHoToon.stdout "branch-deleted")
  requireTrue "suite14 ho worktree removed" (!(← pathExists runHoWt))
  let ctxHo ← expectCliOk "suite14 ho ctx" (← VandVCLI.Context.resolveRepoContextFast srcHo "origin")
  let hoRepoKey ← expectCliOk "suite14 ho repoKey" (VandVShell.Locks.repoLockKey ctxHo.repoId)
  let hoBare := homeHo ++ "/repos/" ++ hoRepoKey ++ ".git"
  let hoArchRefs ← runGitChecked hoBare #["for-each-ref", "--format=%(objectname)", "refs/vandv/archive/"]
  requireTrue s!"suite14 ho archive ref points to submittedHead (got {hoArchRefs}, want {hHo})"
    (hasSubstring hoArchRefs hHo)

  let hDead ← checkoutFeatureBranch srcHo "feat/cli-orphan-dead" "src/app.txt" "orphan_dead=1\n" "feat: dead run live-lock and retention GC check"
  let _ ← runGitChecked srcHo #["push", "-q", "origin", "feat/cli-orphan-dead"]
  let liveDeadEnv : Array (String × Option String) :=
    #[("VANDV_HOME", some homeHo), ("TMPDIR", some ce.cleanDir), ("PATH", some pathHo)]
  writeText (agyHo ++ "/pause_on_review") "1"
  let deadChild ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["run", "--repo", srcHo, "--branch", "feat/cli-orphan-dead",
                "--intent", "Test live-locked skip and dead retention window orphan GC via compiled CLI",
                "--author", "author-dev", "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := liveDeadEnv
      stdin := .null
      stdout := .piped
      stderr := .piped }
  let enteredDead ← waitForFile (agyHo ++ "/review_entered") 400
  if !enteredDead then
    try IO.FS.removeFile (System.FilePath.mk (agyHo ++ "/pause_on_review")) catch _ => pure ()
    let _ ← deadChild.kill
    let _ ← deadChild.wait
    failTest "suite14 live/dead child never reached review_entered"
  let gcLiveOut ← runVandv ce #["gc", "--repo", srcHo, "--remote", "origin", "--retention-ms", "0", "--json"] homeHo (some ce.cleanDir)
  requireTrue s!"suite14 live-locked gc exit 0 (stderr={gcLiveOut.stderr})" (gcLiveOut.exitCode == 0)
  let gcLiveEs ← expectObj "suite14 gc live" (← expectJson "suite14 gc live" gcLiveOut.stdout)
  requireTrue "suite14 live-locked run NOT reaped" ((← expectArrField "suite14 gc live" gcLiveEs "reaped_orphan_runs").isEmpty)
  requireTrue "suite14 live-locked run reported in skipped_live_held" (!((← expectArrField "suite14 gc live" gcLiveEs "skipped_live_held").isEmpty))
  let stAllLive ← runVandv ce #["status", "--all", "--repo", srcHo, "--json"] homeHo (some ce.cleanDir)
  requireTrue "suite14 status --all while live-locked exit 0" (stAllLive.exitCode == 0)
  let stAllLiveRuns ← expectArrField "suite14 status --all live" (← expectObj "suite14 status --all live" (← expectJson "suite14 status --all live" stAllLive.stdout)) "runs"
  requireTrue "suite14 status --all still shows live-locked working run" (stAllLiveRuns.length == 1)
  deadChild.kill
  let _ ← deadChild.wait
  try IO.FS.removeFile (System.FilePath.mk (agyHo ++ "/pause_on_review")) catch _ => pure ()
  try IO.FS.removeFile (System.FilePath.mk (agyHo ++ "/review_entered")) catch _ => pure ()

  let stDead ← runVandv ce #["status", "--repo", srcHo, "--branch", "feat/cli-orphan-dead", "--json"] homeHo (some ce.cleanDir)
  let stDeadRun ← expectObj "suite14 stDead.run" (← expectField "suite14 stDead" (← expectObj "suite14 stDead" (← expectJson "suite14 stDead" stDead.stdout)) "run")
  let deadRunId ← expectStrField "suite14 stDead.run" stDeadRun "id"
  requireTrue "suite14 killed run is dead" ((← expectStrField "suite14 stDead.run" stDeadRun "status") == "dead")

  let gcDeadYoung ← runVandv ce #["gc", "--repo", srcHo, "--remote", "origin", "--retention-ms", "604800000", "--json"] homeHo (some ce.cleanDir)
  requireTrue "suite14 young dead gc exit 0" (gcDeadYoung.exitCode == 0)
  let gcDeadYoungEs ← expectObj "suite14 gcDeadYoung" (← expectJson "suite14 gcDeadYoung" gcDeadYoung.stdout)
  requireTrue "suite14 young dead on active branch NOT reaped" ((← expectArrField "suite14 gcDeadYoung" gcDeadYoungEs "reaped_orphan_runs").isEmpty)
  requireTrue "suite14 young dead reported in skipped_active_branch"
    ((← expectArrField "suite14 gcDeadYoung" gcDeadYoungEs "skipped_active_branch").contains (.str deadRunId))

  let gcDeadAged ← runVandv ce #["gc", "--retention-ms", "0", "--json"] homeHo (some ce.cleanDir)
  requireTrue s!"suite14 aged dead bare gc exit 0 (stderr={gcDeadAged.stderr})" (gcDeadAged.exitCode == 0)
  let gcDeadAgedEs ← expectObj "suite14 gcDeadAged" (← expectJson "suite14 gcDeadAged" gcDeadAged.stdout)
  let reapedDeadArr ← expectArrField "suite14 gcDeadAged" gcDeadAgedEs "reaped_orphan_runs"
  requireTrue s!"suite14 aged dead reaped via bare gc --retention-ms 0 (got {reapedDeadArr.length})" (reapedDeadArr.length == 1)
  let reapedDeadObj ← match reapedDeadArr.head? with
    | some v => expectObj "suite14 reapedDead[0]" v
    | none => failTest "suite14 missing reapedDead[0]"
  requireTrue "suite14 aged dead run_id matches" ((← expectStrField "suite14 reapedDead[0]" reapedDeadObj "run_id") == deadRunId)
  requireTrue "suite14 aged dead trigger=dead-past-retention" ((← expectStrField "suite14 reapedDead[0]" reapedDeadObj "trigger") == "dead-past-retention")
  requireTrue "suite14 aged dead worktree_removed=true" (← expectBoolField "suite14 reapedDead[0]" reapedDeadObj "worktree_removed")
  let deadArchRef ← expectStrField "suite14 reapedDead[0]" reapedDeadObj "archive_ref"
  let deadArchSha ← runGitChecked hoBare #["rev-parse", "--verify", deadArchRef]
  requireTrue s!"suite14 aged dead archive ref points to submittedHead ({deadArchSha} vs {hDead})" (deadArchSha == hDead)

  let stAllHoAfter ← runVandv ce #["status", "--all", "--repo", srcHo, "--json"] homeHo (some ce.cleanDir)
  requireTrue "suite14 status --all after dead reap exit 0" (stAllHoAfter.exitCode == 0)
  let stAllHoAfterRuns ← expectArrField "suite14 status --all ho after" (← expectObj "suite14 status --all ho after" (← expectJson "suite14 status --all ho after" stAllHoAfter.stdout)) "runs"
  requireTrue "suite14 status --all empty after aged dead orphan reaped" stAllHoAfterRuns.isEmpty

  IO.println "CliTest Suite 14 (archive-before-reap orphan GC, cold-RO, status --all parity, live/dirty/moved/offline/active/dead-retention & human_only_governance): OK"

def testSuite15RoundActiveSecondsReset (ce : CliEnv) : IO Unit := do
  let yamlZeroAutoFix :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 0\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo CLI_ROUND_TIMER_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remoteRes, srcRes, _) ← initTestRepoPair ce.workDir "suite15-resweep-repo" yamlZeroAutoFix
  let homeRes := ce.workDir ++ "/suite15-resweep-home"
  let agyRes := ce.workDir ++ "/suite15-resweep-agy"
  let ghRes := ce.workDir ++ "/suite15-resweep-gh"
  let binRes := ce.workDir ++ "/suite15-resweep-bin"
  let initRes ← runVandv ce #["init", "--repo", srcRes, "--json"] homeRes (some ce.cleanDir)
  requireTrue s!"suite15 resweep init exit 0 (stderr={initRes.stderr})" (initRes.exitCode == 0)
  let pathRes ← setupFakeHarnessForHome ce homeRes agyRes ghRes remoteRes binRes "review-defect-then-clean"
  let envRes : Array (String × Option String) := #[("TMPDIR", some ce.cleanDir), ("PATH", some pathRes)]

  let h1 ← checkoutFeatureBranch srcRes "feat/round-timer-resweep" "src/app.txt" "timer_bug=true\n" "feat: trigger O17 park for round timer check"
  let run1 ← runVandv ce
    #["run", "--repo", srcRes, "--branch", "feat/round-timer-resweep",
      "--intent", "Verify round_active_seconds resets on O17 author resweep and persists across intra-round steps",
      "--owner", "owner-alice", "--author", "author-dev", "--json"]
    homeRes (some ce.cleanDir) envRes
  requireTrue s!"suite15 O17 run 1 exits 10 parked (got {run1.exitCode}, out={run1.stdout}, err={run1.stderr})"
    (run1.exitCode == 10)
  let tParkedResMs ← IO.monoMsNow

  IO.sleep 4200

  writeText (srcRes ++ "/src/app.txt") "timer_bug=false\nfixed=true\n"
  let _ ← runGitChecked srcRes #["add", "-A"]
  let _ ← runGitChecked srcRes #["commit", "-q", "-m", "fix: advance HEAD for O17 author resweep"]
  let h2 ← runGitChecked srcRes #["rev-parse", "HEAD"]
  requireTrue "suite15 resweep HEAD advanced" (h2 != h1)

  try IO.FS.removeFile (System.FilePath.mk (agyRes ++ "/review_entered")) catch _ => pure ()
  try IO.FS.removeFile (System.FilePath.mk (agyRes ++ "/document_entered")) catch _ => pure ()
  writeText (agyRes ++ "/pause_on_review") "1"
  writeText (agyRes ++ "/pause_on_document") "1"
  let tResweepLaunchMs ← IO.monoMsNow
  let resChild ← IO.Process.spawn
    { cmd := ce.vandvBin
      args := #["run", "--repo", srcRes, "--branch", "feat/round-timer-resweep",
                "--intent", "Verify round_active_seconds resets on O17 author resweep and persists across intra-round steps",
                "--owner", "owner-alice", "--author", "author-dev", "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := #[("VANDV_HOME", some homeRes), ("TMPDIR", some ce.cleanDir), ("PATH", some pathRes)]
      stdin := .null
      stdout := .piped
      stderr := .piped }
  let revEntered ← waitForFile (agyRes ++ "/review_entered") 400
  if !revEntered then
    try IO.FS.removeFile (System.FilePath.mk (agyRes ++ "/pause_on_review")) catch _ => pure ()
    try IO.FS.removeFile (System.FilePath.mk (agyRes ++ "/pause_on_document")) catch _ => pure ()
    let _ ← resChild.kill
    let _ ← resChild.wait
    failTest "suite15 resweep run never reached review_entered"

  let stRevOut ← runVandv ce #["status", "--repo", srcRes, "--branch", "feat/round-timer-resweep", "--json"]
    homeRes (some ce.cleanDir)
  let tProbeRevMs ← IO.monoMsNow
  let stAllRevOut ← runVandv ce #["status", "--all", "--repo", srcRes, "--json"]
    homeRes (some ce.cleanDir)

  IO.sleep 3000
  try IO.FS.removeFile (System.FilePath.mk (agyRes ++ "/pause_on_review")) catch _ => pure ()
  let docEntered ← waitForFile (agyRes ++ "/document_entered") 400
  if !docEntered then
    try IO.FS.removeFile (System.FilePath.mk (agyRes ++ "/pause_on_document")) catch _ => pure ()
    let _ ← resChild.kill
    let _ ← resChild.wait
    failTest "suite15 resweep run never reached document_entered"

  let stDocOut ← runVandv ce #["status", "--repo", srcRes, "--branch", "feat/round-timer-resweep", "--json"]
    homeRes (some ce.cleanDir)
  let tProbeDocMs ← IO.monoMsNow
  try IO.FS.removeFile (System.FilePath.mk (agyRes ++ "/pause_on_document")) catch _ => pure ()
  let resStdout ← resChild.stdout.readToEnd
  let resStderr ← resChild.stderr.readToEnd
  let resExit ← resChild.wait
  requireTrue s!"suite15 O17 resweep run exits 0 (got {resExit}, out={resStdout}, err={resStderr})" (resExit == 0)

  requireTrue s!"suite15 review status exit 0 (stderr={stRevOut.stderr})" (stRevOut.exitCode == 0)
  let stRevRunEs ← expectObj "suite15 stRev.run"
    (← expectField "suite15 stRev" (← expectObj "suite15 stRev" (← expectJson "suite15 stRev" stRevOut.stdout)) "run")
  assertWatchdogRunShape "suite15-resweep-review" stRevRunEs
  requireTrue "suite15 resweep review liveness=working" ((← expectStrField "suite15-resweep-review" stRevRunEs "liveness") == "working")
  let revSteps ← expectArrField "suite15-resweep-review" stRevRunEs "active_steps"
  requireTrue "suite15 resweep review has 1 active step" (revSteps.length == 1)
  let revStepEs ← expectObj "suite15-resweep-review.step" (revSteps.head?.getD .null)
  requireTrue "suite15 resweep review step=review" ((← expectStrField "suite15-resweep-review.step" revStepEs "step") == "review")
  let rSecRev ← expectNatField "suite15-resweep-review.step" revStepEs "round_active_seconds"
  let elapsedSinceParkRevSec := (tProbeRevMs - tParkedResMs) / 1000
  let sinceResweepSec := (tProbeRevMs - tResweepLaunchMs) / 1000
  requireTrue s!"suite15 O17 resweep reset round_active_seconds (round_active={rSecRev}s, since_resweep={sinceResweepSec}s, since_park={elapsedSinceParkRevSec}s)"
    (rSecRev <= sinceResweepSec + 1 && rSecRev + 3 <= elapsedSinceParkRevSec)

  requireTrue s!"suite15 status --all review exit 0 (stderr={stAllRevOut.stderr})" (stAllRevOut.exitCode == 0)
  let stAllRuns ← expectArrField "suite15 stAll" (← expectObj "suite15 stAll" (← expectJson "suite15 stAll" stAllRevOut.stdout)) "runs"
  requireTrue "suite15 status --all lists 1 working run" (stAllRuns.length == 1)
  let stAllSteps ← expectArrField "suite15 stAll[0]" (← expectObj "suite15 stAll[0]" (stAllRuns.head?.getD .null)) "active_steps"
  requireTrue "suite15 status --all has 1 active step" (stAllSteps.length == 1)
  let rSecAllRev ← expectNatField "suite15 stAll[0].step" (← expectObj "suite15 stAll[0].step" (stAllSteps.head?.getD .null)) "round_active_seconds"
  requireTrue s!"suite15 status --all also reports reset round_active_seconds (got {rSecAllRev}s, since_park={elapsedSinceParkRevSec}s)"
    (rSecAllRev + 3 <= elapsedSinceParkRevSec)

  requireTrue s!"suite15 document status exit 0 (stderr={stDocOut.stderr})" (stDocOut.exitCode == 0)
  let stDocRunEs ← expectObj "suite15 stDoc.run"
    (← expectField "suite15 stDoc" (← expectObj "suite15 stDoc" (← expectJson "suite15 stDoc" stDocOut.stdout)) "run")
  assertWatchdogRunShape "suite15-resweep-doc" stDocRunEs
  let docSteps ← expectArrField "suite15-resweep-doc" stDocRunEs "active_steps"
  requireTrue "suite15 resweep doc has 1 active step" (docSteps.length == 1)
  let docStepEs ← expectObj "suite15-resweep-doc.step" (docSteps.head?.getD .null)
  requireTrue "suite15 resweep doc step=document" ((← expectStrField "suite15-resweep-doc.step" docStepEs "step") == "document")
  let aSecDoc ← expectNatField "suite15-resweep-doc.step" docStepEs "active_seconds"
  let rSecDoc ← expectNatField "suite15-resweep-doc.step" docStepEs "round_active_seconds"
  let elapsedSinceParkDocSec := (tProbeDocMs - tParkedResMs) / 1000
  requireTrue s!"suite15 intra-round review->document preserves round_active_seconds (round_active={rSecDoc}s, step_active={aSecDoc}s, since_park={elapsedSinceParkDocSec}s)"
    (rSecDoc >= 3 && rSecDoc >= aSecDoc + 2 && rSecDoc + 3 <= elapsedSinceParkDocSec)

  let (remoteOwn, srcOwn, _) ← initTestRepoPair ce.workDir "suite15-owner-repo" defaultRepoYaml
  let homeOwn := ce.workDir ++ "/suite15-owner-home"
  let agyOwn := ce.workDir ++ "/suite15-owner-agy"
  let ghOwn := ce.workDir ++ "/suite15-owner-gh"
  let binOwn := ce.workDir ++ "/suite15-owner-bin"
  let initOwn ← runVandv ce #["init", "--repo", srcOwn, "--json"] homeOwn (some ce.cleanDir)
  requireTrue s!"suite15 owner init exit 0 (stderr={initOwn.stderr})" (initOwn.exitCode == 0)
  let pathOwn ← setupFakeHarnessForHome ce homeOwn agyOwn ghOwn remoteOwn binOwn "rca-blind-keep-standing-on-detected"
  let envOwn : Array (String × Option String) := #[("TMPDIR", some ce.cleanDir), ("PATH", some pathOwn)]

  let _ ← checkoutFeatureBranch srcOwn "feat/round-timer-owner" "src/app.txt" "owner_timer_bug=1\n" "feat: trigger parkedForOwner for round timer check"
  let parkOwn ← runVandv ce
    #["run", "--repo", srcOwn, "--branch", "feat/round-timer-owner",
      "--intent", "Verify round_active_seconds resets on Owner resume from parkedForOwner",
      "--author", "author-carol", "--owner", "owner-alice", "--json"]
    homeOwn (some ce.cleanDir) envOwn
  requireTrue s!"suite15 owner run 1 exits 10 parked (got {parkOwn.exitCode}, out={parkOwn.stdout}, err={parkOwn.stderr})"
    (parkOwn.exitCode == 10)
  let parkOwnEs ← expectObj "suite15 parkOwn" (← expectJson "suite15 parkOwn" parkOwn.stdout)
  let ownWtDir ← expectStrField "suite15 parkOwn" parkOwnEs "worktree_dir"
  let tParkedOwnMs ← IO.monoMsNow

  IO.sleep 4200

  writeText (ownWtDir ++ "/src/app.txt") "owner_timer_bug=0\nvalidated_boundary=true\n"
  let _ ← runGitChecked ownWtDir #["add", "-A"]
  let _ ← runGitChecked ownWtDir
    #["-c", "user.name=Test Owner", "-c", "user.email=owner@example.invalid",
      "-c", "commit.gpgsign=false", "commit", "-q", "-m", "fix: apply external fix for owner resume round timer"]

  try IO.FS.removeFile (System.FilePath.mk (agyOwn ++ "/review_entered")) catch _ => pure ()
  writeText (agyOwn ++ "/pause_on_review") "1"
  let tRespondLaunchMs ← IO.monoMsNow
  let ownChild ← IO.Process.spawn
    { cmd := ce.ptyRunner
      args := #[ce.vandvBin, "respond", "--repo", srcOwn, "--branch", "feat/round-timer-owner",
                "--action", "fix", "--external", "--actor", "owner-alice", "--owner", "owner-alice",
                "--fixer", "owner-alice", "--reason", "Applied external fix in gate worktree", "--json"]
      cwd := some (System.FilePath.mk ce.cleanDir)
      env := #[("VANDV_HOME", some homeOwn), ("TMPDIR", some ce.cleanDir), ("PATH", some pathOwn)]
      stdin := .null
      stdout := .piped
      stderr := .piped }
  let ownRevEntered ← waitForFile (agyOwn ++ "/review_entered") 400
  if !ownRevEntered then
    try IO.FS.removeFile (System.FilePath.mk (agyOwn ++ "/pause_on_review")) catch _ => pure ()
    let _ ← ownChild.kill
    let _ ← ownChild.wait
    failTest "suite15 owner resume never reached review_entered"

  let stOwnOut ← runVandv ce #["status", "--repo", srcOwn, "--branch", "feat/round-timer-owner", "--json"]
    homeOwn (some ce.cleanDir)
  let tProbeOwnMs ← IO.monoMsNow
  try IO.FS.removeFile (System.FilePath.mk (agyOwn ++ "/pause_on_review")) catch _ => pure ()
  let ownStdout ← ownChild.stdout.readToEnd
  let ownStderr ← ownChild.stderr.readToEnd
  let ownExit ← ownChild.wait
  requireTrue s!"suite15 PTY owner respond finishes cleanly (got {ownExit}, out={ownStdout}, err={ownStderr})"
    (ownExit == 10 && hasSubstring ownStdout "missingTwoPartClosure")

  requireTrue s!"suite15 owner resume status exit 0 (stderr={stOwnOut.stderr})" (stOwnOut.exitCode == 0)
  let stOwnRunEs ← expectObj "suite15 stOwn.run"
    (← expectField "suite15 stOwn" (← expectObj "suite15 stOwn" (← expectJson "suite15 stOwn" stOwnOut.stdout)) "run")
  assertWatchdogRunShape "suite15-owner-resume" stOwnRunEs
  requireTrue "suite15 owner resume liveness=working" ((← expectStrField "suite15-owner-resume" stOwnRunEs "liveness") == "working")
  let ownSteps ← expectArrField "suite15-owner-resume" stOwnRunEs "active_steps"
  requireTrue "suite15 owner resume has 1 active step" (ownSteps.length == 1)
  let ownStepEs ← expectObj "suite15-owner-resume.step" (ownSteps.head?.getD .null)
  requireTrue "suite15 owner resume step=review" ((← expectStrField "suite15-owner-resume.step" ownStepEs "step") == "review")
  let rSecOwn ← expectNatField "suite15-owner-resume.step" ownStepEs "round_active_seconds"
  let elapsedSinceParkOwnSec := (tProbeOwnMs - tParkedOwnMs) / 1000
  let sinceRespondSec := (tProbeOwnMs - tRespondLaunchMs) / 1000
  requireTrue s!"suite15 owner resume reset round_active_seconds (round_active={rSecOwn}s, since_respond={sinceRespondSec}s, since_park={elapsedSinceParkOwnSec}s)"
    (rSecOwn <= sinceRespondSec + 1 && rSecOwn + 3 <= elapsedSinceParkOwnSec)

  IO.println "CliTest Suite 15 (round_active_seconds reset on O17 authorResweep & Owner resume + intra-round preservation): OK"

public def main (args : List String) : IO UInt32 := do
  match args with
  | [vandvBin, ptyRunner, workDir, cleanDir, hostileTmp, fakeCliAgy, fakeDriverGh, fakeBaseGh] =>
    let ce : CliEnv :=
      { vandvBin, ptyRunner, workDir, cleanDir, hostileTmp, fakeCliAgy, fakeDriverGh, fakeBaseGh }
    testSuite1BinaryAndUsageSurface ce
    testSuite2ColdZeroFileCreationAndLatency ce
    testSuite3InitAndStageAndPromptHook ce
    testSuite4RunStatusLogsStatsEscapeGc ce
    testSuite5ParkedRespondAbortEject ce
    testSuite6SyncAndAdmit ce
    testSuite7DeadRunLivenessAndCoordSeparation ce
    testSuite8RuntimeTimeoutsAndPersistedOwnership ce
    testSuite9ConfigWiringParityAndDeletedKeys ce
    testSuite10PreEntryRemoteContainmentAndMidRunDiagnostics ce
    testSuite11PRTitleOverrideAndSynthesis ce
    testSuite12AuthorResweepEndToEnd ce
    testSuite13StatusAllNonTerminal ce
    testSuite14OrphanGcArchiveBeforeReap ce
    testSuite15RoundActiveSecondsReset ce
    IO.println "vandv-cli-test: all 15 black-box CLI suites passed"
    return 0
  | _ =>
    IO.eprintln "usage: vandv-cli-test <vandvBin> <ptyRunner> <workDir> <cleanDir> <hostileTmp> <fakeCliAgy> <fakeDriverGh> <fakeBaseGh>"
    return 2
