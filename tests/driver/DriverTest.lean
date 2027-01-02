module

import VandVShell.Driver

open VandVCore
open VandVShell
open VandVShell.Driver

def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"DriverTest FAILED: {msg}")

def requireTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    failTest label

def expectOk {α ε : Type} [Repr ε] (label : String) (r : Except ε α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => failTest s!"{label}: unexpected error {reprStr e}"

def expectErr {α ε : Type} (label : String) (r : Except ε α) : IO ε :=
  match r with
  | .ok _ => failTest s!"{label}: expected error, got ok"
  | .error e => pure e

def writeText (path content : String) : IO Unit := do
  let fp := System.FilePath.mk path
  if let some parent := fp.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile fp content

def readTextOrEmpty (path : String) : IO String := do
  try
    IO.FS.readFile (System.FilePath.mk path)
  catch _ =>
    return ""

def readCounterFile (dir name : String) : IO Nat := do
  let raw ← readTextOrEmpty (dir ++ "/count_" ++ name)
  return (trimStr raw).toNat?.getD 0

def mkSubDir (base label : String) : IO String := do
  let dir := base ++ "/" ++ label
  let _ ← expectOk s!"mkdir {label}" (← Posix.mkdir0700 dir true)
  return dir

def runGitSetup (dir : String) (args : Array String) : IO String := do
  let out ← IO.Process.output
    { cmd := "git"
      args := #["-C", dir] ++ args
      env := #[("GIT_CONFIG_NOSYSTEM", some "1"),
               ("GIT_CONFIG_GLOBAL", some "/dev/null"),
               ("GIT_TERMINAL_PROMPT", some "0"),
               ("GIT_DIR", none),
               ("GIT_WORK_TREE", none),
               ("GIT_SSH_COMMAND", none),
               ("GIT_ASKPASS", none),
               ("GIT_CONFIG_PARAMETERS", none),
               ("GIT_CONFIG_COUNT", none),
               ("GIT_EXTERNAL_DIFF", none),
               ("GIT_EXEC_PATH", none),
               ("LD_PRELOAD", none),
               ("DYLD_INSERT_LIBRARIES", none)] }
  if out.exitCode != 0 then
    failTest s!"git {args} in {dir} failed ({out.exitCode}): {out.stderr}"
  return trimStr out.stdout

def initBareAndWorkRepo (base label : String) (yamlContent : String) :
    IO (String × String × CommitSha) := do
  let root ← mkSubDir base label
  let remoteDir := root ++ "/origin.git"
  let srcDir := root ++ "/src"
  IO.FS.createDirAll (System.FilePath.mk remoteDir)
  IO.FS.createDirAll (System.FilePath.mk srcDir)
  let initBareOut ← IO.Process.output
    { cmd := "git", args := #["init", "-q", "--bare", "-b", "main", remoteDir]
      env := #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null")] }
  requireTrue s!"{label} init bare" (initBareOut.exitCode == 0)
  let initWorkOut ← IO.Process.output
    { cmd := "git", args := #["init", "-q", "-b", "main", srcDir]
      env := #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null")] }
  requireTrue s!"{label} init work" (initWorkOut.exitCode == 0)
  let _ ← runGitSetup srcDir #["config", "user.name", "Test Owner"]
  let _ ← runGitSetup srcDir #["config", "user.email", "owner@example.invalid"]
  let _ ← runGitSetup srcDir #["config", "commit.gpgsign", "false"]
  let _ ← runGitSetup srcDir #["remote", "add", "origin", remoteDir]
  writeText (srcDir ++ "/.vandv.yaml") yamlContent
  writeText (srcDir ++ "/src/app.txt") "initial=true\n"
  writeText (srcDir ++ "/docs/guide.md") "# Guide\n"
  let _ ← runGitSetup srcDir #["add", "-A"]
  let _ ← runGitSetup srcDir #["commit", "-q", "-m", "chore: initial repo config"]
  let _ ← runGitSetup srcDir #["push", "-q", "-u", "origin", "main"]
  let mainShaRaw ← runGitSetup srcDir #["rev-parse", "HEAD"]
  let mainSha ← expectOk s!"{label} main sha" (CommitSha.parse mainShaRaw)
  return (remoteDir, srcDir, mainSha)

def checkoutNewBranchAndCommit
    (srcDir branchName : String)
    (files : List (String × String))
    (msg : String) : IO CommitSha := do
  let _ ← runGitSetup srcDir #["checkout", "-q", "main"]
  let _ ← runGitSetup srcDir #["checkout", "-q", "-b", branchName]
  for (rel, content) in files do
    writeText (srcDir ++ "/" ++ rel) content
  let _ ← runGitSetup srcDir #["add", "-A"]
  let _ ← runGitSetup srcDir #["commit", "-q", "-m", msg]
  let shaRaw ← runGitSetup srcDir #["rev-parse", "HEAD"]
  expectOk s!"branch {branchName} sha" (CommitSha.parse shaRaw)

def resetFakeAgyDir (fakeAgyDir scenario : String) : IO Unit := do
  let entries ← (System.FilePath.mk fakeAgyDir).readDir
  for e in entries do
    try
      IO.FS.removeFile e.path
    catch _ =>
      pure ()
  writeText (fakeAgyDir ++ "/scenario") scenario

def mkGraphQLRollupJson (nodes : List JsonValue) : String :=
  renderJson (.obj [
    ("data", .obj [
      ("repository", .obj [
        ("object", .obj [
          ("statusCheckRollup", .obj [
            ("contexts", .obj [
              ("nodes", .arr nodes),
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

def mkCheckRunNode (name status : String) (conclusion? : Option String) : JsonValue :=
  let concVal : JsonValue := match conclusion? with | some c => .str c | none => .null
  .obj [
    ("__typename", .str "CheckRun"),
    ("name", .str name),
    ("status", .str status),
    ("conclusion", concVal),
    ("checkSuite", .obj [("app", .obj [("slug", .str "github-actions")])])
  ]

def seedPendingThenPassingCI (ghStateDir : String) : IO Unit := do
  writeText (ghStateDir ++ "/graphql_call_1.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify" "IN_PROGRESS" none])
  writeText (ghStateDir ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify" "COMPLETED" (some "SUCCESS")])

def seedImmediatePassingCI (ghStateDir : String) : IO Unit := do
  writeText (ghStateDir ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify" "COMPLETED" (some "SUCCESS")])

def seedExistingOpenPr
    (ghStateDir : String)
    (num : Nat)
    (branchName baseBranch headSha : String) : IO Unit := do
  let prUrl := s!"https://github.com/example-org/example-repo/pull/{num}"
  let prJson := renderJson (.obj [
    ("number", JsonValue.ofNat num),
    ("url", .str prUrl),
    ("state", .str "OPEN"),
    ("headRefName", .str branchName),
    ("baseRefName", .str baseBranch),
    ("headRefOid", .str headSha),
    ("title", .str s!"feat: existing PR for {branchName}"),
    ("body", .str "Initial summary before gate update.")
  ])
  writeText (ghStateDir ++ s!"/pr_{num}.json") prJson
  let listJson := renderJson (.arr [
    .obj [
      ("number", JsonValue.ofNat num),
      ("url", .str prUrl),
      ("baseRefName", .str baseBranch),
      ("headRefName", .str branchName),
      ("headRepositoryOwner", .obj [("login", .str "example-org")])
    ]
  ])
  writeText (ghStateDir ++ "/pr_list.json") listJson

structure TestHarnessEnv where
  workDir : String
  cleanDir : String
  fakeAgy : String
  fakeAgyDir : String
  fakeDriverGh : String
  fakeBaseGh : String

def mkCleanInteractiveEvidence : Auth.OwnerAuthEvidence :=
  { isStdinTty := true
    hasControllingTty := true
    selfPid := 5000
    ancestry :=
      [ { pid := 5000, ppid := 4000, command := "vandv-driver-test" }
      , { pid := 4000, ppid := 1, command := "zsh" }
      , { pid := 1, ppid := 0, command := "launchd" } ]
    envMarkers := []
    isSinglePathCommand := true }

def mkTestDriverConfig
    (env : TestHarnessEnv)
    (vandvHome srcDir remoteDir ghStateDir : String)
    (authProbe : IO Auth.OwnerAuthEvidence := pure mkCleanInteractiveEvidence)
    (beforeHook : Option (KernelState → EffectCommand → IO (Except DriverError Unit)) := none)
    (afterHook : Option (KernelState → EffectCommand → IO (Except DriverError Unit)) := none) :
    IO DriverConfig := do
  let checker ← expectOk "checker actor" (ActorId.parse "checker-indep")
  let fixer ← expectOk "fixer actor" (ActorId.parse "fixer-indep")
  let docEd ← expectOk "doc editor actor" (ActorId.parse "doc-editor-indep")
  let lintEd ← expectOk "lint editor actor" (ActorId.parse "lint-editor-indep")
  let fmtEd ← expectOk "formatter actor" (ActorId.parse "formatter-indep")
  let ghCfg : GitHub.GitHubConfig :=
    { ghExecutable := some env.fakeDriverGh
      host := "github.com"
      repoSlug := "example-org/example-repo"
      workDir := ghStateDir
      tempDir := some env.cleanDir
      commandTimeoutMs := 15000
      killGraceMs := 200
      maxTransientRetries := 1
      retryDelayMs := 1
      extraEnv :=
        [ ("FAKE_GH_STATE_DIR", ghStateDir)
        , ("FAKE_DRIVER_REMOTE_REPO", remoteDir)
        , ("FAKE_DRIVER_BASE_GH", env.fakeBaseGh) ] }
  let host := GitHub.mkHost ghCfg (fun _ => pure ())
  let harness := Agent.mkAgyHarness
    { binPath := some env.fakeAgy
      model := some "gemini-4-neon-xhigh" }
  return
    { vandvHome := vandvHome
      sourceRepoDir := srcDir
      remote := "origin"
      repoSlug := "example-org/example-repo"
      transports := [.file]
      admitConfig :=
        { vandvHome := vandvHome
          reservePolicy := .fixedBytes (512 * 1024 * 1024)
          physicalRamOverrideBytes := some (8 * 1024 * 1024 * 1024)
          pollIntervalMs := 10 }
      authProbe := some authProbe
      harness := harness
      host := host
      checkerActor := checker
      fixerActor := fixer
      docEditorActor := docEd
      lintEditorActor := lintEd
      formatterActor := fmtEd
      ciPollIntervalMs := 0
      repoCommandTimeoutMs := 30000
      agentTimeoutMs := 30000
      tempRootOverride := some env.cleanDir
      sleepMs := fun _ => pure ()
      beforeExecuteEffect := beforeHook
      afterExecuteEffect := afterHook }

def mkOwnership (repoStr : String) (owners : List String) : IO RepoOwnership := do
  let repo ← expectOk "ownership repo" (RepoId.parse repoStr)
  let parsed ← expectOk "ownership actors" (decodeActorList "owners" owners)
  return { repo := repo, owners := parsed, humanOnlyGovernance := false }

def loadRehydratedState (vandvHome : String) (ownership : RepoOwnership) :
    IO (KernelState × List JournalEntry) := do
  let store ← expectOk "open store ro" (← Store.openReadOnly vandvHome Store.defaultDbFileName)
  try
    let state ← expectOk "rehydrate" (← Store.rehydrateRepoStateReadOnly store ownership)
    let entries ← expectOk "load journal" (← Store.loadJournalEntriesFromDb store.db ownership.repo 0)
    return (state, entries)
  finally
    let _ ← store.close

def assertConsecutiveJournal (label : String) (entries : List JournalEntry) (expectedMax : Nat) : IO Unit := do
  requireTrue s!"{label} journal count == {expectedMax}" (entries.length == expectedMax)
  let mut expected := 1
  for e in entries do
    requireTrue s!"{label} seqNo {e.seqNo} == {expected}" (e.seqNo == expected)
    expected := expected + 1

def scenarioA0_DriverConfigDefaults (env : TestHarnessEnv) : IO Unit := do
  let checker ← expectOk "def checker actor" (ActorId.parse "checker-indep")
  let fixer ← expectOk "def fixer actor" (ActorId.parse "fixer-indep")
  let docEd ← expectOk "def doc actor" (ActorId.parse "doc-indep")
  let lintEd ← expectOk "def lint actor" (ActorId.parse "lint-indep")
  let fmtEd ← expectOk "def fmt actor" (ActorId.parse "fmt-indep")
  let ghCfg : GitHub.GitHubConfig :=
    { host := "github.com"
      repoSlug := "example-org/example-repo"
      workDir := env.workDir }
  let host := GitHub.mkHost ghCfg (fun _ => pure ())
  let harness := Agent.mkAgyHarness { binPath := some env.fakeAgy }
  let defCfg : DriverConfig :=
    { vandvHome := env.workDir
      sourceRepoDir := env.workDir
      repoSlug := "example-org/example-repo"
      admitConfig := { vandvHome := env.workDir }
      harness := harness
      host := host
      checkerActor := checker
      fixerActor := fixer
      docEditorActor := docEd
      lintEditorActor := lintEd
      formatterActor := fmtEd }
  requireTrue s!"default ciPollIntervalMs == 15000 (got {defCfg.ciPollIntervalMs})"
    (defCfg.ciPollIntervalMs == 15000)
  requireTrue s!"default repoCommandTimeoutMs == 1800000 (got {defCfg.repoCommandTimeoutMs})"
    (defCfg.repoCommandTimeoutMs == 1800000)
  requireTrue s!"default agentTimeoutMs == 1800000 (got {defCfg.agentTimeoutMs})"
    (defCfg.agentTimeoutMs == 1800000)
  requireTrue s!"default maxDriverSteps == 512 (got {defCfg.maxDriverSteps})"
    (defCfg.maxDriverSteps == 512)

def scenarioA_CleanPassAndFeatures (env : TestHarnessEnv) : IO Unit := do
  let yaml :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: false\n" ++
    "ignore_patterns:\n" ++
    "  - \"generated/**\"\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo VERIFY_PRIMARY_OK'\"\n" ++
    "  lint: \"sh -c 'grep -q clean_formatted_line src/app.txt && echo LINT_OK'\"\n" ++
    "  format: \"sh -c 'if grep -q TRAILING_SPACE src/app.txt; then printf clean_formatted_line\\\\n > src/app.txt; fi'\"\n" ++
    "heavy_steps:\n" ++
    "  verify:\n" ++
    "    memory: \"128MiB\"\n" ++
    "    limit: \"128MiB\"\n" ++
    "review:\n" ++
    "  path_instructions:\n" ++
    "    - path: \"generated/**\"\n" ++
    "      instructions: \"CHECK_GENERATED_RULE_42\"\n" ++
    "pr:\n" ++
    "  publish_intent: true\n"
  let (remoteDir, srcDir, _) ← initBareAndWorkRepo env.workDir "scen-a" yaml
  let headSha ← checkoutNewBranchAndCommit srcDir "feat/clean-a"
    [ ("src/app.txt", "TRAILING_SPACE\n")
    , ("generated/out.txt", "generated_payload=1\n") ]
    "feat: add unformatted app file and generated output"
  let vandvHome ← mkSubDir env.workDir "scen-a-home"
  let ghState ← mkSubDir env.workDir "scen-a-gh"
  seedPendingThenPassingCI ghState
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfg ← mkTestDriverConfig env vandvHome srcDir remoteDir ghState
  let rawReq : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-clean-a"
      runId := "run-clean-a"
      branch := "feat/clean-a"
      defaultBranch := "main"
      submittedHeadSha := headSha.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-clean-a"
            intent := "Add feature module and generated artifact cleanly"
            authorsAndFixers := ["author-a"] } ]
      nestedGateContext := false
      closingRefs := ["#42"] }

  let repoId ← expectOk "scen-a repoId" (RepoId.parse "example-org/example-repo")
  let holdRunId ← expectOk "scen-a holdRunId" (RunId.parse "run-holder-a")
  let contentionRef ← IO.mkRef false
  let _ ← expectOk "scen-a acquire holding lock"
    (← Locks.withBranchAndRunLease vandvHome repoId "feat/clean-a" holdRunId .failFastRun fun _ => do
      match ← runGate cfg rawReq with
      | .error (.lockError (.contentionRejected _ _)) =>
        contentionRef.set true
        return .ok ()
      | .error other => return .error (.invalidPath s!"expected contentionRejected, got {other.describe}")
      | .ok _ => return .error (.invalidPath "expected FailFast contention rejection"))
  requireTrue "scen-a FailFast contention rejected overlapping run" (← contentionRef.get)

  let res ← expectOk "scen-a runGate clean pass" (← runGate cfg rawReq)
  requireTrue s!"scen-a terminal status (got liveness={res.status.liveness.wireName}, parked={res.status.parked}, reasons={reprStr res.status.parkingReasons})"
    (res.status.liveness == .terminal && !res.status.parked)
  requireTrue "scen-a receipt passed without override" (res.receipt.passed && !res.receipt.passedWithOverride)
  requireTrue "scen-a prRef assigned" res.receipt.prRef.isSome
  requireTrue "scen-a worktree cleaned" res.worktreeDir.isNone
  requireTrue "scen-a head advanced by deterministic mechanical format"
    (res.receipt.validatedHead != some headSha)
  requireTrue "scen-a review ran twice (pre-format + post-format re-sweep)"
    ((← readCounterFile env.fakeAgyDir "review") == 2)
  let revPrompt ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_review_1.txt")
  requireTrue "scen-a path_instructions matched unfiltered generated/out.txt"
    (Host.containsSubstr revPrompt "CHECK_GENERATED_RULE_42")
  let revLs ← readTextOrEmpty (env.fakeAgyDir ++ "/ls_review_1.txt")
  requireTrue "scen-a isolated empty cwd under disable_project_settings"
    ((trimStr revLs).isEmpty)
  let verPrompt ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_verify_1.txt")
  requireTrue "scen-a verify prompt received commands.verify output"
    (Host.containsSubstr verPrompt "VERIFY_PRIMARY_OK")
  requireTrue "scen-a verify prompt includes strict claim element schema"
    (Host.containsSubstr verPrompt "\"evidence_or_reason\"" &&
     Host.containsSubstr verPrompt "\"tracked_by\"" &&
     Host.containsSubstr verPrompt "NO extra keys such as \"id\"")
  requireTrue "scen-a heavy_steps.verify ran via admission control"
    (Host.containsSubstr verPrompt "admitted: true")
  requireTrue "scen-a fake-gh created exactly 1 PR"
    ((← readCounterFile ghState "pr_create") == 1)
  requireTrue "scen-a fake-gh polled CI at least twice (pending -> passed)"
    ((← readCounterFile ghState "graphql") >= 2)
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]
  let (st, entries) ← loadRehydratedState vandvHome ownership
  requireTrue "scen-a zero confirmed defects (format exemption)"
    (st.ledger.totalConfirmedDefectsObserved == 0)
  requireTrue "scen-a pass1 clean count == 1"
    (st.ledger.pass1CleanChangeSets == 1 && st.ledger.totalPassedChangeSets == 1)
  assertConsecutiveJournal "scen-a" entries res.finalSeqNo

def scenarioA2_LintCoveredAndForbidTests (env : TestHarnessEnv) : IO Unit := do
  let yamlOk :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "rebase:\n" ++
    "  strategy: merge\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'echo MACHINE_PROOF_OK'\"\n" ++
    "verify:\n" ++
    "  tests_as_evidence:\n" ++
    "    policy: forbid\n" ++
    "    list_command: \"true\"\n" ++
    "lint:\n" ++
    "  covered_by_verify: true\n"
  let (remoteOk, srcOk, _) ← initBareAndWorkRepo env.workDir "scen-a2-ok" yamlOk
  let shaOk ← checkoutNewBranchAndCommit srcOk "feat/cov-ok"
    [("src/app.txt", "proved=true\n")] "feat: proved module"
  let _ ← runGitSetup srcOk #["checkout", "-q", "main"]
  writeText (srcOk ++ "/docs/upstream_note.md") "upstream main advance for merge strategy test\n"
  let _ ← runGitSetup srcOk #["add", "-A"]
  let _ ← runGitSetup srcOk #["commit", "-q", "-m", "chore: advance main for merge integration test"]
  let _ ← runGitSetup srcOk #["push", "-q", "origin", "main"]
  let _ ← runGitSetup srcOk #["checkout", "-q", "feat/cov-ok"]
  let homeOk ← mkSubDir env.workDir "scen-a2-ok-home"
  let ghOk ← mkSubDir env.workDir "scen-a2-ok-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgOk ← mkTestDriverConfig env homeOk srcOk remoteOk ghOk
  let reqOk : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-cov-ok"
      runId := "run-cov-ok"
      branch := "feat/cov-ok"
      defaultBranch := "main"
      submittedHeadSha := shaOk.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-cov-ok"
            intent := "Verify lint.covered_by_verify skips lint and no_ci skips CI polling"
            authorsAndFixers := ["author-a2"] } ]
      nestedGateContext := false }
  let resOk ← expectOk "scen-a2 covered_by_verify pass" (← runGate cfgOk reqOk)
  requireTrue "scen-a2 passed cleanly" (resOk.receipt.passed && resOk.worktreeDir.isNone)
  requireTrue "scen-a2 rebase.strategy=merge advanced head over diverged main"
    (resOk.receipt.validatedHead != some shaOk)
  requireTrue "scen-a2 lint step skipped" ((← readCounterFile env.fakeAgyDir "lint") == 0)
  requireTrue "scen-a2 no_ci skipped graphql polling" ((← readCounterFile ghOk "graphql") == 0)

  let yamlBad :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'echo MACHINE_PROOF_OK'\"\n" ++
    "verify:\n" ++
    "  tests_as_evidence:\n" ++
    "    policy: forbid\n" ++
    "    list_command: \"printf 'tests/forbidden_test.lean\\\\n'\"\n"
  let (remoteBad, srcBad, _) ← initBareAndWorkRepo env.workDir "scen-a2-bad" yamlBad
  let shaBad ← checkoutNewBranchAndCommit srcBad "feat/forbid-bad"
    [("src/app.txt", "bad_tests=true\n")] "feat: introduces forbidden tests"
  let homeBad ← mkSubDir env.workDir "scen-a2-bad-home"
  let ghBad ← mkSubDir env.workDir "scen-a2-bad-gh"
  resetFakeAgyDir env.fakeAgyDir "verify-forbid-try-go"
  let cfgBad ← mkTestDriverConfig env homeBad srcBad remoteBad ghBad
  let reqBad : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-forbid-bad"
      runId := "run-forbid-bad"
      branch := "feat/forbid-bad"
      defaultBranch := "main"
      submittedHeadSha := shaBad.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-forbid-bad"
            intent := "Confirm go verdict fails closed when unexpected tests exist under forbid"
            authorsAndFixers := ["author-a2"] } ]
      nestedGateContext := false }
  let errBad ← expectErr "scen-a2 forbid unexpected tests refuses go" (← runGate cfgBad reqBad)
  match errBad with
  | .agentError (.malformedOutputAfterCorrection _ _ _) => pure ()
  | other => failTest s!"scen-a2 expected malformedOutputAfterCorrection, got {other.describe}"

def scenarioB_DefectClosureAndDocDefect (env : TestHarnessEnv) : IO (String × String × String) := do
  let yaml :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: false\n" ++
    "auto_fix:\n" ++
    "  review: 2\n" ++
    "  document: 2\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo VERIFY_B_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remoteDir, srcDir, _) ← initBareAndWorkRepo env.workDir "scen-bc" yaml
  let vandvHome ← mkSubDir env.workDir "scen-bc-home"
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice", "owner-coord"]

  let shaB ← checkoutNewBranchAndCommit srcDir "feat/defect-b"
    [("src/app.txt", "needs_validation=true\n")] "feat: initial implementation needing bounds check"
  let _ ← runGitSetup srcDir #["push", "-q", "-u", "origin", "feat/defect-b"]
  let ghB ← mkSubDir env.workDir "scen-b-gh"
  seedExistingOpenPr ghB 42 "feat/defect-b" "main" shaB.value
  seedImmediatePassingCI ghB
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgB ← mkTestDriverConfig env vandvHome srcDir remoteDir ghB
  let reqB : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-defect-b"
      runId := "run-defect-b"
      branch := "feat/defect-b"
      defaultBranch := "main"
      submittedHeadSha := shaB.value
      repoOwners := ["owner-alice", "owner-coord"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-defect-b"
            intent := "Add handler with independent defect repair and pre-push attestation"
            authorsAndFixers := ["author-b"] } ]
      nestedGateContext := false }
  let resB ← expectOk "scen-b runGate defect -> repair -> attest -> publish" (← runGate cfgB reqB)
  requireTrue "scen-b terminal passedWithClosure" (resB.status.liveness == .terminal && resB.receipt.passed)
  requireTrue "scen-b no override used" (!resB.receipt.passedWithOverride)
  requireTrue "scen-b reused existing PR #42"
    (resB.receipt.prRef.map (·.value) == some "https://github.com/example-org/example-repo/pull/42")
  requireTrue "scen-b worktree cleaned" resB.worktreeDir.isNone
  let revCnt ← readCounterFile env.fakeAgyDir "review"
  let rcaCnt ← readCounterFile env.fakeAgyDir "rca"
  let fixCnt ← readCounterFile env.fakeAgyDir "fixer"
  let turnsLog ← readTextOrEmpty (env.fakeAgyDir ++ "/turns.log")
  requireTrue s!"scen-b review==2, rca==1, fixer==1 (got rev={revCnt}, rca={rcaCnt}, fix={fixCnt}, turns={reprStr turnsLog})"
    (revCnt == 2 && rcaCnt == 1 && fixCnt == 1)
  requireTrue "scen-b zero pr create, >= 2 PATCHes (pre-push attest + PR update)"
    ((← readCounterFile ghB "pr_create") == 0 && (← readCounterFile ghB "api_patch") >= 2)
  let (stB, _) ← loadRehydratedState vandvHome ownership
  requireTrue "scen-b recorded 1 confirmed defect and 1 fix rework round"
    (stB.ledger.totalConfirmedDefectsObserved == 1 && stB.ledger.totalFixReworkRounds == 1)

  let shaDoc ← checkoutNewBranchAndCommit srcDir "feat/doc-defect"
    [("docs/guide.md", "# Guide\nmissing contract details\n")] "docs: draft guide update"
  let ghDoc ← mkSubDir env.workDir "scen-doc-gh"
  seedImmediatePassingCI ghDoc
  resetFakeAgyDir env.fakeAgyDir "doc-factual-defect"
  let cfgDoc ← mkTestDriverConfig env vandvHome srcDir remoteDir ghDoc
  let reqDoc : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-doc-defect"
      runId := "run-doc-defect"
      branch := "feat/doc-defect"
      defaultBranch := "main"
      submittedHeadSha := shaDoc.value
      repoOwners := ["owner-alice", "owner-coord"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-doc-defect"
            intent := "Verify pass-1 factual documentation defect enters RCA and is never swallowed"
            authorsAndFixers := ["author-doc"] } ]
      nestedGateContext := false }
  let resDoc ← expectOk "scen-b2 pass-1 document factual defect" (← runGate cfgDoc reqDoc)
  requireTrue "scen-b2 passed after independent doc fix"
    (resDoc.status.liveness == .terminal && resDoc.receipt.passed && resDoc.worktreeDir.isNone)
  requireTrue "scen-b2 document ran twice, rca once, fixer once"
    ((← readCounterFile env.fakeAgyDir "document") == 2 &&
     (← readCounterFile env.fakeAgyDir "rca") == 1 &&
     (← readCounterFile env.fakeAgyDir "fixer") == 1)
  let (stDoc, _) ← loadRehydratedState vandvHome ownership
  requireTrue "scen-b2 total defects == 2 and rework rounds == 2"
    (stDoc.ledger.totalConfirmedDefectsObserved == 2 && stDoc.ledger.totalFixReworkRounds == 2)
  return (vandvHome, srcDir, remoteDir)

def scenarioC_OwnerAuthRespondAndAbort
    (env : TestHarnessEnv)
    (vandvHome srcDir remoteDir : String) : IO Unit := do
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice", "owner-coord"]
  let shaC ← checkoutNewBranchAndCommit srcDir "feat/owner-c"
    [("src/app.txt", "second_change_missing_check=true\n")] "feat: second change hitting deferred source"
  let ghC ← mkSubDir env.workDir "scen-c-gh"
  seedImmediatePassingCI ghC
  resetFakeAgyDir env.fakeAgyDir "repeat-defect-expire"
  let cfgC ← mkTestDriverConfig env vandvHome srcDir remoteDir ghC
  let reqC : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-owner-c"
      runId := "run-owner-c"
      branch := "feat/owner-c"
      defaultBranch := "main"
      submittedHeadSha := shaC.value
      repoOwners := ["owner-alice", "owner-coord"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-owner-c"
            intent := "Trigger deferred-source expiration and verify Owner auth and respond resume"
            authorsAndFixers := ["author-c", "owner-coord"] } ]
      nestedGateContext := false }
  let resCPark ← expectOk "scen-c runGate parks on expired deferral" (← runGate cfgC reqC)
  requireTrue "scen-c parked for Owner"
    (resCPark.status.liveness == .parked && resCPark.status.parked && !resCPark.receipt.passed)
  let hasExpiredReason := resCPark.status.parkingReasons.any fun
    | .deferredExpired _ => true
    | _ => false
  requireTrue "scen-c parking reason includes deferredExpired" hasExpiredReason

  let branchC ← expectOk "scen-c branch" (BranchRef.parse "feat/owner-c" "main")
  let runIdC ← expectOk "scen-c runId" (RunId.parse "run-owner-c")
  let ownerAlice ← expectOk "owner-alice" (ActorId.parse "owner-alice")
  let ownerCoord ← expectOk "owner-coord" (ActorId.parse "owner-coord")
  let authorC ← expectOk "author-c" (ActorId.parse "author-c")
  let defClass ← expectOk "defectClass" (DefectClass.parse "unvalidated-boundary-input")
  let defScope ← expectOk "scope" (SpecificScope.parseRepoFile "src/app.txt" true)
  let defSource ← expectOk "defectSource" (DefectSource.construct ownership.repo (some defClass) (some defScope))
  let riskRat ← expectOk "risk rationale"
    (NonVacuousRationale.parse "Owner explicitly accepts residual systemic boundary risk while enforcing repair")

  let seqBeforeRefusals := resCPark.finalSeqNo

  let cfgAgentEnv ← mkTestDriverConfig env vandvHome srcDir remoteDir ghC
    (authProbe := pure { mkCleanInteractiveEvidence with envMarkers := [("VANDV_AGENT_TURN", "1")] })
  let errEnv ← expectErr "scen-c refuse VANDV_AGENT_TURN"
    (← respondOwner cfgAgentEnv ownership branchC runIdC
      { actor := ownerAlice, principal := .humanOwner, payload := .acceptSystemicRisk defSource riskRat })
  match errEnv with
  | .authError (.nestedAgentEnvironment "VANDV_AGENT_TURN" "1") => pure ()
  | other => failTest s!"scen-c expected nestedAgentEnvironment, got {other.describe}"

  let cfgAgyAnc ← mkTestDriverConfig env vandvHome srcDir remoteDir ghC
    (authProbe := pure
      { mkCleanInteractiveEvidence with
        ancestry :=
          [ { pid := 5000, ppid := 4500, command := "vandv-driver-test" }
          , { pid := 4500, ppid := 1, command := "/usr/local/bin/agy" }
          , { pid := 1, ppid := 0, command := "launchd" } ] })
  let errAnc ← expectErr "scen-c refuse agy ancestry"
    (← respondOwner cfgAgyAnc ownership branchC runIdC
      { actor := ownerAlice, principal := .humanOwner, payload := .acceptSystemicRisk defSource riskRat })
  match errAnc with
  | .authError (.agentProcessAncestryDetected _ _ _) => pure ()
  | other => failTest s!"scen-c expected agentProcessAncestryDetected, got {other.describe}"

  let cfgNoTty ← mkTestDriverConfig env vandvHome srcDir remoteDir ghC
    (authProbe := pure { mkCleanInteractiveEvidence with isStdinTty := false, hasControllingTty := false })
  let errTty ← expectErr "scen-c refuse non-TTY"
    (← respondOwner cfgNoTty ownership branchC runIdC
      { actor := ownerAlice, principal := .humanOwner, payload := .acceptSystemicRisk defSource riskRat })
  match errTty with
  | .authError (.nonInteractiveTtyRequired false false) => pure ()
  | other => failTest s!"scen-c expected nonInteractiveTtyRequired, got {other.describe}"

  let errUnauth ← expectErr "scen-c refuse unauthorized non-owner"
    (← respondOwner cfgC ownership branchC runIdC
      { actor := authorC, principal := .authorizedOwnerCoordinator, payload := .acceptSystemicRisk defSource riskRat })
  match errUnauth with
  | .authError (.authorityRejected (.unauthorizedPrincipal _)) => pure ()
  | other => failTest s!"scen-c expected unauthorizedPrincipal, got {other.describe}"

  let errSelfAuth ← expectErr "scen-c refuse coordinator author self-authorization"
    (← respondOwner cfgC ownership branchC runIdC
      { actor := ownerCoord, principal := .authorizedOwnerCoordinator, payload := .acceptSystemicRisk defSource riskRat })
  match errSelfAuth with
  | .authError (.authorityRejected (.authorFixerConflict _)) => pure ()
  | other => failTest s!"scen-c expected authorFixerConflict, got {other.describe}"

  let (stAfterRefusals, _) ← loadRehydratedState vandvHome ownership
  requireTrue "scen-c refused owner calls did not advance journal seqNo"
    (stAfterRefusals.seqNo == seqBeforeRefusals)

  let (stBeforeOwner, _) ← loadRehydratedState vandvHome ownership
  let defectIdC ← match (findBranchRunByRunId? stBeforeOwner runIdC).bind (fun b => b.defects.head?) with
    | some d => pure d.defectId
    | none => failTest "scen-c expected open defect on parked run"
  let excRat ← expectOk "exception rationale"
    (NonVacuousRationale.parse "Owner explicitly approves scoped shipped exception for this Change after risk review")

  let resAccept ← expectOk "scen-c authenticated acceptSystemicRisk"
    (← respondOwner cfgC ownership branchC runIdC
      { actor := ownerAlice, principal := .humanOwner, payload := .acceptSystemicRisk defSource riskRat })
  requireTrue "scen-c parked awaiting instance closure after systemic accept"
    (resAccept.status.liveness == .parked && resAccept.finalSeqNo > seqBeforeRefusals)

  let resResumed ← expectOk "scen-c authenticated approveScopedShippedException resumes to pass"
    (← respondOwner cfgC ownership branchC runIdC
      { actor := ownerAlice, principal := .humanOwner, payload := .approveScopedShippedException defectIdC excRat })
  requireTrue s!"scen-c resumed run completed cleanly (liveness={resResumed.status.liveness.wireName}, reasons={reprStr resResumed.status.parkingReasons})"
    (resResumed.status.liveness == .terminal && resResumed.receipt.passed &&
     resResumed.receipt.passedWithOverride && resResumed.worktreeDir.isNone)
  requireTrue "scen-c created PR on resumed run"
    ((← readCounterFile ghC "pr_create") == 1)

def scenarioC2_AuthenticatedAbort (env : TestHarnessEnv) : IO Unit := do
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]
  let ownerAlice ← expectOk "owner-alice" (ActorId.parse "owner-alice")
  let yamlAbort :=
    "allow_repo_commands: false\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 0\n"
  let (remoteAb, srcAb, _) ← initBareAndWorkRepo env.workDir "scen-c-abort" yamlAbort
  let shaAb ← checkoutNewBranchAndCommit srcAb "feat/abort-c"
    [("src/app.txt", "abort_me=true\n")] "feat: branch to park and abort"
  let homeAb ← mkSubDir env.workDir "scen-c-abort-home"
  let ghAb ← mkSubDir env.workDir "scen-c-abort-gh"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgAb ← mkTestDriverConfig env homeAb srcAb remoteAb ghAb
  let reqAb : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-abort-c"
      runId := "run-abort-c"
      branch := "feat/abort-c"
      defaultBranch := "main"
      submittedHeadSha := shaAb.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-abort-c"
            intent := "Verify authenticated abortOwner cancels parked run and cleans worktree"
            authorsAndFixers := ["author-ab"] } ]
      nestedGateContext := false }
  let resAbPark ← expectOk "scen-c abort run parks" (← runGate cfgAb reqAb)
  requireTrue "scen-c abort run is parked" (resAbPark.status.liveness == .parked)
  let branchAb ← expectOk "scen-c abort branch" (BranchRef.parse "feat/abort-c" "main")
  let runIdAb ← expectOk "scen-c abort runId" (RunId.parse "run-abort-c")
  let resAborted ← expectOk "scen-c authenticated abortOwner"
    (← abortOwner cfgAb ownership branchAb runIdAb ownerAlice .humanOwner "owner cancelled superseded branch")
  requireTrue "scen-c aborted terminal with cleaned worktree"
    (resAborted.status.liveness == .terminal && !resAborted.receipt.passed && resAborted.worktreeDir.isNone)

def crashScenarioYaml : String :=
  "allow_repo_commands: true\n" ++
  "disable_project_settings: true\n" ++
  "no_ci: false\n" ++
  "commands:\n" ++
  "  verify: \"sh -c 'echo CRASH_VERIFY_OK'\"\n" ++
  "  lint: \"true\"\n"

def scenarioD1_CrashAfterPublishPr (env : TestHarnessEnv) : IO Unit := do
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]
  let (remoteD1, srcD1, _) ← initBareAndWorkRepo env.workDir "scen-d1" crashScenarioYaml
  let shaD1 ← checkoutNewBranchAndCommit srcD1 "feat/crash-d1"
    [("src/app.txt", "crash_d1=true\n")] "feat: test crash after PR creation"
  let homeD1 ← mkSubDir env.workDir "scen-d1-home"
  let ghD1 ← mkSubDir env.workDir "scen-d1-gh"
  seedImmediatePassingCI ghD1
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let afterPublishFault : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .publishPullRequest _ _ _ _ _ => pure (.error (.faultInjected "crash-after-publish-pr"))
      | _ => pure (.ok ())
  let cfgD1Crash ← mkTestDriverConfig env homeD1 srcD1 remoteD1 ghD1 (afterHook := some afterPublishFault)
  let reqD1 : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-crash-d1"
      runId := "run-crash-d1"
      branch := "feat/crash-d1"
      defaultBranch := "main"
      submittedHeadSha := shaD1.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-crash-d1"
            intent := "Verify post-PR-create crash reconciles without duplicate PR or journal entries"
            authorsAndFixers := ["author-d1"] } ]
      nestedGateContext := false
      closingRefs := ["#77"] }
  let errD1 ← expectErr "scen-d1 injected crash after publishPr" (← runGate cfgD1Crash reqD1)
  match errD1 with
  | .faultInjected "crash-after-publish-pr" => pure ()
  | other => failTest s!"scen-d1 expected faultInjected, got {other.describe}"
  requireTrue "scen-d1 PR was created once before crash" ((← readCounterFile ghD1 "pr_create") == 1)
  let runIdD1 ← expectOk "scen-d1 runId" (RunId.parse "run-crash-d1")
  let branchD1 ← expectOk "scen-d1 branch" (BranchRef.parse "feat/crash-d1" "main")
  let (stD1Mid, _) ← loadRehydratedState homeD1 ownership
  match projectPendingRecovery stD1Mid runIdD1 with
  | .probePendingEffect pend =>
    requireTrue "scen-d1 pending effect tag is publishPr" (pend.idempotencyKey.tag == .publishPr)
  | other => failTest s!"scen-d1 expected probePendingEffect(publishPr), got {reprStr other}"
  let cfgD1Rec ← mkTestDriverConfig env homeD1 srcD1 remoteD1 ghD1
  let resD1 ← expectOk "scen-d1 recoverAndDrive" (← recoverAndDrive cfgD1Rec ownership branchD1 runIdD1)
  requireTrue "scen-d1 recovered cleanly to terminal pass"
    (resD1.status.liveness == .terminal && resD1.receipt.passed && resD1.worktreeDir.isNone)
  requireTrue "scen-d1 zero duplicate PR created during recovery"
    ((← readCounterFile ghD1 "pr_create") == 1)
  let (_, entriesD1) ← loadRehydratedState homeD1 ownership
  assertConsecutiveJournal "scen-d1" entriesD1 resD1.finalSeqNo
  let resD1Idem ← expectOk "scen-d1 second recoverAndDrive is no-op"
    (← recoverAndDrive cfgD1Rec ownership branchD1 runIdD1)
  requireTrue "scen-d1 second recoverAndDrive did not advance seqNo"
    (resD1Idem.finalSeqNo == resD1.finalSeqNo)

def scenarioD2_CrashBeforePush (env : TestHarnessEnv) : IO Unit := do
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]
  let (remoteD2, srcD2, _) ← initBareAndWorkRepo env.workDir "scen-d2" crashScenarioYaml
  let shaD2 ← checkoutNewBranchAndCommit srcD2 "feat/crash-d2"
    [("src/app.txt", "crash_d2=true\n")] "feat: test crash before pushWithSafety"
  let _ ← runGitSetup srcD2 #["checkout", "-q", "main"]
  writeText (srcD2 ++ "/docs/rebase_note.md") "upstream main advance for rebase strategy test\n"
  let _ ← runGitSetup srcD2 #["add", "-A"]
  let _ ← runGitSetup srcD2 #["commit", "-q", "-m", "chore: advance main for rebase integration test"]
  let _ ← runGitSetup srcD2 #["push", "-q", "origin", "main"]
  let _ ← runGitSetup srcD2 #["checkout", "-q", "feat/crash-d2"]
  let homeD2 ← mkSubDir env.workDir "scen-d2-home"
  let ghD2 ← mkSubDir env.workDir "scen-d2-gh"
  seedImmediatePassingCI ghD2
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let beforePushFault : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .pushWithSafety _ _ => pure (.error (.faultInjected "crash-before-push"))
      | _ => pure (.ok ())
  let cfgD2Crash ← mkTestDriverConfig env homeD2 srcD2 remoteD2 ghD2 (beforeHook := some beforePushFault)
  let reqD2 : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-crash-d2"
      runId := "run-crash-d2"
      branch := "feat/crash-d2"
      defaultBranch := "main"
      submittedHeadSha := shaD2.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-crash-d2"
            intent := "Verify pre-push crash reconciles via ls-remote and retries CAS push"
            authorsAndFixers := ["author-d2"] } ]
      nestedGateContext := false }
  let errD2 ← expectErr "scen-d2 injected crash before push" (← runGate cfgD2Crash reqD2)
  match errD2 with
  | .faultInjected "crash-before-push" => pure ()
  | other => failTest s!"scen-d2 expected faultInjected, got {other.describe}"
  let runIdD2 ← expectOk "scen-d2 runId" (RunId.parse "run-crash-d2")
  let branchD2 ← expectOk "scen-d2 branch" (BranchRef.parse "feat/crash-d2" "main")
  let (stD2Mid, _) ← loadRehydratedState homeD2 ownership
  match projectPendingRecovery stD2Mid runIdD2 with
  | .probePendingEffect pend =>
    requireTrue "scen-d2 pending effect tag is pushSafety" (pend.idempotencyKey.tag == .pushSafety)
  | other => failTest s!"scen-d2 expected probePendingEffect(pushSafety), got {reprStr other}"
  let cfgD2Rec ← mkTestDriverConfig env homeD2 srcD2 remoteD2 ghD2
  let resD2 ← expectOk "scen-d2 recoverAndDrive" (← recoverAndDrive cfgD2Rec ownership branchD2 runIdD2)
  requireTrue "scen-d2 recovered push and completed cleanly"
    (resD2.status.liveness == .terminal && resD2.receipt.passed && resD2.worktreeDir.isNone)
  requireTrue "scen-d2 rebase.strategy=rebase advanced head over diverged main"
    (resD2.receipt.validatedHead != some shaD2)
  requireTrue "scen-d2 created PR once" ((← readCounterFile ghD2 "pr_create") == 1)
  let (_, entriesD2) ← loadRehydratedState homeD2 ownership
  assertConsecutiveJournal "scen-d2" entriesD2 resD2.finalSeqNo

def scenarioD3_CrashBeforeReview (env : TestHarnessEnv) : IO Unit := do
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]
  let (remoteD3, srcD3, _) ← initBareAndWorkRepo env.workDir "scen-d3" crashScenarioYaml
  let shaD3 ← checkoutNewBranchAndCommit srcD3 "feat/crash-d3"
    [("src/app.txt", "crash_d3=true\n")] "feat: test crash during read-only review turn"
  let homeD3 ← mkSubDir env.workDir "scen-d3-home"
  let ghD3 ← mkSubDir env.workDir "scen-d3-gh"
  seedImmediatePassingCI ghD3
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let beforeReviewFault : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .invokeNeutralizedAgent spec =>
        if spec.turnKind == .readOnlyReview then pure (.error (.faultInjected "crash-before-review"))
        else pure (.ok ())
      | _ => pure (.ok ())
  let cfgD3Crash ← mkTestDriverConfig env homeD3 srcD3 remoteD3 ghD3 (beforeHook := some beforeReviewFault)
  let reqD3 : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-crash-d3"
      runId := "run-crash-d3"
      branch := "feat/crash-d3"
      defaultBranch := "main"
      submittedHeadSha := shaD3.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-crash-d3"
            intent := "Verify interrupted read-only check step resumes via probeWorktreeAndResume"
            authorsAndFixers := ["author-d3"] } ]
      nestedGateContext := false }
  let errD3 ← expectErr "scen-d3 injected crash before review" (← runGate cfgD3Crash reqD3)
  match errD3 with
  | .faultInjected "crash-before-review" => pure ()
  | other => failTest s!"scen-d3 expected faultInjected, got {other.describe}"
  let runIdD3 ← expectOk "scen-d3 runId" (RunId.parse "run-crash-d3")
  let branchD3 ← expectOk "scen-d3 branch" (BranchRef.parse "feat/crash-d3" "main")
  let (stD3Mid, _) ← loadRehydratedState homeD3 ownership
  match projectPendingRecovery stD3Mid runIdD3 with
  | .probeWorktreeAndResume => pure ()
  | other => failTest s!"scen-d3 expected probeWorktreeAndResume, got {reprStr other}"
  let cfgD3Rec ← mkTestDriverConfig env homeD3 srcD3 remoteD3 ghD3
  let resD3 ← expectOk "scen-d3 recoverAndDrive" (← recoverAndDrive cfgD3Rec ownership branchD3 runIdD3)
  requireTrue "scen-d3 resumed review and completed cleanly"
    (resD3.status.liveness == .terminal && resD3.receipt.passed && resD3.worktreeDir.isNone)
  let (_, entriesD3) ← loadRehydratedState homeD3 ownership
  assertConsecutiveJournal "scen-d3" entriesD3 resD3.finalSeqNo

def scenarioE_BlockerRegressions (env : TestHarnessEnv) : IO Unit := do
  let yamlLintFail :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'echo VERIFY_OK'\"\n" ++
    "  lint: \"exit 1\"\n"
  let (remoteL1, srcL1, _) ← initBareAndWorkRepo env.workDir "scen-e1-lint-fail" yamlLintFail
  let shaL1 ← checkoutNewBranchAndCommit srcL1 "feat/lint-fail"
    [("src/app.txt", "lint_fail=true\n")] "feat: failing lint command"
  let homeL1 ← mkSubDir env.workDir "scen-e1-lint-fail-home"
  let ghL1 ← mkSubDir env.workDir "scen-e1-lint-fail-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgL1 ← mkTestDriverConfig env homeL1 srcL1 remoteL1 ghL1
  let reqL1 : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-lint-fail"
      runId := "run-lint-fail"
      branch := "feat/lint-fail"
      defaultBranch := "main"
      submittedHeadSha := shaL1.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-lint-fail"
            intent := "Verify failing commands.lint with empty lint findings fails closed"
            authorsAndFixers := ["author-e"] } ]
      nestedGateContext := false }
  let errL1 ← expectErr "scen-e1a failing lint with empty findings fails closed" (← runGate cfgL1 reqL1)
  match errL1 with
  | .invalidConfig msg =>
    requireTrue "scen-e1a mentions confirmed defect" (Host.containsSubstr msg "confirmed defect")
  | other => failTest s!"scen-e1a expected invalidConfig, got {other.describe}"

  let yamlLintMod :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'echo VERIFY_OK'\"\n" ++
    "  lint: \"sh -c 'printf lint_auto_edit\\\\n >> src/app.txt'\"\n"
  let (remoteL2, srcL2, _) ← initBareAndWorkRepo env.workDir "scen-e1-lint-mod" yamlLintMod
  let shaL2 ← checkoutNewBranchAndCommit srcL2 "feat/lint-mod"
    [("src/app.txt", "lint_mod=true\n")] "feat: pass-1 modifying lint command"
  let homeL2 ← mkSubDir env.workDir "scen-e1-lint-mod-home"
  let ghL2 ← mkSubDir env.workDir "scen-e1-lint-mod-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgL2 ← mkTestDriverConfig env homeL2 srcL2 remoteL2 ghL2
  let reqL2 : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-lint-mod"
      runId := "run-lint-mod"
      branch := "feat/lint-mod"
      defaultBranch := "main"
      submittedHeadSha := shaL2.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-lint-mod"
            intent := "Verify file-modifying commands.lint forwards modifiedPaths and fails closed without defect"
            authorsAndFixers := ["author-e"] } ]
      nestedGateContext := false }
  let errL2 ← expectErr "scen-e1b modifying lint without confirmed defect fails closed" (← runGate cfgL2 reqL2)
  match errL2 with
  | .invalidConfig _ => pure ()
  | other => failTest s!"scen-e1b expected invalidConfig, got {other.describe}"
  let lintPrompt ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_lint_1.txt")
  requireTrue "scen-e1b lint prompt includes Auto-modified paths src/app.txt"
    (Host.containsSubstr lintPrompt "Auto-modified paths:\n- src/app.txt")

  let yamlDocFlake :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'echo VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remoteDf, srcDf, _) ← initBareAndWorkRepo env.workDir "scen-e1-doc-flake" yamlDocFlake
  let shaDf ← checkoutNewBranchAndCommit srcDf "feat/doc-flake"
    [("src/app.txt", "doc_flake=true\n")] "feat: document flake test"
  let homeDf ← mkSubDir env.workDir "scen-e1-doc-flake-home"
  let ghDf ← mkSubDir env.workDir "scen-e1-doc-flake-gh"
  resetFakeAgyDir env.fakeAgyDir "doc-flake"
  let cfgDf ← mkTestDriverConfig env homeDf srcDf remoteDf ghDf
  let reqDf : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-doc-flake"
      runId := "run-doc-flake"
      branch := "feat/doc-flake"
      defaultBranch := "main"
      submittedHeadSha := shaDf.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-doc-flake"
            intent := "Verify document infrastructure flake is never silently swallowed as clean"
            authorsAndFixers := ["author-e"] } ]
      nestedGateContext := false }
  let errDf ← expectErr "scen-e1c document flake fails closed" (← runGate cfgDf reqDf)
  match errDf with
  | .invalidConfig msg =>
    requireTrue "scen-e1c mentions infrastructure flake" (Host.containsSubstr msg "infrastructure flake")
  | other => failTest s!"scen-e1c expected invalidConfig, got {other.describe}"

def scenarioE2_PrBaseBranchAndSymlinkWorktree (env : TestHarnessEnv) : IO Unit := do
  let yamlRel :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "pr:\n" ++
    "  base_branch: \"release/v1\"\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'echo REL_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remoteRel, srcRel, _) ← initBareAndWorkRepo env.workDir "scen-e2-base" yamlRel
  let _ ← checkoutNewBranchAndCommit srcRel "release/v1"
    [("release_only/base_file.txt", "release base file\n")] "chore: create diverged release/v1 base"
  let _ ← runGitSetup srcRel #["push", "-q", "-u", "origin", "release/v1"]
  let _ ← runGitSetup srcRel #["checkout", "-q", "-b", "feat/rel-change"]
  writeText (srcRel ++ "/src/app.txt") "release_feature=true\n"
  let _ ← runGitSetup srcRel #["add", "-A"]
  let _ ← runGitSetup srcRel #["commit", "-q", "-m", "feat: targeted change on release/v1"]
  let shaRelRaw ← runGitSetup srcRel #["rev-parse", "HEAD"]
  let shaRel ← expectOk "scen-e2 rel sha" (CommitSha.parse shaRelRaw)
  let homeRel ← mkSubDir env.workDir "scen-e2-base-home"
  let ghRel ← mkSubDir env.workDir "scen-e2-base-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgRel ← mkTestDriverConfig env homeRel srcRel remoteRel ghRel
  let reqRel : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-rel-base"
      runId := "run-rel-base"
      branch := "feat/rel-change"
      defaultBranch := "main"
      submittedHeadSha := shaRel.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-rel-base"
            intent := "Verify pr.base_branch excludes unrelated release base files from allChangedPaths"
            authorsAndFixers := ["author-e2"] } ]
      nestedGateContext := false }
  let resRel ← expectOk "scen-e2 pr.base_branch runGate" (← runGate cfgRel reqRel)
  requireTrue "scen-e2 passed cleanly" (resRel.status.liveness == .terminal && resRel.receipt.passed)
  let revPromptRel ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_review_1.txt")
  requireTrue "scen-e2 allChangedPaths includes src/app.txt"
    (Host.containsSubstr revPromptRel "- src/app.txt")
  requireTrue "scen-e2 allChangedPaths excludes release_only/base_file.txt"
    (!Host.containsSubstr revPromptRel "release_only/base_file.txt")

  let yamlSym :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  prepare: \"touch pwned.marker\"\n" ++
    "  verify: \"true\"\n" ++
    "  lint: \"true\"\n"
  let (remoteSym, srcSym, _) ← initBareAndWorkRepo env.workDir "scen-e3-sym" yamlSym
  let shaSym ← checkoutNewBranchAndCommit srcSym "feat/sym-wt"
    [("src/app.txt", "sym_wt=true\n")] "feat: test symlink worktree refusal"
  let homeSym ← mkSubDir env.workDir "scen-e3-sym-home"
  let ghSym ← mkSubDir env.workDir "scen-e3-sym-gh"
  let outsideTarget ← mkSubDir env.workDir "scen-e3-outside-target"
  let repoIdSym ← expectOk "scen-e3 repo" (RepoId.parse "example-org/example-repo")
  let runIdSym ← expectOk "scen-e3 runId" (RunId.parse "run-sym-wt")
  let pathsSym ← expectOk "scen-e3 paths" (resolveDriverPaths homeSym repoIdSym)
  let wtNameSym ← expectOk "scen-e3 wtName" (worktreeNameForRun repoIdSym runIdSym)
  let _ ← expectOk "scen-e3 mkdir wt root" (← Posix.mkdir0700 pathsSym.worktreesRootDir true)
  let _ ← expectOk "scen-e3 mkdir wt parent" (← Posix.mkdir0700 pathsSym.worktreeParentDir true)
  let symWtPath := worktreeDirForId pathsSym wtNameSym
  let lnOut ← IO.Process.output { cmd := "ln", args := #["-s", outsideTarget, symWtPath] }
  requireTrue "scen-e3 created symlink at wtDir" (lnOut.exitCode == 0)
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgSym ← mkTestDriverConfig env homeSym srcSym remoteSym ghSym
  let reqSym : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-sym-wt"
      runId := "run-sym-wt"
      branch := "feat/sym-wt"
      defaultBranch := "main"
      submittedHeadSha := shaSym.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-sym-wt"
            intent := "Verify pre-existing symlink at worktree path is refused before commands.prepare"
            authorsAndFixers := ["author-e3"] } ]
      nestedGateContext := false }
  let resSym ← expectOk "scen-e3 runGate parks on symlink worktree refusal" (← runGate cfgSym reqSym)
  requireTrue "scen-e3 parked fail-closed without passing"
    (resSym.status.liveness == .parked && !resSym.receipt.passed)
  let pwnedExists ← (System.FilePath.mk (outsideTarget ++ "/pwned.marker")).pathExists
  requireTrue "scen-e3 commands.prepare never executed inside symlink target" (!pwnedExists)

def mkSimpleReq (tag branchName : String) (sha : CommitSha) (intent : String) : RawGateEntryRequest :=
  { repoId := "example-org/example-repo"
    changeSetId := "cs-" ++ tag
    runId := "run-" ++ tag
    branch := branchName
    defaultBranch := "main"
    submittedHeadSha := sha.value
    repoOwners := ["owner-alice"]
    humanOnlyGovernance := false
    changes :=
      [ { changeId := "chg-" ++ tag
          intent := intent
          authorsAndFixers := ["author-" ++ tag] } ]
    nestedGateContext := false }

def scenarioF1_ConfinementBranchLeaseAndRecoveryDiff (env : TestHarnessEnv) : IO Unit := do
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]
  let ownerAlice ← expectOk "scen-f1 owner" (ActorId.parse "owner-alice")

  let yamlSymVer :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"touch verify_pwned.marker\"\n" ++
    "  lint: \"true\"\n"
  let (remSv, srcSv, _) ← initBareAndWorkRepo env.workDir "scen-f1-symver" yamlSymVer
  let shaSv ← checkoutNewBranchAndCommit srcSv "feat/f1-symver"
    [("src/app.txt", "symver=true\n")] "feat: test active worktree symlink before verify"
  let homeSv ← mkSubDir env.workDir "scen-f1-symver-home"
  let ghSv ← mkSubDir env.workDir "scen-f1-symver-gh"
  let outsideSv ← mkSubDir env.workDir "scen-f1-symver-outside"
  let repoId ← expectOk "scen-f1 repo" (RepoId.parse "example-org/example-repo")
  let runIdSv ← expectOk "scen-f1 runId sv" (RunId.parse "run-f1-symver")
  let pathsSv ← expectOk "scen-f1 paths sv" (resolveDriverPaths homeSv repoId)
  let wtNameSv ← expectOk "scen-f1 wtName sv" (worktreeNameForRun repoId runIdSv)
  let wtPathSv := worktreeDirForId pathsSv wtNameSv
  let swapToSymlink : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .runTrustedCommand _ .verify _ => do
        let mvOut ← IO.Process.output { cmd := "mv", args := #[wtPathSv, wtPathSv ++ ".moved"] }
        if mvOut.exitCode != 0 then
          return .error (.ioError "mv" mvOut.stderr)
        let lnOut ← IO.Process.output { cmd := "ln", args := #["-s", outsideSv, wtPathSv] }
        if lnOut.exitCode != 0 then
          return .error (.ioError "ln" lnOut.stderr)
        return .ok ()
      | _ => return .ok ()
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgSv ← mkTestDriverConfig env homeSv srcSv remSv ghSv (beforeHook := some swapToSymlink)
  let errSv ← expectErr "scen-f1a mid-run symlink before verify refused"
    (← runGate cfgSv (mkSimpleReq "f1-symver" "feat/f1-symver" shaSv "Refuse symlink active worktree on verify"))
  match errSv with
  | .posixError _ .symlinkRefused => pure ()
  | other => failTest s!"scen-f1a expected symlinkRefused, got {other.describe}"
  let verPwned ← (System.FilePath.mk (outsideSv ++ "/verify_pwned.marker")).pathExists
  requireTrue "scen-f1a verify command never executed inside symlink target" (!verPwned)

  let (remPr, srcPr, _) ← initBareAndWorkRepo env.workDir "scen-f1-prep" crashScenarioYaml
  let shaPr ← checkoutNewBranchAndCommit srcPr "feat/f1-prep"
    [("src/app.txt", "prep=true\n")] "feat: test prepareWorktree recovery verifyGitConfig"
  let homePr ← mkSubDir env.workDir "scen-f1-prep-home"
  let ghPr ← mkSubDir env.workDir "scen-f1-prep-gh"
  let beforePrepFault : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .prepareWorktree _ _ _ _ => pure (.error (.faultInjected "crash-before-prepare"))
      | _ => pure (.ok ())
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgPrCrash ← mkTestDriverConfig env homePr srcPr remPr ghPr (beforeHook := some beforePrepFault)
  let _ ← expectErr "scen-f1b crash before prepareWorktree"
    (← runGate cfgPrCrash (mkSimpleReq "f1-prep" "feat/f1-prep" shaPr "Verify prepareWorktree recovery checks git config"))
  let runIdPr ← expectOk "scen-f1b runId" (RunId.parse "run-f1-prep")
  let branchPr ← expectOk "scen-f1b branch" (BranchRef.parse "feat/f1-prep" "main")
  let pathsPr ← expectOk "scen-f1b paths" (resolveDriverPaths homePr repoId)
  let wtNamePr ← expectOk "scen-f1b wtName" (worktreeNameForRun repoId runIdPr)
  let bogusWtPr := worktreeDirForId pathsPr wtNamePr
  IO.FS.createDirAll (System.FilePath.mk bogusWtPr)
  let initBogus ← IO.Process.output
    { cmd := "git", args := #["init", "-q", "-b", "main", bogusWtPr]
      env := #[("GIT_CONFIG_NOSYSTEM", some "1"), ("GIT_CONFIG_GLOBAL", some "/dev/null")] }
  requireTrue "scen-f1b init unrelated repo at wtDir" (initBogus.exitCode == 0)
  writeText (bogusWtPr ++ "/unrelated.txt") "rogue\n"
  let _ ← runGitSetup bogusWtPr #["add", "-A"]
  let _ ← runGitSetup bogusWtPr #["-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-q", "--no-gpg-sign", "-m", "chore: unrelated repo commit"]
  let cfgPrRec ← mkTestDriverConfig env homePr srcPr remPr ghPr
  let errPrRec ← expectErr "scen-f1b prepareWorktree recovery refuses unrelated repo"
    (← recoverAndDrive cfgPrRec ownership branchPr runIdPr)
  match errPrRec with
  | .gitError (.invalidGitDir _ reason) =>
    requireTrue "scen-f1b invalidGitDir mentions commonDir" (Host.containsSubstr reason "commonDir")
  | other => failTest s!"scen-f1b expected invalidGitDir from verifyGitConfig:=true, got {other.describe}"

  let wrongBranch ← expectOk "scen-f1c wrong branch" (BranchRef.parse "feat/f1-wrong" "main")
  let (stBeforeMismatch, _) ← loadRehydratedState homePr ownership
  let errRecMis ← expectErr "scen-f1c recoverAndDrive branch mismatch"
    (← recoverAndDrive cfgPrRec ownership wrongBranch runIdPr)
  match errRecMis with
  | .domainRejection (.branchMismatch "feat/f1-prep" "feat/f1-wrong") => pure ()
  | other => failTest s!"scen-f1c expected branchMismatch on recoverAndDrive, got {other.describe}"
  let errRespMis ← expectErr "scen-f1c respondOwner branch mismatch"
    (← respondOwner cfgPrRec ownership wrongBranch runIdPr
      { actor := ownerAlice, principal := .humanOwner, payload := .retryParkedStep })
  match errRespMis with
  | .domainRejection (.branchMismatch "feat/f1-prep" "feat/f1-wrong") => pure ()
  | other => failTest s!"scen-f1c expected branchMismatch on respondOwner, got {other.describe}"
  let errAbMis ← expectErr "scen-f1c abortOwner branch mismatch"
    (← abortOwner cfgPrRec ownership wrongBranch runIdPr ownerAlice .humanOwner "mismatched abort")
  match errAbMis with
  | .domainRejection (.branchMismatch "feat/f1-prep" "feat/f1-wrong") => pure ()
  | other => failTest s!"scen-f1c expected branchMismatch on abortOwner, got {other.describe}"
  let (stAfterMismatch, _) ← loadRehydratedState homePr ownership
  requireTrue "scen-f1c branchMismatch refusals did not advance seqNo"
    (stAfterMismatch.seqNo == stBeforeMismatch.seqNo)

  let yamlFix :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 2\n" ++
    "commands:\n" ++
    "  verify: \"true\"\n" ++
    "  lint: \"true\"\n"
  let (remRd, srcRd, _) ← initBareAndWorkRepo env.workDir "scen-f1-recdiff" yamlFix
  let bulkRdFiles :=
    ("src/app.txt", "recdiff=true\n") ::
    (List.range 100).map fun i =>
      (s!"bulk/long_diff_path_entry_{i}_abcdefghijklmnopqrstuvwxyz_0123456789.txt", "x\n")
  let shaRd ← checkoutNewBranchAndCommit srcRd "feat/f1-recdiff"
    bulkRdFiles "feat: test recovery diff error propagation"
  let homeRd ← mkSubDir env.workDir "scen-f1-recdiff-home"
  let ghRd ← mkSubDir env.workDir "scen-f1-recdiff-gh"
  let beforeFixFault : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .invokeNeutralizedAgent spec =>
        match spec.turnKind with
        | .fixerRepair _ _ => pure (.error (.faultInjected "crash-before-fixer"))
        | _ => pure (.ok ())
      | _ => pure (.ok ())
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgRdCrash ← mkTestDriverConfig env homeRd srcRd remRd ghRd (beforeHook := some beforeFixFault)
  let _ ← expectErr "scen-f1d crash before fixerRepair"
    (← runGate cfgRdCrash (mkSimpleReq "f1-recdiff" "feat/f1-recdiff" shaRd "Verify repair recovery propagates diff errors"))
  let runIdRd ← expectOk "scen-f1d runId" (RunId.parse "run-f1-recdiff")
  let branchRd ← expectOk "scen-f1d branch" (BranchRef.parse "feat/f1-recdiff" "main")
  let pathsRd ← expectOk "scen-f1d paths" (resolveDriverPaths homeRd repoId)
  let wtNameRd ← expectOk "scen-f1d wtName" (worktreeNameForRun repoId runIdRd)
  let wtPathRd := worktreeDirForId pathsRd wtNameRd
  let _ ← runGitSetup wtPathRd #["rm", "-q", "-r", "bulk"]
  let _ ← runGitSetup wtPathRd #["-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-q", "--no-gpg-sign", "-m", "fix: remove bulk files triggering diff limit"]
  let cfgRdSmallOut ← mkTestDriverConfig env homeRd srcRd remRd ghRd
  let cfgRdTight := { cfgRdSmallOut with gitConfig := { cfgRdSmallOut.gitConfig with maxOutputBytes := 4096 } }
  let preCleanRd ← expectOk "scen-f1d probeWorktreeCleanliness succeeds under 4096 limit"
    (← Git.probeWorktreeCleanliness cfgRdTight.gitConfig wtPathRd)
  requireTrue "scen-f1d worktree is clean under 4096 limit" (preCleanRd == .clean)
  let errRdRec ← expectErr "scen-f1d repair recovery propagates diffNamesBetween error"
    (← recoverAndDrive cfgRdTight ownership branchRd runIdRd)
  match errRdRec with
  | .gitError (.outputTooLarge _ 4096) => pure ()
  | other => failTest s!"scen-f1d expected outputTooLarge(4096) from repair recovery diff, got {other.describe}"

  let (remRb, srcRb, _) ← initBareAndWorkRepo env.workDir "scen-f1-recreb" crashScenarioYaml
  let bulkRbFiles :=
    ("src/app.txt", "recreb=true\n") ::
    (List.range 100).map fun i =>
      (s!"bulk/long_rebase_path_entry_{i}_abcdefghijklmnopqrstuvwxyz_0123456789.txt", "x\n")
  let shaRb ← checkoutNewBranchAndCommit srcRb "feat/f1-recreb"
    bulkRbFiles "feat: test rebase recovery diff error propagation"
  let homeRb ← mkSubDir env.workDir "scen-f1-recreb-home"
  let ghRb ← mkSubDir env.workDir "scen-f1-recreb-gh"
  let beforeRebaseFault : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .runTrustedCommand _ .rebase _ => pure (.error (.faultInjected "crash-before-rebase"))
      | _ => pure (.ok ())
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgRbCrash ← mkTestDriverConfig env homeRb srcRb remRb ghRb (beforeHook := some beforeRebaseFault)
  let _ ← expectErr "scen-f1e crash before rebase"
    (← runGate cfgRbCrash (mkSimpleReq "f1-recreb" "feat/f1-recreb" shaRb "Verify rebase recovery propagates diff errors"))
  let runIdRb ← expectOk "scen-f1e runId" (RunId.parse "run-f1-recreb")
  let branchRb ← expectOk "scen-f1e branch" (BranchRef.parse "feat/f1-recreb" "main")
  let pathsRb ← expectOk "scen-f1e paths" (resolveDriverPaths homeRb repoId)
  let wtNameRb ← expectOk "scen-f1e wtName" (worktreeNameForRun repoId runIdRb)
  let wtPathRb := worktreeDirForId pathsRb wtNameRb
  let _ ← runGitSetup wtPathRb #["rm", "-q", "-r", "bulk"]
  let _ ← runGitSetup wtPathRb #["-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-q", "--no-gpg-sign", "-m", "chore: remove bulk files triggering rebase diff limit"]
  let cfgRbSmallOut ← mkTestDriverConfig env homeRb srcRb remRb ghRb
  let cfgRbTight := { cfgRbSmallOut with gitConfig := { cfgRbSmallOut.gitConfig with maxOutputBytes := 4096 } }
  let preCleanRb ← expectOk "scen-f1e probeWorktreeCleanliness succeeds under 4096 limit"
    (← Git.probeWorktreeCleanliness cfgRbTight.gitConfig wtPathRb)
  requireTrue "scen-f1e worktree is clean under 4096 limit" (preCleanRb == .clean)
  let errRbRec ← expectErr "scen-f1e rebase recovery propagates diffNamesBetween error"
    (← recoverAndDrive cfgRbTight ownership branchRb runIdRb)
  match errRbRec with
  | .gitError (.outputTooLarge _ 4096) => pure ()
  | other => failTest s!"scen-f1e expected outputTooLarge(4096) from rebase recovery diff, got {other.describe}"

def scenarioF2_DocLintRcaCommandsAndPublishCleanup (env : TestHarnessEnv) : IO Unit := do
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]
  let ownerAlice ← expectOk "scen-f2 owner" (ActorId.parse "owner-alice")
  let repoId ← expectOk "scen-f2 repo" (RepoId.parse "example-org/example-repo")

  let yamlDoc :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"true\"\n" ++
    "  lint: \"true\"\n"
  let (remD, srcD, _) ← initBareAndWorkRepo env.workDir "scen-f2-doc" yamlDoc
  let shaDw ← checkoutNewBranchAndCommit srcD "feat/f2-doc-wrong"
    [("docs/guide.md", "# Guide\nwrong sha\n")] "docs: wrong head test"
  let homeDw ← mkSubDir env.workDir "scen-f2-doc-wrong-home"
  let ghDw ← mkSubDir env.workDir "scen-f2-doc-wrong-gh"
  resetFakeAgyDir env.fakeAgyDir "doc-wrong-head"
  let cfgDw ← mkTestDriverConfig env homeDw srcD remD ghDw
  let errDw ← expectErr "scen-f2a document wrong head_sha rejected"
    (← runGate cfgDw (mkSimpleReq "f2-dw" "feat/f2-doc-wrong" shaDw "Reject document mismatched head_sha"))
  match errDw with
  | .agentError (.malformedOutputAfterCorrection (.schemaViolation "document_output.head_sha" _) (.schemaViolation "document_output.head_sha" _) _) => pure ()
  | other => failTest s!"scen-f2a expected document_output.head_sha schemaViolation, got {other.describe}"

  let shaD2 ← checkoutNewBranchAndCommit srcD "feat/f2-doc-two"
    [("docs/guide.md", "# Guide\ntwo defects\n")] "docs: two defects test"
  let homeD2 ← mkSubDir env.workDir "scen-f2-doc-two-home"
  let ghD2 ← mkSubDir env.workDir "scen-f2-doc-two-gh"
  resetFakeAgyDir env.fakeAgyDir "doc-two-defects"
  let cfgD2 ← mkTestDriverConfig env homeD2 srcD remD ghD2
  let resD2 ← expectOk "scen-f2b document >1 confirmed defects ingested in one pass"
    (← runGate cfgD2 (mkSimpleReq "f2-d2" "feat/f2-doc-two" shaD2 "Ingest multiple document confirmed defects in one pass"))
  requireTrue s!"scen-f2b parked on externalFixRequired with 2 open defects (open={resD2.status.openDefectCount}, reasons={reprStr resD2.status.parkingReasons})"
    (resD2.status.parked && resD2.status.openDefectCount == 2 &&
     resD2.status.parkingReasons.any fun | .externalFixRequired _ _ => true | _ => false)
  let (stD2, _) ← loadRehydratedState homeD2 ownership
  requireTrue "scen-f2b ledger recorded both document defects in one turn"
    (stD2.ledger.totalConfirmedDefectsObserved == 2 &&
     (← readCounterFile env.fakeAgyDir "document") == 1 &&
     (← readCounterFile env.fakeAgyDir "rca") == 1)

  let yamlLintAgent :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"true\"\n"
  let (remLa, srcLa, _) ← initBareAndWorkRepo env.workDir "scen-f2-lint" yamlLintAgent
  let shaLw ← checkoutNewBranchAndCommit srcLa "feat/f2-lint-wrong"
    [("src/app.txt", "lint_wrong=true\n")] "feat: lint wrong head_sha"
  let homeLw ← mkSubDir env.workDir "scen-f2-lint-wrong-home"
  let ghLw ← mkSubDir env.workDir "scen-f2-lint-wrong-gh"
  resetFakeAgyDir env.fakeAgyDir "lint-wrong-head"
  let cfgLw ← mkTestDriverConfig env homeLw srcLa remLa ghLw
  let errLw ← expectErr "scen-f2c lint wrong head_sha rejected"
    (← runGate cfgLw (mkSimpleReq "f2-lw" "feat/f2-lint-wrong" shaLw "Reject lint mismatched head_sha"))
  match errLw with
  | .agentError (.malformedOutputAfterCorrection (.schemaViolation "lint_output.head_sha" _) (.schemaViolation "lint_output.head_sha" _) _) => pure ()
  | other => failTest s!"scen-f2c expected lint_output.head_sha schemaViolation, got {other.describe}"

  let shaL2 ← checkoutNewBranchAndCommit srcLa "feat/f2-lint-two"
    [("src/app.txt", "lint_two=true\n")] "feat: lint two defects"
  let homeL2 ← mkSubDir env.workDir "scen-f2-lint-two-home"
  let ghL2 ← mkSubDir env.workDir "scen-f2-lint-two-gh"
  resetFakeAgyDir env.fakeAgyDir "lint-two-defects"
  let cfgL2 ← mkTestDriverConfig env homeL2 srcLa remLa ghL2
  let resL2 ← expectOk "scen-f2d lint >1 confirmed defects ingested in one pass"
    (← runGate cfgL2 (mkSimpleReq "f2-l2" "feat/f2-lint-two" shaL2 "Ingest multiple lint confirmed defects in one pass"))
  requireTrue s!"scen-f2d parked on externalFixRequired with 2 open defects (open={resL2.status.openDefectCount}, reasons={reprStr resL2.status.parkingReasons})"
    (resL2.status.parked && resL2.status.openDefectCount == 2 &&
     resL2.status.parkingReasons.any fun | .externalFixRequired _ _ => true | _ => false)
  let (stL2, _) ← loadRehydratedState homeL2 ownership
  requireTrue "scen-f2d ledger recorded both lint defects in one turn"
    (stL2.ledger.totalConfirmedDefectsObserved == 2 &&
     (← readCounterFile env.fakeAgyDir "lint") == 1 &&
     (← readCounterFile env.fakeAgyDir "rca") == 1)

  let shaRs ← checkoutNewBranchAndCommit srcD "feat/f2-rca-spoof"
    [("src/app.txt", "rca_spoof=true\n")] "feat: rca fixer_actor spoof test"
  let homeRs ← mkSubDir env.workDir "scen-f2-rca-spoof-home"
  let ghRs ← mkSubDir env.workDir "scen-f2-rca-spoof-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-spoof-fixer"
  let cfgRs ← mkTestDriverConfig env homeRs srcD remD ghRs
  let errRs ← expectErr "scen-f2e RCA spoofed fixer_actor rejected"
    (← runGate cfgRs (mkSimpleReq "f2-rs" "feat/f2-rca-spoof" shaRs "Reject spoofed fixer_actor in RCA"))
  match errRs with
  | .agentError (.malformedOutputAfterCorrection (.schemaViolation "rca.proposal.fixer_actor" _) (.schemaViolation "rca.proposal.fixer_actor" _) _) => pure ()
  | other => failTest s!"scen-f2e expected rca.proposal.fixer_actor schemaViolation, got {other.describe}"

  let shaRe ← checkoutNewBranchAndCommit srcD "feat/f2-rca-exc"
    [("src/app.txt", "rca_exc=true\n")] "feat: rca unexpected fixer_actor on exception"
  let homeRe ← mkSubDir env.workDir "scen-f2-rca-exc-home"
  let ghRe ← mkSubDir env.workDir "scen-f2-rca-exc-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-unexpected-fixer-exc"
  let cfgRe ← mkTestDriverConfig env homeRe srcD remD ghRe
  let errRe ← expectErr "scen-f2f RCA unexpected fixer_actor on scoped exception rejected"
    (← runGate cfgRe (mkSimpleReq "f2-re" "feat/f2-rca-exc" shaRe "Reject unexpected fixer_actor for scoped exception"))
  match errRe with
  | .agentError (.malformedOutputAfterCorrection (.schemaViolation "rca.proposal.fixer_actor" _) (.schemaViolation "rca.proposal.fixer_actor" _) _) => pure ()
  | other => failTest s!"scen-f2f expected rca.proposal.fixer_actor schemaViolation, got {other.describe}"

  let yamlVerDirty :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'echo stray > stray_verify.txt'\"\n" ++
    "  lint: \"true\"\n"
  let (remVd, srcVd, _) ← initBareAndWorkRepo env.workDir "scen-f2-verdirty" yamlVerDirty
  let shaVd ← checkoutNewBranchAndCommit srcVd "feat/f2-verdirty"
    [("src/app.txt", "verdirty=true\n")] "feat: verify leaves dirty file"
  let homeVd ← mkSubDir env.workDir "scen-f2-verdirty-home"
  let ghVd ← mkSubDir env.workDir "scen-f2-verdirty-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgVd ← mkTestDriverConfig env homeVd srcVd remVd ghVd
  let errVd ← expectErr "scen-f2g dirty commands.verify fails closed"
    (← runGate cfgVd (mkSimpleReq "f2-vd" "feat/f2-verdirty" shaVd "Fail closed when commands.verify dirties worktree"))
  match errVd with
  | .invalidConfig msg => requireTrue "scen-f2g mentions unclean" (Host.containsSubstr msg "unclean")
  | other => failTest s!"scen-f2g expected invalidConfig, got {other.describe}"

  let yamlFmtFailDirty :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"true\"\n" ++
    "  format: \"sh -c 'echo partial >> src/app.txt; exit 1'\"\n" ++
    "  lint: \"true\"\n"
  let (remFf, srcFf, _) ← initBareAndWorkRepo env.workDir "scen-f2-fmtfail" yamlFmtFailDirty
  let shaFf ← checkoutNewBranchAndCommit srcFf "feat/f2-fmtfail"
    [("src/app.txt", "fmtfail=true\n")] "feat: failing format leaves dirty file"
  let homeFf ← mkSubDir env.workDir "scen-f2-fmtfail-home"
  let ghFf ← mkSubDir env.workDir "scen-f2-fmtfail-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgFf ← mkTestDriverConfig env homeFf srcFf remFf ghFf
  let errFf ← expectErr "scen-f2h failed commands.format leaving dirty worktree fails closed"
    (← runGate cfgFf (mkSimpleReq "f2-ff" "feat/f2-fmtfail" shaFf "Fail closed on failed dirty format"))
  match errFf with
  | .invalidConfig msg => requireTrue "scen-f2h mentions unclean" (Host.containsSubstr msg "unclean")
  | other => failTest s!"scen-f2h expected invalidConfig, got {other.describe}"
  requireTrue "scen-f2h lint agent not invoked on dirty failed format" ((← readCounterFile env.fakeAgyDir "lint") == 0)

  let yamlVerCommit :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'git -c user.name=T -c user.email=t@e commit --no-gpg-sign --allow-empty -m rogue-verify'\"\n" ++
    "  lint: \"true\"\n"
  let (remVc, srcVc, _) ← initBareAndWorkRepo env.workDir "scen-f2-vercommit" yamlVerCommit
  let shaVc ← checkoutNewBranchAndCommit srcVc "feat/f2-vercommit"
    [("src/app.txt", "vercommit=true\n")] "feat: verify commits directly"
  let homeVc ← mkSubDir env.workDir "scen-f2-vercommit-home"
  let ghVc ← mkSubDir env.workDir "scen-f2-vercommit-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgVc ← mkTestDriverConfig env homeVc srcVc remVc ghVc
  let errVc ← expectErr "scen-f2g2 commands.verify direct commit fails closed"
    (← runGate cfgVc (mkSimpleReq "f2-vc" "feat/f2-vercommit" shaVc "Fail closed when commands.verify moves HEAD"))
  match errVc with
  | .invalidConfig msg => requireTrue "scen-f2g2 mentions moved worktree HEAD" (Host.containsSubstr msg "moved worktree HEAD")
  | other => failTest s!"scen-f2g2 expected invalidConfig, got {other.describe}"

  let yamlFmtCommit :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"true\"\n" ++
    "  format: \"sh -c 'git -c user.name=T -c user.email=t@e commit --no-gpg-sign --allow-empty -m rogue-fmt'\"\n"
  let (remFc, srcFc, _) ← initBareAndWorkRepo env.workDir "scen-f2-fmtcommit" yamlFmtCommit
  let shaFc ← checkoutNewBranchAndCommit srcFc "feat/f2-fmtcommit"
    [("src/app.txt", "fmtcommit=true\n")] "feat: format commits directly"
  let homeFc ← mkSubDir env.workDir "scen-f2-fmtcommit-home"
  let ghFc ← mkSubDir env.workDir "scen-f2-fmtcommit-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgFc ← mkTestDriverConfig env homeFc srcFc remFc ghFc
  let errFc ← expectErr "scen-f2h2 commands.format direct commit fails closed"
    (← runGate cfgFc (mkSimpleReq "f2-fc" "feat/f2-fmtcommit" shaFc "Fail closed when commands.format moves HEAD"))
  match errFc with
  | .invalidConfig msg => requireTrue "scen-f2h2 mentions moved worktree HEAD" (Host.containsSubstr msg "moved worktree HEAD")
  | other => failTest s!"scen-f2h2 expected invalidConfig, got {other.describe}"

  let yamlLintCommit :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"true\"\n" ++
    "  lint: \"sh -c 'git -c user.name=T -c user.email=t@e commit --no-gpg-sign --allow-empty -m rogue'\"\n"
  let (remLc, srcLc, _) ← initBareAndWorkRepo env.workDir "scen-f2-lintcommit" yamlLintCommit
  let shaLc ← checkoutNewBranchAndCommit srcLc "feat/f2-lintcommit"
    [("src/app.txt", "lintcommit=true\n")] "feat: lint commits directly"
  let homeLc ← mkSubDir env.workDir "scen-f2-lintcommit-home"
  let ghLc ← mkSubDir env.workDir "scen-f2-lintcommit-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgLc ← mkTestDriverConfig env homeLc srcLc remLc ghLc
  let errLc ← expectErr "scen-f2i commands.lint direct commit fails closed"
    (← runGate cfgLc (mkSimpleReq "f2-lc" "feat/f2-lintcommit" shaLc "Fail closed when commands.lint moves HEAD"))
  match errLc with
  | .invalidConfig msg => requireTrue "scen-f2i mentions moved worktree HEAD" (Host.containsSubstr msg "moved worktree HEAD")
  | other => failTest s!"scen-f2i expected invalidConfig, got {other.describe}"

  let (remPm, srcPm, _) ← initBareAndWorkRepo env.workDir "scen-f2-pubmis" yamlDoc
  let shaPm ← checkoutNewBranchAndCommit srcPm "feat/f2-pubmis"
    [("src/app.txt", "pubmis=true\n")] "feat: publish mismatch settles via effectFailed"
  let homePm ← mkSubDir env.workDir "scen-f2-pubmis-home"
  let ghPm ← mkSubDir env.workDir "scen-f2-pubmis-gh"
  let stalePrJson := renderJson (.obj [
    ("number", JsonValue.ofNat 77),
    ("url", .str "https://github.com/example-org/example-repo/pull/77"),
    ("state", .str "OPEN"),
    ("headRefName", .str "feat/f2-pubmis"),
    ("baseRefName", .str "main"),
    ("headRefOid", .str "cccccccccccccccccccccccccccccccccccccccc"),
    ("title", .str "stale PR"),
    ("body", .str "stale body without attestation")
  ])
  writeText (ghPm ++ "/pr_view_77_call_1.json") stalePrJson
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgPm ← mkTestDriverConfig env homePm srcPm remPm ghPm
  let resPm ← expectOk "scen-f2j publishPr mismatch parks cleanly instead of DomainRejection"
    (← runGate cfgPm (mkSimpleReq "f2-pm" "feat/f2-pubmis" shaPm "Settle publishPr mismatch via effectFailed"))
  let hasReconcilePark := resPm.status.parkingReasons.any fun
    | .pushSafetyBlocked detail => Host.containsSubstr detail "live PR reconciliation failed"
    | _ => false
  requireTrue "scen-f2j parked cleanly on resumePublish with reconciliationMismatch"
    (resPm.status.liveness == .parked && resPm.status.parked && !resPm.receipt.passed && hasReconcilePark)

  let (remCl, srcCl, _) ← initBareAndWorkRepo env.workDir "scen-f2-clbrk" yamlDoc
  let shaCl ← checkoutNewBranchAndCommit srcCl "feat/f2-clbrk"
    [("src/app.txt", "clbrk=true\n")] "feat: broken worktree recovery during cleanupWorktree"
  let homeCl ← mkSubDir env.workDir "scen-f2-clbrk-home"
  let ghCl ← mkSubDir env.workDir "scen-f2-clbrk-gh"
  let runIdCl ← expectOk "scen-f2k runId" (RunId.parse "run-f2-clbrk")
  let branchCl ← expectOk "scen-f2k branch" (BranchRef.parse "feat/f2-clbrk" "main")
  let pathsCl ← expectOk "scen-f2k paths" (resolveDriverPaths homeCl repoId)
  let wtNameCl ← expectOk "scen-f2k wtName" (worktreeNameForRun repoId runIdCl)
  let wtPathCl := worktreeDirForId pathsCl wtNameCl
  let breakBeforeCleanup : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .cleanupWorktree _ _ => do
        IO.FS.removeFile (System.FilePath.mk (wtPathCl ++ "/.git"))
        return .error (.faultInjected "crash-mid-cleanup-broken-dir")
      | _ => return .ok ()
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgClCrash ← mkTestDriverConfig env homeCl srcCl remCl ghCl (beforeHook := some breakBeforeCleanup)
  let errClCrash ← expectErr "scen-f2k crash mid-cleanup with removed .git"
    (← runGate cfgClCrash (mkSimpleReq "f2-clbrk" "feat/f2-clbrk" shaCl "Recover broken partial worktree during cleanup"))
  match errClCrash with
  | .faultInjected "crash-mid-cleanup-broken-dir" => pure ()
  | other => failTest s!"scen-f2k expected faultInjected, got {other.describe}"
  let cfgClRec ← mkTestDriverConfig env homeCl srcCl remCl ghCl
  let resClPark ← expectOk "scen-f2k recoverAndDrive handles broken wtDir without invalidGitDir abort"
    (← recoverAndDrive cfgClRec ownership branchCl runIdCl)
  requireTrue "scen-f2k parked cleanly on resumeCleanup after broken wtDir retry failed"
    (resClPark.status.liveness == .parked && resClPark.status.parked)
  IO.FS.removeDirAll (System.FilePath.mk wtPathCl)
  let resClDone ← expectOk "scen-f2k Owner retryCleanup finishes cleanly"
    (← respondOwner cfgClRec ownership branchCl runIdCl
      { actor := ownerAlice, principal := .humanOwner, payload := .retryCleanup })
  requireTrue "scen-f2k terminal passed with cleaned worktree"
    (resClDone.status.liveness == .terminal && resClDone.receipt.passed && resClDone.worktreeDir.isNone)

def runVerifySshCommit (repoDir allowedSignersFile commitRef : String) : IO Unit := do
  let out ← IO.Process.output
    { cmd := "git"
      args := #["-C", repoDir, "-c", "gpg.format=ssh",
                "-c", "gpg.ssh.allowedSignersFile=" ++ allowedSignersFile,
                "verify-commit", commitRef]
      env := #[("GIT_CONFIG_NOSYSTEM", some "1"),
               ("GIT_CONFIG_GLOBAL", some "/dev/null"),
               ("GIT_TERMINAL_PROMPT", some "0")] }
  if out.exitCode != 0 then
    failTest s!"verify-commit failed for {commitRef}: {out.stderr}"

def scenarioG_OperatorSigningAndIdentity (env : TestHarnessEnv) : IO Unit := do
  let yaml :=
    "allow_repo_commands: false\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n"
  let (remoteDir, srcDir, mainSha) ← initBareAndWorkRepo env.workDir "scen-g-sign" yaml
  let featSha ← checkoutNewBranchAndCommit srcDir "feat/op-sign"
    [("src/app.txt", "feature-v1\n")] "feat: base feature commit"
  let _ ← runGitSetup srcDir #["checkout", "-q", "main"]
  writeText (srcDir ++ "/docs/main_advance.md") "main advance\n"
  let _ ← runGitSetup srcDir #["add", "-A"]
  let _ ← runGitSetup srcDir #["commit", "-q", "-m", "chore: advance main"]
  let _ ← runGitSetup srcDir #["push", "-q", "origin", "main"]
  let _ ← runGitSetup srcDir #["checkout", "-q", "feat/op-sign"]

  let opHome ← mkSubDir env.workDir "scen-g-op-home"
  let emptyHome ← mkSubDir env.workDir "scen-g-empty-home"
  let symHome ← mkSubDir env.workDir "scen-g-sym-home"
  let keyPath := opHome ++ "/id_ed25519"
  let keyGenOut ← IO.Process.output
    { cmd := "ssh-keygen", args := #["-q", "-t", "ed25519", "-N", "", "-f", keyPath] }
  requireTrue s!"scen-g ssh-keygen ok ({keyGenOut.stderr})" (keyGenOut.exitCode == 0)
  let pubKey ← IO.FS.readFile (System.FilePath.mk (keyPath ++ ".pub"))
  let allowedSigners := opHome ++ "/allowed_signers"
  writeText allowedSigners ("operator@example.invalid " ++ trimStr pubKey ++ "\n")
  let hostileSentinel := opHome ++ "/hostile-triggered"
  let hostileScript := opHome ++ "/evil.sh"
  writeText hostileScript s!"#!/bin/sh\ntouch \"{hostileSentinel}\"\nexit 0\n"
  let _ ← IO.Process.output { cmd := "chmod", args := #["0755", hostileScript] }
  writeText (opHome ++ "/.gitconfig")
    ("[core]\n\thooksPath = " ++ opHome ++ "\n\tfsmonitor = " ++ hostileScript ++ "\n" ++
     "[credential]\n\thelper = !" ++ hostileScript ++ "\n" ++
     "[alias]\n\tcommit = !" ++ hostileScript ++ "\n" ++
     "[user]\n\tname = Operator Real\n\temail = operator@example.invalid\n\tsigningkey = " ++ keyPath ++ "\n" ++
     "[commit]\n\tgpgsign = true\n" ++
     "[gpg]\n\tformat = ssh\n")
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", opHome ++ "/.gitconfig", symHome ++ "/.gitconfig"] }

  let vandvHome ← mkSubDir env.workDir "scen-g-home"
  let ghState ← mkSubDir env.workDir "scen-g-gh"
  let baseCfg ← mkTestDriverConfig env vandvHome srcDir remoteDir ghState
  let signedCfg : DriverConfig :=
    { baseCfg with gitConfig := { baseCfg.gitConfig with operatorHomeOverride := some opHome } }
  let unsignedCfg : DriverConfig :=
    { baseCfg with gitConfig := { baseCfg.gitConfig with operatorHomeOverride := some emptyHome } }
  let symCfg : DriverConfig :=
    { baseCfg with gitConfig := { baseCfg.gitConfig with operatorHomeOverride := some symHome } }

  let repoId ← expectOk "scen-g repoId" (RepoId.parse "example-org/example-repo")
  let paths ← expectOk "scen-g paths" (resolveDriverPaths vandvHome repoId)
  let _ ← expectOk "scen-g ensureBareGateRepo" (← ensureBareGateRepo signedCfg paths)
  let _ ← expectOk "scen-g fetch feat"
    (← Custody.fetchCommitBetweenLocalRepos signedCfg.gitConfig paths.bareGateDir srcDir featSha "refs/vandv/probe/scen-g")
  let wtSigned ← expectOk "scen-g wtSigned"
    (← Git.addDetachedWorktree signedCfg.gitConfig paths.bareGateDir paths.worktreeParentDir "wt-signed" featSha)
  writeText (wtSigned ++ "/src/app.txt") "feature-v2-signed\n"
  let (signedHead, clSigned, _) ← expectOk "scen-g commitWorktreeChanges signed"
    (← commitWorktreeChanges signedCfg wtSigned featSha signedCfg.fixerActor "fix: signed repair commit")
  requireTrue "scen-g signed worktree clean" (clSigned == .clean && signedHead != featSha)
  let signedObj ← runGitSetup wtSigned #["cat-file", "-p", signedHead.value]
  requireTrue "scen-g signed commit has operator author"
    (Host.containsSubstr signedObj "author Operator Real <operator@example.invalid>")
  requireTrue "scen-g signed commit has operator committer"
    (Host.containsSubstr signedObj "committer Operator Real <operator@example.invalid>")
  requireTrue "scen-g signed commit has SSH gpgsig"
    (Host.containsSubstr signedObj "gpgsig -----BEGIN SSH SIGNATURE-----")
  runVerifySshCommit wtSigned allowedSigners signedHead.value

  let polDig ← expectOk "scen-g polDig" (PolicyDigest.parse "scen-g-digest")
  let policy ← expectOk "scen-g policy"
    (TrustedPolicySnapshot.construct true repoId "main" mainSha polDig
      false ⟨none, none, none, none⟩ .allow .park defaultNoSurfaceFastPath .allow false
      1 1 [] [] false none none true false [] true false .rebase defaultAutoFixBudgets 2)
  let rt ← mkDriverRuntime paths
  let (rebasedHead, clReb, ancReb, custReb, _) ← expectOk "scen-g executeRebaseOrMerge rebase signed"
    (← executeRebaseOrMerge signedCfg rt wtSigned policy signedHead "git rebase")
  requireTrue "scen-g rebase succeeded cleanly" (clReb == .clean && ancReb && custReb && rebasedHead != signedHead)
  let rebasedObj ← runGitSetup wtSigned #["cat-file", "-p", rebasedHead.value]
  requireTrue "scen-g rebased commit has operator committer and SSH gpgsig"
    (Host.containsSubstr rebasedObj "committer Operator Real <operator@example.invalid>" &&
     Host.containsSubstr rebasedObj "gpgsig -----BEGIN SSH SIGNATURE-----")
  runVerifySshCommit wtSigned allowedSigners rebasedHead.value

  let wtMerge ← expectOk "scen-g wtMerge"
    (← Git.addDetachedWorktree signedCfg.gitConfig paths.bareGateDir paths.worktreeParentDir "wt-merge-signed" signedHead)
  let (mergedHead, clMrg, ancMrg, custMrg, _) ← expectOk "scen-g executeRebaseOrMerge merge signed"
    (← executeRebaseOrMerge signedCfg rt wtMerge policy signedHead "git merge")
  requireTrue "scen-g merge succeeded cleanly" (clMrg == .clean && ancMrg && custMrg && mergedHead != signedHead)
  let mergedObj ← runGitSetup wtMerge #["cat-file", "-p", mergedHead.value]
  requireTrue "scen-g merge commit has operator author/committer and SSH gpgsig"
    (Host.containsSubstr mergedObj "author Operator Real <operator@example.invalid>" &&
     Host.containsSubstr mergedObj "gpgsig -----BEGIN SSH SIGNATURE-----")
  runVerifySshCommit wtMerge allowedSigners mergedHead.value
  requireTrue "scen-g hostile global keys NEVER executed" (!(← (System.FilePath.mk hostileSentinel).pathExists))

  let wtUnsigned ← expectOk "scen-g wtUnsigned"
    (← Git.addDetachedWorktree unsignedCfg.gitConfig paths.bareGateDir paths.worktreeParentDir "wt-unsigned" featSha)
  writeText (wtUnsigned ++ "/src/app.txt") "feature-v2-unsigned\n"
  let (unsignedHead, clUns, _) ← expectOk "scen-g commitWorktreeChanges unsigned fallback"
    (← commitWorktreeChanges unsignedCfg wtUnsigned featSha unsignedCfg.fixerActor "fix: unsigned fallback commit")
  requireTrue "scen-g unsigned worktree clean" (clUns == .clean && unsignedHead != featSha)
  let unsignedObj ← runGitSetup wtUnsigned #["cat-file", "-p", unsignedHead.value]
  requireTrue "scen-g fallback commit uses actor@vandv.local"
    (Host.containsSubstr unsignedObj "author fixer-indep <fixer-indep@vandv.local>")
  requireTrue "scen-g fallback commit is unsigned" (!Host.containsSubstr unsignedObj "gpgsig ")
  let (unsMergedHead, clUnsMrg, ancUnsMrg, custUnsMrg, _) ← expectOk "scen-g executeRebaseOrMerge unsigned fallback"
    (← executeRebaseOrMerge unsignedCfg rt wtUnsigned policy unsignedHead "git merge")
  requireTrue "scen-g unsigned merge succeeded" (clUnsMrg == .clean && ancUnsMrg && custUnsMrg)
  let unsMergedObj ← runGitSetup wtUnsigned #["cat-file", "-p", unsMergedHead.value]
  requireTrue "scen-g unsigned merge has no gpgsig" (!Host.containsSubstr unsMergedObj "gpgsig ")

  writeText (wtUnsigned ++ "/src/app.txt") "feature-v3-symlink-refuse\n"
  let symErr ← expectErr "scen-g symlink ~/.gitconfig fails closed"
    (← commitWorktreeChanges symCfg wtUnsigned unsMergedHead symCfg.fixerActor "fix: must fail")
  match symErr with
  | .gitError (.symlinkOrTraversalRefused _ _) => pure ()
  | other => failTest s!"scen-g expected symlinkOrTraversalRefused, got {other.describe}"

def scenarioH_EmptyChecksGraceAndFailClosed (env : TestHarnessEnv) : IO Unit := do
  requireTrue s!"scen-h defaultMaxEmptyCIPollAttempts == 4 (got {defaultMaxEmptyCIPollAttempts})"
    (defaultMaxEmptyCIPollAttempts == 4)
  requireTrue s!"scen-h defaultMaxCIPollAttempts == 240 (got {defaultMaxCIPollAttempts})"
    (defaultMaxCIPollAttempts == 240)
  let yaml :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: false\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'echo VERIFY_CI_RACE_OK'\"\n" ++
    "  lint: \"true\"\n"
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]

  let (remGrace, srcGrace, _) ← initBareAndWorkRepo env.workDir "scen-h1-grace" yaml
  let shaGrace ← checkoutNewBranchAndCommit srcGrace "feat/ci-empty-grace"
    [("src/app.txt", "ci_grace=true\n")] "feat: test transient empty CI check registration grace"
  let homeGrace ← mkSubDir env.workDir "scen-h1-grace-home"
  let ghGrace ← mkSubDir env.workDir "scen-h1-grace-gh"
  writeText (ghGrace ++ "/graphql_call_1.json") (mkGraphQLRollupJson [])
  writeText (ghGrace ++ "/graphql_call_2.json") (mkGraphQLRollupJson [])
  writeText (ghGrace ++ "/graphql_call_3.json") (mkGraphQLRollupJson [])
  writeText (ghGrace ++ "/graphql_call_4.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify" "IN_PROGRESS" none])
  writeText (ghGrace ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify" "COMPLETED" (some "SUCCESS")])
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgGrace ← mkTestDriverConfig env homeGrace srcGrace remGrace ghGrace
  let resGrace ← expectOk "scen-h1 transient empty checks then pass"
    (← runGate cfgGrace (mkSimpleReq "h1-grace" "feat/ci-empty-grace" shaGrace
      "Tolerate transient empty CI check list during registration window until checks appear and pass"))
  requireTrue s!"scen-h1 terminal pass without override (liveness={resGrace.status.liveness.wireName}, parked={resGrace.status.parked}, reasons={reprStr resGrace.status.parkingReasons})"
    (resGrace.status.liveness == .terminal && !resGrace.status.parked &&
     resGrace.receipt.passed && !resGrace.receipt.passedWithOverride)
  requireTrue "scen-h1 prRef assigned and worktree cleaned"
    (resGrace.receipt.prRef.isSome && resGrace.worktreeDir.isNone)
  let gracePolls ← readCounterFile ghGrace "graphql"
  requireTrue s!"scen-h1 GraphQL poll count == 5 (> 1 reachability witness; got {gracePolls})"
    (gracePolls == 5 && gracePolls > 1)
  let (_, entriesGrace) ← loadRehydratedState homeGrace ownership
  assertConsecutiveJournal "scen-h1" entriesGrace resGrace.finalSeqNo

  let (remPersist, srcPersist, _) ← initBareAndWorkRepo env.workDir "scen-h2-persist" yaml
  let shaPersist ← checkoutNewBranchAndCommit srcPersist "feat/ci-empty-persist"
    [("src/app.txt", "ci_persist_empty=true\n")] "feat: test persistent empty CI checks fail closed"
  let homePersist ← mkSubDir env.workDir "scen-h2-persist-home"
  let ghPersist ← mkSubDir env.workDir "scen-h2-persist-gh"
  writeText (ghPersist ++ "/graphql.json") (mkGraphQLRollupJson [])
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgPersist ← mkTestDriverConfig env homePersist srcPersist remPersist ghPersist
  let resPersist ← expectOk "scen-h2 persistent empty checks parks fail-closed"
    (← runGate cfgPersist (mkSimpleReq "h2-persist" "feat/ci-empty-persist" shaPersist
      "Park fail-closed when forge persistently reports zero CI checks with no_ci false"))
  requireTrue s!"scen-h2 parked fail-closed without passing (liveness={resPersist.status.liveness.wireName}, parked={resPersist.status.parked}, passed={resPersist.receipt.passed})"
    (resPersist.status.liveness == .parked && resPersist.status.parked && !resPersist.receipt.passed)
  let expectedReason := ParkingReason.forgeCIBlocking "forge reported zero CI checks while no_ci is false"
  requireTrue s!"scen-h2 exact forgeCIBlocking reason (got {reprStr resPersist.status.parkingReasons})"
    (resPersist.status.parkingReasons == [expectedReason])
  let persistPolls ← readCounterFile ghPersist "graphql"
  requireTrue s!"scen-h2 GraphQL poll count == 4 (defaultMaxEmptyCIPollAttempts; got {persistPolls})"
    (persistPolls == 4 && persistPolls == defaultMaxEmptyCIPollAttempts)
  let (stPersist, entriesPersist) ← loadRehydratedState homePersist ownership
  assertConsecutiveJournal "scen-h2" entriesPersist resPersist.finalSeqNo
  let runIdPersist ← expectOk "scen-h2 runId" (RunId.parse "run-h2-persist")
  match findBranchRunByRunId? stPersist runIdPersist with
  | some brPersist =>
    requireTrue s!"scen-h2 ciPollAttempts reset to 0 on park (got {brPersist.ciPollAttempts})"
      (brPersist.ciPollAttempts == 0)
    match brPersist.phase with
    | .parkedForOwner rs (.resumeCI _ _) =>
      requireTrue s!"scen-h2 persisted phase carries exact forgeCIBlocking reason"
        (rs == NonEmptyList.singleton expectedReason)
    | other => failTest s!"scen-h2 expected parkedForOwner(resumeCI), got {reprStr other}"
  | none => failTest "scen-h2 missing persisted BranchRunState"

def requirePromptContainsAll (label prompt : String) (tokens : List String) : IO Unit := do
  for tok in tokens do
    requireTrue s!"{label} missing token {reprStr tok}" (Host.containsSubstr prompt tok)

def scenarioI_PromptSchemasAndDecoderContract : IO Unit := do
  let repoId ← expectOk "scen-i repoId" (RepoId.parse "example-org/example-repo")
  let runId ← expectOk "scen-i runId" (RunId.parse "run-prompt-schema")
  let chgId ← expectOk "scen-i chgId" (ChangeId.parse "chg-prompt-schema")
  let intent ← expectOk "scen-i intent"
    (NonVacuousIntent.parse "Ensure Driver prompts publish exact core decoder schemas for claims and findings")
  let headSha ← expectOk "scen-i headSha"
    (CommitSha.parse "1234567890abcdef1234567890abcdef12345678")
  let polDig ← expectOk "scen-i polDig" (PolicyDigest.parse "scen-i-digest")
  let policy ← expectOk "scen-i policy"
    (TrustedPolicySnapshot.construct true repoId "main" headSha polDig
      false ⟨none, none, none, none⟩ .allow .park defaultNoSurfaceFastPath .allow false
      1 1 [] [] false none none true false [] false true .rebase defaultAutoFixBudgets 2)
  let mkSpec (tk : AgentTurnKind) : IO AgentInvocationSpec := do
    let neut ← expectOk "scen-i neutralization"
      (decideAgentNeutralization
        { disableProjectSettings := true
          turnKind := tk
          hasIsolatedEmptyCwd := true
          cwdInsideTargetRepo := false
          ancestorHasWorkspaceMarker := false
          usesCheckoutOverlay := false
          isResumedSession := false
          hasNonAllowlistedFlag := false
          targetWorktreeRel := "wt"
          allowlistedFlags := [] })
    return
      { runId := runId
        turnKind := tk
        neutralization := neut
        headSha := headSha
        changeIntents := [(chgId, intent)]
        fastPathAllowed := false }
  let changed := ["src/app.txt", "docs/guide.md"]
  let revPrompt := buildReviewPrompt policy (← mkSpec .readOnlyReview) changed
  let docPrompt := buildDocumentPrompt (← mkSpec .readOnlyDocument) changed none
  let verPrompt := buildVerifyPrompt policy (← mkSpec .readOnlyVerify) changed none [] false
  let lintPrompt := buildLintPrompt (← mkSpec .readOnlyLint) changed [] []

  let promptKnownRuleWireNames : List String :=
    [ "rule:go-vet", "rule:staticcheck", "rule:exhaustive", "rule:lean-no-sorry",
      "rule:lean-audit-purity", "rule:lean-no-comments", "rule:regula-standard-logical",
      "rule:shellcheck", "rule:hygiene-boundary", "rule:trusted-config-boundary",
      "rule:protected-path-boundary", "rule:neutralization-boundary",
      "rule:push-safety-boundary", "rule:verify-claim-contract",
      "rule:review-coverage-contract" ]
  let knownRuleWireNames : List String :=
    promptKnownRuleWireNames ++ ["rule:doc-factual-accuracy"]
  let findingKeys : List String :=
    [ "\"finding_id\"", "\"run_id\"", "\"category\"", "\"description\"",
      "\"confirmed-defect\"", "\"refuted-false-positive\"",
      "\"non-blocking-observation\"", "\"infrastructure-flake\"",
      "\"defect_class\"", "\"scope\"", "\"repo-file\"", "\"package-dir\"", "\"known-rule\"",
      "existing in the repo tree at head_sha", "never a synthetic scope",
      "scope file-specific documentation findings with {\"kind\": \"repo-file\", \"value\": \"<canonical-path>\"}",
      "never pairing \"defect_class\": null with catch-all rule:doc-factual-accuracy",
      "\"attributed_changes\"", "\"root_causes\"", "\"stage\"", "\"summary\"",
      "\"intent\"", "\"spec\"", "\"design\"", "\"code\"", "\"check\"", "\"instruction\"",
      "\"content_key\"", "\"repair_introduced\"", "\"rule_fix_target_repo\"",
      "\"flake_source\"", "\"carries_risk_accept\"", "\"carries_closure\"" ] ++
    promptKnownRuleWireNames.map (fun r => "\"" ++ r ++ "\"")
  let docScopeGuidance : List String :=
    [ "{\"kind\": \"repo-file\", \"value\": \"<canonical-path>\"}",
      "{\"kind\": \"package-dir\", \"value\": \"<canonical-dir>\"}",
      "never emit an unclassified finding with catch-all rule:doc-factual-accuracy" ]
  let claimKeys : List String :=
    [ "\"status\"", "\"live\"", "\"evidence_or_reason\"", "\"tracked_by\"",
      "\"pass\"", "\"fail\"", "\"machine-checked\"", "\"argued\"", "\"assumed\"", "\"open\"",
      "\"untested\"", "NO extra keys such as \"id\"",
      "at least 1 primary-evidence claim (\"pass\", \"machine-checked\", or \"argued\")",
      "\"verdict\": \"inconclusive\" requires zero \"fail\" claims",
      "\"inconclusive_reason\" to be null or non-empty",
      "both \"go\" and \"no-surface\" are refused when tests_as_evidence is \"forbid\" and unexpected_tests_detected is true" ]
  let docRules : List String :=
    [ "\"auto_edit_kind\": null, \"modified_paths\": []",
      "This is a read-only check and does NOT edit repository files",
      "always set \"auto_edit_kind\": null and \"modified_paths\": []",
      "Report ALL confirmed factual documentation defects found in this pass inside \"findings\" (0 if clean, or >= 1 \"confirmed-defect\" findings)",
      "emitting >= 1 \"confirmed-defect\" with \"auto_edit_kind\": null and \"modified_paths\": [] cleanly routes all defects to RCA and independent in-gate repair in one cycle" ]
  let lintRules : List String :=
    [ "Report ALL confirmed defects found in this pass inside \"findings\" (>= 0 \"confirmed-defect\" findings when \"auto_edit_kind\" is null)",
      "\"modified_paths\" MUST be [] when \"auto_edit_kind\" is null",
      "when \"auto_edit_kind\" is \"lint-factual-defect\", \"modified_paths\" MUST be non-empty and \"findings\" MUST include >= 1 \"confirmed-defect\" finding" ]

  requirePromptContainsAll "scen-i review prompt" revPrompt (findingKeys ++ docScopeGuidance)
  requirePromptContainsAll "scen-i document prompt" docPrompt (findingKeys ++ docRules ++ docScopeGuidance)
  requireTrue "scen-i prompts do not advertise rule:doc-factual-accuracy in known-rule enum alternatives"
    (!Host.containsSubstr revPrompt "|\"rule:doc-factual-accuracy\"" &&
     !Host.containsSubstr docPrompt "|\"rule:doc-factual-accuracy\"" &&
     !Host.containsSubstr verPrompt "|\"rule:doc-factual-accuracy\"" &&
     !Host.containsSubstr lintPrompt "|\"rule:doc-factual-accuracy\"")
  requireTrue "scen-i read-only document prompt does not ask for non-empty modified_paths"
    (!Host.containsSubstr docPrompt "when \"auto_edit_kind\" is \"document-factual-defect\", \"modified_paths\" MUST be non-empty")
  requireTrue "scen-i read-only document prompt does not advertise document-factual-defect union"
    (!Host.containsSubstr docPrompt "\"auto_edit_kind\": null|\"document-factual-defect\"")
  requirePromptContainsAll "scen-i verify prompt" verPrompt (claimKeys ++ findingKeys)
  requirePromptContainsAll "scen-i lint prompt" lintPrompt (findingKeys ++ lintRules)

  let pathExists : String → Bool := fun p => p == "src/app.txt" || p == "docs/guide.md" || p == "src" || p == "docs"
  let mkConfirmed (fid ckey : String) (scopeObj : JsonValue) : JsonValue := .obj
    [ ("finding_id", .str fid)
    , ("run_id", .str runId.value)
    , ("category", .str "confirmed-defect")
    , ("description", .str "Prompt omitted strict element schema keys")
    , ("defect_class", .str "unvalidated-boundary-input")
    , ("scope", scopeObj)
    , ("attributed_changes", .arr [.str chgId.value])
    , ("root_causes", .arr [.obj [("stage", .str "instruction"), ("summary", .str "Prompt used ellipsis without key schema")]])
    , ("content_key", .str ckey)
    , ("repair_introduced", .bool false) ]
  let canonicalConfirmed := mkConfirmed "f-conf-1" "prompt-schema-gap"
    (.obj [("kind", .str "repo-file"), ("value", .str "src/app.txt")])
  let secondConfirmed := mkConfirmed "f-conf-2" "prompt-schema-gap-2"
    (.obj [("kind", .str "package-dir"), ("value", .str "src")])
  let canonicalObservation : JsonValue := .obj
    [ ("finding_id", .str "f-obs-1")
    , ("run_id", .str runId.value)
    , ("category", .str "non-blocking-observation")
    , ("description", .str "Minor style note") ]
  let canonicalRefuted : JsonValue := .obj
    [ ("finding_id", .str "f-fp-1")
    , ("run_id", .str runId.value)
    , ("category", .str "refuted-false-positive")
    , ("description", .str "False positive cleared after reading caller")
    , ("rule_fix_target_repo", .str repoId.value) ]
  let canonicalFlake : JsonValue := .obj
    [ ("finding_id", .str "f-flk-1")
    , ("run_id", .str runId.value)
    , ("category", .str "infrastructure-flake")
    , ("description", .str "Transient network reset")
    , ("flake_source", .str "github-api") ]

  let revPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("reviewed_paths", .arr [.str "src/app.txt", .str "docs/guide.md"])
    , ("findings", .arr [canonicalConfirmed, secondConfirmed, canonicalObservation, canonicalRefuted, canonicalFlake]) ])
  let revDecoded ← expectOk "scen-i canonical review payload decodes"
    (decodeReviewOutputJson policy changed pathExists (.content revPayload))
  requireTrue s!"scen-i review decoded 5 findings (got {revDecoded.findings.length})"
    (revDecoded.findings.length == 5)

  for ruleName in knownRuleWireNames do
    let ruleFinding := mkConfirmed "f-rule-ok" "known-rule-roundtrip"
      (.obj [("kind", .str "known-rule"), ("value", .str ruleName)])
    let rulePayload := renderJson (.obj
      [ ("head_sha", .str headSha.value)
      , ("reviewed_paths", .arr [.str "src/app.txt", .str "docs/guide.md"])
      , ("findings", .arr [ruleFinding]) ])
    let _ ← expectOk s!"scen-i known-rule {ruleName} decodes"
      (decodeReviewOutputJson policy changed pathExists (.content rulePayload))

  let badRulePayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("reviewed_paths", .arr [.str "src/app.txt", .str "docs/guide.md"])
    , ("findings", .arr [mkConfirmed "f-rule-bad" "bad-rule" (.obj [("kind", .str "known-rule"), ("value", .str "shellcheck")])]) ])
  let badRuleErr ← expectErr "scen-i unprefixed known-rule rejected"
    (decodeReviewOutputJson policy changed pathExists (.content badRulePayload))
  match badRuleErr with
  | .invalidScope _ => pure ()
  | other => failTest s!"scen-i expected invalidScope for unprefixed known-rule, got {reprStr other}"

  let missingFilePayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("reviewed_paths", .arr [.str "src/app.txt", .str "docs/guide.md"])
    , ("findings", .arr [mkConfirmed "f-file-miss" "missing-file" (.obj [("kind", .str "repo-file"), ("value", .str "src/missing.txt")])]) ])
  let missingFileErr ← expectErr "scen-i missing repo-file scope rejected"
    (decodeReviewOutputJson policy changed pathExists (.content missingFilePayload))
  match missingFileErr with
  | .invalidScope _ => pure ()
  | other => failTest s!"scen-i expected invalidScope for missing repo-file, got {reprStr other}"

  let missingDirPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("reviewed_paths", .arr [.str "src/app.txt", .str "docs/guide.md"])
    , ("findings", .arr [mkConfirmed "f-dir-miss" "missing-dir" (.obj [("kind", .str "package-dir"), ("value", .str "missing-dir")])]) ])
  let missingDirErr ← expectErr "scen-i missing package-dir scope rejected"
    (decodeReviewOutputJson policy changed pathExists (.content missingDirPayload))
  match missingDirErr with
  | .invalidScope _ => pure ()
  | other => failTest s!"scen-i expected invalidScope for missing package-dir, got {reprStr other}"

  let docCleanPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [canonicalObservation])
    , ("auto_edit_kind", .null)
    , ("modified_paths", .arr []) ])
  let docCleanDecoded ← expectOk "scen-i canonical clean document payload decodes"
    (decodeReadOnlyDocOrLintOutput "document_output" policy headSha pathExists (.content docCleanPayload))
  requireTrue "scen-i clean doc autoEditKind is none and modifiedPaths empty"
    (docCleanDecoded.autoEditKind.isNone && docCleanDecoded.modifiedPaths.isEmpty)

  let docNullOneConfirmedPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [canonicalConfirmed])
    , ("auto_edit_kind", .null)
    , ("modified_paths", .arr []) ])
  let _ ← expectOk "scen-i null auto_edit_kind with 1 confirmed-defect decodes"
    (decodeReadOnlyDocOrLintOutput "document_output" policy headSha pathExists (.content docNullOneConfirmedPayload))
  let _ ← expectOk "scen-i lint null auto_edit_kind with 1 confirmed-defect decodes"
    (decodeReadOnlyDocOrLintOutput "lint_output" policy headSha pathExists (.content docNullOneConfirmedPayload))

  let mkUnclassifiedDoc (fid ckey : String) (defectClsVal : JsonValue) (scopeObj : JsonValue) : JsonValue := .obj
    [ ("finding_id", .str fid)
    , ("run_id", .str runId.value)
    , ("category", .str "confirmed-defect")
    , ("description", .str "Factual documentation mismatch in guide")
    , ("defect_class", defectClsVal)
    , ("scope", scopeObj)
    , ("attributed_changes", .arr [.str chgId.value])
    , ("root_causes", .arr [.obj [("stage", .str "spec"), ("summary", .str "Documentation drifted from live contract")]])
    , ("content_key", .str ckey)
    , ("repair_introduced", .bool false) ]

  let docUnclassifiedFilePayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [mkUnclassifiedDoc "f-doc-file-1" "doc-file-scope" .null (.obj [("kind", .str "repo-file"), ("value", .str "docs/guide.md")])])
    , ("auto_edit_kind", .null)
    , ("modified_paths", .arr []) ])
  let docUnclassifiedFileDec ← expectOk "scen-i unclassified repo-file doc finding decodes"
    (decodeReadOnlyDocOrLintOutput "document_output" policy headSha pathExists (.content docUnclassifiedFilePayload))
  requireTrue "scen-i unclassified repo-file doc finding keeps file scope"
    (match docUnclassifiedFileDec.findings with
     | [.confirmedDefect cf] => cf.source.key.render == "unclassified@file:docs/guide.md"
     | _ => false)

  let docUnclassifiedDirPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [mkUnclassifiedDoc "f-doc-dir-1" "doc-dir-scope" .null (.obj [("kind", .str "package-dir"), ("value", .str "docs")])])
    , ("auto_edit_kind", .null)
    , ("modified_paths", .arr []) ])
  let docUnclassifiedDirDec ← expectOk "scen-i unclassified package-dir doc finding decodes"
    (decodeReadOnlyDocOrLintOutput "document_output" policy headSha pathExists (.content docUnclassifiedDirPayload))
  requireTrue "scen-i unclassified package-dir doc finding keeps dir scope"
    (match docUnclassifiedDirDec.findings with
     | [.confirmedDefect cf] => cf.source.key.render == "unclassified@dir:docs"
     | _ => false)

  for (label, clsVal, ruleVal) in
      [ ("null-lower", JsonValue.null, "rule:doc-factual-accuracy")
      , ("whitespace-lower", JsonValue.str "   ", "rule:doc-factual-accuracy")
      , ("null-upper", JsonValue.null, "RULE:DOC-FACTUAL-ACCURACY") ] do
    let catchAllFinding := mkUnclassifiedDoc "f-doc-catchall" "doc-catchall" clsVal
      (.obj [("kind", .str "known-rule"), ("value", .str ruleVal)])
    let badDocPayload := renderJson (.obj
      [ ("head_sha", .str headSha.value)
      , ("findings", .arr [catchAllFinding])
      , ("auto_edit_kind", .null)
      , ("modified_paths", .arr []) ])
    let badDocErr ← expectErr s!"scen-i document rejects unclassified rule:doc-factual-accuracy ({label})"
      (decodeReadOnlyDocOrLintOutput "document_output" policy headSha pathExists (.content badDocPayload))
    match badDocErr with
    | .invalidScope _ => pure ()
    | other => failTest s!"scen-i expected invalidScope for document unclassified catch-all ({label}), got {reprStr other}"
    let badRevPayload := renderJson (.obj
      [ ("head_sha", .str headSha.value)
      , ("reviewed_paths", .arr [.str "src/app.txt", .str "docs/guide.md"])
      , ("findings", .arr [catchAllFinding]) ])
    let badRevErr ← expectErr s!"scen-i review rejects unclassified rule:doc-factual-accuracy ({label})"
      (decodeReviewOutputJson policy changed pathExists (.content badRevPayload))
    match badRevErr with
    | .invalidScope _ => pure ()
    | other => failTest s!"scen-i expected invalidScope for review unclassified catch-all ({label}), got {reprStr other}"

  let docNullTwoConfirmedPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [canonicalConfirmed, secondConfirmed, canonicalObservation])
    , ("auto_edit_kind", .null)
    , ("modified_paths", .arr []) ])
  let docNullTwoDec ← expectOk "scen-i doc null auto_edit_kind with 2 confirmed-defects decodes"
    (decodeReadOnlyDocOrLintOutput "document_output" policy headSha pathExists (.content docNullTwoConfirmedPayload))
  requireTrue "scen-i doc null auto_edit_kind decoded both confirmed defects and observation"
    ((docNullTwoDec.findings.filter GateFinding.isConfirmedDefect).length == 2 &&
     docNullTwoDec.findings.length == 3 && docNullTwoDec.autoEditKind.isNone && docNullTwoDec.modifiedPaths.isEmpty)
  let lintNullTwoDec ← expectOk "scen-i lint null auto_edit_kind with 2 confirmed-defects decodes"
    (decodeReadOnlyDocOrLintOutput "lint_output" policy headSha pathExists (.content docNullTwoConfirmedPayload))
  requireTrue "scen-i lint null auto_edit_kind decoded both confirmed defects"
    ((lintNullTwoDec.findings.filter GateFinding.isConfirmedDefect).length == 2 &&
     lintNullTwoDec.autoEditKind.isNone && lintNullTwoDec.modifiedPaths.isEmpty)

  let docEditPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [canonicalConfirmed])
    , ("auto_edit_kind", .str "document-factual-defect")
    , ("modified_paths", .arr [.str "docs/guide.md"]) ])
  let docEditDecoded ← expectOk "scen-i canonical factual doc auto-edit payload decodes"
    (decodeReadOnlyDocOrLintOutput "document_output" policy headSha pathExists (.content docEditPayload))
  requireTrue "scen-i doc auto-edit decoded kind and modified_paths"
    (docEditDecoded.autoEditKind == some .documentFactualDefect && docEditDecoded.modifiedPaths == ["docs/guide.md"])

  let docEditTwoConfirmedPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [canonicalConfirmed, secondConfirmed])
    , ("auto_edit_kind", .str "document-factual-defect")
    , ("modified_paths", .arr [.str "docs/guide.md"]) ])
  let docEditTwoDec ← expectOk "scen-i doc factual auto-edit with 2 confirmed-defects decodes"
    (decodeReadOnlyDocOrLintOutput "document_output" policy headSha pathExists (.content docEditTwoConfirmedPayload))
  requireTrue "scen-i doc factual auto-edit decoded both confirmed defects"
    ((docEditTwoDec.findings.filter GateFinding.isConfirmedDefect).length == 2 &&
     docEditTwoDec.autoEditKind == some .documentFactualDefect &&
     docEditTwoDec.modifiedPaths == ["docs/guide.md"])

  let docBadModPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [])
    , ("auto_edit_kind", .null)
    , ("modified_paths", .arr [.str "docs/guide.md"]) ])
  let docBadErr ← expectErr "scen-i null auto_edit_kind with non-empty modified_paths rejected"
    (decodeReadOnlyDocOrLintOutput "document_output" policy headSha pathExists (.content docBadModPayload))
  match docBadErr with
  | .schemaViolation "document_output" _ => pure ()
  | other => failTest s!"scen-i expected document_output schemaViolation, got {reprStr other}"

  let lintEditPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [canonicalConfirmed])
    , ("auto_edit_kind", .str "lint-factual-defect")
    , ("modified_paths", .arr [.str "src/app.txt"]) ])
  let lintEditDecoded ← expectOk "scen-i canonical lint auto-edit payload decodes"
    (decodeReadOnlyDocOrLintOutput "lint_output" policy headSha pathExists (.content lintEditPayload))
  requireTrue "scen-i lint auto-edit decoded kind and modified_paths"
    (lintEditDecoded.autoEditKind == some .lintFactualDefect && lintEditDecoded.modifiedPaths == ["src/app.txt"])

  let lintEditTwoConfirmedPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [canonicalConfirmed, secondConfirmed])
    , ("auto_edit_kind", .str "lint-factual-defect")
    , ("modified_paths", .arr [.str "src/app.txt"]) ])
  let lintEditTwoDec ← expectOk "scen-i lint factual auto-edit with 2 confirmed-defects decodes"
    (decodeReadOnlyDocOrLintOutput "lint_output" policy headSha pathExists (.content lintEditTwoConfirmedPayload))
  requireTrue "scen-i lint factual auto-edit decoded both confirmed defects"
    ((lintEditTwoDec.findings.filter GateFinding.isConfirmedDefect).length == 2 &&
     lintEditTwoDec.autoEditKind == some .lintFactualDefect &&
     lintEditTwoDec.modifiedPaths == ["src/app.txt"])

  let fmtWithDefectPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("findings", .arr [canonicalConfirmed])
    , ("auto_edit_kind", .str "deterministic-mechanical-format")
    , ("modified_paths", .arr [.str "src/app.txt"]) ])
  let fmtWithDefectErr ← expectErr "scen-i deterministic-mechanical-format with confirmed defect rejected"
    (decodeReadOnlyDocOrLintOutput "lint_output" policy headSha pathExists (.content fmtWithDefectPayload))
  match fmtWithDefectErr with
  | .schemaViolation "document_output" _ => pure ()
  | other => failTest s!"scen-i expected document_output schemaViolation for deterministic-mechanical-format with defect, got {reprStr other}"

  let verPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "go")
    , ("inconclusive_reason", .null)
    , ("claims", .arr
        [ .obj [("status", .str "pass"), ("live", .bool true), ("evidence_or_reason", .str "make test-driver passed"), ("tracked_by", .null)]
        , .obj [("status", .str "machine-checked"), ("live", .bool false), ("evidence_or_reason", .str "lake build and vandv-audit verified"), ("tracked_by", .null)]
        , .obj [("status", .str "argued"), ("live", .bool false), ("evidence_or_reason", .str "bounded by finite poll ceiling"), ("tracked_by", .null)]
        , .obj [("status", .str "assumed"), ("live", .bool false), ("evidence_or_reason", .str "host clock monotonic"), ("tracked_by", .null)]
        , .obj [("status", .str "open"), ("live", .bool false), ("evidence_or_reason", .str "deferred follow-up tracked in doc"), ("tracked_by", .str "docs/guide.md")] ])
    , ("findings", .arr [canonicalObservation]) ])
  let verDecoded ← expectOk "scen-i canonical verify go payload decodes"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verPayload))
  match verDecoded.verdict with
  | .go claims _ =>
    requireTrue s!"scen-i verify go decoded 5 claims (got {claims.length})" (claims.length == 5)
  | other => failTest s!"scen-i expected go verdict, got {reprStr other}"

  let verGoMachineCheckedPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "go")
    , ("inconclusive_reason", .null)
    , ("claims", .arr
        [ .obj [("status", .str "machine-checked"), ("live", .bool false), ("evidence_or_reason", .str "kernel proof passed"), ("tracked_by", .null)] ])
    , ("findings", .arr []) ])
  let _ ← expectOk "scen-i verify go with machine-checked primary claim decodes"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verGoMachineCheckedPayload))

  let verGoArguedPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "go")
    , ("inconclusive_reason", .null)
    , ("claims", .arr
        [ .obj [("status", .str "argued"), ("live", .bool false), ("evidence_or_reason", .str "derived from finite domain"), ("tracked_by", .null)] ])
    , ("findings", .arr []) ])
  let _ ← expectOk "scen-i verify go with argued primary claim decodes"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verGoArguedPayload))

  let verGoAssumedOnlyPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "go")
    , ("inconclusive_reason", .null)
    , ("claims", .arr
        [ .obj [("status", .str "assumed"), ("live", .bool false), ("evidence_or_reason", .str "assumed only"), ("tracked_by", .null)] ])
    , ("findings", .arr []) ])
  let verGoAssumedErr ← expectErr "scen-i verify go with assumed-only claim rejected"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verGoAssumedOnlyPayload))
  match verGoAssumedErr with
  | .verifyVerdictClaimMismatch _ => pure ()
  | other => failTest s!"scen-i expected verifyVerdictClaimMismatch for assumed-only go, got {reprStr other}"

  let verGoOpenOnlyPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "go")
    , ("inconclusive_reason", .null)
    , ("claims", .arr
        [ .obj [("status", .str "open"), ("live", .bool false), ("evidence_or_reason", .str "open only"), ("tracked_by", .str "docs/guide.md")] ])
    , ("findings", .arr []) ])
  let verGoOpenErr ← expectErr "scen-i verify go with open-only claim rejected"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verGoOpenOnlyPayload))
  match verGoOpenErr with
  | .verifyVerdictClaimMismatch _ => pure ()
  | other => failTest s!"scen-i expected verifyVerdictClaimMismatch for open-only go, got {reprStr other}"

  let verInconcOkPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "inconclusive")
    , ("inconclusive_reason", .str "external verifier timed out")
    , ("claims", .arr
        [ .obj [("status", .str "open"), ("live", .bool false), ("evidence_or_reason", .str "could not complete live check"), ("tracked_by", .null)] ])
    , ("findings", .arr []) ])
  let _ ← expectOk "scen-i verify inconclusive without fail claim decodes"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verInconcOkPayload))

  let verInconcFailPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "inconclusive")
    , ("inconclusive_reason", .str "check failed")
    , ("claims", .arr
        [ .obj [("status", .str "fail"), ("live", .bool true), ("evidence_or_reason", .str "command exited 1"), ("tracked_by", .null)] ])
    , ("findings", .arr []) ])
  let verInconcFailErr ← expectErr "scen-i verify inconclusive with fail claim rejected"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verInconcFailPayload))
  match verInconcFailErr with
  | .verifyVerdictClaimMismatch _ => pure ()
  | other => failTest s!"scen-i expected verifyVerdictClaimMismatch for inconclusive with fail, got {reprStr other}"

  let verInconcEmptyReasonPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "inconclusive")
    , ("inconclusive_reason", .str "   ")
    , ("claims", .arr [])
    , ("findings", .arr []) ])
  let verInconcEmptyErr ← expectErr "scen-i verify inconclusive with blank reason rejected"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verInconcEmptyReasonPayload))
  match verInconcEmptyErr with
  | .emptyValue "verify.inconclusive_reason" => pure ()
  | other => failTest s!"scen-i expected emptyValue for blank inconclusive_reason, got {reprStr other}"

  let policyForbid ← expectOk "scen-i policyForbid"
    (TrustedPolicySnapshot.construct true repoId "main" headSha polDig
      false ⟨none, none, none, none⟩ (.forbid none none) .park defaultNoSurfaceFastPath .allow false
      1 1 [] [] false none none true false [] false true .rebase defaultAutoFixBudgets 2)
  let verForbidGoErr ← expectErr "scen-i verify go rejected when forbid tests and unexpected_tests_detected"
    (decodeVerifyOutputJson policyForbid true pathExists pathExists (.content verGoMachineCheckedPayload))
  match verForbidGoErr with
  | .verifyVerdictClaimMismatch _ => pure ()
  | other => failTest s!"scen-i expected verifyVerdictClaimMismatch for forbid go, got {reprStr other}"
  let verNoSurfPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "no-surface")
    , ("inconclusive_reason", .null)
    , ("claims", .arr [])
    , ("findings", .arr []) ])
  let verForbidNoSurfErr ← expectErr "scen-i verify no-surface rejected when forbid tests and unexpected_tests_detected"
    (decodeVerifyOutputJson policyForbid true pathExists pathExists (.content verNoSurfPayload))
  match verForbidNoSurfErr with
  | .verifyVerdictClaimMismatch _ => pure ()
  | other => failTest s!"scen-i expected verifyVerdictClaimMismatch for forbid no-surface, got {reprStr other}"

  let verExtraIdPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "go")
    , ("inconclusive_reason", .null)
    , ("claims", .arr
        [ .obj [("id", .str "c1"), ("status", .str "pass"), ("live", .bool true), ("evidence_or_reason", .str "passed"), ("tracked_by", .null)] ])
    , ("findings", .arr []) ])
  let verExtraIdErr ← expectErr "scen-i verify claim extra key id rejected"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verExtraIdPayload))
  match verExtraIdErr with
  | .schemaViolation "verify_claim" _ => pure ()
  | other => failTest s!"scen-i expected verify_claim schemaViolation, got {reprStr other}"

  let verEmptyClaimsPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "go")
    , ("inconclusive_reason", .null)
    , ("claims", .arr [])
    , ("findings", .arr []) ])
  let verEmptyErr ← expectErr "scen-i verify go with empty claims rejected"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verEmptyClaimsPayload))
  match verEmptyErr with
  | .verifyVerdictClaimMismatch _ => pure ()
  | other => failTest s!"scen-i expected verifyVerdictClaimMismatch, got {reprStr other}"

  let verUntestedPayload := renderJson (.obj
    [ ("head_sha", .str headSha.value)
    , ("verdict", .str "go")
    , ("inconclusive_reason", .null)
    , ("claims", .arr
        [ .obj [("status", .str "untested"), ("live", .bool false), ("evidence_or_reason", .str "not run"), ("tracked_by", .null)] ])
    , ("findings", .arr []) ])
  let verUntestedErr ← expectErr "scen-i verify untested claim rejected"
    (decodeVerifyOutputJson policy false pathExists pathExists (.content verUntestedPayload))
  match verUntestedErr with
  | .verifyVerdictClaimMismatch _ => pure ()
  | other => failTest s!"scen-i expected verifyVerdictClaimMismatch for untested, got {reprStr other}"

  let fixerActor ← expectOk "scen-i fixerActor" (ActorId.parse "fixer-indep")
  let checkerActor ← expectOk "scen-i checkerActor" (ActorId.parse "checker-indep")
  let ownerActor ← expectOk "scen-i ownerActor" (ActorId.parse "owner-alice")
  let authorActor ← expectOk "scen-i authorActor" (ActorId.parse "author-i")
  let branchRef ← expectOk "scen-i branchRef" (BranchRef.parse "feat/rca-schema" "main")
  let chgId2 ← expectOk "scen-i chgId2" (ChangeId.parse "chg-prompt-schema-2")
  let occ1 := OccurrenceKey.singleton chgId
  let occ2 := OccurrenceKey.singleton chgId2
  let rc1 ← expectOk "scen-i root cause" (RootCause.construct .code "omitted boundary check")
  let mkSrc (cls? : Option DefectClass) (path : String) : IO DefectSource := do
    let sc ← expectOk s!"scen-i scope {path}" (SpecificScope.parseRepoFile path true)
    expectOk s!"scen-i source {path}" (DefectSource.construct repoId cls? (some sc))
  let srcNone ← mkSrc (some .overloadedBooleanState) "src/app.txt"
  let srcDetected ← mkSrc (some .unvalidatedBoundaryInput) "src/app.txt"
  let srcElim ← mkSrc (some .missingExhaustiveness) "src/app.txt"
  let srcDefAct ← mkSrc (some .vacuousAssertion) "src/app.txt"
  let srcDefExp ← mkSrc (some .adhocMultipassScanner) "src/app.txt"
  let srcFalsified ← mkSrc (some .concurrencyRace) "src/app.txt"
  let srcAccRisk ← mkSrc (some .mirrorOracleTest) "src/app.txt"
  let srcReopened ← mkSrc none "docs/guide.md"
  let mkDef (idStr : String) (src : DefectSource) (desc : String) : IO ChangeDefect := do
    let did ← expectOk s!"scen-i defectId {idStr}" (DefectId.parse idStr)
    return
      { defectId := did
        source := src
        attributedChanges := occ1
        rootCauses := NonEmptyList.singleton rc1
        contentKey := idStr
        description := desc
        repairIntroduced := false
        detectedAtHead := headSha
        instanceClosure := none
        systemicClosure := none }
  let defNone ← mkDef "def-none" srcNone "defect without sm1 record"
  let allRcaDefs : List ChangeDefect :=
    [ defNone
    , ← mkDef "def-det" srcDetected "first-time defect"
    , ← mkDef "def-elim" srcElim "eliminated upstream source"
    , ← mkDef "def-defact" srcDefAct "active deferral source"
    , ← mkDef "def-defexp" srcDefExp "expired deferral source"
    , ← mkDef "def-fals" srcFalsified "falsified elimination source"
    , ← mkDef "def-risk" srcAccRisk "owner accepted risk source"
    , ← mkDef "def-reopen" srcReopened "reopened risk source" ]
  let chkAuth : PersistedAuthorityRecord :=
    { repo := repoId, actor := checkerActor, principal := .independentChecker, origin := .unattendedAutomation, wasOwnerAuthority := false }
  let ownAuth : PersistedAuthorityRecord :=
    { repo := repoId, actor := ownerActor, principal := .humanOwner, origin := .explicitInteractive, wasOwnerAuthority := true }
  let riskRat ← expectOk "scen-i riskRat" (NonVacuousRationale.parse "Owner explicitly accepted risk for this scoped source")
  let reopenRat ← expectOk "scen-i reopenRat" (NonVacuousRationale.parse "Owner reopened risk after impact worsened")
  let trackRef ← expectOk "scen-i trackRef" (TrackingRef.parse "example-org/upstream#52")
  let sm1Fixtures : List SM1Record :=
    [ { source := srcDetected
        state := .defectDetected
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 2
        thresholdValid := by decide }
    , { source := srcElim
        state := .eliminatedUpstream ⟨.formalProof, [.deterministicCheck]⟩ chkAuth headSha
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    , { source := srcDefAct
        state := .deferredActive ⟨.proportionality, [.pendingCrossRepoLanding trackRef]⟩ chkAuth occ1
        seenOccurrences := NonEmptyList.singleton occ1
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 3
        thresholdValid := by decide }
    , { source := srcDefExp
        state := .deferredExpired ⟨.guardBloat, [.proportionality]⟩ (.recurrenceOnDistinctChange occ2)
        seenOccurrences := ⟨occ1, [occ2]⟩
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 2
        thresholdValid := by decide }
    , { source := srcFalsified
        state := .eliminationFalsified (NonEmptyList.singleton .deterministicCheck) occ2
        seenOccurrences := ⟨occ1, [occ2]⟩
        repairIntroducedCount := 0
        watermark := none
        churnThreshold := 2
        thresholdValid := by decide }
    , { source := srcAccRisk
        state := .ownerAcceptedRisk ownAuth riskRat
        seenOccurrences := ⟨occ1, [occ2]⟩
        repairIntroducedCount := 0
        watermark := some { source := srcAccRisk, acknowledgedCount := 2, acknowledgedBy := ownAuth, rationale := riskRat }
        churnThreshold := 2
        thresholdValid := by decide }
    , { source := srcReopened
        state := .reopenedByOwner ownAuth ownAuth reopenRat
        seenOccurrences := ⟨occ1, [occ2]⟩
        repairIntroducedCount := 0
        watermark := some { source := srcReopened, acknowledgedCount := 2, acknowledgedBy := ownAuth, rationale := riskRat }
        churnThreshold := 2
        thresholdValid := by decide } ]
  let rcaPrompt := buildRcaPrompt (← mkSpec .readOnlyRca) allRcaDefs sm1Fixtures (some fixerActor)
  let rcaExpectedTokens : List String :=
    [ "configured_fixer_actor: fixer-indep"
    , "sm1_state=none forms=[] bounds=[] occurrences=0 churn=0/none chronic_churn=false requires_owner_resolution=false"
    , "sm1_state=defect-detected forms=[] bounds=[] occurrences=1 churn=1/2 chronic_churn=false requires_owner_resolution=false"
    , s!"sm1_state=eliminated-upstream forms=[formal-proof, deterministic-check] landed_commit={headSha.value} bounds=[] occurrences=1 churn=1/3 chronic_churn=false requires_owner_resolution=false"
    , "sm1_state=deferred-active forms=[] bounds=[proportionality, pending-cross-repo-landing(example-org/upstream#52)] occurrences=1 churn=1/3 chronic_churn=false requires_owner_resolution=false"
    , "sm1_state=deferred-expired forms=[] bounds=[guard-bloat, proportionality] expiry_trigger=recurrence(chg-prompt-schema-2) occurrences=2 churn=2/2 chronic_churn=true requires_owner_resolution=true"
    , "sm1_state=elimination-falsified forms=[deterministic-check] bounds=[] occurrences=2 churn=2/2 chronic_churn=true requires_owner_resolution=true"
    , "sm1_state=owner-accepted-risk forms=[] bounds=[] occurrences=2 churn=0/2 chronic_churn=false requires_owner_resolution=false"
    , "sm1_state=reopened-by-owner forms=[] bounds=[] occurrences=2 churn=0/2 chronic_churn=false requires_owner_resolution=true"
    , "\"deleted-surface\"", "\"unrepresentable-type\"", "\"intent-spec-contract\""
    , "\"formal-proof\"", "\"deterministic-check\"", "\"owned-versioned-contract\"", "\"fail-closed-edge\""
    , "\"guard-bloat\"", "\"external-reality-limit\"", "\"proportionality\"", "\"pending-cross-repo-landing\""
    , "\"tracking_ref\"", "\"landed_commit\"", "\"fixer_actor\"", "NO extra keys such as \"churn_ack\""
    , "NEVER bare strings"
    , "MUST NEVER emit \"keep-standing\" when sm1_state is \"none\" or \"defect-detected\""
    , "Reserved Owner states (\"deferred-expired\", \"elimination-falsified\", \"reopened-by-owner\")" ]
  requirePromptContainsAll "scen-i rca prompt" rcaPrompt rcaExpectedTokens

  let ownership : RepoOwnership := { repo := repoId, owners := NonEmptyList.singleton ownerActor, humanOnlyGovernance := false }
  let csId ← expectOk "scen-i csId" (ChangeSetId.parse "cs-prompt-schema")
  let initSt := VandVCore.init ownership
  let chgRec : ChangeRecord := { changeId := chgId, repo := repoId, intent := intent, authorsAndFixers := NonEmptyList.singleton authorActor }
  let brFixture : BranchRunState :=
    { branch := branchRef
      runId := runId
      changeSetId := csId
      submittedHead := headSha
      changes := [chgRec]
      ejectedChanges := []
      sweptChanges := [chgId]
      closingRefs := []
      policy := some policy
      custody := some (.userOwned headSha)
      phase := .firstPrinciplesRCA (NonEmptyList.singleton defNone.defectId) CheckStep.allCore headSha
      defects := allRcaDefs
      stagedClosures := []
      verifiedUpstreamCommits := []
      settledEffects := []
      sweepsCompleted := 0
      reviewRepairRounds := 0
      verifyRepairRounds := 0
      autoFixUsed := zeroAutoFixBudgets
      ciPollAttempts := 0
      reconcileAttempts := 0
      stepResumeAttempts := 0
      passedWithOverride := false
      ciOverrideRationale := none
      stepStartedAtMs := 0
      roundStartedAtMs := 0
      lastActivityAtMs := 0
      lastObservedChangedPaths := changed }
  let stFixture : KernelState :=
    { initSt with
      ledger := { initSt.ledger with sm1 := sm1Fixtures }
      branchRuns := [brFixture] }

  for form in allEliminationForms do
    let elimPayload := renderJson (.obj
      [ ("proposals", .arr
          [ .obj
              [ ("defect_id", .str "def-det")
              , ("instance_action", .str "fixed-before-landing")
              , ("instance_rationale", .null)
              , ("systemic_action", .str "eliminated-upstream")
              , ("forms", .arr [.str form.wireName])
              , ("landed_commit", .str headSha.value)
              , ("bounds", .arr [])
              , ("systemic_rationale", .null)
              , ("fixer_actor", .null) ] ]) ])
    let elimDecoded ← expectOk s!"scen-i rca elimination form {form.wireName} decodes"
      (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content elimPayload))
    requireTrue s!"scen-i rca elimination form {form.wireName} defaulted fixer_actor"
      (elimDecoded.head.fixerActor == some fixerActor)

  for bKind in allDeferralBoundKinds do
    let trVal : JsonValue :=
      match bKind with
      | .pendingCrossRepoLanding => .str "example-org/upstream#52"
      | _ => .null
    let defPayload := renderJson (.obj
      [ ("proposals", .arr
          [ .obj
              [ ("defect_id", .str "def-det")
              , ("instance_action", .str "fixed-before-landing")
              , ("instance_rationale", .null)
              , ("systemic_action", .str "deferred-within-bounds")
              , ("forms", .arr [])
              , ("landed_commit", .null)
              , ("bounds", .arr [.obj [("kind", .str bKind.wireName), ("tracking_ref", trVal)]])
              , ("systemic_rationale", .null)
              , ("fixer_actor", .null) ] ]) ])
    let defDecoded ← expectOk s!"scen-i rca deferral bound {bKind.wireName} decodes"
      (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content defPayload))
    requireTrue s!"scen-i rca deferral bound {bKind.wireName} defaulted fixer_actor"
      (defDecoded.head.fixerActor == some fixerActor)

  let keepPayload := renderJson (.obj
    [ ("proposals", .arr
        [ .obj
            [ ("defect_id", .str "def-risk")
            , ("instance_action", .str "fixed-before-landing")
            , ("instance_rationale", .null)
            , ("systemic_action", .str "keep-standing")
            , ("forms", .arr [])
            , ("landed_commit", .null)
            , ("bounds", .arr [])
            , ("systemic_rationale", .null)
            , ("fixer_actor", .str fixerActor.value) ] ]) ])
  let _ ← expectOk "scen-i rca keep-standing decodes"
    (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content keepPayload))

  let riskAndExcPayload := renderJson (.obj
    [ ("proposals", .arr
        [ .obj
            [ ("defect_id", .str "def-reopen")
            , ("instance_action", .str "scoped-shipped-exception")
            , ("instance_rationale", .str "Requesting explicit Owner scoped shipped exception for bounded rollout")
            , ("systemic_action", .str "owner-accepted-risk")
            , ("forms", .arr [])
            , ("landed_commit", .null)
            , ("bounds", .arr [])
            , ("systemic_rationale", .str "Requesting explicit Owner risk acceptance for recurring doc drift")
            , ("fixer_actor", .null) ] ]) ])
  let riskAndExcDecoded ← expectOk "scen-i rca scoped-shipped-exception + owner-accepted-risk decodes"
    (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content riskAndExcPayload))
  requireTrue "scen-i rca scoped-shipped-exception fixerActor is none"
    riskAndExcDecoded.head.fixerActor.isNone

  let bareBoundPayload := renderJson (.obj
    [ ("proposals", .arr
        [ .obj
            [ ("defect_id", .str "def-det")
            , ("instance_action", .str "fixed-before-landing")
            , ("instance_rationale", .null)
            , ("systemic_action", .str "deferred-within-bounds")
            , ("forms", .arr [])
            , ("landed_commit", .null)
            , ("bounds", .arr [.str "proportionality"])
            , ("systemic_rationale", .null)
            , ("fixer_actor", .null) ] ]) ])
  let bareBoundErr ← expectErr "scen-i rca bare string bound rejected"
    (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content bareBoundPayload))
  match bareBoundErr with
  | .schemaViolation "rca.bound" _ => pure ()
  | other => failTest s!"scen-i expected rca.bound schemaViolation, got {reprStr other}"

  let missingTrackingPayload := renderJson (.obj
    [ ("proposals", .arr
        [ .obj
            [ ("defect_id", .str "def-det")
            , ("instance_action", .str "fixed-before-landing")
            , ("instance_rationale", .null)
            , ("systemic_action", .str "deferred-within-bounds")
            , ("forms", .arr [])
            , ("landed_commit", .null)
            , ("bounds", .arr [.obj [("kind", .str "pending-cross-repo-landing"), ("tracking_ref", .null)]])
            , ("systemic_rationale", .null)
            , ("fixer_actor", .null) ] ]) ])
  let missingTrackingErr ← expectErr "scen-i rca pending-cross-repo-landing missing tracking_ref rejected"
    (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content missingTrackingPayload))
  match missingTrackingErr with
  | .emptyValue "rca.bound.tracking_ref" => pure ()
  | other => failTest s!"scen-i expected emptyValue rca.bound.tracking_ref, got {reprStr other}"

  let placeholderTrackingPayload := renderJson (.obj
    [ ("proposals", .arr
        [ .obj
            [ ("defect_id", .str "def-det")
            , ("instance_action", .str "fixed-before-landing")
            , ("instance_rationale", .null)
            , ("systemic_action", .str "deferred-within-bounds")
            , ("forms", .arr [])
            , ("landed_commit", .null)
            , ("bounds", .arr [.obj [("kind", .str "pending-cross-repo-landing"), ("tracking_ref", .str "todo")]])
            , ("systemic_rationale", .null)
            , ("fixer_actor", .null) ] ]) ])
  let placeholderTrackingErr ← expectErr "scen-i rca placeholder tracking_ref rejected"
    (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content placeholderTrackingPayload))
  match placeholderTrackingErr with
  | .invalidTrackingRef _ => pure ()
  | other => failTest s!"scen-i expected invalidTrackingRef, got {reprStr other}"

  let unexpectedTrackingPayload := renderJson (.obj
    [ ("proposals", .arr
        [ .obj
            [ ("defect_id", .str "def-det")
            , ("instance_action", .str "fixed-before-landing")
            , ("instance_rationale", .null)
            , ("systemic_action", .str "deferred-within-bounds")
            , ("forms", .arr [])
            , ("landed_commit", .null)
            , ("bounds", .arr [.obj [("kind", .str "proportionality"), ("tracking_ref", .str "example-org/upstream#52")]])
            , ("systemic_rationale", .null)
            , ("fixer_actor", .null) ] ]) ])
  let unexpectedTrackingErr ← expectErr "scen-i rca non-cross-repo bound with tracking_ref rejected"
    (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content unexpectedTrackingPayload))
  match unexpectedTrackingErr with
  | .schemaViolation "rca.bound.tracking_ref" _ => pure ()
  | other => failTest s!"scen-i expected rca.bound.tracking_ref schemaViolation, got {reprStr other}"

  let badFormPayload := renderJson (.obj
    [ ("proposals", .arr
        [ .obj
            [ ("defect_id", .str "def-det")
            , ("instance_action", .str "fixed-before-landing")
            , ("instance_rationale", .null)
            , ("systemic_action", .str "eliminated-upstream")
            , ("forms", .arr [.str "prose-reminder"])
            , ("landed_commit", .str headSha.value)
            , ("bounds", .arr [])
            , ("systemic_rationale", .null)
            , ("fixer_actor", .null) ] ]) ])
  let badFormErr ← expectErr "scen-i rca prose-reminder form rejected"
    (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content badFormPayload))
  match badFormErr with
  | .schemaViolation "elimination_form" _ => pure ()
  | other => failTest s!"scen-i expected elimination_form schemaViolation, got {reprStr other}"

  let missingCommitPayload := renderJson (.obj
    [ ("proposals", .arr
        [ .obj
            [ ("defect_id", .str "def-det")
            , ("instance_action", .str "fixed-before-landing")
            , ("instance_rationale", .null)
            , ("systemic_action", .str "eliminated-upstream")
            , ("forms", .arr [.str "formal-proof"])
            , ("landed_commit", .null)
            , ("bounds", .arr [])
            , ("systemic_rationale", .null)
            , ("fixer_actor", .null) ] ]) ])
  let missingCommitErr ← expectErr "scen-i rca eliminated-upstream missing landed_commit rejected"
    (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content missingCommitPayload))
  match missingCommitErr with
  | .emptyValue "rca.proposal.landed_commit" => pure ()
  | other => failTest s!"scen-i expected emptyValue rca.proposal.landed_commit, got {reprStr other}"

  let extraKeyPayload := renderJson (.obj
    [ ("proposals", .arr
        [ .obj
            [ ("defect_id", .str "def-det")
            , ("instance_action", .str "fixed-before-landing")
            , ("instance_rationale", .null)
            , ("systemic_action", .str "deferred-within-bounds")
            , ("forms", .arr [])
            , ("landed_commit", .null)
            , ("bounds", .arr [.obj [("kind", .str "proportionality"), ("tracking_ref", .null)]])
            , ("systemic_rationale", .null)
            , ("fixer_actor", .null)
            , ("churn_ack", .str "unauthorized churn ack") ] ]) ])
  let extraKeyErr ← expectErr "scen-i rca extra churn_ack key rejected"
    (decodeRcaProposalsJson stFixture brFixture checkerActor fixerActor (.content extraKeyPayload))
  match extraKeyErr with
  | .schemaViolation "rca.proposal" _ => pure ()
  | other => failTest s!"scen-i expected rca.proposal schemaViolation, got {reprStr other}"

def scenarioJ_RcaSm1GroundingAndAutoRepair (env : TestHarnessEnv) : IO Unit := do
  let yaml :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 2\n" ++
    "  document: 2\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo VERIFY_J_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remoteDir, srcDir, mainSha) ← initBareAndWorkRepo env.workDir "scen-j" yaml
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]
  let ownerAlice ← expectOk "scen-j owner-alice" (ActorId.parse "owner-alice")
  let homeJ ← mkSubDir env.workDir "scen-j-home"

  let shaJ1 ← checkoutNewBranchAndCommit srcDir "feat/j1-review-autorepair"
    [("src/app.txt", "needs_bounds_j1=true\n")] "feat: review defect auto-repair via grounded RCA"
  let ghJ1 ← mkSubDir env.workDir "scen-j1-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-grounded-review-auto-repair"
  let cfgJ1 ← mkTestDriverConfig env homeJ srcDir remoteDir ghJ1
  let resJ1 ← expectOk "scen-j1 non-reserved review defect auto-repairs to checks-passed"
    (← runGate cfgJ1 (mkSimpleReq "j1-rev" "feat/j1-review-autorepair" shaJ1
      "Verify grounded RCA prompt routes non-reserved review defect through in-gate repair and full re-check"))
  requireTrue s!"scen-j1 terminal checks-passed without override (liveness={resJ1.status.liveness.wireName}, parked={resJ1.status.parked}, reasons={reprStr resJ1.status.parkingReasons})"
    (resJ1.status.liveness == .terminal && !resJ1.status.parked && resJ1.receipt.passed && !resJ1.receipt.passedWithOverride)
  requireTrue s!"scen-j1 repairRounds == 1 and fixBudget == 3 (got {resJ1.status.repairRounds}/{resJ1.status.fixBudget})"
    (resJ1.status.repairRounds == 1 && resJ1.status.fixBudget == 3)
  requireTrue "scen-j1 worktree cleaned and head advanced"
    (resJ1.worktreeDir.isNone && resJ1.receipt.validatedHead != some shaJ1)
  requireTrue "scen-j1 review==2, rca==1, fixer==1, document==1, verify==1"
    ((← readCounterFile env.fakeAgyDir "review") == 2 &&
     (← readCounterFile env.fakeAgyDir "rca") == 1 &&
     (← readCounterFile env.fakeAgyDir "fixer") == 1 &&
     (← readCounterFile env.fakeAgyDir "document") == 1 &&
     (← readCounterFile env.fakeAgyDir "verify") == 1)
  let rcaPromptJ1 ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_rca_1.txt")
  requirePromptContainsAll "scen-j1 rca prompt" rcaPromptJ1
    [ "configured_fixer_actor: fixer-indep"
    , "sm1_state=defect-detected forms=[] bounds=[] occurrences=1 churn=1/3 chronic_churn=false requires_owner_resolution=false"
    , "MUST NEVER emit \"keep-standing\""
    , "\"pending-cross-repo-landing\"" ]
  let (stJ1, entriesJ1) ← loadRehydratedState homeJ ownership
  requireTrue "scen-j1 ledger recorded 1 defect and 1 rework round"
    (stJ1.ledger.totalConfirmedDefectsObserved == 1 && stJ1.ledger.totalFixReworkRounds == 1)
  assertConsecutiveJournal "scen-j1" entriesJ1 resJ1.finalSeqNo

  let shaJ2 ← checkoutNewBranchAndCommit srcDir "feat/j2-readonly-doc-autorepair"
    [("docs/guide.md", "# Guide\nread-only factual drift\n")] "docs: factual drift caught by read-only document turn"
  let ghJ2 ← mkSubDir env.workDir "scen-j2-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-grounded-readonly-doc-auto-repair"
  let cfgJ2 ← mkTestDriverConfig env homeJ srcDir remoteDir ghJ2
  let resJ2 ← expectOk "scen-j2 read-only document defect auto-repairs to checks-passed"
    (← runGate cfgJ2 (mkSimpleReq "j2-doc" "feat/j2-readonly-doc-autorepair" shaJ2
      "Verify read-only document turn with null auto_edit_kind and empty modified_paths flows through grounded RCA and repair"))
  requireTrue s!"scen-j2 terminal checks-passed without override (liveness={resJ2.status.liveness.wireName}, parked={resJ2.status.parked}, reasons={reprStr resJ2.status.parkingReasons})"
    (resJ2.status.liveness == .terminal && !resJ2.status.parked && resJ2.receipt.passed && !resJ2.receipt.passedWithOverride)
  requireTrue s!"scen-j2 repairRounds == 1 and fixBudget == 3 (got {resJ2.status.repairRounds}/{resJ2.status.fixBudget})"
    (resJ2.status.repairRounds == 1 && resJ2.status.fixBudget == 3)
  requireTrue "scen-j2 review==2, document==2, rca==1, fixer==1, verify==1"
    ((← readCounterFile env.fakeAgyDir "review") == 2 &&
     (← readCounterFile env.fakeAgyDir "document") == 2 &&
     (← readCounterFile env.fakeAgyDir "rca") == 1 &&
     (← readCounterFile env.fakeAgyDir "fixer") == 1 &&
     (← readCounterFile env.fakeAgyDir "verify") == 1)
  let docPromptJ2 ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_document_1.txt")
  requireTrue "scen-j2 document prompt aligned for read-only null auto_edit_kind"
    (Host.containsSubstr docPromptJ2 "\"auto_edit_kind\": null, \"modified_paths\": []" &&
     !Host.containsSubstr docPromptJ2 "when \"auto_edit_kind\" is \"document-factual-defect\", \"modified_paths\" MUST be non-empty")
  let rcaPromptJ2 ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_rca_1.txt")
  requirePromptContainsAll "scen-j2 rca prompt" rcaPromptJ2
    [ "unclassified@file:docs/guide.md"
    , "sm1_state=defect-detected forms=[] bounds=[] occurrences=1 churn=1/3 chronic_churn=false requires_owner_resolution=false" ]

  let homeJ2b ← mkSubDir env.workDir "scen-j2b-home"
  let shaJ2b ← checkoutNewBranchAndCommit srcDir "feat/j2b-readonly-doc-multi-defect"
    [("docs/guide.md", "# Guide\ntwo read-only factual drifts\n")] "docs: two factual drifts caught in one read-only document pass"
  let ghJ2b ← mkSubDir env.workDir "scen-j2b-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-grounded-readonly-doc-multi-defect"
  let cfgJ2b ← mkTestDriverConfig env homeJ2b srcDir remoteDir ghJ2b
  let resJ2b ← expectOk "scen-j2b multi-defect read-only document pass auto-repairs in one cycle"
    (← runGate cfgJ2b (mkSimpleReq "j2b-doc-multi" "feat/j2b-readonly-doc-multi-defect" shaJ2b
      "Verify multi-defect read-only document pass batches all confirmed defects and preserves observations"))
  requireTrue s!"scen-j2b terminal checks-passed without override (liveness={resJ2b.status.liveness.wireName}, parked={resJ2b.status.parked}, reasons={reprStr resJ2b.status.parkingReasons})"
    (resJ2b.status.liveness == .terminal && !resJ2b.status.parked && resJ2b.receipt.passed && !resJ2b.receipt.passedWithOverride)
  requireTrue s!"scen-j2b single repair round resolved both defects (repairRounds={resJ2b.status.repairRounds})"
    (resJ2b.status.repairRounds == 1)
  requireTrue "scen-j2b review==2, document==2, rca==1, fixer==1, verify==1"
    ((← readCounterFile env.fakeAgyDir "review") == 2 &&
     (← readCounterFile env.fakeAgyDir "document") == 2 &&
     (← readCounterFile env.fakeAgyDir "rca") == 1 &&
     (← readCounterFile env.fakeAgyDir "fixer") == 1 &&
     (← readCounterFile env.fakeAgyDir "verify") == 1)
  let (stJ2b, entriesJ2b) ← loadRehydratedState homeJ2b ownership
  requireTrue s!"scen-j2b ledger recorded 2 defects, 1 observation, 1 rework round (defs={stJ2b.ledger.totalConfirmedDefectsObserved}, obs={stJ2b.ledger.totalNonBlockingObservations}, rew={stJ2b.ledger.totalFixReworkRounds})"
    (stJ2b.ledger.totalConfirmedDefectsObserved == 2 &&
     stJ2b.ledger.totalNonBlockingObservations == 1 &&
     stJ2b.ledger.totalFixReworkRounds == 1)
  let docEdActorJ2b ← expectOk "scen-j2b docEd" (ActorId.parse "doc-editor-indep")
  let hasPhantomDocEditorJ2b := stJ2b.ledger.changeAuthors.any fun (_, actors) => actors.contains docEdActorJ2b
  requireTrue "scen-j2b read-only document pass did not record phantom docEditorActor" (!hasPhantomDocEditorJ2b)
  assertConsecutiveJournal "scen-j2b" entriesJ2b resJ2b.finalSeqNo

  let homeJ3 ← mkSubDir env.workDir "scen-j3-home"
  let shaJ3 ← checkoutNewBranchAndCommit srcDir "feat/j3-blind-keep-standing"
    [("src/app.txt", "blind_keep_standing=true\n")] "feat: deliberate-break blind keep-standing on defect-detected"
  let ghJ3 ← mkSubDir env.workDir "scen-j3-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-blind-keep-standing-on-detected"
  let cfgJ3 ← mkTestDriverConfig env homeJ3 srcDir remoteDir ghJ3
  let resJ3 ← expectOk "scen-j3 blind keep-standing on defect-detected parks fail-closed"
    (← runGate cfgJ3 (mkSimpleReq "j3-blind" "feat/j3-blind-keep-standing" shaJ3
      "Verify VandVCore still parks fail-closed on blind keep-standing for defect-detected"))
  let hasMissingClosureJ3 := resJ3.status.parkingReasons.any fun
    | .missingTwoPartClosure _ => true
    | _ => false
  requireTrue "scen-j3 parked at repairRounds 0 without invoking fixer"
    (resJ3.status.liveness == .parked && resJ3.status.parked && !resJ3.receipt.passed &&
     resJ3.status.repairRounds == 0 && (← readCounterFile env.fakeAgyDir "fixer") == 0 && hasMissingClosureJ3)

  let shaJ4 ← checkoutNewBranchAndCommit srcDir "feat/j4-deferred-expired-park"
    [("src/app.txt", "second_change_triggers_expiry=true\n")] "feat: second change expiring deferred source"
  let ghJ4 ← mkSubDir env.workDir "scen-j4-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-expired-deferral-attempt"
  let cfgJ4 ← mkTestDriverConfig env homeJ srcDir remoteDir ghJ4
  let resJ4 ← expectOk "scen-j4 deferred-expired parks fail-closed even with deferral proposal"
    (← runGate cfgJ4 (mkSimpleReq "j4-exp" "feat/j4-deferred-expired-park" shaJ4
      "Verify deferred-expired surfaces exact SM1 standing state and parks fail-closed without bypassing Fork 4"))
  let hasExpiredJ4 := resJ4.status.parkingReasons.any fun
    | .deferredExpired _ => true
    | _ => false
  requireTrue s!"scen-j4 parked fail-closed with deferredExpired at repairRounds 0 (reasons={reprStr resJ4.status.parkingReasons})"
    (resJ4.status.liveness == .parked && resJ4.status.parked && !resJ4.receipt.passed &&
     resJ4.status.repairRounds == 0 && (← readCounterFile env.fakeAgyDir "fixer") == 0 && hasExpiredJ4)
  let rcaPromptJ4 ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_rca_1.txt")
  requirePromptContainsAll "scen-j4 rca prompt" rcaPromptJ4
    [ "sm1_state=deferred-expired"
    , "bounds=[proportionality]"
    , "expiry_trigger=recurrence(chg-j4-exp)"
    , "occurrences=2 churn=2/3 chronic_churn=false requires_owner_resolution=true" ]
  let branchJ4 ← expectOk "scen-j4 branch" (BranchRef.parse "feat/j4-deferred-expired-park" "main")
  let runIdJ4 ← expectOk "scen-j4 runId" (RunId.parse "run-j4-exp")
  let defClassJ4 ← expectOk "scen-j4 class" (DefectClass.parse "unvalidated-boundary-input")
  let defScopeJ4 ← expectOk "scen-j4 scope" (SpecificScope.parseRepoFile "src/app.txt" true)
  let defSrcJ4 ← expectOk "scen-j4 src" (DefectSource.construct ownership.repo (some defClassJ4) (some defScopeJ4))
  let riskRatJ4 ← expectOk "scen-j4 riskRat" (NonVacuousRationale.parse "Testing Fork 4 rejection under nested agent env")
  let cfgJ4AgentEnv ← mkTestDriverConfig env homeJ srcDir remoteDir ghJ4
    (authProbe := pure { mkCleanInteractiveEvidence with envMarkers := [("VANDV_AGENT_TURN", "1")] })
  let errJ4Fork4 ← expectErr "scen-j4 Fork 4 refuses agent env on deferred-expired"
    (← respondOwner cfgJ4AgentEnv ownership branchJ4 runIdJ4
      { actor := ownerAlice, principal := .humanOwner, payload := .acceptSystemicRisk defSrcJ4 riskRatJ4 })
  match errJ4Fork4 with
  | .authError (.nestedAgentEnvironment "VANDV_AGENT_TURN" "1") => pure ()
  | other => failTest s!"scen-j4 expected nestedAgentEnvironment, got {other.describe}"
  let (stJ4After, _) ← loadRehydratedState homeJ ownership
  requireTrue "scen-j4 Fork 4 refusal did not advance journal seqNo"
    (stJ4After.seqNo == resJ4.finalSeqNo)

  let homeJ5 ← mkSubDir env.workDir "scen-j5-home"
  let shaJ5a ← checkoutNewBranchAndCommit srcDir "feat/j5a-elim-pass"
    [("src/app.txt", "elim_first=true\n")] "feat: first defect closed via eliminated-upstream"
  let ghJ5a ← mkSubDir env.workDir "scen-j5a-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-grounded-elim-then-clean"
  writeText (env.fakeAgyDir ++ "/landed_commit") mainSha.value
  let cfgJ5a ← mkTestDriverConfig env homeJ5 srcDir remoteDir ghJ5a
  let resJ5a ← expectOk "scen-j5a eliminated-upstream auto-repair passes"
    (← runGate cfgJ5a (mkSimpleReq "j5a-elim" "feat/j5a-elim-pass" shaJ5a
      "Verify grounded RCA eliminated-upstream proposal verifies commit, repairs, and passes"))
  requireTrue s!"scen-j5a terminal pass at repairRounds 1/3 (liveness={resJ5a.status.liveness.wireName}, reasons={reprStr resJ5a.status.parkingReasons})"
    (resJ5a.status.liveness == .terminal && !resJ5a.status.parked && resJ5a.receipt.passed &&
     !resJ5a.receipt.passedWithOverride && resJ5a.status.repairRounds == 1 && resJ5a.status.fixBudget == 3)

  let shaJ5b ← checkoutNewBranchAndCommit srcDir "feat/j5b-elim-falsified"
    [("src/app.txt", "elim_recurred=true\n")] "feat: recurrence falsifying prior elimination"
  let ghJ5b ← mkSubDir env.workDir "scen-j5b-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-falsified-elim-attempt"
  writeText (env.fakeAgyDir ++ "/landed_commit") mainSha.value
  let cfgJ5b ← mkTestDriverConfig env homeJ5 srcDir remoteDir ghJ5b
  let resJ5b ← expectOk "scen-j5b elimination-falsified parks fail-closed"
    (← runGate cfgJ5b (mkSimpleReq "j5b-fals" "feat/j5b-elim-falsified" shaJ5b
      "Verify elimination-falsified surfaces exact SM1 standing state and parks fail-closed without bypassing Fork 4"))
  let hasFalsifiedJ5b := resJ5b.status.parkingReasons.any fun
    | .eliminationFalsified _ => true
    | _ => false
  requireTrue s!"scen-j5b parked fail-closed with eliminationFalsified at repairRounds 0 (reasons={reprStr resJ5b.status.parkingReasons})"
    (resJ5b.status.liveness == .parked && resJ5b.status.parked && !resJ5b.receipt.passed &&
     resJ5b.status.repairRounds == 0 && (← readCounterFile env.fakeAgyDir "fixer") == 0 && hasFalsifiedJ5b)
  let rcaPromptJ5b ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_rca_1.txt")
  requirePromptContainsAll "scen-j5b rca prompt" rcaPromptJ5b
    [ "sm1_state=elimination-falsified"
    , "forms=[deterministic-check]"
    , "occurrences=2 churn=2/3 chronic_churn=false requires_owner_resolution=true" ]
  let branchJ5b ← expectOk "scen-j5b branch" (BranchRef.parse "feat/j5b-elim-falsified" "main")
  let runIdJ5b ← expectOk "scen-j5b runId" (RunId.parse "run-j5b-fals")
  let defClassJ5b ← expectOk "scen-j5b class" (DefectClass.parse "missing-exhaustiveness")
  let defSrcJ5b ← expectOk "scen-j5b src" (DefectSource.construct ownership.repo (some defClassJ5b) (some defScopeJ4))
  let cfgJ5bNoTty ← mkTestDriverConfig env homeJ5 srcDir remoteDir ghJ5b
    (authProbe := pure { mkCleanInteractiveEvidence with isStdinTty := false, hasControllingTty := false })
  let errJ5bFork4 ← expectErr "scen-j5b Fork 4 refuses non-TTY on elimination-falsified"
    (← respondOwner cfgJ5bNoTty ownership branchJ5b runIdJ5b
      { actor := ownerAlice, principal := .humanOwner, payload := .acceptSystemicRisk defSrcJ5b riskRatJ4 })
  match errJ5bFork4 with
  | .authError (.nonInteractiveTtyRequired false false) => pure ()
  | other => failTest s!"scen-j5b expected nonInteractiveTtyRequired, got {other.describe}"
  let (stJ5bAfter, _) ← loadRehydratedState homeJ5 ownership
  requireTrue "scen-j5b Fork 4 refusal did not advance journal seqNo"
    (stJ5bAfter.seqNo == resJ5b.finalSeqNo)

def scenarioK_PRNarrativeTemplateSynthesisAndTitles (env : TestHarnessEnv) : IO Unit := do
  let pr51Intent := "ci(parity): pin gitleaks and shellcheck, reclaim ELF headroom, tighten CI parity"
  let pr51Title := sanitizeSingleLineTitle pr51Intent "feat: fallback"
  requireTrue s!"scen-j title <= 72 chars (got len={pr51Title.length}, val={reprStr pr51Title})"
    (pr51Title.length <= 72)
  requireTrue s!"scen-j title never clips mid-word (got {reprStr pr51Title})"
    (!pr51Title.endsWith "tighten C" &&
     pr51Title == "ci(parity): pin gitleaks and shellcheck, reclaim ELF headroom, tighten")

  let commaIntent := "ci(parity): pin gitleaks and shellcheck, reclaim ELF headroom, tightenings"
  let commaTitle := sanitizeSingleLineTitle commaIntent "feat: fallback"
  requireTrue s!"scen-j trims trailing dangling comma (got {reprStr commaTitle})"
    (commaTitle == "ci(parity): pin gitleaks and shellcheck, reclaim ELF headroom" &&
     !commaTitle.endsWith ",")

  let multiLineIntent := "\n  \n  feat(driver): synthesize PR narratives from gate artifacts  \n\nSecond paragraph details that must never spill into the title."
  let multiLineTitle := sanitizeSingleLineTitle multiLineIntent "feat: fallback"
  requireTrue s!"scen-j respects first non-empty line (got {reprStr multiLineTitle})"
    (multiLineTitle == "feat(driver): synthesize PR narratives from gate artifacts")

  let longToken := String.ofList (List.replicate 80 'x')
  let ccLongToken := sanitizeSingleLineTitle ("feat(scope): " ++ longToken) "feat: fallback"
  requireTrue s!"scen-j CC prefix with oversized single token keeps non-empty description (got {reprStr ccLongToken})"
    (ccLongToken.length == 72 && ccLongToken.startsWith "feat(scope): xxx")
  let ccSepLongToken := sanitizeSingleLineTitle ("feat(scope): - " ++ longToken) "feat: fallback"
  requireTrue s!"scen-j CC prefix followed by separator and oversized token preserves colon and description (got {reprStr ccSepLongToken})"
    (ccSepLongToken.length == 72 && ccSepLongToken.startsWith "feat(scope): - xxx")

  let blankTitle := sanitizeSingleLineTitle "   \n\t  \n" "feat: update branch"
  requireTrue s!"scen-j whitespace-only intent uses fallback (got {reprStr blankTitle})"
    (blankTitle == "feat: update branch")

  let tplContent :=
    "<!-- PR template comment -->\n\n" ++
    "# Intent accounting\n\n<!-- five parts -->\n\n" ++
    "# Decisions\n\n<!-- decisions -->\n\n" ++
    "# Accepted risk\n\n<!-- risk -->\n\n" ++
    "# Root cause\n\n<!-- root cause -->\n"
  let yamlWithTpl :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo TPL_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n" ++
    "pr:\n" ++
    "  template: \".github/pull_request_template.md\"\n" ++
    "  appendix: minimal\n"
  let (remTpl, srcTpl, _) ← initBareAndWorkRepo env.workDir "scen-j-tpl" yamlWithTpl
  writeText (srcTpl ++ "/.github/pull_request_template.md") tplContent
  let _ ← runGitSetup srcTpl #["add", ".github/pull_request_template.md"]
  let _ ← runGitSetup srcTpl #["commit", "-q", "-m", "chore: add trusted PR template"]
  let _ ← runGitSetup srcTpl #["push", "-q", "origin", "main"]

  let shaTpl ← checkoutNewBranchAndCommit srcTpl "feat/j-populated-tpl"
    [("src/app.txt", "populated_template=true\n")] "feat: populated template PR"
  let homeTpl ← mkSubDir env.workDir "scen-j-tpl-home"
  let ghTpl ← mkSubDir env.workDir "scen-j-tpl-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgTpl ← mkTestDriverConfig env homeTpl srcTpl remTpl ghTpl
  let reqTpl : RawGateEntryRequest :=
    { repoId := "example-org/example-repo"
      changeSetId := "cs-j-tpl"
      runId := "run-j-tpl-internal"
      branch := "feat/j-populated-tpl"
      defaultBranch := "main"
      submittedHeadSha := shaTpl.value
      repoOwners := ["owner-alice"]
      humanOnlyGovernance := false
      changes :=
        [ { changeId := "chg-j-tpl"
            intent := pr51Intent
            authorsAndFixers := ["author-j"] } ]
      nestedGateContext := false
      closingRefs := ["#53"] }
  let resTpl ← expectOk "scen-j populated template runGate" (← runGate cfgTpl reqTpl)
  requireTrue "scen-j populated template passed cleanly"
    (resTpl.status.liveness == .terminal && resTpl.receipt.passed && resTpl.worktreeDir.isNone)
  requireTrue "scen-j pr_narrative ran once" ((← readCounterFile env.fakeAgyDir "pr_narrative") == 1)
  requireTrue "scen-j created 1 PR" ((← readCounterFile ghTpl "pr_create") == 1)
  let prPrompt ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_pr_narrative_1.txt")
  requireTrue "scen-j pr_narrative prompt includes validated head_sha, changed path, verify evidence, and template"
    (Host.containsSubstr prPrompt shaTpl.value &&
     Host.containsSubstr prPrompt "- src/app.txt" &&
     Host.containsSubstr prPrompt "TPL_VERIFY_OK" &&
     Host.containsSubstr prPrompt "# Intent accounting")
  requireTrue "scen-j pr_narrative prompt omits internal run_id"
    (!Host.containsSubstr prPrompt "run-j-tpl-internal")
  let prJsonRaw ← readTextOrEmpty (ghTpl ++ "/pr_77.json")
  let prVal ← expectOk "scen-j parse pr_77.json" (parseJson prJsonRaw)
  let prTitle := ((prVal.getField? "title").bind JsonValue.asString?).getD ""
  let prBody := ((prVal.getField? "body").bind JsonValue.asString?).getD ""
  requireTrue s!"scen-j live PR title clean non-mid-word (got {reprStr prTitle})"
    (prTitle == "ci(parity): pin gitleaks and shellcheck, reclaim ELF headroom, tighten")
  requireTrue "scen-j live PR body preserves all 4 template headings in order"
    (GitHub.extractTemplateH1Headings prBody ==
      ["# Intent accounting", "# Decisions", "# Accepted risk", "# Root cause"])
  requireTrue "scen-j live PR body has populated intent accounting and AI disclosure"
    (Host.containsSubstr prBody "- Intent properties:" &&
     Host.containsSubstr prBody "AI-assisted" &&
     Host.containsSubstr prBody "Closes #53." &&
     Host.containsSubstr prBody Host.appendixStartMarker &&
     Host.containsSubstr prBody Host.attestationPrefix)
  requireTrue "scen-j live PR body never leaks run_id"
    (!Host.containsSubstr prBody "run-j-tpl-internal")

  let shaRetry ← checkoutNewBranchAndCommit srcTpl "feat/j-stub-retry"
    [("src/app.txt", "stub_retry=true\n")] "feat: stub retry recovery"
  let homeRetry ← mkSubDir env.workDir "scen-j-retry-home"
  let ghRetry ← mkSubDir env.workDir "scen-j-retry-gh"
  resetFakeAgyDir env.fakeAgyDir "pr-narrative-stub-then-fix"
  let cfgRetry ← mkTestDriverConfig env homeRetry srcTpl remTpl ghRetry
  let resRetry ← expectOk "scen-j stub-then-fix retries and passes"
    (← runGate cfgRetry (mkSimpleReq "j-retry" "feat/j-stub-retry" shaRetry
      "Recover from accidental all-None template stub within bounded correction budget"))
  requireTrue "scen-j stub-then-fix passed cleanly"
    (resRetry.status.liveness == .terminal && resRetry.receipt.passed)
  requireTrue s!"scen-j stub-then-fix invoked pr_narrative twice (got {← readCounterFile env.fakeAgyDir "pr_narrative"})"
    ((← readCounterFile env.fakeAgyDir "pr_narrative") == 2)
  requireTrue "scen-j stub-then-fix created 1 PR after correction"
    ((← readCounterFile ghRetry "pr_create") == 1)

  for (tag, badScenario, expectedReason) in
      [ ("always-stub", "pr-narrative-always-stub", "placeholder/None stubs"),
        ("always-leak", "pr-narrative-always-leak", "machine-local home directory path"),
        ("always-reordered", "pr-narrative-always-reordered", "missing or reordered required trusted pr.template headings"),
        ("always-checkbox", "pr-narrative-always-checkbox", "checked self-review task boxes") ] do
    let shaBad ← checkoutNewBranchAndCommit srcTpl ("feat/j-" ++ tag)
      [("src/app.txt", tag ++ "=true\n")] ("feat: fail-closed " ++ tag)
    let homeBad ← mkSubDir env.workDir ("scen-j-" ++ tag ++ "-home")
    let ghBad ← mkSubDir env.workDir ("scen-j-" ++ tag ++ "-gh")
    resetFakeAgyDir env.fakeAgyDir badScenario
    let cfgBad ← mkTestDriverConfig env homeBad srcTpl remTpl ghBad
    let resBad ← expectOk s!"scen-k {tag} parks fail-closed"
      (← runGate cfgBad (mkSimpleReq ("j-" ++ tag) ("feat/j-" ++ tag) shaBad
        s!"Verify fail-closed refusal for {tag}"))
    requireTrue s!"scen-k {tag} parked without passing"
      (resBad.status.liveness == .parked && resBad.status.parked && !resBad.receipt.passed)
    let reasonsText := String.intercalate " | " (resBad.status.parkingReasons.map reprStr)
    requireTrue s!"scen-k {tag} parkingReasons carry specific violation '{expectedReason}' (got {reasonsText})"
      (Host.containsSubstr reasonsText expectedReason)
    requireTrue s!"scen-k {tag} exhausted bounded 2-attempt narrative correction"
      ((← readCounterFile env.fakeAgyDir "pr_narrative") == 2)
    requireTrue s!"scen-k {tag} created 0 PRs on GitHub"
      ((← readCounterFile ghBad "pr_create") == 0)

  let yamlNoTpl :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'echo NO_TPL_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remNoTpl, srcNoTpl, _) ← initBareAndWorkRepo env.workDir "scen-j-notpl" yamlNoTpl
  let shaNoTpl ← checkoutNewBranchAndCommit srcNoTpl "feat/j-no-tpl"
    [("src/app.txt", "no_template=true\n")] "feat: repo without pr.template"
  let homeNoTpl ← mkSubDir env.workDir "scen-j-notpl-home"
  let ghNoTpl ← mkSubDir env.workDir "scen-j-notpl-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgNoTpl ← mkTestDriverConfig env homeNoTpl srcNoTpl remNoTpl ghNoTpl
  let resNoTpl ← expectOk "scen-j repo without pr.template passes"
    (← runGate cfgNoTpl (mkSimpleReq "j-notpl" "feat/j-no-tpl" shaNoTpl
      "Verify repositories without pr.template publish clean grounded narratives"))
  requireTrue "scen-j repo without pr.template passed cleanly"
    (resNoTpl.status.liveness == .terminal && resNoTpl.receipt.passed)
  let noTplPrJson ← readTextOrEmpty (ghNoTpl ++ "/pr_77.json")
  let noTplVal ← expectOk "scen-j parse no-tpl pr_77.json" (parseJson noTplPrJson)
  let noTplBody := ((noTplVal.getField? "body").bind JsonValue.asString?).getD ""
  requireTrue "scen-j no-template PR publishes grounded narrative, Verification, Risk Assessment, and attestation"
    (Host.containsSubstr noTplBody "src/app.txt" &&
     Host.containsSubstr noTplBody "## Verification" &&
     Host.containsSubstr noTplBody "## Risk Assessment" &&
     Host.containsSubstr noTplBody Host.attestationPrefix &&
     !Host.containsSubstr noTplBody "# Intent accounting")

def scenarioL_BareMirrorBaseRefsAndPrBaseOverride (env : TestHarnessEnv) : IO Unit := do
  let yamlDefault :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  prepare: \"sh -c 'set -eu; git show-ref >/dev/null; m1=$(git rev-parse --verify origin/main); m2=$(git rev-parse --verify main); m3=$(git rev-parse --verify origin/HEAD); sym=$(git symbolic-ref refs/remotes/origin/HEAD); test x$m1 = x$m2 && test x$m1 = x$m3 && test x$sym = xrefs/remotes/origin/main'\"\n" ++
    "  verify: \"sh -c 'set -eu; git show-ref >/dev/null; echo ORIGIN_MAIN=$(git rev-parse --verify origin/main); echo LOCAL_MAIN=$(git rev-parse --verify main); echo ORIGIN_HEAD=$(git rev-parse --verify origin/HEAD); echo ORIGIN_HEAD_SYM=$(git symbolic-ref refs/remotes/origin/HEAD); echo DIFF_ORIGIN_MAIN=$(git diff --name-only origin/main...HEAD | paste -sd , -); echo DIFF_LOCAL_MAIN=$(git diff --name-only main...HEAD | paste -sd , -); echo MIRROR_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remDef, srcDef, mainSha1) ← initBareAndWorkRepo env.workDir "scen-l-def" yamlDefault
  let shaDef1 ← checkoutNewBranchAndCommit srcDef "feat/l-mirror-default"
    [("src/app.txt", "mirror_default_v1=true\n")] "feat: verify default mirror refs in isolated gate worktree"
  let homeDef ← mkSubDir env.workDir "scen-l-def-home"
  let ghDef1 ← mkSubDir env.workDir "scen-l-def-gh1"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgDef1 ← mkTestDriverConfig env homeDef srcDef remDef ghDef1
  let resDef1 ← expectOk "scen-l1 default mirror refs runGate"
    (← runGate cfgDef1 (mkSimpleReq "l1-def" "feat/l-mirror-default" shaDef1
      "Verify commands.prepare and commands.verify resolve origin/main, main, origin/HEAD, and diff in isolated gate worktree"))
  requireTrue s!"scen-l1 passed cleanly (liveness={resDef1.status.liveness.wireName}, parked={resDef1.status.parked}, reasons={reprStr resDef1.status.parkingReasons})"
    (resDef1.status.liveness == .terminal && !resDef1.status.parked && resDef1.receipt.passed)
  let verPromptDef1 ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_verify_1.txt")
  requireTrue s!"scen-l1 commands.verify exited 0 with exact mirror base refs and non-empty diff (prompt={verPromptDef1})"
    (Host.containsSubstr verPromptDef1 "exit_code: 0" &&
     Host.containsSubstr verPromptDef1 s!"ORIGIN_MAIN={mainSha1.value}" &&
     Host.containsSubstr verPromptDef1 s!"LOCAL_MAIN={mainSha1.value}" &&
     Host.containsSubstr verPromptDef1 s!"ORIGIN_HEAD={mainSha1.value}" &&
     Host.containsSubstr verPromptDef1 "ORIGIN_HEAD_SYM=refs/remotes/origin/main" &&
     Host.containsSubstr verPromptDef1 "DIFF_ORIGIN_MAIN=src/app.txt" &&
     Host.containsSubstr verPromptDef1 "DIFF_LOCAL_MAIN=src/app.txt" &&
     Host.containsSubstr verPromptDef1 "MIRROR_VERIFY_OK")

  let _ ← runGitSetup srcDef #["checkout", "-q", "main"]
  writeText (srcDef ++ "/docs/main_v2.md") "main advanced\n"
  let _ ← runGitSetup srcDef #["add", "-A"]
  let _ ← runGitSetup srcDef #["commit", "-q", "-m", "chore: advance main to v2"]
  let _ ← runGitSetup srcDef #["push", "-q", "origin", "main"]
  let mainSha2Raw ← runGitSetup srcDef #["rev-parse", "HEAD"]
  let mainSha2 ← expectOk "scen-l2 mainSha2" (CommitSha.parse mainSha2Raw)
  requireTrue "scen-l2 mainSha2 advanced" (mainSha2 != mainSha1)
  let shaDef2 ← checkoutNewBranchAndCommit srcDef "feat/l-mirror-advance"
    [("src/app.txt", "mirror_default_v2=true\n")] "feat: verify mirror base refs advance when remote main moves"
  let ghDef2 ← mkSubDir env.workDir "scen-l-def-gh2"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgDef2 ← mkTestDriverConfig env homeDef srcDef remDef ghDef2
  let resDef2 ← expectOk "scen-l2 advanced main mirror refs runGate"
    (← runGate cfgDef2 (mkSimpleReq "l2-adv" "feat/l-mirror-advance" shaDef2
      "Verify mirror base refs update atomically when remote main advances"))
  requireTrue s!"scen-l2 passed cleanly (liveness={resDef2.status.liveness.wireName}, parked={resDef2.status.parked}, reasons={reprStr resDef2.status.parkingReasons})"
    (resDef2.status.liveness == .terminal && !resDef2.status.parked && resDef2.receipt.passed)
  let verPromptDef2 ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_verify_1.txt")
  requireTrue "scen-l2 commands.verify resolved advanced mainSha2"
    (Host.containsSubstr verPromptDef2 "exit_code: 0" &&
     Host.containsSubstr verPromptDef2 s!"ORIGIN_MAIN={mainSha2.value}" &&
     Host.containsSubstr verPromptDef2 s!"LOCAL_MAIN={mainSha2.value}" &&
     Host.containsSubstr verPromptDef2 s!"ORIGIN_HEAD={mainSha2.value}" &&
     Host.containsSubstr verPromptDef2 "DIFF_ORIGIN_MAIN=src/app.txt" &&
     Host.containsSubstr verPromptDef2 "MIRROR_VERIFY_OK")

  let yamlRel :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "pr:\n" ++
    "  base_branch: \"release/v1\"\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'set -eu; git show-ref >/dev/null; echo ORIGIN_REL=$(git rev-parse --verify origin/release/v1); echo LOCAL_REL=$(git rev-parse --verify release/v1); echo ORIGIN_MAIN=$(git rev-parse --verify origin/main); echo ORIGIN_HEAD=$(git rev-parse --verify origin/HEAD); echo ORIGIN_HEAD_SYM=$(git symbolic-ref refs/remotes/origin/HEAD); echo DIFF_ORIGIN_REL=$(git diff --name-only origin/release/v1...HEAD | paste -sd , -); echo DIFF_LOCAL_REL=$(git diff --name-only release/v1...HEAD | paste -sd , -); echo REL_MIRROR_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remRel, srcRel, relMainSha) ← initBareAndWorkRepo env.workDir "scen-l-rel" yamlRel
  let relBaseSha ← checkoutNewBranchAndCommit srcRel "release/v1"
    [("release_only/base_file.txt", "release v1 base\n")] "chore: create release/v1 base branch"
  let _ ← runGitSetup srcRel #["push", "-q", "-u", "origin", "release/v1"]
  let _ ← runGitSetup srcRel #["checkout", "-q", "-b", "feat/l-rel-override"]
  writeText (srcRel ++ "/src/app.txt") "release_override_mirror=true\n"
  let _ ← runGitSetup srcRel #["add", "-A"]
  let _ ← runGitSetup srcRel #["commit", "-q", "-m", "feat: branch off release/v1"]
  let shaRelRaw ← runGitSetup srcRel #["rev-parse", "HEAD"]
  let shaRel ← expectOk "scen-l3 shaRel" (CommitSha.parse shaRelRaw)
  let homeRel ← mkSubDir env.workDir "scen-l-rel-home"
  let ghRel ← mkSubDir env.workDir "scen-l-rel-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgRel ← mkTestDriverConfig env homeRel srcRel remRel ghRel
  let resRel ← expectOk "scen-l3 prBaseBranchOverride mirror refs runGate"
    (← runGate cfgRel (mkSimpleReq "l3-rel" "feat/l-rel-override" shaRel
      "Verify prBaseBranchOverride materializes origin/release/v1 and release/v1 before verify without clobbering origin/HEAD"))
  requireTrue s!"scen-l3 passed cleanly (liveness={resRel.status.liveness.wireName}, parked={resRel.status.parked}, reasons={reprStr resRel.status.parkingReasons})"
    (resRel.status.liveness == .terminal && !resRel.status.parked && resRel.receipt.passed)
  let verPromptRel ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_verify_1.txt")
  requireTrue s!"scen-l3 commands.verify resolved release/v1 override and preserved origin/HEAD -> origin/main (prompt={verPromptRel})"
    (Host.containsSubstr verPromptRel "exit_code: 0" &&
     Host.containsSubstr verPromptRel s!"ORIGIN_REL={relBaseSha.value}" &&
     Host.containsSubstr verPromptRel s!"LOCAL_REL={relBaseSha.value}" &&
     Host.containsSubstr verPromptRel s!"ORIGIN_MAIN={relMainSha.value}" &&
     Host.containsSubstr verPromptRel s!"ORIGIN_HEAD={relMainSha.value}" &&
     Host.containsSubstr verPromptRel "ORIGIN_HEAD_SYM=refs/remotes/origin/main" &&
     Host.containsSubstr verPromptRel "DIFF_ORIGIN_REL=src/app.txt" &&
     Host.containsSubstr verPromptRel "DIFF_LOCAL_REL=src/app.txt" &&
     !Host.containsSubstr verPromptRel "release_only/base_file.txt" &&
     Host.containsSubstr verPromptRel "REL_MIRROR_VERIFY_OK")

def pollAdmitStatusUntil
    (admitCfg : Admit.AdmitConfig)
    (pred : Admit.AdmitStatus → Bool)
    (attempts : Nat := 120) : IO (Option Admit.AdmitStatus) := do
  let rec go : Nat → IO (Option Admit.AdmitStatus)
    | 0 => pure none
    | n + 1 => do
      match ← Admit.admitStatus admitCfg with
      | .ok st =>
        if pred st then
          return some st
        else
          IO.sleep 25
          go n
      | .error _ =>
        IO.sleep 25
        go n
  go attempts

def scenarioM_HeavyStepsTimeoutAndLimitWiring (env : TestHarnessEnv) : IO Unit := do
  let yaml :=
    "allow_repo_commands: true\n" ++
    "no_ci: true\n" ++
    "heavy_steps:\n" ++
    "  verify:\n" ++
    "    memory: \"128MiB\"\n" ++
    "    limit: \"bounded-verify-cap-58\"\n" ++
    "    timeout: \"1s\"\n" ++
    "  lint:\n" ++
    "    memory: \"256MiB\"\n" ++
    "    limit: \"bounded-lint-waiter-58\"\n" ++
    "    timeout: \"10s\"\n"
  let (remDir, srcDir, mainSha) ← initBareAndWorkRepo env.workDir "scen-m-heavy" yaml
  let repoId ← expectOk "scen-m repoId" (RepoId.parse "example-org/example-repo")
  let digest ← expectOk "scen-m digest" (PolicyDigest.parse (Locks.sha256Hex yaml))
  let trustCtx : RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo := repoId
      trustedDefaultBranch := "main"
      trustedCommitSha := mainSha
      configDigest := digest
      prTemplateRegularBlob := false }
  let decoded ← expectOk "scen-m decodeRepoConfigYaml" (decodeRepoConfigYaml trustCtx (.content yaml))

  let homeM ← mkSubDir env.workDir "scen-m-home"
  let ghM ← mkSubDir env.workDir "scen-m-gh"
  let baseCfg ← mkTestDriverConfig env homeM srcDir remDir ghM
  let admitCfgM : Admit.AdmitConfig :=
    { vandvHome := homeM
      reservePolicy := .fixedBytes (1024 * 1048576)
      defaultTimeoutMs := 1800000
      pollIntervalMs := 25
      physicalRamOverrideBytes := some (2048 * 1048576) }
  let cfgM : DriverConfig :=
    { baseCfg with
      admitConfig := admitCfgM
      repoCommandTimeoutMs := 1800000 }

  let startMs ← IO.monoMsNow
  let timeoutRec ← expectOk "scen-m1 heavy_steps.verify.timeout enforces 1s cap over 30m default"
    (← runTrustedRepoCommand cfgM decoded.resourceHints srcDir .verify "verify" "sleep 5")
  let elapsedMs := (← IO.monoMsNow) - startMs
  requireTrue s!"scen-m1 verify ran via admission (admitted={timeoutRec.admitted})" timeoutRec.admitted
  requireTrue s!"scen-m1 heavy_steps.verify.timeout=1s killed sleep 5 (timedOut={timeoutRec.timedOut}, elapsedMs={elapsedMs})"
    (timeoutRec.timedOut && elapsedMs < 4000)

  let explicitRec ← expectOk "scen-m1b explicit timeoutMs? overrides heavy_steps.verify.timeout"
    (← runTrustedRepoCommand cfgM decoded.resourceHints srcDir .verify "verify" "sleep 2 && echo EXPLICIT_OK" (some 5000))
  requireTrue s!"scen-m1b explicit timeoutMs? succeeded (timedOut={explicitRec.timedOut}, exitCode={explicitRec.exitCode})"
    (explicitRec.admitted && !explicitRec.timedOut && explicitRec.exitCode == 0 &&
     Host.containsSubstr explicitRec.stdoutSummary "EXPLICIT_OK")

  let fallbackCfg : DriverConfig := { cfgM with repoCommandTimeoutMs := 1000 }
  let fallbackRec ← expectOk "scen-m1c non-heavy step uses repoCommandTimeoutMs fallback"
    (← runTrustedRepoCommand fallbackCfg decoded.resourceHints srcDir .lint "format" "sleep 5")
  requireTrue s!"scen-m1c non-heavy step timed out without admission (admitted={fallbackRec.admitted}, timedOut={fallbackRec.timedOut})"
    (!fallbackRec.admitted && fallbackRec.timedOut)

  let holderGrant ← expectOk "scen-m2 acquire 896MiB holder claim"
    (← Admit.acquireClaim admitCfgM
      { memoryBytes := 896 * 1048576
        limit := "holder-claim-58"
        timeoutMs := some 15000
        owner := "scen-m2-holder"
        worktree := srcDir })
  let lintStarted := homeM ++ "/lint.started"
  let lintRelease := homeM ++ "/lint.release"
  let lintCmd := s!"touch '{lintStarted}'; while [ ! -e '{lintRelease}' ]; do sleep 0.05; done; echo LINT_ADMITTED_OK"
  let lintTask ← IO.asTask (prio := .dedicated)
    (runTrustedRepoCommand cfgM decoded.resourceHints srcDir .lint "lint" lintCmd)
  let waitSt? ← pollAdmitStatusUntil admitCfgM (fun st => st.waiting.length == 1)
  match waitSt? with
  | none =>
    Admit.releaseClaim homeM holderGrant
    writeText lintRelease "release\n"
    let _ ← IO.wait lintTask
    failTest "scen-m2 timed out waiting for heavy_steps.lint waiter to queue under contention"
  | some waitSt =>
    let lintStartedEarly ← (System.FilePath.mk lintStarted).pathExists
    if lintStartedEarly then
      Admit.releaseClaim homeM holderGrant
      writeText lintRelease "release\n"
      let _ ← IO.wait lintTask
      failTest "scen-m2 heavy_steps.lint bypassed memory contention while holder held 896MiB"
    match waitSt.waiting with
    | [] =>
      Admit.releaseClaim homeM holderGrant
      writeText lintRelease "release\n"
      let _ ← IO.wait lintTask
      failTest "scen-m2 expected 1 waiter record"
    | w :: _ =>
      Admit.releaseClaim homeM holderGrant
      requireTrue s!"scen-m2 waiter limit wired from heavy_steps.lint.limit (got '{w.limit}')"
        (w.limit == "bounded-lint-waiter-58")
      requireTrue s!"scen-m2 waiter memory == 256MiB (got {w.memoryBytes})"
        (w.memoryBytes == 256 * 1048576)
      requireTrue s!"scen-m2 waiter timeoutMs == 10000 (got {w.timeoutMs})"
        (w.timeoutMs == 10000)

  let admittedSt? ← pollAdmitStatusUntil admitCfgM (fun st => st.admitted.length == 1 && st.waiting.isEmpty)
  writeText lintRelease "release\n"
  let lintTaskRes ← IO.wait lintTask
  let lintRec ← match lintTaskRes with
    | .ok r => expectOk "scen-m2 lint command finished" r
    | .error e => failTest s!"scen-m2 lint task threw: {e}"
  match admittedSt? with
  | none => failTest "scen-m2 did not observe live admitted claim for heavy_steps.lint"
  | some admSt =>
    match admSt.admitted with
    | [] => failTest "scen-m2 expected 1 admitted claim record"
    | c :: _ =>
      requireTrue s!"scen-m2 live claim limit wired from heavy_steps.lint.limit (got '{c.limit}')"
        (c.limit == "bounded-lint-waiter-58")
      requireTrue s!"scen-m2 live claim memory == 256MiB (got {c.memoryBytes})"
        (c.memoryBytes == 256 * 1048576)
      requireTrue s!"scen-m2 live claim timeoutMs == 10000 (got {c.timeoutMs})"
        (c.timeoutMs == 10000)
  requireTrue s!"scen-m2 lint command ran cleanly after admission (admitted={lintRec.admitted}, timedOut={lintRec.timedOut}, exitCode={lintRec.exitCode})"
    (lintRec.admitted && !lintRec.timedOut && lintRec.exitCode == 0 &&
     Host.containsSubstr lintRec.stdoutSummary "LINT_ADMITTED_OK")

  match decodeRepoConfigYaml trustCtx (.content "auto_fix:\n  ci: 3\n") with
  | .error (.unknownConfigKey k _) =>
    requireTrue s!"scen-m3 deleted auto_fix.ci rejected as auto_fix.ci (got '{k}')" (k == "auto_fix.ci")
  | .error err =>
    failTest s!"scen-m3 expected unknownConfigKey for auto_fix.ci, got {reprStr err}"
  | .ok _ =>
    failTest "scen-m3 expected unknownConfigKey for auto_fix.ci, got ok"
  match decodeRepoConfigYaml trustCtx (.content "heavy_steps:\n  verify:\n    memory: 1GiB\n    limit: cap\n    timeout: 0s\n") with
  | .error (.schemaViolation f _) =>
    requireTrue s!"scen-m3 zero heavy_steps timeout rejected (field={f})" (f == "heavy_steps.verify.timeout")
  | .error err =>
    failTest s!"scen-m3 expected schemaViolation for 0s timeout, got {reprStr err}"
  | .ok _ =>
    failTest "scen-m3 expected schemaViolation for 0s timeout, got ok"
  match decodeRepoConfigYaml trustCtx (.content "heavy_steps:\n  verify:\n    memory: 1GiB\n    limit: cap\n    timeout: 999999h\n") with
  | .error (.schemaViolation f _) =>
    requireTrue s!"scen-m3 excessive heavy_steps timeout > maxDurationMs rejected (field={f})" (f == "heavy_steps.verify.timeout")
  | .error err =>
    failTest s!"scen-m3 expected schemaViolation for > maxDurationMs timeout, got {reprStr err}"
  | .ok _ =>
    failTest "scen-m3 expected schemaViolation for > maxDurationMs timeout, got ok"
  let oversizedLim := String.ofList (List.replicate 513 'x')
  match decodeRepoConfigYaml trustCtx (.content ("heavy_steps:\n  verify:\n    memory: 1GiB\n    limit: \"" ++ oversizedLim ++ "\"\n")) with
  | .error (.tooLong f actual cap) =>
    requireTrue s!"scen-m3 oversized heavy_steps limit rejected (field={f}, actual={actual}, cap={cap})"
      (f == "heavy_steps.verify.limit" && actual == 513 && cap == 512)
  | .error err =>
    failTest s!"scen-m3 expected tooLong for 513-byte limit, got {reprStr err}"
  | .ok _ =>
    failTest "scen-m3 expected tooLong for 513-byte limit, got ok"
  IO.println "DriverTest Scenario M (heavy_steps timeout, limit admission contention, and auto_fix.ci refusal): OK"

def scenarioN_DocScopeContractAndSM1Isolation (env : TestHarnessEnv) : IO Unit := do
  let yaml :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 2\n" ++
    "  document: 2\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo VERIFY_N_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remoteDir, srcDir, _) ← initBareAndWorkRepo env.workDir "scen-n-docscope" yaml
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]
  let homeN ← mkSubDir env.workDir "scen-n-home"

  let shaN1 ← checkoutNewBranchAndCommit srcDir "feat/n1-doc-catchall-corrects"
    [("docs/guide.md", "# Guide\nneeds file-scoped repair\n")] "docs: update guide with initial catch-all correction"
  let ghN1 ← mkSubDir env.workDir "scen-n1-gh"
  resetFakeAgyDir env.fakeAgyDir "doc-unclassified-catchall-then-repo-file"
  let cfgN1 ← mkTestDriverConfig env homeN srcDir remoteDir ghN1
  let resN1 ← expectOk "scen-n1 catch-all doc finding rejected then corrected to repo-file and auto-repaired"
    (← runGate cfgN1 (mkSimpleReq "n1-doc" "feat/n1-doc-catchall-corrects" shaN1
      "Verify unclassified rule:doc-factual-accuracy triggers schema correction to repo-file and auto-repairs cleanly"))
  requireTrue s!"scen-n1 terminal checks-passed without override (liveness={resN1.status.liveness.wireName}, parked={resN1.status.parked}, reasons={reprStr resN1.status.parkingReasons})"
    (resN1.status.liveness == .terminal && !resN1.status.parked && resN1.receipt.passed && !resN1.receipt.passedWithOverride)
  requireTrue s!"scen-n1 repairRounds == 1 and document invoked 3 times (1 rejected + 1 corrected + 1 post-repair clean)"
    (resN1.status.repairRounds == 1 &&
     (← readCounterFile env.fakeAgyDir "document") == 3 &&
     (← readCounterFile env.fakeAgyDir "rca") == 1 &&
     (← readCounterFile env.fakeAgyDir "fixer") == 1)
  let (stN1, _) ← loadRehydratedState homeN ownership
  requireTrue "scen-n1 SM1 records only file-scoped docs/guide.md (zero catch-all rule:doc-factual-accuracy)"
    (stN1.ledger.sm1.length == 1 &&
     stN1.ledger.sm1.all (fun r => r.source.key.render == "unclassified@file:docs/guide.md" && r.totalDistinctOccurrences == 1))

  let shaN2 ← checkoutNewBranchAndCommit srcDir "feat/n2-second-doc-file"
    [("docs/other.md", "# Other\nsecond disjoint doc file\n")] "docs: update disjoint docs/other.md"
  let ghN2 ← mkSubDir env.workDir "scen-n2-gh"
  resetFakeAgyDir env.fakeAgyDir "doc-repo-file-second-doc-autorepair"
  let cfgN2 ← mkTestDriverConfig env homeN srcDir remoteDir ghN2
  let resN2 ← expectOk "scen-n2 disjoint repo-file doc finding auto-repairs without SM1 collision"
    (← runGate cfgN2 (mkSimpleReq "n2-doc" "feat/n2-second-doc-file" shaN2
      "Verify disjoint docs/other.md finding gets its own SM1 key without colliding with docs/guide.md"))
  requireTrue s!"scen-n2 terminal checks-passed without chronic-churn collision (liveness={resN2.status.liveness.wireName}, parked={resN2.status.parked}, reasons={reprStr resN2.status.parkingReasons})"
    (resN2.status.liveness == .terminal && !resN2.status.parked && resN2.receipt.passed && !resN2.receipt.passedWithOverride)
  let (stN2, _) ← loadRehydratedState homeN ownership
  let renderedSourcesN2 := stN2.ledger.sm1.map (fun r => r.source.key.render)
  requireTrue s!"scen-n2 SM1 keeps disjoint file keys (got {reprStr renderedSourcesN2})"
    (stN2.ledger.sm1.length == 2 &&
     renderedSourcesN2.contains "unclassified@file:docs/guide.md" &&
     renderedSourcesN2.contains "unclassified@file:docs/other.md" &&
     !renderedSourcesN2.contains "unclassified@rule:doc-factual-accuracy" &&
     stN2.ledger.sm1.all (fun r => r.totalDistinctOccurrences == 1))

  let homeN3 ← mkSubDir env.workDir "scen-n3-home"
  let shaN3 ← checkoutNewBranchAndCommit srcDir "feat/n3-doc-catchall-always"
    [("docs/guide.md", "# Guide\npersistent catch-all doc scope\n")] "docs: persistent catch-all doc scope fails closed"
  let ghN3 ← mkSubDir env.workDir "scen-n3-gh"
  resetFakeAgyDir env.fakeAgyDir "doc-unclassified-catchall-always"
  let cfgN3 ← mkTestDriverConfig env homeN3 srcDir remoteDir ghN3
  let errN3 ← expectErr "scen-n3 persistent document catch-all rule:doc-factual-accuracy fails closed"
    (← runGate cfgN3 (mkSimpleReq "n3-doc" "feat/n3-doc-catchall-always" shaN3
      "Verify persistent unclassified rule:doc-factual-accuracy on document turn fails closed without polluting SM1"))
  match errN3 with
  | .agentError (.malformedOutputAfterCorrection (.invalidScope _) (.invalidScope _) _) => pure ()
  | other => failTest s!"scen-n3 expected malformedOutputAfterCorrection invalidScope, got {other.describe}"
  let (stN3, _) ← loadRehydratedState homeN3 ownership
  requireTrue "scen-n3 rejected catch-all finding never enters SM1" stN3.ledger.sm1.isEmpty

  let homeN4 ← mkSubDir env.workDir "scen-n4-home"
  let shaN4 ← checkoutNewBranchAndCommit srcDir "feat/n4-review-catchall-always"
    [("docs/guide.md", "# Guide\npersistent catch-all review scope\n")] "docs: persistent catch-all review scope fails closed"
  let ghN4 ← mkSubDir env.workDir "scen-n4-gh"
  resetFakeAgyDir env.fakeAgyDir "review-unclassified-catchall-always"
  let cfgN4 ← mkTestDriverConfig env homeN4 srcDir remoteDir ghN4
  let errN4 ← expectErr "scen-n4 persistent review catch-all rule:doc-factual-accuracy fails closed"
    (← runGate cfgN4 (mkSimpleReq "n4-rev" "feat/n4-review-catchall-always" shaN4
      "Verify persistent unclassified rule:doc-factual-accuracy on review turn fails closed without polluting SM1"))
  match errN4 with
  | .agentError (.malformedOutputAfterCorrection (.invalidScope _) (.invalidScope _) _) => pure ()
  | other => failTest s!"scen-n4 expected malformedOutputAfterCorrection invalidScope, got {other.describe}"
  let (stN4, _) ← loadRehydratedState homeN4 ownership
  requireTrue "scen-n4 rejected review catch-all finding never enters SM1" stN4.ledger.sm1.isEmpty
  IO.println "DriverTest Scenario N (doc scope contract, correction recovery, fail-closed catch-all rejection, and SM1 file isolation): OK"

def commitOnCurrentBranch
    (srcDir branchName : String)
    (files : List (String × String))
    (msg : String) : IO CommitSha := do
  let _ ← runGitSetup srcDir #["checkout", "-q", branchName]
  for (rel, content) in files do
    writeText (srcDir ++ "/" ++ rel) content
  let _ ← runGitSetup srcDir #["add", "-A"]
  let _ ← runGitSetup srcDir #["commit", "-q", "-m", msg]
  let shaRaw ← runGitSetup srcDir #["rev-parse", "HEAD"]
  expectOk s!"commit on {branchName} sha" (CommitSha.parse shaRaw)

def scenarioN_PrepCrashAndDiffFailClosed (env : TestHarnessEnv) (ownership : RepoOwnership) : IO Unit := do
  let afterResweepFault : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .prepareResweepWorktree _ _ _ _ _ => pure (.error (.faultInjected "crash-after-resweep-wt"))
      | _ => pure (.ok ())
  let yamlPrepCrash :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 0\n" ++
    "commands:\n" ++
    "  prepare: \"true\"\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo PREP_CRASH_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remPrepC, srcPrepC, _) ← initBareAndWorkRepo env.workDir "scen-n-prep-crash" yamlPrepCrash
  let homePrepC ← mkSubDir env.workDir "scen-n-prep-crash-home"
  let ghPrepC ← mkSubDir env.workDir "scen-n-prep-crash-gh"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgPrepC ← mkTestDriverConfig env homePrepC srcPrepC remPrepC ghPrepC
  let shaPrepC1 ← checkoutNewBranchAndCommit srcPrepC "feat/n-prep-crash"
    [("src/app.txt", "prep_crash=true\n")] "feat: crash-after resweep with commands.prepare"
  let resPrepC1 ← expectOk "scen-n prep-crash run 1 parks"
    (← runGate cfgPrepC (mkSimpleReq "n-prep-c1" "feat/n-prep-crash" shaPrepC1
      "Verify commands.prepare crash recovery does not double-count rolling rework"))
  let shaPrepC2 ← commitOnCurrentBranch srcPrepC "feat/n-prep-crash"
    [("src/app.txt", "prep_crash=false\n")] "fix: local fix before commands.prepare crash"
  let cfgPrepCFault ← mkTestDriverConfig env homePrepC srcPrepC remPrepC ghPrepC
    (afterHook := some afterResweepFault)
  let errPrepC ← expectErr "scen-n prep-crash injected fault"
    (← runGate cfgPrepCFault (mkSimpleReq "n-prep-c2" "feat/n-prep-crash" shaPrepC2
      "Inject crash after checkout with commands.prepare configured"))
  match errPrepC with
  | .faultInjected "crash-after-resweep-wt" => pure ()
  | other => failTest s!"scen-n prep-crash expected faultInjected, got {other.describe}"
  let branchPrepC ← expectOk "scen-n prep-crash branch" (BranchRef.parse "feat/n-prep-crash" "main")
  let resPrepCRec ← expectOk "scen-n prep-crash recoverAndDrive retries and passes"
    (← recoverAndDrive cfgPrepC ownership branchPrepC resPrepC1.runId)
  requireTrue "scen-n prep-crash recovered cleanly to terminal pass"
    (resPrepCRec.status.liveness == .terminal && resPrepCRec.receipt.passed &&
     resPrepCRec.receipt.validatedHead == some shaPrepC2)
  let (stPrepCFin, entriesPrepCFin) ← loadRehydratedState homePrepC ownership
  let fvPrepC := projectFVMetrics stPrepCFin
  let rollPrepC := projectRollingFVMetrics stPrepCFin entriesPrepCFin (stPrepCFin.lastTimestampMs + 1000)
  requireTrue s!"scen-n prep-crash rolling FV avoids double-counting (life={fvPrepC.totalFixReworkRounds}, w7={rollPrepC.window7d.fixReworkRounds}, w30={rollPrepC.window30d.fixReworkRounds})"
    (fvPrepC.totalChangesObserved == 1 && fvPrepC.totalFixReworkRounds == 1 &&
     rollPrepC.window7d.fixReworkRounds == 1 && rollPrepC.window30d.fixReworkRounds == 1)

  let yamlPrepFailProt :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 0\n" ++
    "protected_paths:\n" ++
    "  - \"protected/**\"\n" ++
    "commands:\n" ++
    "  prepare: \"sh -c 'test ! -f protected/secret.txt'\"\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo PF_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remPf, srcPf, _) ← initBareAndWorkRepo env.workDir "scen-n-prepfail-prot" yamlPrepFailProt
  let homePf ← mkSubDir env.workDir "scen-n-prepfail-home"
  let ghPf ← mkSubDir env.workDir "scen-n-prepfail-gh"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgPf ← mkTestDriverConfig env homePf srcPf remPf ghPf
  let shaPf1 ← checkoutNewBranchAndCommit srcPf "feat/n-prepfail-prot"
    [("src/app.txt", "pf_bug=true\n")] "feat: trigger review park before protected prepare failure"
  let resPf1 ← expectOk "scen-n prepfail-prot run 1 parks"
    (← runGate cfgPf (mkSimpleReq "n-pf-1" "feat/n-prepfail-prot" shaPf1
      "Verify protected_paths cannot be bypassed when commands.prepare fails after checkout"))
  let shaPf2 ← commitOnCurrentBranch srcPf "feat/n-prepfail-prot"
    [("protected/secret.txt", "pf_protected=true\n")] "fix: touch protected path causing prepare failure"
  let resPf2 ← expectOk "scen-n prepfail-prot run 2 parks on resumeResweepPrepare"
    (← runGate cfgPf (mkSimpleReq "n-pf-2" "feat/n-prepfail-prot" shaPf2
      "Protected path edit with failing commands.prepare must park on resumeResweepPrepare"))
  let hasPfSafety := resPf2.status.parkingReasons.any fun | .pushSafetyBlocked _ => true | _ => false
  requireTrue s!"scen-n prepfail-prot parked with pushSafetyBlocked (reasons={reprStr resPf2.status.parkingReasons})"
    (resPf2.runId == resPf1.runId && resPf2.status.parked && !resPf2.receipt.passed && hasPfSafety)
  let (stPf2, _) ← loadRehydratedState homePf ownership
  let brPf2 ← match findBranchRunByRunId? stPf2 resPf1.runId with
    | some b => pure b
    | none => failTest "scen-n missing brPf2 after prepare failure"
  match brPf2.phase with
  | .parkedForOwner _ (.resumeResweepPrepare phPf thPf _ .review) =>
    requireTrue "scen-n prepfail-prot parked strictly on resumeResweepPrepare with 0 rework"
      (phPf == shaPf1 && thPf == shaPf2 && stPf2.ledger.totalFixReworkRounds == 0)
  | other => failTest s!"scen-n expected parkedForOwner(resumeResweepPrepare) after prepare failure, got {reprStr other}"
  let aliceActor ← expectOk "scen-n alice" (ActorId.parse "owner-alice")
  let aliceOwner ← expectOk "scen-n alice owner proof"
    (AuthorityProof.mintOwner ownership aliceActor .humanOwner .explicitInteractive [])
  let protRat ← expectOk "scen-n prot rat" (NonVacuousRationale.parse "Owner approval cannot bypass failed prepare")
  let errPfApproveProt ← expectErr "scen-n approveProtectedPathModification refused on resumeResweepPrepare"
    (step stPf2 (stPf2.lastTimestampMs + 1)
      (.ownerDecided (some resPf1.runId) (.approveProtectedPathModification aliceOwner protRat)))
  match errPfApproveProt with
  | .invalidPhase _ _ => pure ()
  | other => failTest s!"scen-n expected invalidPhase on approveProtectedPathModification over resumeResweepPrepare, got {reprStr other}"
  let pfFixer ← expectOk "scen-n fixer" (ActorId.parse "external-fixer-pf")
  let errPfExtFix ← expectErr "scen-n resumeAfterExternalFix refused on resumeResweepPrepare"
    (step stPf2 (stPf2.lastTimestampMs + 1)
      (.ownerDecided (some resPf1.runId)
        (.resumeAfterExternalFix aliceOwner shaPf2 .clean pfFixer ["protected/secret.txt"] none)))
  match errPfExtFix with
  | .invalidPhase _ _ => pure ()
  | other => failTest s!"scen-n expected invalidPhase on resumeAfterExternalFix over resumeResweepPrepare, got {reprStr other}"
  let dispPfRetry ← expectOk "scen-n retryParkedStep on resumeResweepPrepare re-emits prepareResweepWorktree"
    (step stPf2 (stPf2.lastTimestampMs + 1)
      (.ownerDecided (some resPf1.runId) (.retryParkedStep aliceOwner)))
  match dispPfRetry with
  | .appended stPfRetry cmdsPfRetry =>
    requireTrue "scen-n retryParkedStep re-emitted prepareResweepWorktree with original parkedHead"
      (cmdsPfRetry == [.prepareResweepWorktree resPf1.runId ownership.repo brPf2.branch shaPf1 shaPf2])
    let brPfRetry ← match findBranchRunByRunId? stPfRetry resPf1.runId with
      | some b => pure b
      | none => failTest "scen-n missing brPfRetry"
    match brPfRetry.phase with
    | .awaitingEffect pendPfRetry (.afterResweepWorktree phR thR _ .review) =>
      requireTrue "scen-n retry parkedHead/targetHead preserved" (phR == shaPf1 && thR == shaPf2)
      let dispPfClean ← expectOk "scen-n clean prepare retry surfaces protectedPathModified"
        (step stPfRetry (stPfRetry.lastTimestampMs + 1)
          (.effectCompleted pendPfRetry.idempotencyKey
            (.resweepWorktreePrepared shaPf2 .clean true ["protected/secret.txt"])))
      match dispPfClean with
      | .appended stPfClean _ =>
        let brPfClean ← match findBranchRunByRunId? stPfClean resPf1.runId with
          | some b => pure b
          | none => failTest "scen-n missing brPfClean"
        match brPfClean.phase with
        | .parkedForOwner rsC (.resumeSweepStep .rebase hC remC) =>
          let hasProtC := rsC.toList.any fun | .protectedPathModified _ => true | _ => false
          requireTrue "scen-n clean prepare retry enforces protectedPathModified and increments rework"
            (hC == shaPf2 && remC == CheckStep.allCore && hasProtC &&
             stPfClean.ledger.totalFixReworkRounds == 1)
        | other => failTest s!"scen-n expected parkedForOwner(resumeSweepStep) after clean prepare retry, got {reprStr other}"
      | .idempotentNoOp _ => failTest "scen-n expected appended for clean prepare retry"
      let brPfStaleCust : BranchRunState :=
        { brPfRetry with custody := some (.pipelineOwned "wt-pf-stale" shaPf1 shaPf1 .clean) }
      let stPfStaleCust : KernelState :=
        { stPfRetry with branchRuns := upsertBranchRun stPfRetry.branchRuns brPfStaleCust }
      let dispPfFailed ← expectOk "scen-n effectFailed on afterResweepWorktree degrades custody"
        (step stPfStaleCust (stPfStaleCust.lastTimestampMs + 1)
          (.effectCompleted pendPfRetry.idempotencyKey (.effectFailed "simulated mid-resweep failure")))
      match dispPfFailed with
      | .appended stPfFail cmdsPfFail =>
        requireTrue "scen-n effectFailed afterResweepWorktree emits zero commands" cmdsPfFail.isEmpty
        let brPfFail ← match findBranchRunByRunId? stPfFail resPf1.runId with
          | some b => pure b
          | none => failTest "scen-n missing brPfFail"
        requireTrue "scen-n effectFailed afterResweepWorktree degrades custody off clean"
          (!isCleanPipelineCustody brPfFail.custody && brPfFail.resweepSubmittedHeads.isEmpty)
        match brPfFail.custody with
        | some (.pipelineOwned _ _ _ .unreadableStatus) => pure ()
        | other => failTest s!"scen-n expected unreadableStatus after effectFailed, got {reprStr other}"
        let dispAbFail ← expectOk "scen-n abortRun from effectFailed resumeResweepPrepare preserves custody"
          (step stPfFail (stPfFail.lastTimestampMs + 1)
            (.ownerDecided (some resPf1.runId) (.abortRun aliceOwner "owner abort after resweep failure")))
        match dispAbFail with
        | .appended stAbFail cmdsAbFail =>
          requireTrue "scen-n abortRun after effectFailed emits zero cleanupWorktree commands" cmdsAbFail.isEmpty
          let brAbFail ← match findBranchRunByRunId? stAbFail resPf1.runId with
            | some b => pure b
            | none => failTest "scen-n missing brAbFail"
          requireTrue "scen-n abortRun transitioned to aborted without mutating custody"
            (brAbFail.phase == .aborted "owner abort after resweep failure" shaPf1 &&
             brAbFail.custody == brPfFail.custody)
        | .idempotentNoOp _ => failTest "scen-n expected appended for abortRun after effectFailed"
      | .idempotentNoOp _ => failTest "scen-n expected appended for effectFailed afterResweepWorktree"
      let mut stRec := stPfStaleCust
      for _ in List.range defaultMaxReconcileAttempts do
        let dispRec ← expectOk "scen-n reconcile resweep observed targetHead under commands.prepare"
          (step stRec (stRec.lastTimestampMs + 1)
            (.reconcilePendingEffect pendPfRetry.idempotencyKey (.resweepWorktreeObserved shaPf2 .clean ["protected/secret.txt"])))
        match dispRec with
        | .appended stNext _ => stRec := stNext
        | .idempotentNoOp _ => failTest "scen-n unexpected idempotentNoOp during reconcile exhaustion"
      let brRecLim ← match findBranchRunByRunId? stRec resPf1.runId with
        | some b => pure b
        | none => failTest "scen-n missing brRecLim"
      match brRecLim.phase, brRecLim.custody with
      | .parkedForOwner _ (.resumeResweepPrepare phL thL _ .review), some (.pipelineOwned _ _ curL .clean) =>
        requireTrue s!"scen-n reconcile-limit exhaustion recorded targetHead custody (cur={curL.value}, target={shaPf2.value})"
          (phL == shaPf1 && thL == shaPf2 && curL == shaPf2)
      | otherPh, otherCust =>
        failTest s!"scen-n expected resumeResweepPrepare with targetHead custody, got ({reprStr otherPh}, {reprStr otherCust})"
      let dispAbRecLim ← expectOk "scen-n abortRun after targetHead reconcile-limit preserves custody"
        (step stRec (stRec.lastTimestampMs + 1)
          (.ownerDecided (some resPf1.runId) (.abortRun aliceOwner "owner abort after targetHead reconcile limit")))
      match dispAbRecLim with
      | .appended _ cmdsAbRecLim =>
        requireTrue "scen-n abortRun after targetHead reconcile-limit emits zero cleanupWorktree commands"
          cmdsAbRecLim.isEmpty
      | .idempotentNoOp _ => failTest "scen-n expected appended for abortRun after targetHead reconcile-limit"
      let mut stRecParked := stPfStaleCust
      for _ in List.range defaultMaxReconcileAttempts do
        let dispRecP ← expectOk "scen-n reconcile resweep observed parkedHead"
          (step stRecParked (stRecParked.lastTimestampMs + 1)
            (.reconcilePendingEffect pendPfRetry.idempotencyKey (.resweepWorktreeObserved shaPf1 .clean [])))
        match dispRecP with
        | .appended stNext _ => stRecParked := stNext
        | .idempotentNoOp _ => failTest "scen-n unexpected idempotentNoOp during parkedHead reconcile exhaustion"
      let brRecParked ← match findBranchRunByRunId? stRecParked resPf1.runId with
        | some b => pure b
        | none => failTest "scen-n missing brRecParked"
      match brRecParked.phase, brRecParked.custody with
      | .parkedForOwner _ (.resumeResweepPrepare _ _ _ .review), some (.pipelineOwned _ _ curP .clean) =>
        requireTrue "scen-n parkedHead reconcile-limit preserved observed parkedHead custody" (curP == shaPf1)
      | otherPh, otherCust =>
        failTest s!"scen-n expected parkedHead resumeResweepPrepare, got ({reprStr otherPh}, {reprStr otherCust})"
      let dispAbRecParked ← expectOk "scen-n abortRun on clean parkedHead resumeResweepPrepare still refuses cleanupWorktree"
        (step stRecParked (stRecParked.lastTimestampMs + 1)
          (.ownerDecided (some resPf1.runId) (.abortRun aliceOwner "owner abort on parkedHead resumeResweepPrepare")))
      match dispAbRecParked with
      | .appended _ cmdsAbRecP =>
        requireTrue "scen-n abortRun on clean parkedHead resumeResweepPrepare emits zero commands" cmdsAbRecP.isEmpty
      | .idempotentNoOp _ => failTest "scen-n expected appended for abortRun on parkedHead resumeResweepPrepare"
      let dispRecMiss ← expectOk "scen-n worktreeMissing on afterResweepWorktree degrades custody"
        (step stPfStaleCust (stPfStaleCust.lastTimestampMs + 1)
          (.reconcilePendingEffect pendPfRetry.idempotencyKey .worktreeMissing))
      match dispRecMiss with
      | .appended stMiss cmdsMiss =>
        let brMiss ← match findBranchRunByRunId? stMiss resPf1.runId with
          | some b => pure b
          | none => failTest "scen-n missing brMiss"
        requireTrue "scen-n worktreeMissing on afterResweepWorktree degrades custody off clean"
          (cmdsMiss.isEmpty && !isCleanPipelineCustody brMiss.custody)
      | .idempotentNoOp _ => failTest "scen-n expected appended for worktreeMissing afterResweepWorktree"
      let keyReb := IdempotencyKey.derive ownership.repo resPf1.runId (stPfStaleCust.seqNo + 10) .sweepRebase
      let pendReb : PendingEffect :=
        { idempotencyKey := keyReb, command := .runTrustedCommand resPf1.runId .rebase "git rebase" }
      let brWaitReb : BranchRunState :=
        { brPfStaleCust with phase := .awaitingEffect pendReb (.afterRebase shaPf1 CheckStep.allCore) }
      let stWaitReb : KernelState :=
        { stPfStaleCust with branchRuns := upsertBranchRun stPfStaleCust.branchRuns brWaitReb }
      let dispRebFail ← expectOk "scen-n effectFailed on afterRebase degrades custody"
        (step stWaitReb (stWaitReb.lastTimestampMs + 1) (.effectCompleted keyReb (.effectFailed "rebase crashed")))
      match dispRebFail with
      | .appended stRebFail _ =>
        let brRebFail ← match findBranchRunByRunId? stRebFail resPf1.runId with
          | some b => pure b
          | none => failTest "scen-n missing brRebFail"
        requireTrue "scen-n effectFailed afterRebase degrades custody off clean" (!isCleanPipelineCustody brRebFail.custody)
        let dispAbReb ← expectOk "scen-n abortRun after effectFailed rebase preserves custody"
          (step stRebFail (stRebFail.lastTimestampMs + 1)
            (.ownerDecided (some resPf1.runId) (.abortRun aliceOwner "owner abort after failed rebase")))
        match dispAbReb with
        | .appended _ cmdsAbReb =>
          requireTrue "scen-n abortRun after effectFailed rebase emits zero cleanupWorktree commands" cmdsAbReb.isEmpty
        | .idempotentNoOp _ => failTest "scen-n expected appended for abortRun after failed rebase"
      | .idempotentNoOp _ => failTest "scen-n expected appended for effectFailed afterRebase"
    | other => failTest s!"scen-n expected awaitingEffect(afterResweepWorktree) after retryParkedStep, got {reprStr other}"
  | .idempotentNoOp _ => failTest "scen-n expected appended for retryParkedStep on resumeResweepPrepare"

  let pathsPf ← expectOk "scen-n resolveDriverPaths" (resolveDriverPaths homePf ownership.repo)
  let rtPf ← mkDriverRuntime pathsPf
  let missingParkedSha ← expectOk "scen-n missing sha" (CommitSha.parse "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef")
  let pfWtDir ← match resPf2.worktreeDir with
    | some d => pure d
    | none => failTest "scen-n missing pfWtDir"
  let pfSentinel := pfWtDir ++ "/abort_preserve_sentinel.txt"
  writeText pfSentinel "must-survive-resweep-abort\n"
  let dirtyNoDiffKey := IdempotencyKey.derive ownership.repo resPf1.runId (stPf2.seqNo + 1) .prepareResweep
  let dirtyNoDiffEv ← expectOk "scen-n execPrepareResweepWorktree dirty path skips diffNamesBetween"
    (← execPrepareResweepWorktree cfgPf rtPf stPf2 dirtyNoDiffKey resPf1.runId brPf2.branch missingParkedSha shaPf2)
  match dirtyNoDiffEv with
  | .effectCompleted k (.resweepWorktreePrepared obsH obsCl prepOk mods) =>
    requireTrue "scen-n dirty worktree with un-diffable parkedHead returns resweepWorktreePrepared directly"
      (k == dirtyNoDiffKey && obsH == shaPf2 && obsCl != .clean && !prepOk && mods.isEmpty)
  | other =>
    failTest s!"scen-n expected resweepWorktreePrepared on dirty worktree without diff error, got {Store.Codec.persistedEventKind (eraseToPersistedEvent other)}"
  let branchPf ← expectOk "scen-n pf branch" (BranchRef.parse "feat/n-prepfail-prot" "main")
  let resPfAborted ← expectOk "scen-n Driver.abortOwner from resumeResweepPrepare preserves worktree on disk"
    (← abortOwner cfgPf ownership branchPf resPf1.runId aliceActor .humanOwner "owner aborting failed resweep prepare")
  requireTrue "scen-n Driver.abortOwner from resumeResweepPrepare terminated cleanly while preserving worktree"
    (resPfAborted.status.liveness == .terminal && !resPfAborted.receipt.passed &&
     (← readTextOrEmpty pfSentinel) == "must-survive-resweep-abort\n")
  IO.FS.removeFile pfSentinel
  let prepFailNoDiffKey := IdempotencyKey.derive ownership.repo resPf1.runId (stPf2.seqNo + 2) .prepareResweep
  let prepFailNoDiffEv ← expectOk "scen-n execPrepareResweepWorktree failing prepare skips diffNamesBetween"
    (← execPrepareResweepWorktree cfgPf rtPf stPf2 prepFailNoDiffKey resPf1.runId brPf2.branch missingParkedSha shaPf2)
  match prepFailNoDiffEv with
  | .effectCompleted k (.resweepWorktreePrepared obsH obsCl prepOk mods) =>
    requireTrue "scen-n failing commands.prepare with un-diffable parkedHead returns resweepWorktreePrepared directly"
      (k == prepFailNoDiffKey && obsH == shaPf2 && obsCl == .clean && !prepOk && mods.isEmpty)
  | other =>
    failTest s!"scen-n expected resweepWorktreePrepared on failing prepare without diff error, got {Store.Codec.persistedEventKind (eraseToPersistedEvent other)}"
  let diffFailKey := IdempotencyKey.derive ownership.repo resPf1.runId (stPf2.seqNo + 3) .prepareResweep
  let diffFailEv ← expectOk "scen-n execPrepareResweepWorktree clean prepare diff error returns effectFailed"
    (← execPrepareResweepWorktree cfgPf rtPf stPf2 diffFailKey resPf1.runId brPf2.branch missingParkedSha shaPf1)
  match diffFailEv with
  | .effectCompleted k (.effectFailed _) =>
    requireTrue "scen-n diff failure effectFailed key matches" (k == diffFailKey)
  | other =>
    failTest s!"scen-n expected effectCompleted(effectFailed) when diffNamesBetween fails on clean prepare, got {Store.Codec.persistedEventKind (eraseToPersistedEvent other)}"

def scenarioN_SettlementRaces
    (ownership : RepoOwnership)
    (stBounded : KernelState)
    (brBase : BranchRunState)
    (defSrcL : DefectSource)
    (sm1Expired : List SM1Record)
    (shaL2 : CommitSha)
    (ratWaiv : NonVacuousRationale)
    (stB1 : KernelState)
    (pendB : PendingEffect) : IO Unit := do
  let aliceActor ← expectOk "scen-n race alice" (ActorId.parse "owner-alice")
  let aliceOwner ← expectOk "scen-n race alice owner proof"
    (AuthorityProof.mintOwner ownership aliceActor .humanOwner .explicitInteractive [])
  let stB1Sm1Race : KernelState :=
    { stB1 with ledger := { stB1.ledger with sm1 := sm1Expired } }
  let dispSm1Prot ← expectOk "scen-n concurrent reserved SM1 with protected path parks on protectedPathModified"
    (step stB1Sm1Race (stB1Sm1Race.lastTimestampMs + 1)
      (.effectCompleted pendB.idempotencyKey (.resweepWorktreePrepared shaL2 .clean true ["protected/secret.txt"])))
  match dispSm1Prot with
  | .appended stSp cmdsSp =>
    let brSp ← match findBranchRunByRunId? stSp brBase.runId with
      | some b => pure b
      | none => failTest "scen-n missing brSp"
    match brSp.phase with
    | .parkedForOwner rsSp (.resumeSweepStep .rebase hSp remSp) =>
      let hasProtSp := rsSp.toList.any fun | .protectedPathModified _ => true | _ => false
      requireTrue "scen-n concurrent SM1 + protected path enforces protectedPathModified and counts rework"
        (cmdsSp.isEmpty && hSp == shaL2 && remSp == CheckStep.allCore && hasProtSp &&
         stSp.ledger.totalFixReworkRounds == stB1Sm1Race.ledger.totalFixReworkRounds + 1)
      let errAcceptSp ← expectErr "scen-n acceptSystemicRisk cannot bypass protectedPathModified"
        (step stSp (stSp.lastTimestampMs + 1)
          (.ownerDecided (some brBase.runId) (.acceptSystemicRisk aliceOwner defSrcL ratWaiv)))
      match errAcceptSp with
      | .invalidPhase _ _ => pure ()
      | other => failTest s!"scen-n expected invalidPhase on acceptSystemicRisk over protectedPathModified, got {reprStr other}"
    | other => failTest s!"scen-n expected parkedForOwner(resumeSweepStep) on SM1 + protected path, got {reprStr other}"
  | .idempotentNoOp _ => failTest "scen-n expected appended for SM1 + protected path"

  let dispSm1Clean ← expectOk "scen-n concurrent reserved SM1 without protected path counts rework cleanly"
    (step stB1Sm1Race (stB1Sm1Race.lastTimestampMs + 1)
      (.effectCompleted pendB.idempotencyKey (.resweepWorktreePrepared shaL2 .clean true ["src/app.txt"])))
  match dispSm1Clean with
  | .appended stSc cmdsSc =>
    let brSc ← match findBranchRunByRunId? stSc brBase.runId with
      | some b => pure b
      | none => failTest "scen-n missing brSc"
    match brSc.phase with
    | .parkedForOwner rsSc (.resumeTwoPartClosure hSc remSc) =>
      let hasExpSc := rsSc.toList.any fun | .deferredExpired _ => true | _ => false
      requireTrue "scen-n concurrent SM1 drift adopts targetHead with 1:1 lifetime rework count"
        (cmdsSc.isEmpty && hSc == shaL2 && remSc == CheckStep.allCore && hasExpSc &&
         brSc.stagedClosures.isEmpty &&
         stSc.ledger.totalFixReworkRounds == stB1Sm1Race.ledger.totalFixReworkRounds + 1)
      let winEntries : List JournalEntry :=
        [ { seqNo := 1, timestampMs := 1000, repo := ownership.repo,
            event := .authorResweep brBase.runId shaL2 (NonEmptyList.singleton aliceActor) }
        , { seqNo := 2, timestampMs := 2000, repo := ownership.repo,
            event := .effectCompleted pendB.idempotencyKey (.resweepWorktreePrepared shaL2 .clean true ["src/app.txt"]) } ]
      let w7 := projectWindowFVMetrics winEntries 3000 7
      requireTrue s!"scen-n rolling window rework matches lifetime rework=1 on SM1 drift (got {w7.fixReworkRounds})"
        (w7.fixReworkRounds == 1)
    | other => failTest s!"scen-n expected parkedForOwner(resumeTwoPartClosure) on SM1 drift, got {reprStr other}"
  | .idempotentNoOp _ => failTest "scen-n expected appended for SM1 drift"

  let raceActor ← expectOk "scen-n race actor" (ActorId.parse "author-race-cert")
  let dispRaceEntry ← expectOk "scen-n authorResweep atomically records new actor before prepareResweepWorktree"
    (step stBounded (stBounded.lastTimestampMs + 1)
      (.authorResweep brBase.runId shaL2 (NonEmptyList.singleton raceActor)))
  match dispRaceEntry with
  | .appended stR1 _ =>
    let brR1 ← match findBranchRunByRunId? stR1 brBase.runId with
      | some b => pure b
      | none => failTest "scen-n missing brR1"
    match brR1.phase with
    | .awaitingEffect _ (.afterResweepWorktree _ _ _ _) =>
      requireTrue "scen-n authorResweep recorded raceActor in br.changes immediately at entry"
        (brR1.changes.all fun c => c.authorsAndFixers.contains raceActor)
      let srcAuthors := activeAuthorsForSourceAcrossRuns stR1.branchRuns stR1.ledger brR1 brR1.defects defSrcL
      requireTrue "scen-n raceActor appears in cross-branch activeAuthorsForSourceAcrossRuns while awaiting prepare"
        (srcAuthors.contains raceActor)
      let errSelfCert ← expectErr "scen-n raceActor blocked from minting independentChecker while resweep awaits"
        (AuthorityProof.mintIndependentChecker ownership.repo raceActor .independentChecker .unattendedAutomation srcAuthors)
      match errSelfCert with
      | .authorFixerConflict _ => pure ()
      | other => failTest s!"scen-n expected authorFixerConflict for raceActor during resweep, got {reprStr other}"
    | other => failTest s!"scen-n expected awaitingEffect afterResweepWorktree for actor-recording test, got {reprStr other}"
  | .idempotentNoOp _ => failTest "scen-n expected appended for actor-recording entry"

def scenarioN_RebaseDivergenceAndPublishContainment
    (env : TestHarnessEnv) (ownership : RepoOwnership) : IO Unit := do
  let yamlDiv :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 0\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo DIV_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remDiv, srcDiv, _) ← initBareAndWorkRepo env.workDir "scen-n-diverge" yamlDiv
  let homeDiv ← mkSubDir env.workDir "scen-n-div-home"
  let ghDiv ← mkSubDir env.workDir "scen-n-div-gh"
  let shaDiv1 ← checkoutNewBranchAndCommit srcDiv "feat/n-diverge"
    [("src/app.txt", "div_bug=true\n")] "feat: initial change before origin/main advances"
  let _ ← runGitSetup srcDiv #["checkout", "-q", "main"]
  writeText (srcDiv ++ "/upstream_m2.txt") "upstream_m2=true\n"
  let _ ← runGitSetup srcDiv #["add", "-A"]
  let _ ← runGitSetup srcDiv #["commit", "-q", "-m", "chore: advance main to M2"]
  let _ ← runGitSetup srcDiv #["push", "-q", "origin", "main"]
  let _ ← runGitSetup srcDiv #["checkout", "-q", "feat/n-diverge"]
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgDiv ← mkTestDriverConfig env homeDiv srcDiv remDiv ghDiv
  let resDiv1 ← expectOk "scen-n diverge run 1 rebases onto M2 and parks"
    (← runGate cfgDiv (mkSimpleReq "n-div-1" "feat/n-diverge" shaDiv1
      "Verify unchanged local HEAD after sweepRebase divergence fails closed"))
  let divWtDir ← match resDiv1.worktreeDir with
    | some d => pure d
    | none => failTest "scen-n diverge run 1 missing worktreeDir"
  let parkedRebHead ← runGitSetup divWtDir #["rev-parse", "HEAD"]
  requireTrue s!"scen-n diverge run 1 rebased parkedHead away from local shaDiv1 (parked={parkedRebHead}, local={shaDiv1.value})"
    (resDiv1.status.parked && parkedRebHead != shaDiv1.value)
  let errDivSame ← expectErr "scen-n unchanged local HEAD after rebase fails closed"
    (← runGate cfgDiv (mkSimpleReq "n-div-same" "feat/n-diverge" shaDiv1
      "Re-running with untouched local HEAD after rebase must fail closed"))
  match errDivSame with
  | .domainRejection (.branchHasNonTerminalRun b rid) =>
    requireTrue "scen-n diverge unchanged HEAD rejected with branchHasNonTerminalRun"
      (b == "feat/n-diverge" && rid == resDiv1.runId)
  | other => failTest s!"scen-n diverge unchanged HEAD expected branchHasNonTerminalRun, got {other.describe}"
  let wtAfterSame ← runGitSetup divWtDir #["rev-parse", "HEAD"]
  requireTrue "scen-n diverge unchanged HEAD left worktree untouched at parkedRebHead"
    (wtAfterSame == parkedRebHead)
  let (stDivAfterSame, _) ← loadRehydratedState homeDiv ownership
  requireTrue "scen-n diverge unchanged HEAD kept totalFixReworkRounds == 0"
    (stDivAfterSame.ledger.totalFixReworkRounds == 0)

  let shaDiv2 ← commitOnCurrentBranch srcDiv "feat/n-diverge"
    [("src/app.txt", "div_bug=false\n")] "fix: commit resweep H2 and push to origin"
  let _ ← runGitSetup srcDiv #["push", "-q", "origin", "feat/n-diverge"]
  let _ ← runGitSetup srcDiv #["checkout", "-q", "main"]
  writeText (srcDiv ++ "/upstream_m3.txt") "upstream_m3=true\n"
  let _ ← runGitSetup srcDiv #["add", "-A"]
  let _ ← runGitSetup srcDiv #["commit", "-q", "-m", "chore: advance main to M3 before resweep rebase"]
  let _ ← runGitSetup srcDiv #["push", "-q", "origin", "main"]
  let _ ← runGitSetup srcDiv #["checkout", "-q", "feat/n-diverge"]
  let resDiv2 ← expectOk "scen-n pushed resweep H2 rebased onto M3 publishes cleanly"
    (← runGate cfgDiv (mkSimpleReq "n-div-2" "feat/n-diverge" shaDiv2
      "Pushed resweep commit H2 rebased onto advanced origin/main must publish cleanly"))
  let div2ValHead ← match resDiv2.receipt.validatedHead with
    | some h => pure h
    | none => failTest "scen-n diverge run 2 missing validatedHead"
  requireTrue s!"scen-n diverge run 2 passed cleanly after rebasing H2 onto M3 (h2={shaDiv2.value}, val={div2ValHead.value})"
    (resDiv2.runId == resDiv1.runId && resDiv2.status.liveness == .terminal &&
     resDiv2.receipt.passed && !resDiv2.receipt.passedWithOverride && div2ValHead != shaDiv2)
  let (stDiv2, _) ← loadRehydratedState homeDiv ownership
  let brDiv2 ← match findBranchRunByRunId? stDiv2 resDiv1.runId with
    | some b => pure b
    | none => failTest "scen-n missing brDiv2"
  requireTrue "scen-n brDiv2 recorded shaDiv2 in resweepSubmittedHeads"
    (brDiv2.submittedHead == shaDiv1 && brDiv2.resweepSubmittedHeads == [shaDiv2])
  let actorDiv ← expectOk "scen-n div actor" (ActorId.parse "author-div-check")
  let brDivSecondPark : BranchRunState :=
    { brDiv2 with
      phase := .parkedForOwner (NonEmptyList.singleton (.autoFixBudgetExhausted .review))
        (.resumeTwoPartClosure div2ValHead CheckStep.allCore)
      custody := some (.pipelineOwned "wt-div-check" shaDiv1 div2ValHead .clean) }
  let stDivSecondPark : KernelState :=
    { stDiv2 with branchRuns := upsertBranchRun stDiv2.branchRuns brDivSecondPark }
  requireTrue "scen-n projectAuthorResweepCandidate rejects repeated prior resweep H2 after H2->H2_reb"
    (projectAuthorResweepCandidate stDivSecondPark "feat/n-diverge" shaDiv2 == none)
  requireTrue "scen-n projectAuthorResweepCandidate rejects original H1 after H2->H2_reb"
    (projectAuthorResweepCandidate stDivSecondPark "feat/n-diverge" shaDiv1 == none)
  let errRepeatH2 ← expectErr "scen-n step authorResweep rejects repeated prior resweep H2"
    (step stDivSecondPark (stDivSecondPark.lastTimestampMs + 1)
      (.authorResweep brDiv2.runId shaDiv2 (NonEmptyList.singleton actorDiv)))
  match errRepeatH2 with
  | .incompatibleEffectOutcome _ => pure ()
  | other => failTest s!"scen-n expected incompatibleEffectOutcome on repeated H2, got {reprStr other}"
  let errRepeatH1 ← expectErr "scen-n step authorResweep rejects original submittedHead H1"
    (step stDivSecondPark (stDivSecondPark.lastTimestampMs + 1)
      (.authorResweep brDiv2.runId shaDiv1 (NonEmptyList.singleton actorDiv)))
  match errRepeatH1 with
  | .incompatibleEffectOutcome _ => pure ()
  | other => failTest s!"scen-n expected incompatibleEffectOutcome on repeated H1, got {reprStr other}"

  let (remOrig, srcOrig, _) ← initBareAndWorkRepo env.workDir "scen-n-orig-remote" yamlDiv
  let homeOrig ← mkSubDir env.workDir "scen-n-orig-home"
  let ghOrig ← mkSubDir env.workDir "scen-n-orig-gh"
  let shaOrig1 ← checkoutNewBranchAndCommit srcOrig "feat/n-orig-remote"
    [("src/app.txt", "orig_bug=true\n")] "feat: initial H1 pushed to origin"
  let _ ← runGitSetup srcOrig #["push", "-q", "origin", "feat/n-orig-remote"]
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgOrig ← mkTestDriverConfig env homeOrig srcOrig remOrig ghOrig
  let resOrig1 ← expectOk "scen-n orig-remote run 1 parks"
    (← runGate cfgOrig (mkSimpleReq "n-orig-1" "feat/n-orig-remote" shaOrig1
      "Verify origin staying at H1 while local H2 rebases onto advanced main still publishes"))
  requireTrue "scen-n orig-remote run 1 parked" resOrig1.status.parked
  let shaOrig2 ← commitOnCurrentBranch srcOrig "feat/n-orig-remote"
    [("src/app.txt", "orig_bug=false\n")] "fix: unpushed local resweep H2"
  let _ ← runGitSetup srcOrig #["checkout", "-q", "main"]
  writeText (srcOrig ++ "/upstream_orig_m2.txt") "orig_m2=true\n"
  let _ ← runGitSetup srcOrig #["add", "-A"]
  let _ ← runGitSetup srcOrig #["commit", "-q", "-m", "chore: advance main while origin stays at H1"]
  let _ ← runGitSetup srcOrig #["push", "-q", "origin", "main"]
  let _ ← runGitSetup srcOrig #["checkout", "-q", "feat/n-orig-remote"]
  let resOrig2 ← expectOk "scen-n orig-remote H1 on remote with rebased local H2 publishes cleanly"
    (← runGate cfgOrig (mkSimpleReq "n-orig-2" "feat/n-orig-remote" shaOrig2
      "Origin at initial H1 must still pass containment after resweep H2 rebase"))
  requireTrue "scen-n orig-remote run 2 passed cleanly after rebase"
    (resOrig2.runId == resOrig1.runId && resOrig2.status.liveness == .terminal &&
     resOrig2.receipt.passed && !resOrig2.receipt.passedWithOverride &&
     resOrig2.receipt.validatedHead != some shaOrig2)

  let (remUnrel, srcUnrel, _) ← initBareAndWorkRepo env.workDir "scen-n-unrel-remote" yamlDiv
  let homeUnrel ← mkSubDir env.workDir "scen-n-unrel-home"
  let ghUnrel ← mkSubDir env.workDir "scen-n-unrel-gh"
  let shaUnrel1 ← checkoutNewBranchAndCommit srcUnrel "feat/n-unrel"
    [("src/app.txt", "unrel_bug=true\n")] "feat: initial H1 for unrelated remote push test"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgUnrel ← mkTestDriverConfig env homeUnrel srcUnrel remUnrel ghUnrel
  let resUnrel1 ← expectOk "scen-n unrel-remote run 1 parks"
    (← runGate cfgUnrel (mkSimpleReq "n-unrel-1" "feat/n-unrel" shaUnrel1
      "Verify unrelated remote commit still fails closed on resweep publish"))
  requireTrue "scen-n unrel-remote run 1 parked" resUnrel1.status.parked
  let shaUnrel2 ← commitOnCurrentBranch srcUnrel "feat/n-unrel"
    [("src/app.txt", "unrel_bug=false\n")] "fix: local resweep H2"
  let _ ← runGitSetup srcUnrel #["checkout", "-q", "main"]
  let _ ← runGitSetup srcUnrel #["checkout", "-q", "-b", "tmp-unrelated"]
  writeText (srcUnrel ++ "/unrelated_remote.txt") "unrelated_teammate_push=true\n"
  let _ ← runGitSetup srcUnrel #["add", "-A"]
  let _ ← runGitSetup srcUnrel #["commit", "-q", "-m", "chore: unrelated remote commit"]
  let _ ← runGitSetup srcUnrel #["push", "-q", "--force", "origin", "tmp-unrelated:refs/heads/feat/n-unrel"]
  let _ ← runGitSetup srcUnrel #["checkout", "-q", "feat/n-unrel"]
  let resUnrel2 ← expectOk "scen-n unrel-remote run 2 parks fail-closed at publish"
    (← runGate cfgUnrel (mkSimpleReq "n-unrel-2" "feat/n-unrel" shaUnrel2
      "Unrelated remote head must fail containment with pushSafetyBlocked"))
  let hasUnrelBlocked := resUnrel2.status.parkingReasons.any fun
    | .pushSafetyBlocked detail => Host.containsSubstr detail "missingContainmentEvidence"
    | _ => false
  requireTrue s!"scen-n unrel-remote parked with pushSafetyBlocked(missingContainmentEvidence) (reasons={reprStr resUnrel2.status.parkingReasons})"
    (resUnrel2.runId == resUnrel1.runId && resUnrel2.status.parked && !resUnrel2.receipt.passed && hasUnrelBlocked)

def scenarioN_AuthorResweepAndReservedFailClosed (env : TestHarnessEnv) : IO Unit := do
  let yamlResweep :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 0\n" ++
    "protected_paths:\n" ++
    "  - \"protected/**\"\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo RESWEEP_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remoteDir, srcDir, _) ← initBareAndWorkRepo env.workDir "scen-m-resweep" yamlResweep
  let ownership ← mkOwnership "example-org/example-repo" ["owner-alice"]

  let shaL1 ← checkoutNewBranchAndCommit srcDir "feat/m-resweep"
    [("src/app.txt", "needs_local_fix=true\n")] "feat: introduce change needing local rework"
  let homeL1 ← mkSubDir env.workDir "scen-m-home"
  let ghL1 ← mkSubDir env.workDir "scen-m-gh"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgL1 ← mkTestDriverConfig env homeL1 srcDir remoteDir ghL1
  let resL1 ← expectOk "scen-m run 1 parks on autoFixBudgetExhausted"
    (← runGate cfgL1 (mkSimpleReq "m-resweep-1" "feat/m-resweep" shaL1
      "Verify clean author re-sweep after autoFixBudgetExhausted preserves ChangeId"))
  let hasAutoFixPark := resL1.status.parkingReasons.any fun
    | .autoFixBudgetExhausted .review => true
    | _ => false
  requireTrue s!"scen-m run 1 parked with autoFixBudgetExhausted(.review) (reasons={reprStr resL1.status.parkingReasons})"
    (resL1.status.liveness == .parked && resL1.status.parked && !resL1.receipt.passed &&
     hasAutoFixPark && (← readCounterFile env.fakeAgyDir "fixer") == 0)

  let errSameHead ← expectErr "scen-m unchanged head_sha fails closed"
    (← runGate cfgL1 (mkSimpleReq "m-resweep-same" "feat/m-resweep" shaL1
      "Re-running with unchanged head_sha must fail closed"))
  match errSameHead with
  | .domainRejection (.branchHasNonTerminalRun b rid) =>
    requireTrue "scen-m unchanged head rejected with incumbent branch and runId"
      (b == "feat/m-resweep" && rid == resL1.runId)
  | other => failTest s!"scen-m expected branchHasNonTerminalRun on unchanged head, got {other.describe}"

  let shaL2 ← commitOnCurrentBranch srcDir "feat/m-resweep"
    [("src/app.txt", "needs_local_fix=false\nfixed_locally=true\n")] "fix: author applies local fix"
  requireTrue "scen-m head advanced" (shaL2 != shaL1)
  let resL2 ← expectOk "scen-m run 2 auto-resweeps cleanly after local fix"
    (← runGate cfgL1 (mkSimpleReq "m-resweep-2" "feat/m-resweep" shaL2
      "Re-running after local fix re-sweeps incumbent run cleanly"))
  requireTrue "scen-m run 2 reused incumbent runId and passed cleanly without override"
    (resL2.runId == resL1.runId &&
     resL2.status.liveness == .terminal &&
     !resL2.status.parked &&
     resL2.receipt.passed &&
     !resL2.receipt.passedWithOverride &&
     resL2.receipt.validatedHead == some shaL2 &&
     resL2.status.repairRounds == 1)
  let (stL2, entriesL2) ← loadRehydratedState homeL1 ownership
  let brL2 ← match findBranchRunByRunId? stL2 resL1.runId with
    | some b => pure b
    | none => failTest "scen-m missing rehydrated incumbent branch run"
  let origCid ← expectOk "scen-m orig cid" (ChangeId.parse "chg-m-resweep-1")
  requireTrue s!"scen-m preserved exact original ChangeId (got {reprStr (brL2.changes.map (·.changeId))})"
    (brL2.changes.map (·.changeId) == [origCid])
  let fvLifetime := projectFVMetrics stL2
  let fvRolling := projectRollingFVMetrics stL2 entriesL2 (stL2.lastTimestampMs + 1000)
  requireTrue s!"scen-m lifetime FV kept totalChangesObserved=1 and totalFixReworkRounds=1 (got changes={fvLifetime.totalChangesObserved}, rework={fvLifetime.totalFixReworkRounds})"
    (fvLifetime.totalChangesObserved == 1 &&
     fvLifetime.totalFixReworkRounds == 1 &&
     fvLifetime.standingDeferredActiveCount == 1 &&
     fvLifetime.standingDeferredExpiredCount == 0)
  requireTrue s!"scen-m rolling FV kept changesEntered=1 and fixReworkRounds=1 (7d={fvRolling.window7d.changesEntered}/{fvRolling.window7d.fixReworkRounds}, 30d={fvRolling.window30d.changesEntered}/{fvRolling.window30d.fixReworkRounds})"
    (fvRolling.window7d.changesEntered == 1 &&
     fvRolling.window7d.fixReworkRounds == 1 &&
     fvRolling.window30d.changesEntered == 1 &&
     fvRolling.window30d.fixReworkRounds == 1)
  requireTrue "scen-m journal recorded author-resweep event"
    (entriesL2.any fun e => Store.Codec.persistedEventKind e.event == "author-resweep")
  let defScopeL ← expectOk "scen-m scope" (SpecificScope.parseRepoFile "src/app.txt" true)
  let defClassL ← expectOk "scen-m class" (DefectClass.parse "unvalidated-boundary-input")
  let defSrcL ← expectOk "scen-m src" (DefectSource.construct ownership.repo (some defClassL) (some defScopeL))
  let sm1L ← match findSM1? stL2.ledger.sm1 defSrcL with
    | some r => pure r
    | none => failTest "scen-m missing SM1 record"
  requireTrue s!"scen-m SM1 has zero fabricated recurrence (occs={sm1L.seenOccurrences.length}, state={reprStr sm1L.state})"
    (sm1L.seenOccurrences.length == 1 && sm1L.totalDistinctOccurrences == 1 && !sm1L.hasRecurred)
  let pathsL1 ← expectOk "scen-m paths" (resolveDriverPaths homeL1 ownership.repo)
  let preResweepRefs ← runGitSetup pathsL1.bareGateDir #["for-each-ref", "--format=%(refname) %(objectname)", "refs/vandv/archive/"]
  requireTrue s!"scen-m pre-resweep archive ref points to parkedHead shaL1 (refs={preResweepRefs})"
    (Host.containsSubstr preResweepRefs "pre-resweep" &&
     Host.containsSubstr preResweepRefs shaL1.value)

  let homeDirty ← mkSubDir env.workDir "scen-m-dirty-home"
  let ghDirty ← mkSubDir env.workDir "scen-m-dirty-gh"
  let shaDirty1 ← checkoutNewBranchAndCommit srcDir "feat/m-dirty-wt"
    [("src/app.txt", "dirty_wt_bug=true\n")] "feat: dirty pipeline worktree resweep test"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgDirty ← mkTestDriverConfig env homeDirty srcDir remoteDir ghDirty
  let resDirty1 ← expectOk "scen-m dirty run 1 parks"
    (← runGate cfgDirty (mkSimpleReq "m-dirty-1" "feat/m-dirty-wt" shaDirty1
      "Verify dirty pipeline worktree refuses resweep without clobbering uncommitted work"))
  let dirtyWtDir ← match resDirty1.worktreeDir with
    | some d => pure d
    | none => failTest "scen-m dirty run 1 missing worktreeDir"
  let sentinelPath := dirtyWtDir ++ "/dirty_sentinel.txt"
  writeText sentinelPath "uncommitted-work-must-survive\n"
  let shaDirty2 ← commitOnCurrentBranch srcDir "feat/m-dirty-wt"
    [("src/app.txt", "dirty_wt_bug=false\n")] "fix: commit local fix while pipeline worktree is dirty"
  let resDirty2 ← expectOk "scen-m dirty run 2 settles fail-closed without clobbering disk"
    (← runGate cfgDirty (mkSimpleReq "m-dirty-2" "feat/m-dirty-wt" shaDirty2
      "Dirty pipeline worktree must park pushSafetyBlocked without clobbering work"))
  let hasDirtySafetyPark := resDirty2.status.parkingReasons.any fun
    | .pushSafetyBlocked _ => true
    | _ => false
  requireTrue s!"scen-m dirty run 2 parked pushSafetyBlocked without bumping rework (reasons={reprStr resDirty2.status.parkingReasons})"
    (resDirty2.runId == resDirty1.runId && resDirty2.status.parked && !resDirty2.receipt.passed &&
     hasDirtySafetyPark && resDirty2.status.repairRounds == 0)
  requireTrue "scen-m dirty sentinel file survived untouched on disk"
    ((← readTextOrEmpty sentinelPath) == "uncommitted-work-must-survive\n")
  let dirtyWtHeadAfter ← runGitSetup dirtyWtDir #["rev-parse", "HEAD"]
  requireTrue s!"scen-m dirty worktree HEAD stayed at parkedHead shaDirty1 (got {dirtyWtHeadAfter})"
    (dirtyWtHeadAfter == shaDirty1.value)
  let (stDirty2, _) ← loadRehydratedState homeDirty ownership
  requireTrue "scen-m dirty resweep kept totalFixReworkRounds == 0"
    (stDirty2.ledger.totalFixReworkRounds == 0)
  let brDirty2 ← match findBranchRunByRunId? stDirty2 resDirty1.runId with
    | some b => pure b
    | none => failTest "scen-m missing rehydrated dirty branch run"
  match brDirty2.custody with
  | some (.pipelineOwned _ _ curH cl) =>
    requireTrue s!"scen-m dirty resweep recorded honest custody cleanliness (curH={curH.value}, cl={reprStr cl})"
      (curH == shaDirty1 && cl != .clean)
  | other => failTest s!"scen-m dirty resweep expected pipelineOwned custody, got {reprStr other}"

  let homeConf ← mkSubDir env.workDir "scen-m-conf-home"
  let ghConf ← mkSubDir env.workDir "scen-m-conf-gh"
  let shaConf1 ← checkoutNewBranchAndCommit srcDir "feat/m-actor-conflict"
    [("src/app.txt", "actor_conflict_bug=true\n")] "feat: actor conflict resweep test"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgConf ← mkTestDriverConfig env homeConf srcDir remoteDir ghConf
  let resConf1 ← expectOk "scen-m conflict run 1 parks"
    (← runGate cfgConf (mkSimpleReq "m-conf-1" "feat/m-actor-conflict" shaConf1
      "Verify write-ahead authorFixerConflict rejects before touching pipeline worktree"))
  let confWtDir ← match resConf1.worktreeDir with
    | some d => pure d
    | none => failTest "scen-m conflict run 1 missing worktreeDir"
  let shaConf2 ← commitOnCurrentBranch srcDir "feat/m-actor-conflict"
    [("src/app.txt", "actor_conflict_bug=false\n")] "fix: commit local fix with conflicting checker author"
  let reqConf2 : RawGateEntryRequest :=
    { mkSimpleReq "m-conf-2" "feat/m-actor-conflict" shaConf2
        "Attempt resweep with author matching independent RCA certifier" with
      changes :=
        [ { changeId := "chg-m-conf-2"
            intent := "Attempt resweep with author matching independent RCA certifier"
            authorsAndFixers := ["checker-indep"] } ] }
  let errConf2 ← expectErr "scen-m authorFixerConflict rejected fail-closed before disk mutation"
    (← runGate cfgConf reqConf2)
  match errConf2 with
  | .domainRejection (.authorityRejected (.authorFixerConflict _)) => pure ()
  | other => failTest s!"scen-m expected authorityRejected(authorFixerConflict), got {other.describe}"
  let confWtHeadAfter ← runGitSetup confWtDir #["rev-parse", "HEAD"]
  requireTrue s!"scen-m authorFixerConflict left worktree untouched at shaConf1 (got {confWtHeadAfter})"
    (confWtHeadAfter == shaConf1.value)
  let (stConfAfter, _) ← loadRehydratedState homeConf ownership
  requireTrue "scen-m authorFixerConflict did not advance journal seqNo"
    (stConfAfter.seqNo == resConf1.finalSeqNo)

  let yamlBounded :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "review:\n" ++
    "  max_fix_rounds: 1\n" ++
    "auto_fix:\n" ++
    "  review: 3\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo BOUNDED_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remBnd, srcBnd, _) ← initBareAndWorkRepo env.workDir "scen-m-bounded" yamlBounded
  let homeBnd ← mkSubDir env.workDir "scen-m-bnd-home"
  let ghBnd ← mkSubDir env.workDir "scen-m-bnd-gh"
  resetFakeAgyDir env.fakeAgyDir "review-bounded-exhaust-then-clean"
  let cfgBnd ← mkTestDriverConfig env homeBnd srcBnd remBnd ghBnd
  let shaBnd1 ← checkoutNewBranchAndCommit srcBnd "feat/m-bounded-e2e"
    [("src/app.txt", "bounded_bug=true\n")] "feat: trigger boundedEffortExhausted after round 1 repair"
  let resBnd1 ← expectOk "scen-m bounded run 1 parks on boundedEffortExhausted"
    (← runGate cfgBnd (mkSimpleReq "m-bnd-1" "feat/m-bounded-e2e" shaBnd1
      "Verify end-to-end runGate resweep after boundedEffortExhausted"))
  let hasBoundedPark := resBnd1.status.parkingReasons.any fun
    | .boundedEffortExhausted .review => true
    | _ => false
  requireTrue s!"scen-m bounded run 1 parked with boundedEffortExhausted(.review) at repairRounds 1 (reasons={reprStr resBnd1.status.parkingReasons})"
    (resBnd1.status.parked && !resBnd1.receipt.passed && hasBoundedPark && resBnd1.status.repairRounds == 1)
  let shaBnd2 ← commitOnCurrentBranch srcBnd "feat/m-bounded-e2e"
    [("src/app.txt", "bounded_bug=false\n")] "fix: author fixes second review defect locally"
  let resBnd2 ← expectOk "scen-m bounded run 2 resweeps cleanly to checks-passed"
    (← runGate cfgBnd (mkSimpleReq "m-bnd-2" "feat/m-bounded-e2e" shaBnd2
      "Re-running after boundedEffortExhausted resweeps cleanly"))
  requireTrue "scen-m bounded run 2 passed cleanly preserving runId and capped repairRounds"
    (resBnd2.runId == resBnd1.runId && resBnd2.status.liveness == .terminal &&
     resBnd2.receipt.passed && !resBnd2.receipt.passedWithOverride &&
     resBnd2.receipt.validatedHead == some shaBnd2 && resBnd2.status.repairRounds == 1)
  let (stBnd2, _) ← loadRehydratedState homeBnd ownership
  let fvBnd := projectFVMetrics stBnd2
  requireTrue s!"scen-m bounded FV preserved 1 change and 2 rework rounds (got changes={fvBnd.totalChangesObserved}, rework={fvBnd.totalFixReworkRounds})"
    (fvBnd.totalChangesObserved == 1 && fvBnd.totalFixReworkRounds == 2)

  let homeCrashB ← mkSubDir env.workDir "scen-m-crash-before-home"
  let ghCrashB ← mkSubDir env.workDir "scen-m-crash-before-gh"
  let shaCrashB1 ← checkoutNewBranchAndCommit srcDir "feat/m-crash-before"
    [("src/app.txt", "crash_before=true\n")] "feat: crash before prepareResweepWorktree"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgCrashB1 ← mkTestDriverConfig env homeCrashB srcDir remoteDir ghCrashB
  let resCrashB1 ← expectOk "scen-m crash-before run 1 parks"
    (← runGate cfgCrashB1 (mkSimpleReq "m-crash-b1" "feat/m-crash-before" shaCrashB1
      "Verify write-ahead crash before prepareResweepWorktree recovers cleanly"))
  let shaCrashB2 ← commitOnCurrentBranch srcDir "feat/m-crash-before"
    [("src/app.txt", "crash_before=false\n")] "fix: local fix before crash-before resweep"
  let beforeResweepFault : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .prepareResweepWorktree _ _ _ _ _ => pure (.error (.faultInjected "crash-before-resweep-wt"))
      | _ => pure (.ok ())
  let cfgCrashBFault ← mkTestDriverConfig env homeCrashB srcDir remoteDir ghCrashB
    (beforeHook := some beforeResweepFault)
  let errCrashB ← expectErr "scen-m crash-before injected fault"
    (← runGate cfgCrashBFault (mkSimpleReq "m-crash-b2" "feat/m-crash-before" shaCrashB2
      "Inject crash before prepareResweepWorktree executes"))
  match errCrashB with
  | .faultInjected "crash-before-resweep-wt" => pure ()
  | other => failTest s!"scen-m crash-before expected faultInjected, got {other.describe}"
  let (stCrashBMid, _) ← loadRehydratedState homeCrashB ownership
  match projectPendingRecovery stCrashBMid resCrashB1.runId with
  | .probePendingEffect pend =>
    requireTrue "scen-m crash-before persisted pending prepareResweep effect"
      (pend.idempotencyKey.tag == .prepareResweep)
  | other => failTest s!"scen-m crash-before expected probePendingEffect(prepareResweep), got {reprStr other}"
  let branchCrashB ← expectOk "scen-m crash-before branch" (BranchRef.parse "feat/m-crash-before" "main")
  let resCrashBRec ← expectOk "scen-m crash-before recoverAndDrive completes resweep"
    (← recoverAndDrive cfgCrashB1 ownership branchCrashB resCrashB1.runId)
  requireTrue "scen-m crash-before recovered to terminal pass preserving ChangeId and rework=1"
    (resCrashBRec.status.liveness == .terminal && resCrashBRec.receipt.passed &&
     resCrashBRec.receipt.validatedHead == some shaCrashB2)
  let (stCrashBFin, _) ← loadRehydratedState homeCrashB ownership
  let fvCrashB := projectFVMetrics stCrashBFin
  requireTrue s!"scen-m crash-before FV exact (changes={fvCrashB.totalChangesObserved}, rework={fvCrashB.totalFixReworkRounds})"
    (fvCrashB.totalChangesObserved == 1 && fvCrashB.totalFixReworkRounds == 1)

  let homeCrashA ← mkSubDir env.workDir "scen-m-crash-after-home"
  let ghCrashA ← mkSubDir env.workDir "scen-m-crash-after-gh"
  let shaCrashA1 ← checkoutNewBranchAndCommit srcDir "feat/m-crash-after"
    [("src/app.txt", "crash_after=true\n")] "feat: crash after prepareResweepWorktree"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgCrashA1 ← mkTestDriverConfig env homeCrashA srcDir remoteDir ghCrashA
  let resCrashA1 ← expectOk "scen-m crash-after run 1 parks"
    (← runGate cfgCrashA1 (mkSimpleReq "m-crash-a1" "feat/m-crash-after" shaCrashA1
      "Verify write-ahead crash after prepareResweepWorktree reconciles cleanly"))
  let shaCrashA2 ← commitOnCurrentBranch srcDir "feat/m-crash-after"
    [("src/app.txt", "crash_after=false\n")] "fix: local fix before crash-after resweep"
  let afterResweepFault : KernelState → EffectCommand → IO (Except DriverError Unit) :=
    fun _ cmd =>
      match cmd with
      | .prepareResweepWorktree _ _ _ _ _ => pure (.error (.faultInjected "crash-after-resweep-wt"))
      | _ => pure (.ok ())
  let cfgCrashAFault ← mkTestDriverConfig env homeCrashA srcDir remoteDir ghCrashA
    (afterHook := some afterResweepFault)
  let errCrashA ← expectErr "scen-m crash-after injected fault"
    (← runGate cfgCrashAFault (mkSimpleReq "m-crash-a2" "feat/m-crash-after" shaCrashA2
      "Inject crash after prepareResweepWorktree checkout lands on disk"))
  match errCrashA with
  | .faultInjected "crash-after-resweep-wt" => pure ()
  | other => failTest s!"scen-m crash-after expected faultInjected, got {other.describe}"
  let crashAWtDir ← match resCrashA1.worktreeDir with
    | some d => pure d
    | none => failTest "scen-m crash-after missing worktreeDir"
  let crashAWtHead ← runGitSetup crashAWtDir #["rev-parse", "HEAD"]
  requireTrue s!"scen-m crash-after checkout already landed at shaCrashA2 (got {crashAWtHead})"
    (crashAWtHead == shaCrashA2.value)
  let branchCrashA ← expectOk "scen-m crash-after branch" (BranchRef.parse "feat/m-crash-after" "main")
  let resCrashARec ← expectOk "scen-m crash-after recoverAndDrive reconciles checkout and passes"
    (← recoverAndDrive cfgCrashA1 ownership branchCrashA resCrashA1.runId)
  requireTrue "scen-m crash-after recovered to terminal pass preserving ChangeId and rework=1"
    (resCrashARec.status.liveness == .terminal && resCrashARec.receipt.passed &&
     resCrashARec.receipt.validatedHead == some shaCrashA2)
  let (stCrashAFin, entriesCrashAFin) ← loadRehydratedState homeCrashA ownership
  let fvCrashA := projectFVMetrics stCrashAFin
  let rollCrashA := projectRollingFVMetrics stCrashAFin entriesCrashAFin (stCrashAFin.lastTimestampMs + 1000)
  requireTrue s!"scen-m crash-after FV exact (changes={fvCrashA.totalChangesObserved}, rework={fvCrashA.totalFixReworkRounds}, w7={rollCrashA.window7d.fixReworkRounds}, w30={rollCrashA.window30d.fixReworkRounds})"
    (fvCrashA.totalChangesObserved == 1 && fvCrashA.totalFixReworkRounds == 1 &&
     rollCrashA.window7d.changesEntered == 1 && rollCrashA.window7d.fixReworkRounds == 1 &&
     rollCrashA.window30d.changesEntered == 1 && rollCrashA.window30d.fixReworkRounds == 1)

  scenarioN_PrepCrashAndDiffFailClosed env ownership
  scenarioN_RebaseDivergenceAndPublishContainment env ownership

  let homeProt ← mkSubDir env.workDir "scen-m-prot-home"
  let shaProt1 ← checkoutNewBranchAndCommit srcDir "feat/m-protected"
    [("src/app.txt", "prot_bug=true\n")] "feat: protected path resweep test"
  let ghProt ← mkSubDir env.workDir "scen-m-prot-gh"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgProt ← mkTestDriverConfig env homeProt srcDir remoteDir ghProt
  let resProt1 ← expectOk "scen-m protected run 1 parks"
    (← runGate cfgProt (mkSimpleReq "m-prot-1" "feat/m-protected" shaProt1
      "Verify protected paths remain guarded during author re-sweep"))
  let hasProtAutoFix := resProt1.status.parkingReasons.any fun
    | .autoFixBudgetExhausted .review => true
    | _ => false
  requireTrue s!"scen-m protected run 1 parked with autoFixBudgetExhausted(.review) (reasons={reprStr resProt1.status.parkingReasons})"
    (resProt1.status.parked && !resProt1.receipt.passed && hasProtAutoFix)
  let shaProt2 ← commitOnCurrentBranch srcDir "feat/m-protected"
    [("protected/secret.txt", "touched_protected=true\n")] "fix: touch protected path"
  let resProt2 ← expectOk "scen-m protected run 2 parks on protectedPathModified"
    (← runGate cfgProt (mkSimpleReq "m-prot-2" "feat/m-protected" shaProt2
      "Protected path edit during resweep must park fail-closed"))
  let hasProtPark := resProt2.status.parkingReasons.any fun
    | .protectedPathModified _ => true
    | _ => false
  requireTrue s!"scen-m protected edit parked with protectedPathModified (reasons={reprStr resProt2.status.parkingReasons})"
    (resProt2.runId == resProt1.runId && resProt2.status.parked && !resProt2.receipt.passed && hasProtPark)

  let shaExp1 ← checkoutNewBranchAndCommit srcDir "feat/m-deferred-expired"
    [("src/app.txt", "repeat_bug=true\n")] "feat: distinct change triggering deferredExpired"
  let ghExp ← mkSubDir env.workDir "scen-m-exp-gh"
  resetFakeAgyDir env.fakeAgyDir "repeat-defect-expire"
  let cfgExp ← mkTestDriverConfig env homeL1 srcDir remoteDir ghExp
  let resExp1 ← expectOk "scen-m deferredExpired run 1 parks"
    (← runGate cfgExp (mkSimpleReq "m-exp-1" "feat/m-deferred-expired" shaExp1
      "Verify deferredExpired reserved Owner pause refuses author re-sweep"))
  let hasDefExp := resExp1.status.parkingReasons.any fun
    | .deferredExpired _ => true
    | _ => false
  requireTrue s!"scen-m deferredExpired run 1 parked with deferredExpired (reasons={reprStr resExp1.status.parkingReasons})"
    (resExp1.status.parked && !resExp1.receipt.passed && hasDefExp)
  let shaExp2 ← commitOnCurrentBranch srcDir "feat/m-deferred-expired"
    [("src/app.txt", "repeat_bug=false\n")] "fix: attempt local resweep on deferredExpired"
  let errExp2 ← expectErr "scen-m deferredExpired refuses author resweep even after head advance"
    (← runGate cfgExp (mkSimpleReq "m-exp-2" "feat/m-deferred-expired" shaExp2
      "Author re-sweep must fail closed on deferredExpired"))
  match errExp2 with
  | .domainRejection (.branchHasNonTerminalRun b rid) =>
    requireTrue "scen-m deferredExpired rejected with branchHasNonTerminalRun"
      (b == "feat/m-deferred-expired" && rid == resExp1.runId)
  | other => failTest s!"scen-m expected branchHasNonTerminalRun on deferredExpired, got {other.describe}"

  let yamlDis :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: true\n" ++
    "no_ci: true\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo DIS_VERIFY_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remDis, srcDis, _) ← initBareAndWorkRepo env.workDir "scen-m-disable" yamlDis
  let homeDis ← mkSubDir env.workDir "scen-m-dis-home"
  let ghDis ← mkSubDir env.workDir "scen-m-dis-gh"
  resetFakeAgyDir env.fakeAgyDir "review-defect-then-clean"
  let cfgDis ← mkTestDriverConfig env homeDis srcDis remDis ghDis
  let shaDis1 ← checkoutNewBranchAndCommit srcDis "feat/m-external"
    [("src/app.txt", "external_fix_only=true\n")] "feat: externalFixRequired pause"
  let resDis1 ← expectOk "scen-m externalFixRequired run 1 parks"
    (← runGate cfgDis (mkSimpleReq "m-dis-1" "feat/m-external" shaDis1
      "Verify externalFixRequired refuses non-owner author re-sweep"))
  let hasExtFix := resDis1.status.parkingReasons.any fun
    | .externalFixRequired _ _ => true
    | _ => false
  requireTrue "scen-m externalFixRequired parked" (resDis1.status.parked && hasExtFix)
  let shaDis2 ← commitOnCurrentBranch srcDis "feat/m-external"
    [("src/app.txt", "external_fix_only=false\n")] "fix: local commit on externalFixRequired"
  let errDis2 ← expectErr "scen-m externalFixRequired refuses author resweep"
    (← runGate cfgDis (mkSimpleReq "m-dis-2" "feat/m-external" shaDis2
      "Author re-sweep must fail closed on externalFixRequired"))
  match errDis2 with
  | .domainRejection (.branchHasNonTerminalRun b rid) =>
    requireTrue "scen-m externalFixRequired rejected with branchHasNonTerminalRun"
      (b == "feat/m-external" && rid == resDis1.runId)
  | other => failTest s!"scen-m expected branchHasNonTerminalRun on externalFixRequired, got {other.describe}"

  let (stProt, _) ← loadRehydratedState homeConf ownership
  let brBase ← match findBranchRunByRunId? stProt resConf1.runId with
    | some b => pure b
    | none => failTest "scen-m missing base branch run for exhaustive falsification"
  let defIdL ← expectOk "scen-m defId" (DefectId.parse "def-f-rev-1")
  let authorL ← expectOk "scen-m actor" (ActorId.parse "author-m-resweep-1")
  let nonResweepableReasons : List (String × ParkingReason) :=
    [ ("deferredExpired", .deferredExpired defSrcL)
    , ("eliminationFalsified", .eliminationFalsified defSrcL)
    , ("reopenedByOwner", .reopenedByOwner defSrcL)
    , ("chronicChurn", .chronicChurn defSrcL)
    , ("recurrenceOwnerResolution", .recurrenceOwnerResolution defSrcL)
    , ("scopedShippedExceptionApproval", .scopedShippedExceptionApproval defIdL)
    , ("ownerAcceptedRiskApproval", .ownerAcceptedRiskApproval defSrcL)
    , ("missingTwoPartClosure", .missingTwoPartClosure defIdL)
    , ("externalFixRequired", .externalFixRequired .review "external fix required")
    , ("protectedPathModified", .protectedPathModified (NonEmptyList.singleton "protected/secret.txt"))
    , ("cleanVerifyNoSurface", .cleanVerifyNoSurface "no surface")
    , ("verifyInconclusive", .verifyInconclusive "inconclusive")
    , ("verifyUntrackedOpenClaim", .verifyUntrackedOpenClaim "untracked")
    , ("checkerProtocolViolation", .checkerProtocolViolation .verify "protocol violation")
    , ("unresolvedInfrastructureFlake", .unresolvedInfrastructureFlake .review "flake")
    , ("forgeCIBlocking", .forgeCIBlocking "ci failed")
    , ("pushSafetyBlocked", .pushSafetyBlocked "cas conflict") ]
  for (label, reason) in nonResweepableReasons do
    requireTrue s!"scen-m {label}.isAuthorResweepable == false" (!reason.isAuthorResweepable)
    let brMut : BranchRunState :=
      { brBase with
        phase := .parkedForOwner (NonEmptyList.singleton reason) (.resumeTwoPartClosure shaConf1 [.review, .document, .verify, .lint]) }
    let stMut : KernelState := { stProt with branchRuns := upsertBranchRun stProt.branchRuns brMut }
    requireTrue s!"scen-m projectAuthorResweepCandidate none on {label}"
      (projectAuthorResweepCandidate stMut brBase.branch.branch shaL2 == none)
    let errMut ← expectErr s!"scen-m step authorResweep rejects {label}"
      (step stMut (stMut.lastTimestampMs + 1)
        (.authorResweep brBase.runId shaL2 (NonEmptyList.singleton authorL)))
    match errMut with
    | .ownerAuthorityRequired _ => pure ()
    | other => failTest s!"scen-m {label} expected ownerAuthorityRequired, got {reprStr other}"
  let ratWaiv ← expectOk "scen-m waiving rationale" (NonVacuousRationale.parse "Owner waiver requires interactive TTY approval")
  let baseStaged ← match brBase.stagedClosures.head? with
    | some p => pure p
    | none => failTest "scen-m expected non-empty stagedClosures on brBase"
  let brAutoParked : BranchRunState :=
    { brBase with
      phase := .parkedForOwner (NonEmptyList.singleton (.autoFixBudgetExhausted .review))
        (.resumeTwoPartClosure shaConf1 [.review, .document, .verify, .lint]) }
  let waivingCases : List (String × PersistedClosureProposal) :=
    [ ("scopedShippedException", { baseStaged with instanceAction := .requestScopedShippedException ratWaiv })
    , ("ownerAcceptedRisk", { baseStaged with systemicAction := .requestOwnerAcceptedRisk ratWaiv })
    , ("churnAck", { baseStaged with churnAck := some ratWaiv }) ]
  for (wLabel, wProp) in waivingCases do
    let brWaiv : BranchRunState := { brAutoParked with stagedClosures := [wProp] }
    let stWaiv : KernelState := { stProt with branchRuns := upsertBranchRun stProt.branchRuns brWaiv }
    requireTrue s!"scen-m projectAuthorResweepCandidate none on waiving {wLabel}"
      (projectAuthorResweepCandidate stWaiv brBase.branch.branch shaL2 == none)
    let errWaiv ← expectErr s!"scen-m step authorResweep rejects waiving {wLabel}"
      (step stWaiv (stWaiv.lastTimestampMs + 1)
        (.authorResweep brBase.runId shaL2 (NonEmptyList.singleton authorL)))
    match errWaiv with
    | .ownerAuthorityRequired _ => pure ()
    | other => failTest s!"scen-m waiving {wLabel} expected ownerAuthorityRequired, got {reprStr other}"
  let sm1Expired : List SM1Record :=
    stProt.ledger.sm1.map fun r =>
      if r.source == defSrcL then
        { r with state := (.deferredExpired (NonEmptyList.singleton .proportionality) (.recurrenceOnDistinctChange r.seenOccurrences.head)) }
      else r
  let stResSm1 : KernelState :=
    { stProt with
      ledger := { stProt.ledger with sm1 := sm1Expired }
      branchRuns := upsertBranchRun stProt.branchRuns brAutoParked }
  requireTrue "scen-m projectAuthorResweepCandidate none on reserved SM1 under autoFixBudgetExhausted"
    (projectAuthorResweepCandidate stResSm1 brBase.branch.branch shaL2 == none)
  let errResSm1 ← expectErr "scen-m step authorResweep rejects reserved SM1 under autoFixBudgetExhausted"
    (step stResSm1 (stResSm1.lastTimestampMs + 1)
      (.authorResweep brBase.runId shaL2 (NonEmptyList.singleton authorL)))
  match errResSm1 with
  | .ownerAuthorityRequired _ => pure ()
  | other => failTest s!"scen-m reserved SM1 expected ownerAuthorityRequired, got {reprStr other}"
  let brUnfixedHead : BranchRunState :=
    { brAutoParked with
      phase := .parkedForOwner (NonEmptyList.singleton (.autoFixBudgetExhausted .review))
        (.resumeTwoPartClosure shaL2 [.review, .document, .verify, .lint]) }
  let stUnfixedHead : KernelState := { stProt with branchRuns := upsertBranchRun stProt.branchRuns brUnfixedHead }
  requireTrue "scen-m projectAuthorResweepCandidate none when newHead matches unfixed defect detectedAtHead"
    (projectAuthorResweepCandidate stUnfixedHead brBase.branch.branch shaConf1 == none)
  let errUnfixedHead ← expectErr "scen-m step authorResweep rejects unfixed staged defect at newHead"
    (step stUnfixedHead (stUnfixedHead.lastTimestampMs + 1)
      (.authorResweep brBase.runId shaConf1 (NonEmptyList.singleton authorL)))
  match errUnfixedHead with
  | .incompatibleEffectOutcome _ => pure ()
  | other => failTest s!"scen-m unfixed staged head expected incompatibleEffectOutcome, got {reprStr other}"
  let brDirtyCust : BranchRunState :=
    { brAutoParked with
      custody := some (.pipelineOwned "wt-dirty-test" shaConf1 shaConf1 .dirtyUncommitted) }
  let stDirtyCust : KernelState := { stProt with branchRuns := upsertBranchRun stProt.branchRuns brDirtyCust }
  requireTrue "scen-m projectAuthorResweepCandidate none on dirty custody"
    (projectAuthorResweepCandidate stDirtyCust brBase.branch.branch shaL2 == none)
  let errDirtyCust ← expectErr "scen-m step authorResweep rejects dirty custody"
    (step stDirtyCust (stDirtyCust.lastTimestampMs + 1)
      (.authorResweep brBase.runId shaL2 (NonEmptyList.singleton authorL)))
  match errDirtyCust with
  | .authorityRejected (.worktreeNotClean _) => pure ()
  | other => failTest s!"scen-m dirty custody expected worktreeNotClean, got {reprStr other}"
  requireTrue "scen-m brBase has non-empty defects and stagedClosures for non-vacuous bounded witness"
    (!brBase.defects.isEmpty && !brBase.stagedClosures.isEmpty)
  let brBounded : BranchRunState :=
    { brBase with
      reviewRepairRounds := 3
      phase := .parkedForOwner (NonEmptyList.singleton (.boundedEffortExhausted .review))
        (.resumeTwoPartClosure shaConf1 [.review, .document, .verify, .lint]) }
  let stBounded : KernelState := { stProt with branchRuns := upsertBranchRun stProt.branchRuns brBounded }
  let errBoundedSame ← expectErr "scen-m boundedEffortExhausted rejects unchanged head"
    (step stBounded (stBounded.lastTimestampMs + 1)
      (.authorResweep brBase.runId shaConf1 (NonEmptyList.singleton authorL)))
  match errBoundedSame with
  | .incompatibleEffectOutcome _ => pure ()
  | other => failTest s!"scen-m bounded unchanged head expected incompatibleEffectOutcome, got {reprStr other}"
  let dispBounded1 ← expectOk "scen-m boundedEffortExhausted emits write-ahead prepareResweepWorktree"
    (step stBounded (stBounded.lastTimestampMs + 1)
      (.authorResweep brBase.runId shaL2 (NonEmptyList.singleton authorL)))
  match dispBounded1 with
  | .appended stB1 cmdsB1 =>
    let brB1 ← match findBranchRunByRunId? stB1 brBase.runId with
      | some b => pure b
      | none => failTest "scen-m missing bounded write-ahead run"
    match brB1.phase with
    | .awaitingEffect pendB (.afterResweepWorktree phB nhB _ .review) =>
      requireTrue "scen-m bounded write-ahead emits prepareResweepWorktree before bumping rework"
        (phB == shaConf1 && nhB == shaL2 &&
         cmdsB1 == [.prepareResweepWorktree brBase.runId ownership.repo brBase.branch shaConf1 shaL2] &&
         stB1.ledger.totalFixReworkRounds == stBounded.ledger.totalFixReworkRounds)
      let dispBounded2 ← expectOk "scen-m boundedEffortExhausted settles resweepWorktreePrepared"
        (step stB1 (stB1.lastTimestampMs + 1)
          (.effectCompleted pendB.idempotencyKey (.resweepWorktreePrepared shaL2 .clean true ["src/app.txt"])))
      match dispBounded2 with
      | .appended stB2 _ =>
        let brB2 ← match findBranchRunByRunId? stB2 brBase.runId with
          | some b => pure b
          | none => failTest "scen-m missing bounded settled run"
        requireTrue "scen-m boundedEffortExhausted caps reviewRepairRounds at maxFixRounds while incrementing totalFixReworkRounds"
          (brB2.reviewRepairRounds == 3 &&
           stB2.ledger.totalFixReworkRounds == stBounded.ledger.totalFixReworkRounds + 1 &&
           (projectRunStatus stB2 brBase.runId).pendingRecheck == CheckStep.allCore)
      | .idempotentNoOp _ => failTest "scen-m expected appended disposition for bounded settlement"
      scenarioN_SettlementRaces ownership stBounded brBase defSrcL sm1Expired shaL2 ratWaiv stB1 pendB
    | other => failTest s!"scen-m expected awaitingEffect afterResweepWorktree, got {reprStr other}"
  | .idempotentNoOp _ => failTest "scen-m expected appended disposition for boundedEffortExhausted resweep"

def scenarioO_PRTitleSynthesisAndOverride (env : TestHarnessEnv) : IO Unit := do
  let yaml :=
    "allow_repo_commands: true\n" ++
    "disable_project_settings: false\n" ++
    "no_ci: true\n" ++
    "auto_fix:\n" ++
    "  review: 2\n" ++
    "commands:\n" ++
    "  verify: \"sh -c 'test -f src/app.txt && echo VERIFY_O_OK'\"\n" ++
    "  lint: \"true\"\n"
  let (remoteDir, srcDir, mainSha) ← initBareAndWorkRepo env.workDir "scen-o-title" yaml

  let draftBaseObj (titleField? : Option JsonValue) : String :=
    let baseFields : List (String × JsonValue) :=
      [ ("head_sha", .str mainSha.value)
      , ("summary", .str "Grounded summary.")
      , ("author_narrative", .str "Grounded PR narrative body.")
      , ("verification_summary", .str "Recorded verify passed.")
      , ("risk_summary", .str "Low risk.") ]
    let fields :=
      match titleField? with
      | none => baseFields
      | some tv => ("title", tv) :: baseFields
    renderJson (.obj fields)

  let draftOmitted ← expectOk "scen-o decodePRNarrativeDraftJson omits title"
    (decodePRNarrativeDraftJson mainSha (.content (draftBaseObj none)))
  requireTrue "scen-o omitted title decodes to none" draftOmitted.title.isNone

  let draftNull ← expectOk "scen-o decodePRNarrativeDraftJson null title"
    (decodePRNarrativeDraftJson mainSha (.content (draftBaseObj (some .null))))
  requireTrue "scen-o null title decodes to none" draftNull.title.isNone

  let draftValid ← expectOk "scen-o decodePRNarrativeDraftJson valid title"
    (decodePRNarrativeDraftJson mainSha (.content (draftBaseObj (some (.str "  fix(driver): clean title  ")))))
  requireTrue "scen-o valid title trimmed cleanly" (draftValid.title == some "fix(driver): clean title")

  for (label, badVal) in
      [ ("empty", JsonValue.str "")
      , ("whitespace", JsonValue.str "   ")
      , ("multiline", JsonValue.str "line1\nline2")
      , ("tab-control", JsonValue.str "fix:\tbad")
      , ("markdown-heading", JsonValue.str "# Heading Title")
      , ("non-string", JsonValue.ofNat 42) ] do
    let _ ← expectErr s!"scen-o decodePRNarrativeDraftJson rejects {label}"
      (decodePRNarrativeDraftJson mainSha (.content (draftBaseObj (some badVal))))

  let headingIntent := "# PR Title Synthesis for Long Intent Files\n\nDetailed multi-line intent body."
  let refsIntent := "# Fix PR Title Synthesis for Long Prose Lines Across Gate Runs (Refs #77 and details)"
  let prosePrefixIntent := "Intent: add --title override and synthesize PR titles from HEAD"

  let homeO1 ← mkSubDir env.workDir "scen-o1-home"
  let shaO1 ← checkoutNewBranchAndCommit srcDir "feat/o1-override-wins"
    [("src/app.txt", "o1_override=true\n")] "fix(driver): head commit subject"
  let ghO1 ← mkSubDir env.workDir "scen-o1-gh"
  resetFakeAgyDir env.fakeAgyDir "pr-narrative-with-title"
  let baseCfgO1 ← mkTestDriverConfig env homeO1 srcDir remoteDir ghO1
  let cfgO1 : DriverConfig := { baseCfgO1 with prTitleOverride := some "  feat(cli): explicit override title  " }
  let resO1 ← expectOk "scen-o1 explicit prTitleOverride passes"
    (← runGate cfgO1 (mkSimpleReq "o1-ov" "feat/o1-override-wins" shaO1 headingIntent))
  requireTrue "scen-o1 passed cleanly" (resO1.status.liveness == .terminal && resO1.receipt.passed)
  let prO1Val ← expectOk "scen-o1 parse pr_77.json" (parseJson (← readTextOrEmpty (ghO1 ++ "/pr_77.json")))
  let prO1Title := ((prO1Val.getField? "title").bind JsonValue.asString?).getD ""
  requireTrue s!"scen-o1 priority-1 override beats draft.title and HEAD (got {reprStr prO1Title})"
    (prO1Title == "feat(cli): explicit override title")

  let homeO2 ← mkSubDir env.workDir "scen-o2-home"
  let shaO2 ← checkoutNewBranchAndCommit srcDir "feat/o2-invalid-override"
    [("src/app.txt", "o2_bad_override=true\n")] "feat(cli): invalid override fixture"
  let ghO2 ← mkSubDir env.workDir "scen-o2-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let baseCfgO2 ← mkTestDriverConfig env homeO2 srcDir remoteDir ghO2
  let leakPathTitle := "fix(cli): leaked /" ++ "Users" ++ "/alice/work path"
  let leakTokenTitle := "fix(cli): leaked " ++ "gh" ++ "p_1234567890abcdef1234567890abcdef1234"
  for (label, badOv) in
      [ ("whitespace", "   ")
      , ("multiline", "feat: first\nsecond")
      , ("tab", "feat:\ttab") ] do
    let errOv ← expectErr s!"scen-o2 invalid prTitleOverride ({label}) fails closed before run"
      (← runGate { baseCfgO2 with prTitleOverride := some badOv }
        (mkSimpleReq ("o2-" ++ label) "feat/o2-invalid-override" shaO2 headingIntent))
    match errOv with
    | .decodeError _ => pure ()
    | other => failTest s!"scen-o2 {label} expected decodeError, got {other.describe}"
  for (label, badLeak) in
      [ ("home-path", leakPathTitle)
      , ("token", leakTokenTitle) ] do
    let errLeak ← expectErr s!"scen-o2 leaky prTitleOverride ({label}) fails closed before run"
      (← runGate { baseCfgO2 with prTitleOverride := some badLeak }
        (mkSimpleReq ("o2-" ++ label) "feat/o2-invalid-override" shaO2 headingIntent))
    match errLeak with
    | .hostError (.hygieneViolation _) => pure ()
    | other => failTest s!"scen-o2 {label} expected hostError hygieneViolation, got {other.describe}"
  requireTrue "scen-o2 refused invalid/leaky overrides before launching any agent turns"
    ((← readCounterFile env.fakeAgyDir "review") == 0 && (← readCounterFile ghO2 "pr_create") == 0)

  let homeO3 ← mkSubDir env.workDir "scen-o3-home"
  let shaO3 ← checkoutNewBranchAndCommit srcDir "feat/o3-draft-title"
    [("src/app.txt", "o3_draft=true\n")] "WIP non-conventional commit"
  let ghO3 ← mkSubDir env.workDir "scen-o3-gh"
  resetFakeAgyDir env.fakeAgyDir "pr-narrative-with-title"
  let cfgO3 ← mkTestDriverConfig env homeO3 srcDir remoteDir ghO3
  let resO3 ← expectOk "scen-o3 PRNarrativeDraft.title wins over heading intent and non-CC HEAD"
    (← runGate cfgO3 (mkSimpleReq "o3-draft" "feat/o3-draft-title" shaO3 headingIntent))
  requireTrue "scen-o3 passed cleanly" (resO3.status.liveness == .terminal && resO3.receipt.passed)
  let prO3Val ← expectOk "scen-o3 parse pr_77.json" (parseJson (← readTextOrEmpty (ghO3 ++ "/pr_77.json")))
  let prO3Title := ((prO3Val.getField? "title").bind JsonValue.asString?).getD ""
  requireTrue s!"scen-o3 priority-2a PRNarrativeDraft.title used (got {reprStr prO3Title})"
    (prO3Title == "feat(driver): synthesized title from PRNarrativeDraft")
  let prPromptO3 ← readTextOrEmpty (env.fakeAgyDir ++ "/prompt_pr_narrative_1.txt")
  requireTrue "scen-o3 PR narrative prompt exposes head_commit_subject and title schema"
    (Host.containsSubstr prPromptO3 "head_commit_subject: WIP non-conventional commit" &&
     Host.containsSubstr prPromptO3 "\"title\":")

  let homeO4 ← mkSubDir env.workDir "scen-o4-home"
  let shaO4 ← checkoutNewBranchAndCommit srcDir "feat/o4-draft-retry"
    [("src/app.txt", "o4_retry=true\n")] "WIP non-conventional retry"
  let ghO4 ← mkSubDir env.workDir "scen-o4-gh"
  resetFakeAgyDir env.fakeAgyDir "pr-narrative-bad-title-then-fix"
  let cfgO4 ← mkTestDriverConfig env homeO4 srcDir remoteDir ghO4
  let resO4 ← expectOk "scen-o4 bad heading draft.title triggers correction retry and passes"
    (← runGate cfgO4 (mkSimpleReq "o4-retry" "feat/o4-draft-retry" shaO4 headingIntent))
  requireTrue "scen-o4 passed cleanly after correction" (resO4.status.liveness == .terminal && resO4.receipt.passed)
  requireTrue "scen-o4 pr_narrative invoked twice" ((← readCounterFile env.fakeAgyDir "pr_narrative") == 2)
  let prO4Val ← expectOk "scen-o4 parse pr_77.json" (parseJson (← readTextOrEmpty (ghO4 ++ "/pr_77.json")))
  let prO4Title := ((prO4Val.getField? "title").bind JsonValue.asString?).getD ""
  requireTrue s!"scen-o4 corrected draft.title published (got {reprStr prO4Title})"
    (prO4Title == "fix(driver): corrected synthesized PR title")

  for (tag, badScen, expectSub) in
      [ ("leaky-title", "pr-narrative-always-leaky-title", "machine-local home directory path")
      , ("multiline-title", "pr-narrative-always-multiline-title", "must be single-line") ] do
    let homeBad ← mkSubDir env.workDir ("scen-o5-" ++ tag ++ "-home")
    let shaBad ← checkoutNewBranchAndCommit srcDir ("feat/o5-" ++ tag)
      [("src/app.txt", tag ++ "=true\n")] ("feat(driver): " ++ tag)
    let ghBad ← mkSubDir env.workDir ("scen-o5-" ++ tag ++ "-gh")
    resetFakeAgyDir env.fakeAgyDir badScen
    let cfgBad ← mkTestDriverConfig env homeBad srcDir remoteDir ghBad
    let resBad ← expectOk s!"scen-o5 {tag} parks fail-closed"
      (← runGate cfgBad (mkSimpleReq ("o5-" ++ tag) ("feat/o5-" ++ tag) shaBad headingIntent))
    requireTrue s!"scen-o5 {tag} parked with 0 PRs created"
      (resBad.status.liveness == .parked && !resBad.receipt.passed && (← readCounterFile ghBad "pr_create") == 0)
    let reasonsTxt := String.intercalate " | " (resBad.status.parkingReasons.map reprStr)
    requireTrue s!"scen-o5 {tag} parkingReasons carry '{expectSub}' (got {reasonsTxt})"
      (Host.containsSubstr reasonsTxt expectSub)

  let homeO6 ← mkSubDir env.workDir "scen-o6-home"
  let shaO6 ← checkoutNewBranchAndCommit srcDir "feat/o6-head-cc-fallback"
    [("src/app.txt", "o6_head_cc=true\n")] "fix(driver,cli): synthesize PR titles from HEAD subject"
  let ghO6 ← mkSubDir env.workDir "scen-o6-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgO6 ← mkTestDriverConfig env homeO6 srcDir remoteDir ghO6
  let resO6 ← expectOk "scen-o6 Markdown heading intent falls back to HEAD Conventional Commit subject"
    (← runGate cfgO6 (mkSimpleReq "o6-head" "feat/o6-head-cc-fallback" shaO6 headingIntent))
  requireTrue "scen-o6 passed cleanly" (resO6.status.liveness == .terminal && resO6.receipt.passed)
  let prO6Val ← expectOk "scen-o6 parse pr_77.json" (parseJson (← readTextOrEmpty (ghO6 ++ "/pr_77.json")))
  let prO6Title := ((prO6Val.getField? "title").bind JsonValue.asString?).getD ""
  requireTrue s!"scen-o6 priority-2b HEAD CC subject chosen (got {reprStr prO6Title})"
    (prO6Title == "fix(driver,cli): synthesize PR titles from HEAD subject")

  let homeO6b ← mkSubDir env.workDir "scen-o6b-home"
  let shaO6b ← checkoutNewBranchAndCommit srcDir "feat/o6b-intent-colon-prose"
    [("src/app.txt", "o6b_intent_colon=true\n")] "feat(cli): avoid misclassifying Intent: prose as CC"
  let ghO6b ← mkSubDir env.workDir "scen-o6b-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgO6b ← mkTestDriverConfig env homeO6b srcDir remoteDir ghO6b
  let resO6b ← expectOk "scen-o6b Intent: prose falls back to HEAD CC subject"
    (← runGate cfgO6b (mkSimpleReq "o6b-prose" "feat/o6b-intent-colon-prose" shaO6b prosePrefixIntent))
  requireTrue "scen-o6b passed cleanly" (resO6b.status.liveness == .terminal && resO6b.receipt.passed)
  let prO6bVal ← expectOk "scen-o6b parse pr_77.json" (parseJson (← readTextOrEmpty (ghO6b ++ "/pr_77.json")))
  let prO6bTitle := ((prO6bVal.getField? "title").bind JsonValue.asString?).getD ""
  requireTrue s!"scen-o6b Intent: prose uses HEAD CC subject (got {reprStr prO6bTitle})"
    (prO6bTitle == "feat(cli): avoid misclassifying Intent: prose as CC")

  let homeO7 ← mkSubDir env.workDir "scen-o7-home"
  let shaO7 ← checkoutNewBranchAndCommit srcDir "feat/o7-skip-internal-repair-commit"
    [("src/app.txt", "o7_repair=true\n")] "feat(driver): keep author CC subject across in-gate repair"
  let ghO7 ← mkSubDir env.workDir "scen-o7-gh"
  resetFakeAgyDir env.fakeAgyDir "rca-grounded-review-auto-repair"
  let cfgO7 ← mkTestDriverConfig env homeO7 srcDir remoteDir ghO7
  let resO7 ← expectOk "scen-o7 skips internal gate repair commit when reading HEAD CC subject"
    (← runGate cfgO7 (mkSimpleReq "o7-rep" "feat/o7-skip-internal-repair-commit" shaO7 headingIntent))
  requireTrue "scen-o7 repaired and passed cleanly"
    (resO7.status.liveness == .terminal && resO7.receipt.passed && resO7.status.repairRounds == 1)
  let prO7Val ← expectOk "scen-o7 parse pr_77.json" (parseJson (← readTextOrEmpty (ghO7 ++ "/pr_77.json")))
  let prO7Title := ((prO7Val.getField? "title").bind JsonValue.asString?).getD ""
  requireTrue s!"scen-o7 skips fix(vandv): repair commit and uses author CC subject (got {reprStr prO7Title})"
    (prO7Title == "feat(driver): keep author CC subject across in-gate repair")

  let homeO8 ← mkSubDir env.workDir "scen-o8-home"
  let shaO8 ← checkoutNewBranchAndCommit srcDir "feat/o8-sanitized-fallback"
    [("src/app.txt", "o8_fallback=true\n")] "WIP non-conventional fallback commit"
  let ghO8 ← mkSubDir env.workDir "scen-o8-gh"
  resetFakeAgyDir env.fakeAgyDir "clean-pass"
  let cfgO8 ← mkTestDriverConfig env homeO8 srcDir remoteDir ghO8
  let resO8 ← expectOk "scen-o8 sanitized fallback strips # heading and dangling (Refs clause"
    (← runGate cfgO8 (mkSimpleReq "o8-fb" "feat/o8-sanitized-fallback" shaO8 refsIntent))
  requireTrue "scen-o8 passed cleanly" (resO8.status.liveness == .terminal && resO8.receipt.passed)
  let prO8Val ← expectOk "scen-o8 parse pr_77.json" (parseJson (← readTextOrEmpty (ghO8 ++ "/pr_77.json")))
  let prO8Title := ((prO8Val.getField? "title").bind JsonValue.asString?).getD ""
  requireTrue s!"scen-o8 priority-3 fallback stripped # and (Refs (got {reprStr prO8Title})"
    (prO8Title == "Fix PR Title Synthesis for Long Prose Lines Across Gate Runs")
  IO.println "DriverTest Scenario O (PR title override, PRNarrativeDraft.title, HEAD CC fallback, and sanitized Markdown/Refs fallback): OK"

public def main (args : List String) : IO UInt32 := do
  match args with
  | [workDir, cleanDir, fakeAgy, fakeAgyDir, fakeDriverGh, fakeBaseGh] =>
    let env : TestHarnessEnv :=
      { workDir, cleanDir, fakeAgy, fakeAgyDir, fakeDriverGh, fakeBaseGh }
    scenarioA0_DriverConfigDefaults env
    scenarioA_CleanPassAndFeatures env
    scenarioA2_LintCoveredAndForbidTests env
    let (bcHome, bcSrc, bcRemote) ← scenarioB_DefectClosureAndDocDefect env
    scenarioC_OwnerAuthRespondAndAbort env bcHome bcSrc bcRemote
    scenarioC2_AuthenticatedAbort env
    scenarioD1_CrashAfterPublishPr env
    scenarioD2_CrashBeforePush env
    scenarioD3_CrashBeforeReview env
    scenarioE_BlockerRegressions env
    scenarioE2_PrBaseBranchAndSymlinkWorktree env
    scenarioF1_ConfinementBranchLeaseAndRecoveryDiff env
    scenarioF2_DocLintRcaCommandsAndPublishCleanup env
    scenarioG_OperatorSigningAndIdentity env
    scenarioH_EmptyChecksGraceAndFailClosed env
    scenarioI_PromptSchemasAndDecoderContract
    scenarioJ_RcaSm1GroundingAndAutoRepair env
    scenarioK_PRNarrativeTemplateSynthesisAndTitles env
    scenarioL_BareMirrorBaseRefsAndPrBaseOverride env
    scenarioM_HeavyStepsTimeoutAndLimitWiring env
    scenarioN_DocScopeContractAndSM1Isolation env
    scenarioO_PRTitleSynthesisAndOverride env
    scenarioN_AuthorResweepAndReservedFailClosed env
    IO.println "DriverTest: ALL 16 SCENARIO GROUPS PASSED"
    return 0
  | _ =>
    IO.eprintln "usage: vandv-driver-test <workDir> <cleanDir> <fakeAgy> <fakeAgyDir> <fakeDriverGh> <fakeBaseGh>"
    return 2
