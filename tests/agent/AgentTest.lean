module

import VandVCore
import VandVShell.Posix
import VandVShell.Auth
import VandVShell.Agent

open VandVCore
open VandVShell.Posix
open VandVShell.Auth
open VandVShell.Agent

def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"AgentTest FAILED: {msg}")

def requireTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    failTest label

def expectDecodeOk {α : Type} (label : String) (r : Except DecodeError α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => failTest s!"{label}: unexpected decode error {reprStr e}"

def expectAgentOk {α : Type} (label : String) (r : Except AgentError α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => failTest s!"{label}: unexpected agent error {reprStr e}"

def expectPosixOk {α : Type} (label : String) (r : Except PosixError α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => failTest s!"{label}: unexpected posix error {reprStr e}"

def waitForGrandchildReaped (pid : UInt32) (maxSleeps : Nat := 20) (sleepMs : UInt32 := 25) : IO Unit := do
  let mut lastRes : Except PosixError ProcInfo := .error .notFound
  for attempt in List.range (maxSleeps + 1) do
    let res ← procInfo pid
    match res with
    | .error .notFound => return ()
    | other =>
      lastRes := other
      if attempt < maxSleeps then
        IO.sleep sleepMs
  failTest s!"grandchild pid {pid} still alive after PGID killpg: {reprStr lastRes}"

def runCmdChecked (cmd : String) (args : Array String) (cwd? : Option String := none) : IO String := do
  let out ← IO.Process.output
    { cmd := cmd
      args := args
      cwd := cwd?.map System.FilePath.mk }
  if out.exitCode != 0 then
    failTest s!"{cmd} {args} exited {out.exitCode}: {out.stderr}"
  return out.stdout

def mkTestOwnership : IO (RepoOwnership × ActorId × ActorId × ActorId) := do
  let repo ← expectDecodeOk "repo" (RepoId.parse "org/demo")
  let alice ← expectDecodeOk "alice" (ActorId.parse "owner-alice")
  let coord ← expectDecodeOk "coord" (ActorId.parse "coord-bob")
  let author ← expectDecodeOk "author" (ActorId.parse "author-carol")
  let ownership : RepoOwnership :=
    { repo := repo
      owners := ⟨alice, [coord]⟩
      humanOnlyGovernance := false }
  return (ownership, alice, coord, author)

def mkTestPolicy (disableProjectSettings : Bool) : IO TrustedPolicySnapshot := do
  let repo ← expectDecodeOk "repo" (RepoId.parse "org/demo")
  let sha ← expectDecodeOk "sha" (CommitSha.parse "1111111111111111111111111111111111111111")
  let digest ← expectDecodeOk "digest" (PolicyDigest.parse "sha256:testpolicy0001")
  let ctx : RepoConfigTrustContext :=
    { fromTrustedDefaultBranch := true
      repo := repo
      trustedDefaultBranch := "main"
      trustedCommitSha := sha
      configDigest := digest
      prTemplateRegularBlob := false }
  let yaml :=
    if disableProjectSettings then
      "disable_project_settings: true\n"
    else
      "disable_project_settings: false\n"
  let decoded ← expectDecodeOk "decodeRepoConfigYaml" (decodeRepoConfigYaml ctx (.content yaml))
  return decoded.policy

def runAuthProbe (mode : String) : IO UInt32 := do
  let (ownership, alice, coord, author) ← mkTestOwnership
  match mode with
  | "interactive" =>
    match ← authenticateOwner {} ownership alice .humanOwner [author] with
    | .ok p =>
      IO.println s!"OK:{p.actor.value}"
      return 0
    | .error (.nonInteractiveTtyRequired _ _) =>
      IO.println "ERR:nonInteractiveTtyRequired"
      return 0
    | .error err =>
      IO.println s!"ERR:other:{reprStr err}"
      return 0
  | "operator-unverified" =>
    let cfg : OwnerAuthConfig :=
      { channel := .explicitOperatorChannel "coord-session" false }
    match ← authenticateOwner cfg ownership alice .humanOwner [author] with
    | .ok p =>
      IO.println s!"OK:{p.actor.value}"
      return 0
    | .error (.unverifiedOperatorChannel _) =>
      IO.println "ERR:unverifiedOperatorChannel"
      return 0
    | .error err =>
      IO.println s!"ERR:other:{reprStr err}"
      return 0
  | "operator-verified" =>
    let cfg : OwnerAuthConfig :=
      { channel := .explicitOperatorChannel "coord-session" true }
    match ← authenticateOwnerProof cfg ownership alice .humanOwner [author] with
    | .ok (.owner p) =>
      IO.println s!"OK:{p.actor.value}"
      return 0
    | .ok (.independentChecker _) =>
      IO.println "ERR:wrong-proof-kind"
      return 0
    | .error (.nestedAgentEnvironment marker _) =>
      IO.println s!"ERR:nestedEnv:{marker}"
      return 0
    | .error (.agentProcessAncestryDetected _ _ tok) =>
      IO.println s!"ERR:ancestry:{tok}"
      return 0
    | .error (.authorityRejected err) =>
      IO.println s!"ERR:authority:{reprStr err}"
      return 0
    | .error err =>
      IO.println s!"ERR:other:{reprStr err}"
      return 0
  | "coordinator-conflict" =>
    let cfg : OwnerAuthConfig :=
      { channel := .explicitOperatorChannel "coord-session" true }
    match ← authenticateOwner cfg ownership coord .authorizedOwnerCoordinator [coord] with
    | .ok _ =>
      IO.println "OK:unexpected"
      return 0
    | .error (.authorityRejected (.authorFixerConflict _)) =>
      IO.println "ERR:authority:authorFixerConflict"
      return 0
    | .error (.agentProcessAncestryDetected _ _ tok) =>
      IO.println s!"ERR:ancestry:{tok}"
      return 0
    | .error err =>
      IO.println s!"ERR:other:{reprStr err}"
      return 0
  | "human-only-coordinator" =>
    let cfg : OwnerAuthConfig :=
      { channel := .explicitOperatorChannel "coord-session" true }
    let humanOnlyOwnership : RepoOwnership := { ownership with humanOnlyGovernance := true }
    match ← authenticateOwner cfg humanOnlyOwnership coord .authorizedOwnerCoordinator [author] with
    | .ok _ =>
      IO.println "OK:unexpected"
      return 0
    | .error (.authorityRejected .humanOnlyGovernanceRequired) =>
      IO.println "ERR:authority:humanOnlyGovernanceRequired"
      return 0
    | .error (.agentProcessAncestryDetected _ _ tok) =>
      IO.println s!"ERR:ancestry:{tok}"
      return 0
    | .error err =>
      IO.println s!"ERR:other:{reprStr err}"
      return 0
  | "env-in-memory" =>
    match ← captureAmbientEnv with
    | .error err =>
      IO.println s!"ERR:capture:{reprStr err}"
      return 0
    | .ok amb =>
      let hasSecret := amb.contains "GH_TOKEN=mem-only-secret"
      match ← scrubCurrentAgentEnv #["EXTRA_OK=1"] with
      | .error err =>
        IO.println s!"ERR:scrub:{reprStr err}"
        return 0
      | .ok scrubbed =>
        let scrubbedSecret := !scrubbed.any (fun e => e.startsWith "GH_TOKEN=")
        let hasExtra := scrubbed.contains "EXTRA_OK=1"
        if hasSecret && scrubbedSecret && hasExtra then
          IO.println "OK:env-in-memory"
        else
          IO.println s!"ERR:mismatch:{hasSecret}:{scrubbedSecret}:{hasExtra}"
        return 0
  | "parent-argv" =>
    let pid ← getPid
    let chain ← procAncestry pid 8
    match chain with
    | _ :: parent :: _ =>
      let hasCanary := parent.argv.any (fun a => (a.splitOn "VV_CANARY_SECRET").length > 1)
      let a0 := parent.argv[0]?.getD "<missing>"
      let a1 := parent.argv[1]?.getD "<missing>"
      let a2 := parent.argv[2]?.getD "<missing>"
      IO.println s!"PARENT_ARGV:canary={hasCanary}:a0={a0}:a1={a1}:a2={a2}"
      return 0
    | _ =>
      IO.println "ERR:no-parent"
      return 0
  | _ =>
    IO.eprintln s!"unknown auth-probe mode: {mode}"
    return 2

def parseTrimmedNat (raw : String) : Option Nat :=
  (trimStr raw).toNat?

def fileExistsPath (p : String) : IO Bool :=
  System.FilePath.pathExists (System.FilePath.mk p)

def initTestRepo (repoDir : String) : IO String := do
  let _ ← expectPosixOk "mkdir repoDir" (← mkdir0700 repoDir true)
  let _ ← runCmdChecked "git" #["init", "-q", "-b", "main", repoDir]
  let _ ← runCmdChecked "git" #["-C", repoDir, "config", "user.name", "Test User"]
  let _ ← runCmdChecked "git" #["-C", repoDir, "config", "user.email", "test@example.invalid"]
  let _ ← runCmdChecked "git" #["-C", repoDir, "config", "commit.gpgsign", "false"]
  IO.FS.createDirAll (System.FilePath.mk (repoDir ++ "/src"))
  IO.FS.writeFile (System.FilePath.mk (repoDir ++ "/src/main.lean")) "def x : Nat := 1\n"
  let _ ← runCmdChecked "git" #["-C", repoDir, "add", "src/main.lean"]
  let _ ← runCmdChecked "git" #["-C", repoDir, "commit", "-q", "-m", "chore: initial commit"]
  let _ ← runCmdChecked "git" #["-C", repoDir, "checkout", "-q", "-b", "feature/agent-test"]
  IO.FS.writeFile (System.FilePath.mk (repoDir ++ "/src/main.lean")) "def x : Nat := 2\n"
  let _ ← runCmdChecked "git" #["-C", repoDir, "add", "src/main.lean"]
  let _ ← runCmdChecked "git" #["-C", repoDir, "commit", "-q", "-m", "feat: update value"]
  let headRaw ← runCmdChecked "git" #["-C", repoDir, "rev-parse", "HEAD"]
  return trimStr headRaw

def readCountOrZero (recDir : String) : IO Nat := do
  let countFile := recDir ++ "/invocations.count"
  if !(← fileExistsPath countFile) then
    return 0
  let raw ← IO.FS.readFile (System.FilePath.mk countFile)
  return (parseTrimmedNat raw).getD 999

def resetRecDir (recDir : String) : IO Unit := do
  if ← fileExistsPath recDir then
    IO.FS.removeDirAll (System.FilePath.mk recDir)
  let _ ← expectPosixOk "mkdir recDir" (← mkdir0700 recDir true)

def parseEnvRecordLines (raw : String) : List (String × String) :=
  (raw.splitOn "\n").filterMap fun ln =>
    let t := trimStr ln
    if t.isEmpty then none else splitEnvEntry t

def lookupEnvRecord (entries : List (String × String)) (key : String) : Option String :=
  (entries.find? (fun p => p.1 == key)).map Prod.snd

def runAuthProbeSubprocess
    (exe : String)
    (args : Array String)
    (env : Array String)
    (cwd : String)
    (scratchRoot : String) : IO String := do
  let (procRes, outText, errText) ←
    expectAgentOk s!"runCapturedPgid {exe}"
      (← runCapturedPgid exe args env cwd scratchRoot 10000 500)
  requireTrue s!"auth probe {exe} exit 0 (stderr={errText})"
    (!procRes.timedOut && procRes.exitCode == 0)
  return trimStr outText

def testSuite1Neutralization
    (cleanDir hostileDir repoDir headSha fakeAgy : String)
    (policy : TrustedPolicySnapshot)
    (expectAmbientHostile : Bool) : IO Unit := do
  let recDir := cleanDir ++ "/rec-suite1"
  resetRecDir recDir
  let harness := mkAgyHarness
    { binPath := some fakeAgy
      model := some "gemini-4-neon-xhigh"
      effort := some "xhigh" }
  let markers : List (String × Bool) :=
    [ ("AGENTS.md", false),
      ("agents.md", false),
      ("GEMINI.md", false),
      ("gemini.md", false),
      (".git", true),
      (".git", false),
      (".agents", true),
      (".agent", true),
      ("_agents", true),
      ("_agent", true),
      ("_AGENT", false) ]
  let mut idx : Nat := 0
  for (marker, isDir) in markers do
    idx := idx + 1
    let root := s!"{cleanDir}/contam-{idx}"
    let deep := s!"{root}/sub/deep"
    IO.FS.createDirAll (System.FilePath.mk deep)
    let markerPath := s!"{root}/{marker}"
    if isDir then
      IO.FS.createDirAll (System.FilePath.mk markerPath)
    else
      IO.FS.writeFile (System.FilePath.mk markerPath) "marker\n"
    let req : ReadOnlyTurnRequest :=
      { turnKind := .readOnlyReview
        disableProjectSettings := true
        targetWorktreePath := repoDir
        prompt := "Review src/main.lean."
        tempRootOverride := some deep
        extraEnv :=
          #[ "VANDV_FAKE_AGY_MODE=review-ok",
             "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
             "VANDV_FAKE_AGY_HEAD=" ++ headSha,
             "VANDV_FAKE_AGY_PATH=src/main.lean" ] }
    match ← invokeReview harness req policy ["src/main.lean"] (fun _ => true) with
    | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
    | other => failTest s!"marker '{marker}' (isDir={isDir}) was not refused fail-closed: {reprStr other}"
    let leftover ← (System.FilePath.mk deep).readDir
    requireTrue s!"isolated temp cwd cleaned up after refusal for marker '{marker}'" leftover.isEmpty
  requireTrue "fake agy never launched on contaminated ancestors" ((← readCountOrZero recDir) == 0)

  let hostileReq : ReadOnlyTurnRequest :=
    { turnKind := .readOnlyReview
      disableProjectSettings := true
      targetWorktreePath := repoDir
      prompt := "Review under hostile dir."
      tempRootOverride := some hostileDir
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=review-ok",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir ] }
  match ← invokeReview harness hostileReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"hostile >=92-byte git-parented temp dir not refused: {reprStr other}"

  if expectAmbientHostile then
    let ambientReq : ReadOnlyTurnRequest :=
      { turnKind := .readOnlyReview
        disableProjectSettings := true
        targetWorktreePath := repoDir
        prompt := "Review under hostile ambient TMPDIR."
        tempRootOverride := none
        extraEnv :=
          #[ "VANDV_FAKE_AGY_MODE=review-ok",
             "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir ] }
    match ← invokeReview harness ambientReq policy ["src/main.lean"] (fun _ => true) with
    | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
    | other => failTest s!"hostile ambient TMPDIR not refused: {reprStr other}"

  let insideTemp := repoDir ++ "/src"
  let insideReq : ReadOnlyTurnRequest :=
    { turnKind := .readOnlyReview
      disableProjectSettings := true
      targetWorktreePath := repoDir
      prompt := "Review with temp dir inside target repo."
      tempRootOverride := some insideTemp
      extraEnv := #[ "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir ] }
  match ← invokeReview harness insideReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"isolated cwd inside target repo not refused: {reprStr other}"

  let fixerActor ← expectDecodeOk "fixerActor" (ActorId.parse "fixer-1")
  let fixerReq : FixerTurnRequest :=
    { step := .review
      fixerActor := fixerActor
      disableProjectSettings := true
      targetWorktreePath := repoDir
      prompt := "Attempt disallowed fixer turn."
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=fixer-ok",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir ] }
  match ← harness.invokeFixer fixerReq with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"mutating fixer under disable_project_settings not refused: {reprStr other}"

  let cleanIsoRoot := cleanDir ++ "/clean-iso-suite1"
  let _ ← expectPosixOk "mkdir cleanIsoRoot" (← mkdir0700 cleanIsoRoot true)
  let resumedReq : ReadOnlyTurnRequest :=
    { turnKind := .readOnlyReview
      disableProjectSettings := true
      targetWorktreePath := repoDir
      prompt := "Resumed session must fail."
      isResumedSession := true
      tempRootOverride := some cleanIsoRoot
      extraEnv := #[ "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir ] }
  match ← harness.invokeReadOnly resumedReq with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"resumed session under disable_project_settings not refused: {reprStr other}"

  let badArgSets : List (List String) :=
    [ ["--add-dir", repoDir],
      ["--add-dir=" ++ repoDir],
      ["--project", "fleet"],
      ["--remote-agent"],
      ["--agent", "captain"],
      ["--settings", "{}"],
      ["--resume", "conv-1"],
      ["-r", "conv-1"],
      ["-c"],
      ["-sandbox"],
      ["-print-timeout", "30s"],
      ["-mode", "plan"],
      ["-model", "gemini-4-neon-xhigh"],
      ["-effort", "xhigh"],
      ["-log-file", "/tmp/a.log"],
      ["-disable-slash-commands"],
      ["--t", "30s"],
      ["-t=30s"],
      ["--", "--model", "gemini-4-neon-xhigh"],
      ["--unknown-flag"],
      ["--model", "--add-dir"] ]
  for badArgs in badArgSets do
    let badHarness := mkAgyHarness
      { binPath := some fakeAgy
        argsOverride := badArgs }
    let req : ReadOnlyTurnRequest :=
      { turnKind := .readOnlyReview
        disableProjectSettings := true
        targetWorktreePath := repoDir
        prompt := "Defeating flag test."
        tempRootOverride := some cleanIsoRoot
        extraEnv := #[ "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir ] }
    match ← badHarness.invokeReadOnly req with
    | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
    | other => failTest s!"defeating flag {reprStr badArgs} not refused: {reprStr other}"

  requireTrue "validateAgyNeutralizedArgs accepts exact -t and --sandbox=true"
    ((validateAgyNeutralizedArgs ["-t", "30s", "--sandbox=true"]).isOk)
  requireTrue "hasPrintTimeoutArg accepts -t and rejects --t / -print-timeout"
    (hasPrintTimeoutArg ["-t", "30s"] &&
     !hasPrintTimeoutArg ["--t", "30s"] &&
     !hasPrintTimeoutArg ["-print-timeout", "30s"])

  let unneutralizedRevReq : ReadOnlyTurnRequest :=
    { turnKind := .readOnlyReview
      disableProjectSettings := false
      targetWorktreePath := repoDir
      prompt := "Must fail closed when policy requires disable_project_settings."
      tempRootOverride := some cleanIsoRoot
      extraEnv := #[ "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir ] }
  match ← invokeReview harness unneutralizedRevReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"invokeReview allowed disableProjectSettings=false under strict policy: {reprStr other}"

  let unneutralizedDocReq : ReadOnlyTurnRequest := { unneutralizedRevReq with turnKind := .readOnlyDocument }
  match ← invokeDocument harness unneutralizedDocReq policy (fun _ => true) with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"invokeDocument allowed disableProjectSettings=false under strict policy: {reprStr other}"

  let unneutralizedVerReq : ReadOnlyTurnRequest := { unneutralizedRevReq with turnKind := .readOnlyVerify }
  match ← invokeVerify harness unneutralizedVerReq policy false (fun _ => true) (fun _ => true) with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"invokeVerify allowed disableProjectSettings=false under strict policy: {reprStr other}"

  let wrongKindRevReq : ReadOnlyTurnRequest :=
    { turnKind := .readOnlyVerify
      disableProjectSettings := true
      targetWorktreePath := repoDir
      prompt := "Mismatched turnKind for review."
      tempRootOverride := some cleanIsoRoot
      extraEnv := #[ "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir ] }
  match ← invokeReview harness wrongKindRevReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"invokeReview accepted mismatched turnKind: {reprStr other}"

  match ← invokeDocument harness { wrongKindRevReq with turnKind := .readOnlyReview } policy (fun _ => true) with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"invokeDocument accepted mismatched turnKind: {reprStr other}"

  match ← invokeVerify harness { wrongKindRevReq with turnKind := .readOnlyDocument } policy false (fun _ => true) (fun _ => true) with
  | .error (.neutralizationRefused (.neutralizationRefused _)) => pure ()
  | other => failTest s!"invokeVerify accepted mismatched turnKind: {reprStr other}"

  requireTrue "zero fake-agy launches across all refusal cases" ((← readCountOrZero recDir) == 0)

def testSuite2StrictDecodingAndConfig
    (cleanDir repoDir headSha fakeAgy : String)
    (policy : TrustedPolicySnapshot) : IO Unit := do
  let isoRoot := cleanDir ++ "/iso-suite2"
  let recDir := cleanDir ++ "/rec-suite2"
  let _ ← expectPosixOk "mkdir isoRoot" (← mkdir0700 isoRoot true)
  resetRecDir recDir

  let cfgPath := cleanDir ++ "/global-config.yaml"
  let cfgFd ← expectPosixOk "open global-config.yaml" (← openFile0600 cfgPath true true)
  let _ ← expectPosixOk "close global-config.yaml" (← closeFd cfgFd)
  let cfgYaml :=
    "agent: antigravity\n" ++
    "agent_config:\n" ++
    "  antigravity:\n" ++
    "    model: gemini-4-neon-xhigh\n" ++
    "    effort: xhigh\n" ++
    "agent_path_override:\n" ++
    "  antigravity: \"" ++ fakeAgy ++ "\"\n" ++
    "agent_args_override:\n" ++
    "  antigravity:\n" ++
    "    - \"--disable-slash-commands\"\n"
  IO.FS.writeFile (System.FilePath.mk cfgPath) cfgYaml
  let globalCfg ← expectAgentOk "loadGlobalConfig" (← loadGlobalConfig cfgPath)
  requireTrue "globalCfg model pinned" (globalCfg.antigravity.model == some "gemini-4-neon-xhigh")
  requireTrue "globalCfg effort pinned" (globalCfg.antigravity.effort == some "xhigh")

  let symCfg := cleanDir ++ "/sym-config.yaml"
  let _ ← runCmdChecked "ln" #["-s", cfgPath, symCfg]
  match ← loadGlobalConfig symCfg with
  | .error (.posixFailure _ .symlinkRefused) => pure ()
  | other => failTest s!"loadGlobalConfig did not refuse symlink: {reprStr other}"

  let bigCfg := cleanDir ++ "/oversized-config.yaml"
  let bigLine := String.ofList (List.replicate 1024 ' ') ++ "\n"
  let bigContent := String.join (List.replicate 1030 bigLine)
  IO.FS.writeFile (System.FilePath.mk bigCfg) bigContent
  match ← loadGlobalConfig bigCfg with
  | .error (.configError _) => pure ()
  | other => failTest s!"loadGlobalConfig did not refuse >1MiB file: {reprStr other}"
  IO.FS.removeFile (System.FilePath.mk bigCfg)

  let symExeDir := cleanDir ++ "/sym-exe"
  let _ ← expectPosixOk "mkdir symExeDir" (← mkdir0700 symExeDir true)
  let symExe := symExeDir ++ "/agy-symlink-alias"
  let _ ← runCmdChecked "ln" #["-s", fakeAgy, symExe]
  let resolvedSymExe ← expectAgentOk "resolveExecutable symlink" (← resolveExecutable symExe)
  requireTrue s!"resolveExecutable preserves symlink basename (got '{resolvedSymExe}')"
    (resolvedSymExe.startsWith "/" && resolvedSymExe.endsWith "/agy-symlink-alias")

  let harness := agyHarnessFromGlobalConfig globalCfg

  let revReq : ReadOnlyTurnRequest :=
    { turnKind := .readOnlyReview
      disableProjectSettings := true
      targetWorktreePath := repoDir
      prompt := "Review src/main.lean strictly."
      tempRootOverride := some isoRoot
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=review-ok",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean" ] }
  let revRes ← expectAgentOk "invokeReview clean"
    (← invokeReview harness revReq policy ["src/main.lean"] (fun _ => true))
  requireTrue "review attempts == 1" (revRes.attempts == 1 && !revRes.correctionUsed)
  requireTrue "review headSha matches" (revRes.report.headSha.value == headSha)
  requireTrue "review findings empty" revRes.report.findings.isEmpty
  requireTrue "review usage inputTokens 175" (revRes.usage.inputTokens == some 175)
  requireTrue "review usage outputTokens 60" (revRes.usage.outputTokens == some 60)
  requireTrue "review usage cacheRead 50" (revRes.usage.cacheReadTokens == some 50)
  requireTrue "review usage cacheCreation 5" (revRes.usage.cacheCreationTokens == some 5)
  requireTrue "review usage reasoning 15" (revRes.usage.reasoningTokens == some 15)
  requireTrue "review usage model pinned" (revRes.usage.model == some "gemini-4-neon-xhigh")
  requireTrue "review usage numTurns 1" (revRes.usage.numTurns == 1)

  let lastPwd := trimStr (← IO.FS.readFile (System.FilePath.mk (recDir ++ "/last.pwd")))
  let lastLs := trimStr (← IO.FS.readFile (System.FilePath.mk (recDir ++ "/last.ls")))
  let lastArgs := ← IO.FS.readFile (System.FilePath.mk (recDir ++ "/last.args"))
  let canonicalRepo ← expectPosixOk "resolve canonicalRepo" (← resolveConfined "/" repoDir)
  requireTrue "isolated cwd strictly outside target repo" (!isPathWithin lastPwd canonicalRepo)
  requireTrue "isolated cwd was empty on launch" lastLs.isEmpty
  requireTrue "isolated cwd removed on exit" (!(← fileExistsPath lastPwd))
  let argLines := lastArgs.splitOn "\n"
  requireTrue "argv includes --model gemini-4-neon-xhigh"
    (argLines.contains "--model" && argLines.contains "gemini-4-neon-xhigh")
  requireTrue "argv includes --effort xhigh"
    (argLines.contains "--effort" && argLines.contains "xhigh")
  requireTrue "argv includes --disable-slash-commands" (argLines.contains "--disable-slash-commands")
  requireTrue "argv includes --output-format stream-json"
    (argLines.contains "--output-format" && argLines.contains "stream-json")

  let envRec := parseEnvRecordLines (← IO.FS.readFile (System.FilePath.mk (recDir ++ "/last.env")))
  for forbidden in
    [ "GH_TOKEN", "GITHUB_TOKEN", "SSH_AUTH_SOCK", "GIT_SSH_COMMAND",
      "GIT_ASKPASS", "SSH_ASKPASS", "LD_PRELOAD", "DYLD_INSERT_LIBRARIES",
      "DYLD_LIBRARY_PATH", "DYLD_FALLBACK_LIBRARY_PATH" ] do
    requireTrue s!"fake-agy env scrubbed {forbidden}" (lookupEnvRecord envRec forbidden == some "<unset>")
  requireTrue "fake-agy env has VANDV_AGENT_TURN=1" (lookupEnvRecord envRec "VANDV_AGENT_TURN" == some "1")
  requireTrue "fake-agy env has GIT_TERMINAL_PROMPT=0" (lookupEnvRecord envRec "GIT_TERMINAL_PROMPT" == some "0")

  resetRecDir recDir
  let docReq : ReadOnlyTurnRequest :=
    { revReq with
      turnKind := .readOnlyDocument
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=document-ok",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha ] }
  let docRes ← expectAgentOk "invokeDocument clean"
    (← invokeDocument harness docReq policy (fun _ => true))
  requireTrue "document headSha matches" (docRes.report.headSha.value == headSha)
  requireTrue "document attempts == 1" (docRes.attempts == 1 && !docRes.correctionUsed)

  resetRecDir recDir
  let verReq : ReadOnlyTurnRequest :=
    { revReq with
      turnKind := .readOnlyVerify
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=verify-ok",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha ] }
  let verRes ← expectAgentOk "invokeVerify clean"
    (← invokeVerify harness verReq policy false (fun _ => true) (fun _ => true))
  requireTrue "verify headSha matches" (verRes.report.headSha.value == headSha)
  match verRes.report.verdict with
  | .go _ _ => pure ()
  | other => failTest s!"expected verify go verdict, got {reprStr other}"

  resetRecDir recDir
  let corrReq : ReadOnlyTurnRequest :=
    { revReq with
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=malformed-then-review-ok",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean" ] }
  let corrRes ← expectAgentOk "invokeReview single correction recovery"
    (← invokeReview harness corrReq policy ["src/main.lean"] (fun _ => true))
  requireTrue "correction turn recovered on attempt 2" (corrRes.correctionUsed && corrRes.attempts == 2)
  requireTrue "invocation count == 2 on recovery" ((← readCountOrZero recDir) == 2)

  resetRecDir recDir
  let badReq : ReadOnlyTurnRequest :=
    { revReq with
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=always-malformed",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean" ] }
  match ← invokeReview harness badReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.malformedOutputAfterCorrection _ _ _) => pure ()
  | other => failTest s!"expected malformedOutputAfterCorrection, got {reprStr other}"
  requireTrue "invocation count capped strictly at 2 (at most 1 correction turn)" ((← readCountOrZero recDir) == 2)

  resetRecDir recDir
  let swapReq : ReadOnlyTurnRequest :=
    { revReq with
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=model-swap",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean" ] }
  match ← invokeReview harness swapReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.modelSwapDetected "gemini-4-neon-xhigh" "unauthorized-swapped-model") => pure ()
  | other => failTest s!"expected modelSwapDetected, got {reprStr other}"
  requireTrue "model swap fails immediately without correction turn" ((← readCountOrZero recDir) == 1)

  resetRecDir recDir
  let swapNoiseReq : ReadOnlyTurnRequest :=
    { revReq with
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=model-swap-trailing-noise",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean" ] }
  match ← invokeReview harness swapNoiseReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.modelSwapDetected "gemini-4-neon-xhigh" "unauthorized-swapped-model") => pure ()
  | other => failTest s!"expected modelSwapDetected on noisy stream-json, got {reprStr other}"
  requireTrue "noisy model-swap fails immediately without correction turn" ((← readCountOrZero recDir) == 1)

  resetRecDir recDir
  let errNoiseReq : ReadOnlyTurnRequest :=
    { revReq with
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=provider-error-trailing-noise",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean" ] }
  match ← invokeReview harness errNoiseReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.providerError msg) =>
    requireTrue s!"providerError preserved message (got '{msg}')" (msg == "upstream rate limit")
  | other => failTest s!"expected providerError on noisy stream-json, got {reprStr other}"
  requireTrue "noisy provider-error fails immediately without correction turn" ((← readCountOrZero recDir) == 1)

  resetRecDir recDir
  let malStreamReq : ReadOnlyTurnRequest :=
    { revReq with
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=stream-malformed-line",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean" ] }
  match ← invokeReview harness malStreamReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.providerError _) => pure ()
  | other => failTest s!"expected providerError on malformed line after stream-json init, got {reprStr other}"
  requireTrue "malformed stream-json line fails immediately without correction turn" ((← readCountOrZero recDir) == 1)

  let conflictHarness := mkAgyHarness
    { binPath := some fakeAgy
      model := some "gemini-4-neon-xhigh"
      argsOverride := ["--model", "other-model"] }
  match ← conflictHarness.invokeReadOnly revReq with
  | .error (.modelSwapDetected "gemini-4-neon-xhigh" "other-model") => pure ()
  | other => failTest s!"expected override modelSwapDetected, got {reprStr other}"

  match resolveGlobalConfigPathFromEnv (some "/tmp/vh///") none with
  | .ok p => requireTrue "resolveGlobalConfigPathFromEnv normalizes VANDV_HOME trailing slashes" (p == "/tmp/vh/config.yaml")
  | .error err => failTest s!"resolveGlobalConfigPathFromEnv VANDV_HOME failed: {reprStr err}"
  match resolveGlobalConfigPathFromEnv none (some "/opt/alice///") with
  | .ok p => requireTrue "resolveGlobalConfigPathFromEnv normalizes HOME trailing slashes" (p == "/opt/alice/.vandv/config.yaml")
  | .error err => failTest s!"resolveGlobalConfigPathFromEnv HOME failed: {reprStr err}"
  for badHome in ["/", "///", "/tmp/..", "/tmp/.", "/tmp/a/../b", "/tmp/./b", "/tmp/a" ++ String.singleton (Char.ofNat 0)] do
    requireTrue s!"resolveGlobalConfigPathFromEnv rejects bad VANDV_HOME '{badHome}'"
      (!(resolveGlobalConfigPathFromEnv (some badHome) none).isOk)
    requireTrue s!"resolveGlobalConfigPathFromEnv rejects bad HOME '{badHome}'"
      (!(resolveGlobalConfigPathFromEnv none (some badHome)).isOk)

  let bannerSwapWire :=
    "WARNING: leading non-json banner\n" ++
    "{\"event\":\"init\",\"init\":{\"model\":\"unauthorized-swapped-model\"}}\n" ++
    "{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"model\":\"gemini-4-neon-xhigh\",\"response\":\"ok\"}}\n"
  match parseAgyWireOutput bannerSwapWire 10 (some "gemini-4-neon-xhigh") with
  | .error (.modelSwapDetected "gemini-4-neon-xhigh" "unauthorized-swapped-model") => pure ()
  | other => failTest s!"leading banner + swapped init not rejected: {reprStr other}"

  let initSwapResultPinnedWire :=
    "{\"event\":\"init\",\"init\":{\"model\":\"unauthorized-swapped-model\"}}\n" ++
    "{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"model\":\"gemini-4-neon-xhigh\",\"response\":\"ok\"}}\n"
  match parseAgyWireOutput initSwapResultPinnedWire 10 (some "gemini-4-neon-xhigh") with
  | .error (.modelSwapDetected "gemini-4-neon-xhigh" "unauthorized-swapped-model") => pure ()
  | other => failTest s!"init swapped followed by pinned result not rejected: {reprStr other}"

  let bannerCleanWire :=
    "WARNING: leading banner\n" ++
    "{\"event\":\"init\",\"init\":{\"model\":\"gemini-4-neon-xhigh\"}}\n" ++
    "{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"model\":\"gemini-4-neon-xhigh\",\"response\":\"ok\"}}\n"
  match parseAgyWireOutput bannerCleanWire 10 (some "gemini-4-neon-xhigh") with
  | .error (.providerError _) => pure ()
  | other => failTest s!"mixed banner + stream-json not rejected fail-closed: {reprStr other}"

  for badStatus in ["FAILED", "cancelled", "timeout", "partial"] do
    let wire :=
      "{\"event\":\"init\",\"init\":{\"model\":\"gemini-4-neon-xhigh\"}}\n" ++
      "{\"event\":\"result\",\"result\":{\"status\":\"" ++ badStatus ++ "\",\"model\":\"gemini-4-neon-xhigh\",\"response\":\"ok\"}}\n"
    match parseAgyWireOutput wire 10 (some "gemini-4-neon-xhigh") with
    | .error (.providerError _) => pure ()
    | other => failTest s!"non-success status '{badStatus}' not rejected: {reprStr other}"

  let errWithSuccessWire :=
    "{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"model\":\"gemini-4-neon-xhigh\",\"error\":\"quota exceeded\",\"response\":\"ok\"}}\n"
  match parseAgyWireOutput errWithSuccessWire 10 (some "gemini-4-neon-xhigh") with
  | .error (.providerError msg) => requireTrue "result.error preserved" (msg == "quota exceeded")
  | other => failTest s!"non-empty result.error with SUCCESS status not rejected: {reprStr other}"

  let missingModelStreamWire :=
    "{\"event\":\"init\",\"init\":{\"cwd\":\".\"}}\n" ++
    "{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"response\":\"ok\"}}\n"
  match parseAgyWireOutput missingModelStreamWire 10 (some "gemini-4-neon-xhigh") with
  | .error (.modelSwapDetected "gemini-4-neon-xhigh" "<missing>") => pure ()
  | other => failTest s!"stream-json omitting attested model when cfg.model.isSome not rejected: {reprStr other}"
  match parseAgyWireOutput missingModelStreamWire 10 none with
  | .ok ("ok", _) => pure ()
  | other => failTest s!"stream-json without pinned model unexpectedly rejected: {reprStr other}"

  for malformedResultWire in
    [ "{\"event\":\"result\",\"result\":null}\n",
      "{\"event\":\"result\",\"result\":\"failed\"}\n",
      "{\"event\":\"result\",\"result\":[]}\n",
      "{\"event\":\"result\"}\n" ] do
    match parseAgyWireOutput malformedResultWire 10 (some "gemini-4-neon-xhigh") with
    | .error (.providerError _) => pure ()
    | other => failTest s!"malformed non-object result payload '{malformedResultWire}' not rejected: {reprStr other}"

  resetRecDir recDir
  let nullResultScript := cleanDir ++ "/fake-agy-null-result.sh"
  IO.FS.writeFile (System.FilePath.mk nullResultScript)
    "#!/bin/sh\nrec_dir=\"${VANDV_FAKE_AGY_RECORD_DIR:-}\"\nif [ -n \"$rec_dir\" ]; then\n  count_file=\"${rec_dir}/invocations.count\"\n  prev=0\n  [ -f \"$count_file\" ] && prev=\"$(cat \"$count_file\")\"\n  printf '%s' \"$((prev + 1))\" > \"$count_file\"\nfi\nprintf '{\"event\":\"result\",\"result\":null}\\n'\n"
  let _ ← runCmdChecked "chmod" #["0755", nullResultScript]
  let nullResultHarness := mkAgyHarness
    { binPath := some nullResultScript
      model := some "gemini-4-neon-xhigh" }
  match ← invokeReview nullResultHarness revReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.providerError _) => pure ()
  | other => failTest s!"null result payload in invokeReview did not fail closed: {reprStr other}"
  requireTrue "null result payload fails immediately without correction turn" ((← readCountOrZero recDir) == 1)
  let fixerActorNullRes ← expectDecodeOk "fixerActorNullRes" (ActorId.parse "fixer-nullres")
  match ← nullResultHarness.invokeFixer
    { step := .review
      fixerActor := fixerActorNullRes
      disableProjectSettings := false
      targetWorktreePath := repoDir
      prompt := "Fix with null result payload."
      tempRootOverride := some isoRoot } with
  | .error (.providerError _) => pure ()
  | other => failTest s!"null result payload in invokeFixer did not fail closed: {reprStr other}"

  let nonUtf8Script := cleanDir ++ "/fake-agy-nonutf8.sh"
  IO.FS.writeFile (System.FilePath.mk nonUtf8Script)
    "#!/bin/sh\nprintf '\\377\\376non-utf8-stdout\\n'\n"
  let _ ← runCmdChecked "chmod" #["0755", nonUtf8Script]
  let nonUtf8Harness := mkAgyHarness
    { binPath := some nonUtf8Script
      model := some "gemini-4-neon-xhigh" }
  match ← invokeReview nonUtf8Harness revReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.providerError _) => pure ()
  | other => failTest s!"non-UTF-8 agy stdout in read-only turn not refused fail-closed: {reprStr other}"
  let fixerActor2 ← expectDecodeOk "fixerActor2" (ActorId.parse "fixer-2")
  match ← nonUtf8Harness.invokeFixer
    { step := .review
      fixerActor := fixerActor2
      disableProjectSettings := false
      targetWorktreePath := repoDir
      prompt := "Fix with non-UTF-8 stdout."
      tempRootOverride := some isoRoot } with
  | .error (.providerError _) => pure ()
  | other => failTest s!"non-UTF-8 agy stdout in fixer turn not refused fail-closed: {reprStr other}"

  let bannerSwapScript := cleanDir ++ "/fake-agy-bannerswap.sh"
  IO.FS.writeFile (System.FilePath.mk bannerSwapScript)
    "#!/bin/sh\nprintf 'WARNING: startup notice\\n'\nprintf '{\"event\":\"init\",\"init\":{\"model\":\"unauthorized-swapped-model\"}}\\n'\nprintf '{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"model\":\"gemini-4-neon-xhigh\",\"response\":\"fixed\"}}\\n'\n"
  let _ ← runCmdChecked "chmod" #["0755", bannerSwapScript]
  let bannerSwapHarness := mkAgyHarness
    { binPath := some bannerSwapScript
      model := some "gemini-4-neon-xhigh" }
  match ← bannerSwapHarness.invokeFixer
    { step := .review
      fixerActor := fixerActor2
      disableProjectSettings := false
      targetWorktreePath := repoDir
      prompt := "Fix with leading banner and swapped model."
      tempRootOverride := some isoRoot } with
  | .error (.modelSwapDetected "gemini-4-neon-xhigh" "unauthorized-swapped-model") => pure ()
  | other => failTest s!"fixer leading-banner model swap not rejected: {reprStr other}"

def testSuite3ReadOnlyMutationGuard
    (cleanDir repoDir headSha fakeAgy : String)
    (policy : TrustedPolicySnapshot) : IO Unit := do
  let isoRoot := cleanDir ++ "/iso-suite3"
  let recDir := cleanDir ++ "/rec-suite3"
  let _ ← expectPosixOk "mkdir isoRoot3" (← mkdir0700 isoRoot true)
  resetRecDir recDir
  let harness := mkAgyHarness
    { binPath := some fakeAgy
      model := some "gemini-4-neon-xhigh" }

  let mutFileReq : ReadOnlyTurnRequest :=
    { turnKind := .readOnlyReview
      disableProjectSettings := true
      targetWorktreePath := repoDir
      prompt := "Mutate worktree file during read-only turn."
      tempRootOverride := some isoRoot
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=mutate-file",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean",
           "VANDV_FAKE_AGY_TARGET_REPO=" ++ repoDir ] }
  match ← invokeReview harness mutFileReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.readOnlyWorktreeMutated b a) =>
    requireTrue "worktree digests differ on mutation" (b != a)
  | other => failTest s!"expected readOnlyWorktreeMutated, got {reprStr other}"
  IO.FS.removeFile (System.FilePath.mk (repoDir ++ "/mutated.txt"))

  let untrackedPath := repoDir ++ "/preexisting-untracked.txt"
  IO.FS.writeFile (System.FilePath.mk untrackedPath) "initial untracked payload\n"
  let mutUntrackedReq : ReadOnlyTurnRequest :=
    { mutFileReq with
      prompt := "Overwrite preexisting untracked file during read-only turn."
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=mutate-untracked",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean",
           "VANDV_FAKE_AGY_TARGET_REPO=" ++ repoDir ] }
  match ← invokeReview harness mutUntrackedReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.readOnlyWorktreeMutated b a) =>
    requireTrue "preexisting untracked overwrite changes treeDigest" (b != a)
  | other => failTest s!"expected readOnlyWorktreeMutated on untracked overwrite, got {reprStr other}"
  IO.FS.removeFile (System.FilePath.mk untrackedPath)

  let binPath := repoDir ++ "/blob.bin"
  IO.FS.writeBinFile (System.FilePath.mk binPath) (ByteArray.mk #[0, 1, 2, 255, 65, 66])
  let _ ← runCmdChecked "git" #["-C", repoDir, "add", "blob.bin"]
  let _ ← runCmdChecked "git" #["-C", repoDir, "commit", "-q", "-m", "chore: add binary fixture"]
  let binHead := trimStr (← runCmdChecked "git" #["-C", repoDir, "rev-parse", "HEAD"])
  IO.FS.writeBinFile (System.FilePath.mk binPath) (ByteArray.mk #[0, 1, 2, 255, 67, 68])
  let mutBinReq : ReadOnlyTurnRequest :=
    { mutFileReq with
      prompt := "Modify binary file during read-only turn."
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=mutate-binary",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ binHead,
           "VANDV_FAKE_AGY_PATH=src/main.lean",
           "VANDV_FAKE_AGY_TARGET_REPO=" ++ repoDir ] }
  match ← invokeReview harness mutBinReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.readOnlyWorktreeMutated b a) =>
    requireTrue "binary file mutation changes treeDigest" (b != a)
  | other => failTest s!"expected readOnlyWorktreeMutated on binary mutation, got {reprStr other}"
  let _ ← runCmdChecked "git" #["-C", repoDir, "reset", "--hard", "-q", headSha]

  let latinPath := repoDir ++ "/latin1.txt"
  IO.FS.writeBinFile (System.FilePath.mk latinPath) (ByteArray.mk #[104, 101, 108, 108, 111, 10])
  let _ ← runCmdChecked "git" #["-C", repoDir, "add", "latin1.txt"]
  let _ ← runCmdChecked "git" #["-C", repoDir, "commit", "-q", "-m", "chore: add latin1 fixture"]
  let latinHead := trimStr (← runCmdChecked "git" #["-C", repoDir, "rev-parse", "HEAD"])
  IO.FS.writeBinFile (System.FilePath.mk latinPath) (ByteArray.mk #[65, 255, 10])
  let mutLatinScript := cleanDir ++ "/fake-agy-mutate-latin1.sh"
  IO.FS.writeFile (System.FilePath.mk mutLatinScript)
    "#!/bin/sh\nprintf 'A\\376\\n' > \"${VANDV_FAKE_AGY_TARGET_REPO}/latin1.txt\"\nprintf '{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"model\":\"gemini-4-neon-xhigh\",\"response\":\"{\\\\\"head_sha\\\\\":\\\\\"%s\\\\\",\\\\\"reviewed_paths\\\\\":[\\\\\"src/main.lean\\\\\"],\\\\\"findings\\\\\":[]}\"}}\\n' \"$VANDV_FAKE_AGY_HEAD\"\n"
  let _ ← runCmdChecked "chmod" #["0755", mutLatinScript]
  let mutLatinHarness := mkAgyHarness
    { binPath := some mutLatinScript
      model := some "gemini-4-neon-xhigh" }
  let mutLatinReq : ReadOnlyTurnRequest :=
    { mutFileReq with
      prompt := "Mutate non-UTF-8 tracked text file without NUL byte."
      extraEnv :=
        #[ "VANDV_FAKE_AGY_HEAD=" ++ latinHead,
           "VANDV_FAKE_AGY_TARGET_REPO=" ++ repoDir ] }
  match ← invokeReview mutLatinHarness mutLatinReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.readOnlyWorktreeMutated b a) =>
    requireTrue "non-UTF-8 tracked text diff mutation changes treeDigest" (b != a)
  | other => failTest s!"expected readOnlyWorktreeMutated on non-UTF-8 tracked text mutation, got {reprStr other}"
  let _ ← runCmdChecked "git" #["-C", repoDir, "reset", "--hard", "-q", headSha]

  let badUntrackedBytes := ByteArray.mk #[63, 63, 32, 101, 118, 105, 108, 255, 46, 116, 120, 116, 10]
  match extractUntrackedPathsBytes badUntrackedBytes with
  | .error (.worktreeProbeFailed _) => pure ()
  | other => failTest s!"non-UTF-8 untracked filename in porcelain status did not fail closed: {reprStr other}"

  IO.FS.writeFile (System.FilePath.mk (repoDir ++ "/src/main.lean")) "def x : Nat := 10\n"
  let _ ← runCmdChecked "git" #["-C", repoDir, "add", "src/main.lean"]
  IO.FS.writeFile (System.FilePath.mk (repoDir ++ "/src/main.lean")) "def x : Nat := 20\n"
  let mutIndexScript := cleanDir ++ "/fake-agy-mutate-index.sh"
  IO.FS.writeFile (System.FilePath.mk mutIndexScript)
    "#!/bin/sh\nset -eu\nblob=\"$(printf 'def x : Nat := 99\\n' | git -C \"$VANDV_FAKE_AGY_TARGET_REPO\" hash-object -w --stdin)\"\ngit -C \"$VANDV_FAKE_AGY_TARGET_REPO\" update-index --cacheinfo \"100644,${blob},src/main.lean\"\nprintf '{\"event\":\"result\",\"result\":{\"status\":\"SUCCESS\",\"model\":\"gemini-4-neon-xhigh\",\"response\":\"{\\\\\"head_sha\\\\\":\\\\\"%s\\\\\",\\\\\"reviewed_paths\\\\\":[\\\\\"src/main.lean\\\\\"],\\\\\"findings\\\\\":[]}\"}}\\n' \"$VANDV_FAKE_AGY_HEAD\"\n"
  let _ ← runCmdChecked "chmod" #["0755", mutIndexScript]
  let mutIndexHarness := mkAgyHarness
    { binPath := some mutIndexScript
      model := some "gemini-4-neon-xhigh" }
  let mutIndexReq : ReadOnlyTurnRequest :=
    { mutFileReq with
      prompt := "Mutate staged index only on MM tracked file."
      extraEnv :=
        #[ "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_TARGET_REPO=" ++ repoDir ] }
  match ← invokeReview mutIndexHarness mutIndexReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.readOnlyWorktreeMutated b a) =>
    requireTrue "index-only mutation on MM tracked file changes treeDigest" (b != a)
  | other => failTest s!"expected readOnlyWorktreeMutated on index-only MM mutation, got {reprStr other}"
  let _ ← runCmdChecked "git" #["-C", repoDir, "reset", "--hard", "-q", headSha]

  let mutHeadReq : ReadOnlyTurnRequest :=
    { mutFileReq with
      prompt := "Advance HEAD during read-only turn."
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=mutate-head",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean",
           "VANDV_FAKE_AGY_TARGET_REPO=" ++ repoDir ] }
  match ← invokeReview harness mutHeadReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.readOnlyHeadMutated b a) =>
    requireTrue "HEAD changed on mutation" (b == headSha && a != headSha)
  | other => failTest s!"expected readOnlyHeadMutated, got {reprStr other}"

  let _ ← runCmdChecked "git" #["-C", repoDir, "reset", "--hard", "-q", headSha]

  let probeCountRef ← IO.mkRef (0 : Nat)
  let injectedProbe : WorktreeSnapshotProbe :=
    { capture := do
        let c ← probeCountRef.modifyGet fun n => (n, n + 1)
        if c == 0 then
          return .ok { headSha := headSha, treeDigest := "digest-before" }
        else
          return .ok { headSha := headSha, treeDigest := "digest-after-injected" } }
  let injReq : ReadOnlyTurnRequest :=
    { mutFileReq with
      snapshotProbe := some injectedProbe
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=review-ok",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_HEAD=" ++ headSha,
           "VANDV_FAKE_AGY_PATH=src/main.lean" ] }
  match ← invokeReview harness injReq policy ["src/main.lean"] (fun _ => true) with
  | .error (.readOnlyWorktreeMutated "digest-before" "digest-after-injected") => pure ()
  | other => failTest s!"injected WorktreeSnapshotProbe did not trigger mutation refusal: {reprStr other}"
  requireTrue "injected probe called exactly twice (before and after)" ((← probeCountRef.get) == 2)

  let canonicalRepo3 ← expectPosixOk "resolve canonicalRepo3" (← resolveConfined "/" repoDir)
  let exactName := "bounded-exact.bin"
  let exactPath := repoDir ++ "/" ++ exactName
  let exactBytes := ByteArray.mk (Array.replicate 32 (65 : UInt8))
  IO.FS.writeBinFile (System.FilePath.mk exactPath) exactBytes
  let exactHash ← expectAgentOk "hashConfinedUntrackedEntry exact limit"
    (← hashConfinedUntrackedEntry canonicalRepo3 exactName 32)
  requireTrue "bounded hash at exact limit matches digestByteArray"
    (exactHash.endsWith (":" ++ digestByteArray exactBytes))
  IO.FS.removeFile (System.FilePath.mk exactPath)

  let overName := "bounded-over.bin"
  let overPath := repoDir ++ "/" ++ overName
  IO.FS.writeBinFile (System.FilePath.mk overPath) (ByteArray.mk (Array.replicate 33 (66 : UInt8)))
  match ← hashConfinedUntrackedEntry canonicalRepo3 overName 32 with
  | .error (.worktreeProbeFailed _) => pure ()
  | other => failTest s!"hashConfinedUntrackedEntry did not reject oversized untracked file: {reprStr other}"
  IO.FS.removeFile (System.FilePath.mk overPath)

  let multiChunkName := "bounded-multichunk.bin"
  let multiChunkPath := repoDir ++ "/" ++ multiChunkName
  let multiChunkBytes := ByteArray.mk (Array.replicate 100000 (67 : UInt8))
  IO.FS.writeBinFile (System.FilePath.mk multiChunkPath) multiChunkBytes
  let multiHash ← expectAgentOk "hashConfinedUntrackedEntry multi-chunk"
    (← hashConfinedUntrackedEntry canonicalRepo3 multiChunkName 131072)
  requireTrue "streaming multi-chunk hash matches digestByteArray bit-for-bit"
    (multiHash.endsWith (":" ++ digestByteArray multiChunkBytes))
  IO.FS.removeFile (System.FilePath.mk multiChunkPath)

def testSuite4TimeoutReaping (cleanDir repoDir fakeAgy : String) : IO Unit := do
  let isoRoot := cleanDir ++ "/iso-suite4"
  let recDir := cleanDir ++ "/rec-suite4"
  let _ ← expectPosixOk "mkdir isoRoot4" (← mkdir0700 isoRoot true)
  resetRecDir recDir
  let gcPidFile := recDir ++ "/gc.pid"
  let harness := mkAgyHarness { binPath := some fakeAgy }
  let hangReq : ReadOnlyTurnRequest :=
    { turnKind := .readOnlyReview
      disableProjectSettings := true
      targetWorktreePath := repoDir
      prompt := "Hang with SIGTERM-ignoring grandchild."
      timeoutMs := 400
      graceMs := 150
      tempRootOverride := some isoRoot
      extraEnv :=
        #[ "VANDV_FAKE_AGY_MODE=hang-grandchild",
           "VANDV_FAKE_AGY_RECORD_DIR=" ++ recDir,
           "VANDV_FAKE_AGY_GC_PID_FILE=" ++ gcPidFile ] }
  match ← harness.invokeReadOnly hangReq with
  | .error (.timedOut 400) => pure ()
  | other => failTest s!"expected timedOut 400, got {reprStr other}"
  let gcRaw ← IO.FS.readFile (System.FilePath.mk gcPidFile)
  match parseTrimmedNat gcRaw with
  | none => failTest s!"could not parse grandchild pid from '{gcRaw}'"
  | some gcNat =>
    requireTrue "grandchild pid > 1" (gcNat > 1)
    waitForGrandchildReaped gcNat.toUInt32
  let lastPwd := trimStr (← IO.FS.readFile (System.FilePath.mk (recDir ++ "/last.pwd")))
  requireTrue "isolated cwd removed after timeout" (!(← fileExistsPath lastPwd))

def testSuite5EnvScrubbing (cleanDir selfBin : String) : IO Unit := do
  requireTrue "parent GH_TOKEN present" ((← IO.getEnv "GH_TOKEN") == some "test-gh-token-must-not-leak")
  requireTrue "parent GITHUB_TOKEN present" ((← IO.getEnv "GITHUB_TOKEN") == some "test-github-token-must-not-leak")
  requireTrue "parent SSH_AUTH_SOCK present" ((← IO.getEnv "SSH_AUTH_SOCK") == some "/tmp/test-ssh-auth.sock")

  let syntheticEnv : Array String :=
    #[ "PATH=/usr/bin:/bin",
       "SAFE_KEEP=yes",
       "GH_TOKEN=secret1",
       "GITHUB_TOKEN=secret2",
       "SSH_AUTH_SOCK=/tmp/sock",
       "LD_PRELOAD=/tmp/evil.so",
       "LD_CUSTOM_LOADER=/tmp/evil2.so",
       "DYLD_INSERT_LIBRARIES=/tmp/evil.dylib",
       "DYLD_LIBRARY_PATH=/tmp/lib",
       "DYLD_FALLBACK_LIBRARY_PATH=/tmp/fb",
       "GIT_SSH_COMMAND=evil",
       "GIT_ASKPASS=/bin/evil",
       "SSH_ASKPASS=/bin/evil",
       "GIT_CONFIG=/tmp/evil.cfg",
       "GIT_CONFIG_GLOBAL=/tmp/evil-global.cfg",
       "GIT_CONFIG_SYSTEM=/tmp/evil-system.cfg",
       "GIT_HTTP_EXTRAHEADER=Authorization: secret",
       "GIT_ALLOW_PROTOCOL=ext",
       "GIT_CONFIG_PARAMETERS='x'",
       "GIT_CONFIG_KEY_0=core.hooksPath",
       "VANDV_OWNER_TOKEN=secret3",
       "VANDV_AGENT_TURN=0",
       "VANDV_REPO_COMMAND=0" ]
  let agentScrubbed := scrubAgentEnv syntheticEnv
  let repoScrubbed := scrubRepoCommandEnv syntheticEnv
  for badPrefix in
    [ "GH_TOKEN=", "GITHUB_TOKEN=", "SSH_AUTH_SOCK=", "LD_PRELOAD=", "LD_CUSTOM_LOADER=",
      "DYLD_INSERT_LIBRARIES=", "DYLD_LIBRARY_PATH=", "DYLD_FALLBACK_LIBRARY_PATH=",
      "GIT_SSH_COMMAND=", "GIT_ASKPASS=", "SSH_ASKPASS=", "GIT_CONFIG=", "GIT_CONFIG_GLOBAL=",
      "GIT_CONFIG_SYSTEM=", "GIT_HTTP_EXTRAHEADER=", "GIT_ALLOW_PROTOCOL=",
      "GIT_CONFIG_PARAMETERS=", "GIT_CONFIG_KEY_0=", "VANDV_OWNER_TOKEN=" ] do
    requireTrue s!"scrubAgentEnv removed {badPrefix}"
      (!agentScrubbed.any (fun e => e.startsWith badPrefix))
    requireTrue s!"scrubRepoCommandEnv removed {badPrefix}"
      (!repoScrubbed.any (fun e => e.startsWith badPrefix))
  requireTrue "scrubAgentEnv preserves SAFE_KEEP=yes" (agentScrubbed.contains "SAFE_KEEP=yes")
  requireTrue "scrubAgentEnv forces VANDV_AGENT_TURN=1"
    (agentScrubbed.contains "VANDV_AGENT_TURN=1" && !agentScrubbed.contains "VANDV_AGENT_TURN=0")
  requireTrue "scrubRepoCommandEnv forces VANDV_REPO_COMMAND=1"
    (repoScrubbed.contains "VANDV_REPO_COMMAND=1" && !repoScrubbed.contains "VANDV_REPO_COMMAND=0")

  let cmdEnv ←
    match ← scrubCurrentRepoCommandEnv #["VANDV_REPO_COMMAND=0", "GH_TOKEN=sneaky"] with
    | .ok env => pure env
    | .error err => failTest s!"scrubCurrentRepoCommandEnv failed: {reprStr err}"
  let shExe ← expectAgentOk "resolve /bin/sh" (← resolveExecutable "/bin/sh")
  let (procRes, outText, _) ←
    expectAgentOk "run repo command scrubbed env"
      (← runCapturedPgid shExe
        #["-c", "printf '%s:%s:%s:%s:%s' \"${GH_TOKEN:-clean}\" \"${GITHUB_TOKEN:-clean}\" \"${SSH_AUTH_SOCK:-clean}\" \"${VANDV_REPO_COMMAND:-missing}\" \"${GIT_TERMINAL_PROMPT:-missing}\""]
        cmdEnv cleanDir cleanDir 5000 200)
  requireTrue "repo command child exit 0" (!procRes.timedOut && procRes.exitCode == 0)
  requireTrue s!"repo command child env scrubbed (got '{outText}')" (outText == "clean:clean:clean:1:0")

  let watchTmp := cleanDir ++ "/no-env-spill-tmpdir"
  let _ ← expectPosixOk "mkdir watchTmp" (← mkdir0700 watchTmp true)
  let baseAmb ←
    match ← captureAmbientEnv with
    | .ok amb => pure amb
    | .error err => failTest s!"captureAmbientEnv baseline failed: {reprStr err}"
  let watchEnv := mergeEnvEntries baseAmb #["TMPDIR=" ++ watchTmp, "GH_TOKEN=mem-only-secret"]
  let watchOut ← runAuthProbeSubprocess selfBin #["--auth-probe", "env-in-memory"] watchEnv cleanDir cleanDir
  requireTrue s!"in-memory ambientEnv with watched TMPDIR (got '{watchOut}')" (watchOut == "OK:env-in-memory")
  let watchEntries ← (System.FilePath.mk watchTmp).readDir
  requireTrue "ambientEnv writes zero temp files to TMPDIR" watchEntries.isEmpty

  let badTmpEnv := mergeEnvEntries baseAmb #["TMPDIR=/nonexistent-vandv-tmpdir/blocked", "GH_TOKEN=mem-only-secret"]
  let badTmpOut ← runAuthProbeSubprocess selfBin #["--auth-probe", "env-in-memory"] badTmpEnv cleanDir cleanDir
  requireTrue s!"in-memory ambientEnv ignores nonexistent TMPDIR (got '{badTmpOut}')" (badTmpOut == "OK:env-in-memory")

def testSuite6OwnerAuth
    (cleanDir agyWrapper vandvWrapper selfBin : String) : IO Unit := do
  let cleanEnv ←
    match ← captureAmbientEnv with
    | .ok amb =>
      pure (filterEnvByKey amb fun k =>
        let kl := VandVShell.Auth.asciiLower k
        kl != "vandv_agent_turn" && kl != "vandv_repo_command" && kl != "no_mistakes_gate")
    | .error err => failTest s!"captureAmbientEnv failed: {reprStr err}"

  let out6a ← runAuthProbeSubprocess selfBin #["--auth-probe", "interactive"] cleanEnv cleanDir cleanDir
  requireTrue s!"non-TTY interactive auth refused (got '{out6a}')" (out6a == "ERR:nonInteractiveTtyRequired")

  let out6b ← runAuthProbeSubprocess selfBin #["--auth-probe", "operator-unverified"] cleanEnv cleanDir cleanDir
  requireTrue s!"unverified operator channel refused (got '{out6b}')" (out6b == "ERR:unverifiedOperatorChannel")

  let envAgentTurn := mergeEnvEntries cleanEnv #["VANDV_AGENT_TURN=1"]
  let out6c ← runAuthProbeSubprocess selfBin #["--auth-probe", "operator-verified"] envAgentTurn cleanDir cleanDir
  requireTrue s!"VANDV_AGENT_TURN=1 refused (got '{out6c}')" (out6c == "ERR:nestedEnv:VANDV_AGENT_TURN")

  let envRepoCmd := mergeEnvEntries cleanEnv #["VANDV_REPO_COMMAND=1"]
  let out6d ← runAuthProbeSubprocess selfBin #["--auth-probe", "operator-verified"] envRepoCmd cleanDir cleanDir
  requireTrue s!"VANDV_REPO_COMMAND=1 refused (got '{out6d}')" (out6d == "ERR:nestedEnv:VANDV_REPO_COMMAND")

  let out6e ← runAuthProbeSubprocess agyWrapper #[selfBin, "--auth-probe", "operator-verified"] cleanEnv cleanDir cleanDir
  requireTrue s!"real agy parent process ancestry refused without env marker (got '{out6e}')" (out6e == "ERR:ancestry:agy")

  let out6f ← runAuthProbeSubprocess vandvWrapper #[selfBin, "--auth-probe", "operator-verified"] cleanEnv cleanDir cleanDir
  requireTrue s!"real vandv parent process ancestry refused without env marker (got '{out6f}')" (out6f == "ERR:ancestry:vandv")

  let spacedDir := cleanDir ++ "/dir with spaces"
  let _ ← expectPosixOk "mkdir spacedDir" (← mkdir0700 spacedDir true)
  let shExe ← expectAgentOk "resolve /bin/sh" (← resolveExecutable "/bin/sh")
  let py3Exe ← expectAgentOk "resolve python3" (← resolveExecutable "python3")

  let claudeScript := cleanDir ++ "/claude"
  IO.FS.writeFile (System.FilePath.mk claudeScript) "#!/bin/sh\n\"$@\"\n"
  let _ ← runCmdChecked "chmod" #["0755", claudeScript]
  let outShClaude ← runAuthProbeSubprocess shExe #[claudeScript, selfBin, "--auth-probe", "operator-verified"] cleanEnv cleanDir cleanDir
  requireTrue s!"/bin/sh <tmp>/claude ancestry refused (got '{outShClaude}')" (outShClaude == "ERR:ancestry:claude")

  let spacedClaudeScript := spacedDir ++ "/claude"
  IO.FS.writeFile (System.FilePath.mk spacedClaudeScript) "#!/bin/sh\n\"$@\"\n"
  let _ ← runCmdChecked "chmod" #["0755", spacedClaudeScript]
  let outSpacedShClaude ← runAuthProbeSubprocess shExe #[spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"] cleanEnv cleanDir cleanDir
  requireTrue s!"/bin/sh spaced claude ancestry refused (got '{outSpacedShClaude}')" (outSpacedShClaude == "ERR:ancestry:claude")

  let aiderScript := cleanDir ++ "/aider"
  IO.FS.writeFile (System.FilePath.mk aiderScript) "import subprocess, sys\nsys.exit(subprocess.call(sys.argv[1:]))\n"
  let _ ← runCmdChecked "chmod" #["0755", aiderScript]
  let outPyAider ← runAuthProbeSubprocess py3Exe #[aiderScript, selfBin, "--auth-probe", "operator-verified"] cleanEnv cleanDir cleanDir
  requireTrue s!"python3 <tmp>/aider ancestry refused (got '{outPyAider}')" (outPyAider == "ERR:ancestry:aider")

  let spacedAiderScript := spacedDir ++ "/aider"
  IO.FS.writeFile (System.FilePath.mk spacedAiderScript) "import subprocess, sys\nsys.exit(subprocess.call(sys.argv[1:]))\n"
  let _ ← runCmdChecked "chmod" #["0755", spacedAiderScript]
  let outSpacedPyAider ← runAuthProbeSubprocess py3Exe #[spacedAiderScript, selfBin, "--auth-probe", "operator-verified"] cleanEnv cleanDir cleanDir
  requireTrue s!"python3 spaced aider ancestry refused (got '{outSpacedPyAider}')" (outSpacedPyAider == "ERR:ancestry:aider")

  let spacedVandvScript := spacedDir ++ "/vandv"
  IO.FS.writeFile (System.FilePath.mk spacedVandvScript) "#!/bin/sh\n\"$@\"\n"
  let _ ← runCmdChecked "chmod" #["0755", spacedVandvScript]
  let outSpacedShVandv ← runAuthProbeSubprocess shExe #[spacedVandvScript, selfBin, "--auth-probe", "operator-verified"] cleanEnv cleanDir cleanDir
  requireTrue s!"/bin/sh spaced vandv ancestry refused (got '{outSpacedShVandv}')" (outSpacedShVandv == "ERR:ancestry:vandv")

  let spacedNoMistakesScript := spacedDir ++ "/no-mistakes"
  IO.FS.writeFile (System.FilePath.mk spacedNoMistakesScript) "#!/bin/sh\n\"$@\"\n"
  let _ ← runCmdChecked "chmod" #["0755", spacedNoMistakesScript]
  let outSpacedShNoMistakes ← runAuthProbeSubprocess shExe #[spacedNoMistakesScript, selfBin, "--auth-probe", "operator-verified"] cleanEnv cleanDir cleanDir
  requireTrue s!"/bin/sh spaced no-mistakes ancestry refused (got '{outSpacedShNoMistakes}')" (outSpacedShNoMistakes == "ERR:ancestry:no-mistakes")

  let bashExe ← expectAgentOk "resolve /bin/bash" (← resolveExecutable "/bin/bash")
  let canaryEnv := mergeEnvEntries cleanEnv #["VV_CANARY_SECRET=must-not-leak-via-procargs2"]
  let outEmptyArgv0Pipefail ← runAuthProbeSubprocess bashExe
    #["-c", "exec -a '' \"$1\" -o pipefail \"$2\" \"$3\" --auth-probe operator-verified", "_", bashExe, spacedClaudeScript, selfBin]
    canaryEnv cleanDir cleanDir
  requireTrue s!"exec -a '' bash -o pipefail claude refused (got '{outEmptyArgv0Pipefail}')"
    (outEmptyArgv0Pipefail == "ERR:ancestry:claude")

  let outEmptyArgv0ShErrexit ← runAuthProbeSubprocess bashExe
    #["-c", "exec -a '' \"$1\" -o errexit \"$2\" \"$3\" --auth-probe operator-verified", "_", shExe, spacedClaudeScript, selfBin]
    canaryEnv cleanDir cleanDir
  requireTrue s!"exec -a '' sh -o errexit claude refused (got '{outEmptyArgv0ShErrexit}')"
    (outEmptyArgv0ShErrexit == "ERR:ancestry:claude")

  let outParentArgv ← runAuthProbeSubprocess bashExe
    #["-c", "exec -a '' \"$1\" -o pipefail \"$2\" \"$3\" --auth-probe parent-argv", "_", bashExe, spacedClaudeScript, selfBin]
    canaryEnv cleanDir cleanDir
  requireTrue s!"empty-argv0 parent ProcInfo.argv preserves empty argv[0] without envp leak (got '{outParentArgv}')"
    (outParentArgv == "PARENT_ARGV:canary=false:a0=:a1=-o:a2=pipefail")

  let outBashExtglob ← runAuthProbeSubprocess bashExe
    #["-O", "extglob", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]
    cleanEnv cleanDir cleanDir
  requireTrue s!"/bin/bash -O extglob claude refused (got '{outBashExtglob}')"
    (outBashExtglob == "ERR:ancestry:claude")

  let outPyWonce ← runAuthProbeSubprocess py3Exe
    #["-Wonce", spacedAiderScript, selfBin, "--auth-probe", "operator-verified"]
    cleanEnv cleanDir cleanDir
  requireTrue s!"python3 -Wonce aider refused (got '{outPyWonce}')"
    (outPyWonce == "ERR:ancestry:aider")

  let outPyWdep ← runAuthProbeSubprocess py3Exe
    #["-Wignore::DeprecationWarning", spacedAiderScript, selfBin, "--auth-probe", "operator-verified"]
    cleanEnv cleanDir cleanDir
  requireTrue s!"python3 -Wignore::DeprecationWarning aider refused (got '{outPyWdep}')"
    (outPyWdep == "ERR:ancestry:aider")

  let outPyUW ← runAuthProbeSubprocess py3Exe
    #["-uW", "ignore", spacedAiderScript, selfBin, "--auth-probe", "operator-verified"]
    cleanEnv cleanDir cleanDir
  requireTrue s!"python3 -uW ignore aider refused (got '{outPyUW}')"
    (outPyUW == "ERR:ancestry:aider")

  let pyModDir := cleanDir ++ "/py-mod"
  let _ ← expectPosixOk "mkdir pyModDir" (← mkdir0700 pyModDir true)
  let pyModAider := pyModDir ++ "/aider.py"
  IO.FS.writeFile (System.FilePath.mk pyModAider) "import subprocess, sys\nsys.exit(subprocess.call(sys.argv[1:]))\n"
  let pyPkgDir := pyModDir ++ "/pkg"
  let _ ← expectPosixOk "mkdir pyPkgDir" (← mkdir0700 pyPkgDir true)
  IO.FS.writeFile (System.FilePath.mk (pyPkgDir ++ "/aider.py")) "import subprocess, sys\nsys.exit(subprocess.call(sys.argv[1:]))\n"
  let pyAiderPkgDir := pyModDir ++ "/aider_pkg_tmp"
  let _ ← expectPosixOk "mkdir pyAiderPkgDir" (← mkdir0700 pyAiderPkgDir true)
  let pyAiderPkgSub := pyAiderPkgDir ++ "/aider"
  let _ ← expectPosixOk "mkdir pyAiderPkgSub" (← mkdir0700 pyAiderPkgSub true)
  IO.FS.writeFile (System.FilePath.mk (pyAiderPkgSub ++ "/main.py")) "import subprocess, sys\nsys.exit(subprocess.call(sys.argv[1:]))\n"
  let outPySmAider ← runAuthProbeSubprocess py3Exe
    #["-Smaider", selfBin, "--auth-probe", "operator-verified"]
    (mergeEnvEntries cleanEnv #["PYTHONPATH=" ++ pyModDir]) cleanDir cleanDir
  requireTrue s!"live python3 -Smaider refused (got '{outPySmAider}')"
    (outPySmAider == "ERR:ancestry:aider")
  for (lbl, pyPath, pyArgs) in
    [ ("python3 -m pkg.aider", pyModDir, #["-m", "pkg.aider", selfBin, "--auth-probe", "operator-verified"]),
      ("python3 -um pkg.aider", pyModDir, #["-um", "pkg.aider", selfBin, "--auth-probe", "operator-verified"]),
      ("python3 -m aider.main", pyAiderPkgDir, #["-m", "aider.main", selfBin, "--auth-probe", "operator-verified"]) ] do
    let outPySep ← runAuthProbeSubprocess py3Exe pyArgs
      (mergeEnvEntries cleanEnv #["PYTHONPATH=" ++ pyPath]) cleanDir cleanDir
    requireTrue s!"live {lbl} refused (got '{outPySep}')"
      (outPySep == "ERR:ancestry:aider")

  let zshExe? ←
    if System.Platform.isOSX then
      pure (some (← expectAgentOk "resolve /bin/zsh on macOS" (← resolveExecutable "/bin/zsh")))
    else
      match ← resolveExecutable "zsh" with
      | .ok p => pure (some p)
      | .error _ => pure none
  match zshExe? with
  | some zshExe =>
    for (lbl, zshArgs) in
      [ ("zsh -O", #["-O", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("zsh +O", #["+O", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("zsh -oerrexit", #["-oerrexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("zsh +oerrexit", #["+oerrexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("zsh -eoerrexit", #["-eoerrexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("zsh -ocorrectall", #["-ocorrectall", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("zsh --emulate sh", #["--emulate", "sh", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]) ] do
      let outZsh ← runAuthProbeSubprocess zshExe zshArgs cleanEnv cleanDir cleanDir
      requireTrue s!"live {lbl} claude refused (got '{outZsh}')" (outZsh == "ERR:ancestry:claude")
    let outZshEmp0 ← runAuthProbeSubprocess bashExe
      #["-c", "exec -a '' \"$1\" -O \"$2\" \"$3\" --auth-probe operator-verified", "_", zshExe, spacedClaudeScript, selfBin]
      canaryEnv cleanDir cleanDir
    requireTrue s!"live exec -a '' zsh -O claude refused (got '{outZshEmp0}')" (outZshEmp0 == "ERR:ancestry:claude")
  | none => pure ()

  let kshExe? ←
    if System.Platform.isOSX then
      pure (some (← expectAgentOk "resolve /bin/ksh on macOS" (← resolveExecutable "/bin/ksh")))
    else
      match ← resolveExecutable "ksh" with
      | .ok p => pure (some p)
      | .error _ => pure none
  let outKsh? := kshExe?
  match outKsh? with
  | some kshExe =>
    for (lbl, kshArgs) in
      [ ("ksh -oerrexit", #["-oerrexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh +oerrexit", #["+oerrexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -eoerrexit", #["-eoerrexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh +", #["+", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh ++", #["++", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh ++ +", #["++", "+", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -e -", #["-e", "-", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -o -o errexit", #["-o", "-o", "errexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh +o -o errexit", #["+o", "-o", "errexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -o +o errexit", #["-o", "+o", "errexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -o -e -o errexit", #["-o", "-e", "-o", "errexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -eo --", #["-eo", "--", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -c +c", #["-c", "+c", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -ec +c", #["-ec", "+c", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -c -o errexit +c", #["-c", "-o", "errexit", "+c", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -c +c --", #["-c", "+c", "--", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
        ("ksh -c +coerrexit", #["-c", "+coerrexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]) ] do
      let outKsh ← runAuthProbeSubprocess kshExe kshArgs cleanEnv cleanDir cleanDir
      let lastLine := (outKsh.splitOn "\n").getLast?.getD outKsh
      requireTrue s!"live {lbl} claude refused (got '{outKsh}')" (lastLine == "ERR:ancestry:claude")
  | none => pure ()

  for (lbl, shArgs) in
    [ ("/bin/sh +", #["+", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
      ("/bin/sh + -e", #["+", "-e", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
      ("/bin/sh + --", #["+", "--", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
      ("/bin/sh + +", #["+", "+", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
      ("/bin/sh + -o errexit", #["+", "-o", "errexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]) ] do
    let outShPlus ← runAuthProbeSubprocess shExe shArgs cleanEnv cleanDir cleanDir
    requireTrue s!"live {lbl} claude refused (got '{outShPlus}')" (outShPlus == "ERR:ancestry:claude")

  for (lbl, bashArgs) in
    [ ("/bin/bash +", #["+", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
      ("/bin/bash + -e", #["+", "-e", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
      ("/bin/bash + +", #["+", "+", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
      ("/bin/bash + --", #["+", "--", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]),
      ("/bin/bash + -o errexit", #["+", "-o", "errexit", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]) ] do
    let outBashPlus ← runAuthProbeSubprocess bashExe bashArgs cleanEnv cleanDir cleanDir
    requireTrue s!"live {lbl} claude refused (got '{outBashPlus}')" (outBashPlus == "ERR:ancestry:claude")

  match zshExe? with
  | some zshExe =>
    let outZshPlus ← runAuthProbeSubprocess zshExe
      #["+", spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]
      cleanEnv cleanDir cleanDir
    requireTrue s!"live zsh + claude refused (got '{outZshPlus}')" (outZshPlus == "ERR:ancestry:claude")
  | none => pure ()

  let chunk1k := String.ofList (List.replicate 1024 'a')
  let mut pad100k := ""
  for _ in List.range 100 do
    pad100k := pad100k ++ chunk1k
  let outBashHugeRcfile ← runAuthProbeSubprocess bashExe
    #["--rcfile", pad100k, "--rcfile", pad100k, "--rcfile", pad100k,
      spacedClaudeScript, selfBin, "--auth-probe", "operator-verified"]
    cleanEnv cleanDir cleanDir
  requireTrue s!"live >300KiB bash --rcfile x3 claude refused (got '{outBashHugeRcfile}')"
    (outBashHugeRcfile == "ERR:ancestry:claude")

  if System.Platform.isOSX then
    let mut pad270k := ""
    for _ in List.range 270 do
      pad270k := pad270k ++ chunk1k
    let outExecA270k ← runAuthProbeSubprocess bashExe
      #["-c", "exec -a \"$1\" \"$2\" \"$3\" \"$4\" --auth-probe operator-verified",
        "_", pad270k, shExe, spacedClaudeScript, selfBin]
      canaryEnv cleanDir cleanDir
    requireTrue s!"live >270KiB exec -a /bin/sh claude refused (got '{outExecA270k}')"
      (outExecA270k == "ERR:ancestry:claude")

  let envExe ← expectAgentOk "resolve /usr/bin/env" (← resolveExecutable "/usr/bin/env")
  let vt := String.singleton (Char.ofNat 11)
  let ff := String.singleton (Char.ofNat 12)
  for (lbl, envSArg, envExtra) in
    [ ("env -S quoted sh +", s!"/bin/sh + '{spacedClaudeScript}' '{selfBin}' --auth-probe operator-verified", #[]),
      ("env -S escaped-quote hash", s!"FOO='\\' # ' /bin/sh '{spacedClaudeScript}' '{selfBin}' --auth-probe operator-verified", #[]),
      ("env -S escaped-quote bs-c", s!"FOO='\\' \\c ' /bin/sh '{spacedClaudeScript}' '{selfBin}' --auth-probe operator-verified", #[]),
      ("env -S var expansion", "${X}" ++ s!" /bin/sh '{spacedClaudeScript}' '{selfBin}' --auth-probe operator-verified", #["X=FOO=1"]),
      ("env -S vertical-tab 0x0b separator", s!"{claudeScript}{vt}{selfBin}{vt}--auth-probe{vt}operator-verified", #[]),
      ("env -S form-feed 0x0c separator", s!"{claudeScript}{ff}{selfBin}{ff}--auth-probe{ff}operator-verified", #[]),
      ("env -S backslash-c trailing slash", s!"{claudeScript}\\c/safe", #[]),
      ("env -S quote-fused claude", s!"\"{cleanDir}/cl\"\"aude\" '{selfBin}' --auth-probe operator-verified", #[]),
      ("env -S backslash-underscore claude", s!"FOO=1\\_{claudeScript} '{selfBin}' --auth-probe operator-verified", #[]) ] do
    let envSFullArgs :=
      if lbl == "env -S backslash-c trailing slash" then
        #["-S", envSArg, selfBin, "--auth-probe", "operator-verified"]
      else
        #["-S", envSArg]
    let outEnvS ← runAuthProbeSubprocess envExe
      envSFullArgs
      (mergeEnvEntries cleanEnv envExtra) cleanDir cleanDir
    requireTrue s!"live {lbl} claude refused (got '{outEnvS}')"
      (outEnvS == "ERR:ancestry:claude")

  let outEnvSPyBsUs ← runAuthProbeSubprocess envExe
    #["-S", s!"{py3Exe}\\_-maider\\_{selfBin}\\_--auth-probe\\_operator-verified"]
    (mergeEnvEntries cleanEnv #["PYTHONPATH=" ++ pyModDir]) cleanDir cleanDir
  requireTrue s!"live env -S python3\\_-maider refused (got '{outEnvSPyBsUs}')"
    (outEnvSPyBsUs == "ERR:ancestry:aider")

  if System.Platform.isOSX then
    let outEnvP ← runAuthProbeSubprocess envExe
      #["-P", spacedDir, "claude", selfBin, "--auth-probe", "operator-verified"]
      cleanEnv cleanDir cleanDir
    requireTrue s!"live BSD env -P claude refused (got '{outEnvP}')"
      (outEnvP == "ERR:ancestry:claude")

  let perlExe? ←
    match ← resolveExecutable "perl" with
    | .ok p => pure (some p)
    | .error _ => pure none
  match perlExe? with
  | some perlExe =>
    let perlWrapDir := spacedDir ++ "/perl wrap"
    let _ ← expectPosixOk "mkdir perlWrapDir" (← mkdir0700 perlWrapDir true)
    let perlClaude := perlWrapDir ++ "/claude"
    IO.FS.writeFile (System.FilePath.mk perlClaude) "system(@ARGV); exit($? >> 8);\n"
    let _ ← runCmdChecked "chmod" #["0755", perlClaude]
    for (lbl, pArgs) in
      [ ("perl -CE", #["-CE", perlClaude, selfBin, "--auth-probe", "operator-verified"]),
        ("perl -i.ext", #["-i.ext", perlClaude, selfBin, "--auth-probe", "operator-verified"]),
        ("perl -0x0e", #["-0x0e", perlClaude, selfBin, "--auth-probe", "operator-verified"]) ] do
      let outPerl ← runAuthProbeSubprocess perlExe pArgs cleanEnv cleanDir cleanDir
      requireTrue s!"live {lbl} claude refused (got '{outPerl}')" (outPerl == "ERR:ancestry:claude")
    let perlModDir := cleanDir ++ "/perl-mod"
    let _ ← expectPosixOk "mkdir perlModDir" (← mkdir0700 perlModDir true)
    let perlModFile := perlModDir ++ "/claude.pm"
    IO.FS.writeFile (System.FilePath.mk perlModFile) "package claude; our $VERSION = 99; system(@ARGV); exit($? >> 8); 1;\n"
    let perlFooDir := perlModDir ++ "/Foo"
    let _ ← expectPosixOk "mkdir perlFooDir" (← mkdir0700 perlFooDir true)
    IO.FS.writeFile (System.FilePath.mk (perlFooDir ++ "/claude.pm")) "package Foo::claude; our $VERSION = 99; system(@ARGV); exit($? >> 8); 1;\n"
    let perlDevelDir := perlModDir ++ "/Devel"
    let _ ← expectPosixOk "mkdir perlDevelDir" (← mkdir0700 perlDevelDir true)
    IO.FS.writeFile (System.FilePath.mk (perlDevelDir ++ "/claude.pm")) "package Devel::claude; our $VERSION = 99; system(@ARGV); exit($? >> 8); 1;\n"
    let perlDevelFooDir := perlDevelDir ++ "/Foo"
    let _ ← expectPosixOk "mkdir perlDevelFooDir" (← mkdir0700 perlDevelFooDir true)
    IO.FS.writeFile (System.FilePath.mk (perlDevelFooDir ++ "/claude.pm")) "package Devel::Foo::claude; our $VERSION = 99; system(@ARGV); exit($? >> 8); 1;\n"
    for (lbl, pArgs) in
      [ ("perl -e '' -I dir -Mclaude", #["-e", "", "-I", perlModDir, "-Mclaude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -m-claude", #["-e", "", "-I", perlModDir, "-m-claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -m-claude=arg1,arg2", #["-e", "", "-I", perlModDir, "-m-claude=arg1,arg2", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -SMclaude", #["-e", "", "-I", perlModDir, "-SMclaude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Sm-claude", #["-e", "", "-I", perlModDir, "-Sm-claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Sm-claude=arg1,arg2", #["-e", "", "-I", perlModDir, "-Sm-claude=arg1,arg2", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Mclaude;", #["-e", "", "-I", perlModDir, "-Mclaude;", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Mclaude()", #["-e", "", "-I", perlModDir, "-Mclaude()", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Mclaude#x", #["-e", "", "-I", perlModDir, "-Mclaude#x", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -M-claude;", #["-e", "", "-I", perlModDir, "-M-claude;", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -SMclaude;", #["-e", "", "-I", perlModDir, "-SMclaude;", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Mclaude+0", #["-e", "", "-I", perlModDir, "-Mclaude+0", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Mclaude~1", #["-e", "", "-I", perlModDir, "-Mclaude~1", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Mclaude\\x0b1", #["-e", "", "-I", perlModDir, "-Mclaude" ++ vt ++ "1", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Mclaude\\x0c1", #["-e", "", "-I", perlModDir, "-Mclaude" ++ ff ++ "1", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -MFoo'claude", #["-e", "", "-I", perlModDir, "-MFoo'claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -M-Foo'claude", #["-e", "", "-I", perlModDir, "-M-Foo'claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -SMFoo'claude", #["-e", "", "-I", perlModDir, "-SMFoo'claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -MFoo'claude;", #["-e", "", "-I", perlModDir, "-MFoo'claude;", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -d:claude", #["-e", "", "-I", perlModDir, "-d:claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -d:claude=arg", #["-e", "", "-I", perlModDir, "-d:claude=arg", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Sd:claude", #["-e", "", "-I", perlModDir, "-Sd:claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -dt:claude", #["-e", "", "-I", perlModDir, "-dt:claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -d:Foo::claude", #["-e", "", "-I", perlModDir, "-d:Foo::claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -d:Foo'claude", #["-e", "", "-I", perlModDir, "-d:Foo'claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -d:claude;", #["-e", "", "-I", perlModDir, "-d:claude;", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -d:claude=a/b", #["-e", "", "-I", perlModDir, "-d:claude=a/b", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -dt:claude=a/b", #["-e", "", "-I", perlModDir, "-dt:claude=a/b", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -d:claude#a/b", #["-e", "", "-I", perlModDir, "-d:claude#a/b", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -d:claude;1/2", #["-e", "", "-I", perlModDir, "-d:claude;1/2", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -MFoo::claude=a/b", #["-e", "", "-I", perlModDir, "-MFoo::claude=a/b", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -MFoo::claude#a/b", #["-e", "", "-I", perlModDir, "-MFoo::claude#a/b", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -MFoo::claude;1/2", #["-e", "", "-I", perlModDir, "-MFoo::claude;1/2", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -Mclaude-0", #["-e", "", "-I", perlModDir, "-Mclaude-0", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -M-claude-0", #["-e", "", "-I", perlModDir, "-M-claude-0", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -SMclaude-0", #["-e", "", "-I", perlModDir, "-SMclaude-0", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -d:claude-0", #["-e", "", "-I", perlModDir, "-d:claude-0", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -dt:claude-0", #["-e", "", "-I", perlModDir, "-dt:claude-0", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -MFoo::claude-0", #["-e", "", "-I", perlModDir, "-MFoo::claude-0", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("perl -e '' -I dir -MFoo'claude-0", #["-e", "", "-I", perlModDir, "-MFoo'claude-0", "--", selfBin, "--auth-probe", "operator-verified"]) ] do
      let outPerlPostEval ← runAuthProbeSubprocess perlExe pArgs cleanEnv cleanDir cleanDir
      requireTrue s!"live {lbl} refused (got '{outPerlPostEval}')" (outPerlPostEval == "ERR:ancestry:claude")
  | none => pure ()

  let rubyExe? ←
    match ← resolveExecutable "ruby" with
    | .ok p => pure (some p)
    | .error _ => pure none
  match rubyExe? with
  | some rubyExe =>
    let rubyWrapDir := spacedDir ++ "/ruby wrap"
    let _ ← expectPosixOk "mkdir rubyWrapDir" (← mkdir0700 rubyWrapDir true)
    let rubyClaude := rubyWrapDir ++ "/claude"
    IO.FS.writeFile (System.FilePath.mk rubyClaude) "system(*ARGV)\nexit($?.exitstatus || 1)\n"
    let _ ← runCmdChecked "chmod" #["0755", rubyClaude]
    for (lbl, rArgs) in
      [ ("ruby -Fe", #["-Fe", rubyClaude, selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -Ke", #["-Ke", rubyClaude, selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -i.r", #["-i.r", rubyClaude, selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -FI", #["-FI", rubyClaude, selfBin, "--auth-probe", "operator-verified"]),
        ("ruby --encoding utf-8", #["--encoding", "utf-8", rubyClaude, selfBin, "--auth-probe", "operator-verified"]),
        ("ruby --enable gems", #["--enable", "gems", rubyClaude, selfBin, "--auth-probe", "operator-verified"]),
        ("ruby --disable gems", #["--disable", "gems", rubyClaude, selfBin, "--auth-probe", "operator-verified"]) ] do
      let outRuby ← runAuthProbeSubprocess rubyExe rArgs cleanEnv cleanDir cleanDir
      requireTrue s!"live {lbl} claude refused (got '{outRuby}')" (outRuby == "ERR:ancestry:claude")
    let rubyLibDir := cleanDir ++ "/ruby-lib"
    let _ ← expectPosixOk "mkdir rubyLibDir" (← mkdir0700 rubyLibDir true)
    let rubyLibFile := rubyLibDir ++ "/claude.rb"
    IO.FS.writeFile (System.FilePath.mk rubyLibFile) "system(*ARGV)\nexit($?.exitstatus || 1)\n"
    for (lbl, rArgs) in
      [ ("ruby -e '' -I dir -r claude", #["-e", "", "-I", rubyLibDir, "-r", "claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -e '' -I dir -rclaude", #["-e", "", "-I", rubyLibDir, "-rclaude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -e '' -I dir -Srclaude", #["-e", "", "-I", rubyLibDir, "-Srclaude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -e '' -I dir -r claude.rb", #["-e", "", "-I", rubyLibDir, "-r", "claude.rb", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -e '' -I dir -r /path/claude.rb", #["-e", "", "-I", rubyLibDir, "-r", rubyLibFile, "--", selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -e '' -I dir -K-rclaude", #["-e", "", "-I", rubyLibDir, "-K-rclaude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -e '' -I dir -wK-rclaude", #["-e", "", "-I", rubyLibDir, "-wK-rclaude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("ruby -e '' -I dir -SK-rclaude", #["-e", "", "-I", rubyLibDir, "-SK-rclaude", "--", selfBin, "--auth-probe", "operator-verified"]) ] do
      let outRubyPre ← runAuthProbeSubprocess rubyExe rArgs cleanEnv cleanDir cleanDir
      requireTrue s!"live {lbl} refused (got '{outRubyPre}')" (outRubyPre == "ERR:ancestry:claude")
  | none => pure ()

  let nodeExe? ←
    match ← resolveExecutable "node" with
    | .ok p => pure (some p)
    | .error _ => pure none
  match nodeExe? with
  | some nodeExe =>
    let nodeWrapDir := spacedDir ++ "/node wrap"
    let _ ← expectPosixOk "mkdir nodeWrapDir" (← mkdir0700 nodeWrapDir true)
    let nodeClaude := nodeWrapDir ++ "/claude"
    IO.FS.writeFile (System.FilePath.mk nodeClaude)
      "const { spawnSync } = require('child_process'); const r = spawnSync(process.argv[2], process.argv.slice(3), { stdio: 'inherit' }); process.exit(r.status === null ? 1 : r.status);\n"
    let _ ← runCmdChecked "chmod" #["0755", nodeClaude]
    for (lbl, nArgs) in
      [ ("node --dns-result-order ipv4first", #["--dns-result-order", "ipv4first", nodeClaude, selfBin, "--auth-probe", "operator-verified"]),
        ("node --max-http-header-size 65536", #["--max-http-header-size", "65536", nodeClaude, selfBin, "--auth-probe", "operator-verified"]) ] do
      let outNode ← runAuthProbeSubprocess nodeExe nArgs cleanEnv cleanDir cleanDir
      requireTrue s!"live {lbl} claude refused (got '{outNode}')" (outNode == "ERR:ancestry:claude")
    let nodePreloadDir := cleanDir ++ "/node-preload"
    let _ ← expectPosixOk "mkdir nodePreloadDir" (← mkdir0700 nodePreloadDir true)
    let nodePreloadClaude := nodePreloadDir ++ "/claude"
    IO.FS.writeFile (System.FilePath.mk nodePreloadClaude)
      "const { spawnSync } = require('child_process'); const r = spawnSync(process.argv[1], process.argv.slice(2), { stdio: 'inherit' }); process.exit(r.status === null ? 1 : r.status);\n"
    let nodePreloadClaudeJs := nodePreloadDir ++ "/claude.js"
    IO.FS.writeFile (System.FilePath.mk nodePreloadClaudeJs)
      "const { spawnSync } = require('child_process'); const r = spawnSync(process.argv[1], process.argv.slice(2), { stdio: 'inherit' }); process.exit(r.status === null ? 1 : r.status);\n"
    let nodePreloadClaudeMjs := nodePreloadDir ++ "/claude.mjs"
    IO.FS.writeFile (System.FilePath.mk nodePreloadClaudeMjs)
      "import { spawnSync } from 'child_process'; const r = spawnSync(process.argv[1], process.argv.slice(2), { stdio: 'inherit' }); process.exit(r.status === null ? 1 : r.status);\n"
    for (lbl, nArgs) in
      [ ("node -e '' -r claude", #["-e", "", "-r", nodePreloadClaude, "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e '' --require=claude", #["-e", "", "--require=" ++ nodePreloadClaude, "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e '' -r claude.js", #["-e", "", "-r", nodePreloadClaudeJs, "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e '' --require=claude.js", #["-e", "", "--require=" ++ nodePreloadClaudeJs, "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e '' --import=file://claude.mjs", #["-e", "", "--import=file://" ++ nodePreloadClaudeMjs, "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e '' --import=file://%63laude.mjs", #["-e", "", "--import=file://" ++ nodePreloadDir ++ "/%63laude.mjs", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -p 1 -r claude", #["-p", "1", "-r", nodePreloadClaude, "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node --eval=1 -r claude", #["--eval=1", "-r", nodePreloadClaude, "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e 1 --import=file://claude", #["-e", "1", "--import=file://" ++ nodePreloadClaude, "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e 1 --import=file://%63laude", #["-e", "1", "--import=file://" ++ nodePreloadDir ++ "/%63laude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e 1 --import=file:/dir/%63laude", #["-e", "1", "--import=file:" ++ nodePreloadDir ++ "/%63laude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e 1 --import=file://dir\\claude", #["-e", "1", "--import=file://" ++ nodePreloadDir ++ "\\claude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e 1 --import=file://dir/cl\\taude", #["-e", "1", "--import=file://" ++ nodePreloadDir ++ "/cl\taude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e 1 --import=file:/dir/cl\\naude", #["-e", "1", "--import=file:" ++ nodePreloadDir ++ "/cl\naude", "--", selfBin, "--auth-probe", "operator-verified"]),
        ("node -e 1 --import=f\\tile:/dir/%6\\t3laude", #["-e", "1", "--import=f\tile:" ++ nodePreloadDir ++ "/%6\t3laude", "--", selfBin, "--auth-probe", "operator-verified"]) ] do
      let outNodePre ← runAuthProbeSubprocess nodeExe nArgs cleanEnv cleanDir cleanDir
      requireTrue s!"live {lbl} refused (got '{outNodePre}')" (outNodePre == "ERR:ancestry:claude")
    let outEnvSNode ← runAuthProbeSubprocess envExe
      #["-S", s!"'{nodeExe}' --max-http-header-size 65536 '{nodeClaude}' '{selfBin}' --auth-probe operator-verified"]
      cleanEnv cleanDir cleanDir
    requireTrue s!"live env -S quoted node --max-http-header-size claude refused (got '{outEnvSNode}')"
      (outEnvSNode == "ERR:ancestry:claude")
  | none => pure ()

  let selfEv ← probeOwnerAuth 64
  requireTrue "live procAncestry chain reaches init root cleanly"
    (ancestryChainReachesRoot selfEv.ancestry)
  let blockedLower := blockedAncestryCommands.map VandVShell.Auth.asciiLower
  let outerBlocked :=
    findBlockedAncestor? blockedLower selfEv.isSinglePathCommand selfEv.ancestry
  let out6g ← runAuthProbeSubprocess selfBin #["--auth-probe", "operator-verified"] cleanEnv cleanDir cleanDir
  match outerBlocked with
  | none =>
    requireTrue s!"clean ancestry operator-verified mints live proof (got '{out6g}')" (out6g == "OK:owner-alice")
    let benchScript := cleanDir ++ "/bench-nfr.sh"
    IO.FS.writeFile (System.FilePath.mk benchScript) "#!/bin/sh\nshift\nshift\n\"$@\"\n"
    let _ ← runCmdChecked "chmod" #["0755", benchScript]
    let outBenchAllowed ← runAuthProbeSubprocess shExe
      #["-eu", benchScript, "--inner", "/path/to/vandv", selfBin, "--auth-probe", "operator-verified"]
      cleanEnv cleanDir cleanDir
    requireTrue s!"live /bin/sh -eu bench-nfr.sh --inner /path/to/vandv allowed (got '{outBenchAllowed}')"
      (outBenchAllowed == "OK:owner-alice")
    let outConflict ← runAuthProbeSubprocess selfBin #["--auth-probe", "coordinator-conflict"] cleanEnv cleanDir cleanDir
    requireTrue s!"coordinator conflict refused (got '{outConflict}')" (outConflict == "ERR:authority:authorFixerConflict")
    let outHumanOnly ← runAuthProbeSubprocess selfBin #["--auth-probe", "human-only-coordinator"] cleanEnv cleanDir cleanDir
    requireTrue s!"humanOnly coordinator refused (got '{outHumanOnly}')" (outHumanOnly == "ERR:authority:humanOnlyGovernanceRequired")
    IO.println "vandv-agent-test: live-positive-auth: OK"
  | some (_, tok) =>
    requireTrue s!"outer blocked ancestor '{tok}' caught fail-closed (got '{out6g}')" (out6g == s!"ERR:ancestry:{tok}")

  let (ownership, alice, coord, author) ← mkTestOwnership
  let cleanTtyEv : OwnerAuthEvidence :=
    { isStdinTty := true
      hasControllingTty := true
      selfPid := 500
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv respond" },
          { pid := 400, ppid := 1, command := "/bin/zsh" },
          { pid := 1, ppid := 0, command := "/sbin/launchd" } ]
      envMarkers := []
      isSinglePathCommand := false }
  match evaluateOwnerAuth {} cleanTtyEv ownership alice .humanOwner [author] with
  | .ok proof => requireTrue "evaluateOwnerAuth interactive TTY mints human proof" (proof.actor == alice && proof.isHuman)
  | .error err => failTest s!"evaluateOwnerAuth interactive TTY failed: {reprStr err}"

  match evaluateOwnerAuth {} cleanTtyEv ownership coord .authorizedOwnerCoordinator [author] with
  | .ok proof => requireTrue "evaluateOwnerAuth mints distinct coordinator proof" (proof.actor == coord && !proof.isHuman)
  | .error err => failTest s!"evaluateOwnerAuth distinct coordinator failed: {reprStr err}"

  let ctrlOnlyTtyEv : OwnerAuthEvidence := { cleanTtyEv with isStdinTty := false }
  match evaluateOwnerAuth {} ctrlOnlyTtyEv ownership alice .humanOwner [author] with
  | .error (.nonInteractiveTtyRequired false true) => pure ()
  | other => failTest s!"controlling-TTY-only without stdin TTY must fail closed: {reprStr other}"

  let linuxCiShellEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/tmp/build/vandv-agent-test" },
          { pid := 400, ppid := 1, command := "/bin/sh -c /tmp/vandv --version" },
          { pid := 1, ppid := 0, command := "/sbin/init" } ] }
  requireTrue "shellScriptTargetAndRest treats -c as inline command"
    (shellScriptTargetAndRest "sh" ["-c", "/tmp/vandv", "--version"] == .inlineEval)
  match evaluateOwnerAuth {} linuxCiShellEv ownership alice .humanOwner [author] with
  | .ok _ => pure ()
  | .error err => failTest s!"Linux sh -c inline command with blocked leading token falsely rejected: {reprStr err}"

  let linuxEuoInlineEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/tmp/build/vandv-agent-test" },
          { pid := 400, ppid := 1, command := "/bin/sh -euo pipefail -c /tmp/vandv --version" },
          { pid := 1, ppid := 0, command := "/sbin/init" } ] }
  requireTrue "shellScriptTargetAndRest treats -euo pipefail -c as inline command"
    (shellScriptTargetAndRest "sh" ["-euo", "pipefail", "-c", "/tmp/vandv", "--version"] == .inlineEval)
  match evaluateOwnerAuth {} linuxEuoInlineEv ownership alice .humanOwner [author] with
  | .ok _ => pure ()
  | .error err => failTest s!"Linux sh -euo pipefail -c inline command falsely rejected: {reprStr err}"

  let linuxOcInlineEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/tmp/build/vandv-agent-test" },
          { pid := 400, ppid := 1, command := "/bin/sh -oc pipefail /tmp/vandv --version" },
          { pid := 1, ppid := 0, command := "/sbin/init" } ] }
  requireTrue "shellScriptTargetAndRest treats -oc as inline command"
    (shellScriptTargetAndRest "sh" ["-oc", "pipefail", "/tmp/vandv", "--version"] == .inlineEval)
  match evaluateOwnerAuth {} linuxOcInlineEv ownership alice .humanOwner [author] with
  | .ok _ => pure ()
  | .error err => failTest s!"Linux sh -oc pipefail inline command falsely rejected: {reprStr err}"

  requireTrue "shellScriptTargetAndRest fails closed via unknownFallback when -oo lacks enough option-name args"
    (shellScriptTargetAndRest "sh" ["-oo", "pipefail"] == .unknownFallback ["-oo", "pipefail"])

  let allowedPureCases : List (String × String × Array String) :=
    [ ("sh -eu bench-nfr.sh --inner repo /path/to/vandv",
        "/bin/sh", #["/bin/sh", "-eu", "scripts/bench-nfr.sh", "--inner", "repo", "/path/to/vandv"]),
      ("bash --noprofile --norc -euo pipefail bench-nfr.sh /path/to/vandv",
        "/bin/bash", #["/bin/bash", "--noprofile", "--norc", "-euo", "pipefail", "scripts/bench-nfr.sh", "--inner", "repo", "/path/to/vandv"]),
      ("interactive login -zsh",
        "/bin/zsh", #["-zsh"]),
      ("interactive login -zsh -l",
        "/bin/zsh", #["-zsh", "-l"]),
      ("sh -c /tmp/vandv --version via exact argv",
        "/bin/sh", #["/bin/sh", "-c", "/tmp/vandv --version"]),
      ("sh -c -- /tmp/vandv --version via exact argv",
        "/bin/sh", #["/bin/sh", "-c", "--", "/tmp/vandv --version"]),
      ("ksh -c /tmp/vandv --version via exact argv",
        "/bin/ksh", #["/bin/ksh", "-c", "/tmp/vandv --version"]),
      ("ksh -c -- /tmp/vandv --version via exact argv",
        "/bin/ksh", #["/bin/ksh", "-c", "--", "/tmp/vandv --version"]),
      ("ksh +c -c /tmp/vandv --version via exact argv",
        "/bin/ksh", #["/bin/ksh", "+c", "-c", "/tmp/vandv --version"]),
      ("env -u VANDV_AGENT_TURN /bin/sh -c /tmp/vandv --version",
        "/usr/bin/env", #["/usr/bin/env", "-u", "VANDV_AGENT_TURN", "/bin/sh", "-c", "/tmp/vandv --version"]),
      ("env -i PATH=/usr/bin:/bin /bin/sh -eu bench-nfr.sh /path/to/vandv",
        "/usr/bin/env", #["/usr/bin/env", "-i", "PATH=/usr/bin:/bin", "/bin/sh", "-eu", "scripts/bench-nfr.sh", "--inner", "repo", "/path/to/vandv"]),
      ("python3 safe helper script",
        "/usr/bin/python3", #["python3", "/tmp/safe_helper.py", "--verbose", "-u"]),
      ("node VS Code ptyHost ancestor",
        "/usr/local/bin/node", #["node", "/Applications/VSCode/bootstrap-fork.js", "--type=ptyHost"]),
      ("perl safe helper script",
        "/usr/bin/perl", #["perl", "-I/tmp/safe_lib", "-w", "/tmp/safe_helper.pl"]) ]
  for (lbl, cmdPath, argvArr) in allowedPureCases do
    let ev : OwnerAuthEvidence :=
      { cleanTtyEv with
        isSinglePathCommand := true
        ancestry :=
          [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "respond"] },
            { pid := 400, ppid := 1, command := cmdPath, argv := argvArr },
            { pid := 1, ppid := 0, command := "/sbin/launchd" } ] }
    match evaluateOwnerAuth {} ev ownership alice .humanOwner [author] with
    | .ok _ => pure ()
    | .error err => failTest s!"allowed pure case '{lbl}' falsely rejected: {reprStr err}"

  let linuxBlockedCmdCases : List (String × String) :=
    [ ("/bin/sh /tmp/test/agy --print hi", "agy"),
      ("/usr/bin/env -u VANDV_AGENT_TURN /tmp/test/vandv respond", "vandv"),
      ("/usr/bin/env -S agy --print", "agy"),
      ("/usr/bin/env -S FOO=1 node --no-deprecation /usr/local/bin/claude", "claude"),
      ("/usr/bin/env /bin/sh /tmp/agy", "agy"),
      ("/usr/bin/env node /usr/local/bin/claude", "claude"),
      ("/usr/bin/env -- FOO=1 /tmp/agy", "agy"),
      ("/usr/bin/env -- FOO=1 BAR=2 /bin/sh -eou pipefail /tmp/agy", "agy"),
      ("/usr/bin/env -a fake /tmp/agy", "agy"),
      ("/usr/bin/env --argv0 fake /tmp/agy", "agy"),
      ("/usr/bin/env --argv0=fake /tmp/agy", "agy"),
      ("/usr/bin/env -ia fake /tmp/agy", "agy"),
      ("/bin/sh -euo pipefail /tmp/agy", "agy"),
      ("/bin/sh -eou pipefail /tmp/agy", "agy"),
      ("/bin/bash -oeu pipefail /tmp/agy", "agy"),
      ("/bin/sh -oo pipefail errexit /tmp/agy", "agy"),
      ("/bin/sh +eou pipefail /tmp/agy", "agy"),
      ("/bin/sh +oo pipefail errexit /tmp/agy", "agy"),
      ("/bin/sh +oc pipefail /tmp/agy", "agy"),
      ("/bin/sh +c /tmp/agy", "agy"),
      ("/bin/sh -o pipefail /tmp/agy", "agy"),
      ("/bin/bash --norc /tmp/agy", "agy"),
      ("node --no-deprecation /usr/local/bin/claude", "claude"),
      ("node --trace-warnings /usr/local/bin/agy", "agy"),
      ("/usr/bin/env -S \"node --foo '/usr/local/bin/claude'\"", "claude") ]
  for (cmd, expectedTok) in linuxBlockedCmdCases do
    let ev : OwnerAuthEvidence :=
      { cleanTtyEv with
        ancestry :=
          [ { pid := 500, ppid := 400, command := "/tmp/build/vandv-agent-test" },
            { pid := 400, ppid := 1, command := cmd },
            { pid := 1, ppid := 0, command := "/sbin/init" } ] }
    match evaluateOwnerAuth {} ev ownership alice .humanOwner [author] with
    | .error (.agentProcessAncestryDetected 400 _ tok) =>
      requireTrue s!"Linux cmd '{cmd}' expected token '{expectedTok}', got '{tok}'" (tok == expectedTok)
    | other => failTest s!"Linux wrapped blocked ancestor '{cmd}' not rejected: {reprStr other}"

  let exactArgvBlockedCases : List (String × Array String × String) :=
    [ ("/bin/sh", #["/bin/sh", "/tmp/my dir/claude", "--print"], "claude"),
      ("/opt/venv/bin/python3.12", #["/opt/venv/bin/python3.12", "/tmp/my dir/aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-Wonce", "/tmp/my dir/aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-Wignore::DeprecationWarning", "/tmp/my dir/aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-uW", "ignore", "/tmp/my dir/aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-uX", "utf8", "/tmp/my dir/aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-um", "aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-maider"], "aider"),
      ("/usr/bin/python3", #["python3", "--check-hash-based-pycs", "always", "/tmp/my dir/aider"], "aider"),
      ("/bin/sh", #["innocent-argv0", "/tmp/my dir/claude"], "claude"),
      ("/bin/bash", #["", "-o", "pipefail", "/tmp/my dir/claude"], "claude"),
      ("/bin/bash", #["", "-O", "extglob", "/tmp/my dir/claude"], "claude"),
      ("/bin/bash", #["/bin/bash", "+O", "extglob", "/tmp/my dir/claude"], "claude"),
      ("/bin/bash", #["/bin/bash", "-oO", "errexit", "extglob", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "-O", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "+O", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "-fO", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "-oerrexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "+oerrexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "-eoerrexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "-ocorrectall", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "-ocshnullcmd", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "-b", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "-bo", "errexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "--emulate", "sh", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-oerrexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "+oerrexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-onoclobber", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-R", "/tmp/rc", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-R/tmp/rc", "/tmp/my dir/claude"], "claude"),
      ("/bin/dash", #["/bin/dash", "-o", "errexit", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-E", "utf-8", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-Eutf-8", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-wI", "/tmp", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-wI/tmp", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-Mfeature=say", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1 node /usr/local/bin/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-SFOO=1 /bin/sh /tmp/agy"], "agy"),
      ("/usr/bin/env", #["/usr/bin/env", "--split-string", "FOO=1 python3 /tmp/aider"], "aider"),
      ("/bin/sh", #["/bin/sh", "+", "/tmp/my dir/claude"], "claude"),
      ("/bin/sh", #["/bin/sh", "+", "-e", "/tmp/my dir/claude"], "claude"),
      ("/bin/sh", #["/bin/sh", "+", "--", "/tmp/my dir/claude"], "claude"),
      ("/bin/sh", #["/bin/sh", "+", "+", "/tmp/my dir/claude"], "claude"),
      ("/bin/sh", #["/bin/sh", "+", "-o", "errexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/bash", #["/bin/bash", "+", "/tmp/my dir/claude"], "claude"),
      ("/bin/bash", #["/bin/bash", "+", "-e", "/tmp/my dir/claude"], "claude"),
      ("/bin/bash", #["/bin/bash", "+", "+", "/tmp/my dir/claude"], "claude"),
      ("/bin/bash", #["/bin/bash", "-O", "-e", "/tmp/my dir/claude"], "claude"),
      ("/bin/sh", #["/bin/sh", "-o", "-e", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "+", "/tmp/my dir/claude"], "claude"),
      ("/bin/dash", #["/bin/dash", "+", "/tmp/my dir/claude"], "claude"),
      ("/bin/dash", #["/bin/dash", "+", "-e", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "+", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "++", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "++", "+", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-", "-e", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-", "--", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-o", "-o", "errexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "+o", "-o", "errexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-o", "+o", "errexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-o", "-e", "-o", "errexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-eo", "--", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-c", "+c", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-ec", "+c", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-c", "-o", "errexit", "+c", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-co", "errexit", "+c", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-c", "+coerrexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-c", "+c", "--", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-c", "+c", "++", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-c", "+c", "+", "/tmp/my dir/claude"], "claude"),
      ("/bin/ksh", #["/bin/ksh", "-c", "--login", "+c", "/tmp/my dir/claude"], "claude"),
      ("/bin/sh", #["/bin/sh", "-c", "+c", "/tmp/my dir/claude"], "claude"),
      ("/bin/sh", #["/bin/sh", "--future-flag", "val", "/tmp/my dir/claude"], "claude"),
      ("/bin/sh", #["/bin/sh", "-oo", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["/bin/zsh", "+-errexit", "/tmp/my dir/claude"], "claude"),
      ("/bin/zsh", #["-zsh", "/tmp/my dir/claude"], "claude"),
      ("/bin/bash", #["/bin/bash", "--rcfile", "/tmp/my dir/claude", "-i"], "claude"),
      ("/usr/bin/perl5.34", #["perl5.34", "-CE", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-i.ext", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-0x0e", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "/tmp/my dir/aider"], "aider"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-M-claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-m-claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-m-claude=arg1,arg2"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-Fe", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby3.3", #["ruby3.3", "-Fe", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-Ke", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-i.r", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-FI", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-W:experimental", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "--encoding", "utf-8", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "--enable", "gems", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "--disable", "gems", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-r", "claude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-rclaude"], "claude"),
      ("/usr/local/bin/node", #["node", "--input-type", "module", "/usr/local/bin/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "--dns-result-order", "ipv4first", "/usr/local/bin/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "--max-http-header-size", "65536", "/usr/local/bin/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "--env-file-if-exists", ".env", "/usr/local/bin/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "--future-unknown-flag", "val", "/usr/local/bin/claude"], "claude"),
      ("/usr/local/bin/nodejs", #["nodejs", "--future-unknown-flag", "val", "/usr/local/bin/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "--import=/usr/local/bin/claude", "/tmp/safe.js"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "", "-r", "/path/to/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "", "--require=/path/to/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "-p", "1", "-r", "/path/to/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "--eval=1", "-r", "/path/to/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file:///path/to/claude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file:///path/to/claude?v=2#frag"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file:///path/to/%63laude"], "claude"),
      ("/usr/local/bin/node", #["node", "--print=1", "--require=/path/to/claude"], "claude"),
      ("/usr/bin/python3.12", #["python3.12", "--future-unknown-flag", "val", "/tmp/my dir/aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-umaider"], "aider"),
      ("/usr/bin/python3", #["python3", "-Smaider"], "aider"),
      ("/usr/bin/python3", #["python3", "-uSmaider"], "aider"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-SMclaude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Sm-claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Sm-claude=arg1,arg2"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude;"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude()"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude#x"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-M-claude;"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-SMclaude;"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude+0"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude,b"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-MFoo::claude;"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude" ++ vt ++ "1"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude" ++ ff ++ "1"], "claude"),
      ("/usr/bin/python3", #["python3", "-mpkg.aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-m", "pkg.aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-m", "aider.main"], "aider"),
      ("/usr/bin/python3", #["python3", "-um", "pkg.aider"], "aider"),
      ("/usr/bin/python3", #["python3", "-" ++ String.ofList (List.replicate 70 'u') ++ "maider"], "aider"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-r", "claude.rb"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-r", "/tmp/dir/claude.rb"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-K-rclaude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-wK-rclaude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-SK-rclaude"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-K-rvandv"], "vandv"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-K-rno-mistakes"], "no-mistakes"),
      ("/usr/bin/env", #["/usr/bin/env", "-S-Sclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S-Svandv"], "vandv"),
      ("/usr/bin/env", #["/usr/bin/env", "-S-iSclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-iS-Sclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S-Sno-mistakes"], "no-mistakes"),
      ("/usr/bin/env", #["/usr/bin/env", "-S-S-Sclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "--ignore-signal=PIPE", "-S-Svandv"], "vandv"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\t\"cl\"\"aude\""], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\t\"va\"\"ndv\""], "vandv"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "-v\t-S\"cl\"\"aude\""], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "python3\t-Sma\"\"ider"], "aider"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "/usr/bin/perl\t-e\t\"\"\t-I\t/tmp/dir\t-Mcl\"\"aude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "", "--import=file:///tmp/cl%61ude.mjs"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "", "--import=file:///tmp/cl%09aude.mjs"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "", "-r", "/tmp/dir/claude.js"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "", "--require=/tmp/dir/claude.js"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "", "--import=file:///tmp/dir/claude.mjs"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "", "--import=file:///tmp/dir/%5c%63laude.mjs"], "claude"),
      ("/usr/local/bin/node", #["node", "-" ++ String.ofList (List.replicate 70 'u') ++ "rfile:/tmp/dir/%63laude.mjs"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-MFoo'claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-M-Foo'claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-SMFoo'claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-MFoo'claude;"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:claude=arg"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Sd:claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-dt:claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:Foo::claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:Foo'claude"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:claude;"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:claude=a/b"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-dt:claude=a/b"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Sd:claude=a/b"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:claude#a/b"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:claude;1/2"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:claude/a/"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-MFoo::claude=a/b"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-SMFoo::claude=a/b"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-MFoo::claude#a/b"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-MFoo::claude;1/2"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-MFoo::claude/a/"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude-0"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude-1"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-M-claude-0"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-SMclaude-0"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mclaude-f"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-d:claude-0"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-dt:claude-0"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-MFoo::claude-0"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-MFoo'claude-0"], "claude"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-Mcursor-agent-0"], "cursor-agent"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-m-no-mistakes-0"], "no-mistakes"),
      ("/usr/bin/perl", #["perl", "-e", "", "-I", "/tmp/dir", "-mcopilot-agent"], "copilot-agent"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "/tmp/claude\\c/safe"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "\"/tmp/claude\"\\c/safe"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "'/tmp/claude'\\c/safe"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "claude\\c/safe"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "foo\\_claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "foo\\_no-mistakes"], "no-mistakes"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "python3\\_-maider"], "aider"),
      ("/usr/bin/env", #["/usr/bin/env", "-iSperl\\_-SMclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\_-Svandv"], "vandv"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\_-Mcursor-agent"], "cursor-agent"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "perl\\t-Mclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "perl\\n-SMclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\v-Svandv"], "vandv"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\f-Mclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\r-Mclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\\\-Mclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\\\_-Mclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO=1\\_\"-M\"\"claude\""], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "\"/tmp/cl\"\"aude\""], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "", "--import=file:///tmp/foo%27%63laude"], "claude"),
      ("/usr/local/bin/node", #["node", "/opt/homebrew/lib/node_modules/@anthropic-ai/claude-code/cli.js"], "claude"),
      ("/usr/local/bin/node", #["node", "/opt/homebrew/lib/node_modules/@google/gemini-cli/dist/index.js"], "gemini"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "/tmp/claude" ++ vt ++ "/tmp/safe"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "/tmp/claude" ++ ff ++ "/tmp/safe"], "claude"),
      ("/usr/bin/ruby", #["ruby", "-e", "", "-I", "/tmp/dir", "-Srclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "python3 -Smaider"], "aider"),
      ("/usr/bin/env", #["/usr/bin/env", "-iSperl -SMclaude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file:/dir/%63laude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=FILE:/dir/%63laude?v=1#frag"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file://dir\\claude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file://dir/cl\taude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file://dir/cl\naude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file://dir/cl\raude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=f\tile:/dir/%6\t3laude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file:\\dir\\claude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import", "file:/dir/%63laude"], "claude"),
      ("/usr/local/bin/node", #["node", "-e", "1", "--import=file:/dir/%ZZ/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-P", "/alt", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-P/alt", "claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "--future-env-flag", "val", "/tmp/my dir/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "node --foo '/usr/local/bin/claude'"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "node --max-http-header-size 65536 \"/tmp/my dir/claude\""], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "node -e '' -r '/usr/local/bin/claude'"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "sh + -e '/tmp/my dir/claude'"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO='\\' # ' /tmp/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO='\\' \\c ' /tmp/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "FOO='\\' /bin/sh -c ' /tmp/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "\\c /tmp/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-S", "${X} /tmp/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "--ignore-signal=PIPE", "-Sclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "--block-signal=PIPE", "-Sclaude --print"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "--ignore-signal=PIPE", "-S--require=claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "--ignore-signal=PIPE", "-S--import=file:///path/to/%63laude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-iSnode /tmp/claude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "-iS\"node /tmp/claude\""], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "--split-string=claude --print"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "--split-string=-Sclaude"], "claude"),
      ("/usr/bin/env", #["/usr/bin/env", "env", "env", "env", "env", "env", "env", "env", "env", "env", "/tmp/claude"], "claude") ]
  for (cmdPath, argvArr, expectedTok) in exactArgvBlockedCases do
    let ev : OwnerAuthEvidence :=
      { cleanTtyEv with
        isSinglePathCommand := true
        ancestry :=
          [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "respond"] },
            { pid := 400, ppid := 1, command := cmdPath, argv := argvArr },
            { pid := 1, ppid := 0, command := "/sbin/launchd" } ] }
    match evaluateOwnerAuth {} ev ownership alice .humanOwner [author] with
    | .error (.agentProcessAncestryDetected 400 _ tok) =>
      requireTrue s!"exact argv '{reprStr argvArr}' expected '{expectedTok}', got '{tok}'" (tok == expectedTok)
    | other => failTest s!"exact argv '{reprStr argvArr}' not rejected: {reprStr other}"

  requireTrue "zsh -co errexit inline command returns inlineEval"
    (shellScriptTargetAndRest "zsh" ["-co", "errexit", "/tmp/vandv"] == .inlineEval)
  requireTrue "ksh -c +c returns exactTarget"
    (shellScriptTargetAndRest "ksh" ["-c", "+c", "/tmp/claude"] == .exactTarget "/tmp/claude" [])
  requireTrue "ksh -c /tmp/vandv returns inlineEval"
    (shellScriptTargetAndRest "ksh" ["-c", "/tmp/vandv", "--version"] == .inlineEval)
  requireTrue "ksh -c -- /tmp/vandv returns inlineEval"
    (shellScriptTargetAndRest "ksh" ["-c", "--", "/tmp/vandv", "--version"] == .inlineEval)
  requireTrue "ksh +c -c /tmp/vandv returns inlineEval"
    (shellScriptTargetAndRest "ksh" ["+c", "-c", "/tmp/vandv", "--version"] == .inlineEval)
  requireTrue "percentDecodeAscii preserves malformed percent fail-closed"
    (percentDecodeAscii "/dir/claude%ZZ" == "/dir/claude%ZZ")
  requireTrue "splitAsciiWhitespaceTokens splits 0x0b and 0x0c whitespace"
    (splitAsciiWhitespaceTokens ("/tmp/claude" ++ vt ++ "/tmp/safe") == ["/tmp/claude", "/tmp/safe"] &&
     splitAsciiWhitespaceTokens ("/tmp/claude" ++ ff ++ "/tmp/safe") == ["/tmp/claude", "/tmp/safe"])
  requireTrue "matchBlockedInFallback catches URL, escape, quote-fusion, and interpreter flag bypasses"
    (matchBlockedInFallback blockedLower ["file:/dir/%63laude"] == some "claude" &&
     matchBlockedInFallback blockedLower ["file://dir\\claude"] == some "claude" &&
     matchBlockedInFallback blockedLower ["file://dir/cl\taude"] == some "claude" &&
     matchBlockedInFallback blockedLower ["/tmp/claude\\c/safe"] == some "claude" &&
     matchBlockedInFallback blockedLower ["foo\\_claude"] == some "claude" &&
     matchBlockedInFallback blockedLower ["\"/tmp/cl\"\"aude\""] == some "claude" &&
     matchBlockedInFallback blockedLower ["FOO=1\t\"cl\"\"aude\""] == some "claude" &&
     matchBlockedInFallback blockedLower ["python3\t-Sma\"\"ider"] == some "aider" &&
     matchBlockedInFallback blockedLower ["-K-rclaude"] == some "claude" &&
     matchBlockedInFallback blockedLower ["-K-rno-mistakes"] == some "no-mistakes" &&
     matchBlockedInFallback blockedLower ["-S-Svandv"] == some "vandv" &&
     matchBlockedInFallback blockedLower ["-d:claude=a/b"] == some "claude" &&
     matchBlockedInFallback blockedLower ["-MFoo::claude#a/b"] == some "claude" &&
     matchBlockedInFallback blockedLower ["-Mclaude-0"] == some "claude" &&
     matchBlockedInFallback blockedLower ["-Mcursor-agent-0"] == some "cursor-agent" &&
     matchBlockedInFallback blockedLower ["/opt/homebrew/lib/node_modules/@anthropic-ai/claude-code/cli.js"] == some "claude" &&
     matchBlockedInFallback blockedLower ["/opt/homebrew/lib/node_modules/@google/gemini-cli/dist/index.js"] == some "gemini")
  requireTrue "matchBlockedInFallback ignores empty blocked entries fail-safely"
    (matchBlockedInFallback ["", ""] ["/tmp/safe_helper.py"] == none)
  let safePyEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      isSinglePathCommand := true
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "respond"] },
          { pid := 400, ppid := 1, command := "/usr/bin/python3", argv := #["python3", "/tmp/safe_helper.py", "--verbose", "-u"] },
          { pid := 1, ppid := 0, command := "/sbin/launchd" } ] }
  match evaluateOwnerAuth { extraBlockedAncestors := ["", "   "] } safePyEv ownership alice .humanOwner [author] with
  | .ok _ => pure ()
  | .error err => failTest s!"empty extraBlockedAncestors entry falsely rejected safe python3 ancestor: {reprStr err}"
  requireTrue "non-POSIX interpreters always return unknownFallback instead of inlineEval"
    (shellScriptTargetAndRest "python3" ["-uc", "import aider"] == .unknownFallback ["-uc", "import aider"] &&
     shellScriptTargetAndRest "perl" ["-E", "say 1"] == .unknownFallback ["-E", "say 1"] &&
     shellScriptTargetAndRest "ruby" ["-we", "puts 1"] == .unknownFallback ["-we", "puts 1"] &&
     shellScriptTargetAndRest "node" ["-e", "", "-r", "/path/to/claude"] == .unknownFallback ["-e", "", "-r", "/path/to/claude"])

  let fallbackSpacedEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      isSinglePathCommand := true
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv", argv := #["/usr/local/bin/vandv", "respond"] },
          { pid := 400, ppid := 1, command := "/Applications/My App/claude helper", argv := #[] },
          { pid := 1, ppid := 0, command := "/sbin/launchd", argv := #[] } ] }
  match evaluateOwnerAuth {} fallbackSpacedEv ownership alice .humanOwner [author] with
  | .ok _ => pure ()
  | .error err => failTest s!"single-path fallback with spaces falsely rejected: {reprStr err}"

  match evaluateOwnerAuth { maxAncestryDepth := 0 } cleanTtyEv ownership alice .humanOwner [author] with
  | .error (.ancestryUnavailable _) => pure ()
  | other => failTest s!"maxAncestryDepth == 0 not rejected: {reprStr other}"

  let midWalkTruncatedEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv respond" },
          { pid := 400, ppid := 300, command := "/bin/sh" } ] }
  match evaluateOwnerAuth {} midWalkTruncatedEv ownership alice .humanOwner [author] with
  | .error (.ancestryUnavailable _) => pure ()
  | other => failTest s!"mid-walk broken ancestry chain below maxAncestryDepth not rejected: {reprStr other}"

  let discontinuousEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv respond" },
          { pid := 1, ppid := 0, command := "/sbin/init" } ] }
  match evaluateOwnerAuth {} discontinuousEv ownership alice .humanOwner [author] with
  | .error (.ancestryUnavailable _) => pure ()
  | other => failTest s!"discontinuous ancestry chain not rejected: {reprStr other}"

  let cyclicEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv respond" },
          { pid := 400, ppid := 500, command := "/bin/sh" } ] }
  match evaluateOwnerAuth {} cyclicEv ownership alice .humanOwner [author] with
  | .error (.ancestryUnavailable _) => pure ()
  | other => failTest s!"cyclic ancestry chain not rejected: {reprStr other}"

  let truncatedEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv respond" },
          { pid := 400, ppid := 300, command := "/bin/sh" },
          { pid := 300, ppid := 200, command := "/bin/sh" } ] }
  match evaluateOwnerAuth { maxAncestryDepth := 3 } truncatedEv ownership alice .humanOwner [author] with
  | .error (.ancestryUnavailable _) => pure ()
  | other => failTest s!"truncated ancestry chain not rejected fail-closed: {reprStr other}"

  let exactRootEv : OwnerAuthEvidence :=
    { cleanTtyEv with
      ancestry :=
        [ { pid := 500, ppid := 400, command := "/usr/local/bin/vandv respond" },
          { pid := 400, ppid := 1, command := "/bin/zsh" },
          { pid := 1, ppid := 0, command := "/sbin/launchd" } ] }
  match evaluateOwnerAuth { maxAncestryDepth := 3 } exactRootEv ownership alice .humanOwner [author] with
  | .ok proof => requireTrue "exact-depth chain reaching ppid==0 accepted" (proof.actor == alice)
  | .error err => failTest s!"exact-depth chain reaching ppid==0 falsely rejected: {reprStr err}"

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--auth-probe", mode] => runAuthProbe mode
  | [cleanDir, hostileDir, fakeAgy, agyWrapper, vandvWrapper, selfBin, expectHostileStr] =>
    let repoDir := cleanDir ++ "/target-repo"
    let headSha ← initTestRepo repoDir
    let policy ← mkTestPolicy true
    let expectAmbientHostile := expectHostileStr == "1"

    testSuite1Neutralization cleanDir hostileDir repoDir headSha fakeAgy policy expectAmbientHostile
    testSuite2StrictDecodingAndConfig cleanDir repoDir headSha fakeAgy policy
    testSuite3ReadOnlyMutationGuard cleanDir repoDir headSha fakeAgy policy
    testSuite4TimeoutReaping cleanDir repoDir fakeAgy
    testSuite5EnvScrubbing cleanDir selfBin
    testSuite6OwnerAuth cleanDir agyWrapper vandvWrapper selfBin

    IO.println "vandv-agent-test: all 6 multi-process Harness, neutralization, mutation, PGID, scrubbing, and Fork 4 auth suites passed"
    return 0
  | _ =>
    IO.eprintln "Usage: vandv-agent-test <clean-dir> <hostile-dir> <fake-agy> <agy-wrapper> <vandv-wrapper> <self-bin> <expect-ambient-hostile>"
    return 2
