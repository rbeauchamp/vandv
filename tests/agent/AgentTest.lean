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
    match ← procInfo gcNat.toUInt32 with
    | .error .notFound => pure ()
    | other => failTest s!"grandchild pid {gcNat} still alive after PGID killpg: {reprStr other}"
  let lastPwd := trimStr (← IO.FS.readFile (System.FilePath.mk (recDir ++ "/last.pwd")))
  requireTrue "isolated cwd removed after timeout" (!(← fileExistsPath lastPwd))

def testSuite5EnvScrubbing (cleanDir : String) : IO Unit := do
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
    (shellScriptTargetAndRest "sh" ["-c", "/tmp/vandv", "--version"] == none)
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
    (shellScriptTargetAndRest "sh" ["-euo", "pipefail", "-c", "/tmp/vandv", "--version"] == none)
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
    (shellScriptTargetAndRest "sh" ["-oc", "pipefail", "/tmp/vandv", "--version"] == none)
  match evaluateOwnerAuth {} linuxOcInlineEv ownership alice .humanOwner [author] with
  | .ok _ => pure ()
  | .error err => failTest s!"Linux sh -oc pipefail inline command falsely rejected: {reprStr err}"

  requireTrue "shellScriptTargetAndRest fails closed when -oo lacks enough option-name args"
    (shellScriptTargetAndRest "sh" ["-oo", "pipefail"] == none)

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
      ("node --trace-warnings /usr/local/bin/agy", "agy") ]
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
    testSuite5EnvScrubbing cleanDir
    testSuite6OwnerAuth cleanDir agyWrapper vandvWrapper selfBin

    IO.println "vandv-agent-test: all 6 multi-process Harness, neutralization, mutation, PGID, scrubbing, and Fork 4 auth suites passed"
    return 0
  | _ =>
    IO.eprintln "Usage: vandv-agent-test <clean-dir> <hostile-dir> <fake-agy> <agy-wrapper> <vandv-wrapper> <self-bin> <expect-ambient-hostile>"
    return 2
