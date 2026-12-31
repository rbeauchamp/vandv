module

import VandVCore
import VandVShell.Posix
import VandVShell.Host
import VandVShell.GitHub

open VandVShell.Host
open VandVShell.GitHub

def failTest {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"ForgeTest FAILED: {msg}")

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

def mkSha (hexChar : Char) : IO VandVCore.CommitSha := do
  let raw := String.ofList (List.replicate 40 hexChar)
  expectOk s!"mkSha {hexChar}" (VandVCore.CommitSha.parse raw)

def mkPolicy
    (noCi : Bool := false)
    (prBaseOverride : Option String := none)
    (prPublishIntent : Bool := true)
    (prMinimalAppendix : Bool := false)
    (prTemplatePath : Option String := none) : IO VandVCore.TrustedPolicySnapshot := do
  let repo ← expectOk "repo" (VandVCore.RepoId.parse "example-org/example-repo")
  let sha ← mkSha 'a'
  let digest ← expectOk "digest" (VandVCore.PolicyDigest.parse "sha256:11223344556677889900aabbccddeeff")
  expectOk "mkPolicy"
    (VandVCore.TrustedPolicySnapshot.construct
      true
      repo
      "main"
      sha
      digest
      false
      ⟨none, none, none, none⟩
      .allow
      .park
      { enabled := false, allowPaths := [], requireReason := false }
      .allow
      false
      3
      3
      []
      []
      false
      prTemplatePath
      prBaseOverride
      prPublishIntent
      prMinimalAppendix
      []
      noCi
      false
      .rebase
      { review := 0, verify := 3, lint := 3, document := 3 }
      3)

def readCounter (stateDir name : String) : IO Nat := do
  let path := System.FilePath.mk (stateDir ++ "/count_" ++ name)
  try
    let raw ← IO.FS.readFile path
    return (VandVCore.trimStr raw).toNat?.getD 0
  catch _ =>
    return 0

def mkStateDir (base label : String) : IO String := do
  let dir := base ++ "/" ++ label
  let _ ← expectOk s!"mkdir {label}" (← VandVShell.Posix.mkdir0700 dir false)
  return dir

def writeText (path content : String) : IO Unit :=
  IO.FS.writeFile (System.FilePath.mk path) content

def mkCfg (fakeGh stateDir : String) (timeoutMs : UInt64 := 10000) (retries : Nat := 2)
    (forkOwner : Option String := none) : GitHubConfig :=
  { ghExecutable := some fakeGh
    host := "github.com"
    repoSlug := "example-org/example-repo"
    forkOwner := forkOwner
    draft := false
    workDir := stateDir
    tempDir := none
    commandTimeoutMs := timeoutMs
    killGraceMs := 200
    maxTransientRetries := retries
    retryDelayMs := 1
    extraEnv :=
      [ ("FAKE_GH_STATE_DIR", stateDir),
        ("LD_PRELOAD", "/nonexistent/evil-preload.so"),
        ("DYLD_INSERT_LIBRARIES", "/nonexistent/evil-insert.dylib"),
        ("GH_DEBUG", "api"),
        ("DEBUG", "1"),
        ("GIT_DIR", "/nonexistent/evil-git") ] }

def noSleep : Nat → IO Unit := fun _ => pure ()

def testScenario1BranchLookupAndEnv (base fakeGh : String) : IO Unit := do
  let envFiltered :=
    filterGhEnvPairs
      [ ("PATH", "/usr/bin:/bin"),
        ("GH_TOKEN", "tok-keep"),
        ("GITHUB_TOKEN", "tok-keep-2"),
        ("GH_HOST", "github.com"),
        ("GH_CONFIG_DIR", "/tmp/gh-cfg"),
        ("LD_PRELOAD", "/evil.so"),
        ("LD_LIBRARY_PATH", "/evil"),
        ("DYLD_INSERT_LIBRARIES", "/evil.dylib"),
        ("DYLD_FRAMEWORK_PATH", "/evil"),
        ("GH_DEBUG", "api"),
        ("DEBUG", "1"),
        ("GIT_DIR", "/evil/.git"),
        ("GIT_WORK_TREE", "/evil"),
        ("UNRELATED_SECRET", "drop-me") ]
      [ ("FAKE_GH_STATE_DIR", "/tmp/state"),
        ("LD_AUDIT", "/evil-audit.so"),
        ("DYLD_LIBRARY_PATH", "/evil-dyld") ]
  requireTrue "env preserves GH_TOKEN" (envFiltered.contains "GH_TOKEN=tok-keep")
  requireTrue "env preserves GITHUB_TOKEN" (envFiltered.contains "GITHUB_TOKEN=tok-keep-2")
  requireTrue "env preserves GH_HOST" (envFiltered.contains "GH_HOST=github.com")
  requireTrue "env preserves GH_CONFIG_DIR" (envFiltered.contains "GH_CONFIG_DIR=/tmp/gh-cfg")
  requireTrue "env preserves FAKE_GH_STATE_DIR" (envFiltered.contains "FAKE_GH_STATE_DIR=/tmp/state")
  requireTrue "env sets GH_PROMPT_DISABLED=1" (envFiltered.contains "GH_PROMPT_DISABLED=1")
  requireTrue "env scrubs LD_*" (!envFiltered.any (fun e => e.startsWith "LD_"))
  requireTrue "env scrubs DYLD_*" (!envFiltered.any (fun e => e.startsWith "DYLD_"))
  requireTrue "env scrubs GH_DEBUG" (!envFiltered.any (fun e => e.startsWith "GH_DEBUG="))
  requireTrue "env scrubs DEBUG" (!envFiltered.any (fun e => e.startsWith "DEBUG="))
  requireTrue "env scrubs GIT_DIR" (!envFiltered.any (fun e => e.startsWith "GIT_DIR="))
  requireTrue "env scrubs UNRELATED_SECRET" (!envFiltered.any (fun e => e.startsWith "UNRELATED_SECRET="))

  let stateDir ← mkStateDir base "s1-branch-lookup"
  let prListJson := VandVCore.renderJson (.arr [
    .obj [
      ("number", VandVCore.JsonValue.ofNat 42),
      ("url", .str "https://github.com/example-org/example-repo/pull/42"),
      ("baseRefName", .str "release/v2"),
      ("headRefName", .str "feat/alpha"),
      ("headRepositoryOwner", .obj [("login", .str "example-org")])
    ]
  ])
  writeText (stateDir ++ "/pr_list.json") prListJson
  let host := mkHost (mkCfg fakeGh stateDir) noSleep
  let _ ← expectOk "s1 checkAvailable ok" (← host.checkAvailable)
  let branch ← expectOk "s1 branch" (VandVCore.BranchRef.parse "feat/alpha" "main")
  let found? ← expectOk "s1 findPullRequestByBranch" (← host.findPullRequestByBranch branch)
  let found ← match found? with
    | some p => pure p
    | none => failTest "s1 expected existing PR #42"
  requireTrue "s1 prRef matches URL"
    (found.prRef.value == "https://github.com/example-org/example-repo/pull/42")
  requireTrue "s1 branch matches" (found.branch == "feat/alpha")
  requireTrue "s1 liveBaseBranch differs from static config" (found.liveBaseBranch == "release/v2")
  let policy ← mkPolicy (prBaseOverride := some "develop")
  requireTrue "s1 live forge base outranks static pr.base_branch and default"
    (VandVShell.Host.resolveEffectiveBaseBranch policy (some found) == "release/v2")
  requireTrue "s1 fallback uses pr.base_branch when no PR exists"
    (VandVShell.Host.resolveEffectiveBaseBranch policy none == "develop")
  let envLog ← IO.FS.readFile (System.FilePath.mk (stateDir ++ "/env.log"))
  requireTrue "s1 fake-gh observed preserved GH_TOKEN" (containsSubstr envLog "GH_TOKEN=fake-gh-auth-ok")

  writeText (stateDir ++ "/auth_fail") "HTTP 401 Unauthorized: token expired"
  let authErr ← expectErr "s1 checkAvailable fails when unauthenticated" (← host.checkAvailable)
  match authErr with
  | .unavailable _ => pure ()
  | other => failTest s!"s1 expected unavailable error, got {reprStr other}"

  let stateFork ← mkStateDir base "s1-fork-lookup"
  let forkListJson := VandVCore.renderJson (.arr [
    .obj [
      ("number", VandVCore.JsonValue.ofNat 50),
      ("url", .str "https://github.com/example-org/example-repo/pull/50"),
      ("baseRefName", .str "main"),
      ("headRefName", .str "feat/alpha"),
      ("headRepositoryOwner", .obj [("login", .str "other-fork")])
    ],
    .obj [
      ("number", VandVCore.JsonValue.ofNat 51),
      ("url", .str "https://github.com/example-org/example-repo/pull/51"),
      ("baseRefName", .str "release/v3"),
      ("headRefName", .str "feat/alpha"),
      ("headRepositoryOwner", .obj [("login", .str "fork-user")])
    ]
  ])
  writeText (stateFork ++ "/pr_list.json") forkListJson
  let forkHost := mkHost (mkCfg fakeGh stateFork (forkOwner := some "fork-user")) noSleep
  let forkFound? ← expectOk "s1 fork findPR" (← forkHost.findPullRequestByBranch branch)
  match forkFound? with
  | some p =>
    requireTrue "s1 fork selected PR #51"
      (p.prRef.value == "https://github.com/example-org/example-repo/pull/51" && p.liveBaseBranch == "release/v3")
  | none => failTest "s1 fork expected PR #51"

  let stateDup ← mkStateDir base "s1-dup-prs"
  let dupJson := VandVCore.renderJson (.arr [
    .obj [
      ("number", VandVCore.JsonValue.ofNat 61),
      ("url", .str "https://github.com/example-org/example-repo/pull/61"),
      ("baseRefName", .str "main"),
      ("headRefName", .str "feat/alpha"),
      ("headRepositoryOwner", .obj [("login", .str "example-org")])
    ],
    .obj [
      ("number", VandVCore.JsonValue.ofNat 62),
      ("url", .str "https://github.com/example-org/example-repo/pull/62"),
      ("baseRefName", .str "release/v2"),
      ("headRefName", .str "feat/alpha"),
      ("headRepositoryOwner", .obj [("login", .str "example-org")])
    ]
  ])
  writeText (stateDup ++ "/pr_list.json") dupJson
  let dupHost := mkHost (mkCfg fakeGh stateDup) noSleep
  let dupErr ← expectErr "s1 ambiguous duplicate PRs rejected" (← dupHost.findPullRequestByBranch branch)
  match dupErr with
  | .decodeError (.schemaViolation "forge_pr_lookup" _) => pure ()
  | other => failTest s!"s1 expected forge_pr_lookup schemaViolation, got {reprStr other}"

  let stateForeignFork ← mkStateDir base "s1-foreign-fork-ignored"
  let foreignForkOnlyJson := VandVCore.renderJson (.arr [
    .obj [
      ("number", VandVCore.JsonValue.ofNat 65),
      ("url", .str "https://github.com/example-org/example-repo/pull/65"),
      ("baseRefName", .str "main"),
      ("headRefName", .str "feat/alpha"),
      ("headRepositoryOwner", .obj [("login", .str "external-attacker")])
    ]
  ])
  writeText (stateForeignFork ++ "/pr_list.json") foreignForkOnlyJson
  let sameRepoHost := mkHost (mkCfg fakeGh stateForeignFork) noSleep
  let foreignOnlyFound? ← expectOk "s1 same-repo lookup ignores external fork PR"
    (← sameRepoHost.findPullRequestByBranch branch)
  requireTrue "s1 external fork PR ignored when forkOwner=none" foreignOnlyFound?.isNone

  let mixedForkJson := VandVCore.renderJson (.arr [
    .obj [
      ("number", VandVCore.JsonValue.ofNat 65),
      ("url", .str "https://github.com/example-org/example-repo/pull/65"),
      ("baseRefName", .str "main"),
      ("headRefName", .str "feat/alpha"),
      ("headRepositoryOwner", .obj [("login", .str "external-attacker")])
    ],
    .obj [
      ("number", VandVCore.JsonValue.ofNat 66),
      ("url", .str "https://github.com/example-org/example-repo/pull/66"),
      ("baseRefName", .str "release/v4"),
      ("headRefName", .str "feat/alpha"),
      ("headRepositoryOwner", .obj [("login", .str "example-org")])
    ]
  ])
  writeText (stateForeignFork ++ "/pr_list.json") mixedForkJson
  let ownFound? ← expectOk "s1 same-repo lookup picks own PR over external fork PR"
    (← sameRepoHost.findPullRequestByBranch branch)
  match ownFound? with
  | some p =>
    requireTrue "s1 selected own PR #66"
      (p.prRef.value == "https://github.com/example-org/example-repo/pull/66" && p.liveBaseBranch == "release/v4")
  | none => failTest "s1 expected own PR #66"

  let missingOwnerJson := VandVCore.renderJson (.arr [
    .obj [
      ("number", VandVCore.JsonValue.ofNat 67),
      ("url", .str "https://github.com/example-org/example-repo/pull/67"),
      ("baseRefName", .str "main"),
      ("headRefName", .str "feat/alpha")
    ]
  ])
  writeText (stateForeignFork ++ "/pr_list.json") missingOwnerJson
  let missingOwnerErr ← expectErr "s1 missing headRepositoryOwner fails closed"
    (← sameRepoHost.findPullRequestByBranch branch)
  match missingOwnerErr with
  | .decodeError (.schemaViolation "gh_pr_list.headRepositoryOwner" _) => pure ()
  | other => failTest s!"s1 expected headRepositoryOwner schemaViolation, got {reprStr other}"

  let shadowDir1 ← mkStateDir base "s1-path-nonexec"
  let shadowDir2 ← mkStateDir base "s1-path-exec"
  let nonExecGh := shadowDir1 ++ "/gh"
  let fdNonExec ← expectOk "s1 create non-exec gh" (← VandVShell.Posix.openFile0600 nonExecGh true false)
  let _ ← expectOk "s1 close non-exec gh" (← VandVShell.Posix.closeFd fdNonExec)
  writeText nonExecGh "#!/bin/sh\nexit 0\n"
  let linkOut ← IO.Process.output { cmd := "ln", args := #["-s", fakeGh, shadowDir2 ++ "/gh"] }
  requireTrue "s1 symlink real fake-gh" (linkOut.exitCode == 0)
  let searched? ← searchPathForExe "gh" (shadowDir1 ++ ":" ++ shadowDir2)
  requireTrue "s1 non-exec gh skipped in favor of exec symlink on PATH"
    (searched? == some (shadowDir2 ++ "/gh"))
  let nonExecRes ← resolveGhExecutable (some nonExecGh)
  let _ ← expectErr "s1 configured non-exec gh refused" nonExecRes
  let relResolved ← expectOk "s1 relative path with slash resolves against currentDir"
    (← resolveGhExecutable (some "./tests/forge/fake-gh.sh"))
  requireTrue "s1 relative resolved path ends with fake-gh.sh"
    (relResolved.startsWith "/" && relResolved.endsWith "/tests/forge/fake-gh.sh")

  requireTrue "s1 trimTrailingSlashes empty stays empty" (trimTrailingSlashes "" == "")
  requireTrue "s1 trimTrailingSlashes root stays root" (trimTrailingSlashes "/" == "/" && trimTrailingSlashes "///" == "/")
  requireTrue "s1 trimTrailingSlashes strips trailing slashes" (trimTrailingSlashes "/tmp///" == "/tmp")
  let fbEmpty ← expectOk "s1 empty ambient TMPDIR falls back to /tmp" (resolveScratchBase none (some ""))
  requireTrue "s1 fallback is /tmp for empty TMPDIR" (fbEmpty == "/tmp")
  let fbSpaces ← expectOk "s1 whitespace ambient TMPDIR falls back to /tmp" (resolveScratchBase none (some "   "))
  requireTrue "s1 fallback is /tmp for whitespace TMPDIR" (fbSpaces == "/tmp")
  let fbRel ← expectOk "s1 relative ambient TMPDIR falls back to /tmp" (resolveScratchBase none (some "rel/tmp"))
  requireTrue "s1 fallback is /tmp for relative TMPDIR" (fbRel == "/tmp")
  for badTemp in ["", "   ", "relative/tmp", "/"] do
    let badErr ← expectErr s!"s1 createPrivateScratchDir rejects invalid tempDir '{badTemp}'"
      (← createPrivateScratchDir (some badTemp))
    match badErr with
    | .unavailable _ => pure ()
    | other => failTest s!"s1 expected unavailable for bad tempDir '{badTemp}', got {reprStr other}"

def writePrFixtureWithState (stateDir : String) (num : Nat) (state headBranch baseBranch headOid title body : String) : IO Unit := do
  let prJson := VandVCore.renderJson (.obj [
    ("number", VandVCore.JsonValue.ofNat num),
    ("url", .str s!"https://github.com/example-org/example-repo/pull/{num}"),
    ("state", .str state),
    ("headRefName", .str headBranch),
    ("baseRefName", .str baseBranch),
    ("headRefOid", .str headOid),
    ("title", .str title),
    ("body", .str body)
  ])
  writeText (stateDir ++ s!"/pr_{num}.json") prJson

def writePrFixture (stateDir : String) (num : Nat) (headBranch baseBranch headOid title body : String) : IO Unit :=
  writePrFixtureWithState stateDir num "OPEN" headBranch baseBranch headOid title body

def testScenario2PrePushAttestation (base fakeGh : String) : IO Unit := do
  let runId ← expectOk "s2 runId" (VandVCore.RunId.parse "run-local-20261225")
  let prRef ← expectOk "s2 prRef"
    (VandVCore.PullRequestRef.parse "https://github.com/example-org/example-repo/pull/42")
  let existingPr : VandVCore.ForgePRInfo :=
    { prRef := prRef, branch := "feat/alpha", liveBaseBranch := "main" }
  let oldSha ← mkSha '1'
  let newSha ← mkSha '2'
  let digest ← expectOk "s2 digest" (VandVCore.PolicyDigest.parse "sha256:abcdef0123456789")

  let stateFail ← mkStateDir base "s2-attest-patch-fail"
  writePrFixture stateFail 42 "feat/alpha" "main" oldSha.value "feat: alpha" "Author summary.\n\nCloses #17."
  writeText (stateFail ++ "/patch_fail") "HTTP 403 Forbidden: token lacks pull-request write"
  let hostFail := mkHost (mkCfg fakeGh stateFail) noSleep
  let pushCount1 ← IO.mkRef (0 : Nat)
  let res1 ← publishWithPrePushAttestation hostFail (some existingPr) runId newSha digest
    (fun _ => do
      pushCount1.modify (· + 1)
      return .ok "pushed")
  let err1 ← expectErr "s2a attestation write failure must abort" res1
  match err1 with
  | .attestationFailed _ => pure ()
  | other => failTest s!"s2a expected attestationFailed, got {reprStr other}"
  requireTrue "s2a push callback invocation count == 0" ((← pushCount1.get) == 0)

  let stateStale ← mkStateDir base "s2-attest-stale-verify"
  writePrFixture stateStale 42 "feat/alpha" "main" oldSha.value "feat: alpha" "Author summary.\n\nCloses #17."
  writeText (stateStale ++ "/patch_ignore_write") "1"
  let hostStale := mkHost (mkCfg fakeGh stateStale) noSleep
  let pushCount2 ← IO.mkRef (0 : Nat)
  let res2 ← publishWithPrePushAttestation hostStale (some existingPr) runId newSha digest
    (fun _ => do
      pushCount2.modify (· + 1)
      return .ok "pushed")
  let err2 ← expectErr "s2b stale verify after write must abort before push" res2
  match err2 with
  | .attestationFailed _ => pure ()
  | other => failTest s!"s2b expected attestationFailed, got {reprStr other}"
  requireTrue "s2b push callback invocation count == 0" ((← pushCount2.get) == 0)

  let statePersistFail ← mkStateDir base "s2-attest-persist-fail"
  writePrFixture statePersistFail 42 "feat/alpha" "main" oldSha.value "feat: alpha" "Author summary.\n\nCloses #17."
  let hostPersistFail := mkHost (mkCfg fakeGh statePersistFail) noSleep
  let pushCount3 ← IO.mkRef (0 : Nat)
  let res3 ← publishWithPrePushAttestation hostPersistFail (some existingPr) runId newSha digest
    (fun _ => do
      pushCount3.modify (· + 1)
      return .ok "pushed")
    (fun _ _ => pure (.error (.pushFailed "simulated journal fsync failure")))
  let _ ← expectErr "s2c persist failure must abort before push" res3
  requireTrue "s2c push callback invocation count == 0" ((← pushCount3.get) == 0)

  let stateOk ← mkStateDir base "s2-attest-ok"
  writePrFixture stateOk 42 "feat/alpha" "main" oldSha.value "feat: alpha" "Author summary.\n\nCloses #17."
  let hostOk := mkHost (mkCfg fakeGh stateOk) noSleep
  let pushCount4 ← IO.mkRef (0 : Nat)
  let (att?, pushedVal) ← expectOk "s2d happy pre-push attestation"
    (← publishWithPrePushAttestation hostOk (some existingPr) runId newSha digest
      (fun sha => do
        pushCount4.modify (· + 1)
        return .ok sha.value))
  requireTrue "s2d push callback ran exactly once" ((← pushCount4.get) == 1)
  requireTrue "s2d push received proposedHead" (pushedVal == newSha.value)
  requireTrue "s2d returned PrePushAttestation" (att?.isSome)
  let liveAfter ← expectOk "s2d live PR after attestation" (← hostOk.getLivePullRequest prRef)
  requireTrue "s2d preserved author text" (containsSubstr liveAfter.body "Author summary.")
  requireTrue "s2d preserved Closes #17." (containsSubstr liveAfter.body "Closes #17.")
  let verifiedAtt ← expectOk "s2d verifyPrePushAttestation"
    (← verifyPrePushAttestation hostOk prRef newSha (some digest))
  requireTrue "s2d verified headSha" (verifiedAtt.headSha == newSha && verifiedAtt.policyDigest == digest)

  let pushCount5 ← IO.mkRef (0 : Nat)
  let (attNone, pushedVal5) ← expectOk "s2e new branch without existing PR"
    (← publishWithPrePushAttestation hostOk none runId newSha digest
      (fun sha => do
        pushCount5.modify (· + 1)
        return .ok sha.value))
  requireTrue "s2e push callback ran once" ((← pushCount5.get) == 1 && pushedVal5 == newSha.value)
  requireTrue "s2e no attestation written for new branch" (attNone.isNone)

  for closedState in ["CLOSED", "MERGED"] do
    let stateClosed ← mkStateDir base ("s2-attest-" ++ VandVCore.asciiLower closedState)
    writePrFixtureWithState stateClosed 42 closedState "feat/alpha" "main" oldSha.value "feat: alpha" "Body."
    let hostClosed := mkHost (mkCfg fakeGh stateClosed) noSleep
    let pushCountClosed ← IO.mkRef (0 : Nat)
    let closedErr ← expectErr s!"s2f attestation refused on {closedState} PR"
      (← publishWithPrePushAttestation hostClosed (some existingPr) runId newSha digest
        (fun _ => do
          pushCountClosed.modify (· + 1)
          return .ok "pushed"))
    match closedErr with
    | .attestationFailed _ => pure ()
    | other => failTest s!"s2f expected attestationFailed on {closedState}, got {reprStr other}"
    requireTrue s!"s2f zero patches on {closedState} PR" ((← readCounter stateClosed "api_patch") == 0)
    requireTrue s!"s2f zero pushes on {closedState} PR" ((← pushCountClosed.get) == 0)

  let existingAppWithTrailingFence :=
    "Summary.\n\n" ++
    appendixStartMarker ++ "\n" ++
    renderAttestationMarker oldSha digest ++ "\n" ++
    appendixEndMarker ++ "\n\nNotes:\n```sh\necho unclosed"
  for (label, unclosedBody) in
      [ ("backtick", "Notes:\n```sh\necho hi"),
        ("tilde", "Notes:\n~~~sh\necho hi"),
        ("after-appendix", existingAppWithTrailingFence) ] do
    let pureErr ← expectErr s!"s2g stampPrePushAttestationBody rejects unclosed {label} fence"
      (stampPrePushAttestationBody unclosedBody newSha digest)
    match pureErr with
    | .attestationFailed _ => pure ()
    | other => failTest s!"s2g expected attestationFailed on {label}, got {reprStr other}"
    let stateFence ← mkStateDir base ("s2-attest-unclosed-" ++ label)
    writePrFixture stateFence 42 "feat/alpha" "main" oldSha.value "feat: alpha" unclosedBody
    let hostFence := mkHost (mkCfg fakeGh stateFence) noSleep
    let pushCountFence ← IO.mkRef (0 : Nat)
    let fenceErr ← expectErr s!"s2g publishWithPrePushAttestation refuses unclosed {label} fence PR"
      (← publishWithPrePushAttestation hostFence (some existingPr) runId newSha digest
        (fun _ => do
          pushCountFence.modify (· + 1)
          return .ok "pushed"))
    match fenceErr with
    | .attestationFailed _ => pure ()
    | other => failTest s!"s2g expected attestationFailed on live {label}, got {reprStr other}"
    requireTrue s!"s2g zero patches on unclosed {label} fence PR"
      ((← readCounter stateFence "api_patch") == 0)
    requireTrue s!"s2g zero pushes on unclosed {label} fence PR" ((← pushCountFence.get) == 0)

  let stateClosedFence ← mkStateDir base "s2-attest-closed-fence-ok"
  writePrFixture stateClosedFence 42 "feat/alpha" "main" oldSha.value "feat: alpha"
    "Notes:\n```sh\necho hi\n```\n\nCloses #17."
  let hostClosedFence := mkHost (mkCfg fakeGh stateClosedFence) noSleep
  let pushCountClosedFence ← IO.mkRef (0 : Nat)
  let (attClosedFence?, _) ← expectOk "s2h properly closed code fence stamps and verifies cleanly"
    (← publishWithPrePushAttestation hostClosedFence (some existingPr) runId newSha digest
      (fun sha => do
        pushCountClosedFence.modify (· + 1)
        return .ok sha.value))
  requireTrue "s2h stamped and pushed once for closed fence PR"
    (attClosedFence?.isSome && (← pushCountClosedFence.get) == 1)

def testScenario3Reconciliation (base fakeGh : String) : IO Unit := do
  let prRef ← expectOk "s3 prRef"
    (VandVCore.PullRequestRef.parse "https://github.com/example-org/example-repo/pull/42")
  let shaA ← mkSha 'a'
  let shaB ← mkSha 'b'
  let digest1 ← expectOk "s3 digest1" (VandVCore.PolicyDigest.parse "sha256:1111111111111111")
  let digest2 ← expectOk "s3 digest2" (VandVCore.PolicyDigest.parse "sha256:2222222222222222")
  let stateDir ← mkStateDir base "s3-reconcile"
  let host := mkHost (mkCfg fakeGh stateDir) noSleep

  let goodBody :=
    "Summary of change.\n\n" ++
    appendixStartMarker ++ "\n" ++
    renderAttestationMarker shaB digest1 ++ "\n" ++
    appendixEndMarker ++ "\n\n## Issues\n\nCloses #17.\n\nCloses #23."
  writePrFixture stateDir 42 "feat/alpha" "release/v2" shaB.value "feat: alpha" goodBody
  let exp : ReconcileExpectation :=
    { prRef := prRef
      expectedHeadSha := shaB
      expectedPolicyDigest := some digest1
      requiredClosingRefs := ["17", "example-org/example-repo#23"]
      repoSlug := "example-org/example-repo" }
  let goodReport ← expectOk "s3a valid live PR reconciles" (← reconcilePullRequest host exp)
  requireTrue "s3a report isMatch" goodReport.isMatch
  requireTrue "s3a toObservedExternalFact matches"
    (goodReport.toObservedExternalFact ==
      .pullRequestObserved prRef "release/v2" shaB true true)

  writePrFixture stateDir 42 "feat/alpha" "release/v2" shaA.value "feat: alpha" goodBody
  let staleErr ← expectErr "s3b stale headSha caught" (← reconcilePullRequest host exp)
  match staleErr with
  | .reconciliationMismatch rep =>
    requireTrue "s3b headShaMatches is false" (!rep.headShaMatches)
    requireTrue "s3b attestationMatchesHead still true" rep.attestationMatchesHead
    requireTrue "s3b closingRefsVerified still true" rep.closingRefsVerified
  | other => failTest s!"s3b expected reconciliationMismatch, got {reprStr other}"

  let noAttestBody := "Summary.\n\n## Issues\n\nCloses #17.\n\nCloses #23."
  writePrFixture stateDir 42 "feat/alpha" "release/v2" shaB.value "feat: alpha" noAttestBody
  let noAttestErr ← expectErr "s3c missing attestation caught" (← reconcilePullRequest host exp)
  match noAttestErr with
  | .reconciliationMismatch rep =>
    requireTrue "s3c headShaMatches true" rep.headShaMatches
    requireTrue "s3c attestationMatchesHead false" (!rep.attestationMatchesHead)
  | other => failTest s!"s3c expected reconciliationMismatch, got {reprStr other}"

  let wrongAttestBody :=
    "Summary.\n\n" ++
    appendixStartMarker ++ "\n" ++
    renderAttestationMarker shaA digest2 ++ "\n" ++
    appendixEndMarker ++ "\n\n## Issues\n\nCloses #17.\n\nCloses #23."
  writePrFixture stateDir 42 "feat/alpha" "release/v2" shaB.value "feat: alpha" wrongAttestBody
  let wrongAttestErr ← expectErr "s3d mismatched attestation caught" (← reconcilePullRequest host exp)
  match wrongAttestErr with
  | .reconciliationMismatch rep =>
    requireTrue "s3d headShaMatches true" rep.headShaMatches
    requireTrue "s3d attestationMatchesHead false" (!rep.attestationMatchesHead)
  | other => failTest s!"s3d expected reconciliationMismatch, got {reprStr other}"

  let commaJoinedBody :=
    "Summary.\n\n" ++
    appendixStartMarker ++ "\n" ++
    renderAttestationMarker shaB digest1 ++ "\n" ++
    appendixEndMarker ++ "\n\n## Issues\n\nCloses #17, #23.\n\n```md\nCloses #17.\n```\n\n<!-- Closes #23. -->"
  writePrFixture stateDir 42 "feat/alpha" "release/v2" shaB.value "feat: alpha" commaJoinedBody
  let commaErr ← expectErr "s3e comma-joined and fenced/commented Closes lines rejected"
    (← reconcilePullRequest host exp)
  match commaErr with
  | .reconciliationMismatch rep =>
    requireTrue "s3e closingRefsVerified false" (!rep.closingRefsVerified)
    requireTrue "s3e both #17 and #23 reported missing"
      (rep.missingClosingRefs == ["#17", "#23"])
  | other => failTest s!"s3e expected reconciliationMismatch, got {reprStr other}"

  let noHashBody :=
    "Summary.\n\n" ++
    appendixStartMarker ++ "\n" ++
    renderAttestationMarker shaB digest1 ++ "\n" ++
    appendixEndMarker ++ "\n\n## Issues\n\nCloses 17.\n\nCloses #23."
  writePrFixture stateDir 42 "feat/alpha" "release/v2" shaB.value "feat: alpha" noHashBody
  let noHashErr ← expectErr "s3f Closes 17. without # rejected by reconciliation"
    (← reconcilePullRequest host exp)
  match noHashErr with
  | .reconciliationMismatch rep =>
    requireTrue "s3f closingRefsVerified false" (!rep.closingRefsVerified)
    requireTrue "s3f #17 reported missing while #23 present"
      (rep.missingClosingRefs == ["#17"])
  | other => failTest s!"s3f expected reconciliationMismatch, got {reprStr other}"

  for closedState in ["CLOSED", "MERGED"] do
    writePrFixtureWithState stateDir 42 closedState "feat/alpha" "release/v2" shaB.value "feat: alpha" goodBody
    let closedObs ← expectOk s!"s3g observe {closedState} PR" (← observePullRequest host exp)
    requireTrue s!"s3g {closedState} report isMatch == false" (!closedObs.isMatch)
    requireTrue s!"s3g {closedState} toObservedExternalFact does not certify match"
      (closedObs.toObservedExternalFact ==
        .pullRequestObserved prRef "release/v2" shaB false false)
    let closedRecErr ← expectErr s!"s3g reconcilePullRequest rejects {closedState} PR"
      (← reconcilePullRequest host exp)
    match closedRecErr with
    | .reconciliationMismatch rep =>
      requireTrue s!"s3g {closedState} failureReasons non-empty" (!rep.failureReasons.isEmpty)
    | other => failTest s!"s3g expected reconciliationMismatch on {closedState}, got {reprStr other}"

def mkGraphQLRollupJson (nodes : List VandVCore.JsonValue) (hasNext : Bool := false)
    (endCursor : String := "") : String :=
  VandVCore.renderJson (.obj [
    ("data", .obj [
      ("repository", .obj [
        ("object", .obj [
          ("statusCheckRollup", .obj [
            ("contexts", .obj [
              ("nodes", .arr nodes),
              ("pageInfo", .obj [
                ("hasNextPage", .bool hasNext),
                ("endCursor", .str endCursor)
              ])
            ])
          ])
        ])
      ])
    ])
  ])

def mkGraphQLNullRollupJson : String :=
  VandVCore.renderJson (.obj [
    ("data", .obj [
      ("repository", .obj [
        ("object", .obj [
          ("statusCheckRollup", .null)
        ])
      ])
    ])
  ])

def mkCheckRunNode (name status : String) (conclusion? : Option String) (appSlug? : Option String) :
    VandVCore.JsonValue :=
  let concVal : VandVCore.JsonValue := match conclusion? with | some c => .str c | none => .null
  let suiteVal : VandVCore.JsonValue :=
    match appSlug? with
    | none => .null
    | some slug => .obj [("app", .obj [("slug", .str slug)])]
  .obj [
    ("__typename", .str "CheckRun"),
    ("name", .str name),
    ("status", .str status),
    ("conclusion", concVal),
    ("checkSuite", suiteVal)
  ]

def mkStatusContextNode (ctx state : String) : VandVCore.JsonValue :=
  .obj [
    ("__typename", .str "StatusContext"),
    ("context", .str ctx),
    ("state", .str state)
  ]

def testScenario4CIPolling (base fakeGh : String) : IO Unit := do
  let prRef ← expectOk "s4 prRef"
    (VandVCore.PullRequestRef.parse "https://github.com/example-org/example-repo/pull/42")
  let shaA ← mkSha 'a'
  let shaB ← mkSha 'b'
  let policyStrict ← mkPolicy (noCi := false)
  let policyNoCi ← mkPolicy (noCi := true)

  let stateEmpty ← mkStateDir base "s4-empty-checks"
  writePrFixture stateEmpty 42 "feat/alpha" "main" shaA.value "feat: alpha" "Body"
  writeText (stateEmpty ++ "/graphql.json") mkGraphQLNullRollupJson
  let hostEmpty := mkHost (mkCfg fakeGh stateEmpty) noSleep
  let emptyErr ← expectErr "s4a empty checks refused when no_ci: false"
    (← awaitChecksPassed hostEmpty policyStrict prRef shaA { maxAttempts := 3, pollIntervalMs := 1, timeoutMs := 5000 } noSleep)
  match emptyErr with
  | .ciEmptyChecksRefused sha => requireTrue "s4a sha matches" (sha == shaA)
  | other => failTest s!"s4a expected ciEmptyChecksRefused, got {reprStr other}"
  requireTrue "s4a refused immediately on poll 1" ((← readCounter stateEmpty "graphql") == 1)

  let noCiRep ← expectOk "s4b empty checks pass ONLY when trusted no_ci: true"
    (← awaitChecksPassed hostEmpty policyNoCi prRef shaA { maxAttempts := 3, pollIntervalMs := 1, timeoutMs := 5000 } noSleep)
  requireTrue "s4b outcome is noCiConfigured"
    (noCiRep.outcome == .noCiConfigured shaA && noCiRep.attempts == 1)

  let statePoll ← mkStateDir base "s4-pending-to-green"
  writePrFixture statePoll 42 "feat/alpha" "main" shaA.value "feat: alpha" "Body"
  writeText (statePoll ++ "/graphql_call_1.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify (ubuntu)" "IN_PROGRESS" none (some "github-actions")])
  writeText (statePoll ++ "/graphql_call_2.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify (ubuntu)" "QUEUED" none (some "github-actions")])
  writeText (statePoll ++ "/graphql_call_3.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify (ubuntu)" "COMPLETED" (some "SUCCESS") (some "github-actions")]
      true "cursor-p2")
  writeText (statePoll ++ "/graphql_cursor_cursor-p2.json")
    (mkGraphQLRollupJson [mkStatusContextNode "external/policy" "SUCCESS"] false "")
  let hostPoll := mkHost (mkCfg fakeGh statePoll) noSleep
  let greenRep ← expectOk "s4c pending -> green exits cleanly at checks-passed"
    (← awaitChecksPassed hostPoll policyStrict prRef shaA { maxAttempts := 5, pollIntervalMs := 1, timeoutMs := 5000 } noSleep)
  requireTrue "s4c outcome is checksPassed on attempt 3"
    (greenRep.outcome == .checksPassed shaA && greenRep.attempts == 3)
  requireTrue "s4c stopped immediately after 4 graphql calls (2 pending + 2 paginated green)"
    ((← readCounter statePoll "graphql") == 4)

  let stateFailFast ← mkStateDir base "s4-fail-fast"
  writePrFixture stateFailFast 42 "feat/alpha" "main" shaA.value "feat: alpha" "Body"
  writeText (stateFailFast ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify (macos)" "COMPLETED" (some "FAILURE") (some "github-actions")])
  let hostFailFast := mkHost (mkCfg fakeGh stateFailFast) noSleep
  let failFastErr ← expectErr "s4d fails fast on failed check"
    (← awaitChecksPassed hostFailFast policyStrict prRef shaA { maxAttempts := 5, pollIntervalMs := 1, timeoutMs := 5000 } noSleep)
  match failFastErr with
  | .ciChecksFailed sha names =>
    requireTrue "s4d sha and failed name match" (sha == shaA && names.toList == ["verify (macos)"])
  | other => failTest s!"s4d expected ciChecksFailed, got {reprStr other}"
  requireTrue "s4d fail-fast ran only 1 graphql poll" ((← readCounter stateFailFast "graphql") == 1)

  let stateTimeout ← mkStateDir base "s4-bounded-timeout"
  writePrFixture stateTimeout 42 "feat/alpha" "main" shaA.value "feat: alpha" "Body"
  writeText (stateTimeout ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify" "IN_PROGRESS" none (some "github-actions")])
  let hostTimeout := mkHost (mkCfg fakeGh stateTimeout) noSleep
  let attemptErr ← expectErr "s4e bounded maxAttempts timeout"
    (← awaitChecksPassed hostTimeout policyStrict prRef shaA { maxAttempts := 3, pollIntervalMs := 1, timeoutMs := 60000 } noSleep)
  match attemptErr with
  | .ciTimedOut sha attempts _ => requireTrue "s4e stopped at 3 attempts" (sha == shaA && attempts == 3)
  | other => failTest s!"s4e expected ciTimedOut, got {reprStr other}"
  requireTrue "s4e exact 3 graphql calls" ((← readCounter stateTimeout "graphql") == 3)

  let clockRef ← IO.mkRef (0 : Nat)
  let fakeClock : IO Nat := do
    let cur ← clockRef.get
    clockRef.set (cur + 200)
    return cur
  let wallErr ← expectErr "s4e bounded wall-clock timeout"
    (← awaitChecksPassed hostTimeout policyStrict prRef shaA
      { maxAttempts := 10, pollIntervalMs := 1, timeoutMs := 100 } noSleep fakeClock)
  match wallErr with
  | .ciTimedOut sha attempts _ => requireTrue "s4e wall timeout stopped at attempt 1" (sha == shaA && attempts == 1)
  | other => failTest s!"s4e expected wall ciTimedOut, got {reprStr other}"

  let stateBot ← mkStateDir base "s4-review-bot-vs-empty-app"
  writePrFixture stateBot 42 "feat/alpha" "main" shaA.value "feat: alpha" "Body"
  let hostBot := mkHost (mkCfg fakeGh stateBot) noSleep
  writeText (stateBot ++ "/graphql.json")
    (mkGraphQLRollupJson [
      mkCheckRunNode "opaque-check-null-app" "COMPLETED" (some "FAILURE") none,
      mkCheckRunNode "opaque-check-empty-app" "COMPLETED" (some "FAILURE") (some "")
    ])
  let emptyAppErr ← expectErr "s4f empty app must NOT classify as review bot"
    (← awaitChecksPassed hostBot policyStrict prRef shaA { maxAttempts := 1, pollIntervalMs := 1, timeoutMs := 5000 } noSleep)
  match emptyAppErr with
  | .ciChecksFailed _ names =>
    requireTrue "s4f both empty-app checks reported as regular CI failures"
      (names.toList == ["opaque-check-null-app", "opaque-check-empty-app"])
  | other => failTest s!"s4f expected ciChecksFailed (never reviewBotParked), got {reprStr other}"

  writeText (stateBot ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "Greptile Review" "COMPLETED" (some "FAILURE") (some "greptile-apps")])
  let botErr ← expectErr "s4f structural review bot app classified"
    (← awaitChecksPassed hostBot policyStrict prRef shaA { maxAttempts := 1, pollIntervalMs := 1, timeoutMs := 5000 } noSleep)
  match botErr with
  | .ciReviewBotParked sha app =>
    requireTrue "s4f bot app slug matches" (sha == shaA && app == "greptile-apps")
  | other => failTest s!"s4f expected ciReviewBotParked, got {reprStr other}"

  let stateHeadRace ← mkStateDir base "s4-head-race"
  writePrFixture stateHeadRace 42 "feat/alpha" "main" shaA.value "feat: alpha" "Body"
  let prJsonA := VandVCore.renderJson (.obj [
    ("number", VandVCore.JsonValue.ofNat 42),
    ("url", .str "https://github.com/example-org/example-repo/pull/42"),
    ("state", .str "OPEN"),
    ("headRefName", .str "feat/alpha"),
    ("baseRefName", .str "main"),
    ("headRefOid", .str shaA.value),
    ("title", .str "feat: alpha"),
    ("body", .str "Body")
  ])
  let prJsonB := VandVCore.renderJson (.obj [
    ("number", VandVCore.JsonValue.ofNat 42),
    ("url", .str "https://github.com/example-org/example-repo/pull/42"),
    ("state", .str "OPEN"),
    ("headRefName", .str "feat/alpha"),
    ("baseRefName", .str "main"),
    ("headRefOid", .str shaB.value),
    ("title", .str "feat: alpha"),
    ("body", .str "Body")
  ])
  writeText (stateHeadRace ++ "/pr_view_42_call_1.json") prJsonA
  writeText (stateHeadRace ++ "/pr_view_42_call_2.json") prJsonB
  writeText (stateHeadRace ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify" "COMPLETED" (some "SUCCESS") (some "github-actions")])
  let hostHeadRace := mkHost (mkCfg fakeGh stateHeadRace) noSleep
  let raceErr ← expectErr "s4g concurrent head change caught fail-closed"
    (← hostHeadRace.pollCheckRuns policyStrict prRef shaA)
  match raceErr with
  | .headChanged expSha obsSha =>
    requireTrue "s4g headChanged reports shaA vs shaB" (expSha == shaA && obsSha == shaB)
  | other => failTest s!"s4g expected headChanged, got {reprStr other}"

  let stateAtCursor ← mkStateDir base "s4-at-cursor"
  let secretFile := stateAtCursor ++ "/secret-token.txt"
  writeText secretFile "MUST_NEVER_BE_READ_BY_GH_API"
  let atCursor := "@" ++ secretFile
  writePrFixture stateAtCursor 42 "feat/alpha" "main" shaA.value "feat: alpha" "Body"
  writeText (stateAtCursor ++ "/graphql_call_1.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify-1" "COMPLETED" (some "SUCCESS") (some "github-actions")]
      true atCursor)
  writeText (stateAtCursor ++ "/graphql_call_2.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify-2" "COMPLETED" (some "SUCCESS") (some "github-actions")]
      false "")
  let atCursorCfg := mkCfg fakeGh stateAtCursor
  let hostAtCursor := mkHost atCursorCfg noSleep
  let atCursorRep ← expectOk "s4h @-prefixed GraphQL cursor uses -f verbatim without file read"
    (← awaitChecksPassed hostAtCursor policyStrict prRef shaA { maxAttempts := 2, pollIntervalMs := 1, timeoutMs := 5000 } noSleep)
  requireTrue "s4h @-cursor checksPassed" (atCursorRep.outcome == .checksPassed shaA)
  let cursorLog ← IO.FS.readFile (System.FilePath.mk (stateAtCursor ++ "/graphql_cursors.log"))
  requireTrue "s4h verbatim @cursor passed" (containsSubstr cursorLog ("cursor=" ++ atCursor))
  requireTrue "s4h secret file content never passed" (!containsSubstr cursorLog "MUST_NEVER_BE_READ_BY_GH_API")
  let invLog ← IO.FS.readFile (System.FilePath.mk (stateAtCursor ++ "/invocations.log"))
  requireTrue "s4h invocations never used -F" (!containsSubstr invLog " -F ")
  let typedFieldProbe ← expectErr "s4h fake-gh explicitly rejects -F on graphql"
    (← runGhOnce atCursorCfg fakeGh #["api", "graphql", "-f", "query=q", "-F", "cursor=" ++ atCursor])
  match typedFieldProbe with
  | .permanent none msg => requireTrue "s4h fake-gh rejection mentions -F" (containsSubstr msg "-F")
  | other => failTest s!"s4h expected permanent -F rejection, got {reprStr other}"

  for closedState in ["CLOSED", "MERGED"] do
    let stateClosedPoll ← mkStateDir base ("s4-poll-" ++ VandVCore.asciiLower closedState)
    writePrFixtureWithState stateClosedPoll 42 closedState "feat/alpha" "main" shaA.value "feat: alpha" "Body"
    writeText (stateClosedPoll ++ "/graphql.json")
      (mkGraphQLRollupJson [mkCheckRunNode "verify" "COMPLETED" (some "SUCCESS") (some "github-actions")])
    let hostClosedPoll := mkHost (mkCfg fakeGh stateClosedPoll) noSleep
    let closedPollErr ← expectErr s!"s4i pollCheckRuns fails closed on {closedState} PR"
      (← hostClosedPoll.pollCheckRuns policyStrict prRef shaA)
    match closedPollErr with
    | .permanent none _ => pure ()
    | other => failTest s!"s4i expected permanent error on {closedState}, got {reprStr other}"
    requireTrue s!"s4i zero graphql calls for {closedState} PR" ((← readCounter stateClosedPoll "graphql") == 0)

  let stateMidClose ← mkStateDir base "s4-poll-mid-close"
  let prJsonMerged := VandVCore.renderJson (.obj [
    ("number", VandVCore.JsonValue.ofNat 42),
    ("url", .str "https://github.com/example-org/example-repo/pull/42"),
    ("state", .str "MERGED"),
    ("headRefName", .str "feat/alpha"),
    ("baseRefName", .str "main"),
    ("headRefOid", .str shaA.value),
    ("title", .str "feat: alpha"),
    ("body", .str "Body")
  ])
  writeText (stateMidClose ++ "/pr_view_42_call_1.json") prJsonA
  writeText (stateMidClose ++ "/pr_view_42_call_2.json") prJsonMerged
  writeText (stateMidClose ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "verify" "COMPLETED" (some "SUCCESS") (some "github-actions")])
  let hostMidClose := mkHost (mkCfg fakeGh stateMidClose) noSleep
  let midCloseErr ← expectErr "s4j pollCheckRuns fails closed when PR merges mid-poll"
    (← hostMidClose.pollCheckRuns policyStrict prRef shaA)
  match midCloseErr with
  | .permanent none _ => pure ()
  | other => failTest s!"s4j expected permanent error on mid-poll merge, got {reprStr other}"

def testScenario5RetriesAndIdempotency (base fakeGh : String) : IO Unit := do
  let branch ← expectOk "s5 branch" (VandVCore.BranchRef.parse "feat/retry-test" "main")
  let content : PRContent := { title := "feat: idempotent pr create", body := "Clean PR description.\n\nCloses #17." }

  let state502Adopt ← mkStateDir base "s5a-502-adopt"
  writeText (state502Adopt ++ "/pr_create_crlf_body") "1"
  writeText (state502Adopt ++ "/pr_create_post_write_fail_1")
    "HTTP 502 Bad Gateway while creating pull request referencing #404"
  let host502Adopt := mkHost (mkCfg fakeGh state502Adopt) noSleep
  let prAdopted ← expectOk "s5a transient 502 after create adopts CRLF body without duplicate"
    (← host502Adopt.createPullRequest branch "main" content)
  requireTrue "s5a adopted PR #77"
    (prAdopted.prRef.value == "https://github.com/example-org/example-repo/pull/77")
  requireTrue "s5a pr_create called exactly once (no duplicate)"
    ((← readCounter state502Adopt "pr_create") == 1)
  requireTrue "s5a pre-replay pr_list called once"
    ((← readCounter state502Adopt "pr_list") == 1)

  let state502Replay ← mkStateDir base "s5b-502-replay"
  writeText (state502Replay ++ "/pr_create_fail_1") "HTTP 502 Bad Gateway"
  let host502Replay := mkHost (mkCfg fakeGh state502Replay) noSleep
  let prReplayed ← expectOk "s5b transient 502 before create replays cleanly"
    (← host502Replay.createPullRequest branch "main" content)
  requireTrue "s5b created PR #77 on retry"
    (prReplayed.prRef.value == "https://github.com/example-org/example-repo/pull/77")
  requireTrue "s5b pr_create called twice"
    ((← readCounter state502Replay "pr_create") == 2)
  requireTrue "s5b pre-replay pr_list called once"
    ((← readCounter state502Replay "pr_list") == 1)

  let stateTimeoutAdopt ← mkStateDir base "s5c-timeout-adopt"
  writeText (stateTimeoutAdopt ++ "/pr_create_post_write_sleep_1") "10"
  let hostTimeoutAdopt := mkHost (mkCfg fakeGh stateTimeoutAdopt (timeoutMs := 2000)) noSleep
  let t0Timeout ← IO.monoMsNow
  let prTimedAdopted ← expectOk "s5c PGID timeout after create adopts without duplicate"
    (← hostTimeoutAdopt.createPullRequest branch "main" content)
  let elapsedTimeoutMs := (← IO.monoMsNow) - t0Timeout
  requireTrue s!"s5c PGID timeout terminated early (elapsedMs={elapsedTimeoutMs} < 8000)"
    (elapsedTimeoutMs < 8000)
  requireTrue s!"s5c PGID timeout waited for configured timeout window (elapsedMs={elapsedTimeoutMs} >= 1500)"
    (elapsedTimeoutMs >= 1500)
  requireTrue "s5c adopted PR #77 after timeout"
    (prTimedAdopted.prRef.value == "https://github.com/example-org/example-repo/pull/77")
  requireTrue "s5c pr_create called once"
    ((← readCounter stateTimeoutAdopt "pr_create") == 1)
  requireTrue "s5c pre-replay pr_list called"
    ((← readCounter stateTimeoutAdopt "pr_list") >= 1)
  requireTrue "s5c pre-replay pr_view called"
    ((← readCounter stateTimeoutAdopt "pr_view") >= 1)

  for (code, msg) in
      [ (422, "HTTP 422 Unprocessable Entity: validation failed"),
        (403, "HTTP 403 Forbidden: resource not accessible"),
        (404, "HTTP 404 Not Found: repository not found") ] do
    let state4xx ← mkStateDir base s!"s5d-http-{code}"
    writeText (state4xx ++ "/pr_create_fail_1") msg
    let host4xx := mkHost (mkCfg fakeGh state4xx) noSleep
    let err4xx ← expectErr s!"s5d HTTP {code} fails closed with 0 retries"
      (← host4xx.createPullRequest branch "main" content)
    match err4xx with
    | .permanent (some actualCode) _ =>
      requireTrue s!"s5d status code {code}" (actualCode == code)
    | other => failTest s!"s5d expected permanent {code}, got {reprStr other}"
    requireTrue s!"s5d HTTP {code} pr_create called once (0 retries)"
      ((← readCounter state4xx "pr_create") == 1)
    requireTrue s!"s5d HTTP {code} pr_list called 0 times"
      ((← readCounter state4xx "pr_list") == 0)

  let stateForeign ← mkStateDir base "s5e-foreign-pr"
  writeText (stateForeign ++ "/pr_create_fail_1") "HTTP 502 Bad Gateway"
  writePrFixture stateForeign 88 "feat/retry-test" "main"
    "1111111111111111111111111111111111111111" "foreign title" "Completely different body"
  let foreignList := VandVCore.renderJson (.arr [
    .obj [
      ("number", VandVCore.JsonValue.ofNat 88),
      ("url", .str "https://github.com/example-org/example-repo/pull/88"),
      ("baseRefName", .str "main"),
      ("headRefName", .str "feat/retry-test"),
      ("headRepositoryOwner", .obj [("login", .str "example-org")])
    ]
  ])
  writeText (stateForeign ++ "/pr_list.json") foreignList
  let hostForeign := mkHost (mkCfg fakeGh stateForeign) noSleep
  let foreignErr ← expectErr "s5e refuses to adopt foreign PR with non-matching body"
    (← hostForeign.createPullRequest branch "main" content)
  match foreignErr with
  | .permanent none _ => pure ()
  | other => failTest s!"s5e expected permanent refusal on foreign PR, got {reprStr other}"
  requireTrue "s5e did not replay pr_create" ((← readCounter stateForeign "pr_create") == 1)

  let stateForeignTitle ← mkStateDir base "s5f-foreign-title"
  writeText (stateForeignTitle ++ "/pr_create_fail_1") "HTTP 502 Bad Gateway"
  writePrFixture stateForeignTitle 89 "feat/retry-test" "main"
    "1111111111111111111111111111111111111111" "different title" content.body
  let foreignTitleList := VandVCore.renderJson (.arr [
    .obj [
      ("number", VandVCore.JsonValue.ofNat 89),
      ("url", .str "https://github.com/example-org/example-repo/pull/89"),
      ("baseRefName", .str "main"),
      ("headRefName", .str "feat/retry-test"),
      ("headRepositoryOwner", .obj [("login", .str "example-org")])
    ]
  ])
  writeText (stateForeignTitle ++ "/pr_list.json") foreignTitleList
  let hostForeignTitle := mkHost (mkCfg fakeGh stateForeignTitle) noSleep
  let foreignTitleErr ← expectErr "s5f refuses to adopt PR with mismatched title even if body matches"
    (← hostForeignTitle.createPullRequest branch "main" content)
  match foreignTitleErr with
  | .permanent none _ => pure ()
  | other => failTest s!"s5f expected permanent refusal on mismatched title, got {reprStr other}"
  requireTrue "s5f did not replay pr_create" ((← readCounter stateForeignTitle "pr_create") == 1)

def testScenario6RendererHygieneAndBots (base fakeGh : String) : IO Unit := do
  let runId ← expectOk "s6 runId" (VandVCore.RunId.parse "run-internal-998877")
  let sha ← mkSha 'c'
  let trustedTpl :=
    "<!-- prompt comment -->\n\n# Intent accounting\n\n<!-- details -->\n\n# Decisions\n\n# Accepted risk\n\n# Root cause\n"

  let policyNoIntentMin ← mkPolicy
    (prPublishIntent := false)
    (prMinimalAppendix := true)
    (prTemplatePath := some ".github/pull_request_template.md")
  let strippedTpl := stripTemplateHtmlComments trustedTpl
  requireTrue "s6a stripTemplateHtmlComments removes HTML prompt comments"
    (!containsSubstr strippedTpl "<!-- prompt comment -->" && !containsSubstr strippedTpl "<!-- details -->")
  let populatedTplNarrative :=
    "Implement forge-neutral Host port and GitHub adapter. AI-assisted drafting verified by make test-forge.\n\n" ++
    "# Intent accounting\n\n" ++
    "- Intent properties: Forge-neutral Host port isolates GitHub transport with fail-closed hygiene.\n" ++
    "- Formal claims: Verified by tests/forge/ForgeTest.lean and make test-forge.\n" ++
    "- Trusted base: Host gh CLI binary and local filesystem.\n" ++
    "- Where proof would shrink it: Shell transport rests on integration tests outside VandVCore.\n" ++
    "- Specifications: None.\n\n" ++
    "# Decisions\n\n" ++
    "Kept Host port pure and isolated from CLI parsing.\n\n" ++
    "# Accepted risk\n\n" ++
    "None known.\n\n" ++
    "# Root cause\n\n" ++
    "None; this change repairs no defect."
  let renderedMin ← expectOk "s6a render minimal + template + no intent"
    (renderPullRequestBody
      { policy := policyNoIntentMin
        runId := runId
        headSha := sha
        repoSlug := "example-org/example-repo"
        summary := "Implement forge-neutral Host port and GitHub adapter."
        intentText := some "SECRET PRIVATE OWNER INTENT MUST NOT PUBLISH"
        callerPublishIntent := true
        trustedTemplate := some trustedTpl
        authorNarrative := some populatedTplNarrative
        closingRefs := ["17", "example-org/example-repo#17", "#23", "other-org/other-repo#9"]
        verificationSummary := "Verbose verification details omitted in minimal appendix."
        riskSummary := "Low risk; isolated shell adapter." })
  requireTrue "s6a preserves all 4 trusted template H1 headings in order"
    (extractTemplateH1Headings renderedMin ==
      ["# Intent accounting", "# Decisions", "# Accepted risk", "# Root cause"])
  requireTrue "s6a strips template HTML prompt comments"
    (!containsSubstr renderedMin "<!-- prompt comment -->")
  requireTrue "s6a preserves populated intent accounting bullets"
    (containsSubstr renderedMin "- Intent properties: Forge-neutral Host port")
  requireTrue "s6a honors pr.publish_intent: false even when caller opts in"
    (!containsSubstr renderedMin "SECRET PRIVATE OWNER INTENT")
  requireTrue "s6a pr.appendix: minimal omits verbose Verification heading"
    (!containsSubstr renderedMin "## Verification")
  requireTrue "s6a pr.appendix: minimal keeps attestation marker"
    (containsSubstr renderedMin (renderAttestationMarker sha policyNoIntentMin.digest))
  requireTrue "s6a emits separate Closes lines and never comma-joins"
    (containsSubstr renderedMin "Closes #17.\n\nCloses #23.\n\nCloses other-org/other-repo#9." &&
      !containsSubstr renderedMin "Closes #17,")
  requireTrue "s6a never leaks active runId"
    (!containsSubstr renderedMin runId.value)

  let policyAllowIntent ← mkPolicy (prPublishIntent := true) (prMinimalAppendix := false)
  let renderedDefaultPrivacy ← expectOk "s6b default callerPublishIntent=false keeps raw intent private"
    (renderPullRequestBody
      { policy := policyAllowIntent
        runId := runId
        headSha := sha
        repoSlug := "example-org/example-repo"
        summary := "Clean summary."
        intentText := some "Private intent hidden by default."
        callerPublishIntent := false })
  requireTrue "s6b default privacy omits intent"
    (!containsSubstr renderedDefaultPrivacy "Private intent hidden by default.")

  let renderedOptIn ← expectOk "s6c explicit opt-in publishes intent when policy allows"
    (renderPullRequestBody
      { policy := policyAllowIntent
        runId := runId
        headSha := sha
        repoSlug := "example-org/example-repo"
        summary := "Clean summary."
        intentText := some "Explicitly opted-in intent text."
        callerPublishIntent := true
        verificationSummary := "Full verification summary."
        riskSummary := "Low risk." })
  requireTrue "s6c includes Intent section on explicit opt-in"
    (containsSubstr renderedOptIn "## Intent\n\nExplicitly opted-in intent text.")
  requireTrue "s6c full appendix includes Verification and Risk Assessment"
    (containsSubstr renderedOptIn "## Risk Assessment" && containsSubstr renderedOptIn "## Verification")

  let authorText :=
    "Custom author overview.\n\n# Intent accounting\n\nCustom intent.\n\n# Decisions\n\nCustom decision.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let renderedAuthor ← expectOk "s6d author-preserving template body"
    (renderPullRequestBody
      { policy := policyNoIntentMin
        runId := runId
        headSha := sha
        repoSlug := "example-org/example-repo"
        summary := "Fallback summary."
        trustedTemplate := some trustedTpl
        authorNarrative := some authorText })
  requireTrue "s6d preserved author narrative verbatim" (containsSubstr renderedAuthor "Custom intent.")

  let badOrderAuthor := "# Decisions\n\nOut of order.\n\n# Intent accounting\n\nReordered."
  let _ ← expectErr "s6d rejects reordered/missing template headings fail-closed"
    (renderPullRequestBody
      { policy := policyNoIntentMin
        runId := runId
        headSha := sha
        repoSlug := "example-org/example-repo"
        summary := "Fallback."
        trustedTemplate := some trustedTpl
        authorNarrative := some badOrderAuthor })

  let _ ← expectErr "s6d rejects omitted template content when policy configures pr.template"
    (renderPullRequestBody
      { policy := policyNoIntentMin
        runId := runId
        headSha := sha
        repoSlug := "example-org/example-repo"
        summary := "Summary without loaded template."
        trustedTemplate := none })

  let allNoneStub :=
    "# Intent accounting\n\nNone.\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let allNoneWithDisclaimerStub :=
    "# Intent accounting\n\nNone.\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone; this change repairs no defect."
  let allBulletedNoneStub :=
    "# Intent accounting\n\n- Intent properties: None.\n- Formal claims: N/A.\n\n# Decisions\n\nNone: no design choice.\n\n# Accepted risk\n\nNone known; confined.\n\n# Root cause\n\nNone; this change repairs no defect."
  let emptyIntentStub :=
    "# Intent accounting\n\n# Decisions\n\nKept isolated.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let checkedBoxNarrative :=
    "# Intent accounting\n\n- Intent properties: Guarded.\n- [x] Self-reviewed manually\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let checkedOrderedDotNarrative :=
    "# Intent accounting\n\n- Intent properties: Guarded.\n1. [x] Ordered self-review claim\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let checkedOrderedParenNarrative :=
    "# Intent accounting\n\n- Intent properties: Guarded.\n2)  [X] Ordered paren multi-space claim\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let checkedTabSepNarrative :=
    "# Intent accounting\n\n- Intent properties: Guarded.\n-\t[x] Tab-separated self-review claim\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let checkedBlockquotedNarrative :=
    "# Intent accounting\n\n- Intent properties: Guarded.\n> - [x] Blockquoted self-review claim\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let checkedNestedBlockquoteOrderedNarrative :=
    "# Intent accounting\n\n- Intent properties: Guarded.\n> > 1.  [X] Nested blockquoted ordered claim\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let inlineHtmlCommentNarrative :=
    "# Intent accounting\n\nPopulated text <!-- inline comment --> here.\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let strayHtmlCommentCloseNarrative :=
    "# Intent accounting\n\nPopulated text --> stray close here.\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let rawHtmlNarrative :=
    "<details>\n\n# Intent accounting\n\nPopulated.\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let hardWrappedNarrative :=
    "# Intent accounting\n\nLine one of paragraph\nwrapped onto line two.\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let hardWrappedListNarrative :=
    "# Intent accounting\n\n- Bullet line one\n  wrapped continuation line.\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let ghoLeakNarrative :=
    "# Intent accounting\n\nLeaked token " ++ ("gh" ++ "o_1234567890abcdef") ++ ".\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."
  let encKeyLeakNarrative :=
    "# Intent accounting\n\n-----" ++ ("BEGIN " ++ "ENCRYPTED " ++ "PRIVATE" ++ " " ++ "KEY") ++ "-----\n\n# Decisions\n\nNone.\n\n# Accepted risk\n\nNone known.\n\n# Root cause\n\nNone."

  for (label, badAuth?, expectedReason) in
      [ ("omitted-authorNarrative-all-none-fallback", none, "placeholder/None stubs"),
        ("empty-authorNarrative-all-none-fallback", some "   ", "placeholder/None stubs"),
        ("missing-all-headings-no-skeleton-fallback", some "Plain prose without required headings.", "missing or reordered required trusted pr.template headings"),
        ("all-none-template-stub", some allNoneStub, "placeholder/None stubs"),
        ("all-none-with-root-cause-disclaimer-stub", some allNoneWithDisclaimerStub, "placeholder/None stubs"),
        ("all-bulleted-none-stub", some allBulletedNoneStub, "placeholder/None stubs"),
        ("empty-required-section", some emptyIntentStub, "trusted pr.template section '# Intent accounting' must not be empty"),
        ("checked-self-review-box", some checkedBoxNarrative, "checked self-review task boxes"),
        ("checked-self-review-box-ordered-dot", some checkedOrderedDotNarrative, "checked self-review task boxes"),
        ("checked-self-review-box-ordered-paren", some checkedOrderedParenNarrative, "checked self-review task boxes"),
        ("checked-self-review-box-tab-sep", some checkedTabSepNarrative, "checked self-review task boxes"),
        ("checked-self-review-box-blockquoted", some checkedBlockquotedNarrative, "checked self-review task boxes"),
        ("checked-self-review-box-nested-blockquote-ordered", some checkedNestedBlockquoteOrderedNarrative, "checked self-review task boxes"),
        ("inline-html-comment", some inlineHtmlCommentNarrative, "raw HTML comments outside fenced code blocks"),
        ("stray-html-comment-close", some strayHtmlCommentCloseNarrative, "raw HTML comments outside fenced code blocks"),
        ("raw-html-tag-opener", some rawHtmlNarrative, "raw HTML tags outside fenced code blocks"),
        ("hard-wrapped-paragraph", some hardWrappedNarrative, "hard-wrapped prose or list item lines"),
        ("hard-wrapped-list-item", some hardWrappedListNarrative, "hard-wrapped prose or list item lines"),
        ("gho-token-leak", some ghoLeakNarrative, "credential token pattern"),
        ("encrypted-private-key-leak", some encKeyLeakNarrative, "private key header") ] do
    let tplErr ← expectErr s!"s6d2 rejects {label}"
      (renderPullRequestBody
        { policy := policyNoIntentMin
          runId := runId
          headSha := sha
          repoSlug := "example-org/example-repo"
          summary := "Summary."
          trustedTemplate := some trustedTpl
          authorNarrative := badAuth?
          verificationSummary := "Verified cleanly."
          riskSummary := "Low risk." })
    match tplErr with
    | .hygieneViolation reasons =>
      requireTrue s!"s6d2 {label} carries expected reason '{expectedReason}' (got {reprStr reasons})"
        (reasons.any fun r => containsSubstr r expectedReason)
    | other => failTest s!"s6d2 {label} expected hygieneViolation, got {reprStr other}"

  let autolinkNarrative :=
    "Grounded narrative referencing <https://example.invalid/spec> without raw HTML.\n\n" ++
    "```sh\n# Inside code fence\nline1\nline2\n```"
  let renderedAutolink ← expectOk "s6d3 allows GFM autolink and fenced code without pr.template"
    (renderPullRequestBody
      { policy := policyAllowIntent
        runId := runId
        headSha := sha
        repoSlug := "example-org/example-repo"
        summary := "Fallback summary."
        authorNarrative := some autolinkNarrative
        verificationSummary := "make test-forge passed."
        riskSummary := "Low risk." })
  requireTrue "s6d3 preserved autolink narrative" (containsSubstr renderedAutolink "<https://example.invalid/spec>")

  let _ ← expectErr "s6e rejects comma-joined closing ref input"
    (renderPullRequestBody
      { policy := policyAllowIntent
        runId := runId
        headSha := sha
        repoSlug := "example-org/example-repo"
        summary := "Summary."
        closingRefs := ["#1, #2"] })

  for (label, badInput) in
      [ ("intent-attestation-marker",
          { policy := policyAllowIntent
            runId := runId
            headSha := sha
            repoSlug := "example-org/example-repo"
            summary := "Summary."
            intentText := some "Do not forge <!-- vandv-attestation:v1 {} -->"
            callerPublishIntent := true : PRRenderInput }),
        ("intent-appendix-marker-private",
          { policy := policyAllowIntent
            runId := runId
            headSha := sha
            repoSlug := "example-org/example-repo"
            summary := "Summary."
            intentText := some "Contains <!-- vandv-appendix:v1 -->"
            callerPublishIntent := false : PRRenderInput }),
        ("risk-attestation-marker",
          { policy := policyAllowIntent
            runId := runId
            headSha := sha
            repoSlug := "example-org/example-repo"
            summary := "Summary."
            riskSummary := "Mentions vandv-attestation:v1 inline." : PRRenderInput }),
        ("verification-appendix-marker",
          { policy := policyAllowIntent
            runId := runId
            headSha := sha
            repoSlug := "example-org/example-repo"
            summary := "Summary."
            verificationSummary := "Mentions vandv-appendix:v1 inline." : PRRenderInput }),
        ("verification-unclosed-fence-roundtrip",
          { policy := policyAllowIntent
            runId := runId
            headSha := sha
            repoSlug := "example-org/example-repo"
            summary := "Summary."
            verificationSummary := "```sh\necho unclosed fence" : PRRenderInput }) ] do
    let markerErr ← expectErr s!"s6e rejects {label}" (renderPullRequestBody badInput)
    match markerErr with
    | .hygieneViolation reasons =>
      requireTrue s!"s6e {label} has reasons" (!reasons.isEmpty)
    | other => failTest s!"s6e {label} expected hygieneViolation, got {reprStr other}"

  let homeUsersProbe := "See /" ++ "Users" ++ "/alice/work/repo for details."
  let homeLinuxProbe := "See /" ++ "home" ++ "/bob/src/app for details."
  let homeRootProbe := "See /" ++ "root" ++ "/.config/gh for details."
  let aiTrailerProbe := "Summary.\n\n" ++ "Co-Authored" ++ "-" ++ "By: Claude <noreply@example.invalid>"
  let ledgerTableProbe := "Dumped domain_change_defects rows."
  let ledgerProseProbe := "Internal gate escape history attached."
  let sqliteProbe := "Read local vandv.sqlite database."
  let ulidProbe := "Trace 01JABCDEFGHJKMNPQRSTVWXYZ0 failed."
  let ulidLowerProbe := "Trace 01jabcdefghjkmnpqrstvwxyz0 failed."
  let runTokenProbe := "Internal job run-20261225-999 finished."
  let activeRunProbe := "Triggered by " ++ runId.value ++ "."
  let asiaTokenProbe := "Leaked AWS STS key " ++ "AS" ++ "IA0123456789ABCDEF."
  let xoxoTokenProbe := "Leaked Slack token " ++ "xo" ++ "xo-1234567890-abcdef."
  let xoxsTokenProbe := "Leaked Slack token " ++ "xo" ++ "xs-1234567890-abcdef."

  for (label, badText) in
      [ ("home-users", homeUsersProbe),
        ("home-linux", homeLinuxProbe),
        ("home-root", homeRootProbe),
        ("ai-trailer", aiTrailerProbe),
        ("ledger-table", ledgerTableProbe),
        ("ledger-prose", ledgerProseProbe),
        ("sqlite-file", sqliteProbe),
        ("ulid", ulidProbe),
        ("ulid-lower", ulidLowerProbe),
        ("run-token", runTokenProbe),
        ("active-run-id", activeRunProbe),
        ("aws-sts-asia", asiaTokenProbe),
        ("slack-xoxo", xoxoTokenProbe),
        ("slack-xoxs", xoxsTokenProbe) ] do
    let err ← expectErr s!"s6f leak hygiene rejects {label}"
      (renderPullRequestBody
        { policy := policyAllowIntent
          runId := runId
          headSha := sha
          repoSlug := "example-org/example-repo"
          summary := badText })
    match err with
    | .hygieneViolation reasons =>
      requireTrue s!"s6f {label} has non-empty reasons" (!reasons.isEmpty)
    | other => failTest s!"s6f {label} expected hygieneViolation, got {reprStr other}"

  for (label, safeText) in
      [ ("word-ASIA", "Deployments in ASIA region succeeded."),
        ("word-ASIAN", "ASIAN timezone formatting fixed."),
        ("short-ASIA", "Code " ++ "AS" ++ "IA12345 is too short."),
        ("lower-ASIA", "Lowercase " ++ "AS" ++ "IA0123456789abcdef is not an AWS STS key."),
        ("non-slack-xoxx", "Marker " ++ "xo" ++ "xx-1234567890 is not a Slack token.") ] do
    let _ ← expectOk s!"s6f2 leak hygiene accepts non-secret {label}"
      (checkOutboundLeakHygiene "feat: clean title" safeText none)

  let stateLeak ← mkStateDir base "s6g-outbound-guard"
  let hostLeak := mkHost (mkCfg fakeGh stateLeak) noSleep
  let branch ← expectOk "s6g branch" (VandVCore.BranchRef.parse "feat/leak-guard" "main")
  let prRef ← expectOk "s6g prRef"
    (VandVCore.PullRequestRef.parse "https://github.com/example-org/example-repo/pull/42")
  let createLeakErr ← expectErr "s6g createPullRequest blocks leaky body before spawning gh"
    (← hostLeak.createPullRequest branch "main" { title := "feat: clean", body := homeUsersProbe })
  match createLeakErr with
  | .hygieneViolation _ => pure ()
  | other => failTest s!"s6g expected hygieneViolation on create, got {reprStr other}"
  let updateLeakErr ← expectErr "s6g updatePullRequest blocks leaky title before spawning gh"
    (← hostLeak.updatePullRequest prRef { title := "fix: " ++ ledgerTableProbe, body := "Clean." })
  match updateLeakErr with
  | .hygieneViolation _ => pure ()
  | other => failTest s!"s6g expected hygieneViolation on update, got {reprStr other}"
  let oversizedTitle := String.ofList (List.replicate 257 'a')
  let unicodeSepTitle := "fix: line1" ++ String.singleton (Char.ofNat 0x2028) ++ "line2"
  for (label, badTitle) in
      [ ("multiline", "fix: line1\nline2"),
        ("cr-multiline", "fix: line1\rline2"),
        ("unicode-sep", unicodeSepTitle),
        ("tab-control", "fix:\tbad"),
        ("whitespace-only", "   "),
        ("oversized-257", oversizedTitle) ] do
    let updErr ← expectErr s!"s6g updatePullRequest blocks invalid title ({label}) before spawning gh"
      (← hostLeak.updatePullRequest prRef { title := badTitle, body := "Clean." })
    match updErr with
    | .hygieneViolation reasons =>
      requireTrue s!"s6g update {label} has non-empty reasons" (!reasons.isEmpty)
    | other => failTest s!"s6g update {label} expected hygieneViolation, got {reprStr other}"
  requireTrue "s6g zero gh invocations on blocked leaks and invalid update titles"
    ((← readCounter stateLeak "pr_create") == 0 && (← readCounter stateLeak "api_patch") == 0)

  let stateBodyOnly ← mkStateDir base "s6g-update-body-only"
  writeText (stateBodyOnly ++ "/default_head_oid") sha.value
  let hostBodyOnly := mkHost (mkCfg fakeGh stateBodyOnly) noSleep
  let createdPr ← expectOk "s6g create PR for body-only update check"
    (← hostBodyOnly.createPullRequest branch "main" { title := "feat: initial title", body := "Initial body." })
  let _ ← expectOk "s6g updatePullRequest permits exact empty title for body-only update"
    (← hostBodyOnly.updatePullRequest createdPr.prRef { title := "", body := "Updated body only." })
  let liveAfterBodyOnly ← expectOk "s6g read PR after body-only update"
    (← hostBodyOnly.getLivePullRequest createdPr.prRef)
  requireTrue s!"s6g body-only update preserves title and updates body (title={reprStr liveAfterBodyOnly.title}, body={reprStr liveAfterBodyOnly.body})"
    (liveAfterBodyOnly.title == "feat: initial title" && liveAfterBodyOnly.body == "Updated body only.")
  let _ ← expectOk "s6g updatePullRequest trims valid non-empty title"
    (← hostBodyOnly.updatePullRequest createdPr.prRef { title := "  feat: trimmed updated title  ", body := "Body v2." })
  let liveAfterTrim ← expectOk "s6g read PR after trimmed title update"
    (← hostBodyOnly.getLivePullRequest createdPr.prRef)
  requireTrue s!"s6g trimmed title persisted cleanly (title={reprStr liveAfterTrim.title})"
    (liveAfterTrim.title == "feat: trimmed updated title" && liveAfterTrim.body == "Body v2.")

  requireTrue "s6h empty App never review bot" (!isKnownReviewBotApp "" && !isKnownReviewBotApp "   ")
  requireTrue "s6h github-actions not review bot" (!isKnownReviewBotApp "github-actions")
  requireTrue "s6h greptile-apps is review bot" (isKnownReviewBotApp "greptile-apps" && isKnownReviewBotApp "GREPTILE-APPS")
  let coreEmptyApp ← expectOk "s6h core decodeForgeCIStatus empty app safety"
    (VandVCore.decodeForgeCIStatus policyAllowIntent sha.value
      [{ name := "ci/test", appName := "", status := "failure", isReviewBotApp := true }])
  requireTrue "s6h core classifies empty app failure as checksFailed, never reviewBotParked"
    (coreEmptyApp == .checksFailed sha (VandVCore.NonEmptyList.singleton "ci/test"))

def testExplicitHostForwarding (base fakeGh : String) : IO Unit := do
  requireTrue "repoFlagValue emits github.com/owner/repo for github.com"
    (repoFlagValue { repoSlug := "example-org/example-repo", host := "github.com" } ==
      "github.com/example-org/example-repo")
  requireTrue "repoFlagValue lowercases mixed-case github.com host"
    (repoFlagValue { repoSlug := "example-org/example-repo", host := "GitHub.COM" } ==
      "github.com/example-org/example-repo")
  requireTrue "repoFlagValue emits ghes host prefix"
    (repoFlagValue { repoSlug := "example-org/example-repo", host := "ghes.example.invalid" } ==
      "ghes.example.invalid/example-org/example-repo")
  requireTrue "repoFlagValue omits prefix only when host is empty"
    (repoFlagValue { repoSlug := "example-org/example-repo", host := "" } ==
      "example-org/example-repo")

  requireTrue "ambient GH_HOST witness points to non-github.com host"
    ((← IO.getEnv "GH_HOST") == some "ambient-ghes.example.invalid")

  let sha ← mkSha 'd'
  let policyStrict ← mkPolicy (noCi := false)
  let branch ← expectOk "host-fwd branch" (VandVCore.BranchRef.parse "feat/host-fwd" "main")
  let content : PRContent := { title := "feat: explicit host forwarding", body := "Body text." }

  let stateDotCom ← mkStateDir base "host-fwd-github-com"
  writeText (stateDotCom ++ "/expected_host") "github.com"
  writeText (stateDotCom ++ "/default_head_oid") sha.value
  writeText (stateDotCom ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "ci/test" "COMPLETED" (some "SUCCESS") (some "github-actions")])
  let dotComHost := mkHost (mkCfg fakeGh stateDotCom) noSleep
  let _ ← expectOk "github.com checkAvailable under ambient GH_HOST" (← dotComHost.checkAvailable)
  let dotComPr ← expectOk "github.com createPullRequest under ambient GH_HOST"
    (← dotComHost.createPullRequest branch "main" content)
  requireTrue "github.com createPullRequest produced github.com URL"
    (dotComPr.prRef.value == "https://github.com/example-org/example-repo/pull/77")
  let dotComFound? ← expectOk "github.com findPullRequestByBranch under ambient GH_HOST"
    (← dotComHost.findPullRequestByBranch branch)
  requireTrue "github.com findPullRequestByBranch found PR #77"
    (dotComFound? == some dotComPr)
  let dotComLive ← expectOk "github.com getLivePullRequest under ambient GH_HOST"
    (← dotComHost.getLivePullRequest dotComPr.prRef)
  requireTrue "github.com getLivePullRequest returned github.com URL"
    (dotComLive.url == "https://github.com/example-org/example-repo/pull/77")
  let _ ← expectOk "github.com updatePullRequest under ambient GH_HOST"
    (← dotComHost.updatePullRequest dotComPr.prRef content)
  let dotComCi ← expectOk "github.com awaitChecksPassed under ambient GH_HOST"
    (← awaitChecksPassed dotComHost policyStrict dotComPr.prRef sha
      { maxAttempts := 2, pollIntervalMs := 1, timeoutMs := 5000 } noSleep)
  requireTrue "github.com awaitChecksPassed passed"
    (dotComCi.outcome == .checksPassed sha)
  let dotComHostsLog ← IO.FS.readFile (System.FilePath.mk (stateDotCom ++ "/hosts.log"))
  for expectedLine in
      [ "auth:status host=github.com repo=",
        "pr:create host=github.com repo=github.com/example-org/example-repo",
        "pr:list host=github.com repo=github.com/example-org/example-repo",
        "pr:view host=github.com repo=github.com/example-org/example-repo",
        "api:patch host=github.com repo=",
        "api:graphql host=github.com repo=" ] do
    requireTrue s!"github.com hosts.log contains {expectedLine}"
      (containsSubstr dotComHostsLog expectedLine)

  let stateGhes ← mkStateDir base "host-fwd-ghes"
  writeText (stateGhes ++ "/expected_host") "ghes.example.invalid"
  writeText (stateGhes ++ "/default_head_oid") sha.value
  writeText (stateGhes ++ "/graphql.json")
    (mkGraphQLRollupJson [mkCheckRunNode "ci/test" "COMPLETED" (some "SUCCESS") (some "github-actions")])
  let ghesBaseCfg := mkCfg fakeGh stateGhes
  let ghesCfg : GitHubConfig :=
    { ghesBaseCfg with
      host := "GHES.Example.Invalid"
      extraEnv := ghesBaseCfg.extraEnv ++ [("GH_HOST", "github.com")] }
  let ghesHost := mkHost ghesCfg noSleep
  let _ ← expectOk "ghes checkAvailable" (← ghesHost.checkAvailable)
  let ghesPr ← expectOk "ghes createPullRequest"
    (← ghesHost.createPullRequest branch "main" content)
  requireTrue "ghes createPullRequest produced ghes URL"
    (ghesPr.prRef.value == "https://ghes.example.invalid/example-org/example-repo/pull/77")
  let ghesFound? ← expectOk "ghes findPullRequestByBranch"
    (← ghesHost.findPullRequestByBranch branch)
  requireTrue "ghes findPullRequestByBranch found PR #77"
    (ghesFound? == some ghesPr)
  let ghesLive ← expectOk "ghes getLivePullRequest"
    (← ghesHost.getLivePullRequest ghesPr.prRef)
  requireTrue "ghes getLivePullRequest returned ghes URL"
    (ghesLive.url == "https://ghes.example.invalid/example-org/example-repo/pull/77")
  let _ ← expectOk "ghes updatePullRequest"
    (← ghesHost.updatePullRequest ghesPr.prRef content)
  let ghesCi ← expectOk "ghes awaitChecksPassed"
    (← awaitChecksPassed ghesHost policyStrict ghesPr.prRef sha
      { maxAttempts := 2, pollIntervalMs := 1, timeoutMs := 5000 } noSleep)
  requireTrue "ghes awaitChecksPassed passed"
    (ghesCi.outcome == .checksPassed sha)
  let ghesHostsLog ← IO.FS.readFile (System.FilePath.mk (stateGhes ++ "/hosts.log"))
  for expectedLine in
      [ "auth:status host=ghes.example.invalid repo=",
        "pr:create host=ghes.example.invalid repo=ghes.example.invalid/example-org/example-repo",
        "pr:list host=ghes.example.invalid repo=ghes.example.invalid/example-org/example-repo",
        "pr:view host=ghes.example.invalid repo=ghes.example.invalid/example-org/example-repo",
        "api:patch host=ghes.example.invalid repo=",
        "api:graphql host=ghes.example.invalid repo=" ] do
    requireTrue s!"ghes hosts.log contains {expectedLine}"
      (containsSubstr ghesHostsLog expectedLine)

public def main (args : List String) : IO UInt32 := do
  let (base, fakeGh) ← match args with
    | [dir, ghPath] => pure (dir, ghPath)
    | _ =>
      IO.eprintln "Usage: vandv-forge-test <temp-dir> <fake-gh-path>"
      return 2
  testScenario1BranchLookupAndEnv base fakeGh
  testExplicitHostForwarding base fakeGh
  testScenario2PrePushAttestation base fakeGh
  testScenario3Reconciliation base fakeGh
  testScenario4CIPolling base fakeGh
  testScenario5RetriesAndIdempotency base fakeGh
  testScenario6RendererHygieneAndBots base fakeGh
  IO.println "vandv-forge-test: all 6 forge-neutral Host and GitHub gh integration scenarios passed"
  return 0
