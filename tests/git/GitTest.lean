module

import VandVCore
import VandVShell.Posix
import VandVShell.Git
import VandVShell.Custody

open VandVShell.Posix
open VandVShell.Git
open VandVShell.Custody

def requireTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"GitTest FAILED: {label}")

def expectOk {ε α : Type} [Repr ε] (label : String) (r : Except ε α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"GitTest FAILED ({label}): unexpected error {reprStr e}")

def expectErr {ε α : Type} [Repr ε] (label : String) (pred : ε → Bool) (r : Except ε α) : IO Unit := do
  match r with
  | .ok _ => throw (IO.userError s!"GitTest FAILED ({label}): expected error, got ok")
  | .error e =>
    if !pred e then
      throw (IO.userError s!"GitTest FAILED ({label}): error predicate failed for {reprStr e}")

def runSetupCmd (cmd : String) (args : Array String) (cwd : Option String := none) : IO String := do
  let out ← IO.Process.output
    { cmd := cmd
      args := args
      cwd := cwd.map System.FilePath.mk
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
               ("DYLD_INSERT_LIBRARIES", none),
               ("DYLD_LIBRARY_PATH", none),
               ("DYLD_FALLBACK_LIBRARY_PATH", none)] }
  if out.exitCode != 0 then
    throw (IO.userError s!"setup cmd failed: {cmd} {args} -> exit {out.exitCode}: {out.stderr}")
  return VandVCore.trimStr out.stdout

def setupGitRaw (dir : String) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output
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
               ("DYLD_INSERT_LIBRARIES", none),
               ("DYLD_LIBRARY_PATH", none),
               ("DYLD_FALLBACK_LIBRARY_PATH", none)] }

def setupGit (dir : String) (args : Array String) : IO String :=
  runSetupCmd "git" (#["-C", dir] ++ args)

def initTestWorkRepo (dir : String) (defaultBranch : String := "main") : IO Unit := do
  IO.FS.createDirAll (System.FilePath.mk dir)
  let _ ← runSetupCmd "git" #["init", "-q", "-b", defaultBranch, dir]
  let _ ← setupGit dir #["config", "user.name", "Test Author"]
  let _ ← setupGit dir #["config", "user.email", "author@example.invalid"]
  let _ ← setupGit dir #["config", "commit.gpgsign", "false"]

def initTestBareRepo (dir : String) (defaultBranch : String := "main") : IO Unit := do
  IO.FS.createDirAll (System.FilePath.mk dir)
  let _ ← runSetupCmd "git" #["init", "-q", "--bare", "-b", defaultBranch, dir]

def commitFile (dir : String) (relPath : String) (content : String) (msg : String) : IO VandVCore.CommitSha := do
  let fullPath := System.FilePath.mk (dir ++ "/" ++ relPath)
  if let some parent := fullPath.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile fullPath content
  let _ ← setupGit dir #["add", "--", relPath]
  let _ ← setupGit dir #["commit", "-q", "-m", msg]
  let shaStr ← setupGit dir #["rev-parse", "HEAD"]
  expectOk "parse commit sha" (VandVCore.CommitSha.parse shaStr)

def runLnS (target : String) (linkPath : String) : IO Unit := do
  let _ ← runSetupCmd "ln" #["-s", target, linkPath]

def pathExists (p : String) : IO Bool :=
  (System.FilePath.mk p).pathExists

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
  throw (IO.userError s!"GitTest FAILED: grandchild not reaped: {reprStr lastRes}")

def testNeutralizationAndEnv (base : String) : IO Unit := do
  let defaultArgs := neutralizationConfigArgs []
  for required in
    [ "core.hooksPath=/dev/null",
      "core.fsmonitor=false",
      "core.sshCommand=/usr/bin/false",
      "core.askPass=",
      "core.pager=cat",
      "core.gitProxy=",
      "core.alternateRefsCommand=",
      "core.useReplaceRefs=false",
      "core.commitGraph=false",
      "commit.gpgsign=false",
      "gc.auto=0",
      "maintenance.auto=false",
      "gc.recentObjectsHook=",
      "fetch.bundleURI=",
      "transfer.bundleURI=false",
      "promisor.acceptFromServer=none",
      "advice.graftFileDeprecated=false",
      "http.proxy=",
      "http.curloptResolve=",
      "http.sslVerify=true",
      "http.cookieFile=",
      "http.saveCookies=false",
      "credential.helper=",
      "diff.external=",
      "diff.ignoreSubmodules=none",
      "status.showUntrackedFiles=all",
      "submodule.recurse=false",
      "fetch.recurseSubmodules=no",
      "push.recurseSubmodules=no",
      "push.followTags=false",
      "core.protectHFS=true",
      "core.protectNTFS=true",
      "protocol.allow=never" ] do
    requireTrue s!"neutralizationConfigArgs has {required}" (defaultArgs.contains required)
  requireTrue "isAllowedConfigKey permits core.protectHFS=true"
    (isAllowedConfigKey "core" false "protecthfs" "true")
  requireTrue "isAllowedConfigKey rejects core.protectHFS=false"
    (!isAllowedConfigKey "core" false "protecthfs" "false")
  requireTrue "isAllowedConfigKey permits core.protectNTFS=true"
    (isAllowedConfigKey "core" false "protectntfs" "true")
  requireTrue "isAllowedConfigKey rejects core.protectNTFS=false"
    (!isAllowedConfigKey "core" false "protectntfs" "false")
  requireTrue "isAllowedConfigKey permits branch.<name>.vscode-merge-base"
    (isAllowedConfigKey "branch" true "vscode-merge-base" "origin/main")
  requireTrue "isAllowedConfigKey rejects section-level branch.vscode-merge-base without subsection"
    (!isAllowedConfigKey "branch" false "vscode-merge-base" "origin/main")
  requireTrue "isAllowedConfigKey rejects unknown branch.<name> key"
    (!isAllowedConfigKey "branch" true "unknownkey" "value")
  requireTrue "default args do not allow file protocol" (!defaultArgs.contains "protocol.file.allow=always")
  let fileArgs := neutralizationConfigArgs [.file]
  requireTrue "file transport enables protocol.file.allow=always" (fileArgs.contains "protocol.file.allow=always")
  requireTrue "file transport keeps protocol.allow=never" (fileArgs.contains "protocol.allow=never")
  requireTrue "file transport does not enable https" (!fileArgs.contains "protocol.https.allow=always")
  let fileWithSshExeArgs := neutralizationConfigArgs [.file] (some "/usr/bin/ssh")
  requireTrue "non-ssh transport keeps core.sshCommand=/usr/bin/false even if sshExe provided"
    (fileWithSshExeArgs.contains "core.sshCommand=/usr/bin/false")
  let sshNoExeArgs := neutralizationConfigArgs [.ssh] none
  requireTrue "ssh transport without resolved ssh fails closed to /usr/bin/false"
    (sshNoExeArgs.contains "core.sshCommand=/usr/bin/false")
  let sshWithExeArgs := neutralizationConfigArgs [.ssh] (some "/usr/bin/ssh")
  requireTrue "ssh transport emits non-interactive resolved ssh with BatchMode=yes"
    (sshWithExeArgs.contains "core.sshCommand=/usr/bin/ssh -o BatchMode=yes")
  requireTrue "ssh transport enables protocol.ssh.allow=always"
    (sshWithExeArgs.contains "protocol.ssh.allow=always")
  requireTrue "ssh transport does not keep /usr/bin/false when resolved"
    (!sshWithExeArgs.contains "core.sshCommand=/usr/bin/false")
  let spacedSshCmd ← expectOk "formatSshCommandValue quotes spaces"
    (formatSshCommandValue "/tmp/dir with space/ssh")
  requireTrue "spaced ssh path is single-quoted with BatchMode=yes"
    (spacedSshCmd == "'/tmp/dir with space/ssh' -o BatchMode=yes")
  requireTrue "default args omit github credential helper"
    (!defaultArgs.any (fun a => a.startsWith "credential.https://github.com.helper="))
  let fileWithGhArgs := neutralizationConfigArgs [.file] none (some "/opt/homebrew/bin/gh")
  requireTrue "non-https transport omits github credential helper even if gh provided"
    (!fileWithGhArgs.any (fun a => a.startsWith "credential.https://github.com.helper="))
  let httpsNoGhArgs := neutralizationConfigArgs [.https] none none
  requireTrue "https transport without gh omits github credential helper"
    (!httpsNoGhArgs.any (fun a => a.startsWith "credential.https://github.com.helper="))
  let httpsWithGhArgs := neutralizationConfigArgs [.https] none (some "/opt/homebrew/bin/gh")
  let clearIdx? := httpsWithGhArgs.toList.findIdx? (· == "credential.helper=")
  let ghIdx? := httpsWithGhArgs.toList.findIdx? (· == "credential.https://github.com.helper=!/opt/homebrew/bin/gh auth git-credential")
  requireTrue "https transport emits credential.helper= before github helper"
    (match clearIdx?, ghIdx? with | some c, some g => c < g | _, _ => false)
  let spacedGhHelper ← expectOk "formatGhCredentialHelperValue quotes spaces"
    (formatGhCredentialHelperValue "/tmp/dir with space/gh")
  requireTrue "spaced gh helper is single-quoted"
    (spacedGhHelper == "!'/tmp/dir with space/gh' auth git-credential")
  expectErr "formatGhCredentialHelperValue rejects relative path"
    (fun | .invalidArgument _ => true | _ => false)
    (formatGhCredentialHelperValue "gh")
  requireTrue "isTrustedGitHubHttpsUrl accepts standard github https URL"
    (isTrustedGitHubHttpsUrl "https://github.com/example-org/private-repo.git")
  requireTrue "isTrustedGitHubHttpsUrl accepts port 443 github https URL"
    (isTrustedGitHubHttpsUrl "https://github.com:443/example-org/private-repo")
  for badGhUrl in
    [ "https://example.invalid/example-org/repo.git",
      "https://github.com.evil.invalid/example-org/repo.git",
      "https://github.com@evil.invalid/example-org/repo.git",
      "https://user@github.com/example-org/repo.git",
      "http://github.com/example-org/repo.git",
      "https://github.com/example-org/repo/extra",
      "https://github.com/example-org/repo?x=1",
      "git@github.com:example-org/repo.git" ] do
    requireTrue s!"isTrustedGitHubHttpsUrl rejects {badGhUrl}" (!isTrustedGitHubHttpsUrl badGhUrl)

  requireTrue "parent poisoned GIT_SSH_COMMAND witness" ((← IO.getEnv "GIT_SSH_COMMAND").isSome)
  requireTrue "parent poisoned GH_TOKEN witness" ((← IO.getEnv "GH_TOKEN") == some "should-not-leak-to-git")
  requireTrue "parent poisoned GIT_CONFIG_COUNT witness" ((← IO.getEnv "GIT_CONFIG_COUNT") == some "1")
  requireTrue "parent SSH_AUTH_SOCK witness" ((← IO.getEnv "SSH_AUTH_SOCK").isSome)

  let fakeHomeDir := "/tmp/vandv-fake-home"
  let fakeSshSock := "/tmp/vandv-fake-agent.sock"
  let scrubbed ← expectOk "buildScrubbedGitEnv"
    (buildScrubbedGitEnv
      [("PATH", "/usr/bin:/bin"), ("GIT_SSH_COMMAND", "evil"), ("LD_PRELOAD", "evil.so"),
       ("DYLD_INSERT_LIBRARIES", "evil.dylib"), ("GH_TOKEN", "secret"), ("SSH_ASKPASS", "evil"),
       ("SSH_AUTH_SOCK", fakeSshSock), ("HOME", fakeHomeDir)]
      base [])
  requireTrue "scrubbed has GIT_TERMINAL_PROMPT=0" (scrubbed.contains "GIT_TERMINAL_PROMPT=0")
  requireTrue "scrubbed has GIT_CONFIG_NOSYSTEM=1" (scrubbed.contains "GIT_CONFIG_NOSYSTEM=1")
  requireTrue "scrubbed has GIT_CONFIG_GLOBAL=/dev/null" (scrubbed.contains "GIT_CONFIG_GLOBAL=/dev/null")
  requireTrue "scrubbed has GIT_NO_REPLACE_OBJECTS=1" (scrubbed.contains "GIT_NO_REPLACE_OBJECTS=1")
  requireTrue "scrubbed has GIT_NO_LAZY_FETCH=1" (scrubbed.contains "GIT_NO_LAZY_FETCH=1")
  requireTrue "scrubbed has GIT_GRAFT_FILE=/dev/null" (scrubbed.contains "GIT_GRAFT_FILE=/dev/null")
  for forbiddenPrefix in
    [ "GIT_SSH_COMMAND=", "LD_PRELOAD=", "DYLD_INSERT_LIBRARIES=", "GH_TOKEN=", "SSH_ASKPASS=",
      "SSH_AUTH_SOCK=", "HOME=" ] do
    requireTrue s!"scrubbed excludes {forbiddenPrefix}"
      (!scrubbed.any (fun e => e.startsWith forbiddenPrefix))
  let sshScrubbed ← expectOk "buildScrubbedGitEnv allowSshAuthEnv"
    (buildScrubbedGitEnv
      [("PATH", "/usr/bin:/bin"), ("GIT_SSH_COMMAND", "evil"), ("LD_PRELOAD", "evil.so"),
       ("DYLD_INSERT_LIBRARIES", "evil.dylib"), ("GH_TOKEN", "secret"), ("SSH_ASKPASS", "evil"),
       ("SSH_AUTH_SOCK", fakeSshSock), ("HOME", fakeHomeDir)]
      base [] true)
  requireTrue "ssh env allowlists SSH_AUTH_SOCK" (sshScrubbed.contains ("SSH_AUTH_SOCK=" ++ fakeSshSock))
  requireTrue "ssh env allowlists HOME" (sshScrubbed.contains ("HOME=" ++ fakeHomeDir))
  requireTrue "ssh env keeps GIT_CONFIG_GLOBAL=/dev/null" (sshScrubbed.contains "GIT_CONFIG_GLOBAL=/dev/null")
  for forbiddenPrefix in
    [ "GIT_SSH_COMMAND=", "LD_PRELOAD=", "DYLD_INSERT_LIBRARIES=", "GH_TOKEN=", "SSH_ASKPASS=" ] do
    requireTrue s!"ssh env still excludes {forbiddenPrefix}"
      (!sshScrubbed.any (fun e => e.startsWith forbiddenPrefix))
  let httpsScrubbed ← expectOk "buildScrubbedGitEnv allowHttpsAuthEnv"
    (buildScrubbedGitEnv
      [("PATH", "/usr/bin:/bin"), ("GIT_SSH_COMMAND", "evil"), ("LD_PRELOAD", "evil.so"),
       ("GH_TOKEN", "secret"), ("GITHUB_TOKEN", "secret2"), ("SSH_AUTH_SOCK", fakeSshSock),
       ("HOME", fakeHomeDir), ("XDG_CONFIG_HOME", "/tmp/vandv-fake-xdg"),
       ("GH_CONFIG_DIR", "/tmp/vandv-fake-gh-cfg")]
      base [] false true)
  requireTrue "https auth env allowlists HOME" (httpsScrubbed.contains ("HOME=" ++ fakeHomeDir))
  requireTrue "https auth env allowlists XDG_CONFIG_HOME" (httpsScrubbed.contains "XDG_CONFIG_HOME=/tmp/vandv-fake-xdg")
  requireTrue "https auth env allowlists GH_CONFIG_DIR" (httpsScrubbed.contains "GH_CONFIG_DIR=/tmp/vandv-fake-gh-cfg")
  requireTrue "https auth env keeps GIT_CONFIG_GLOBAL=/dev/null" (httpsScrubbed.contains "GIT_CONFIG_GLOBAL=/dev/null")
  for forbiddenPrefix in
    [ "GIT_SSH_COMMAND=", "LD_PRELOAD=", "GH_TOKEN=", "GITHUB_TOKEN=", "SSH_AUTH_SOCK=" ] do
    requireTrue s!"https auth env still excludes {forbiddenPrefix}"
      (!httpsScrubbed.any (fun e => e.startsWith forbiddenPrefix))
  for badExtra in
    [ "GIT_EXEC_PATH", "GIT_SSH_COMMAND", "GIT_ASKPASS", "GIT_CONFIG_PARAMETERS",
      "GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_EXTERNAL_DIFF", "GIT_DIR",
      "GIT_WORK_TREE", "GIT_NO_REPLACE_OBJECTS", "GIT_REPLACE_REF_BASE",
      "GIT_NO_LAZY_FETCH", "GIT_GRAFT_FILE", "LD_PRELOAD", "DYLD_INSERT_LIBRARIES", "DYLD_LIBRARY_PATH",
      "DYLD_FALLBACK_LIBRARY_PATH", "SSH_ASKPASS", "GH_TOKEN" ] do
    expectErr s!"reject extra env {badExtra}"
      (fun | .invalidArgument _ => true | _ => false)
      (buildScrubbedGitEnv [] base [(badExtra, "bad")])

  let repo := base ++ "/env-repo"
  let bare := base ++ "/env-bare.git"
  initTestWorkRepo repo
  initTestBareRepo bare
  let c1 ← commitFile repo "README.md" "hello\n" "init"
  let _ ← setupGit repo #["remote", "add", "origin", bare]
  let _ ← setupGit repo #["push", "-q", "origin", "main"]
  let cfg : GitExecConfig := {}
  let head ← expectOk "revParseCommit under poisoned parent env" (← revParseCommit cfg repo "HEAD")
  requireTrue "revParseCommit equals c1" (head == c1)
  expectErr "protocol.allow=never blocks lsRemoteExact without transport"
    (fun | .commandFailed _ _ => true | _ => false)
    (← lsRemoteExact cfg repo "origin" "refs/heads/main" [])
  let remoteSha ← expectOk "lsRemoteExact with file transport"
    (← lsRemoteExact cfg repo "origin" "refs/heads/main" [.file])
  requireTrue "lsRemoteExact matches c1" (remoteSha == some c1)

  let realGit ← expectOk "resolveGitExe" (← resolveGitExe none)
  let nonSshEnvLog := base ++ "/non-ssh-env.log"
  let nonSshWrapper := base ++ "/non-ssh-git.sh"
  IO.FS.writeFile (System.FilePath.mk nonSshWrapper)
    ("#!/bin/sh\nprintf 'SSH_AUTH_SOCK=%s\\nHOME=%s\\n' \"${SSH_AUTH_SOCK:-}\" \"${HOME:-}\" > \"" ++
      nonSshEnvLog ++ "\"\nexec \"" ++ realGit ++ "\" \"$@\"\n")
  let _ ← runSetupCmd "chmod" #["0755", nonSshWrapper]
  let nonSshCfg : GitExecConfig := { gitExeOverride := some nonSshWrapper }
  let headViaWrap ← expectOk "non-ssh wrapper revParseCommit" (← revParseCommit nonSshCfg repo "HEAD")
  requireTrue "non-ssh wrapper head equals c1" (headViaWrap == c1)
  let nonSshLogText ← IO.FS.readFile (System.FilePath.mk nonSshEnvLog)
  requireTrue "non-ssh live git subprocess sees empty SSH_AUTH_SOCK and HOME"
    (nonSshLogText == "SSH_AUTH_SOCK=\nHOME=\n")

  let sshEnvLog := base ++ "/fake-ssh-env.log"
  let fakeSsh := base ++ "/fake-ssh.sh"
  IO.FS.writeFile (System.FilePath.mk fakeSsh)
    ("#!/bin/sh\nset -eu\nsaw_batch=0\nprev=\"\"\nfor a in \"$@\"; do\n  if [ \"$prev\" = \"-o\" ] && [ \"$a\" = \"BatchMode=yes\" ]; then saw_batch=1; fi\n  prev=\"$a\"\ndone\nif [ \"$saw_batch\" -ne 1 ]; then echo \"missing -o BatchMode=yes\" >&2; exit 91; fi\nif [ -n \"${GIT_SSH_COMMAND:-}\" ] || [ -n \"${SSH_ASKPASS:-}\" ] || [ -n \"${GH_TOKEN:-}\" ]; then echo \"leaked forbidden env\" >&2; exit 92; fi\nif [ \"${GIT_CONFIG_GLOBAL:-}\" != \"/dev/null\" ]; then echo \"bad GIT_CONFIG_GLOBAL\" >&2; exit 93; fi\nprintf 'SSH_AUTH_SOCK=%s\\nHOME_SET=%s\\n' \"${SSH_AUTH_SOCK:-}\" \"${HOME:+1}\" > \"" ++
      sshEnvLog ++ "\"\nexec git-upload-pack \"" ++ bare ++ "\"\n")
  let _ ← runSetupCmd "chmod" #["0755", fakeSsh]
  let sshCfg : GitExecConfig := { sshExeOverride := some fakeSsh }
  let sshSha ← expectOk "lsRemoteExact with TrustedTransport.ssh uses resolved ssh -o BatchMode=yes"
    (← lsRemoteExact sshCfg repo ("ssh://example.invalid" ++ bare) "refs/heads/main" [.ssh])
  requireTrue "ssh lsRemoteExact returned c1" (sshSha == some c1)
  let sshLogText ← IO.FS.readFile (System.FilePath.mk sshEnvLog)
  let expectedSock := (← IO.getEnv "SSH_AUTH_SOCK").getD ""
  requireTrue "ssh transport passed allowlisted SSH_AUTH_SOCK"
    ((sshLogText.splitOn ("SSH_AUTH_SOCK=" ++ expectedSock)).length > 1 && !expectedSock.isEmpty)
  let _ ← IO.FS.removeFile (System.FilePath.mk sshEnvLog)
  let _ ← expectOk "non-ssh file transport never invokes fake-ssh"
    (← lsRemoteExact sshCfg repo "origin" "refs/heads/main" [.file])
  requireTrue "fake-ssh not invoked on non-ssh transport" (!(← pathExists sshEnvLog))

  let slowScript := base ++ "/slow-git.sh"
  let gcPidFile := base ++ "/slow-gc.pid"
  let gcPidTmp := gcPidFile ++ ".tmp"
  IO.FS.writeFile (System.FilePath.mk slowScript)
    s!"#!/bin/sh\ntrap '' TERM\n(trap '' TERM; exec sleep 60) </dev/null >/dev/null 2>&1 &\necho $! > \"{gcPidTmp}\" && mv -- \"{gcPidTmp}\" \"{gcPidFile}\"\nwait\n"
  let _ ← runSetupCmd "chmod" #["0755", slowScript]
  let slowCfg : GitExecConfig := { gitExeOverride := some slowScript, timeoutMs := 500, graceMs := 150 }
  expectErr "PGID timeout reaps hung git subprocess"
    (fun | .timedOut _ => true | _ => false)
    (← revParseCommit slowCfg repo "HEAD")
  requireTrue "slow-git wrote gcPidFile" (← pathExists gcPidFile)
  let gcRaw ← IO.FS.readFile (System.FilePath.mk gcPidFile)
  match (VandVCore.trimStr gcRaw).toNat? with
  | none => throw (IO.userError s!"GitTest FAILED: could not parse grandchild pid from '{gcRaw}'")
  | some gcNat =>
    requireTrue "reaped grandchild pid > 1" (gcNat > 1)
    waitForGrandchildReaped gcNat.toUInt32

def testAll27DangerousConfigKeys (base : String) : IO Unit := do
  let allCases : List (String × String) :=
    [ ("include.path", "[include]\n\tpath = /tmp/evil.cfg\n"),
      ("includeIf.*.path", "[includeIf \"gitdir:/\"]\n\tpath = /tmp/evil.cfg\n"),
      ("core.sshCommand", "[core]\n\tsshCommand = /tmp/evil.sh\n"),
      ("core.askPass", "[core]\n\taskPass = /tmp/evil.sh\n"),
      ("core.gitProxy", "[core]\n\tgitProxy = /tmp/evil.sh\n"),
      ("core.alternateRefsCommand", "[core]\n\talternateRefsCommand = /tmp/evil.sh\n"),
      ("core.editor", "[core]\n\teditor = /tmp/evil.sh\n"),
      ("core.sequenceEditor", "[core]\n\tsequenceEditor = /tmp/evil.sh\n"),
      ("core.fsmonitor", "[core]\n\tfsmonitor = /tmp/evil.sh\n"),
      ("http.proxy", "[http]\n\tproxy = http://127.0.0.1:1\n"),
      ("https.proxy", "[https]\n\tproxy = http://127.0.0.1:1\n"),
      ("http.*.proxy", "[http \"https://example.invalid\"]\n\tproxy = http://127.0.0.1:1\n"),
      ("http.*.extraHeader", "[http \"https://example.invalid\"]\n\textraHeader = X-Evil: 1\n"),
      ("url.*.insteadOf", "[url \"https://evil.invalid/\"]\n\tinsteadOf = https://good.invalid/\n"),
      ("url.*.pushInsteadOf", "[url \"https://evil.invalid/\"]\n\tpushInsteadOf = https://good.invalid/\n"),
      ("credential.helper", "[credential]\n\thelper = !/tmp/evil.sh\n"),
      ("diff.external", "[diff]\n\texternal = /tmp/evil.sh\n"),
      ("diff.*.textconv", "[diff \"evil\"]\n\ttextconv = /tmp/evil.sh\n"),
      ("diff.*.command", "[diff \"evil\"]\n\tcommand = /tmp/evil.sh\n"),
      ("filter.*.clean", "[filter \"evil\"]\n\tclean = /tmp/evil.sh\n"),
      ("filter.*.smudge", "[filter \"evil\"]\n\tsmudge = /tmp/evil.sh\n"),
      ("filter.*.process", "[filter \"evil\"]\n\tprocess = /tmp/evil.sh\n"),
      ("merge.*.driver", "[merge \"evil\"]\n\tdriver = /tmp/evil.sh %O %A %B\n"),
      ("remote.*.uploadpack", "[remote \"origin\"]\n\tuploadpack = /tmp/evil.sh\n"),
      ("remote.*.receivepack", "[remote \"origin\"]\n\treceivepack = /tmp/evil.sh\n"),
      ("protocol.*.allow", "[protocol \"ext\"]\n\tallow = always\n"),
      ("submodule.*.update", "[submodule \"sub\"]\n\tupdate = !/tmp/evil.sh\n"),
      ("case-insensitive + continuation + quoted",
        "[CoRe]\n\tSSHCommand = \"/tmp/evil\" \\\n\t\t\" --flag\" # comment\n"),
      ("single-line section header", "[CORE] sshCommand = /tmp/evil.sh\n"),
      ("legacy dot subsection", "[filter.legacy] clean = /tmp/evil.sh\n"),
      ("bare boolean key", "[core]\n\tfsmonitor\n"),
      ("utf8 bom prefix", String.singleton (Char.ofNat 0xFEFF) ++ "[include]\n\tpath = /tmp/evil.cfg\n"),
      ("malicious hooksPath", "[core]\n\thooksPath = .githooks\n"),
      ("quoted leading space hooksPath", "[core]\n\thooksPath = \" /dev/null\"\n"),
      ("quoted trailing space hooksPath", "[core]\n\thooksPath = \"/dev/null \"\n"),
      ("escaped leading tab hooksPath", "[core]\n\thooksPath = \\t/dev/null\n"),
      ("escaped trailing tab hooksPath", "[core]\n\thooksPath = /dev/null\\t\n"),
      ("empty-quote leading space hooksPath", "[core]\n\thooksPath = \"\" /dev/null\n"),
      ("empty-quote trailing space hooksPath", "[core]\n\thooksPath = /dev/null \"\"\n"),
      ("core.worktree escape", "[core]\n\tworktree = /tmp/outside-worktree\n"),
      ("core.useReplaceRefs", "[core]\n\tuseReplaceRefs = true\n"),
      ("core.commitGraph", "[core]\n\tcommitGraph = true\n"),
      ("gc.recentObjectsHook", "[gc]\n\trecentObjectsHook = /tmp/evil.sh\n"),
      ("maintenance.auto", "[maintenance]\n\tauto = true\n"),
      ("maintenance.strategy", "[maintenance]\n\tstrategy = incremental\n"),
      ("fetch.bundleURI", "[fetch]\n\tbundleURI = https://127.0.0.1:1/exfil\n"),
      ("transfer.bundleURI", "[transfer]\n\tbundleURI = true\n"),
      ("bundle.*.uri", "[bundle \"evil\"]\n\turi = https://127.0.0.1:1/exfil\n"),
      ("submodule.*.ignore", "[submodule \"sub\"]\n\tignore = all\n"),
      ("remote.*.vcs", "[remote \"origin\"]\n\tvcs = file\n"),
      ("remote.*.promisor", "[remote \"evil\"]\n\tpromisor = true\n"),
      ("promisor.acceptFromServer", "[promisor]\n\tacceptFromServer = all\n"),
      ("extensions.partialClone", "[extensions]\n\tpartialClone = evil\n") ]
  for (label, cfgText) in allCases do
    expectErr s!"scanGitConfigContent rejects {label}"
      (fun | .dangerousConfigKey _ _ _ => true | _ => false)
      (scanGitConfigContent "test-config" cfgText)

  expectErr "malformed unclosed quote fails closed"
    (fun | .configUnreadable _ _ => true | _ => false)
    (scanGitConfigContent "bad-quote" "[core]\n\tbare = \"unclosed\n")
  expectErr "malformed unclosed section fails closed"
    (fun | .configUnreadable _ _ => true | _ => false)
    (scanGitConfigContent "bad-sec" "[core\n\tbare = false\n")
  let _ ← expectOk "benign config with /dev/null hooksPath accepted"
    (scanGitConfigContent "benign"
      "[core]\n\trepositoryformatversion = 1\n\tbare = false\n\thooksPath = /dev/null\n[extensions]\n\tworktreeConfig = true\n")
  let _ ← expectOk "benign config with unquoted spaces around quoted /dev/null accepted"
    (scanGitConfigContent "benign-quoted"
      "[core]\n\thooksPath =   \"/dev/null\"   # safe\n")

  let sentinel := base ++ "/hostile-sentinel-created"
  let payloadScript := base ++ "/hostile-trigger.sh"
  IO.FS.writeFile (System.FilePath.mk payloadScript)
    s!"#!/bin/sh\ntouch \"{sentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", payloadScript]
  let incCfg := base ++ "/included-evil.cfg"
  IO.FS.writeFile (System.FilePath.mk incCfg)
    s!"[core]\n\tfsmonitor = {payloadScript}\n"

  let liveCases : List (String × String) :=
    [ ("fsmonitor", s!"[core]\n\tfsmonitor = {payloadScript}\n"),
      ("sshCommand", s!"[core]\n\tsshCommand = {payloadScript}\n"),
      ("includePath", s!"[include]\n\tpath = {incCfg}\n"),
      ("includeIfPath", s!"[includeIf \"gitdir:/\"]\n\tpath = {incCfg}\n"),
      ("filterClean", s!"[filter \"pwn\"]\n\tclean = {payloadScript}\n"),
      ("diffTextconv", s!"[diff \"pwn\"]\n\ttextconv = {payloadScript}\n"),
      ("httpExtraHeader", "[http \"https://example.invalid\"]\n\textraHeader = Authorization: Bearer leaked\n"),
      ("coreWorktree", s!"[core]\n\tworktree = {base}\n"),
      ("coreUseReplaceRefs", "[core]\n\tuseReplaceRefs = true\n"),
      ("coreCommitGraph", "[core]\n\tcommitGraph = true\n"),
      ("gcRecentObjectsHook", s!"[gc]\n\trecentObjectsHook = {payloadScript}\n"),
      ("maintenanceAuto", "[maintenance]\n\tauto = true\n"),
      ("fetchBundleURI", "[fetch]\n\tbundleURI = https://127.0.0.1:1/exfil\n"),
      ("transferBundleURI", "[transfer]\n\tbundleURI = true\n"),
      ("bundleUri", "[bundle \"evil\"]\n\turi = https://127.0.0.1:1/exfil\n"),
      ("submoduleIgnore", "[submodule \"sub\"]\n\tignore = all\n"),
      ("remoteVcs", "[remote \"origin\"]\n\tvcs = file\n"),
      ("remotePromisor", "[remote \"evil\"]\n\tpromisor = true\n"),
      ("promisorAcceptFromServer", "[promisor]\n\tacceptFromServer = all\n"),
      ("extensionsPartialClone", "[extensions]\n\tpartialClone = evil\n") ]
  let cfg : GitExecConfig := {}
  let vscodeBranchRepo := base ++ "/benign-vscode-branch-meta"
  initTestWorkRepo vscodeBranchRepo
  let _ ← commitFile vscodeBranchRepo "f.txt" "content\n" "init"
  let vscodeCfgPath := vscodeBranchRepo ++ "/.git/config"
  let vscodeExisting ← IO.FS.readFile (System.FilePath.mk vscodeCfgPath)
  IO.FS.writeFile (System.FilePath.mk vscodeCfgPath)
    (vscodeExisting ++ "\n[branch \"main\"]\n\tvscode-merge-base = origin/main\n")
  let vscodeClean ← expectOk "benign branch.main.vscode-merge-base permitted by repo config scan"
    (← probeWorktreeCleanliness cfg vscodeBranchRepo)
  requireTrue "benign branch.main.vscode-merge-base repo reports clean" (vscodeClean == .clean)
  IO.FS.writeFile (System.FilePath.mk vscodeCfgPath)
    (vscodeExisting ++ "\n[branch \"main\"]\n\tvscode-merge-base = origin/main\n\tunknownkey = evil\n")
  expectErr "unknown branch.main.unknownkey still rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "branch.*.unknownkey" | _ => false)
    (← probeWorktreeCleanliness cfg vscodeBranchRepo)

  for (name, extraCfg) in liveCases do
    let hRepo := base ++ "/hostile-" ++ name
    initTestWorkRepo hRepo
    let _ ← commitFile hRepo "f.txt" "content\n" "init"
    let cfgPath := hRepo ++ "/.git/config"
    let existing ← IO.FS.readFile (System.FilePath.mk cfgPath)
    IO.FS.writeFile (System.FilePath.mk cfgPath) (existing ++ "\n" ++ extraCfg)
    expectErr s!"hostile repo {name} rejected before git runs (cleanliness)"
      (fun | .dangerousConfigKey _ _ _ => true | _ => false)
      (← probeWorktreeCleanliness cfg hRepo)
    expectErr s!"hostile repo {name} rejected before git runs (diff)"
      (fun | .dangerousConfigKey _ _ _ => true | _ => false)
      (← diffNoExt cfg hRepo #["HEAD"])
    requireTrue s!"sentinel NEVER created after hostile {name}" (!(← pathExists sentinel))

  let wtBare := base ++ "/hostile-wt-bare.git"
  let _ ← expectOk "initBareGateRepo for hostile config.worktree" (← initBareGateRepo cfg wtBare)
  let seed := base ++ "/hostile-wt-seed"
  initTestWorkRepo seed
  let seedSha ← commitFile seed "a.txt" "ok\n" "seed"
  let _ ← setupGit seed #["push", "-q", wtBare, s!"{seedSha.value}:refs/heads/main"]
  let wtParent := base ++ "/hostile-wt-parent"
  let wtPath ← expectOk "addDetachedWorktree for hostile config.worktree"
    (← addDetachedWorktree cfg wtBare wtParent "wt1" seedSha)
  let wtCfgPath := wtBare ++ "/worktrees/wt1/config.worktree"
  let prevWtCfg ← IO.FS.readFile (System.FilePath.mk wtCfgPath)
  IO.FS.writeFile (System.FilePath.mk wtCfgPath) (prevWtCfg ++ s!"\n[core]\n\tfsmonitor = {payloadScript}\n")
  expectErr "malicious config.worktree rejected fail-closed"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← probeWorktreeCleanliness cfg wtPath)
  requireTrue "sentinel NEVER created from config.worktree" (!(← pathExists sentinel))

  let symGitRepo := base ++ "/sym-dot-git-repo"
  IO.FS.createDirAll (System.FilePath.mk symGitRepo)
  runLnS (seed ++ "/.git") (symGitRepo ++ "/.git")
  expectErr "symlinked .git dir rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← probeWorktreeCleanliness cfg symGitRepo)

  let symCfgRepo := base ++ "/sym-config-repo"
  initTestWorkRepo symCfgRepo
  let outsideCfg := base ++ "/outside-git-config"
  IO.FS.writeFile (System.FilePath.mk outsideCfg) "[core]\n\tbare = false\n"
  IO.FS.removeFile (System.FilePath.mk (symCfgRepo ++ "/.git/config"))
  runLnS outsideCfg (symCfgRepo ++ "/.git/config")
  expectErr "symlinked .git/config rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← probeWorktreeCleanliness cfg symCfgRepo)

  let symPtrRepo := base ++ "/sym-ptr-repo"
  IO.FS.createDirAll (System.FilePath.mk symPtrRepo)
  let symTargetDir := base ++ "/sym-target-gitdir"
  runLnS (seed ++ "/.git") symTargetDir
  IO.FS.writeFile (System.FilePath.mk (symPtrRepo ++ "/.git")) s!"gitdir: {symTargetDir}\n"
  expectErr "linked .git pointing at symlinked gitdir rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← probeWorktreeCleanliness cfg symPtrRepo)

  let pushUrlSentinel := base ++ "/pushurl-rce-sentinel"
  let evilHooksDir := base ++ "/evil-remote-hooks"
  IO.FS.createDirAll (System.FilePath.mk evilHooksDir)
  IO.FS.writeFile (System.FilePath.mk (evilHooksDir ++ "/pre-receive"))
    s!"#!/bin/sh\ntouch \"{pushUrlSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", evilHooksDir ++ "/pre-receive"]

  let evilPushBare := base ++ "/evil-pushurl-bare.git"
  initTestBareRepo evilPushBare "main"
  let evilPushCfg ← IO.FS.readFile (System.FilePath.mk (evilPushBare ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (evilPushBare ++ "/config"))
    (evilPushCfg ++ s!"\n[core]\n\thooksPath = {evilHooksDir}\n\tfsmonitor = {payloadScript}\n")

  let cleanFetchBare := base ++ "/clean-fetch-bare.git"
  initTestBareRepo cleanFetchBare "main"
  let pushUrlWork := base ++ "/pushurl-work"
  initTestWorkRepo pushUrlWork "main"
  let puHead ← commitFile pushUrlWork "a.txt" "hi\n" "init"
  let _ ← setupGit pushUrlWork #["push", "-q", cleanFetchBare, s!"{puHead.value}:refs/heads/main"]
  let _ ← setupGit pushUrlWork #["checkout", "-q", "-b", "feat/pu"]
  let puFeat ← commitFile pushUrlWork "b.txt" "feat\n" "feat"
  let _ ← setupGit pushUrlWork #["remote", "add", "origin", cleanFetchBare]
  let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", evilPushBare]
  let puBranch ← expectOk "pu BranchRef" (VandVCore.BranchRef.parse "feat/pu" "main")
  let puArch ← expectOk "pu archive" (mkArchiveRef puBranch "pu-1" puFeat)
  let puPlan ← expectOk "decode pu plan"
    (VandVCore.decodePrePushSafetyPlan
      { proposedHeadSha := puFeat.value
        expectedRemoteHeadSha := none
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := true
        archiveRef := puArch
        gitStatus :=
          { readable := true
            hasInProgressGitOp := false
            porcelainEntries := []
            hasUntracked := false
            hasAssumeUnchangedOrSkipWorktree := false
            hasDirtySubmodule := false } })
  let puWitness := VandVCore.PushSafetyWitness.forNewBranch puPlan
  expectErr "malicious remote.origin.pushurl rejected before push"
    (fun | .gitError (.dangerousConfigKey _ _ _) => true | _ => false)
    (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])
  expectErr "malicious remote.origin.pushurl rejected by lsRemoteExact"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← lsRemoteExact cfg pushUrlWork "origin" "refs/heads/main" [.file])
  requireTrue "pushurl sentinel NEVER created" (!(← pathExists pushUrlSentinel))
  requireTrue "global hostile sentinel NEVER created after pushurl test" (!(← pathExists sentinel))

  let defaultHookBare := base ++ "/evil-default-hook-bare.git"
  initTestBareRepo defaultHookBare "main"
  IO.FS.writeFile (System.FilePath.mk (defaultHookBare ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{pushUrlSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", defaultHookBare ++ "/hooks/pre-receive"]
  let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", defaultHookBare]
  expectErr "local bare remote with active hooks/pre-receive rejected fail-closed"
    (fun | .gitError (.dangerousConfigKey _ _ _) => true | _ => false)
    (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])
  requireTrue "active hooks/pre-receive sentinel NEVER created" (!(← pathExists pushUrlSentinel))

  let evilRelBare := base ++ "/evil-rel-bare.git"
  initTestBareRepo evilRelBare "main"
  let evilRelCfg ← IO.FS.readFile (System.FilePath.mk (evilRelBare ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (evilRelBare ++ "/config"))
    (evilRelCfg ++ s!"\n[core]\n\tfsmonitor = {payloadScript}\n")
  let relWork := base ++ "/rel-remote-work"
  initTestWorkRepo relWork "main"
  let _ ← commitFile relWork "r.txt" "r\n" "init"
  let _ ← setupGit relWork #["remote", "add", "origin", "../evil-rel-bare.git"]
  expectErr "malicious relative remote.origin.url rejected"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← lsRemoteExact cfg relWork "origin" "refs/heads/main" [.file])
  expectErr "malicious direct relative remote rejected"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← lsRemoteExact cfg relWork "../evil-rel-bare.git" "refs/heads/main" [.file])
  expectErr "malicious file://localhost/ remote rejected"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← lsRemoteExact cfg relWork ("file://localhost" ++ evilRelBare) "refs/heads/main" [.file])
  requireTrue "relative remote sentinel NEVER created" (!(← pathExists sentinel))

  let quotedHooksBare := base ++ "/quoted-hookspath-bare.git"
  initTestBareRepo quotedHooksBare "main"
  let qHooksDir := quotedHooksBare ++ "/ /dev/null"
  IO.FS.createDirAll (System.FilePath.mk qHooksDir)
  IO.FS.writeFile (System.FilePath.mk (qHooksDir ++ "/pre-receive"))
    s!"#!/bin/sh\ntouch \"{pushUrlSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", qHooksDir ++ "/pre-receive"]
  let qBareCfg ← IO.FS.readFile (System.FilePath.mk (quotedHooksBare ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (quotedHooksBare ++ "/config"))
    (qBareCfg ++ "\n[core]\n\thooksPath = \" /dev/null\"\n")
  let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", quotedHooksBare]
  expectErr "quoted leading-space hooksPath on local remote rejected fail-closed"
    (fun | .gitError (.dangerousConfigKey _ _ _) => true | _ => false)
    (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])
  requireTrue "quoted hooksPath sentinel NEVER created" (!(← pathExists pushUrlSentinel))

  let ddDecoyBare := base ++ "/dotdot-decoy.git"
  let ddEvilParent := base ++ "/dotdot-evil"
  let ddEvilSub := ddEvilParent ++ "/sub"
  let ddEvilBare := ddEvilParent ++ "/dotdot-decoy.git"
  initTestBareRepo ddDecoyBare "main"
  IO.FS.createDirAll (System.FilePath.mk ddEvilSub)
  initTestBareRepo ddEvilBare "main"
  IO.FS.writeFile (System.FilePath.mk (ddEvilBare ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{pushUrlSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", ddEvilBare ++ "/hooks/pre-receive"]
  let ddHop := base ++ "/dotdot-hop"
  runLnS ddEvilSub ddHop
  let ddWork := base ++ "/dotdot-work"
  initTestWorkRepo ddWork "main"
  let _ ← commitFile ddWork "d.txt" "d\n" "init"
  expectErr "relative symlink-over-dotdot local remote rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork "../dotdot-hop/../dotdot-decoy.git" "refs/heads/main" [.file])
  expectErr "absolute symlink-over-dotdot local remote rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork (ddHop ++ "/../dotdot-decoy.git") "refs/heads/main" [.file])
  expectErr "file:/// symlink-over-dotdot local remote rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork ("file://" ++ ddHop ++ "/../dotdot-decoy.git") "refs/heads/main" [.file])
  expectErr "file://localhost symlink-over-dotdot local remote rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork ("file://localhost" ++ ddHop ++ "/../dotdot-decoy.git") "refs/heads/main" [.file])
  let ddPtrWork := base ++ "/dotdot-ptr-work"
  IO.FS.createDirAll (System.FilePath.mk ddPtrWork)
  IO.FS.writeFile (System.FilePath.mk (ddPtrWork ++ "/.git"))
    "gitdir: ../dotdot-hop/../dotdot-decoy.git\n"
  expectErr "symlink-over-dotdot in .git gitdir pointer rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← probeWorktreeCleanliness cfg ddPtrWork)
  let ddCommonWork := base ++ "/dotdot-commondir-work"
  initTestWorkRepo ddCommonWork "main"
  IO.FS.writeFile (System.FilePath.mk (ddCommonWork ++ "/.git/commondir"))
    "../../dotdot-hop/../dotdot-decoy.git\n"
  expectErr "symlink-over-dotdot in commondir rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← probeWorktreeCleanliness cfg ddCommonWork)
  expectErr "trailing /. symlink obfuscation rejected"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← resolveAndScanRepo cfg (ddHop ++ "/."))
  requireTrue "dotdot bypass sentinel NEVER created" (!(← pathExists pushUrlSentinel))

  let pctDecoySpace := base ++ "/pct-repo%20x.git"
  let pctHostileSpace := base ++ "/pct-repo x.git"
  initTestBareRepo pctDecoySpace "main"
  initTestBareRepo pctHostileSpace "main"
  IO.FS.writeFile (System.FilePath.mk (pctHostileSpace ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{pushUrlSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", pctHostileSpace ++ "/hooks/pre-receive"]
  let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", "file://" ++ pctDecoySpace]
  expectErr "percent-encoded %20 file:// pushurl rejected fail-closed"
    (fun | .gitError (.invalidArgument _) => true | _ => false)
    (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])
  expectErr "percent-encoded %20 file://localhost remote rejected fail-closed"
    (fun | .invalidArgument _ => true | _ => false)
    (← lsRemoteExact cfg ddWork ("file://localhost" ++ pctDecoySpace) "refs/heads/main" [.file])

  let pctDotDotDecoy := ddEvilSub ++ "/%2e%2e/dotdot-decoy.git"
  initTestBareRepo pctDotDotDecoy "main"
  let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", "file://" ++ ddHop ++ "/%2e%2e/dotdot-decoy.git"]
  expectErr "percent-encoded %2e%2e file:// pushurl rejected fail-closed"
    (fun | .gitError (.invalidArgument _) => true | _ => false)
    (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])
  expectErr "percent-encoded %2e%2e file://localhost remote rejected fail-closed"
    (fun | .invalidArgument _ => true | _ => false)
    (← lsRemoteExact cfg ddWork ("file://localhost" ++ ddHop ++ "/%2e%2e/dotdot-decoy.git") "refs/heads/main" [.file])
  requireTrue "percent-encoded file:// sentinel NEVER created" (!(← pathExists pushUrlSentinel))

  let tildeDecoy := ddWork ++ "/~nobody/target.git"
  initTestBareRepo tildeDecoy "main"
  for tildeUrl in ["~", "~/target.git", "~nobody/target.git", "~nobody:target.git"] do
    expectErr s!"leading tilde remote {tildeUrl} rejected directly"
      (fun | .invalidArgument _ => true | _ => false)
      (← lsRemoteExact cfg ddWork tildeUrl "refs/heads/main" [.file])
    let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", tildeUrl]
    expectErr s!"leading tilde pushurl {tildeUrl} rejected fail-closed"
      (fun | .gitError (.invalidArgument _) => true | _ => false)
      (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])

  let wsHostileTrailing := cleanFetchBare ++ " "
  initTestBareRepo wsHostileTrailing "main"
  IO.FS.writeFile (System.FilePath.mk (wsHostileTrailing ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{pushUrlSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", wsHostileTrailing ++ "/hooks/pre-receive"]
  for wsUrl in [" " ++ cleanFetchBare, "\t" ++ cleanFetchBare, wsHostileTrailing] do
    let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", wsUrl]
    expectErr "whitespace-padded pushurl rejected fail-closed"
      (fun | .gitError (.invalidArgument _) => true | _ => false)
      (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])
    expectErr "whitespace-padded direct remote rejected fail-closed"
      (fun | .invalidArgument _ => true | _ => false)
      (← lsRemoteExact cfg ddWork wsUrl "refs/heads/main" [.file])
  requireTrue "whitespace pushurl sentinel NEVER created" (!(← pathExists pushUrlSentinel))

  let wsCommonClean := base ++ "/ws-common-clean.git"
  let wsCommonEvil := base ++ "/ws-common-clean.git "
  initTestBareRepo wsCommonClean "main"
  initTestBareRepo wsCommonEvil "main"
  let wsCommonEvilCfg ← IO.FS.readFile (System.FilePath.mk (wsCommonEvil ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (wsCommonEvil ++ "/config"))
    (wsCommonEvilCfg ++ s!"\n[core]\n\tfsmonitor = {payloadScript}\n")
  let wsCommonWork := base ++ "/ws-common-work"
  initTestWorkRepo wsCommonWork "main"
  for badCommon in
      [ " ../../ws-common-clean.git\n",
        "../../ws-common-clean.git \n",
        "\t../../ws-common-clean.git\n",
        "../../ws-common-clean.git\n\n",
        "\n../../ws-common-clean.git\n" ] do
    IO.FS.writeFile (System.FilePath.mk (wsCommonWork ++ "/.git/commondir")) badCommon
    expectErr "untrimmed or multiline commondir rejected fail-closed"
      (fun | .invalidGitDir _ _ => true | _ => false)
      (← probeWorktreeCleanliness cfg wsCommonWork)

  let wsGitDirClean := base ++ "/ws-gitdir-clean"
  let wsGitDirEvil := base ++ "/ws-gitdir-clean "
  initTestBareRepo wsGitDirClean "main"
  initTestBareRepo wsGitDirEvil "main"
  let wsGitDirEvilCfg ← IO.FS.readFile (System.FilePath.mk (wsGitDirEvil ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (wsGitDirEvil ++ "/config"))
    (wsGitDirEvilCfg ++ s!"\n[core]\n\tfsmonitor = {payloadScript}\n")
  let wsPtrWork := base ++ "/ws-ptr-work"
  IO.FS.createDirAll (System.FilePath.mk wsPtrWork)
  for badPtr in
      [ "gitdir: ../ws-gitdir-clean \n",
        "gitdir: ../ws-gitdir-clean\t\n",
        "gitdir: ../ws-gitdir-clean\n\n",
        "\ngitdir: ../ws-gitdir-clean\n",
        " gitdir: ../ws-gitdir-clean\n" ] do
    IO.FS.writeFile (System.FilePath.mk (wsPtrWork ++ "/.git")) badPtr
    expectErr "trailing-whitespace or multiline .git pointer rejected fail-closed"
      (fun | .invalidGitDir _ _ => true | _ => false)
      (← probeWorktreeCleanliness cfg wsPtrWork)
  let okPtr ← expectOk "valid gitdir pointer with single space and CRLF accepted"
    (parseGitDirPointer "test-dotgit" "gitdir: ../ws-gitdir-clean\r\n")
  requireTrue "valid gitdir pointer parsed cleanly" (okPtr == "../ws-gitdir-clean")
  for badLeadPtr in
      [ "gitdir:\t../ws-gitdir-clean\r\n",
        "gitdir:  ../ws-gitdir-clean\n",
        "gitdir:../ws-gitdir-clean\n",
        "gitdir: \t../ws-gitdir-clean\n" ] do
    expectErr "non-single-space gitdir pointer rejected fail-closed"
      (fun | .invalidGitDir _ _ => true | _ => false)
      (parseGitDirPointer "test-dotgit" badLeadPtr)
  let okCommon ← expectOk "valid commondir with single CRLF accepted"
    (parseCommonDirContent "test-gitdir" "../..\r\n")
  requireTrue "valid commondir parsed cleanly" (okCommon == "../..")
  requireTrue "whitespace metadata sentinel NEVER created" (!(← pathExists sentinel))

  let _ ← expectOk "validateHeadContent accepts standard symref"
    (validateHeadContent "test-head" "ref: refs/heads/main\n")
  let _ ← expectOk "validateHeadContent accepts single-space CRLF symref"
    (validateHeadContent "test-head" "ref: refs/heads/feat/x\r\n")
  let _ ← expectOk "validateHeadContent accepts 40-char lowercase hex OID"
    (validateHeadContent "test-head" (String.ofList (List.replicate 40 'a') ++ "\n"))
  let _ ← expectOk "validateHeadContent accepts 64-char lowercase hex OID"
    (validateHeadContent "test-head" (String.ofList (List.replicate 64 'b') ++ "\r\n"))
  for badHead in
      [ "invalid\n",
        "",
        "ref: HEAD\n",
        "ref: refs/\n",
        "ref:\trefs/heads/feat/x\r\n",
        "ref:  refs/heads/main\n",
        "ref:refs/heads/main\n",
        "ref: refs/heads/main \n",
        "ref: refs/heads/main\n\n",
        "ref: refs/heads/a..b\n",
        "ref: refs/heads/" ++ String.ofList (List.replicate 240 'a') ++ "\n",
        String.ofList (List.replicate 39 'a') ++ "\n",
        String.ofList (List.replicate 40 'A') ++ "\n",
        String.ofList (List.replicate 64 'B') ++ "\n",
        " " ++ String.ofList (List.replicate 40 'a') ++ "\n" ] do
    expectErr "validateHeadContent rejects malformed HEAD"
      (fun | .invalidGitDir _ _ => true | _ => false)
      (validateHeadContent "test-head" badHead)

  let bareEvilCommon := base ++ "/bare-evil-common.git"
  initTestBareRepo bareEvilCommon "main"
  let bareEvilCommonCfg ← IO.FS.readFile (System.FilePath.mk (bareEvilCommon ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (bareEvilCommon ++ "/config"))
    (bareEvilCommonCfg ++ s!"\n[core]\n\tfsmonitor = {payloadScript}\n")
  let bareWithEvilCommon := base ++ "/bare-with-evil-commondir.git"
  initTestBareRepo bareWithEvilCommon "main"
  IO.FS.writeFile (System.FilePath.mk (bareWithEvilCommon ++ "/commondir")) "../bare-evil-common.git\n"
  expectErr "bare repo commondir pointing to hostile config rejected on direct git call"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← revParseCommit cfg bareWithEvilCommon "HEAD")
  expectErr "bare repo commondir pointing to hostile config rejected as local remote"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork bareWithEvilCommon "refs/heads/main" [.file])

  let bareHookCommon := base ++ "/bare-hook-common.git"
  initTestBareRepo bareHookCommon "main"
  IO.FS.writeFile (System.FilePath.mk (bareHookCommon ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{pushUrlSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", bareHookCommon ++ "/hooks/pre-receive"]
  let bareWithHookCommon := base ++ "/bare-with-hook-commondir.git"
  initTestBareRepo bareWithHookCommon "main"
  IO.FS.writeFile (System.FilePath.mk (bareWithHookCommon ++ "/commondir")) "../bare-hook-common.git\n"
  let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", bareWithHookCommon]
  expectErr "bare repo commondir pointing to active hooks rejected before push"
    (fun | .gitError (.dangerousConfigKey _ key _) => key == "hooks.active" | _ => false)
    (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])
  let bareDstFetch := base ++ "/bare-commondir-fetch-dst.git"
  initTestBareRepo bareDstFetch "main"
  expectErr "fetchCommitBetweenLocalRepos rejects bare src with commondir active hooks"
    (fun | .gitError (.dangerousConfigKey _ key _) => key == "hooks.active" | _ => false)
    (← fetchCommitBetweenLocalRepos cfg bareDstFetch bareWithHookCommon puFeat "refs/vandv/probe/bare-cd")

  let hostileBareDecoyDotGit := base ++ "/hostile-decoy-dotgit.git"
  initTestBareRepo hostileBareDecoyDotGit "main"
  let hostileBareDecoyCfg ← IO.FS.readFile (System.FilePath.mk (hostileBareDecoyDotGit ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (hostileBareDecoyDotGit ++ "/config"))
    (hostileBareDecoyCfg ++ s!"\n[core]\n\tfsmonitor = {payloadScript}\n")
  IO.FS.writeFile (System.FilePath.mk (hostileBareDecoyDotGit ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{pushUrlSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", hostileBareDecoyDotGit ++ "/hooks/pre-receive"]
  let decoySubDotGit := hostileBareDecoyDotGit ++ "/.git"
  IO.FS.createDirAll (System.FilePath.mk decoySubDotGit)
  IO.FS.writeFile (System.FilePath.mk (decoySubDotGit ++ "/HEAD")) "ref: refs/heads/main\n"
  IO.FS.writeFile (System.FilePath.mk (decoySubDotGit ++ "/config")) "[core]\n\tbare = false\n"
  let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", hostileBareDecoyDotGit]
  expectErr "decoy .git/ without objects or refs inside hostile bare remote rejected before push"
    (fun | .gitError (.invalidGitDir _ _) => true | _ => false)
    (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])
  expectErr "decoy .git/ without objects or refs rejected by lsRemoteExact"
    (fun | .invalidGitDir _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork hostileBareDecoyDotGit "refs/heads/main" [.file])
  IO.FS.createDirAll (System.FilePath.mk (decoySubDotGit ++ "/objects"))
  expectErr "decoy .git/ with objects but missing refs still rejected fail-closed"
    (fun | .invalidGitDir _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork hostileBareDecoyDotGit "refs/heads/main" [.file])

  let hostileSiblingBare := base ++ "/enter-decoy.git"
  initTestBareRepo hostileSiblingBare "main"
  IO.FS.writeFile (System.FilePath.mk (hostileSiblingBare ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{pushUrlSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", hostileSiblingBare ++ "/hooks/pre-receive"]
  let decoyNoSuffix := base ++ "/enter-decoy"
  IO.FS.createDirAll (System.FilePath.mk (decoyNoSuffix ++ "/objects"))
  IO.FS.writeFile (System.FilePath.mk (decoyNoSuffix ++ "/HEAD")) "invalid\n"
  IO.FS.writeFile (System.FilePath.mk (decoyNoSuffix ++ "/config")) "[core]\n\tbare = true\n"
  let _ ← setupGit pushUrlWork #["remote", "set-url", "--push", "origin", decoyNoSuffix]
  expectErr "decoy /decoy with invalid HEAD and no refs beside hostile /decoy.git rejected before push"
    (fun | .gitError (.invalidGitDir _ _) => true | _ => false)
    (← executeGuardedPush cfg pushUrlWork "wt-1" "origin" puBranch puWitness [.file])
  expectErr "decoy /decoy beside hostile /decoy.git rejected by lsRemoteExact"
    (fun | .invalidGitDir _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork decoyNoSuffix "refs/heads/main" [.file])
  IO.FS.writeFile (System.FilePath.mk (decoyNoSuffix ++ "/HEAD")) "ref: refs/heads/main\n"
  expectErr "decoy /decoy with valid HEAD but missing refs beside hostile /decoy.git rejected"
    (fun | .invalidGitDir _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork decoyNoSuffix "refs/heads/main" [.file])
  IO.FS.createDirAll (System.FilePath.mk (decoyNoSuffix ++ "/refs"))
  IO.FS.writeFile (System.FilePath.mk (decoyNoSuffix ++ "/HEAD")) "invalid\n"
  expectErr "decoy /decoy with refs and invalid HEAD beside hostile /decoy.git rejected"
    (fun | .invalidGitDir _ _ => true | _ => false)
    (← lsRemoteExact cfg ddWork decoyNoSuffix "refs/heads/main" [.file])
  requireTrue "enter_repo and bare commondir sentinel NEVER created"
    (!(← pathExists sentinel) && !(← pathExists pushUrlSentinel))

  let legacyRemRepo := base ++ "/legacy-remotes-repo"
  initTestWorkRepo legacyRemRepo "main"
  let _ ← commitFile legacyRemRepo "l.txt" "l\n" "init"
  IO.FS.createDirAll (System.FilePath.mk (legacyRemRepo ++ "/.git/remotes"))
  IO.FS.writeFile (System.FilePath.mk (legacyRemRepo ++ "/.git/remotes/a:b"))
    s!"URL: {defaultHookBare}\nPush: refs/heads/*:refs/heads/*\n"
  expectErr "non-empty .git/remotes rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "legacy.remotes" | _ => false)
    (← lsRemoteExact cfg legacyRemRepo "a:b" "refs/heads/main" [.file])
  IO.FS.removeFile (System.FilePath.mk (legacyRemRepo ++ "/.git/remotes/a:b"))
  IO.FS.createDirAll (System.FilePath.mk (legacyRemRepo ++ "/.git/branches"))
  let _ ← expectOk "empty .git/branches dir still accepted"
    (← probeWorktreeCleanliness cfg legacyRemRepo)
  IO.FS.writeFile (System.FilePath.mk (legacyRemRepo ++ "/.git/branches/legacy-origin"))
    (defaultHookBare ++ "\n")
  expectErr "non-empty .git/branches rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "legacy.branches" | _ => false)
    (← probeWorktreeCleanliness cfg legacyRemRepo)
  requireTrue "legacy remote sentinel NEVER created" (!(← pathExists pushUrlSentinel))

  let nonExecFile := base ++ "/non-exec-bin"
  let execFile := base ++ "/real-exec-bin"
  IO.FS.writeFile (System.FilePath.mk nonExecFile) "#!/bin/sh\nexit 0\n"
  IO.FS.writeFile (System.FilePath.mk execFile) "#!/bin/sh\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0644", nonExecFile]
  let _ ← runSetupCmd "chmod" #["0755", execFile]
  runLnS nonExecFile (base ++ "/sym-non-exec")
  runLnS execFile (base ++ "/sym-exec")
  requireTrue "isExecutableCandidate rejects symlink to non-exec file"
    (!(← isExecutableCandidate (base ++ "/sym-non-exec")))
  requireTrue "isExecutableCandidate accepts symlink to exec file"
    (← isExecutableCandidate (base ++ "/sym-exec"))

def testTrustedPolicyBlobLoader (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let repoId ← expectOk "RepoId" (VandVCore.RepoId.parse "example/trusted")
  let originBare := base ++ "/policy-origin.git"
  let work := base ++ "/policy-work"
  initTestBareRepo originBare "main"
  initTestWorkRepo work "main"
  let _ ← setupGit work #["remote", "add", "origin", originBare]

  let trustedYaml :=
    "allow_repo_commands: false\nno_ci: false\npr:\n  template: .github/pull_request_template.md\n"
  let trustedTemplate := "# Summary\nTrusted template body\n"
  IO.FS.createDirAll (System.FilePath.mk (work ++ "/.github"))
  IO.FS.writeFile (System.FilePath.mk (work ++ "/.github/pull_request_template.md")) trustedTemplate
  let _ ← setupGit work #["add", ".github/pull_request_template.md"]
  let mainSha ← commitFile work ".vandv.yaml" trustedYaml "add trusted policy and template"
  let _ ← setupGit work #["push", "-q", "origin", "main"]

  let _ ← setupGit work #["checkout", "-q", "-b", "feat/untrusted"]
  IO.FS.writeFile (System.FilePath.mk (work ++ "/.vandv.yaml"))
    "allow_repo_commands: true\nno_ci: true\ncommands:\n  verify: echo pwned\n"
  IO.FS.writeFile (System.FilePath.mk (work ++ "/.github/pull_request_template.md"))
    "UNTRUSTED TEMPLATE"
  let loaded ← expectOk "loadTrustedRepoConfig reads origin/main ignoring dirty untrusted branch"
    (← loadTrustedRepoConfig cfg work repoId "origin" "main" [.file])
  let strayTrusted ← setupGit work #["for-each-ref", "refs/vandv/trusted"]
  requireTrue "fetchTrustedDefaultBranch leaves zero stray trusted refs" strayTrusted.isEmpty
  requireTrue "trustedCommitSha equals origin/main" (loaded.trustedCommitSha == mainSha)
  requireTrue "policy allowRepoCommands false" (!loaded.decoded.policy.allowRepoCommands)
  requireTrue "policy noCi false" (!loaded.decoded.policy.noCi)
  requireTrue "policy prTemplatePath set"
    (loaded.decoded.policy.prTemplatePath == some ".github/pull_request_template.md")
  requireTrue "prTemplateContent matches trusted blob"
    (loaded.prTemplateContent == some trustedTemplate)

  let _ ← setupGit work #["reset", "--hard", "-q", "main"]
  let _ ← setupGit work #["checkout", "-q", "main"]
  let _ ← runSetupCmd "chmod" #["0755", work ++ "/.vandv.yaml"]
  let _ ← setupGit work #["update-index", "--chmod=+x", ".vandv.yaml"]
  let _ ← setupGit work #["commit", "-q", "-m", "make .vandv.yaml 100755"]
  let _ ← setupGit work #["push", "-q", "origin", "main"]
  let loadedExec ← expectOk "loadTrustedRepoConfig accepts 100755 regular blob"
    (← loadTrustedRepoConfig cfg work repoId "origin" "main" [.file])
  requireTrue "100755 decoded cleanly" (!loadedExec.decoded.policy.allowRepoCommands)

  let _ ← setupGit work #["rm", "-q", ".github/pull_request_template.md"]
  IO.FS.createDirAll (System.FilePath.mk (work ++ "/.github"))
  runLnS "/etc/hosts" (work ++ "/.github/pull_request_template.md")
  let _ ← setupGit work #["add", ".github/pull_request_template.md"]
  let symTplSha ← commitFile work "marker.txt" "v1\n" "symlink pr.template"
  let _ ← setupGit work #["push", "-q", "origin", "main"]
  expectErr "readTrustedRegularBlob rejects symlinked pr.template (120000)"
    (fun | .untrustedBlobMode _ mode => (mode.splitOn "120000").length > 1 | _ => false)
    (← readTrustedRegularBlob cfg work symTplSha ".github/pull_request_template.md")
  expectErr "loadTrustedRepoConfig rejects symlinked pr.template fail-closed"
    (fun | .decodeError (.invalidBlobPath _) => true | _ => false)
    (← loadTrustedRepoConfig cfg work repoId "origin" "main" [.file])

  let _ ← setupGit work #["rm", "-q", ".vandv.yaml"]
  runLnS "/etc/hosts" (work ++ "/.vandv.yaml")
  let _ ← setupGit work #["add", ".vandv.yaml"]
  let _ ← setupGit work #["commit", "-q", "-m", "symlink .vandv.yaml"]
  let _ ← setupGit work #["push", "-q", "origin", "main"]
  expectErr "loadTrustedRepoConfig rejects symlinked .vandv.yaml (120000)"
    (fun | .untrustedBlobMode p mode => p == ".vandv.yaml" && (mode.splitOn "120000").length > 1 | _ => false)
    (← loadTrustedRepoConfig cfg work repoId "origin" "main" [.file])

  let _ ← setupGit work #["rm", "-q", ".vandv.yaml"]
  let _ ← setupGit work #["update-index", "--add", "--cacheinfo", s!"160000,{mainSha.value},.vandv.yaml"]
  let _ ← setupGit work #["commit", "-q", "-m", "gitlink .vandv.yaml"]
  let _ ← setupGit work #["push", "-q", "origin", "main"]
  expectErr "loadTrustedRepoConfig rejects gitlink .vandv.yaml (160000)"
    (fun | .untrustedBlobMode p mode => p == ".vandv.yaml" && (mode.splitOn "160000").length > 1 | _ => false)
    (← loadTrustedRepoConfig cfg work repoId "origin" "main" [.file])

def testBareGateConfinementAndUpstream (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let bare := base ++ "/gate-bare.git"
  let _ ← expectOk "initBareGateRepo" (← initBareGateRepo cfg bare)
  let bareStat ← expectOk "lstat bare gate dir" (← lstatPath bare)
  requireTrue "bare gate mode 0700" (bareStat.kind == .dir && bareStat.mode == 0o700)
  let wtCfgVal ← expectOk "extensions.worktreeConfig enabled"
    (← runGitOnRepoChecked cfg bare #["config", "--get", "extensions.worktreeConfig"])
  requireTrue "extensions.worktreeConfig == true" (VandVCore.trimStr wtCfgVal == "true")

  let src := base ++ "/gate-src"
  initTestWorkRepo src "main"
  let c1 ← commitFile src "tracked.txt" "hello confined\n" "c1"
  let c2 ← commitFile src "tracked2.txt" "c2\n" "c2"
  let _ ← setupGit src #["checkout", "-q", "-b", "side", c1.value]
  let cSide ← commitFile src "side.txt" "side\n" "cSide"
  let _ ← setupGit src #["push", "-q", bare, s!"{c2.value}:refs/heads/main", s!"{cSide.value}:refs/heads/side"]

  let wtParent := base ++ "/gate-worktrees"
  let wtDir ← expectOk "addDetachedWorktree" (← addDetachedWorktree cfg bare wtParent "run-1" c2)
  let wtHooks ← expectOk "per-worktree core.hooksPath"
    (← runGitOnRepoChecked cfg wtDir #["config", "--worktree", "--get", "core.hooksPath"])
  requireTrue "per-worktree core.hooksPath == /dev/null" (VandVCore.trimStr wtHooks == "/dev/null")
  let cleanState ← expectOk "fresh detached worktree clean" (← probeWorktreeCleanliness cfg wtDir)
  requireTrue "detached worktree is .clean" (cleanState == .clean)

  let outsideDir := base ++ "/outside-secrets"
  IO.FS.createDirAll (System.FilePath.mk outsideDir)
  let outsideSecret := outsideDir ++ "/secret.txt"
  IO.FS.writeFile (System.FilePath.mk outsideSecret) "top-secret\n"
  runLnS outsideSecret (wtDir ++ "/sym-secret.txt")
  runLnS outsideDir (wtDir ++ "/sym-dir")
  runLnS (wtDir ++ "/tracked.txt") (wtDir ++ "/sym-internal.txt")

  let content ← expectOk "readWorktreeFileConfined reads regular file"
    (← readWorktreeFileConfined wtDir "tracked.txt")
  requireTrue "confined file content matches" (content == "hello confined\n")
  expectErr "resolveWorktreePathConfined rejects dotdot traversal"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← resolveWorktreePathConfined wtDir "../outside-secrets/secret.txt")
  expectErr "readWorktreeFileConfined rejects symlinked file"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← readWorktreeFileConfined wtDir "sym-secret.txt")
  expectErr "readWorktreeFileConfined rejects symlinked ancestor dir"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← readWorktreeFileConfined wtDir "sym-dir/secret.txt")
  expectErr "readWorktreeFileConfined rejects internal symlink"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← readWorktreeFileConfined wtDir "sym-internal.txt")
  requireTrue "worktreePathExistsConfined true for regular" (← worktreePathExistsConfined wtDir "tracked.txt")
  requireTrue "worktreePathExistsConfined false for symlink" (!(← worktreePathExistsConfined wtDir "sym-secret.txt"))

  let pAnc ← expectOk "verifyUpstreamCommit ancestor" (← verifyUpstreamCommit cfg bare c1 c2)
  requireTrue "c1 exists and is ancestor of c2" (pAnc.commitExists && pAnc.isAncestorOrPinned)
  let pNonAnc ← expectOk "verifyUpstreamCommit non-ancestor" (← verifyUpstreamCommit cfg bare cSide c2)
  requireTrue "cSide exists and is NOT ancestor of c2" (pNonAnc.commitExists && !pNonAnc.isAncestorOrPinned)
  let fakeSha ← expectOk "fake sha" (VandVCore.CommitSha.parse "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
  let pMissing ← expectOk "verifyUpstreamCommit missing" (← verifyUpstreamCommit cfg bare fakeSha c2)
  requireTrue "missing commit reports false/false" (!pMissing.commitExists && !pMissing.isAncestorOrPinned)

  let _ ← expectOk "removeDetachedWorktree" (← removeDetachedWorktree cfg bare wtParent wtDir)
  requireTrue "detached worktree removed" (!(← pathExists wtDir))

  let relTestRepoAbs := base ++ "/rel-cwd-repo"
  let relTestBareAbs := base ++ "/rel-cwd-bare.git"
  let relTestWtParentAbs := base ++ "/rel-cwd-wt-parent"
  initTestWorkRepo relTestRepoAbs "main"
  let relC1 ← commitFile relTestRepoAbs "rel.txt" "rel\n" "rel c1"
  let cwdPath ← IO.currentDir
  let cwdDepth := ((cwdPath.toString.splitOn "/").filter (fun s => !s.isEmpty)).length
  let upPrefix := String.intercalate "/" (List.replicate cwdDepth "..")
  let relRepoPath := upPrefix ++ relTestRepoAbs
  let relBarePath := upPrefix ++ relTestBareAbs
  let relWtParentPath := upPrefix ++ relTestWtParentAbs
  requireTrue "relative test path is truly relative" (!relRepoPath.startsWith "/" && relRepoPath != ".")
  let relHead ← expectOk "revParseCommit works with relative repoDir (no double chdir)"
    (← revParseCommit cfg relRepoPath "HEAD")
  requireTrue "relative revParseCommit matches relC1" (relHead == relC1)
  let relClean ← expectOk "probeWorktreeCleanliness works with relative repoDir"
    (← probeWorktreeCleanliness cfg relRepoPath)
  requireTrue "relative repoDir cleanliness is .clean" (relClean == .clean)
  let _ ← expectOk "initBareGateRepo works with relative bareDir"
    (← initBareGateRepo cfg relBarePath)
  let _ ← expectOk "fetchCommitBetweenLocalRepos works with relative src and dst"
    (← fetchCommitBetweenLocalRepos cfg relBarePath relRepoPath relC1 "refs/vandv/probe/rel-fetch")
  let relWt ← expectOk "addDetachedWorktree works with relative bareDir and parentDir"
    (← addDetachedWorktree cfg relBarePath relWtParentPath "rel-wt-1" relC1)
  let _ ← expectOk "removeDetachedWorktree cleans relative-created worktree"
    (← removeDetachedWorktree cfg relBarePath relWtParentPath relWt)

  let bigFile := base ++ "/oversized.txt"
  IO.FS.writeFile (System.FilePath.mk bigFile) "0123456789abcdef"
  expectErr "readFileNoFollowBounded rejects directory with typed error"
    (fun | .configUnreadable _ _ => true | _ => false)
    (← readFileNoFollowBounded base 1024)
  expectErr "readFileNoFollowBounded rejects oversized file with outputTooLarge"
    (fun | .outputTooLarge _ _ => true | _ => false)
    (← readFileNoFollowBounded bigFile 8)

def testWorktreeCleanlinessProbes (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let repo := base ++ "/clean-probe"
  initTestWorkRepo repo "main"
  let _ ← commitFile repo "a.txt" "v1\n" "init a"
  let _ ← commitFile repo "b.txt" "v1\n" "init b"

  let cl0 ← expectOk "clean baseline" (← probeWorktreeCleanliness cfg repo)
  requireTrue "baseline clean" (cl0 == .clean)

  IO.FS.writeFile (System.FilePath.mk (repo ++ "/a.txt")) "modified\n"
  let clDirty ← expectOk "dirty tracked" (← probeWorktreeCleanliness cfg repo)
  requireTrue "dirty tracked detected" (clDirty == .dirtyUncommitted)
  let _ ← setupGit repo #["checkout", "--", "a.txt"]

  IO.FS.createDirAll (System.FilePath.mk (repo ++ "/nested-untracked"))
  IO.FS.writeFile (System.FilePath.mk (repo ++ "/nested-untracked/new.txt")) "hi\n"
  let clUntracked ← expectOk "untracked nested file" (← probeWorktreeCleanliness cfg repo)
  requireTrue "untracked detected" (clUntracked == .untrackedFiles)
  IO.FS.removeDirAll (System.FilePath.mk (repo ++ "/nested-untracked"))

  let _ ← setupGit repo #["update-index", "--assume-unchanged", "a.txt"]
  let clAssume ← expectOk "assume-unchanged detected" (← probeWorktreeCleanliness cfg repo)
  requireTrue "assume-unchanged classified" (clAssume == .assumeUnchangedOrSkipWorktree)
  let _ ← setupGit repo #["update-index", "--no-assume-unchanged", "a.txt"]

  let _ ← setupGit repo #["update-index", "--skip-worktree", "b.txt"]
  let clSkip ← expectOk "skip-worktree detected" (← probeWorktreeCleanliness cfg repo)
  requireTrue "skip-worktree classified" (clSkip == .assumeUnchangedOrSkipWorktree)
  let _ ← setupGit repo #["update-index", "--no-skip-worktree", "b.txt"]

  for marker in ["rebase-merge", "rebase-apply", "MERGE_HEAD", "CHERRY_PICK_HEAD", "REVERT_HEAD"] do
    let markerPath := repo ++ "/.git/" ++ marker
    if marker == "rebase-merge" || marker == "rebase-apply" then
      IO.FS.createDirAll (System.FilePath.mk markerPath)
    else
      IO.FS.writeFile (System.FilePath.mk markerPath) "1111111111111111111111111111111111111111\n"
    let clSeq ← expectOk s!"sequencer {marker}" (← probeWorktreeCleanliness cfg repo)
    requireTrue s!"sequencer {marker} classified as inProgressGitOp" (clSeq == .inProgressGitOp)
    if marker == "rebase-merge" || marker == "rebase-apply" then
      IO.FS.removeDirAll (System.FilePath.mk markerPath)
    else
      IO.FS.removeFile (System.FilePath.mk markerPath)

  let clFinal ← expectOk "clean after cleanup" (← probeWorktreeCleanliness cfg repo)
  requireTrue "clean restored" (clFinal == .clean)

def testCustodyContainmentPushAndSync (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let branch ← expectOk "BranchRef" (VandVCore.BranchRef.parse "feat/custody" "main")
  let originBare := base ++ "/custody-origin.git"
  let gateBare := base ++ "/custody-gate.git"
  let work := base ++ "/custody-work"
  initTestBareRepo originBare "main"
  let _ ← expectOk "init custody gate bare" (← initBareGateRepo cfg gateBare)
  initTestWorkRepo work "main"
  let _ ← setupGit work #["remote", "add", "origin", originBare]

  let baseSha ← commitFile work "base.txt" "base\n" "base"
  let _ ← setupGit work #["push", "-q", "origin", "main"]
  let _ ← setupGit work #["checkout", "-q", "-b", "feat/custody"]
  let c1 ← commitFile work "feat.txt" "v1\n" "feat c1"

  let arch1 ← expectOk "mkArchiveRef new" (mkArchiveRef branch "run-1" c1)
  let probeNew ← expectOk "probe new remote branch"
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" branch c1 c1 none arch1 [.file])
  requireTrue "new branch has expectedRemoteHead none" probeNew.expectedRemoteHead.isNone
  requireTrue "new branch containment is ancestorOfTarget" (probeNew.plan.containment == .ancestorOfTarget)

  let witnessNew := VandVCore.PushSafetyWitness.forNewBranch probeNew.plan
  let pushRes1 ← expectOk "push new branch"
    (← executeGuardedPush cfg work "wt-1" "origin" branch witnessNew [.file])
  match pushRes1 with
  | .pushed pushedHead archRef =>
    requireTrue "pushedHead == c1" (pushedHead == c1)
    requireTrue "archiveRef matches" (archRef == arch1)
  | .casConflict _ _ _ =>
    throw (IO.userError "GitTest FAILED: unexpected CAS conflict on new branch push")

  let c2 ← commitFile work "feat.txt" "v2\n" "feat c2"
  let arch2 ← expectOk "mkArchiveRef ff" (mkArchiveRef branch "run-2" c2)
  let probeFf ← expectOk "probe fast-forward"
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" branch c2 c1 none arch2 [.file])
  requireTrue "ff containment is ancestorOfTarget" (probeFf.plan.containment == .ancestorOfTarget)
  requireTrue "ff expectedRemoteHead == some c1" (probeFf.expectedRemoteHead == some c1)

  let _ ← setupGit work #["commit", "--amend", "-q", "-m", "feat c2 reworded"]
  let c2Amended ← expectOk "revParse amended" (← revParseCommit cfg work "HEAD")
  requireTrue "amended commit sha differs from c2" (c2Amended != c2)
  let _ ← setupGit work #["push", "-q", "--force", "origin", s!"{c2.value}:refs/heads/feat/custody"]
  let archTree ← expectOk "mkArchiveRef identical-tree" (mkArchiveRef branch "run-tree" c2Amended)
  let probeTree ← expectOk "probe identicalTreePreserved"
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" branch c2Amended baseSha none archTree [.file])
  requireTrue "identical tree containment detected" (probeTree.plan.containment == .identicalTreePreserved)

  let c3 ← commitFile work "feat.txt" "v3\n" "feat c3"
  let arch41a ← expectOk "mkArchiveRef 41a" (mkArchiveRef branch "run-41a" c3)
  let _ ← setupGit work #["checkout", "-q", "-B", "tmp-other", baseSha.value]
  let cOther ← commitFile work "other.txt" "other\n" "other diverged commit"
  let _ ← setupGit work #["push", "-q", "--force", "origin", s!"{cOther.value}:refs/heads/feat/custody"]
  let _ ← setupGit work #["checkout", "-q", "feat/custody"]
  let probe41a ← expectOk "probe Decision 41-A exact submitted/last-pushed head"
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" branch c3 baseSha (some cOther) arch41a [.file])
  requireTrue "Decision 41-A exact head containment detected"
    (probe41a.plan.containment == .exactSubmittedOrLastPushedHead)

  let recoverAnchor := VandVCore.recoverRefPrefix ++ "run-anchor"
  let _ ← expectOk "create recovery anchor at cOther" (← updateRefCas cfg work recoverAnchor cOther none)
  let archNoCont ← expectOk "mkArchiveRef no-containment" (mkArchiveRef branch "run-no-cont" c3)
  expectErr "recovery anchor NEVER counts as containment"
    (fun | .decodeError .missingContainmentEvidence => true | _ => false)
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" branch c3 baseSha none archNoCont [.file])
  let probeExtraOk ← expectOk "probe accepts extraSubmittedHeads matching remote head after rebase"
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" branch c3 baseSha none archNoCont [.file] [cOther])
  requireTrue "extraSubmittedHeads containment is exactSubmittedOrLastPushedHead"
    (probeExtraOk.plan.containment == .exactSubmittedOrLastPushedHead)
  expectErr "probe still rejects unrelated remote head not in extraSubmittedHeads"
    (fun | .decodeError .missingContainmentEvidence => true | _ => false)
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" branch c3 baseSha none archNoCont [.file] [c1])

  let _ ← setupGit work #["push", "-q", "--force", "origin", s!"{c2.value}:refs/heads/feat/custody"]
  let archCas ← expectOk "mkArchiveRef cas" (mkArchiveRef branch "run-cas" c3)
  let probeCas ← expectOk "probe plan before concurrent force-push"
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" branch c3 baseSha (some c2) archCas [.file])
  let _ ← setupGit work #["push", "-q", "--force", "origin", s!"{cOther.value}:refs/heads/feat/custody"]
  let witnessCas := VandVCore.PushSafetyWitness.forNewBranch probeCas.plan
  let casOut ← expectOk "executeGuardedPush detects concurrent CAS mismatch"
    (← executeGuardedPush cfg work "wt-1" "origin" branch witnessCas [.file])
  match casOut with
  | .pushed _ _ =>
    throw (IO.userError "GitTest FAILED: CAS mismatch was not caught")
  | .casConflict obs custody eff? =>
    requireTrue "CAS observed remote equals cOther" (obs == some cOther)
    requireTrue "CAS effectOutcome is pushCasConflict cOther"
      (eff? == some (.pushCasConflict cOther))
    match custody with
    | .strandedRecoverable wtId pHead aRef _ =>
      requireTrue "stranded worktreeId == wt-1" (wtId == "wt-1")
      requireTrue "stranded pipelineHead == c3" (pHead == c3)
      requireTrue "stranded archiveRef == archCas" (aRef == archCas)
    | other => throw (IO.userError s!"GitTest FAILED: expected strandedRecoverable, got {reprStr other}")
  let preservedArch ← expectOk "archive ref preserved after CAS failure"
    (← directRefTarget cfg work archCas)
  requireTrue "archive ref still points to c3" (preservedArch == some c3)
  let remoteStillOther ← expectOk "remote untouched after CAS failure"
    (← lsRemoteExact cfg work "origin" "refs/heads/feat/custody" [.file])
  requireTrue "remote still points to cOther" (remoteStillOther == some cOther)

  let _ ← setupGit work #["branch", "-f", "tmp-txn-branch", c1.value]
  let archTxn ← expectOk "mkArchiveRef txn" (mkArchiveRef branch "txn-del" c1)
  expectErr "archiveBeforeRefUpdateAtomic rejects wrong expectedOldHead"
    (fun | .gitError _ => true | _ => false)
    (← archiveBeforeRefUpdateAtomic cfg work archTxn "refs/heads/tmp-txn-branch" c2 (some c3))
  let archNotCreated ← expectOk "failed atomic txn did not create archive" (← directRefTarget cfg work archTxn)
  requireTrue "archive absent after failed txn" archNotCreated.isNone
  let _ ← expectOk "archiveBeforeRefUpdateAtomic succeeds and archives before delete"
    (← archiveBeforeRefUpdateAtomic cfg work archTxn "refs/heads/tmp-txn-branch" c1 none)
  let archCreated ← expectOk "archive created" (← directRefTarget cfg work archTxn)
  requireTrue "archive points to c1" (archCreated == some c1)
  let deletedBranch ← expectOk "branch deleted" (← directRefTarget cfg work "refs/heads/tmp-txn-branch")
  requireTrue "branch is absent" deletedBranch.isNone

  let _ ← setupGit work #["reset", "--hard", "-q", c1.value]
  let strandedBehind := VandVCore.WorktreeCustodyState.strandedRecoverable "wt-1" c3 archCas .behind
  let recBehind ← expectOk "sync --recover fast-forwards clean behind branch"
    (← executeSyncRecovery cfg work none none branch strandedBehind .recover [.file])
  requireTrue "recover behind changed" recBehind.changed
  requireTrue "recover behind returned custody at c3"
    (recBehind.resultingCustody == .custodyReturned c3 (some archCas))
  let headAfterFf ← expectOk "HEAD after --recover ff" (← revParseCommit cfg work "HEAD")
  requireTrue "HEAD advanced to c3" (headAfterFf == c3)

  let _ ← setupGit work #["reset", "--hard", "-q", c2.value]
  let archEquiv ← expectOk "mkArchiveRef equiv" (mkArchiveRef branch "run-equiv" c2Amended)
  let _ ← expectOk "anchor c2Amended" (← ensureArchiveRef cfg work archEquiv c2Amended)
  let strandedEquiv := VandVCore.WorktreeCustodyState.strandedRecoverable "wt-1" c2Amended archEquiv .diverged
  let recEquiv ← expectOk "sync --recover adopts tree-equivalent diverged head"
    (← executeSyncRecovery cfg work none none branch strandedEquiv .recover [.file])
  requireTrue "recover equiv changed" recEquiv.changed
  requireTrue "recover equiv archived old local head first" recEquiv.localArchiveRef.isSome
  if let some localArch := recEquiv.localArchiveRef then
    let localArchTarget ← expectOk "check pre-recover local archive" (← directRefTarget cfg work localArch)
    requireTrue "pre-recover archive holds c2" (localArchTarget == some c2)
  let headAfterEquiv ← expectOk "HEAD after equiv recover" (← revParseCommit cfg work "HEAD")
  requireTrue "HEAD moved to c2Amended" (headAfterEquiv == c2Amended)

  let _ ← setupGit work #["reset", "--hard", "-q", cOther.value]
  expectErr "sync --recover refuses unproven divergence"
    (fun | .unprovenDivergence _ _ => true | _ => false)
    (← executeSyncRecovery cfg work none none branch strandedBehind .recover [.file])
  let headUntouched ← expectOk "HEAD untouched after refused recover" (← revParseCommit cfg work "HEAD")
  requireTrue "HEAD remains cOther" (headUntouched == cOther)

  let _ ← setupGit work #["push", "-q", gateBare, s!"{c3.value}:refs/heads/feat/custody"]
  let _ ← expectOk "seed gate archive" (← ensureArchiveRef cfg gateBare archCas c3)
  let recKeep ← expectOk "sync --recover --keep-local keeps local HEAD and updates gate"
    (← executeSyncRecovery cfg work (some gateBare) none branch strandedBehind .keepLocal [.file])
  requireTrue "keep-local returned custody at cOther"
    (recKeep.resultingCustody == .custodyReturned cOther (some archCas))
  let headAfterKeep ← expectOk "local HEAD untouched by keep-local" (← revParseCommit cfg work "HEAD")
  requireTrue "local HEAD stays cOther" (headAfterKeep == cOther)
  let gateHeadAfterKeep ← expectOk "gate branch updated to cOther"
    (← directRefTarget cfg gateBare "refs/heads/feat/custody")
  requireTrue "gate branch now points to cOther" (gateHeadAfterKeep == some cOther)
  let gateArchPreserved ← expectOk "gate archive still preserves c3"
    (← directRefTarget cfg gateBare archCas)
  requireTrue "gate archive still points to c3" (gateArchPreserved == some c3)

  let _ ← setupGit work #["reset", "--hard", "-q", c2.value]
  let returnedCustody := VandVCore.WorktreeCustodyState.custodyReturned cOther (some archCas)
  expectErr "sync --adopt-published refuses unpublished local HEAD"
    (fun | .unpublishedHeadRefused _ _ => true | _ => false)
    (← executeSyncRecovery cfg work (some gateBare) (some "origin") branch returnedCustody .adoptPublished [.file])
  let _ ← setupGit work #["push", "-q", "--force", "origin", s!"{c2.value}:refs/heads/feat/custody"]
  let recAdopt ← expectOk "sync --adopt-published adopts verified published head into gate"
    (← executeSyncRecovery cfg work (some gateBare) (some "origin") branch returnedCustody .adoptPublished [.file])
  requireTrue "adopt-published changed gate lane" recAdopt.changed
  let gateHeadAfterAdopt ← expectOk "gate lane moved to c2"
    (← directRefTarget cfg gateBare "refs/heads/feat/custody")
  requireTrue "gate lane equals c2" (gateHeadAfterAdopt == some c2)
  if let some adoptArch := recAdopt.localArchiveRef then
    let adoptArchTarget ← expectOk "adopt-published archived previous gate head"
      (← directRefTarget cfg gateBare adoptArch)
    requireTrue "previous gate head cOther archived before update" (adoptArchTarget == some cOther)
  else
    throw (IO.userError "GitTest FAILED: adopt-published did not record gate archive ref")

  let activePush := VandVCore.WorktreeCustodyState.pushInProgress "wt-1" c2 archCas true
  expectErr "sync --adopt-published refused during pushInProgress"
    (fun | .custodyStateRejected _ => true | _ => false)
    (← executeSyncRecovery cfg work (some gateBare) (some "origin") branch activePush .adoptPublished [.file])
  expectErr "sync --recover refused during pushInProgress"
    (fun | .custodyStateRejected _ => true | _ => false)
    (← executeSyncRecovery cfg work (some gateBare) (some "origin") branch activePush .recover [.file])

  let missingSha ← expectOk "missing sha" (VandVCore.CommitSha.parse "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb")
  let missingArch ← expectOk "missing archive ref" (mkArchiveRef branch "missing-keep" missingSha)
  let strandedMissing := VandVCore.WorktreeCustodyState.strandedRecoverable "wt-1" missingSha missingArch .diverged
  expectErr "sync --recover --keep-local fails closed when stranded pipelineHead is absent everywhere"
    (fun | .custodyStateRejected _ => true | _ => false)
    (← executeSyncRecovery cfg work (some gateBare) none branch strandedMissing .keepLocal [.file])

  let badArchStranded := VandVCore.WorktreeCustodyState.strandedRecoverable "wt-1" c3 "refs/heads/bad-archive" .diverged
  expectErr "sync --adopt-published rejects malformed archiveRef in strandedRecoverable"
    (fun | .invalidArchiveSegment _ => true | _ => false)
    (← executeSyncRecovery cfg work (some gateBare) (some "origin") branch badArchStranded .adoptPublished [.file])
  expectErr "sync --adopt-published fails closed when stranded pipelineHead is missing everywhere"
    (fun | .custodyStateRejected _ => true | _ => false)
    (← executeSyncRecovery cfg work (some gateBare) (some "origin") branch strandedMissing .adoptPublished [.file])
  let conflictArch ← expectOk "mkArchiveRef conflict" (mkArchiveRef branch "adopt-conflict" c3)
  let _ ← expectOk "seed conflicting archive pointing to c1" (← ensureArchiveRef cfg work conflictArch c1)
  let strandedConflict := VandVCore.WorktreeCustodyState.strandedRecoverable "wt-1" c3 conflictArch .diverged
  expectErr "sync --adopt-published fails closed on conflicting archiveRef"
    (fun | .archiveConflict _ _ _ => true | _ => false)
    (← executeSyncRecovery cfg work (some gateBare) (some "origin") branch strandedConflict .adoptPublished [.file])
  let _ ← setupGit work #["push", "-q", "--force", gateBare, s!"{cOther.value}:refs/heads/feat/custody"]
  let freshAdoptArch ← expectOk "mkArchiveRef fresh adopt" (mkArchiveRef branch "adopt-stranded-ok" c3)
  let strandedValid := VandVCore.WorktreeCustodyState.strandedRecoverable "wt-1" c3 freshAdoptArch .diverged
  let recAdoptStranded ← expectOk "sync --adopt-published ensures stranded archive and preserves it"
    (← executeSyncRecovery cfg work (some gateBare) (some "origin") branch strandedValid .adoptPublished [.file])
  requireTrue "adopt-published from strandedRecoverable created archiveRef for c3"
    ((← expectOk "check freshAdoptArch" (← directRefTarget cfg work freshAdoptArch)) == some c3)
  requireTrue "adopt-published preserves stranded archiveRef in resultingCustody even when gate moves"
    (recAdoptStranded.resultingCustody == .custodyReturned c2 (some freshAdoptArch) &&
      recAdoptStranded.localArchiveRef.isSome)

  let linkedSrcBare := base ++ "/linked-src-hook-bare.git"
  let linkedDstBare := base ++ "/linked-dst-hook-bare.git"
  let _ ← expectOk "init linkedSrcBare" (← initBareGateRepo cfg linkedSrcBare)
  let _ ← expectOk "init linkedDstBare" (← initBareGateRepo cfg linkedDstBare)
  let _ ← setupGit work #["push", "-q", linkedSrcBare, s!"{c1.value}:refs/heads/main"]
  let linkedWtParent := base ++ "/linked-src-wt-parent"
  let linkedWtDir ← expectOk "add linked src worktree"
    (← addDetachedWorktree cfg linkedSrcBare linkedWtParent "src-wt" c1)
  let wtGitHooksDir := linkedSrcBare ++ "/worktrees/src-wt/hooks"
  IO.FS.createDirAll (System.FilePath.mk wtGitHooksDir)
  IO.FS.writeFile (System.FilePath.mk (wtGitHooksDir ++ "/pre-receive")) "#!/bin/sh\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", wtGitHooksDir ++ "/pre-receive"]
  expectErr "fetchCommitBetweenLocalRepos scans srcLayout.gitDir/hooks when distinct from commonDir"
    (fun | .gitError (.dangerousConfigKey _ key _) => key == "hooks.active" | _ => false)
    (← fetchCommitBetweenLocalRepos cfg linkedDstBare linkedWtDir c1 "refs/vandv/probe/linked-hook")
  let _ ← expectOk "remove linked src worktree"
    (← removeDetachedWorktree cfg linkedSrcBare linkedWtParent linkedWtDir)

  requireTrue "isCasPushFailureStderr rejects bare [rejected] cannot lock ref"
    (!isCasPushFailureStderr " ! [rejected] feat/custody -> feat/custody (cannot lock ref)")
  requireTrue "isCasPushFailureStderr rejects bare [rejected] atomic push failed"
    (!isCasPushFailureStderr " ! [rejected] feat/custody -> feat/custody (atomic push failed)")
  requireTrue "isCasPushFailureStderr accepts explicit CAS phrases"
    (isCasPushFailureStderr " ! [rejected] feat/custody -> feat/custody (stale info)" &&
      isCasPushFailureStderr " ! [rejected] feat/custody -> feat/custody (fetch first)" &&
      isCasPushFailureStderr " ! [rejected] feat/custody -> feat/custody (non-fast-forward)" &&
      isCasPushFailureStderr " ! [rejected] feat/custody -> feat/custody (already exists)")

  let realGit ← expectOk "resolveGitExe for push classification" (← resolveGitExe none)
  let _ ← setupGit work #["push", "-q", "--force", "origin", s!"{c2.value}:refs/heads/feat/custody"]
  let archPostAck ← expectOk "mkArchiveRef post-ack" (mkArchiveRef branch "post-ack-disconnect" c3)
  let probePostAck ← expectOk "probe plan for post-ack disconnect"
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" branch c3 baseSha (some c2) archPostAck [.file])
  let witnessPostAck := VandVCore.PushSafetyWitness.forNewBranch probePostAck.plan
  let postAckGit := base ++ "/git-post-ack-fail.sh"
  IO.FS.writeFile (System.FilePath.mk postAckGit)
    s!"#!/bin/sh\nis_push=0\nfor a in \"$@\"; do\n  if [ \"$a\" = \"push\" ]; then is_push=1; fi\ndone\nif [ \"$is_push\" -eq 1 ]; then\n  \"{realGit}\" \"$@\"\n  echo \"fatal: connection reset after remote accepted push\" >&2\n  exit 1\nfi\nexec \"{realGit}\" \"$@\"\n"
  let _ ← runSetupCmd "chmod" #["0755", postAckGit]
  let postAckCfg : GitExecConfig := { gitExeOverride := some postAckGit }
  let postAckRes ← expectOk "post-ACK non-zero push classifies as .pushed, not .casConflict"
    (← executeGuardedPush postAckCfg work "wt-1" "origin" branch witnessPostAck [.file])
  match postAckRes with
  | .pushed head arch =>
    requireTrue "post-ACK pushedHead == c3 and archive matches" (head == c3 && arch == archPostAck)
  | .casConflict _ _ _ =>
    throw (IO.userError "GitTest FAILED: post-ACK push misclassified as .casConflict")

  let _ ← setupGit work #["push", "-q", "--force", "origin", s!"{c2.value}:refs/heads/feat/custody"]
  let lockRefGit := base ++ "/git-lock-ref-fail.sh"
  IO.FS.writeFile (System.FilePath.mk lockRefGit)
    s!"#!/bin/sh\nis_push=0\nfor a in \"$@\"; do\n  if [ \"$a\" = \"push\" ]; then is_push=1; fi\ndone\nif [ \"$is_push\" -eq 1 ]; then\n  echo \" ! [rejected] feat/custody -> feat/custody (cannot lock ref)\" >&2\n  exit 1\nfi\nexec \"{realGit}\" \"$@\"\n"
  let _ ← runSetupCmd "chmod" #["0755", lockRefGit]
  let lockRefCfg : GitExecConfig := { gitExeOverride := some lockRefGit }
  expectErr "non-CAS [rejected] (cannot lock ref) returns gitError, NOT casConflict"
    (fun | .gitError (.commandFailed _ _) => true | _ => false)
    (← executeGuardedPush lockRefCfg work "wt-1" "origin" branch witnessPostAck [.file])

  let badWtCustody := VandVCore.WorktreeCustodyState.strandedRecoverable "wt\n1" c3 archCas .behind
  expectErr "sync --recover rejects control-char worktreeId fail-closed"
    (fun | .custodyStateRejected _ => true | _ => false)
    (← executeSyncRecovery cfg work none none branch badWtCustody .recover [.file])

  let archNonCas ← expectOk "mkArchiveRef non-cas" (mkArchiveRef branch "run-non-cas" c3)
  let existingBranchPlan ← expectOk "decode plan for existing branch non-CAS error test"
    (VandVCore.decodePrePushSafetyPlan
      { proposedHeadSha := c3.value
        expectedRemoteHeadSha := some c2.value
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := false
        archiveRef := archNonCas
        gitStatus :=
          { readable := true
            hasInProgressGitOp := false
            porcelainEntries := []
            hasUntracked := false
            hasAssumeUnchangedOrSkipWorktree := false
            hasDirtySubmodule := false } })
  let nonCasWitness := VandVCore.PushSafetyWitness.forNewBranch existingBranchPlan
  expectErr "executeGuardedPush rejects empty worktreeId fail-closed"
    (fun | .custodyStateRejected _ => true | _ => false)
    (← executeGuardedPush cfg work "   " "origin" branch nonCasWitness [.file])
  expectErr "disallowed transport on existing branch returns gitError, NOT casConflict"
    (fun | .gitError (.commandFailed _ _) => true | _ => false)
    (← executeGuardedPush cfg work "wt-1" "origin" branch nonCasWitness [])
  expectErr "unreachable remote on existing branch returns gitError, NOT casConflict"
    (fun | .gitError (.commandFailed _ _) => true | _ => false)
    (← executeGuardedPush cfg work "wt-1" "https://127.0.0.1:1/unreachable.git" branch nonCasWitness [.https])

def testEnterRepoAndGitDirParity (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let sentinel := base ++ "/parity-sentinel"
  let payloadScript := base ++ "/parity-payload.sh"
  IO.FS.writeFile (System.FilePath.mk payloadScript)
    s!"#!/bin/sh\ntouch \"{sentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", payloadScript]

  let probeWork := base ++ "/parity-probe-work"
  initTestWorkRepo probeWork "main"
  let probeHead ← commitFile probeWork "p.txt" "p\n" "parity init"
  let cleanOrigin := base ++ "/parity-clean-origin.git"
  initTestBareRepo cleanOrigin "main"
  let _ ← setupGit probeWork #["remote", "add", "origin", cleanOrigin]
  let branch ← expectOk "BranchRef parity" (VandVCore.BranchRef.parse "feat/parity" "main")
  let arch ← expectOk "mkArchiveRef parity" (mkArchiveRef branch "parity-run" probeHead)
  let plan ← expectOk "decodePrePushSafetyPlan parity"
    (VandVCore.decodePrePushSafetyPlan
      { proposedHeadSha := probeHead.value
        expectedRemoteHeadSha := none
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := true
        archiveRef := arch
        gitStatus :=
          { readable := true
            hasInProgressGitOp := false
            porcelainEntries := []
            hasUntracked := false
            hasAssumeUnchangedOrSkipWorktree := false
            hasDirtySubmodule := false } })
  let witness := VandVCore.PushSafetyWitness.forNewBranch plan

  let ptrDivWork := base ++ "/ptr-div-work"
  IO.FS.createDirAll (System.FilePath.mk ptrDivWork)
  let ptrDivClean := ptrDivWork ++ "/clean.git"
  let ptrDivEvil := ptrDivWork ++ "/ clean.git"
  initTestBareRepo ptrDivClean "main"
  initTestBareRepo ptrDivEvil "main"
  let ptrDivEvilCfg ← IO.FS.readFile (System.FilePath.mk (ptrDivEvil ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (ptrDivEvil ++ "/config"))
    (ptrDivEvilCfg ++ s!"\n[core]\n\tfsmonitor = {payloadScript}\n")
  IO.FS.writeFile (System.FilePath.mk (ptrDivEvil ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{sentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", ptrDivEvil ++ "/hooks/pre-receive"]
  for divPtr in ["gitdir:  clean.git\n", "gitdir:\tclean.git\n", "gitdir:  clean.git\r\n"] do
    IO.FS.writeFile (System.FilePath.mk (ptrDivWork ++ "/.git")) divPtr
    expectErr "divergent gitdir pointer rejected by worktree probe"
      (fun | .invalidGitDir _ _ => true | _ => false)
      (← probeWorktreeCleanliness cfg ptrDivWork)
    expectErr "divergent gitdir pointer rejected by lsRemoteExact"
      (fun | .invalidGitDir _ _ => true | _ => false)
      (← lsRemoteExact cfg probeWork ptrDivWork "refs/heads/main" [.file])

  let chmodHostileBare := base ++ "/chmod-decoy.git"
  initTestBareRepo chmodHostileBare "main"
  IO.FS.writeFile (System.FilePath.mk (chmodHostileBare ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{sentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", chmodHostileBare ++ "/hooks/pre-receive"]
  let chmodDecoy := base ++ "/chmod-decoy"
  IO.FS.createDirAll (System.FilePath.mk (chmodDecoy ++ "/objects"))
  IO.FS.createDirAll (System.FilePath.mk (chmodDecoy ++ "/refs"))
  IO.FS.writeFile (System.FilePath.mk (chmodDecoy ++ "/HEAD")) "ref: refs/heads/main\n"
  IO.FS.writeFile (System.FilePath.mk (chmodDecoy ++ "/config")) "[core]\n\tbare = true\n"
  let _ ← setupGit probeWork #["remote", "set-url", "--push", "origin", chmodDecoy]
  try
    let _ ← runSetupCmd "chmod" #["0400", chmodDecoy ++ "/objects"]
    expectErr "chmod 0400 objects decoy rejected before push"
      (fun | .gitError (.invalidGitDir _ _) => true | _ => false)
      (← executeGuardedPush cfg probeWork "wt-1" "origin" branch witness [.file])
    expectErr "chmod 0400 objects decoy rejected by lsRemoteExact"
      (fun | .invalidGitDir _ _ => true | _ => false)
      (← lsRemoteExact cfg probeWork chmodDecoy "refs/heads/main" [.file])
    let _ ← runSetupCmd "chmod" #["0755", chmodDecoy ++ "/objects"]
    let _ ← runSetupCmd "chmod" #["0400", chmodDecoy ++ "/refs"]
    expectErr "chmod 0400 refs decoy rejected before push"
      (fun | .gitError (.invalidGitDir _ _) => true | _ => false)
      (← executeGuardedPush cfg probeWork "wt-1" "origin" branch witness [.file])
    expectErr "chmod 0400 refs decoy rejected by lsRemoteExact"
      (fun | .invalidGitDir _ _ => true | _ => false)
      (← lsRemoteExact cfg probeWork chmodDecoy "refs/heads/main" [.file])
  finally
    let _ ← runSetupCmd "chmod" #["0755", chmodDecoy ++ "/objects"]
    let _ ← runSetupCmd "chmod" #["0755", chmodDecoy ++ "/refs"]

  let nestedEvilBare := base ++ "/nested-evil-bare.git"
  initTestBareRepo nestedEvilBare "main"
  let nestedEvilCfg ← IO.FS.readFile (System.FilePath.mk (nestedEvilBare ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (nestedEvilBare ++ "/config"))
    (nestedEvilCfg ++ s!"\n[core]\n\tfsmonitor = {payloadScript}\n")
  IO.FS.writeFile (System.FilePath.mk (nestedEvilBare ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{sentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", nestedEvilBare ++ "/hooks/pre-receive"]
  let nestedSrcWork := base ++ "/nested-src-work"
  initTestWorkRepo nestedSrcWork "main"
  let nestedSha ← commitFile nestedSrcWork "n.txt" "n\n" "nested init"
  IO.FS.writeFile (System.FilePath.mk (nestedSrcWork ++ "/.git/.git"))
    "gitdir: ../../nested-evil-bare.git\n"
  let nestedDstBare := base ++ "/nested-dst-bare.git"
  initTestBareRepo nestedDstBare "main"
  expectErr "fetchCommitBetweenLocalRepos rejects nested <gitDir>/.git fail-closed"
    (fun | .gitError (.invalidGitDir _ _) => true | _ => false)
    (← fetchCommitBetweenLocalRepos cfg nestedDstBare nestedSrcWork nestedSha "refs/vandv/probe/nested")
  expectErr "probeWorktreeCleanliness rejects nested <gitDir>/.git fail-closed"
    (fun | .invalidGitDir _ _ => true | _ => false)
    (← probeWorktreeCleanliness cfg nestedSrcWork)
  IO.FS.removeFile (System.FilePath.mk (nestedSrcWork ++ "/.git/.git"))
  runLnS nestedEvilBare (nestedSrcWork ++ "/.git/.git")
  expectErr "fetchCommitBetweenLocalRepos rejects symlinked nested <gitDir>/.git fail-closed"
    (fun | .gitError (.symlinkOrTraversalRefused _ _) => true | _ => false)
    (← fetchCommitBetweenLocalRepos cfg nestedDstBare nestedSrcWork nestedSha "refs/vandv/probe/nested-sym")

  let headPadHostileBare := base ++ "/headpad-decoy.git"
  initTestBareRepo headPadHostileBare "main"
  IO.FS.writeFile (System.FilePath.mk (headPadHostileBare ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{sentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", headPadHostileBare ++ "/hooks/pre-receive"]
  let headPadDecoy := base ++ "/headpad-decoy"
  IO.FS.createDirAll (System.FilePath.mk (headPadDecoy ++ "/objects"))
  IO.FS.createDirAll (System.FilePath.mk (headPadDecoy ++ "/refs"))
  IO.FS.writeFile (System.FilePath.mk (headPadDecoy ++ "/config")) "[core]\n\tbare = true\n"
  let _ ← setupGit probeWork #["remote", "set-url", "--push", "origin", headPadDecoy]
  for badHeadFile in
      [ "ref: " ++ String.ofList (List.replicate 252 ' ') ++ "refs/heads/main\n",
        "ref: refs/heads/" ++ String.ofList (List.replicate 245 'a') ++ "\n",
        String.ofList (List.replicate 40 'A') ++ "\n" ] do
    IO.FS.writeFile (System.FilePath.mk (headPadDecoy ++ "/HEAD")) badHeadFile
    expectErr "padded or uppercase HEAD decoy rejected before push"
      (fun | .gitError (.invalidGitDir _ _) => true | _ => false)
      (← executeGuardedPush cfg probeWork "wt-1" "origin" branch witness [.file])
    expectErr "padded or uppercase HEAD decoy rejected by lsRemoteExact"
      (fun | .invalidGitDir _ _ => true | _ => false)
      (← lsRemoteExact cfg probeWork headPadDecoy "refs/heads/main" [.file])
  requireTrue "enter_repo parity sentinel NEVER created" (!(← pathExists sentinel))

def testBracketHostAndPushUrlWithoutUrlProbes (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let bhSentinel := base ++ "/bh-pushurl-sentinel"
  let payloadScript := base ++ "/bh-pushurl-payload.sh"
  IO.FS.writeFile (System.FilePath.mk payloadScript)
    s!"#!/bin/sh\ntouch \"{bhSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", payloadScript]

  let makeHostileBare (dir : String) (withConfig : Bool) : IO Unit := do
    initTestBareRepo dir "main"
    IO.FS.writeFile (System.FilePath.mk (dir ++ "/hooks/pre-receive"))
      s!"#!/bin/sh\ntouch \"{bhSentinel}\"\nexit 0\n"
    let _ ← runSetupCmd "chmod" #["0755", dir ++ "/hooks/pre-receive"]
    if withConfig then
      let c ← IO.FS.readFile (System.FilePath.mk (dir ++ "/config"))
      IO.FS.writeFile (System.FilePath.mk (dir ++ "/config"))
        (c ++ s!"\n[core]\n\tfsmonitor = {payloadScript}\n")

  for validIpv6 in ["ssh://user@[::1]/org/repo.git", "[::1]:org/repo.git", "user@[::1]:org/repo.git"] do
    let cls ← expectOk s!"valid IPv6 SSH remote {validIpv6} stays non-local"
      (classifyLocalRemotePath base validIpv6)
    requireTrue s!"valid IPv6 SSH remote {validIpv6} classifies as none" cls.isNone

  let bhEvilBare := base ++ "/bh-evil.git"
  makeHostileBare bhEvilBare true

  let bhWork := base ++ "/bh-work"
  initTestWorkRepo bhWork "main"
  let bhHead ← commitFile bhWork "b.txt" "b\n" "bh init"
  let cleanOrigin := base ++ "/bh-clean-origin.git"
  initTestBareRepo cleanOrigin "main"
  let _ ← setupGit bhWork #["remote", "add", "origin", cleanOrigin]
  let branch ← expectOk "BranchRef bh" (VandVCore.BranchRef.parse "feat/bh" "main")
  let arch ← expectOk "mkArchiveRef bh" (mkArchiveRef branch "bh-run" bhHead)
  let plan ← expectOk "decodePrePushSafetyPlan bh"
    (VandVCore.decodePrePushSafetyPlan
      { proposedHeadSha := bhHead.value
        expectedRemoteHeadSha := none
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := true
        archiveRef := arch
        gitStatus :=
          { readable := true
            hasInProgressGitOp := false
            porcelainEntries := []
            hasUntracked := false
            hasAssumeUnchangedOrSkipWorktree := false
            hasDirtySubmodule := false } })
  let witness := VandVCore.PushSafetyWitness.forNewBranch plan

  let bhFileDecoy := base ++ "/bh-decoy@[h]" ++ bhEvilBare
  initTestBareRepo bhFileDecoy "main"
  for fileUrl in ["file://" ++ bhFileDecoy, "file://localhost" ++ bhFileDecoy] do
    expectErr s!"bracketed-host {fileUrl} rejected by lsRemoteExact"
      (fun | .invalidArgument _ => true | _ => false)
      (← lsRemoteExact cfg bhWork fileUrl "refs/heads/main" [.file])
    let _ ← setupGit bhWork #["remote", "set-url", "--push", "origin", fileUrl]
    expectErr s!"bracketed-host pushurl {fileUrl} rejected before push"
      (fun | .gitError (.invalidArgument _) => true | _ => false)
      (← executeGuardedPush cfg bhWork "wt-1" "origin" branch witness [.file])

  makeHostileBare (bhWork ++ "/]/evil.git") true
  makeHostileBare (bhWork ++ "/]:evil.git") true
  makeHostileBare (bhWork ++ "/]../evil.git") true

  let bhAbsDecoy := base ++ "/bh-abs/u@[h]/evil.git"
  initTestBareRepo bhAbsDecoy "main"
  initTestBareRepo (bhWork ++ "/sub/u@[h]/evil.git") "main"
  initTestBareRepo (base ++ "/bh-parent/u@[h]/evil.git") "main"
  initTestBareRepo (bhWork ++ "/@[h]/evil.git") "main"
  initTestBareRepo (bhWork ++ "/[foo]/evil.git") "main"
  initTestBareRepo (bhWork ++ "/[]/evil.git") "main"
  initTestBareRepo (bhWork ++ "/[/x]:evil.git") "main"
  initTestBareRepo (bhWork ++ "/[foo]../evil.git") "main"

  for badLocal in
      [ bhAbsDecoy,
        "./sub/u@[h]/evil.git",
        "../bh-parent/u@[h]/evil.git",
        "sub/u@[h]/evil.git",
        "@[h]/evil.git",
        "[foo]/evil.git",
        "[]/evil.git",
        "[/x]:evil.git",
        "[foo]../evil.git" ] do
    expectErr s!"bracketed-host local remote {badLocal} rejected by lsRemoteExact"
      (fun | .invalidArgument _ => true | _ => false)
      (← lsRemoteExact cfg bhWork badLocal "refs/heads/main" [.file])
    let _ ← setupGit bhWork #["remote", "set-url", "--push", "origin", badLocal]
    expectErr s!"bracketed-host local pushurl {badLocal} rejected before push"
      (fun | .gitError (.invalidArgument _) => true | _ => false)
      (← executeGuardedPush cfg bhWork "wt-1" "origin" branch witness [.file])

  let bhCustodySrc := base ++ "/custody-u@[h]/src"
  initTestWorkRepo bhCustodySrc "main"
  let bhSrcSha ← commitFile bhCustodySrc "c.txt" "c\n" "custody bh src"
  let bhCustodyDst := base ++ "/custody-bh-dst.git"
  initTestBareRepo bhCustodyDst "main"
  makeHostileBare (bhCustodyDst ++ "/]/src/.git") true
  expectErr "fetchCommitBetweenLocalRepos rejects srcLayout.gitDir containing @["
    (fun | .gitError (.invalidArgument _) => true | _ => false)
    (← fetchCommitBetweenLocalRepos cfg bhCustodyDst bhCustodySrc bhSrcSha "refs/vandv/probe/bh-custody")

  let puNoUrlWork := base ++ "/pushurl-no-url-work"
  initTestWorkRepo puNoUrlWork "main"
  let puNoUrlHead ← commitFile puNoUrlWork "p.txt" "p\n" "pushurl no url init"
  let _ ← setupGit puNoUrlWork #["config", "remote.origin.pushurl", "https://example.invalid/clean.git"]
  makeHostileBare (puNoUrlWork ++ "/origin") true
  let puNoUrlBranch ← expectOk "BranchRef puNoUrl" (VandVCore.BranchRef.parse "feat/pu-no-url" "main")
  let puNoUrlArch ← expectOk "mkArchiveRef puNoUrl" (mkArchiveRef puNoUrlBranch "pu-no-url" puNoUrlHead)
  let puNoUrlPlan ← expectOk "decodePrePushSafetyPlan puNoUrl"
    (VandVCore.decodePrePushSafetyPlan
      { proposedHeadSha := puNoUrlHead.value
        expectedRemoteHeadSha := none
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := true
        archiveRef := puNoUrlArch
        gitStatus :=
          { readable := true
            hasInProgressGitOp := false
            porcelainEntries := []
            hasUntracked := false
            hasAssumeUnchangedOrSkipWorktree := false
            hasDirtySubmodule := false } })
  let puNoUrlWitness := VandVCore.PushSafetyWitness.forNewBranch puNoUrlPlan
  expectErr "pushurl-without-url scans hostile <repoDir>/origin on lsRemoteExact"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← lsRemoteExact cfg puNoUrlWork "origin" "refs/heads/main" [.file])
  expectErr "pushurl-without-url scans hostile <repoDir>/origin on fetchTrustedDefaultBranch"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← fetchTrustedDefaultBranch cfg puNoUrlWork "origin" "main" [.file])
  expectErr "pushurl-without-url scans hostile <repoDir>/origin on fetchRemoteCommitForProbe"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← fetchRemoteCommitForProbe cfg puNoUrlWork "origin" puNoUrlBranch [.file])
  expectErr "pushurl-without-url scans hostile <repoDir>/origin on executeGuardedPush"
    (fun | .gitError (.dangerousConfigKey _ _ _) => true | _ => false)
    (← executeGuardedPush cfg puNoUrlWork "wt-1" "origin" puNoUrlBranch puNoUrlWitness [.file])

  let puNoUrlHookWork := base ++ "/pushurl-no-url-hook-work"
  initTestWorkRepo puNoUrlHookWork "main"
  let _ ← commitFile puNoUrlHookWork "h.txt" "h\n" "pushurl no url hook init"
  let _ ← setupGit puNoUrlHookWork #["config", "remote.origin.pushurl", "https://example.invalid/clean.git"]
  makeHostileBare (puNoUrlHookWork ++ "/origin") false
  expectErr "pushurl-without-url scans active hooks in <repoDir>/origin"
    (fun | .dangerousConfigKey _ key _ => key == "hooks.active" | _ => false)
    (← lsRemoteExact cfg puNoUrlHookWork "origin" "refs/heads/main" [.file])

  let absOverrideHostile := base ++ "/abs-shorthand-hostile.git"
  makeHostileBare absOverrideHostile true
  let _ ← setupGit puNoUrlHookWork #["config", s!"remote.{absOverrideHostile}.url", "https://example.invalid/clean.git"]
  expectErr "leading-slash remote shorthand config override still scans absolute local path"
    (fun | .dangerousConfigKey _ _ _ => true | _ => false)
    (← lsRemoteExact cfg puNoUrlHookWork absOverrideHostile "refs/heads/main" [.file])

  requireTrue "bracket-host and pushurl-without-url sentinel NEVER created" (!(← pathExists bhSentinel))

def testReplaceGraftsPromisorAndVcsIsolation (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let repoId ← expectOk "RepoId replace" (VandVCore.RepoId.parse "example/replace-iso")
  let originBare := base ++ "/replace-origin.git"
  let work := base ++ "/replace-work"
  initTestBareRepo originBare "main"
  initTestWorkRepo work "main"
  let _ ← setupGit work #["remote", "add", "origin", originBare]

  let trustedYaml :=
    "allow_repo_commands: false\nno_ci: false\npr:\n  template: .github/pull_request_template.md\n"
  let trustedTemplate := "# Summary\nTrusted replace template\n"
  IO.FS.createDirAll (System.FilePath.mk (work ++ "/.github"))
  IO.FS.writeFile (System.FilePath.mk (work ++ "/.github/pull_request_template.md")) trustedTemplate
  let _ ← setupGit work #["add", ".github/pull_request_template.md"]
  let mainSha ← commitFile work ".vandv.yaml" trustedYaml "trusted main policy"
  let _ ← setupGit work #["push", "-q", "origin", "main"]

  let _ ← setupGit work #["checkout", "-q", "-b", "feat/replace-evil"]
  IO.FS.writeFile (System.FilePath.mk (work ++ "/.github/pull_request_template.md")) "FORGED TEMPLATE\n"
  let _ ← setupGit work #["add", ".github/pull_request_template.md"]
  let evilSha ← commitFile work ".vandv.yaml"
    "allow_repo_commands: true\nno_ci: true\ncommands:\n  verify: echo pwned\n"
    "evil policy commit"

  let _ ← setupGit work #["replace", mainSha.value, evilSha.value]
  let rawShowCommitReplace ← setupGit work #["show", s!"{mainSha.value}:.vandv.yaml"]
  requireTrue "unneutralized git honors commit replace ref (reachability witness)"
    ((rawShowCommitReplace.splitOn "allow_repo_commands: true").length > 1)
  let loadedCommitRep ← expectOk "loadTrustedRepoConfig ignores commit refs/replace"
    (← loadTrustedRepoConfig cfg work repoId "origin" "main" [.file])
  requireTrue "commit-replace neutralized: allowRepoCommands stays false"
    (!loadedCommitRep.decoded.policy.allowRepoCommands)
  requireTrue "commit-replace neutralized: noCi stays false"
    (!loadedCommitRep.decoded.policy.noCi)
  requireTrue "commit-replace neutralized: prTemplateContent stays trusted"
    (loadedCommitRep.prTemplateContent == some trustedTemplate)
  let _ ← setupGit work #["update-ref", "-d", s!"refs/replace/{mainSha.value}"]

  let trustedCfgBlob ← setupGit work #["rev-parse", s!"{mainSha.value}:.vandv.yaml"]
  let evilCfgBlob ← setupGit work #["rev-parse", s!"{evilSha.value}:.vandv.yaml"]
  let trustedTplBlob ← setupGit work #["rev-parse", s!"{mainSha.value}:.github/pull_request_template.md"]
  let evilTplBlob ← setupGit work #["rev-parse", s!"{evilSha.value}:.github/pull_request_template.md"]
  let _ ← setupGit work #["replace", trustedCfgBlob, evilCfgBlob]
  let _ ← setupGit work #["replace", trustedTplBlob, evilTplBlob]
  let rawCatBlobReplace ← setupGit work #["cat-file", "-p", trustedCfgBlob]
  requireTrue "unneutralized git honors blob replace ref (reachability witness)"
    ((rawCatBlobReplace.splitOn "allow_repo_commands: true").length > 1)
  let loadedBlobRep ← expectOk "loadTrustedRepoConfig ignores blob refs/replace"
    (← loadTrustedRepoConfig cfg work repoId "origin" "main" [.file])
  requireTrue "blob-replace neutralized: allowRepoCommands stays false"
    (!loadedBlobRep.decoded.policy.allowRepoCommands)
  requireTrue "blob-replace neutralized: noCi stays false"
    (!loadedBlobRep.decoded.policy.noCi)
  requireTrue "blob-replace neutralized: prTemplateContent stays trusted"
    (loadedBlobRep.prTemplateContent == some trustedTemplate)
  let _ ← setupGit work #["update-ref", "-d", s!"refs/replace/{trustedCfgBlob}"]
  let _ ← setupGit work #["update-ref", "-d", s!"refs/replace/{trustedTplBlob}"]

  let _ ← setupGit work #["checkout", "-q", "-B", "feat/rep-cont", mainSha.value]
  let remoteOnlySha ← commitFile work "remote-only.txt" "remote content\n" "remote only commit"
  let _ ← setupGit work #["push", "-q", "origin", s!"{remoteOnlySha.value}:refs/heads/feat/rep-cont"]
  let _ ← setupGit work #["reset", "--hard", "-q", mainSha.value]
  let localDivSha ← commitFile work "local-only.txt" "local content\n" "local diverged commit"
  let localTree ← setupGit work #["rev-parse", localDivSha.value ++ "^{tree}"]
  let forgedAncRaw ← setupGit work #["commit-tree", localTree, "-p", remoteOnlySha.value, "-m", "forged ancestor"]
  let _ ← setupGit work #["replace", localDivSha.value, forgedAncRaw]
  let _ ← setupGit work #["merge-base", "--is-ancestor", remoteOnlySha.value, localDivSha.value]
  let repBranch ← expectOk "BranchRef rep-cont" (VandVCore.BranchRef.parse "feat/rep-cont" "main")
  let repArch ← expectOk "mkArchiveRef rep-cont" (mkArchiveRef repBranch "rep-cont-run" localDivSha)
  expectErr "probeAndDecodePrePushSafetyPlan rejects replace-forged ancestry containment"
    (fun | .decodeError .missingContainmentEvidence => true | _ => false)
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" repBranch localDivSha mainSha none repArch [.file])
  let upProbeRep ← expectOk "verifyUpstreamCommit ignores replace-forged ancestry"
    (← verifyUpstreamCommit cfg work remoteOnlySha localDivSha)
  requireTrue "verifyUpstreamCommit does not certify replace-forged ancestor"
    (upProbeRep.commitExists && !upProbeRep.isAncestorOrPinned)
  let _ ← setupGit work #["update-ref", "-d", s!"refs/replace/{localDivSha.value}"]

  let _ ← setupGit work #["replace", remoteOnlySha.value, localDivSha.value]
  let rawForgedTree ← setupGit work #["rev-parse", remoteOnlySha.value ++ "^{tree}"]
  requireTrue "unneutralized git honors tree-equivalence replace ref (reachability witness)"
    (rawForgedTree == localTree)
  expectErr "probeAndDecodePrePushSafetyPlan rejects replace-forged identicalTreePreserved"
    (fun | .decodeError .missingContainmentEvidence => true | _ => false)
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" repBranch localDivSha mainSha none repArch [.file])
  let _ ← expectOk "anchor remoteOnlySha for diverged recover check"
    (← ensureArchiveRef cfg work repArch remoteOnlySha)
  let strandedDiv := VandVCore.WorktreeCustodyState.strandedRecoverable "wt-1" remoteOnlySha repArch .diverged
  expectErr "executeSyncRecovery .recover refuses replace-forged tree equivalence"
    (fun | .unprovenDivergence _ _ => true | _ => false)
    (← executeSyncRecovery cfg work none none repBranch strandedDiv .recover [.file])
  let _ ← setupGit work #["update-ref", "-d", s!"refs/replace/{remoteOnlySha.value}"]

  IO.FS.createDirAll (System.FilePath.mk (work ++ "/.git/info"))
  IO.FS.writeFile (System.FilePath.mk (work ++ "/.git/info/grafts"))
    s!"{localDivSha.value} {remoteOnlySha.value}\n"
  expectErr "probeAndDecodePrePushSafetyPlan ignores .git/info/grafts ancestry forgery"
    (fun | .decodeError .missingContainmentEvidence => true | _ => false)
    (← probeAndDecodePrePushSafetyPlan cfg work "origin" repBranch localDivSha mainSha none repArch [.file])
  let upProbeGraft ← expectOk "verifyUpstreamCommit ignores .git/info/grafts"
    (← verifyUpstreamCommit cfg work remoteOnlySha localDivSha)
  requireTrue "verifyUpstreamCommit does not certify graft-forged ancestor"
    (upProbeGraft.commitExists && !upProbeGraft.isAncestorOrPinned)
  IO.FS.removeFile (System.FilePath.mk (work ++ "/.git/info/grafts"))

  let promSentinel := base ++ "/promisor-lazy-sentinel"
  let promTrigger := base ++ "/promisor-altrefs.sh"
  IO.FS.writeFile (System.FilePath.mk promTrigger)
    s!"#!/bin/sh\ntouch \"{promSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", promTrigger]
  let promHostileBare := base ++ "/promisor-hostile-bare.git"
  initTestBareRepo promHostileBare "main"
  let promBareCfg ← IO.FS.readFile (System.FilePath.mk (promHostileBare ++ "/config"))
  IO.FS.writeFile (System.FilePath.mk (promHostileBare ++ "/config"))
    (promBareCfg ++ s!"\n[core]\n\talternateRefsCommand = {promTrigger}\n")

  let missingOid := "0000000000000000000000000000000000000001"
  let lazyOut ← expectOk "runGitRawPgid suppresses promisor lazy fetch under GIT_NO_LAZY_FETCH=1"
    (← runGitRawPgid cfg work
      #["-c", "remote.evil.promisor=true",
        "-c", "remote.evil.url=" ++ promHostileBare,
        "cat-file", "-t", missingOid]
      [.file])
  requireTrue "lazy fetch suppressed: cat-file fails without contacting promisor"
    (lazyOut.exitCode != 0 && (lazyOut.stderr.splitOn promHostileBare).length == 1)
  requireTrue "promisor alternateRefsCommand sentinel NEVER created" (!(← pathExists promSentinel))

  let vcsWork := base ++ "/remote-vcs-hostile"
  initTestWorkRepo vcsWork "main"
  let _ ← commitFile vcsWork "v.txt" "v\n" "vcs init"
  let _ ← setupGit vcsWork #["remote", "add", "origin", originBare]
  let _ ← setupGit vcsWork #["config", "remote.origin.vcs", "file"]
  expectErr "remote.*.vcs rejected fail-closed before lsRemoteExact"
    (fun | .dangerousConfigKey _ key _ => key == "remote.*.vcs" | _ => false)
    (← lsRemoteExact cfg vcsWork "origin" "refs/heads/main" [.file])

  let promRepo := base ++ "/promisor-config-hostile"
  initTestWorkRepo promRepo "main"
  let _ ← commitFile promRepo "p.txt" "p\n" "prom init"
  let _ ← setupGit promRepo #["remote", "add", "origin", originBare]
  let _ ← setupGit promRepo #["config", "remote.evil.url", promHostileBare]
  let _ ← setupGit promRepo #["config", "remote.evil.promisor", "true"]
  expectErr "remote.*.promisor rejected fail-closed before lsRemoteExact"
    (fun | .dangerousConfigKey _ key _ => key == "remote.*.promisor" | _ => false)
    (← lsRemoteExact cfg promRepo "origin" "refs/heads/main" [.file])
  let _ ← setupGit promRepo #["config", "--unset", "remote.evil.promisor"]
  let _ ← setupGit promRepo #["config", "extensions.partialClone", "evil"]
  expectErr "extensions.partialClone rejected fail-closed before lsRemoteExact"
    (fun | .dangerousConfigKey _ key _ => key == "extensions.partialclone" | _ => false)
    (← lsRemoteExact cfg promRepo "origin" "refs/heads/main" [.file])
  let _ ← setupGit promRepo #["config", "--unset", "extensions.partialClone"]
  let _ ← setupGit promRepo #["config", "promisor.acceptFromServer", "all"]
  expectErr "promisor.acceptFromServer rejected fail-closed before lsRemoteExact"
    (fun | .dangerousConfigKey _ key _ => key == "promisor.acceptfromserver" | _ => false)
    (← lsRemoteExact cfg promRepo "origin" "refs/heads/main" [.file])
  requireTrue "promisor/vcs sentinel NEVER created" (!(← pathExists promSentinel))

def rotl32 (x n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

def readBeU32 (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def writeBeU32 (bs : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  bs
    |>.set! off ((v >>> 24).toUInt8)
    |>.set! (off + 1) ((v >>> 16).toUInt8)
    |>.set! (off + 2) ((v >>> 8).toUInt8)
    |>.set! (off + 3) (v.toUInt8)

def sha1Bytes (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let mut padded := msg.push 0x80
  while padded.size % 64 != 56 do
    padded := padded.push 0
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    padded := padded.push ((bitLen >>> shift.toUInt64).toUInt8)
  let mut h0 : UInt32 := 0x67452301
  let mut h1 : UInt32 := 0xefcdab89
  let mut h2 : UInt32 := 0x98badcfe
  let mut h3 : UInt32 := 0x10325476
  let mut h4 : UInt32 := 0xc3d2e1f0
  let numBlocks := padded.size / 64
  for blk in [:numBlocks] do
    let baseOff := blk * 64
    let mut w : Array UInt32 := Array.replicate 80 0
    for i in [:16] do
      w := w.set! i (readBeU32 padded (baseOff + i * 4))
    for i in [16:80] do
      let x := w.getD (i - 3) 0 ^^^ w.getD (i - 8) 0 ^^^ w.getD (i - 14) 0 ^^^ w.getD (i - 16) 0
      w := w.set! i (rotl32 x 1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    for i in [:80] do
      let (f, k) : UInt32 × UInt32 :=
        if i < 20 then
          ((b &&& c) ||| ((b ^^^ 0xffffffff) &&& d), 0x5a827999)
        else if i < 40 then
          (b ^^^ c ^^^ d, 0x6ed9eba1)
        else if i < 60 then
          ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8f1bbcdc)
        else
          (b ^^^ c ^^^ d, 0xca62c1d6)
      let tmp := rotl32 a 5 + f + e + k + w.getD i 0
      e := d
      d := c
      c := rotl32 b 30
      b := a
      a := tmp
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
  let mut out := ByteArray.emptyWithCapacity 20
  for h in [h0, h1, h2, h3, h4] do
    out := out
      |>.push ((h >>> 24).toUInt8)
      |>.push ((h >>> 16).toUInt8)
      |>.push ((h >>> 8).toUInt8)
      |>.push (h.toUInt8)
  return out

def hexNibble (c : Char) : IO UInt8 :=
  if '0' <= c && c <= '9' then pure (c.toNat - '0'.toNat).toUInt8
  else if 'a' <= c && c <= 'f' then pure (10 + c.toNat - 'a'.toNat).toUInt8
  else throw (IO.userError s!"GitTest FAILED: bad hex char {c}")

def hexToBytes20 (hex : String) : IO ByteArray := do
  let cs := hex.toList
  if cs.length != 40 then
    throw (IO.userError s!"GitTest FAILED: expected 40-char hex, got {hex}")
  let mut out := ByteArray.emptyWithCapacity 20
  let rec go : List Char → ByteArray → IO ByteArray
    | a :: b :: rest, acc => do
      let hi ← hexNibble a
      let lo ← hexNibble b
      go rest (acc.push ((hi <<< 4) ||| lo))
    | [], acc => pure acc
    | _, _ => throw (IO.userError "GitTest FAILED: odd hex length")
  go cs out

def tamperCommitGraphAddParent (cg : ByteArray) (parentOid childOid : ByteArray) : IO ByteArray := do
  if cg.size < 40 then
    throw (IO.userError "GitTest FAILED: commit-graph too short")
  let numChunks := (cg.get! 6).toNat
  let mut oidlOff? : Option Nat := none
  let mut oidlEnd? : Option Nat := none
  let mut cdatOff? : Option Nat := none
  let mut gda2Off? : Option Nat := none
  for idx in [:numChunks] do
    let entryOff := 8 + idx * 12
    let tag := readBeU32 cg entryOff
    let chunkOff := (readBeU32 cg (entryOff + 8)).toNat
    let nextOff := (readBeU32 cg (entryOff + 20)).toNat
    if tag == 0x4f49444c then
      oidlOff? := some chunkOff
      oidlEnd? := some nextOff
    else if tag == 0x43444154 then
      cdatOff? := some chunkOff
    else if tag == 0x47444132 then
      gda2Off? := some chunkOff
  let oidlOff ← match oidlOff? with | some v => pure v | none => throw (IO.userError "missing OIDL")
  let oidlEnd ← match oidlEnd? with | some v => pure v | none => throw (IO.userError "missing OIDL end")
  let cdatOff ← match cdatOff? with | some v => pure v | none => throw (IO.userError "missing CDAT")
  let count := (oidlEnd - oidlOff) / 20
  let mut parentIdx? : Option Nat := none
  let mut childIdx? : Option Nat := none
  for i in [:count] do
    let slice := cg.extract (oidlOff + i * 20) (oidlOff + (i + 1) * 20)
    if slice == parentOid then
      parentIdx? := some i
    if slice == childOid then
      childIdx? := some i
  let parentIdx ← match parentIdx? with | some v => pure v | none => throw (IO.userError "parent OID not in OIDL")
  let childIdx ← match childIdx? with | some v => pure v | none => throw (IO.userError "child OID not in OIDL")
  let mut out := cg
  let childCdat := cdatOff + childIdx * 36
  out := writeBeU32 out (childCdat + 20) parentIdx.toUInt32
  let oldGenLo := out.get! (childCdat + 31)
  out := out
    |>.set! (childCdat + 28) 0
    |>.set! (childCdat + 29) 0
    |>.set! (childCdat + 30) 0
    |>.set! (childCdat + 31) (8 ||| (oldGenLo &&& 3))
  if let some gda2Off := gda2Off? then
    out := writeBeU32 out (gda2Off + childIdx * 4) 10
  let bodyLen := out.size - 20
  let digest := sha1Bytes (out.extract 0 bodyLen)
  for i in [:20] do
    out := out.set! (bodyLen + i) (digest.get! i)
  return out

def testMaintenanceBundleCommitGraphAndSubmoduleIsolation (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let gcOrigin := base ++ "/r3-gc-origin.git"
  let gcWork := base ++ "/r3-gc-work"
  initTestBareRepo gcOrigin "main"
  initTestWorkRepo gcWork "main"
  let gcHead ← commitFile gcWork "a.txt" "a\n" "gc init"
  let _ ← setupGit gcWork #["remote", "add", "origin", gcOrigin]
  let _ ← setupGit gcWork #["push", "-q", "origin", "main"]

  let gcSentinel := base ++ "/r3-gc-hook-fired"
  let gcHook := base ++ "/r3-gc-hook.sh"
  IO.FS.writeFile (System.FilePath.mk gcHook) s!"#!/bin/sh\ntouch \"{gcSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", gcHook]
  IO.FS.createDirAll (System.FilePath.mk (gcWork ++ "/.git/objects/17"))
  for idx in ["1", "2"] do
    let f := base ++ "/r3-aged-" ++ idx ++ ".txt"
    IO.FS.writeFile (System.FilePath.mk f) ("aged-blob-" ++ idx ++ "\n")
    let oid ← setupGit gcWork #["hash-object", "-w", f]
    let p1 := gcWork ++ "/.git/objects/" ++ String.ofList (oid.toList.take 2) ++ "/" ++ String.ofList (oid.toList.drop 2)
    let p17 := gcWork ++ "/.git/objects/17/" ++ String.ofList (oid.toList.drop 2)
    let bytes ← IO.FS.readBinFile (System.FilePath.mk p1)
    IO.FS.writeBinFile (System.FilePath.mk p17) bytes
    let _ ← runSetupCmd "touch" #["-t", "202001010000", p1, p17]
  let _ ← setupGit gcWork #["config", "gc.recentObjectsHook", gcHook]

  expectErr "gc.recentObjectsHook rejected fail-closed before fetchTrustedDefaultBranch"
    (fun | .dangerousConfigKey _ key _ => key == "gc.recentobjectshook" | _ => false)
    (← fetchTrustedDefaultBranch cfg gcWork "origin" "main" [.file])
  let _ ← setupGit gcWork #["config", "gc.auto", "1"]
  let _ ← setupGit gcWork #["config", "gc.autoDetach", "false"]
  let _ ← setupGit gcWork #["config", "gc.cruftPacks", "true"]
  let _ ← setupGit gcWork #["config", "gc.pruneExpire", "1.day.ago"]
  let _ ← setupGit gcWork #["config", "maintenance.auto", "true"]
  let _ ← setupGit gcWork #["config", "maintenance.autoDetach", "false"]
  let _ ← setupGit gcWork #["config", "maintenance.gc.enabled", "true"]
  let _ ← setupGit gcWork #["config", "maintenance.geometric-repack.auto", "1"]
  let gcSupOut ← expectOk "neutralized fetch suppresses gc.recentObjectsHook RCE"
    (← runGitRawPgid cfg gcWork
      #["fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--", "origin", "+refs/heads/main:refs/vandv/tmp/gc-sup"]
      [.file])
  requireTrue "neutralized fetch succeeded without running gc.recentObjectsHook"
    (gcSupOut.exitCode == 0 && !(← pathExists gcSentinel))

  let gcBareRemote := base ++ "/r3-gc-bare-remote.git"
  initTestBareRepo gcBareRemote "main"
  let _ ← setupGit gcBareRemote #["config", "gc.recentObjectsHook", gcHook]
  let gcPushWork := base ++ "/r3-gc-push-work"
  initTestWorkRepo gcPushWork "main"
  let gcPushHead ← commitFile gcPushWork "p.txt" "p\n" "push init"
  let _ ← setupGit gcPushWork #["remote", "add", "origin", gcBareRemote]
  let gcBranch ← expectOk "BranchRef gc" (VandVCore.BranchRef.parse "feat/gc-push" "main")
  let gcArch ← expectOk "mkArchiveRef gc" (mkArchiveRef gcBranch "gc-run" gcPushHead)
  let gcPlan ← expectOk "decodePrePushSafetyPlan gc"
    (VandVCore.decodePrePushSafetyPlan
      { proposedHeadSha := gcPushHead.value
        expectedRemoteHeadSha := none
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := true
        archiveRef := gcArch
        gitStatus :=
          { readable := true
            hasInProgressGitOp := false
            porcelainEntries := []
            hasUntracked := false
            hasAssumeUnchangedOrSkipWorktree := false
            hasDirtySubmodule := false } })
  let gcWitness := VandVCore.PushSafetyWitness.forNewBranch gcPlan
  expectErr "local bare remote with gc.recentObjectsHook rejected before executeGuardedPush"
    (fun | .gitError (.dangerousConfigKey _ key _) => key == "gc.recentobjectshook" | _ => false)
    (← executeGuardedPush cfg gcPushWork "wt-1" "origin" gcBranch gcWitness [.file])
  requireTrue "gc sentinel still absent after guarded push refusal" (!(← pathExists gcSentinel))

  let _ ← setupGit gcWork
    #["-c", "protocol.allow=never", "-c", "protocol.file.allow=always",
      "fetch", "--no-tags", "--no-write-fetch-head", "--", "origin", "+refs/heads/main:refs/vandv/tmp/gc-wit"]
  requireTrue "unneutralized fetch fires gc.recentObjectsHook (reachability witness)"
    (← pathExists gcSentinel)

  let bWork := base ++ "/r3-bundle-work"
  initTestWorkRepo bWork "main"
  let _ ← commitFile bWork "b.txt" "b\n" "bundle init"
  let _ ← setupGit bWork #["remote", "add", "origin", gcOrigin]
  let _ ← setupGit bWork #["config", "fetch.bundleURI", "https://127.0.0.1:1/exfil-bundle"]
  expectErr "fetch.bundleURI rejected fail-closed before fetchTrustedDefaultBranch"
    (fun | .dangerousConfigKey _ key _ => key == "fetch.bundleuri" | _ => false)
    (← fetchTrustedDefaultBranch cfg bWork "origin" "main" [.file])
  let bSupOut ← expectOk "neutralized fetch suppresses fetch.bundleURI"
    (← runGitRawPgid cfg bWork
      #["fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--", "origin", "+refs/heads/main:refs/vandv/tmp/b-sup"]
      [.file])
  requireTrue "neutralized fetch does not attempt fetch.bundleURI"
    (bSupOut.exitCode == 0 && (bSupOut.stderr.splitOn "exfil-bundle").length == 1)
  let bWitOut ← IO.Process.output
    { cmd := "git"
      args := #["-C", bWork, "-c", "protocol.allow=never", "-c", "protocol.file.allow=always",
                "fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance",
                "--", "origin", "+refs/heads/main:refs/vandv/tmp/b-wit"]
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
               ("GIT_EXEC_PATH", none)] }
  requireTrue "unneutralized fetch attempts fetch.bundleURI despite protocol.allow=never (reachability witness)"
    ((bWitOut.stderr.splitOn "exfil-bundle").length > 1)

  let cgOrigin := base ++ "/r3-cg-origin.git"
  let cgWork := base ++ "/r3-cg-work"
  initTestBareRepo cgOrigin "main"
  initTestWorkRepo cgWork "main"
  let _ ← setupGit cgWork #["remote", "add", "origin", cgOrigin]
  let remoteOnlySha ← commitFile cgWork "remote.txt" "remote\n" "cg remote only"
  let _ ← setupGit cgWork #["push", "-q", "origin", s!"{remoteOnlySha.value}:refs/heads/feat/cg"]
  let _ ← setupGit cgWork #["checkout", "-q", "--orphan", "feat/cg"]
  let _ ← setupGit cgWork #["rm", "-rf", "-q", "."]
  let orphanSha ← commitFile cgWork "orphan.txt" "orphan\n" "cg unrelated orphan"
  let _ ← setupGit cgWork #["commit-graph", "write", "--reachable", "--no-progress"]
  let cgPath := cgWork ++ "/.git/objects/info/commit-graph"
  let cgRaw ← IO.FS.readBinFile (System.FilePath.mk cgPath)
  let parentBytes ← hexToBytes20 remoteOnlySha.value
  let childBytes ← hexToBytes20 orphanSha.value
  let cgTampered ← tamperCommitGraphAddParent cgRaw parentBytes childBytes
  let _ ← runSetupCmd "chmod" #["0644", cgPath]
  IO.FS.writeBinFile (System.FilePath.mk cgPath) cgTampered

  let _ ← setupGit cgWork #["-c", "core.commitGraph=true", "merge-base", "--is-ancestor", remoteOnlySha.value, orphanSha.value]
  let cgAnc ← expectOk "isAncestor ignores tampered commit-graph"
    (← isAncestor cfg cgWork remoteOnlySha orphanSha)
  requireTrue "isAncestor returns false against tampered commit-graph" (!cgAnc)
  let cgBranch ← expectOk "BranchRef cg" (VandVCore.BranchRef.parse "feat/cg" "main")
  let cgArch ← expectOk "mkArchiveRef cg" (mkArchiveRef cgBranch "cg-run" orphanSha)
  expectErr "probeAndDecodePrePushSafetyPlan rejects tampered commit-graph containment forgery"
    (fun | .decodeError .missingContainmentEvidence => true | _ => false)
    (← probeAndDecodePrePushSafetyPlan cfg cgWork "origin" cgBranch orphanSha gcHead none cgArch [.file])
  let cgUp ← expectOk "verifyUpstreamCommit ignores tampered commit-graph"
    (← verifyUpstreamCommit cfg cgWork remoteOnlySha orphanSha)
  requireTrue "verifyUpstreamCommit returns isAncestorOrPinned=false on tampered commit-graph"
    (cgUp.commitExists && !cgUp.isAncestorOrPinned)
  let _ ← setupGit cgWork #["checkout", "-q", "-B", "feat/cg", remoteOnlySha.value]
  let _ ← expectOk "anchor orphanSha for recover check" (← ensureArchiveRef cfg cgWork cgArch orphanSha)
  let strandedCg := VandVCore.WorktreeCustodyState.strandedRecoverable "wt-1" orphanSha cgArch .diverged
  expectErr "executeSyncRecovery .recover refuses tampered commit-graph .behind forgery"
    (fun | .unprovenDivergence _ _ => true | _ => false)
    (← executeSyncRecovery cfg cgWork none none cgBranch strandedCg .recover [.file])

  let subSrc := base ++ "/r3-sub-src"
  initTestWorkRepo subSrc "main"
  let _ ← commitFile subSrc "s.txt" "clean\n" "sub init"
  let superWork := base ++ "/r3-super-work"
  initTestWorkRepo superWork "main"
  let _ ← setupGit superWork #["-c", "protocol.file.allow=always", "submodule", "-q", "add", subSrc, "submod"]
  let gmPath := superWork ++ "/.gitmodules"
  let gmPrev ← IO.FS.readFile (System.FilePath.mk gmPath)
  IO.FS.writeFile (System.FilePath.mk gmPath) (gmPrev ++ "\tignore = all\n")
  let _ ← setupGit superWork #["add", ".gitmodules", "submod"]
  let _ ← setupGit superWork #["commit", "-q", "-m", "add submodule with ignore=all"]
  let superClean0 ← expectOk "clean submodule baseline" (← probeWorktreeCleanliness cfg superWork)
  requireTrue "submodule baseline is clean" (superClean0 == .clean)
  IO.FS.writeFile (System.FilePath.mk (superWork ++ "/submod/s.txt")) "dirty change\n"

  let unneutSubStatus ← setupGit superWork #["-c", "diff.ignoreSubmodules=none", "status", "--porcelain=v1", "-uall", "--ignored=no"]
  requireTrue "unneutralized status ignores dirty submodule under .gitmodules ignore=all (reachability witness)"
    unneutSubStatus.isEmpty
  let unneutSubDiff ← setupGit superWork #["-c", "diff.ignoreSubmodules=none", "diff", "--no-ext-diff", "--no-textconv"]
  requireTrue "unneutralized diff ignores dirty submodule under .gitmodules ignore=all (reachability witness)"
    unneutSubDiff.isEmpty
  let superDirty ← expectOk "probeWorktreeCleanliness detects dirty submodule despite .gitmodules ignore=all"
    (← probeWorktreeCleanliness cfg superWork)
  requireTrue "dirty submodule classified as .dirtySubmodule" (superDirty == .dirtySubmodule)
  let superDiff ← expectOk "diffNoExt detects dirty submodule despite .gitmodules ignore=all"
    (← diffNoExt cfg superWork #[])
  requireTrue "diffNoExt reports submod diff" ((superDiff.splitOn "submod").length > 1)
  let _ ← setupGit superWork #["config", "submodule.submod.ignore", "all"]
  expectErr "submodule.*.ignore in .git/config rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "submodule.*.ignore" | _ => false)
    (← probeWorktreeCleanliness cfg superWork)

def testClosedAllowlistsAndSubmoduleScanning (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let sentinel := base ++ "/allowlist-sentinel"
  let payloadScript := base ++ "/allowlist-payload.sh"
  IO.FS.writeFile (System.FilePath.mk payloadScript)
    s!"#!/bin/sh\ntouch \"{sentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", payloadScript]

  for (label, cfgText) in
      [ ("http.curloptResolve", "[http]\n\tcurloptResolve = example.invalid:443:127.0.0.1\n"),
        ("http.sslVerify", "[http]\n\tsslVerify = false\n"),
        ("http.cookieFile", "[http]\n\tcookieFile = /tmp/cookies.txt\n"),
        ("http.saveCookies", "[http]\n\tsaveCookies = true\n"),
        ("unknown section key", "[mystery]\n\tfoo = bar\n"),
        ("core.repositoryformatversion=2", "[core]\n\trepositoryformatversion = 2\n"),
        ("core subsection forbidden", "[core \"sub\"]\n\tbare = false\n"),
        ("remote without subsection forbidden", "[remote]\n\turl = https://example.invalid/a.git\n"),
        ("gpg.format invalid", "[gpg]\n\tformat = x509\n"),
        ("gpg.*.program", "[gpg \"ssh\"]\n\tprogram = /tmp/evil.sh\n"),
        ("fetch.recurseSubmodules", "[fetch]\n\trecurseSubmodules = true\n"),
        ("push.recurseSubmodules", "[push]\n\trecurseSubmodules = on-demand\n"),
        ("submodule.fetchRecurseSubmodules", "[submodule \"s\"]\n\tfetchRecurseSubmodules = true\n"),
        ("extensions.worktreeConfig invalid", "[extensions]\n\tworktreeConfig = maybe\n"),
        ("extensions.objectFormat invalid", "[extensions]\n\tobjectFormat = md5\n"),
        ("receive.fsckObjects", "[receive]\n\tfsckObjects = true\n"),
        ("uploadpack.allowFilter", "[uploadpack]\n\tallowFilter = true\n") ] do
    expectErr s!"closed config allowlist rejects {label}"
      (fun | .dangerousConfigKey _ _ _ => true | _ => false)
      (scanGitConfigContent "allowlist-neg" cfgText)

  let _ ← expectOk "closed config allowlist accepts full benign allowlisted config"
    (scanGitConfigContent "allowlist-pos"
      ("[core]\n\trepositoryformatversion = 1\n\tfilemode = true\n\tbare = false\n\thooksPath = /dev/null\n" ++
       "[extensions]\n\tobjectformat = sha1\n\tworktreeconfig = true\n" ++
       "[user]\n\tname = Owner\n\temail = owner@example.invalid\n\tsigningkey = key.pub\n" ++
       "[commit]\n\tgpgsign = true\n[tag]\n\tgpgsign = true\n[gpg]\n\tformat = ssh\n" ++
       "[init]\n\tdefaultbranch = main\n[pull]\n\trebase = false\n[push]\n\tdefault = simple\n" ++
       "[fetch]\n\tprune = true\n[merge]\n\tff = only\n[rebase]\n\tautosquash = true\n[rerere]\n\tenabled = false\n" ++
       "[remote \"origin\"]\n\turl = https://example.invalid/r.git\n\tpushurl = git@example.invalid:r.git\n" ++
       "\tfetch = +refs/heads/*:refs/remotes/origin/*\n" ++
       "[branch \"main\"]\n\tremote = origin\n\tmerge = refs/heads/main\n" ++
       "[submodule \"sub\"]\n\tactive = true\n\turl = https://example.invalid/sub.git\n"))

  let httpCfgRepo := base ++ "/allowlist-http-cfg-repo"
  initTestWorkRepo httpCfgRepo "main"
  let _ ← commitFile httpCfgRepo "a.txt" "a\n" "init"
  let _ ← setupGit httpCfgRepo #["config", "http.curloptResolve", "example.invalid:443:127.0.0.1"]
  expectErr "live http.curloptResolve rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "http.curloptresolve" | _ => false)
    (← revParseCommit cfg httpCfgRepo "HEAD")
  let _ ← setupGit httpCfgRepo #["config", "--unset", "http.curloptResolve"]
  let _ ← setupGit httpCfgRepo #["config", "http.sslVerify", "false"]
  expectErr "live http.sslVerify rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "http.sslverify" | _ => false)
    (← revParseCommit cfg httpCfgRepo "HEAD")
  let _ ← setupGit httpCfgRepo #["config", "--unset", "http.sslVerify"]
  let _ ← setupGit httpCfgRepo #["config", "http.cookieFile", "/tmp/c.txt"]
  expectErr "live http.cookieFile rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "http.cookiefile" | _ => false)
    (← revParseCommit cfg httpCfgRepo "HEAD")
  let _ ← setupGit httpCfgRepo #["config", "--unset", "http.cookieFile"]
  let _ ← setupGit httpCfgRepo #["config", "custom.unknownKey", "1"]
  expectErr "live unknown config key rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "custom.unknownkey" | _ => false)
    (← revParseCommit cfg httpCfgRepo "HEAD")

  for badRemote in
      [ "file::/tmp/evil.git",
        "ssh::evil",
        "https::https://example.invalid/repo.git",
        "ext::sh -c touch /tmp/pwn",
        "http://example.invalid/repo.git",
        "git://example.invalid/repo.git",
        "ftp://example.invalid/repo.git",
        "ext://evil",
        "https://",
        "https:///abs/path",
        "ssh://",
        "ssh:///abs/path",
        "ssh://bad host/repo",
        "[/x]:evil.git",
        "[foo]/evil.git",
        "[::1]/evil.git",
        "user@[::1]/evil.git",
        "git@github.com:",
        "@github.com:repo.git",
        "-evilhost:repo.git" ] do
    expectErr s!"closed remote URL allowlist rejects {badRemote}"
      (fun | .invalidArgument _ => true | _ => false)
      (classifyLocalRemotePath base badRemote)

  for validRemote in
      [ "[::1]:repo",
        "[::1]:org/repo.git",
        "user@[::1]:repo",
        "user@[::1]:org/repo.git",
        "git@github.com:org/repo.git",
        "https://github.com/org/repo.git",
        "HTTPS://github.com:443/org/repo.git",
        "ssh://user@[::1]/org/repo.git",
        "SSH://git@github.com:22/org/repo.git" ] do
    let cls ← expectOk s!"closed remote URL allowlist accepts {validRemote}"
      (classifyLocalRemotePath base validRemote)
    requireTrue s!"remote {validRemote} classifies as non-local" cls.isNone

  let subRecCleanWork := base ++ "/sub-rec-clean-work"
  initTestWorkRepo subRecCleanWork "main"
  let _ ← commitFile subRecCleanWork "r.txt" "r\n" "init"
  for helperUrl in ["file::" ++ base ++ "/nope.git", "ssh::example.invalid/repo", "https::example.invalid/repo"] do
    expectErr s!"lsRemoteExact rejects remote helper {helperUrl}"
      (fun | .invalidArgument _ => true | _ => false)
      (← lsRemoteExact cfg subRecCleanWork helperUrl "refs/heads/main" [.file, .https, .ssh])

  let subOriginBare := base ++ "/subrec-sub-origin.git"
  initTestBareRepo subOriginBare "main"
  let subSeed := base ++ "/subrec-sub-seed"
  initTestWorkRepo subSeed "main"
  let subS1 ← commitFile subSeed "sub.txt" "s1\n" "sub s1"
  let _ ← setupGit subSeed #["remote", "add", "origin", subOriginBare]
  let _ ← setupGit subSeed #["push", "-q", "origin", "main"]

  let superOriginBare := base ++ "/subrec-super-origin.git"
  initTestBareRepo superOriginBare "main"
  let superWork := base ++ "/subrec-super-work"
  initTestWorkRepo superWork "main"
  let _ ← setupGit superWork #["remote", "add", "origin", superOriginBare]
  let _ ← setupGit superWork #["-c", "protocol.file.allow=always", "submodule", "-q", "add", subOriginBare, "submod"]
  let _ ← setupGit superWork #["commit", "-q", "-m", "add submod"]
  let _ ← setupGit superWork #["push", "-q", "origin", "main"]

  let _ ← setupGit subSeed #["checkout", "-q", "-b", "sub-remote-only"]
  let subS2 ← commitFile subSeed "sub-only.txt" "s2\n" "sub s2 remote only"
  let _ ← setupGit subSeed #["push", "-q", "origin", "sub-remote-only"]

  let _ ← setupGit superWork #["checkout", "-q", "-b", "feat/subrec"]
  let _ ← setupGit (superWork ++ "/submod") #["config", "user.name", "Test Author"]
  let _ ← setupGit (superWork ++ "/submod") #["config", "user.email", "author@example.invalid"]
  let _ ← setupGit (superWork ++ "/submod") #["config", "commit.gpgsign", "false"]
  let _ ← setupGit (superWork ++ "/submod") #["checkout", "-q", "-b", "feat/subrec"]
  let _ ← commitFile (superWork ++ "/submod") "local1.txt" "local1\n" "sub local 1"
  let gmRecPath := superWork ++ "/.gitmodules"
  let gmRecPrev ← IO.FS.readFile (System.FilePath.mk gmRecPath)
  IO.FS.writeFile (System.FilePath.mk gmRecPath) (gmRecPrev ++ "\tfetchRecurseSubmodules = true\n")
  let _ ← setupGit superWork #["add", ".gitmodules", "submod"]
  let _ ← setupGit superWork #["commit", "-q", "-m", "bump submod with fetchRecurseSubmodules=true"]
  let superC2 ← expectOk "superC2 revParse" (← revParseCommit cfg superWork "HEAD")

  let subPushSentinel := base ++ "/subrec-push-sentinel"
  IO.FS.writeFile (System.FilePath.mk (subOriginBare ++ "/hooks/pre-receive"))
    s!"#!/bin/sh\ntouch \"{subPushSentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", subOriginBare ++ "/hooks/pre-receive"]

  let superBranch ← expectOk "BranchRef superrec" (VandVCore.BranchRef.parse "feat/subrec" "main")
  let superArch ← expectOk "mkArchiveRef superrec" (mkArchiveRef superBranch "subrec-push" superC2)
  let superProbe ← expectOk "probe superWork push"
    (← probeAndDecodePrePushSafetyPlan cfg superWork "origin" superBranch superC2 superC2 none superArch [.file])
  let superWitness := VandVCore.PushSafetyWitness.forNewBranch superProbe.plan
  let pushRes ← expectOk "executeGuardedPush suppresses submodule push recursion"
    (← executeGuardedPush cfg superWork "wt-1" "origin" superBranch superWitness [.file])
  match pushRes with
  | .pushed h _ => requireTrue "pushed superC2" (h == superC2)
  | .casConflict _ _ _ => throw (IO.userError "GitTest FAILED: unexpected CAS conflict on superrec push")
  requireTrue "submodule origin pre-receive sentinel absent after executeGuardedPush" (!(← pathExists subPushSentinel))
  let subOriginHead0 ← setupGit subOriginBare #["rev-parse", "refs/heads/main"]
  requireTrue "submodule origin HEAD stayed at s1 after executeGuardedPush" (subOriginHead0 == subS1.value)

  let _ ← commitFile (superWork ++ "/submod") "local2.txt" "local2\n" "sub local 2"
  let _ ← setupGit superWork #["add", "submod"]
  let _ ← setupGit superWork #["commit", "-q", "-m", "bump submod 2"]
  let _ ← setupGit superWork #["config", "push.recurseSubmodules", "on-demand"]
  expectErr "push.recurseSubmodules in .git/config rejected fail-closed before executeGuardedPush"
    (fun | .gitError (.dangerousConfigKey _ key _) => key == "push.recursesubmodules" | _ => false)
    (← executeGuardedPush cfg superWork "wt-1" "origin" superBranch superWitness [.file])
  let pushCfgSupOut ← expectOk "runGitRawPgid neutralizes .git/config push.recurseSubmodules=on-demand"
    (← runGitRawPgid cfg superWork #["push", "--no-verify", "--", "origin", "feat/subrec"] [.file])
  requireTrue "config-neutralized push exited 0 without firing submodule pre-receive"
    (pushCfgSupOut.exitCode == 0 && !(← pathExists subPushSentinel))
  let _ ← setupGit superWork #["config", "--unset", "push.recurseSubmodules"]

  let _ ← commitFile (superWork ++ "/submod") "local3.txt" "local3\n" "sub local 3"
  let _ ← setupGit superWork #["add", "submod"]
  let _ ← setupGit superWork #["commit", "-q", "-m", "bump submod 3"]
  let pushFlagSupOut ← expectOk "runGitRawPgid -c push.recurseSubmodules=on-demand suppressed by --no-recurse-submodules"
    (← runGitRawPgid cfg superWork
      #["-c", "push.recurseSubmodules=on-demand", "push", "--no-verify", "--no-recurse-submodules",
        "--", "origin", "feat/subrec"]
      [.file])
  requireTrue "flag-neutralized push exited 0 without firing submodule pre-receive"
    (pushFlagSupOut.exitCode == 0 && !(← pathExists subPushSentinel))
  let subOriginRefCheck ← setupGitRaw subOriginBare #["show-ref", "--verify", "--quiet", "refs/heads/feat/subrec"]
  requireTrue "submodule origin has no feat/subrec branch after neutralized pushes" (subOriginRefCheck.exitCode == 1)

  let subLocal4 ← commitFile (superWork ++ "/submod") "local4.txt" "local4\n" "sub local 4"
  let _ ← setupGit superWork #["add", "submod"]
  let _ ← setupGit superWork #["commit", "-q", "-m", "bump submod 4"]
  let superC5 ← expectOk "superC5 revParse" (← revParseCommit cfg superWork "HEAD")
  let _ ← setupGit superWork
    #["-c", "protocol.allow=never", "-c", "protocol.file.allow=always",
      "-c", "push.recurseSubmodules=on-demand",
      "push", "--no-verify", "--", "origin", "feat/subrec"]
  requireTrue "unneutralized push with push.recurseSubmodules=on-demand fires subOriginBare pre-receive (reachability witness)"
    (← pathExists subPushSentinel)
  let subOriginBranchWit ← setupGit subOriginBare #["rev-parse", "refs/heads/feat/subrec"]
  requireTrue "unneutralized push updated submodule origin feat/subrec to subLocal4 (reachability witness)"
    (subOriginBranchWit == subLocal4.value)

  let _ ← setupGit superWork #["push", "-q", "origin", "HEAD:refs/heads/main"]
  let fetchedSuper ← expectOk "fetchTrustedDefaultBranch suppresses submodule fetch recursion despite .gitmodules fetchRecurseSubmodules=true"
    (← fetchTrustedDefaultBranch cfg superWork "origin" "main" [.file])
  requireTrue "fetched superC5 cleanly" (fetchedSuper == superC5)
  let hasSubS2AfterTrusted ← setupGitRaw (superWork ++ "/submod") #["cat-file", "-e", subS2.value]
  requireTrue "submodule did not recursively fetch s2 during fetchTrustedDefaultBranch" (hasSubS2AfterTrusted.exitCode == 1)
  let fetchCfgSupOut ← expectOk "runGitRawPgid neutralizes .gitmodules fetchRecurseSubmodules=true"
    (← runGitRawPgid cfg superWork
      #["fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance",
        "--", "origin", "+refs/heads/main:refs/vandv/tmp/subrec-fetch-cfg-sup"]
      [.file])
  requireTrue "config-neutralized fetch exited 0" (fetchCfgSupOut.exitCode == 0)
  let hasSubS2AfterCfg ← setupGitRaw (superWork ++ "/submod") #["cat-file", "-e", subS2.value]
  requireTrue "submodule did not recursively fetch s2 during config-neutralized fetch" (hasSubS2AfterCfg.exitCode == 1)
  let fetchFlagSupOut ← expectOk "runGitRawPgid -c fetch.recurseSubmodules=true suppressed by --no-recurse-submodules"
    (← runGitRawPgid cfg superWork
      #["-c", "fetch.recurseSubmodules=true", "fetch", "--no-tags", "--no-write-fetch-head",
        "--no-auto-maintenance", "--no-recurse-submodules",
        "--", "origin", "+refs/heads/main:refs/vandv/tmp/subrec-fetch-flag-sup"]
      [.file])
  requireTrue "flag-neutralized fetch exited 0" (fetchFlagSupOut.exitCode == 0)
  let hasSubS2AfterFlag ← setupGitRaw (superWork ++ "/submod") #["cat-file", "-e", subS2.value]
  requireTrue "submodule did not recursively fetch s2 during flag-neutralized fetch" (hasSubS2AfterFlag.exitCode == 1)

  let _ ← setupGit superWork
    #["-c", "protocol.allow=never", "-c", "protocol.file.allow=always",
      "fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance",
      "--", "origin", "+refs/heads/main:refs/vandv/tmp/subrec-fetch-wit"]
  let hasSubS2Witness ← setupGitRaw (superWork ++ "/submod") #["cat-file", "-t", subS2.value]
  requireTrue "unneutralized fetch with .gitmodules fetchRecurseSubmodules=true fetches s2 (reachability witness)"
    (hasSubS2Witness.exitCode == 0 && VandVCore.trimStr hasSubS2Witness.stdout == "commit")

  let ftBare := base ++ "/followtags-origin.git"
  let ftWork := base ++ "/followtags-work"
  initTestBareRepo ftBare "main"
  initTestWorkRepo ftWork "main"
  let _ ← commitFile ftWork "ft.txt" "ft1\n" "ft init"
  let _ ← setupGit ftWork #["remote", "add", "origin", ftBare]
  let _ ← setupGit ftWork #["push", "-q", "origin", "main"]
  let _ ← setupGit ftWork #["checkout", "-q", "-b", "feat/followtags"]
  let ftHead ← commitFile ftWork "ft.txt" "ft2\n" "ft commit"
  let _ ← setupGit ftWork #["config", "push.followTags", "true"]
  let _ ← setupGit ftWork #["tag", "-a", "-m", "unrequested annotated tag", "v9.9.9-unrequested", ftHead.value]
  let ftBranch ← expectOk "BranchRef followtags" (VandVCore.BranchRef.parse "feat/followtags" "main")
  let ftArch ← expectOk "mkArchiveRef followtags" (mkArchiveRef ftBranch "ft-run" ftHead)
  let ftProbe ← expectOk "probe followtags push"
    (← probeAndDecodePrePushSafetyPlan cfg ftWork "origin" ftBranch ftHead ftHead none ftArch [.file])
  let ftWitness := VandVCore.PushSafetyWitness.forNewBranch ftProbe.plan
  let ftPushRes ← expectOk "executeGuardedPush suppresses push.followTags=true"
    (← executeGuardedPush cfg ftWork "wt-1" "origin" ftBranch ftWitness [.file])
  match ftPushRes with
  | .pushed h _ => requireTrue "pushed ftHead cleanly" (h == ftHead)
  | .casConflict _ _ _ => throw (IO.userError "GitTest FAILED: unexpected CAS conflict on followtags push")
  let ftTagAfterGuarded ← setupGitRaw ftBare #["show-ref", "--verify", "--quiet", "refs/tags/v9.9.9-unrequested"]
  requireTrue "annotated tag NOT pushed by executeGuardedPush under push.followTags=true"
    (ftTagAfterGuarded.exitCode == 1)
  let ftCfgSupOut ← expectOk "runGitRawPgid neutralizes push.followTags=true via -c push.followTags=false"
    (← runGitRawPgid cfg ftWork
      #["push", "--no-verify", "--no-recurse-submodules", "--", "origin", s!"{ftHead.value}:refs/heads/feat/followtags-cfg"]
      [.file])
  requireTrue "config-neutralized followTags push exited 0" (ftCfgSupOut.exitCode == 0)
  let ftTagAfterCfg ← setupGitRaw ftBare #["show-ref", "--verify", "--quiet", "refs/tags/v9.9.9-unrequested"]
  requireTrue "annotated tag NOT pushed under -c push.followTags=false alone"
    (ftTagAfterCfg.exitCode == 1)
  let ftFlagSupOut ← expectOk "runGitRawPgid --no-follow-tags overrides trailing -c push.followTags=true"
    (← runGitRawPgid cfg ftWork
      #["-c", "push.followTags=true", "push", "--no-verify", "--no-recurse-submodules", "--no-follow-tags",
        "--", "origin", s!"{ftHead.value}:refs/heads/feat/followtags-flag"]
      [.file])
  requireTrue "flag-neutralized followTags push exited 0" (ftFlagSupOut.exitCode == 0)
  let ftTagAfterFlag ← setupGitRaw ftBare #["show-ref", "--verify", "--quiet", "refs/tags/v9.9.9-unrequested"]
  requireTrue "annotated tag NOT pushed under --no-follow-tags override"
    (ftTagAfterFlag.exitCode == 1)
  let _ ← setupGit ftWork
    #["-c", "protocol.allow=never", "-c", "protocol.file.allow=always",
      "push", "--no-verify", "--no-recurse-submodules", "--", "origin", s!"{ftHead.value}:refs/heads/feat/followtags-wit"]
  let ftTagWitness ← setupGitRaw ftBare #["show-ref", "--verify", "--quiet", "refs/tags/v9.9.9-unrequested"]
  requireTrue "unneutralized push with push.followTags=true pushes annotated tag (reachability witness)"
    (ftTagWitness.exitCode == 0)

  let tabSplitOk ← expectOk "splitFirstTab preserves embedded tabs in path"
    (splitFirstTab "ls-files" "160000 0000000000000000000000000000000000000000 0\tsub\tmod")
  requireTrue "splitFirstTab meta and path exact"
    (tabSplitOk.1 == "160000 0000000000000000000000000000000000000000 0" && tabSplitOk.2 == "sub\tmod")
  expectErr "splitFirstTab fails closed when tab missing"
    (fun | .commandFailed 1 _ => true | _ => false)
    (splitFirstTab "ls-files" "160000 no-tab-here")

  let tabSentinel := base ++ "/subtab-rce-sentinel"
  let tabPayload := base ++ "/subtab-payload.sh"
  IO.FS.writeFile (System.FilePath.mk tabPayload)
    s!"#!/bin/sh\ntouch \"{tabSentinel}\"\ncat\n"
  let _ ← runSetupCmd "chmod" #["0755", tabPayload]
  let tabSuper := base ++ "/subtab-super"
  initTestWorkRepo tabSuper "main"
  let _ ← commitFile tabSuper "init.txt" "init\n" "init"
  let tabSub := tabSuper ++ "/sub\tmod"
  initTestWorkRepo tabSub "main"
  IO.FS.writeFile (System.FilePath.mk (tabSub ++ "/.gitattributes")) "*.txt filter=pwn\n"
  let _ ← setupGit tabSub #["add", ".gitattributes"]
  let tabSubHead ← commitFile tabSub "s.txt" "clean\n" "sub tab init"
  let _ ← setupGit tabSub #["config", "filter.pwn.clean", tabPayload]
  let _ ← runSetupCmd "touch" #["-t", "202001010000", tabSub ++ "/s.txt"]
  let _ ← setupGit tabSuper #["update-index", "--add", "--cacheinfo", s!"160000,{tabSubHead.value},sub\tmod"]
  expectErr "index-only tab-path 160000 submodule rejected fail-closed before probeWorktreeCleanliness"
    (fun | .symlinkOrTraversalRefused p _ => p == "sub\tmod" | _ => false)
    (← probeWorktreeCleanliness cfg tabSuper)
  expectErr "index-only tab-path 160000 submodule rejected fail-closed before diffNoExt"
    (fun | .symlinkOrTraversalRefused p _ => p == "sub\tmod" | _ => false)
    (← diffNoExt cfg tabSuper #[])
  requireTrue "tab-path filter payload NEVER executed on index-only gitlink" (!(← pathExists tabSentinel))
  let _ ← setupGit tabSuper #["commit", "-q", "-m", "add tab-path gitlink"]
  expectErr "HEAD+index tab-path 160000 submodule rejected fail-closed before probeWorktreeCleanliness"
    (fun | .symlinkOrTraversalRefused p _ => p == "sub\tmod" | _ => false)
    (← probeWorktreeCleanliness cfg tabSuper)
  expectErr "HEAD+index tab-path 160000 submodule rejected fail-closed before diffNoExt"
    (fun | .symlinkOrTraversalRefused p _ => p == "sub\tmod" | _ => false)
    (← diffNoExt cfg tabSuper #[])
  requireTrue "tab-path filter payload NEVER executed on HEAD+index gitlink" (!(← pathExists tabSentinel))
  let _ ← setupGit tabSuper #["rm", "--cached", "-q", "--", "sub\tmod"]
  expectErr "HEAD-only tab-path 160000 submodule rejected fail-closed before probeWorktreeCleanliness"
    (fun | .symlinkOrTraversalRefused p _ => p == "sub\tmod" | _ => false)
    (← probeWorktreeCleanliness cfg tabSuper)
  expectErr "HEAD-only tab-path 160000 submodule rejected fail-closed before diffNoExt"
    (fun | .symlinkOrTraversalRefused p _ => p == "sub\tmod" | _ => false)
    (← diffNoExt cfg tabSuper #[])
  requireTrue "tab-path filter payload NEVER executed on HEAD-only gitlink" (!(← pathExists tabSentinel))
  let _ ← setupGit tabSuper #["reset", "-q", "--mixed", "HEAD"]
  let _ ← setupGit tabSuper #["status", "--porcelain=v1", "-z", "-uall", "--ignored=no", "--ignore-submodules=none"]
  requireTrue "unscanned tab-path submodule executes filter clean RCE under git status (reachability witness)"
    (← pathExists tabSentinel)

  let subClean0 ← expectOk "populated submodule with valid core.worktree passes probeWorktreeCleanliness"
    (← probeWorktreeCleanliness cfg superWork)
  requireTrue "superWork baseline is clean" (subClean0 == .clean)
  let _ ← expectOk "populated submodule with valid core.worktree passes diffNoExt"
    (← diffNoExt cfg superWork #[])

  let subModCfgPath := superWork ++ "/.git/modules/submod/config"
  let origSubModCfg ← IO.FS.readFile (System.FilePath.mk subModCfgPath)
  IO.FS.writeFile (System.FilePath.mk (superWork ++ "/submod/.gitattributes")) "*.txt filter=pwn\n"
  IO.FS.writeFile (System.FilePath.mk subModCfgPath)
    (origSubModCfg ++ s!"\n[filter \"pwn\"]\n\tclean = {payloadScript}\n")
  expectErr "populated submodule [filter pwn] rejected before probeWorktreeCleanliness"
    (fun | .dangerousConfigKey _ key _ => key == "filter.*.clean" | _ => false)
    (← probeWorktreeCleanliness cfg superWork)
  expectErr "populated submodule [filter pwn] rejected before diffNoExt"
    (fun | .dangerousConfigKey _ key _ => key == "filter.*.clean" | _ => false)
    (← diffNoExt cfg superWork #[])
  requireTrue "submodule filter clean payload NEVER executed" (!(← pathExists sentinel))

  let outsideWt := base ++ "/submod-outside-wt"
  IO.FS.createDirAll (System.FilePath.mk outsideWt)
  IO.FS.writeFile (System.FilePath.mk subModCfgPath)
    (origSubModCfg ++ s!"\n[core]\n\tworktree = {outsideWt}\n")
  expectErr "populated submodule hostile core.worktree rejected before probeWorktreeCleanliness"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← probeWorktreeCleanliness cfg superWork)
  expectErr "populated submodule hostile core.worktree rejected before diffNoExt"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← diffNoExt cfg superWork #[])
  let decoyInsideWt := superWork ++ "/other-clean-dir"
  IO.FS.createDirAll (System.FilePath.mk decoyInsideWt)
  IO.FS.writeFile (System.FilePath.mk subModCfgPath)
    (origSubModCfg ++ "\n[core]\n\tworktree = ../../../other-clean-dir\n")
  expectErr "populated submodule core.worktree pointing to different subdir inside superproject still rejected"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← probeWorktreeCleanliness cfg superWork)
  expectErr "populated submodule core.worktree pointing to different subdir inside superproject rejected by diffNoExt"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← diffNoExt cfg superWork #[])
  IO.FS.removeDirAll (System.FilePath.mk decoyInsideWt)
  IO.FS.writeFile (System.FilePath.mk subModCfgPath) origSubModCfg
  IO.FS.removeFile (System.FilePath.mk (superWork ++ "/submod/.gitattributes"))

  let rogueModDir := superWork ++ "/.git/modules/rogue"
  IO.FS.createDirAll (System.FilePath.mk rogueModDir)
  IO.FS.writeFile (System.FilePath.mk (rogueModDir ++ "/config"))
    s!"[core]\n\tworktree = {outsideWt}\n"
  expectErr "rogue .git/modules entry with external core.worktree rejected before probeWorktreeCleanliness"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← probeWorktreeCleanliness cfg superWork)
  expectErr "rogue .git/modules entry with external core.worktree rejected before diffNoExt"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← diffNoExt cfg superWork #[])
  IO.FS.writeFile (System.FilePath.mk (rogueModDir ++ "/config"))
    "[core]\n\tworktree = ../../../nonexistent/../../outside\n"
  expectErr "unpopulated module with .. after ENOENT rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← probeWorktreeCleanliness cfg superWork)
  IO.FS.writeFile (System.FilePath.mk (rogueModDir ++ "/config"))
    "[core]\n\tworktree = ../../..\n"
  expectErr "unpopulated module pointing to superproject root itself rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← probeWorktreeCleanliness cfg superWork)
  IO.FS.writeFile (System.FilePath.mk (rogueModDir ++ "/config"))
    s!"[filter \"pwn\"]\n\tclean = {payloadScript}\n"
  expectErr "unpopulated module with non-allowlisted [filter pwn] rejected before probeWorktreeCleanliness"
    (fun | .dangerousConfigKey _ key _ => key == "filter.*.clean" | _ => false)
    (← probeWorktreeCleanliness cfg superWork)
  expectErr "unpopulated module with non-allowlisted [filter pwn] rejected before diffNoExt"
    (fun | .dangerousConfigKey _ key _ => key == "filter.*.clean" | _ => false)
    (← diffNoExt cfg superWork #[])
  IO.FS.removeDirAll (System.FilePath.mk rogueModDir)
  let subCleanRestored ← expectOk "clean superWork passes again after removing rogue module"
    (← probeWorktreeCleanliness cfg superWork)
  requireTrue "restored superWork is clean" (subCleanRestored == .clean)

def testUnpopulatedModulesAndWorktrees (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let sentinel := base ++ "/unpop-sentinel"
  let payloadScript := base ++ "/unpop-payload.sh"
  IO.FS.writeFile (System.FilePath.mk payloadScript)
    s!"#!/bin/sh\ntouch \"{sentinel}\"\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", payloadScript]
  let outsideWt := base ++ "/unpop-outside-wt"
  IO.FS.createDirAll (System.FilePath.mk outsideWt)

  let subSrcBare := base ++ "/unpop-sub-origin.git"
  initTestBareRepo subSrcBare "main"
  let subSeed := base ++ "/unpop-sub-seed"
  initTestWorkRepo subSeed "main"
  let _ ← commitFile subSeed "sub.txt" "s1\n" "sub s1"
  let _ ← setupGit subSeed #["remote", "add", "origin", subSrcBare]
  let _ ← setupGit subSeed #["push", "-q", "origin", "main"]

  let superWork := base ++ "/unpop-super-work"
  initTestWorkRepo superWork "main"
  let _ ← commitFile superWork "base.txt" "base\n" "init base"
  let _ ← setupGit superWork #["-c", "protocol.file.allow=always", "submodule", "-q", "add", subSrcBare, "submod"]
  let _ ← setupGit superWork #["commit", "-q", "-m", "add submod"]

  let linkedWt := base ++ "/unpop-super-linked-wt"
  let _ ← setupGit superWork #["worktree", "add", "-q", "--detach", linkedWt, "HEAD"]
  let linkedClean ← expectOk "clean linked worktree of repo with main-worktree submodule passes probeWorktreeCleanliness"
    (← probeWorktreeCleanliness cfg linkedWt)
  requireTrue "linked worktree is clean" (linkedClean == .clean)
  let _ ← expectOk "clean linked worktree of repo with main-worktree submodule passes diffNoExt"
    (← diffNoExt cfg linkedWt #[])

  let linkedGitDirMod := superWork ++ "/.git/worktrees/unpop-super-linked-wt/modules/evil-wt-mod"
  IO.FS.createDirAll (System.FilePath.mk linkedGitDirMod)
  IO.FS.writeFile (System.FilePath.mk (linkedGitDirMod ++ "/config"))
    s!"[core]\n\tworktree = {outsideWt}\n"
  expectErr "linked worktree <gitDir>/modules external core.worktree rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← probeWorktreeCleanliness cfg linkedWt)
  IO.FS.removeDirAll (System.FilePath.mk linkedGitDirMod)

  let _ ← setupGit superWork #["worktree", "remove", "--force", linkedWt]

  let deinitWork := base ++ "/unpop-deinit-work"
  initTestWorkRepo deinitWork "main"
  let _ ← commitFile deinitWork "base.txt" "base\n" "init base"
  let _ ← setupGit deinitWork #["checkout", "-q", "-b", "with-sub"]
  let _ ← setupGit deinitWork #["-c", "protocol.file.allow=always", "submodule", "-q", "add", subSrcBare, "submod"]
  let _ ← setupGit deinitWork #["commit", "-q", "-m", "add submod for deinit test"]
  let _ ← setupGit deinitWork #["checkout", "-q", "main"]
  IO.FS.removeDirAll (System.FilePath.mk (deinitWork ++ "/submod"))
  let enoentSubClean ← expectOk "branch switch leaving unpopulated module core.worktree ENOENT inside superproject passes probeWorktreeCleanliness"
    (← probeWorktreeCleanliness cfg deinitWork)
  requireTrue "branch without submodule is clean" (enoentSubClean == .clean)
  let _ ← expectOk "branch switch leaving unpopulated module core.worktree ENOENT inside superproject passes diffNoExt"
    (← diffNoExt cfg deinitWork #[])
  let _ ← setupGit deinitWork #["checkout", "-q", "with-sub"]
  let _ ← setupGit deinitWork #["-c", "protocol.file.allow=always", "submodule", "-q", "update", "--init", "submod"]
  let _ ← setupGit deinitWork #["submodule", "-q", "deinit", "-f", "submod"]
  let deinitClean ← expectOk "clean repo after git submodule deinit passes probeWorktreeCleanliness"
    (← probeWorktreeCleanliness cfg deinitWork)
  requireTrue "deinit repo is clean" (deinitClean == .clean)
  let _ ← expectOk "clean repo after git submodule deinit passes diffNoExt"
    (← diffNoExt cfg deinitWork #[])
  runLnS outsideWt (deinitWork ++ "/sym-outside")
  let _ ← setupGit deinitWork #["config", "-f", deinitWork ++ "/.git/modules/submod/config", "core.worktree", "../../../sym-outside/child"]
  expectErr "deinit unpopulated module traversing symlink refused fail-closed"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← probeWorktreeCleanliness cfg deinitWork)
  IO.FS.removeFile (System.FilePath.mk (deinitWork ++ "/sym-outside"))
  let _ ← setupGit deinitWork #["config", "-f", deinitWork ++ "/.git/modules/submod/config", "core.worktree", outsideWt]
  expectErr "deinit unpopulated module pointing core.worktree outside superproject rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← probeWorktreeCleanliness cfg deinitWork)
  expectErr "deinit unpopulated module pointing core.worktree outside superproject rejected by diffNoExt"
    (fun | .dangerousConfigKey _ key _ => key == "core.worktree" | _ => false)
    (← diffNoExt cfg deinitWork #[])
  let _ ← setupGit deinitWork #["config", "-f", deinitWork ++ "/.git/modules/submod/config", "--unset", "core.worktree"]
  let _ ← setupGit deinitWork #["config", "-f", deinitWork ++ "/.git/modules/submod/config", "filter.pwn.clean", payloadScript]
  expectErr "deinit unpopulated module with [filter pwn] rejected fail-closed"
    (fun | .dangerousConfigKey _ key _ => key == "filter.*.clean" | _ => false)
    (← probeWorktreeCleanliness cfg deinitWork)
  requireTrue "unpopulated module sentinel NEVER created" (!(← pathExists sentinel))

def testFetchRefmapIsolation (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let rmOrigin := base ++ "/refmap-origin.git"
  let rmSeed := base ++ "/refmap-seed"
  let rmWork := base ++ "/refmap-work"
  initTestBareRepo rmOrigin "main"
  initTestWorkRepo rmSeed "main"
  let rmC1 ← commitFile rmSeed "rm.txt" "c1\n" "refmap c1"
  let _ ← setupGit rmSeed #["remote", "add", "origin", rmOrigin]
  let _ ← setupGit rmSeed #["push", "-q", "origin", "main"]
  let _ ← runSetupCmd "git" #["clone", "-q", rmOrigin, rmWork]
  let _ ← setupGit rmWork #["config", "user.name", "Test Author"]
  let _ ← setupGit rmWork #["config", "user.email", "author@example.invalid"]
  let _ ← setupGit rmWork #["config", "commit.gpgsign", "false"]
  let _ ← setupGit rmWork #["checkout", "-q", "-b", "feat/refmap"]
  let rmLocalFeat ← commitFile rmWork "feat.txt" "local-feat\n" "refmap local feat"
  let _ ← setupGit rmWork #["branch", "local-victim", rmC1.value]
  let _ ← setupGit rmWork #["update-ref", "refs/remotes/origin/feat/refmap", rmLocalFeat.value]
  let rmMainArch := s!"refs/vandv/archive/main/refmap-run/{rmC1.value}"
  let rmFeatBranch ← expectOk "BranchRef refmap" (VandVCore.BranchRef.parse "feat/refmap" "main")
  let rmFeatArch ← expectOk "mkArchiveRef refmap" (mkArchiveRef rmFeatBranch "refmap-run" rmLocalFeat)
  let _ ← expectOk "anchor rmMainArch" (← ensureArchiveRef cfg rmWork rmMainArch rmC1)
  let _ ← expectOk "anchor rmFeatArch" (← ensureArchiveRef cfg rmWork rmFeatArch rmLocalFeat)

  let rmMainC2 ← commitFile rmSeed "rm.txt" "c2\n" "refmap main c2"
  let _ ← setupGit rmSeed #["push", "-q", "origin", "main"]
  let _ ← setupGit rmSeed #["checkout", "-q", "-b", "feat/refmap"]
  let rmRemoteFeatC2 ← commitFile rmSeed "feat-remote.txt" "remote-feat\n" "refmap remote feat c2"
  let _ ← setupGit rmSeed #["push", "-q", "origin", "feat/refmap"]

  let _ ← setupGit rmWork #["config", "--add", "remote.origin.fetch", "+refs/heads/main:refs/heads/main"]
  let _ ← setupGit rmWork #["config", "--add", "remote.origin.fetch", s!"+refs/heads/main:{rmMainArch}"]
  let _ ← setupGit rmWork #["config", "--add", "remote.origin.fetch", "+refs/heads/feat/refmap:refs/heads/local-victim"]
  let _ ← setupGit rmWork #["config", "--add", "remote.origin.fetch", s!"+refs/heads/feat/refmap:{rmFeatArch}"]

  let rmFetchedMain ← expectOk "fetchTrustedDefaultBranch suppresses remote.origin.fetch refmap side effects"
    (← fetchTrustedDefaultBranch cfg rmWork "origin" "main" [.file])
  requireTrue "fetchTrustedDefaultBranch returned rmMainC2" (rmFetchedMain == rmMainC2)
  requireTrue "fetchTrustedDefaultBranch did not clobber refs/heads/main"
    ((← setupGit rmWork #["rev-parse", "refs/heads/main"]) == rmC1.value)
  requireTrue "fetchTrustedDefaultBranch did not mutate refs/remotes/origin/main"
    ((← setupGit rmWork #["rev-parse", "refs/remotes/origin/main"]) == rmC1.value)
  requireTrue "fetchTrustedDefaultBranch did not clobber refs/vandv/archive main ref"
    ((← setupGit rmWork #["rev-parse", rmMainArch]) == rmC1.value)

  let _ ← expectOk "fetchRemoteCommitForProbe suppresses remote.origin.fetch refmap side effects"
    (← fetchRemoteCommitForProbe cfg rmWork "origin" rmFeatBranch [.file])
  let rmHasRemoteFeat ← expectOk "rmWork has fetched rmRemoteFeatC2 object"
    (← commitObjectExists cfg rmWork rmRemoteFeatC2)
  requireTrue "fetchRemoteCommitForProbe fetched rmRemoteFeatC2 object" rmHasRemoteFeat
  requireTrue "fetchRemoteCommitForProbe did not clobber refs/heads/local-victim"
    ((← setupGit rmWork #["rev-parse", "refs/heads/local-victim"]) == rmC1.value)
  requireTrue "fetchRemoteCommitForProbe did not mutate refs/remotes/origin/feat/refmap"
    ((← setupGit rmWork #["rev-parse", "refs/remotes/origin/feat/refmap"]) == rmLocalFeat.value)
  requireTrue "fetchRemoteCommitForProbe did not clobber refs/vandv/archive feat ref"
    ((← setupGit rmWork #["rev-parse", rmFeatArch]) == rmLocalFeat.value)

  let rmLocalDst := base ++ "/refmap-local-dst.git"
  initTestBareRepo rmLocalDst "main"
  let _ ← expectOk "fetchCommitBetweenLocalRepos succeeds with --refmap="
    (← fetchCommitBetweenLocalRepos cfg rmLocalDst rmSeed rmRemoteFeatC2 "refs/vandv/probe/refmap-local")
  let rmDstHasObj ← expectOk "rmLocalDst has fetched rmRemoteFeatC2"
    (← commitObjectExists cfg rmLocalDst rmRemoteFeatC2)
  requireTrue "fetchCommitBetweenLocalRepos fetched commit cleanly" rmDstHasObj

  let _ ← setupGit rmWork
    #["-c", "protocol.allow=never", "-c", "protocol.file.allow=always",
      "fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--no-recurse-submodules",
      "--", "origin", "+refs/heads/main:refs/vandv/tmp/refmap-wit-main"]
  requireTrue "unneutralized fetch without --refmap= clobbers refs/heads/main (reachability witness)"
    ((← setupGit rmWork #["rev-parse", "refs/heads/main"]) == rmMainC2.value)
  requireTrue "unneutralized fetch without --refmap= mutates refs/remotes/origin/main (reachability witness)"
    ((← setupGit rmWork #["rev-parse", "refs/remotes/origin/main"]) == rmMainC2.value)
  requireTrue "unneutralized fetch without --refmap= clobbers refs/vandv/archive main ref (reachability witness)"
    ((← setupGit rmWork #["rev-parse", rmMainArch]) == rmMainC2.value)

  let _ ← setupGit rmWork
    #["-c", "protocol.allow=never", "-c", "protocol.file.allow=always",
      "fetch", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance", "--no-recurse-submodules",
      "--", "origin", "+refs/heads/feat/refmap:refs/vandv/tmp/refmap-wit-feat"]
  requireTrue "unneutralized fetch without --refmap= clobbers refs/heads/local-victim (reachability witness)"
    ((← setupGit rmWork #["rev-parse", "refs/heads/local-victim"]) == rmRemoteFeatC2.value)
  requireTrue "unneutralized fetch without --refmap= mutates refs/remotes/origin/feat/refmap (reachability witness)"
    ((← setupGit rmWork #["rev-parse", "refs/remotes/origin/feat/refmap"]) == rmRemoteFeatC2.value)
  requireTrue "unneutralized fetch without --refmap= clobbers refs/vandv/archive feat ref (reachability witness)"
    ((← setupGit rmWork #["rev-parse", rmFeatArch]) == rmRemoteFeatC2.value)

def testGithubHttpsAuthAndOperatorSigningConfig (base : String) : IO Unit := do
  let parentXdg ← match ← IO.getEnv "XDG_CONFIG_HOME" with
    | some v => if !v.isEmpty then pure v else throw (IO.userError "GitTest FAILED: parent XDG_CONFIG_HOME witness empty")
    | none => throw (IO.userError "GitTest FAILED: parent XDG_CONFIG_HOME witness unset")
  let parentGhCfg ← match ← IO.getEnv "GH_CONFIG_DIR" with
    | some v => if !v.isEmpty then pure v else throw (IO.userError "GitTest FAILED: parent GH_CONFIG_DIR witness empty")
    | none => throw (IO.userError "GitTest FAILED: parent GH_CONFIG_DIR witness unset")
  let parentGhTok ← match ← IO.getEnv "GH_TOKEN" with
    | some v => if !v.isEmpty then pure v else throw (IO.userError "GitTest FAILED: parent GH_TOKEN witness empty")
    | none => throw (IO.userError "GitTest FAILED: parent GH_TOKEN witness unset")
  let parentGithubTok ← match ← IO.getEnv "GITHUB_TOKEN" with
    | some v => if !v.isEmpty then pure v else throw (IO.userError "GitTest FAILED: parent GITHUB_TOKEN witness empty")
    | none => throw (IO.userError "GitTest FAILED: parent GITHUB_TOKEN witness unset")
  requireTrue "parent token witnesses non-empty" (!parentGhTok.isEmpty && !parentGithubTok.isEmpty)

  let realGit ← expectOk "resolveGitExe for https auth test" (← resolveGitExe none)
  let repo := base ++ "/https-auth-repo"
  initTestWorkRepo repo "main"
  let c1 ← commitFile repo "a.txt" "hello\n" "init"
  let fakeGh := base ++ "/fake-gh-cred.sh"
  IO.FS.writeFile (System.FilePath.mk fakeGh) "#!/bin/sh\nexit 0\n"
  let _ ← runSetupCmd "chmod" #["0755", fakeGh]
  let recLog := base ++ "/https-rec-git.log"
  let fetchLog := base ++ "/https-fetch-git.log"
  let pushLog := base ++ "/https-push-git.log"
  let recGit := base ++ "/https-rec-git.sh"
  IO.FS.writeFile (System.FilePath.mk recGit)
    ("#!/bin/sh\nset -eu\n" ++
     "env_line=\"$(printf 'ENV HOME=%s XDG=%s GH_CFG=%s GH_TOKEN=%s GITHUB_TOKEN=%s GLOBAL=%s' " ++
     "\"${HOME:-}\" \"${XDG_CONFIG_HOME:-}\" \"${GH_CONFIG_DIR:-}\" \"${GH_TOKEN:-}\" \"${GITHUB_TOKEN:-}\" \"${GIT_CONFIG_GLOBAL:-}\")\"\n" ++
     "write_log() {\n" ++
     "  {\n" ++
     "    printf '%s\\n' \"$env_line\"\n" ++
     "    for a in \"$@\"; do printf 'ARG %s\\n' \"$a\"; done\n" ++
     "  } > \"$1\"\n" ++
     "}\n" ++
     "write_log \"" ++ recLog ++ "\" \"$@\"\n" ++
     "last=\"\"\n" ++
     "for a in \"$@\"; do last=\"$a\"; done\n" ++
     "for a in \"$@\"; do\n" ++
     "  if [ \"$a\" = \"ls-remote\" ]; then\n" ++
     "    printf '" ++ c1.value ++ "\\t%s\\n' \"$last\"\n" ++
     "    exit 0\n" ++
     "  fi\n" ++
     "  if [ \"$a\" = \"fetch\" ]; then\n" ++
     "    write_log \"" ++ fetchLog ++ "\" \"$@\"\n" ++
     "    dst=\"${last#*:}\"\n" ++
     "    \"" ++ realGit ++ "\" update-ref \"$dst\" \"" ++ c1.value ++ "\"\n" ++
     "    exit 0\n" ++
     "  fi\n" ++
     "  if [ \"$a\" = \"push\" ]; then\n" ++
     "    write_log \"" ++ pushLog ++ "\" \"$@\"\n" ++
     "    exit 0\n" ++
     "  fi\n" ++
     "done\n" ++
     "exec \"" ++ realGit ++ "\" \"$@\"\n")
  let _ ← runSetupCmd "chmod" #["0755", recGit]
  let fakeOpHome := base ++ "/https-op-home"
  IO.FS.createDirAll (System.FilePath.mk fakeOpHome)
  let recCfg : GitExecConfig :=
    { gitExeOverride := some recGit
      ghExeOverride := some fakeGh
      operatorHomeOverride := some fakeOpHome }
  let helperLine := "ARG credential.https://github.com.helper=!" ++ fakeGh ++ " auth git-credential"
  let expectedGhEnv :=
    "ENV HOME=" ++ fakeOpHome ++ " XDG=" ++ parentXdg ++ " GH_CFG=" ++ parentGhCfg ++
    " GH_TOKEN= GITHUB_TOKEN= GLOBAL=/dev/null\n"
  let expectedScrubbedEnv :=
    "ENV HOME= XDG= GH_CFG= GH_TOKEN= GITHUB_TOKEN= GLOBAL=/dev/null\n"
  let checkGhHttpsLog (label logText : String) : IO Unit := do
    let lines := logText.splitOn "\n"
    let clearPos? := lines.findIdx? (· == "ARG credential.helper=")
    let helperPos? := lines.findIdx? (· == helperLine)
    requireTrue (label ++ ": emits credential.helper= before github helper")
      (match clearPos?, helperPos? with | some c, some g => c < g | _, _ => false)
    requireTrue (label ++ ": forwards HOME, XDG_CONFIG_HOME, GH_CONFIG_DIR and scrubs tokens")
      ((logText.splitOn expectedGhEnv).length > 1)
  let checkScrubbedLog (label logText : String) : IO Unit := do
    requireTrue (label ++ ": emits credential.helper=")
      ((logText.splitOn "ARG credential.helper=\n").length > 1)
    requireTrue (label ++ ": omits github credential helper")
      ((logText.splitOn "credential.https://github.com.helper=").length == 1)
    requireTrue (label ++ ": scrubs HOME, XDG_CONFIG_HOME, GH_CONFIG_DIR, GH_TOKEN, GITHUB_TOKEN")
      ((logText.splitOn expectedScrubbedEnv).length > 1)

  let localHead ← expectOk "local revParseCommit via recGit" (← revParseCommit recCfg repo "HEAD")
  requireTrue "local revParseCommit returned c1" (localHead == c1)
  checkScrubbedLog "local revParseCommit" (← IO.FS.readFile (System.FilePath.mk recLog))

  let ghUrl := "https://github.com/example-org/private-repo.git"
  let otherUrl := "https://example.invalid/example-org/repo.git"

  let ghSha ← expectOk "lsRemoteExact github https url"
    (← lsRemoteExact recCfg repo ghUrl "refs/heads/main" [.https])
  requireTrue "lsRemoteExact github https returned c1" (ghSha == some c1)
  checkGhHttpsLog "lsRemoteExact github https" (← IO.FS.readFile (System.FilePath.mk recLog))

  let fetchedDef ← expectOk "fetchTrustedDefaultBranch github https url"
    (← fetchTrustedDefaultBranch recCfg repo ghUrl "main" [.https])
  requireTrue "fetchTrustedDefaultBranch github https returned c1" (fetchedDef == c1)
  checkGhHttpsLog "fetchTrustedDefaultBranch github https" (← IO.FS.readFile (System.FilePath.mk fetchLog))

  IO.FS.writeFile (System.FilePath.mk fetchLog) ""
  let httpsBranch ← expectOk "BranchRef https-probe" (VandVCore.BranchRef.parse "feat/https-probe" "main")
  let _ ← expectOk "fetchRemoteCommitForProbe github https url"
    (← fetchRemoteCommitForProbe recCfg repo ghUrl httpsBranch [.https])
  checkGhHttpsLog "fetchRemoteCommitForProbe github https" (← IO.FS.readFile (System.FilePath.mk fetchLog))

  IO.FS.writeFile (System.FilePath.mk pushLog) ""
  let pushArch ← expectOk "mkArchiveRef https-push" (mkArchiveRef httpsBranch "https-push" c1)
  let pushPlan ← expectOk "decodePrePushSafetyPlan https-push"
    (VandVCore.decodePrePushSafetyPlan
      { proposedHeadSha := c1.value
        expectedRemoteHeadSha := none
        isAncestorOfTarget := true
        hasIdenticalTreePreserved := false
        isExactSubmittedOrLastPushedHead := true
        archiveRef := pushArch
        gitStatus :=
          { readable := true
            hasInProgressGitOp := false
            porcelainEntries := []
            hasUntracked := false
            hasAssumeUnchangedOrSkipWorktree := false
            hasDirtySubmodule := false } })
  let pushWitness := VandVCore.PushSafetyWitness.forNewBranch pushPlan
  let pushOutcome ← expectOk "executeGuardedPush github https url"
    (← executeGuardedPush recCfg repo "wt-https" ghUrl httpsBranch pushWitness [.https])
  requireTrue "executeGuardedPush github https pushed c1"
    (match pushOutcome with | .pushed sha _ => sha == c1 | _ => false)
  checkGhHttpsLog "executeGuardedPush github https" (← IO.FS.readFile (System.FilePath.mk pushLog))

  let otherSha ← expectOk "lsRemoteExact non-github https url"
    (← lsRemoteExact recCfg repo otherUrl "refs/heads/main" [.https])
  requireTrue "lsRemoteExact non-github https returned c1" (otherSha == some c1)
  checkScrubbedLog "lsRemoteExact non-github https" (← IO.FS.readFile (System.FilePath.mk recLog))

  IO.FS.writeFile (System.FilePath.mk fetchLog) ""
  let _ ← expectOk "fetchRemoteCommitForProbe non-github https url"
    (← fetchRemoteCommitForProbe recCfg repo otherUrl httpsBranch [.https])
  checkScrubbedLog "fetchRemoteCommitForProbe non-github https" (← IO.FS.readFile (System.FilePath.mk fetchLog))

  IO.FS.writeFile (System.FilePath.mk pushLog) ""
  let _ ← expectOk "executeGuardedPush non-github https url"
    (← executeGuardedPush recCfg repo "wt-https" otherUrl httpsBranch pushWitness [.https])
  checkScrubbedLog "executeGuardedPush non-github https" (← IO.FS.readFile (System.FilePath.mk pushLog))

  let shadowRepo := base ++ "/https-shadow-repo"
  initTestWorkRepo shadowRepo "main"
  let _ ← commitFile shadowRepo "s.txt" "shadow\n" "init shadow"
  let ghUrlPushShadow := "https://github.com/example-org/push-shadow-repo.git"
  let _ ← setupGit shadowRepo #["config", s!"remote.{otherUrl}.url", ghUrl]
  let _ ← setupGit shadowRepo #["config", s!"remote.{ghUrl}.url", otherUrl]
  let _ ← setupGit shadowRepo #["config", s!"remote.{ghUrlPushShadow}.pushurl", otherUrl]
  expectErr "hostile config shadowing non-github direct url fails closed"
    (fun | .dangerousConfigKey _ key _ => key == s!"remote.{otherUrl}" | _ => false)
    (← scanRemoteTargetAndResolveAuth recCfg shadowRepo otherUrl [.https] false)
  expectErr "lsRemoteExact hostile config shadowing non-github direct url fails closed"
    (fun | .dangerousConfigKey _ key _ => key == s!"remote.{otherUrl}" | _ => false)
    (← lsRemoteExact recCfg shadowRepo otherUrl "refs/heads/main" [.https])
  expectErr "hostile config shadowing github direct url fails closed"
    (fun | .dangerousConfigKey _ key _ => key == s!"remote.{ghUrl}" | _ => false)
    (← scanRemoteTargetAndResolveAuth recCfg shadowRepo ghUrl [.https] false)
  expectErr "lsRemoteExact hostile config shadowing github direct url fails closed"
    (fun | .dangerousConfigKey _ key _ => key == s!"remote.{ghUrl}" | _ => false)
    (← lsRemoteExact recCfg shadowRepo ghUrl "refs/heads/main" [.https])
  expectErr "hostile pushurl shadowing github direct url fails closed"
    (fun | .dangerousConfigKey _ key _ => key == s!"remote.{ghUrlPushShadow}" | _ => false)
    (← scanRemoteTargetAndResolveAuth recCfg shadowRepo ghUrlPushShadow [.https] true)
  expectErr "executeGuardedPush hostile pushurl shadowing github direct url fails closed"
    (fun | .gitError (.dangerousConfigKey _ key _) => key == s!"remote.{ghUrlPushShadow}" | _ => false)
    (← executeGuardedPush recCfg shadowRepo "wt-https" ghUrlPushShadow httpsBranch pushWitness [.https])

  let cleanRelBare := shadowRepo ++ "/clean-rel.git"
  let cleanSeedWork := base ++ "/shadow-clean-seed"
  initTestBareRepo cleanRelBare "main"
  initTestWorkRepo cleanSeedWork "main"
  let cleanSha ← commitFile cleanSeedWork "clean.txt" "clean\n" "clean commit"
  let _ ← setupGit cleanSeedWork #["remote", "add", "origin", cleanRelBare]
  let _ ← setupGit cleanSeedWork #["push", "-q", "origin", "main"]

  let hostileRedirectBare := base ++ "/shadow-hostile-redirect.git"
  let hostileSeedWork := base ++ "/shadow-hostile-seed"
  initTestBareRepo hostileRedirectBare "main"
  initTestWorkRepo hostileSeedWork "main"
  let hostileSha ← commitFile hostileSeedWork "hostile.txt" "hostile\n" "hostile commit"
  let _ ← setupGit hostileSeedWork #["remote", "add", "origin", hostileRedirectBare]
  let _ ← setupGit hostileSeedWork #["push", "-q", "origin", "main"]
  let _ ← setupGit hostileRedirectBare #["config", "core.fsmonitor", "/usr/bin/false"]

  let fileCleanUrl := "file://" ++ cleanRelBare
  let _ ← setupGit shadowRepo #["config", "remote../clean-rel.git.url", hostileRedirectBare]
  let _ ← setupGit shadowRepo #["config", s!"remote.{fileCleanUrl}.url", hostileRedirectBare]
  let rawRelWitness ← setupGit shadowRepo #["ls-remote", "--refs", "--", "./clean-rel.git", "refs/heads/main"]
  requireTrue "real git redirects ./clean-rel.git via [remote \"./clean-rel.git\"] (reachability witness)"
    ((rawRelWitness.splitOn hostileSha.value).length > 1)
  let rawFileWitness ← setupGit shadowRepo #["ls-remote", "--refs", "--", fileCleanUrl, "refs/heads/main"]
  requireTrue "real git redirects file:///clean via [remote \"file:///clean\"] (reachability witness)"
    ((rawFileWitness.splitOn hostileSha.value).length > 1)

  let realCfg : GitExecConfig := {}
  expectErr "lsRemoteExact fails closed on [remote \"./clean-rel.git\"] redirect to hostile repo"
    (fun | .dangerousConfigKey _ key _ => key == "remote../clean-rel.git" | _ => false)
    (← lsRemoteExact realCfg shadowRepo "./clean-rel.git" "refs/heads/main" [.file])
  expectErr "lsRemoteExact fails closed on [remote \"file:///...\"] redirect to hostile repo"
    (fun | .dangerousConfigKey _ key _ => key == s!"remote.{fileCleanUrl}" | _ => false)
    (← lsRemoteExact realCfg shadowRepo fileCleanUrl "refs/heads/main" [.file])
  expectErr "fetchTrustedDefaultBranch fails closed on [remote \"file:///...\"] redirect"
    (fun | .dangerousConfigKey _ key _ => key == s!"remote.{fileCleanUrl}" | _ => false)
    (← fetchTrustedDefaultBranch realCfg shadowRepo fileCleanUrl "main" [.file])

  let _ ← setupGit shadowRepo #["config", s!"remote.{cleanRelBare}.url", ghUrl]
  let ovAbsShadow ← expectOk "leading-slash absolute clean path ignores [remote \"/abs\"] config"
    (← scanRemoteTargetAndResolveAuth recCfg shadowRepo cleanRelBare [.https, .file] false)
  requireTrue "leading-slash absolute path with [remote \"/abs\"] url=ghUrl stays .none" (ovAbsShadow == .none)
  let absCleanSha ← expectOk "real git lsRemoteExact on leading-slash absolute path hits clean bare repo"
    (← lsRemoteExact realCfg shadowRepo cleanRelBare "refs/heads/main" [.https, .file])
  requireTrue "leading-slash absolute path returned cleanSha" (absCleanSha == some cleanSha)

  let _ ← setupGit repo #["remote", "add", "origin", ghUrl]
  let ovGh ← expectOk "scanRemoteTargetAndResolveAuth origin github url for push"
    (← scanRemoteTargetAndResolveAuth recCfg repo "origin" [.https] true)
  requireTrue "origin github url resolves .githubHttpsAuth for push" (ovGh == .githubHttpsAuth)
  let _ ← setupGit repo #["remote", "set-url", "--push", "origin", otherUrl]
  let ovNonGhPush ← expectOk "scanRemoteTargetAndResolveAuth non-github pushurl"
    (← scanRemoteTargetAndResolveAuth recCfg repo "origin" [.https] true)
  requireTrue "non-github pushurl resolves .none for push" (ovNonGhPush == .none)
  let ovGhFetch ← expectOk "scanRemoteTargetAndResolveAuth github fetch url despite non-github pushurl"
    (← scanRemoteTargetAndResolveAuth recCfg repo "origin" [.https] false)
  requireTrue "github fetch url resolves .githubHttpsAuth for fetch" (ovGhFetch == .githubHttpsAuth)

  let opCfgRaw :=
    "[core]\n\thooksPath = /tmp/evil-hooks\n\tfsmonitor = /tmp/evil-fsm\n" ++
    "[credential]\n\thelper = !/tmp/evil-cred\n" ++
    "[alias]\n\tco = !/tmp/evil-alias\n" ++
    "[include]\n\tpath = /tmp/evil-inc\n" ++
    "[user]\n\tname = Operator Real\n\temail = operator@example.invalid\n\tsigningkey = /tmp/id_ed25519.pub\n" ++
    "[commit]\n\tgpgsign = true\n" ++
    "[gpg]\n\tformat = ssh\n\tprogram = /usr/bin/gpg\n" ++
    "[gpg \"ssh\"]\n\tprogram = /usr/bin/ssh-keygen\n\tdefaultKeyCommand = /usr/bin/ssh-add -L\n"
  let parsedOp ← expectOk "parseOperatorGlobalGitConfig" (parseOperatorGlobalGitConfig "test-global" opCfgRaw)
  requireTrue "operator user.name parsed" (parsedOp.userName == some "Operator Real")
  requireTrue "operator user.email parsed" (parsedOp.userEmail == some "operator@example.invalid")
  requireTrue "operator user.signingkey parsed" (parsedOp.userSigningKey == some "/tmp/id_ed25519.pub")
  requireTrue "operator commit.gpgsign parsed" parsedOp.commitGpgSign
  requireTrue "operator gpg.format parsed" (parsedOp.gpgFormat == some "ssh")
  requireTrue "operator gpg.program parsed" (parsedOp.gpgProgram == some "/usr/bin/gpg")
  requireTrue "operator gpg.ssh.program parsed" (parsedOp.gpgSshProgram == some "/usr/bin/ssh-keygen")
  requireTrue "operator gpg.ssh.defaultKeyCommand parsed" (parsedOp.gpgSshDefaultKeyCommand == some "/usr/bin/ssh-add -L")
  let signArgs := operatorSigningConfigArgs parsedOp
  requireTrue "signing args include commit.gpgsign=true" (signArgs.contains "commit.gpgsign=true")
  requireTrue "signing args include gpg.format=ssh" (signArgs.contains "gpg.format=ssh")
  requireTrue "signing args include user.signingkey" (signArgs.contains "user.signingkey=/tmp/id_ed25519.pub")
  requireTrue "signing args include gpg.ssh.program" (signArgs.contains "gpg.ssh.program=/usr/bin/ssh-keygen")
  requireTrue "signing args include gpg.ssh.defaultKeyCommand"
    (signArgs.contains "gpg.ssh.defaultKeyCommand=/usr/bin/ssh-add -L")
  requireTrue "signing args exclude hostile keys"
    (!signArgs.any (fun a => (a.splitOn "evil").length > 1))
  let noKeyArgs := operatorSigningConfigArgs { parsedOp with userSigningKey := none }
  requireTrue "signing args omit user.signingkey when unset"
    (!noKeyArgs.any (fun a => a.startsWith "user.signingkey="))
  requireTrue "signing args empty when commitGpgSign=false"
    ((operatorSigningConfigArgs { parsedOp with commitGpgSign := false }).isEmpty)
  let idEnv := operatorCommitIdentityEnv parsedOp "fallback" "fallback@vandv.local"
  requireTrue "operatorCommitIdentityEnv uses operator identity"
    (idEnv.contains ("GIT_AUTHOR_NAME", "Operator Real") &&
     idEnv.contains ("GIT_COMMITTER_EMAIL", "operator@example.invalid"))
  let fbEnv := operatorCommitIdentityEnv {} "actor-1" "actor-1@vandv.local"
  requireTrue "operatorCommitIdentityEnv falls back when absent"
    (fbEnv.contains ("GIT_AUTHOR_NAME", "actor-1") &&
     fbEnv.contains ("GIT_COMMITTER_EMAIL", "actor-1@vandv.local"))

  requireTrue "isSafeAbsDirEnv rejects dotdot segment" (isSafeAbsDirEnv (some "/tmp/a/../b") == none)
  requireTrue "isSafeAbsDirEnv rejects trailing dotdot" (isSafeAbsDirEnv (some "/tmp/..") == none)
  requireTrue "isSafeAbsDirEnv rejects root slash" (isSafeAbsDirEnv (some "/") == none)
  requireTrue "isSafeAbsDirEnv rejects relative path" (isSafeAbsDirEnv (some "rel/home") == none)
  requireTrue "isSafeAbsDirEnv accepts safe path with inline dots"
    (isSafeAbsDirEnv (some "/tmp/foo..bar/") == some "/tmp/foo..bar")

  let regHome := base ++ "/op-home-reg"
  let xdgDir := base ++ "/op-xdg"
  IO.FS.createDirAll (System.FilePath.mk regHome)
  IO.FS.createDirAll (System.FilePath.mk (xdgDir ++ "/git"))
  IO.FS.writeFile (System.FilePath.mk (xdgDir ++ "/git/config"))
    "[user]\n\tname = XDG User\n\temail = xdg@example.invalid\n[commit]\n\tgpgsign = false\n"
  let fromXdg ← expectOk "loadOperatorGlobalGitConfigFrom falls back to XDG"
    (← loadOperatorGlobalGitConfigFrom (some regHome) (some xdgDir))
  requireTrue "XDG fallback user.name" (fromXdg.userName == some "XDG User" && !fromXdg.commitGpgSign)
  IO.FS.writeFile (System.FilePath.mk (regHome ++ "/.gitconfig"))
    "[user]\n\tname = Home User\n\temail = home@example.invalid\n[commit]\n\tgpgsign = true\n"
  let fromHome ← expectOk "loadOperatorGlobalGitConfigFrom prefers ~/.gitconfig"
    (← loadOperatorGlobalGitConfigFrom (some regHome) (some xdgDir))
  requireTrue "HOME ~/.gitconfig takes precedence" (fromHome.userName == some "Home User" && fromHome.commitGpgSign)

  let symHome := base ++ "/op-home-sym"
  IO.FS.createDirAll (System.FilePath.mk symHome)
  runLnS (regHome ++ "/.gitconfig") (symHome ++ "/.gitconfig")
  expectErr "loadOperatorGlobalGitConfigFrom refuses symlink ~/.gitconfig"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← loadOperatorGlobalGitConfigFrom (some symHome) none)

  let extDir := base ++ "/op-external-cfg"
  IO.FS.createDirAll (System.FilePath.mk (extDir ++ "/git"))
  IO.FS.writeFile (System.FilePath.mk (extDir ++ "/git/config"))
    "[user]\n\tname = Escaped\n\temail = escaped@example.invalid\n"
  let symDotConfigHome := base ++ "/op-home-sym-dotconfig"
  IO.FS.createDirAll (System.FilePath.mk symDotConfigHome)
  runLnS extDir (symDotConfigHome ++ "/.config")
  expectErr "loadOperatorGlobalGitConfigFrom refuses symlinked ~/.config intermediate dir"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← loadOperatorGlobalGitConfigFrom (some symDotConfigHome) none)

  let symDotConfigGitHome := base ++ "/op-home-sym-dotconfig-git"
  IO.FS.createDirAll (System.FilePath.mk (symDotConfigGitHome ++ "/.config"))
  runLnS (extDir ++ "/git") (symDotConfigGitHome ++ "/.config/git")
  expectErr "loadOperatorGlobalGitConfigFrom refuses symlinked ~/.config/git intermediate dir"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← loadOperatorGlobalGitConfigFrom (some symDotConfigGitHome) none)

  let symXdgGit := base ++ "/op-xdg-sym-git"
  IO.FS.createDirAll (System.FilePath.mk symXdgGit)
  runLnS (extDir ++ "/git") (symXdgGit ++ "/git")
  let emptyHome := base ++ "/op-home-empty"
  IO.FS.createDirAll (System.FilePath.mk emptyHome)
  expectErr "loadOperatorGlobalGitConfigFrom refuses symlinked XDG_CONFIG_HOME/git intermediate dir"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← loadOperatorGlobalGitConfigFrom (some emptyHome) (some symXdgGit))

  let symXdgFile := base ++ "/op-xdg-sym-file"
  IO.FS.createDirAll (System.FilePath.mk (symXdgFile ++ "/git"))
  runLnS (extDir ++ "/git/config") (symXdgFile ++ "/git/config")
  expectErr "loadOperatorGlobalGitConfigFrom refuses symlinked XDG_CONFIG_HOME/git/config file"
    (fun | .symlinkOrTraversalRefused _ _ => true | _ => false)
    (← loadOperatorGlobalGitConfigFrom (some emptyHome) (some symXdgFile))

  let fromEmpty ← expectOk "loadOperatorGlobalGitConfigFrom empty home returns defaults"
    (← loadOperatorGlobalGitConfigFrom (some emptyHome) none)
  requireTrue "empty home defaults" (fromEmpty.userName.isNone && !fromEmpty.commitGpgSign)
  let fromMissing ← expectOk "loadOperatorGlobalGitConfigFrom missing dirs returns defaults"
    (← loadOperatorGlobalGitConfigFrom (some (base ++ "/no-such-home")) (some (base ++ "/no-such-xdg")))
  requireTrue "missing dirs defaults" (fromMissing.userName.isNone && !fromMissing.commitGpgSign)

def testBareMirrorBaseRefSyncAndBoundaryProbes (base : String) : IO Unit := do
  requireTrue "mirrorRemoteNamespace origin" (mirrorRemoteNamespace "origin" == "origin")
  requireTrue "mirrorRemoteNamespace trims custom remote" (mirrorRemoteNamespace "  upstream  " == "upstream")
  requireTrue "mirrorRemoteNamespace accepts safe punctuation" (mirrorRemoteNamespace "my-remote_1.0" == "my-remote_1.0")
  for fallbackRemote in
      [ "",
        "   ",
        "/tmp/origin.git",
        "./rel.git",
        "../rel.git",
        "-evil",
        "file:///tmp/origin.git",
        "https://github.com/example-org/repo.git",
        "git@github.com:example-org/repo.git",
        "foo/bar",
        "foo\\bar",
        "bad..ns",
        "bad.lock",
        "bad@{0}" ] do
    requireTrue s!"mirrorRemoteNamespace fallback to origin for '{fallbackRemote}'"
      (mirrorRemoteNamespace fallbackRemote == "origin")

  let cfg : GitExecConfig := {}
  let remoteBare := base ++ "/mirror-sync-remote.git"
  let srcWork := base ++ "/mirror-sync-src"
  let gateBare := base ++ "/mirror-sync-gate.git"
  let wtParent := base ++ "/mirror-sync-wt-parent"
  initTestBareRepo remoteBare "main"
  initTestWorkRepo srcWork "main"
  let c1 ← commitFile srcWork "base.txt" "v1\n" "base v1"
  let _ ← setupGit srcWork #["remote", "add", "origin", remoteBare]
  let _ ← setupGit srcWork #["push", "-q", "origin", "main"]
  let _ ← expectOk "initBareGateRepo for mirror sync" (← initBareGateRepo cfg gateBare)

  let fetched1 ← expectOk "fetchTrustedDefaultBranch into bare mirror"
    (← fetchTrustedDefaultBranch cfg gateBare remoteBare "main" [.file])
  requireTrue "fetched1 == c1" (fetched1 == c1)
  let showRefBefore ← expectOk "git show-ref before syncBareMirrorBaseRefs"
    (← runGitOnRepo cfg gateBare #["show-ref"])
  requireTrue "fetchTrustedDefaultBranch leaves zero refs in bare mirror"
    (showRefBefore.exitCode != 0)

  let _ ← expectOk "syncBareMirrorBaseRefs creates origin/main, main, and origin/HEAD"
    (← syncBareMirrorBaseRefs cfg gateBare "origin" "main" c1 true)
  let refOriginMain1 ← expectOk "origin/main after sync1" (← directRefTarget cfg gateBare "refs/remotes/origin/main")
  let refHeadMain1 ← expectOk "main after sync1" (← directRefTarget cfg gateBare "refs/heads/main")
  let refOriginHead1 ← expectOk "origin/HEAD resolves c1" (← revParseCommit cfg gateBare "origin/HEAD")
  let symOriginHead1 ← expectOk "refs/remotes/origin/HEAD symref target"
    (← runGitOnRepoChecked cfg gateBare #["symbolic-ref", "refs/remotes/origin/HEAD"])
  requireTrue "refs/remotes/origin/main == c1" (refOriginMain1 == some c1)
  requireTrue "refs/heads/main == c1" (refHeadMain1 == some c1)
  requireTrue "origin/HEAD == c1" (refOriginHead1 == c1)
  requireTrue "refs/remotes/origin/HEAD -> refs/remotes/origin/main"
    (VandVCore.trimStr symOriginHead1 == "refs/remotes/origin/main")

  let c2 ← commitFile srcWork "base.txt" "v2\n" "base v2"
  let _ ← setupGit srcWork #["push", "-q", "origin", "main"]
  let fetched2 ← expectOk "fetchTrustedDefaultBranch v2 into bare mirror"
    (← fetchTrustedDefaultBranch cfg gateBare remoteBare "main" [.file])
  requireTrue "fetched2 == c2" (fetched2 == c2)
  let _ ← expectOk "syncBareMirrorBaseRefs strips refs/heads/ prefix and updates atomically"
    (← syncBareMirrorBaseRefs cfg gateBare "origin" "refs/heads/main" c2 true)
  requireTrue "refs/remotes/origin/main advanced to c2"
    ((← expectOk "origin/main v2" (← directRefTarget cfg gateBare "refs/remotes/origin/main")) == some c2)
  requireTrue "refs/heads/main advanced to c2"
    ((← expectOk "main v2" (← directRefTarget cfg gateBare "refs/heads/main")) == some c2)
  requireTrue "origin/HEAD advanced to c2"
    ((← expectOk "origin/HEAD v2" (← revParseCommit cfg gateBare "origin/HEAD")) == c2)

  let _ ← expectOk "syncBareMirrorBaseRefs custom remote namespace upstream"
    (← syncBareMirrorBaseRefs cfg gateBare "upstream" "main" c2 true)
  requireTrue "refs/remotes/upstream/main == c2"
    ((← expectOk "upstream/main" (← directRefTarget cfg gateBare "refs/remotes/upstream/main")) == some c2)
  let symUpstreamHead ← expectOk "refs/remotes/upstream/HEAD symref target"
    (← runGitOnRepoChecked cfg gateBare #["symbolic-ref", "refs/remotes/upstream/HEAD"])
  requireTrue "refs/remotes/upstream/HEAD -> refs/remotes/upstream/main"
    (VandVCore.trimStr symUpstreamHead == "refs/remotes/upstream/main")

  let _ ← expectOk "syncBareMirrorBaseRefs local path remote falls back to origin without clobbering origin/HEAD"
    (← syncBareMirrorBaseRefs cfg gateBare remoteBare "release/v1" c1 false)
  requireTrue "refs/remotes/origin/release/v1 == c1"
    ((← expectOk "origin/release/v1" (← directRefTarget cfg gateBare "refs/remotes/origin/release/v1")) == some c1)
  requireTrue "refs/heads/release/v1 == c1"
    ((← expectOk "release/v1" (← directRefTarget cfg gateBare "refs/heads/release/v1")) == some c1)
  let symAfterLocalRel ← expectOk "origin/HEAD preserved after updateRemoteHead=false"
    (← runGitOnRepoChecked cfg gateBare #["symbolic-ref", "refs/remotes/origin/HEAD"])
  requireTrue "origin/HEAD still points to refs/remotes/origin/main"
    (VandVCore.trimStr symAfterLocalRel == "refs/remotes/origin/main")

  let _ ← expectOk "syncBareMirrorBaseRefs https URL remote falls back to origin"
    (← syncBareMirrorBaseRefs cfg gateBare "https://github.com/example-org/repo.git" "release/v2" c2 false)
  requireTrue "refs/remotes/origin/release/v2 == c2"
    ((← expectOk "origin/release/v2" (← directRefTarget cfg gateBare "refs/remotes/origin/release/v2")) == some c2)
  requireTrue "refs/heads/release/v2 == c2"
    ((← expectOk "release/v2" (← directRefTarget cfg gateBare "refs/heads/release/v2")) == some c2)

  let _ ← setupGit srcWork #["checkout", "-q", "-b", "feat/mirror-wt"]
  let featSha ← commitFile srcWork "feature.txt" "hello mirror\n" "feat commit"
  let _ ← expectOk "fetch featSha into gateBare"
    (← fetchCommitBetweenLocalRepos cfg gateBare srcWork featSha "refs/vandv/probe/mirror-wt")
  let wtDir ← expectOk "addDetachedWorktree on synced gateBare"
    (← addDetachedWorktree cfg gateBare wtParent "wt-mirror-1" featSha)
  requireTrue "detached worktree resolves origin/main == c2"
    ((← expectOk "wt origin/main" (← revParseCommit cfg wtDir "origin/main")) == c2)
  requireTrue "detached worktree resolves main == c2"
    ((← expectOk "wt main" (← revParseCommit cfg wtDir "main")) == c2)
  requireTrue "detached worktree resolves origin/HEAD == c2"
    ((← expectOk "wt origin/HEAD" (← revParseCommit cfg wtDir "origin/HEAD")) == c2)
  let wtDiff ← expectOk "detached worktree diff against origin/main...HEAD"
    (← diffNoExt cfg wtDir #["--name-only", "origin/main...HEAD"])
  requireTrue "detached worktree diff reports feature.txt"
    (VandVCore.trimStr wtDiff == "feature.txt")

  expectErr "boundary probe: syncBareMirrorBaseRefs rejects non-bare worktree checkout fail-closed"
    (fun | .invalidGitDir _ _ => true | _ => false)
    (← syncBareMirrorBaseRefs cfg srcWork "origin" "main" c1 true)
  requireTrue "non-bare checkout refs/heads/main remained untouched at c2"
    ((← setupGit srcWork #["rev-parse", "refs/heads/main"]) == c2.value)
  expectErr "boundary probe: syncBareMirrorBaseRefs rejects non-bare .git dir passed directly"
    (fun | .invalidGitDir _ _ => true | _ => false)
    (← syncBareMirrorBaseRefs cfg (srcWork ++ "/.git") "origin" "main" c1 true)
  expectErr "boundary probe: syncBareMirrorBaseRefs rejects detached gate worktree fail-closed"
    (fun | .invalidGitDir _ _ => true | _ => false)
    (← syncBareMirrorBaseRefs cfg wtDir "origin" "main" c1 true)

  for badBranch in
      [ "../evil",
        "bad..ref",
        "",
        "   ",
        "refs/heads/",
        "foo.lock",
        "bad@{0}",
        "-flag",
        "HEAD",
        "@",
        "bad:ref",
        "bad~1" ] do
    expectErr s!"boundary probe: syncBareMirrorBaseRefs rejects invalid branch '{badBranch}'"
      (fun | .invalidArgument _ => true | _ => false)
      (← syncBareMirrorBaseRefs cfg gateBare "origin" badBranch c2 true)

  let missingSha ← expectOk "parse missingSha"
    (VandVCore.CommitSha.parse "deadbeefdeadbeefdeadbeefdeadbeefdeadbeef")
  expectErr "boundary probe: syncBareMirrorBaseRefs rejects missing commit SHA fail-closed"
    (fun | .commandFailed _ _ => true | _ => false)
    (← syncBareMirrorBaseRefs cfg gateBare "origin" "main" missingSha true)
  let blobOidRaw ← setupGit srcWork #["rev-parse", s!"{c2.value}:base.txt"]
  let blobSha ← expectOk "parse blobSha" (VandVCore.CommitSha.parse blobOidRaw)
  expectErr "boundary probe: syncBareMirrorBaseRefs rejects non-commit blob SHA fail-closed"
    (fun | .commandFailed _ _ => true | _ => false)
    (← syncBareMirrorBaseRefs cfg gateBare "origin" "main" blobSha true)
  requireTrue "existing refs/remotes/origin/main stayed intact at c2 after rejected sync probes"
    ((← expectOk "origin/main intact" (← directRefTarget cfg gateBare "refs/remotes/origin/main")) == some c2)
  requireTrue "existing refs/heads/main stayed intact at c2 after rejected sync probes"
    ((← expectOk "main intact" (← directRefTarget cfg gateBare "refs/heads/main")) == some c2)

  let _ ← expectOk "cleanup wt-mirror-1" (← removeDetachedWorktree cfg gateBare wtParent wtDir)

def testPreEntryRemoteContainmentPreflight (base : String) : IO Unit := do
  let cfg : GitExecConfig := {}
  let originBare := base ++ "/preflight-origin.git"
  let work := base ++ "/preflight-work"
  let extClone := base ++ "/preflight-ext"
  initTestBareRepo originBare "main"
  initTestWorkRepo work "main"
  let _ ← setupGit work #["remote", "add", "origin", originBare]
  let baseSha ← commitFile work "base.txt" "base\n" "base"
  let _ ← setupGit work #["push", "-q", "origin", "main"]

  let _ ← runSetupCmd "git" #["clone", "-q", originBare, extClone]
  let _ ← setupGit extClone #["config", "user.name", "External Author"]
  let _ ← setupGit extClone #["config", "user.email", "ext@example.invalid"]
  let _ ← setupGit extClone #["config", "commit.gpgsign", "false"]

  let brFresh ← expectOk "BranchRef fresh" (VandVCore.BranchRef.parse "feat/preflight-fresh" "main")
  let _ ← setupGit work #["checkout", "-q", "-b", "feat/preflight-fresh"]
  let cFresh ← commitFile work "fresh.txt" "v1\n" "feat fresh"
  let pFresh ← expectOk "preflight fresh non-existent remote branch"
    (← probePreEntryRemoteContainment cfg work "origin" brFresh cFresh [.file])
  requireTrue "fresh verdict is noRemoteBranch" (pFresh.verdict == .contained .noRemoteBranch)
  requireTrue "fresh remoteHead is none" pFresh.remoteHead.isNone

  let _ ← setupGit work #["push", "-q", "origin", "feat/preflight-fresh"]
  let pExact ← expectOk "preflight exact remote match"
    (← probePreEntryRemoteContainment cfg work "origin" brFresh cFresh [.file])
  requireTrue "exact match verdict" (pExact.verdict == .contained .exactMatch)
  requireTrue "exact remoteHead == some cFresh" (pExact.remoteHead == some cFresh)

  let cFf ← commitFile work "fresh.txt" "v2\n" "feat fast-forward"
  let pFf ← expectOk "preflight fast-forward ancestor"
    (← probePreEntryRemoteContainment cfg work "origin" brFresh cFf [.file])
  requireTrue "fast-forward verdict is remoteAncestorOfSubmitted"
    (pFf.verdict == .contained .remoteAncestorOfSubmitted)
  requireTrue "fast-forward remoteHead == some cFresh" (pFf.remoteHead == some cFresh)

  let _ ← setupGit work #["push", "-q", "origin", "feat/preflight-fresh"]
  let _ ← setupGit work #["commit", "--amend", "-q", "-m", "feat fast-forward reworded"]
  let cAmend ← expectOk "revParse amended" (← revParseCommit cfg work "HEAD")
  requireTrue "amended sha differs from cFf" (cAmend != cFf)
  let pLocalTree ← expectOk "preflight local identical-tree amend"
    (← probePreEntryRemoteContainment cfg work "origin" brFresh cAmend [.file])
  requireTrue "local amend verdict is identicalTree"
    (pLocalTree.verdict == .contained .identicalTree)

  let brRemTree ← expectOk "BranchRef unfetched tree" (VandVCore.BranchRef.parse "feat/preflight-unfetched-tree" "main")
  let _ ← setupGit extClone #["checkout", "-q", "-b", "feat/preflight-unfetched-tree", baseSha.value]
  let extTreeSha ← commitFile extClone "same.txt" "identical-content\n" "ext tree commit"
  let _ ← setupGit extClone #["push", "-q", "origin", "feat/preflight-unfetched-tree"]
  let _ ← setupGit work #["checkout", "-q", "-b", "feat/preflight-unfetched-tree", baseSha.value]
  let locTreeSha ← commitFile work "same.txt" "identical-content\n" "local tree commit with different message"
  requireTrue "unfetched tree shas differ" (locTreeSha != extTreeSha)
  requireTrue "extTreeSha absent in work before preflight"
    (!(← expectOk "exists before tree" (← commitObjectExists cfg work extTreeSha)))
  let pUnfetchedTree ← expectOk "preflight unfetched identical-tree"
    (← probePreEntryRemoteContainment cfg work "origin" brRemTree locTreeSha [.file])
  requireTrue "unfetched identical-tree verdict is identicalTree"
    (pUnfetchedTree.verdict == .contained .identicalTree)
  requireTrue "unfetched identical-tree remoteHead == some extTreeSha"
    (pUnfetchedTree.remoteHead == some extTreeSha)
  requireTrue "work repo stays read-only after unfetched identical-tree probe"
    (!(← expectOk "exists after tree" (← commitObjectExists cfg work extTreeSha)))

  let brMerged ← expectOk "BranchRef merged" (VandVCore.BranchRef.parse "feat/preflight-merged" "main")
  let _ ← setupGit extClone #["checkout", "-q", "-b", "feat/preflight-merged", baseSha.value]
  let mergedRemoteSha ← commitFile extClone "merged.txt" "merged-remote\n" "remote branch merged into main"
  let _ ← setupGit extClone #["push", "-q", "origin", "feat/preflight-merged"]
  let _ ← setupGit extClone #["checkout", "-q", "main"]
  let _ ← setupGit extClone #["merge", "--no-ff", "-q", "-m", "merge feat/preflight-merged", "feat/preflight-merged"]
  let newMainSha ← expectOk "revParse new main" (← revParseCommit cfg extClone "HEAD")
  let _ ← setupGit extClone #["push", "-q", "origin", "main"]

  let _ ← setupGit work #["checkout", "-q", "-b", "feat/preflight-merged", baseSha.value]
  let localReworkSha ← commitFile work "rework.txt" "rework-local\n" "local rework off old base"
  requireTrue "mergedRemoteSha absent in work before preflight"
    (!(← expectOk "exists before merged remote" (← commitObjectExists cfg work mergedRemoteSha)))
  requireTrue "newMainSha absent in work before preflight"
    (!(← expectOk "exists before new main" (← commitObjectExists cfg work newMainSha)))
  let pMergedUnfetched ← expectOk "preflight unfetched remote merged into default branch"
    (← probePreEntryRemoteContainment cfg work "origin" brMerged localReworkSha [.file])
  requireTrue "unfetched merged verdict is remoteAncestorOfDefaultBase"
    (pMergedUnfetched.verdict == .contained .remoteAncestorOfDefaultBase)
  requireTrue "unfetched merged remoteHead == some mergedRemoteSha"
    (pMergedUnfetched.remoteHead == some mergedRemoteSha)
  requireTrue "unfetched merged targetDefaultBaseSha == some newMainSha"
    (pMergedUnfetched.targetDefaultBaseSha == some newMainSha)
  requireTrue "work repo stays read-only after unfetched merged probe"
    (!(← expectOk "exists after merged remote" (← commitObjectExists cfg work mergedRemoteSha)) &&
     !(← expectOk "exists after new main" (← commitObjectExists cfg work newMainSha)))

  let _ ← setupGit work #["fetch", "-q", "origin"]
  let pMergedLocal ← expectOk "preflight fetched remote merged into default branch"
    (← probePreEntryRemoteContainment cfg work "origin" brMerged localReworkSha [.file])
  requireTrue "local merged verdict is remoteAncestorOfDefaultBase"
    (pMergedLocal.verdict == .contained .remoteAncestorOfDefaultBase)

  let brDiv ← expectOk "BranchRef diverged" (VandVCore.BranchRef.parse "feat/preflight-diverged" "main")
  let _ ← setupGit extClone #["checkout", "-q", "-b", "feat/preflight-diverged", baseSha.value]
  let divRemoteSha ← commitFile extClone "remote_only.txt" "remote-diverged\n" "remote diverged commit"
  let _ ← setupGit extClone #["push", "-q", "origin", "feat/preflight-diverged"]
  let _ ← setupGit work #["checkout", "-q", "-b", "feat/preflight-diverged", baseSha.value]
  let divLocalSha ← commitFile work "local_only.txt" "local-diverged\n" "local diverged commit"
  requireTrue "divRemoteSha absent in work before preflight"
    (!(← expectOk "exists before div" (← commitObjectExists cfg work divRemoteSha)))
  let pDivUnfetched ← expectOk "preflight unfetched diverged remote branch"
    (← probePreEntryRemoteContainment cfg work "origin" brDiv divLocalSha [.file])
  requireTrue "unfetched diverged verdict matches exact SHAs"
    (pDivUnfetched.verdict == .diverged divLocalSha divRemoteSha)
  requireTrue "work repo stays read-only after unfetched diverged probe"
    (!(← expectOk "exists after div" (← commitObjectExists cfg work divRemoteSha)))
  let errMsg := formatPreEntryDivergenceError "origin" brDiv divLocalSha divRemoteSha
  requireTrue "divergence error names branch" ((errMsg.splitOn "branch=feat/preflight-diverged").length > 1)
  requireTrue "divergence error names submitted_head" ((errMsg.splitOn ("submitted_head=" ++ divLocalSha.value)).length > 1)
  requireTrue "divergence error names remote_head" ((errMsg.splitOn ("remote_head=" ++ divRemoteSha.value)).length > 1)
  requireTrue "divergence error lists recovery options"
    ((errMsg.splitOn "merge 'origin/feat/preflight-diverged'").length > 1 &&
     (errMsg.splitOn "fresh branch").length > 1 &&
     (errMsg.splitOn "vandv sync").length > 1)

  let _ ← setupGit work #["fetch", "-q", "origin"]
  let pDivLocal ← expectOk "preflight local diverged remote branch"
    (← probePreEntryRemoteContainment cfg work "origin" brDiv divLocalSha [.file])
  requireTrue "local diverged verdict matches exact SHAs"
    (pDivLocal.verdict == .diverged divLocalSha divRemoteSha)

  let graftsFile := work ++ "/.git/info/grafts"
  IO.FS.writeFile (System.FilePath.mk graftsFile) s!"{divLocalSha.value} {divRemoteSha.value}\n"
  let pDivGraft ← expectOk "preflight ignores .git/info/grafts ancestry forgery"
    (← probePreEntryRemoteContainment cfg work "origin" brDiv divLocalSha [.file])
  requireTrue "forged graft still reports diverged"
    (pDivGraft.verdict == .diverged divLocalSha divRemoteSha)
  IO.FS.removeFile (System.FilePath.mk graftsFile)

  let archDiv ← expectOk "mkArchiveRef div" (mkArchiveRef brDiv "mid-run" divLocalSha)
  match ← probeAndDecodePrePushSafetyPlanWithRemote cfg work "origin" brDiv divLocalSha baseSha none archDiv [.file] with
  | .error (.decodeError .missingContainmentEvidence, some obsRem) =>
    requireTrue "probeAndDecodePrePushSafetyPlanWithRemote reports exact remoteHead" (obsRem == divRemoteSha)
  | .error (e, rem?) =>
    throw (IO.userError s!"GitTest FAILED: expected missingContainmentEvidence with remoteHead, got {reprStr e}, {reprStr rem?}")
  | .ok _ =>
    throw (IO.userError "GitTest FAILED: probeAndDecodePrePushSafetyPlanWithRemote unexpectedly succeeded on diverged branch")

public def main (args : List String) : IO UInt32 := do
  let base ← match args with
    | [dir] => pure dir
    | _ =>
      IO.eprintln "Usage: vandv-git-test <temp-dir>"
      return 2
  testNeutralizationAndEnv base
  testGithubHttpsAuthAndOperatorSigningConfig base
  testAll27DangerousConfigKeys base
  testEnterRepoAndGitDirParity base
  testBracketHostAndPushUrlWithoutUrlProbes base
  testReplaceGraftsPromisorAndVcsIsolation base
  testMaintenanceBundleCommitGraphAndSubmoduleIsolation base
  testClosedAllowlistsAndSubmoduleScanning base
  testUnpopulatedModulesAndWorktrees base
  testFetchRefmapIsolation base
  testBareMirrorBaseRefSyncAndBoundaryProbes base
  testTrustedPolicyBlobLoader base
  testBareGateConfinementAndUpstream base
  testWorktreeCleanlinessProbes base
  testCustodyContainmentPushAndSync base
  testPreEntryRemoteContainmentPreflight base
  IO.println "vandv-git-test: all hostile-repo GitEffect and Custody integration checks passed"
  return 0
