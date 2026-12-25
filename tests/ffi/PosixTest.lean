module

import VandVShell.Posix

open VandVShell.Posix

def requireTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"PosixTest FAILED: {label}")

def expectOk {α : Type} (label : String) (r : Except PosixError α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"PosixTest FAILED ({label}): unexpected error {reprStr e}")

def expectErr {α : Type} (label : String) (want : PosixError) (r : Except PosixError α) : IO Unit := do
  match r with
  | .ok _ => throw (IO.userError s!"PosixTest FAILED ({label}): expected error {reprStr want}, got ok")
  | .error e =>
    if e != want then
      throw (IO.userError s!"PosixTest FAILED ({label}): expected {reprStr want}, got {reprStr e}")

def expectOsErrNonZero {α : Type} (label : String) (r : Except PosixError α) : IO Unit := do
  match r with
  | .error (.osError errNo) =>
    if errNo == 0 then
      throw (IO.userError s!"PosixTest FAILED ({label}): expected non-zero osError errno, got 0")
  | .error e =>
    throw (IO.userError s!"PosixTest FAILED ({label}): expected osError, got {reprStr e}")
  | .ok _ =>
    throw (IO.userError s!"PosixTest FAILED ({label}): expected osError, got ok")

def runLnS (target : String) (linkPath : String) : IO Unit := do
  let out ← IO.Process.output { cmd := "ln", args := #["-s", target, linkPath] }
  if out.exitCode != 0 then
    throw (IO.userError s!"ln -s failed: {out.stderr}")

def parseTrimmedNat (raw : String) : Option Nat :=
  (raw.trimAscii.toString).toNat?

public def main (args : List String) : IO UInt32 := do
  let base ← match args with
    | [dir] => pure dir
    | _ =>
      IO.eprintln "Usage: vandv-posix-test <temp-dir>"
      return 2
  let workDir := base ++ "/lean-root"
  let outsideDir := base ++ "/lean-outside"
  let _ ← expectOk "mkdir0700 workDir" (← mkdir0700 workDir false)
  let _ ← expectOk "mkdir0700 outsideDir" (← mkdir0700 outsideDir false)
  let dirStat ← expectOk "lstat workDir" (← lstatPath workDir)
  requireTrue "workDir mode 0700" (dirStat.kind == .dir && dirStat.mode == 0o700)

  let dataFile := workDir ++ "/state.lock"
  let fd ← expectOk "openFile0600 dataFile" (← openFile0600 dataFile true false)
  let fileStat ← expectOk "lstat dataFile" (← lstatPath dataFile)
  requireTrue "dataFile mode 0600" (fileStat.kind == .file && fileStat.mode == 0o600)
  let _ ← expectOk "flock exclusive" (← flockFd fd .exclusive true)
  let _ ← expectOk "verifyFdInode initial" (← verifyFdInode fd dataFile)
  let _ ← expectOk "fsyncFd dataFile" (← fsyncFd fd)
  let _ ← expectOk "fsyncParentDir dataFile" (← fsyncParentDir dataFile)
  requireTrue "parentDirOf empty is empty" (parentDirOf "" == "")
  expectErr "fsyncParentDir empty" .invalidArg (← fsyncParentDir "")
  expectErr "fsyncParentDir embedded NUL" .invalidArg
    (← fsyncParentDir (workDir ++ "/a" ++ String.singleton (Char.ofNat 0) ++ "b"))
  expectOsErrNonZero "openFile0600 excl EEXIST nonzero errno" (← openFile0600 dataFile true false)
  expectOsErrNonZero "closeFd bad fd nonzero errno" (← closeFd ⟨999999⟩)
  let _ ← expectOk "checkLocalFs workDir" (← checkLocalFs workDir)

  let _ ← expectOk "flock unlock" (← flockFd fd .unlock false)
  IO.FS.removeFile (System.FilePath.mk dataFile)
  expectErr "verifyFdInode after unlink" .notFound (← verifyFdInode fd dataFile)
  let fdNew ← expectOk "recreate dataFile" (← openFile0600 dataFile true false)
  expectErr "verifyFdInode after replace" .inodeMismatch (← verifyFdInode fd dataFile)
  let _ ← expectOk "verifyFdInode new fd" (← verifyFdInode fdNew dataFile)
  let _ ← expectOk "close fd" (← closeFd fd)
  let _ ← expectOk "close fdNew" (← closeFd fdNew)

  let secretFile := outsideDir ++ "/secret"
  let sfd ← expectOk "openFile0600 secret" (← openFile0600 secretFile true false)
  let _ ← expectOk "close sfd" (← closeFd sfd)
  let symFile := workDir ++ "/sym_file"
  let symDir := workDir ++ "/sym_dir"
  runLnS secretFile symFile
  runLnS outsideDir symDir
  expectErr "openRoNoFollow symlink" .symlinkRefused (← openReadOnlyNoFollow symFile)
  let symDirStat ← expectOk "lstat trailing slash symlink dir" (← lstatPath (symDir ++ "/"))
  requireTrue "trailing slash symlink dir kind" (symDirStat.kind == .symlink)
  expectErr "resolveConfined trailing slash symlink dir" .symlinkRefused (← resolveConfined workDir (symDir ++ "/"))
  expectErr "resolveConfined escape through symlink dir" .outsideRoot (← resolveConfined workDir (symDir ++ "/secret"))
  expectErr "resolveConfined dotdot escape" .outsideRoot (← resolveConfined workDir (workDir ++ "/../lean-outside/secret"))
  let resolved ← expectOk "resolveConfined valid file" (← resolveConfined workDir dataFile)
  requireTrue "resolved ends with state.lock" (resolved.endsWith "/state.lock")
  expectErr "embedded NUL rejected" .invalidArg (← openReadOnlyNoFollow (workDir ++ "/bad" ++ String.singleton (Char.ofNat 0) ++ "x"))
  expectErr "cold missing openRoNoFollow" .notFound (← openReadOnlyNoFollow (workDir ++ "/missing.lock"))

  let envFile := workDir ++ "/env.txt"
  let envFd ← expectOk "open env.txt" (← openFile0600 envFile false true)
  let envRes ← expectOk "runPgid scrubbed env"
    (← runPgid "/bin/sh"
      #["-c", "printf '%s' \"${GH_TOKEN:-clean}:${VANDV_PROBE:-missing}\""]
      false #["PATH=/usr/bin:/bin", "VANDV_PROBE=ok"] workDir (some envFd) none 5000 200)
  let _ ← expectOk "close envFd" (← closeFd envFd)
  requireTrue "envRes ok" (!envRes.timedOut && envRes.exitCode == 0 && envRes.termSignal == 0)
  let envOut ← IO.FS.readFile (System.FilePath.mk envFile)
  requireTrue "envRes output scrubbed" (envOut == "clean:ok")

  let gcPidFile := workDir ++ "/gc.pid"
  let outFd ← expectOk "open gc.pid" (← openFile0600 gcPidFile false true)
  let pgRes ← expectOk "runPgid timeout grandchild"
    (← runPgid "/bin/sh"
      #["-c", "trap '' TERM; (trap '' TERM; exec sleep 60) </dev/null >/dev/null 2>&1 & echo $!; wait"]
      true #[] workDir (some outFd) none 300 100)
  let _ ← expectOk "close outFd" (← closeFd outFd)
  requireTrue "pgRes timedOut" pgRes.timedOut
  let gcRaw ← IO.FS.readFile (System.FilePath.mk gcPidFile)
  match parseTrimmedNat gcRaw with
  | none => throw (IO.userError s!"PosixTest FAILED: could not parse grandchild pid '{gcRaw}'")
  | some gcNat =>
    requireTrue "grandchild pid > 1" (gcNat > 1)
    expectErr "grandchild reaped in procInfo" .notFound (← procInfo gcNat.toUInt32)

  let nofile ← expectOk "raiseNofile" (← raiseNofile 65536)
  requireTrue "raiseNofile positive" (nofile > 0)
  let _ ← isStdinTty
  let _ ← hasControllingTty
  let pid ← getPid
  let ppid ← getPpid
  requireTrue "pid > 0" (pid > 0)
  let selfInfo ← expectOk "procInfo self" (← procInfo pid)
  requireTrue "selfInfo matches pid/ppid" (selfInfo.pid == pid && selfInfo.ppid == ppid && !selfInfo.command.isEmpty)
  let chain ← procAncestry pid 32
  match chain with
  | first :: second :: _ =>
    requireTrue "ancestry head matches pid->ppid" (first.pid == pid && first.ppid == ppid && second.pid == ppid)
  | _ => throw (IO.userError s!"PosixTest FAILED: expected ancestry depth >= 2, got {chain.length}")

  IO.println "vandv-posix-test (Lean FFI): all POSIX FFI integration checks passed"
  return 0
