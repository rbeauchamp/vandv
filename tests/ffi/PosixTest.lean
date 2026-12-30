module

import VandVFFI.Posix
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
  throw (IO.userError s!"PosixTest FAILED (grandchild reaped in procInfo): expected .notFound, got {reprStr lastRes}")

def waitForZombieNotFound (pid : UInt32) (maxSleeps : Nat := 200) (sleepMs : UInt32 := 5) : IO Unit := do
  let mut lastRes : Except PosixError ProcInfo := .error .notFound
  for attempt in List.range (maxSleeps + 1) do
    let res ← procInfo pid
    match res with
    | .error .notFound => return ()
    | .ok _ =>
      lastRes := res
      if attempt < maxSleeps then
        IO.sleep sleepMs
    | .error err =>
      throw (IO.userError s!"PosixTest FAILED (zombie procInfo): unexpected error {reprStr err}")
  throw (IO.userError s!"PosixTest FAILED (zombie procInfo): expected .notFound before wait, got {reprStr lastRes}")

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
  let symDangling := workDir ++ "/sym_dangling"
  runLnS secretFile symFile
  runLnS outsideDir symDir
  runLnS (outsideDir ++ "/missing_target") symDangling
  expectErr "openRoNoFollow symlink" .symlinkRefused (← openReadOnlyNoFollow symFile)
  expectErr "openFile0600 excl symlink" .symlinkRefused (← openFile0600 symFile true false)
  expectErr "openFile0600 excl dangling symlink" .symlinkRefused (← openFile0600 symDangling true false)
  expectErr "mkdir0700 !existOk symlink dir" .symlinkRefused (← mkdir0700 symDir false)
  expectErr "mkdir0700 !existOk trailing slash symlink dir" .symlinkRefused (← mkdir0700 (symDir ++ "/") false)
  expectErr "mkdir0700 !existOk dangling symlink" .symlinkRefused (← mkdir0700 symDangling false)
  let symDirStat ← expectOk "lstat trailing slash symlink dir" (← lstatPath (symDir ++ "/"))
  requireTrue "trailing slash symlink dir kind" (symDirStat.kind == .symlink)
  expectErr "resolveConfined trailing slash symlink dir" .symlinkRefused (← resolveConfined workDir (symDir ++ "/"))
  expectErr "resolveConfined escape through symlink dir" .outsideRoot (← resolveConfined workDir (symDir ++ "/secret"))
  expectErr "resolveConfined dotdot escape" .outsideRoot (← resolveConfined workDir (workDir ++ "/../lean-outside/secret"))
  let resolved ← expectOk "resolveConfined valid file" (← resolveConfined workDir dataFile)
  requireTrue "resolved ends with state.lock" (resolved.endsWith "/state.lock")
  expectErr "embedded NUL rejected" .invalidArg (← openReadOnlyNoFollow (workDir ++ "/bad" ++ String.singleton (Char.ofNat 0) ++ "x"))
  expectErr "cold missing openRoNoFollow" .notFound (← openReadOnlyNoFollow (workDir ++ "/missing.lock"))

  requireTrue "parent GH_TOKEN witness" ((← IO.getEnv "GH_TOKEN") == some "should-not-leak")
  expectErr "runPgid invalid stdoutFd 0xFFFFFFFF" .invalidArg
    (← runPgid "/bin/sh" #["-c", "exit 0"] true #[] workDir (some ⟨0xFFFFFFFF⟩) none 5000 200)
  expectErr "runPgid invalid stdoutFd 0x80000000" .invalidArg
    (← runPgid "/bin/sh" #["-c", "exit 0"] true #[] workDir (some ⟨0x80000000⟩) none 5000 200)
  expectErr "runPgid invalid stderrFd 0xFFFFFFFF" .invalidArg
    (← runPgid "/bin/sh" #["-c", "exit 0"] true #[] workDir none (some ⟨0xFFFFFFFF⟩) 5000 200)
  expectErr "runPgid invalid stderrFd 0x80000000" .invalidArg
    (← runPgid "/bin/sh" #["-c", "exit 0"] true #[] workDir none (some ⟨0x80000000⟩) 5000 200)
  let (ffiOutNeg2, _) ← VandVFFI.Posix.runPgid "/bin/sh" #["-c", "exit 0"] true #[] workDir (-2) (-1) 5000 200
  expectErr "ffi runPgid outFd -2" .invalidArg (decodeStatus ffiOutNeg2)
  let (ffiErrNeg2, _) ← VandVFFI.Posix.runPgid "/bin/sh" #["-c", "exit 0"] true #[] workDir (-1) (-2) 5000 200
  expectErr "ffi runPgid errFd -2" .invalidArg (decodeStatus ffiErrNeg2)
  let minI32 : Int32 := Int32.ofBitVec (0x80000000 : UInt32).toBitVec
  let (ffiOutMin, _) ← VandVFFI.Posix.runPgid "/bin/sh" #["-c", "exit 0"] true #[] workDir minI32 (-1) 5000 200
  expectErr "ffi runPgid outFd INT32_MIN" .invalidArg (decodeStatus ffiOutMin)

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

  let inhFd ← expectOk "open env.txt inherit" (← openFile0600 envFile false true)
  let inhRes ← expectOk "runPgid inherited env"
    (← runPgid "/bin/sh"
      #["-c", "printf '%s' \"${GH_TOKEN:-clean}\""]
      true #[] workDir (some inhFd) none 5000 200)
  let _ ← expectOk "close inhFd" (← closeFd inhFd)
  requireTrue "inhRes ok" (!inhRes.timedOut && inhRes.exitCode == 0 && inhRes.termSignal == 0)
  let inhOut ← IO.FS.readFile (System.FilePath.mk envFile)
  requireTrue "inhRes output inherited" (inhOut == "should-not-leak")

  let bareRes ← expectOk "runPgid bare exe rejected"
    (← runPgid "sh" #["-c", "exit 0"] true #[] workDir none none 5000 200)
  requireTrue "bareRes exit 127" (!bareRes.timedOut && bareRes.exitCode == 127 && bareRes.termSignal == 0)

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
    waitForGrandchildReaped gcNat.toUInt32

  let nofile ← expectOk "raiseNofile" (← raiseNofile 65536)
  requireTrue "raiseNofile positive" (nofile > 0)
  let _ ← isStdinTty
  let _ ← hasControllingTty
  let pid ← getPid
  let ppid ← getPpid
  requireTrue "pid > 0" (pid > 0)
  let selfInfo ← expectOk "procInfo self" (← procInfo pid)
  requireTrue "selfInfo matches pid/ppid" (selfInfo.pid == pid && selfInfo.ppid == ppid && !selfInfo.command.isEmpty)
  requireTrue "selfInfo argv includes program and base dir arg"
    (selfInfo.argv.size >= 2 && selfInfo.argv[1]? == some base)
  let ambEntries ← expectOk "ambientEnv in-memory" (← ambientEnv)
  requireTrue "ambientEnv captures GH_TOKEN directly from environ"
    (ambEntries.contains "GH_TOKEN=should-not-leak")
  let chain ← procAncestry pid 32
  match chain with
  | first :: second :: _ =>
    requireTrue "ancestry head matches pid->ppid" (first.pid == pid && first.ppid == ppid && second.pid == ppid)
  | _ => throw (IO.userError s!"PosixTest FAILED: expected ancestry depth >= 2, got {chain.length}")

  let zombieHolder ← IO.Process.spawn
    { cmd := "/bin/sh"
      args := #["-c", "exec 3<&0; (read _go <&3 || true; exit 0) >/dev/null 2>&1 & printf '%s\\n' \"$!\"; exec sleep 30 </dev/null >/dev/null 2>&1 3<&-"]
      stdin := .piped
      stdout := .piped
      stderr := .null }
  try
    let zRaw ← zombieHolder.stdout.readToEnd
    match parseTrimmedNat zRaw with
    | none => throw (IO.userError s!"PosixTest FAILED: could not parse zombie pid '{zRaw}'")
    | some zNat =>
      requireTrue "zombie pid > 1" (zNat > 1)
      let zPid := zNat.toUInt32
      let holderInfo ← expectOk "zombieHolder still alive" (← procInfo zombieHolder.pid)
      requireTrue "zombieHolder pid matches" (holderInfo.pid == zombieHolder.pid)
      let liveZombieChild ← expectOk "zombie child alive before release" (← procInfo zPid)
      requireTrue "zombie child parent is zombieHolder" (liveZombieChild.ppid == zombieHolder.pid)
      zombieHolder.stdin.putStr "\n"
      zombieHolder.stdin.flush
      waitForZombieNotFound zPid
      let holderStillAlive ← expectOk "zombieHolder alive after zombie notFound" (← procInfo zombieHolder.pid)
      requireTrue "zombieHolder still same pid" (holderStillAlive.pid == zombieHolder.pid)
  catch err =>
    zombieHolder.kill
    let _ ← zombieHolder.wait
    throw err
  zombieHolder.kill
  let _ ← zombieHolder.wait

  IO.println "vandv-posix-test (Lean FFI): all POSIX FFI integration checks passed"
  return 0
