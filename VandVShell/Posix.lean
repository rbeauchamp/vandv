module

import VandVFFI.Posix

public section

namespace VandVShell.Posix

inductive PosixError where
  | wouldBlock
  | inodeMismatch
  | symlinkRefused
  | outsideRoot
  | nonLocalFs
  | modeMismatch
  | notFound
  | timedOut
  | invalidArg
  | osError (errNo : UInt32)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive FlockMode where
  | shared
  | exclusive
  | unlock
  deriving @[expose] DecidableEq, @[expose] Repr

inductive FileKind where
  | file
  | dir
  | symlink
  | other
  deriving @[expose] DecidableEq, @[expose] Repr

structure Fd where
  raw : UInt32
  deriving @[expose] DecidableEq, @[expose] Repr

structure StatInfo where
  dev : UInt64
  ino : UInt64
  size : UInt64
  mode : UInt32
  uid : UInt32
  kind : FileKind
  deriving @[expose] DecidableEq, @[expose] Repr

structure ProcResult where
  exitCode : Int32
  termSignal : UInt32
  timedOut : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure ProcInfo where
  pid : UInt32
  ppid : UInt32
  command : String
  argv : Array String := #[]
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def decodeStatus (packed : UInt64) : Except PosixError Unit :=
  let code : UInt32 := (packed >>> 32).toUInt32
  let errNo : UInt32 := packed.toUInt32
  match code with
  | 0 => .ok ()
  | 1 => .error .wouldBlock
  | 2 => .error .inodeMismatch
  | 3 => .error .symlinkRefused
  | 4 => .error .outsideRoot
  | 5 => .error .nonLocalFs
  | 6 => .error .modeMismatch
  | 7 => .error .notFound
  | 8 => .error .timedOut
  | 10 => .error .invalidArg
  | _ => .error (.osError errNo)

@[expose] def decodeKind (raw : UInt64) : FileKind :=
  match raw with
  | 0 => .file
  | 1 => .dir
  | 2 => .symlink
  | _ => .other

@[expose] def encodeFlockOp (mode : FlockMode) (nonBlocking : Bool) : UInt32 :=
  let base : UInt32 :=
    match mode with
    | .shared => 1
    | .exclusive => 2
    | .unlock => 3
  if nonBlocking then base ||| 16 else base

def openFile0600 (path : String) (excl : Bool := false) (trunc : Bool := false) :
    IO (Except PosixError Fd) := do
  let flags : UInt32 := 1 ||| (if excl then 2 else 0) ||| (if trunc then 4 else 0)
  let (packed, rawFd) ← VandVFFI.Posix.openNoFollow path flags
  return match decodeStatus packed with
  | .ok () => .ok ⟨rawFd⟩
  | .error e => .error e

def openReadOnlyNoFollow (path : String) : IO (Except PosixError Fd) := do
  let (packed, rawFd) ← VandVFFI.Posix.openNoFollow path 0
  return match decodeStatus packed with
  | .ok () => .ok ⟨rawFd⟩
  | .error e => .error e

def closeFd (fd : Fd) : IO (Except PosixError Unit) := do
  return decodeStatus (← VandVFFI.Posix.closeFd fd.raw)

def flockFd (fd : Fd) (mode : FlockMode) (nonBlocking : Bool := false) :
    IO (Except PosixError Unit) := do
  return decodeStatus (← VandVFFI.Posix.flockFd fd.raw (encodeFlockOp mode nonBlocking))

def verifyFdInode (fd : Fd) (path : String) : IO (Except PosixError Unit) := do
  return decodeStatus (← VandVFFI.Posix.verifyFdInode fd.raw path)

def mkdir0700 (path : String) (existOk : Bool := true) : IO (Except PosixError Unit) := do
  return decodeStatus (← VandVFFI.Posix.mkdir0700 path existOk)

def lstatPath (path : String) : IO (Except PosixError StatInfo) := do
  let (packed, vals) ← VandVFFI.Posix.lstatPath path
  return match decodeStatus packed with
  | .error e => .error e
  | .ok () =>
    match vals[0]?, vals[1]?, vals[2]?, vals[3]?, vals[4]?, vals[5]? with
    | some dev, some ino, some size, some mode, some uid, some kind =>
      .ok { dev, ino, size, mode := mode.toUInt32, uid := uid.toUInt32, kind := decodeKind kind }
    | _, _, _, _, _, _ => .error .invalidArg

def resolveConfined (root : String) (candidate : String) : IO (Except PosixError String) := do
  let (packed, resolved) ← VandVFFI.Posix.resolveConfined root candidate
  return match decodeStatus packed with
  | .ok () => .ok resolved
  | .error e => .error e

def fsyncFd (fd : Fd) : IO (Except PosixError Unit) := do
  return decodeStatus (← VandVFFI.Posix.fsyncFd fd.raw)

def fsyncDir (dirPath : String) : IO (Except PosixError Unit) := do
  return decodeStatus (← VandVFFI.Posix.fsyncDir dirPath)

@[expose] def parentDirOf (path : String) : String :=
  if path.isEmpty then
    ""
  else
    let chars := path.toList.reverse.dropWhile (· == '/')
    let stripped := if chars.isEmpty then "/" else String.ofList chars.reverse
    match stripped.toList.reverse.dropWhile (· != '/') with
    | [] => "."
    | '/' :: [] => "/"
    | '/' :: rest =>
      let trimmed := rest.dropWhile (· == '/')
      if trimmed.isEmpty then "/" else String.ofList trimmed.reverse
    | _ => "."

def fsyncParentDir (path : String) : IO (Except PosixError Unit) :=
  if path.isEmpty || path.toList.contains (Char.ofNat 0) then
    pure (.error .invalidArg)
  else
    fsyncDir (parentDirOf path)

def checkLocalFs (path : String) : IO (Except PosixError Unit) := do
  return decodeStatus (← VandVFFI.Posix.checkLocalFs path)

def raiseNofile (requested : UInt64 := 65536) : IO (Except PosixError UInt64) := do
  let (packed, lim) ← VandVFFI.Posix.raiseNofile requested
  return match decodeStatus packed with
  | .ok () => .ok lim
  | .error e => .error e

@[expose] def encodeOptionalFd : Option Fd → Except PosixError Int32
  | none => .ok (-1)
  | some fd =>
    if fd.raw > 0x7FFFFFFF then
      .error .invalidArg
    else
      .ok (Int32.ofBitVec fd.raw.toBitVec)

def runPgid
    (exe : String)
    (args : Array String)
    (inheritEnv : Bool := true)
    (env : Array String := #[])
    (cwd : String := "")
    (stdoutFd : Option Fd := none)
    (stderrFd : Option Fd := none)
    (timeoutMs : UInt64 := 30000)
    (graceMs : UInt64 := 1000) : IO (Except PosixError ProcResult) := do
  let outFd ← match encodeOptionalFd stdoutFd with
    | .ok v => pure v
    | .error e => return .error e
  let errFd ← match encodeOptionalFd stderrFd with
    | .ok v => pure v
    | .error e => return .error e
  let (packed, metaBits) ←
    VandVFFI.Posix.runPgid exe args inheritEnv env cwd outFd errFd timeoutMs graceMs
  let exitU32 : UInt32 := (metaBits >>> 32).toUInt32
  let termSignal : UInt32 := ((metaBits >>> 1) &&& 0xFFFF).toUInt32
  let timedOut : Bool := (metaBits &&& 1) == 1
  let result : ProcResult :=
    { exitCode := Int32.ofBitVec exitU32.toBitVec
      termSignal
      timedOut }
  return match decodeStatus packed with
  | .ok () => .ok result
  | .error .timedOut => .ok result
  | .error e => .error e

def isStdinTty : IO Bool := do
  return ((← VandVFFI.Posix.callerIds).2 &&& 1) != 0

def hasControllingTty : IO Bool := do
  return ((← VandVFFI.Posix.callerIds).2 &&& 2) != 0

def getPid : IO UInt32 := do
  return ((← VandVFFI.Posix.callerIds).1 >>> 32).toUInt32

def getPpid : IO UInt32 := do
  return (← VandVFFI.Posix.callerIds).1.toUInt32

def procInfo (pid : UInt32) : IO (Except PosixError ProcInfo) := do
  let (packed, ppid, command, argv) ← VandVFFI.Posix.procInfo pid
  return match decodeStatus packed with
  | .ok () => .ok { pid, ppid, command, argv }
  | .error e => .error e

def ambientEnv : IO (Except PosixError (Array String)) := do
  let (packed, entries) ← VandVFFI.Posix.ambientEnv
  return match decodeStatus packed with
  | .ok () => .ok entries
  | .error e => .error e

def procAncestryAux (cur : UInt32) (seen : List UInt32) : Nat → IO (List ProcInfo)
  | 0 => pure []
  | fuel + 1 => do
    if cur == 0 || seen.contains cur then
      return []
    match ← procInfo cur with
    | .error _ => return []
    | .ok info =>
      if info.ppid == 0 || info.ppid == cur then
        return [info]
      else
        let rest ← procAncestryAux info.ppid (cur :: seen) fuel
        return info :: rest

def procAncestry (startPid : UInt32) (maxDepth : Nat := 64) : IO (List ProcInfo) :=
  procAncestryAux startPid [] maxDepth

end VandVShell.Posix
