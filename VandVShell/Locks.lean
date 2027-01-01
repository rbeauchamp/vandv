module

public import VandVShell.Store

open VandVCore
open VandVShell.Posix
open VandVShell.Store

public section

namespace VandVShell.Locks

def locksDirName : String := "locks"
def artifactsDirName : String := "artifacts"
def gcLockFileName : String := "gc.lock"

inductive BranchAcquireMode where
  | failFastRun
  | blockingRespond
  deriving @[expose] DecidableEq, @[expose] Repr

inductive LockError where
  | contentionRejected (repo : RepoId) (branchName : String)
  | invalidKey (field : String) (detail : String)
  | invalidPath (detail : String)
  | posix (err : PosixError)
  | store (err : StoreError)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive LockProbeState where
  | missing
  | heldByWriter
  | unlocked
  deriving @[expose] DecidableEq, @[expose] Repr

inductive ObservedLiveness where
  | idle
  | working
  | parked
  | dead
  | terminal
  deriving @[expose] DecidableEq, @[expose] Repr

namespace ObservedLiveness

def wireName : ObservedLiveness → String
  | .idle => "idle"
  | .working => "working"
  | .parked => "parked"
  | .dead => "dead"
  | .terminal => "terminal"

end ObservedLiveness

structure StatusProbeResult where
  observed : ObservedLiveness
  status : Option RunStatusView
  lockState : LockProbeState
  reprobed : Bool
  deriving DecidableEq

structure NonTerminalRunProbe where
  repo : RepoId
  runId : RunId
  fallbackBranch : String
  probe : StatusProbeResult
  deriving DecidableEq

structure LockRoot where
  private mk ::
  vandvHome : String
  locksDir : String

structure BranchLease where
  private mk ::
  root : LockRoot
  repo : RepoId
  branchName : String
  lockPath : String
  private fd : Fd
  mode : BranchAcquireMode

structure RunLease where
  private mk ::
  branchLease : BranchLease
  runId : RunId
  lockPath : String
  private fd : Fd

structure RepoCommitLease where
  private mk ::
  root : LockRoot
  repo : RepoId
  lockPath : String
  private fd : Fd

structure GcLease where
  private mk ::
  root : LockRoot
  lockPath : String
  private fd : Fd

inductive SharedProbeOutcome where
  | notFound
  | wouldBlock
  | acquiredSh (fd : Fd) (confinedPath : String)
  deriving @[expose] DecidableEq, @[expose] Repr

def sha256K : Array UInt32 :=
  #[ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5
   , 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174
   , 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da
   , 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967
   , 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85
   , 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070
   , 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3
   , 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def byteAt (bs : ByteArray) (idx : Nat) : UInt32 :=
  if h : idx < bs.size then (bs[idx]).toUInt32 else 0

def readBeU32 (bs : ByteArray) (off : Nat) : UInt32 :=
  (byteAt bs off <<< 24) |||
  (byteAt bs (off + 1) <<< 16) |||
  (byteAt bs (off + 2) <<< 8) |||
  byteAt bs (off + 3)

def hexDigitChar (n : UInt32) : Char :=
  match n &&& 0xF with
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | 9 => '9'
  | 10 => 'a'
  | 11 => 'b'
  | 12 => 'c'
  | 13 => 'd'
  | 14 => 'e'
  | _ => 'f'

def u32ToHex (v : UInt32) : String :=
  String.ofList
    [ hexDigitChar (v >>> 28)
    , hexDigitChar (v >>> 24)
    , hexDigitChar (v >>> 20)
    , hexDigitChar (v >>> 16)
    , hexDigitChar (v >>> 12)
    , hexDigitChar (v >>> 8)
    , hexDigitChar (v >>> 4)
    , hexDigitChar v ]

def sha256BytesHex (raw : ByteArray) : String := Id.run do
  let origLen : Nat := raw.size
  let bitLen : UInt64 := origLen.toUInt64 * 8
  let mut buf := raw.push 0x80
  let rem := (origLen + 1) % 64
  let zeroPad := if rem <= 56 then 56 - rem else 120 - rem
  for _ in [:zeroPad] do
    buf := buf.push 0x00
  for shift in #[56, 48, 40, 32, 24, 16, 8, 0] do
    buf := buf.push ((bitLen >>> shift.toUInt64) &&& 0xFF).toUInt8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let blocks := buf.size / 64
  for blk in [:blocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      w := w.setIfInBounds i (readBeU32 buf (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]?.getD 0
      let w2 := w[i - 2]?.getD 0
      let w16 := w[i - 16]?.getD 0
      let w7 := w[i - 7]?.getD 0
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.setIfInBounds i (w16 + s0 + w7 + s1)
    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let kI := sha256K[i]?.getD 0
      let wI := w[i]?.getD 0
      let temp1 := h + s1 + ch + kI + wI
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h
  u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
  u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

def sha256Hex (input : String) : String :=
  sha256BytesHex input.toUTF8

def isHexLower64 (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexLowerDigit

def hasPathTraversalSegment (raw : String) : Bool :=
  (raw.splitOn "..").length > 1 ||
  raw.toList.contains '\\' ||
  raw.toList.contains (Char.ofNat 0) ||
  let segs := raw.splitOn "/"
  segs.any fun seg => seg.isEmpty || seg == "." || seg == ".."

def validateVandvHome (vandvHome : String) : Except LockError Unit :=
  if vandvHome.isEmpty || vandvHome.toList.contains (Char.ofNat 0) then
    .error (.invalidPath "vandvHome must be non-empty without NUL bytes")
  else
    .ok ()

def validateRepoForLock (repo : RepoId) : Except LockError String :=
  if hasPathTraversalSegment repo.value then
    .error (.invalidKey "repo" s!"unsafe repo identifier for lock key: {repo.value}")
  else
    .ok repo.value

def normalizeAndValidateBranch (branchName : String) : Except LockError String :=
  let norm := BranchRef.stripHeadsPrefix (trimStr branchName)
  if !isStrictToken norm maxIdentifierBytes then
    .error (.invalidKey "branch" s!"invalid branch name for lock key: {branchName}")
  else if hasPathTraversalSegment norm then
    .error (.invalidKey "branch" s!"path traversal or unsafe segment in branch name: {branchName}")
  else
    .ok norm

def validateRunForLock (runId : RunId) : Except LockError String :=
  if hasPathTraversalSegment runId.value then
    .error (.invalidKey "run_id" s!"unsafe run identifier for lock key: {runId.value}")
  else
    .ok runId.value

def repoLockKey (repo : RepoId) : Except LockError String := do
  let r ← validateRepoForLock repo
  .ok (sha256Hex s!"vandv-lock-v1:repo:{r.utf8ByteSize}:{r}")

def branchLockKey (repo : RepoId) (branchName : String) : Except LockError String := do
  let r ← validateRepoForLock repo
  let b ← normalizeAndValidateBranch branchName
  .ok (sha256Hex s!"vandv-lock-v1:branch:{r.utf8ByteSize}:{r}:{b.utf8ByteSize}:{b}")

def runLockKey (repo : RepoId) (runId : RunId) : Except LockError String := do
  let r ← validateRepoForLock repo
  let rid ← validateRunForLock runId
  .ok (sha256Hex s!"vandv-lock-v1:run:{r.utf8ByteSize}:{r}:{rid.utf8ByteSize}:{rid}")

def repoLockFileName (repo : RepoId) : Except LockError String := do
  let key ← repoLockKey repo
  .ok ("repo-" ++ key ++ ".lock")

def branchLockFileName (repo : RepoId) (branchName : String) : Except LockError String := do
  let key ← branchLockKey repo branchName
  .ok ("branch-" ++ key ++ ".lock")

def runLockFileName (repo : RepoId) (runId : RunId) : Except LockError String := do
  let key ← runLockKey repo runId
  .ok ("run-" ++ key ++ ".lock")

def runArtifactEntryName (repo : RepoId) (runId : RunId) : Except LockError String := do
  let key ← runLockKey repo runId
  .ok ("run-" ++ key)

def parseRunLockKeyFromFileName? (fileName : String) : Option String :=
  if fileName.startsWith "run-" && fileName.endsWith ".lock" then
    let chars := fileName.toList
    if chars.length == 4 + 64 + 5 then
      let key := String.ofList ((chars.drop 4).take 64)
      if isHexLower64 key then some key else none
    else
      none
  else
    none

def parseRunArtifactKeyFromEntryName? (entryName : String) : Option String :=
  if entryName.startsWith "run-" then
    let rest := (entryName.dropPrefix "run-").toString
    if rest.length == 64 && isHexLower64 rest then
      some rest
    else if rest.length > 65 then
      let chars := rest.toList
      let key := String.ofList (chars.take 64)
      match chars[64]? with
      | some '.' =>
        let ext := String.ofList (chars.drop 65)
        if isHexLower64 key && isSafeRelFileName ext then some key else none
      | _ => none
    else
      none
  else
    none

def releaseLockFd (fd : Fd) : IO Unit := do
  let _ ← flockFd fd .unlock false
  let _ ← closeFd fd

def ensureLockRoot (vandvHome : String) : IO (Except LockError LockRoot) := do
  match validateVandvHome vandvHome with
  | .error e => return .error e
  | .ok () =>
    match ← mkdir0700 vandvHome true with
    | .error e => return .error (.posix e)
    | .ok () =>
      match ← checkLocalFs vandvHome with
      | .error e => return .error (.posix e)
      | .ok () =>
        match ← resolveConfined vandvHome vandvHome with
        | .error e => return .error (.posix e)
        | .ok resolvedHome =>
          let rawLocksDir := joinPath resolvedHome locksDirName
          match ← mkdir0700 rawLocksDir true with
          | .error e => return .error (.posix e)
          | .ok () =>
            match ← checkLocalFs rawLocksDir with
            | .error e => return .error (.posix e)
            | .ok () =>
              match ← resolveConfined resolvedHome rawLocksDir with
              | .error e => return .error (.posix e)
              | .ok resolvedLocksDir =>
                return .ok ⟨resolvedHome, resolvedLocksDir⟩

def acquireExclusiveFd
    (root : LockRoot)
    (lockFileName : String)
    (nonBlocking : Bool) : IO (Except LockError (Fd × String)) := do
  if !isSafeRelFileName lockFileName then
    return .error (.invalidKey "lock_file" s!"unsafe lock filename: {lockFileName}")
  match ← checkLocalFs root.locksDir with
  | .error e => return .error (.posix e)
  | .ok () =>
    let rawPath := joinPath root.locksDir lockFileName
    match ← openFile0600 rawPath false false with
    | .error e => return .error (.posix e)
    | .ok fd =>
      match ← resolveConfined root.locksDir rawPath with
      | .error e =>
        let _ ← closeFd fd
        return .error (.posix e)
      | .ok confinedPath =>
        match ← flockFd fd .exclusive nonBlocking with
        | .error e =>
          let _ ← closeFd fd
          return .error (.posix e)
        | .ok () =>
          match ← verifyFdInode fd confinedPath with
          | .error e =>
            releaseLockFd fd
            return .error (.posix e)
          | .ok () =>
            return .ok (fd, confinedPath)

def withBranchLease {α : Type}
    (vandvHome : String)
    (repo : RepoId)
    (branchName : String)
    (mode : BranchAcquireMode)
    (action : BranchLease → IO (Except LockError α)) : IO (Except LockError α) := do
  let normBranch ← match normalizeAndValidateBranch branchName with
    | .ok b => pure b
    | .error e => return .error e
  let fileName ← match branchLockFileName repo normBranch with
    | .ok f => pure f
    | .error e => return .error e
  let root ← match ← ensureLockRoot vandvHome with
    | .ok r => pure r
    | .error e => return .error e
  let nonBlocking := mode == .failFastRun
  match ← acquireExclusiveFd root fileName nonBlocking with
  | .error (.posix .wouldBlock) =>
    if nonBlocking then
      return .error (.contentionRejected repo normBranch)
    else
      return .error (.posix .wouldBlock)
  | .error e => return .error e
  | .ok (fd, lockPath) =>
    let lease : BranchLease := ⟨root, repo, normBranch, lockPath, fd, mode⟩
    try
      action lease
    finally
      releaseLockFd fd

def withRunLease {α : Type}
    (branchLease : BranchLease)
    (runId : RunId)
    (action : RunLease → IO (Except LockError α)) : IO (Except LockError α) := do
  let fileName ← match runLockFileName branchLease.repo runId with
    | .ok f => pure f
    | .error e => return .error e
  match ← acquireExclusiveFd branchLease.root fileName false with
  | .error e => return .error e
  | .ok (fd, lockPath) =>
    let lease : RunLease := ⟨branchLease, runId, lockPath, fd⟩
    try
      action lease
    finally
      releaseLockFd fd

def withBranchAndRunLease {α : Type}
    (vandvHome : String)
    (repo : RepoId)
    (branchName : String)
    (runId : RunId)
    (mode : BranchAcquireMode)
    (action : RunLease → IO (Except LockError α)) : IO (Except LockError α) :=
  withBranchLease vandvHome repo branchName mode fun bLease =>
    withRunLease bLease runId action

private def withRepoCommitLeaseOnRoot {α : Type}
    (root : LockRoot)
    (repo : RepoId)
    (action : RepoCommitLease → IO (Except LockError α)) : IO (Except LockError α) := do
  let fileName ← match repoLockFileName repo with
    | .ok f => pure f
    | .error e => return .error e
  match ← acquireExclusiveFd root fileName false with
  | .error e => return .error e
  | .ok (fd, lockPath) =>
    let lease : RepoCommitLease := ⟨root, repo, lockPath, fd⟩
    try
      action lease
    finally
      releaseLockFd fd

def withRepoCommitLease {α : Type}
    (runLease : RunLease)
    (action : RepoCommitLease → IO (Except LockError α)) : IO (Except LockError α) :=
  withRepoCommitLeaseOnRoot runLease.branchLease.root runLease.branchLease.repo action

def withRepoCommitLeaseStandalone {α : Type}
    (vandvHome : String)
    (repo : RepoId)
    (action : RepoCommitLease → IO (Except LockError α)) : IO (Except LockError α) := do
  let root ← match ← ensureLockRoot vandvHome with
    | .ok r => pure r
    | .error e => return .error e
  withRepoCommitLeaseOnRoot root repo action

def withGcLease {α : Type}
    (vandvHome : String)
    (action : GcLease → IO (Except LockError α)) : IO (Except LockError (Option α)) := do
  let root ← match ← ensureLockRoot vandvHome with
    | .ok r => pure r
    | .error e => return .error e
  match ← acquireExclusiveFd root gcLockFileName true with
  | .error (.posix .wouldBlock) => return .ok none
  | .error e => return .error e
  | .ok (fd, lockPath) =>
    let lease : GcLease := ⟨root, lockPath, fd⟩
    try
      match ← action lease with
      | .ok val => return .ok (some val)
      | .error e => return .error e
    finally
      releaseLockFd fd

def withRepoCommitLeaseOnGc {α : Type}
    (gcLease : GcLease)
    (repo : RepoId)
    (action : RepoCommitLease → IO (Except LockError α)) : IO (Except LockError α) :=
  withRepoCommitLeaseOnRoot gcLease.root repo action

def inspectReadOnlyHome (vandvHome : String) : IO (Except LockError (Option String)) := do
  match validateVandvHome vandvHome with
  | .error e => return .error e
  | .ok () =>
    match ← lstatPath vandvHome with
    | .error .notFound => return .ok none
    | .error e => return .error (.posix e)
    | .ok st =>
      if st.kind == .symlink then
        return .error (.posix .symlinkRefused)
      else if st.kind != .dir then
        return .error (.posix .modeMismatch)
      else
        match ← checkLocalFs vandvHome with
        | .error e => return .error (.posix e)
        | .ok () =>
          match ← resolveConfined vandvHome vandvHome with
          | .error e => return .error (.posix e)
          | .ok resolvedHome => return .ok (some resolvedHome)

def inspectReadOnlyLocksDir (resolvedHome : String) : IO (Except LockError (Option String)) := do
  let rawLocksDir := joinPath resolvedHome locksDirName
  match ← lstatPath rawLocksDir with
  | .error .notFound => return .ok none
  | .error e => return .error (.posix e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.posix .symlinkRefused)
    else if st.kind != .dir then
      return .error (.posix .modeMismatch)
    else
      match ← checkLocalFs rawLocksDir with
      | .error e => return .error (.posix e)
      | .ok () =>
        match ← resolveConfined resolvedHome rawLocksDir with
        | .error e => return .error (.posix e)
        | .ok resolvedLocksDir => return .ok (some resolvedLocksDir)

def verifyRegularFileInode (fd : Fd) (confinedPath : String) : IO (Except LockError Unit) := do
  match ← verifyFdInode fd confinedPath with
  | .error e => return .error (.posix e)
  | .ok () =>
    match ← lstatPath confinedPath with
    | .error e => return .error (.posix e)
    | .ok st =>
      if st.kind == .symlink then
        return .error (.posix .symlinkRefused)
      else if st.kind != .file then
        return .error (.posix .modeMismatch)
      else
        match ← verifyFdInode fd confinedPath with
        | .error e => return .error (.posix e)
        | .ok () => return .ok ()

def probeLockFileReadOnly
    (resolvedHome : String)
    (lockFileName : String) : IO (Except LockError SharedProbeOutcome) := do
  if !isSafeRelFileName lockFileName then
    return .error (.invalidKey "lock_file" s!"unsafe lock filename: {lockFileName}")
  match ← inspectReadOnlyLocksDir resolvedHome with
  | .error e => return .error e
  | .ok none => return .ok .notFound
  | .ok (some resolvedLocksDir) =>
    let rawPath := joinPath resolvedLocksDir lockFileName
    match ← lstatPath rawPath with
    | .error .notFound => return .ok .notFound
    | .error e => return .error (.posix e)
    | .ok st =>
      if st.kind == .symlink then
        return .error (.posix .symlinkRefused)
      else if st.kind != .file then
        return .error (.posix .modeMismatch)
      else
        match ← resolveConfined resolvedLocksDir rawPath with
        | .error .notFound => return .ok .notFound
        | .error e => return .error (.posix e)
        | .ok confinedPath =>
          match ← openReadOnlyNoFollow confinedPath with
          | .error .notFound => return .ok .notFound
          | .error e => return .error (.posix e)
          | .ok fd =>
            match ← flockFd fd .shared true with
            | .ok () =>
              match ← verifyRegularFileInode fd confinedPath with
              | .error e =>
                releaseLockFd fd
                return .error e
              | .ok () =>
                return .ok (.acquiredSh fd confinedPath)
            | .error .wouldBlock =>
              match ← verifyRegularFileInode fd confinedPath with
              | .error e =>
                let _ ← closeFd fd
                return .error e
              | .ok () =>
                let _ ← closeFd fd
                return .ok .wouldBlock
            | .error e =>
              let _ ← closeFd fd
              return .error (.posix e)

def withGcBranchAndOptionalRunLock {α : Type}
    (gcLease : GcLease)
    (repo : RepoId)
    (branchName : String)
    (runId : RunId)
    (action : IO (Except LockError α)) : IO (Except LockError (Option α)) := do
  let normBranch ← match normalizeAndValidateBranch branchName with
    | .ok b => pure b
    | .error e => return .error e
  let branchFile ← match branchLockFileName repo normBranch with
    | .ok f => pure f
    | .error e => return .error e
  let runFile ← match runLockFileName repo runId with
    | .ok f => pure f
    | .error e => return .error e
  match ← acquireExclusiveFd gcLease.root branchFile true with
  | .error (.posix .wouldBlock) => return .ok none
  | .error e => return .error e
  | .ok (bfd, _) =>
    try
      match ← probeLockFileReadOnly gcLease.root.vandvHome runFile with
      | .error e => return .error e
      | .ok .wouldBlock => return .ok none
      | .ok .notFound =>
        match ← action with
        | .ok v => return .ok (some v)
        | .error e => return .error e
      | .ok (.acquiredSh rfd rpath) =>
        try
          match ← flockFd rfd .exclusive true with
          | .error .wouldBlock => return .ok none
          | .error e => return .error (.posix e)
          | .ok () =>
            match ← verifyRegularFileInode rfd rpath with
            | .error e => return .error e
            | .ok () =>
              match ← action with
              | .ok v => return .ok (some v)
              | .error e => return .error e
        finally
          releaseLockFd rfd
    finally
      releaseLockFd bfd

def classifyObservedLiveness
    (view? : Option RunStatusView)
    (lockState : LockProbeState) : ObservedLiveness :=
  match view? with
  | none => .idle
  | some v =>
    match v.liveness with
    | .idle => .idle
    | .terminal => .terminal
    | .parked => .parked
    | .working =>
      match lockState with
      | .heldByWriter => .working
      | .unlocked | .missing => .dead

def readRunStatusAllowCold
    (resolvedHome : String)
    (repo : RepoId)
    (runId : RunId)
    (dbRelName : String) : IO (Except LockError (Option RunStatusView)) := do
  match ← VandVShell.Store.probeRunStatusReadOnly resolvedHome repo runId dbRelName with
  | .ok v? => return .ok v?
  | .error .notFound => return .ok none
  | .error e => return .error (.store e)

def readBranchStatusAllowCold
    (resolvedHome : String)
    (repo : RepoId)
    (branchName : String)
    (dbRelName : String) : IO (Except LockError (Option RunStatusView)) := do
  match ← VandVShell.Store.probeBranchStatusReadOnly resolvedHome repo branchName dbRelName with
  | .ok v? => return .ok v?
  | .error .notFound => return .ok none
  | .error e => return .error (.store e)

def readRunStatusOnStore
    (ro : ReadOnlyStore)
    (repo : RepoId)
    (runId : RunId) : IO (Except LockError (Option RunStatusView)) := do
  match ← ro.probeRunStatus repo runId with
  | .ok v? => return .ok v?
  | .error e => return .error (.store e)

def probeRunLivenessOnceWith
    (resolvedHome : String)
    (lockFileName : String)
    (readView : IO (Except LockError (Option RunStatusView)))
    (afterProbeHook : Option (IO Unit) := none) :
    IO (Except LockError (LockProbeState × Option RunStatusView)) := do
  match ← probeLockFileReadOnly resolvedHome lockFileName with
  | .error e => return .error e
  | .ok .notFound =>
    match afterProbeHook with
    | some hook => hook
    | none => pure ()
    match ← readView with
    | .error e => return .error e
    | .ok view? => return .ok (.missing, view?)
  | .ok .wouldBlock =>
    match afterProbeHook with
    | some hook => hook
    | none => pure ()
    match ← readView with
    | .error e => return .error e
    | .ok view? => return .ok (.heldByWriter, view?)
  | .ok (.acquiredSh fd _) =>
    let dbRes ←
      try
        match afterProbeHook with
        | some hook => hook
        | none => pure ()
        readView
      finally
        releaseLockFd fd
    match dbRes with
    | .error e => return .error e
    | .ok view? => return .ok (.unlocked, view?)

def probeRunLivenessOnce
    (resolvedHome : String)
    (repo : RepoId)
    (runId : RunId)
    (lockFileName : String)
    (dbRelName : String)
    (afterProbeHook : Option (IO Unit) := none) :
    IO (Except LockError (LockProbeState × Option RunStatusView)) :=
  probeRunLivenessOnceWith resolvedHome lockFileName
    (readRunStatusAllowCold resolvedHome repo runId dbRelName) afterProbeHook

def probeRunLivenessLoopWith
    (resolvedHome : String)
    (lockFileName : String)
    (readView : IO (Except LockError (Option RunStatusView)))
    (afterInitialProbeHook : Option (IO Unit) := none) : IO (Except LockError StatusProbeResult) := do
  match ← probeRunLivenessOnceWith resolvedHome lockFileName readView afterInitialProbeHook with
  | .error e => return .error e
  | .ok (lockState1, view1?) =>
    match lockState1, view1? with
    | .missing, some v =>
      if v.liveness == .working then
        match ← probeRunLivenessOnceWith resolvedHome lockFileName readView none with
        | .error e => return .error e
        | .ok (lockState2, view2?) =>
          return .ok
            { observed := classifyObservedLiveness view2? lockState2
              status := view2?
              lockState := lockState2
              reprobed := true }
      else
        return .ok
          { observed := classifyObservedLiveness (some v) .missing
            status := some v
            lockState := .missing
            reprobed := false }
    | _, _ =>
      return .ok
        { observed := classifyObservedLiveness view1? lockState1
          status := view1?
          lockState := lockState1
          reprobed := false }

def probeRunLivenessWithHook
    (vandvHome : String)
    (repo : RepoId)
    (runId : RunId)
    (dbRelName : String := VandVShell.Store.defaultDbFileName)
    (afterInitialProbeHook : Option (IO Unit) := none) : IO (Except LockError StatusProbeResult) := do
  if !isSafeRelFileName dbRelName then
    return .error (.invalidPath s!"invalid dbRelName '{dbRelName}'")
  let lockFileName ← match runLockFileName repo runId with
    | .ok f => pure f
    | .error e => return .error e
  match ← inspectReadOnlyHome vandvHome with
  | .error e => return .error e
  | .ok none =>
    return .ok { observed := .idle, status := none, lockState := .missing, reprobed := false }
  | .ok (some resolvedHome) =>
    probeRunLivenessLoopWith resolvedHome lockFileName
      (readRunStatusAllowCold resolvedHome repo runId dbRelName) afterInitialProbeHook

def probeRunLiveness
    (vandvHome : String)
    (repo : RepoId)
    (runId : RunId)
    (dbRelName : String := VandVShell.Store.defaultDbFileName) : IO (Except LockError StatusProbeResult) :=
  probeRunLivenessWithHook vandvHome repo runId dbRelName none

def probeRunLivenessOnStore
    (resolvedHome : String)
    (ro : ReadOnlyStore)
    (repo : RepoId)
    (runId : RunId) : IO (Except LockError StatusProbeResult) := do
  let lockFileName ← match runLockFileName repo runId with
    | .ok f => pure f
    | .error e => return .error e
  probeRunLivenessLoopWith resolvedHome lockFileName (readRunStatusOnStore ro repo runId) none

def probeNonTerminalRunsOnStore
    (resolvedHome : String)
    (ro : ReadOnlyStore)
    (repoFilter? : Option RepoId) : IO (Except LockError (List NonTerminalRunProbe)) := do
  match ← inspectReadOnlyLocksDir resolvedHome with
  | .error e => return .error e
  | .ok _ =>
    let rows ← match ← ro.listNonTerminalRuns repoFilter? with
      | .ok rs => pure rs
      | .error e => return .error (.store e)
    let mut out : List NonTerminalRunProbe := []
    for row in rows do
      match ← probeRunLivenessOnStore resolvedHome ro row.repo row.runId with
      | .error e => return .error e
      | .ok probe =>
        match probe.observed with
        | .working | .parked | .dead =>
          out := out ++ [{ repo := row.repo, runId := row.runId, fallbackBranch := row.branchName, probe := probe }]
        | .idle | .terminal => pure ()
    return .ok out

def isBranchLockHeldReadOnly
    (vandvHome : String)
    (repo : RepoId)
    (branchName : String) : IO (Except LockError Bool) := do
  let normBranch ← match normalizeAndValidateBranch branchName with
    | .ok b => pure b
    | .error e => return .error e
  let branchLockName ← match branchLockFileName repo normBranch with
    | .ok f => pure f
    | .error e => return .error e
  match ← inspectReadOnlyHome vandvHome with
  | .error e => return .error e
  | .ok none => return .ok false
  | .ok (some resolvedHome) =>
    match ← probeLockFileReadOnly resolvedHome branchLockName with
    | .error e => return .error e
    | .ok .wouldBlock => return .ok true
    | .ok .notFound => return .ok false
    | .ok (.acquiredSh fd _) =>
      releaseLockFd fd
      return .ok false

def probeBranchStatusWithLiveness
    (vandvHome : String)
    (repo : RepoId)
    (branchName : String)
    (dbRelName : String := VandVShell.Store.defaultDbFileName) : IO (Except LockError StatusProbeResult) := do
  if !isSafeRelFileName dbRelName then
    return .error (.invalidPath s!"invalid dbRelName '{dbRelName}'")
  let normBranch ← match normalizeAndValidateBranch branchName with
    | .ok b => pure b
    | .error e => return .error e
  let branchLockName ← match branchLockFileName repo normBranch with
    | .ok f => pure f
    | .error e => return .error e
  match ← inspectReadOnlyHome vandvHome with
  | .error e => return .error e
  | .ok none =>
    return .ok { observed := .idle, status := none, lockState := .missing, reprobed := false }
  | .ok (some resolvedHome) =>
    let branchProbe ← probeLockFileReadOnly resolvedHome branchLockName
    let (branchLockState, branchView?) ← match branchProbe with
      | .error e => return .error e
      | .ok .notFound =>
        match ← readBranchStatusAllowCold resolvedHome repo normBranch dbRelName with
        | .error e => return .error e
        | .ok v? => pure (.missing, v?)
      | .ok .wouldBlock =>
        match ← readBranchStatusAllowCold resolvedHome repo normBranch dbRelName with
        | .error e => return .error e
        | .ok v? => pure (.heldByWriter, v?)
      | .ok (.acquiredSh fd _) =>
        let dbRes ←
          try
            readBranchStatusAllowCold resolvedHome repo normBranch dbRelName
          finally
            releaseLockFd fd
        match dbRes with
        | .error e => return .error e
        | .ok v? => pure (.unlocked, v?)
    match branchView? with
    | none =>
      return .ok { observed := .idle, status := none, lockState := branchLockState, reprobed := false }
    | some bv =>
      match bv.runId with
      | none =>
        return .ok
          { observed := classifyObservedLiveness (some bv) branchLockState
            status := some bv
            lockState := branchLockState
            reprobed := false }
      | some rid =>
        probeRunLiveness vandvHome repo rid dbRelName

end VandVShell.Locks
