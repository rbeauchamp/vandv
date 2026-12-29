module

public import VandVCore.Types
import VandVCore.Json
public import VandVShell.Posix

public section

namespace VandVShell.Admit

@[expose] def admissionDirName : String := "admission"
@[expose] def coordinatorLockName : String := "admit.lock"
@[expose] def defaultAdmitTimeoutMs : Nat := 1800000
@[expose] def defaultPollIntervalMs : Nat := 100
@[expose] def defaultGraceMs : UInt64 := 1000
@[expose] def maxRecordBytes : UInt64 := 65536
@[expose] def maxLimitBytes : Nat := VandVCore.maxHeavyStepLimitBytes
@[expose] def maxOwnerBytes : Nat := 256
@[expose] def maxUInt64Nat : Nat := 18446744073709551615
@[expose] def maxDurationMs : Nat := VandVCore.maxDurationMs
@[expose] def maxCoordinatorLockWaitMs : Nat := 5000

@[expose] def exitCodeTimedOut : UInt32 := 124
@[expose] def exitCodeRefused : UInt32 := 125
@[expose] def exitCodeCannotRun : UInt32 := 126
@[expose] def exitCodeNotFound : UInt32 := 127

inductive AdmitError where
  | invalidMemory (detail : String)
  | invalidDuration (detail : String)
  | invalidLimit (detail : String)
  | invalidArgs (detail : String)
  | invalidPath (detail : String)
  | invalidCommand (detail : String)
  | commandNotFound (exe : String)
  | commandNotExecutable (exe : String)
  | physicalRamUnavailable (detail : String)
  | invalidSettings (detail : String)
  | exceedsBudget (requestedBytes budgetBytes physicalRamBytes reserveBytes : Nat)
  | timedOut (timeoutMs : Nat) (phase : String)
  | posixError (op : String) (err : Posix.PosixError)
  | ioError (op : String) (detail : String)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive ReservePolicy where
  | halfPhysical
  | fixedBytes (bytes : Nat)
  deriving @[expose] DecidableEq, @[expose] Repr

structure AdmitConfig where
  vandvHome : String
  reservePolicy : ReservePolicy := .halfPhysical
  defaultTimeoutMs : Nat := defaultAdmitTimeoutMs
  pollIntervalMs : Nat := defaultPollIntervalMs
  physicalRamOverrideBytes : Option Nat := none
  deriving @[expose] DecidableEq, @[expose] Repr

structure MachineSettings where
  physicalRamBytes : Nat
  reserveBytes : Nat
  defaultTimeoutMs : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

inductive EntryKind where
  | claim
  | waiter
  deriving @[expose] DecidableEq, @[expose] Repr

structure ClaimRecord where
  fileName : String
  memoryBytes : Nat
  limit : String
  timeoutMs : Nat
  owner : String
  worktree : String
  pid : Nat
  createdAtMs : Nat
  readable : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure WaiterRecord where
  fileName : String
  queuePos : Nat
  memoryBytes : Nat
  limit : String
  timeoutMs : Nat
  owner : String
  worktree : String
  pid : Nat
  createdAtMs : Nat
  readable : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

inductive WaitReason where
  | unreadableLiveClaims (unreadableCount budgetBytes : Nat)
  | queuedBehind (aheadCount admittedBytes activeClaimCount budgetBytes : Nat)
  | insufficientBudget (requestedBytes admittedBytes activeClaimCount budgetBytes : Nat)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive AdmissionDecision where
  | admit (effectiveTimeoutMs : Nat)
  | wait (reason : WaitReason)
  | refuse (err : AdmitError)
  deriving @[expose] DecidableEq, @[expose] Repr

structure AdmitRequest where
  memoryBytes : Nat
  limit : String
  timeoutMs : Option Nat := none
  waitTimeoutMs : Option Nat := none
  owner : String := ""
  worktree : String := ""
  deriving @[expose] DecidableEq, @[expose] Repr

structure AdmitGrant where
  fileName : String
  path : String
  fd : Posix.Fd
  memoryBytes : Nat
  limit : String
  effectiveTimeoutMs : Nat
  createdAtMs : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure CommandSpec where
  exe : String
  args : Array String := #[]
  inheritEnv : Bool := true
  env : Array String := #[]
  cwd : String := ""
  stdoutFd : Option Posix.Fd := some ⟨1⟩
  stderrFd : Option Posix.Fd := some ⟨2⟩
  graceMs : UInt64 := defaultGraceMs
  deriving @[expose] DecidableEq, @[expose] Repr

structure AdmitRunResult where
  admitted : Bool
  claimFileName : Option String
  memoryBytes : Nat
  effectiveTimeoutMs : Nat
  proc : Posix.ProcResult
  deriving @[expose] DecidableEq, @[expose] Repr

structure AdmitStatus where
  physicalRamBytes : Nat
  reserveBytes : Nat
  budgetBytes : Nat
  defaultTimeoutMs : Nat
  admittedBytes : Nat
  unreadableClaims : Nat
  admitted : List ClaimRecord
  waiting : List WaiterRecord
  deriving @[expose] DecidableEq, @[expose] Repr

inductive AdmitCliAction where
  | status (json : Bool)
  | run (memoryBytes : Nat) (limit : String) (timeoutMs : Option Nat) (exe : String) (args : Array String)
  deriving @[expose] DecidableEq, @[expose] Repr

structure ActiveWaiter where
  fileName : String
  path : String
  fd : Posix.Fd
  queuePos : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

@[expose] def isAsciiDigitChar (c : Char) : Bool :=
  '0' <= c && c <= '9'

@[expose] def isAsciiLetterChar (c : Char) : Bool :=
  ('a' <= c && c <= 'z') || ('A' <= c && c <= 'Z')

@[expose] def isAsciiAlphaNumChar (c : Char) : Bool :=
  isAsciiLetterChar c || isAsciiDigitChar c

@[expose] def isAsciiSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

@[expose] def trimAsciiStr (s : String) : String :=
  let cs := s.toList.dropWhile isAsciiSpaceChar
  let cs' := (cs.reverse.dropWhile isAsciiSpaceChar).reverse
  String.ofList cs'

@[expose] def splitAsciiWhitespace (s : String) : List String :=
  let rec go (cs : List Char) (cur : List Char) (acc : List String) : List String :=
    match cs with
    | [] =>
      let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc'.reverse
    | c :: rest =>
      if isAsciiSpaceChar c then
        let acc' := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go rest [] acc'
      else
        go rest (c :: cur) acc
  go s.toList [] []

@[expose] def parseAsciiDigitsAcc : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
    if isAsciiDigitChar c then
      parseAsciiDigitsAcc rest (acc * 10 + (c.toNat - '0'.toNat))
    else
      none

@[expose] def parseStrictNat (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty || cs.length > 20 then
    none
  else
    parseAsciiDigitsAcc cs 0

@[expose] def pow10Nat : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10Nat n

@[expose] def ceilScaleDecimal (intPart fracPart fracLen mult : Nat) : Nat :=
  let denom := pow10Nat fracLen
  let numer := (intPart * denom + fracPart) * mult
  if numer == 0 then 0 else (numer + denom - 1) / denom

@[expose] def parseDecimalPrefix (cs : List Char) :
    Option (Nat × Nat × Nat × List Char) :=
  let intCs := cs.takeWhile isAsciiDigitChar
  let afterInt := cs.dropWhile isAsciiDigitChar
  if intCs.isEmpty || intCs.length > 20 then
    none
  else
    match parseAsciiDigitsAcc intCs 0 with
    | none => none
    | some intVal =>
      match afterInt with
      | '.' :: tail =>
        let fracCs := tail.takeWhile isAsciiDigitChar
        let afterFrac := tail.dropWhile isAsciiDigitChar
        if fracCs.isEmpty || fracCs.length > 18 then
          none
        else
          match parseAsciiDigitsAcc fracCs 0 with
          | none => none
          | some fracVal => some (intVal, fracVal, fracCs.length, afterFrac)
      | _ => some (intVal, 0, 0, afterInt)

@[expose] def memoryUnitMultiplier? : String → Option Nat
  | "B" => some 1
  | "KB" => some 1000
  | "MB" => some 1000000
  | "GB" => some 1000000000
  | "TB" => some 1000000000000
  | "KiB" => some 1024
  | "MiB" => some 1048576
  | "GiB" => some 1073741824
  | "TiB" => some 1099511627776
  | _ => none

@[expose] def parseMemoryBytes (raw : String) : Except AdmitError Nat :=
  let text := trimAsciiStr raw
  if text.isEmpty then
    .error (.invalidMemory "memory size must not be empty")
  else
    match parseDecimalPrefix text.toList with
    | none =>
      .error (.invalidMemory s!"malformed memory size '{raw}'")
    | some (intVal, fracVal, fracLen, rest) =>
      let unitStr := trimAsciiStr (String.ofList rest)
      match memoryUnitMultiplier? unitStr with
      | none =>
        .error (.invalidMemory s!"memory size '{raw}' requires unit B, KB, MB, GB, TB, KiB, MiB, GiB, or TiB")
      | some mult =>
        let bytes := ceilScaleDecimal intVal fracVal fracLen mult
        if bytes > maxUInt64Nat then
          .error (.invalidMemory s!"memory size '{raw}' exceeds 64-bit byte range")
        else
          .ok bytes

@[expose] def parseClaimMemoryBytes (raw : String) : Except AdmitError Nat :=
  match parseMemoryBytes raw with
  | .error e => .error e
  | .ok bytes =>
    if bytes == 0 then
      .error (.invalidMemory "claim memory bound must be greater than zero")
    else
      .ok bytes

@[expose] def formatMemoryBytes (bytes : Nat) : String :=
  let gibBytes : Nat := 1073741824
  let tenths := (bytes * 10 + (gibBytes / 2)) / gibBytes
  let whole := tenths / 10
  let frac := tenths % 10
  s!"{whole}.{frac} GiB ({bytes} bytes)"

@[expose] def durationUnitMs? : String → Option Nat
  | "ms" => some 1
  | "s" => some 1000
  | "m" => some 60000
  | "h" => some 3600000
  | _ => none

@[expose] def parseDurationComponents (raw : String) :
    Nat → List Char → Nat → Bool → Except AdmitError Nat
  | 0, _, _, _ => .error (.invalidDuration s!"duration '{raw}' is too complex")
  | _ + 1, [], acc, seenAny =>
    if !seenAny then
      .error (.invalidDuration s!"duration '{raw}' must not be empty")
    else if acc == 0 then
      .error (.invalidDuration s!"duration '{raw}' must be positive")
    else if acc > maxDurationMs then
      .error (.invalidDuration s!"duration '{raw}' exceeds maximum supported bound")
    else
      .ok acc
  | fuel + 1, cs, acc, _ =>
    match parseDecimalPrefix cs with
    | none =>
      .error (.invalidDuration s!"malformed duration '{raw}'")
    | some (intVal, fracVal, fracLen, afterNum) =>
      let unitCs := afterNum.takeWhile isAsciiLetterChar
      let rest := afterNum.dropWhile isAsciiLetterChar
      let unitStr := String.ofList unitCs
      match durationUnitMs? unitStr with
      | none =>
        .error (.invalidDuration s!"unsupported duration unit '{unitStr}' in '{raw}' (use ms, s, m, or h)")
      | some mult =>
        let partMs := ceilScaleDecimal intVal fracVal fracLen mult
        let nextAcc := acc + partMs
        if nextAcc > maxDurationMs then
          .error (.invalidDuration s!"duration '{raw}' exceeds maximum supported bound")
        else
          parseDurationComponents raw fuel rest nextAcc true

@[expose] def parseDurationMs (raw : String) : Except AdmitError Nat :=
  let text := trimAsciiStr raw
  if text.isEmpty then
    .error (.invalidDuration "duration must not be empty")
  else if text.startsWith "-" || text.startsWith "+" then
    .error (.invalidDuration s!"duration '{raw}' must be a positive unsigned duration")
  else
    parseDurationComponents raw (text.length + 1) text.toList 0 false

@[expose] def formatDurationMs (ms : Nat) : String :=
  if ms == 0 then
    "0ms"
  else if ms % 3600000 == 0 then
    s!"{ms / 3600000}h"
  else if ms % 60000 == 0 then
    s!"{ms / 60000}m"
  else if ms % 1000 == 0 then
    s!"{ms / 1000}s"
  else
    s!"{ms}ms"

@[expose] def parseLimitPolicy (raw : String) : Except AdmitError String :=
  let text := VandVCore.trimStr raw
  if text.isEmpty then
    .error (.invalidLimit "--limit must name what enforces the declared memory bound")
  else if text.utf8ByteSize > maxLimitBytes then
    .error (.invalidLimit s!"--limit exceeds {maxLimitBytes} bytes")
  else if VandVCore.hasForbiddenControl text false then
    .error (.invalidLimit "--limit must not contain control characters")
  else
    .ok text

@[expose] def sanitizeOwnerLabel (raw : String) : String :=
  let cleaned := String.ofList ((VandVCore.trimStr raw).toList.filter fun c => !VandVCore.isControlChar c)
  if cleaned.utf8ByteSize <= maxOwnerBytes then
    cleaned
  else
    String.ofList (cleaned.toList.take 120)

@[expose] def procMeminfoUnitMultiplier? : String → Option Nat
  | "B" => some 1
  | "kB" => some 1024
  | "KiB" => some 1024
  | "MB" => some 1048576
  | "MiB" => some 1048576
  | "GB" => some 1073741824
  | "GiB" => some 1073741824
  | _ => none

@[expose] def parseProcMeminfoBytes (content : String) : Except AdmitError Nat :=
  let lines := content.splitOn "\n"
  let memLines := lines.filter fun ln => (trimAsciiStr ln).startsWith "MemTotal:"
  match memLines with
  | [line] =>
    let rest := ((trimAsciiStr line).dropPrefix "MemTotal:").toString
    match splitAsciiWhitespace rest with
    | [numStr, unitStr] =>
      match parseStrictNat numStr with
      | none => .error (.physicalRamUnavailable s!"invalid MemTotal number '{numStr}' in /proc/meminfo")
      | some n =>
        if n == 0 then
          .error (.physicalRamUnavailable "/proc/meminfo reported 0 MemTotal")
        else
          match procMeminfoUnitMultiplier? unitStr with
          | none => .error (.physicalRamUnavailable s!"unsupported MemTotal unit '{unitStr}' in /proc/meminfo")
          | some mult =>
            let bytes := n * mult
            if bytes == 0 || bytes > maxUInt64Nat then
              .error (.physicalRamUnavailable "/proc/meminfo MemTotal byte count out of range")
            else
              .ok bytes
    | _ => .error (.physicalRamUnavailable "malformed MemTotal line in /proc/meminfo")
  | [] => .error (.physicalRamUnavailable "missing MemTotal line in /proc/meminfo")
  | _ => .error (.physicalRamUnavailable "duplicate MemTotal lines in /proc/meminfo")

@[expose] def parseSysctlMemsizeBytes (content : String) : Except AdmitError Nat :=
  let text := trimAsciiStr content
  match parseStrictNat text with
  | none => .error (.physicalRamUnavailable s!"invalid sysctl hw.memsize output '{text}'")
  | some n =>
    if n == 0 || n > maxUInt64Nat then
      .error (.physicalRamUnavailable "sysctl hw.memsize reported zero or out-of-range physical RAM")
    else
      .ok n

@[expose] def computeReserveBytes (physicalRamBytes : Nat) (policy : ReservePolicy) : Nat :=
  match policy with
  | .halfPhysical => physicalRamBytes / 2
  | .fixedBytes bytes => bytes

@[expose] def computeBudgetBytes (physicalRamBytes reserveBytes : Nat) : Nat :=
  if reserveBytes >= physicalRamBytes then 0 else physicalRamBytes - reserveBytes

@[expose] def MachineSettings.budgetBytes (s : MachineSettings) : Nat :=
  computeBudgetBytes s.physicalRamBytes s.reserveBytes

@[expose] def sumActiveClaims (claims : List ClaimRecord) : Nat × Nat :=
  claims.foldl
    (fun (accBytes, accUnreadable) c =>
      if c.readable && c.memoryBytes > 0 then
        (accBytes + c.memoryBytes, accUnreadable)
      else
        (accBytes, accUnreadable + 1))
    (0, 0)

@[expose] def countWaitersAhead
    (waiters : List WaiterRecord)
    (myWaiterFileName : Option String)
    (myQueuePos : Option Nat) : Nat :=
  (waiters.filter fun w =>
    let isSelf := match myWaiterFileName with
      | some nm => w.fileName == nm
      | none => false
    if isSelf then
      false
    else
      match myQueuePos with
      | none => true
      | some pos => w.queuePos < pos).length

@[expose] def decideAdmission
    (settings : MachineSettings)
    (requestedMemBytes : Nat)
    (requestedTimeoutMs : Option Nat)
    (activeClaims : List ClaimRecord)
    (activeWaiters : List WaiterRecord)
    (myWaiterFileName : Option String := none)
    (myQueuePos : Option Nat := none) : AdmissionDecision :=
  if settings.physicalRamBytes == 0 then
    .refuse (.invalidSettings "physical RAM must be greater than zero")
  else if settings.defaultTimeoutMs == 0 || settings.defaultTimeoutMs > maxDurationMs then
    .refuse (.invalidSettings "default timeout must be positive and within range")
  else if requestedMemBytes == 0 then
    .refuse (.invalidMemory "claim memory bound must be greater than zero")
  else
    let effectiveTimeoutRes : Except AdmitError Nat :=
      match requestedTimeoutMs with
      | none => .ok settings.defaultTimeoutMs
      | some t =>
        if t == 0 || t > maxDurationMs then
          .error (.invalidDuration "claim timeout must be positive and within range")
        else
          .ok t
    match effectiveTimeoutRes with
    | .error err => .refuse err
    | .ok effectiveTimeoutMs =>
      let budget := settings.budgetBytes
      if requestedMemBytes > budget then
        .refuse (.exceedsBudget requestedMemBytes budget settings.physicalRamBytes settings.reserveBytes)
      else
        let (admittedBytes, unreadableCount) := sumActiveClaims activeClaims
        if unreadableCount > 0 then
          .wait (.unreadableLiveClaims unreadableCount budget)
        else
          let ahead := countWaitersAhead activeWaiters myWaiterFileName myQueuePos
          if ahead > 0 then
            .wait (.queuedBehind ahead admittedBytes activeClaims.length budget)
          else if admittedBytes > budget || requestedMemBytes > budget - admittedBytes then
            .wait (.insufficientBudget requestedMemBytes admittedBytes activeClaims.length budget)
          else
            .admit effectiveTimeoutMs

@[expose] def WaitReason.format : WaitReason → String
  | .unreadableLiveClaims cnt budget =>
    s!"waiting for memory: {cnt} live claim(s) have unreadable records (counted as full budget {formatMemoryBytes budget})"
  | .queuedBehind ahead admitted cnt budget =>
    s!"waiting for memory: {ahead} earlier waiter(s) queued first ({formatMemoryBytes admitted} of {formatMemoryBytes budget} admitted across {cnt} claim(s))"
  | .insufficientBudget req admitted cnt budget =>
    s!"waiting for memory: needs {formatMemoryBytes req}; {formatMemoryBytes admitted} of {formatMemoryBytes budget} admitted across {cnt} claim(s)"

@[expose] def AdmitError.format : AdmitError → String
  | .invalidMemory detail => s!"admit: invalid memory bound: {detail}"
  | .invalidDuration detail => s!"admit: invalid duration: {detail}"
  | .invalidLimit detail => s!"admit: invalid limit policy: {detail}"
  | .invalidArgs detail => s!"admit: {detail}"
  | .invalidPath detail => s!"admit: invalid path: {detail}"
  | .invalidCommand detail => s!"admit: invalid command: {detail}"
  | .commandNotFound exe => s!"admit: command not found: {exe}"
  | .commandNotExecutable exe => s!"admit: command not executable: {exe}"
  | .physicalRamUnavailable detail => s!"admit: cannot determine physical RAM: {detail}"
  | .invalidSettings detail => s!"admit: invalid machine settings: {detail}"
  | .exceedsBudget req budget phys reserve =>
    s!"admit: claim {formatMemoryBytes req} exceeds budget {formatMemoryBytes budget} (physical {formatMemoryBytes phys} minus reserve {formatMemoryBytes reserve})"
  | .timedOut timeoutMs phase =>
    s!"admit: {phase} exceeded timeout {formatDurationMs timeoutMs}"
  | .posixError op err => s!"admit: {op} failed ({reprStr err})"
  | .ioError op detail => s!"admit: {op} failed: {detail}"

instance : ToString AdmitError where
  toString := AdmitError.format

@[expose] def stripTrailingSlashes (path : String) : String :=
  if path.isEmpty then
    ""
  else
    let rev := path.toList.reverse.dropWhile (· == '/')
    if rev.isEmpty then "/" else String.ofList rev.reverse

@[expose] def hasDotPathSegment (path : String) : Bool :=
  (path.splitOn "/").any fun seg => seg == "." || seg == ".."

@[expose] def validateVandVHome (vandvHome : String) : Except AdmitError String :=
  if vandvHome.isEmpty || vandvHome.toList.contains (Char.ofNat 0) then
    .error (.invalidPath "VANDV_HOME must be non-empty without NUL bytes")
  else if hasDotPathSegment vandvHome then
    .error (.invalidPath "VANDV_HOME must not contain '.' or '..' path segments")
  else
    let norm := stripTrailingSlashes vandvHome
    if norm == "/" || norm.isEmpty then
      .error (.invalidPath "VANDV_HOME must not be '/'")
    else
      .ok norm

@[expose] def admitDirPath (vandvHome : String) : String :=
  let norm := stripTrailingSlashes vandvHome
  if norm == "/" then "/" ++ admissionDirName else norm ++ "/" ++ admissionDirName

@[expose] def coordinatorLockPath (vandvHome : String) : String :=
  admitDirPath vandvHome ++ "/" ++ coordinatorLockName

@[expose] def padLeftZeros (width : Nat) (n : Nat) : String :=
  let s := toString n
  if s.length >= width then s
  else String.ofList (List.replicate (width - s.length) '0') ++ s

@[expose] def formatEntryFileName (kind : EntryKind) (number pid seq : Nat) : String :=
  let prefixChar := match kind with | .claim => "c" | .waiter => "w"
  s!"{prefixChar}-{padLeftZeros 20 number}-{pid}-{seq}.json"

@[expose] def parseEntryFileName (name : String) : Option (EntryKind × Nat) :=
  if name.isEmpty || name.toList.contains '/' || name.toList.contains '\\' ||
     !name.endsWith ".json" then
    none
  else
    let stem := String.ofList (name.toList.take (name.length - 5))
    match stem.splitOn "-" with
    | [kindStr, numStr, pidStr, seqStr] =>
      let kindOpt : Option EntryKind :=
        match kindStr with
        | "c" => some .claim
        | "w" => some .waiter
        | _ => none
      match kindOpt with
      | none => none
      | some kind =>
        if numStr.length != 20 || pidStr.isEmpty || seqStr.isEmpty ||
           !numStr.toList.all isAsciiDigitChar ||
           !pidStr.toList.all isAsciiDigitChar ||
           !seqStr.toList.all isAsciiAlphaNumChar then
          none
        else
          match parseStrictNat numStr with
          | none => none
          | some num => some (kind, num)
    | _ => none

def encodeRecordJson
    (memoryBytes : Nat)
    (limit : String)
    (timeoutMs : Nat)
    (owner : String)
    (worktree : String)
    (pid : Nat)
    (createdAtMs : Nat) : String :=
  VandVCore.renderJson <|
    .obj
      [ ("memory_bytes", .ofNat memoryBytes),
        ("limit", .str limit),
        ("timeout_ms", .ofNat timeoutMs),
        ("owner", .str owner),
        ("worktree", .str worktree),
        ("pid", .ofNat pid),
        ("created_at_ms", .ofNat createdAtMs) ]

structure ParsedEntryFields where
  memoryBytes : Nat
  limit : String
  timeoutMs : Nat
  owner : String
  worktree : String
  pid : Nat
  createdAtMs : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

def parseRecordJsonFields (raw : String) : Option ParsedEntryFields :=
  match VandVCore.parseJson raw with
  | .error _ => none
  | .ok v =>
    match v.getField? "memory_bytes" >>= VandVCore.JsonValue.asNat?,
          v.getField? "limit" >>= VandVCore.JsonValue.asString?,
          v.getField? "timeout_ms" >>= VandVCore.JsonValue.asNat?,
          v.getField? "owner" >>= VandVCore.JsonValue.asString?,
          v.getField? "worktree" >>= VandVCore.JsonValue.asString?,
          v.getField? "pid" >>= VandVCore.JsonValue.asNat?,
          v.getField? "created_at_ms" >>= VandVCore.JsonValue.asNat? with
    | some mem, some lim, some tms, some own, some wt, some pid, some atMs =>
      if mem > 0 && tms > 0 && (parseLimitPolicy lim).isOk then
        some
          { memoryBytes := mem
            limit := lim
            timeoutMs := tms
            owner := own
            worktree := wt
            pid := pid
            createdAtMs := atMs }
      else
        none
    | _, _, _, _, _, _, _ => none

def unreadableClaimRecord (fileName : String) : ClaimRecord :=
  { fileName
    memoryBytes := 0
    limit := ""
    timeoutMs := 0
    owner := ""
    worktree := ""
    pid := 0
    createdAtMs := 0
    readable := false }

def unreadableWaiterRecord (fileName : String) (queuePos : Nat) : WaiterRecord :=
  { fileName
    queuePos
    memoryBytes := 0
    limit := ""
    timeoutMs := 0
    owner := ""
    worktree := ""
    pid := 0
    createdAtMs := 0
    readable := false }

def decodeClaimRecord (fileName : String) (raw : String) : ClaimRecord :=
  match parseRecordJsonFields raw with
  | none => unreadableClaimRecord fileName
  | some f =>
    { fileName
      memoryBytes := f.memoryBytes
      limit := f.limit
      timeoutMs := f.timeoutMs
      owner := f.owner
      worktree := f.worktree
      pid := f.pid
      createdAtMs := f.createdAtMs
      readable := true }

def decodeWaiterRecord (fileName : String) (queuePos : Nat) (raw : String) : WaiterRecord :=
  match parseRecordJsonFields raw with
  | none => unreadableWaiterRecord fileName queuePos
  | some f =>
    { fileName
      queuePos
      memoryBytes := f.memoryBytes
      limit := f.limit
      timeoutMs := f.timeoutMs
      owner := f.owner
      worktree := f.worktree
      pid := f.pid
      createdAtMs := f.createdAtMs
      readable := true }

private def claimRecordToJson (c : ClaimRecord) : VandVCore.JsonValue :=
  .obj
    [ ("name", .str c.fileName),
      ("memory_bytes", .ofNat c.memoryBytes),
      ("limit", .str c.limit),
      ("timeout_ms", .ofNat c.timeoutMs),
      ("owner", .str c.owner),
      ("worktree", .str c.worktree),
      ("pid", .ofNat c.pid),
      ("created_at_ms", .ofNat c.createdAtMs),
      ("readable", .bool c.readable) ]

private def waiterRecordToJson (w : WaiterRecord) : VandVCore.JsonValue :=
  .obj
    [ ("name", .str w.fileName),
      ("queue_pos", .ofNat w.queuePos),
      ("memory_bytes", .ofNat w.memoryBytes),
      ("limit", .str w.limit),
      ("timeout_ms", .ofNat w.timeoutMs),
      ("owner", .str w.owner),
      ("worktree", .str w.worktree),
      ("pid", .ofNat w.pid),
      ("created_at_ms", .ofNat w.createdAtMs),
      ("readable", .bool w.readable) ]

def renderAdmitStatusJson (status : AdmitStatus) : String :=
  VandVCore.renderJson <|
    .obj
      [ ("budget_bytes", .ofNat status.budgetBytes),
        ("physical_ram_bytes", .ofNat status.physicalRamBytes),
        ("reserve_bytes", .ofNat status.reserveBytes),
        ("default_timeout_ms", .ofNat status.defaultTimeoutMs),
        ("default_timeout", .str (formatDurationMs status.defaultTimeoutMs)),
        ("admitted_count", .ofNat status.admitted.length),
        ("admitted_bytes", .ofNat status.admittedBytes),
        ("unreadable_claims", .ofNat status.unreadableClaims),
        ("waiting_count", .ofNat status.waiting.length),
        ("admitted", .arr (status.admitted.map claimRecordToJson)),
        ("waiting", .arr (status.waiting.map waiterRecordToJson)) ]

def renderClaimLine (c : ClaimRecord) : String :=
  if !c.readable then
    s!"  {c.fileName}: unreadable record (counted as full budget)"
  else
    let label := if c.owner.isEmpty then c.fileName else c.owner
    s!"  {label}: {formatMemoryBytes c.memoryBytes}, limit {c.limit}, timeout {formatDurationMs c.timeoutMs}, pid {c.pid}"

def renderWaiterLine (w : WaiterRecord) : String :=
  if !w.readable then
    s!"  {w.fileName}: pos {w.queuePos}, unreadable record"
  else
    let label := if w.owner.isEmpty then w.fileName else w.owner
    s!"  {label}: pos {w.queuePos}, {formatMemoryBytes w.memoryBytes}, limit {w.limit}, timeout {formatDurationMs w.timeoutMs}, pid {w.pid}"

def renderAdmitStatusText (status : AdmitStatus) : String :=
  let headerLines : List String :=
    [ s!"budget: {formatMemoryBytes status.budgetBytes}",
      s!"physical_ram: {formatMemoryBytes status.physicalRamBytes}",
      s!"reserve: {formatMemoryBytes status.reserveBytes}",
      s!"default_timeout: {formatDurationMs status.defaultTimeoutMs}",
      s!"admitted: {status.admitted.length} ({formatMemoryBytes status.admittedBytes})" ]
  let claimLines := status.admitted.map renderClaimLine
  let waitingHeader := [s!"waiting: {status.waiting.length}"]
  let waiterLines := status.waiting.map renderWaiterLine
  String.intercalate "\n" (headerLines ++ claimLines ++ waitingHeader ++ waiterLines)

@[expose] def normalizeStepName (name : String) : String :=
  (VandVCore.trimStr name).toLower

@[expose] def matchHeavyStep
    (hints : VandVCore.ShellResourceHints)
    (stepName : String) : Option VandVCore.HeavyStepSpec :=
  let norm := normalizeStepName stepName
  if norm.isEmpty then
    none
  else
    hints.heavySteps.find? fun spec => normalizeStepName spec.stepName == norm

@[expose] def heavyStepRequest
    (spec : VandVCore.HeavyStepSpec)
    (timeoutMs : Option Nat := none)
    (owner : String := "")
    (worktree : String := "") : Except AdmitError AdmitRequest :=
  let ⟨stepName, estimatedMemMiB, limit?, specTimeoutMs?⟩ := spec
  let normStep := normalizeStepName stepName
  if normStep.isEmpty then
    .error (.invalidArgs "heavy step name must not be empty")
  else if estimatedMemMiB == 0 then
    .error (.invalidMemory s!"heavy step '{stepName}' estimatedMemMiB must be greater than zero")
  else
    let memBytes := estimatedMemMiB * 1048576
    if memBytes > maxUInt64Nat then
      .error (.invalidMemory s!"heavy step '{stepName}' memory exceeds 64-bit byte range")
    else
      let limRes : Except AdmitError String :=
        match limit? with
        | some rawLim => parseLimitPolicy rawLim
        | none => .ok s!"heavy_step:{normStep} ({estimatedMemMiB}MiB)"
      match limRes with
      | .error e => .error e
      | .ok lim =>
        let own := if owner.isEmpty then s!"heavy_step:{normStep}" else owner
        let specTimeoutOk : Except AdmitError Unit :=
          match specTimeoutMs? with
          | none => .ok ()
          | some st =>
            if st == 0 || st > maxDurationMs then
              .error (.invalidDuration s!"heavy step '{stepName}' timeout must be positive and within range")
            else
              .ok ()
        match specTimeoutOk with
        | .error e => .error e
        | .ok () =>
          let effTimeoutMs? := timeoutMs.orElse (fun _ => specTimeoutMs?)
          match effTimeoutMs? with
          | some t =>
            if t == 0 || t > maxDurationMs then
              .error (.invalidDuration "heavy step timeout must be positive and within range")
            else
              .ok
                { memoryBytes := memBytes
                  limit := lim
                  timeoutMs := some t
                  waitTimeoutMs := none
                  owner := own
                  worktree := worktree }
          | none =>
            .ok
              { memoryBytes := memBytes
                limit := lim
                timeoutMs := none
                waitTimeoutMs := none
                owner := own
                worktree := worktree }

structure ParsedCliFlags where
  isStatus : Bool := false
  isJson : Bool := false
  memoryRaw : Option String := none
  limitRaw : Option String := none
  timeoutRaw : Option String := none
  cmdArgs : List String := []
  deriving @[expose] DecidableEq, @[expose] Repr

def parseAdmitFlagsLoop : List String → ParsedCliFlags → Except AdmitError ParsedCliFlags
  | [], st => .ok st
  | "--" :: rest, st =>
    .ok { st with cmdArgs := rest }
  | "status" :: rest, st =>
    if st.isStatus then
      .error (.invalidArgs "duplicate status subcommand")
    else if st.memoryRaw.isSome || st.limitRaw.isSome || st.timeoutRaw.isSome then
      .error (.invalidArgs "admit status cannot be combined with --memory, --limit, or --timeout")
    else
      parseAdmitFlagsLoop rest { st with isStatus := true }
  | "--json" :: rest, st =>
    if st.isJson then
      .error (.invalidArgs "duplicate --json flag")
    else
      parseAdmitFlagsLoop rest { st with isJson := true }
  | "--memory" :: val :: rest, st =>
    if st.memoryRaw.isSome then
      .error (.invalidArgs "duplicate --memory flag")
    else
      parseAdmitFlagsLoop rest { st with memoryRaw := some val }
  | ["--memory"], _ =>
    .error (.invalidArgs "--memory requires a value")
  | "--limit" :: val :: rest, st =>
    if st.limitRaw.isSome then
      .error (.invalidArgs "duplicate --limit flag")
    else
      parseAdmitFlagsLoop rest { st with limitRaw := some val }
  | ["--limit"], _ =>
    .error (.invalidArgs "--limit requires a value")
  | "--timeout" :: val :: rest, st =>
    if st.timeoutRaw.isSome then
      .error (.invalidArgs "duplicate --timeout flag")
    else
      parseAdmitFlagsLoop rest { st with timeoutRaw := some val }
  | ["--timeout"], _ =>
    .error (.invalidArgs "--timeout requires a value")
  | arg :: rest, st =>
    if arg.startsWith "--memory=" then
      if st.memoryRaw.isSome then
        .error (.invalidArgs "duplicate --memory flag")
      else
        parseAdmitFlagsLoop rest { st with memoryRaw := some (arg.dropPrefix "--memory=").toString }
    else if arg.startsWith "--limit=" then
      if st.limitRaw.isSome then
        .error (.invalidArgs "duplicate --limit flag")
      else
        parseAdmitFlagsLoop rest { st with limitRaw := some (arg.dropPrefix "--limit=").toString }
    else if arg.startsWith "--timeout=" then
      if st.timeoutRaw.isSome then
        .error (.invalidArgs "duplicate --timeout flag")
      else
        parseAdmitFlagsLoop rest { st with timeoutRaw := some (arg.dropPrefix "--timeout=").toString }
    else
      .error (.invalidArgs s!"unexpected argument '{arg}' before '--'")

def parseAdmitArgs (args : List String) : Except AdmitError AdmitCliAction := do
  let st ← parseAdmitFlagsLoop args {}
  if st.isStatus then
    if st.memoryRaw.isSome || st.limitRaw.isSome || st.timeoutRaw.isSome then
      .error (.invalidArgs "admit status cannot be combined with --memory, --limit, or --timeout")
    else if !st.cmdArgs.isEmpty then
      .error (.invalidArgs "admit status takes no command")
    else
      .ok (.status st.isJson)
  else if st.isJson then
    .error (.invalidArgs "--json is only valid with 'admit status'")
  else
    let memRaw ← match st.memoryRaw with
      | some v => .ok v
      | none => .error (.invalidArgs "--memory is required")
    let limRaw ← match st.limitRaw with
      | some v => .ok v
      | none => .error (.invalidArgs "--limit is required")
    let memBytes ← parseClaimMemoryBytes memRaw
    let limPolicy ← parseLimitPolicy limRaw
    let timeoutMs? ← match st.timeoutRaw with
      | none => .ok none
      | some raw =>
        let ms ← parseDurationMs raw
        .ok (some ms)
    match st.cmdArgs with
    | [] => .error (.invalidArgs "admit requires a command after '--'")
    | exe :: rest =>
      if exe.isEmpty || exe.toList.contains (Char.ofNat 0) then
        .error (.invalidCommand "command executable must be non-empty without NUL bytes")
      else
        .ok (.run memBytes limPolicy timeoutMs? exe rest.toArray)

@[expose] def admitExitCode (res : Except AdmitError AdmitRunResult) : UInt32 :=
  match res with
  | .error (.timedOut _ _) => exitCodeTimedOut
  | .error (.commandNotFound _) => exitCodeNotFound
  | .error (.commandNotExecutable _) => exitCodeCannotRun
  | .error _ => exitCodeRefused
  | .ok r =>
    if r.proc.timedOut then
      exitCodeTimedOut
    else if r.proc.exitCode >= 0 then
      r.proc.exitCode.toUInt32
    else
      exitCodeRefused

@[expose] def extractPathFromEnv (env : Array String) : Option String :=
  env.foldl
    (fun acc entry =>
      if entry.startsWith "PATH=" then
        some (entry.dropPrefix "PATH=").toString
      else
        acc)
    none

@[expose] def clampSleepMs (ms : Nat) : UInt32 :=
  (min (if ms == 0 then 1 else ms) 0xFFFFFFFF).toUInt32

private def allocSysctlCaptureDir (baseRoot : String) :
    IO (Except AdmitError (String × Posix.StatInfo)) := do
  let pid ← Posix.getPid
  let cleanRoot := stripTrailingSlashes baseRoot
  let rec attempt : Nat → IO (Except AdmitError (String × Posix.StatInfo))
    | 0 => pure (.error (.physicalRamUnavailable s!"failed to allocate temp capture dir under {cleanRoot}"))
    | fuel + 1 => do
      let ns ← IO.monoNanosNow
      let rnd ← IO.rand 0 0xFFFFFFFF
      let cand := s!"{cleanRoot}/vandv-ram-{pid}-{ns}-{rnd}"
      match ← Posix.mkdir0700 cand false with
      | .ok () =>
        match ← Posix.lstatPath cand with
        | .ok st =>
          if st.kind == .dir && st.mode == 0o700 then
            return .ok (cand, st)
          else
            return .error (.physicalRamUnavailable s!"temp capture dir {cand} failed 0700 check")
        | .error e => return .error (.physicalRamUnavailable s!"lstat temp dir failed: {reprStr e}")
      | .error (.osError _) => attempt fuel
      | .error e => return .error (.physicalRamUnavailable s!"mkdir0700 temp dir failed: {reprStr e}")
  attempt 16

private def cleanupSysctlCaptureDir (dir : String) (expectedStat : Posix.StatInfo) : IO Unit := do
  match ← Posix.lstatPath dir with
  | .ok st =>
    if st.kind == .dir && st.dev == expectedStat.dev && st.ino == expectedStat.ino then
      try
        IO.FS.removeDirAll (System.FilePath.mk dir)
      catch _ =>
        pure ()
  | .error _ => pure ()

def detectHostPhysicalRamBytes : IO (Except AdmitError Nat) := do
  if System.Platform.isOSX then
    let sysctlBin ←
      if ← (System.FilePath.mk "/usr/sbin/sysctl").pathExists then
        pure "/usr/sbin/sysctl"
      else if ← (System.FilePath.mk "/sbin/sysctl").pathExists then
        pure "/sbin/sysctl"
      else
        pure "/usr/sbin/sysctl"
    let tmpBase :=
      match ← IO.getEnv "TMPDIR" with
      | some t =>
        let trimmed := trimAsciiStr t
        if trimmed.isEmpty then "/tmp" else trimmed
      | none => "/tmp"
    match ← allocSysctlCaptureDir tmpBase with
    | .error err => return .error err
    | .ok (tmpDir, dirStat) =>
      let outPath := tmpDir ++ "/sysctl.out"
      try
        match ← Posix.openFile0600 outPath true true with
        | .error err => return .error (.physicalRamUnavailable s!"open sysctl capture file failed: {reprStr err}")
        | .ok outFd =>
          let runRes ← Posix.runPgid sysctlBin #["-n", "hw.memsize"] false
            #["PATH=/usr/sbin:/sbin:/usr/bin:/bin"] "" (some outFd) none 5000 1000
          let _ ← Posix.closeFd outFd
          match runRes with
          | .error err => return .error (.physicalRamUnavailable s!"failed invoking sysctl -n hw.memsize: {reprStr err}")
          | .ok procRes =>
            if procRes.timedOut then
              return .error (.physicalRamUnavailable "sysctl -n hw.memsize timed out")
            if procRes.exitCode != 0 then
              return .error (.physicalRamUnavailable s!"sysctl -n hw.memsize exited with status {procRes.exitCode}")
            let outRes : Except AdmitError String ←
              try
                let outText ← IO.FS.readFile (System.FilePath.mk outPath)
                pure (.ok outText)
              catch e =>
                pure (.error (.physicalRamUnavailable s!"failed reading sysctl output: {e}"))
            match outRes with
            | .ok outText => return parseSysctlMemsizeBytes outText
            | .error err => return .error err
      finally
        cleanupSysctlCaptureDir tmpDir dirStat
  else if System.Platform.isWindows then
    return .error (.physicalRamUnavailable "unsupported operating system for physical RAM detection")
  else
    try
      let content ← IO.FS.readFile (System.FilePath.mk "/proc/meminfo")
      return parseProcMeminfoBytes content
    catch e =>
      return .error (.physicalRamUnavailable s!"failed reading /proc/meminfo: {e}")

def resolveVandVHome : IO (Except AdmitError String) := do
  match ← IO.getEnv "VANDV_HOME" with
  | some raw =>
    let trimmed := trimAsciiStr raw
    if !trimmed.isEmpty then
      return validateVandVHome trimmed
  | none => pure ()
  match ← IO.getEnv "HOME" with
  | some home =>
    let trimmed := trimAsciiStr home
    if trimmed.isEmpty then
      return .error (.invalidPath "VANDV_HOME and HOME are empty")
    else
      match validateVandVHome trimmed with
      | .error e => return .error e
      | .ok cleanHome => return validateVandVHome (cleanHome ++ "/.vandv")
  | none =>
    return .error (.invalidPath "VANDV_HOME and HOME are unset")

def resolveMachineSettings (cfg : AdmitConfig) : IO (Except AdmitError MachineSettings) := do
  if cfg.defaultTimeoutMs == 0 || cfg.defaultTimeoutMs > maxDurationMs then
    return .error (.invalidSettings "default timeout must be positive and within range")
  let physRes : Except AdmitError Nat ←
    match cfg.physicalRamOverrideBytes with
    | some n =>
      if n == 0 || n > maxUInt64Nat then
        pure (.error (.invalidSettings "physical RAM override must be positive and within 64-bit range"))
      else
        pure (.ok n)
    | none => detectHostPhysicalRamBytes
  match physRes with
  | .error e => return .error e
  | .ok phys =>
    let reserveBytes := computeReserveBytes phys cfg.reservePolicy
    return .ok
      { physicalRamBytes := phys
        reserveBytes := reserveBytes
        defaultTimeoutMs := cfg.defaultTimeoutMs }

def collectMissingDirs (cur : String) (acc : List String) : Nat → IO (Except AdmitError (List String))
  | 0 => pure (.error (.invalidPath s!"directory nesting depth exceeded for '{cur}'"))
  | fuel + 1 => do
    match ← Posix.lstatPath cur with
    | .ok st =>
      if st.kind == .symlink then
        if acc.isEmpty then
          return .error (.posixError s!"lstat {cur}" .symlinkRefused)
        else
          let targetIsDir ←
            try
              (System.FilePath.mk cur).isDir
            catch _ =>
              pure false
          if targetIsDir then
            return .ok acc
          else
            return .error (.posixError s!"lstat {cur}" .symlinkRefused)
      else if st.kind != .dir then
        return .error (.posixError s!"lstat {cur}" .modeMismatch)
      else
        return .ok acc
    | .error .notFound =>
      let parent := Posix.parentDirOf cur
      if parent.isEmpty || parent == cur then
        return .error (.invalidPath s!"no existing ancestor directory for '{cur}'")
      else
        collectMissingDirs parent (cur :: acc) fuel
    | .error e =>
      return .error (.posixError s!"lstat {cur}" e)

def createDirs0700 : List String → IO (Except AdmitError Unit)
  | [] => pure (.ok ())
  | d :: rest => do
    match ← Posix.mkdir0700 d true with
    | .error e => return .error (.posixError s!"mkdir0700 {d}" e)
    | .ok () => createDirs0700 rest

def ensureAdmissionDir (vandvHome : String) : IO (Except AdmitError String) := do
  match validateVandVHome vandvHome with
  | .error e => return .error e
  | .ok home =>
    let admDir := admitDirPath home
    match ← collectMissingDirs home [] 64 with
    | .error e => return .error e
    | .ok missing =>
      match ← createDirs0700 missing with
      | .error e => return .error e
      | .ok () =>
        match ← Posix.mkdir0700 home true with
        | .error e => return .error (.posixError s!"mkdir0700 {home}" e)
        | .ok () =>
          match ← Posix.mkdir0700 admDir true with
          | .error e => return .error (.posixError s!"mkdir0700 {admDir}" e)
          | .ok () =>
            match ← Posix.resolveConfined home admDir with
            | .error e => return .error (.posixError s!"resolveConfined {admDir}" e)
            | .ok resolvedAdm =>
              match ← Posix.checkLocalFs resolvedAdm with
              | .error e => return .error (.posixError s!"checkLocalFs {resolvedAdm}" e)
              | .ok () => return .ok resolvedAdm

def flockBoundedLoop
    (fd : Posix.Fd)
    (mode : Posix.FlockMode)
    (deadlineMs : Nat)
    (maxWaitMs : Nat)
    (phase : String) : Nat → IO (Except AdmitError Unit)
  | 0 => pure (.error (.timedOut maxWaitMs phase))
  | fuel + 1 => do
    match ← Posix.flockFd fd mode true with
    | .ok () => return .ok ()
    | .error .wouldBlock =>
      let nowMs ← IO.monoMsNow
      if nowMs >= deadlineMs then
        return .error (.timedOut maxWaitMs phase)
      else
        let rem := deadlineMs - nowMs
        let step := if rem < 10 then rem else 10
        IO.sleep (clampSleepMs step)
        flockBoundedLoop fd mode deadlineMs maxWaitMs phase fuel
    | .error e => return .error (.posixError s!"flock {phase}" e)

def verifyRegularFileBeforeOpen (path : String) (allowMissing : Bool) :
    IO (Except AdmitError Bool) := do
  match ← Posix.lstatPath path with
  | .error .notFound =>
    if allowMissing then
      return .ok false
    else
      return .error (.posixError s!"lstat {path}" .notFound)
  | .error e =>
    return .error (.posixError s!"lstat {path}" e)
  | .ok st =>
    if st.kind == .symlink then
      return .error (.posixError s!"lstat {path}" .symlinkRefused)
    else if st.kind != .file then
      return .error (.posixError s!"lstat {path}" .modeMismatch)
    else
      return .ok true

def acquireCoordinatorLock
    (admDir : String)
    (lockPath : String)
    (mode : Posix.FlockMode)
    (create : Bool)
    (maxWaitMs : Nat) : IO (Except AdmitError (Option Posix.Fd)) := do
  match ← verifyRegularFileBeforeOpen lockPath true with
  | .error e => return .error e
  | .ok existsAsFile =>
    if !create && !existsAsFile then
      return .ok none
    let openRes ←
      if create then
        Posix.openFile0600 lockPath false false
      else
        Posix.openReadOnlyNoFollow lockPath
    match openRes with
    | .error .notFound =>
      if create then
        return .error (.posixError s!"open {lockPath}" .notFound)
      else
        return .ok none
    | .error e =>
      return .error (.posixError s!"open {lockPath}" e)
    | .ok fd =>
      match ← Posix.resolveConfined admDir lockPath with
      | .error e =>
        let _ ← Posix.closeFd fd
        return .error (.posixError s!"resolveConfined {lockPath}" e)
      | .ok resolvedLock =>
        match ← verifyRegularFileBeforeOpen resolvedLock false with
        | .error e =>
          let _ ← Posix.closeFd fd
          return .error e
        | .ok _ =>
          match ← Posix.verifyFdInode fd resolvedLock with
          | .error e =>
            let _ ← Posix.closeFd fd
            return .error (.posixError s!"verifyFdInode {resolvedLock}" e)
          | .ok () =>
            let nowMs ← IO.monoMsNow
            let waitMs := if maxWaitMs == 0 then 1 else maxWaitMs
            let deadlineMs := nowMs + waitMs
            let fuel := waitMs + 32
            match ← flockBoundedLoop fd mode deadlineMs waitMs "coordinator lock" fuel with
            | .error e =>
              let _ ← Posix.closeFd fd
              return .error e
            | .ok () =>
              match ← verifyRegularFileBeforeOpen resolvedLock false with
              | .error e =>
                let _ ← Posix.closeFd fd
                return .error e
              | .ok _ =>
                match ← Posix.verifyFdInode fd resolvedLock with
                | .error e =>
                  let _ ← Posix.closeFd fd
                  return .error (.posixError s!"verifyFdInode {resolvedLock}" e)
                | .ok () =>
                  return .ok (some fd)

def safeRemoveFile (path : String) : IO Unit := do
  try
    IO.FS.removeFile (System.FilePath.mk path)
  catch _ =>
    pure ()

def safeReadFile? (path : String) : IO (Option String) := do
  try
    let content ← IO.FS.readFile (System.FilePath.mk path)
    return some content
  catch _ =>
    return none

def probeOneEntry
    (admDir : String)
    (fileName : String)
    (kind : EntryKind)
    (num : Nat)
    (sweepStale : Bool) : IO (Except AdmitError (Option (Sum ClaimRecord WaiterRecord))) := do
  let rawPath := admDir ++ "/" ++ fileName
  match ← verifyRegularFileBeforeOpen rawPath true with
  | .error e => return .error e
  | .ok false => return .ok none
  | .ok true =>
    match ← Posix.resolveConfined admDir rawPath with
    | .error .notFound => return .ok none
    | .error e => return .error (.posixError s!"resolveConfined {rawPath}" e)
    | .ok resolved =>
      match ← verifyRegularFileBeforeOpen resolved true with
      | .error e => return .error e
      | .ok false => return .ok none
      | .ok true =>
        match ← Posix.openReadOnlyNoFollow resolved with
        | .error .notFound => return .ok none
        | .error e => return .error (.posixError s!"openReadOnlyNoFollow {resolved}" e)
        | .ok fd =>
          try
            match ← Posix.lstatPath resolved with
            | .error .notFound => return .ok none
            | .error e => return .error (.posixError s!"lstat {resolved}" e)
            | .ok st =>
              if st.kind == .symlink then
                return .error (.posixError s!"lstat {resolved}" .symlinkRefused)
              else if st.kind != .file then
                return .error (.posixError s!"lstat {resolved}" .modeMismatch)
              else
                match ← Posix.verifyFdInode fd resolved with
                | .error .notFound => return .ok none
                | .error e => return .error (.posixError s!"verifyFdInode {resolved}" e)
                | .ok () =>
                  let probeMode := if sweepStale then Posix.FlockMode.exclusive else Posix.FlockMode.shared
                  match ← Posix.flockFd fd probeMode true with
                  | .ok () =>
                    if sweepStale then
                      match ← Posix.verifyFdInode fd resolved with
                      | .ok () => safeRemoveFile resolved
                      | .error _ => pure ()
                    return .ok none
                  | .error .wouldBlock =>
                    let recOpt : Option String ←
                      if st.size <= maxRecordBytes then
                        match ← safeReadFile? resolved with
                        | some raw =>
                          match ← Posix.verifyFdInode fd resolved with
                          | .ok () => pure (some raw)
                          | .error _ => pure none
                        | none => pure none
                      else
                        pure none
                    match kind with
                    | .claim =>
                      let recItem :=
                        match recOpt with
                        | some raw => decodeClaimRecord fileName raw
                        | none => unreadableClaimRecord fileName
                      return .ok (some (.inl recItem))
                    | .waiter =>
                      let recItem :=
                        match recOpt with
                        | some raw => decodeWaiterRecord fileName num raw
                        | none => unreadableWaiterRecord fileName num
                      return .ok (some (.inr recItem))
                  | .error e =>
                    return .error (.posixError s!"flock probe {resolved}" e)
          finally
            let _ ← Posix.closeFd fd

def scanEntriesLoop
    (admDir : String)
    (sweepStale : Bool)
    (claims : List ClaimRecord)
    (waiters : List WaiterRecord) :
    List String → IO (Except AdmitError (List ClaimRecord × List WaiterRecord))
  | [] =>
    let sortedClaims := claims.mergeSort fun a b => a.fileName <= b.fileName
    let sortedWaiters := waiters.mergeSort fun a b =>
      if a.queuePos != b.queuePos then a.queuePos <= b.queuePos else a.fileName <= b.fileName
    pure (.ok (sortedClaims, sortedWaiters))
  | fileName :: rest => do
    match parseEntryFileName fileName with
    | none => scanEntriesLoop admDir sweepStale claims waiters rest
    | some (kind, num) =>
      match ← probeOneEntry admDir fileName kind num sweepStale with
      | .error e => return .error e
      | .ok none => scanEntriesLoop admDir sweepStale claims waiters rest
      | .ok (some (.inl c)) => scanEntriesLoop admDir sweepStale (c :: claims) waiters rest
      | .ok (some (.inr w)) => scanEntriesLoop admDir sweepStale claims (w :: waiters) rest

def scanAdmissionEntries
    (admDir : String)
    (sweepStale : Bool) : IO (Except AdmitError (List ClaimRecord × List WaiterRecord)) := do
  let namesRes : Except AdmitError (List String) ←
    try
      let entries ← (System.FilePath.mk admDir).readDir
      let names := (entries.toList.map fun e => e.fileName).mergeSort (· <= ·)
      pure (.ok names)
    catch e =>
      pure (.error (.ioError s!"readDir {admDir}" (toString e)))
  match namesRes with
  | .error e => return .error e
  | .ok names => scanEntriesLoop admDir sweepStale [] [] names

def createEntryFileLoop
    (admDir : String)
    (kind : EntryKind)
    (number : Nat)
    (pid : Nat)
    (payload : String)
    (attempt : Nat) : Nat → IO (Except AdmitError (String × String × Posix.Fd))
  | 0 => pure (.error (.ioError "createEntryFile" "exhausted unique entry filename attempts"))
  | fuel + 1 => do
    let fileName := formatEntryFileName kind number pid attempt
    let rawPath := admDir ++ "/" ++ fileName
    match ← Posix.openFile0600 rawPath true false with
    | .error (.osError errNo) =>
      match ← Posix.lstatPath rawPath with
      | .ok _ => createEntryFileLoop admDir kind number pid payload (attempt + 1) fuel
      | .error _ => return .error (.posixError s!"openFile0600 {rawPath}" (.osError errNo))
    | .error e =>
      return .error (.posixError s!"openFile0600 {rawPath}" e)
    | .ok fd =>
      let failClean (err : AdmitError) : IO (Except AdmitError (String × String × Posix.Fd)) := do
        match ← Posix.verifyFdInode fd rawPath with
        | .ok () => safeRemoveFile rawPath
        | .error _ => pure ()
        let _ ← Posix.closeFd fd
        return .error err
      match ← Posix.resolveConfined admDir rawPath with
      | .error e => failClean (.posixError s!"resolveConfined {rawPath}" e)
      | .ok resolved =>
        match ← Posix.verifyFdInode fd resolved with
        | .error e => failClean (.posixError s!"verifyFdInode {resolved}" e)
        | .ok () =>
          let writeRes : Except String Unit ←
            try
              IO.FS.writeFile (System.FilePath.mk resolved) payload
              pure (.ok ())
            catch e =>
              pure (.error (toString e))
          match writeRes with
          | .error msg => failClean (.ioError s!"writeFile {resolved}" msg)
          | .ok () =>
            match ← Posix.verifyFdInode fd resolved with
            | .error e => failClean (.posixError s!"verifyFdInode after write {resolved}" e)
            | .ok () =>
              match ← Posix.lstatPath resolved with
              | .error e => failClean (.posixError s!"lstat {resolved}" e)
              | .ok st =>
                if st.kind != .file || st.mode != 0o600 then
                  failClean (.posixError s!"mode check {resolved}" .modeMismatch)
                else
                  match ← Posix.fsyncFd fd with
                  | .error e => failClean (.posixError s!"fsyncFd {resolved}" e)
                  | .ok () =>
                    match ← Posix.flockFd fd .exclusive true with
                    | .error e => failClean (.posixError s!"flock {resolved}" e)
                    | .ok () =>
                      match ← Posix.verifyFdInode fd resolved with
                      | .error e => failClean (.posixError s!"verifyFdInode after flock {resolved}" e)
                      | .ok () =>
                        let _ ← Posix.fsyncDir admDir
                        return .ok (fileName, resolved, fd)

def cleanupLockedEntryNoCoord (path : String) (fd : Posix.Fd) : IO Unit := do
  match ← Posix.verifyFdInode fd path with
  | .ok () => safeRemoveFile path
  | .error _ => pure ()
  let _ ← Posix.closeFd fd

def cleanupLockedEntryWithCoord (admDir : String) (path : String) (fd : Posix.Fd) : IO Unit := do
  let lockPath := admDir ++ "/" ++ coordinatorLockName
  match ← acquireCoordinatorLock admDir lockPath .exclusive false 1000 with
  | .ok (some lockFd) =>
    try
      cleanupLockedEntryNoCoord path fd
      let _ ← Posix.fsyncDir admDir
    finally
      let _ ← Posix.closeFd lockFd
  | _ =>
    cleanupLockedEntryNoCoord path fd

def releaseClaim (vandvHome : String) (grant : AdmitGrant) : IO Unit := do
  match validateVandVHome vandvHome with
  | .ok home =>
    cleanupLockedEntryWithCoord (admitDirPath home) grant.path grant.fd
  | .error _ =>
    cleanupLockedEntryNoCoord grant.path grant.fd

def admitStatus (cfg : AdmitConfig) : IO (Except AdmitError AdmitStatus) := do
  match validateVandVHome cfg.vandvHome with
  | .error e => return .error e
  | .ok home =>
    match ← resolveMachineSettings cfg with
    | .error e => return .error e
    | .ok settings =>
      let emptyStatus : AdmitStatus :=
        { physicalRamBytes := settings.physicalRamBytes
          reserveBytes := settings.reserveBytes
          budgetBytes := settings.budgetBytes
          defaultTimeoutMs := settings.defaultTimeoutMs
          admittedBytes := 0
          unreadableClaims := 0
          admitted := []
          waiting := [] }
      match ← Posix.lstatPath home with
      | .error .notFound => return .ok emptyStatus
      | .error e => return .error (.posixError s!"lstat {home}" e)
      | .ok homeSt =>
        if homeSt.kind == .symlink then
          return .error (.posixError s!"lstat {home}" .symlinkRefused)
        else if homeSt.kind != .dir then
          return .error (.posixError s!"lstat {home}" .modeMismatch)
        else
          let admDir := admitDirPath home
          match ← Posix.lstatPath admDir with
          | .error .notFound => return .ok emptyStatus
          | .error e => return .error (.posixError s!"lstat {admDir}" e)
          | .ok admSt =>
            if admSt.kind == .symlink then
              return .error (.posixError s!"lstat {admDir}" .symlinkRefused)
            else if admSt.kind != .dir then
              return .error (.posixError s!"lstat {admDir}" .modeMismatch)
            else
              match ← Posix.resolveConfined home admDir with
              | .error e => return .error (.posixError s!"resolveConfined {admDir}" e)
              | .ok resolvedAdm =>
                match ← Posix.checkLocalFs resolvedAdm with
                | .error e => return .error (.posixError s!"checkLocalFs {resolvedAdm}" e)
                | .ok () =>
                  let lockPath := resolvedAdm ++ "/" ++ coordinatorLockName
                  match ← acquireCoordinatorLock resolvedAdm lockPath .shared false maxCoordinatorLockWaitMs with
                  | .error e => return .error e
                  | .ok lockFdOpt =>
                    try
                      match ← scanAdmissionEntries resolvedAdm false with
                      | .error e => return .error e
                      | .ok (claims, waiters) =>
                        let (admittedBytes, unreadableClaims) := sumActiveClaims claims
                        return .ok
                          { physicalRamBytes := settings.physicalRamBytes
                            reserveBytes := settings.reserveBytes
                            budgetBytes := settings.budgetBytes
                            defaultTimeoutMs := settings.defaultTimeoutMs
                            admittedBytes
                            unreadableClaims
                            admitted := claims
                            waiting := waiters }
                    finally
                      match lockFdOpt with
                      | some lockFd =>
                        let _ ← Posix.closeFd lockFd
                      | none => pure ()

inductive AcquireStepOutcome where
  | granted (grant : AdmitGrant)
  | keepWaiting (waiter : Option ActiveWaiter)
  | failed (err : AdmitError) (waiter : Option ActiveWaiter)

@[expose] def classifyCoordinatorLockTimeout
    (nowBeforeMs nowAfterMs waitDeadlineMs effectiveWaitTimeoutMs lockWaitMs : Nat)
    (phase : String) : AdmitError :=
  if nowBeforeMs >= waitDeadlineMs ||
     waitDeadlineMs - nowBeforeMs <= maxCoordinatorLockWaitMs ||
     nowAfterMs >= waitDeadlineMs then
    .timedOut effectiveWaitTimeoutMs "admission wait"
  else
    .timedOut lockWaitMs phase

def runOneDecisionStep
    (settings : MachineSettings)
    (admDir : String)
    (req : AdmitRequest)
    (cleanLimit : String)
    (ownerStr : String)
    (pid : Nat)
    (waitDeadlineMs : Nat)
    (effectiveWaitTimeoutMs : Nat)
    (curWaiter : Option ActiveWaiter) : IO AcquireStepOutcome := do
  let nowMs ← IO.monoMsNow
  let remMs := if nowMs >= waitDeadlineMs then 50 else waitDeadlineMs - nowMs
  let lockWaitMs := if remMs < maxCoordinatorLockWaitMs then remMs else maxCoordinatorLockWaitMs
  let lockPath := admDir ++ "/" ++ coordinatorLockName
  match ← acquireCoordinatorLock admDir lockPath .exclusive true lockWaitMs with
  | .error (.timedOut waitMs phase) =>
    let nowAfter ← IO.monoMsNow
    return .failed
      (classifyCoordinatorLockTimeout nowMs nowAfter waitDeadlineMs effectiveWaitTimeoutMs waitMs phase)
      curWaiter
  | .error e =>
    return .failed e curWaiter
  | .ok none =>
    return .failed (.ioError "acquireCoordinatorLock" "unexpected missing lock descriptor") curWaiter
  | .ok (some lockFd) =>
    try
      match ← scanAdmissionEntries admDir true with
      | .error e => return .failed e curWaiter
      | .ok (claims, waiters) =>
        let decision :=
          decideAdmission settings req.memoryBytes req.timeoutMs claims waiters
            (curWaiter.map (·.fileName)) (curWaiter.map (·.queuePos))
        match decision with
        | .refuse err =>
          match curWaiter with
          | some w =>
            cleanupLockedEntryNoCoord w.path w.fd
            let _ ← Posix.fsyncDir admDir
            return .failed err none
          | none =>
            return .failed err none
        | .admit effTimeout =>
          let grantNowMs ← IO.monoMsNow
          let payload :=
            encodeRecordJson req.memoryBytes cleanLimit effTimeout ownerStr req.worktree pid grantNowMs
          match ← createEntryFileLoop admDir .claim grantNowMs pid payload 0 256 with
          | .error e => return .failed e curWaiter
          | .ok (fileName, path, fd) =>
            match curWaiter with
            | some w =>
              cleanupLockedEntryNoCoord w.path w.fd
              let _ ← Posix.fsyncDir admDir
            | none => pure ()
            return .granted
              { fileName
                path
                fd
                memoryBytes := req.memoryBytes
                limit := cleanLimit
                effectiveTimeoutMs := effTimeout
                createdAtMs := grantNowMs }
        | .wait _ =>
          match curWaiter with
          | some w => return .keepWaiting (some w)
          | none =>
            let lastPos := waiters.foldl (fun acc w => max acc w.queuePos) 0
            let myPos := lastPos + 1
            let effTimeout := req.timeoutMs.getD settings.defaultTimeoutMs
            let joinNowMs ← IO.monoMsNow
            let payload :=
              encodeRecordJson req.memoryBytes cleanLimit effTimeout ownerStr req.worktree pid joinNowMs
            match ← createEntryFileLoop admDir .waiter myPos pid payload 0 256 with
            | .error e => return .failed e none
            | .ok (fileName, path, fd) =>
              return .keepWaiting (some { fileName, path, fd, queuePos := myPos })
    finally
      let _ ← Posix.closeFd lockFd

def acquireClaimLoop
    (cfg : AdmitConfig)
    (settings : MachineSettings)
    (admDir : String)
    (req : AdmitRequest)
    (cleanLimit : String)
    (ownerStr : String)
    (pid : Nat)
    (waitDeadlineMs : Nat)
    (effectiveWaitTimeoutMs : Nat)
    (curWaiter : Option ActiveWaiter) : Nat → IO (Except AdmitError AdmitGrant)
  | 0 => do
    match curWaiter with
    | some w => cleanupLockedEntryWithCoord admDir w.path w.fd
    | none => pure ()
    return .error (.timedOut effectiveWaitTimeoutMs "admission wait")
  | fuel + 1 => do
    let stepOutcome ←
      try
        runOneDecisionStep settings admDir req cleanLimit ownerStr pid waitDeadlineMs effectiveWaitTimeoutMs curWaiter
      catch e =>
        match curWaiter with
        | some w => cleanupLockedEntryWithCoord admDir w.path w.fd
        | none => pure ()
        throw e
    match stepOutcome with
    | .granted grant => return .ok grant
    | .failed err remWaiter =>
      match remWaiter with
      | some w => cleanupLockedEntryWithCoord admDir w.path w.fd
      | none => pure ()
      return .error err
    | .keepWaiting nextWaiter =>
      let nowAfter ←
        try
          IO.monoMsNow
        catch e =>
          match nextWaiter with
          | some w => cleanupLockedEntryWithCoord admDir w.path w.fd
          | none => pure ()
          throw e
      if nowAfter >= waitDeadlineMs then
        match nextWaiter with
        | some w => cleanupLockedEntryWithCoord admDir w.path w.fd
        | none => pure ()
        return .error (.timedOut effectiveWaitTimeoutMs "admission wait")
      else
        let rem := waitDeadlineMs - nowAfter
        let sleepMs := if cfg.pollIntervalMs < rem then cfg.pollIntervalMs else rem
        try
          IO.sleep (clampSleepMs sleepMs)
        catch e =>
          match nextWaiter with
          | some w => cleanupLockedEntryWithCoord admDir w.path w.fd
          | none => pure ()
          throw e
        acquireClaimLoop cfg settings admDir req cleanLimit ownerStr pid waitDeadlineMs effectiveWaitTimeoutMs nextWaiter fuel

def acquireClaim (cfg : AdmitConfig) (req : AdmitRequest) : IO (Except AdmitError AdmitGrant) := do
  if cfg.pollIntervalMs == 0 then
    return .error (.invalidSettings "poll interval must be greater than zero")
  if req.memoryBytes == 0 || req.memoryBytes > maxUInt64Nat then
    return .error (.invalidMemory "claim memory bound must be positive and within 64-bit range")
  let cleanLimit ← match parseLimitPolicy req.limit with
    | .ok lim => pure lim
    | .error e => return .error e
  match req.timeoutMs with
  | some t =>
    if t == 0 || t > maxDurationMs then
      return .error (.invalidDuration "claim timeout must be positive and within range")
  | none => pure ()
  match req.waitTimeoutMs with
  | some wt =>
    if wt == 0 || wt > maxDurationMs then
      return .error (.invalidDuration "wait timeout must be positive and within range")
  | none => pure ()
  let initSettings ← match ← resolveMachineSettings cfg with
    | .ok s => pure s
    | .error e => return .error e
  if req.memoryBytes > initSettings.budgetBytes then
    return .error (.exceedsBudget req.memoryBytes initSettings.budgetBytes initSettings.physicalRamBytes initSettings.reserveBytes)
  let admDir ← match ← ensureAdmissionDir cfg.vandvHome with
    | .ok d => pure d
    | .error e => return .error e
  let effectiveTimeoutMs := req.timeoutMs.getD initSettings.defaultTimeoutMs
  let effectiveWaitTimeoutMs := req.waitTimeoutMs.getD effectiveTimeoutMs
  let pid := (← Posix.getPid).toNat
  let ownerStr :=
    if req.owner.isEmpty then s!"pid {pid}" else sanitizeOwnerLabel req.owner
  let startMs ← IO.monoMsNow
  let waitDeadlineMs := startMs + effectiveWaitTimeoutMs
  let fuel := ((effectiveWaitTimeoutMs / cfg.pollIntervalMs) * 2) + 64
  acquireClaimLoop cfg initSettings admDir req cleanLimit ownerStr pid waitDeadlineMs effectiveWaitTimeoutMs none fuel

def validateCommandSpec (cmd : CommandSpec) : Except AdmitError Unit :=
  if cmd.exe.isEmpty || cmd.exe.toList.contains (Char.ofNat 0) then
    .error (.invalidCommand "command executable must be non-empty without NUL bytes")
  else if cmd.cwd.toList.contains (Char.ofNat 0) then
    .error (.invalidCommand "command cwd must not contain NUL bytes")
  else if cmd.args.any (fun a => a.toList.contains (Char.ofNat 0)) then
    .error (.invalidCommand "command arguments must not contain NUL bytes")
  else if cmd.env.any (fun e => e.toList.contains (Char.ofNat 0)) then
    .error (.invalidCommand "command environment entries must not contain NUL bytes")
  else
    .ok ()

def searchExecutableInPath
    (exe : String)
    (cwd : String)
    (sawNonExec : Bool) : List String → IO (Except AdmitError String)
  | [] =>
    if sawNonExec then
      pure (.error (.commandNotExecutable exe))
    else
      pure (.error (.commandNotFound exe))
  | dir :: rest => do
    let isRelDir := !dir.startsWith "/"
    let normDir := if dir.isEmpty || dir == "." then "." else stripTrailingSlashes dir
    let statCand :=
      if !isRelDir then
        if normDir == "/" then "/" ++ exe else normDir ++ "/" ++ exe
      else if cwd.isEmpty then
        normDir ++ "/" ++ exe
      else if normDir == "." then
        stripTrailingSlashes cwd ++ "/" ++ exe
      else
        stripTrailingSlashes cwd ++ "/" ++ normDir ++ "/" ++ exe
    let execCand :=
      if !isRelDir then
        statCand
      else if normDir == "." then
        "./" ++ exe
      else
        normDir ++ "/" ++ exe
    let realOpt : Option String ←
      try
        let rp ← IO.FS.realPath (System.FilePath.mk statCand)
        pure (some rp.toString)
      catch _ =>
        pure none
    match realOpt with
    | none => searchExecutableInPath exe cwd sawNonExec rest
    | some realPath =>
      match ← Posix.lstatPath realPath with
      | .ok st =>
        if st.kind == .file && (st.mode &&& 0o111) != 0 then
          return .ok execCand
        else
          searchExecutableInPath exe cwd true rest
      | .error _ =>
        searchExecutableInPath exe cwd sawNonExec rest

def resolveCommandExe (cmd : CommandSpec) : IO (Except AdmitError String) := do
  match validateCommandSpec cmd with
  | .error e => return .error e
  | .ok () =>
    if cmd.exe.toList.contains '/' then
      return .ok cmd.exe
    else
      let pathValOpt ←
        if cmd.inheritEnv then
          IO.getEnv "PATH"
        else
          pure (extractPathFromEnv cmd.env)
      match pathValOpt with
      | none => return .error (.commandNotFound cmd.exe)
      | some pathVal =>
        if pathVal.isEmpty then
          return .error (.commandNotFound cmd.exe)
        else
          searchExecutableInPath cmd.exe cmd.cwd false (pathVal.splitOn ":")

def runWithAdmission
    (cfg : AdmitConfig)
    (req : AdmitRequest)
    (cmd : CommandSpec) : IO (Except AdmitError AdmitRunResult) := do
  match ← resolveCommandExe cmd with
  | .error e => return .error e
  | .ok resolvedExe =>
    match ← acquireClaim cfg req with
    | .error e => return .error e
    | .ok grant =>
      try
        match ← Posix.runPgid
            resolvedExe cmd.args cmd.inheritEnv cmd.env cmd.cwd
            cmd.stdoutFd cmd.stderrFd grant.effectiveTimeoutMs.toUInt64 cmd.graceMs with
        | .error e => return .error (.posixError s!"runPgid {resolvedExe}" e)
        | .ok proc =>
          return .ok
            { admitted := true
              claimFileName := some grant.fileName
              memoryBytes := grant.memoryBytes
              effectiveTimeoutMs := grant.effectiveTimeoutMs
              proc := proc }
      finally
        releaseClaim cfg.vandvHome grant

def runHeavyStepWithAdmission
    (cfg : AdmitConfig)
    (hints : VandVCore.ShellResourceHints)
    (stepName : String)
    (cmd : CommandSpec)
    (timeoutMs : Option Nat := none)
    (owner : String := "")
    (worktree : String := "") : IO (Except AdmitError AdmitRunResult) := do
  match ← resolveCommandExe cmd with
  | .error e => return .error e
  | .ok resolvedExe =>
    let resolvedCmd : CommandSpec := { cmd with exe := resolvedExe }
    match matchHeavyStep hints stepName with
    | some spec =>
      match heavyStepRequest spec timeoutMs owner worktree with
      | .error e => return .error e
      | .ok req => runWithAdmission cfg req resolvedCmd
    | none =>
      let effTimeoutMs ←
        match timeoutMs with
        | some t =>
          if t == 0 || t > maxDurationMs then
            return .error (.invalidDuration "step timeout must be positive and within range")
          else
            pure t
        | none =>
          if cfg.defaultTimeoutMs == 0 || cfg.defaultTimeoutMs > maxDurationMs then
            return .error (.invalidSettings "default timeout must be positive and within range")
          else
            pure cfg.defaultTimeoutMs
      match ← Posix.runPgid
          resolvedExe cmd.args cmd.inheritEnv cmd.env cmd.cwd
          cmd.stdoutFd cmd.stderrFd effTimeoutMs.toUInt64 cmd.graceMs with
      | .error e => return .error (.posixError s!"runPgid {resolvedExe}" e)
      | .ok proc =>
        return .ok
          { admitted := false
            claimFileName := none
            memoryBytes := 0
            effectiveTimeoutMs := effTimeoutMs
            proc := proc }

end VandVShell.Admit
