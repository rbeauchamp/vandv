module

import VandVCore.Types
import VandVCore.Json
import VandVShell.Posix
import VandVShell.Admit

open VandVShell.Admit

def requireTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"AdmitTest FAILED: {label}")

def expectOk {α : Type} (label : String) (r : Except AdmitError α) : IO α :=
  match r with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"AdmitTest FAILED ({label}): unexpected error {e}")

def expectErr {α : Type} (label : String) (r : Except AdmitError α) : IO Unit :=
  match r with
  | .ok _ => throw (IO.userError s!"AdmitTest FAILED ({label}): expected error, got ok")
  | .error _ => pure ()

def expectOkEq {α : Type} [BEq α] [Repr α] (label : String) (want : α) (r : Except AdmitError α) : IO Unit := do
  match r with
  | .ok v =>
    if v != want then
      throw (IO.userError s!"AdmitTest FAILED ({label}): expected {reprStr want}, got {reprStr v}")
  | .error e =>
    throw (IO.userError s!"AdmitTest FAILED ({label}): unexpected error {e}")

def runPureTests : IO Unit := do
  expectOkEq "parseMemoryBytes 7GiB" (7 * 1073741824) (parseMemoryBytes "7GiB")
  expectOkEq "parseMemoryBytes 512MiB" (512 * 1048576) (parseMemoryBytes "512MiB")
  expectOkEq "parseMemoryBytes 6.9 GB" 6900000000 (parseMemoryBytes "6.9 GB")
  expectOkEq "parseMemoryBytes 1024B" 1024 (parseMemoryBytes "1024B")
  expectOkEq "parseMemoryBytes 1KiB" 1024 (parseMemoryBytes "1KiB")
  expectOkEq "parseMemoryBytes 2KB" 2000 (parseMemoryBytes "2KB")
  expectOkEq "parseMemoryBytes 3MB" 3000000 (parseMemoryBytes "3MB")
  expectOkEq "parseMemoryBytes 1TB" 1000000000000 (parseMemoryBytes "1TB")
  expectOkEq "parseMemoryBytes 1TiB" 1099511627776 (parseMemoryBytes "1TiB")
  expectOkEq "parseMemoryBytes ceiling 0.5B" 1 (parseMemoryBytes "0.5B")
  expectOkEq "parseMemoryBytes ceiling 1.1B" 2 (parseMemoryBytes "1.1B")
  expectOkEq "parseMemoryBytes 0B allowed" 0 (parseMemoryBytes "0B")
  expectErr "parseClaimMemoryBytes 0B rejected" (parseClaimMemoryBytes "0B")
  expectErr "parseMemoryBytes bare number rejected" (parseMemoryBytes "7")
  expectErr "parseMemoryBytes empty rejected" (parseMemoryBytes "   ")
  expectErr "parseMemoryBytes negative rejected" (parseMemoryBytes "-1GiB")
  expectErr "parseMemoryBytes unknown unit rejected" (parseMemoryBytes "4G")
  expectErr "parseMemoryBytes trailing dot rejected" (parseMemoryBytes "4.GiB")
  expectErr "parseMemoryBytes leading dot rejected" (parseMemoryBytes ".5GiB")
  expectErr "parseMemoryBytes double dot rejected" (parseMemoryBytes "1.2.3GiB")

  expectOkEq "parseDurationMs 500ms" 500 (parseDurationMs "500ms")
  expectOkEq "parseDurationMs 17m" (17 * 60000) (parseDurationMs "17m")
  expectOkEq "parseDurationMs 1020s" 1020000 (parseDurationMs "1020s")
  expectOkEq "parseDurationMs 1h30m" 5400000 (parseDurationMs "1h30m")
  expectOkEq "parseDurationMs 1.5s" 1500 (parseDurationMs "1.5s")
  expectOkEq "parseDurationMs 0.1ms ceiling" 1 (parseDurationMs "0.1ms")
  expectErr "parseDurationMs 0s rejected" (parseDurationMs "0s")
  expectErr "parseDurationMs 0ms rejected" (parseDurationMs "0ms")
  expectErr "parseDurationMs negative rejected" (parseDurationMs "-5s")
  expectErr "parseDurationMs bare number rejected" (parseDurationMs "30")
  expectErr "parseDurationMs unknown unit rejected" (parseDurationMs "5d")
  expectErr "parseDurationMs empty rejected" (parseDurationMs "")

  requireTrue "formatDurationMs 30m" (formatDurationMs 1800000 == "30m")
  requireTrue "formatDurationMs 2h" (formatDurationMs 7200000 == "2h")
  requireTrue "formatDurationMs 45s" (formatDurationMs 45000 == "45s")
  requireTrue "formatDurationMs 250ms" (formatDurationMs 250 == "250ms")
  requireTrue "clampSleepMs clamps 0 to 1" (clampSleepMs 0 == 1)
  requireTrue "clampSleepMs preserves normal ms" (clampSleepMs 250 == 250)
  requireTrue "clampSleepMs clamps overflow to UInt32 max" (clampSleepMs 5000000000 == 0xFFFFFFFF)
  requireTrue "formatMemoryBytes 2GiB" (formatMemoryBytes (2 * 1073741824) == "2.0 GiB (2147483648 bytes)")

  expectOkEq "parseLimitPolicy trims" "lean -M 6144, 2 threads" (parseLimitPolicy "  lean -M 6144, 2 threads  ")
  expectErr "parseLimitPolicy empty rejected" (parseLimitPolicy "   ")
  expectErr "parseLimitPolicy control char rejected" (parseLimitPolicy "lean\n-M 1024")

  let linuxMeminfo := "MemTotal:       16384256 kB\nMemFree:         2048000 kB\n"
  expectOkEq "parseProcMeminfoBytes linux" (16384256 * 1024) (parseProcMeminfoBytes linuxMeminfo)
  expectErr "parseProcMeminfoBytes missing MemTotal" (parseProcMeminfoBytes "MemFree: 1000 kB\n")
  expectErr "parseProcMeminfoBytes zero MemTotal" (parseProcMeminfoBytes "MemTotal: 0 kB\n")
  expectErr "parseProcMeminfoBytes bad unit" (parseProcMeminfoBytes "MemTotal: 1024 blocks\n")
  expectErr "parseProcMeminfoBytes duplicate" (parseProcMeminfoBytes "MemTotal: 1024 kB\nMemTotal: 2048 kB\n")

  expectOkEq "parseSysctlMemsizeBytes macos" 137438953472 (parseSysctlMemsizeBytes "137438953472\n")
  expectErr "parseSysctlMemsizeBytes zero" (parseSysctlMemsizeBytes "0\n")
  expectErr "parseSysctlMemsizeBytes negative" (parseSysctlMemsizeBytes "-1024\n")
  expectErr "parseSysctlMemsizeBytes alpha" (parseSysctlMemsizeBytes "abc\n")

  let phys16 : Nat := 16 * 1073741824
  requireTrue "half physical reserve" (computeReserveBytes phys16 .halfPhysical == 8 * 1073741824)
  requireTrue "fixed reserve" (computeReserveBytes phys16 (.fixedBytes (6 * 1073741824)) == 6 * 1073741824)
  requireTrue "budget calculation" (computeBudgetBytes phys16 (6 * 1073741824) == 10 * 1073741824)
  requireTrue "reserve >= physical yields 0 budget" (computeBudgetBytes phys16 (20 * 1073741824) == 0)

  let settings : MachineSettings :=
    { physicalRamBytes := 4 * 1073741824
      reserveBytes := 2 * 1073741824
      defaultTimeoutMs := 1800000 }
  let c1 : ClaimRecord :=
    { fileName := "c-00000000000000000001-10-0.json"
      memoryBytes := 1073741824
      limit := "test"
      timeoutMs := 60000
      owner := "p1"
      worktree := ""
      pid := 10
      createdAtMs := 1
      readable := true }
  let cBad : ClaimRecord :=
    { fileName := "c-00000000000000000002-11-0.json"
      memoryBytes := 0
      limit := ""
      timeoutMs := 0
      owner := ""
      worktree := ""
      pid := 0
      createdAtMs := 0
      readable := false }
  let w1 : WaiterRecord :=
    { fileName := "w-00000000000000000001-20-0.json"
      queuePos := 1
      memoryBytes := 1073741824
      limit := "test"
      timeoutMs := 60000
      owner := "w1"
      worktree := ""
      pid := 20
      createdAtMs := 2
      readable := true }
  let w2 : WaiterRecord :=
    { fileName := "w-00000000000000000002-21-0.json"
      queuePos := 2
      memoryBytes := 1073741824
      limit := "test"
      timeoutMs := 60000
      owner := "w2"
      worktree := ""
      pid := 21
      createdAtMs := 3
      readable := true }

  requireTrue "sumActiveClaims readable" (sumActiveClaims [c1, c1] == (2 * 1073741824, 0))
  requireTrue "sumActiveClaims mixed unreadable" (sumActiveClaims [c1, cBad] == (1073741824, 1))
  requireTrue "decideAdmission fits empty" (decideAdmission settings 1073741824 none [] [] == .admit 1800000)
  requireTrue "decideAdmission fits parallel" (decideAdmission settings 1073741824 (some 5000) [c1] [] == .admit 5000)
  requireTrue "decideAdmission exceeds total budget refuses"
    (decideAdmission settings (3 * 1073741824) none [] [] ==
      .refuse (.exceedsBudget (3 * 1073741824) (2 * 1073741824) (4 * 1073741824) (2 * 1073741824)))
  requireTrue "decideAdmission insufficient remaining waits"
    (decideAdmission settings (1536 * 1048576) none [c1] [] ==
      .wait (.insufficientBudget (1536 * 1048576) 1073741824 1 (2 * 1073741824)))
  requireTrue "decideAdmission unreadable claim blocks"
    (decideAdmission settings 1048576 none [cBad] [] ==
      .wait (.unreadableLiveClaims 1 (2 * 1073741824)))
  requireTrue "decideAdmission FIFO waiter blocks later arrival"
    (decideAdmission settings 1048576 none [] [w1] none none ==
      .wait (.queuedBehind 1 0 0 (2 * 1073741824)))
  requireTrue "decideAdmission FIFO head admitted excluding self"
    (decideAdmission settings 1073741824 none [c1] [w1, w2] (some w1.fileName) (some w1.queuePos) ==
      .admit 1800000)
  requireTrue "decideAdmission FIFO second waits behind first"
    (decideAdmission settings 1073741824 none [c1] [w1, w2] (some w2.fileName) (some w2.queuePos) ==
      .wait (.queuedBehind 1 1073741824 1 (2 * 1073741824)))

  let cname := formatEntryFileName .claim 42 1234 0
  let wname := formatEntryFileName .waiter 7 5678 1
  requireTrue "parseEntryFileName claim" (parseEntryFileName cname == some (.claim, 42))
  requireTrue "parseEntryFileName waiter" (parseEntryFileName wname == some (.waiter, 7))
  requireTrue "parseEntryFileName ignores admit.lock" (parseEntryFileName "admit.lock" == none)
  requireTrue "parseEntryFileName rejects slash" (parseEntryFileName "../c-00000000000000000001-1-0.json" == none)

  let encoded := encodeRecordJson 1073741824 "lean -M 1024" 60000 "pid 1: build" "/wt" 1 999
  let decC := decodeClaimRecord cname encoded
  requireTrue "decodeClaimRecord roundtrip"
    (decC.readable && decC.memoryBytes == 1073741824 && decC.limit == "lean -M 1024" &&
     decC.timeoutMs == 60000 && decC.owner == "pid 1: build" && decC.worktree == "/wt" && decC.pid == 1)
  let decBad := decodeClaimRecord cname "{corrupt"
  requireTrue "decodeClaimRecord malformed marks unreadable" (!decBad.readable)

  let sampleStatus : AdmitStatus :=
    { physicalRamBytes := 4 * 1073741824
      reserveBytes := 2 * 1073741824
      budgetBytes := 2 * 1073741824
      defaultTimeoutMs := 1800000
      admittedBytes := 1073741824
      unreadableClaims := 0
      admitted := [c1]
      waiting := [w1] }
  let statusJsonStr := renderAdmitStatusJson sampleStatus
  match VandVCore.parseJson statusJsonStr with
  | .error e => throw (IO.userError s!"AdmitTest FAILED: renderAdmitStatusJson invalid JSON: {e}")
  | .ok jv =>
    requireTrue "status json budget_bytes" (jv.getField? "budget_bytes" == some (.ofNat (2 * 1073741824)))
    requireTrue "status json physical_ram_bytes" (jv.getField? "physical_ram_bytes" == some (.ofNat (4 * 1073741824)))
    requireTrue "status json reserve_bytes" (jv.getField? "reserve_bytes" == some (.ofNat (2 * 1073741824)))
    requireTrue "status json default_timeout_ms" (jv.getField? "default_timeout_ms" == some (.ofNat 1800000))
    requireTrue "status json admitted_count" (jv.getField? "admitted_count" == some (.ofNat 1))
    requireTrue "status json admitted_bytes" (jv.getField? "admitted_bytes" == some (.ofNat 1073741824))
    requireTrue "status json waiting_count" (jv.getField? "waiting_count" == some (.ofNat 1))

  let hints : VandVCore.ShellResourceHints :=
    { heavySteps := [{ stepName := "verify", estimatedMemMiB := 1024 }, { stepName := "bad_zero", estimatedMemMiB := 0 }] }
  requireTrue "matchHeavyStep case-insensitive trim"
    (matchHeavyStep hints "  VERIFY " == some { stepName := "verify", estimatedMemMiB := 1024 })
  requireTrue "matchHeavyStep non-match" (matchHeavyStep hints "lint" == none)
  let hsReq ← expectOk "heavyStepRequest valid" (heavyStepRequest { stepName := "verify", estimatedMemMiB := 1024 } (some 5000))
  requireTrue "heavyStepRequest bytes" (hsReq.memoryBytes == 1024 * 1048576 && hsReq.timeoutMs == some 5000)
  let hsReqWired ← expectOk "heavyStepRequest wires limit and timeoutMs"
    (heavyStepRequest { stepName := "verify", estimatedMemMiB := 512, limit := some "lean -M 512", timeoutMs := some 9000 })
  requireTrue "heavyStepRequest preserves configured limit and timeoutMs"
    (hsReqWired.memoryBytes == 512 * 1048576 && hsReqWired.limit == "lean -M 512" && hsReqWired.timeoutMs == some 9000)
  let hsReqOverride ← expectOk "heavyStepRequest explicit timeout overrides spec timeoutMs"
    (heavyStepRequest { stepName := "verify", estimatedMemMiB := 512, limit := some "lean -M 512", timeoutMs := some 9000 } (some 4000))
  requireTrue "heavyStepRequest explicit timeout precedence"
    (hsReqOverride.limit == "lean -M 512" && hsReqOverride.timeoutMs == some 4000)
  expectErr "heavyStepRequest zero MiB rejected" (heavyStepRequest { stepName := "bad_zero", estimatedMemMiB := 0 })
  requireTrue "heavyStepRequest zero spec timeoutMs rejected with invalidDuration"
    (match heavyStepRequest { stepName := "verify", estimatedMemMiB := 512, limit := some "cap", timeoutMs := some 0 } with
     | .error (.invalidDuration _) => true
     | _ => false)
  requireTrue "heavyStepRequest overflow spec timeoutMs rejected with invalidDuration"
    (match heavyStepRequest { stepName := "verify", estimatedMemMiB := 512, limit := some "cap", timeoutMs := some (maxDurationMs + 1) } with
     | .error (.invalidDuration _) => true
     | _ => false)
  requireTrue "heavyStepRequest empty spec limit rejected with invalidLimit"
    (match heavyStepRequest { stepName := "verify", estimatedMemMiB := 512, limit := some "" } with
     | .error (.invalidLimit _) => true
     | _ => false)

  expectOkEq "parseAdmitArgs status" (.status false) (parseAdmitArgs ["status"])
  expectOkEq "parseAdmitArgs status --json" (.status true) (parseAdmitArgs ["status", "--json"])
  expectOkEq "parseAdmitArgs run preserves child flags"
    (.run (2 * 1073741824) "lean -M 1024" (some 10000) "lake" #["build", "--wfail"])
    (parseAdmitArgs ["--memory", "2GiB", "--limit", "lean -M 1024", "--timeout", "10s", "--", "lake", "build", "--wfail"])
  expectErr "parseAdmitArgs status with command" (parseAdmitArgs ["status", "--", "true"])
  expectErr "parseAdmitArgs rejects --status alias" (parseAdmitArgs ["--status"])
  expectErr "parseAdmitArgs rejects --status --json alias" (parseAdmitArgs ["--status", "--json"])
  expectErr "parseAdmitArgs missing limit" (parseAdmitArgs ["--memory", "1GiB", "--", "true"])
  expectErr "parseAdmitArgs missing command" (parseAdmitArgs ["--memory", "1GiB", "--limit", "t"])
  expectErr "parseAdmitArgs duplicate memory" (parseAdmitArgs ["--memory", "1GiB", "--memory", "2GiB", "--limit", "t", "--", "true"])

  expectOkEq "validateVandVHome strips trailing slashes" "/tmp/myhome" (validateVandVHome "/tmp/myhome///")
  expectOkEq "validateVandVHome allows .vandv segment" "/tmp/.vandv" (validateVandVHome "/tmp/.vandv")
  expectOkEq "validateVandVHome allows a..b segment" "/tmp/a..b" (validateVandVHome "/tmp/a..b")
  expectErr "validateVandVHome rejects empty" (validateVandVHome "")
  expectErr "validateVandVHome rejects root" (validateVandVHome "/")
  expectErr "validateVandVHome rejects multi-slash root" (validateVandVHome "///")
  expectErr "validateVandVHome rejects NUL" (validateVandVHome ("/tmp/a" ++ String.singleton (Char.ofNat 0)))
  expectErr "validateVandVHome rejects dot" (validateVandVHome ".")
  expectErr "validateVandVHome rejects dotdot" (validateVandVHome "..")
  expectErr "validateVandVHome rejects trailing dotdot" (validateVandVHome "/tmp/..")
  expectErr "validateVandVHome rejects trailing dot" (validateVandVHome "/tmp/.")
  expectErr "validateVandVHome rejects embedded dotdot" (validateVandVHome "/tmp/nonexistent/../myhome")
  expectErr "validateVandVHome rejects embedded dot" (validateVandVHome "/tmp/./myhome")

  requireTrue "classifyCoordinatorLockTimeout preserves coordinator lock when overall wait remains"
    (classifyCoordinatorLockTimeout 1000 6000 1801000 1800000 5000 "coordinator lock" ==
      .timedOut 5000 "coordinator lock")
  requireTrue "classifyCoordinatorLockTimeout reports admission wait when remMs <= cap"
    (classifyCoordinatorLockTimeout 1000 1350 1350 350 350 "coordinator lock" ==
      .timedOut 350 "admission wait")
  requireTrue "classifyCoordinatorLockTimeout reports admission wait when nowAfter >= deadline"
    (classifyCoordinatorLockTimeout 1000 7100 7000 6000 5000 "coordinator lock" ==
      .timedOut 6000 "admission wait")

  requireTrue "admitExitCode timeout err" (admitExitCode (.error (.timedOut 100 "wait")) == 124)
  requireTrue "admitExitCode refused err" (admitExitCode (.error (.invalidArgs "bad")) == 125)
  requireTrue "admitExitCode commandNotFound" (admitExitCode (.error (.commandNotFound "nope")) == 127)
  requireTrue "admitExitCode commandNotExecutable" (admitExitCode (.error (.commandNotExecutable "nope")) == 126)
  requireTrue "extractPathFromEnv finds last PATH"
    (extractPathFromEnv #["FOO=1", "PATH=/bin", "PATH=/usr/bin:/bin"] == some "/usr/bin:/bin")
  requireTrue "extractPathFromEnv absent" (extractPathFromEnv #["FOO=1"] == none)
  let procTimeoutRes : AdmitRunResult :=
    { admitted := true
      claimFileName := none
      memoryBytes := 1
      effectiveTimeoutMs := 1
      proc := { exitCode := 137, termSignal := 9, timedOut := true } }
  let procPassRes : AdmitRunResult :=
    { admitted := true
      claimFileName := none
      memoryBytes := 1
      effectiveTimeoutMs := 1
      proc := { exitCode := 42, termSignal := 0, timedOut := false } }
  requireTrue "admitExitCode proc timeout" (admitExitCode (.ok procTimeoutRes) == 124)
  requireTrue "admitExitCode proc passthrough" (admitExitCode (.ok procPassRes) == 42)

  let hostRam ← expectOk "detectHostPhysicalRamBytes live" (← detectHostPhysicalRamBytes)
  requireTrue "host physical RAM >= 128 MiB" (hostRam >= 128 * 1048576)
  IO.println s!"vandv-admit-test (pure + live RAM {formatMemoryBytes hostRam}): all checks passed"

structure TestRunOpts where
  memoryRaw : Option String := none
  limitRaw : Option String := none
  timeoutRaw : Option String := none
  waitTimeoutRaw : Option String := none
  physicalRaw : Option String := none
  reserveRaw : Option String := none
  pollRaw : Option String := none
  ownerRaw : String := ""
  stepName : String := ""
  heavySpecs : List VandVCore.HeavyStepSpec := []
  isJson : Bool := false
  cmdArgs : List String := []

def parseHeavySpecFlag (raw : String) : Except String VandVCore.HeavyStepSpec :=
  match raw.splitOn ":" with
  | [nm, mibStr] =>
    match parseStrictNat mibStr with
    | some mib => .ok { stepName := nm, estimatedMemMiB := mib }
    | none => .error s!"invalid MiB in --heavy '{raw}'"
  | _ => .error s!"expected name:MiB for --heavy, got '{raw}'"

def parseTestOpts : List String → TestRunOpts → Except String TestRunOpts
  | [], st => .ok st
  | "--" :: rest, st => .ok { st with cmdArgs := rest }
  | "--json" :: rest, st => parseTestOpts rest { st with isJson := true }
  | "--memory" :: v :: rest, st => parseTestOpts rest { st with memoryRaw := some v }
  | "--limit" :: v :: rest, st => parseTestOpts rest { st with limitRaw := some v }
  | "--timeout" :: v :: rest, st => parseTestOpts rest { st with timeoutRaw := some v }
  | "--wait-timeout" :: v :: rest, st => parseTestOpts rest { st with waitTimeoutRaw := some v }
  | "--physical" :: v :: rest, st => parseTestOpts rest { st with physicalRaw := some v }
  | "--reserve" :: v :: rest, st => parseTestOpts rest { st with reserveRaw := some v }
  | "--poll" :: v :: rest, st => parseTestOpts rest { st with pollRaw := some v }
  | "--owner" :: v :: rest, st => parseTestOpts rest { st with ownerRaw := v }
  | "--step" :: v :: rest, st => parseTestOpts rest { st with stepName := v }
  | "--heavy" :: v :: rest, st =>
    match parseHeavySpecFlag v with
    | .error e => .error e
    | .ok spec => parseTestOpts rest { st with heavySpecs := st.heavySpecs ++ [spec] }
  | other :: _, _ => .error s!"unknown test flag '{other}'"

def buildTestConfig (home : String) (opts : TestRunOpts) : Except AdmitError AdmitConfig := do
  let physOpt ← match opts.physicalRaw with
    | none => .ok none
    | some raw =>
      let b ← parseClaimMemoryBytes raw
      .ok (some b)
  let reservePolicy ← match opts.reserveRaw with
    | none => .ok ReservePolicy.halfPhysical
    | some raw =>
      let b ← parseMemoryBytes raw
      .ok (ReservePolicy.fixedBytes b)
  let pollMs ← match opts.pollRaw with
    | none => .ok 50
    | some raw => parseDurationMs raw
  .ok
    { vandvHome := home
      reservePolicy := reservePolicy
      defaultTimeoutMs := defaultAdmitTimeoutMs
      pollIntervalMs := pollMs
      physicalRamOverrideBytes := physOpt }

def holdUnreadableClaim (home : String) (readyFile : String) (releaseFile : String) : IO UInt32 := do
  match ← ensureAdmissionDir home with
  | .error e =>
    IO.eprintln (toString e)
    return 125
  | .ok admDir =>
    let pid := (← VandVShell.Posix.getPid).toNat
    let fileName := formatEntryFileName .claim 1 pid 0
    let rawPath := admDir ++ "/" ++ fileName
    match ← VandVShell.Posix.openFile0600 rawPath true false with
    | .error e =>
      IO.eprintln s!"openFile0600 failed: {reprStr e}"
      return 125
    | .ok fd =>
      try
        IO.FS.writeFile (System.FilePath.mk rawPath) "{unreadable-corrupt-json"
        match ← VandVShell.Posix.flockFd fd .exclusive true with
        | .error e =>
          IO.eprintln s!"flock failed: {reprStr e}"
          return 125
        | .ok () =>
          IO.FS.writeFile (System.FilePath.mk readyFile) "ready\n"
          let rec waitRelease : Nat → IO Unit
            | 0 => pure ()
            | n + 1 => do
              if ← (System.FilePath.mk releaseFile).pathExists then
                pure ()
              else
                IO.sleep 25
                waitRelease n
          waitRelease 400
          return 0
      finally
        safeRemoveFile rawPath
        let _ ← VandVShell.Posix.closeFd fd

public def main (args : List String) : IO UInt32 := do
  match args with
  | ["pure"] =>
    runPureTests
    return 0
  | "status" :: home :: rest =>
    let opts ← match parseTestOpts rest {} with
      | .ok o => pure o
      | .error msg =>
        IO.eprintln msg
        return 125
    let cfg ← match buildTestConfig home opts with
      | .ok c => pure c
      | .error e =>
        IO.eprintln (toString e)
        return 125
    match ← admitStatus cfg with
    | .error e =>
      IO.eprintln (toString e)
      return 125
    | .ok st =>
      if opts.isJson then
        IO.println (renderAdmitStatusJson st)
      else
        IO.println (renderAdmitStatusText st)
      return 0
  | "run" :: home :: rest =>
    let opts ← match parseTestOpts rest {} with
      | .ok o => pure o
      | .error msg =>
        IO.eprintln msg
        return 125
    let cfg ← match buildTestConfig home opts with
      | .ok c => pure c
      | .error e =>
        IO.eprintln (toString e)
        return 125
    let memRaw ← match opts.memoryRaw with
      | some v => pure v
      | none =>
        IO.eprintln "missing --memory"
        return 125
    let limRaw ← match opts.limitRaw with
      | some v => pure v
      | none =>
        IO.eprintln "missing --limit"
        return 125
    let memBytes ← match parseClaimMemoryBytes memRaw with
      | .ok b => pure b
      | .error e =>
        IO.eprintln (toString e)
        return 125
    let timeoutMs ← match opts.timeoutRaw with
      | none => pure none
      | some raw =>
        match parseDurationMs raw with
        | .ok ms => pure (some ms)
        | .error e =>
          IO.eprintln (toString e)
          return 125
    let waitTimeoutMs ← match opts.waitTimeoutRaw with
      | none => pure none
      | some raw =>
        match parseDurationMs raw with
        | .ok ms => pure (some ms)
        | .error e =>
          IO.eprintln (toString e)
          return 125
    match opts.cmdArgs with
    | [] =>
      IO.eprintln "missing command after --"
      return 125
    | exe :: cmdTail =>
      let req : AdmitRequest :=
        { memoryBytes := memBytes
          limit := limRaw
          timeoutMs := timeoutMs
          waitTimeoutMs := waitTimeoutMs
          owner := opts.ownerRaw }
      let cmd : CommandSpec :=
        { exe := exe
          args := cmdTail.toArray
          inheritEnv := true
          stdoutFd := some ⟨1⟩
          stderrFd := some ⟨2⟩
          graceMs := 150 }
      let res ← runWithAdmission cfg req cmd
      match res with
      | .error e => IO.eprintln (toString e)
      | .ok _ => pure ()
      return admitExitCode res
  | "heavy" :: home :: rest =>
    let opts ← match parseTestOpts rest {} with
      | .ok o => pure o
      | .error msg =>
        IO.eprintln msg
        return 125
    let cfg ← match buildTestConfig home opts with
      | .ok c => pure c
      | .error e =>
        IO.eprintln (toString e)
        return 125
    let timeoutMs ← match opts.timeoutRaw with
      | none => pure none
      | some raw =>
        match parseDurationMs raw with
        | .ok ms => pure (some ms)
        | .error e =>
          IO.eprintln (toString e)
          return 125
    match opts.cmdArgs with
    | [] =>
      IO.eprintln "missing command after --"
      return 125
    | exe :: cmdTail =>
      let hints : VandVCore.ShellResourceHints := { heavySteps := opts.heavySpecs }
      let cmd : CommandSpec :=
        { exe := exe
          args := cmdTail.toArray
          inheritEnv := true
          stdoutFd := some ⟨1⟩
          stderrFd := some ⟨2⟩
          graceMs := 150 }
      let res ← runHeavyStepWithAdmission cfg hints opts.stepName cmd timeoutMs opts.ownerRaw ""
      match res with
      | .error e =>
        IO.eprintln (toString e)
      | .ok r =>
        IO.eprintln s!"heavy_step_admitted={r.admitted}"
      return admitExitCode res
  | ["hold-unreadable", home, readyFile, releaseFile] =>
    holdUnreadableClaim home readyFile releaseFile
  | _ =>
    IO.eprintln "Usage: vandv-admit-test <pure|status|run|heavy|hold-unreadable> ..."
    return 2
