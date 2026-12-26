module

public import VandVCLI.Context
public import VandVCLI.Format

open VandVCore
open VandVShell

public section

namespace VandVCLI.Doctor

structure DoctorCheck where
  name : String
  status : String
  detail : String
  deriving @[expose] DecidableEq, @[expose] Repr

def DoctorCheck.toJson (c : DoctorCheck) : JsonValue :=
  .obj
    [ ("name", .str c.name)
    , ("status", .str c.status)
    , ("detail", .str c.detail) ]

def findExistingAncestorAux (cur : String) : Nat → IO (Option String)
  | 0 => pure none
  | fuel + 1 => do
    match ← Posix.lstatPath cur with
    | .ok st =>
      if st.kind == .dir then return some cur
      else if st.kind == .symlink then
        let isDir ← try (System.FilePath.mk cur).isDir catch _ => pure false
        if isDir then return some cur else return none
      else return none
    | .error .notFound =>
      let parent := Posix.parentDirOf cur
      if parent.isEmpty || parent == cur then return none
      else findExistingAncestorAux parent fuel
    | .error _ => return none

def formatOctalMode (mode : UInt32) : String :=
  let n := mode.toNat &&& 0o7777
  let d0 := (n / 512) % 8
  let d1 := (n / 64) % 8
  let d2 := (n / 8) % 8
  let d3 := n % 8
  s!"{d0}{d1}{d2}{d3}"

def checkNofile (nofileLimit? : Option UInt64) : DoctorCheck :=
  match nofileLimit? with
  | some lim =>
    if lim >= 1024 then
      { name := "nofile", status := "ok", detail := s!"RLIMIT_NOFILE raised to {lim}" }
    else
      { name := "nofile", status := "warn", detail := s!"RLIMIT_NOFILE is low ({lim}); raise ulimit -n" }
  | none =>
    { name := "nofile", status := "warn", detail := "unable to query or raise RLIMIT_NOFILE" }

def checkVandvHomeReadOnly (vandvHome : String) : IO (List DoctorCheck) := do
  match ← Posix.lstatPath vandvHome with
  | .error .notFound =>
    match ← findExistingAncestorAux (Posix.parentDirOf vandvHome) 64 with
    | none =>
      return [{ name := "vandv_home", status := "fail", detail := s!"no existing ancestor directory for {vandvHome}" }]
    | some anc =>
      match ← Posix.checkLocalFs anc with
      | .ok () =>
        return [{ name := "vandv_home", status := "ok", detail := "not yet initialized; parent resides on local filesystem (0 files created)" }]
      | .error e =>
        return [{ name := "vandv_home", status := "fail", detail := s!"parent filesystem check failed: {reprStr e}" }]
  | .error e =>
    return [{ name := "vandv_home", status := "fail", detail := s!"lstat failed: {reprStr e}" }]
  | .ok st =>
    if st.kind == .symlink then
      return [{ name := "vandv_home", status := "fail", detail := "VANDV_HOME symlink refused" }]
    if st.kind != .dir then
      return [{ name := "vandv_home", status := "fail", detail := "VANDV_HOME is not a directory" }]
    let mut checks : List DoctorCheck := []
    if st.mode != 0o700 then
      checks := checks ++ [{ name := "vandv_home_mode", status := "fail", detail := s!"expected mode 0700, got octal {formatOctalMode st.mode}" }]
    else
      checks := checks ++ [{ name := "vandv_home_mode", status := "ok", detail := "owner-only mode 0700 verified" }]
    match ← Posix.checkLocalFs vandvHome with
    | .ok () =>
      checks := checks ++ [{ name := "vandv_home_fs", status := "ok", detail := "local non-network filesystem verified" }]
    | .error e =>
      checks := checks ++ [{ name := "vandv_home_fs", status := "fail", detail := s!"local filesystem check failed: {reprStr e}" }]
    let dbPath := Context.joinCliPath vandvHome Store.defaultDbFileName
    match ← Posix.lstatPath dbPath with
    | .error .notFound =>
      checks := checks ++ [{ name := "sqlite_store", status := "ok", detail := "database not yet created" }]
    | .error e =>
      checks := checks ++ [{ name := "sqlite_store", status := "fail", detail := s!"database lstat failed: {reprStr e}" }]
    | .ok dbSt =>
      if dbSt.kind == .symlink || dbSt.kind != .file then
        checks := checks ++ [{ name := "sqlite_store", status := "fail", detail := "state.sqlite3 must be a regular non-symlink file" }]
      else if dbSt.mode != 0o600 then
        checks := checks ++ [{ name := "sqlite_store", status := "fail", detail := s!"state.sqlite3 expected mode 0600, got octal {formatOctalMode dbSt.mode}" }]
      else
        checks := checks ++ [{ name := "sqlite_store", status := "ok", detail := "state.sqlite3 regular file mode 0600 verified" }]
    let cfgPath := Context.joinCliPath vandvHome "config.yaml"
    match ← Posix.lstatPath cfgPath with
    | .error .notFound =>
      checks := checks ++ [{ name := "global_config", status := "ok", detail := "using defaults (config.yaml absent)" }]
    | .error e =>
      checks := checks ++ [{ name := "global_config", status := "fail", detail := s!"config.yaml lstat failed: {reprStr e}" }]
    | .ok _ =>
      match ← Agent.loadGlobalConfig cfgPath with
      | .ok _ =>
        checks := checks ++ [{ name := "global_config", status := "ok", detail := "config.yaml decoded cleanly" }]
      | .error e =>
        checks := checks ++ [{ name := "global_config", status := "fail", detail := s!"config.yaml invalid: {reprStr e}" }]
    return checks

def checkToolExecutable (name exe : String) (required : Bool) : IO DoctorCheck := do
  match ← Agent.resolveExecutable exe with
  | .ok resolved =>
    return { name := name, status := "ok", detail := s!"found {resolved}" }
  | .error _ =>
    if required then
      return { name := name, status := "fail", detail := s!"required executable '{exe}' not found on PATH" }
    else
      return { name := name, status := "warn", detail := s!"optional executable '{exe}' not found on PATH" }

def checkRepoReadOnly (opts : DoctorOptions) (vandvHome : String) : IO (List DoctorCheck) := do
  match ← Context.findRepoRoot opts.repoPath with
  | .error msg =>
    return [{ name := "repo", status := "fail", detail := msg }]
  | .ok none =>
    return [{ name := "repo", status := "ok", detail := "not inside a git repository" }]
  | .ok (some root) =>
    match ← Context.resolveRepoContextFast root opts.remote with
    | .error msg =>
      return [{ name := "repo", status := "fail", detail := msg }]
    | .ok ctx =>
      let mut checks : List DoctorCheck :=
        [{ name := "repo_git_config", status := "ok", detail := s!"repo '{ctx.repoId.value}' passed hostile-config allowlist scan" }]
      let defBranch ← match ← Context.detectDefaultBranch ctx opts.defaultBranch with
        | .ok b => pure b
        | .error _ => pure "main"
      match ← Git.revParseCommit {} ctx.layout.repoDir ("refs/heads/" ++ defBranch) with
      | .ok sha =>
        match ← Git.readTrustedRegularBlob {} ctx.layout.repoDir sha repoConfigFileName with
        | .ok _ =>
          checks := checks ++ [{ name := "repo_policy", status := "ok", detail := s!"{repoConfigFileName} present as regular blob on {defBranch}" }]
        | .error _ =>
          checks := checks ++ [{ name := "repo_policy", status := "warn", detail := s!"{repoConfigFileName} not found on local {defBranch}" }]
      | .error _ =>
        checks := checks ++ [{ name := "repo_policy", status := "warn", detail := s!"default branch '{defBranch}' not present locally" }]
      match Context.resolveGatePushDir vandvHome ctx.repoId with
      | .ok gateDir =>
        let hookPath := Context.joinCliPath gateDir "hooks/pre-receive"
        match ← Posix.lstatPath hookPath with
        | .ok st =>
          if st.kind == .symlink then
            checks := checks ++ [{ name := "gate_hook", status := "fail", detail := "pre-receive hook symlink refused" }]
          else if st.kind == .file && (st.mode &&& 0o100) != 0 then
            checks := checks ++ [{ name := "gate_hook", status := "ok", detail := "stage-and-prompt pre-receive hook installed" }]
          else
            checks := checks ++ [{ name := "gate_hook", status := "warn", detail := "pre-receive hook present but not executable regular file" }]
        | .error .notFound =>
          checks := checks ++ [{ name := "gate_hook", status := "ok", detail := "gate hook not yet initialized (run 'vandv init')" }]
        | .error e =>
          checks := checks ++ [{ name := "gate_hook", status := "fail", detail := s!"pre-receive hook lstat failed: {reprStr e}" }]
      | .error e =>
        checks := checks ++ [{ name := "gate_hook", status := "fail", detail := e }]
      return checks

def runDoctor (opts : DoctorOptions) (nofileLimit? : Option UInt64) : IO UInt32 := do
  let vandvHome ← match ← Context.resolveVandvHomeCli with
    | .ok h => pure h
    | .error msg => return ← Format.emitError opts.json nofileLimit? exitFailed msg
  let homeChecks ← checkVandvHomeReadOnly vandvHome
  let gitCheck ← checkToolExecutable "git" "git" true
  let ghCheck ← checkToolExecutable "gh" "gh" false
  let harnessExe ←
    match ← Context.loadGlobalConfigReadOnly vandvHome with
    | .ok gcfg => pure (gcfg.antigravity.pathOverride.getD "agy")
    | .error _ => pure "agy"
  let harnessCheck ← checkToolExecutable "harness" harnessExe false
  let repoChecks ← checkRepoReadOnly opts vandvHome
  let allChecks := [checkNofile nofileLimit?] ++ homeChecks ++ [gitCheck, ghCheck, harnessCheck] ++ repoChecks
  let healthy := !allChecks.any (fun c => c.status == "fail")
  let payload : JsonValue :=
    .obj
      [ ("healthy", .bool healthy)
      , ("vandv_home", .str vandvHome)
      , ("nofile_limit", match nofileLimit? with | some n => JsonValue.ofNat n.toNat | none => .null)
      , ("checks", .arr (allChecks.map DoctorCheck.toJson)) ]
  Format.emitView opts.json payload
  return if healthy then exitOk else exitFailed

end VandVCLI.Doctor
