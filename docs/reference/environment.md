# Environment Variable Reference

This reference lists every environment variable read, set, allowlisted, or scrubbed by the compiled `vandv` binary (`VandVCLI/`, `VandVShell/`) and its build, install, and verification scripts.

## 1. Runtime Variables Read by `vandv`

| Variable | Default / Fallback | Used By | Semantics & Validation |
| :--- | :--- | :--- | :--- |
| `VANDV_HOME` | `$HOME/.vandv` | All stateful commands, `doctor`, `admit`, `hook`, `migrate` | Owner-only (`0700`) local-filesystem state directory holding `config.yaml`, `state.sqlite3`, `locks/`, `admission/`, `artifacts/`, `repos/`, `worktrees/`, `gates/`, and `backups/`. Must be non-empty, NUL-free, never `/`, and free of `.` or `..` path segments. |
| `HOME` | *(required if `VANDV_HOME` unset)* | `VANDV_HOME` fallback, `git` SSH/HTTPS/signing carve-outs, `gh` | Used to resolve `$HOME/.vandv` when `VANDV_HOME` is unset/empty, to locate the operator's confined symlink-free global gitconfig (`$HOME/.gitconfig`, fallback `$HOME/.config/git/config`) for gate commit identity/signing, and allowlisted into `git` only during explicit remote SSH/GitHub HTTPS operations or operator-signed commits/merges/rebases. |
| `XDG_CONFIG_HOME` | unset | `git` global-gitconfig & GitHub HTTPS carve-outs, `gh` | Used as fallback parent for `$XDG_CONFIG_HOME/git/config` when `$HOME/.gitconfig` is absent (rejecting `..` segments and symlinks), and allowlisted into `git` only during explicit remote GitHub HTTPS auth (and into `gh`). |
| `GH_CONFIG_DIR` | unset | `git` GitHub HTTPS carve-out, `gh` | Allowlisted into `git` strictly during explicit remote GitHub HTTPS `gh auth git-credential` operations and into `gh` subprocesses. |
| `USER`, `LOGNAME` | `"owner"` | `run`, `respond`, `abort`, `eject-change`, `sync`, `gate-escape`, `migrate db` | Default actor ID (`USER` checked first, then `LOGNAME`, sanitized to valid `ActorId` token) when `--actor`/`--owner`/`--author` are omitted. |
| `TMPDIR` | `/tmp` | `Agent`, `Auth`, `Admit`, `Driver`, `Git`, `GitHub`, `Hook`, `Store` | Base directory for ephemeral `0700` I/O capture directories, isolated neutralized agent `cwd`s, and SQLite staging. Must be an absolute, control-free path without `..` or `/` alone; under `disable_project_settings: true`, no ancestor of `TMPDIR` may contain a forbidden workspace marker. |
| `PATH` | `/usr/local/bin:/usr/bin:/bin` (or `/usr/bin:/bin` in `git` subprocesses and `admit-push`) | `Agent`, `Git`, `GitHub`, `Admit`, `Doctor`, `Hook` | Executable search path for `git`, `gh`, configured harness binaries (`agy`), and wrapped `vandv admit` commands. |
| `GH_REPO` | derived from `remote.<name>.url` | `VandVCLI/Context.lean`, `VandVShell/GitHub.lean` | Fallback `owner/repo` slug when the configured Git remote URL is local/non-HTTPS/non-SSH; also allowlisted into `gh`. |
| `GIT_OBJECT_DIRECTORY`, `GIT_ALTERNATE_OBJECT_DIRECTORIES` | unset | `vandv admit-push` (`VandVCLI/Hook.lean`) | Read from Git's `pre-receive` quarantine environment and strictly verified via `resolveConfined` inside `gateDir` before quarantine commit/ancestry checks; unconfined paths fail closed. |

## 2. Nested-Gate Markers (Read & Set by `vandv`)

| Variable | Set By | Effect |
| :--- | :--- | :--- |
| `VANDV_AGENT_TURN` | Set to `1` on every inner agent harness subprocess (`Auth.scrubAgentEnv`) | Causes `vandv run`, `vandv admit-push`, `vandv respond`, `vandv abort`, and `vandv eject-change` to refuse fail-closed as a nested gate turn (`nestedGateContextForbidden` / `nestedAgentEnvironment`). |
| `VANDV_REPO_COMMAND` | Set to `1` on every `commands.*` subprocess (`Auth.scrubRepoCommandEnv`) | Causes nested `vandv` gate entries, push admissions, and Fork 4 Owner commands invoked inside repo scripts to fail closed. |
| `NO_MISTAKES_GATE` | Legacy v1 gate marker | Checked alongside `VANDV_AGENT_TURN` and `VANDV_REPO_COMMAND` so legacy nested gate contexts also fail closed. |

External top-level supervisors must not export these variables when launching `vandv`; inner gate agents must never unset or spoof them.

## 3. Subprocess Credential Scrubbing & Allowlists

### 3.1 Agent Turns & Repository Commands (`VandVShell/Auth.lean`)

Before spawning any checking/fixer agent turn (`scrubAgentEnv`) or repository `commands.*` script (`scrubRepoCommandEnv`), `vandv` captures the ambient environment, forces `GIT_TERMINAL_PROMPT=0` (plus `VANDV_AGENT_TURN=1` or `VANDV_REPO_COMMAND=1`), and unconditionally strips:

- **Exact keys (case-insensitive):** `GH_TOKEN`, `GITHUB_TOKEN`, `GH_ENTERPRISE_TOKEN`, `GITHUB_ENTERPRISE_TOKEN`, `SSH_AUTH_SOCK`, `SSH_AGENT_PID`, `SSH_ASKPASS`, `SSH_ASKPASS_REQUIRE`, `LD_PRELOAD`, `LD_LIBRARY_PATH`, `LD_AUDIT`, `LD_DEBUG`, `GIT_SSH`, `GIT_SSH_COMMAND`, `GIT_ASKPASS`, `GIT_EXEC_PATH`, `GIT_CONFIG_PARAMETERS`, `GIT_CONFIG_COUNT`, `GIT_CONFIG`, `GIT_CONFIG_GLOBAL`, `GIT_CONFIG_SYSTEM`, `GIT_HTTP_EXTRAHEADER`, `GIT_ALLOW_PROTOCOL`, `GIT_EXTERNAL_DIFF`, `GIT_DIR`, `GIT_WORK_TREE`, `GIT_INDEX_FILE`, `GIT_OBJECT_DIRECTORY`, `GIT_ALTERNATE_OBJECT_DIRECTORIES`, `GIT_COMMON_DIR`, `GIT_TEMPLATE_DIR`, `GIT_EDITOR`, `GIT_SEQUENCE_EDITOR`, `GIT_PROXY_COMMAND`, `GIT_PAGER`.
- **Key prefixes (case-insensitive):** `LD_*`, `DYLD_*`, `GIT_CONFIG_KEY_*`, `GIT_CONFIG_VALUE_*`, `VANDV_OWNER_*`.

### 3.2 Hostile-Repo `git` Subprocesses (`VandVShell/Git.lean`)

Every `git` subprocess runs with a strict minimal environment allowlist (base ambient keys `PATH`, `TMPDIR`, `TZ`, `USER`, `LOGNAME`), forcing `LC_ALL=C`, `GIT_TERMINAL_PROMPT=0`, `GIT_CONFIG_NOSYSTEM=1`, `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_NO_REPLACE_OBJECTS=1`, `GIT_NO_LAZY_FETCH=1`, `GIT_GRAFT_FILE=/dev/null`, `GIT_OPTIONAL_LOCKS=0`, `GIT_EDITOR=true`, and `GIT_SEQUENCE_EDITOR=true` (plus `PWD=<cwd>` when absolute), and scrubbing ambient `GIT_*`, `LD_*`, `DYLD_*`, `SSH_AUTH_SOCK`, `HOME`, `XDG_CONFIG_HOME`, `GH_CONFIG_DIR`, `GH_TOKEN`, `GITHUB_TOKEN`, proxy, and editor/hook variables. Two tightly scoped carve-outs apply while preserving `GIT_CONFIG_GLOBAL=/dev/null` and scrubbing all other forbidden variables:

- **Trusted SSH transport or operator-signed gate commits/merges/rebases:** Allowlists ambient `SSH_AUTH_SOCK` and `HOME` only (with `-c core.sshCommand=<resolved-ssh> -o BatchMode=yes` on explicit remote SSH `ls-remote`/`fetch`/`push`, and allowlisted operator signing/identity args read from confined symlink-free `$HOME/.gitconfig` / `$XDG_CONFIG_HOME/git/config` / `$HOME/.config/git/config` on gate commits/merges/rebases).
- **Trusted GitHub HTTPS remote operations (`https://github.com[:443]/<owner>/<repo>` when `gh` is resolved):** Allowlists ambient `HOME`, `XDG_CONFIG_HOME`, and `GH_CONFIG_DIR` only (keeping `GH_TOKEN`/`GITHUB_TOKEN` scrubbed) and appends `-c credential.https://github.com.helper=!<quoted-gh> auth git-credential`.

### 3.3 GitHub CLI `gh` Subprocesses (`VandVShell/GitHub.lean`)

`gh` runs with an explicit allowlist of `30` ambient keys (`PATH`, `HOME`, `USER`, `LOGNAME`, `TMPDIR`, `TEMP`, `TMP`, `LANG`, `LC_ALL`, `LC_CTYPE`, `XDG_CONFIG_HOME`, `XDG_CACHE_HOME`, `XDG_STATE_HOME`, `GH_TOKEN`, `GITHUB_TOKEN`, `GH_ENTERPRISE_TOKEN`, `GITHUB_ENTERPRISE_TOKEN`, `GH_HOST`, `GH_CONFIG_DIR`, `GH_REPO`, `HTTP_PROXY`, `HTTPS_PROXY`, `NO_PROXY`, `http_proxy`, `https_proxy`, `no_proxy`, `SSL_CERT_FILE`, `SSL_CERT_DIR`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE`), unconditionally forcing `GH_PROMPT_DISABLED=1`, `GH_NO_UPDATE_NOTIFIER=1`, and `NO_COLOR=1`, and unconditionally blocking `LD_*`, `DYLD_*`, `GH_DEBUG`, `DEBUG`, and `GIT_*` override keys.

## 4. External Supervisor, Install & Verification Script Variables

| Variable | Consumer | Purpose |
| :--- | :--- | :--- |
| `VANDV_BIN` | External supervisors, `scripts/check-skill-drift.sh`, `make test-supervisor` | Recommended convention pointing to an explicit compiled `vandv` executable path before falling back to `command -v vandv` or `${PREFIX:-$HOME/.local}/bin/vandv` (see [Supervisor Integration](../guides/supervisor-integration.md)). |
| `PREFIX` | `make install`, `make uninstall`, `scripts/install.sh` | Absolute installation prefix (default `$HOME/.local`; binary installed at `${DESTDIR}${PREFIX}/bin/vandv`). Refuses relative paths, `/`, symlinks, and `.`/`..` traversal. |
| `DESTDIR` | `make install`, `make uninstall`, `scripts/install.sh` | Optional absolute staging root prepended to `PREFIX`. |
| `TLA2TOOLS_CACHE`, `XDG_CACHE_HOME` | `spec/check.sh` (`make check-spec`) | Cache location for SHA-256-verified `tla2tools.jar v1.7.4` (default `${XDG_CACHE_HOME:-$HOME/.cache}/vandv/tla2tools-v1.7.4.jar`). |
| `REGULA_FULL` | `make lint`, `make check-specification` | Explicitly unset (`env -u REGULA_FULL lake lint`) so `regula v0.20.1` runs deterministically in `standard-logical` profile. |
| `VANDV_BENCH_BUILD_CACHE` | `scripts/bench-nfr.sh` (`make bench-nfr`, `--self-test`) | Optional owner-only (`0700`), symlink-free absolute cache directory for SHA-256-stamped C helper binaries compiled by `scripts/bench-nfr.sh`. Refuses relative paths, `/`, `.`/`..` segments, symlinks, non-owner/wrong-mode permissions, and unstamped or digest-mismatched cached binaries. |
| `CC` | `csrc/lakefile.lean` (`make build`, `make test-ffi`, `make test-store`), `scripts/bench-nfr.sh` (`make bench-nfr`) | Optional host C11 compiler override (defaults to `cc`) used to build `vandv_posix.c`, `vandv_sqlite.c`, vendored `sqlite3.c`, and NFR benchmark C helpers. |
