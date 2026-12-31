# `vandv` Technical Specification (`SPEC.md`)

This document is the normative engineering specification for `rbeauchamp/vandv`. It defines the architecture, formal verification surfaces, shell isolation invariants, persistence and locking protocols, configuration grammar, CLI/JSON/TOON contracts, pluggable `Harness` and `Host` contributor interfaces, and explicit Trusted Computing Base (TCB) realizing the Owner Contract in [INTENT.md](INTENT.md) and the conceptual schema in [docs/concepts/domain-model.md](docs/concepts/domain-model.md).

Where another file owns a specialized specification, this document summarizes the normative contract and links to the SSOT listed in [CONTRIBUTING.md](CONTRIBUTING.md#documentation-ssot-ownership-map).

## 1. Architecture: Pure Lean 4 Core & Logic-Free Imperative Shell

`vandv` is compiled with pinned Lean 4 (`leanprover/lean4:v4.37.1` in `lean-toolchain`) with `autoImplicit = false`, `relaxedAutoImplicit = false`, and `warningAsError = true`.

### 1.1 Production `Init`/`Std`-Only Boundary

Every shipped library and executable depends strictly on Lean `Init` and `Std` (never importing `Lean` or `Lake`):

| Target / Package | Role | Allowed Root Imports | Verification Surface |
| :--- | :--- | :--- | :--- |
| `VandVCore` (`VandVCore/`) | Pure, total, immutable functional kernel: domain types, closed enums, zero-anchor YAML and JSON parsers, total boundary decoders, SM1/SM2 transition kernel (`step`), snapshot rehydration (`replaySnapshot`), and read-only projections (including `projectSM1Standing` and `projectAuthorResweepCandidate`) | `{VandVCore, Init, Std}` | Machine-checked Lean 4 theorems (`O1`–`O17`, `18` witnesses), `vandv-audit`, `regula`, `lean-no-comments`, `spec-check` (`specification/tools/check.lean`, via `make check-specification`). **Zero unit/property tests permitted inside `VandVCore/`.** |
| `VandVFFI` (`csrc/VandVFFI/`, `csrc/`) | Minimal zero-logic POSIX C shim (`vandv_posix.{c,h}`) and parameterized vendored SQLite `3.55.0` FFI (`vandv_sqlite.{c,h}`, `csrc/sqlite3/`, compiled with `-Oz -fvisibility=hidden` and strict C11 warning/stack-protector flags in `csrc/lakefile.lean`) | `{VandVFFI, Init, Std}` | C ASan/UBSan (+LSan on Linux) and Lean FFI OS/SQLite integration suites (`make test-ffi`, `make test-store`, `make check-sqlite-pin`). |
| `VandVShell` (`VandVShell/`) | Logic-free effect interpreter: SQLite WAL store and codec, `FailFast` leases and terminal-only GC, `flock` heavy-step admission, Fork 4 Owner auth and env scrubbing, hostile-repo Git/custody, `Harness` (`Agent.lean`) and `Host` (`Host.lean`, `GitHub.lean`), effect-interpreter `Driver`, and one-shot v1 custody/config migration (`Migrate.lean`) | `{VandVCore, VandVShell, VandVFFI, Init, Std}` | Static anti-logic guard (`make check-shell-boundaries`), TLA+/TLC models (`make check-spec`), real multi-process OS/Git/SQLite/Driver/migration tests (`test-admit`, `test-agent`, `test-git`, `test-forge`, `test-locks`, `test-driver`, `test-migrate`). |
| `VandVCLI` / `vandv` (`VandVCLI/`) | Unified headless CLI parser, deterministic TOON/JSON renderer, cold read-only `doctor`/`status`/`logs`/`stats`, stage-and-prompt `init`/`admit-push` hook, `respond`/`abort`/`eject-change`/`gate-escape`/`sync`/`gc`/`migrate` | `{VandVCore, VandVShell, VandVCLI, VandVFFI, Init, Std}` | Compiled-binary black-box suites (`make smoke`, `make test-cli`, `make test-e2e`, `make test-supervisor`, `make test-install`, `make bench-nfr`, `make check-skill-drift`, `make check-release-contract`) and `Execution.Read.checkStrictWith` IR reachability. |
| `VandVAudit` / `vandv-audit` *(dev-only)* | Static soundness and import-boundary auditor (`--self-test` + full audit) | Permitted to `import Lean` | Never linked into `vandv` (`nm -g` release check verifies zero `Lean`/`Lake`/`VandVAudit` module initializers and zero `Lake`/`VandVAudit` symbols). |

### 1.2 Non-Functional Runtime Targets

- **Binary footprint:** Shipped `vandv` executable `<= 10 MiB` (`10,485,760` bytes), compiled with `-Oz` and `-flto=thin` plus link-time stripping (`lakefile.toml`, `csrc/lakefile.lean`) and enforced by `make smoke`, `make bench-nfr` (`scripts/bench-nfr.sh --require-audit`, also verifying `{Init, Std, VandVCore, VandVShell, VandVCLI, VandVFFI}`-only module initializers and zero forbidden `Lean`/`Lake`/`VandVAudit` symbols via `nm -g`, plus `vandv-audit`), `make check-release-contract`, `scripts/install.sh`, `.github/workflows/ci.yml`, and `.github/workflows/release.yml`.
- **Warm latency, WAL & liveness benchmarks:** `< 20 ms` warm CLI start (`--version` / `capabilities --json`), `< 50 ms` cold/warm read-only `vandv status --json` (`O_RDONLY` `flock` probe-before-read, `0` files created cold) and warm `vandv stats --fv --json`, durable SQLite WAL (`WAL+FULL+fullfsync`) `gate-escape` commit (`<= 500 ms` median) and `>= 250`-run `migrate db` (`<= 10,000 ms` with parity), `0700`/`0600` custody permissions, `FailFast` contention (exit `11`), zero false-dead lock probes, zero leaked child processes, and zero orphaned `run-*.lock` files after `vandv gc` — enforced cross-platform by `make bench-nfr` (`scripts/bench-nfr.sh --require-audit`) and `.github/workflows/ci.yml` (with deterministic self-tests in `make check-hygiene` and CI `hygiene-and-secrets`).
- **Cross-platform parity:** Native builds, audits, runtime/FFI/SQLite/Git/E2E/install tests, TLA+/TLC models, and NFR benchmarks (`scripts/bench-nfr.sh --require-audit`) run on `darwin-arm64` (macOS Apple Silicon) and `linux-x86_64` (Ubuntu 24.04+) across pull requests, signed-tag releases (`workflow_call`), weekly scheduled `main` drift checks, and local `make check`; OS-independent Lean static/specification checks (`regula`, `lean-intent`, `lean-no-comments`) run in required `verify (ubuntu-24.04)` in CI and locally on both platforms via `make check` (redundant post-merge `verify` reruns on `push` to `main` are skipped because strict zero-bypass squash-only PR checks already verified the exact tree, while `lint-workflows` and `hygiene-and-secrets` still run on every `push` to `main`).
- **Zero tracked Python & zero Lean comments:** `git ls-files ':(icase)*.py'` is empty (`make check-hygiene`), and all tracked `.lean` files across root and `specification/` maintain `0 comment(s), 0 line(s)` under pinned `rbeauchamp/lean-no-comments` `v0.7.1` (`make check-comments`).

## 2. Formal Obligations (`O1`–`O17`), Witnesses & Static Purity Audit

### 2.1 Core Soundness Obligations (`VandVCore/Obligations.lean`)

All `17` obligations are proved unconditionally in `VandVCore/Proofs/ObligationsClosed.lean` over `Reachable` / `NonOwnerReachable` states strictly on `[propext, Classical.choice, Quot.sound]`, paired with `18` constructive reachability witnesses in `VandVCore/Proofs/Witnesses.lean` proving every universal obligation non-vacuous (`O2` carries two witnesses: `witness_o2_mint` and `witness_o2_step`):

| ID | Obligation & Theorem (`ObligationsClosed.lean`) | Witness(es) (`Witnesses.lean`) | Normative Guarantee |
| :--- | :--- | :--- | :--- |
| `O1` | `ReplaySnapshotEquivalence` (`o1_replaySnapshotEquivalence`) | `witness_o1` | Replaying a snapshot + tail equals full journal replay from `init`, and every applied journal entry increments `seqNo` by `1`. |
| `O2` | `NoUnattendedOwnerAuthority` (`o2_noUnattendedOwnerAuthority`) | `witness_o2_mint`, `witness_o2_step` | Unattended automation can never mint `OwnerAuthorityProof` or execute `ownerDecided`; explicit interactive human/coordinator authority is reachable. |
| `O3` | `AuthorFixerSeparation` (`o3_authorFixerSeparation`) | `witness_o3` | Authors and fixers cannot mint coordinator or independent-checker proofs or self-certify `Eliminated Upstream` (Fork 5a); `repairCommitLanded` monotonically records every fixer into `ChangeRecord.authorsAndFixers` and `RepoLedger.changeAuthors`. |
| `O4` | `IrreversibleDeferralExpiry` (`o4_irreversibleDeferralExpiry`) | `witness_o4` | Once a `DefectSource` enters `deferredExpired`, no reachable `step` transition can ever return it to `deferredActive`. |
| `O5` | `FalsifiedEliminationNoDefer` (`o5_falsifiedEliminationNoDefer`) | `witness_o5` | Once a `DefectSource` enters `eliminationFalsified`, it cannot downgrade into `deferredActive`. |
| `O6` | `SameChangeSiblingDeadlockFreedom` (`o6_sameChangeSiblingDeadlockFreedom`) | `witness_o6` | A clean `N = 1` same-Change sibling defect preserves an active deferral without falsely expiring it, whereas a distinct-Change occurrence immediately expires the deferral. |
| `O7` | `VerifyNoGoZeroFindingSM1Isolation` (`o7_verifyNoGoZeroFindingSM1Isolation`) | `witness_o7` | A `verify` `no-go` verdict with zero confirmed defects leaves `ledger.sm1` untouched and parks for Owner review (zero synthetic verdict findings). |
| `O8` | `CleanNoSurfaceApprovalClearsVerifyRecheck` (`o8_cleanNoSurfaceApprovalClearsVerifyRecheck`) | `witness_o8` | Approving `approveCleanNoSurface` removes `.verify` from `pendingRecheck` and never loops back into `resumeSweepStep .verify`. |
| `O9` | `IdempotentEffectSettlement` (`o9_idempotentEffectSettlement`) | `witness_o9` | Redelivering `effectCompleted` or `reconcilePendingEffect` for an already-settled `IdempotencyKey` returns `.idempotentNoOp s` without appending a journal row. |
| `O10` | `NeutralizationFailClosed` (`o10_neutralizationFailClosed`) | `witness_o10` | Under `disable_project_settings: true`, any fixer turn, inside-repo `cwd`, ancestor workspace marker, checkout overlay, resumed session, or non-allowlisted flag fails closed before launch, and core never emits `.fixerRepair` under `invokeNeutralizedAgent`. |
| `O11` | `CleanSetImmunity` (`o11_cleanSetImmunity`) | `witness_o11` | A clean ChangeSet (`defects = []`, `stagedClosures = []`) advances directly to `afterPublishFacts` even when `ledger.sm1` contains reserved Owner-debt states. |
| `O12` | `NonOwnerProgressWitness` (`o12_nonOwnerProgressWitness`) | `witness_o12` | A complete clean gate run reaches `.cleanPass` via `NonOwnerReachable` transitions with zero Owner intervention. |
| `O13` | `ClosedDefectLandingInvariant` (`o13_closedDefectLandingInvariant`) | `witness_o13` | No run enters publish, attestation, push, CI, or terminal pass phases with non-empty `stagedClosures`, unclosed defects, invalid SM1 standing, or active chronic churn. |
| `O14` | `CustodyAndPrePushAttestationSafety` (`o14_custodyAndPrePushAttestationSafety`) | `witness_o14` | Every `pushWithSafety` command carries a non-empty valid `refs/vandv/archive/...` ref, clean worktree evidence, and (whenever `existingPr` is `some`) a settled `prePushAttest` effect before push. |
| `O15` | `NoPrematureSM1Mutation` (`o15_noPrematureSM1Mutation`) | `witness_o15` | Non-owner `submitClosureProposals` stages closures for independent re-verification without prematurely flipping `SM1State.defectDetected` to `eliminatedUpstream` or `deferredActive`. |
| `O16` | `MultiChangeBatchRecurrence` (`o16_multiChangeBatchRecurrence`) | `witness_o16` | Two distinct `ChangeId`s hitting the same `DefectSource` inside one batched ChangeSet produce two distinct `ChangeDefect`s, advance `totalDistinctOccurrences >= 2`, and expire any standing `deferredActive` deferral. |
| `O17` | `AuthorResweepFailClosed` (`o17_authorResweepFailClosed`) | `witness_authorResweep` | Non-owner `authorResweep` rejects every non-resweepable or reserved Owner trigger and unchanged `head_sha` (including `parkedHead`, initial `submittedHead`, and prior `resweepSubmittedHeads`), atomically records all `authorActors` into `br.changes` and `ledger.changeAuthors` (preserving existing `ChangeId`s, `resweepSubmittedHeads`, and `sm1` before emitting write-ahead `prepareResweepWorktree`), parks unsafe/unprepared resweep worktrees on `.resumeResweepPrepare` (zero rework increment, zero `resweepSubmittedHeads` pollution, zero bypass into sweep), preserves worktree custody across `.resumeResweepPrepare` aborts (zero automatic `cleanupWorktree`), degrades custody cleanliness off `.clean` on `.afterResweepWorktree` `effectFailed`, records observed head and cleanliness on `.resweepWorktreeObserved` reconciliation, and on clean prepared settlement records `targetHead` in `resweepSubmittedHeads` (for both repeat-head rejection and pre-push containment), increments `totalFixReworkRounds`, enforces `protectedPathModified`, and forces full `CheckStep.allCore` re-sweep at the new head. |

### 2.2 Static Soundness Audit (`vandv-audit`) & `regula`

- **`vandv-audit` (`make audit`):** Runs `--self-test` (positive and negative probes verifying every rejection check fires) followed by a full environment audit enforcing:
  - `VandVCore` imports strictly within `{VandVCore, Init, Std}`; production shell/CLI imports strictly within `{VandVCore, VandVShell, VandVCLI, VandVFFI, Init, Std}`.
  - Transitive axiom set strictly within `[propext, Classical.choice, Quot.sound]` (rejecting `sorryAx`, custom axioms, `Lean.ofReduceBool`, and `Lean.trustCompiler`).
  - Zero `unsafe`, `partial`, `opaque`, `@[implemented_by]`, `@[extern]`, `@[init]`, `IO`/`BaseIO`/`EIO`/`EST`, `panic`/`*!`, or `dbgTrace` in `VandVCore` (outside structurally verified compiler-generated `ctorIdx` and `_unsafe_rec` helpers).
- **`rbeauchamp/regula` (`v0.20.1`, `make lint`):** Runs `env -u REGULA_FULL lake lint` in `standard-logical` profile across root and `specification/`.

## 3. Isolated `lean-intent` Specification Gate (`specification/`)

The standalone Lake package `specification/` (`vandv_specification`, pinning `rbeauchamp/lean-intent` `v0.9.0` and `regula` `v0.20.1`) adds zero dependency weight to shipped `vandv`. Running `make check-specification` executes `spec-check --self-test` and `spec-check`, enforcing all seven fail-closed verification surfaces documented in [specification/README.md](specification/README.md):

1. **Cone independence (`Cone.requireIndependent`):** Excludes all non-trivial `VandVCore.Decoders*` and `VandVCore.Step*` definitions from the definition cone of `kernelStepRecord` and `replaySnapshotRecord`.
2. **CodeAudit scan (`CodeAudit.requireCodes`):** Audits every dynamically discovered `VandVSpecification.*` module.
3. **Retired-`OwnersLog` guard (`Confirmation.Read.declaredIn`):** Rejects any in-Lean `LeanIntent.OwnersLog`; genuine recorded human confirmations live in [specification/confirmation.md](specification/confirmation.md) and [INTENT.md](INTENT.md).
4. **Implementation registration (`Implementation.Read.check`):** Verifies both `kernelStepDeliverable` (`VandVCore.step`) and `replaySnapshotDeliverable` (`VandVCore.replaySnapshot`) are registered and fulfilled.
5. **Package-scoped required obligations (`Required.Read.check`):** Audits adequacy (`O2`, `O2Run`, `O3`, `O4`, `O5`, non-degenerate `¬ O5 .eq`, adversarial attack rejections), all `21` mechanized blind-case theorems (`VandVSpecification/BlindComparison.lean`), and all `17` `O1`–`O17` core obligation links.
6. **Strict compiled IR execution reachability (`Execution.Read.checkStrictWith` + `--internal-worker-executable`):** Isolates each executable's `Lean.importModules` probe in a sequential short-lived worker subprocess via `Execution.Read.inspectVia` and proves `VandVCore.step` and `VandVCore.replaySnapshot` are reached in compiled IR of the shipped `vandv` production binary (never exempting `vandv`) and `vandv-core-smoke`, keeping explicit exemptions strictly to `vandv-audit` and the `11` dev-only test executables (see [specification/README.md](specification/README.md#verification-gate)).
7. **Standard-axiom and scope-boundary audit:** Audits every `.defnInfo` and `.thmInfo` across all `VandVSpecification.*` modules and all `30` production `VandVShell` / `VandVCLI` modules strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, custom axioms, or `opaque` declarations.

## 4. TLA+/TLC Shell-Protocol Models (`spec/`)

Concurrency, lock ordering, crash reconciliation, rebase-sequencer guarding, and cold-start status probing are model-checked by `bash spec/check.sh` (`make check-spec`) using SHA-256-verified `tla2tools.jar v1.7.4` (`-workers 1 -fp 0 -seed 1`):

- **Mandatory deadlock checking:** Every `spec/tla/*.cfg` must explicitly declare `CHECK_DEADLOCK TRUE` (verified after stripping both `\*` and nested `(* ... *)` comments).
- **3 deadlock-free baselines:** `BaselineFailFast.cfg` (`ShellProtocol.tla`), `BaselineRebaseRecovery.cfg` (`RebaseRecovery.tla`), and `BaselineStatusProbe.cfg` (`StatusProbe.tla`).
- **8 deliberate fault-injection falsifications** asserting exact counterexample exit codes (`11` for TLC deadlock, `12` for invariant violation) and invariant names:
  1. `Fault403LockUnlink.cfg` -> `NoSplitLockOrOrphanLease` (exit `12`)
  2. `Fault408SiblingCollision.cfg` -> real TLC deadlock (exit `11`)
  3. `Fault409GlobalVerdictKey.cfg` -> `NoVerdictSM1Pollution` (exit `12`)
  4. `FaultRT08ParkedPreemption.cfg` -> `SingleNonTerminalRunPerBranch` (exit `12`)
  5. `FaultRT08CrashedPreemption.cfg` -> `NoNewRunOverCrashedPendingEffect` (exit `12`)
  6. `FaultRT08PushedRunStranded.cfg` -> `NoPushedRunStrandedBySibling` (exit `12`)
  7. `FaultRT07TruncatedRebase.cfg` -> `NeverCommitTruncatedRebase` (exit `12`)
  8. `FaultRT17StatusToctou.cfg` -> `NeverMisclassifyLiveWriterAsDead` (exit `12`)
- **Completeness & negative probes:** `spec/check.sh` enforces exact 1:1 parity between executed configs and `spec/tla/*.cfg` on disk and runs disposable-temp guard probes. See [spec/shell-contract.md](spec/shell-contract.md) for the full anti-logic shell contract.

## 5. Hostile-Repository Git & Agent Neutralization

Target branches, working trees, `.git/config`, submodules, and workspace instruction files are untrusted input.

### 5.1 `GitEffect` Isolation (`VandVShell/Git.lean`, `VandVShell/Custody.lean`)

- **Closed config-key and remote-URL allowlists:** Before `worktree add`, `fetch`, or untrusted worktree operations, `vandv` parses `.git/config`, `config.worktree`, populated submodules, and `<commonDir>/modules` (recursive depth `<= 8`) and rejects any key outside the closed safe allowlist (which includes subsection-scoped `branch.{remote,merge,rebase,description,pushremote,vscode-merge-base}`, `remote.*` transport/refspec keys, and safe non-subsection `core.*` / `user.*` / `commit.*` keys while rejecting `include.*`, `includeIf.*`, `http.*`, `gc.*`, `filter.*`, `diff.*`, `credential.*`, `alias.*`, `protocol.*`, `gpg.*.program`, `remote.*.uploadpack/receivepack/proxy`, etc.; see [spec/shell-contract.md](spec/shell-contract.md#2-giteffect-invariants-hostile-target-repository)), legacy `remotes/` or `branches/` directories, symlinks, and non-allowlisted remote URLs (`<helper>::<addr>`, `~` paths, unsupported schemes).
- **Subprocess neutralization, operator signing & GitHub HTTPS auth:** Every `git` invocation passes explicit `-c` overrides (`core.hooksPath=/dev/null`, `core.fsmonitor=false`, `core.sshCommand=/usr/bin/false` except explicit remote SSH with `-o BatchMode=yes`, `commit.gpgsign=false`, `protocol.allow=never` except explicit remote operations, `submodule.recurse=false`, `push.followTags=false`, `core.protectHFS=true`, `core.protectNTFS=true`, etc.) and a strict environment allowlist (`GIT_TERMINAL_PROMPT=0`, `GIT_CONFIG_NOSYSTEM=1`, `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_NO_REPLACE_OBJECTS=1`, `GIT_NO_LAZY_FETCH=1`, `GIT_GRAFT_FILE=/dev/null`). Strictly on gate-created commits, merges, and rebases, operator identity (`user.name`, `user.email`) and signing settings (`commit.gpgsign`, `gpg.format` in `{openpgp,ssh,x509}`, `user.signingkey`, `gpg.program`, `gpg.ssh.program`, `gpg.ssh.defaultKeyCommand`) are read via a closed-allowlist INI reader from the operator's confined symlink-free global gitconfig (`$HOME/.gitconfig`, falling back to `$XDG_CONFIG_HOME/git/config` or `$HOME/.config/git/config`) — never from target `.git/config`. Strictly on explicit remote `ls-remote`/`fetch`/`push` operations authorizing `https://github.com[:443]/<owner>/<repo>` when `gh` is resolved, `-c credential.https://github.com.helper=!<quoted-gh> auth git-credential` is appended with `HOME`, `XDG_CONFIG_HOME`, and `GH_CONFIG_DIR` allowlisted while keeping `GIT_CONFIG_GLOBAL=/dev/null` and `GH_TOKEN`/`GITHUB_TOKEN` scrubbed.
- **Trusted-ref regular-blob policy reads:** `.vandv.yaml`, `pr.template`, `ignore_patterns`, `protected_paths`, `review.path_instructions`, `commands.*`, and `no_ci` are verified via `git ls-tree` to be regular blobs (`100644`/`100755`, rejecting symlinks `120000` and gitlinks `160000`) at the pinned freshly fetched default-branch commit SHA and read exclusively via `git cat-file`.
- **In-progress sequencer detection & containment:** Cleanliness probes detect `.git/rebase-merge`, `.git/rebase-apply`, `MERGE_HEAD`, `CHERRY_PICK_HEAD`, and `REVERT_HEAD`. Before `vandv run` enters SQLite on a branch without an active or non-terminal run (preserving `FailFast` exit `11` precedence), a read-only pre-entry remote containment preflight (`Custody.probePreEntryRemoteContainment` delegating to `VandVCore.decodePreEntryContainment`) checks whether `<remote>/<branch>` already exists and fails all four containment conditions (`remoteHead == submittedHead`, `isAncestor(remoteHead, submittedHead)`, `isAncestor(remoteHead, targetDefaultBaseSha)`, `identicalTree(remoteHead, submittedHead)`), failing fast with `branch`, `submitted_head`, `remote_head`, and recovery guidance. Guarded pushes (`O14`) continue to require clean worktrees, non-recovery containment evidence (`ancestorOfTarget`, `identicalTreePreserved`, or `exactSubmittedOrLastPushedHead`), an archive ref under `refs/vandv/archive/...`, pre-push attestation when a PR already exists, and compare-and-swap `--force-with-lease`.

### 5.2 `AgentEffect` Neutralization & Fork 4 Owner Auth (`VandVShell/Agent.lean`, `VandVShell/Auth.lean`)

- **Outside-repo isolated `cwd`:** When `disable_project_settings: true`, read-only turns (`readOnlyReview`, `readOnlyVerify`, `readOnlyDocument`, `readOnlyLint`, `readOnlyRca`) execute inside a freshly created `0700` empty temporary directory strictly outside the target worktree. Before launch, `vandv` walks every ancestor directory via `O_NOFOLLOW` + `(dev, ino)` verification and fails closed if any of the `7` case-insensitive forbidden workspace markers exist: `.git`, `AGENTS.md`, `GEMINI.md`, `.agents`, `.agent`, `_agents`, `_agent`.
- **Zero checkout overlays & external fixer park:** `vandv` never renames or hides instruction files inside the target worktree. Under `disable_project_settings: true`, in-gate mutating fixer turns are refused fail-closed (`O10`), parking cleanly with `ParkingReason.externalFixRequired` for owner-driven remediation (`vandv respond --action fix --external`).
- **Post-turn immutability, SM1-grounded prompts & process-group reaping:** Every read-only turn snapshots `HEAD`, symbolic ref, `git status --porcelain=v1 -uall --ignored=no`, staged/unstaged binary diffs, and confined untracked file digests before and after execution, failing closed on any mutation. `buildDocumentPrompt` enforces strictly read-only factual documentation checks (`auto_edit_kind: null`, `modified_paths: []`, routing any confirmed defect to RCA and independent repair), and `buildRcaPrompt` grounds RCA closure proposals in live core `projectSM1Standing` state (`SM1StandingView`) and configured `fixer_actor`. All child processes run in isolated process groups (`setpgid`) with explicit bounded timeouts (`heavy_work.default_timeout` in `~/.vandv/config.yaml`, default `30m` = `1,800,000` ms, validated positive and `<= 31,536,000,000` ms, wired into `admitConfig.defaultTimeoutMs`, `repoCommandTimeoutMs`, and `agentTimeoutMs`; per-step `.vandv.yaml` `heavy_steps.<step>.timeout` overrides `repoCommandTimeoutMs` for matching heavy steps while `heavy_steps.<step>.limit` populates `vandv admit` claim/waiter `limit` records; `ciPollIntervalMs = 15000`; `maxDriverSteps = 512`) and `SIGTERM -> grace -> SIGKILL` (`killpg`) reaping.
- **Fork 4 interactive Owner auth & credential scrubbing:** `vandv respond`, `vandv abort`, and `vandv eject-change` require an interactive stdin TTY and controlling TTY, zero nested-gate environment markers (`VANDV_AGENT_TURN`, `VANDV_REPO_COMMAND`, `NO_MISTAKES_GATE`), a continuous process-ancestry chain reaching init root (`depth <= 64`), and zero blocked ancestor commands (`vandv`, `no-mistakes`, `agy`, `claude`, `codex`, `gemini`, `aider`, `opencode`, `acpx`, `cursor-agent`, `copilot-agent`). Agent and `commands.*` subprocesses run with credentials (`GH_TOKEN`, `GITHUB_TOKEN`, `SSH_AUTH_SOCK`, etc.), dynamic linker vars (`LD_*`, `DYLD_*`), and Git override vars scrubbed (see [docs/reference/environment.md](docs/reference/environment.md)).

## 6. Zero-Daemon `FailFast` Locking, WAL Store & Crash Recovery

### 6.1 Directory Layout & Local Custody Permissions

All local state resides under `VANDV_HOME` (default `$HOME/.vandv`), verified to live on a local non-network filesystem (`MNT_LOCAL` on macOS; non-NFS/SMB/FUSE magic allowlist on Linux). Directories use mode `0700`; SQLite databases, `-wal`/`-shm` sidecars, locks, configs, backups, and logs use mode `0600` without mutating process-wide `umask`:

```text
$VANDV_HOME/ (0700)
├── config.yaml                 # Optional global operator configuration (0600)
├── state.sqlite3               # Vendored SQLite 3.55.0 WAL store (0600; + -wal/-shm)
├── locks/                      # Flat SHA-256 kernel flock leases (0700)
│   ├── branch-<sha256>.lock    # Permanent per-(repo, branch) lease (never unlinked)
│   ├── run-<sha256>.lock       # Per-(repo, run_id) lease (terminal-only GC unlink)
│   ├── repo-<sha256>.lock      # Permanent leaf RepoLedger commit lease (never unlinked)
│   ├── gc.lock                 # GC coordinator lease (never unlinked)
│   └── migrate.lock            # Migration coordinator lease (never unlinked)
├── admission/                  # Standalone zero-daemon flock memory claims & FIFO waiters
├── artifacts/                  # Confined per-run step artifact logs (reaped by terminal GC)
├── repos/<repo-key>.git/       # Hook-disabled bare worktree repo (core.hooksPath=/dev/null)
├── worktrees/<repo-key>/       # Isolated disposable gate worktrees
├── gates/<repo-key>.git/       # Push-gate bare repo with 0700 hooks/pre-receive
└── backups/                    # Verified 0600 pre-migration SQLite backups
```

### 6.2 Global Lock Order, `FailFast` Concurrency & Terminal-Only GC

- **Fixed global lock acquisition order (`VandVShell/Locks.lean`):**
  1. `branch-<sha256>.lock` (`LOCK_EX | LOCK_NB` for `vandv run` and `vandv sync`; blocking `LOCK_EX` for `vandv respond`, `vandv abort`, and `vandv eject-change`).
  2. `run-<sha256>.lock` (`LOCK_EX`).
  3. Leaf-level `repo-<sha256>.lock` (short-lived for SQLite WAL transactions so independent branches on the same repository execute concurrently).
- **Inode verification (`fstat == stat`):** Every acquired `LOCK_EX` or `O_RDONLY` `LOCK_SH | LOCK_NB` probe verifies `fstat(fd).st_dev == stat(path).st_dev && fstat(fd).st_ino == stat(path).st_ino`.
- **`FailFast` same-branch concurrency:** Contending `vandv run` exits immediately with exit `11` if `branch-<sha256>.lock` is held or if `BranchRunState` contains any non-terminal run (`working`, `parked`, or crashed `dead`), with one kernel-proved non-owner re-entry exception (`O17`): when the incumbent run is parked on `ParkedResumeTarget.resumeTwoPartClosure` strictly on non-reserved `autoFixBudgetExhausted` or `boundedEffortExhausted` (zero reserved Owner triggers, zero reserved/recurring SM1 defects, zero waiving staged closures, zero unfixed staged head matches, and clean pipeline custody) and local `HEAD` has cleanly advanced past `parkedHead`, `submittedHead`, and prior `resweepSubmittedHeads`, `projectAuthorResweepCandidate` + `InputEvent.authorResweep` re-sweeps the incumbent run in place under `branch.lock` -> `run(incumbent.runId).lock` (failing closed with exit `1` on actor-certifier conflicts inside `handleAuthorResweep`) while preserving existing `ChangeId`s and incrementing `fix_rework_rounds`.
- **Cold read-only `O_RDONLY` probing & TOCTOU re-probe:** Read-only probes (`status`, `logs`, `stats`, `doctor`, cold `gc`) never create `VANDV_HOME` or any lock/DB file, probe `flock(LOCK_SH | LOCK_NB)` before reading SQLite, release `LOCK_SH` before slow artifact reads, and perform one bounded `ENOENT`->`working` re-probe before classifying a run as `dead`.
- **Terminal-only GC (`VandVShell/GC.lean`):** Under `gc.lock`, GC never unlinks `branch-*`, `repo-*`, `gc.lock`, or `migrate.lock`. It only unlinks `run-<sha256>.lock` (and confined artifacts) strictly while holding upgraded `LOCK_EX | LOCK_NB` after re-verifying inode identity, terminal `run_status_index` and `branch_status_index`, zero `pending_effects`, and `nowMs - termMs >= retentionMs` (default `7` days = `604,800,000` ms).

### 6.3 SQLite `3.55.0` WAL Store & Write-Ahead Recovery (`VandVShell/Store.lean`)

- **Hardened SQLite pragmas:** `journal_mode=WAL`, `synchronous=FULL`, `fullfsync=ON`, `foreign_keys=ON`, `busy_timeout=5000`, `BEGIN IMMEDIATE` write transactions, `schema_version = 2`, and `0600` sidecar hardening without `open()`+`close()` on live WAL/SHM descriptors.
- **Tables:** `schema_meta`, `journal_entries` (enforced append-only by `BEFORE UPDATE`/`BEFORE DELETE` abort triggers), `snapshots` (checkpointed every `16` events, keeping up to `4` per repo), `pending_effects` (FK-bound to `journal_entries`), `run_status_index`, `branch_status_index`, and `fv_metrics_summary`.
- **Write-ahead effect durability:** On every `.appended s' cmds` step, `vandv` commits and fsyncs the `JournalEntry` and materialized `PendingEffect` strictly before executing any of the `11` external/mutating `EffectTag` transitions (`load-policy`, `prepare-worktree`, `prepare-resweep`, `sweep-rebase`, `repair-commit`, `verify-upstream-commit`, `prepare-publish-facts`, `pre-push-attest`, `push-safety`, `publish-pr`, `cleanup-worktree`).
- **Deterministic crash recovery & persisted ownership adoption:** Rehydration calls `replaySnapshot expectedOwnership snap tail` (always binding trusted `expectedOwnership`, validating persisted authority records, `SM1`, `ChangeDefect`, and `PendingEffect` consistency) and dispatches strictly on `projectPendingRecovery`: `probePendingEffect` (bounded by `defaultMaxReconcileAttempts = 3`), `probeWorktreeAndResume` (bounded by `defaultMaxStepResumeAttempts = 3`), or `noneRequired`. When `--owner` is omitted on CLI commands, `loadPersistedOwnershipReadOnly` adopts persisted `RepoOwnership` cold read-only from the local `0600` store (creating zero files when absent and preserving `humanOnly || persisted.humanOnlyGovernance`), while explicit `--owner` or mismatched `--human-only` still fails closed.
- **Standalone memory admission (`VandVShell/Admit.lean`):** Coordinates memory-heavy steps via `VANDV_HOME/admission/admit.lock`, live `flock`-held claim files, and FIFO waiter files with a default reserve of `50%` of host physical RAM and default timeout `30m` (`1,800,000` ms).

## 7. Configuration Grammar (`.vandv.yaml` & `~/.vandv/config.yaml`)

Both configuration files are parsed by the pure, total zero-anchor YAML subset parser in `VandVCore/Yaml.lean` and decoded fail-closed by `VandVCore/Decoders.lean`.

### 7.1 Zero-Anchor YAML Subset Rules

- **Supported:** Block mappings (`key: value`), block sequences (`- item`), plain/single-quoted/double-quoted scalars, block literal/folded scalars (`|`, `|-`, `|+`, `>`, `>-`, `>+`), `null`/`~`, booleans (`true`/`false`), integers, and `#` comments.
- **Rejected fail-closed:** Tab indentation, anchors (`&`), aliases (`*`), merge keys (`<<`), tags (`!`), unquoted flow syntax (`{`, `}`, `[`, `]`), directives (`%`), explicit complex keys (`?`), multi-document streams (`---` / `...`), duplicate mapping keys, invalid escapes/surrogates, and nesting beyond parser depth limits.

### 7.2 Closed Key Allowlists (Summary)

Every unknown or retired v1 key is rejected fail-closed with migration guidance. Complete types, defaults, validation bounds, and closed enums are specified in [docs/reference/config.md](docs/reference/config.md):

- **Trusted repository `.vandv.yaml` (`15` top-level keys):** `allow_repo_commands` (default `false`), `disable_project_settings` (`false`), `no_ci` (`false`), `ignore_patterns`, `protected_paths`, `commands.{prepare,verify,lint,format}`, `review.{max_fix_rounds,path_instructions[{path,instructions}]}`, `document.instructions`, `verify.{instructions,max_fix_rounds,no_surface,no_surface_fast_path{mode,allow_paths,require_reason},open_claims,allow_approve_over_failure,tests_as_evidence{policy,list_command,list_timeout_sec}}`, `lint.covered_by_verify`, `pr.{template,base_branch,publish_intent,appendix}`, `rebase.strategy`, `auto_fix.{review,verify,lint,document}` (each `<= 20`; blocking forge CI always parks fail-closed as `forgeCIBlocking`), `heavy_steps.<step>.{memory,limit,timeout}` (all three wired into `vandv admit` claims and per-step command timeouts), and `chronic_churn_threshold` (`>= 2`, default `3`).
- **Global operator `~/.vandv/config.yaml` (`7` top-level keys, all runtime-wired):** `agent` (`auto` | `antigravity`), `agent_config.antigravity.{model,effort}`, `agent_path_override.antigravity`, `agent_args_override.antigravity`, `intent.publish_intent`, `heavy_work.{memory_reserve,default_timeout}`, and `providers.github.draft_pull_requests`. Repository policy (`auto_fix`, `review.max_fix_rounds`, `verify.max_fix_rounds`, `rebase.strategy`) is single-authoritative in trusted default-branch `.vandv.yaml`; retired global keys (`log_level`, `auto_fix`, `review`, `verify`, `rebase`, and legacy v1 keys) fail closed on decode and are dropped with explicit guidance by `vandv migrate config`.

## 8. CLI, TOON/JSON Formats & Exit-Code Contract

`VandVCLI` exposes a single unified headless command surface (`16` subcommands plus `--version`/`-V` and `--help`/`-h`): `init`, `admit-push`, `run`, `respond`, `status`, `logs`, `sync`, `abort`, `eject-change`, `gate-escape`, `stats --fv`, `doctor`, `admit`, `gc`, `migrate {db,config}`, and `capabilities`.

- **Output formats:** Inspection and control commands emit deterministic TOON by default and typed JSON with `--json`. Failures under `--json` write `{"ok":false,"exit_code":<n>,"error":"..."}` to stdout alongside the process exit code.
- **Explicitly rejected legacy surface (exit `2`):** `axi`, `--wait`, `daemon`, `update`, `tui`, `wizard`, and `help` subcommands.
- **Exit codes:** `0` (`ok` / `checks-passed`), `1` (`failed`), `2` (`usage`), `10` (`parked` awaiting `vandv respond`), `11` (`contention` under `FailFast` or live migration lock contention), plus `vandv admit -- <cmd...>` codes `124` (timeout), `125` (refused), `126` (not executable), `127` (not found), or the wrapped command's exit code (`128 + signal` on signal termination).
- **Cold zero-file-creation guarantee & redacted logs:** `--version`, `--help`, `capabilities`, `status`, `logs`, `stats --fv`, `doctor`, `admit status`, `admit --help`, cold `gc`, `migrate db --dry-run`, and preview `migrate config` never create `VANDV_HOME` or any files when `VANDV_HOME` is absent. `vandv logs --json` enriches journal summaries (`entries[].detail`) with live liveness/parking fields (`status`, `parked`, `parking_reasons`), actionable `defects`, and confined `step_logs`, redacting credential tokens (`[REDACTED]`) and PEM private-key blocks (`[REDACTED_PRIVATE_KEY]`) read-only.
- **File descriptor limit:** CLI startup calls `raiseNofile 65536` and annotates `EMFILE`/`ENFILE` errors with the active `RLIMIT_NOFILE`.
- **Stage-and-prompt hook:** `vandv init` installs an executable `0700` `hooks/pre-receive` invoking `vandv admit-push`, which validates branch targeting, non-nested gate context, quarantine commit/fast-forward ancestry, and SQLite WAL branch state, then stages the ref and prompts `Run 'vandv run'` without spawning any background process.

For exhaustive command flags, payload schemas, and JSON examples, see [docs/reference/cli.md](docs/reference/cli.md) and [docs/guides/supervisor-integration.md](docs/guides/supervisor-integration.md).

## 9. Pluggable `Harness` Adapter Contract (`VandVShell/Agent.lean`)

Community contributors adding a new coding-agent harness implement the `VandVShell.Agent.Harness` record without modifying `VandVCore`:

```lean
structure Harness where
  name : String
  invokeReadOnly : ReadOnlyTurnRequest → IO (Except AgentError HarnessTurnResult)
  invokeFixer : FixerTurnRequest → IO (Except AgentError HarnessTurnResult)
```

Every conforming `Harness` implementation MUST uphold seven invariants:

1. **Core neutralization gate before launch:** Construct a `RawNeutralizationEnvProbe` from verified OS facts (`allocateUnique0700Dir`, `O_NOFOLLOW` + `(dev, ino)` `inspectStrictAncestors`, closed allowlist flag validation) and call `VandVCore.decodeAgentNeutralizationProbe`. Return `.neutralizationRefused` and NEVER spawn a process when core rejects.
2. **No silent model or effort swaps:** Resolve pinned `model` and `effort` from `GlobalConfig` before execution; fail closed with `.modelSwapDetected` or `.effortConflict` if override flags or wire-stream events (`init`, `step_update`, `result`) report any mismatch or omit the model when pinned.
3. **Strict read-only isolation & post-turn tree/HEAD immutability:** On `invokeReadOnly`, reject non-read-only `turnKind`, execute inside the empty `0700` temp `cwd` outside the target worktree when `disableProjectSettings = true` (zero checkout overlays, zero target-repo workspace mounting), capture `WorktreeSnapshot` (`HEAD`, symbolic ref, porcelain status, staged/unstaged binary diffs, confined untracked file digests) before and after execution, and fail closed with `.readOnlyHeadMutated` or `.readOnlyWorktreeMutated` on any change.
4. **Refuse mutating fixer turns under `disable_project_settings: true`:** Core rejects `.fixerRepair` when `disableProjectSettings = true`; adapters must never bypass this check.
5. **Credential scrubbing & process-group teardown:** Build child env strictly via `Auth.scrubCurrentAgentEnv` (scrubbing `GH_TOKEN`, `GITHUB_TOKEN`, `SSH_AUTH_SOCK`, `LD_*`, `DYLD_*`, Git override vars, and setting `GIT_TERMINAL_PROMPT=0` and `VANDV_AGENT_TURN=1`) and spawn via `Posix.runPgid` with bounded `timeoutMs` and `graceMs`.
6. **Strict JSON decoding with at most one correction attempt:** Use `invokeReadOnlyDecoded` (which feeds raw stdout into pure `VandVCore` decoders `decodeReviewOutputJson`, `decodeDocumentOutputJson`, `decodeVerifyOutputJson` and permits strictly `1` schema-correction retry, returning `.malformedOutputAfterCorrection` on a second failure).
7. **Config schema registration & tests:** Extend `HarnessKind` and `decodeGlobalConfigEntries` in `VandVCore/Decoders.lean` (keeping unknown keys fail-closed), wire dispatch in `VandVCLI/Context.lean`, and cover positive, neutralization-refusal, model-swap, timeout, env-scrubbing, and read-only mutation-detection paths with real multi-process integration tests under `tests/agent/`.

See [docs/guides/harnesses.md](docs/guides/harnesses.md) for the step-by-step contributor walkthrough.

## 10. Pluggable `Host` Forge Adapter Contract (`VandVShell/Host.lean`)

`vandv` is forge-neutral by design. The built-in GitHub adapter (`VandVShell/GitHub.lean`) uses `gh`, and community contributors targeting other forges (such as GitLab, Forgejo, or Gitea) implement the `VandVShell.Host` record:

```lean
structure Host where
  forge : Host.ForgeKind
  checkAvailable : IO (Except Host.HostError Unit)
  findPullRequestByBranch : VandVCore.BranchRef → IO (Except Host.HostError (Option VandVCore.ForgePRInfo))
  getLivePullRequest : VandVCore.PullRequestRef → IO (Except Host.HostError Host.LivePullRequest)
  createPullRequest : VandVCore.BranchRef → String → Host.PRContent → IO (Except Host.HostError VandVCore.ForgePRInfo)
  updatePullRequest : VandVCore.PullRequestRef → Host.PRContent → IO (Except Host.HostError VandVCore.PullRequestRef)
  pollCheckRuns : VandVCore.TrustedPolicySnapshot → VandVCore.PullRequestRef → VandVCore.CommitSha → IO (Except Host.HostError VandVCore.ForgeCIOutcome)
```

Every conforming `Host` implementation MUST uphold six invariants:

1. **Managed attestation appendix round-trip:** Preserve the exact managed delimiters `<!-- vandv-appendix:v1 -->` ... `<!-- /vandv-appendix:v1 -->` and single-line JSON marker `<!-- vandv-attestation:v1 {"head_sha":"...","policy_digest":"..."} -->` using `Host.stampPrePushAttestationBody`, `Host.writePrePushAttestation`, and `Host.verifyPrePushAttestation`. Pre-push attestation MUST be written and read back verified before any guarded push to an existing PR.
2. **Pre-publish PR narrative synthesis, title bounds & outbound leak hygiene fail-closed:** On `publishPullRequest`, the driver runs a bounded read-only PR narrative synthesis turn (`.readOnlyDocument` isolation, 2-attempt correction cap) grounded strictly in the validated `headSha` diff, `head_commit_subject`, Owner intents, recorded `VerifyStepReport` claims/commands, settled run defect closures, and trusted `pr.template` headings, resolving PR titles deterministically via `VandVCore.resolvePRTitlePure` from (1) explicit `prTitleOverride` (`--title`, validated fail-closed at entry as non-empty single-line text `<= 256` chars without control characters passing outbound leak hygiene), (2) typed `PRNarrativeDraft.title` (optional/nullable single-line non-heading title) or the latest non-internal branch commit's Conventional Commit subject when intent line 1 lacks a Conventional Commit prefix, and (3) sanitized fallback stripping leading Markdown `#` heading markers, unclosed delimiters, and dangling trailing connectors within `72` characters (with a `72`-character hard-cut fallback for oversized single tokens). Before `createPullRequest` and `updatePullRequest`, validate narratives, titles, and bodies fail-closed: enforce all required `pr.template` H1 headings in order with non-empty, non-stub content (rejecting all-`None.`/disclaimer-only stubs), single-line pure GFM paragraphs and list items, zero checked self-review task boxes, zero raw HTML comments or line-leading raw HTML tag openers outside fences, zero unclosed code fences, zero reserved appendix/attestation markers, zero outbound leaks (ASCII control characters, machine-local home paths, local defect/escape custody ledger terms, unredacted ULIDs / `run-*` / `run_id`, AI co-author trailers, PEM private-key headers, and credential token prefixes including `gh[pousr]_`, GitHub fine-grained PATs, `xox[bpaos]-`, and `AKIA`/`ASIA` access-key IDs), and forge body-length limits (such as GitHub's `65,536` code points).
3. **Live reconciliation & closing-reference verification:** `reconcilePullRequest` verifies live PR state `OPEN`, exact `headSha`, matching attestation `head_sha` and `policy_digest`, and standalone `Closes #<n>.` / `Closes <owner>/<repo>#<n>.` lines outside fenced code blocks and HTML comments.
4. **Fail-closed CI decoding (`decodeForgeCIStatus`):** Feed raw check runs into `VandVCore.decodeForgeCIStatus`. An empty check list MUST return `.emptyChecksRefused` unless trusted `policy.noCi = true` (core grants `defaultMaxEmptyCIPollAttempts = 4` transient empty-check polls for forge check registration before parking fail-closed with `forgeCIBlocking`); known review-bot check failures return `.reviewBotParked`; bounded foreground polling (`Host.CIPollConfig` default `defaultMaxCIPollAttempts = 240`, `5s` interval, `10m` timeout; `DriverConfig` polls at `ciPollIntervalMs = 15000`) exits immediately on `.checksPassed`, `.noCiConfigured`, or `.headChanged`.
5. **Typed error classification:** Map HTTP/network transient failures to `HostError.transient` (bounded retries only), auth/validation failures to `HostError.permanent`, timeouts to `HostError.timedOut`, and missing CLI/tooling to `HostError.unavailable`.
6. **Subprocess & env hygiene:** Execute external forge CLIs with an explicit env allowlist (blocking `LD_*`, `DYLD_*`, `GIT_*`, and debug flags), non-interactive prompts disabled, isolated process groups (`setpgid`/`killpg`), bounded timeouts, and real integration tests under `tests/forge/`.

## 11. Trusted Computing Base (TCB)

Machine-checked Lean 4 theorems guarantee the invariants of `VandVCore` (`O1`–`O17` and `18` witnesses). The following components sit **outside** Lean's kernel proofs and form `vandv`'s explicit Trusted Computing Base (see also [SECURITY.md](SECURITY.md#out-of-scope-and-trusted-computing-base)):

| TCB Component | Scope & Pinning | Mitigation / Verification Outside Lean Proofs |
| :--- | :--- | :--- |
| **Lean 4 toolchain, kernel & standard axioms** | `leanprover/lean4:v4.37.1` (`lean-toolchain`), axioms `[propext, Classical.choice, Quot.sound]`, Lean runtime, host C11 compiler & linker | SHA-256-verified Lean installation in CI; `vandv-audit` + `spec-check` (`make check-specification`) confirm zero `sorryAx`, custom axioms, or `Lean.trustCompiler`. |
| **Zero-logic POSIX C shim (`csrc/vandv_posix.{c,h}`, `VandVFFI`)** | Thin C wrappers over `open`/`O_NOFOLLOW`, `close`, `flock`, `fstat`/`stat`, `mkdir` (`0700`), `lstat`, `realpath` confinement, `F_FULLFSYNC`/`fdatasync`, `statfs`/`MNT_LOCAL`, `setrlimit(RLIMIT_NOFILE)`, `setpgid`/`killpg`, `isatty`, and process-ancestry inspection | Compiled and exercised under C ASan/UBSan (+LSan on Linux) and Lean FFI OS tests (`make test-ffi`), zero business logic. |
| **Vendored SQLite `3.55.0` amalgamation (`csrc/sqlite3/`, `csrc/vandv_sqlite.{c,h}`, `VandVFFI.Sqlite`)** | Official SQLite `3.55.0` amalgamation pinned by SHA-256 + SHA3-256 in `csrc/sqlite3/sqlite3.pin`, invoked exclusively via parameterized prepared statements with `WAL`, `BEGIN IMMEDIATE`, `synchronous=FULL`, `fullfsync=ON`, `foreign_keys=ON`, `busy_timeout=5000`, `0600` creation (`O_CREAT \| O_EXCL \| O_NOFOLLOW`) and sidecar hardening | Verified by `make check-sqlite-pin`, C ASan/UBSan + Lean WAL durability/replay/fault-injection tests (`make test-store`). |
| **Host OS kernel, filesystem & external binaries** | Host OS kernel/local filesystem `flock` semantics, `git`, forge CLI (`gh`), configured agent harness binaries (`agy`), and upstream model providers | Strict env allowlists/scrubbing, closed `.git/config` and remote-URL allowlists, PGID timeout reaping, pinned model-swap detection, and real E2E tests (`test-git`, `test-forge`, `test-agent`, `test-e2e`). |
| **Fork 4 portable same-UID Owner-auth residual TCB** *(Owner-confirmed `2026-12-22`)* | Portable interactive TTY + non-agent ancestry + credential scrubbing + `allow_repo_commands: false` default, without OS-level `sandbox-exec`/Landlock containment | Explicitly documented in [SECURITY.md](SECURITY.md#out-of-scope-and-trusted-computing-base): an already-compromised hostile process running under the **same OS user UID** (or arbitrary repository commands explicitly opted into via `allow_repo_commands: true`) sits inside the same-UID residual TCB. |
| **Build, CI & release supply chain** | `.github/workflows/{ci,release}.yml`, `.github/actions/install-lean`, `scripts/install.sh`, `scripts/bench-nfr.sh`, `scripts/check-hygiene.sh`, `scripts/check-release-contract.sh`, `no-comments.pin`, `shellcheck.pin`, `gitleaks.pin` | 40-hex SHA-pinned Actions, `persist-credentials: false`, explicit minimal `permissions:`, SHA-256-pinned `lean-no-comments` (`v0.7.1`), `shellcheck` (`v0.12.0`), `gitleaks` (`8.30.1`), `actionlint` (`1.7.12`), and `zizmor` (`1.33.1`), `make bench-nfr` (`scripts/bench-nfr.sh --require-audit`), `scripts/bench-nfr.sh --self-test` via `make check-hygiene` and CI `hygiene-and-secrets`, `make check-release-contract` (SemVer/`CHANGELOG.md` parity, dynamic-library allowlists, zero `Lean`/`Lake` module initializers, deterministic `ustar`/gzip archives, and `SHA256SUMS.txt`), signed annotated `v*` tags on `origin/main`, and GitHub SLSA build provenance attestations. |
