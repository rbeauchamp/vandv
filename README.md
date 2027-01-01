# vandv

[![CI](https://github.com/rbeauchamp/vandv/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/rbeauchamp/vandv/actions/workflows/ci.yml) [![GitHub Release](https://img.shields.io/github/v/release/rbeauchamp/vandv?color=0ea5e9)](https://github.com/rbeauchamp/vandv/releases/latest) [![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/rbeauchamp/vandv/badge)](https://scorecard.dev/viewer/?uri=github.com/rbeauchamp/vandv) [![Lean 4 v4.37.1](https://img.shields.io/badge/Lean%204-v4.37.1-4f46e5)](INTENT.md#non-functional-requirements) [![License: MIT](https://img.shields.io/badge/license-MIT-green)](LICENSE)

`vandv` is a local, correct-by-construction **Verification** (*built correctly*) and **Validation** (*the right software is built*) gate for individual software owners directing one or many coding agents. Catching mistakes before a change is shared is the temporary job; driving every confirmed defect back to first principles so its root cause is eliminated permanently upstream is the real one.

> **Verification & releases:** `vandv` is self-hosted via [`.vandv.yaml`](.vandv.yaml) and `vandv run`, pairing a proved pure Lean 4 core ([SPEC.md](SPEC.md), [specification/README.md](specification/README.md)), TLA+/TLC shell models, zero-daemon SQLite WAL shell, and signed-tag release pipeline ([`.github/workflows/release.yml`](.github/workflows/release.yml) + `make check-release-contract`) verified across cross-platform NFR and multi-repository dogfood burn-in ([docs/verification/burn-in-report.md](docs/verification/burn-in-report.md)) and an independent pre-public clean-room and adversarial security audit ([docs/verification/pre-public-audit.md](docs/verification/pre-public-audit.md)). See [GitHub Releases](https://github.com/rbeauchamp/vandv/releases) and [CHANGELOG.md](CHANGELOG.md) for current release history.

## Why `vandv`

- **Verification + Validation + Upstream Elimination:** Every gated ChangeSet carries an explicit, non-vacuous owner intent and is checked unconditionally for both correctness (**Verification**) and intent fidelity (**Validation**). Every confirmed defect — including pass-1 factual documentation and lint auto-repairs, excluding deterministic mechanical formatting — requires **Two-Part Closure**: both **Instance Closure** (`Fixed Before Landing` or Owner-approved `Scoped Shipped Exception`) and scoped **Systemic Closure** (`Eliminated Upstream`, `Deferred Within Bounds`, or `Owner-Accepted Risk`).
- **Zero Ceremony Tax for Clean Work:** Clean ChangeSets pass with zero extra essays, approval hoops, or repository-debt penalties (**Clean-Set Immunity**).
- **Correct-by-Construction Lean 4 Core (`Init`/`Std` Only):** Every gate decision, state machine, custody rule, and authority boundary lives inside `VandVCore` — an immutable, zero-I/O Lean 4 library proved without `sorry` or custom axioms (core obligations and reachability witnesses independently audited by `vandv-audit` and isolated `specification/`) — wrapped in a minimal, logic-free imperative shell (`VandVShell` / `VandVCLI`, `<= 10 MiB` binary, `< 20 ms` warm start, `< 50 ms` `status --json`).
- **Owner Authority, Hostile-Repo Isolation & Local Custody:** Six reserved Owner triggers fail closed to interactive TTY + non-agent ancestry authentication (Fork 4), and no role — not even a solo authoring human owner — self-certifies `Eliminated Upstream` (Fork 5a). Policy loads strictly from trusted default-branch regular blobs, read-only agent checking neutralizes workspace steering in an isolated `0700` empty directory, and operational/defect history stays strictly local (`0700`/`0600` vendored SQLite `3.55.0` WAL store, zero resident daemon, sole `FailFast` same-branch concurrency).
- **Standalone Multi-Harness, Forge-Neutral CLI:** Works with humans at a terminal, any coding agent via [skills/vandv/SKILL.md](skills/vandv/SKILL.md) (no root `plugin.json`), and external supervisors via typed `--json` schemas and deterministic TOON output.

## Install & Verify

### Signed Release Archive (`darwin-arm64` / `linux-x86_64`)

Download the platform archive (`vandv-vX.Y.Z-<os>-<arch>.tar.gz`) and `SHA256SUMS.txt` from the latest signed SemVer release on [GitHub Releases](https://github.com/rbeauchamp/vandv/releases/latest) (published by [`.github/workflows/release.yml`](.github/workflows/release.yml)), verify both the SHA-256 digest and GitHub SLSA build provenance attestation before extracting, and install `vandv` onto your `PATH`:

```sh
# 1. Verify downloaded archive SHA-256 checksum (Linux)
sha256sum --check --strict --ignore-missing SHA256SUMS.txt

# 1. Verify downloaded archive SHA-256 checksum (macOS)
shasum -a 256 -c --strict --ignore-missing SHA256SUMS.txt

# 2. Verify GitHub SLSA build provenance attestation
gh attestation verify vandv-vX.Y.Z-<os>-<arch>.tar.gz \
  --repo rbeauchamp/vandv \
  --signer-workflow "rbeauchamp/vandv/.github/workflows/release.yml" \
  --source-ref "refs/tags/vX.Y.Z" \
  --deny-self-hosted-runners

# 3. Extract the binary only (archive contains strictly LICENSE, README.md, vandv) and install
tar -xzf vandv-vX.Y.Z-<os>-<arch>.tar.gz vandv
install -m 0755 vandv "$HOME/.local/bin/vandv"
vandv doctor --json
```

### Build & Install from Source (Zero-Drain Atomic Upgrade)

With Lean `v4.37.1`, a C11 compiler, `git`, `make`, and `jq` installed, build and atomically install into `${DESTDIR}${PREFIX:-$HOME/.local}/bin/vandv` (verified cold read-only before and after swap, with automatic rollback on failure and zero drain window for active foreground runs):

```sh
make install
make uninstall
```

See [docs/start-here/installation.md](docs/start-here/installation.md) for Linux/macOS prerequisites, `PREFIX`/`DESTDIR` staging, annotated tag verification (`git tag -v`), and full source build instructions.

## Quick Start

1. **Add trusted `.vandv.yaml` on your default branch** (copy [examples/vandv-lean-proved.yaml](examples/vandv-lean-proved.yaml) for proved Lean 4 repos, [examples/vandv-test-backed.yaml](examples/vandv-test-backed.yaml) for test-backed repos, or translate an existing `.no-mistakes.yaml` with `vandv migrate config --from . --write`).
2. **Initialize local gate storage and verify environment health:**

```sh
vandv init --repo . --remote gate --upstream origin --default-branch main --json
vandv doctor --repo . --json
```

3. **Run the gate synchronously on a feature branch with an explicit owner intent:**

```sh
vandv run \
  --intent "Validate boundary headers and return typed parse errors on malformed input" \
  --branch current \
  --repo . \
  --json
```

`vandv run` executes in the foreground and exits `0` immediately at `checks-passed`, `10` if parked for explicit Owner resolution (`vandv respond`), or `11` on `FailFast` same-branch contention (`vandv status --json`). See [docs/start-here/quick-start.md](docs/start-here/quick-start.md) for the full walkthrough.

## Core Guarantees

- **Zero silent band-aids (`O13`):** No ChangeSet can publish or pass with an unclosed confirmed defect or unresolved reserved Owner trigger.
- **Irreversible deferral expiry & falsified elimination (`O4`, `O5`):** Expired deferrals and falsified upstream eliminations can never downgrade back into active deferral; landing blocks until structural elimination merges and is pinned upstream, or an authorized Owner records `Owner-Accepted Risk`.
- **Never lose work (`O14`):** Commits are archived under `refs/vandv/archive/...` before ref updates, existing PRs require verified pre-push attestation before guarded `--force-with-lease` push, and interrupted runs recover cleanly via write-ahead SQLite WAL journaling (`O1`, `O9`).
- **Explicit Trusted Computing Base:** Machine-checked guarantees cover `VandVCore`; the Lean 4 kernel/standard axioms, minimal POSIX C shim, vendored SQLite `3.55.0`, external `git`/`gh`/harness binaries, and Fork 4 same-UID residual TCB are explicitly disclosed in [SPEC.md](SPEC.md#11-trusted-computing-base-tcb) and [SECURITY.md](SECURITY.md#out-of-scope-and-trusted-computing-base).

## Local Development & Verification

Building and verifying from source requires the pinned Lean 4 toolchain (`leanprover/lean4:v4.37.1`), a C11 compiler (`cc` with ASan/UBSan support), `git`, `make`, `java` (JDK 17+), `ruby`, `jq`, and `tar` on `PATH`, plus `curl` on cache miss (`scripts/check-hygiene.sh` auto-fetches SHA-256-pinned `shellcheck` `v0.12.0` from `shellcheck.pin` and `gitleaks` `8.30.1` from `gitleaks.pin` into `.lake/bin/`):

```sh
make check
```

See [AGENTS.md](AGENTS.md) and [CONTRIBUTING.md](CONTRIBUTING.md#local-verification-commands) for individual build, `regula` lint, `vandv-audit`, FFI, shell, and compiled-binary CLI/E2E/migration/supervisor/install integration test (`test-admit`, `test-agent`, `test-git`, `test-forge`, `test-store`, `test-locks`, `test-driver`, `test-cli`, `test-e2e`, `test-migrate`, `test-supervisor`, `test-install`), NFR benchmark harness (`bench-nfr` / `scripts/bench-nfr.sh`), vendored SQLite pin (`check-sqlite-pin`), isolated `lean-intent` specification (`check-specification`), zero-comment, static anti-logic boundary guard (`check-shell-boundaries`), skill/example drift guard (`check-skill-drift`), release contract verifier (`check-release-contract`), TLA+/TLC spec, and hygiene targets.

## Documentation & Governance

### Start Here & User Guides

- Introduction & mental model: [docs/start-here/introduction.md](docs/start-here/introduction.md)
- Installation, SLSA provenance verification & zero-drain upgrades: [docs/start-here/installation.md](docs/start-here/installation.md)
- 5-minute quick start: [docs/start-here/quick-start.md](docs/start-here/quick-start.md)
- Configuring `.vandv.yaml` and `~/.vandv/config.yaml`: [docs/guides/configuration.md](docs/guides/configuration.md)
- Agent harnesses, neutralization & community adapters: [docs/guides/harnesses.md](docs/guides/harnesses.md)
- Migrating from legacy `no-mistakes`: [docs/guides/migration-from-no-mistakes.md](docs/guides/migration-from-no-mistakes.md)
- External supervisor integration (JSON schemas, exit codes, `< 50 ms` probes): [docs/guides/supervisor-integration.md](docs/guides/supervisor-integration.md)
- Troubleshooting & recovery playbooks: [docs/guides/troubleshooting.md](docs/guides/troubleshooting.md)

### Reference & Formal Specifications

- Normative technical specification & TCB: [SPEC.md](SPEC.md)
- CLI commands, flags, JSON/TOON schemas & exit codes: [docs/reference/cli.md](docs/reference/cli.md)
- Configuration schema & YAML subset reference: [docs/reference/config.md](docs/reference/config.md)
- Environment variables (read, set, allowlisted & scrubbed): [docs/reference/environment.md](docs/reference/environment.md)
- Owner Contract, Core Invariants & Non-Functional Requirements: [INTENT.md](INTENT.md)
- Formal Halpin ORM 2 domain schema & SM1/SM2 state machines: [docs/concepts/domain-model.md](docs/concepts/domain-model.md)
- Hostile-repo thin imperative shell contract & TLA+/TLC suite: [spec/shell-contract.md](spec/shell-contract.md)
- Isolated `lean-intent` specification gate & core obligation links: [specification/README.md](specification/README.md)
- Portable multi-harness coding-agent skill & repo instructions: [skills/vandv/SKILL.md](skills/vandv/SKILL.md) · [AGENTS.md](AGENTS.md)

### Community, Security & Governance

- Contributing, AI disclosure policy & SSOT documentation map: [CONTRIBUTING.md](CONTRIBUTING.md)
- Security policy, private reporting & TCB disclosure: [SECURITY.md](SECURITY.md)
- Governance, peer review & human-owner escalation boundaries: [GOVERNANCE.md](GOVERNANCE.md)
- Code of conduct, support, changelog & license: [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) · [SUPPORT.md](SUPPORT.md) · [CHANGELOG.md](CHANGELOG.md) · [LICENSE](LICENSE)
