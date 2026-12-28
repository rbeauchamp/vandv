# vandv

[![CI](https://github.com/rbeauchamp/vandv/actions/workflows/ci.yml/badge.svg)](https://github.com/rbeauchamp/vandv/actions/workflows/ci.yml) [![Lean 4 v4.37.1](https://img.shields.io/badge/Lean%204-v4.37.1-4f46e5)](INTENT.md#non-functional-requirements) [![License: MIT](https://img.shields.io/badge/license-MIT-green)](LICENSE)

`vandv` is a local, correct-by-construction **Verification** (*built correctly*) and **Validation** (*the right software is built*) gate for individual software owners directing one or many coding agents. Catching mistakes before a change is shared is the temporary job; driving every confirmed defect back to first principles so its root cause is eliminated permanently upstream is the real one.

> **Project status:** `vandv` is in active pre-`v0.1.0` milestone development (M2 machine-checked core proofs & isolated specifications and M3/M4 thin imperative shell, CLI driver, and compiled-binary E2E suite complete; M5 self-hosting active via [`.vandv.yaml`](.vandv.yaml) and `vandv run`, with burn-in ahead). Signed cross-platform release binaries (`darwin-arm64` and `linux-x86_64`) and the public `v0.1.0` launch are tracked on the repository roadmap.

## Why `vandv`

- **Pure Lean 4 core, logic-free shell:** Every gate decision, state machine, custody rule, and authority boundary lives inside `VandVCore` — an immutable, zero-I/O, `Init`/`Std`-only Lean 4 library proved without `sorry` or custom axioms (`VandVCore/Obligations.lean` and `VandVCore/Proofs/` covering `O1`–`O16` plus `17` reachability witnesses, audited alongside isolated `specification/`) — wrapped in a minimal imperative shell (`VandVShell` / `VandVCLI`) with zero resident daemon (`<= 10 MiB` binary, `< 20 ms` warm start).
- **Mandatory Two-Part Closure & Clean-Set Immunity:** Every confirmed defect (including pass-1 factual documentation and lint auto-repairs, excluding deterministic mechanical formatting) requires both **Instance Closure** (`Fixed Before Landing` or Owner-approved `Scoped Shipped Exception`) and scoped **Systemic Closure** (`Eliminated Upstream`, `Deferred Within Bounds`, or `Owner-Accepted Risk`). Clean ChangeSets pay zero ceremony tax.
- **Owner authority & local custody:** Six reserved Owner triggers fail closed to an explicit, non-automated authorized Owner decision; operational and defect history stays strictly local (`0o700`/`0o600` owner-only vendored SQLite `3.55.0` WAL store in `csrc/sqlite3/`, `csrc/vandv_sqlite.{h,c}`, and `VandVShell/{Store,Store/Codec}.lean`, coordinated by zero-daemon `FailFast` leases, cold `O_RDONLY` probes, and terminal-only GC in `VandVShell/{Locks,GC}.lean`).
- **Standalone multi-harness CLI:** Forge-neutral and editor-neutral by design (repository-root [AGENTS.md](AGENTS.md) and portable [skills/vandv/SKILL.md](skills/vandv/SKILL.md), no root `plugin.json`; pluggable `Harness` and `Host` ports, hostile-repo `Git`/`Custody` and GitHub `gh` adapters, SQLite WAL storage/locking, zero-logic effect-interpreter Driver, and deterministic one-shot v1 custody/config migration in `VandVShell/{Admit,Auth,Agent,Git,Custody,Host,GitHub,Store,Store/Codec,Locks,GC,Driver,Driver/*,Migrate}.lean`, and unified headless CLI with typed JSON and TOON views, stage-and-prompt `pre-receive` hook, `doctor`, and `migrate` in `VandVCLI/` guarded by `scripts/check-shell-boundaries.sh` and `scripts/check-skill-drift.sh`).

## Local Install, Zero-Drain Upgrade & Agent Skill

Install or upgrade `vandv` locally into `${DESTDIR}${PREFIX:-$HOME/.local}/bin/vandv` from a source checkout (with pre-swap and post-swap cold read-only `--version`, `--help`, `capabilities --json`, and `doctor --json` verification against an absent `VANDV_HOME`, plus automatic rollback on failure):

```sh
make install
make uninstall
```

Because `vandv` runs strictly in the foreground with zero resident background process and `make install` (`scripts/install.sh`) rejects symlink/traversal paths and stages a sibling temporary file (`0755`) before atomically replacing the binary via `mv`, active foreground runs finish cleanly on their open binary inode while every new invocation picks up the upgraded binary immediately with **zero drain window**.

- **Portable coding-agent workflow:** Point any agent harness at [skills/vandv/SKILL.md](skills/vandv/SKILL.md) (continuously verified against the live compiled binary by `make check-skill-drift`).
- **Canonical `.vandv.yaml` onboarding templates:** Copy [examples/vandv-lean-proved.yaml](examples/vandv-lean-proved.yaml) (`verify.tests_as_evidence.policy: forbid`) for proved Lean 4 repositories or [examples/vandv-test-backed.yaml](examples/vandv-test-backed.yaml) (`verify.tests_as_evidence.policy: allow`) for test-backed repositories onto your trusted default branch, or translate an existing `.no-mistakes.yaml` with `vandv migrate config --from <repo> --write`.

## Local Development & Verification

Building and verifying from source requires the pinned Lean 4 toolchain (`leanprover/lean4:v4.37.1`), a C11 compiler (`cc` with ASan/UBSan support), `git`, `make`, `java` (JDK 17+), `ruby`, `jq`, and `tar` on `PATH`, plus `curl` on cache miss (`scripts/check-hygiene.sh` auto-fetches SHA-256-pinned `shellcheck` `v0.12.0` from `shellcheck.pin` and `gitleaks` `8.30.1` from `gitleaks.pin` into `.lake/bin/`):

```sh
make check
```

See [AGENTS.md](AGENTS.md) and [CONTRIBUTING.md](CONTRIBUTING.md#local-verification-commands) for individual build, `regula` lint, `vandv-audit`, FFI, shell, and compiled-binary CLI/E2E/migration/supervisor/install integration test (`test-admit`, `test-agent`, `test-git`, `test-forge`, `test-store`, `test-locks`, `test-driver`, `test-cli`, `test-e2e`, `test-migrate`, `test-supervisor`, `test-install`), vendored SQLite pin (`check-sqlite-pin`), isolated `lean-intent` specification (`check-specification`), zero-comment, static anti-logic boundary guard (`check-shell-boundaries`), skill/example drift guard (`check-skill-drift`), release contract verifier (`check-release-contract`), TLA+/TLC spec, and hygiene targets.

## Documentation & Governance

- Owner Contract, Core Invariants, Non-Functional Requirements, and Radical Simplicity: [INTENT.md](INTENT.md)
- Formal Halpin ORM 2 conceptual schema and SM1/SM2 state machines: [docs/concepts/domain-model.md](docs/concepts/domain-model.md)
- Hostile-repo thin imperative shell contract and TLA+/TLC specifications: [spec/shell-contract.md](spec/shell-contract.md)
- Isolated `lean-intent` formal specification and `O1`–`O16` proof links: [specification/README.md](specification/README.md)
- Coding-agent repository instructions and portable agent skill: [AGENTS.md](AGENTS.md) · [skills/vandv/SKILL.md](skills/vandv/SKILL.md)
- External supervisor integration guide (JSON schemas, exit codes, cold-RO & `< 50 ms` probes): [docs/guides/supervisor-integration.md](docs/guides/supervisor-integration.md)
- Contributing, AI-assisted contribution disclosure, and SSOT documentation map: [CONTRIBUTING.md](CONTRIBUTING.md)
- Security policy and Trusted Computing Base: [SECURITY.md](SECURITY.md)
- Governance, peer review, and escalation boundaries: [GOVERNANCE.md](GOVERNANCE.md)
- Code of conduct, support, and changelog: [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) · [SUPPORT.md](SUPPORT.md) · [CHANGELOG.md](CHANGELOG.md)
- Licensed under the [MIT License](LICENSE).
