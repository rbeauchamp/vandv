# `vandv` Repository Instructions (`AGENTS.md`)

`rbeauchamp/vandv` is a standalone, multi-harness CLI repository (no root `plugin.json`; portable agent workflow instructions live in [skills/vandv/SKILL.md](skills/vandv/SKILL.md)). Read [INTENT.md](INTENT.md), [docs/concepts/domain-model.md](docs/concepts/domain-model.md), [CONTRIBUTING.md](CONTRIBUTING.md), [GOVERNANCE.md](GOVERNANCE.md), and [SECURITY.md](SECURITY.md) before making architectural or contract changes.

## Pure-Core / Dumb-Shell Architecture (Lean `v4.37.1`)

- **Pinned toolchain:** `leanprover/lean4:v4.37.1` (`lean-toolchain`), compiled with `autoImplicit = false`, `relaxedAutoImplicit = false`, and `warningAsError = true`.
- **Production `Init`/`Std`-only boundary:** `VandVCore`, `VandVShell`, `VandVCLI`, and the shipped `vandv` executable depend strictly on `Init` and `Std` and must **never** import `Lean` or `Lake` (`<= 10 MiB` binary footprint, `< 20 ms` warm start, `< 50 ms` read-only `status --json`).
- **Proved pure core (`VandVCore/`):** All gate decisions, state machines, custody rules, decoders, and authority boundaries live here as pure, total, immutable functions proved by Lean 4 theorems (`VandVCore/Obligations.lean` and `VandVCore/Proofs/`, closing `O1`–`O18` and `19` reachability witnesses strictly on `[propext, Classical.choice, Quot.sound]`). **Zero unit, scenario, or property tests may be substituted inside `VandVCore/`.**
- **Logic-free imperative shell (`VandVShell/`, `VandVCLI/`, `csrc/`):** Performs fail-closed decoding, POSIX C FFI (`csrc/vandv_posix.{h,c}`), vendored SQLite `3.55.0` WAL persistence and snapshot codecs (`csrc/sqlite3/`, `csrc/vandv_sqlite.{h,c}`, `csrc/VandVFFI/Sqlite.lean`, `VandVShell/{Store,Store/Codec}.lean`), zero-daemon `FailFast` leases, `O_RDONLY` status probes, and archive-before-reap orphan & terminal-only lock/artifact GC (`VandVShell/{Locks,GC}.lean`), process-group execution, flock admission, Fork 4 auth, agent harness, hostile-repo Git/custody (`VandVShell/{Git,Custody}.lean`), forge-neutral Host/GitHub (`VandVShell/{Host,GitHub}.lean`), the zero-logic effect-interpreter Driver (`VandVShell/{Driver,Driver/*}.lean`), one-shot v1 SQLite custody and `.no-mistakes.yaml` -> `.vandv.yaml` migration (`VandVShell/Migrate.lean`), and the unified headless CLI, typed JSON/TOON views, stage-and-prompt `pre-receive` hook, `doctor`, and `migrate` (`VandVCLI/{Args,Format,Context,Doctor,Hook,Migrate,Respond,Commands,Main}.lean`, enforced by `scripts/check-shell-boundaries.sh`) with zero shadow state machines or policy overrides. Cover `csrc/`, `VandVShell/`, and the compiled `vandv` binary with real OS, FFI, SQLite, locking, Git, forge, Driver, migration, and black-box CLI/E2E integration tests outside `VandVCore/`.
- **Dev-only audit & specifications:** `VandVAudit` (`vandv-audit`) is the sole root-package target permitted to `import Lean`; it verifies `VandVCore` root imports strictly within `{VandVCore, Init, Std}`, `VandVShell`/`VandVCLI` root imports strictly within `{VandVCore, VandVShell, VandVCLI, VandVFFI, Init, Std}`, and rejects custom axioms, `sorryAx`, `Lean.ofReduceBool`/`Lean.trustCompiler`, `unsafe`, `partial`, `opaque`, `@[implemented_by]`, `@[extern]`, `IO`/`BaseIO`/`EIO`/`EST`, `panic`/`*!`, and `dbgTrace`. `spec/` (TLA+/TLC `bash spec/check.sh`) and isolated `specification/` (`rbeauchamp/lean-intent` `v0.9.0`, `make check-specification`) add zero dependency weight to shipped `vandv`.

## Mandatory Static Hygiene & Verification Tools

- **`rbeauchamp/regula` (`v0.20.1`):** Run `env -u REGULA_FULL lake lint` (`standard-logical`); keep `.regula-allow.json` empty or strictly justified.
- **`rbeauchamp/lean-no-comments` (`v0.7.1`):** Maintain `0` comments and `0` comment lines across all four Lean comment forms (`--`, `/- -/`, `/-- -/`, `/-! -/`) in every tracked `.lean` file across root and `specification/` (`.no-comments.json`) against `comment-ratchet.json` (`[]`). Write explanations in Markdown docs, never in `.lean` files.
- **`vandv-audit`:** Run both `vandv-audit --self-test` (positive and negative soundness probes) and `vandv-audit` against `VandVCore` and production targets.
- **Zero tracked Python:** Keep `git ls-files ':(icase)*.py'` empty; the repository ships Lean 4, minimal POSIX C (`csrc/`), POSIX `sh`, and Markdown/YAML/JSON only.

## Local Verification Commands

Run the deterministic `Makefile` checks before committing or opening a pull request (stage newly added `.lean` files with `git add` before `make check-comments`, because `no-comments` scans git-tracked files):

```sh
make build            # lake build --wfail
make build-all        # single parallel lake build of production targets, vandv-audit, and all 12 test binaries
make lint             # env -u REGULA_FULL lake lint (regula v0.20.1 standard-logical)
make audit            # build all targets + vandv-audit, then run --self-test & full audit
make smoke            # vandv --version, --help, capabilities --json, and <= 10 MiB size check
make test-ffi         # C ASan/UBSan (+LSan on Linux) and Lean FFI POSIX OS integration tests
make test-core-smoke  # build and run dev-only vandv-core-smoke sanity driver (VandVCoreSmoke)
make test-admit       # multi-process OS flock resource admission integration tests
make test-agent       # multi-process agent harness, env scrubbing, and Fork 4 Owner auth tests
make test-git         # hostile-repo GitEffect isolation, trusted-ref reads, and custody-safe push/sync tests
make test-forge       # forge-neutral Host port and GitHub gh PR, attestation, and foreground CI tests
make test-store       # C ASan/UBSan (+LSan on Linux) and Lean SQLite 3.55.0 WAL store and replay tests
make test-locks             # multi-process FailFast branch/run/commit leases, O_RDONLY probes, and archive-before-reap orphan & terminal-only GC tests
make test-driver            # end-to-end zero-logic Driver tests (clean pass, Two-Part Closure, Owner auth, crash recovery)
make test-cli               # black-box compiled-binary CLI tests (cold-RO 0-file, hook, watchdog JSON/TOON, PTY respond/abort/eject, sync, admit, gc)
make test-e2e               # end-to-end compiled-binary hostile-repo, SIGKILL crash-recovery, Owner triggers, Case 108, and legacy regression suite
make test-migrate           # deterministic one-shot v1 SQLite 10-table custody, backup, parity, and .no-mistakes.yaml -> .vandv.yaml migration tests
make test-supervisor        # black-box external supervisor JSON schema, cold-RO 0-file, < 50 ms warm latency, and live watchdog contract tests
make install                # build and atomically install vandv to ${DESTDIR}${PREFIX:-$HOME/.local}/bin/vandv with cold-RO verify & rollback
make uninstall              # safely remove regular ${DESTDIR}${PREFIX:-$HOME/.local}/bin/vandv (refusing symlinks, dirs, traversal)
make test-install           # end-to-end install, DESTDIR/PREFIX/$HOME, zero-drain upgrade, rollback, symlink/traversal refusal, and uninstall tests
make bench-nfr              # build vandv + vandv-audit and run scripts/bench-nfr.sh --require-audit NFR benchmark harness (footprint, latency, WAL, liveness)
make check-sqlite-pin       # SHA-256 verification of vendored csrc/sqlite3/sqlite3.{c,h} against sqlite3.pin
make check-specification    # build, regula-lint, and run isolated specification/ spec-check --self-test & spec-check (lean-intent v0.9.0)
make check-comments         # SHA-256-verified no-comments check asserting 0 comments / 0 lines across root and specification/
make check-shell-boundaries # static anti-logic boundary guard (--self-test + VandVShell/, VandVCLI/, & non-core witness checks)
make check-skill-drift      # live CLI vs skills/vandv/SKILL.md & examples/*.yaml drift guard (--self-test + live check)
make check-release-contract # deterministic release workflow, SemVer/CHANGELOG parity, archive, and SHA256SUMS verifier (--self-test + live)
make check-spec             # run spec/check.sh TLA+/TLC shell-protocol suite (requires java JDK 17+)
make check-hygiene          # script --self-test probes (check-hygiene.sh, ci-hostile-tmpdir, build-sqlite-asan.sh, bench-nfr.sh), SHA-256-pinned shellcheck (shellcheck.pin), YAML/JSON, zero *.py, path/trailer checks, & SHA-256-pinned gitleaks (gitleaks.pin) secret scanning
make check                  # runs all targets above except install/uninstall/bench-nfr (single build-all, lint, unloaded audit/smoke/latency-sensitive suites, 3-lane parallel heavy test & static wave, then check-specification strictly before check-comments)
```

## Peer Review, Gating & Public-OSS Hygiene

- **Self-hosted gating:** Collaborators gate feature branches via trusted [`.vandv.yaml`](.vandv.yaml) (`vandv run`, initialized with `vandv init` per [skills/vandv/SKILL.md](skills/vandv/SKILL.md)). Never push directly to `main` or bypass branch protections.
- **Peer convergence:** Request `@rbeauchamp` <-> `@richardzip` peer review and arm `gh pr merge --auto --squash` under the `1`-approval `main` ruleset; escalate to human owners strictly on the boundaries in [GOVERNANCE.md](GOVERNANCE.md#human-owner-escalation-boundaries).
- **Public-OSS hygiene:** Every commit, file, issue, PR, and review must stay public-clean: GPG/SSH-signed Conventional Commits, zero AI co-author trailers, zero hardcoded local home directory paths, zero private/org identifiers or internal run IDs, single-line GitHub prose paragraphs and list items, and all four headings of [`.github/pull_request_template.md`](.github/pull_request_template.md).
- **Documentation SSOT ownership:** Follow the authoritative scope table in [CONTRIBUTING.md](CONTRIBUTING.md#documentation-ssot-ownership-map) — link to owning docs rather than duplicating prose.
