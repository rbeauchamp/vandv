# Contributing to `vandv`

This file is the contributor guide for `rbeauchamp/vandv`. Read [README.md](README.md) for the plain-English overview, [INTENT.md](INTENT.md) for the Owner Contract, Core Invariants, Non-Functional Requirements, and Radical Simplicity principles, [docs/concepts/domain-model.md](docs/concepts/domain-model.md) for the Halpin ORM 2 schema and SM1/SM2 state machines, [AGENTS.md](AGENTS.md) for concise coding-agent operational instructions, [GOVERNANCE.md](GOVERNANCE.md) for peer review and human-owner escalation boundaries, [SECURITY.md](SECURITY.md) for vulnerability reporting and Trusted Computing Base disclosure, and [SUPPORT.md](SUPPORT.md) for usage help. Participate respectfully under [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md). Contributions are submitted under the [MIT License](LICENSE).

## Getting Started

- **Go straight to a pull request:** Bug fixes, proofs, documentation, and features do not require opening a GitHub Issue first. Use [GitHub Issues](https://github.com/rbeauchamp/vandv/issues/new/choose) optionally to report a bug, ask a question, or discuss an unsettled design tradeoff before coding.
- **Triage expectations:** `vandv` is maintained on a best-effort basis with non-binding review and triage expectations and no contractual response SLA.
- **Security disclosures:** Report security or soundness vulnerabilities privately per [SECURITY.md](SECURITY.md) — never in public issues, pull requests, or comments.

## AI-Assisted Contributions Policy

AI coding tools and agents are welcome when used responsibly under strict human accountability:

- **Full contributor accountability:** You are responsible for every line in your pull request. You must understand the change, verify it locally with `make check`, and be able to explain every proof, design decision, edge case, and security boundary during review.
- **Mandatory disclosure (zero AI co-author trailers):** If AI tools materially assisted with drafting code, proofs, tests, workflows, or documentation, briefly disclose the scope of AI assistance and the verification performed in your pull request summary or `# Intent accounting` section. Do **not** add AI co-author trailers to commits or pull request bodies.
- **Anti-slop quality bar:** Unverified, drive-by, hallucinated, or bulk automated pull requests — as well as fabricated verification claims or unrequested broad refactors — will be closed without review.

## Core Invariants to Preserve

Every pull request must uphold all seven invariants:

1. **Pure Lean 4 core / logic-free shell (`leanprover/lean4:v4.37.1`):** Production targets (`VandVCore`, `VandVShell`, `VandVCLI`, `VandVFFI`, `vandv`) depend strictly on `Init` and `Std` and never import `Lean` or `Lake` (`<= 10 MiB` binary, `< 20 ms` warm start). `VandVAudit` (`vandv-audit`) is dev-only.
2. **Proved core vs. tested shell:** Pure decision logic in `VandVCore/` is verified exclusively by machine-checked Lean 4 theorems (`VandVCore/Obligations.lean` and `VandVCore/Proofs/` covering `O1`–`O18` and `19` reachability witnesses) — never substitute unit, scenario, or property tests as correctness evidence inside `VandVCore/`. Cover `VandVShell/`, `VandVCLI/`, and `csrc/` with real OS, FFI, SQLite WAL, Git, Driver, and compiled-binary black-box CLI integration tests outside `VandVCore/`.
3. **Strict `rbeauchamp/regula` linting and `vandv-audit`:** `lake build --wfail`, `env -u REGULA_FULL lake lint` (`regula` `v0.20.1`, `standard-logical`), and `vandv-audit --self-test && vandv-audit` must pass cleanly with zero `sorry`, custom axioms, `Lean.ofReduceBool`/`Lean.trustCompiler`, `unsafe`, `partial`, `opaque`, `@[implemented_by]`, `@[extern]`, `@[init]`, `IO`, `panic`, or `dbgTrace` in `VandVCore` (outside structurally verified compiler-generated `ctorIdx`/`_unsafe_rec` helpers), `{VandVCore, Init, Std}` root imports in `VandVCore`, and `{VandVCore, VandVShell, VandVCLI, VandVFFI, Init, Std}` root imports across production shell/CLI targets.
4. **Zero Lean comments (`rbeauchamp/lean-no-comments` `v0.7.1`):** `make check-comments` must report `0 comment(s), 0 line(s)` across all four Lean comment forms (`--`, `/- -/`, `/-- -/`, `/-! -/`) in tracked `.lean` files across both root and `specification/` (`.no-comments.json`) against `comment-ratchet.json` (`[]`). Place prose documentation in Markdown files.
5. **Standalone CLI layout and zero tracked Python:** Keep `git ls-files ':(icase)*.py'` empty. Keep repository-local agent instructions in root [AGENTS.md](AGENTS.md) and portable coding-agent workflow guidance in [skills/vandv/SKILL.md](skills/vandv/SKILL.md) with no root `plugin.json`.
6. **Formal specifications:** Keep `spec/` TLA+/TLC shell-protocol models (`bash spec/check.sh`) and isolated `specification/` (`rbeauchamp/lean-intent` `v0.9.0`, `make check-specification`, zero runtime dependency weight in `vandv`) synchronized with contract and shell changes.
7. **Supply-chain, Git, and public-OSS hygiene:** GPG/SSH-signed commits, Conventional Commit PR titles (`type(scope)!: summary`), zero AI co-author trailers, zero hardcoded local home directory paths or private/org identifiers, single-line GitHub prose paragraphs and list items, all four headings of [`.github/pull_request_template.md`](.github/pull_request_template.md), 40-hex SHA-pinned GitHub Actions with `persist-credentials: false` and explicit minimal `permissions:`, and immutable signed-tag or SHA-256-pinned dependencies.

## Local Verification Commands

Before committing or opening a pull request, stage any newly created `.lean` files (`git add` — `no-comments` scans git-tracked files) and run:

```sh
make check
```

Individual targets provided by the `Makefile`:

```sh
make build            # lake build --wfail
make build-all        # single parallel lake build of production targets, vandv-audit, and all 12 test binaries
make lint             # env -u REGULA_FULL lake lint
make audit            # build all production targets + vandv-audit and run --self-test and full audit
make smoke            # vandv --version, --help, capabilities --json, and <= 10 MiB binary size check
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
make check-comments         # SHA-256-verified no-comments check asserting 0 comments and 0 lines across root and specification/
make check-shell-boundaries # static anti-logic boundary guard (--self-test + VandVShell/, VandVCLI/, & non-core witness checks)
make check-skill-drift      # live CLI vs skills/vandv/SKILL.md & examples/*.yaml drift guard (--self-test + live check)
make check-release-contract # deterministic release workflow, SemVer/CHANGELOG parity, archive, and SHA256SUMS verifier (--self-test + live)
make check-spec             # run spec/check.sh TLA+/TLC suite (requires java JDK 17+)
make check-hygiene          # script --self-test probes (check-hygiene.sh, ci-hostile-tmpdir, build-sqlite-asan.sh, bench-nfr.sh), SHA-256-pinned shellcheck (shellcheck.pin), YAML/JSON validation, zero *.py, portable-path/trailer checks, and SHA-256-pinned gitleaks (gitleaks.pin) secret scanning
```

`make check` runs all targets above except `install`, `uninstall`, and `bench-nfr` (running `scripts/bench-nfr.sh --self-test` via `check-hygiene`), runs `make check-specification` strictly before `make check-comments` (ensuring the isolated `specification/` workspace is built before dual-workspace comment scanning), and runs `make check-spec` (`bash spec/check.sh`, requiring `java` JDK 17+) automatically. Run `make bench-nfr` to execute the full `--require-audit` NFR benchmark harness locally (also enforced in [`.github/workflows/ci.yml`](.github/workflows/ci.yml) on `ubuntu-24.04` and `macos-latest`).

## Pull Requests, Peer Review, and Dependency Hygiene

Collaborators ([@rbeauchamp](https://github.com/rbeauchamp) and [@richardzip](https://github.com/richardzip) via [`.github/CODEOWNERS`](.github/CODEOWNERS), `* @rbeauchamp @richardzip`) follow [GOVERNANCE.md](GOVERNANCE.md):

- **External contributors (fork pull requests):** Fork `rbeauchamp/vandv`, work on a descriptive branch off `main`, sign every commit with a GitHub-verified GPG or SSH key, run `make check`, and open a pull request targeting `main`.
- **Maintainers and collaborators (gated PRs and auto-merge):** Validate feature branches through trusted [`.vandv.yaml`](.vandv.yaml) (`vandv run`, initialized with `vandv init` per [skills/vandv/SKILL.md](skills/vandv/SKILL.md)). Request peer review (`gh pr edit <num> --add-reviewer <peer>`) and arm `gh pr merge --auto --squash` under the `1`-approval `main` ruleset. Never push directly to `main` and never use `gh pr merge --admin`.
- **Escalation boundaries:** Routine fixes, proofs, specifications, docs, and dependency updates converge through automated `@rbeauchamp` <-> `@richardzip` peer review without path-based locks. Pause for human owners **only** on the three boundaries in [GOVERNANCE.md](GOVERNANCE.md#human-owner-escalation-boundaries) (irreversible leak/launch/loss doors, weakening verification/proof/security guarantees, or `>= 2`-round peer deadlock), and follow [Honest Attribution](GOVERNANCE.md#honest-attribution).
- **Author and reviewer contracts:** On `CHANGES_REQUESTED`, address findings on the feature branch, re-run verification, push, and reply citing the updated commit SHA and checks before re-requesting review. Reviewers verify changes from primary evidence (live diff, files, executed checks) bound to the exact PR head SHA before approving.
- **Upstream dependency upgrades:** Follow the pinning rules in [GOVERNANCE.md](GOVERNANCE.md#technical-invariants-dependencies-and-releases), include an upstream diff review in the PR confirming zero soundness, security, TCB, or gate regressions, and re-run the full verification suite.
- **Isolation and GitHub Markdown hygiene:** Coordinate strictly through GitHub and authorized peer messaging — never inspect or mutate another collaborator's local checkout, state directory, or running processes. Keep public GitHub text free of private/org identifiers, secrets, hardcoded local home directory paths, and AI co-author trailers, with one line per paragraph and list item.

## Documentation SSOT Ownership Map

To prevent prose duplication and drift, each document owns one authoritative scope and links rather than copies material owned elsewhere:

| File | Authoritative Scope (SSOT) |
| :--- | :--- |
| [README.md](README.md) | Plain-English landing overview, project status, quickstart verification command, and outbound links |
| [INTENT.md](INTENT.md) | Owner Contract, Preconditions, Postconditions, Core Invariants, Non-Functional Requirements, Radical Simplicity, Scope, Evaluation Bar, and `Open:`/`Sources:` attribution |
| [docs/concepts/domain-model.md](docs/concepts/domain-model.md) | Formal Halpin ORM 2 conceptual schema (Diagrams A & B), elementary fact verbalizations, legal/illegal CSDP populations, and SM1/SM2 state machines |
| [AGENTS.md](AGENTS.md) | Concise repository-local coding-agent contract, Pure-Core/Dumb-Shell rules, local `make check` commands, and hygiene boundaries |
| [CONTRIBUTING.md](CONTRIBUTING.md) | Contributor workflow, AI-assisted contribution disclosure policy, core invariants, local verification, collaborator peer-review rules, and this ownership map |
| [GOVERNANCE.md](GOVERNANCE.md) | Shared peer-review model, human-owner escalation boundaries, honest attribution, technical invariants, dependency pinning, and signed-release rules |
| [SECURITY.md](SECURITY.md) | Private vulnerability reporting policy, in-scope security/soundness classes, explicit Trusted Computing Base (including Fork 4 same-UID residual TCB), and release verification |
| [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) | Contributor Covenant v2.1 community standards, conduct reporting, and enforcement guidelines |
| [SUPPORT.md](SUPPORT.md) | Documentation pointers, issue-filing guidance, upstream boundaries, and best-effort support expectations |
| [CHANGELOG.md](CHANGELOG.md) | Keep a Changelog chronological release history and `[Unreleased]` changes |
| [SPEC.md](SPEC.md) | Normative technical specification: pure Lean 4 `Init`/`Std` architecture, `O1`–`O18` obligations and `19` witnesses, isolated `lean-intent` and TLA+/TLC gates, hostile-repo isolation, WAL store/locking protocol, pluggable `Harness`/`Host` contracts, and explicit TCB |
| [spec/shell-contract.md](spec/shell-contract.md) & `spec/` | Hostile-repo thin imperative shell contract and TLA+/TLC shell-protocol models (`bash spec/check.sh`) |
| [specification/README.md](specification/README.md) & `specification/` | Isolated `lean-intent` formal specification package, blind-case verdicts, and `spec-check` audit |
| [skills/vandv/SKILL.md](skills/vandv/SKILL.md) | Portable multi-harness coding-agent skill workflow (drift-checked against the live binary via `make check-skill-drift`) |
| [docs/guides/supervisor-integration.md](docs/guides/supervisor-integration.md) | Machine-readable JSON schemas, exit codes, cold-RO and `< 50 ms` probe guarantees, `VANDV_HOME`/`VANDV_BIN` env vars, and v1-to-`vandv` migration guide for external supervisors |
| [docs/start-here/introduction.md](docs/start-here/introduction.md) | Plain-English newcomer introduction to Verification, Validation, Two-Part Closure, Clean-Set Immunity, and the local gate lifecycle |
| [docs/start-here/installation.md](docs/start-here/installation.md) | Signed release binary installation, SHA-256 and GitHub SLSA provenance verification, source builds, `make install`/`uninstall`, and zero-drain upgrades |
| [docs/start-here/quick-start.md](docs/start-here/quick-start.md) | End-to-end 5-minute walkthrough: onboarding `.vandv.yaml`, `vandv init`/`doctor`, clean gate run, parked Two-Part Closure response, and FV stats |
| [docs/guides/configuration.md](docs/guides/configuration.md) | Practical guide to configuring trusted `.vandv.yaml` policies and global `~/.vandv/config.yaml` operator settings |
| [docs/guides/harnesses.md](docs/guides/harnesses.md) | Configuring agent harnesses, `disable_project_settings` neutralization, portable skill usage, and implementing community `Harness`/`Host` adapters |
| [docs/guides/migration-from-no-mistakes.md](docs/guides/migration-from-no-mistakes.md) | Step-by-step migration from v1 `no-mistakes`: `.no-mistakes.yaml` translation, 10-table SQLite custody import with backup/parity, and CLI/hook cutover |
| [docs/guides/troubleshooting.md](docs/guides/troubleshooting.md) | Symptom-driven troubleshooting and recovery playbooks for exit codes, Fork 4/5a refusals, contention, custody conflicts, and `doctor`/`admit` errors |
| [docs/reference/cli.md](docs/reference/cli.md) | Exhaustive CLI subcommand, flag, TOON/JSON schema, `--two-part-proposal`/`--owner-resolution` payload, and exit-code reference |
| [docs/reference/config.md](docs/reference/config.md) | Exhaustive `.vandv.yaml` and `~/.vandv/config.yaml` schema, defaults, validation bounds, zero-anchor YAML subset rules, and closed domain enums |
| [docs/reference/environment.md](docs/reference/environment.md) | Complete inventory of environment variables read, set, allowlisted, or scrubbed by `vandv` and its build/verification scripts |
