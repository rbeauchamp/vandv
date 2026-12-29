# Cross-Platform NFR & Multi-Repository Dogfood Burn-In Report

This report records primary verification evidence for `rbeauchamp/vandv` Issue `#24`: cross-platform Non-Functional Requirement (NFR) benchmarks from [INTENT.md](../../INTENT.md#non-functional-requirements) measured on both `linux-x86_64` and `darwin-arm64`, paired with sustained anonymized multi-repository dogfood burn-in results ahead of pre-public audit (`#27`) and Owner launch review (`#28`).

All non-`vandv` repositories in the dogfood summary are anonymized as `Repository A` through `Repository D` by verification methodology (`tests_as_evidence: forbid` vs. `allow`), with zero private repository names, organization identifiers, machine-local paths, or internal run identifiers.

## 1. Cross-Platform NFR Benchmark Results

Cross-platform NFR measurements were captured verbatim from GitHub Actions CI run `52560738723` on PR `#61` (head `8d9c2527f57bf4db45b6dc996b1087aec96f7861`, CI merge commit `1b746e3`, merged to `main` as `497c37e8997dfc1ffd3c5bd5306cc88df7a3ef57`) executing `./scripts/bench-nfr.sh --require-audit --out-json "${nfr_dir}/nfr.json"` (after `make build` and `make audit` built `vandv` and `vandv-audit` under a hostile `TMPDIR`) on both `verify (ubuntu-24.04)` (`linux-x86_64`, job `162626993987`) and `verify (macos-latest)` (`darwin-arm64`, job `162626994195`). Both platforms reported `schema_version: 1`, `passed: true`, and `failures: []` (`tool_version: "vandv 0.0.0-dev"`, `25` measured iterations with `3` warmup runs for startup/status/stats, `15` measured iterations with `2` warmup runs for durable WAL commits, and `280` synthetic runs across `3` synthetic repositories with `170` primary-repo runs).

### 1.1 Footprint, Pure `Init`/`Std` Boundary & Latency Summary

| NFR Check (`INTENT.md` / `SPEC.md`) | Threshold | `ubuntu-24.04` (`linux-x86_64`) | `macos-latest` (`darwin-arm64`) | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| Shipped `vandv` binary size | `<= 10 MiB` (`10,485,760 B`) | `9,759,024 B` (`9.3069 MiB`; `726,736 B` / `6.9307%` headroom) | `5,283,520 B` (`5.0388 MiB`; `5,202,240 B` / `49.6124%` headroom) | PASS |
| Pure `Init`/`Std` symbols (`nm -g`) | `0` disallowed initializers, `0` forbidden symbols, `nm_anchors_ok: true` | `4,636` symbols, `905` initializers, `0` disallowed, `0` forbidden, `zero_lean_lake_symbols: true` | `3,403` symbols, `905` initializers, `0` disallowed, `0` forbidden, `zero_lean_lake_symbols: true` | PASS |
| Static soundness audit (`vandv-audit`) | `audit_required: true`, `audit_ran: true`, `audit_passed: true` | `audit_ran: true`, `audit_passed: true` | `audit_ran: true`, `audit_passed: true` | PASS |
| Warm startup (`vandv --version`, `n=25`) | `< 20 ms` median | median `2.153 ms` (min `1.983`, p95 `2.266`, max `2.278`, mean `2.154`) | median `3.367 ms` (min `2.781`, p95 `4.173`, max `4.234`, mean `3.435`) | PASS |
| Warm startup (`vandv capabilities --json`, `n=25`) | `< 20 ms` median | median `2.181 ms` (min `2.074`, p95 `2.311`, max `2.609`, mean `2.210`) | median `2.892 ms` (min `2.729`, p95 `3.131`, max `3.136`, mean `2.916`) | PASS |
| Cold absent-home `vandv status --json` (`n=25`) | `< 50 ms` median, `0` files created | median `2.580 ms` (min `2.445`, p95 `2.731`, max `2.808`, mean `2.583`), `0` files created | median `3.368 ms` (min `3.228`, p95 `4.159`, max `4.275`, mean `3.546`), `0` files created | PASS |
| Warm populated-home `vandv status --json` (`n=25`) | `< 50 ms` median | median `4.207 ms` (min `4.056`, p95 `4.487`, max `4.612`, mean `4.227`) | median `5.916 ms` (min `5.078`, p95 `6.542`, max `6.758`, mean `5.953`) | PASS |
| `vandv migrate db` parity (`280` runs / `3` repos / `112` legacy YAML blobs) | `<= 10,000 ms`, `parity_ok: true` | `401.695 ms`, `parity_ok: true`, `280` migrated changesets, `112` dropped blobs | `416.961 ms`, `parity_ok: true`, `280` migrated changesets, `112` dropped blobs | PASS |
| Durable WAL commit (`gate-escape`, `WAL+FULL+fullfsync`, `n=15`) | `<= 500 ms` median (`fdatasync` / `F_FULLFSYNC`) | median `24.292 ms` (min `22.796`, p95 `97.369`, max `97.369`, mean `32.394`) | median `78.846 ms` (min `50.366`, p95 `111.819`, max `111.819`, mean `80.172`) | PASS |
| Indexed `vandv stats --fv --json` (`170` passed changesets, `n=25`) | `< 50 ms` median | median `3.500 ms` (min `3.337`, p95 `3.770`, max `3.791`, mean `3.510`) | median `4.261 ms` (min `3.984`, p95 `5.492`, max `5.652`, mean `4.501`) | PASS |

### 1.2 Liveness, Custody Permissions & Hygiene Probes

Every liveness, custody permission, and process/lock-hygiene assertion in `scripts/bench-nfr.sh` passed identically on both platforms (`passed: true`):

| Liveness & Custody Assertion | Expected | `ubuntu-24.04` (`linux-x86_64`) | `macos-latest` (`darwin-arm64`) | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| Custody modes (`VANDV_HOME` / `state.sqlite3`) | `0700` / `0600` (`permissions_ok: true`) | `0700` / `0600` (`permissions_ok: true`) | `0700` / `0600` (`permissions_ok: true`) | PASS |
| `vandv init` & stage-and-prompt `admit-push` | `init_and_admit_push_ok: true` | `true` | `true` | PASS |
| Live `O_RDONLY` lock probes (`false_dead_probes`) | `10/10` live, `0` false-dead | `10` probes, `0` false-dead | `10` probes, `0` false-dead | PASS |
| `FailFast` same-branch contention | exit `11` (`failfast_contention_ok: true`) | exit `11` (`true`) | exit `11` (`true`) | PASS |
| Live `vandv gc`, run liveness & terminal status | `gc_live_ok`, `live_run_ok`, `terminal_status_ok` | `true`, `true`, `true` | `true`, `true`, `true` | PASS |
| Process & lock cleanup (`leaked_child_processes`, `orphaned_run_lock_files`) | `0` leaked children, `1` reaped lock, `0` orphaned locks | `0` leaked, `1` reaped, `0` orphaned | `0` leaked, `1` reaped, `0` orphaned | PASS |

### 1.3 Reproducing Benchmarks & Harness Self-Tests

Run the full NFR benchmark harness locally via `make bench-nfr` or verify its `63`-probe deterministic self-test suite (`4` positive + `34` usage/safety + `25` deliberate-break probes, enforced locally by `make check-hygiene` / `make check` and in CI by the `ubuntu-24.04` `hygiene-and-secrets` job `162626993725`):

```sh
make bench-nfr                         # builds vandv + vandv-audit and runs ./scripts/bench-nfr.sh --require-audit
./scripts/bench-nfr.sh --self-test     # runs all 63 isolated positive, safety, and deliberate-break probes
```

See [Makefile](../../Makefile), [scripts/bench-nfr.sh](../../scripts/bench-nfr.sh), and [.github/workflows/ci.yml](../../.github/workflows/ci.yml) for the pinned CI wiring and `--out-json` / `--out-markdown` options.

## 2. Sustained Multi-Repository Dogfood Burn-In Evidence

Local dogfood cutover migrated legacy v1 custody state via `vandv migrate db` across `16` repositories (`97` changesets, `97` changes, `301` swept changes, `484` confirmed change defects, `484` defect attributions, `476` two-part closures, `291` standing closures, `229` churn watermarks, `0` gate escapes, and `1,247` legacy YAML config blobs dropped, with an automatically verified `0600` pre-migration backup; see [docs/guides/migration-from-no-mistakes.md](../guides/migration-from-no-mistakes.md)).

### 2.1 Active Cutover Repositories (`18` Real `vandv`-Gated Merged PRs)

Following cutover (`#23`, merged in `#50`), sustained dogfooding executed live `vandv run` gates across `5` active cutover repositories spanning both `tests_as_evidence: forbid` and `tests_as_evidence: allow` methodologies, landing `18` real `vandv`-gated merged pull requests (exceeding the Issue `#24` `>= 10` acceptance bar) with `0` gate escapes:

| Repository | `tests_as_evidence` Policy | v1 Migrated Changesets Preserved | Live `vandv`-Gated Merged PRs | Pass-1 Clean-Pass PRs | Live Defect-Fix-Recheck PRs | Fail-Closed Parked Runs | Gate Escapes |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `rbeauchamp/vandv` *(self-hosting)* | `allow` *(proved zero-test `VandVCore/` + integration tests outside `VandVCore/`)* | `17` | `7` (`#50`, `#51`, `#54`, `#55`, `#56`, `#57`, `#61`) | `6` | `1` (`#61`) | `31` | `0` |
| `Repository A` *(anonymized)* | `forbid` | `5` | `3` | `3` | `0` | `0` | `0` |
| `Repository B` *(anonymized)* | `forbid` | `4` | `1` | `1` | `0` | `0` | `0` |
| `Repository C` *(anonymized)* | `allow` | `3` | `2` | `2` | `0` | `0` | `0` |
| `Repository D` *(anonymized)* | `allow` | `9` | `5` | `5` | `0` | `4` | `0` |
| **Total (`5` cutover repos)** | **`2` `forbid`, `3` `allow`** | **`38`** *(of `97` across `16` migrated repos)* | **`18`** *(at `main` snapshot `497c37e`; `#62` open in CI)* | **`17`** | **`1`** | **`35`** | **`0`** |

### 2.2 Coverage Across All Three Required Burn-In Regimes

Burn-in exercised all three operational regimes required by Issue `#24`:

1. **Pass-1 clean-pass PRs (`17` merged PRs):** Six self-hosted `rbeauchamp/vandv` PRs (`#50`, `#51`, `#54`, `#55`, `#56`, `#57`) plus `11` PRs across `Repository A` through `Repository D` (`3` in `Repository A`, `1` in `Repository B`, `2` in `Repository C`, and `5` in `Repository D`) passed their configured independent gate sweeps (`review`, `document`, `verify`, and `lint` where not covered by `verify`) on pass 1 with zero confirmed defects and zero ceremony tax (`O11`, `O12`), published attested PRs, verified foreground CI, and exited `0` immediately at `checks-passed`.
2. **Live defect-fix-recheck PR (`rbeauchamp/vandv#61`, `bb9a6250` -> `8d9c2527` -> merged `497c37e`):** On initial author commit `bb9a6250`, `review` passed clean (`0` findings) and `document` caught a confirmed factual documentation attribution defect in `SPEC.md` Section 11 (which attributed `--self-test` to `make bench-nfr` rather than `make check-hygiene` and CI `hygiene-and-secrets`). SM1-grounded RCA submitted a valid non-reserved Two-Part Closure (`fixed-before-landing` plus `deferred-within-bounds` under `guard-bloat` and `proportionality`), dispatched `execFixerRepair` to edit `SPEC.md` and land GitHub-verified SSH-signed commit `8d9c2527` (`fix(vandv): repair document defect`), completed full independent re-verification (`review`, `document`, and `verify`) on `8d9c2527` with `0` open defects, synthesized a non-stub PR narrative, waited for `4/4` green CI checks (run `52560738723`), and merged cleanly as `497c37e`.
3. **Fail-closed Owner-parked runs (`35` parked runs across `rbeauchamp/vandv` and `Repository D`):** Both non-reserved effort/CI pauses and reserved Fork 4 Owner triggers halted cleanly at exit `10` with zero unauthorized bypasses, zero silent `passed_with_override` passes, and zero unauthorized `owner-decided` journal mutations. Across the `35` parked runs (a single run may report multiple simultaneous reasons), `vandv` enforced `auto-fix-budget-exhausted` (`4` runs), `forge-ci-blocking` (`1` run, zero-check registration race fixed in `#49`), `elimination-falsified` (`16` runs), `chronic-churn` (`6` runs), `owner-accepted-risk-approval` (`5` runs), `recurrence-owner-resolution` (`4` runs), `deferred-expired` (`2` runs), and `missing-two-part-closure` (`30` runs, primarily paired with reserved triggers or prior to `#52`'s SM1-grounded RCA prompts).

### 2.3 Real Dogfood Defects Caught & Tracked or Fixed Upstream

Sustained dogfooding surfaced six concrete upstream defects, three already fixed and merged through `vandv`'s own gate and three tracked openly ahead of `v0.1.0`:

| Issue | Status & Fix PR | Defect Caught During Burn-In & Structural Resolution |
| :--- | :--- | :--- |
| `#45` | Closed (`#51`, `d8579a8`) | Local-vs-CI parity gaps (`gitleaks` remote-only, unpinned `shellcheck`, narrow Linux ELF size headroom, and C warning drift); fixed by SHA-256-pinning `gitleaks` (`8.30.1`) and `shellcheck` (`v0.12.0`), reclaiming Linux ELF headroom (`9.3069 MiB <= 10 MiB` on `#61`), and tightening local `csrc/` portability warning checks. |
| `#52` | Closed (`#54`, `5cc517f`) | Un-grounded RCA prompts omitted per-source SM1 standing state and wire schemas (causing non-reserved defect runs to park at `repair_rounds: 0/3`) and asked read-only `document` turns for non-empty `modified_paths`; fixed by surfacing live `projectSM1Standing` state, adding `EliminationForm`/`DeferralBound`/`SM1StandingKind` completeness proofs, and aligning read-only `document` prompts (subsequently verified live in `#61`). |
| `#53` | Closed (`#55`, `0898f33`) | `vandv run` published literal `None.` stubs across `.github/pull_request_template.md` headings; fixed by pre-publish read-only PR narrative synthesis grounded in validated gate artifacts, 72-character word-boundary title derivation, and enriched redacted `vandv logs --json` inspection. |
| `#58` | Open *(at snapshot `497c37e`)* | Five global `~/.vandv/config.yaml` keys (`log_level`, global `auto_fix.*`, `review.max_fix_rounds`, `verify.max_fix_rounds`, `rebase.strategy`) and two `.vandv.yaml` keys (`heavy_steps.<step>.timeout`, `auto_fix.ci`) are schema-validated fail-closed but not yet runtime-wired; tracked to wire or retire dead keys with behavioral parity tests before `v0.1.0`. |
| `#59` | Open *(at snapshot `497c37e`)* | Non-reserved `auto-fix-budget-exhausted` parks currently lack a same-branch author re-sweep path after local fixes without Fork 4 interactive PTY intervention, prompting branch-cloning workarounds that inflate `changes_entered` and fabricate multi-change SM1 recurrence; tracked to add a kernel-proved non-reserved author re-sweep transition while preserving all reserved Owner pauses. |
| `#60` | Open *(at snapshot `497c37e`; PR `#62` in flight)* | Isolated bare gate mirrors did not materialize standard base refs (`refs/remotes/<remote>/<base>`, `refs/heads/<base>`, `refs/remotes/<remote>/HEAD`), surfaced when onboarding an additional `forbid`-policy repository whose native `commands.verify` diffs against `origin/<default_branch>`; fix PR `#62` opened at snapshot `497c37e`. |

### 2.4 Safety, Custody & Leak Outcome

Inspection of the live `0700`/`0600` local custody store (`state.sqlite3`), `vandv stats --fv --json`, and cross-platform NFR receipts confirms every Issue `#24` safety bar:

- **Data-loss events:** `0` (all `97` migrated v1 changesets and all live journal entries remained intact with a verified `0600` pre-migration SQLite backup and `0` stranded `pending_effects`).
- **Authority violations:** `0` (`0` unauthorized `owner-decided` events, `0` silent `passed_with_override` runs, and fail-closed exit `10` on all `35` parked runs).
- **Unrecoverable crash states:** `0` (`0` non-empty `pending_effects` rows across the local custody store at the pre-commit snapshot, distinct from `3` recoverable pre-`#47`/`#49` `dead` runs from `2026-12-27` with no live `vandv` process—`1` in `rbeauchamp/vandv` stopped at `verify` and `2` in `Repository D` stopped at `review` and `verify`; `HonestLiveness` in `VandVCore/Projections.lean` only persists `idle`, `working`, `parked`, or `terminal` into `run_status_index` and `branch_status_index`, while `classifyObservedLiveness` in `VandVShell/Locks.lean` derives `dead` dynamically during cold read-only `vandv status --json` probes when a persisted `working` row has an `unlocked` or `missing` kernel `flock` lock, reporting `lock_state: "unlocked"`, `run.status: "dead"`, and `run.liveness: "dead"` for all `3` runs).
- **Process and lock leaks:** `0` (`0` leaked child processes, `0` false-`dead` probes, and `0` orphaned `run-*.lock` files verified by `scripts/bench-nfr.sh --require-audit` on both `ubuntu-24.04` and `macos-latest`).
- **Gate escapes:** `0` across all `5` active cutover repositories and all `16` migrated repositories.

## 3. Honest Boundaries & Remaining Milestones

- **Local vs. CI verification split:** Multi-repository dogfood burn-in (`18` real merged PRs and `16`-repository v1 SQLite migration) and `darwin-arm64` execution of the `63`-probe `./scripts/bench-nfr.sh --self-test` suite (via `make check-hygiene` / `make check`) ran locally on `darwin-arm64`; in GitHub Actions CI run `52560738723`, the cross-platform `verify` matrix executed `./scripts/bench-nfr.sh --require-audit --out-json "${nfr_dir}/nfr.json"` natively on both `ubuntu-24.04` (`linux-x86_64`, job `162626993987`) and `macos-latest` (`darwin-arm64`, job `162626994195`), while the `ubuntu-24.04` `hygiene-and-secrets` job (job `162626993725`) executed `./scripts/bench-nfr.sh --self-test`.
- **Open dogfood follow-ups:** Issues `#58`, `#59`, and `#60` (with fix PR `#62` open at snapshot `497c37e`) remain explicitly tracked upstream and are not masked by prose workarounds.
- **Residual Trusted Computing Base:** Machine-checked Lean 4 proofs (`O1`–`O16` and `17` witnesses) cover `VandVCore`; the POSIX C shim, vendored SQLite `3.55.0`, host binaries, and Fork 4 same-UID Owner-auth boundary remain part of the explicitly documented TCB in [SPEC.md](../../SPEC.md#11-trusted-computing-base-tcb) and [SECURITY.md](../../SECURITY.md#out-of-scope-and-trusted-computing-base).
- **Separate pre-launch milestones:** Issue `#27` (pre-public clean-room hygiene, TCB, and independent adversarial security audit) and Issue `#28` (explicit human Owner Go/No-Go sign-off before flipping `PRIVATE -> PUBLIC`, enabling public GitHub security features, cutting `v0.1.0`, and retiring legacy v1) remain separate tracked milestones outside `#24`.
