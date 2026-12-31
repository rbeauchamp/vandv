# `VandVSpecification` (Isolated `intent-first` Sub-Package)

This directory is a standalone Lake package (`vandv_specification`) enforcing package isolation for `rbeauchamp/vandv`:

- **Root package (`VandVCore`, `VandVShell`, `VandVCLI`, `vandv`):** Depends strictly on Lean `v4.37.1` `Init`/`Std` (plus `regula` as its dev-only lint driver and `vandv-audit` as its dev-only soundness auditor). Zero `lean-intent` or `specification/` weight ships in any production library or binary (`vandv` stays well under `10 MiB`).
- **Specification sub-package (`VandVSpecification`, `spec-check`):** Pins `rbeauchamp/lean-intent` (`v0.9.0`, opt-in confirmation mode), `regula` (`v0.20.1`), and the parent `vandv` package (`path = ".."`) to state cone-independent `IntentRecord` contracts for the pure gate kernel and snapshot rehydration engine, prove Step 2 adequacy (`O2`, `O2Run`, `O3`, `O4`, `O5`, `¬ O5 .eq`, adversarial attack rejections), mechanize Step 3 concrete blind-formalization verdicts (`BlindComparison.cases`), link Step 5 `Implementation` directly to `VandVCore.Obligations` (`O1`–`O18`) and `VandVCore.Proofs`, and verify compiled IR reachability (`Execution.Read.checkStrictWith` via sequential per-executable `--internal-worker-executable` isolation for `O(1)` `CompactedRegion` memory) while preserving genuine recorded human confirmations honestly in [confirmation.md](confirmation.md) (with zero `OwnersLog` declarations).

## Verification Gate

From the repository root, build and verify the root package first, then run the isolated specification gate (also wired as `make check-specification`, enforced in CI via required `verify (ubuntu-24.04)` on pull requests, signed-tag releases, weekly scheduled `main` runs, and manual dispatches, and run locally on both Linux and macOS via `make check`):

```sh
make build
make lint
make audit
make smoke
make test-ffi
make test-core-smoke
make test-admit
make test-agent
make test-git
make test-forge
make test-store
make test-locks
make test-driver
make test-cli
make test-e2e
make test-migrate
make check-sqlite-pin
make check-specification
make check-comments
make check-shell-boundaries
```

`make check-specification` runs `lake exe spec-check --self-test` (independent per-guard negative-mutation and scope-boundary probes covering library glob discovery, module coverage, cone independence, `CodeAudit`, retired `OwnersLog` rejection, `Required` membership, execution reachability, and specification/production axiom/opaque audits) before running `lake exe spec-check`, which enforces all seven formal verification surfaces fail-closed across wildcard-discovered `VandVSpecification.*`, `VandVCore.*`, `VandVShell.*`, and `VandVCLI.*` libraries:

1. **Cone independence (`Cone.requireIndependent`):** Dynamically discovers `VandVCore` modules via Lake (`globs = ["VandVCore.*"]`), fails closed if any `VandVCore.Decoders*` or `VandVCore.Step*` module is missing from `Cone.implModules`, and excludes every non-trivial implementation declaration across `VandVCore.Decoders`, `VandVCore.Step` (barrel), and all eight `VandVCore.Step.*` modules (`SM1`, `Authority`, `Proposals`, `Sweep`, `Publish`, `Recovery`, `Owner`, `Kernel`) from the definition cone of both `VandVSpecification.Records.kernelStepRecord` and `VandVSpecification.Records.replaySnapshotRecord`.
2. **CodeAudit scan (`CodeAudit.requireCodes`):** Scans every built `VandVSpecification` module (discovered via `globs = ["VandVSpecification.*"]`) for `Verdicts`/`WitnessVerdicts`/`HasCode`/`ExactCode` targets (`0` primitive targets because both deliverables operate on composite `VandVCore` domain types to keep `lean-intent` strictly outside `VandVCore`, backed by explicit non-vacuity, `¬ O5 .eq`, and adversarial reject-all / idemp-all / no-op / accept-all attack theorems).
3. **Retired-`OwnersLog` fail-closed guard (`Confirmation.Read.declaredIn`):** Rejects any `LeanIntent.OwnersLog` declaration in built `VandVSpecification` modules so an unchecked or synthetic in-Lean `OwnersLog` can never be introduced; genuine owner confirmations live honestly in [confirmation.md](confirmation.md), [INTENT.md](../INTENT.md), and Git history.
4. **Implementation registration (`Implementation.Read.check`):** Confirms both deliverables (`kernelStepDeliverable`, `replaySnapshotDeliverable`) are implemented with zero awaiting deliverables.
5. **Package-scoped required obligations (`Required.Read.check` with `Required.lakePackageId`):** Audits every required theorem across both deliverables (`O2`, `O2Run`, `O3`, `O4`, `O5`, `¬ O5 .eq`, adversarial attack rejections, plain-English consequences, all mechanized blind-case theorems under `BlindComparison.cases`, all `18` `O1`–`O18` core obligation closures `impl_o1_*`..`impl_o18_*`, and `meets`/`fulfilled`/`refines` theorems), with zero deferred `O2Run` and zero unproved comparison directions.
6. **Strict compiled IR execution reachability (`Execution.Read.checkStrictWith` + `--internal-worker-executable`):** Isolates each executable's `Lean.importModules` call in a sequential short-lived worker subprocess via `Execution.Read.inspectVia` and `Execution.Read.runExecutableWorker` so unfreed Lean `CompactedRegion` heaps stay `O(1)` per executable instead of accumulating `O(N)` across all executables, while verifying that both proved executable subjects (`VandVCore.step` and `VandVCore.replaySnapshot`) are reached in compiled IR of both the shipped `vandv` production CLI binary and `vandv-core-smoke` (removing `vandv` from `Cone.exemptExecutables`), keeping explicit non-claiming exemptions strictly to `vandv-audit` (dev-only static environment auditor) and the `11` dev-only FFI, shell, CLI, E2E, and migration integration test executables (`vandv-posix-test`, `vandv-store-test`, `vandv-locks-test`, `vandv-admit-test`, `vandv-agent-test`, `vandv-git-test`, `vandv-forge-test`, `vandv-driver-test`, `vandv-cli-test`, `vandv-e2e-test`, `vandv-migrate-test`).
7. **Standard-axiom & scope-boundary audit:** Verifies wildcard submodule globs across `VandVSpecification`, `VandVCore`, `VandVShell`, and `VandVCLI`, imports every discovered module, fails closed if any discovered `VandVShell`/`VandVCLI` module is missing from `Cone.prodAuditModules`, and verifies every `.defnInfo` and `.thmInfo` across every built specification module and all `30` production shell/CLI modules (`VandVShell` barrel, `VandVShell.Runtime`, `VandVShell.Posix`, `VandVShell.Admit`, `VandVShell.Auth`, `VandVShell.Agent`, `VandVShell.Git`, `VandVShell.Custody`, `VandVShell.Host`, `VandVShell.GitHub`, `VandVShell.Store`, `VandVShell.Store.Codec`, `VandVShell.Locks`, `VandVShell.GC`, `VandVShell.Driver`, `VandVShell.Driver.Types`, `VandVShell.Driver.Commands`, `VandVShell.Driver.Prompts`, `VandVShell.Driver.Effects`, `VandVShell.Migrate`, `VandVCLI`, `VandVCLI.Args`, `VandVCLI.Format`, `VandVCLI.Context`, `VandVCLI.Doctor`, `VandVCLI.Hook`, `VandVCLI.Respond`, `VandVCLI.Migrate`, `VandVCLI.Commands`, `VandVCLI.Main`) depends strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry`, custom axioms, or `opaque` declarations (allowing zero-declaration barrel modules while still rejecting any `sorry`, custom `axiom`, or `opaque` added directly to them).

## Deliverables & Obligation Links

| Specification Record | Executing Subject | Freedom (`O5`) | Core Obligations Linked |
| :--- | :--- | :--- | :--- |
| `VandVSpecification.Records.kernelStepRecord` | `VandVCore.step` | `KernelStepFreedom` (non-degenerate: `kernelStep_not_o5_eq` proved) | `O2`–`O18` (`impl_o2_*`..`impl_o18_*`) |
| `VandVSpecification.Records.replaySnapshotRecord` | `VandVCore.replaySnapshot` | `ReplaySnapshotFreedom` (non-degenerate: `replaySnapshot_not_o5_eq` proved) | `O1` (`impl_o1_replaySnapshotEquivalence`) |

## Additional Records

- [confirmation.md](confirmation.md): Honest provenance log of genuine recorded owner confirmations (`2026-12-20`, `2026-12-22`, `2026-12-29`, and `2026-12-31`), strictly separated from agent-decided engineering choices below `INTENT.md`.
- [comparison-notes.md](comparison-notes.md): Independent Phase 4 `136`-case and `#90` `75`-case blind formalization comparison notes, three-path isolation evidence, and mechanized theorem index (`29` theorems in `VandVSpecification/BlindComparison.lean`).
