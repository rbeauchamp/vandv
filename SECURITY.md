# Security Policy

## Plain-English Overview

`vandv` is a local Verification and Validation gate built around a machine-checked pure Lean 4 functional core (`VandVCore`) and a minimal imperative shell (`VandVShell` / `VandVCLI`). A security or soundness bug in `vandv` is anything that bypasses the pure-core Owner Contract or authority boundaries, breaks proof or audit invariants, allows untrusted repository inputs to hijack execution or exfiltrate scrubbed credentials, introduces memory/SQLite/filesystem/lock corruption in the shell or C FFI layer, or compromises CI and release supply-chain pinning.

## Supported Versions

| Version | Supported |
| :--- | :--- |
| `main` (pre-`v0.1.0` development) | Yes |

Once `v0.1.0` ships, security fixes will land on `main` and ship as signed Semantic Versioning tags on [GitHub Releases](https://github.com/rbeauchamp/vandv/releases).

## Reporting a Vulnerability

Please report security and soundness vulnerabilities **privately** using [GitHub Private Vulnerability Reporting for rbeauchamp/vandv](https://github.com/rbeauchamp/vandv/security/advisories/new).

> **Note on pre-launch private repository availability:** While `rbeauchamp/vandv` remains `PRIVATE` during pre-`v0.1.0` development, GitHub Private Vulnerability Reporting is unavailable on private personal repositories without GitHub Advanced Security and activates immediately upon the Owner-approved `PRIVATE -> PUBLIC` launch. During the private bootstrap phase, report security or soundness flaws directly to [@rbeauchamp](https://github.com/rbeauchamp) via private collaborator channels rather than opening issues or pull requests containing exploit details.

- **Do not** open public issues, pull requests, commit messages, or comments describing unpatched vulnerabilities, soundness bypasses, or exploit inputs.
- Include the affected commit SHA or release tag, OS and architecture, minimal reproducible proof of concept, observed versus expected behavior, and the violated security or soundness boundary.
- **Response, disclosure, and safe harbor:** `vandv` is maintained on a best-effort basis with no contractual SLA. As non-binding targets, maintainers aim to acknowledge private reports within 7 days and coordinate public disclosure once a fix is released (or after 90 days from report receipt). Good-faith security research performed against your own isolated local checkout and reported privately under this policy is welcome.
- **Report quality bar:** Every report must demonstrate a concrete, reproducible violation of an in-scope boundary below. Unverified automated scanner dumps, speculative AI-generated advisories, and reports targeting documented out-of-scope Trusted Computing Base boundaries will be closed without engagement.

## In-Scope Vulnerability and Soundness Classes

- **Pure-core soundness and authority bypasses:** Any transition, decoder, replay, or projection bug in `VandVCore` that admits an invalid state, permits a silent single-instance band-aid without Two-Part Closure, allows an unauthorized author, fixer, unattended automation, or solo authoring human owner to self-certify `Eliminated Upstream`, bypasses any of the six reserved Owner pause triggers, or drops held work custody.
- **Proof, specification, and audit bypasses:** Any `sorry` (`sorryAx`), unauthorized custom axiom beyond `[propext, Classical.choice, Quot.sound]`, `Lean.ofReduceBool`/`Lean.trustCompiler`, `unsafe`, `partial`, `opaque`, `@[implemented_by]`, `@[extern]`, `@[init]`, `IO`/`BaseIO`/`EIO`/`EST`, `panic`/`*!`, `dbgTrace`, disallowed `Lean`/`Lake` import in production targets (`VandVCore`, `VandVShell`, `VandVCLI`, `VandVFFI`, `vandv`), or disconnect between `VandVCore` theorems, `vandv-audit`, `spec/` TLA+/TLC and `specification/` checks, and the executing `vandv` binary.
- **Hostile-repository Git and agent neutralization bypasses:** Any crafted repository state (refs, branches, `.git/config`, hooks, symlinks, worktrees, workspace instruction files, or lifecycle hooks) that causes `vandv` to load policy or required checks from an untrusted branch instead of trusted default-branch state, leak scrubbed credentials (`GH_TOKEN`, `GITHUB_TOKEN`, `SSH_AUTH_SOCK`), execute repository commands while `allow_repo_commands: false`, or launch read-only checking steps without verified instruction neutralization outside the target repository.
- **C FFI, SQLite WAL, filesystem, and lock safety flaws:** Any memory safety defect, SQL injection or unparameterized query flaw, non-atomic or torn-write journal defect, symlink traversal (`O_NOFOLLOW` bypass), TOCTOU descriptor mismatch (`fstat != stat`), overly permissive file/directory permissions (weaker than `0o700`/`0o600`), process-wide `umask` mutation, orphan process-group leak (`setpgid`/`killpg`), or `FailFast` lock/lease bypass in `VandVShell` and `csrc/`.
- **Supply-chain, CI, and release pinning flaws:** Any checksum verification bypass, unpinned GitHub Action, workflow expression injection, symlink/path-traversal write, or provenance verification bypass in build scripts or `.github/workflows/`.

## Out of Scope and Trusted Computing Base

Because a verification tool only earns trust when it states what it proves and what it assumes, the following components lie in `vandv`'s explicit Trusted Computing Base (TCB) rather than inside its machine-checked guarantees:

- **Lean 4 toolchain and kernel:** `leanprover/lean4:v4.37.1` kernel, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), Lean runtime, and the host C compiler and linker.
- **Minimal zero-logic POSIX C shim (`csrc/vandv_posix.{c,h}`, `VandVFFI`):** Thin C FFI wrappers invoking host OS POSIX syscalls (`flock`, `fstat`/`stat`, `O_NOFOLLOW`, `open`/`mkdir` permission modes, `setpgid`/`killpg`, `F_FULLFSYNC`/`fdatasync`, `RLIMIT_NOFILE`, local-mount checks, and `isatty`/process-ancestry inspection) — covered by real OS/FFI integration tests (`make test-ffi`) and sanitizers rather than Lean proofs.
- **Vendored `sqlite3.c` amalgamation (`csrc/sqlite3/`, `csrc/vandv_sqlite.{c,h}`, `VandVFFI.Sqlite`):** Official upstream SQLite `3.55.0` C amalgamation pinned in `csrc/sqlite3/sqlite3.pin` (verified by `make check-sqlite-pin`) and invoked strictly via parameterized C FFI bindings with hardened compile flags, WAL mode, `BEGIN IMMEDIATE`, `PRAGMA busy_timeout=5000`, `PRAGMA synchronous=FULL`, `PRAGMA fullfsync=ON`, `PRAGMA foreign_keys=ON`, and `0o600` file/sidecar verification — covered by C ASan/UBSan and Lean WAL integration tests (`make test-store`) rather than Lean proofs.
- **External CLI, forge, and harness binaries:** Host OS kernel and filesystem, `git`, forge CLI (`gh`), and configured coding-agent harness binaries together with their upstream model providers.
- **Portable same-UID Owner-auth residual TCB (Owner-confirmed Fork 4, `2026-12-22`):** `vandv` enforces a portable Owner-auth floor — interactive TTY verification, non-agent process-ancestry checks, strict credential environment scrubbing (`GH_TOKEN`, `GITHUB_TOKEN`, `SSH_AUTH_SOCK`), and `allow_repo_commands: false` by default. OS-level sandboxing (`sandbox-exec`, Landlock, or containers) is intentionally deferred until untrusted-repository execution need is empirically proven. Accordingly, an already-compromised hostile process executing under the **same OS user UID** (or arbitrary user-enabled repository commands when an owner explicitly sets `allow_repo_commands: true`) sits inside the same-UID residual TCB and can access UID-level user resources; `vandv` does not claim same-UID OS-sandbox containment.

Reports relying solely on these documented TCB assumptions are out of scope unless triggered by a defect in `vandv`'s own code, contracts, neutralization boundary, or verification scripts.

## Release Verification

Signed binary releases (`vandv-vX.Y.Z-darwin-arm64.tar.gz` and `vandv-vX.Y.Z-linux-x86_64.tar.gz`, each containing strictly the verified `<= 10 MiB` `Init`/`Std`-only `vandv` binary, `LICENSE`, and `README.md`) are published by [`.github/workflows/release.yml`](.github/workflows/release.yml) strictly from GitHub-verified signed annotated SemVer tags (`vMAJOR.MINOR.PATCH`) on `origin/main` protected by the `release-tags` ruleset. Every release run re-verifies the full CI gate via `workflow_call`, checks version/`CHANGELOG.md` lockstep parity, verifies binary size, dynamic library allowlists, and zero `Lean`/`Lake` module initializers, and ships `SHA256SUMS.txt` alongside GitHub SLSA build provenance attestations (no public `v0.1.0` tag is cut before Owner sign-off). Verify any downloaded archive before execution:

```sh
# Verify the signed annotated Git tag in a clone
git tag -v vX.Y.Z

# Verify the downloaded archive checksum (Linux)
sha256sum --check --strict --ignore-missing SHA256SUMS.txt

# Verify the downloaded archive checksum (macOS)
shasum -a 256 -c --strict --ignore-missing SHA256SUMS.txt

# Verify the GitHub SLSA build provenance attestation via GitHub CLI
gh attestation verify vandv-vX.Y.Z-<os>-<arch>.tar.gz \
  --repo rbeauchamp/vandv \
  --signer-workflow "rbeauchamp/vandv/.github/workflows/release.yml" \
  --source-ref "refs/tags/vX.Y.Z" \
  --deny-self-hosted-runners
```
