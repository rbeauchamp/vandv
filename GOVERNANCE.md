# Governance

## Plain-English Overview

`vandv` holds software changes to real verification and validation guarantees, and its own governance follows the same discipline: fixes, proofs, specifications, documentation, and dependency updates move through automated peer review and deterministic checks without unnecessary ceremony. Work pauses for human owners strictly on an irreversible leak, launch, or loss door, a weakening of verification, proof, or security guarantees, or a peer-review deadlock — never bypassed administratively or backed by fabricated quotes.

## Roles and Shared Peer Review

- **Code Owners:** [@rbeauchamp](https://github.com/rbeauchamp) (owner) and [@richardzip](https://github.com/richardzip) via [`.github/CODEOWNERS`](.github/CODEOWNERS) (`* @rbeauchamp @richardzip`).
- **Automated Peer Review and Auto-Merge:** Pull requests converge via `@rbeauchamp` <-> `@richardzip` agent-to-agent peer review and `gh pr merge --auto --squash` under the `1`-approval `main` ruleset (required `CODEOWNERS` review, verified GPG/SSH-signed commits, linear squash-only history, no force-pushes or deletions, resolved review threads, stale-review dismissal, required CI checks, zero bypass). Direct pushes to `main` and `--admin` bypasses are forbidden.
- **No unnecessary gates:** No file path carries a human-approval lock, and no pre-PR GitHub Issue is required before code, proof, specification, or documentation changes.
- **CI and public repository security checks:** Required CI enforces cross-platform Lean/`vandv-audit`/runtime/NFR/TLA+ verification across `ubuntu-24.04` and `macos-latest` and OS-independent Regula/`lean-intent`/zero-comment verification in required `verify (ubuntu-24.04)` on every pull request, signed-tag release (`workflow_call`), weekly scheduled `main` run (for rolling runner-image drift), and manual dispatch — plus local cross-platform `make check` — while skipping redundant post-merge `verify` reruns on `push` to `main` (whose squash-only tree already passed strict `HEAD`-parity PR checks under the zero-bypass `main` ruleset; `lint-workflows` via `actionlint`/`zizmor` and `hygiene-and-secrets` still run on every `push` to `main`, and Dependency Review runs on every pull request; see [`.github/workflows/ci.yml`](.github/workflows/ci.yml)), alongside `main`/scheduled OpenSSF Scorecard publishing ([`.github/workflows/scorecard.yml`](.github/workflows/scorecard.yml)), server-side GitHub Actions full-length SHA-pinning and `CODEOWNERS` enforcement, immutable releases, GitHub CodeQL (`all` security alerts and `errors_and_warnings`), Secret Scanning, Push Protection, and Private Vulnerability Reporting on the public repository.
- **Community and Security:** Participate under [CONTRIBUTING.md](CONTRIBUTING.md) and [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md) ([MIT License](LICENSE)); report security or soundness flaws privately per [SECURITY.md](SECURITY.md).

## Human-Owner Escalation Boundaries

Pause approval and escalate to `@rbeauchamp` and `@richardzip` **only** on:

1. **Un-revertible leak, launch, or loss doors:** Exposing secrets, private/org identifiers, or local home paths; destructive repository, branch, tag, or commit-history loss; or irreversible repository-lifecycle doors (`PRIVATE -> PUBLIC` visibility flip and initial public release publication).
2. **Weakening verification, proof, or security guarantees:** Loosening Lean 4 pure-core proofs (`VandVCore`), zero-unit-test substitution inside `VandVCore/`, `vandv-audit`, `regula`, `lean-no-comments`, `spec/` TLA+/TLC invariants, `specification/` (`lean-intent`), hostile-repo neutralization, Fork 4 portable Owner-auth and credential-scrubbing protections, supply-chain pinning, branch/tag protections, or required CI checks.
3. **Peer deadlock (`>= 2` rounds):** A technical or design disagreement unresolved after two or more review rounds. When peer discussion cannot settle it, [@rbeauchamp](https://github.com/rbeauchamp) makes the final call and records the rationale in the pull request or issue.

## Honest Attribution

Never fabricate, backdate, or rewrite human owner confirmations or `by <owner>` / `as owner` quotes. Separate Owner-confirmed decisions explicitly from peer-reviewed and agent-derived engineering refinements below [INTENT.md](INTENT.md) without mandatory confirmation stops.

## Technical Invariants, Dependencies, and Releases

- **Technical invariants:** Preserve `100%` pure Lean 4 `Init`/`Std`-only production binaries (`VandVCore`, `VandVShell`, `VandVCLI`, `vandv` — never `import Lean`), `vandv-audit`, `regula` (`v0.20.1`, `standard-logical`), `lean-no-comments` (`v0.7.1`, `0` comments / `0` lines), zero tracked Python, and standalone multi-harness CLI layout (root [AGENTS.md](AGENTS.md), no root `plugin.json`).
- **Dependency pinning:** Pin `lean-toolchain`, `regula`, `lean-no-comments` (`no-comments.pin`), `shellcheck` (`shellcheck.pin`), `gitleaks` (`gitleaks.pin`), `tla2tools.jar`, `csrc/sqlite3/sqlite3.{c,h}` (`csrc/sqlite3/sqlite3.pin`), GitHub Actions, and `lean-intent` to immutable GPG/SSH-signed SemVer tags or verified SHA-256 digests with a PR diff review confirming zero soundness, security, or TCB regressions.
- **Signed releases:** Releases follow [Semantic Versioning](https://semver.org/) via a peer-reviewed, CI-green version + [CHANGELOG.md](CHANGELOG.md) PR on `main`, followed by a signed annotated `v*` tag protected by the `release-tags` ruleset (automated signed-release publication with `SHA256SUMS.txt` and SLSA provenance is defined in [`.github/workflows/release.yml`](.github/workflows/release.yml)). Unreviewed tags are forbidden.

## Maintainer Changes

[@rbeauchamp](https://github.com/rbeauchamp) invites new maintainers based on sustained, high-quality contributions aligned with the project's formal verification and security invariants. Any maintainer may step down at any time via a pull request updating this file and [`.github/CODEOWNERS`](.github/CODEOWNERS).
