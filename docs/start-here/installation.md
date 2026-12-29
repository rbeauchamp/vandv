# Installation & Verification

`vandv` ships as a standalone, `<= 10 MiB`, `Init`/`Std`-only native binary for **macOS Apple Silicon (`darwin-arm64`)** and **Linux x86_64 (`linux-x86_64`)** with zero resident daemon and zero in-binary self-updater.

## Runtime Requirements

To operate `vandv` on repositories:

- **OS / Architecture:** macOS `arm64` (`darwin-arm64`) or Linux `x86_64` (`linux-x86_64`) with a local non-network filesystem for `VANDV_HOME` (default `$HOME/.vandv`).
- **Required:** `git` on `PATH`.
- **Optional (depending on workflow):**
  - GitHub CLI (`gh`) authenticated for GitHub pull request creation, attestation, and foreground CI checks.
  - A configured coding-agent harness binary (defaults to `agy`, overridable in `~/.vandv/config.yaml`; see [Harnesses](../guides/harnesses.md)).

## Option 1: Signed Release Archive (Recommended Once `v0.1.0+` Ships)

> **Pre-`v0.1.0` notice:** Signed binary archives are built and published by [`.github/workflows/release.yml`](../../.github/workflows/release.yml) once signed SemVer tags (`v0.1.0+`) are cut after explicit Owner launch sign-off. Until then, use [Option 2: Build & Install from Source](#option-2-build--install-from-source-zero-drain-atomic-upgrade).

Each release publishes three assets on [GitHub Releases](https://github.com/rbeauchamp/vandv/releases):

- `vandv-vX.Y.Z-darwin-arm64.tar.gz`
- `vandv-vX.Y.Z-linux-x86_64.tar.gz`
- `SHA256SUMS.txt`

Every deterministic POSIX `ustar` archive contains strictly three regular files: `LICENSE` (`0644`), `README.md` (`0644`), and `vandv` (`0755`).

### 1. Download Archive and Checksum Manifest

Set `VERSION` (for example `v0.1.0`) and `TARGET` (`darwin-arm64` or `linux-x86_64`):

```sh
VERSION="vX.Y.Z"
TARGET="darwin-arm64" # or linux-x86_64
ARCHIVE="vandv-${VERSION}-${TARGET}.tar.gz"

gh release download "$VERSION" \
  --repo rbeauchamp/vandv \
  --pattern "$ARCHIVE" \
  --pattern "SHA256SUMS.txt"
```

### 2. Verify SHA-256 Checksum & GitHub SLSA Provenance

Verify both the checksum manifest and the GitHub SLSA build provenance attestation before extracting:

```sh
# Linux
sha256sum --check --strict --ignore-missing SHA256SUMS.txt

# macOS
shasum -a 256 -c --strict --ignore-missing SHA256SUMS.txt

# GitHub SLSA build provenance attestation (requires gh CLI)
gh attestation verify "$ARCHIVE" \
  --repo rbeauchamp/vandv \
  --signer-workflow "rbeauchamp/vandv/.github/workflows/release.yml" \
  --source-ref "refs/tags/${VERSION}" \
  --deny-self-hosted-runners
```

If you also hold a local clone, verify the signed annotated Git tag directly:

```sh
git tag -v "$VERSION"
```

### 3. Extract and Install Atomically

```sh
mkdir -p "$HOME/.local/bin"
tar -xzf "$ARCHIVE" vandv
install -m 0755 vandv "$HOME/.local/bin/vandv"
```

Ensure `$HOME/.local/bin` is on your `PATH`, then confirm installation with [Post-Install Verification](#post-install-verification).

## Option 2: Build & Install from Source (Zero-Drain Atomic Upgrade)

### Source Build Prerequisites

- Pinned Lean 4 toolchain (`leanprover/lean4:v4.37.1` from [`lean-toolchain`](../../lean-toolchain), installable via `elan`).
- C11 compiler (`cc` — Clang on macOS or GCC/Clang on Linux), `make`, `git`, and `jq`.
- Running the full contributor suite (`make check`) additionally requires `java` (JDK 17+ for TLC), `ruby`, and `tar` on `PATH`, plus `curl` on cache miss (`scripts/check-hygiene.sh` auto-fetches SHA-256-pinned `shellcheck` `v0.12.0` from `shellcheck.pin` and `gitleaks` `8.30.1` from `gitleaks.pin` into `.lake/bin/`).

### Build and Install

```sh
git clone https://github.com/rbeauchamp/vandv.git
cd vandv
make install
```

By default, `make install` compiles `vandv` (`lake build --wfail vandv`) and installs it via [`scripts/install.sh`](../../scripts/install.sh) to `$HOME/.local/bin/vandv`. Override the target directory with absolute paths via `PREFIX` and/or `DESTDIR`:

```sh
# Custom user prefix
make install PREFIX="$HOME/.local"

# Staged packaging directory
make install DESTDIR="/tmp/vandv-stage" PREFIX="/usr/local"

# Safe removal (refuses symlinks, directories, or traversal segments)
make uninstall PREFIX="$HOME/.local"
```

### How Zero-Drain Atomic Upgrades Work

Because `vandv` has zero resident daemon and `scripts/install.sh` follows a fail-closed staging protocol:

1. Validates `PREFIX`, `DESTDIR`, and `$HOME` against a closed path allowlist (refusing relative paths, `.`/`..` traversal segments, `/` targets, symlinks, and non-regular destination files).
2. Verifies the compiled binary is `<= 10 MiB` (`10,485,760` bytes) and stages a `0755` sibling temp file in the destination `bin/` directory.
3. Runs **pre-swap cold read-only verification** (`--version`, `--help`, `capabilities --json`, and `doctor --json` against an absent temporary `VANDV_HOME`, confirming zero files are created).
4. Saves a backup of any existing binary, atomically swaps the staged binary into place with `mv -f`, and repeats **post-swap cold read-only verification** — rolling back automatically if any check fails.

Any active foreground `vandv` process finishes cleanly on its already-open inode while every subsequent invocation uses the upgraded binary immediately with **zero drain window**.

## Post-Install Verification

Run cold read-only probes to verify binary health without creating `VANDV_HOME`:

```sh
vandv --version
vandv capabilities --json
vandv doctor --json
```

Expected: `vandv doctor --json` reports `"healthy": true` (optional tools like `gh` or `agy` report `"status": "warn"` rather than `"fail"` if not yet installed on `PATH`).

Next: [Quick Start](quick-start.md) to onboard a repository and run your first gate check.
