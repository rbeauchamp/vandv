# Support

## Plain-English Overview

Need help understanding `vandv`'s Owner Contract, running local Lean 4 verification checks, or clarifying Trusted Computing Base boundaries? Start with the documentation and checks below before opening an issue.

> **Architecture & Verification:** See [SPEC.md](SPEC.md) for the runtime architecture and Trusted Computing Base specification, [spec/shell-contract.md](spec/shell-contract.md) for the imperative shell contract, [CHANGELOG.md](CHANGELOG.md) for release notes, and [docs/verification/pre-public-audit.md](docs/verification/pre-public-audit.md) for the pre-public clean-room and adversarial security audit report.

## 1. Check Existing Documentation First

- **Project overview and status:** [README.md](README.md)
- **Owner Contract, Core Invariants, Non-Functional Requirements, and Radical Simplicity:** [INTENT.md](INTENT.md)
- **Conceptual ORM 2 domain model and SM1/SM2 state machines:** [docs/concepts/domain-model.md](docs/concepts/domain-model.md)
- **Portable multi-harness coding-agent workflow:** [skills/vandv/SKILL.md](skills/vandv/SKILL.md)
- **Local Lean `v4.37.1` build, lint, audit, and hygiene checks (`make check`):** [CONTRIBUTING.md](CONTRIBUTING.md#local-verification-commands) and [AGENTS.md](AGENTS.md)
- **Trusted Computing Base and same-UID residual TCB disclosure:** [SECURITY.md](SECURITY.md#out-of-scope-and-trusted-computing-base)

## 2. Search and Open a GitHub Issue

GitHub Discussions is intentionally disabled for this repository. If the documentation does not answer your question:

- Search existing [GitHub Issues](https://github.com/rbeauchamp/vandv/issues) (open and closed) first.
- Open a structured issue on the [New Issue](https://github.com/rbeauchamp/vandv/issues/new/choose) page:
  - **Bug report:** Defects in `VandVCore`, `VandVShell`, `VandVCLI`, `vandv-audit`, specifications, or CI.
  - **Feature request:** Capabilities, harness/forge adapters, or formal verification improvements aligned with [INTENT.md](INTENT.md).
  - **Question / Support:** Usage, architecture, configuration, or troubleshooting questions.
- Always redact secrets, tokens, private identifiers, and local home directory paths before posting logs or configuration snippets.

## 3. Security or Soundness Vulnerabilities

Never report unpatched security or soundness vulnerabilities in a public issue, pull request, or comment. Follow [SECURITY.md](SECURITY.md) to report privately.

## 4. Upstream Toolchain Boundaries

Bugs in Lean 4 (`leanprover/lean4`), `git`, GitHub CLI (`gh`), or third-party coding-agent harnesses belong with their upstream projects unless triggered by a defect in `vandv`'s own code or contracts.

## 5. Maintenance Expectations

`vandv` is maintained on a best-effort basis by [@rbeauchamp](https://github.com/rbeauchamp) with non-binding triage expectations and no contractual SLA. Clear minimal reproductions, exact commit SHAs or versions, OS/architecture details, and Lean toolchain versions help issues get triaged faster.
