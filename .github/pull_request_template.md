<!-- Replace this comment with a short paragraph stating what the change does and why, for a reader who saw none of the work. If AI tools materially assisted with drafting, briefly note the scope of AI assistance and your verification here or in Mission accounting (with zero AI co-author trailers). This description becomes the squash-merge commit body on main, so write it as a record of the change as it stands, not of how its review went. If the change resolves issues, add a closing line of its own for each one (`Closes #N.`). Keep the four top-level headings below in every pull request, with their text unchanged and in this order; where a section has nothing to report, write one line stating so and why instead of removing it. Write each paragraph and each list item on a single line, because GitHub renders line breaks as hard breaks. Never include private paths, secrets, or AI co-author trailers. -->

# Mission accounting

<!-- Replace this comment with five labelled parts, in plain words:
- Mission properties: the properties of vandv's Owner Contract, pure Lean 4 core, thin shell, or OSS/CI guarantees (`INTENT.md`, `docs/concepts/domain-model.md`, `SECURITY.md`, `CONTRIBUTING.md`) that the change depends on or affects, each stated so that a reader could tell when it fails.
- Formal claims: the Lean 4 theorems, `vandv-audit` checks, `regula` lints, `no-comments check`, shell/FFI integration tests, or specification/TLA+ checks that express each property, each named so that a reader can find it; say so plainly where a property rests on prose or checks alone.
- Trusted base: the assumptions those claims still rest on without proof (Lean 4 kernel/axioms, `VandVShell` / C FFI / vendored `sqlite3.c`, external `git`/`gh`/harness binaries, Fork 4 portable same-UID residual TCB, host OS/CI), each with its source.
- Where proof would shrink it: which properties still rest on such an assumption, and which proof or construction could remove it.
- Specifications: for every intent record, domain constraint, schema, workflow, or repository rule the change adds or changes, what it requires, permits, rules out, and leaves unsaid, each with an example. Write "None." when unchanged.
-->

# Decisions

<!-- One line per non-trivial choice: the choice, alternatives set aside, and the reason. Write "None." when no such choice was made. -->

# Accepted risk

<!-- One line per known way the change could fall short that is left open on purpose: the risk, where it lies, and why accepting it costs less than guarding against it. Write "None known." when there is none. -->

# Root cause

<!-- Only for defect fixes: failed property, contract/check that should have prevented it, assumed premise, defect class and site search, system cause chain, and correction landed/handed off. Otherwise: None; this change repairs no defect. -->
