# Conceptual Domain Model

`vandv` separates its **Owner Contract** (what the gate guarantees, in [INTENT.md](../../INTENT.md)) from its **execution mechanics** (whether checking runs as a sequential pipeline, DAG, sieve, or parallel matrix). This page formalizes the Owner Contract's domain concepts using Terry Halpin's **Object-Role Modeling (ORM 2)** for static state invariants and **State Machines** for dynamic lifecycle transitions across time.

- **Sections 1–4 (ORM 2 Conceptual Schema):** Static truth — every entity, value type, atomic fact, and constraint that must hold in *any single snapshot* of the world (independent of database schemas, `.vandv.yaml` configuration formats, JSON formats, or execution topology), with Diagram B's mandatory (`● ↔`) closure roles explicitly scoped as the **Landing / Closed-Defect Invariant** (optional while a `Change Defect` is open in `DefectDetected`, `FirstPrinciplesRCA`, or `ParkedForOwner`, and mandatory before landing).
- **Section 5 (State Machines):** Dynamic truth — which *transitions* between valid ORM states are legal or forbidden over time.

## ORM 2 Reading Key

Every constraint sits directly on **each entity's own side** of the predicate box (read `Subject --- [verb] --> Object` as *"Subject `<verb>` Object"*):

| Symbol | Placement | Meaning in Halpin ORM 2 (Population Table) |
| :--- | :--- | :--- |
| **`●`** | On an entity's connector | **Mandatory role:** every instance of this entity plays this role **at least once** (`>= 1`). *(Absent = optional, `0+`.)* |
| **`↔`** | On an entity's connector | **Single-role uniqueness:** each instance of this entity plays this role **at most once** (`<= 1`). *(Absent = repeatable / many.)* |
| **`● ↔`** | On an entity's connector | **Mandatory + Unique:** plays this role **exactly once** (`1`). |
| **`[↔ verb]`** | Inside the predicate box | **Spanning uniqueness (M:N):** neither entity alone is unique; the `(Subject, Object)` pair is unique. |
| Solid vs. Dashed oval | Node shape | **Solid stadium** = Entity Type; **Dashed stadium** = Value Type; **Rectangle** = Predicate / Fact Type; **`⊗⊙`** = Mutually exclusive & exhaustive subtype partition. |

---

## 1. ORM 2 Diagram A — Core Entities, Findings & Defects

```mermaid
flowchart TD
    classDef val stroke-dasharray: 5 5;

    Repo(["Repository"])
    Owner(["Owner (Human or Authorized Coordinator)"])
    CS(["ChangeSet"])
    PR(["Pull Request"])
    Change(["Change"])
    Intent(["Owner Intent"])
    Run(["Gate Run"])
    Find(["Finding"])

    F_Owns["↔ owns"]
    F_Targets["targets"]
    F_Publishes["publishes"]
    F_Bundles["bundles"]
    F_Belongs["belongs to"]
    F_HasIntent["carries"]
    F_Checks["checks"]
    F_Swept["↔ swept"]
    F_Emits["emits"]

    Owner ---|"●"| F_Owns
    F_Owns -->|"●"| Repo
    CS ---|"● ↔"| F_Targets
    F_Targets --> Repo
    CS ---|"↔"| F_Publishes
    F_Publishes -->|"● ↔"| PR
    CS ---|"●"| F_Bundles
    F_Bundles -->|"↔"| Change
    Change ---|"● ↔"| F_Belongs
    F_Belongs --> Repo
    Change ---|"● ↔"| F_HasIntent
    F_HasIntent -->|"● ↔"| Intent
    Run ---|"● ↔"| F_Checks
    F_Checks --> CS
    Run ---|"●"| F_Swept
    F_Swept --> Change
    Run --- F_Emits
    F_Emits -->|"● ↔"| Find

    Part_F{{"⊗⊙ Disjoint Exhaustive Partition"}}
    Find ==> Part_F

    Sub_Conf(["Confirmed Defect"])
    Sub_FP(["Refuted False Positive"])
    Sub_Obs(["Non-Blocking Observation (Zero Defect Risk)"])
    Sub_Flake(["Infrastructure Flake"])

    Part_F ==> Sub_Conf
    Part_F ==> Sub_FP
    Part_F ==> Sub_Obs
    Part_F ==> Sub_Flake

    CD(["Change Defect"])
    RC(["Root Cause"])
    DS(["Defect Source"])
    DC(["Defect Class (13 Structural Families)"])
    Scope(["Scope / Area or Rule"])
    Stage(["SDLC Stage (Intent | Spec | Design | Code | Check | Instruction)"])
    Escape(["Gate Escape"])

    class Scope,Stage val;

    F_Resolves["deduplicates into"]
    F_Attrs["↔ attributes to"]
    F_HasRC["↔ caused by"]
    F_AtStage["originates at"]
    F_FromSource["arises from"]
    F_DSRepo["belongs to"]
    F_DSClass["classified under"]
    F_DSScope["scoped to"]
    F_Escaped["↔ traces to landed"]
    F_RoutesFP["routes rule fix to"]

    Sub_Conf ---|"● ↔"| F_Resolves
    F_Resolves -->|"●"| CD
    CD ---|"●"| F_Attrs
    F_Attrs --> Change
    CD ---|"●"| F_HasRC
    F_HasRC -->|"●"| RC
    RC ---|"● ↔"| F_AtStage
    F_AtStage --> Stage
    CD ---|"● ↔"| F_FromSource
    F_FromSource --> DS
    DS ---|"● ↔"| F_DSRepo
    F_DSRepo --> Repo
    DS ---|"↔"| F_DSClass
    F_DSClass --> DC
    DS ---|"● ↔"| F_DSScope
    F_DSScope --> Scope
    Escape ---|"●"| F_Escaped
    F_Escaped --> Change

    Sub_FP -.->|"if recurring"| F_RoutesFP
    F_RoutesFP -.->|"checker/rule"| Repo
```

---

## 2. ORM 2 Diagram B — Two-Part Defect Closure (Landing / Closed-Defect Invariant)

While a **Change Defect** is open (in `DefectDetected`, `FirstPrinciplesRCA`, or `ParkedForOwner`), its closure roles are optional (`↔`, `0..1`). Under the **Landing / Closed-Defect Invariant** shown below, before any **ChangeSet** may land, every confirmed **Change Defect** must play **both** mandatory-unique (`● ↔`) closure roles simultaneously: `1:1` to **Instance Closure** (*this* defect's attributed `Change(s)`) and `N:1` to **Systemic Closure** (a standing or new root-cause disposition bound to that defect's scoped **Defect Source**).

```mermaid
flowchart TD
    classDef val stroke-dasharray: 5 5;

    CD(["Change Defect (at Landing / Closed)"])
    DS(["Defect Source"])
    Owner(["Owner (Human or Authorized Coordinator)"])

    F_Inst["has Instance Closure"]
    F_Sys["has Systemic Closure"]
    F_Governs["governs"]

    Inst(["Instance Closure"])
    Sys(["Systemic Closure"])

    CD ---|"● ↔"| F_Inst
    F_Inst -->|"● ↔"| Inst
    CD ---|"● ↔"| F_Sys
    F_Sys -->|"●"| Sys
    Sys ---|"● ↔"| F_Governs
    F_Governs --> DS

    Watermark(["Churn Watermark"])
    F_Watermark["has latest"]
    F_WatermarkOwner["acknowledged by"]
    DS ---|"↔"| F_Watermark
    F_Watermark -->|"● ↔"| Watermark
    Watermark ---|"● ↔"| F_WatermarkOwner
    F_WatermarkOwner --> Owner

    Part_I{{"⊗⊙ Disjoint Exhaustive"}}
    Inst ==> Part_I
    I_Fixed(["Fixed Before Landing"])
    I_Exc(["Scoped Shipped Exception"])
    Part_I ==> I_Fixed
    Part_I ==> I_Exc

    F_ExcOwner["approved by"]
    I_Exc ---|"● ↔"| F_ExcOwner
    F_ExcOwner --> Owner

    Part_S{{"⊗⊙ Disjoint Exhaustive"}}
    Sys ==> Part_S
    S_Elim(["Eliminated Upstream"])
    S_Def(["Deferred Within Bounds"])
    S_Acc(["Owner-Accepted Risk"])
    Part_S ==> S_Elim
    Part_S ==> S_Def
    Part_S ==> S_Acc

    ElimForm(["Elimination Form (Deleted Surface | Unrepresentable Type | Intent/Spec Contract | Formal Proof | Deterministic Check | Owned Versioned Contract | Fail-Closed Edge)"])
    ElimState(["Elimination State (Valid | Falsified)"])
    DefBound(["Deferral Bound (Guard Bloat | External Reality Limit | Proportionality | Pending Cross-Repo Landing)"])
    DefState(["Deferral State (Active | Expired)"])
    TrackRef(["Tracking Reference (non-empty)"])
    AccState(["Acceptance State (Active | Reopened)"])
    Reason(["Rationale Text (non-empty)"])

    class ElimForm,ElimState,DefBound,DefState,TrackRef,AccState,Reason val;

    F_Realizes["↔ realizes landed"]
    F_ElimState["in state"]
    F_Cites["↔ grounded in"]
    F_HasState["in state"]
    F_TrackedBy["tracked by"]
    F_AccBy["accepted by"]
    F_HasReason["documented with"]
    F_AccState["in state"]

    S_Elim ---|"●"| F_Realizes
    F_Realizes --> ElimForm
    S_Elim ---|"● ↔"| F_ElimState
    F_ElimState --> ElimState
    S_Def ---|"●"| F_Cites
    F_Cites --> DefBound
    S_Def ---|"● ↔"| F_HasState
    F_HasState --> DefState
    S_Def ---|"↔; ● if Cross-Repo"| F_TrackedBy
    F_TrackedBy --> TrackRef
    S_Acc ---|"● ↔"| F_AccBy
    F_AccBy --> Owner
    S_Acc ---|"● ↔"| F_HasReason
    F_HasReason --> Reason
    S_Acc ---|"● ↔"| F_AccState
    F_AccState --> AccState
```

---

## 3. ORM Verbalization (Elementary Fact Types & Static Constraints)

1. **Ownership, ChangeSets, Changes & Intent:**
   - Each **Repository** has **at least one** **Owner**, and each **Owner** owns **at least one** **Repository**. An authorized **Owner** is either a human owner of the repository or an explicitly authorized owner-coordinator distinct from the Change's author and any fixer; neither an unauthorized author or fixer on a Change nor unattended automation may act as the **Owner** approving risk or resolving reserved pauses *(Exclusion constraints: `AuthorizedOwner = HumanOwner ∨ (AuthorizedCoordinator ∧ ≠ AuthorOrFixerOnChange)`; `UnauthorizedAuthorOrFixerOnChange ∩ AuthorizedOwner = ∅`; `UnattendedAutomation ∉ AuthorizedOwner`)*.
   - Each **ChangeSet** targets **exactly one** **Repository**, publishes **at most one** **Pull Request**, and bundles **at least one** **Change** *(an ordinary single-Change branch wraps implicitly as a ChangeSet of size `1` with zero extra ceremony; a multi-Change batch such as a merge train carries caller-declared stable Change identities and per-Change Owner Intents)*. Each **Pull Request** is published by **exactly one** **ChangeSet**.
   - Each **Change** belongs to **exactly one** **Repository** (`Change ● ↔ -> Repository`) and is currently bundled in **at most one** active **ChangeSet** *(0 while unassigned/ejected, 1 while active in a ChangeSet)*. Whenever a **Change** is bundled in a **ChangeSet**, its **Repository** must match that **ChangeSet**'s **Repository** *(Join Subset constraint `⊆`: `{(Change, Repository) | ∃ChangeSet (ChangeSet bundles Change ∧ ChangeSet targets Repository)} ⊆ {(Change, Repository) | Change belongs to Repository}`, so unassigned or ejected Changes with `0` active ChangeSets are legally admitted)*. Each **Change** carries **exactly one** explicit, non-vacuous **Owner Intent** *(missing or structurally vacuous intent — empty, whitespace-only, or vacuous placeholder text — is refused immediately at gate entry rather than admitted or parked, while semantic proportionality and fidelity to the Change are evaluated unconditionally during Verification and Validation)* and retains its own stable identity when the caller externally splits it out of one **ChangeSet** into another *(branch splitting stays external to `vandv` per its non-orchestrator boundary, while `vandv` transfers the Change's defect history automatically by its stable identity)*. Each **Owner Intent** belongs to **exactly one** **Change**.
   - Each **Gate Run** (one execution instance of the **Gate**, independent of whether the underlying mechanism is a sequential pipeline, DAG, or parallel sieve) **checks** **exactly one** **ChangeSet** in a single sweep across its bundled **Changes** *(performing both Verification and Validation unconditionally; many Gate Runs may check the same ChangeSet)* and records an immutable historical membership **Gate Run swept Change** (`Run ● [↔ swept] -> Change`, M:N) capturing the exact bundled **Changes** swept in that run so later external **Change** ejection preserves run and defect history without contradicting active `bundles` (`0..1`).
2. **Findings, Attribution, Deduplication & Scoped Defect Sources:**
   - Each **Finding** is emitted by **exactly one** **Gate Run**; each **Gate Run** emits **zero or more** **Findings**.
   - Each **Finding** is **exactly one** of: **Confirmed Defect**, **Refuted False Positive**, **Non-Blocking Observation**, or **Infrastructure Flake** *(mutually exclusive and exhaustive)*.
   - **Confirmed Defect** includes actionable flaws in factual documentation and linting repaired automatically during an initial gate pass (`N = 1` Two-Part Closure still applies). Deterministic mechanical formatting normalization (pure whitespace/layout normalization preserving semantics and factual claims) emits no **Confirmed Defect** and preserves **Clean-Set Immunity**.
   - **Non-Blocking Observation** is strictly limited to pure informational or style notes carrying zero defect risk; any actual risk or defect accepted by an **Owner** must be a **Confirmed Defect** closed through **Two-Part Closure** (**Scoped Shipped Exception** and/or **Owner-Accepted Risk**), never downgraded to an observation.
   - Each **Confirmed Defect** deduplicates into **exactly one** **Change Defect** (and each **Change Defect** comes from **at least one** **Confirmed Defect**), and each **Change Defect** attributes to **at least one** **Change** swept by every emitting **Gate Run** *(Join Subset constraint `⊆`: `{(Run, Change) | ∃Finding, ChangeDefect (Run emits Finding ∧ Finding deduplicates into ChangeDefect ∧ ChangeDefect attributes to Change)} ⊆ {(Run, Change) | Run swept Change}`; `1` Change for a single-change bug, `2+` Changes for a cross-change interaction bug — remaining valid after a Change is externally split into a different ChangeSet)*.
   - Re-observing the same unresolved defect across retries of the same **Change(s)** — even after externally splitting a **Change** into a new **ChangeSet** — maps to the same **Change Defect** *(retries and ejections never fabricate recurrence)*. Two distinct **Changes** in the same **ChangeSet** hitting the same **Defect Source** or **Defect Class** map to two distinct **Change Defects** *(batching never hides recurrence)*, and a defect newly introduced by a repair round maps to a distinct **Change Defect**.
   - Each **Change Defect** has **at least one** **Root Cause** (each originating at **exactly one** SDLC Stage) and arises from **exactly one** scoped **Defect Source**.
   - Each **Defect Source** belongs to **exactly one** **Repository**, carries **at most one** **Defect Class** from the closed 13-family structural taxonomy *(used for rollups and upstream graduation recipes; `0` = unclassified, still first-class and counting toward chronic churn)*, and is scoped to **exactly one** non-empty **Scope / Area or Rule** *(subsystem/package area, specific rule/check boundary, or repository-wide when an elimination or policy truly spans the whole repository)*. The tuple `(Repository, Defect Class?, Scope / Area or Rule)` satisfies an **external uniqueness constraint** identifying each **Defect Source**. Join Subset constraint `⊆`: each **Change Defect**'s **Defect Source**'s **Repository** must match the **Repository** of every **Change** to which that **Change Defect** attributes.
3. **Mandatory Two-Part Closure, Scoped Governance & Certification Authority (Landing / Closed-Defect Invariant):**
   - While a **Change Defect** is open (in `DefectDetected`, `FirstPrinciplesRCA`, or `ParkedForOwner`), its **Instance Closure** and **Systemic Closure** roles are optional (`0..1`). Before landing, every unsettled confirmed **Change Defect** must satisfy both mandatory-unique (`● ↔`) closure roles with an active/valid systemic state (`Elimination State = Valid`, `Deferral State = Active`, or `Acceptance State = Active`; `Expired`, `Falsified`, and `Reopened` states block landing and park for explicit non-automated **Owner** resolution); previously settled defects from earlier passes on a reused **ChangeSet** retain their historical closures in local history without re-parking once standing advances to a new valid closure (while still informing repair-introduced sibling conflict checks against unsettled defects).
   - Each closed **Change Defect** has **exactly one** **Instance Closure** (`1:1`: **Fixed Before Landing** ⊗⊙ **Scoped Shipped Exception** explicitly approved by **exactly one** authorized **Owner** for the attributed **Change(s)** only, never by unattended automation).
   - Each closed **Change Defect** has **exactly one** **Systemic Closure**, and each **Systemic Closure** covers **at least one** **Change Defect** (`N:1`: `CD ● ↔ -> ● Sys`, partitioning into **Eliminated Upstream** ⊗⊙ **Deferred Within Bounds** ⊗⊙ **Owner-Accepted Risk**) and **governs** **exactly one** **Defect Source** (`Sys ● ↔ -> DS`). At most one **Systemic Closure** is active/standing for a given **Defect Source** at any time (superseded, expired, falsified, or reopened closures remain in local history). *Join Equality constraint:* for every **Change Defect** closed by a **Systemic Closure**, `ChangeDefect.DefectSource = SystemicClosure.DefectSource` — ensuring local structural eliminations and accepted risks stay scoped to their **Defect Source** without falsely falsifying or silently blanketing unrelated packages or rules.
   - **Certification Authority Partition:** For a first-time (`N = 1`) **Change Defect** closed as **Fixed Before Landing** on a clean, un-falsified, non-chronic **Defect Source** (no expired deferral, falsified elimination, reopened risk, or chronic-churn breach), independent verification and unattended automation may certify **Eliminated Upstream** (once independently verified; no author or fixer — including a solo authoring human owner — certifies its own elimination, while the human owner retains **Owner-Accepted Risk** and **Scoped Shipped Exception**) or **Deferred Within Bounds** automatically. Explicit, non-automated resolution by a named authorized **Owner** is mandatory — and unattended automation is strictly forbidden — for all six reserved triggers: **Scoped Shipped Exception**, **Owner-Accepted Risk**, **DeferredExpired**, **EliminationFalsified**, **ReopenedByOwner**, and **chronic churn**.
   - **Scoped Chronic Churn & Watermark:** Each **Defect Source** has **at most one** latest **Churn Watermark** entity (each belonging to **exactly one** **Defect Source** and acknowledged by **exactly one** authorized **Owner** when resolving a chronic-churn pause on that **Defect Source**). Subsequent chronic-churn evaluation counts only defects after that watermark while clean **ChangeSets** remain immune at all times.
   - Each **Eliminated Upstream** realizes **at least one** landed **Elimination Form** from the closed 7-value set *(disjoint from Prose Reminder and Single-Instance Patch)* and has **exactly one** **Elimination State** in `{Valid, Falsified}`.
   - Each **Deferred Within Bounds** cites **at least one** **Deferral Bound** from the closed 4-value set, has **exactly one** **Deferral State** in `{Active, Expired}`, and carries **at most one** non-empty **Tracking Reference** *(conditionally mandatory `●` whenever **Pending Cross-Repo Landing** is cited)*. Once expired or falsified, cross-repo fixes add zero extra state and hard-block landing until merged and pinned upstream (or explicitly closed via **Owner-Accepted Risk**).
   - Each **Owner-Accepted Risk** names **exactly one** authorized **Owner**, **exactly one** non-empty **Rationale Text**, and **exactly one** **Acceptance State** in `{Active, Reopened}`.
4. **Gate Escapes (Anti-Goodhart):**
   - Each **Gate Escape** traces to **at least one** specific landed **Change** from a gate-passed **ChangeSet** *(never blaming innocent sibling Changes in the same batch)* and is **disjoint** from New Requirement, Unowned External Change, Pre-Adoption Legacy Bug, Gate Bypass, and within-bounds Scoped Shipped Exception.
   - Shrinking confirmed defects and fix rework per **Change** must also never come from shifting the same review and fix churn upstream into hidden pre-gate shadow loops that degrade end-to-end delivery velocity; pre-gate authoring observation remains strictly outside `vandv`'s local-gate scope (measured by outer workflow telemetry paired with `vandv`'s rolling 7-day and 30-day per-**Change** telemetry) so `vandv` never grows orchestrator or transcript-surveillance machinery.

---

## 4. CSDP Sample Fact Populations (Legal vs. Illegal Counterexamples)

### Table A — Legal Populations (Admitted at Landing)

| ChangeSet | Attributed Change(s) | Change Defect | Defect Source `(Class, Scope)` | Root Cause (Stage) | Instance Closure | Systemic Closure | Why Legal |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `train-1` | `fix-cap-check` | Doc exceeds host byte limit (pass-1 factual doc fix) | `(unvalidated-boundary-input, docs/host-cap-check)` | Unchecked host cap (`Check`) | Fixed Before Landing | **Eliminated Upstream** (`Deterministic Check`, `Valid`) | Pass-1 factual doc defect emits a Confirmed Defect and closes permanently on `N = 1` (independently verified; auto-certifiable). |
| `train-1` | `fix-stats-parity` | Duplicated local query drifted | `(unpinned-or-trust-boundary-drift, stats/db-query-parity)` | Duplicated private DB query (`Design`) | Fixed Before Landing | **Deferred Within Bounds** (`Pending Cross-Repo Landing`, `repo-b#12`, `Active`) | Sibling Change in the same ChangeSet carries its own independent scoped closure and required cross-repo `Tracking Reference`. |
| `train-1` | `fix-cap-check` + `fix-stats-parity` | Shared CLI flag collision | `(none, cli/flag-parser)` | Conflicting flag specs (`Spec`) | Fixed Before Landing | **Eliminated Upstream** (`Unrepresentable Type`, `Valid`) | Cross-change interaction defect attributes honestly to both `Change`s (`2+`); unclassified defect still carries a scoped Defect Source. |
| `solo-auth` | `fix-token-parse` | Raw token string bypassed validation | `(unvalidated-boundary-input, pkg/auth/token-parse)` | Missing boundary type (`Design`) | Fixed Before Landing | **Eliminated Upstream** (`Unrepresentable Type`, `Valid`) | Local type fix binds to `pkg/auth/token-parse`, so an unrelated `unvalidated-boundary-input` in `pkg/billing` neither falsifies nor inherits this closure. |
| `solo-timeout` | `fix-stream-timeout` | Missed stream timeout | `(none, stream/timeout-edge)` | Open-world `"reset"` (`Spec`) | Fixed Before Landing | **Eliminated Upstream** (`Fail-Closed Edge`, `Valid`) | Normal standalone PR wraps implicitly as a ChangeSet of size `1`; unclassified defect still gets full two-part closure. |
| `solo-clean` | `feat-memory-unit` | *(0 defects; deterministic formatting only)* | — | — | — | — | **Clean-set immunity:** deterministic mechanical formatting emits `0` confirmed defects -> passes with zero ceremony. |

### Table B — Illegal Populations (Rejected by the Model)

| Attempted Fact Row | Exact ORM Constraint Violated |
| :--- | :--- |
| Change attempts to enter the Gate with no `Owner Intent` (or a vacuous placeholder like `"fix stuff"`) | Violates **mandatory `● ↔` non-vacuous `Owner Intent` entry precondition** — refused immediately at gate entry (never admitted or parked mid-run). |
| ChangeSet attempts to land with a Change Defect having Instance Closure = `Fixed Before Landing`, Systemic Closure = *(blank)* | Violates **Landing / Closed-Defect Invariant** (mandatory `● ↔` Systemic Closure before landing) — silent band-aid is unrepresentable. |
| Finding with real defect risk recorded as `Non-Blocking Observation` ("accepted-risk note") to bypass Two-Part Closure | Violates **zero-defect-risk constraint on `Non-Blocking Observation`** — accepted risks must be `Confirmed Defect`s closed via `Scoped Shipped Exception` and/or `Owner-Accepted Risk`. |
| Factual documentation or lint defect repaired automatically on pass 1 without emitting a `Confirmed Defect` or Two-Part Closure | Violates **pass-1 `Confirmed Defect` emission** — only deterministic mechanical formatting normalization is exempt. |
| Systemic Closure (`Eliminated Upstream` or `Owner-Accepted Risk`) on `(repo, unvalidated-boundary-input, pkg/a)` applied to silence or falsify a defect in `(repo, unvalidated-boundary-input, pkg/b)` | Violates **`Defect Source` scope-match Join Equality** (`ChangeDefect.DefectSource = SystemicClosure.DefectSource`). |
| Unattended automation, an unauthorized author/fixer, or an owner-coordinator acting as author/fixer on that Change approves `Scoped Shipped Exception`, `Owner-Accepted Risk`, `DeferredExpired`, `EliminationFalsified`, `ReopenedByOwner`, or a chronic-churn park | Violates **Certification Authority Partition** and **`AuthorizedOwner` exclusion** (`HumanOwner ∨ (AuthorizedCoordinator ∧ ≠ AuthorOrFixerOnChange)`; `UnattendedAutomation ∉ AuthorizedOwner`). |
| Solo authoring human owner self-certifies `Eliminated Upstream` without independent verification | Violates **independent-checking non-self-certification** (no role certifies its own elimination; human owner retains `Owner-Accepted Risk` and `Scoped Shipped Exception`). |
| Systemic Closure = `Eliminated Upstream`, Elimination Form = `Added reminder bullet to docs` | Violates **closed `Elimination Form` value constraint** (`Prose Reminder` excluded). |
| Systemic Closure = `Eliminated Upstream` on `repo-a` for an unmerged PR in `repo-b` | Violates **landed elimination constraint** (must be `Deferred Within Bounds: Pending Cross-Repo Landing` with a `Tracking Reference` until merged and pinned). |
| Post-expiry (`DeferredExpired`) or falsified (`EliminationFalsified`) cross-repo defect re-deferred into `DeferredActive` while waiting for `repo-b` to merge | Violates **SM1 irreversibility** (zero extra state: landing hard-blocks until `repo-b` merges and is pinned, or explicit authorized `Owner-Accepted Risk`). |
| Systemic Closure = `Deferred Within Bounds` (`Pending Cross-Repo Landing`, `Active`) with blank `Tracking Reference` | Violates **conditional mandatory `Tracking Reference`** required whenever `Pending Cross-Repo Landing` is cited. |
| Finding = `Refuted False Positive` recorded as `Owner-Accepted Risk` | Violates **disjoint Finding partition** (false positives are checker/rule bugs, never target-code risk). |
| Two distinct `Change`s in `train-1` hit `(unvalidated-boundary-input, docs/host-cap-check)`, collapsed into `1` defect | Violates **per-`Change` defect attribution** (batching cannot hide recurrence across distinct Changes). |
| `fix-stats-parity` externally split from `train-1` into `solo-parity`, erasing its defect history or counting retry #2 as recurrence | Violates **stable `Change` identity & retry-deduplication** across external `ChangeSet` transfer. |
| Change Defect from `Gate Run` on `train-1` attributed to `fix-stream-timeout` (not swept by that `Gate Run`) | Violates **swept-`Change` attribution Join Subset constraint (`⊆`)** (attributed Change must be in `Gate Run swept Change` for every emitting Gate Run). |
| Unintended bug from a direct push bypassing `vandv` counted as `Gate Escape` | Violates **`Gate Escape` exclusion** (must trace to a landed Change from a gate-passed ChangeSet). |

---

## 5. Dynamic Lifecycle Rules (State Machines Over ORM States)

Every state below corresponds directly to a valid ORM 2 state in Sections 1–4: `DefectDetected` is an open `Change Defect` prior to landing (optional closures), `EliminatedUpstream` / `EliminationFalsified` map to `Eliminated Upstream` with `Elimination State` = `Valid` / `Falsified`, `DeferredActive` / `DeferredExpired` map to `Deferred Within Bounds` with `Deferral State` = `Active` / `Expired`, and `OwnerAcceptedRisk` / `ReopenedByOwner` map to `Owner-Accepted Risk` with `Acceptance State` = `Active` / `Reopened`.

### State Machine 1 — Systemic Closure & Deferral Lifecycle (Per Scoped Defect Source)

Runs per unique scoped **Defect Source** `(Repository, Defect Class?, Scope / Area or Rule)` with zero extra post-expiry cross-repo states:

```mermaid
stateDiagram-v2
    [*] --> DefectDetected : Confirmed Change Defect (N = 1, incl. pass-1 factual doc/lint auto-repairs)

    DefectDetected --> EliminatedUpstream : Landed Elimination Form (independently verified; N = 1 auto-certifiable)
    DefectDetected --> DeferredActive : Valid Net-Benefit or Cross-Repo Bound (Tracking Ref if cross-repo; N = 1 auto-certifiable if no chronic-churn breach)
    DefectDetected --> OwnerAcceptedRisk : Explicit non-automated authorized Owner Decision + Rationale

    DeferredActive --> DeferredActive : Clean N = 1 same-Change sibling attaches (non-repair-introduced; preserves standing bounds and Tracking Ref)
    DeferredActive --> EliminatedUpstream : Upstream fix lands (merged and pinned if cross-repo; independently verified)
    DeferredActive --> DeferredExpired : Reality disproves bound (distinct-Change recurrence, repair-introduced defect on seen Defect Source, or scoped chronic churn past watermark)
    DeferredActive --> OwnerAcceptedRisk : Explicit non-automated authorized Owner accepts recurring crutch

    note right of DeferredExpired
        Irreversible: cannot reset to DeferredActive.
        Cross-repo fixes hard-block landing until merged
        and pinned upstream (zero extra state).
        Always parks for explicit authorized Owner
        (advances Churn Watermark on chronic churn).
        Never blocks a clean ChangeSet.
    end note

    DeferredExpired --> EliminatedUpstream : Structural elimination lands (or cross-repo fix merges and pins; independently verified; explicit Owner resolution)
    DeferredExpired --> OwnerAcceptedRisk : Explicit non-automated authorized Owner Decision + Rationale

    EliminatedUpstream --> EliminationFalsified : Same scoped Defect Source recurs in another Change or via a repair-introduced defect
    note right of EliminationFalsified
        Forbidden to downgrade into DeferredActive.
        Cross-repo fixes hard-block until merged and pinned
        (zero extra state). Always parks for explicit
        non-automated authorized Owner resolution.
    end note
    EliminatedUpstream --> EliminatedUpstream : Verified clean on later Changes
    EliminationFalsified --> EliminatedUpstream : Stronger upstream elimination lands (merged and pinned if cross-repo; independently verified; explicit Owner resolution)
    EliminationFalsified --> OwnerAcceptedRisk : Explicit non-automated authorized Owner Decision + Rationale

    OwnerAcceptedRisk --> OwnerAcceptedRisk : Persists for scoped Defect Source without re-nagging
    OwnerAcceptedRisk --> ReopenedByOwner : Owner revokes or scoped harm materially worsens
    ReopenedByOwner --> EliminatedUpstream : Structural elimination lands (merged and pinned if cross-repo; independently verified; explicit Owner resolution)
    ReopenedByOwner --> OwnerAcceptedRisk : New explicit non-automated authorized Owner Decision
```

### State Machine 2 — ChangeSet Gate Lifecycle (Clean-Set Immunity, Closure & External Ejection)

```mermaid
stateDiagram-v2
    [*] --> Entered : Opt-in entry on non-default branch (1..* Changes; missing or structurally vacuous Owner Intent refused at entry)

    Entered --> Sweeping : Trusted repo policy & checks loaded (Verification + Validation check semantic intent proportionality)
    Sweeping --> CleanPass : 0 Confirmed Defects across all Changes & 0 prior Change Defects (mechanical formatting exempt; Clean-Set Immunity)
    CleanPass --> [*] : Passed (zero ceremony, never blocked by prior repo debt or churn)

    Sweeping --> FirstPrinciplesRCA : >= 1 open Confirmed Defect (incl. pass-1 factual doc/lint auto-repairs, attributed to 1..* Changes)
    FirstPrinciplesRCA --> TwoPartClosure : Root Cause + Instance & scoped Systemic Closure per Change Defect

    TwoPartClosure --> Sweeping : Code or upstream repair applied for Fixed Before Landing or Eliminated Upstream (independent re-check required)
    TwoPartClosure --> PassedWithClosure : No unverified repair & all unsettled Change Defect closures valid (N = 1 auto-certified or explicit Owner-resolved; 0 unresolved reserved triggers)
    TwoPartClosure --> ParkedForOwner : Reserved Owner trigger on unsettled Change Defect (DeferredExpired, EliminationFalsified, ReopenedByOwner, Chronic Churn past watermark, Scoped Shipped Exception, Owner-Accepted Risk) or bounded effort exhausted

    Sweeping --> PassedWithClosure : Independent re-check clean & all unsettled Change Defects hold valid active closures (0 unresolved reserved triggers; prior settled defects keep historical closures and still enforce repair-introduced sibling conflicts)
    Sweeping --> ParkedForOwner : Independent re-check clean on code, but an unsettled Change Defect still lacks a valid active closure or has an unresolved reserved Owner trigger

    ParkedForOwner --> TwoPartClosure : Explicit non-automated authorized Owner approves Scoped Shipped Exception or records Owner-Accepted Risk (advancing Churn Watermark on chronic churn)
    ParkedForOwner --> Sweeping : Explicit non-automated authorized Owner directs repair / Eliminated Upstream (incl. post-expiry cross-repo merge and pin; advancing Churn Watermark on chronic churn) or caller externally splits parked Change(s) (stable identity transfers history)
    ParkedForOwner --> Sweeping : Non-owner author re-sweep on non-reserved autoFixBudgetExhausted / boundedEffortExhausted resumeTwoPartClosure park with clean advanced HEAD (via write-ahead prepareResweepWorktree; unsafe/unprepared prepares park on resumeResweepPrepare, protected_paths modifications park on protectedPathModified, and clean settlement preserves incumbent ChangeIds and increments rework without fabricating SM1 recurrence)
    ParkedForOwner --> Aborted : Explicit non-automated authorized Owner aborts or bounded effort expires unresolved (fail closed)
    ParkedForOwner --> Aborted : Non-destructive archive-before-reap orphan GC (vandv gc: unlocked, clean at curHead == submittedHead, source branch verified absent locally and remotely fail-closed; archives submittedHead under refs/vandv/archive/... and commits .aborted before worktree removal, leaves s.ledger/SM1 unchanged, uniform under human_only_governance)
    Sweeping --> Aborted : Non-destructive archive-before-reap orphan GC on crashed dead run (vandv gc: unlocked, clean at curHead == submittedHead, and either source branch verified absent locally and remotely fail-closed or age >= retention-ms without negative clock skew; archives submittedHead and commits .aborted before worktree removal, leaves s.ledger/SM1 unchanged, uniform under human_only_governance)
    FirstPrinciplesRCA --> Aborted : Non-destructive archive-before-reap orphan GC on crashed dead run (same fail-closed archive-first predicates; leaves s.ledger/SM1 unchanged)

    PassedWithClosure --> [*] : Landed (each Change monitored for Gate Escapes)
    Aborted --> [*] : Closed without landing (held work preserved)
```
