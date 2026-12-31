--------------------------- MODULE ShellProtocol ---------------------------
EXTENDS Naturals, FiniteSets

(***************************************************************************)
(* Shell-only TLA+ / TLC protocol specification for `vandv`.               *)
(*                                                                         *)
(* Strictly models the nondeterministic imperative shell environment       *)
(* surrounding the pure Lean 4 functional core (`VandVCore`):              *)
(*   1. Kernel flock(LOCK_EX | LOCK_NB) FailFast mutual exclusion (sole    *)
(*      concurrency mode) & POSIX pathname-unlink inode splitting          *)
(*      (`Fault403LockUnlink`).                                            *)
(*   2. Single-non-terminal-run per-branch exclusivity across Active,      *)
(*      Parked, and Crashed states, plus real `OwnerResumeParked`          *)
(*      (`vandv respond` resume; `FaultRT08*`).                            *)
(*   3. Write-ahead PendingEffect journal commit before external push,     *)
(*      crashes at every boundary, idempotent crash reconciliation,        *)
(*      bounded hung-subprocess timeout & PGID reaping,                    *)
(*      duplicate effect delivery, and concurrent external remote pushes.  *)
(*   4. SM1 x SM2 multi-defect sibling closure deadlock-freedom            *)
(*      (`Fault408SiblingCollision`).                                      *)
(*   5. Disjoint Verify verdict vs. SM1 standing-state isolation           *)
(*      (`Fault409GlobalVerdictKey`).                                      *)
(*   6. Non-destructive archive-before-reap orphan GC (`GCOrphanReap`)     *)
(*      preserving live flock leases, mid-push reconciliation, archive     *)
(*      refs, and SM1/ledger immutability (`Fault90UnsafeOrphanReap`).     *)
(***************************************************************************)

CONSTANTS
    FaultLockUnlink,         \* TRUE injects lock pathname-unlink race (Fault403LockUnlink)
    FaultUnscopedSibling,    \* TRUE injects same-Change sibling SM1 deadlock (Fault408SiblingCollision)
    FaultGlobalVerdictKey,   \* TRUE injects global verify/test-verdict SM1 key (Fault409GlobalVerdictKey)
    FaultPreemptNonTerminal, \* TRUE injects RT-08 preemption of Parked/Crashed sibling run
    FaultUnsafeOrphanReap    \* TRUE injects unsafe orphan GC (live-locked, unarchived, or mid-push reap)

ASSUME FaultLockUnlink \in BOOLEAN
ASSUME FaultUnscopedSibling \in BOOLEAN
ASSUME FaultGlobalVerdictKey \in BOOLEAN
ASSUME FaultPreemptNonTerminal \in BOOLEAN
ASSUME FaultUnsafeOrphanReap \in BOOLEAN

Runs == {"r1", "r2"}
TerminalStates == {"Committed", "Aborted", "ContentionRejected"}
ActiveExecStates == {"Checking", "ClosingDefects", "EffectPlanned", "EffectExecuting", "Reconciling"}
NonTerminalStates == ActiveExecStates \cup {"Parked", "Crashed"}

ChangeOf(r) == IF r = "r1" THEN "c1" ELSE "c2"
HeadOf(r) == IF r = "r1" THEN "r1_head" ELSE "r2_head"

VARIABLES
    pc,                     \* [Runs -> process shell state]
    lockPathInode,          \* 0 (unlinked) or 1..2 (current inode at lock pathname)
    nextInode,              \* 1..2 (monotone inode allocator)
    heldInode,              \* [Runs -> 0..2] (kernel flock held by process on inode)
    resumedOnce,            \* [Runs -> BOOLEAN] (bounded owner-resume retry budget)
    journalPending,         \* [Runs -> {"None", "ResweepPlanned", "PushPlanned", "PushDone"}]
    remoteHead,             \* {"base", "r1_head", "r2_head", "external_head"}
    expectedRemote,         \* [Runs -> {"base", "r1_head", "r2_head", "external_head"}]
    remotePushCount,        \* [Runs -> 0..2] (external remote mutations performed by run)
    worktreeArchived,       \* [Runs -> BOOLEAN] (archive-before-delete / push safety)
    dupDelivered,           \* [Runs -> BOOLEAN] (bounded duplicate delivery injection)
    sm1Scoped,              \* {"None", "DefectDetected", "DeferredActive", "DeferredExpired", "Eliminated"}
    sm1OriginChange,        \* {"None", "c1", "c2"}
    defectsLeft,            \* [Runs -> 0..2] (r1 starts with 2 same-Change sibling defects)
    sm1FromVerdictKey,      \* BOOLEAN (TRUE iff shared sm1Scoped was created by global verdict key fault)
    crossPrVerdictPoisoned, \* BOOLEAN (TRUE iff a distinct-Change run observed verdict key in shared SM1)
    verifyNoGoChecked,      \* BOOLEAN (at most one zero-finding verify no-go scenario explored)
    crashesLeft,            \* 0..1 (finite crash budget for liveness checking)
    timeoutsLeft,           \* 0..1 (finite hung-subprocess PGID reap budget)
    externalPushDone,       \* BOOLEAN (at most one concurrent external remote push)
    gcOrphanReaped          \* [Runs -> BOOLEAN] (TRUE iff run was reaped by GCOrphanReap)

vars == <<
    pc, lockPathInode, nextInode, heldInode, resumedOnce,
    journalPending, remoteHead, expectedRemote, remotePushCount,
    worktreeArchived, dupDelivered, sm1Scoped, sm1OriginChange,
    defectsLeft, sm1FromVerdictKey, crossPrVerdictPoisoned,
    verifyNoGoChecked, crashesLeft, timeoutsLeft, externalPushDone,
    gcOrphanReaped
>>

AllTerminal == \A r \in Runs : pc[r] \in TerminalStates

InodeFree(ino) == \A other \in Runs : heldInode[other] # ino

HasNonTerminalSibling(r) ==
    \E other \in Runs : other # r /\ pc[other] \in NonTerminalStates

TypeOK ==
    /\ pc \in [Runs -> {"Idle", "Checking", "ClosingDefects", "Parked",
                        "EffectPlanned", "EffectExecuting", "Reconciling",
                        "Committed", "Aborted", "Crashed", "ContentionRejected"}]
    /\ lockPathInode \in 0..2
    /\ nextInode \in 1..2
    /\ heldInode \in [Runs -> 0..2]
    /\ resumedOnce \in [Runs -> BOOLEAN]
    /\ journalPending \in [Runs -> {"None", "ResweepPlanned", "PushPlanned", "PushDone"}]
    /\ remoteHead \in {"base", "r1_head", "r2_head", "external_head"}
    /\ expectedRemote \in [Runs -> {"base", "r1_head", "r2_head", "external_head"}]
    /\ remotePushCount \in [Runs -> 0..2]
    /\ worktreeArchived \in [Runs -> BOOLEAN]
    /\ dupDelivered \in [Runs -> BOOLEAN]
    /\ sm1Scoped \in {"None", "DefectDetected", "DeferredActive", "DeferredExpired", "Eliminated"}
    /\ sm1OriginChange \in {"None", "c1", "c2"}
    /\ defectsLeft \in [Runs -> 0..2]
    /\ sm1FromVerdictKey \in BOOLEAN
    /\ crossPrVerdictPoisoned \in BOOLEAN
    /\ verifyNoGoChecked \in BOOLEAN
    /\ crashesLeft \in 0..1
    /\ timeoutsLeft \in 0..1
    /\ externalPushDone \in BOOLEAN
    /\ gcOrphanReaped \in [Runs -> BOOLEAN]

Init ==
    /\ pc = [r \in Runs |-> "Idle"]
    /\ lockPathInode = 0
    /\ nextInode = 1
    /\ heldInode = [r \in Runs |-> 0]
    /\ resumedOnce = [r \in Runs |-> FALSE]
    /\ journalPending = [r \in Runs |-> "None"]
    /\ remoteHead = "base"
    /\ expectedRemote = [r \in Runs |-> "base"]
    /\ remotePushCount = [r \in Runs |-> 0]
    /\ worktreeArchived = [r \in Runs |-> FALSE]
    /\ dupDelivered = [r \in Runs |-> FALSE]
    /\ sm1Scoped = "None"
    /\ sm1OriginChange = "None"
    /\ defectsLeft \in {[r \in Runs |-> IF r = "r1" THEN 2 ELSE 0],
                        [r \in Runs |-> IF r = "r1" THEN 2 ELSE 1]}
    /\ sm1FromVerdictKey = FALSE
    /\ crossPrVerdictPoisoned = FALSE
    /\ verifyNoGoChecked = FALSE
    /\ crashesLeft = 1
    /\ timeoutsLeft = 1
    /\ externalPushDone = FALSE
    /\ gcOrphanReaped = [r \in Runs |-> FALSE]

(***************************************************************************)
(* 1. Kernel flock Acquisition (FailFast), Branch State Guard, & Lock Race *)
(***************************************************************************)

\* Acquire branch+run flock(LOCK_EX | LOCK_NB) on current lockPathInode,
\* verify no non-terminal (Active, Parked, or Crashed) run exists on the branch
\* (RT-08), and capture expectedRemote at run start.
AcquireLock(r) ==
    /\ pc[r] = "Idle"
    /\ heldInode[r] = 0
    /\ (~FaultPreemptNonTerminal => ~HasNonTerminalSibling(r))
    /\ IF lockPathInode = 0 THEN
           /\ lockPathInode' = nextInode
           /\ heldInode' = [heldInode EXCEPT ![r] = nextInode]
           /\ nextInode' = IF nextInode < 2 THEN nextInode + 1 ELSE 2
       ELSE
           /\ InodeFree(lockPathInode)
           /\ heldInode' = [heldInode EXCEPT ![r] = lockPathInode]
           /\ UNCHANGED <<lockPathInode, nextInode>>
    /\ expectedRemote' = [expectedRemote EXCEPT ![r] = remoteHead]
    /\ pc' = [pc EXCEPT ![r] = "Checking"]
    /\ UNCHANGED <<resumedOnce, journalPending, remoteHead,
                   remotePushCount, worktreeArchived, dupDelivered, sm1Scoped,
                   sm1OriginChange, defectsLeft, sm1FromVerdictKey,
                   crossPrVerdictPoisoned, verifyNoGoChecked, crashesLeft,
                   timeoutsLeft, externalPushDone, gcOrphanReaped>>

\* FailFast: rejects immediately on EWOULDBLOCK OR when branch-state inspection
\* after acquiring branch.lock observes an existing Parked or Crashed run (RT-08).
FailFastContention(r) ==
    /\ pc[r] = "Idle"
    /\ lockPathInode > 0
    /\ (~InodeFree(lockPathInode) \/ (~FaultPreemptNonTerminal /\ HasNonTerminalSibling(r)))
    /\ pc' = [pc EXCEPT ![r] = "ContentionRejected"]
    /\ UNCHANGED <<lockPathInode, nextInode, heldInode, resumedOnce,
                   journalPending, remoteHead, expectedRemote, remotePushCount,
                   worktreeArchived, dupDelivered, sm1Scoped, sm1OriginChange,
                   defectsLeft, sm1FromVerdictKey, crossPrVerdictPoisoned,
                   verifyNoGoChecked, crashesLeft, timeoutsLeft, externalPushDone,
                   gcOrphanReaped>>

\* Fault403LockUnlink injection: unsafe GC or scratch-root unlink deletes lock pathname
\* while a live, parked, or crashed run still depends on that lock file!
UnsafeUnlinkActiveLock ==
    /\ FaultLockUnlink
    /\ lockPathInode = 1
    /\ \E r \in Runs : heldInode[r] = 1 \/ pc[r] \in {"Parked", "Crashed"}
    /\ lockPathInode' = 0
    /\ UNCHANGED <<pc, nextInode, heldInode, resumedOnce, journalPending,
                   remoteHead, expectedRemote, remotePushCount, worktreeArchived,
                   dupDelivered, sm1Scoped, sm1OriginChange, defectsLeft,
                   sm1FromVerdictKey, crossPrVerdictPoisoned, verifyNoGoChecked,
                   crashesLeft, timeoutsLeft, externalPushDone, gcOrphanReaped>>

(***************************************************************************)
(* 2. Checking, Verify Disjointness, SM1 Sibling Closure, & PGID Reap      *)
(***************************************************************************)

\* Checking encounters a zero-finding `verify no-go` protocol violation (Fault409GlobalVerdictKey).
\* Parked runs fsync state and release kernel flock cleanly (leaving lock file on disk).
VerifyNoGoZeroFinding(r) ==
    /\ pc[r] = "Checking"
    /\ ~verifyNoGoChecked
    /\ verifyNoGoChecked' = TRUE
    /\ heldInode' = [heldInode EXCEPT ![r] = 0]
    /\ pc' = [pc EXCEPT ![r] = "Parked"]
    /\ IF FaultGlobalVerdictKey THEN
           IF sm1Scoped = "None" THEN
               /\ sm1Scoped' = "DeferredActive"
               /\ sm1OriginChange' = ChangeOf(r)
               /\ sm1FromVerdictKey' = TRUE
               /\ UNCHANGED crossPrVerdictPoisoned
           ELSE IF sm1Scoped = "DeferredActive" /\ sm1OriginChange # ChangeOf(r) THEN
               /\ sm1Scoped' = "DeferredExpired"
               /\ UNCHANGED <<sm1OriginChange, sm1FromVerdictKey>>
               /\ crossPrVerdictPoisoned' = TRUE
           ELSE
               UNCHANGED <<sm1Scoped, sm1OriginChange, sm1FromVerdictKey, crossPrVerdictPoisoned>>
       ELSE
           UNCHANGED <<sm1Scoped, sm1OriginChange, sm1FromVerdictKey, crossPrVerdictPoisoned>>
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, journalPending, remoteHead,
                   expectedRemote, remotePushCount, worktreeArchived, dupDelivered,
                   defectsLeft, crashesLeft, timeoutsLeft, externalPushDone, gcOrphanReaped>>

\* Hung child subprocess hits bounded timeout: shell sends SIGTERM -> SIGKILL to
\* isolated PGID, archives held work, parks cleanly, and releases flock.
SubprocessTimeoutAndReap(r) ==
    /\ timeoutsLeft > 0
    /\ pc[r] \in {"Checking", "ClosingDefects"}
    /\ heldInode[r] > 0
    /\ timeoutsLeft' = timeoutsLeft - 1
    /\ heldInode' = [heldInode EXCEPT ![r] = 0]
    /\ worktreeArchived' = [worktreeArchived EXCEPT ![r] = TRUE]
    /\ pc' = [pc EXCEPT ![r] = "Parked"]
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, journalPending, remoteHead,
                   expectedRemote, remotePushCount, dupDelivered, sm1Scoped,
                   sm1OriginChange, defectsLeft, sm1FromVerdictKey,
                   crossPrVerdictPoisoned, verifyNoGoChecked, crashesLeft,
                   externalPushDone, gcOrphanReaped>>

\* Checking transitions to defect closure when defects exist, or plans push when clean.
FinishChecking(r) ==
    /\ pc[r] = "Checking"
    /\ IF defectsLeft[r] > 0 THEN
           /\ pc' = [pc EXCEPT ![r] = "ClosingDefects"]
           /\ IF sm1Scoped = "None" THEN
                  /\ sm1Scoped' = "DefectDetected"
                  /\ sm1OriginChange' = ChangeOf(r)
                  /\ UNCHANGED <<sm1FromVerdictKey, crossPrVerdictPoisoned>>
              ELSE IF sm1Scoped = "DeferredActive" /\ sm1OriginChange # ChangeOf(r) THEN
                  /\ sm1Scoped' = "DeferredExpired"
                  /\ UNCHANGED <<sm1OriginChange, sm1FromVerdictKey>>
                  /\ crossPrVerdictPoisoned' = IF sm1FromVerdictKey THEN TRUE ELSE crossPrVerdictPoisoned
              ELSE
                  UNCHANGED <<sm1Scoped, sm1OriginChange, sm1FromVerdictKey, crossPrVerdictPoisoned>>
           /\ UNCHANGED <<journalPending, worktreeArchived>>
       ELSE
           /\ journalPending' = [journalPending EXCEPT ![r] = "PushPlanned"]
           /\ worktreeArchived' = [worktreeArchived EXCEPT ![r] = TRUE]
           /\ pc' = [pc EXCEPT ![r] = "EffectPlanned"]
           /\ UNCHANGED <<sm1Scoped, sm1OriginChange, sm1FromVerdictKey, crossPrVerdictPoisoned>>
    /\ UNCHANGED <<lockPathInode, nextInode, heldInode, resumedOnce,
                   remoteHead, expectedRemote, remotePushCount, dupDelivered,
                   defectsLeft, verifyNoGoChecked, crashesLeft, timeoutsLeft, externalPushDone,
                   gcOrphanReaped>>

\* Close one open ConfirmedDefect via SM1 (N=1 same-Change sibling rule).
\* When FaultUnscopedSibling = TRUE, same-Change sibling #2 has NO valid SM1
\* transition on DeferredActive -> genuine structural TLC deadlock (CHECK_DEADLOCK TRUE)!
CloseOneDefect(r) ==
    /\ pc[r] = "ClosingDefects"
    /\ defectsLeft[r] > 0
    /\ \/ /\ sm1Scoped = "DefectDetected"
          /\ sm1Scoped' = "DeferredActive"
          /\ sm1OriginChange' = ChangeOf(r)
          /\ defectsLeft' = [defectsLeft EXCEPT ![r] = defectsLeft[r] - 1]
          /\ UNCHANGED <<pc, heldInode, crossPrVerdictPoisoned>>
       \/ /\ sm1Scoped = "DeferredActive"
          /\ sm1OriginChange = ChangeOf(r)
          /\ ~FaultUnscopedSibling
          /\ defectsLeft' = [defectsLeft EXCEPT ![r] = defectsLeft[r] - 1]
          /\ UNCHANGED <<sm1Scoped, sm1OriginChange, pc, heldInode, crossPrVerdictPoisoned>>
       \/ /\ sm1Scoped = "DeferredActive"
          /\ sm1OriginChange # ChangeOf(r)
          /\ sm1Scoped' = "DeferredExpired"
          /\ pc' = [pc EXCEPT ![r] = "Parked"]
          /\ heldInode' = [heldInode EXCEPT ![r] = 0]
          /\ crossPrVerdictPoisoned' = IF sm1FromVerdictKey THEN TRUE ELSE crossPrVerdictPoisoned
          /\ UNCHANGED <<sm1OriginChange, defectsLeft>>
       \/ /\ sm1Scoped = "DeferredExpired"
          /\ pc' = [pc EXCEPT ![r] = "Parked"]
          /\ heldInode' = [heldInode EXCEPT ![r] = 0]
          /\ UNCHANGED <<sm1Scoped, sm1OriginChange, defectsLeft, crossPrVerdictPoisoned>>
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, journalPending, remoteHead,
                   expectedRemote, remotePushCount, worktreeArchived, dupDelivered,
                   sm1FromVerdictKey, verifyNoGoChecked, crashesLeft, timeoutsLeft, externalPushDone,
                   gcOrphanReaped>>

\* Once all defects are closed, fsync write-ahead PushPlanned before external push.
PlanPushAfterClosure(r) ==
    /\ pc[r] = "ClosingDefects"
    /\ defectsLeft[r] = 0
    /\ journalPending' = [journalPending EXCEPT ![r] = "PushPlanned"]
    /\ worktreeArchived' = [worktreeArchived EXCEPT ![r] = TRUE]
    /\ pc' = [pc EXCEPT ![r] = "EffectPlanned"]
    /\ UNCHANGED <<lockPathInode, nextInode, heldInode, resumedOnce,
                   remoteHead, expectedRemote, remotePushCount, dupDelivered,
                   sm1Scoped, sm1OriginChange, defectsLeft, sm1FromVerdictKey,
                   crossPrVerdictPoisoned, verifyNoGoChecked, crashesLeft,
                   timeoutsLeft, externalPushDone, gcOrphanReaped>>

\* Write-ahead non-reserved author re-sweep (`vandv run` on a branch parked on a
\* resweepable pause after advancing local HEAD): re-acquires branch+run flock on
\* the SAME incumbent run `r`, validates non-reserved SM1, and fsyncs write-ahead
\* `ResweepPlanned` BEFORE mutating the pipeline worktree on disk.
PlanAuthorResweep(r) ==
    /\ pc[r] = "Parked"
    /\ ~resumedOnce[r]
    /\ journalPending[r] = "None"
    /\ sm1Scoped # "DeferredExpired"
    /\ lockPathInode > 0
    /\ InodeFree(lockPathInode)
    /\ heldInode' = [heldInode EXCEPT ![r] = lockPathInode]
    /\ resumedOnce' = [resumedOnce EXCEPT ![r] = TRUE]
    /\ journalPending' = [journalPending EXCEPT ![r] = "ResweepPlanned"]
    /\ pc' = [pc EXCEPT ![r] = "EffectPlanned"]
    /\ UNCHANGED <<lockPathInode, nextInode, remoteHead, expectedRemote,
                   remotePushCount, worktreeArchived, dupDelivered, sm1Scoped,
                   sm1OriginChange, defectsLeft, sm1FromVerdictKey,
                   crossPrVerdictPoisoned, verifyNoGoChecked, crashesLeft,
                   timeoutsLeft, externalPushDone, gcOrphanReaped>>

\* Execute pre-resweep archive + worktree checkout strictly AFTER `ResweepPlanned`
\* is fsynced in the journal.
ExecuteAuthorResweepWorktree(r) ==
    /\ pc[r] = "EffectPlanned"
    /\ journalPending[r] = "ResweepPlanned"
    /\ worktreeArchived' = [worktreeArchived EXCEPT ![r] = TRUE]
    /\ pc' = [pc EXCEPT ![r] = "EffectExecuting"]
    /\ UNCHANGED <<lockPathInode, nextInode, heldInode, resumedOnce,
                   journalPending, remoteHead, expectedRemote, remotePushCount,
                   dupDelivered, sm1Scoped, sm1OriginChange, defectsLeft,
                   sm1FromVerdictKey, crossPrVerdictPoisoned, verifyNoGoChecked,
                   crashesLeft, timeoutsLeft, externalPushDone, gcOrphanReaped>>

\* Settle `ResweepPlanned` into full Checking re-sweep (or fail-closed Parked on
\* dirty/unsafe worktree checkout without clobbering disk).
CommitResweepJournal(r) ==
    /\ pc[r] = "EffectExecuting"
    /\ journalPending[r] = "ResweepPlanned"
    /\ journalPending' = [journalPending EXCEPT ![r] = "None"]
    /\ \/ /\ pc' = [pc EXCEPT ![r] = "Checking"]
          /\ UNCHANGED heldInode
       \/ /\ pc' = [pc EXCEPT ![r] = "Parked"]
          /\ heldInode' = [heldInode EXCEPT ![r] = 0]
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, remoteHead,
                   expectedRemote, remotePushCount, worktreeArchived,
                   dupDelivered, sm1Scoped, sm1OriginChange, defectsLeft,
                   sm1FromVerdictKey, crossPrVerdictPoisoned, verifyNoGoChecked,
                   crashesLeft, timeoutsLeft, externalPushDone, gcOrphanReaped>>

\* Real `vandv respond` resume path: Owner approves/resumes a parked run on
\* the branch (acquiring branch+run flock in fixed order, planning push once
\* within bounded retry budget).
OwnerResumeParked(r) ==
    /\ pc[r] = "Parked"
    /\ ~resumedOnce[r]
    /\ journalPending[r] = "None"
    /\ lockPathInode > 0
    /\ InodeFree(lockPathInode)
    /\ heldInode' = [heldInode EXCEPT ![r] = lockPathInode]
    /\ resumedOnce' = [resumedOnce EXCEPT ![r] = TRUE]
    /\ journalPending' = [journalPending EXCEPT ![r] = "PushPlanned"]
    /\ worktreeArchived' = [worktreeArchived EXCEPT ![r] = TRUE]
    /\ pc' = [pc EXCEPT ![r] = "EffectPlanned"]
    /\ UNCHANGED <<lockPathInode, nextInode, remoteHead, expectedRemote,
                   remotePushCount, dupDelivered, sm1Scoped, sm1OriginChange,
                   defectsLeft, sm1FromVerdictKey, crossPrVerdictPoisoned,
                   verifyNoGoChecked, crashesLeft, timeoutsLeft, externalPushDone,
                   gcOrphanReaped>>

\* Explicit Owner resolves a parked run via authenticated abortRun (acquiring
\* branch+run flock, archiving work, writing terminal outcome, releasing flock).
OwnerResolveParked(r) ==
    /\ pc[r] = "Parked"
    /\ lockPathInode > 0
    /\ InodeFree(lockPathInode)
    /\ pc' = [pc EXCEPT ![r] = "Aborted"]
    /\ heldInode' = [heldInode EXCEPT ![r] = 0]
    /\ worktreeArchived' = [worktreeArchived EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, journalPending, remoteHead,
                   expectedRemote, remotePushCount, dupDelivered, sm1Scoped,
                   sm1OriginChange, defectsLeft, sm1FromVerdictKey,
                   crossPrVerdictPoisoned, verifyNoGoChecked, crashesLeft,
                   timeoutsLeft, externalPushDone, gcOrphanReaped>>

\* Non-destructive archive-before-reap orphan GC (`vandv gc` under gc.lock ->
\* branch.lock LOCK_NB -> run.lock LOCK_NB -> repo.lock LOCK_EX):
\* Reaps only unlocked Parked/Crashed runs with no pending mid-push effect
\* (`journalPending # "PushPlanned"`), archiving `submittedHead` before removing
\* any internal worktree, keeping lockPathInode intact and SM1/ledger unchanged.
GCOrphanReap(r) ==
    /\ ~gcOrphanReaped[r]
    /\ IF ~FaultUnsafeOrphanReap THEN
           /\ pc[r] \in {"Parked", "Crashed"}
           /\ heldInode[r] = 0
           /\ lockPathInode > 0
           /\ InodeFree(lockPathInode)
           /\ journalPending[r] # "PushPlanned"
           /\ worktreeArchived' = [worktreeArchived EXCEPT ![r] = TRUE]
           /\ journalPending' = [journalPending EXCEPT ![r] = "None"]
       ELSE
           /\ pc[r] \in {"Parked", "Crashed"}
           /\ UNCHANGED <<worktreeArchived, journalPending>>
    /\ pc' = [pc EXCEPT ![r] = "Aborted"]
    /\ gcOrphanReaped' = [gcOrphanReaped EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<lockPathInode, nextInode, heldInode, resumedOnce,
                   remoteHead, expectedRemote, remotePushCount, dupDelivered,
                   sm1Scoped, sm1OriginChange, defectsLeft, sm1FromVerdictKey,
                   crossPrVerdictPoisoned, verifyNoGoChecked, crashesLeft,
                   timeoutsLeft, externalPushDone>>

(***************************************************************************)
(* 3. Write-Ahead Push, CAS Race Safety, Crashes, Reconciliation & Dups    *)
(***************************************************************************)

ExecuteExternalPush(r) ==
    /\ pc[r] = "EffectPlanned"
    /\ journalPending[r] = "PushPlanned"
    /\ IF remoteHead = expectedRemote[r] THEN
           /\ remoteHead' = HeadOf(r)
           /\ remotePushCount' = [remotePushCount EXCEPT ![r] = remotePushCount[r] + 1]
           /\ pc' = [pc EXCEPT ![r] = "EffectExecuting"]
           /\ UNCHANGED heldInode
       ELSE
           /\ pc' = [pc EXCEPT ![r] = "Parked"]
           /\ heldInode' = [heldInode EXCEPT ![r] = 0]
           /\ UNCHANGED <<remoteHead, remotePushCount>>
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, journalPending, expectedRemote,
                   worktreeArchived, dupDelivered, sm1Scoped, sm1OriginChange,
                   defectsLeft, sm1FromVerdictKey, crossPrVerdictPoisoned,
                   verifyNoGoChecked, crashesLeft, timeoutsLeft, externalPushDone,
                   gcOrphanReaped>>

CommitPushJournal(r) ==
    /\ pc[r] = "EffectExecuting"
    /\ journalPending[r] = "PushPlanned"
    /\ journalPending' = [journalPending EXCEPT ![r] = "PushDone"]
    /\ pc' = [pc EXCEPT ![r] = "Committed"]
    /\ heldInode' = [heldInode EXCEPT ![r] = 0]
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, remoteHead, expectedRemote,
                   remotePushCount, worktreeArchived, dupDelivered, sm1Scoped,
                   sm1OriginChange, defectsLeft, sm1FromVerdictKey,
                   crossPrVerdictPoisoned, verifyNoGoChecked, crashesLeft,
                   timeoutsLeft, externalPushDone, gcOrphanReaped>>

DuplicateEffectDelivery(r) ==
    /\ pc[r] = "Committed"
    /\ journalPending[r] = "PushDone"
    /\ ~dupDelivered[r]
    /\ dupDelivered' = [dupDelivered EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<pc, lockPathInode, nextInode, heldInode, resumedOnce,
                   journalPending, remoteHead, expectedRemote, remotePushCount,
                   worktreeArchived, sm1Scoped, sm1OriginChange, defectsLeft,
                   sm1FromVerdictKey, crossPrVerdictPoisoned, verifyNoGoChecked,
                   crashesLeft, timeoutsLeft, externalPushDone, gcOrphanReaped>>

CrashRun(r) ==
    /\ crashesLeft > 0
    /\ pc[r] \in {"Checking", "ClosingDefects", "EffectPlanned", "EffectExecuting"}
    /\ pc' = [pc EXCEPT ![r] = "Crashed"]
    /\ heldInode' = [heldInode EXCEPT ![r] = 0]
    /\ crashesLeft' = crashesLeft - 1
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, journalPending,
                   remoteHead, expectedRemote, remotePushCount, worktreeArchived,
                   dupDelivered, sm1Scoped, sm1OriginChange, defectsLeft,
                   sm1FromVerdictKey, crossPrVerdictPoisoned, verifyNoGoChecked,
                   timeoutsLeft, externalPushDone, gcOrphanReaped>>

RecoverCrashedRun(r) ==
    /\ pc[r] = "Crashed"
    /\ heldInode[r] = 0
    /\ lockPathInode > 0
    /\ InodeFree(lockPathInode)
    /\ heldInode' = [heldInode EXCEPT ![r] = lockPathInode]
    /\ pc' = [pc EXCEPT ![r] =
                IF journalPending[r] \in {"PushPlanned", "ResweepPlanned"} THEN "Reconciling"
                ELSE "Checking"]
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, journalPending,
                   remoteHead, expectedRemote, remotePushCount, worktreeArchived,
                   dupDelivered, sm1Scoped, sm1OriginChange, defectsLeft,
                   sm1FromVerdictKey, crossPrVerdictPoisoned, verifyNoGoChecked,
                   crashesLeft, timeoutsLeft, externalPushDone, gcOrphanReaped>>

ReconcilePendingPush(r) ==
    /\ pc[r] = "Reconciling"
    /\ journalPending[r] = "PushPlanned"
    /\ IF remoteHead = HeadOf(r) THEN
           /\ journalPending' = [journalPending EXCEPT ![r] = "PushDone"]
           /\ pc' = [pc EXCEPT ![r] = "Committed"]
           /\ heldInode' = [heldInode EXCEPT ![r] = 0]
       ELSE IF remoteHead = expectedRemote[r] THEN
           /\ pc' = [pc EXCEPT ![r] = "EffectPlanned"]
           /\ UNCHANGED <<journalPending, heldInode>>
       ELSE
           /\ pc' = [pc EXCEPT ![r] = "Parked"]
           /\ heldInode' = [heldInode EXCEPT ![r] = 0]
           /\ UNCHANGED journalPending
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, remoteHead, expectedRemote,
                   remotePushCount, worktreeArchived, dupDelivered, sm1Scoped,
                   sm1OriginChange, defectsLeft, sm1FromVerdictKey,
                   crossPrVerdictPoisoned, verifyNoGoChecked, crashesLeft,
                   timeoutsLeft, externalPushDone, gcOrphanReaped>>

ReconcilePendingResweep(r) ==
    /\ pc[r] = "Reconciling"
    /\ journalPending[r] = "ResweepPlanned"
    /\ \/ /\ journalPending' = [journalPending EXCEPT ![r] = "None"]
          /\ worktreeArchived' = [worktreeArchived EXCEPT ![r] = TRUE]
          /\ pc' = [pc EXCEPT ![r] = "Checking"]
          /\ UNCHANGED heldInode
       \/ /\ pc' = [pc EXCEPT ![r] = "EffectPlanned"]
          /\ UNCHANGED <<journalPending, worktreeArchived, heldInode>>
       \/ /\ journalPending' = [journalPending EXCEPT ![r] = "None"]
          /\ pc' = [pc EXCEPT ![r] = "Parked"]
          /\ heldInode' = [heldInode EXCEPT ![r] = 0]
          /\ UNCHANGED worktreeArchived
    /\ UNCHANGED <<lockPathInode, nextInode, resumedOnce, remoteHead, expectedRemote,
                   remotePushCount, dupDelivered, sm1Scoped, sm1OriginChange,
                   defectsLeft, sm1FromVerdictKey, crossPrVerdictPoisoned,
                   verifyNoGoChecked, crashesLeft, timeoutsLeft, externalPushDone,
                   gcOrphanReaped>>

ExternalRemotePush ==
    /\ ~externalPushDone
    /\ \E r \in Runs : pc[r] \in {"Checking", "ClosingDefects", "EffectPlanned"}
    /\ remoteHead' = "external_head"
    /\ externalPushDone' = TRUE
    /\ UNCHANGED <<pc, lockPathInode, nextInode, heldInode, resumedOnce,
                   journalPending, expectedRemote, remotePushCount,
                   worktreeArchived, dupDelivered, sm1Scoped, sm1OriginChange,
                   defectsLeft, sm1FromVerdictKey, crossPrVerdictPoisoned,
                   verifyNoGoChecked, crashesLeft, timeoutsLeft, gcOrphanReaped>>

Done ==
    /\ AllTerminal
    /\ UNCHANGED vars

ProgressActions ==
    \/ \E r \in Runs :
        \/ AcquireLock(r)
        \/ FailFastContention(r)
        \/ FinishChecking(r)
        \/ CloseOneDefect(r)
        \/ PlanPushAfterClosure(r)
        \/ PlanAuthorResweep(r)
        \/ ExecuteAuthorResweepWorktree(r)
        \/ CommitResweepJournal(r)
        \/ OwnerResumeParked(r)
        \/ OwnerResolveParked(r)
        \/ ExecuteExternalPush(r)
        \/ CommitPushJournal(r)
        \/ RecoverCrashedRun(r)
        \/ ReconcilePendingPush(r)
        \/ ReconcilePendingResweep(r)

Next ==
    \/ ProgressActions
    \/ \E r \in Runs :
        \/ VerifyNoGoZeroFinding(r)
        \/ SubprocessTimeoutAndReap(r)
        \/ DuplicateEffectDelivery(r)
        \/ CrashRun(r)
        \/ GCOrphanReap(r)
    \/ ExternalRemotePush
    \/ UnsafeUnlinkActiveLock
    \/ Done

Spec == Init /\ [][Next]_vars /\ WF_vars(ProgressActions)

(***************************************************************************)
(* Safety Invariants & Liveness Properties                                 *)
(***************************************************************************)

NoSplitLockOrOrphanLease ==
    /\ \A r1, r2 \in Runs : (r1 # r2) => ~(heldInode[r1] > 0 /\ heldInode[r2] > 0)
    /\ \A r \in Runs : (heldInode[r] > 0) => (lockPathInode = heldInode[r])
    /\ \A r \in Runs : (pc[r] \in {"Parked", "Crashed"}) => (lockPathInode > 0)

MutualExclusionOnBranch ==
    \A r1, r2 \in Runs :
        (r1 # r2) => ~(pc[r1] \in ActiveExecStates /\ pc[r2] \in ActiveExecStates)

\* FailFast branch exclusivity across Active, Parked, and Crashed runs (FaultRT08ParkedPreemption).
SingleNonTerminalRunPerBranch ==
    \A r1, r2 \in Runs :
        (r1 # r2) => ~(pc[r1] \in NonTerminalStates /\ pc[r2] \in NonTerminalStates)

\* No sibling run enters active execution over a crashed unreconciled pending effect (FaultRT08CrashedPreemption).
NoNewRunOverCrashedPendingEffect ==
    \A r1, r2 \in Runs :
        (r1 # r2 /\ pc[r1] = "Crashed" /\ journalPending[r1] \in {"PushPlanned", "ResweepPlanned"}) =>
            pc[r2] \notin ActiveExecStates

\* A run whose push ALREADY succeeded must not be stranded into Parked by a sibling (FaultRT08PushedRunStranded).
NoPushedRunStrandedBySibling ==
    \A r \in Runs : ~(remotePushCount[r] = 1 /\ pc[r] = "Parked")

WriteAheadBeforeExternalEffect ==
    \A r \in Runs :
        (pc[r] \in {"EffectPlanned", "EffectExecuting", "Reconciling"}) =>
            \/ (journalPending[r] = "PushPlanned" /\ worktreeArchived[r])
            \/ (journalPending[r] = "ResweepPlanned" /\ (pc[r] = "EffectExecuting" => worktreeArchived[r]))

AtMostOnceExternalPush ==
    \A r \in Runs : remotePushCount[r] <= 1

NeverOverwriteExternalRemote ==
    (externalPushDone /\ remoteHead # "external_head") =>
        \E r \in Runs : remoteHead = HeadOf(r) /\ expectedRemote[r] = "external_head"

NoVerdictSM1Pollution ==
    ~crossPrVerdictPoisoned

NoUnsafeOrphanReap ==
    \A r \in Runs :
        gcOrphanReaped[r] =>
            /\ pc[r] = "Aborted"
            /\ heldInode[r] = 0
            /\ worktreeArchived[r]
            /\ journalPending[r] # "PushPlanned"

EventualTermination == <>AllTerminal

=============================================================================
