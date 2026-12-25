--------------------------- MODULE RebaseRecovery ---------------------------
EXTENDS Naturals

(***************************************************************************)
(* Shell rebase crash-recovery micro-model for `vandv`                     *)
(* (`FaultRT07TruncatedRebase`).                                           *)
(* Verifies that checking in-progress Git sequencer state                  *)
(* (`.git/rebase-merge`, `.git/rebase-apply`, `MERGE_HEAD`, etc.) prevents *)
(* settling a crashed 1-of-N half-rebased branch as complete.              *)
(***************************************************************************)

CONSTANTS CheckInProgressGitOp \* TRUE = fixed baseline; FALSE = RT-07 fault

ASSUME CheckInProgressGitOp \in BOOLEAN

VARIABLES pc, commitsApplied, rebaseInProgress, porcelainClean, headMoved, committedCommits

vars == <<pc, commitsApplied, rebaseInProgress, porcelainClean, headMoved, committedCommits>>

Init ==
    /\ pc = "RebasePlanned"
    /\ commitsApplied = 0
    /\ rebaseInProgress = FALSE
    /\ porcelainClean = TRUE
    /\ headMoved = FALSE
    /\ committedCommits = 0

ApplyFirstCommit ==
    /\ pc = "RebasePlanned"
    /\ pc' = "RebasingMidway"
    /\ commitsApplied' = 1
    /\ rebaseInProgress' = TRUE
    /\ porcelainClean' = TRUE
    /\ headMoved' = TRUE
    /\ UNCHANGED committedCommits

CrashMidRebase ==
    /\ pc = "RebasingMidway"
    /\ pc' = "Crashed"
    /\ UNCHANGED <<commitsApplied, rebaseInProgress, porcelainClean, headMoved, committedCommits>>

ReconcileRebase ==
    /\ pc = "Crashed"
    /\ IF CheckInProgressGitOp /\ rebaseInProgress THEN
           /\ pc' = "ParkedUnsafe"
           /\ UNCHANGED committedCommits
       ELSE IF porcelainClean /\ headMoved THEN
           /\ pc' = "SettledComplete"
           /\ committedCommits' = commitsApplied
       ELSE
           /\ pc' = "RebasePlanned"
           /\ UNCHANGED committedCommits
    /\ UNCHANGED <<commitsApplied, rebaseInProgress, porcelainClean, headMoved>>

FinishClean ==
    /\ pc = "RebasingMidway"
    /\ pc' = "SettledComplete"
    /\ commitsApplied' = 2
    /\ rebaseInProgress' = FALSE
    /\ committedCommits' = 2
    /\ UNCHANGED <<porcelainClean, headMoved>>

Done ==
    /\ pc \in {"SettledComplete", "ParkedUnsafe"}
    /\ UNCHANGED vars

Next == ApplyFirstCommit \/ CrashMidRebase \/ ReconcileRebase \/ FinishClean \/ Done
Spec == Init /\ [][Next]_vars

NeverCommitTruncatedRebase ==
    (pc = "SettledComplete") => (committedCommits = 2 /\ ~rebaseInProgress)

=============================================================================
