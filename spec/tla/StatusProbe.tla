---------------------------- MODULE StatusProbe ----------------------------
EXTENDS Naturals

(***************************************************************************)
(* Cold `O_RDONLY` status lock-probe micro-model for `vandv`               *)
(* (`FaultRT17StatusToctou`).                                              *)
(* Verifies that re-probing `open(O_RDONLY)` + `flock(LOCK_SH | LOCK_NB)`  *)
(* at most once (`reprobed`) whenever `ENOENT` is followed by a `Working`  *)
(* DB read eliminates the cold-start false-dead TOCTOU race against a live *)
(* writer, while remaining deadlock-free and bounded when a writer crashes *)
(* with either a stale lockfile or `lockFileExists = FALSE`.               *)
(***************************************************************************)

CONSTANTS ReprobeOnEnoentWorking \* TRUE = fixed baseline; FALSE = RT-17 fault

ASSUME ReprobeOnEnoentWorking \in BOOLEAN

VARIABLES lockFileExists, writerLockHeld, dbState, readerPc, readerSawLockFree, reportedStatus, reprobed

vars == <<lockFileExists, writerLockHeld, dbState, readerPc, readerSawLockFree, reportedStatus, reprobed>>

Init ==
    /\ lockFileExists = FALSE
    /\ writerLockHeld = FALSE
    /\ dbState = "None"
    /\ readerPc = "Start"
    /\ readerSawLockFree = FALSE
    /\ reportedStatus = "None"
    /\ reprobed = FALSE

WriterCreateAndLock ==
    \* Initial run lockfile creation strictly precedes the first `Working` DB write;
    \* non-terminal `run.lock` files are never unlinked (`spec/shell-contract.md`).
    /\ ~lockFileExists
    /\ dbState = "None"
    /\ lockFileExists' = TRUE
    /\ writerLockHeld' = TRUE
    /\ UNCHANGED <<dbState, readerPc, readerSawLockFree, reportedStatus, reprobed>>

WriterCommitWorking ==
    /\ writerLockHeld
    /\ dbState = "None"
    /\ dbState' = "Working"
    /\ UNCHANGED <<lockFileExists, writerLockHeld, readerPc, readerSawLockFree, reportedStatus, reprobed>>

WriterFinishClean ==
    /\ writerLockHeld
    /\ dbState = "Working"
    /\ dbState' = "Terminal"
    /\ writerLockHeld' = FALSE
    /\ UNCHANGED <<lockFileExists, readerPc, readerSawLockFree, reportedStatus, reprobed>>

WriterCrash ==
    /\ writerLockHeld
    /\ dbState = "Working"
    /\ writerLockHeld' = FALSE
    /\ lockFileExists' \in {TRUE, FALSE}
    /\ UNCHANGED <<dbState, readerPc, readerSawLockFree, reportedStatus, reprobed>>

ReaderProbeLock ==
    /\ readerPc = "Start"
    /\ IF ~lockFileExists THEN
           /\ readerSawLockFree' = TRUE
           /\ readerPc' = "ReadDbNoLock"
       ELSE IF writerLockHeld THEN
           /\ readerSawLockFree' = FALSE
           /\ readerPc' = "ReadDbContended"
       ELSE
           /\ readerSawLockFree' = TRUE
           /\ readerPc' = "ReadDbHeldSh"
    /\ UNCHANGED <<lockFileExists, writerLockHeld, dbState, reportedStatus, reprobed>>

ReaderReadDb ==
    /\ readerPc \in {"ReadDbNoLock", "ReadDbContended", "ReadDbHeldSh"}
    /\ IF dbState = "None" THEN
           /\ reportedStatus' = "Idle"
           /\ readerPc' = "Done"
           /\ UNCHANGED reprobed
       ELSE IF dbState = "Terminal" THEN
           /\ reportedStatus' = "Terminal"
           /\ readerPc' = "Done"
           /\ UNCHANGED reprobed
       ELSE
           IF readerPc = "ReadDbNoLock" /\ ReprobeOnEnoentWorking /\ ~reprobed THEN
               /\ readerPc' = "Start"
               /\ reprobed' = TRUE
               /\ UNCHANGED reportedStatus
           ELSE IF readerSawLockFree THEN
               /\ reportedStatus' = "Dead"
               /\ readerPc' = "Done"
               /\ UNCHANGED reprobed
           ELSE
               /\ reportedStatus' = "Working"
               /\ readerPc' = "Done"
               /\ UNCHANGED reprobed
    /\ UNCHANGED <<lockFileExists, writerLockHeld, dbState, readerSawLockFree>>

Done ==
    /\ readerPc = "Done"
    /\ (dbState = "Terminal" \/ (dbState = "Working" /\ ~writerLockHeld))
    /\ UNCHANGED vars

Next ==
    \/ WriterCreateAndLock
    \/ WriterCommitWorking
    \/ WriterFinishClean
    \/ WriterCrash
    \/ ReaderProbeLock
    \/ ReaderReadDb
    \/ Done

Spec == Init /\ [][Next]_vars

NeverMisclassifyLiveWriterAsDead ==
    ~(reportedStatus = "Dead" /\ writerLockHeld)

=============================================================================
