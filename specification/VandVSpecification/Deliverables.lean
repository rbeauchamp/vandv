module

public import LeanIntent.Confirmation
public import VandVSpecification.Explanations

@[expose] public section

namespace VandVSpecification.Deliverables

open LeanIntent
open VandVSpecification.Records
open VandVSpecification.Explanations

theorem emptyKeeps {W : Type} (r : IntentRecord W) : Keeps r [] :=
  (keeps_iff r []).mpr fun _ h => nomatch h

def kernelStepDeliverable : Deliverable KernelStepFn where
  record := kernelStepRecord
  explanation := kernelStepExplained
  answers := []
  keeps := emptyKeeps _

def replaySnapshotDeliverable : Deliverable ReplaySnapshotFn where
  record := replaySnapshotRecord
  explanation := replaySnapshotExplained
  answers := []
  keeps := emptyKeeps _

end VandVSpecification.Deliverables
