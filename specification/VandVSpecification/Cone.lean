module

public import VandVSpecification.Records

@[expose] public section

namespace VandVSpecification.Cone

def specRecordNames : List Lean.Name :=
  [ ``VandVSpecification.Records.kernelStepRecord
  , ``VandVSpecification.Records.replaySnapshotRecord ]

def implModules : List Lean.Name :=
  [ `VandVCore.Decoders
  , `VandVCore.Step
  , `VandVCore.Step.SM1
  , `VandVCore.Step.Authority
  , `VandVCore.Step.Proposals
  , `VandVCore.Step.Sweep
  , `VandVCore.Step.Publish
  , `VandVCore.Step.Recovery
  , `VandVCore.Step.Owner
  , `VandVCore.Step.Kernel ]

def implBarrelModules : List Lean.Name :=
  [ `VandVCore.Step ]

def nameHasPrefix (pfx : Lean.Name) : Lean.Name → Bool
  | .anonymous => pfx == .anonymous
  | n@(.str parent _) => n == pfx || nameHasPrefix pfx parent
  | n@(.num parent _) => n == pfx || nameHasPrefix pfx parent

def isCoreImplModule (m : Lean.Name) : Bool :=
  nameHasPrefix `VandVCore.Decoders m || nameHasPrefix `VandVCore.Step m

def prodAuditModules : List Lean.Name :=
  [ `VandVShell
  , `VandVShell.Runtime
  , `VandVShell.Posix
  , `VandVShell.Admit
  , `VandVShell.Auth
  , `VandVShell.Agent
  , `VandVShell.Git
  , `VandVShell.Custody
  , `VandVShell.Host
  , `VandVShell.GitHub
  , `VandVShell.Store
  , `VandVShell.Store.Codec
  , `VandVShell.Locks
  , `VandVShell.GC
  , `VandVShell.Driver
  , `VandVShell.Driver.Types
  , `VandVShell.Driver.Commands
  , `VandVShell.Driver.Prompts
  , `VandVShell.Driver.Effects
  , `VandVShell.Migrate
  , `VandVCLI
  , `VandVCLI.Args
  , `VandVCLI.Format
  , `VandVCLI.Context
  , `VandVCLI.Doctor
  , `VandVCLI.Hook
  , `VandVCLI.Respond
  , `VandVCLI.Migrate
  , `VandVCLI.Commands
  , `VandVCLI.Main ]

def prodBarrelModules : List Lean.Name :=
  [ `VandVShell ]

def expectedExecutedExes : List Lean.Name :=
  [ `vandv
  , `«vandv-core-smoke» ]

def exemptExecutables : List Lean.Name :=
  [ `«vandv-audit»
  , `«vandv-posix-test»
  , `«vandv-store-test»
  , `«vandv-locks-test»
  , `«vandv-admit-test»
  , `«vandv-agent-test»
  , `«vandv-git-test»
  , `«vandv-forge-test»
  , `«vandv-driver-test»
  , `«vandv-cli-test»
  , `«vandv-e2e-test»
  , `«vandv-migrate-test» ]

def hasMatchComponent : Lean.Name → Bool
  | .anonymous => false
  | .str parent s => s.startsWith "match_" || hasMatchComponent parent
  | .num parent _ => hasMatchComponent parent

def isExcludedImplName (userName : Lean.Name) : Bool :=
  hasMatchComponent userName ||
  match userName with
  | .str _ last =>
      last == "mk" || last == "inj" || last == "injEq" ||
      last == "rec" || last == "recOn" || last == "casesOn" ||
      last == "noConfusion" || last == "noConfusionType" ||
      last == "sizeOf_spec" || last == "elim" ||
      last == "below" || last == "ibelow" ||
      last == "brecOn" || last == "binductionOn"
  | _ => false

end VandVSpecification.Cone
