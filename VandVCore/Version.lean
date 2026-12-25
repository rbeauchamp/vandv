module

@[expose] public section

namespace VandVCore

def toolName : String := "vandv"

def toolVersion : String := "0.0.0-dev"

def schemaVersion : Nat := 1

def supportedCommands : List String :=
  ["--version", "--help", "capabilities --json"]

def versionLine : String :=
  toolName ++ " " ++ toolVersion

def usageText : String :=
  "Usage:\n" ++
  "  vandv --version\n" ++
  "  vandv --help\n" ++
  "  vandv capabilities --json"

def capabilitiesJson : String :=
  "{\"tool\":\"" ++ toolName ++
  "\",\"version\":\"" ++ toolVersion ++
  "\",\"schema_version\":" ++ toString schemaVersion ++
  ",\"commands\":[\"--version\",\"--help\",\"capabilities --json\"]}"

theorem toolName_nonEmpty : toolName.isEmpty = false := by
  decide

theorem toolVersion_nonEmpty : toolVersion.isEmpty = false := by
  decide

theorem schemaVersion_pos : 0 < schemaVersion := by
  decide

theorem versionLine_nonEmpty : versionLine.isEmpty = false := by
  decide

theorem capabilitiesJson_nonEmpty : capabilitiesJson.isEmpty = false := by
  decide

theorem supportedCommands_nonEmpty : supportedCommands.isEmpty = false := by
  decide

end VandVCore
