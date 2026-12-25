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
  String.intercalate "\n" (supportedCommands.map fun cmd => "  " ++ toolName ++ " " ++ cmd)

def capabilitiesJson : String :=
  let commandsJson :=
    String.intercalate "," (supportedCommands.map fun cmd => "\"" ++ cmd ++ "\"")
  "{\"tool\":\"" ++ toolName ++
  "\",\"version\":\"" ++ toolVersion ++
  "\",\"schema_version\":" ++ toString schemaVersion ++
  ",\"commands\":[" ++ commandsJson ++ "]}"

def expectedCommandsHint : String :=
  "expected one of: " ++
  String.intercalate ", " (supportedCommands.map fun cmd => "'" ++ cmd ++ "'")

theorem toolName_nonEmpty : toolName.isEmpty = false := by
  decide

theorem toolVersion_nonEmpty : toolVersion.isEmpty = false := by
  decide

theorem schemaVersion_pos : 0 < schemaVersion := by
  decide

theorem versionLine_nonEmpty : versionLine.isEmpty = false := by
  decide

theorem usageText_nonEmpty : usageText.isEmpty = false := by
  decide

theorem capabilitiesJson_nonEmpty : capabilitiesJson.isEmpty = false := by
  decide

theorem supportedCommands_nonEmpty : supportedCommands.isEmpty = false := by
  decide

theorem expectedCommandsHint_nonEmpty : expectedCommandsHint.isEmpty = false := by
  decide

end VandVCore
