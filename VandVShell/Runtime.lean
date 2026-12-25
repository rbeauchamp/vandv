module

public import VandVCore

@[expose] public section

namespace VandVShell

def printVersion : IO Unit :=
  IO.println VandVCore.versionLine

def printUsage : IO Unit :=
  IO.println VandVCore.usageText

def printUsageError : IO Unit :=
  IO.eprintln VandVCore.usageText

def printCapabilitiesJson : IO Unit :=
  IO.println VandVCore.capabilitiesJson

def printError (message : String) : IO Unit :=
  IO.eprintln (VandVCore.toolName ++ ": " ++ message)

end VandVShell
