module

public import VandVShell

@[expose] public section

namespace VandVCLI

inductive Command where
  | version
  | help
  | capabilitiesJson
  deriving @[expose] DecidableEq, @[expose] Repr

def isPrintableAscii (c : Char) : Bool :=
  32 ≤ c.toNat && c.toNat ≤ 126

def sanitizeTerminalText (s : String) : String :=
  String.ofList (s.toList.map fun c => if isPrintableAscii c then c else '?')

def parseArgs : List String → Except String Command
  | ["--version"] => .ok .version
  | ["--help"] => .ok .help
  | ["capabilities", "--json"] => .ok .capabilitiesJson
  | [] => .error "missing command (expected '--version', '--help', or 'capabilities --json')"
  | args =>
      let joined := String.intercalate " " (args.map sanitizeTerminalText)
      .error ("unknown arguments '" ++ joined ++ "' (expected '--version', '--help', or 'capabilities --json')")

theorem parseArgs_version : parseArgs ["--version"] = .ok .version := rfl

theorem parseArgs_help : parseArgs ["--help"] = .ok .help := rfl

theorem parseArgs_capabilitiesJson :
    parseArgs ["capabilities", "--json"] = .ok .capabilitiesJson := rfl

theorem parseArgs_empty_isError : (parseArgs []).isOk = false := rfl

theorem parseArgs_unknown_isError : (parseArgs ["--unknown"]).isOk = false := rfl

def run (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .ok .version =>
      VandVShell.printVersion
      return 0
  | .ok .help =>
      VandVShell.printUsage
      return 0
  | .ok .capabilitiesJson =>
      VandVShell.printCapabilitiesJson
      return 0
  | .error msg =>
      VandVShell.printError msg
      VandVShell.printUsageError
      return 2

end VandVCLI
