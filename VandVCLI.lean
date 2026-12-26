module

public import VandVCLI.Commands

@[expose] public section

namespace VandVCLI

def run (args : List String) : IO UInt32 := do
  let nofileLimit? ←
    match ← VandVShell.Posix.raiseNofile 65536 with
    | .ok lim => pure (some lim)
    | .error _ => pure none
  match parseArgs args with
  | .ok cmd =>
    try
      Commands.dispatchCommand cmd nofileLimit?
    catch ex =>
      let wantJson := args.contains "--json"
      Format.emitError wantJson nofileLimit? exitFailed (toString ex)
  | .error msg =>
    let wantJson := args.contains "--json"
    let _ ← Format.emitError wantJson nofileLimit? exitUsage msg
    if !wantJson then
      IO.eprintln cliUsageText
    return exitUsage

end VandVCLI
