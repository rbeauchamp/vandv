module

public import VandVCLI

public def main (args : List String) : IO UInt32 :=
  VandVCLI.run args
