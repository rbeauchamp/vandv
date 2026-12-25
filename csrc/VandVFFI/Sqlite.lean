module

public section

namespace VandVFFI.Sqlite

opaque DbHandlePointed : NonemptyType

def DbHandle : Type := DbHandlePointed.type

instance : Nonempty DbHandle := DbHandlePointed.property

@[extern "lean_vandv_sqlite_open_rw"]
def openRw (_path : @& String) : IO (UInt64 × String × Option DbHandle) :=
  pure (0, "", none)

@[extern "lean_vandv_sqlite_open_ro"]
def openRo (_path : @& String) : IO (UInt64 × String × Option DbHandle) :=
  pure (0, "", none)

@[extern "lean_vandv_sqlite_close"]
def close (_db : @& DbHandle) : IO (UInt64 × String) :=
  pure (0, "")

@[extern "lean_vandv_sqlite_harden_sidecars"]
def hardenSidecars (_db : @& DbHandle) : IO (UInt64 × String) :=
  pure (0, "")

@[extern "lean_vandv_sqlite_exec"]
def exec
    (_db : @& DbHandle)
    (_sql : @& String)
    (_kinds : @& Array UInt64)
    (_ints : @& Array UInt64)
    (_texts : @& Array String) : IO (UInt64 × String) :=
  pure (0, "")

@[extern "lean_vandv_sqlite_query"]
def query
    (_db : @& DbHandle)
    (_sql : @& String)
    (_kinds : @& Array UInt64)
    (_ints : @& Array UInt64)
    (_texts : @& Array String) : IO (UInt64 × String × Array (Array (UInt64 × UInt64 × String))) :=
  pure (0, "", #[])

end VandVFFI.Sqlite
