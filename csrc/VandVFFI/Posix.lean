module

public section

namespace VandVFFI.Posix

@[extern "lean_vandv_open_nofollow"]
def openNoFollow (_path : @& String) (_flags : UInt32) : IO (UInt64 × UInt32) :=
  pure (0, 0)

@[extern "lean_vandv_close_fd"]
def closeFd (_fd : UInt32) : IO UInt64 :=
  pure 0

@[extern "lean_vandv_flock_fd"]
def flockFd (_fd : UInt32) (_opFlags : UInt32) : IO UInt64 :=
  pure 0

@[extern "lean_vandv_verify_fd_inode"]
def verifyFdInode (_fd : UInt32) (_path : @& String) : IO UInt64 :=
  pure 0

@[extern "lean_vandv_mkdir_0700"]
def mkdir0700 (_path : @& String) (_existOk : Bool) : IO UInt64 :=
  pure 0

@[extern "lean_vandv_lstat_path"]
def lstatPath (_path : @& String) : IO (UInt64 × Array UInt64) :=
  pure (0, #[])

@[extern "lean_vandv_resolve_confined"]
def resolveConfined (_root : @& String) (_candidate : @& String) : IO (UInt64 × String) :=
  pure (0, "")

@[extern "lean_vandv_fsync_fd"]
def fsyncFd (_fd : UInt32) : IO UInt64 :=
  pure 0

@[extern "lean_vandv_fsync_dir"]
def fsyncDir (_dirPath : @& String) : IO UInt64 :=
  pure 0

@[extern "lean_vandv_check_local_fs"]
def checkLocalFs (_path : @& String) : IO UInt64 :=
  pure 0

@[extern "lean_vandv_raise_nofile"]
def raiseNofile (_requested : UInt64) : IO (UInt64 × UInt64) :=
  pure (0, 0)

@[extern "lean_vandv_run_pgid"]
def runPgid
    (_exe : @& String)
    (_args : @& Array String)
    (_inheritEnv : Bool)
    (_env : @& Array String)
    (_cwd : @& String)
    (_outFd : Int32)
    (_errFd : Int32)
    (_timeoutMs : UInt64)
    (_graceMs : UInt64) : IO (UInt64 × UInt64) :=
  pure (0, 0)

@[extern "lean_vandv_caller_ids"]
def callerIds : IO (UInt64 × UInt32) :=
  pure (0, 0)

@[extern "lean_vandv_proc_info"]
def procInfo (_pid : UInt32) : IO (UInt64 × UInt32 × String × Array String) :=
  pure (0, 0, "", #[])

@[extern "lean_vandv_ambient_env"]
def ambientEnv : IO (UInt64 × Array String) :=
  pure (0, #[])

end VandVFFI.Posix
