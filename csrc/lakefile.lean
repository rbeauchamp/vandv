import Lake
open Lake DSL

package vandv_ffi where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

lean_lib VandVFFI where
  roots := #[`VandVFFI.Posix, `VandVFFI.Sqlite]

target vandv_posix.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "vandv_posix.o"
  let srcJob ← inputTextFile <| pkg.dir / "vandv_posix.c"
  let hdrTrace := computeTrace (TextFilePath.mk (pkg.dir / "vandv_posix.h"))
  let lean ← getLeanInstall
  let cc := match ← IO.getEnv "CC" with
    | some v => if v.isEmpty then "cc" else v
    | none => "cc"
  let weakArgs := #["-isystem", lean.includeDir.toString, "-I", pkg.dir.toString]
  let traceArgs := #[
    "-std=c11",
    "-O2",
    "-fPIC",
    "-ffunction-sections",
    "-fdata-sections",
    "-fno-asynchronous-unwind-tables",
    "-fno-unwind-tables",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wpedantic",
    "-Wformat=2",
    "-Wconversion",
    "-Wsign-conversion",
    "-Wshadow",
    "-Wundef",
    "-Wstrict-prototypes",
    "-fstack-protector-strong"
  ]
  buildO oFile srcJob weakArgs traceArgs cc hdrTrace

extern_lib libvandv_posix pkg := do
  let obj ← vandv_posix.o.fetch
  let name := nameToStaticLib "vandv_posix"
  buildStaticLib (pkg.staticLibDir / name) #[obj]

target sqlite3.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "sqlite3.o"
  let srcJob ← inputTextFile <| pkg.dir / "sqlite3" / "sqlite3.c"
  let hdrTrace := computeTrace (TextFilePath.mk (pkg.dir / "sqlite3" / "sqlite3.h"))
  let cc := match ← IO.getEnv "CC" with
    | some v => if v.isEmpty then "cc" else v
    | none => "cc"
  let weakArgs := #["-I", (pkg.dir / "sqlite3").toString]
  let traceArgs := #[
    "-Oz",
    "-fPIC",
    "-fvisibility=hidden",
    "-ffunction-sections",
    "-fdata-sections",
    "-fno-asynchronous-unwind-tables",
    "-fno-unwind-tables",
    "-DSQLITE_DISABLE_LFS",
    "-DSQLITE_DQS=0",
    "-DSQLITE_DEFAULT_MEMSTATUS=0",
    "-DSQLITE_DEFAULT_FILE_PERMISSIONS=0600",
    "-DSQLITE_OMIT_LOAD_EXTENSION",
    "-DSQLITE_OMIT_DEPRECATED",
    "-DSQLITE_THREADSAFE=1",
    "-DSQLITE_USE_URI=0",
    "-DSQLITE_TEMP_STORE=2"
  ]
  buildO oFile srcJob weakArgs traceArgs cc hdrTrace

target vandv_sqlite.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "vandv_sqlite.o"
  let srcJob ← inputTextFile <| pkg.dir / "vandv_sqlite.c"
  let hdrTrace : JobM BuildTrace := do
    let t1 ← computeTrace (TextFilePath.mk (pkg.dir / "vandv_sqlite.h"))
    let t2 ← computeTrace (TextFilePath.mk (pkg.dir / "sqlite3" / "sqlite3.h"))
    pure (mixTrace t1 t2)
  let lean ← getLeanInstall
  let cc := match ← IO.getEnv "CC" with
    | some v => if v.isEmpty then "cc" else v
    | none => "cc"
  let weakArgs := #["-isystem", lean.includeDir.toString, "-isystem", (pkg.dir / "sqlite3").toString, "-I", pkg.dir.toString]
  let traceArgs := #[
    "-std=c11",
    "-O2",
    "-fPIC",
    "-ffunction-sections",
    "-fdata-sections",
    "-fno-asynchronous-unwind-tables",
    "-fno-unwind-tables",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wpedantic",
    "-Wformat=2",
    "-Wconversion",
    "-Wsign-conversion",
    "-Wshadow",
    "-Wundef",
    "-Wstrict-prototypes",
    "-fstack-protector-strong"
  ]
  buildO oFile srcJob weakArgs traceArgs cc hdrTrace

extern_lib libvandv_sqlite pkg := do
  let sqlObj ← sqlite3.o.fetch
  let wrapObj ← vandv_sqlite.o.fetch
  let name := nameToStaticLib "vandv_sqlite"
  buildStaticLib (pkg.staticLibDir / name) #[wrapObj, sqlObj]
