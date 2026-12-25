import Lake
open Lake DSL

package vandv_ffi where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩
  ]

lean_lib VandVFFI where
  roots := #[`VandVFFI.Posix]

target vandv_posix.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "vandv_posix.o"
  let srcJob ← inputTextFile <| pkg.dir / "vandv_posix.c"
  let hdrTrace := computeTrace (TextFilePath.mk (pkg.dir / "vandv_posix.h"))
  let lean ← getLeanInstall
  let cc := match ← IO.getEnv "CC" with
    | some v => if v.isEmpty then "cc" else v
    | none => "cc"
  let weakArgs := #["-isystem", lean.includeDir.toString, "-I", pkg.dir.toString]
  let traceArgs := #["-std=c11", "-O2", "-fPIC", "-Wall", "-Wextra", "-Werror", "-Wpedantic", "-fstack-protector-strong"]
  buildO oFile srcJob weakArgs traceArgs cc hdrTrace

extern_lib libvandv_posix pkg := do
  let obj ← vandv_posix.o.fetch
  let name := nameToStaticLib "vandv_posix"
  buildStaticLib (pkg.staticLibDir / name) #[obj]
