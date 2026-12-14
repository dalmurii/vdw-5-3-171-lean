import Lake
open Lake DSL

package w53 where
  fixedToolchain := true
  moreLeanArgs := #["-DwarningAsError=true"]

/- The source runner compiles a named subset of modules with its own flags. Keep
   those modules out of Lake's ordinary module graph. Each target validates its
   own inputs and generated files, then contributes a digest to the Lake trace. -/
private def buildSourceProof (pkg : Package) (stage : String) : JobM Unit := do
  unless ((← IO.getEnv "LEAN_PATH").getD "").isEmpty do
    error "Unset external LEAN_PATH before building."
  let python := (← IO.getEnv "W53_PYTHON").getD
    (if System.Platform.isWindows then "python" else "python3")
  let bin := (← getLeanSysroot) / "bin"
  proc {cmd := python, cwd := some pkg.dir,
        args := #["-I", "-B", "-X", "utf8", "scripts/native.py", stage, bin.toString]}
  addPureTrace (← IO.FS.readFile (pkg.leanLibDir / s!"{stage}.sha256")) stage

target prepared pkg : Unit := Job.async do
  buildSourceProof pkg "prepared"

target complete pkg : Unit := do
  (← prepared.fetch).mapM fun _ => buildSourceProof pkg "complete"

lean_lib CoreProof where
  roots := #[`VanDerWaerden.Definitions, `VanDerWaerden.LowerBound,
    `VanDerWaerden.Conditional, `VanDerWaerden.Reference]
  needs := #[prepared]

@[default_target]
lean_lib VanDerWaerden where
  roots := #[`VanDerWaerden.UpperBound, `VanDerWaerden.Main]
  needs := #[complete]

lean_lib ProofAudit where
  roots := #[`VanDerWaerden.Audit]
  needs := #[complete]
