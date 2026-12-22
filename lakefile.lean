import Lake
open Lake DSL

package sos where
  version := v!"0.1.0"
  description := "A Lean 4 sum-of-squares tactic for nonlinear real arithmetic."
  keywords := #["math", "software-verification", "tactic", "real-arithmetic", "sos", "sdp"]
  license := "Apache-2.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

require HexMvPoly from git
  "https://github.com/leanprover/hex-mv-poly.git" @ "v0.16.0"

/-- The numerical layer: the interior-point solver and the matrix
inequalities built on it. It depends on nothing outside core, and is
precompiled so that the solver runs as native code inside the
elaborator. -/
lean_lib SOSNumeric where
  roots := #[`SOS.LMI]
  globs := #[.one `SOS.LMI, .submodules `SOS.Numeric, .one `SOS.LDL.Decompose]
  precompileModules := true

/-- Everything else: the search, the certificate checker and the Mathlib
front end. The modules are listed, since a root `SOS` would also claim
those of `SOSNumeric`. -/
@[default_target]
lean_lib SOS where
  roots := #[`SOS.Mathlib]
  globs := #[.one `SOS, .andSubmodules `SOS.Mathlib, .one `SOS.Engine, .one `SOS.Search, .submodules `SOS.Search,
    .one `SOS.Gram, .one `SOS.LDL, .one `SOS.Certificate, .one `SOS.Core, .one `SOS.EqElim,
    .one `SOS.Polynomial, .one `SOS.Raw, .one `SOS.RatSimplex,
    .one `SOS.Symmetry]

@[test_driver]
lean_lib SOSTest

/-- Solver benchmarks: `lake exe sos-bench`. -/
lean_exe «sos-bench» where
  root := `Bench
  srcDir := "bench"
