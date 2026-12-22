import Lake
open Lake DSL

package sos where
  version := v!"0.1.0"
  description := "A Lean 4 sum-of-squares tactic for nonlinear real arithmetic."
  keywords := #["math", "software-verification", "tactic", "real-arithmetic", "sos", "sdp"]
  license := "Apache-2.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

require CSDP from git
  "https://github.com/leanprover/csdp-ffi" @
    "d2aeceae58075f02b03ab34c9d6466e01f4a951a"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

require HexMvPoly from git
  "https://github.com/leanprover/hex-mv-poly.git" @ "v0.16.0"

-- We don't set `precompileModules := true` on SOS itself: the FFI
-- (`@[extern]` declarations) lives in `CSDP.Basic`, which has
-- `precompileModules := true` upstream. Setting it here too triggers a
-- runtime-linker failure on Linux during sos's own dynlib loading
-- (libLake_shared.so isn't on LD_LIBRARY_PATH at compile time).
@[default_target]
lean_lib SOS

@[test_driver]
lean_lib SOSTest

/-- Solver benchmarks: `lake exe sos-bench`. -/
lean_exe «sos-bench» where
  root := `Bench
  srcDir := "bench"
