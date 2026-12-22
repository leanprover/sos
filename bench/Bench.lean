/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Benchmarks for the floating-point SDP solver.

    lake exe sos-bench kernels [n ...]   time the dense kernels
    lake exe sos-bench corpus DIR        solve every `.sdp` file in DIR with
                                         the pure-Lean solver and with CSDP
    lake exe sos-bench one FILE REPS     solve one problem repeatedly
-/
import SOS.Numeric.SDPText
import SOS.Numeric.IPM
import CSDP

open SOS.Numeric

def timeIt {α} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r := f ()
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1e6)

/-! ### Kernels -/

def randMat (n : Nat) (seed : Nat) : Mat := Id.run do
  let mut g := mkStdGen seed
  let mut d := FloatArray.emptyWithCapacity (n * n)
  for _ in [0:n * n] do
    let (v, g') := randNat g 0 1000000
    g := g'
    d := d.push (v.toFloat / 1000000 - 0.5)
  return ⟨n, d⟩

def kernels (sizes : List Nat) : IO Unit := do
  for n in sizes do
    let A := randMat n 1
    let S := (A.mulTSym A).addDiag n.toFloat   -- symmetric positive definite
    let (P, tm) ← timeIt fun _ => A.mulT A
    let (L, tc) ← timeIt fun _ => S.cholesky
    let (I, ti) ← timeIt fun _ => (L.map Mat.cholInverse)
    let fl := n.toFloat ^ 3
    IO.println s!"n={n}: mulT {tm} ms ({2 * fl / tm / 1e6} flop/ns), \
      cholesky {tc} ms ({fl / 3 / tc / 1e6} flop/ns), inverse {ti} ms \
      [check {P.data.get! 0 + (I.map (·.data.get! 0)).getD 0}]"

/-! ### Corpus -/

def toCSDP (d : SDPData) : CSDP.Problem :=
  { blockSizes := d.shapes.map fun s => if s.diag then -(Int32.ofNat s.n) else Int32.ofNat s.n
    b := d.a.data
    c := d.ents.filterMap fun (k?, b, i, j, v) =>
      if k?.isNone then
        some (CSDP.Triple.mk (b + 1).toUInt32 (i + 1).toUInt32 (j + 1).toUInt32 v)
      else none
    a := d.ents.filterMap fun (k?, b, i, j, v) => k?.map fun k =>
      CSDP.ConstraintTriple.mk (k + 1).toUInt32 (b + 1).toUInt32 (i + 1).toUInt32
        (j + 1).toUInt32 v }

def ourVerdict (r : IPMResult) : String :=
  match r.status with
  | .converged | .nearOptimal => "opt"
  | .stopped .dualRay => "pinf"
  | .stopped .primalRay => "dinf"
  | _ => "fail"

def csdpVerdict (ret : Nat) : String :=
  match ret with
  | 0 | 3 => "opt"
  | 1 => "pinf"
  | 2 => "dinf"
  | _ => "fail"

def corpus (dir : System.FilePath) : IO Unit := do
  let files ← dir.readDir
  let files := (files.map (·.path)).filter (·.extension == some "sdp") |>.qsort (·.toString < ·.toString)
  let mut agree := 0
  let mut tOurs := 0.0
  let mut tCsdp := 0.0
  let mut slower := 0
  let mut rows : Array String := #[]
  for f in files do
    let txt ← IO.FS.readFile f
    let d ← match SDPData.ofText txt with
      | .ok d => pure d
      | .error e => throw (IO.userError s!"{f}: {e}")
    let P := d.toSDP
    let cfg : IPMConfig := { watch := { dualRay := some 1e-8, primalRay := some 1e-8 } }
    let (r, t1) ← timeIt fun _ => solveSDP P cfg
    let (s, t2) ← timeIt fun _ => CSDP.solve (toCSDP d)
    let v1 := ourVerdict r
    let v2 := csdpVerdict s.ret
    if v1 == v2 then agree := agree + 1
    tOurs := tOurs + t1
    tCsdp := tCsdp + t2
    if t1 > t2 then slower := slower + 1
    let obj := if v1 == "opt" && v2 == "opt" then
      s!"{(r.dobj - s.dobj).abs / (1 + s.dobj.abs)}" else "-"
    rows := rows.push s!"{f.fileName.getD ""}\tm={d.m}\tdim={P.totalDim}\tours={v1}/{r.iters}it/{t1}ms\tcsdp={v2}({s.ret})/{t2}ms\tobjdiff={obj}"
  for r in rows do IO.println r
  IO.println s!"problems {files.size}, same verdict {agree}, ours {tOurs} ms, csdp {tCsdp} ms, ours slower on {slower}"

/-- Solve one problem `reps` times (for profiling). -/
def one (f : System.FilePath) (reps : Nat) : IO Unit := do
  let d ← IO.ofExcept (SDPData.ofText (← IO.FS.readFile f))
  let P := d.toSDP
  let mut tot := 0.0
  let mut last : IPMResult := default
  for i in [0:reps] do
    -- vary the configuration so that the solves are not shared
    let cfg : IPMConfig :=
      { watch := { dualRay := some 1e-8, primalRay := some (1e-8 + i.toFloat * 1e-30) } }
    let (r, t) ← timeIt fun _ => solveSDP P cfg
    tot := tot + t
    last := r
  IO.println s!"{ourVerdict last} {last.iters} iterations, {tot / reps.toFloat} ms per solve"

def main (args : List String) : IO Unit := do
  match args with
  | "kernels" :: ns => kernels (if ns.isEmpty then [50, 100, 200, 400] else ns.filterMap String.toNat?)
  | ["corpus", dir] => corpus dir
  | ["one", f, reps] => one f reps.toNat!
  | _ => IO.println "usage: sos-bench kernels [n ...] | corpus DIR"
