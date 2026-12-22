/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Linear matrix inequalities with rational data.

Every semidefinite question the search asks has the form: find rationals
`y` with

    G(y) = G₀ + Σₖ yₖ Gₖ  ⪰ 0   in every block.

`LMI.solve` answers it by a floating-point search followed by rounding
and an exact check, so its answers can be trusted only in one direction:
`found` comes with exact matrices and their LDLᵀ decompositions, while
`infeasible` is a numerical verdict (sound in practice, never used to
prove anything).

## Two presentations

The image of `y ↦ G(y)` is an affine space of block matrices. It can be
handed to the interior-point method either as it stands (*image form*:
the unknowns are `y`, the Schur complement is `m × m`) or as the set of
matrices satisfying its linear equations (*kernel form*: the unknowns are
the matrix entries, the Schur complement is `K × K` for `K` equations).
Certificate searches typically have many more parameters than equations,
and then the kernel form is far cheaper.

The kernel equations are computed exactly, by eliminating `y` from the
equations `X_p = c_p + Σ g_pk y_k` (one per matrix entry `p`): rows whose
pivot is a `yₖ` express `yₖ` in terms of `X`, and the remaining rows are
the equations. A matrix found in kernel form is therefore turned back
into parameters exactly as the elimination prescribes, and is rounded and
checked the same way as in image form.

## Where to look for a solution

Rounding a floating-point point to rationals works best when the point
lies well inside the cone: then every nearby rational point is also
feasible. When the feasible set has an interior the search therefore
looks for a point with a margin, `G(y) ⪰ δ I` with `δ > 0`; only when it
has no interior does it fall back to the minimum-trace point on the
boundary, whose structure (low rank, simple entries) tends to make it
round to an exact solution.

1. A minimum-trace solve with no margin, watched for two events: an
   iterate well inside the cone (which gives a margin directly), and an
   infeasibility ray (which shows that no solution of moderate size
   exists). Its answer is rounded if neither event occurs.
2. If that does not settle the question: phase 1 maximises `t` subject to
   `G(y) ⪰ t I`, `t ≤ 1` and (in image form) a box on `y`. Both this
   problem and its dual have interior points whatever the input, so the
   solver behaves well on it. `t* < 0`: infeasible; `t* > 0`: an interior
   with margin `t*`; otherwise only boundary solutions.
3. Phase 2 minimises the trace subject to `G(y) ⪰ (t*/2) I`, and its
   answer is rounded.

Answers are rounded at each denominator of a schedule in turn. A cheap
floating-point Cholesky test filters each candidate before the exact
LDLᵀ check.
-/
import SOS.Numeric.IPM
import SOS.Numeric.Round
import SOS.LDL

namespace SOS

open SOS.Numeric

/-! ### Sparse rational rows -/

/-- A sparse linear form: `(index, coefficient)` pairs sorted by index,
with no zero coefficients. -/
abbrev SpRow := Array (Nat × Rat)

namespace SpRow

/-- `r + c * s`. -/
def axpy (r : SpRow) (c : Rat) (s : SpRow) : SpRow := Id.run do
  if c == 0 then return r
  let mut out : SpRow := Array.emptyWithCapacity (r.size + s.size)
  let mut i := 0
  let mut j := 0
  while i < r.size || j < s.size do
    if j ≥ s.size || (i < r.size && r[i]!.1 < s[j]!.1) then
      out := out.push r[i]!
      i := i + 1
    else if i ≥ r.size || s[j]!.1 < r[i]!.1 then
      out := out.push (s[j]!.1, c * s[j]!.2)
      j := j + 1
    else
      let v := r[i]!.2 + c * s[j]!.2
      if v != 0 then out := out.push (r[i]!.1, v)
      i := i + 1
      j := j + 1
  return out

def scale (c : Rat) (r : SpRow) : SpRow := r.map fun (i, v) => (i, c * v)

/-- Sorted, merged and without zeros. -/
def normalize (r : Array (Nat × Rat)) : SpRow := Id.run do
  let r := r.qsort (fun a b => a.1 < b.1)
  let mut out : SpRow := #[]
  for (i, v) in r do
    if h : out.size > 0 then
      if out[out.size - 1].1 == i then
        let w := out[out.size - 1].2 + v
        out := out.pop
        if w != 0 then out := out.push (i, w)
        continue
    if v != 0 then out := out.push (i, v)
  return out

end SpRow

/-! ### The problem -/

/-- An entry `(k, block, i, j, v)` with `i ≤ j`: `k = 0` contributes `v` to
`G₀`, `k ≥ 1` contributes `v` to `G_k` (the coefficient of `y_{k-1}`).
Mirror entries are implied, and repeated positions add. -/
abbrev LMIEntry := Nat × Nat × Nat × Nat × Rat

structure LMI where
  /-- block sizes -/
  sizes : Array Nat
  /-- number of parameters -/
  m : Nat
  ents : Array LMIEntry
  deriving Inhabited, Repr

/-- Upper-triangle index of `(i, j)`, `i ≤ j`, in an `n × n` block (the
convention of `SOS.LDL`). -/
@[inline] def upperIndex (n i j : Nat) : Nat := LDL.upperIdx n i j

namespace LMI

/-- Offsets of each block in the concatenated upper-triangle storage. -/
def offsets (L : LMI) : Array Nat := Id.run do
  let mut off := #[]
  let mut s := 0
  for n in L.sizes do
    off := off.push s
    s := s + LDL.upperSize n
  return off

def numEntries (L : LMI) : Nat := L.sizes.foldl (fun s n => s + LDL.upperSize n) 0

/-- `G(y)`, exactly, per block in upper-triangle storage. -/
def eval (L : LMI) (y : Array Rat) : Array (Array Rat) := Id.run do
  let mut out := L.sizes.map fun n => Array.replicate (LDL.upperSize n) (0 : Rat)
  for (k, b, i, j, v) in L.ents do
    let c : Rat := if k == 0 then 1 else y[k - 1]!
    if c != 0 then
      let n := L.sizes[b]!
      out := out.modify b fun blk => blk.modify (upperIndex n i j) (· + c * v)
  return out

/-- Largest absolute entry of the data (`1` if all are zero). -/
def scaleFactor (L : LMI) : Rat :=
  let s := L.ents.foldl (fun s (_, _, _, _, v) => max s (if v < 0 then -v else v)) 0
  if s == 0 then 1 else s

/-- `G(y) / sc + shift I` in floating point, as dense matrices. -/
def evalFloat (L : LMI) (sc : Float) (y : FloatArray) (shift : Float) : Array Mat := Id.run do
  let mut out := L.sizes.map fun n => Mat.scalarId n shift
  for (k, b, i, j, v) in L.ents do
    let c : Float := if k == 0 then fOne else y.get! (k - 1)
    if c != fZero then
      let w := c * ratToFloat v / sc
      let M := out[b]!
      let M := M.set i j (M.get i j + w)
      let M := if i != j then M.set j i (M.get j i + w) else M
      out := out.set! b M
  return out

/-! ### The kernel presentation -/

/-- The kernel presentation of an `LMI`. Matrix entries are numbered by
their position in the concatenated upper-triangle storage. -/
structure Kernel where
  /-- equations `Σ β_p X_p = r` cutting out the image of `G` -/
  eqs : Array (SpRow × Rat)
  /-- `yₖ = Σ ρ_p X_p + r₀`, for each parameter (`#[]`, `0` for parameters
  that do not affect `G`) -/
  recover : Array (SpRow × Rat)
  deriving Inhabited

/-- Eliminate the parameters from `X_p = c_p + Σ g_pk yₖ`.

Unknowns are numbered `y₀ … y_{m-1}`, then `X_p` as `m + p`. The rows are
processed in order of their number of parameters (fewest first, which
keeps the elimination sparse: in a Gram problem most rows have one).
Each row is reduced by the pivots found so far; if a parameter remains it
becomes the row's pivot, otherwise the row is an equation on `X`. -/
def kernel (L : LMI) : Kernel := Id.run do
  let m := L.m
  let off := L.offsets
  let N := L.numEntries
  -- per entry: constant and parameter coefficients
  let mut cst : Array Rat := Array.replicate N 0
  let mut coef : Array (Array (Nat × Rat)) := Array.replicate N #[]
  for (k, b, i, j, v) in L.ents do
    let p := off[b]! + upperIndex L.sizes[b]! i j
    if k == 0 then cst := cst.modify p (· + v)
    else coef := coef.modify p (·.push (k - 1, v))
  -- rows `X_p − Σ g_pk yₖ = c_p`
  let mut rows : Array (SpRow × Rat) := Array.emptyWithCapacity N
  for p in [0:N] do
    let r := SpRow.normalize ((coef[p]!.map fun (k, v) => (k, -v)).push (m + p, 1))
    rows := rows.push (r, cst[p]!)
  let nParams (r : SpRow) : Nat := (r.filter (·.1 < m)).size
  let order := (Array.range N).qsort fun a b => nParams rows[a]!.1 < nParams rows[b]!.1
  -- pivot rows, normalised to coefficient 1 on their pivot
  let mut pivot : Array (Option (SpRow × Rat)) := Array.replicate m none
  let mut pivOrder : Array Nat := #[]
  let mut eqs : Array (SpRow × Rat) := #[]
  for idx in order do
    let (r0, c0) := rows[idx]!
    let mut r := r0
    let mut c := c0
    -- substitute pivoted parameters until none remain
    let mut changed := true
    while changed do
      changed := false
      for (k, a) in r do
        if k ≥ m then break
        if let some (pr, pc) := pivot[k]! then
          r := r.axpy (-a) pr
          c := c - a * pc
          changed := true
          break
    match r.find? (·.1 < m) with
    | some (k, a) =>
      pivot := pivot.set! k (some (r.scale (1 / a), c / a))
      pivOrder := pivOrder.push k
    | none =>
      if !r.isEmpty then
        eqs := eqs.push (r.map (fun (q, v) => (q - m, v)), c)
      -- an empty row with `c ≠ 0` cannot occur: each row has its own `X_p`
  -- back-substitute, latest pivot first: `yₖ = c − Σ (other terms)`
  let mut recover : Array (SpRow × Rat) := Array.replicate m (#[], 0)
  for kk in [0:pivOrder.size] do
    let k := pivOrder[pivOrder.size - 1 - kk]!
    let some (pr, pc) := pivot[k]! | continue
    let mut acc : SpRow := #[]
    let mut c := pc
    for (q, a) in pr do
      if q == k then continue
      if q < m then
        -- a later pivot (already recovered) or a free parameter (taken as 0)
        let (rr, rc) := recover[q]!
        acc := acc.axpy (-a) rr
        c := c - a * rc
      else
        acc := acc.axpy (-a) #[(q - m, 1)]
    recover := recover.set! k (acc, c)
  return { eqs, recover }

/-! ### Floating-point problems -/

/-- Unit vector in the direction of `v` (or `v` itself if it is zero). -/
private def normalizeVec (v : FloatArray) : FloatArray :=
  let n := vecNorm v
  if n > fZero then vecScale (fOne / n) v else v

/-- Image form, phase 2: minimise `tr G(y)` s.t. `G(y)/sc ⪰ δ I`. -/
def imageSDP (L : LMI) (sc δ : Float) : SDP := Id.run do
  let mut ents : Array SDPEntry := #[]
  let mut a := vecReplicate L.m fZero
  for (k, b, i, j, v) in L.ents do
    let w := ratToFloat v / sc
    if k == 0 then ents := ents.push (none, b, i, j, -w)
    else
      ents := ents.push (some (k - 1), b, i, j, w)
      if i == j then a := a.set! (k - 1) (a.get! (k - 1) + w)
  for b in [0:L.sizes.size] do
    for i in [0:L.sizes[b]!] do
      ents := ents.push (none, b, i, i, δ)
  return SDP.build (L.sizes.map ({ n := · })) L.m (normalizeVec a) ents

/-- Image form, phase 1: maximise `t` s.t. `G(y)/sc ⪰ t I`, `t ≤ 1`,
`|yₖ| ≤ box`. Parameter `m` is `t`; the diagonal block holds `1 − t` and
`box ± yₖ`. -/
def imagePhase1SDP (L : LMI) (sc box : Float) : SDP := Id.run do
  let m := L.m
  let nb := L.sizes.size
  let mut ents : Array SDPEntry := #[]
  for (k, b, i, j, v) in L.ents do
    let w := ratToFloat v / sc
    if k == 0 then ents := ents.push (none, b, i, j, -w)
    else ents := ents.push (some (k - 1), b, i, j, w)
  for b in [0:nb] do
    for i in [0:L.sizes[b]!] do
      ents := ents.push (some m, b, i, i, -fOne)
  -- diagonal block `nb`: position 0 is `1 − t`, then `box + yₖ`, `box − yₖ`
  ents := ents.push (some m, nb, 0, 0, -fOne)
  ents := ents.push (none, nb, 0, 0, -fOne)
  for k in [0:m] do
    ents := ents.push (some k, nb, 1 + 2 * k, 1 + 2 * k, fOne)
    ents := ents.push (none, nb, 1 + 2 * k, 1 + 2 * k, -box)
    ents := ents.push (some k, nb, 2 + 2 * k, 2 + 2 * k, -fOne)
    ents := ents.push (none, nb, 2 + 2 * k, 2 + 2 * k, -box)
  let a := (vecReplicate m fZero).push (-fOne)
  return SDP.build ((L.sizes.map ({ n := · })).push { n := 1 + 2 * m, diag := true }) (m + 1) a ents

/-- Position `p` of the concatenated storage as `(block, i, j)`. -/
def position (L : LMI) : Array (Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for b in [0:L.sizes.size] do
    let n := L.sizes[b]!
    for i in [0:n] do
      for j in [i:n] do
        out := out.push (b, i, j)
  return out

/-- The entries and right-hand side of kernel equation `e`, scaled to unit
largest coefficient: `⟨B, X⟩ = r` with `B` symmetric. Also returns `tr B`. -/
private def kernelRow (pos : Array (Nat × Nat × Nat)) (e : Nat) (row : SpRow)
    (r : Float) : Array SDPEntry × Float × Float := Id.run do
  let mx := row.foldl (fun s (_, v) => max s (ratToFloat v).abs) fZero
  let mx := if mx > fZero then mx else fOne
  let mut ents : Array SDPEntry := #[]
  let mut tr := fZero
  for (p, v) in row do
    let (b, i, j) := pos[p]!
    let w := ratToFloat v / mx
    if i == j then
      ents := ents.push (some e, b, i, i, w)
      tr := tr + w
    else
      ents := ents.push (some e, b, i, j, fHalf * w)
  return (ents, r / mx, tr)

/-- Kernel form, phase 2: minimise `tr X` s.t. `X ⪰ 0` satisfying the
equations of `G/sc − δ I`. -/
def kernelSDP (L : LMI) (K : Kernel) (sc δ : Float) : SDP := Id.run do
  let pos := L.position
  let mut ents : Array SDPEntry := #[]
  let mut a := FloatArray.emptyWithCapacity K.eqs.size
  for e in [0:K.eqs.size] do
    let (row, r) := K.eqs[e]!
    let (es, r', tr) := kernelRow pos e row (ratToFloat r / sc)
    ents := ents ++ es
    a := a.push (r' - δ * tr)
  for b in [0:L.sizes.size] do
    for i in [0:L.sizes[b]!] do
      ents := ents.push (none, b, i, i, -fOne)
  return SDP.build (L.sizes.map ({ n := · })) K.eqs.size a ents

/-- Kernel form, phase 1: with `G/sc = X + (1 − s) I`, minimise `s ≥ 0`
subject to `X ⪰ 0`; then `t = 1 − s`. -/
def kernelPhase1SDP (L : LMI) (K : Kernel) (sc : Float) : SDP := Id.run do
  let pos := L.position
  let nb := L.sizes.size
  let mut ents : Array SDPEntry := #[]
  let mut a := FloatArray.emptyWithCapacity K.eqs.size
  for e in [0:K.eqs.size] do
    let (row, r) := K.eqs[e]!
    let (es, r', tr) := kernelRow pos e row (ratToFloat r / sc)
    ents := ents ++ es
    ents := ents.push (some e, nb, 0, 0, -tr)
    a := a.push (r' - tr)
  ents := ents.push (none, nb, 0, 0, -fOne)
  return SDP.build ((L.sizes.map ({ n := · })).push { n := 1, diag := true }) K.eqs.size a ents

/-- Parameters from the matrix `sc (X + shift I)` of a kernel-form answer. -/
def recoverY (L : LMI) (K : Kernel) (P : SDP) (X : BMat) (sc shift : Float) :
    FloatArray := Id.run do
  let pos := L.position
  let entry (p : Nat) : Float :=
    let (b, i, j) := pos[p]!
    sc * (P.read X b i j + (if i == j then shift else fZero))
  let mut y := FloatArray.emptyWithCapacity L.m
  for (row, c) in K.recover do
    y := y.push (row.foldl (fun s (p, v) => s + ratToFloat v * entry p) (ratToFloat c))
  return y

/-! ### Rounding and the exact test -/

/-- An exact solution: parameters, the blocks of `G(y)` (upper-triangle
storage) and their LDLᵀ decompositions. -/
structure Solution where
  y : Array Rat
  blocks : Array (Array Rat)
  ldl : Array LDL.LDLT
  /-- the rounding denominator that worked -/
  denom : Nat
  deriving Inhabited

/-- Exact test of `G(y) ⪰ 0`. -/
def check (L : LMI) (y : Array Rat) (d : Nat := 1) : Option Solution := do
  let blocks := L.eval y
  let ldl ← (L.sizes.zip blocks).mapM fun (n, Q) => LDL.decompose? n Q
  return { y, blocks, ldl, denom := d }

def roundFilterShift : Float := 1e-7

/-- Round `y` at each denominator in turn and return the first candidate
that passes the exact test. -/
def round (L : LMI) (sc : Float) (dens : List Nat) (y : FloatArray) : Option Solution := Id.run do
  if !vecFinite y then return none
  let mut last : Array Rat := #[]
  for d in dens do
    let yr : Array Rat := y.data.map (roundAt d)
    if yr == last then continue
    last := yr
    -- cheap floating-point filter
    let yf : FloatArray := ⟨yr.map ratToFloat⟩
    if !(L.evalFloat sc yf roundFilterShift).all Mat.isPosDef then continue
    if let some s := L.check yr d then return some s
  return none

/-! ### The search -/

structure Config where
  /-- use the kernel form when it has fewer equations than parameters -/
  kernel : Bool := true
  /-- start with the watched minimum-trace solve -/
  onePhase : Bool := true
  /-- box on the parameters in image-form phase 1 (data scaled to unit size) -/
  box : Float := 1e4
  /-- infeasibility ray tolerance: rays exclude solutions of norm below its
  inverse (data scaled to unit size) -/
  rayTol : Float := 1e-6
  /-- smallest margin that counts as "well inside the cone" -/
  interiorMargin : Float := 0.25
  /-- rounding schedule -/
  denominators : List Nat := defaultDenominators
  maxIter : Nat := 100
  deriving Inhabited

/-- Wider bounds, for a second attempt on problems first judged infeasible
by a ray. -/
def Config.relaxed (c : Config) : Config :=
  { c with box := 1e8, rayTol := 1e-10 }

inductive Outcome where
  | found (s : Solution)
  /-- no solution; `bySize` if only solutions of large norm were excluded -/
  | infeasible (bySize : Bool)
  /-- the numerical solutions found did not round to exact ones -/
  | unrounded
  /-- the numerical solver did not converge -/
  | failed
  deriving Inhabited

def Outcome.describe : Outcome → String
  | .found _ => "found"
  | .infeasible false => "the matrix inequality has no solution"
  | .infeasible true => "the matrix inequality has no solution of moderate size"
  | .unrounded => "a numerical solution did not round to an exact one"
  | .failed => "the numerical solver did not converge"

/-- Gershgorin bound on the largest eigenvalue magnitude of `G₀ / sc`. -/
private def g0Bound (L : LMI) (sc : Float) : Float := Id.run do
  let mut rows : Array FloatArray := L.sizes.map (vecReplicate · fZero)
  for (k, b, i, j, v) in L.ents do
    if k == 0 then
      let w := (ratToFloat v / sc).abs
      rows := rows.modify b fun r => r.set! i (r.get! i + w)
      if i != j then rows := rows.modify b fun r => r.set! j (r.get! j + w)
  return rows.foldl (fun s r => max s (vecMaxAbs r)) fZero

def phase1Infeasible : Float := 1e-4
def phase1Tol : Float := 1e-8
def phase1InfeasTol : Float := 1e-6
def phase1ErrFactor : Float := 20
def roundGate : Float := 1e-3
def fQuarter : Float := 0.25
def fThreeQuarters : Float := 0.75

/-- Decide `G(y) ⪰ 0` for some rational `y`. -/
def solve (L : LMI) (cfg : Config := {}) : Outcome := Id.run do
  if L.m == 0 then
    match L.check #[] with
    | some s => return .found s
    | none => return .infeasible false
  let scR := L.scaleFactor
  let sc := ratToFloat scR
  let dens := cfg.denominators
  let K? : Option Kernel :=
    if cfg.kernel then
      let K := L.kernel
      if K.eqs.size < L.m then some K else none
    else none
  let ipm (watch : Watch) (y0 : Option FloatArray := none) (tol := ipmTol) : IPMConfig :=
    { maxIter := cfg.maxIter, watch, y0, tol }
  -- phase 2 with margin δ: the IPM result and the parameters it gives
  let phase2 (δ : Float) (watch : Watch) (y0 : Option FloatArray) : IPMResult × FloatArray :=
    match K? with
    | some K =>
      let P := kernelSDP L K sc δ
      let r := solveSDP P (ipm watch)
      (r, recoverY L K P r.X sc δ)
    | none =>
      let r := solveSDP (imageSDP L sc δ) (ipm watch y0)
      (r, r.y)
  let watch0 : Watch :=
    match K? with
    | some _ => { dualRay := some cfg.rayTol, primalInterior := some cfg.interiorMargin }
    | none => { primalRay := some cfg.rayTol, dualInterior := some cfg.interiorMargin }
  let mut r0? : Option (IPMResult × FloatArray) := none
  if cfg.onePhase then
    let (r0, y0) := phase2 fZero watch0 none
    match r0.status with
    | .stopped .dualRay | .stopped .primalRay => return .infeasible true
    | .stopped (.primalInterior τ) | .stopped (.dualInterior τ) =>
      let (r1, y1) := phase2 (fHalf * τ) {} (some y0)
      if let some s := round L sc dens y1 then return .found s
      if let some s := round L sc dens y0 then return .found s
      let _ := r1
    | _ =>
      if r0.err < roundGate then
        if let some s := round L sc dens y0 then return .found s
    r0? := some (r0, y0)
  -- phase 1
  let (r1, t, y1) : IPMResult × Float × FloatArray :=
    match K? with
    | some K =>
      let P := kernelPhase1SDP L K sc
      let w : Watch := { primalObjAbove := some (-fThreeQuarters),
                         dualObjBelow := some (-fOne - phase1Infeasible) }
      let r := solveSDP P (ipm w (tol := phase1Tol))
      -- the slack is the last block (`1 × 1` blocks share the diagonal storage)
      let s := P.read r.X L.sizes.size 0 0
      let t := fOne - s
      (r, t, recoverY L K P r.X sc t)
    | none =>
      let P := imagePhase1SDP L sc cfg.box
      let t0 := -(g0Bound L sc + fOne)
      let start := (vecReplicate L.m fZero).push t0
      let w : Watch := { dualObjBelow := some (-fQuarter),
                         primalObjAbove := some phase1Infeasible }
      let r := solveSDP P (ipm w (some start) (tol := phase1Tol))
      (r, r.y.get! L.m, ⟨r.y.data.extract 0 L.m⟩)
  let interiorStop : Bool :=
    match r1.status with
    | .stopped .primalObjAbove => K?.isSome
    | .stopped .dualObjBelow => K?.isNone
    | _ => false
  let infeasStop : Bool :=
    match r1.status with
    | .stopped .primalObjAbove => K?.isNone
    | .stopped .dualObjBelow => K?.isSome
    | _ => false
  -- image form bounds `y` by a box, so its verdicts hold only up to size
  if infeasStop then return .infeasible K?.isNone
  let u := max phase1InfeasTol (phase1ErrFactor * r1.err)
  let failed := match r1.status with | .failed => true | _ => false
  if !interiorStop && t < -u then return .infeasible K?.isNone
  if failed && !interiorStop && u ≥ roundGate then return .failed
  let interior := interiorStop || t > u
  -- phase 2
  let (r2, y2) :=
    if interior then phase2 (fHalf * t) {} (some y1)
    else match r0? with
      | some r => r
      | none => phase2 fZero {} none
  if let some s := round L sc dens y2 then return .found s
  if let some s := round L sc dens y1 then return .found s
  match r2.status with
  | .failed => return .failed
  | _ => return .unrounded

end LMI

end SOS
