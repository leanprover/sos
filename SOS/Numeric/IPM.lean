/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A primal-dual interior-point method for `SOS.Numeric.SDP`.

Each iteration solves the Newton system for the perturbed optimality
conditions `A(X) = a`, `Σ yₖ Aₖ − Z = C`, `X Z = μ I` with the HKM
(Helmberg–Kojima–Monteiro) linearisation: writing `F = Σ yₖ Aₖ − C − Z`
for the dual residual,

    M dy = μ A(Z⁻¹) − a − A(X F Z⁻¹) − A(R),     M[k,l] = ⟨Aₖ, X Aₗ Z⁻¹⟩
    dZ   = Σ dyₖ Aₖ + F
    dX   = sym (μ Z⁻¹ − X − X dZ Z⁻¹ − R)

where `R` is zero for the predictor and the second-order term
`dXₐ dZₐ Z⁻¹` for the corrector, and the centring target `μ` is chosen
by Mehrotra's rule. Primal and dual steps are taken separately, each the
largest that keeps its matrix positive definite (found by bisection on
Cholesky factorisations), shortened by a fixed fraction.

The solver keeps the iterate with the smallest error and returns it if
it cannot reach the tolerance. It can also stop early when the caller
asks it to watch for one of a few events (see `Watch`): these decide the
questions the callers actually ask (is there a feasible point? is there
one with a margin?) long before full convergence.

Nothing returned is trusted by the search: every answer is rounded and
checked exactly.
-/
import SOS.Numeric.SDP

namespace SOS.Numeric

/-! ### Constants -/

def ipmTol : Float := 1e-9
def ipmStepFrac : Float := 0.95
def ipmMinStep : Float := 1e-10
def ipmNearOptimal : Float := 1e-5
/-- Below this error, stop once five iterations fail to halve it. -/
def ipmSlowProgress : Float := 1e-6
def ipmRegStart : Float := 1e-14
def ipmRegGrowth : Float := 100
def ipmRegTiny : Float := 1e-300
def ipmInitScale : Float := 10
def ipmDualFeasTol : Float := 1e-10
def ipmPrimalFeasTol : Float := 1e-7
def ipmInteriorFeasTol : Float := 1e-6
def ipmThree : Float := 3
def predictorBisections : Nat := 3
def ipmShortStep : Float := 0.1
def ipmRecenter : Float := 0.5
/-- A ray's objective must be at least this fraction of the product of
norms that bounds it, so that rounding noise near an optimum of `0` is
not taken for a ray. -/
def ipmRayCos : Float := 1e-6
def ipmFour : Float := 4

/-! ### Options and results -/

/-- Events the solver can stop on. Each is `none`/`false` when not watched. -/
structure Watch where
  /-- stop when a dual feasible `y` has `a·y < s`: the optimum is below `s` -/
  dualObjBelow : Option Float := none
  /-- stop when a primal (nearly) feasible `X` has `⟨C,X⟩ > s`: the optimum
  is above `s` -/
  primalObjAbove : Option Float := none
  /-- stop on `y` with `a·y < 0` and `‖Σ yₖ Aₖ − Z‖ ≤ ε (−a·y)`: then every
  `X ⪰ 0` with `A(X) = a` has `‖X‖ ≥ 1/ε` -/
  dualRay : Option Float := none
  /-- stop on `X` with `⟨C,X⟩ > 0` and `‖A(X)‖ ≤ ε ⟨C,X⟩`: then every
  dual feasible `y` has `‖y‖ ≥ 1/ε` -/
  primalRay : Option Float := none
  /-- stop when `X` is (nearly) primal feasible and `X ⪰ τ I`, for the
  given `τ` or twice or four times it -/
  primalInterior : Option Float := none
  /-- stop when `Σ yₖ Aₖ − C ⪰ τ I`, for the given `τ` or twice or four
  times it -/
  dualInterior : Option Float := none
  deriving Inhabited

inductive Event where
  | dualObjBelow
  | primalObjAbove
  | dualRay
  | primalRay
  | primalInterior (margin : Float)
  | dualInterior (margin : Float)
  deriving Inhabited, Repr

inductive IPMStatus where
  /-- converged to the tolerance -/
  | converged
  /-- stopped without converging, but the best iterate is accurate to
  `ipmNearOptimal` -/
  | nearOptimal
  /-- no usable answer; the best iterate is returned anyway -/
  | failed
  /-- a watched event occurred -/
  | stopped (e : Event)
  deriving Inhabited, Repr

structure IPMConfig where
  maxIter : Nat := 100
  tol : Float := ipmTol
  watch : Watch := {}
  /-- a dual starting point `y`; used if `Σ yₖ Aₖ − C` is positive definite -/
  y0 : Option FloatArray := none
  /-- scale of the initial `X = x0 * I`, overriding the default -/
  x0 : Option Float := none
  deriving Inhabited

structure IPMResult where
  status : IPMStatus
  y : FloatArray
  X : BMat
  Z : BMat
  pobj : Float
  dobj : Float
  /-- error of the returned iterate: the largest of the relative primal and
  dual infeasibilities and the relative gap -/
  err : Float
  iters : Nat
  deriving Inhabited

/-! ### Block helpers -/

namespace BMat

/-- Inverse of a positive definite block value, or `none`. -/
def inverse? (Z : BMat) : Option BMat := do
  let dense ← Z.dense.mapM fun M => (Mat.cholesky M).map Mat.cholInverse
  if Z.diag.data.all (· > fZero) then
    return ⟨dense, ⟨Z.diag.data.map (fOne / ·)⟩⟩
  else none

/-- `A * B * C` for symmetric `B` and `C`, blockwise (dense blocks: two
products; the diagonal: elementwise). The result need not be symmetric. -/
def mul3 (A B C : BMat) : BMat :=
  ⟨((A.dense.zip B.dense).zip C.dense).map fun ((a, b), c) => (a.mulT b).mulT c,
   ⟨(A.diag.data.zip (B.diag.data.zip C.diag.data)).map fun (a, b, c) => a * b * c⟩⟩

/-- The largest `τ` among `τ₀, 2τ₀, 4τ₀` with `A − τ I` positive definite. -/
def interiorMargin? (A : BMat) (τ0 : Float) : Option Float :=
  [ipmFour * τ0, fTwo * τ0, τ0].find? fun τ => (A.addDiag (-τ)).isPosDef

end BMat

/-! ### The Schur complement -/

/-- `M[k,l] = ⟨Aₖ, X Aₗ Z⁻¹⟩`, summed over blocks. For each constraint `k`
of a dense block, form `W = Z⁻¹ Aₖ X` and read off
`M[k,l] = Σ_{(p,q,v) ∈ Aₗ} v W[q,p]`. -/
def schur (P : SDP) (X Zinv : BMat) : Mat := Id.run do
  let m := P.m
  let mut M := vecReplicate (m * m) fZero
  for bi in [0:P.dcons.size] do
    let dc := P.dcons[bi]!
    let n := dc.n
    let Xb := X.dense[bi]!
    let Zb := Zinv.dense[bi]!
    let mut W := vecReplicate (n * n) fZero
    for ri in [0:dc.ranges.size] do
      let (k, s, e) := dc.ranges[ri]!
      let nk := e - s
      -- W := Z⁻¹ Aₖ X
      if nk > 2 * n then
        let mut Ak := Mat.zero n
        for t in [s:e] do
          Ak := Ak.set dc.row[t]! dc.col[t]! (Ak.get dc.row[t]! dc.col[t]! + dc.val.get! t)
        W := (Zb.mulT (Xb.mulT Ak)).data
      else
        for q in [0:n * n] do W := W.set! q fZero
        for t in [s:e] do
          let r := dc.row[t]!
          let c := dc.col[t]!
          let v := dc.val.get! t
          for row in [0:n] do
            let coef := v * Zb.data.get! (r * n + row)
            if coef != fZero then
              W := axpy coef Xb.data (c * n) W (row * n) n
      -- M[k,l] += Σ_{(p,q,v) ∈ Aₗ} v W[q,p], for l ≥ k: the entries from `s` on
      M := gatherScatter dc.val dc.con dc.posT W s dc.con.size M (k * m)
  -- diagonal block
  let gc := P.gcons
  for pos in [0:gc.byPos.size] do
    let es := gc.byPos[pos]!
    if es.isEmpty then continue
    let w := X.diag.get! pos * Zinv.diag.get! pos
    for i1 in [0:es.size] do
      let (k1, _, v1) := gc.ents[es[i1]!]!
      for i2 in [i1:es.size] do
        let (k2, _, v2) := gc.ents[es[i2]!]!
        let c := if i1 != i2 && k1 == k2 then fTwo else fOne
        let (lo, hi) := if k1 ≤ k2 then (k1, k2) else (k2, k1)
        let p := lo * m + hi
        M := M.set! p (M.get! p + c * v1 * v2 * w)
  -- mirror the upper triangle
  for k in [0:m] do
    for l in [k+1:m] do
      M := M.set! (l * m + k) (M.get! (k * m + l))
  return ⟨m, M⟩

/-- Cholesky factor of the Schur complement, regularising its diagonal if
needed. -/
def factorSchur (M : Mat) : Option Mat := Id.run do
  -- A constraint with no entries leaves a zero row and column; decouple it.
  let mut M := M
  for i in [0:M.n] do
    if M.get i i == fZero then M := M.set i i fOne
  if let some L := M.cholesky then return some L
  let mut reg := ipmRegStart
  for _ in [0:8] do
    let mut d := M.data
    for i in [0:M.n] do
      let p := i * M.n + i
      d := d.set! p (d.get! p * (fOne + reg) + ipmRegTiny)
    if let some L := Mat.cholesky ⟨M.n, d⟩ then return some L
    reg := reg * ipmRegGrowth
  return none

/-! ### Initial point -/

def initialPoint (P : SDP) (cfg : IPMConfig) : FloatArray × BMat × BMat := Id.run do
  let N := (P.totalDim.max 1).toFloat
  let sq := N.sqrt
  let norms := P.consNorms
  let normC := P.C.normF
  let mut xi := ipmInitScale
  let mut eta := max ipmInitScale sq
  for k in [0:P.m] do
    let r := sq * (fOne + (P.a.get! k).abs) / (fOne + norms.get! k)
    if r > xi then xi := r
    let s := (fOne + norms.get! k) / sq
    if s > eta then eta := s
  if (fOne + normC) / sq > eta then eta := (fOne + normC) / sq
  let X := BMat.scalarId P.denseSizes P.diagSize (cfg.x0.getD xi)
  -- a warm dual start, if strictly feasible
  if let some y := cfg.y0 then
    let Z := (P.applyAt y).sub P.C
    if Z.isPosDef then return (y, X, Z)
  return (vecReplicate P.m fZero, X, BMat.scalarId P.denseSizes P.diagSize eta)

/-! ### The iteration -/

/-- Newton direction for centring target `smu` and second-order term `R`. -/
private def direction (P : SDP) (L : Mat) (X Zinv F : BMat) (AZinv AXFZ : FloatArray)
    (smu : Float) (R : Option BMat) : FloatArray × BMat × BMat := Id.run do
  let AR := R.map P.applyA
  let mut rhs := vecReplicate P.m fZero
  for k in [0:P.m] do
    let r := smu * AZinv.get! k - P.a.get! k - AXFZ.get! k - (AR.map (·.get! k)).getD fZero
    rhs := rhs.set! k r
  let dy := Mat.cholSolve L rhs
  let dZ := (P.applyAt dy).add F
  let mut dX := (Zinv.scale smu).sub X |>.sub (BMat.mul3 X dZ Zinv)
  if let some R := R then dX := dX.sub R
  return (dy, dX.symmetrize, dZ)

/-- Run the interior-point method from the default (or warm) starting point. -/
def solveSDP (P : SDP) (cfg : IPMConfig := {}) : IPMResult := Id.run do
  let N := (P.totalDim.max 1).toFloat
  let (y0, X0, Z0) := initialPoint P cfg
  let mut y := y0
  let mut X := X0
  let mut Z := Z0
  let normA := vecNorm P.a
  let normC := P.C.normF
  let mut best : IPMResult :=
    { status := .failed, y, X, Z, pobj := fZero, dobj := fZero, err := Float.inf, iters := 0 }
  let mut bestIt := 0
  let mut errHist : Array Float := #[]
  let mut lastStep := fOne
  let w := cfg.watch
  for it in [0:cfg.maxIter] do
    let some Zinv := Z.inverse? | break
    let S := (P.applyAt y).sub P.C          -- Σ yₖ Aₖ − C
    let F := S.sub Z                        -- dual residual
    let AX := P.applyA X
    let rp := vecAxpy P.a (-fOne) AX        -- a − A(X)
    let pobj := P.C.inner X
    let dobj := vecDot P.a y
    let gap := X.inner Z
    let mu := gap / N
    let pinf := vecNorm rp / (fOne + normA)
    let dinf := F.normF / (fOne + normC)
    let rgap := gap.abs / (fOne + pobj.abs + dobj.abs)
    let err := max pinf (max dinf rgap)
    if !err.isFinite then break
    let here : IPMResult :=
      { status := .failed, y, X, Z, pobj, dobj, err, iters := it }
    if err < best.err then
      best := here
      bestIt := it
    errHist := errHist.push err
    -- watched events
    let stop (e : Event) : IPMResult := { here with status := .stopped e }
    if let some s := w.dualObjBelow then
      if dinf < ipmDualFeasTol && dobj < s then return stop .dualObjBelow
    if let some s := w.primalObjAbove then
      if pinf < ipmPrimalFeasTol && pobj - vecNorm rp * (fOne + vecNorm y) > s then
        return stop .primalObjAbove
    if let some eps := w.dualRay then
      if -dobj > ipmRayCos * normA * vecNorm y &&
          ((P.applyAt y).sub Z).normF ≤ eps * (-dobj) then
        return stop .dualRay
    if let some eps := w.primalRay then
      if pobj > ipmRayCos * normC * X.normF && vecNorm AX ≤ eps * pobj then
        return stop .primalRay
    if let some τ := w.primalInterior then
      if pinf < ipmInteriorFeasTol then
        if let some t := X.interiorMargin? τ then return stop (.primalInterior t)
    if let some τ := w.dualInterior then
      if let some t := S.interiorMargin? τ then return stop (.dualInterior t)
    if err < cfg.tol then return { here with status := .converged }
    -- stalls
    if it > bestIt + 15 then break
    if it ≥ 5 && best.err < ipmSlowProgress && err > fHalf * errHist[it - 5]! then break
    if best.err < ipmNearOptimal && (it > bestIt + 4 || err > ipmInitScale * best.err) then break
    -- Newton system
    let some L := factorSchur (schur P X Zinv) | break
    let AZinv := P.applyA Zinv
    let AXFZ := P.applyA (BMat.mul3 X F Zinv)
    -- predictor
    let (_, dXa, dZa) := direction P L X Zinv F AZinv AXFZ fZero none
    -- the predictor's steps only estimate the achievable centring
    let ap := min fOne (X.maxStep dXa predictorBisections)
    let ad := min fOne (Z.maxStep dZa predictorBisections)
    let muAff := (X.axpy ap dXa).inner (Z.axpy ad dZa) / N
    let ratio := if mu > fZero then max fZero (min fOne (muAff / mu)) else fZero
    -- after a short step, centre harder to regain room to move
    let sigma := if lastStep < ipmShortStep then max ipmRecenter (ratio * ratio * ratio)
      else ratio * ratio * ratio
    -- corrector
    let R := BMat.mul3 dXa dZa Zinv
    let (dy, dX, dZ) := direction P L X Zinv F AZinv AXFZ (sigma * mu) (some R)
    let apMax := X.maxStep dX
    let adMax := Z.maxStep dZ
    let ap := min fOne (ipmStepFrac * apMax)
    let ad := min fOne (ipmStepFrac * adMax)
    if max ap ad < ipmMinStep then break
    lastStep := min ap ad
    X := X.axpy ap dX
    y := vecAxpy y ad dy
    Z := Z.axpy ad dZ
  if best.err < cfg.tol then return { best with status := .converged }
  if best.err < ipmNearOptimal then return { best with status := .nearOptimal }
  return best

end SOS.Numeric
