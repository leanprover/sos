/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Block-diagonal semidefinite programs in floating point.

The problem pair is

    (P)  maximise ⟨C, X⟩  subject to  ⟨Aₖ, X⟩ = aₖ  (k < m),  X ⪰ 0
    (D)  minimise a·y     subject to  Z = Σₖ yₖ Aₖ − C ⪰ 0

with all matrices symmetric and block diagonal. Internally there are
some dense blocks and one diagonal block: every block of size one, and
every block the caller declares diagonal, is merged into the diagonal
block, so scalar constraints cost one vector entry each.
-/
import SOS.Numeric.Dense

namespace SOS.Numeric

/-- A block as the caller describes it. -/
structure BlockShape where
  n : Nat
  /-- a diagonal block: only its diagonal is a variable -/
  diag : Bool := false
  deriving Inhabited, Repr, BEq

/-- Where a caller's block lives: a dense block, or a stretch of the
diagonal block starting at an offset. -/
inductive BlockLoc where
  | dense (b : Nat)
  | diag (offset : Nat)
  deriving Inhabited, Repr, BEq

/-- A value of the block-diagonal space: dense blocks and the diagonal. -/
structure BMat where
  dense : Array Mat
  diag : FloatArray
  deriving Inhabited

/-- The constraint matrices restricted to one dense block, grouped by
constraint. Each off-diagonal entry is listed in both triangles. -/
structure DenseCons where
  n : Nat
  row : Array Nat
  col : Array Nat
  val : FloatArray
  /-- `(k, start, stop)`: entries `start ..< stop` belong to constraint `k`;
  sorted by `k`, each `k` at most once -/
  ranges : Array (Nat × Nat × Nat)
  /-- the constraint of each entry -/
  con : Array Nat
  /-- `col * n + row` for each entry: the position of its transpose -/
  posT : Array Nat
  deriving Inhabited

/-- The constraint matrices restricted to the diagonal block. -/
structure DiagCons where
  /-- entries `(k, position, value)`, sorted by `k` -/
  ents : Array (Nat × Nat × Float)
  ranges : Array (Nat × Nat × Nat)
  /-- for each position, the entries (indices into `ents`) at it -/
  byPos : Array (Array Nat)
  deriving Inhabited

structure SDP where
  m : Nat
  a : FloatArray
  denseSizes : Array Nat
  diagSize : Nat
  C : BMat
  dcons : Array DenseCons
  gcons : DiagCons
  /-- location of each of the caller's blocks -/
  loc : Array BlockLoc
  deriving Inhabited

/-- An entry of problem data as the caller gives it: constraint
(`none` for `C`), caller block, row `i ≤` column `j`, value. The mirror
entry is implied. -/
abbrev SDPEntry := Option Nat × Nat × Nat × Nat × Float

namespace BMat

def zeroLike (denseSizes : Array Nat) (diagSize : Nat) : BMat :=
  ⟨denseSizes.map Mat.zero, vecReplicate diagSize fZero⟩

def scalarId (denseSizes : Array Nat) (diagSize : Nat) (s : Float) : BMat :=
  ⟨denseSizes.map (Mat.scalarId · s), vecReplicate diagSize s⟩

def zipDense (f : Mat → Mat → Mat) (g : FloatArray → FloatArray → FloatArray)
    (A B : BMat) : BMat :=
  ⟨(A.dense.zip B.dense).map (fun (x, y) => f x y), g A.diag B.diag⟩

/-- `A + alpha * B`. -/
def axpy (A : BMat) (alpha : Float) (B : BMat) : BMat :=
  zipDense (fun x y => x.axpyM alpha y) (fun x y => vecAxpy x alpha y) A B

def add (A B : BMat) : BMat := A.axpy fOne B
def sub (A B : BMat) : BMat := A.axpy (-fOne) B

def scale (alpha : Float) (A : BMat) : BMat :=
  ⟨A.dense.map (Mat.scale alpha), vecScale alpha A.diag⟩

/-- `A + s * I`. -/
def addDiag (A : BMat) (s : Float) : BMat :=
  ⟨A.dense.map (·.addDiag s), A.diag.data.map (· + s) |> FloatArray.mk⟩

def inner (A B : BMat) : Float :=
  (A.dense.zip B.dense).foldl (fun s (x, y) => s + x.inner y) fZero + vecDot A.diag B.diag

def normF (A : BMat) : Float := (A.inner A).sqrt

def trace (A : BMat) : Float :=
  A.dense.foldl (fun s x => s + x.trace) fZero + A.diag.data.foldl (· + ·) fZero

def dim (A : BMat) : Nat := A.dense.foldl (fun s x => s + x.n) 0 + A.diag.size

def finite (A : BMat) : Bool := A.dense.all Mat.finite && vecFinite A.diag

/-- Positive definite in every block. -/
def isPosDef (A : BMat) : Bool :=
  A.dense.all Mat.isPosDef && A.diag.data.all (· > fZero)

def symmetrize (A : BMat) : BMat := { A with dense := A.dense.map Mat.symmetrize }

/-- Largest `α` with `X + α dX` positive definite, given that `X` is, as
by `Mat.maxStep` (so `Mat.unblockedStep` if a full step is safe). -/
def maxStep (X dX : BMat) (bisections : Nat := Mat.stepBisections) : Float :=
  (X.dense.zip dX.dense).foldl (fun a (x, d) => min a (x.maxStep d bisections))
    (vecMaxStep X.diag dX.diag)

end BMat

namespace SDP

/-- The maximal runs of equal keys in a sorted array, as `(key, start, stop)`. -/
def keyRanges (keys : Array Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut r : Array (Nat × Nat × Nat) := #[]
  let mut s := 0
  for e in [0:keys.size] do
    if e + 1 == keys.size || keys[e + 1]! != keys[e]! then
      r := r.push (keys[e]!, s, e + 1)
      s := e + 1
  return r

/-- Assemble a problem from the caller's blocks and entries. -/
def build (shapes : Array BlockShape) (m : Nat) (a : FloatArray)
    (ents : Array SDPEntry) : SDP := Id.run do
  -- block locations
  let mut loc : Array BlockLoc := #[]
  let mut denseSizes : Array Nat := #[]
  let mut diagSize := 0
  for s in shapes do
    if s.diag || s.n == 1 then
      loc := loc.push (.diag diagSize)
      diagSize := diagSize + s.n
    else
      loc := loc.push (.dense denseSizes.size)
      denseSizes := denseSizes.push s.n
  let mut C := BMat.zeroLike denseSizes diagSize
  let mut dEnts : Array (Array (Nat × Nat × Nat × Float)) := denseSizes.map fun _ => #[]
  let mut gEnts : Array (Nat × Nat × Float) := #[]
  for (k?, b, i, j, v) in ents do
    if h : b < loc.size then
      match loc[b], k? with
      | .dense db, none =>
        let M := C.dense[db]!
        let M := M.set i j (M.get i j + v)
        let M := if i != j then M.set j i (M.get j i + v) else M
        C := { C with dense := C.dense.set! db M }
      | .dense db, some k =>
        let es := dEnts[db]!
        let es := es.push (k, i, j, v)
        let es := if i != j then es.push (k, j, i, v) else es
        dEnts := dEnts.set! db es
      | .diag off, none =>
        if i == j then
          C := { C with diag := C.diag.set! (off + i) (C.diag.get! (off + i) + v) }
      | .diag off, some k =>
        if i == j then gEnts := gEnts.push (k, off + i, v)
  let dcons := (denseSizes.zip dEnts).map fun (n, es) =>
    let es := es.qsort (fun x y => x.1 < y.1)
    { n := n, row := es.map (·.2.1), col := es.map (·.2.2.1),
      val := ⟨es.map (·.2.2.2)⟩, ranges := keyRanges (es.map (·.1)),
      con := es.map (·.1), posT := es.map (fun e => e.2.2.1 * n + e.2.1) : DenseCons }
  let gSorted := gEnts.qsort (fun x y => x.1 < y.1)
  let mut byPos : Array (Array Nat) := Array.replicate diagSize #[]
  for e in [0:gSorted.size] do
    byPos := byPos.modify gSorted[e]!.2.1 (·.push e)
  let gcons : DiagCons :=
    { ents := gSorted, ranges := keyRanges (gSorted.map (·.1)), byPos := byPos }
  return { m, a, denseSizes, diagSize, C, dcons, gcons, loc }

/-- `A(Y)ₖ = Σ_{entries (i,j,v) of Aₖ} v * Y[i,j]`. For symmetric `Aₖ` this is
`⟨Aₖ, Y⟩`, and also `⟨Aₖ, sym Y⟩` when `Y` is not symmetric. -/
def applyA (P : SDP) (Y : BMat) : FloatArray := Id.run do
  let mut r := vecReplicate P.m fZero
  for bi in [0:P.dcons.size] do
    let dc := P.dcons[bi]!
    let M := Y.dense[bi]!
    for (k, s, e) in dc.ranges do
      let mut acc := fZero
      for t in [s:e] do
        acc := acc + dc.val.get! t * M.data.get! (dc.row[t]! * M.n + dc.col[t]!)
      r := r.set! k (r.get! k + acc)
  for (k, p, v) in P.gcons.ents do
    r := r.set! k (r.get! k + v * Y.diag.get! p)
  return r

/-- `Σₖ yₖ Aₖ`. -/
def applyAt (P : SDP) (y : FloatArray) : BMat := Id.run do
  let mut out := BMat.zeroLike P.denseSizes P.diagSize
  let mut dense := out.dense
  for bi in [0:P.dcons.size] do
    let dc := P.dcons[bi]!
    let mut M := dense[bi]!
    dense := dense.set! bi default
    for (k, s, e) in dc.ranges do
      let yk := y.get! k
      if yk != fZero then
        for t in [s:e] do
          let p := dc.row[t]! * M.n + dc.col[t]!
          M := { M with data := M.data.set! p (M.data.get! p + yk * dc.val.get! t) }
    dense := dense.set! bi M
  let mut dg := out.diag
  for (k, p, v) in P.gcons.ents do
    dg := dg.set! p (dg.get! p + y.get! k * v)
  out := ⟨dense, dg⟩
  return out

/-- Entry `(i, j)` of the caller's block `b` of a block value. -/
def read (P : SDP) (X : BMat) (b i j : Nat) : Float :=
  match P.loc[b]! with
  | .dense db => (X.dense[db]!).get i j
  | .diag off => if i == j then X.diag.get! (off + i) else fZero

def totalDim (P : SDP) : Nat := P.denseSizes.foldl (· + ·) 0 + P.diagSize

/-- Frobenius norms of the constraint matrices. -/
def consNorms (P : SDP) : FloatArray := Id.run do
  let mut r := vecReplicate P.m fZero
  for dc in P.dcons do
    for (k, s, e) in dc.ranges do
      let mut acc := fZero
      for t in [s:e] do
        let v := dc.val.get! t
        acc := acc + v * v
      r := r.set! k (r.get! k + acc)
  for (k, _, v) in P.gcons.ents do
    r := r.set! k (r.get! k + v * v)
  return ⟨r.data.map Float.sqrt⟩

end SDP

end SOS.Numeric
