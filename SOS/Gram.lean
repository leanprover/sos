/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

From a certificate shape to a linear matrix inequality, and back.

A certificate shape fixes, for the identity

    target = Σ_b σ_b · g_b + Σ_e q_e · p_e        (+ λ, for a strict goal)

the multiplier `g_b` and the monomial basis `z_b` of each sum of squares
`σ_b = z_bᵀ Q_b z_b`, and the monomial basis of each cofactor `q_e`. The
unknowns are the upper-triangle entries of the Gram matrices `Q_b` and
the coefficients of the `q_e`; comparing coefficients gives one linear
equation per monomial.

`GramProblem.equations` writes these equations sparsely (each product
`z_i z_j g_b` is formed monomial by monomial) and eliminates exactly.
The cofactor coefficients are numbered first and each row pivots on its
lowest-numbered unknown, so after elimination every Gram entry is an
affine function of the free Gram entries alone: these are the parameters
`y` of an `LMI` `G(y) ⪰ 0`. Each cofactor coefficient is an affine
function of `y` and of free cofactor coefficients, which are set to zero.

`GramProblem.solve` hands the `LMI` to `LMI.solve`, and turns an exact
solution back into a `Certificate`: each `σ_b` from the LDLᵀ
decomposition of its Gram block, each `q_e` from the elimination.

A strict goal `target > 0` adds a slack `λ`, an extra `1 × 1` block with
multiplier `1`: an answer with `λ > 0` certifies `target − λ ≥ 0`.
-/
import SOS.LMI
import SOS.Certificate
import SOS.Symmetry
import SOS.LDL

namespace SOS

open CPoly

/-! ### Certificate shapes -/

/-- A sum-of-squares multiplier: the subset `idxs` of inequality
hypotheses whose product `multiplier` it multiplies (`[]`, multiplier
`1`, for `σ₀`), and its monomial basis. -/
structure BlockSpec (n : Nat) where
  idxs : List Nat := []
  basis : Array (CMvMonomial n)
  multiplier : CMvPolynomial n Rat

instance {n : Nat} : Inhabited (BlockSpec n) where
  default := { idxs := [], basis := #[], multiplier := CMvPolynomial.C 0 }

namespace BlockSpec
@[inline] def size {n : Nat} (b : BlockSpec n) : Nat := b.basis.size
end BlockSpec

/-- A cofactor of the equality hypothesis `eqPoly`, with its monomial
basis. -/
structure EqCofactorSpec (n : Nat) where
  basis  : Array (CMvMonomial n)
  eqPoly : CMvPolynomial n Rat

instance {n : Nat} : Inhabited (EqCofactorSpec n) where
  default := { basis := #[], eqPoly := CMvPolynomial.C 0 }

namespace EqCofactorSpec
@[inline] def size {n : Nat} (e : EqCofactorSpec n) : Nat := e.basis.size
end EqCofactorSpec

/-! ### The problem -/

structure GramProblem (n : Nat) where
  target : CMvPolynomial n Rat
  blocks : Array (BlockSpec n)
  eqSpecs : Array (EqCofactorSpec n) := #[]
  /-- add a slack `λ ≥ 0`: certify `target − λ` -/
  slack : Bool := false
  /-- symmetries of the problem: a permutation `π` of the variables and
  the permutation of `blocks` it induces (`π` maps the multiplier of
  block `b` to that of block `σ[b]`). Each gives the equalities
  `Q_b[i, j] = Q_{σ b}[π̂ i, π̂ j]` between Gram entries. -/
  symmetries : Array (Array Nat × Array Nat) := #[]

/-- What `GramProblem.solve` found. -/
inductive GramOutcome (n : Nat) where
  /-- a certificate, checked, and the slack (`0` without one) -/
  | found (cert : Certificate n) (slack : Rat)
  /-- the coefficient equations have no solution -/
  | noLinearSolution
  /-- the matrix inequality failed -/
  | lmi (o : LMI.Outcome)

def GramOutcome.describe {n : Nat} : GramOutcome n → String
  | .found .. => "found"
  | .noLinearSolution => "the coefficient equations have no solution"
  | .lmi o => o.describe

namespace GramProblem

variable {n : Nat}

/-- The blocks, with the slack block appended if there is one. -/
def allBlocks (G : GramProblem n) : Array (BlockSpec n) :=
  if G.slack then
    G.blocks.push { idxs := [], basis := #[Hex.Mono.zero], multiplier := CMvPolynomial.C 1 }
  else G.blocks

/-- Number of cofactor unknowns. -/
def numCof (G : GramProblem n) : Nat := G.eqSpecs.foldl (· + ·.size) 0

/-- Offset of each block's Gram unknowns, after the cofactors. -/
def gramOffsets (G : GramProblem n) : Array Nat := Id.run do
  let mut off : Array Nat := #[]
  let mut s := G.numCof
  for b in G.allBlocks do
    off := off.push s
    s := s + LDL.upperSize b.size
  return off

def numVars (G : GramProblem n) : Nat :=
  G.allBlocks.foldl (fun s b => s + LDL.upperSize b.size) G.numCof

/-- One equation per monomial, and the symmetry equalities. -/
def equations (G : GramProblem n) : Array (SpRow × Rat) := Id.run do
  let blocks := G.allBlocks
  let off := G.gramOffsets
  let mut eqs : Std.TreeMap (CMvMonomial n) (Array (Nat × Rat)) compare := {}
  for (m, c) in Hex.MvPoly.toList G.target do
    if c != 0 then eqs := eqs.insert m #[]
  -- Gram entries: coefficient of μ in f_ij z_i z_j g_b
  for bi in [0:blocks.size] do
    let b := blocks[bi]!
    let gTerms := Hex.MvPoly.toList b.multiplier
    let N := b.size
    for i in [0:N] do
      for j in [i:N] do
        let mij := Hex.Mono.mul b.basis[i]! b.basis[j]!
        let f : Rat := if i == j then 1 else 2
        let v := off[bi]! + LDL.upperIdx N i j
        for (mg, c) in gTerms do
          let μ := Hex.Mono.mul mij mg
          eqs := eqs.alter μ fun
            | some r => some (r.push (v, f * c))
            | none => some #[(v, f * c)]
  -- cofactor coefficients
  let mut v := 0
  for e in G.eqSpecs do
    let pTerms := Hex.MvPoly.toList e.eqPoly
    for mb in e.basis do
      for (mp, d) in pTerms do
        let μ := Hex.Mono.mul mb mp
        eqs := eqs.alter μ fun
          | some r => some (r.push (v, d))
          | none => some #[(v, d)]
      v := v + 1
  let mut rows : Array (SpRow × Rat) := #[]
  for (μ, r) in eqs do
    rows := rows.push (SpRow.normalize r, G.target.coeff μ)
  -- symmetry: merge the Gram unknowns in each orbit
  if !G.symmetries.isEmpty then
    let nv := G.numVars
    let mut parent : Array Nat := Array.range nv
    let index : Array (Std.TreeMap (CMvMonomial n) Nat compare) := G.blocks.map fun b =>
      (Array.range b.size).foldl (fun t i => t.insert b.basis[i]! i) {}
    for (π, σ) in G.symmetries do
      for bi in [0:G.blocks.size] do
        let b := blocks[bi]!
        let bj := σ[bi]!
        let some img := Symmetry.basisPermutation π b.basis index[bj]! | continue
        let Nj := blocks[bj]!.size
        for i in [0:b.size] do
          for j in [i:b.size] do
            let u := off[bi]! + LDL.upperIdx b.size i j
            let w := off[bj]! + LDL.upperIdx Nj (min img[i]! img[j]!) (max img[i]! img[j]!)
            -- union, the smaller root becoming the parent
            let mut ru := u
            while parent[ru]! != ru do ru := parent[ru]!
            let mut rw := w
            while parent[rw]! != rw do rw := parent[rw]!
            if ru < rw then parent := parent.set! rw ru
            else if rw < ru then parent := parent.set! ru rw
    for u in [0:nv] do
      let mut r := u
      while parent[r]! != r do r := parent[r]!
      if r != u then rows := rows.push (SpRow.normalize #[(u, 1), (r, -1)], 0)
  return rows

/-- The matrix inequality for an elimination: one parameter per free Gram
entry. Also returns the parameter index of each free unknown. -/
def toLMI (G : GramProblem n) (E : Elimination) : LMI × Std.HashMap Nat Nat := Id.run do
  let blocks := G.allBlocks
  let off := G.gramOffsets
  let nc := G.numCof
  -- parameters: free Gram unknowns, in order
  let mut param : Std.HashMap Nat Nat := {}
  let mut m := 0
  for v in [nc:G.numVars] do
    if E.value[v]!.isNone then
      param := param.insert v m
      m := m + 1
  let mut ents : Array LMIEntry := #[]
  for bi in [0:blocks.size] do
    let N := blocks[bi]!.size
    for i in [0:N] do
      for j in [i:N] do
        let v := off[bi]! + LDL.upperIdx N i j
        match E.value[v]! with
        | none => ents := ents.push (param[v]! + 1, bi, i, j, 1)
        | some (row, c) =>
          if c != 0 then ents := ents.push (0, bi, i, j, c)
          for (w, a) in row do
            -- free cofactor unknowns cannot occur here (they are numbered first)
            if let some k := param[w]? then ents := ents.push (k + 1, bi, i, j, a)
  return ({ sizes := blocks.map (·.size), m, ents }, param)

/-- Rebuild the certificate from an exact solution of the `LMI`. -/
def certificate (G : GramProblem n) (E : Elimination) (param : Std.HashMap Nat Nat)
    (s : LMI.Solution) : Certificate n × Rat := Id.run do
  let blocks := G.allBlocks
  let mut sigmas : Array (List Nat × SOSDecomp n) := #[]
  for bi in [0:G.blocks.size] do
    let b := blocks[bi]!
    let basis := b.basis.map fun m => CMvPolynomial.monomial m (1 : Rat)
    let ldl := s.ldl[bi]!
    let w := (LDL.transposeMulBasis ldl basis).getD #[]
    let mut terms : Array (Rat × CMvPolynomial n Rat) := #[]
    for i in [0:ldl.n] do
      if ldl.D[i]! != 0 then terms := terms.push (ldl.D[i]!, w[i]!)
    sigmas := sigmas.push (b.idxs, { terms := terms.toList })
  -- cofactors: free coefficients are zero, the others from the elimination
  let value (v : Nat) : Rat :=
    match E.value[v]! with
    | none => match param[v]? with
      | some k => s.y[k]!
      | none => 0
    | some (row, c) => row.foldl (fun acc (w, a) =>
        acc + a * (match param[w]? with | some k => s.y[k]! | none => 0)) c
  let mut eqCofs : Array (CMvPolynomial n Rat) := #[]
  let mut v := 0
  for e in G.eqSpecs do
    let mut q : CMvPolynomial n Rat := 0
    for mb in e.basis do
      let c := value v
      if c != 0 then q := q + CMvPolynomial.monomial mb c
      v := v + 1
    eqCofs := eqCofs.push q
  let slack : Rat := if G.slack then (s.blocks[G.blocks.size]!)[0]! else 0
  return ({ sigmas := sigmas.toList, eqCofs := eqCofs.toList }, slack)

/-- Solve the matrix inequality `L` of elimination `E`. -/
def solveWith (G : GramProblem n) (goal : Goal n) (gs ps : List (CMvPolynomial n Rat))
    (cfg : LMI.Config) (E : Elimination) (L : LMI) (param : Std.HashMap Nat Nat) :
    GramOutcome n := Id.run do
  -- a slack must come out strictly positive
  let cfg := if G.slack then { cfg with definite := [G.blocks.size] } else cfg
  match L.solve cfg with
  | .found s =>
    let (cert, slack) := G.certificate E param s
    if G.slack then
      if slack > 0 then return .found cert slack
      return .lmi .unrounded
    if cert.checks goal gs ps then return .found cert 0
    return .lmi .unrounded
  | o => return .lmi o


/-- Search for a certificate of this shape, and report the block sizes
and number of parameters of the matrix inequality. The certificate
returned has been checked against `goal`, unless `G.slack`, in which
case the caller checks it against the strict goal for the slack found. -/
def solveStats (G : GramProblem n) (goal : Goal n) (gs ps : List (CMvPolynomial n Rat))
    (cfg : LMI.Config := {}) : GramOutcome n × Array Nat × Nat :=
  match Elimination.run G.numVars G.equations with
  | none => (.noLinearSolution, G.allBlocks.map (·.size), 0)
  | some E =>
    let (L, param) := G.toLMI E
    (G.solveWith goal gs ps cfg E L param, L.sizes, L.m)

/-- `solveStats`, without the statistics. -/
def solve (G : GramProblem n) (goal : Goal n) (gs ps : List (CMvPolynomial n Rat))
    (cfg : LMI.Config := {}) : GramOutcome n := (G.solveStats goal gs ps cfg).1

end GramProblem

end SOS
