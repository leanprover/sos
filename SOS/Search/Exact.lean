/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Exact fast paths that need no numerical solve: certificates whose
multipliers are all constants (an exact linear program over the
hypothesis products), and affine strict goals.
-/
import SOS.Search.Basis

namespace SOS.Search

open CPoly

variable {n : Nat}

/-- Constant SOS multiplier from a non-negative rational, represented
as a single weighted-square term `r · 1²`. -/
def constTermDecomp? (r : Rat) : Option (SOSDecomp n) :=
  if r < 0 then none
  else some { terms := [(r, CMvPolynomial.C 1)] }

/-- Exact rational fast path for certificates with constant SOS
multipliers over the enumerated Schmüdgen products. This catches the
small div/mod refutations after equality elimination without asking the
numerical solver to recover a rank-zero/constant Gram solution. -/
def tryConstantProductCertificate (target : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat))
    (goal : Goal n) (extraDeg : Nat) (maxSubsetCardinality : Nat) :
    Option (Certificate n) := Id.run do
  if !ps.isEmpty then return none
  let targetDeg := target.totalDegree
  let maxGDeg := gs.foldl (fun acc g => Nat.max acc g.totalDegree) 0
  let σ₀Deg := Nat.max targetDeg maxGDeg
  let products : Array (List Nat × CMvPolynomial n Rat) :=
    #[([], CMvPolynomial.C 1)] ++
      enumerateConstraintProducts (σ₀Deg + 2 * extraDeg)
        maxSubsetCardinality gs.toArray
  let mut monos : Array (CMvMonomial n) := target.monomials.toArray
  for (_, prod) in products do
    for m in prod.monomials do
      if !monos.contains m then
        monos := monos.push m
  let mut A : Array (Array Rat) := Array.mkEmpty monos.size
  let mut b : Array Rat := Array.mkEmpty monos.size
  for m in monos do
    let mut row : Array Rat := Array.mkEmpty products.size
    for (_, prod) in products do
      row := row.push (prod.coeff m)
    A := A.push row
    b := b.push (target.coeff m)
  let some sol := RatSimplex.findFeasibleEqLP? A b | return none
  let mut sigmas : Array (List Nat × SOSDecomp n) := #[]
  for i in [0:products.size] do
    let μ := sol.getD i 0
    if μ != 0 then
      let some sigma := constTermDecomp? (n := n) μ | return none
      let product := products.getD i ([], 0)
      sigmas := sigmas.push (product.1, sigma)
  let cert : Certificate n := { sigmas := sigmas.toList, eqCofs := [] }
  if cert.checks goal gs ps then
    return some cert
  return none

/-- Strict-positivity certificate output bundle. -/
structure StrictResult (n : Nat) where
  cert : Certificate n
  ε    : Rat
  hε   : 0 < ε

/-- Return the affine coefficient vector and constant term of `p`, or
`none` if `p` has a monomial of degree at least two. -/
def affineCoeffs? (p : CMvPolynomial n Rat) :
    Option (Array Rat × Rat) := Id.run do
  let mut coeffs : Array Rat := Array.replicate n 0
  let mut const : Rat := 0
  for m in p.monomials do
    let c := p.coeff m
    let mut deg : Nat := 0
    let mut idx? : Option Nat := none
    for i in [0:n] do
      let e := m[i]!
      deg := deg + e
      if e == 1 then idx? := some i
    if deg == 0 then
      const := const + c
    else if deg == 1 then
      let some i := idx? | return none
      coeffs := coeffs.set! i (coeffs[i]! + c)
    else
      return none
  return some (coeffs, const)

/-- Exact rational fast path for affine strict goals. For a candidate
`ε`, solve

`p - ε = μ + Σᵢ λᵢ gᵢ`, with `μ, λᵢ ≥ 0`,

as an equality LP over `Rat`. This covers linear strict-strict cases
without a matrix inequality. -/
def tryAffineStrict (p : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat))
    (maxRoundingDenomLog2 : Nat) : Option (StrictResult n) := Id.run do
  if !ps.isEmpty then return none
  let some (pCoeffs, pConst) := affineCoeffs? p | return none
  let mut gData : Array (Array Rat × Rat) := Array.mkEmpty gs.length
  for g in gs do
    let some data := affineCoeffs? g | return none
    gData := gData.push data
  -- We only need some positive slack, not the largest one. Starting
  -- with large candidates repeats the original failure mode in exact
  -- simplex form: infeasible affine LPs can be much slower than the
  -- feasible small-slack case. `1/16` is conservative for common
  -- hand-scale examples, and the schedule then moves monotonically
  -- smaller.
  for k in [4:21] do
    let denom : Nat := 2 ^ k
    if maxRoundingDenomLog2 < k then continue
    let ε : Rat := 1 / (denom : Rat)
    if hε : 0 < ε then
      let nVars := gs.length + 1
      let mut A : Array (Array Rat) := Array.mkEmpty (n + 1)
      let mut b : Array Rat := Array.mkEmpty (n + 1)
      let mut constRow : Array Rat := Array.mkEmpty nVars
      for i in [0:gs.length] do
        constRow := constRow.push (gData[i]!.2)
      constRow := constRow.push 1
      A := A.push constRow
      b := b.push (pConst - ε)
      for j in [0:n] do
        let mut row : Array Rat := Array.mkEmpty nVars
        for i in [0:gs.length] do
          row := row.push (gData[i]!.1[j]!)
        row := row.push 0
        A := A.push row
        b := b.push (pCoeffs[j]!)
      let some sol := RatSimplex.findFeasibleEqLP? A b | continue
      let some sigma0 := constTermDecomp? (n := n) (sol[gs.length]!) | continue
      let mut sigmas : Array (List Nat × SOSDecomp n) := #[([], sigma0)]
      let mut ok := true
      for i in [0:gs.length] do
        match constTermDecomp? (n := n) (sol[i]!) with
        | some sigma => sigmas := sigmas.push ([i], sigma)
        | none => ok := false
      if !ok then continue
      let cert : Certificate n := { sigmas := sigmas.toList, eqCofs := [] }
      let goal : Goal n := .strict p ε hε
      if cert.checks goal gs ps then
        return some { cert, ε, hε }
  return none

end SOS.Search
