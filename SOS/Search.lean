/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The certificate search: choose certificate shapes (monomial bases for
each sum-of-squares multiplier and each equality cofactor), hand each to
`SOS.GramProblem.solve`, and iterate over relaxation depth, preordering
cardinality and basis strategy.

Closed positivity and infeasibility go through `runFeasibilitySearch`.
Strict positivity goes through `runStrict`, which adds a slack `λ` as an
extra `1 × 1` Gram block: an exact solution with `λ̂ > 0` certifies
`p − λ̂ ≥ 0`, so `λ̂` is the `ε` of the strict certificate directly.

**Shape (Putinar / Schmüdgen form).** For a target `t` (`p` for closed
goals, `-1` for infeasibility) over hypotheses `gᵢ ≥ 0` and `pⱼ = 0`:

    t = σ₀ + Σ_S σ_S · ∏_{i ∈ S} gᵢ + Σⱼ qⱼ · pⱼ

with one Gram block per multiplier (`buildBlocks`) and one cofactor
basis per equality (`buildEqCofactorSpecs`). Every candidate is checked
exactly with `Certificate.checks` before it is returned.
-/
import SOS.Certificate
import SOS.EqElim
import SOS.Gram
import SOS.RatSimplex
import SOS.Symmetry

namespace SOS.Search

open CPoly


variable {n : Nat}

/-! ### Polynomial denominator -/

/-- The least common multiple of the denominators of all (non-zero)
coefficients of `p`. The true Gram matrix realising `σ = zᵀ Q z = p`
has rational entries whose denominators divide this; using it as a
rounding grid lets the rounder land on the exact rational matrix
from a near-true float solution. -/
def polyDenom {n : Nat} (p : CMvPolynomial n Rat) : Nat :=
  p.monomials.foldl (fun acc m => Nat.lcm acc (p.coeff m).den) 1

/-! ### Monomial-basis enumeration -/

/-- Default monomial: `Vector ℕ n` of all zeros. -/
@[inline] def zeroMono (n : Nat) : CMvMonomial n :=
  ⟨Array.replicate n 0, by simp⟩

instance : Inhabited (CMvMonomial n) := ⟨zeroMono n⟩

/-- Auxiliary: enumerate length-`k` weak compositions (entries ≥ 0,
sum ≤ `budget`) appended to `acc.reverse`, pushed into `results`.

Iterates the *current* dimension as the outermost loop, which means
the position pushed earliest into `acc` becomes the outermost (slowest-
varying) coordinate after the final reverse — i.e. the result list is
ordered with the first coordinate varying fastest, matching the
deterministic order callers depended on. -/
private partial def monomialsUpToAux (n : Nat) :
    (k : Nat) → Nat → (acc : Array Nat) → acc.size + k = n →
      Array (CMvMonomial n) → Array (CMvMonomial n)
  | 0, _, acc, h, results =>
    results.push ⟨acc.reverse, by
      simp at h ⊢
      omega⟩
  | k+1, budget, acc, h, results => Id.run do
    let mut results := results
    for e in [0:budget+1] do
      results := monomialsUpToAux n k (budget - e) (acc.push e) (by
        simp at h ⊢
        omega) results
    return results

/-- All monomials in `n` variables of total degree ≤ `d`, in
deterministic order (lex with first coordinate varying fastest).
For example, `monomialsUpTo 2 2` produces
`#[(0,0), (1,0), (2,0), (0,1), (1,1), (0,2)]`.

Cardinality is `C(n+d, d)` — recursion enumerates only valid
compositions, avoiding the `(d+1)^n` blow-up of generate-then-filter
at moderate variable counts. -/
def monomialsUpTo (n d : Nat) : Array (CMvMonomial n) :=
  monomialsUpToAux n n d #[] (by simp) #[]

/-! ### Half-Newton-polytope membership

Reznick's theorem: if `target = Σⱼ qⱼ²`, every monomial appearing in
any `qⱼ` has exponent `α` with `2·α ∈ Newton(target)`. So the
`σ₀` basis is contained in `{m : 2·exp(m) ∈ Newton(target)}`. The
membership test is an LP:

  `∃ λ ≥ 0 : Σᵢ λᵢ = 1, Σᵢ λᵢ · exp(mᵢ) = 2·exp(m)`

where `m₁, …, mₖ` are the support exponents of `target`. We solve
this exactly in `Rat` via `RatSimplex` — float-based solvers cannot
soundly decide `λᵢ ≥ 0`. -/

/-- Per-coordinate max exponent across the support. Any point in
`Newton(target)` is componentwise `≤` this vector, so `2·exp(m)`
exceeding it in any coordinate is a sound cheap rejection. -/
private def coordwiseMaxSupportExp (n : Nat)
    (targetMonos : Array (CMvMonomial n)) : Array Nat := Id.run do
  let mut maxExp : Array Nat := Array.replicate n 0
  for m in targetMonos do
    for i in [0:n] do
      if m[i]! > maxExp[i]! then maxExp := maxExp.set! i m[i]!
  return maxExp

/-- Half-Newton-polytope membership: does `2·exp(m)` lie in the
convex hull of `{exp(m') : m' ∈ support(target)}`?

Two layers, cheapest first:
1. **Coordwise max rejection.** If `2·m[i]` exceeds the per-coordinate
   max support exponent for any `i`, reject. Sound for any point in
   the convex hull.
2. **Exact LP feasibility.** Otherwise, solve the membership LP via
   Phase-1 simplex over `Rat`.

Empty support means `target = 0`; we conservatively return `false`
(no σ₀ basis monomial admissible). -/
def isInHalfNewton (target : CMvPolynomial n Rat) (m : CMvMonomial n) :
    Bool := Id.run do
  let targetMonos : Array (CMvMonomial n) := target.monomials.toArray
  if targetMonos.isEmpty then return false
  let maxExp := coordwiseMaxSupportExp n targetMonos
  for i in [0:n] do
    if 2 * m[i]! > maxExp[i]! then return false
  -- Build the equality LP `A λ = b`, λ ≥ 0:
  --   row 0 (normalisation):  Σ λᵢ = 1
  --   row j+1 (var j):         Σ λᵢ · mᵢ[j] = 2·m[j]
  let k := targetMonos.size
  let mut A : Array (Array Rat) := Array.mkEmpty (n + 1)
  let mut b : Array Rat := Array.mkEmpty (n + 1)
  let mut normRow : Array Rat := Array.mkEmpty k
  for _ in [0:k] do normRow := normRow.push 1
  A := A.push normRow
  b := b.push 1
  for j in [0:n] do
    let mut row : Array Rat := Array.mkEmpty k
    for i in [0:k] do
      let e : Nat := (targetMonos[i]!)[j]!
      row := row.push (e : Rat)
    A := A.push row
    let bj : Nat := 2 * m[j]!
    b := b.push (bj : Rat)
  return RatSimplex.isFeasibleEqLP A b

/-- Half-Newton-polytope basis for σ₀: those monomials `m` with
`totalDegree m ≤ deg` such that `2·exp(m) ∈ Newton(target)`.

This is Reznick's tightest necessary condition for unconstrained σ₀:
any monomial that can appear in any `qⱼ` of `target = Σⱼ qⱼ²` lies in
this set. -/
def newtonBasis (target : CMvPolynomial n Rat) (deg : Nat) :
    Array (CMvMonomial n) :=
  if target.monomials.isEmpty then #[]
  else (monomialsUpTo n deg).filter (fun m => isInHalfNewton target m)

/-- Basis-selection strategy for the σ₀ block.

* `.dense` — `monomialsUpTo n σ₀BasisDeg`. Complete; the safety net.
* `.newton` — `newtonBasis`. Reznick's half-Newton-polytope. Sound
  pruning for unconstrained σ₀; in the Putinar setting it can
  over-prune (σ₀ may need to absorb cancellations against `σᵢ·gᵢ`
  whose Newton extends past `½·Newton(target)`), which the `.dense`
  fallback covers. -/
inductive BasisStrategy where
  | dense
  | newton
  deriving Inhabited, DecidableEq, Repr

namespace BasisStrategy

/-- Compute the σ₀ basis at the given degree under this strategy. -/
def basisAt (s : BasisStrategy) (target : CMvPolynomial n Rat)
    (deg : Nat) : Array (CMvMonomial n) :=
  match s with
  | .dense => monomialsUpTo n deg
  | .newton => newtonBasis target deg

end BasisStrategy

/-! ### Multiplier basis sizing -/

/-- Half-ceiling: `⌈d/2⌉`. -/
@[inline] def halfCeil (d : Nat) : Nat := (d + 1) / 2

/-- The basis-degree bound for σᵢ given target degree and gᵢ degree. -/
@[inline] def multiplierBasisDeg (targetDeg : Nat) (gDeg : Nat) : Nat :=
  if targetDeg < gDeg then 0 else halfCeil (targetDeg - gDeg)

/-- The cofactor basis-degree bound for an equality polynomial `pⱼ`.
The cofactor `qⱼ` needs degree headroom up to `σ₀Deg − pⱼ.totalDegree`. -/
@[inline] def cofactorBasisDeg (targetDeg : Nat) (pDeg : Nat) : Nat :=
  if targetDeg < pDeg then 0 else targetDeg - pDeg

/-! ### Building per-block bases -/

/-- Enumerate non-empty subsets of `[0, gs.length)` whose product has
total degree `≤ maxDeg` and cardinality `≤ maxCard`. Each entry pairs
the subset of indices (sorted ascending) with the product polynomial.
Mirrors Harrison's `enumerate_products` (sos.ml:889) modulo the trivial
empty subset (which the caller injects as the σ₀ block). Indices are
generated in lex order, products are accumulated incrementally to avoid
recomputation. Constant-polynomial constraints are filtered (their
inclusion in a product is redundant). -/
def enumerateConstraintProducts (maxDeg maxCard : Nat)
    (gs : Array (CMvPolynomial n Rat)) :
    Array (List Nat × CMvPolynomial n Rat) := Id.run do
  let mut results : Array (List Nat × CMvPolynomial n Rat) := #[]
  if maxCard = 0 then return results
  let count := gs.size
  -- Level 1: singletons (filter constants and degree-overflow).
  let mut prev : Array (List Nat × CMvPolynomial n Rat) := #[]
  for i in [0:count] do
    let g := gs.getD i 0
    if g.totalDegree = 0 then continue
    if g.totalDegree > maxDeg then continue
    prev := prev.push ([i], g)
  results := results ++ prev
  -- Level k+1: extend each (idxs, prod) by an index strictly larger than
  -- the maximum index already in `idxs` (kept sorted ascending; the last
  -- element is the maximum).
  for _ in [1:maxCard] do
    if prev.isEmpty then break
    let mut next : Array (List Nat × CMvPolynomial n Rat) := #[]
    for (idxs, prod) in prev do
      let startIdx := match idxs.getLast? with
        | some k => k + 1
        | none   => 0
      for j in [startIdx:count] do
        let g := gs.getD j 0
        if g.totalDegree = 0 then continue
        let prod' := prod * g
        if prod'.totalDegree > maxDeg then continue
        next := next.push (idxs ++ [j], prod')
    results := results ++ next
    prev := next
  return results

/-- Build the per-block specs from the target polynomial and constraint
list. Block 0 is σ₀ (idxs = `[]`, multiplier = 1); subsequent blocks are
indexed by subsets `S ⊆ [0, gs.length)` with `|S| ≥ 1` enumerated by
`enumerateConstraintProducts`. `maxSubsetCardinality = 1` recovers
the Putinar quadratic-module encoding (one σᵢ per constraint); higher
values enumerate Schmüdgen-style preordering products (e.g. `g₁·g₂`).

The `ps` argument provides equality polynomials whose total degree
participates in σ₀ sizing — `target = Σ_S σ_S·∏_{i ∈ S} gᵢ + Σⱼ qⱼ·pⱼ`
may need σ₀ to absorb cancellations against `qⱼ·pⱼ` of degree close to
`σ₀Deg`.

`extraDeg` raises the relaxation level: it is added to both the σ₀
basis degree and to every σ_S multiplier basis degree, growing each
Gram matrix accordingly. `extraDeg = 0` is the original fixed-level
encoding; iterative-deepening drivers loop `extraDeg = 0, 1, …`.

`strategy` selects the σ₀ basis: `.dense` (complete, default) or
`.newton` (half-Newton-polytope from Reznick — sound pruning via
exact-rational LP). The pruning is only applied to σ₀ — product
multipliers σ_S have no analogous heuristic. The deepening driver is
responsible for falling back to `.dense` if a pruned attempt fails. -/
def buildBlocks (target : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat))
    (ps : List (CMvPolynomial n Rat) := []) (extraDeg : Nat := 0)
    (strategy : BasisStrategy := .dense)
    (maxSubsetCardinality : Nat := 1) :
    Array (BlockSpec n) := Id.run do
  let targetDeg := target.totalDegree
  let maxGDeg := gs.foldl (fun acc g => Nat.max acc g.totalDegree) 0
  let maxPDeg := ps.foldl (fun acc p => Nat.max acc p.totalDegree) 0
  let σ₀Deg := Nat.max (Nat.max targetDeg maxGDeg) maxPDeg
  let mut blocks : Array (BlockSpec n) := #[]
  let σ₀BasisDeg := halfCeil σ₀Deg + extraDeg
  let σ₀Basis := strategy.basisAt target σ₀BasisDeg
  let σ₀Basis :=
    if target.coeff (zeroMono n) = 0 then
      σ₀Basis.filter (fun m => m ≠ zeroMono n)
    else σ₀Basis
  blocks := blocks.push
    { idxs := [], basis := σ₀Basis, multiplier := CMvPolynomial.C 1 }
  -- Product degree cap grows with `extraDeg`: a relaxation that adds
  -- `extraDeg` to every σ-block basis-degree gives `2 * extraDeg` extra
  -- room on the polynomial degree, so products with degree up to
  -- `σ₀Deg + 2 * extraDeg` can still combine with a non-trivial σ_S
  -- multiplier (basis degree ≥ 0). Without this, deeper relaxations
  -- never admit higher-degree product subsets.
  let products := enumerateConstraintProducts (σ₀Deg + 2 * extraDeg)
                    maxSubsetCardinality gs.toArray
  for (idxs, prod) in products do
    let basisDeg := multiplierBasisDeg σ₀Deg prod.totalDegree + extraDeg
    let basis := monomialsUpTo n basisDeg
    let basis := if basis.size == 0 then monomialsUpTo n 0 else basis
    blocks := blocks.push { idxs, basis, multiplier := prod }
  return blocks

/-- Build per-equality cofactor specs. The cofactor basis for `pⱼ` has
degree `cofactorBasisDeg σ₀Deg deg(pⱼ)`, computed against the same
`σ₀Deg` that drives `buildBlocks`. `extraDeg` mirrors `buildBlocks`'
iterative-deepening parameter: a relaxation that grows σ₀ by `extraDeg`
in basis (i.e. by `2 * extraDeg` in polynomial degree) needs the
matching headroom on each cofactor `qⱼ`. -/
def buildEqCofactorSpecs (target : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat))
    (extraDeg : Nat := 0) : Array (EqCofactorSpec n) := Id.run do
  let targetDeg := target.totalDegree
  let maxGDeg := gs.foldl (fun acc g => Nat.max acc g.totalDegree) 0
  let maxPDeg := ps.foldl (fun acc p => Nat.max acc p.totalDegree) 0
  let σ₀Deg := Nat.max (Nat.max targetDeg maxGDeg) maxPDeg
  let mut specs : Array (EqCofactorSpec n) := #[]
  for p in ps do
    let pDeg := p.totalDegree
    let cofDeg := cofactorBasisDeg σ₀Deg pDeg + 2 * extraDeg
    let basis := monomialsUpTo n cofDeg
    let basis := if basis.size == 0 then monomialsUpTo n 0 else basis
    specs := specs.push { basis, eqPoly := p }
  return specs

/-- Constant SOS multiplier from a non-negative rational, represented
as a single weighted-square term `r · 1²`. -/
private def constTermDecomp? (r : Rat) : Option (SOSDecomp n) :=
  if r < 0 then none
  else some { terms := [(r, CMvPolynomial.C 1)] }

/-- Exact rational fast path for certificates with constant SOS
multipliers over the enumerated Schmüdgen products. This catches the
small div/mod refutations after equality elimination without asking the
numerical solver to recover a rank-zero/constant Gram solution. -/
private def tryConstantProductCertificate (target : CMvPolynomial n Rat)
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

/-! ### Solving one certificate shape -/

/-- The rounding schedule: the denominators of the problem data first,
then `SOS.Numeric.defaultDenominators`, all capped at `2 ^ maxLog2`. -/
def roundingSchedule (target : CMvPolynomial n Rat)
    (gs ps : List (CMvPolynomial n Rat)) (maxLog2 : Nat) : List Nat :=
  let first := polyDenom target :: (gs.map polyDenom ++
    gs.map (fun g => polyDenom (target * g)) ++ ps.map polyDenom)
  ((first ++ SOS.Numeric.defaultDenominators).filter (· ≤ 2 ^ maxLog2)).eraseDups

/-- The certificate shape for one relaxation depth, preordering
cardinality and basis strategy. -/
def shape (target : CMvPolynomial n Rat) (gs ps : List (CMvPolynomial n Rat))
    (extraDeg : Nat) (strategy : BasisStrategy) (maxCard : Nat)
    (symmetries : Array (Array Nat) := #[]) (slack := false) : GramProblem n :=
  -- with a slack, the basis must allow the constant `λ`
  let basisTarget :=
    if slack && target.coeff (zeroMono n) = 0 then target - CMvPolynomial.C 1 else target
  { target
    -- high-degree monomials first keeps the LDLᵀ factors sparse
    blocks := (buildBlocks basisTarget gs ps extraDeg strategy maxCard).map
      fun b => { b with basis := b.basis.reverse }
    eqSpecs := buildEqCofactorSpecs target gs ps extraDeg
    symmetries, slack }

/-- The basis strategies to try at basis degree `basisDeg`: the pruned
basis first when it is genuinely smaller, then the dense one. -/
private def basisStrategies (target : CMvPolynomial n Rat) (strategy : BasisStrategy)
    (pruneAllowed : Bool) (basisDeg : Nat) : List BasisStrategy :=
  let fullBasisSize := (monomialsUpTo n basisDeg).size
  -- for visibly dense targets pruning rarely shrinks the basis, and the
  -- membership tests cost an exact LP per monomial
  if !pruneAllowed || 4 * target.monomials.length ≥ fullBasisSize then [.dense]
  else
    let pruned := strategy.basisAt target basisDeg
    let post := if target.coeff (zeroMono n) = 0 then pruned.filter (· ≠ zeroMono n) else pruned
    if post.size < fullBasisSize then [strategy, .dense] else [.dense]

/-- The preordering cardinalities to try at each depth: Putinar
(single hypotheses) first, then products up to the cap. -/
private def cardinalitySchedule (gs : List (CMvPolynomial n Rat)) (maxCard : Nat) :
    List Nat :=
  let fullCap := min maxCard gs.length
  if fullCap ≤ 1 then [1] else [1, fullCap]

/-- Closed-positivity / infeasibility search: a certificate of
`target = σ₀ + Σ_S σ_S·∏_{i∈S} gᵢ + Σⱼ qⱼ·pⱼ` checked against `goal`.

Deepens the relaxation from `extraDeg = 0` to `maxDepth`; at each depth
tries Putinar then Schmüdgen products, and the pruned basis before the
dense one. Shapes whose matrix inequality was judged infeasible only up
to a size bound are retried at the end with wider bounds.
`maxRoundingDenomLog2` caps the rounding denominators at
`2 ^ maxRoundingDenomLog2`. -/
private def runFeasibilitySearchCore (target : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat))
    (goal : Goal n) (maxRoundingDenomLog2 : Nat := 66)
    (maxDepth : Nat := 0) (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) :
    IO (Option (Certificate n)) := do
  let targetDeg := target.totalDegree
  let maxGDeg := gs.foldl (fun acc g => Nat.max acc g.totalDegree) 0
  let maxPDeg := ps.foldl (fun acc p => Nat.max acc p.totalDegree) 0
  let σ₀Deg := Nat.max (Nat.max targetDeg maxGDeg) maxPDeg
  -- symmetry equalities act block by block, which is only right for σ₀
  let symmetries : Array (Array Nat) :=
    if gs.isEmpty ∧ ps.isEmpty then SOS.Symmetry.detectSymmetries target gs ps else #[]
  -- the support of `-1` says nothing about the σ₀ basis
  let pruneAllowed : Bool := match goal with
    | .infeasible => false
    | _ => basisStrategy ≠ .dense
  let cfg : LMI.Config := { denominators := roundingSchedule target gs ps maxRoundingDenomLog2 }
  let mut retry : Array (GramProblem n) := #[]
  for extraDeg in [0:maxDepth + 1] do
    for maxCard in cardinalitySchedule gs maxSubsetCardinality do
      if let some cert := tryConstantProductCertificate target gs ps goal extraDeg maxCard then
        return some cert
      let basisDeg := halfCeil σ₀Deg + extraDeg
      for strat in basisStrategies target basisStrategy pruneAllowed basisDeg do
        let G := shape target gs ps extraDeg strat maxCard symmetries
        match G.solve goal gs ps cfg with
        | .found cert _ => return some cert
        | .lmi (.infeasible true) => retry := retry.push G
        | _ => pure ()
  for G in retry do
    if let .found cert _ := G.solve goal gs ps cfg.relaxed then return some cert
  return none


/-- Closed-positivity / infeasibility search with an equality-elimination
pre-pass. When an equality can solve for a variable, the search runs on the
substituted system and the resulting certificate is lifted back over the
original equality list before returning. -/
def runFeasibilitySearch (target : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat))
    (goal : Goal n) (maxRoundingDenomLog2 : Nat := 66)
    (maxDepth : Nat := 0) (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) :
    IO (Option (Certificate n)) := do
  if let some (elimGoal, gs', ps', map) :=
      SOS.EqElim.eliminateEqualities goal gs ps then
    if ps'.length < ps.length then
      match (← runFeasibilitySearchCore elimGoal.target gs' ps' elimGoal
          maxRoundingDenomLog2 maxDepth basisStrategy maxSubsetCardinality) with
      | some cert =>
          let cert := SOS.EqElim.reconstructCertificate map cert
          if cert.checks goal gs ps then
            return some cert
      | none => pure ()
  runFeasibilitySearchCore target gs ps goal maxRoundingDenomLog2 maxDepth
    basisStrategy maxSubsetCardinality

/-! ### Strict positivity -/

/-- Strict-positivity certificate output bundle. -/
structure StrictResult (n : Nat) where
  cert : Certificate n
  ε    : Rat
  hε   : 0 < ε

/-- Return the affine coefficient vector and constant term of `p`, or
`none` if `p` has a monomial of degree at least two. -/
private def affineCoeffs? (p : CMvPolynomial n Rat) :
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
private def tryAffineStrict (p : CMvPolynomial n Rat)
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

/-- Strict-positivity search: solve for `p = λ + σ₀ + Σ_S σ_S·∏ gᵢ + Σⱼ qⱼ·pⱼ`
with the slack `λ` as its own `1 × 1` Gram block. The solver works from a
strictly interior point, so a rounded solution has `λ̂ > 0` whenever `p`
is strictly positive with room to spare at this relaxation; `λ̂` is then
the certificate's `ε`. -/
private def runStrictCore (p : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat) := [])
    (maxRoundingDenomLog2 : Nat := 66) (maxDepth : Nat := 0)
    (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) :
    IO (Option (StrictResult n)) := do
  if let some cert := tryAffineStrict p gs ps maxRoundingDenomLog2 then
    return some cert
  -- an interior point is wanted, so skip the minimum-trace first solve
  let cfg : LMI.Config :=
    { denominators := roundingSchedule p gs ps maxRoundingDenomLog2, onePhase := false }
  let strategies : List BasisStrategy :=
    if basisStrategy = .dense then [.dense] else [basisStrategy, .dense]
  for extraDeg in [0:maxDepth + 1] do
    for maxCard in cardinalitySchedule gs maxSubsetCardinality do
      for strat in strategies do
        let G := shape p gs ps extraDeg strat maxCard (slack := true)
        if let .found cert ε := G.solve (.closed p) gs ps cfg then
          if hε : 0 < ε then
            if cert.checks (.strict p ε hε) gs ps then
              return some { cert, ε, hε }
  return none


/-- Strict-positivity search with equality elimination before both the LP-slack
probe and the final feasibility reconstruction. -/
def runStrict (p : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat) := [])
    (maxRoundingDenomLog2 : Nat := 66) (maxDepth : Nat := 0)
    (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) :
    IO (Option (StrictResult n)) := do
  if let some (elimGoal, gs', ps', map) :=
      SOS.EqElim.eliminateEqualities (.closed p) gs ps then
    if ps'.length < ps.length then
      match (← runStrictCore elimGoal.target gs' ps' maxRoundingDenomLog2 maxDepth
          basisStrategy maxSubsetCardinality) with
      | some res =>
          let cert := SOS.EqElim.reconstructCertificate map res.cert
          let goal : Goal n := .strict p res.ε res.hε
          if cert.checks goal gs ps then
            return some { res with cert := cert }
      | none => pure ()
  runStrictCore p gs ps maxRoundingDenomLog2 maxDepth basisStrategy maxSubsetCardinality

/-! ### Strict positivity via strict-product Positivstellensatz

Harrison's `REAL_NONLINEAR_PROVER` (sos.ml:1196–1236) handles
boundary-tight strict goals — those where the LHS attains its strict
bound on the boundary of the hypothesis region, so no uniform `ε > 0`
admits a closed cert — by encoding strict-positivity *structurally*:
build `pol = ∏ strictGs` (product of strict-hypothesis polynomials),
search for a closed cert of `−pol^i` against the augmented inequality
list `gs ++ [−p]`, then derive `pol^i > 0` from repeated `mul_pos`
applied to the strict hypotheses. Under the contrapositive `p ≤ 0`,
the augmented list is all ≥ 0, the cert forces `pol^i ≤ 0`, and we
contradict the structural strict-positivity. See
`sos_strict_product_sound` in `SOS.Mathlib.Verifier`.

The motivating example is `sos.ml:1657`:
`x > 1 ∧ y > 1 ⇒ x · y > x + y − 1`, tight at `(1,1)`. `runStrict`'s
LP-slack path correctly returns `none` here; this path finds the
cert with `i = 1` and `pol = (x−1)(y−1)`. -/

/-- Strict-product certificate output bundle. The `strictGs` list is
the *polynomial values* of the strict-hypothesis inequalities (already
in canonical `0 < g` form), and `exponent` is the `i` in `pol^i`. -/
structure StrictProductResult (n : Nat) where
  cert      : Certificate n
  strictGs  : List (CMvPolynomial n Rat)
  exponent  : Nat

/-- Strict-positivity search via strict-product Positivstellensatz.
Iterates the exponent `i` from `1` up to a budget derived from
`p.totalDegree`, `maxDepth`, and `deg(pol)` (mirroring Harrison's
`tryall` k-bound but expressed in our `extraDeg` units). The inner
search is the standard closed-goal `runFeasibilitySearch` against the
augmented inequality list `gs ++ [−p]`, so this path benefits from all
the rounding / basis-pruning / preordering work already in
`runFeasibilitySearch`. Returns `none` if no exponent in the budget
produces a verifiable closed cert. -/
def runStrictProduct (p : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat))
    (strictIdxs : List Nat) (ps : List (CMvPolynomial n Rat) := [])
    (maxRoundingDenomLog2 : Nat := 66) (maxDepth : Nat := 0)
    (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) :
    IO (Option (StrictProductResult n)) := do
  -- No strict hypotheses ⇒ no structural strict-positivity witness; bail.
  if strictIdxs.isEmpty then return none
  let strictGs : List (CMvPolynomial n Rat) :=
    strictIdxs.map (fun i => gs.getD i 0)
  let pol := strictProductPoly strictGs
  let polDeg := pol.totalDegree
  -- Degenerate constant-product (shouldn't happen for honest strict
  -- inequalities, but defend against it cleanly).
  if polDeg = 0 then return none
  let augGs := gs ++ [-p]
  -- Exponent budget. Harrison's `tryall` ranges `i ∈ 0..k` where
  -- `k = d / deg(pol)` and `d` is the absolute degree budget. Our
  -- `maxDepth` is a *relaxation increment* in `extraDeg` (each unit
  -- adds 2 to the polynomial degree the σ blocks can absorb). The
  -- closed cert for `−pol^i` has target degree `i · deg(pol)`, and
  -- the inner search supplies the relaxation. Skip `i = 0` (constant
  -- target `−1`): that's a pure refutation of the augmented system
  -- with no strict-product contribution, and runStrict's LP-slack
  -- pass has already covered the non-boundary refutation cases.
  let budget := p.totalDegree + 2 * maxDepth + 2
  let iMax := budget / polDeg
  for i in [1:iMax + 1] do
    let target := -(pol ^ i)
    let goal : Goal n := .closed target
    match (← runFeasibilitySearch target augGs ps goal maxRoundingDenomLog2
        (maxDepth := maxDepth) (basisStrategy := basisStrategy)
        (maxSubsetCardinality := maxSubsetCardinality)) with
    | some cert => return some { cert, strictGs, exponent := i }
    | none => pure ()
  return none

/-- Closed non-negativity via the i=0 strict-refutation Positivstellensatz.

To prove `0 ≤ p` (in fact `0 < p`) against `gs`/`ps`, search for a closed
certificate of the constant `−1` against the augmented inequality list
`gs ++ [−p]`: i.e. `−1 = σ₀ + Σ σᵢ·gsᵢ + σ·(−p)` with all `σ` SOS. Under
the contrapositive `p ≤ 0` the augmented constraint `−p ≥ 0` holds, so the
RHS is `≥ 0`, contradicting `= −1`. Hence `p > 0`.

This is the `i = 0` case of the power refutation in `runNonnegRefutation`
(target `−p⁰ = −1`), not an `i = 1` Artin form `p = σ₀ + σ₁·(−p)`. The `−1`
target is far better conditioned: a single `−1` on the `σ₁` constant entry
(`σ₁·(−p)` then supplies the `−1` identity directly) rounds cleanly where a
`p` target does not.

Soundness is `sos_strict_product_sound` with `strictGs = []`, `exponent = 1`
(`−(strictProductPoly [])¹ = −1`); the empty `strictGs` makes its
strict-positivity hypothesis vacuous, so it yields `0 < aeval φ p`
unconditionally (given `gs ≥ 0`, `ps = 0`). -/
def runClosedRefutation (p : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat) := [])
    (maxRoundingDenomLog2 : Nat := 66) (maxDepth : Nat := 0)
    (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) :
    IO (Option (Certificate n)) := do
  -- the soundness lemma for this route has no equality cofactors
  if !ps.isEmpty then return none
  let augGs := gs ++ [-p]
  -- Target `−(strictProductPoly [])^1 = −(1)^1 = −1`, written in the exact
  -- form `sos_strict_product_sound` expects for `strictGs = []`, `exp = 1`.
  let target : CMvPolynomial n Rat := -(strictProductPoly [] ^ 1)
  let goal : Goal n := .closed target
  runFeasibilitySearch target augGs ps goal maxRoundingDenomLog2
    (maxDepth := maxDepth) (basisStrategy := basisStrategy)
    (maxSubsetCardinality := maxSubsetCardinality)

/-- Closed non-negativity via the Positivstellensatz `i`-th power refutation
(`i ≥ 1`).

`runClosedRefutation` covers `i = 0` (target `−1`), which proves the
*stronger* `0 < p` and so cannot apply to a non-negative `p` with a real
zero — Motzkin's `x⁴y² + x²y⁴ + 1 − 3x²y²` vanishes at `(±1, ±1)`. This loop
deepens the exponent: for `i = 1, 2, …, maxPower` it searches for a closed
certificate of `−(−p)^i` against the augmented inequality list `gs ++ [−p]`.
Under the contrapositive `−p > 0` the cone is `≥ 0` while `−(−p)^i < 0`, the
contradiction discharged by `sos_nonneg_refutation_sound`. Returns the
exponent `i` alongside the certificate so the elaborator can instantiate the
soundness lemma at the right power.

This is the genuinely non-SOS branch: each `i` is a fresh family of
growing-degree solves, the degree needed is unknown a priori (Motzkin needs
`i, d` as high as `8`), and rational rounding gets harder
as the degree grows. It is gated off by default (`maxPower = 0`) and opted
into per call via `sos (config := { maxRefutationPower := k })`.

Equality hypotheses are rejected up front, as in `runClosedRefutation`. -/
def runNonnegRefutation (p : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat) := [])
    (maxPower : Nat := 0)
    (maxRoundingDenomLog2 : Nat := 66) (maxDepth : Nat := 0)
    (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) :
    IO (Option (Nat × Certificate n)) := do
  if !ps.isEmpty then return none
  let augGs := gs ++ [-p]
  for i in [1:maxPower + 1] do
    let target : CMvPolynomial n Rat := -((-p) ^ i)
    let goal : Goal n := .closed target
    match (← runFeasibilitySearch target augGs ps goal maxRoundingDenomLog2
        (maxDepth := maxDepth) (basisStrategy := basisStrategy)
        (maxSubsetCardinality := maxSubsetCardinality)) with
    | some cert => return some (i, cert)
    | none => pure ()
  return none

/-- Closed/infeasibility search dispatcher. Owns the `Goal → target`
translation (`p` for `.closed`, `-1` for `.infeasible`). Strict
positivity has its own entry point: `runStrict`; the `.strict` arm
here is a defensive `none` for direct callers (the tactic surface
routes `.strict` goals straight to `runStrict`). -/
def runSearch (goal : Goal n) (gs : List (CMvPolynomial n Rat))
    (ps : List (CMvPolynomial n Rat) := [])
    (maxRoundingDenomLog2 : Nat := 66) (maxDepth : Nat := 0)
    (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) :
    IO (Option (Certificate n)) := do
  match goal with
  | .closed p   =>
    runFeasibilitySearch p gs ps goal maxRoundingDenomLog2 maxDepth basisStrategy
      maxSubsetCardinality
  | .infeasible =>
    runFeasibilitySearch (-1) gs ps goal maxRoundingDenomLog2 maxDepth basisStrategy
      maxSubsetCardinality
  | .strict ..  => return none

end SOS.Search
