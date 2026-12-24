/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

One certificate shape at a time: the search options, the shape for a
relaxation depth, preordering cardinality and basis strategy, the
rounding schedule, the symmetries imposed, and a log of every attempt
(reported when the search fails).
-/
import SOS.Search.Basis
import SOS.Symmetry

namespace SOS.Search

open CPoly

variable {n : Nat}

/-- How hard to search. -/
structure Options where
  /-- base-2 logarithm of the largest rounding denominator -/
  maxRoundingDenomLog2 : Nat := 66
  /-- smallest relaxation depth to try; positive only when resuming a
  search that already tried the lower depths -/
  minDepth : Nat := 0
  /-- largest relaxation depth: extra degree for every multiplier basis -/
  maxDepth : Nat := 0
  /-- basis for `σ₀` -/
  basisStrategy : BasisStrategy := .newton
  /-- largest number of hypotheses multiplied together in one block -/
  maxSubsetCardinality : Nat := 1
  deriving Inhabited

/-! ### The attempt log -/

/-- One matrix inequality the search tried. -/
structure Attempt where
  /-- which proof route (`"closed"`, `"strict"`, `"refutation"`, …) -/
  route : String
  depth : Nat
  /-- largest number of hypotheses multiplied together -/
  card : Nat
  /-- whether the `σ₀` basis was pruned -/
  pruned : Bool
  /-- block sizes and number of parameters of the matrix inequality -/
  sizes : Array Nat
  params : Nat
  outcome : String
  /-- wall-clock milliseconds -/
  ms : Nat
  deriving Inhabited, Repr

abbrev Log := IO.Ref (Array Attempt)

/-- A short account of a failed search: for each route, the outcomes at
each depth, with runs of depths that ended the same way merged. -/
def summarize (log : Array Attempt) : Array String := Id.run do
  let mut routes : Array String := #[]
  for a in log do
    if !routes.contains a.route then routes := routes.push a.route
  let mut out : Array String := #[]
  for r in routes do
    let as := log.filter (·.route == r)
    let mut depths : Array Nat := #[]
    for a in as do
      if !depths.contains a.depth then depths := depths.push a.depth
    -- the distinct outcomes at each depth, in order
    let perDepth : Array (Nat × String) := depths.map fun d => Id.run do
      let mut os : Array String := #[]
      for a in as do
        if a.depth == d && !os.contains a.outcome then os := os.push a.outcome
      return (d, "; ".intercalate os.toList)
    let mut parts : Array String := #[]
    let mut i := 0
    while i < perDepth.size do
      let (d0, o) := perDepth[i]!
      let mut j := i
      while j + 1 < perDepth.size && perDepth[j + 1]!.2 == o do j := j + 1
      let d1 := perDepth[j]!.1
      parts := parts.push (if d0 == d1 then s!"depth {d0}: {o}" else s!"depths {d0}–{d1}: {o}")
      i := j + 1
    out := out.push s!"{r}: {", ".intercalate parts.toList}"
  return out

/-! ### Shapes -/

/-- The rounding schedule: the denominators of the problem data first,
then `SOS.Numeric.defaultDenominators`, all capped at `2 ^ maxLog2`. -/
def roundingSchedule (target : CMvPolynomial n Rat)
    (gs ps : List (CMvPolynomial n Rat)) (maxLog2 : Nat) : List Nat :=
  let first := polyDenom target :: (gs.map polyDenom ++
    gs.map (fun g => polyDenom (target * g)) ++ ps.map polyDenom)
  ((first ++ SOS.Numeric.defaultDenominators).filter (· ≤ 2 ^ maxLog2)).eraseDups

/-- Symmetries are imposed on problems with hypotheses only above this
many Gram unknowns: below it the solve is cheap anyway, and symmetric
certificates have more terms for the kernel to check. -/
def symmetryThreshold : Nat := 200

/-- The block permutation induced by a hypothesis permutation `τ`, if
every block maps to a block. -/
def blockPermutation (blocks : Array (BlockSpec n)) (τ : Array Nat) : Option (Array Nat) := do
  let index : Std.HashMap (List Nat) Nat :=
    (Array.range blocks.size).foldl (fun m b => m.insert blocks[b]!.idxs b) {}
  blocks.mapM fun b => index[(b.idxs.map (τ[·]!)).mergeSort]?

/-- The certificate shape for one relaxation depth, preordering
cardinality and basis strategy. -/
def shape (target : CMvPolynomial n Rat) (gs ps : List (CMvPolynomial n Rat))
    (extraDeg : Nat) (strategy : BasisStrategy) (maxCard : Nat)
    (symmetries : Array (Array Nat × Array Nat) := #[]) (slack := false) :
    GramProblem n := Id.run do
  -- with a slack, the basis must allow the constant `λ`
  let basisTarget :=
    if slack && target.coeff (zeroMono n) = 0 then target - CMvPolynomial.C 1 else target
  -- high-degree monomials first keeps the LDLᵀ factors sparse
  let blocks := (buildBlocks basisTarget gs ps extraDeg strategy maxCard).map
    fun b => { b with basis := b.basis.reverse }
  let G : GramProblem n :=
    { target, blocks, eqSpecs := buildEqCofactorSpecs target gs ps extraDeg, slack }
  if symmetries.isEmpty then return G
  if !(gs.isEmpty && ps.isEmpty) && G.numVars < symmetryThreshold then return G
  let syms := symmetries.filterMap fun (π, τ) => (blockPermutation blocks τ).map (π, ·)
  return { G with symmetries := syms }

/-- The basis strategies to try at basis degree `basisDeg`: the pruned
basis first when it is genuinely smaller, then the dense one. -/
def basisStrategies (target : CMvPolynomial n Rat) (strategy : BasisStrategy)
    (pruneAllowed : Bool) (basisDeg : Nat) (unconstrained : Bool) : List BasisStrategy :=
  let fullBasisSize := (monomialsUpTo n basisDeg).size
  -- for visibly dense targets pruning rarely shrinks the basis, and the
  -- membership tests cost an exact LP per monomial
  if !pruneAllowed || 4 * target.monomials.length ≥ fullBasisSize then [.dense]
  else
    let pruned := strategy.basisAt target basisDeg
    let post := if target.coeff (zeroMono n) = 0 && unconstrained then pruned.filter (· ≠ zeroMono n) else pruned
    if post.size < fullBasisSize then [strategy, .dense] else [.dense]

/-- The preordering cardinalities to try at each depth: Putinar
(single hypotheses) first, then products up to the cap. -/
def cardinalitySchedule (gs : List (CMvPolynomial n Rat)) (maxCard : Nat) :
    List Nat :=
  let fullCap := min maxCard gs.length
  if fullCap ≤ 1 then [1] else [1, fullCap]

/-- Solve one shape, and log the attempt. -/
def attempt (log : Log) (route : String) (depth card : Nat) (strategy : BasisStrategy)
    (G : GramProblem n) (goal : Goal n) (gs ps : List (CMvPolynomial n Rat))
    (cfg : LMI.Config) : IO (GramOutcome n) := do
  let t0 ← IO.monoMsNow
  let (o, sizes, params) := G.solveStats goal gs ps cfg
  let t1 ← IO.monoMsNow
  log.modify (·.push { route, depth, card, pruned := strategy != .dense, sizes, params,
                       outcome := o.describe, ms := t1 - t0 })
  return o

end SOS.Search
