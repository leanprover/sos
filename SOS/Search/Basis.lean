/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Monomial bases for the certificate search: dense bases, half-Newton-polytope
pruning, the multiplier and cofactor basis sizes, and the enumeration of
products of hypotheses (Schmüdgen preordering blocks).
-/
import SOS.Gram
import SOS.RatSimplex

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

Cheapest first:
1. **Support membership.** If `2·m` is an exponent of `target`, accept.
2. **Degree range.** Total degree is linear, so `deg(2·m)` must lie
   between the least and greatest degrees of the support.
3. **Coordinatewise bounds.** Each `2·m[i]` must lie between the least
   and greatest `i`-th exponents of the support.
4. **Exact LP feasibility.** Otherwise, solve the membership LP via
   Phase-1 simplex over `Rat`.

Empty support means `target = 0`; we conservatively return `false`
(no σ₀ basis monomial admissible). -/
def isInHalfNewton (target : CMvPolynomial n Rat) (m : CMvMonomial n) :
    Bool := Id.run do
  let targetMonos : Array (CMvMonomial n) := target.monomials.toArray
  if targetMonos.isEmpty then return false
  let m2 : CMvMonomial n := Hex.Mono.mul m m
  -- an exponent of the support is in its hull
  if target.coeff m2 != 0 then return true
  -- total degree is linear, so it must lie in the support's degree range
  let deg (e : CMvMonomial n) : Nat := (List.range n).foldl (fun s i => s + e[i]!) 0
  let d2 := deg m2
  let degs := targetMonos.map deg
  if d2 > degs.foldl max 0 || d2 < degs.foldl min degs[0]! then return false
  let maxExp := coordwiseMaxSupportExp n targetMonos
  for i in [0:n] do
    if 2 * m[i]! > maxExp[i]! then return false
    if targetMonos.all (fun t => t[i]! > 2 * m[i]!) then return false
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
  -- with no hypotheses `σ₀(0) = target(0)`, so a zero constant term rules
  -- out the constant monomial; with hypotheses the multipliers can cancel it
  let σ₀Basis :=
    if target.coeff (zeroMono n) = 0 && gs.isEmpty && ps.isEmpty then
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

end SOS.Search
