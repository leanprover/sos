/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

SDP encoding (HexMvPoly polynomials → `CSDP.Problem`), rational
rounding of the float Gram-matrix solution, and the top-level
`runSearch` driver.

Closed positivity and infeasibility go through the feasibility SDP
(`runFeasibilitySearch`); strict positivity goes through `runStrict`,
which adds a slack variable to the SDP via the `.lpSlack` mode of
`buildSdp`, reads back `λ*` from CSDP, and re-solves `p − ε ≥ 0` for
`ε = 2^-k` near `λ*`.

**Encoding (Putinar form).** For a target polynomial `t` (= `p` for
closed, `-1` for infeasibility) over constraints `{gᵢ ≥ 0}` (with
`g₀ = 1`):

* One SDP block per multiplier:
  - block 0  = σ₀ Gram matrix (size `|z₀|`, where `z₀` enumerates
    monomials of total degree ≤ ⌈deg(t)/2⌉).
  - block i+1 = σᵢ Gram matrix for `gᵢ` (size `|zᵢ|`, monomials of
    total degree ≤ ⌈max(0, deg(t) − deg(gᵢ))/2⌉; minimum 1 to
    always include the constant monomial).
* Decision variables = upper-triangle entries of each Gram matrix.
* For each monomial `m` in the *union* of `support t ∪ support
  (z_b[j]·z_b[k]·g_b)`, one CSDP equality constraint:
    `coef_m(t) = Σ_b Σ_{j ≤ k} Q_b[j,k] · coef_m(z_b[j]·z_b[k]·g_b)`
  with `g_0 = 1`. We emit upper-triangle `A` entries `Aⱼₖ = coef_m(zⱼ·zₖ·g_b)`
  directly (no halving): CSDP's `op_a` doubles off-diagonal sparse
  entries against symmetric `X`, so `tr(A·X)` expands to
  `Σⱼ Aⱼⱼ Xⱼⱼ + 2 Σⱼ<k Aⱼₖ Xⱼₖ` which matches the constraint above.
* Cost matrix `C = 0` (feasibility).
* Float Gram matrices come back in `Solution.X`. We round each to
  rationals over a denominator schedule, then verify the resulting
  certificate exactly via `Certificate.checks`.
-/
import SOS.Certificate
import SOS.EqElim
import SOS.LDL
import SOS.RatLinAlg
import SOS.RatSimplex
import SOS.Symmetry
import CSDP
import SOS.Numeric.SDPText

namespace SOS.Search

open CPoly

/-! ### Recording SDP problems (temporary)

When the environment variable `SOS_RECORD_SDP` names a directory, every
problem sent to CSDP is also written there in the `SOS.Numeric.SDPText`
format. This feeds the benchmark comparing CSDP with the pure-Lean
solver, and goes away with CSDP. -/

/-- The data of a CSDP problem, 0-based. -/
def csdpToData (p : CSDP.Problem) : SOS.Numeric.SDPData :=
  let shapes := p.blockSizes.map fun s =>
    if s < 0 then { n := (-s).toNatClampNeg, diag := true } else { n := s.toNatClampNeg }
  let cEnts : Array SOS.Numeric.SDPEntry := p.c.map fun t =>
    (none, t.block.toNat - 1, t.row.toNat - 1, t.col.toNat - 1, t.value)
  let aEnts : Array SOS.Numeric.SDPEntry := p.a.map fun t =>
    (some (t.constraint.toNat - 1), t.block.toNat - 1, t.row.toNat - 1, t.col.toNat - 1, t.value)
  { shapes, m := p.b.size, a := ⟨p.b⟩, ents := cEnts ++ aEnts }

private unsafe def solveRecordedImpl (p : CSDP.Problem) : CSDP.Solution :=
  unsafeBaseIO do
    if let some dir ← IO.getEnv "SOS_RECORD_SDP" then
      let txt := (csdpToData p).toText
      let _ ← (IO.FS.writeFile (System.FilePath.mk dir / s!"{hash txt}.sdp") txt).toBaseIO
    return CSDP.solve p

/-- `CSDP.solve`, recording the problem when asked to. -/
@[implemented_by solveRecordedImpl]
def solveRecorded (p : CSDP.Problem) : CSDP.Solution := CSDP.solve p

variable {n : Nat}

/-! ### Polynomial denominator -/

/-- The least common multiple of the denominators of all (non-zero)
coefficients of `p`. The true Gram matrix realising `σ = zᵀ Q z = p`
has rational entries whose denominators divide this; using it as a
rounding grid lets the rounder land on the exact rational matrix
when CSDP returns a near-true float solution. -/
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

/-- Harrison's `newton_polytope` basis order for pure SOS search. It
enumerates the rectangular per-variable half-degree box, filters by
half-Newton membership, and reverses the result so high-degree terms
come first and the constant monomial is last. The order matters for the
Harrison-style sparse eliminator used by the symmetry-reduced path. -/
private def harrisonNewtonBasis (target : CMvPolynomial n Rat) :
    Array (CMvMonomial n) := Id.run do
  if target.monomials.isEmpty then return #[]
  let mut bounds : Array Nat := Array.replicate n 0
  for m in target.monomials do
    for i in [0:n] do
      let b := ((m[i]! + 1) / 2)
      if bounds[i]! < b then
        bounds := bounds.set! i b
  let rec go (fuel i : Nat) (acc : Array Nat) :
      Array (CMvMonomial n) :=
    if fuel = 0 then
      #[Vector.ofFn fun (j : Fin n) => acc[j.val]?.getD 0]
    else if i = n then
      #[Vector.ofFn fun (j : Fin n) => acc[j.val]?.getD 0]
    else Id.run do
      let mut out : Array (CMvMonomial n) := #[]
      for e in [0:(bounds[i]?.getD 0) + 1] do
        out := out ++ go (fuel - 1) (i + 1) (acc.push e)
      return out
  (go (n + 1) 0 #[]).filter (fun m => isInHalfNewton target m) |>.reverse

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

/-- Per-block data: the subset of constraint indices `idxs ⊆ [0, |gs|)`
this block represents, the monomial basis, and the multiplier polynomial
`∏_{i ∈ idxs} gs[i]`. The empty subset corresponds to the σ₀ block with
multiplier `1`; singletons `[i]` correspond to the Putinar σᵢ blocks;
higher cardinalities are Schmüdgen-style preordering blocks. -/
structure BlockSpec (n : Nat) where
  idxs : List Nat := []
  basis : Array (CMvMonomial n)
  multiplier : CMvPolynomial n Rat

instance : Inhabited (BlockSpec n) where
  default := { idxs := [], basis := #[], multiplier := CMvPolynomial.C 0 }

namespace BlockSpec
@[inline] def size (b : BlockSpec n) : Nat := b.basis.size
end BlockSpec

/-- Per-equality cofactor data: basis of monomials and the equality
polynomial `pⱼ`. The cofactor coefficients are unrestricted in sign
and encoded via two LP diagonal blocks (`x⁺`, `x⁻`) downstream. -/
structure EqCofactorSpec (n : Nat) where
  basis  : Array (CMvMonomial n)
  eqPoly : CMvPolynomial n Rat

instance : Inhabited (EqCofactorSpec n) where
  default := { basis := #[], eqPoly := CMvPolynomial.C 0 }

namespace EqCofactorSpec
@[inline] def size (e : EqCofactorSpec n) : Nat := e.basis.size
end EqCofactorSpec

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

/-! ### Rational ↔ Float -/

@[inline] def ratToFloat (q : Rat) : Float :=
  Float.ofInt q.num / Float.ofInt q.den

/-! ### Polynomial product accessors -/

/-- For block `b`, compute the polynomial `z_b[j] · z_b[k] · g_b`. -/
private def blockProduct (block : BlockSpec n) (j k : Nat) : CMvPolynomial n Rat :=
  let mj : CMvPolynomial n Rat :=
    CMvPolynomial.monomial block.basis[j]! (1 : Rat)
  let mk : CMvPolynomial n Rat :=
    CMvPolynomial.monomial block.basis[k]! (1 : Rat)
  mj * mk * block.multiplier

/-! ### Cached block products

Each `(block, j, k)` triple's `blockProduct` is consumed twice during
SDP construction: once to collect the union of monomials, and once to
emit the CSDP `A`-matrix triples. Computing the products and walking
their supports once is cheaper, especially as block sizes grow. -/

/-- One cached `(block, j, k)` product as its sparse support.
`support` lists the (monomial, coefficient) pairs with non-zero
coefficient. -/
structure CachedProduct (n : Nat) where
  blockIdx : Nat
  j        : Nat
  k        : Nat
  support  : Array (CMvMonomial n × Rat)

/-- One cached `(equality j, basis index b)` product `monomial_b · pⱼ`
as its sparse support. -/
structure CachedEqProduct (n : Nat) where
  eqIdx    : Nat
  basisIdx : Nat
  support  : Array (CMvMonomial n × Rat)

/-- Compute `monomial_b · pⱼ` as a polynomial. -/
private def eqProduct (spec : EqCofactorSpec n) (b : Nat) :
    CMvPolynomial n Rat :=
  let mb : CMvPolynomial n Rat := CMvPolynomial.monomial spec.basis[b]! (1 : Rat)
  mb * spec.eqPoly

/-! ### CSDP problem construction -/

/-- Which SDP we're building.

* `.feasibility (useTraceCost := true)` (default for closed positivity):
  cost matrix `C` is the identity on every σ-block, so CSDP maximises
  `tr(X)`. Harrison's HOL Light convention; required to make CSDP
  converge on near-rank-deficient SDPs.
* `.feasibility (useTraceCost := false)` (infeasibility certificates):
  `C = 0`. The trace objective interacts badly with CSDP's homogeneous
  self-dual embedding on infeasibility (CSDP declares "dual infeasible"
  on what is otherwise a feasible problem).
* `.lpSlack` (strict positivity): adds a `1×1` PSD λ-block (so `λ ≥ 0`),
  attaches `+1·λ` to the constant-monomial equality, and asks CSDP to
  maximise λ via cost `+1` on the λ-block diagonal. The direction is
  empirically irrelevant for the trace regularisation in `.feasibility`,
  but the LP-slack direction must be `max` so `runStrict` can read back
  `λ*` as the largest admissible slack. -/
inductive SdpMode where
  /-- Feasibility encoding `target = σ₀ + Σᵢ σᵢ · gᵢ`. -/
  | feasibility (useTraceCost : Bool := true)
  /-- LP-slack encoding for strict positivity: certifies `target − λ ≥ 0`
  with `λ ≥ 0` as a decision variable and asks CSDP to maximise `λ`. -/
  | lpSlack
  deriving Inhabited

/-- Build the SDP encoding `target = σ₀ + Σᵢ σᵢ · gᵢ + Σⱼ qⱼ · pⱼ`
for the chosen `mode`. The equality list `ps` may be empty (the
ordinary Putinar case). Returns the CSDP problem, the σ-block specs,
the equality cofactor specs (empty when `ps = []`), the monomial
array, and (for `.lpSlack`) the 0-based index of the λ block in
`Solution.X`.

Equality cofactors. Each `qⱼ` is `Σ_b cⱼ_b · monomial_b` with `cⱼ_b`
free in sign. Encode `cⱼ_b = x⁺ᵢ − x⁻ᵢ` and require `x⁺ ≥ 0`, `x⁻ ≥ 0`:
two diagonal LP blocks of width `Σⱼ |basisⱼ|`. Trace cost gives these
blocks zero weight — otherwise the objective drives `x⁺` and `x⁻` to
infinity together. -/
def buildSdp (target : CMvPolynomial n Rat) (gs : List (CMvPolynomial n Rat))
    (mode : SdpMode := .feasibility) (ps : List (CMvPolynomial n Rat) := [])
    (extraDeg : Nat := 0) (strategy : BasisStrategy := .dense)
    (maxSubsetCardinality : Nat := 1) :
    CSDP.Problem × Array (BlockSpec n) × Array (EqCofactorSpec n) ×
      Array (CMvMonomial n) × Option Nat :=
  let σBlocks := buildBlocks target gs ps extraDeg strategy maxSubsetCardinality
  let eqSpecs := buildEqCofactorSpecs target gs ps extraDeg
  let hasEqs := !ps.isEmpty
  let cumOffsets : Array Nat := Id.run do
    let mut offsets : Array Nat := #[]
    let mut acc : Nat := 0
    for spec in eqSpecs do
      offsets := offsets.push acc
      acc := acc + spec.size
    return offsets
  let totalCofactorWidth : Nat :=
    eqSpecs.foldl (fun acc s => acc + s.size) 0
  -- Block layout: [σ-blocks…, (x⁺, x⁻ if eqs), (λ if .lpSlack)].
  let xPosBlockIdx : Nat := σBlocks.size
  let xNegBlockIdx : Nat := σBlocks.size + 1
  let lambdaBlockIdx? : Option Nat :=
    match mode with
    | .lpSlack => some (σBlocks.size + (if hasEqs then 2 else 0))
    | _        => none
  let σBlockSizes := σBlocks.map fun b => Int32.ofNat b.size
  let withEqsSizes : Array Int32 :=
    if hasEqs then
      σBlockSizes
        |>.push (-(Int32.ofNat totalCofactorWidth))
        |>.push (-(Int32.ofNat totalCofactorWidth))
    else σBlockSizes
  let blockSizes : Array Int32 :=
    match mode with
    | .lpSlack => withEqsSizes.push 1
    | _        => withEqsSizes
  let constMono := zeroMono n
  -- One pass: cache σ-block and eq-cofactor products, accumulate the
  -- monomial union, build a (monomial → index) lookup.
  let (cached, cachedEq, monos, monoIndex) :
      Array (CachedProduct n) × Array (CachedEqProduct n) ×
        Array (CMvMonomial n) ×
        Std.TreeMap (CMvMonomial n) Nat compare :=
    Id.run do
      let mut monos : Array (CMvMonomial n) := #[]
      let mut monoIndex : Std.TreeMap (CMvMonomial n) Nat compare := {}
      match mode with
      | .lpSlack =>
        monoIndex := monoIndex.insert constMono 0
        monos := monos.push constMono
      | _ => pure ()
      for m in target.monomials do
        if !monoIndex.contains m then
          monoIndex := monoIndex.insert m monos.size
          monos := monos.push m
      let mut cached : Array (CachedProduct n) := #[]
      for blockIdx in [0:σBlocks.size] do
        let block := σBlocks[blockIdx]!
        let bsize := block.size
        for j in [0:bsize] do
          for k in [j:bsize] do
            let prod := blockProduct block j k
            let mut support : Array (CMvMonomial n × Rat) := #[]
            for m in prod.monomials do
              let c := prod.coeff m
              if c ≠ 0 then
                support := support.push (m, c)
                if !monoIndex.contains m then
                  monoIndex := monoIndex.insert m monos.size
                  monos := monos.push m
            cached := cached.push { blockIdx, j, k, support }
      let mut cachedEq : Array (CachedEqProduct n) := #[]
      for eqIdx in [0:eqSpecs.size] do
        let spec := eqSpecs[eqIdx]!
        for b in [0:spec.size] do
          let prod := eqProduct spec b
          let mut support : Array (CMvMonomial n × Rat) := #[]
          for m in prod.monomials do
            let c := prod.coeff m
            if c ≠ 0 then
              support := support.push (m, c)
              if !monoIndex.contains m then
                monoIndex := monoIndex.insert m monos.size
                monos := monos.push m
          cachedEq := cachedEq.push { eqIdx, basisIdx := b, support }
      return (cached, cachedEq, monos, monoIndex)
  let b : Array Float := monos.map fun m => ratToFloat (target.coeff m)
  let aTriples : Array CSDP.ConstraintTriple := Id.run do
    let mut acc : Array CSDP.ConstraintTriple := #[]
    for cp in cached do
      for (m, c) in cp.support do
        let monoIdx := monoIndex[m]!
        acc := acc.push
          { constraint := UInt32.ofNat (monoIdx + 1)
            block := UInt32.ofNat (cp.blockIdx + 1)
            row := UInt32.ofNat (cp.j + 1)
            col := UInt32.ofNat (cp.k + 1)
            value := ratToFloat c }
    -- Cofactor LP: contribution `cⱼ_b · coef_m(monomial_b · pⱼ)` with
    -- `cⱼ_b = x⁺[idx] − x⁻[idx]`, so emit two diagonal entries per
    -- monomial: `+coef` on the x⁺ block, `−coef` on the x⁻ block.
    for cp in cachedEq do
      let idx : Nat := cumOffsets[cp.eqIdx]! + cp.basisIdx
      for (m, c) in cp.support do
        let monoIdx := monoIndex[m]!
        let cFloat := ratToFloat c
        acc := acc.push
          { constraint := UInt32.ofNat (monoIdx + 1)
            block := UInt32.ofNat (xPosBlockIdx + 1)
            row := UInt32.ofNat (idx + 1)
            col := UInt32.ofNat (idx + 1)
            value := cFloat }
        acc := acc.push
          { constraint := UInt32.ofNat (monoIdx + 1)
            block := UInt32.ofNat (xNegBlockIdx + 1)
            row := UInt32.ofNat (idx + 1)
            col := UInt32.ofNat (idx + 1)
            value := -cFloat }
    -- LP-slack: append `+1·λ` on the constant-monomial equality.
    if let some lambdaBlockIdx := lambdaBlockIdx? then
      let constMonoIdx := monoIndex[constMono]!
      acc := acc.push
        { constraint := UInt32.ofNat (constMonoIdx + 1)
          block := UInt32.ofNat (lambdaBlockIdx + 1)
          row := 1, col := 1, value := 1.0 }
    return acc
  -- Cost matrix: trace cost on σ-blocks only. The cofactor LP blocks
  -- must have zero cost — `tr` would drive `x⁺` and `x⁻` to infinity
  -- together. CSDP maximises `tr(C·X)`. See `SdpMode`.
  let cTriples : Array CSDP.Triple :=
    match mode, lambdaBlockIdx? with
    | .feasibility true, _ => Id.run do
      let mut acc : Array CSDP.Triple := #[]
      for blockIdx in [0:σBlocks.size] do
        let block := σBlocks[blockIdx]!
        for j in [0:block.size] do
          acc := acc.push
            { block := UInt32.ofNat (blockIdx + 1)
              row   := UInt32.ofNat (j + 1)
              col   := UInt32.ofNat (j + 1)
              value := 1.0 }
      return acc
    | .feasibility false, _ => #[]
    | .lpSlack, some lambdaBlockIdx => #[
      { block := UInt32.ofNat (lambdaBlockIdx + 1), row := 1, col := 1,
        value := 1.0 }]
    | .lpSlack, none => #[]  -- unreachable; lambdaBlockIdx? is `some` in .lpSlack
  let problem : CSDP.Problem :=
    { blockSizes := blockSizes
      b := b
      c := cTriples
      a := aTriples
      constantOffset := 0.0 }
  (problem, σBlocks, eqSpecs, monos, lambdaBlockIdx?)

/-! ### Denominator schedule for rational rounding -/

/-- Schedule of denominators tried by the rational rounder, exactly
Harrison's `sos.ml` `find_rounding`: `map num (1--31) @ map pow2 (5--66)`,
i.e. the integers `[1..31]` followed by the pure powers of two
`2^5, 2^6, …, 2^66` (`sos.ml:1085-1086`, `sos.ml:1564-1565`).

`SOS.Search.niceRound` (and the exact-rational path it falls back to
above `2^48`) handles candidates at this scale without saturation
(PR #71). The `maxRoundingDenomLog2` field of `SOS.Config` (see
`SOS/Tactic.lean`) filters the candidate list — schedule entries,
`polyDenom target`, constraint denoms, and cross denoms — against the
cap `2 ^ maxRoundingDenomLog2` (default exponent `66`, i.e. `2^66`,
matching Harrison). -/
def niceDenominators : List Rat :=
  let smalls : List Rat :=
    (List.range 31).map (fun i : Nat => Rat.ofInt (Int.ofNat (i + 1)))
  let bigs : List Rat :=
    (List.range 62).map (fun i : Nat => (2 : Rat) ^ (i + 5))
  smalls ++ bigs

/-- Exact rational value of a finite, non-NaN `Float`. Decomposes `x`
as `s * 2^i` with `s ∈ [0.5, 1)` (via `frExp`), then multiplies the
significand by `2^53` so the mantissa becomes an exact integer below
`2^53` (within `Float.toUInt64`'s safe range). The result is a `Rat`
that equals `x` exactly. Returns `0` on non-finite input — callers
should not feed NaN/Inf, but a defensive default keeps the rounder
total. -/
private def floatToRatExact (x : Float) : Rat :=
  if !x.isFinite then 0
  else if x == 0.0 then 0
  else
    let absx : Float := if x < 0 then -x else x
    let (s, i) := absx.frExp
    -- `s.scaleB 53 = s * 2^53`. Since `|s| < 1`, this is an exact
    -- integer of absolute value `< 2^53`, well within `UInt64`.
    let mantissa : Nat := (s.scaleB 53).toUInt64.toNat
    let e : Int := i - 53
    let absRat : Rat :=
      if e ≥ 0 then (mantissa : Rat) * ((2 : Rat) ^ e.toNat)
      else (mantissa : Rat) / ((2 : Rat) ^ (-e).toNat)
    if x < 0 then -absRat else absRat

/-- Round-half-away-from-zero on a rational, returning the nearest
integer. For `q = num/den` with `den > 0`, `|⌊|q| + 1/2⌋ = (2·|num| +
den) / (2·den)` (floor division on positive arguments). -/
private def roundHalfAwayFromZero (q : Rat) : Int :=
  let absNum : Nat := q.num.natAbs
  let den : Nat := q.den
  let absRound : Nat := (2 * absNum + den) / (2 * den)
  if q.num < 0 then -(absRound : Int) else (absRound : Int)

/-- Round a single float to the nearest rational at denominator `d`,
using round-half-away-from-zero on the numerator.

Hybrid implementation: when `d` is an integer well within `Float`'s
53-bit mantissa, falls back to the fast `Float`-arithmetic path (the
common case — `niceDenominators` entries up to `2^48` and the
typical bounded CSDP Gram entries all land here). For larger `d`,
switches to exact rational arithmetic via `floatToRatExact` to avoid
the silent `Float.toUInt64` saturation that the fast path suffers
above `2^64`. -/
def niceRound (d : Rat) (x : Float) : Rat :=
  if d.den == 1 && d.num.natAbs ≤ (1 <<< 48 : Nat) then
    -- Fast Float path: `x * d` fits in `Float`'s mantissa for any
    -- CSDP-bounded `x` with several bits of headroom, and the
    -- `Float.toUInt64` conversion stays well below saturation.
    let dFloat : Float := ratToFloat d
    let nSigned : Int :=
      if x < 0 then -(((-x) * dFloat + 0.5).toUInt64.toNat : Int)
      else (x * dFloat + 0.5).toUInt64.toNat
    (nSigned : Rat) / d
  else
    -- Exact rational path. Slower (Rat multiplication at ~`2^53`
    -- denominators) but correct for arbitrarily large `d`.
    let xRat : Rat := floatToRatExact x
    let n : Int := roundHalfAwayFromZero (xRat * d)
    (n : Rat) / d

/-! ### Decoding `Solution.X` -/

/-- Extract the upper-triangle of a column-major n×n SDP block as a flat
`Array Rat` after rational rounding. The CSDP `.sdp` block stores
column-major, so element `(row, col)` is at index `col * n + row`. -/
def decodeSdpBlock (denom : Rat) (n : Nat) (entries : FloatArray) :
    Option (Array Rat) := Id.run do
  if entries.size ≠ n * n then return none
  let mut acc : Array Rat := #[]
  for i in [0:n] do
    for j in [i:n] do
      let v := entries.get! (j * n + i)
      acc := acc.push (niceRound denom v)
  return some acc

/-- Decode the full primal solution into per-block rational Gram matrices. -/
def decodeSolution (sol : CSDP.Solution) (denom : Rat) :
    Option (Array (Array Rat)) := Id.run do
  let mut acc : Array (Array Rat) := #[]
  for b in sol.X do
    match b with
    | .sdp n entries =>
      let some block := decodeSdpBlock denom n entries | return none
      acc := acc.push block
    | .diag n entries =>
      -- Defensive: the SDP builders use non-negative block sizes, so CSDP
      -- never returns `.diag` blocks for this encoding. Handle them as
      -- 1×1 sub-Grams in case the encoding changes.
      if entries.size ≠ n then return none
      let mut diag : Array Rat := #[]
      for i in [0:n] do
        diag := diag.push (niceRound denom (entries.get! i))
      acc := acc.push diag
  return some acc

/-! ### Pre-CSDP matrix conditioning

Harrison's `scale_then` (`sos.ml:634`) preconditions the SDP before CSDP
by scaling the constraint matrices and the LP cost vector by *independent*
powers of two so each lands near `2^20`. We mirror this in our primal
encoding by choosing two shifts: `shiftAC` for the constraint matrices
`Aᵢ` (and the cost matrix `C`), and `shiftB` for the RHS `b`. Both are
computed so the corresponding entries land near `2^20` after scaling.

Under `Aᵢ → 2^shiftAC · Aᵢ`, `b → 2^shiftB · b` (`C → 2^shiftAC · C`),
the new constraint reads
  `tr(2^shiftAC · Aᵢ · X') = 2^shiftB · bᵢ`
i.e. `tr(Aᵢ · X') = 2^(shiftB − shiftAC) · bᵢ`. By linearity in `b`,
the scaled optimum is `X' = 2^(shiftB − shiftAC) · X*`, so we recover
`X* = 2^(shiftAC − shiftB) · X'` before the rational rounder runs.

When `shiftAC = shiftB` the scaling is uniform (an SDP equivalence,
`X*` preserved theoretically) and the post-multiply is a no-op. This
is the common case — typical targets have `Aᵢ` entries `0`/`1` and `b`
entries `O(1)`, both shifted to `2^20`. Targets like `sos.ml:1829`
with target coefficients spanning `100..6800` get `shiftAC = 20` but
`shiftB = 7`, so CSDP sees a problem where the scaled optimum sits in
a moderate magnitude band — better-conditioned but not, on its own,
sufficient to close every `PURE_SOS` rounding miss. Treat this as
groundwork rather than a complete fix for the conditioning-flagged
FIXMEs (see issue #36's "Why this also matters" note). -/

/-- Largest absolute value over a single component of the SDP data. -/
private def maxA (problem : CSDP.Problem) : Float := Id.run do
  let mut m : Float := 0.0
  for t in problem.a do
    let v := t.value.abs
    if v > m then m := v
  return m

private def maxB (problem : CSDP.Problem) : Float := Id.run do
  let mut m : Float := 0.0
  for x in problem.b do
    let v := x.abs
    if v > m then m := v
  return m

private def maxC (problem : CSDP.Problem) : Float := Id.run do
  let mut m : Float := 0.0
  for t in problem.c do
    let v := t.value.abs
    if v > m then m := v
  return m

/-- Power-of-two shift bringing `entry` near `2^20`, clamped to
`[-30, +30]` so a wild value (zero, inf, NaN) can't blow the exponent.
Returns `0` (no-op) when `entry` is non-positive or non-finite. -/
private def chooseShift (entry : Float) : Int :=
  if entry ≤ 0.0 then 0
  else if entry.isNaN || entry.isInf then 0
  else
    let logRatio : Float := Float.log entry / Float.log 2.0
    -- `⌈x⌉` via `−⌊−x⌋`; convert through Int64.
    let ceilLog : Int := (-((-logRatio).floor.toInt64.toInt))
    let s : Int := 20 - ceilLog
    if s < -30 then -30 else if s > 30 then 30 else s

/-- `2^shift` as a `Float`. Implemented via `Float.pow` with the
exponent cast through `Float.ofInt`, which is exact for the clamped
range `[-30, 30]`. -/
private def pow2Float (shift : Int) : Float :=
  Float.pow 2.0 (Float.ofInt shift)

/-- Apply `(shiftAC, shiftB)` to a CSDP problem: `Aᵢ` and `C` are
multiplied by `2^shiftAC`, `b` by `2^shiftB`. Returns the scaled
problem and the resulting "X back-shift" — the exponent to multiply
CSDP's returned `X` by to recover `X*` (see the module note above).
Both shifts `0` ⇒ identity. -/
private def conditionProblem (problem : CSDP.Problem) :
    CSDP.Problem × Int :=
  let mA := maxA problem
  let mC := maxC problem
  let shiftAC := chooseShift (if mA > mC then mA else mC)
  let shiftB  := chooseShift (maxB problem)
  if shiftAC = 0 ∧ shiftB = 0 then (problem, 0)
  else
    let sAC := pow2Float shiftAC
    let sB  := pow2Float shiftB
    let problem' : CSDP.Problem := { problem with
        a := problem.a.map fun t => { t with value := t.value * sAC }
        b := problem.b.map (· * sB)
        c := problem.c.map fun t => { t with value := t.value * sAC } }
    (problem', shiftAC - shiftB)

/-- Multiply every Gram entry of `sol.X` by `2^xShift` to reverse the
back-shift accumulated by `conditionProblem`. `xShift = 0` is a no-op. -/
private def unscaleSolution (sol : CSDP.Solution) (xShift : Int) :
    CSDP.Solution :=
  if xShift = 0 then sol
  else
    let s := pow2Float xShift
    let scaleArr (a : FloatArray) : FloatArray := Id.run do
      let mut out : FloatArray := FloatArray.empty
      for i in [0:a.size] do out := out.push (a.get! i * s)
      return out
    let scaleBlock : CSDP.Block → CSDP.Block
      | .sdp n e  => .sdp n (scaleArr e)
      | .diag n e => .diag n (scaleArr e)
    { sol with X := sol.X.map scaleBlock }

/-! ### Top-level search driver -/

/-- Convert a basis of monomials into the `Array (CMvPolynomial n Rat)`
that `LDL.reconstruct` expects. -/
def basisAsPolys (basis : Array (CMvMonomial n)) :
    Array (CMvPolynomial n Rat) :=
  basis.map (fun m => CMvPolynomial.monomial m (1 : Rat))

/-- Decode an equality cofactor from the diagonal LP blocks: for each
basis monomial `m_b` of cofactor `j`, the coefficient is
`x⁺[idx] − x⁻[idx]` where `idx = cumOffset[j] + b`. Returns the
polynomial `qⱼ = Σ_b coef_b · m_b`. -/
def decodeCofactorBlock (eqSpec : EqCofactorSpec n)
    (xPosDiag : Array Rat) (xNegDiag : Array Rat) (offset : Nat) :
    Option (CMvPolynomial n Rat) := Id.run do
  let mut q : CMvPolynomial n Rat := CMvPolynomial.C 0
  for b in [0:eqSpec.size] do
    let some xp := xPosDiag[offset + b]? | return none
    let some xn := xNegDiag[offset + b]? | return none
    let coef := xp - xn
    if coef ≠ 0 then
      q := q + CMvPolynomial.monomial eqSpec.basis[b]! coef
  return some q

/-- Try one denominator: round Gram matrices, reconstruct via LDL,
decode cofactors, build a Certificate, check it. Returns `none` if any
step fails. -/
def tryDenominator (gs : List (CMvPolynomial n Rat))
    (ps : List (CMvPolynomial n Rat))
    (blocks : Array (BlockSpec n)) (eqSpecs : Array (EqCofactorSpec n))
    (sol : CSDP.Solution) (denom : Rat)
    (goal : Goal n) : Option (Certificate n) := Id.run do
  let some Qs := decodeSolution sol denom | return none
  let hasEqs := !ps.isEmpty
  let expectedSize := blocks.size + (if hasEqs then 2 else 0)
  if Qs.size ≠ expectedSize then return none
  let mut sigmas : Array (List Nat × SOSDecomp n) := Array.mkEmpty blocks.size
  for blockIdx in [0:blocks.size] do
    let some block := blocks[blockIdx]? | return none
    let some Q := Qs[blockIdx]? | return none
    let some sigmaTerms :=
      LDL.reconstruct block.size Q (basisAsPolys block.basis)
      | return none
    sigmas := sigmas.push (block.idxs, { terms := sigmaTerms })
  let mut eqCofs : List (CMvPolynomial n Rat) := []
  if hasEqs then
    let some xPosDiag := Qs[blocks.size]? | return none
    let some xNegDiag := Qs[blocks.size + 1]? | return none
    let mut offset : Nat := 0
    let mut acc : Array (CMvPolynomial n Rat) := #[]
    for spec in eqSpecs do
      let some q := decodeCofactorBlock spec xPosDiag xNegDiag offset
        | return none
      acc := acc.push q
      offset := offset + spec.size
    eqCofs := acc.toList
  let cert : Certificate n :=
    { sigmas := sigmas.toList, eqCofs := eqCofs }
  if cert.checks goal gs ps then return some cert
  return none

/-! ### Symmetry-reduced pure SOS path -/

/-- Number of upper-triangle variables in an `N × N` symmetric matrix. -/
@[inline] private def upperTriCount (N : Nat) : Nat := N * (N + 1) / 2

/-- Dense index for an upper-triangle pair `(i,j)`, normalising the pair
first. The order is row-major over `i ≤ j`: `(0,0),(0,1),...,(1,1),...`. -/
private def upperTriIndex (N i j : Nat) : Nat :=
  let a := if i ≤ j then i else j
  let b := if i ≤ j then j else i
  a * N - (a * (a - 1)) / 2 + (b - a)

/-- Inverse of `upperTriIndex`, by bounded search. The matrices involved
in SOS search are small enough that this is cheaper than maintaining a
second encoding throughout the exact elimination code. -/
private def upperTriPair (N idx : Nat) : Nat × Nat := Id.run do
  let mut k := 0
  for i in [0:N] do
    for j in [i:N] do
      if k = idx then return (i, j)
      k := k + 1
  return (0, 0)

/-- Add `delta` to an augmented dense row at variable column `idx`. -/
private def addVarCoeff (row : Array Rat) (idx : Nat) (delta : Rat) :
    Array Rat :=
  row.set! idx (row[idx]! + delta)

/-- Build the exact equality system for a pure SOS Gram matrix:
coefficient-matching equations plus σ₀ Gram symmetry equations. -/
private def symmetricPureEquations (target : CMvPolynomial n Rat)
    (block : BlockSpec n) (symmetries : Array (Array Nat)) :
    Option (Array (Array Rat) × Array (CMvMonomial n)) := Id.run do
  let N := block.size
  let numVars := upperTriCount N
  let mut monos : Array (CMvMonomial n) := #[]
  let mut monoIndex : Std.TreeMap (CMvMonomial n) Nat compare := {}
  for m in target.monomials do
    if !monoIndex.contains m then
      monoIndex := monoIndex.insert m monos.size
      monos := monos.push m
  let mut cached : Array (Nat × Nat × Array (CMvMonomial n × Rat)) := #[]
  for i in [0:N] do
    for j in [i:N] do
      let prod := blockProduct block i j
      let mut support : Array (CMvMonomial n × Rat) := #[]
      for m in prod.monomials do
        let c := prod.coeff m
        if c ≠ 0 then
          support := support.push (m, c)
          if !monoIndex.contains m then
            monoIndex := monoIndex.insert m monos.size
            monos := monos.push m
      cached := cached.push (i, j, support)
  let mut rows : Array (Array Rat) := #[]
  for m in monos do
    let mut row : Array Rat := Array.replicate (numVars + 1) 0
    for (i, j, support) in cached do
      for (m', c) in support do
        if m' = m then
          let factor : Rat := if i = j then 1 else 2
          let idx := upperTriIndex N i j
          row := addVarCoeff row idx (factor * c)
    row := row.set! numVars (target.coeff m)
    rows := rows.push row
  let mut basisIndex : Std.TreeMap (CMvMonomial n) Nat compare := {}
  for i in [0:N] do
    basisIndex := basisIndex.insert block.basis[i]! i
  let mut basisPerms : Array (Array Nat) := #[]
  for π in symmetries do
    let some p := SOS.Symmetry.basisPermutation π block.basis basisIndex
      | return none
    basisPerms := basisPerms.push p
  for ((i, j), (ri, rj)) in SOS.Symmetry.gramSymmetryConstraints N basisPerms do
    let mut row : Array Rat := Array.replicate (numVars + 1) 0
    row := addVarCoeff row (upperTriIndex N i j) 1
    row := addVarCoeff row (upperTriIndex N ri rj) (-1)
    rows := rows.push row
  return some (rows, monos)

/-- Expressions for all Gram entries after exact elimination.
`constant[v]` and `coeffs[v][k]` describe upper-triangle variable `v` as
`constant[v] + Σ_k coeffs[v][k] * q_k`, where `q_k` ranges over the
free columns. -/
private structure GramParam where
  freeCols : Array Nat
  constant : Array Rat
  coeffs   : Array (Array Rat)

/-- Solve the equality system over `Rat` and express every Gram entry in
terms of the remaining free orbit parameters. -/
private def gramParam (numVars : Nat) (rows : Array (Array Rat)) :
    Option GramParam := Id.run do
  let rows := rows.map fun row => row.set! numVars (-(row[numVars]!))
  let some E := SOS.RatLinAlg.eliminateAll numVars rows | return none
  let freeCols := E.freeCols
  let mut freeIndex : Std.TreeMap Nat Nat compare := {}
  for k in [0:freeCols.size] do
    freeIndex := freeIndex.insert freeCols[k]! k
  let mut constants : Array Rat := Array.replicate numVars 0
  let mut coeffs : Array (Array Rat) :=
    Array.replicate numVars (Array.replicate freeCols.size 0)
  for k in [0:freeCols.size] do
    let v := freeCols[k]!
    let row := (coeffs[v]!).set! k 1
    coeffs := coeffs.set! v row
  for (pivot, row) in E.assignments do
    constants := constants.set! pivot row[numVars]!
    let mut cs : Array Rat := Array.replicate freeCols.size 0
    for f in freeCols do
      if let some k := freeIndex[f]? then
        cs := cs.set! k row[f]!
    coeffs := coeffs.set! pivot cs
  return some { freeCols, constant := constants, coeffs }

/-- Build the constant Gram matrix and one coefficient matrix per free
parameter. Matrices are stored in upper-triangle flat order. -/
private def gramMats (N : Nat) (param : GramParam) :
    Array (Array Rat) := Id.run do
  let numVars := upperTriCount N
  let mut mats : Array (Array Rat) :=
    Array.replicate (param.freeCols.size + 1) (Array.replicate numVars 0)
  for v in [0:numVars] do
    let c := param.constant[v]!
    if c ≠ 0 then
      mats := mats.set! 0 ((mats[0]!).set! v c)
    let cs := param.coeffs[v]!
    for k in [0:param.freeCols.size] do
      let a := cs[k]!
      if a ≠ 0 then
        mats := mats.set! (k + 1) ((mats[k + 1]!).set! v a)
  return mats

private def upperTriTrace (N : Nat) (M : Array Rat) : Rat := Id.run do
  let mut t : Rat := 0
  for i in [0:N] do
    t := t + M[upperTriIndex N i i]!
  return t

/-- CSDP encoding of the reduced dual:
`mats[0] + Σ qᵢ mats[i+1] ⪰ 0`. CSDP returns the reduced vector as the
dual variable `y`. The objective is a trace extremum in reduced
coordinates; currently this uses CSDP's dual minimisation direction,
which is enough to expose rational boundary points in the covered
`Z₂×Z₂` case. -/
private def buildReducedProblem (N : Nat) (mats : Array (Array Rat)) :
    CSDP.Problem :=
  let freeCount := mats.size - 1
  let aTriples : Array CSDP.ConstraintTriple := Id.run do
    let mut acc : Array CSDP.ConstraintTriple := #[]
    for k in [0:freeCount] do
      let M := mats[k + 1]!
      for v in [0:M.size] do
        let c := M[v]!
        if c ≠ 0 then
          let (i, j) := upperTriPair N v
          acc := acc.push
            { constraint := UInt32.ofNat (k + 1)
              block := 1
              row := UInt32.ofNat (i + 1)
              col := UInt32.ofNat (j + 1)
              value := ratToFloat c }
    return acc
  let cTriples : Array CSDP.Triple := Id.run do
    let mut acc : Array CSDP.Triple := #[]
    let M0 := mats[0]!
    for v in [0:M0.size] do
      let c := M0[v]!
      if c ≠ 0 then
        let (i, j) := upperTriPair N v
        acc := acc.push
          { block := 1
            row := UInt32.ofNat (i + 1)
            col := UInt32.ofNat (j + 1)
            value := ratToFloat (-c) }
    return acc
  let b : Array Float := Id.run do
    let mut out : Array Float := #[]
    for k in [0:freeCount] do
      out := out.push (ratToFloat (upperTriTrace N (mats[k + 1]!)))
    return out
  { blockSizes := #[Int32.ofNat N], b, c := cTriples, a := aTriples,
    constantOffset := 0.0 }

/-- Reconstruct a rational Gram matrix from a rounded reduced vector. -/
private def reconstructReducedGram (N : Nat) (mats : Array (Array Rat))
    (vec : Array Rat) : Option (Array Rat) := Id.run do
  if mats.isEmpty ∨ vec.size + 1 ≠ mats.size then return none
  let numVars := upperTriCount N
  let mut Q := mats[0]!
  if Q.size ≠ numVars then return none
  for k in [0:vec.size] do
    let M := mats[k + 1]!
    if M.size ≠ numVars then return none
    for v in [0:numVars] do
      Q := Q.set! v (Q[v]! + vec[k]! * M[v]!)
  return some Q

/-- Try one denominator in the reduced free-parameter space. -/
private def tryReducedDenominator (block : BlockSpec n) (mats : Array (Array Rat))
    (raw : FloatArray) (denom : Rat) (goal : Goal n) :
    Option (Certificate n) := Id.run do
  let mut vec : Array Rat := #[]
  for i in [0:raw.size] do
    vec := vec.push (niceRound denom (raw.get! i))
  let some Q := reconstructReducedGram block.size mats vec | return none
  let some sigma0Terms :=
    LDL.reconstruct block.size Q (basisAsPolys block.basis)
    | return none
  let cert : Certificate n :=
    { sigmas := [([], { terms := sigma0Terms })], eqCofs := [] }
  if cert.checks goal [] [] then return some cert
  return none

/-- Pure SOS search through the Harrison-style symmetry reduction:
eliminate coefficient and Gram-symmetry equalities over `Rat`, solve CSDP
in the free orbit parameters, and round that small vector. -/
private def tryReducedPureSdp (target : CMvPolynomial n Rat) (goal : Goal n)
    (useTraceCost : Bool) (extraDeg : Nat) (_strategy : BasisStrategy)
    (maxRoundingDenomLog2 : Nat) (symmetries : Array (Array Nat)) :
    IO (Option (Certificate n)) := do
  if !useTraceCost then
    return none
  if extraDeg ≠ 0 then
    return none
  let block : BlockSpec n :=
    { idxs := [],
      basis := harrisonNewtonBasis target, multiplier := CMvPolynomial.C 1 }
  if block.size = 0 then
    if target = 0 then
      return some { sigmas := [([], { terms := [] })], eqCofs := [] }
    else
      return none
  let some (eqs, _monos) := symmetricPureEquations target block symmetries
    | return none
  let numVars := upperTriCount block.size
  let some param := gramParam numVars eqs | return none
  if param.freeCols.isEmpty then
    let mats := gramMats block.size param
    let some Q := reconstructReducedGram block.size mats #[] | return none
    let some sigma0Terms :=
      LDL.reconstruct block.size Q (basisAsPolys block.basis)
      | return none
    let cert : Certificate n :=
      { sigmas := [([], { terms := sigma0Terms })], eqCofs := [] }
    if cert.checks goal [] [] then return some cert else return none
  let mats := gramMats block.size param
  let problem := buildReducedProblem block.size mats
  let sol := solveRecorded problem
  if sol.ret ∉ [0, 3] then
    return none
  let targetDenom : Rat := (polyDenom target : Rat)
  let denomCandidates : List Rat := targetDenom :: niceDenominators
  let maxDenomQ : Rat := (2 ^ maxRoundingDenomLog2 : Rat)
  for d in denomCandidates do
    if d ≤ maxDenomQ then
      if let some cert := tryReducedDenominator block mats sol.y d goal then
        return some cert
  return none


/-! ### Multi-block Schmüdgen reduced encoding

Harrison's `real_positivnullstellensatz_general` (`sos.ml:1018`) builds
a multi-block free-parameter SDP: one PSD block per Schmüdgen monoid
element (the σᵢ blocks), polynomial-identity equations eliminated
over `Rat` before CSDP runs. The polynomial identity is satisfied *by
construction*, so CSDP sees a pure PSD problem with no equality
constraints, and rounding only needs the recovered Gram to stay PSD.

`tryReducedPureSdp` already implements this for the **single-block**
case (pure SOS, σ₀ only). The functions below generalise to **any
number of blocks**, so the same architecture handles constrained
Schmüdgen targets `target = σ₀ + Σᵢ σᵢ · gᵢ`. This is the path that
closes BBR Lemma 7.2 via the closed strict-refutation
(`runClosedRefutation`): the refutation `−1 = σ₀ + σ₁ · (−P)` is a
two-block Schmüdgen problem (basis 21 for σ₀, basis 3 for σ₁ against
`g = −P`), exactly Harrison's HOL Light d=10 `[21, 3]` solve. -/

private def blockOffsets (blocks : Array (BlockSpec n)) : Array Nat := Id.run do
  let mut offs : Array Nat := #[]
  let mut acc : Nat := 0
  for b in blocks do
    offs := offs.push acc
    acc := acc + upperTriCount b.size
  offs

private def totalReducedVars (blocks : Array (BlockSpec n)) : Nat :=
  blocks.foldl (fun acc b => acc + upperTriCount b.size) 0

/-- Polynomial-identity equations for a multi-block Schmüdgen Gram
parameterisation. Variables are concatenated upper-triangle entries
across all blocks; equation `m` reads
`target.coeff(m) = Σ_b Σ_{i≤j} f_ij · blockProduct(b,i,j).coeff(m) · Q^b_{ij}`,
where `f_ij = 1` if `i = j` else `2`.
Returns `(rows, monos)` with `rows : Array (numVars+1)`-arrays
(last column is the RHS = target's coefficient on that monomial) and
`monos` the union of monomials touched. -/
private def multiBlockEquations (target : CMvPolynomial n Rat)
    (blocks : Array (BlockSpec n)) :
    Array (Array Rat) × Array (CMvMonomial n) := Id.run do
  let offsets := blockOffsets blocks
  let numVars := totalReducedVars blocks
  let mut monos : Array (CMvMonomial n) := #[]
  let mut monoIndex : Std.TreeMap (CMvMonomial n) Nat compare := {}
  for m in target.monomials do
    if !monoIndex.contains m then
      monoIndex := monoIndex.insert m monos.size
      monos := monos.push m
  -- Walk the blocks and accumulate the (b, i, j, support) tuples.
  let mut cached : Array (Nat × Nat × Nat × Array (CMvMonomial n × Rat)) := #[]
  for b in [0:blocks.size] do
    let block := blocks[b]!
    let N := block.size
    for i in [0:N] do
      for j in [i:N] do
        let prod := blockProduct block i j
        let mut support : Array (CMvMonomial n × Rat) := #[]
        for m in prod.monomials do
          let c := prod.coeff m
          if c ≠ 0 then
            support := support.push (m, c)
            if !monoIndex.contains m then
              monoIndex := monoIndex.insert m monos.size
              monos := monos.push m
        cached := cached.push (b, i, j, support)
  let mut rows : Array (Array Rat) := #[]
  for m in monos do
    let mut row : Array Rat := Array.replicate (numVars + 1) 0
    for (b, i, j, support) in cached do
      for (m', c) in support do
        if m' = m then
          let factor : Rat := if i = j then 1 else 2
          let blockN := blocks[b]!.size
          let idx := offsets[b]! + upperTriIndex blockN i j
          row := addVarCoeff row idx (factor * c)
    row := row.set! numVars (target.coeff m)
    rows := rows.push row
  return (rows, monos)

/-- Build the per-block reduced Gram matrices from a multi-block
`GramParam`. Returns an `Array (Array (Array Rat))` indexed as
`mats[k][b]`: the `k`-th matrix in the SDP encoding (`k = 0` is the
particular solution, `k ≥ 1` are the null-space basis vectors), and
within each, `b` indexes the block. Each `mats[k][b]` is upper-triangle
packed of size `upperTriCount(blocks[b].size)`. -/
private def multiBlockGramMats (blocks : Array (BlockSpec n)) (param : GramParam) :
    Array (Array (Array Rat)) := Id.run do
  let offsets := blockOffsets blocks
  let nBlocks := blocks.size
  let blockSizes : Array Nat := blocks.map (fun b => upperTriCount b.size)
  -- For each free-col index k (or k=0 for constant), build per-block
  -- matrix of zeros and fill in.
  let mkPerBlock : Array (Array Rat) := blockSizes.map (Array.replicate · 0)
  let mut mats : Array (Array (Array Rat)) :=
    Array.replicate (param.freeCols.size + 1) mkPerBlock
  for b in [0:nBlocks] do
    let blockN := blocks[b]!.size
    let bSize := upperTriCount blockN
    for v in [0:bSize] do
      let globalIdx := offsets[b]! + v
      let c := param.constant[globalIdx]!
      if c ≠ 0 then
        let pb := mats[0]!
        let updated := pb.set! b ((pb[b]!).set! v c)
        mats := mats.set! 0 updated
      let cs := param.coeffs[globalIdx]!
      for k in [0:param.freeCols.size] do
        let a := cs[k]!
        if a ≠ 0 then
          let pb := mats[k + 1]!
          let updated := pb.set! b ((pb[b]!).set! v a)
          mats := mats.set! (k + 1) updated
  return mats

/-- CSDP encoding of the reduced multi-block dual. -/
private def buildMultiBlockReducedProblem (blocks : Array (BlockSpec n))
    (mats : Array (Array (Array Rat))) : CSDP.Problem :=
  let freeCount := mats.size - 1
  let nBlocks := blocks.size
  let aTriples : Array CSDP.ConstraintTriple := Id.run do
    let mut acc : Array CSDP.ConstraintTriple := #[]
    for k in [0:freeCount] do
      let perBlock := mats[k + 1]!
      for b in [0:nBlocks] do
        let M := perBlock[b]!
        let N := blocks[b]!.size
        for v in [0:M.size] do
          let c := M[v]!
          if c ≠ 0 then
            let (i, j) := upperTriPair N v
            acc := acc.push
              { constraint := UInt32.ofNat (k + 1)
                block := UInt32.ofNat (b + 1)
                row := UInt32.ofNat (i + 1)
                col := UInt32.ofNat (j + 1)
                value := ratToFloat c }
    return acc
  let cTriples : Array CSDP.Triple := Id.run do
    let mut acc : Array CSDP.Triple := #[]
    let perBlock := mats[0]!
    for b in [0:nBlocks] do
      let M := perBlock[b]!
      let N := blocks[b]!.size
      for v in [0:M.size] do
        let c := M[v]!
        if c ≠ 0 then
          let (i, j) := upperTriPair N v
          acc := acc.push
            { block := UInt32.ofNat (b + 1)
              row := UInt32.ofNat (i + 1)
              col := UInt32.ofNat (j + 1)
              value := ratToFloat (-c) }
    return acc
  let b : Array Float := Id.run do
    let mut out : Array Float := #[]
    for k in [0:freeCount] do
      let perBlock := mats[k + 1]!
      let mut t : Rat := 0
      for b in [0:nBlocks] do
        t := t + upperTriTrace (blocks[b]!.size) (perBlock[b]!)
      out := out.push (ratToFloat t)
    return out
  let blockSizes : Array Int32 :=
    blocks.map (fun b => Int32.ofNat b.size)
  { blockSizes := blockSizes, b, c := cTriples, a := aTriples,
    constantOffset := 0.0 }

/-- Reconstruct per-block rational Gram matrices from a rounded
reduced vector in the multi-block encoding. Returns `none` on shape
mismatch. -/
private def multiBlockReconstructGram (blocks : Array (BlockSpec n))
    (mats : Array (Array (Array Rat))) (vec : Array Rat) :
    Option (Array (Array Rat)) := Id.run do
  if mats.isEmpty ∨ vec.size + 1 ≠ mats.size then return none
  let nBlocks := blocks.size
  let mut Qs : Array (Array Rat) := (mats[0]!).map id
  for k in [0:vec.size] do
    let perBlock := mats[k + 1]!
    for b in [0:nBlocks] do
      let M := perBlock[b]!
      let Q := Qs[b]!
      let mut Q' := Q
      for v in [0:Q.size] do
        Q' := Q'.set! v (Q'[v]! + vec[k]! * M[v]!)
      Qs := Qs.set! b Q'
  return some Qs

/-! ### Facial reduction: rank-aware rational recovery

When CSDP returns a reduced-accuracy solution on a rank-deficient
(boundary) SOS face — the generic situation for genuinely non-SOS
non-negative polynomials such as Motzkin's — plain denominator rounding of
the float Gram lands just outside the PSD cone and fails. Facial reduction
recovers the exact rational certificate instead of relying on the float
being roundable: estimate the numerical null space of the float Gram,
rationalise it, impose `Gram·u = 0` as exact *linear* constraints on the
free Gram parameters (these confine the solution to the face, where it is
rank-deficient by construction rather than by luck), solve that rational
system exactly, and check the resulting Gram. This mirrors the
Peyrl–Parrilo projection idea, adapted to the reduced free-parameter
encoding where the polynomial identity already holds for *any* rational
parameter vector — so only PSD-ness, not the identity, needs repair. -/

/-- Expand an upper-triangle-packed `N×N` symmetric matrix to dense rows. -/
private def expandUpperTri (N : Nat) (packed : Array Float) : Array (Array Float) :=
  Id.run do
    let mut M : Array (Array Float) :=
      (Array.range N).map (fun _ => Array.replicate N (0.0 : Float))
    for v in [0:packed.size] do
      let (i, j) := upperTriPair N v
      let x := packed[v]!
      M := M.set! i ((M[i]!).set! j x)
      M := M.set! j ((M[j]!).set! i x)
    return M

/-- Symmetric eigendecomposition by cyclic Jacobi rotations. Returns
`(eigenvalues, V)` where eigenvector `k` is column `k` of `V` (i.e.
`V[i][k]`). `N` is the block size (≤ basis size, ~45), so the
`O(N³)`-per-sweep cost is irrelevant. -/
private def jacobiEigen (a0 : Array (Array Float)) :
    Array Float × Array (Array Float) := Id.run do
  let n := a0.size
  let mut a := a0
  let mut v : Array (Array Float) := Id.run do
    let mut m : Array (Array Float) := #[]
    for i in [0:n] do
      m := m.push ((Array.replicate n (0.0 : Float)).set! i 1.0)
    return m
  for _sweep in [0:100] do
    let mut off : Float := 0.0
    for p in [0:n] do
      for q in [p+1:n] do
        off := off + (a[p]!)[q]! * (a[p]!)[q]!
    if off ≤ 1e-28 then break
    for p in [0:n] do
      for q in [p+1:n] do
        let apq := (a[p]!)[q]!
        if apq.abs > 1e-300 then
          let app := (a[p]!)[p]!
          let aqq := (a[q]!)[q]!
          let theta := (aqq - app) / (2.0 * apq)
          let sgn := if theta ≥ 0.0 then 1.0 else -1.0
          let t := sgn / (theta.abs + Float.sqrt (theta * theta + 1.0))
          let c := 1.0 / Float.sqrt (t * t + 1.0)
          let s := t * c
          -- A ← A J (rotate columns p, q)
          for k in [0:n] do
            let akp := (a[k]!)[p]!
            let akq := (a[k]!)[q]!
            a := a.set! k (((a[k]!).set! p (c * akp - s * akq)).set! q (s * akp + c * akq))
          -- A ← Jᵀ A (rotate rows p, q)
          for k in [0:n] do
            let apk := (a[p]!)[k]!
            let aqk := (a[q]!)[k]!
            a := a.set! p ((a[p]!).set! k (c * apk - s * aqk))
            a := a.set! q ((a[q]!).set! k (s * apk + c * aqk))
          -- V ← V J
          for k in [0:n] do
            let vkp := (v[k]!)[p]!
            let vkq := (v[k]!)[q]!
            v := v.set! k (((v[k]!).set! p (c * vkp - s * vkq)).set! q (s * vkp + c * vkq))
  let mut eigs : Array Float := #[]
  for i in [0:n] do
    eigs := eigs.push ((a[i]!)[i]!)
  return (eigs, v)

/-- Rationalise a float vector: divide by its largest-magnitude entry (so
the dominant entry becomes ±1), then round each entry to the grid `1/d`.
Returns the cleared rational vector. -/
private def rationaliseVec (denom : Rat) (u : Array Float) : Array Rat := Id.run do
  let mut mx : Float := 0.0
  for x in u do
    if x.abs > mx then mx := x.abs
  if mx ≤ 1e-300 then return u.map (fun _ => (0 : Rat))
  let mut out : Array Rat := #[]
  for x in u do
    out := out.push (niceRound denom (x / mx))
  return out

/-- Apply a dense symmetric `N×N` rational matrix (from upper-tri packing)
to a rational vector `u`, returning `M·u`. -/
private def upperTriApply (N : Nat) (packed : Array Rat) (u : Array Rat) : Array Rat :=
  Id.run do
    let mut out : Array Rat := Array.replicate N 0
    for v in [0:packed.size] do
      let (i, j) := upperTriPair N v
      let x := packed[v]!
      out := out.set! i (out[i]! + x * u[j]!)
      if i ≠ j then
        out := out.set! j (out[j]! + x * u[i]!)
    return out

/-- Facial-reduction recovery. From the float reduced solution `rawY`,
estimate each block's numerical null space, rationalise it, impose
`Gram_b(y)·u = 0` as exact rational linear constraints on the free vector
`y`, solve, and check the resulting certificate. The null-space tolerance
selects eigenvalues below `relTol · maxᵢ|λᵢ|`. Returns `none` if no rational
null space is found or the recovered Gram fails to check. -/
private def tryFacialRecovery (blocks : Array (BlockSpec n))
    (mats : Array (Array (Array Rat))) (rawY : FloatArray)
    (goal : Goal n) (gs : List (CMvPolynomial n Rat)) (gIdxs : Array (List Nat)) :
    Option (Certificate n) := Id.run do
  let m := mats.size - 1            -- number of free variables
  if rawY.size ≠ m then return none
  -- Float Gram per block from the (unrounded) float solution.
  let floatGramPacked : Array (Array Float) := Id.run do
    let mut out : Array (Array Float) := #[]
    for b in [0:blocks.size] do
      let M0 := (mats[0]!)[b]!
      let sz := M0.size
      let mut packed : Array Float := Array.replicate sz 0.0
      for v in [0:sz] do
        let mut acc : Float := ratToFloat (M0[v]!)
        for k in [0:m] do
          let Mk := (mats[k+1]!)[b]!
          acc := acc + rawY.get! k * ratToFloat (Mk[v]!)
        packed := packed.set! v acc
      out := out.push packed
    return out
  -- Per-block float null-space *projectors* `P = Σ_{null k} vₖ vₖᵀ`. The
  -- projector is basis-independent — unlike the arbitrary orthonormal
  -- eigenvectors a single Jacobi sweep returns — so it is far more often
  -- rationally recoverable (the Euclidean projector onto a *rational*
  -- subspace is itself rational, though its denominators can be large and
  -- the float projector is only a good approximation when the rank cut is
  -- right). Its columns are the candidate rational null directions.
  let projectors : Array (Array (Array Float)) := Id.run do
    let mut out : Array (Array (Array Float)) := #[]
    for b in [0:blocks.size] do
      let N := blocks[b]!.size
      let (eigs, V) := jacobiEigen (expandUpperTri N (floatGramPacked[b]!))
      let mut maxAbs : Float := 0.0
      for e in eigs do
        if e.abs > maxAbs then maxAbs := e.abs
      let tol := maxAbs * 1e-4 + 1e-12
      let mut P : Array (Array Float) :=
        (Array.range N).map (fun _ => Array.replicate N (0.0 : Float))
      for k in [0:N] do
        if (eigs[k]!).abs < tol then
          for i in [0:N] do
            let vik := (V[i]!)[k]!
            let Pi := P[i]!
            let mut Pi' := Pi
            for j in [0:N] do
              Pi' := Pi'.set! j (Pi'[j]! + vik * (V[j]!)[k]!)
            P := P.set! i Pi'
      out := out.push P
    return out
  -- Try a ladder of rationalisation denominators for the projector columns.
  for denom in ([1, 2, 3, 4, 6, 8, 12, 16, 24, 48] : List Rat) do
    let mut rows : Array (Array Rat) := #[]
    let mut anyNull := false
    for b in [0:blocks.size] do
      let N := blocks[b]!.size
      let P := projectors[b]!
      -- Rationalise each nonzero projector column to a candidate null
      -- direction, then reduce to an independent rational basis (`rref`):
      -- imposing every column separately piles on redundant approximate
      -- constraints, and small inconsistencies between independently-rounded
      -- columns can render the exact system spuriously infeasible. Each
      -- candidate is augmented with a zero RHS so `rref` row-reduces the
      -- homogeneous span.
      let mut candidates : Array (Array Rat) := #[]
      for jcol in [0:N] do
        let mut col : Array Float := #[]
        let mut cmax : Float := 0.0
        for i in [0:N] do
          let x := (P[i]!)[jcol]!
          col := col.push x
          if x.abs > cmax then cmax := x.abs
        if cmax > 1e-6 then
          candidates := candidates.push ((rationaliseVec denom col).push 0)
      for brow in (SOS.RatLinAlg.rref N candidates).rows do
        let ur := brow.extract 0 N
        anyNull := true
        -- `Gram_b(y)·ur = 0` per component `i`, in `eliminateAll`'s
        -- `Σ_t row[t]·y[t] + row[m] = 0` convention, so the constant
        -- column carries `(M₀·ur)[i]` un-negated (the `gramParam` caller
        -- flips sign because its rows use the opposite convention).
        let m0u := upperTriApply N ((mats[0]!)[b]!) ur
        let mut cols : Array (Array Rat) := #[]
        for t in [0:m] do
          cols := cols.push (upperTriApply N ((mats[t+1]!)[b]!) ur)
        for i in [0:N] do
          let mut row : Array Rat := Array.replicate (m + 1) 0
          for t in [0:m] do
            row := row.set! t ((cols[t]!)[i]!)
          row := row.set! m (m0u[i]!)
          rows := rows.push row
    if anyNull then
      if let some elim := SOS.RatLinAlg.eliminateAll m rows then
        -- Seed any *residual* free coordinates from the rounded float
        -- solution rather than 0: when the facial constraints leave a
        -- positive-dimensional affine space, the `free = 0` point is an
        -- arbitrary face vertex that can fail PSD even when a point near
        -- CSDP's (PSD) interior would pass. Set the free coordinates from
        -- `rawY`, then back-substitute each assignment
        -- `y[v] = expr[m] + Σ_free expr[f]·y[f]`.
        let mut y : Array Rat := Array.replicate m 0
        for f in elim.freeCols do
          y := y.set! f (niceRound denom (rawY.get! f))
        for (v, expr) in elim.assignments do
          let mut val := expr[m]!
          for f in elim.freeCols do
            val := val + (expr[f]!) * (y[f]!)
          y := y.set! v val
        if let some Qs := multiBlockReconstructGram blocks mats y then
          let mut sigmas : List (List Nat × SOSDecomp n) := []
          let mut ok := true
          for b in [0:blocks.size] do
            let block := blocks[b]!
            match LDL.reconstruct block.size (Qs[b]!) (basisAsPolys block.basis) with
            | some terms => sigmas := sigmas.concat (gIdxs[b]!, { terms })
            | none => ok := false
          if ok then
            let cert : Certificate n := { sigmas, eqCofs := [] }
            if cert.checks goal gs [] then return some cert
  return none

/-- Attempt one denominator in the multi-block reduced encoding: round
the float dual, reconstruct the per-block Gram, LDL-decompose each block,
and keep the certificate iff it checks. Returns `none` on any failure
(reconstruction shape mismatch, non-PSD block, or a failed
polynomial-identity check). -/
private def tryReducedSchmudgenDenominator (blocks : Array (BlockSpec n))
    (mats : Array (Array (Array Rat))) (raw : FloatArray) (denom : Rat)
    (goal : Goal n) (gs : List (CMvPolynomial n Rat)) (gIdxs : Array (List Nat)) :
    Option (Certificate n) := Id.run do
  let mut vec : Array Rat := #[]
  for i in [0:raw.size] do
    vec := vec.push (niceRound denom (raw.get! i))
  let some Qs := multiBlockReconstructGram blocks mats vec
    | return none
  let mut sigmas : List (List Nat × SOSDecomp n) := []
  for b in [0:blocks.size] do
    let block := blocks[b]!
    let Q := Qs[b]!
    let some terms := LDL.reconstruct block.size Q (basisAsPolys block.basis)
      | return none
    sigmas := sigmas.concat (gIdxs[b]!, { terms })
  let cert : Certificate n := { sigmas, eqCofs := [] }
  if cert.checks goal gs [] then return some cert
  return none

private def tryReducedSchmudgenSdp (target : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (goal : Goal n)
    (useTraceCost : Bool) (extraDeg : Nat) (strategy : BasisStrategy)
    (maxRoundingDenomLog2 : Nat)
    (maxSubsetCardinality : Nat) :
    IO (Option (Certificate n)) := do
  -- Cap on `numVars = Σ_b upperTriCount(blockᵦ.size)` for the reduced
  -- Rat Gauss-Jordan in `gramParam`; above this the exact-rational
  -- elimination gets expensive, so the path bails and the outer loop
  -- moves on. BBR's reduced problem has `numVars = 237`, well under cap.
  let maxReducedSchmudgenVars : Nat := 2500
  if !useTraceCost then return none
  if gs.isEmpty then return none
  let blocks := buildBlocks target gs [] extraDeg strategy maxSubsetCardinality
  if blocks.size < 2 then return none
  if blocks.any (fun b => b.size = 0) then return none
  let numVars := totalReducedVars blocks
  if numVars > maxReducedSchmudgenVars then return none
  let (eqs, _monos) := multiBlockEquations target blocks
  let some param := gramParam numVars eqs | return none
  let mats := multiBlockGramMats blocks param
  if param.freeCols.isEmpty then
    let some Qs := multiBlockReconstructGram blocks mats #[] | return none
    let mut sigmas : List (List Nat × SOSDecomp n) := []
    for b in [0:blocks.size] do
      let block := blocks[b]!
      let Q := Qs[b]!
      let some terms := LDL.reconstruct block.size Q (basisAsPolys block.basis)
        | return none
      sigmas := sigmas.concat (block.idxs, { terms })
    let cert : Certificate n := { sigmas, eqCofs := [] }
    if cert.checks goal gs [] then return some cert else return none
  -- Harrison's `scale_then` (`sos.ml:634-650`): uniform power-of-two
  -- scaling so the max |entry| across ALL mats lands near `2^20`.
  -- Uniform scaling preserves the feasible set and the argmin, so the
  -- recovered y* is the original problem's solution unchanged.
  let maxEntry : Rat := Id.run do
    let mut m : Rat := 1
    for k in [0:mats.size] do
      for b in [0:blocks.size] do
        let M := (mats[k]!)[b]!
        for v in [0:M.size] do
          let entry : Rat := M[v]!
          let a : Rat := if entry < 0 then -entry else entry
          if a > m then m := a
    return m
  let twoTo20Q : Rat := 1048576
  let scaleQ : Rat := if maxEntry > twoTo20Q then twoTo20Q / maxEntry else 1
  let matsScaled : Array (Array (Array Rat)) :=
    mats.map (fun perBlock => perBlock.map (fun M => M.map (· * scaleQ)))
  let problem := buildMultiBlockReducedProblem blocks matsScaled
  -- Scale the objective vector so its max |entry| lands near `2^20`.
  -- Pure cost scaling doesn't change the argmin but improves CSDP's
  -- interior-point conditioning when trace coefficients span many
  -- orders of magnitude (Harrison's `scale_then`, `sos.ml:634-650`).
  let objMax : Float :=
    problem.b.foldl (fun acc x => if x.abs > acc then x.abs else acc) 1.0
  let twoTo20 : Float := 1048576.0
  let objScale : Float := if objMax > twoTo20 then twoTo20 / objMax else 1.0
  let problem : CSDP.Problem :=
    { problem with b := problem.b.map (· * objScale) }
  let sol := solveRecorded problem
  if sol.ret ∉ [0, 3] then return none
  -- The matrix scaling above is uniform (a single power-of-two `scaleQ`
  -- on every entry), which preserves the feasible set and the argmin, so
  -- the dual `sol.y` is already the original problem's solution — no
  -- inverse scaling on `y` is needed.
  let targetDenom : Rat := (polyDenom target : Rat)
  let constraintDenoms : List Rat := gs.map fun g => (polyDenom g : Rat)
  let crossDenoms : List Rat := gs.map fun g => (polyDenom (target * g) : Rat)
  let denomCandidates : List Rat :=
    targetDenom :: constraintDenoms ++ crossDenoms ++ niceDenominators
  let maxDenomQ : Rat := (2 ^ maxRoundingDenomLog2 : Rat)
  let gIdxs : Array (List Nat) := blocks.map (fun b => b.idxs)
  for d in denomCandidates do
    if d ≤ maxDenomQ then
      if let some cert := tryReducedSchmudgenDenominator blocks mats sol.y d goal gs gIdxs then
        return some cert
  -- Plain rounding failed: the solution is on a rank-deficient boundary
  -- face (the generic case for non-SOS non-negative targets). Recover the
  -- exact rational certificate by facial reduction.
  if let some cert := tryFacialRecovery blocks mats sol.y goal gs gIdxs then
    return some cert
  return none


/-- Constant SOS multiplier from a non-negative rational, represented
as a single weighted-square term `r · 1²`. -/
private def constTermDecomp? (r : Rat) : Option (SOSDecomp n) :=
  if r < 0 then none
  else some { terms := [(r, CMvPolynomial.C 1)] }

/-- Exact rational fast path for certificates with constant SOS
multipliers over the enumerated Schmüdgen products. This catches the
small div/mod refutations after equality elimination without asking CSDP
to recover a rank-zero/constant Gram solution numerically. -/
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

/-- Try a single SDP encoding (one choice of `useTraceCost` and one
`extraDeg` relaxation level) and the denominator schedule. Candidates
are filtered against the cap `2 ^ maxRoundingDenomLog2` (default
exponent `66`); lower the tactic-surface `Config.maxRoundingDenomLog2`
field to fail faster on targets you know won't round cleanly. Returns
`none` if CSDP fails or no rounding validates. -/
private def tryOneSdp (target : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat))
    (goal : Goal n) (useTraceCost : Bool) (extraDeg : Nat)
    (strategy : BasisStrategy := .dense)
    (maxRoundingDenomLog2 : Nat := 66)
    (maxSubsetCardinality : Nat := 1) : IO (Option (Certificate n)) := do
  let (problem, blocks, eqSpecs, _monos, _) :=
    buildSdp target gs (.feasibility useTraceCost) ps extraDeg strategy
      maxSubsetCardinality
  if problem.b.size = 0 then
    if target = 0 then
      return some { sigmas := [([], { terms := [] })],
                    eqCofs := ps.map fun _ => CMvPolynomial.C 0 }
    else
      return none
  -- Precondition the SDP: scale `Aᵢ`/`C` and `b` by independent powers
  -- of two so each lands near `2^20`. When the chosen shifts differ
  -- (e.g. `sos.ml:1829` where target coefficients span `100..6800`),
  -- CSDP's returned `X' = 2^(shiftB − shiftAC) · X*` is moderate-magnitude
  -- and rounds cleanly; we recover `X*` by `unscaleSolution`. See the
  -- "Pre-CSDP matrix conditioning" section above.
  let (problem, xShift) := conditionProblem problem
  let sol := solveRecorded problem
  if sol.ret ∉ [0, 3] then
    return none
  let sol := unscaleSolution sol xShift
  let targetDenom : Rat := (polyDenom target : Rat)
  let constraintDenoms : List Rat := gs.map fun g => (polyDenom g : Rat)
  let equalityDenoms : List Rat := ps.map fun p => (polyDenom p : Rat)
  -- Heuristic extra candidates: the σᵢ-block Gram for constraint `gᵢ`
  -- often needs a denominator divisible by factors from both `target`
  -- and `gᵢ`. `polyDenom (target * gᵢ)` is a cheap shot at that grid
  -- (not a guaranteed superset of the true Gram denom — but often
  -- closer than either input alone).
  let crossDenoms : List Rat := gs.map fun g => (polyDenom (target * g) : Rat)
  let denomCandidates : List Rat :=
    targetDenom :: constraintDenoms ++ crossDenoms ++ equalityDenoms
      ++ niceDenominators
  let maxDenomQ : Rat := (2 ^ maxRoundingDenomLog2 : Rat)
  for d in denomCandidates do
    if d ≤ maxDenomQ then
      if let some cert := tryDenominator gs ps blocks eqSpecs sol d goal then
        return some cert
  return none

/-- Fast path for unconstrained closed SOS goals.

This is Harrison's `PURE_SOS` shape: with no inequality/equality
hypotheses, solve the single `σ₀` SDP directly in pure-feasibility mode.
That avoids the general search's trace-cost attempt and multiplier/product
setup while still using the configured σ₀ basis strategy. -/
private def tryDirectSos (target : CMvPolynomial n Rat)
    (goal : Goal n) (basisStrategy : BasisStrategy := .newton)
    (maxRoundingDenomLog2 : Nat := 66) : IO (Option (Certificate n)) :=
  tryOneSdp target [] [] goal (useTraceCost := false) (extraDeg := 0)
    basisStrategy maxRoundingDenomLog2 (maxSubsetCardinality := 1)

/-- Closed-positivity / infeasibility search: produce a Certificate
proving `target = σ₀ + Σᵢ σᵢ · gᵢ + Σⱼ qⱼ · pⱼ` for the chosen `target`.
The equality list `ps` may be empty.

Iteratively deepens the relaxation level: starts at `extraDeg = 0`
(the original fixed encoding) and grows σ₀ and each σᵢ basis by 1
monomial-degree per retry, up to `maxDepth` (default 0 — no
deepening). Harrison's `REAL_SOS` reports needing depth as high as
12; each level is a full fresh CSDP solve (CSDP has no warm starts)
and the SDP grows combinatorially with the basis, so the failure path
is `(maxDepth+1) × strategies` CSDP solves. Opt in per call via
`sos (config := { maxDepth := k })`.

`maxRoundingDenomLog2` caps the denominator schedule at
`2 ^ maxRoundingDenomLog2` (default exponent `66`). Same config struct
on the tactic side. -/
private def runFeasibilitySearchCore (target : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat))
    (goal : Goal n) (maxRoundingDenomLog2 : Nat := 66)
    (maxDepth : Nat := 0) (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) (refutation : Bool := false) :
    IO (Option (Certificate n)) := do
  -- Cost-matrix strategies, in order. Trace maximisation gives CSDP
  -- a well-defined central path on rank-deficient SDPs (Harrison's
  -- HOL Light convention) but interacts badly with infeasibility
  -- certificates and with some basis choices that include the
  -- constant monomial. Pure feasibility (`c = []`) is CSDP's
  -- standard mode and works on most non-boundary problems plus
  -- infeasibility. Try whichever is more likely to succeed first
  -- and fall back.
  let costStrategies : List Bool := match goal with
    | .infeasible => [false]
    | _           => [true, false]
  -- Basis-pruning is disabled for infeasibility goals, where
  -- `target = -1` and the support of `target` carries no information
  -- about which σ₀ basis monomials can appear. The fallback to
  -- `.dense` before bumping `extraDeg` is mandatory for completeness
  -- — Reznick's half-Newton condition is only necessary for
  -- *unconstrained* σ₀; in the Putinar setting `target = σ₀ + Σ
  -- σᵢ·gᵢ`, σ₀ can absorb cancellations against terms whose Newton
  -- polytope extends past `½·Newton(target)`, so `.dense` is the
  -- safety net.
  let targetDeg := target.totalDegree
  let maxGDeg := gs.foldl (fun acc g => Nat.max acc g.totalDegree) 0
  let maxPDeg := ps.foldl (fun acc p => Nat.max acc p.totalDegree) 0
  let σ₀Deg := Nat.max (Nat.max targetDeg maxGDeg) maxPDeg
  let supportSize := target.monomials.length
  let dropConstant := target.coeff (zeroMono n) = 0
  let symmetries := SOS.Symmetry.detectSymmetries target gs ps
  let useReducedPure := gs.isEmpty ∧ ps.isEmpty ∧ symmetries.size > 1
  -- The closed strict-refutation (`refutation = true`, set only by
  -- `runClosedRefutation`) routes to the multi-block reduced Schmüdgen
  -- encoder: it eliminates the polynomial-identity equations over Rat
  -- before CSDP, so CSDP sees a pure-PSD problem with no equality
  -- constraints — far better conditioned than dense `tryOneSdp` at the
  -- large coefficient scale of a refutation like BBR Lemma 7.2 (where
  -- `tryOneSdp` returns primal-infeasible). This is the *only* path that
  -- uses the reduced encoder; every other goal stays on `tryOneSdp`, so
  -- there is no dense fallback to pay for on non-refutation goals.
  if gs.isEmpty ∧ ps.isEmpty ∧ !useReducedPure then
    match goal with
    | .closed _ =>
      if let some cert ← tryDirectSos target goal basisStrategy maxRoundingDenomLog2 then
        return some cert
    | _ => pure ()
  let pruneAllowed : Bool := match goal with
    | .infeasible => false
    | _           => basisStrategy ≠ .dense
  -- Cardinality schedule: at each relaxation depth, first try Putinar
  -- (max-cardinality 1, no product blocks — cheap when it works); if that
  -- fails fall back to Schmüdgen-style enumeration up to the caller's
  -- cap. Depth-outer keeps the easy Putinar cases fast while still
  -- letting Schmüdgen close interval-Schur-style targets at the same
  -- depth before the search bumps to the next, more expensive depth.
  let putinarCap : Nat := 1
  let fullCap : Nat := min maxSubsetCardinality gs.length
  let cardinalitySchedule : List Nat :=
    if fullCap ≤ putinarCap then [putinarCap]
    else [putinarCap, fullCap]
  for extraDeg in [0:maxDepth + 1] do
    for maxCard in cardinalitySchedule do
      if let some cert := tryConstantProductCertificate target gs ps goal
          extraDeg maxCard then
        return some cert
      let basisDeg := halfCeil σ₀Deg + extraDeg
      let fullBasisSize := (monomialsUpTo n basisDeg).size
      -- Sparsity gate (`4·|support| < C(n+D, D)`): for visibly dense
      -- targets the pruning is unlikely to shrink the basis enough to
      -- matter — and small σ₀ blocks (single-monomial bases on a
      -- target with multiple-monomial supports) can drive CSDP into a
      -- degenerate SDP that segfaults the FFI. We compute the pruned
      -- basis only when the gate clears, and additionally require the
      -- post-dropConstant size to be ≥ 2 and strictly less than dense.
      -- The `≥ 2` floor is a defence against the CSDP crash on
      -- pathologically small σ₀ blocks.
      let basisStrategies : List BasisStrategy :=
        if !pruneAllowed then [.dense]
        else if 4 * supportSize ≥ fullBasisSize then [.dense]
        else
          let pruned := basisStrategy.basisAt target basisDeg
          let post := if dropConstant then pruned.filter (· ≠ zeroMono n) else pruned
          if 2 ≤ post.size ∧ post.size < fullBasisSize
            then [basisStrategy, .dense] else [.dense]
      for strat in basisStrategies do
        for useTraceCost in costStrategies do
          if useReducedPure then
            if let some cert ← tryReducedPureSdp target goal useTraceCost extraDeg
                strat maxRoundingDenomLog2 symmetries then
              return some cert
          else if refutation then
            -- Refutation only: multi-block reduced Schmüdgen encoder, no
            -- dense fallback (`tryOneSdp` is primal-infeasible at scale).
            if let some cert ← tryReducedSchmudgenSdp target gs goal useTraceCost
                extraDeg strat maxRoundingDenomLog2 maxCard then
              return some cert
          else
            if let some cert ← tryOneSdp target gs ps goal useTraceCost extraDeg
                strat maxRoundingDenomLog2 maxCard then
              return some cert
  return none

/-- Closed-positivity / infeasibility search with an equality-elimination
pre-pass. When an equality can solve for a variable, the SDP is run on the
substituted system and the resulting certificate is lifted back over the
original equality list before returning. -/
def runFeasibilitySearch (target : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat))
    (goal : Goal n) (maxRoundingDenomLog2 : Nat := 66)
    (maxDepth : Nat := 0) (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) (refutation : Bool := false) :
    IO (Option (Certificate n)) := do
  if let some (elimGoal, gs', ps', map) :=
      SOS.EqElim.eliminateEqualities goal gs ps then
    if ps'.length < ps.length then
      match (← runFeasibilitySearchCore elimGoal.target gs' ps' elimGoal
          maxRoundingDenomLog2 maxDepth basisStrategy maxSubsetCardinality
          refutation) with
      | some cert =>
          let cert := SOS.EqElim.reconstructCertificate map cert
          if cert.checks goal gs ps then
            return some cert
      | none => pure ()
  runFeasibilitySearchCore target gs ps goal maxRoundingDenomLog2 maxDepth
    basisStrategy maxSubsetCardinality refutation

/-! ### Strict positivity via LP-slack maximisation

For `0 < p` over constraints `gᵢ ≥ 0`, encode `λ` as a decision
variable via `buildSdp _ _ .lpSlack` and let CSDP discover the largest
`λ*` for which `p − λ` admits a Putinar certificate at the chosen
relaxation level. Then re-solve `p − ε ≥ 0` with a rational
`ε ∈ (0, λ*)` to obtain a verifiable certificate. The two-stage
design avoids trying to round the σ-block Gram matrices from the LP
solve directly: the witnesses for `p − λ*` won't generally round to
witnesses for `p − ε`, so a clean re-solve is more robust. -/

/-- Strict-positivity certificate output bundle. -/
structure StrictResult (n : Nat) where
  cert : Certificate n
  ε    : Rat
  hε   : 0 < ε

/-- Read `λ*` from the LP-slack solve. The λ block is a 1×1 PSD block,
so its sole entry is the value we want. The `.diag` arm is defensive
— the LP-slack builder uses a positive `1×1` block size, so CSDP
returns `.sdp` here. -/
private def readLambda (sol : CSDP.Solution) (lambdaBlockIdx : Nat) :
    Float :=
  match sol.X[lambdaBlockIdx]? with
  | some (.sdp _ entries) => if entries.size > 0 then entries.get! 0 else 0.0
  | some (.diag _ entries) => if entries.size > 0 then entries.get! 0 else 0.0
  | none => 0.0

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
without entering CSDP. -/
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

/-- Strict-positivity search via LP-slack maximisation. CSDP discovers
`λ*`, the largest slack admissible at this relaxation level. We then
try `ε = 2^-k` for `k` chosen so that `2^-k ≲ λ*`, descending until a
candidate certifies. Powers-of-two denominators keep the residual
`p − ε` clean for the LDL reconstruction pipeline. The factor-2 slack
on `λ*` accounts for CSDP imprecision — when `λ*` is reported just
below a clean power of two, we still try the natural largest `ε`.
Returns `none` if CSDP fails, `λ* ≤ 1e-9`, or no candidate ε in the
window admits a verifiable certificate. -/
private def runStrictCore (p : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (ps : List (CMvPolynomial n Rat) := [])
    (maxRoundingDenomLog2 : Nat := 66) (maxDepth : Nat := 0)
    (basisStrategy : BasisStrategy := .newton)
    (maxSubsetCardinality : Nat := 1) :
    IO (Option (StrictResult n)) := do
  if let some cert := tryAffineStrict p gs ps maxRoundingDenomLog2 then
    return some cert
  -- Iteratively deepen alongside `runFeasibilitySearch`: each outer
  -- pass re-runs the LP-slack solve at the higher relaxation. Each
  -- LP-slack solve generally returns a different `λ*` (and thus a
  -- different sweep of ε candidates), so the work isn't redundant
  -- with earlier outer iterations. The inner feasibility call passes
  -- `(maxDepth := extraDeg)`, which is one strictly larger than
  -- necessary — it re-tries depths `0..extraDeg-1` on each `(ε,
  -- extraDeg)` pair. Bounded redundancy; acceptable for the simpler
  -- driver structure.
  for extraDeg in [0:maxDepth + 1] do
    -- The LP-slack pass uses the `.dense` σ₀ basis. The slack solve
    -- estimates `λ*`; dense is more robust against degeneracy and
    -- the gain from pruning here is small compared to the inner
    -- feasibility loops, which do honour `basisStrategy`.
    let (problem, _σBlocks, _eqSpecs, _monos, lambdaBlockIdx?) :=
      buildSdp p gs .lpSlack ps extraDeg .dense maxSubsetCardinality
    let some lambdaBlockIdx := lambdaBlockIdx? | return none
    -- Same pre-CSDP conditioning as `tryOneSdp`. `λ` lives in a primal
    -- block of `sol.X`, so it scales with `X*` and `unscaleSolution`
    -- recovers it in the polynomial scale used to pick rational `ε`.
    let (problem, xShift) := conditionProblem problem
    let sol := solveRecorded problem
    if sol.ret ∉ [0, 3] then continue
    let sol := unscaleSolution sol xShift
    let lambdaStar := readLambda sol lambdaBlockIdx
    if lambdaStar ≤ 0.000000001 then continue
    -- Find the smallest k such that 2^-k ≤ 2·λ*. The exact affine
    -- fast path above handles the linear strict-strict cases where an
    -- infeasible overshoot is dangerous; for the remaining SDP path,
    -- the original tolerance helps when CSDP reports a value just below
    -- a clean power of two.
    let mut bound : Float := 1.0
    let mut k : Nat := 0
    let mut bail := false
    while bound > 2.0 * lambdaStar do
      bound := bound * 0.5
      k := k + 1
      if k > 25 then
        bail := true
        break
    if bail then continue
    -- Try ε = 2^-k, 2^-(k+1), ..., 2^-(k+7). Each is a power-of-two
    -- denominator; the first that closes wins. Pass `extraDeg` as the
    -- inner `maxDepth` cap so the inner search tries up to the same
    -- relaxation as the LP-slack solve that produced `λ*`.
    for j in [0:8] do
      let denom : Nat := 2 ^ (k + j)
      let ε : Rat := 1 / (denom : Rat)
      if hε : 0 < ε then
        let goal : Goal n := .strict p ε hε
        let targetPoly := p - CMvPolynomial.C ε
        match (← runFeasibilitySearch targetPoly gs ps goal maxRoundingDenomLog2
            (maxDepth := extraDeg) (basisStrategy := basisStrategy)
            (maxSubsetCardinality := maxSubsetCardinality)) with
        | some cert => return some { cert, ε, hε }
        | none => pure ()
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

This is Harrison's actual BBR mechanism: the `i = 0` branch of his
`REAL_NONLINEAR_PROVER` `tryall` loop (target `−pol⁰ = −1`), NOT an
`i = 1` Artin form `p = σ₀ + σ₁·(−p)`. The `−1` target yields a far
better-conditioned reduced SDP — the particular solution puts a single
`−1` on the `σ₁` constant entry (`σ₁·(−p)` then supplies the `−1` identity
directly), which rounds cleanly where a `p` target does not. The search
routes through the multi-block reduced Schmüdgen encoder
(`tryReducedSchmudgenSdp`), selected by the `refutation := true` flag
that this function passes to `runFeasibilitySearch` — the only caller
that does so, so no other goal pays for the reduced encoder.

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
  -- The reduced refutation encoder does not thread equality cofactors:
  -- `tryReducedSchmudgenSdp` has no `ps` parameter and checks its
  -- certificate against `[]`. Rather than silently return a certificate
  -- that cannot check against a nonempty `ps`, reject that case up front.
  if !ps.isEmpty then return none
  let augGs := gs ++ [-p]
  -- Target `−(strictProductPoly [])^1 = −(1)^1 = −1`, written in the exact
  -- form `sos_strict_product_sound` expects for `strictGs = []`, `exp = 1`.
  let target : CMvPolynomial n Rat := -(strictProductPoly [] ^ 1)
  let goal : Goal n := .closed target
  runFeasibilitySearch target augGs ps goal maxRoundingDenomLog2
    (maxDepth := maxDepth) (basisStrategy := basisStrategy)
    (maxSubsetCardinality := maxSubsetCardinality) (refutation := true)

/-- Closed non-negativity via the Positivstellensatz `i`-th power refutation
(Harrison's `REAL_NONLINEAR_PROVER` `tryall` loop, `i ≥ 1`).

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
growing-degree CSDP solves, the degree needed is unknown a priori (Harrison
reaches `i, d` as high as `8` on Motzkin), and rational rounding gets harder
as the degree grows. It is gated off by default (`maxPower = 0`) and opted
into per call via `sos (config := { maxRefutationPower := k })`.

Equality hypotheses are rejected up front for the same reason as
`runClosedRefutation`: the reduced refutation encoder does not thread
equality cofactors. -/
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
        (maxSubsetCardinality := maxSubsetCardinality) (refutation := true)) with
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
