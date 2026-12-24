/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The certificate search: for each proof route, iterate over relaxation
depth, preordering cardinality and basis strategy, solving one
certificate shape (`SOS.Search.Shape`) at a time.

* Closed positivity and infeasibility: `runSearch`.
* Strict positivity: `runStrict` adds a slack `λ` as an extra `1 × 1`
  Gram block; an exact solution with `λ̂ > 0` certifies `p − λ̂ ≥ 0`, so
  `λ̂` is the certificate's `ε`. Goals that are tight on the boundary of
  the hypotheses go through `runStrictProduct`.
* Refutations of `−p ≥ 0` for closed goals: `runClosedRefutation`
  (target `−1`) and `runNonnegRefutation` (target `−(−p)^i`).

**Shape (Putinar / Schmüdgen form).** For a target `t` over hypotheses
`gᵢ ≥ 0` and `pⱼ = 0`:

    t = σ₀ + Σ_S σ_S · ∏_{i ∈ S} gᵢ + Σⱼ qⱼ · pⱼ

with one Gram block per multiplier and one cofactor basis per equality.
Every candidate is checked exactly with `Certificate.checks` before it is
returned. Each matrix inequality tried is recorded in a `Log`, which the
tactic summarises when the search fails.
-/
import SOS.Certificate
import SOS.EqElim
import SOS.Search.Basis
import SOS.Search.Exact
import SOS.Search.Shape

namespace SOS.Search

open CPoly

variable {n : Nat}

/-! ### Closed positivity and infeasibility -/

/-- Shapes judged infeasible only up to a size bound are retried with
wider bounds when they have at most this many parameters; for larger
ones the second solve costs more than it is likely to find. -/
def maxRetryParams : Nat := 1000

/-- A certificate of `target = σ₀ + Σ_S σ_S·∏_{i∈S} gᵢ + Σⱼ qⱼ·pⱼ` checked
against `goal`.

Deepens the relaxation from `extraDeg = opts.minDepth` to `opts.maxDepth`; at each
depth tries Putinar then Schmüdgen products, and the pruned basis before
the dense one. Shapes whose matrix inequality was judged infeasible only
up to a size bound are retried at the end with wider bounds. -/
private def feasibilityCore (opts : Options) (log : Log) (route : String)
    (target : CMvPolynomial n Rat) (gs ps : List (CMvPolynomial n Rat)) (goal : Goal n) :
    IO (Option (Certificate n)) := do
  let σ₀Deg := Nat.max (Nat.max target.totalDegree
    (gs.foldl (fun acc g => Nat.max acc g.totalDegree) 0))
    (ps.foldl (fun acc p => Nat.max acc p.totalDegree) 0)
  let symmetries := SOS.Symmetry.problemSymmetries target gs ps
  -- the support of `-1` says nothing about the σ₀ basis
  let pruneAllowed : Bool := match goal with
    | .infeasible => false
    | _ => opts.basisStrategy ≠ .dense
  let cfg : LMI.Config :=
    { denominators := roundingSchedule target gs ps opts.maxRoundingDenomLog2 }
  let mut retry : Array (Nat × Nat × BasisStrategy × GramProblem n) := #[]
  for extraDeg in [opts.minDepth:opts.maxDepth + 1] do
    for maxCard in cardinalitySchedule gs opts.maxSubsetCardinality do
      if let some cert := tryConstantProductCertificate target gs ps goal extraDeg maxCard then
        return some cert
      let basisDeg := halfCeil σ₀Deg + extraDeg
      for strat in basisStrategies target opts.basisStrategy pruneAllowed basisDeg
          (gs.isEmpty && ps.isEmpty) do
        let G := shape target gs ps extraDeg strat maxCard symmetries
        match ← attempt log route extraDeg maxCard strat G goal gs ps cfg with
        | .found cert _ => return some cert
        | .lmi (.infeasible true) =>
          if let some a := (← log.get).back? then
            if a.params ≤ maxRetryParams then retry := retry.push (extraDeg, maxCard, strat, G)
        | _ => pure ()
  for (d, c, strat, G) in retry do
    if let .found cert _ ← attempt log s!"{route}, wider bounds" d c strat G goal gs ps
        cfg.relaxed then
      return some cert
  return none

/-- `feasibilityCore`, after substituting away the equalities that can be
solved for a variable (the certificate is lifted back afterwards). -/
def runFeasibilitySearch (opts : Options) (log : Log) (route : String)
    (target : CMvPolynomial n Rat) (gs ps : List (CMvPolynomial n Rat)) (goal : Goal n) :
    IO (Option (Certificate n)) := do
  if let some (elimGoal, gs', ps', map) := SOS.EqElim.eliminateEqualities goal gs ps then
    if ps'.length < ps.length then
      if let some cert ← feasibilityCore opts log route elimGoal.target gs' ps' elimGoal then
        let cert := SOS.EqElim.reconstructCertificate map cert
        if cert.checks goal gs ps then return some cert
  feasibilityCore opts log route target gs ps goal

/-- Closed positivity (`target = p`) or infeasibility (`target = -1`). -/
def runSearch (opts : Options) (log : Log) (goal : Goal n)
    (gs ps : List (CMvPolynomial n Rat)) : IO (Option (Certificate n)) :=
  match goal with
  | .closed p => runFeasibilitySearch opts log "closed" p gs ps goal
  | .infeasible => runFeasibilitySearch opts log "infeasibility" (-1) gs ps goal
  | .strict .. => return none

/-! ### Strict positivity -/

/-- Strict positivity: `p = λ + σ₀ + Σ_S σ_S·∏ gᵢ + Σⱼ qⱼ·pⱼ` with the
slack `λ` as its own `1 × 1` Gram block. The solver works from a strictly
interior point, so a rounded solution has `λ̂ > 0` whenever `p` is strictly
positive with room to spare at this relaxation; `λ̂` is then the
certificate's `ε`. -/
private def strictCore (opts : Options) (log : Log) (p : CMvPolynomial n Rat)
    (gs ps : List (CMvPolynomial n Rat)) : IO (Option (StrictResult n)) := do
  if let some r := tryAffineStrict p gs ps opts.maxRoundingDenomLog2 then
    return some r
  -- an interior point is wanted, so skip the minimum-trace first solve
  let cfg : LMI.Config :=
    { denominators := roundingSchedule p gs ps opts.maxRoundingDenomLog2, onePhase := false }
  let symmetries := SOS.Symmetry.problemSymmetries p gs ps
  -- the slack block takes the constant term, as in `shape`
  let basisTarget := if p.coeff (zeroMono n) = 0 then p - CMvPolynomial.C 1 else p
  let σ₀Deg := Nat.max (Nat.max p.totalDegree
    (gs.foldl (fun acc g => Nat.max acc g.totalDegree) 0))
    (ps.foldl (fun acc q => Nat.max acc q.totalDegree) 0)
  for extraDeg in [opts.minDepth:opts.maxDepth + 1] do
    -- the pruned basis only when it is genuinely smaller than the dense one
    let strategies := basisStrategies basisTarget opts.basisStrategy
      (opts.basisStrategy ≠ .dense) (halfCeil σ₀Deg + extraDeg) (gs.isEmpty && ps.isEmpty)
    for maxCard in cardinalitySchedule gs opts.maxSubsetCardinality do
      for strat in strategies do
        let G := shape p gs ps extraDeg strat maxCard symmetries (slack := true)
        if let .found cert ε ← attempt log "strict" extraDeg maxCard strat G (.closed p) gs ps
            cfg then
          if hε : 0 < ε then
            if cert.checks (.strict p ε hε) gs ps then
              return some { cert, ε, hε }
  return none

/-- `strictCore`, after substituting away solvable equalities. -/
def runStrict (opts : Options) (log : Log) (p : CMvPolynomial n Rat)
    (gs ps : List (CMvPolynomial n Rat)) : IO (Option (StrictResult n)) := do
  if let some (elimGoal, gs', ps', map) :=
      SOS.EqElim.eliminateEqualities (.closed p) gs ps then
    if ps'.length < ps.length then
      if let some res ← strictCore opts log elimGoal.target gs' ps' then
        let cert := SOS.EqElim.reconstructCertificate map res.cert
        if cert.checks (.strict p res.ε res.hε) gs ps then
          return some { res with cert := cert }
  strictCore opts log p gs ps

/-! ### Strict positivity from the strict hypotheses

A strict goal that is tight on the boundary of the hypotheses (such as
`x > 1 ∧ y > 1 ⇒ x · y > x + y − 1`, tight at `(1, 1)`) has no uniform
`ε`. Instead: with `pol = ∏ strictGs`, the product of the strict
hypotheses, search for a closed certificate of `−pol^i` against
`gs ++ [−p]`. If `p ≤ 0` every hypothesis of that list holds, so
`pol^i ≤ 0`, contradicting `pol^i > 0`. See `sos_strict_product_sound`
in `SOS.Mathlib.Verifier`. -/

/-- A strict-product certificate: `strictGs` are the strict hypotheses
(in `0 < g` form) and `exponent` is the `i` of `pol^i`. -/
structure StrictProductResult (n : Nat) where
  cert      : Certificate n
  strictGs  : List (CMvPolynomial n Rat)
  exponent  : Nat

/-- Strict positivity from the strict hypotheses, for exponents `i` from
`1` up to a budget from `p.totalDegree`, `maxDepth` and `deg(pol)`. -/
def runStrictProduct (opts : Options) (log : Log) (p : CMvPolynomial n Rat)
    (gs : List (CMvPolynomial n Rat)) (strictIdxs : List Nat)
    (ps : List (CMvPolynomial n Rat)) : IO (Option (StrictProductResult n)) := do
  if strictIdxs.isEmpty then return none
  let strictGs := strictIdxs.map (fun i => gs.getD i 0)
  let pol := strictProductPoly strictGs
  let polDeg := pol.totalDegree
  if polDeg = 0 then return none
  let augGs := gs ++ [-p]
  let budget (d : Nat) := (p.totalDegree + 2 * d + 2) / polDeg
  let iMax := budget opts.maxDepth
  for i in [1:iMax + 1] do
    let target := -(pol ^ i)
    -- the depths below `minDepth` were searched only for the powers within
    -- that shallower run's budget
    let opts := if opts.minDepth > 0 && i > budget (opts.minDepth - 1) then
      { opts with minDepth := 0 } else opts
    if let some cert ← runFeasibilitySearch opts log s!"strict product, power {i}" target
        augGs ps (.closed target) then
      return some { cert, strictGs, exponent := i }
  return none

/-! ### Refutations -/

/-- `0 ≤ p` (in fact `0 < p`) by refuting `−p ≥ 0`: a closed certificate of
`−1` against `gs ++ [−p]`, i.e. `−1 = σ₀ + Σ σᵢ·gᵢ + σ·(−p) + Σ qⱼ·pⱼ`.
If `p ≤ 0` the right-hand side is `≥ 0`.

This is the `i = 0` case of `runNonnegRefutation`. The `−1` target is far
better conditioned than an Artin form `p = σ₀ + σ₁·(−p)`: a single `−1` on
the `σ₁` constant entry supplies the identity, and rounds cleanly.
Soundness is `sos_strict_product_sound` with `strictGs = []` and
`exponent = 1`. -/
def runClosedRefutation (opts : Options) (log : Log) (p : CMvPolynomial n Rat)
    (gs ps : List (CMvPolynomial n Rat)) : IO (Option (Certificate n)) :=
  let target : CMvPolynomial n Rat := -(strictProductPoly [] ^ 1)
  runFeasibilitySearch opts log "refutation" target (gs ++ [-p]) ps (.closed target)

/-- `0 ≤ p` by the `i`-th power refutation, `i = 1, …, maxPower`: a closed
certificate of `−(−p)^i` against `gs ++ [−p]`. If `−p > 0` the right-hand
side is `≥ 0` while `−(−p)^i < 0` (`sos_nonneg_refutation_sound`).

Unlike `runClosedRefutation`, this applies to non-negative `p` with a real
zero, such as Motzkin's `x⁴y² + x²y⁴ + 1 − 3x²y²`, which is not a sum of
squares. Each `i` is a fresh family of growing-degree solves, so the route
is off by default (`maxPower = 0`). Returns the exponent with the
certificate. -/
def runNonnegRefutation (opts : Options) (log : Log) (p : CMvPolynomial n Rat)
    (gs ps : List (CMvPolynomial n Rat)) (maxPower : Nat) :
    IO (Option (Nat × Certificate n)) := do
  for i in [1:maxPower + 1] do
    let target : CMvPolynomial n Rat := -((-p) ^ i)
    if let some cert ← runFeasibilitySearch opts log s!"refutation, power {i}" target
        (gs ++ [-p]) ps (.closed target) then
      return some (i, cert)
  return none

end SOS.Search
