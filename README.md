# sos

[![CI](https://github.com/leanprover/sos/actions/workflows/ci.yml/badge.svg)](https://github.com/leanprover/sos/actions/workflows/ci.yml)

A sum-of-squares decision procedure for nonlinear real arithmetic, in
pure Lean 4: the numerical search, the exact rounding and the
kernel-checked certificate all run inside Lean, with no external
solver.

## Adding to your project

Add the following to your `lakefile.toml`:

```toml
[[require]]
name = "sos"
git = "https://github.com/leanprover/sos.git"
rev = "main"
```

Or, in a `lakefile.lean`:

```lean
require sos from git
  "https://github.com/leanprover/sos.git" @ "main"
```

Then `import SOS` and use `by sos`. The library is pure Lean: there are no
system dependencies.

## Status

The `by sos` tactic closes nonlinear-real-arithmetic goals end-to-end:
reify the goal, encode the certificate's Gram matrices as a linear matrix
inequality, solve it with a pure-Lean interior-point method, round the
solution to rationals, decompose via LDLᵀ, and dispatch the matching
verifier-soundness lemma.

## Examples

A curated version of this section lives in
[`SOSTest/Showcase.lean`](SOSTest/Showcase.lean), so `lake test`
checks that these public examples continue to elaborate.

```lean
import SOS

-- Cauchy–Schwarz (rank 1, deg 4, 4 vars)
example (a b c d : ℝ) :
    0 ≤ (a^2 + b^2) * (c^2 + d^2) - (a*c + b*d)^2 := by sos

-- Cyclic Schur, 3 vars
example (a b c : ℝ) : 0 ≤ a^2 + b^2 + c^2 - a*b - b*c - a*c := by sos

-- AM ≥ GM squared
example (x y : ℝ) : 0 ≤ (x^2 + y^2)^2 - 4*x^2*y^2 := by sos

-- Strict positivity, multivariate
example (x y : ℝ) : 0 < x^2 + y^2 + 1 := by sos

-- Infeasibility
example (x : ℝ) : ¬ (x^4 + 1 ≤ 0) := by sos

-- Constrained
example (x : ℝ) (_h : 0 ≤ x) : 0 ≤ x^3 + x := by sos
example (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    0 ≤ x^2 + 2*x*y + y^2 := by sos

-- Strict-inequality hypothesis (promoted to `0 ≤ x` via `le_of_lt`)
example (x : ℝ) (_h : 0 < x) : 0 ≤ x^3 + x := by sos

-- Equality constraint: discriminant of a real-rooted quadratic
example (a b c x : ℝ) (_h : a*x^2 + b*x + c = 0) :
    0 ≤ b^2 - 4*a*c := by sos

-- Discrete goal, lifted/refuted through ℝ
example : ∀ n : ℕ, n ≤ n * n := by sos

-- Euclidean division over ℕ
example : ∀ a b : ℕ, b ≠ 0 → a = b * (a / b) + a % b := by sos
```

`by sos?` reports the witness it found as a `Try this:` suggestion
that you can paste back as a `sos_witness …` invocation, freezing the
proof so it no longer depends on the numerical search at compile time:

```lean
example (x : ℝ) : 0 ≤ x^2 + 1 := by sos?
-- Try this:
--   [apply] sos_witness
--     { sigmas := [([], { terms := [((1 : ℚ), CMvPolynomial.X 0),
--                                   ((1 : ℚ), CMvPolynomial.C (1 : ℚ))] })] }
```

Witness terms are `(c, p)` pairs interpreted as `c · p²`, with
`0 ≤ c` enforced by `Certificate.checks`.

Atoms are recovered as arbitrary `ℝ`-typed subterms (free variables,
function applications, projections — anything the reifier doesn't
recognise as a known operator). Constraint hypotheses can come from
the local context or from `→`-introduced binders.

The Motzkin polynomial `x⁴y² + x²y⁴ + 1 - 3x²y²` is non-negative but
not a sum of squares (Hilbert 1888 / Motzkin 1967), so plain `by sos`
has no certificate to find and correctly fails, caught here by
`fail_if_success`:

```lean
example : True := by
  fail_if_success
    (have : ∀ x y : ℝ,
        0 ≤ x^4 * y^2 + x^2 * y^4 + 1 - 3*x^2*y^2 := by sos)
  trivial
```

Opting into the Positivstellensatz power refutation with
`maxRefutationPower` closes it anyway — `by sos` negates the goal to
`0 < -M`, searches for `M = σ₀ + σ₁·(-M)`, and recovers the exact rational certificate,
which lies on the boundary of the cone of PSD matrices, by facial reduction:

```lean
example (x y : ℝ) : 0 ≤ x^4*y^2 + x^2*y^4 + 1 - 3*x^2*y^2 := by
  sos (config := { maxRefutationPower := 1 })
```

This is off by default because each power is a family of
growing-degree solves whose required degree is not known in
advance; see [Scope and limits](#scope-and-limits).

On these refutation routes `by sos?` suggests
`sos_witness <cert> with refutation := i`, a certificate of `−(−p)^i`
against the hypotheses together with `−p ≥ 0` (for `i = 0`, of `−1`).

When the search fails, the error lists what happened on each route at
each depth, for example

```
sos: search failed to find a certificate
  closed: depths 0–1: the coefficient equations have no solution
  refutation: depths 0–1: the matrix inequality has no solution of moderate size
```

and `set_option trace.sos true` prints every attempt, with its block
sizes, number of parameters, outcome and time.

## How it works

A certificate for `0 ≤ p` under hypotheses `gᵢ ≥ 0` and `pⱼ = 0` is an
identity `p = σ₀ + Σ σ_S·∏_{i∈S} gᵢ + Σ qⱼ·pⱼ` with each σ a sum of
squares. Writing each `σ = zᵀ Q z` over a monomial basis `z` (pruned by
the Newton polytope), matching coefficients gives exact linear equations
in the Gram entries `Q` and the cofactors `q`. These are solved exactly;
the remaining free entries are the parameters `y` of a linear matrix
inequality `G(y) = G₀ + Σ yₖ Gₖ ⪰ 0`, one block per σ.

The matrix inequality is solved by a primal–dual interior-point method
written in Lean (HKM direction, Mehrotra predictor–corrector), compiled
natively with `precompileModules`:

- **Rounding from the interior.** The solver looks for a point strictly
  inside the feasible set, with a margin, and rounds that against a
  schedule of denominators: a point on the boundary of the cone rarely
  survives rounding. The rounded `y` is checked exactly by rational
  LDLᵀ, after a cheap floating-point Cholesky filter.
- **Kernel form.** When the parameters outnumber the equations that cut
  out the image of `G`, the solver works over the matrix entries instead,
  which gives a much smaller system.
- **Early exits.** Infeasibility rays and interior points stop the solve
  as soon as they are found, so an infeasible relaxation costs a few
  iterations.
- **Facial reduction.** When the feasible set has no interior (as for
  Motzkin's polynomial under the power refutation), the common null
  space of its Gram blocks is rounded to rationals and imposed exactly,
  and the smaller problem is solved again.
- **Symmetry.** Variable permutations that fix the problem identify Gram
  entries, shrinking the matrix inequality.
- **Zero-pivot LDLᵀ.** Rank-deficient Grams (`(x + y)²` has Gram
  `[[1,1],[1,1]]`, rank 1) need a zero pivot accepted when its residual
  column is also zero; `SOS.LDL.decompose` does this and
  `LDL.reconstruct` drops those terms.

The certificate is then checked by `decide +kernel`, and the soundness
lemmas reduce to `mul_self_nonneg` (Mathlib) once the goal has been
transported through the `aeval` ring-hom on HexMvPoly's
`CMvPolynomial n ℚ` compatibility façade.

## Implementation notes

The computational engine depends directly on the Mathlib-free
[`Hex.MvPoly`](https://github.com/leanprover/hex-mv-poly) library. Certificate
checking reduces against its kernel-decidable representation. The small
Mathlib-facing layer under `SOS/Mathlib/` supplies only the real interpretation
and operation laws needed by the soundness proofs; SOS does not depend on the
general `hex-mv-poly-mathlib` correspondence package.

## Scope and limits

- **Rational certificates only.** Witnesses live in
  `CMvPolynomial n ℚ` throughout. The solver works in floating point; we
  round its solution against a denominator schedule (the denominators of
  the problem data first, then the integers `[1..31]`, then the powers of
  two `2^5 … 2^66`, capped per-call by `Config.maxRoundingDenomLog2`, the
  base-2 log of the cap, default `66`) and decompose via rational LDLᵀ. Each σ-block is a
  weighted sum of squares `Σᵢ cᵢ · pᵢ²` with `cᵢ ∈ ℚ≥0`; the
  non-negativity is `decide +kernel`-checked at certificate time.
  There is no support for algebraic-extension coefficients — a goal
  whose only SOS witness involves `√2` (or any other irrational) is
  out of reach by construction.

- **Putinar form, with hypotheses as multipliers.** A certificate is
  `target = σ₀ + Σᵢ σᵢ · gᵢ` with each `σᵢ` an SOS, where the `gᵢ`
  are non-negativity hypotheses pulled from `intro`-binders and the
  local context. Recognised constraint shapes are `0 ≤ g`, `g ≤ 0`
  (encoded as `0 ≤ −g`), and `0 < g` (used via `le_of_lt`).
  Unconstrained goals reduce to `target = σ₀`. Strict positivity
  `0 < p` adds a slack: one extra variable `λ ≥ 0`, as its own `1 × 1`
  block, enters via the constant-monomial equality. The solver rounds
  from an interior point, so the rounded `λ` is positive and is the
  certificate's `ε`.
  Infeasibility uses `target = −1`.

- **Bounded relaxation depth.** Multiplier bases are sized from a degree
  bound `D = max(deg(target), maxᵢ deg(gᵢ), maxⱼ deg(pⱼ))`: the σ₀ basis is
  monomials up to `⌈D/2⌉`, and each σ basis grows by one degree per extra
  depth. The search deepens up to `maxDepth` (default `1`, so depths 0 and
  1), trying single hypotheses before products of up to
  `maxSubsetCardinality` of them; a goal needing more is left open unless
  you raise these.

- **Non-SOS non-negative polynomials, opt-in.** A polynomial that is
  non-negative but not a sum of squares (Motzkin
  `x⁴y² + x²y⁴ + 1 − 3x²y²` is the canonical example) has no direct
  certificate, so the default search fails. Setting
  `maxRefutationPower := k` enables the power refutation: for `i = 1 … k` it searches for a certificate of
  `−(−p)^i` against `{−p ≥ 0}` (negate the goal, then refute `0 < −p`),
  and recovers the exact rational certificate from a boundary solution by
  **facial reduction**: the Gram blocks of every solution share a null
  space, which is rounded to rationals and imposed exactly, shrinking
  each block until the problem has an interior. This is off by default:
  each power is a family of growing-degree solves, and the required
  degree is unknown a priori.

- **Search failure is not a soundness failure.** When the solver does not
  converge, when no rounding denominator validates, or when
  LDLᵀ reconstruction can't close the certificate, `by sos` fails with
  "search failed to find a certificate" and a per-route summary. The
  `Certificate.checks` predicate that closes the goal is
  `decide +kernel`-checked against `Certificate n` data, so a proof
  that goes through is independent of the floating-point solver.

## Building and testing

This repository is pinned to the Lean version in
[`lean-toolchain`](lean-toolchain); dependencies are pinned by
[`lake-manifest.json`](lake-manifest.json).

```
git clone https://github.com/leanprover/sos
cd sos
lake exe cache get
lake test
```

`lake test` elaborates `SOSTest`, which runs `by sos` against every
example in [`SOSTest/Examples.lean`](SOSTest/Examples.lean) — each
invocation runs the solver, rounds the Gram matrices, reconstructs the
certificate, and checks it. A passing `lake test` is end-to-end
verification of the search/round/reconstruct/verify pipeline.

### Lean toolchain

`sos` tracks stable Lean releases, together with the matching Mathlib tag and
the Hex release (`hex-mv-poly`, `hex-poly`, `hex-basic`) built for that
toolchain. Bumps are opened, and merged once CI is green, by Kim Morrison's
toolchain-bump agent.

## Architecture

The tactic runs three stages on a `by sos` goal:

1. `SOS.Reify.parseGoalAtomic` in `SOS.Mathlib.Reify` walks the goal expression, collecting
   atomic ℝ-typed subterms into an array and producing untyped
   `SOS.Poly.Raw` ASTs for the conclusion and each constraint
   hypothesis (drawn from `intro`-binders and the local context).
2. `SOS.Engine.solve` owns the complete search policy. It builds the
   Putinar-form matrix inequality, solves it, rounds the solution to
   rationals, runs LDLᵀ, and returns a structured result covering every proof route.
3. `SOS.Mathlib.Tactic` reruns `SOS.Engine.Result.check` and discharges the
   real-arithmetic goal via the matching soundness lemma in
   `SOS.Mathlib.Verifier`.

| Module | What it provides |
|---|---|
| `SOS.Raw` | Mathlib-free `Poly.Raw` and typed `Poly n` ASTs. |
| `SOS.Polynomial` | The narrow operational `Hex.MvPoly` API used by the engine. |
| `SOS.Certificate` | `Goal n`, `SOSDecomp`, `Certificate n`, `checks` predicate. |
| `SOS.Core` | Stable Mathlib-free data and executable-checking interface for proof-facing consumers. |
| `SOS.LDL` | Rational LDLᵀ and Gram→weighted-square reconstruction. |
| `SOS.Numeric.*` | Dense floating-point kernels, block-diagonal SDPs, and the primal–dual interior-point solver. |
| `SOS.LMI` | Rational linear matrix inequalities: image and kernel forms, rounding, exact check, facial reduction. |
| `SOS.Gram` | Certificate shape → exact coefficient equations → matrix inequality → certificate. |
| `SOS.Search.Basis` | Monomial bases (Newton polytope) and constraint products. |
| `SOS.Search.Exact` | Closed-form certificates tried before any numerical solve. |
| `SOS.Search.Shape` | Search options, the attempt log, and certificate shapes. |
| `SOS.Search` | The search over routes, relaxation depth, products and strategies. |
| `SOS.Engine` | Solver façade: public `Config`, `Problem`, `Result`, `solve`, and deterministic `Result.check`. |
| `SOS.Mathlib.Raw` | Interpretation of the raw and typed polynomial syntax over `ℝ`. |
| `SOS.Mathlib.Certificate` | Interpretation of certificate decompositions and checked identities over `ℝ`. |
| `SOS.Mathlib.Polynomial` | Narrow real interpretation and operation-preservation lemmas. |
| `SOS.Mathlib.Verifier` | Certificate/result soundness over `ℝ`. |
| `SOS.Mathlib.Reify` | Atom-collecting Lean-`Expr` walker → `ParsedGoal`. |
| `SOS.Mathlib.Lift` | Lifting and refutation bridges for `ℕ`, `ℤ`, and `ℚ`. |
| `SOS.Mathlib.Tactic` | `by sos`, `by sos?`, `by pure_sos`, and witness elaborators. |
| `SOSTest.Examples` | Worked examples invoking the tactic (`lake test` builds the whole `SOSTest` library). |
| `SOSTest.Showcase` | Curated launch/demo examples that are also covered by `lake test`. |

## Dependencies

| Package | Purpose |
|---|---|
| [`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4) | Real semantics, soundness proofs, reification, lifting and tactic elaboration under `SOS/Mathlib/`. |
| [`leanprover/hex-mv-poly`](https://github.com/leanprover/hex-mv-poly) | Mathlib-free kernel-decidable multivariate-polynomial substrate. |

CI runs on Linux and macOS.

## Contributing

See [`CONTRIBUTING.md`](CONTRIBUTING.md) for development workflow and
test expectations.

## Licence

Apache License 2.0 (see [LICENSE](LICENSE)).

## Acknowledgements

The solver design (rounding from a strictly interior point, kernel-form
solving, early-exit infeasibility detection, and more) follows ideas
from Chris Walton's SOSLean.

## References

- J. Harrison, "Verifying nonlinear real formulas via sums of squares", LNCS 4732, 2007.
- Pablo Parrilo, *Structured Semidefinite Programs and Semialgebraic Geometry* (Caltech PhD, 2000).
- Helena Peyrl & Pablo Parrilo, "Computing sum of squares decompositions with rational coefficients" (Theor. Comput. Sci. 2008).
- [Coq Micromega `psatz`](https://coq.inria.fr/refman/addendum/micromega.html) — design template.
