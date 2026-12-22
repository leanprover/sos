/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Classic sum-of-squares benchmark goals: closed `0 ≤ p` / `0 < p` /
`¬ p ≤ 0` conclusions with `0 ≤ g`, `g ≤ 0`, `0 < g` and `g = 0`
hypotheses, the Zeng et al. battery, and ℕ/ℤ goals closed through the
negate-and-refute path.
-/
import SOS

open SOS CPoly

/-! ### Direct SOS, no hypotheses -/

-- 2-variable degree-4
example (x y : ℝ) :
    0 ≤ 2*x^4 + 2*x^3*y - x^2*y^2 + 5*y^4 := by sos

-- 3-variable degree-4
example (x y z : ℝ) :
    0 ≤ x^4 - (2*y*z + 1)*x^2 + (y^2*z^2 + 2*y*z + 2) := by sos

-- 2-variable degree-4
example (x y : ℝ) :
    0 ≤ 4*x^4 + 4*x^3*y - 7*x^2*y^2 - 2*x*y^3 + 10*y^4 := by sos

-- 2-variable degree-10 sparse. Half-Newton-polytope
-- pruning (#23) closes the SDP that the dense `monomialsUpTo 2 5`
-- basis (21 monomials) cannot.
example (x y : ℝ) :
    0 ≤ 4*x^4*y^6 + x^2 - x*y^2 + y^2 := by sos

-- 2-variable degree-6, Motzkin-like form. Needs depth-2
-- iterative deepening; closes post-Newton with the explicit opt-in.
example (x z : ℝ) :
    0 ≤ 4096 * (x^4 + x^2 + z^6 - 3*x^2*z^2) + 729 := by
  sos (config := { maxDepth := 2 })

-- 2-variable degree-6 with a linear `30*x*y` term and constants (and,
-- below, a rearranged form of the same polynomial).
example (x y : ℝ) :
    0 ≤ 120*x^2 - 63*x^4 + 10*x^6 + 30*x*y - 120*y^2 + 120*y^4 + 31 := by sos

-- 3-variable degree-6
example (x y z : ℝ) :
    0 ≤ 9*x^2*y^4 + 9*x^2*z^4 + 36*x^2*y^3 + 36*x^2*y^2
        - 48*x*y*z^2 + 4*y^4 + 4*z^4 - 16*y^3 + 16*y^2 := by sos

-- Motzkin × `(x²+y²+z²)` is SOS (Hilbert-17 style witness)
example (x y z : ℝ) :
    0 ≤ (x^2 + y^2 + z^2) *
        (x^4*y^2 + x^2*y^4 + z^6 - 3*x^2*y^2*z^2) := by sos

-- 3-variable degree-4 with linear+constant tail.
example (x y z : ℝ) :
    0 ≤ x^4 + y^4 + z^4 - 4*x*y*z + x + y + z + 3 := by sos

-- 100·(sum of squares) − 588: needs a non-trivial decomposition.
example (x : ℝ) :
    0 ≤ 100*((2*x - 2)^2 + (x^3 - 8*x - 2)^2) - 588 := by sos

-- The previous polynomial, rearranged.
example (x y : ℝ) :
    0 ≤ x^2*(120 - 63*x^2 + 10*x^4) + 30*x*y
        + 30*y^2*(4*y^2 - 4) + 31 := by sos

/-! ### Hard univariate examples -/

-- Degree-12 univariate
example (x : ℝ) :
    0 ≤ 98*x^12 - 980*x^10 + 3038*x^8 - 2968*x^6
        + 1022*x^4 - 84*x^2 + 2 := by sos

-- Degree-14 univariate
example (x : ℝ) :
    0 ≤ 2*x^14 - 84*x^12 + 1022*x^10 - 2968*x^8
        + 3038*x^6 - 980*x^4 + 98*x^2 := by sos

-- A `1/7` margin on the degree-4 polynomial with the linear tail.
example (x y z : ℝ) :
    0 ≤ x^4 + y^4 + z^4 - 4*x*y*z + x + y + z + 3 - 1/7 := by sos

/-! ### Zeng et al. (JSC 37, 2004) -/

-- 3-var degree-6 Schur-style
example (x y z : ℝ) :
    0 ≤ x^6 + y^6 + z^6 - 3*x^2*y^2*z^2 := by sos

-- 3-var degree-4
example (x y z : ℝ) :
    0 ≤ x^4 + y^4 + z^4 + 1 - 4*x*y*z := by sos

-- 3-var degree-4, dense
example (x y z : ℝ) :
    0 ≤ x^4 + 2*x^2*z + x^2 - 2*x*y*z + 2*y^2*z^2
        + 2*y*z^2 + 2*z^2 - 2*x + 2*y*z + 1 := by sos

-- The hard Zeng case, reported in the literature to need a high
-- relaxation level; after Newton-polytope pruning (#23) it closes at
-- the default level.
example (x y z : ℝ) :
    0 ≤ x^4*y^4 - 2*x^5*y^3*z^2 + x^6*y^2*z^4
        + 2*x^2*y^3*z - 4*x^3*y^2*z^3 + 2*x^4*y*z^5
        + z^2*y^2 - 2*z^4*y*x + z^6*x^2 := by sos

-- 4-variable degree-4, with `Z₂×Z₂` symmetry.
example (x y z w : ℝ) :
    0 ≤ x^4 + 4*x^2*y^2 + 2*x*y*z^2 + 2*x*y*w^2 + y^4 + z^4 + w^4
        + 2*z^2*w^2 + 2*x^2*w + 2*y^2*w + 2*x*y + 3*w^2 + 2*z^2 + 1 := by sos

-- 4-variable degree-6
example (x y z w : ℝ) :
    0 ≤ w^6 + 2*z^2*w^3 + x^4 + y^4 + z^4 + 2*x^2*w + 2*x^2*z
        + 3*x^2 + w^2 + 2*z*w + z^2 + 2*z + 2*w + 1 := by sos

/-! ### Putinar-style hypotheses -/

-- Issue #50: a linear strict-strict goal. The exact
-- affine strict path closes this before the SDP search.
example (x a : ℝ) (_h1 : 3*x + 7*a < 4) (_h2 : 3 < 2*x) :
    a < 0 := by sos

-- `0 ≤ x ∧ 0 ≤ y ⇒ x*y*(x+y)² ≤ (x²+y²)²`
example (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    0 ≤ (x^2 + y^2)^2 - x*y*(x + y)^2 := by sos

-- `x ≥ 1 ∧ y ≥ 1 ⇒ x*y ≥ x + y - 1`. The natural
-- certificate is `(x-1)(y-1) = 1·g₁·g₂`, i.e. a *product* of the two
-- inequality multipliers — a preordering term, not a quadratic-module
-- term `σ₀ + Σ σᵢ·gᵢ`. Closed via Schmüdgen-style enumeration of
-- constraint products (issue #38); the search tries Putinar first
-- (which fails here) and falls back to the preordering monoid.
example (x y : ℝ) (_hx : 0 ≤ x - 1) (_hy : 0 ≤ y - 1) :
    0 ≤ x*y - (x + y - 1) := by sos

-- Strict version of the above. Boundary-tight at
-- `x = y = 1`, so `runStrict`'s LP-slack pass finds no uniform ε.
-- Closes via the strict-product Positivstellensatz fallback (issue
-- #46), which finds the certificate `(x−1)(y−1) > 0` structurally
-- from the strict hypotheses and an SOS identity over the augmented
-- constraint list `[x−1, y−1, −(xy − (x+y−1))]`.
example (x y : ℝ) (_hx : 0 < x - 1) (_hy : 0 < y - 1) :
    0 < x*y - (x + y - 1) := by sos

-- `0 ≤ x,y,z ∧ x+y+z ≤ 3 ⇒ xy+xz+yz ≥ 3xyz`. Closes
-- via the Schmüdgen-style preordering enumeration (issue #38).
example (x y z : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (_hz : 0 ≤ z)
    (_hs : x + y + z - 3 ≤ 0) :
    0 ≤ x*y + x*z + y*z - 3*x*y*z := by sos

-- Interval `[2,4]³` Schur, via the preordering products.
example (x y z : ℝ)
    (_hx1 : 0 ≤ x - 2) (_hx2 : 0 ≤ 4 - x)
    (_hy1 : 0 ≤ y - 2) (_hy2 : 0 ≤ 4 - y)
    (_hz1 : 0 ≤ z - 2) (_hz2 : 0 ≤ 4 - z) :
    0 ≤ 2*(x*z + x*y + y*z) - (x^2 + y^2 + z^2) := by sos

-- Dodecahedral, intervals to `125841/50000`.
example (x y z : ℝ)
    (_hx1 : 0 ≤ x - 2) (_hx2 : 0 ≤ 125841/50000 - x)
    (_hy1 : 0 ≤ y - 2) (_hy2 : 0 ≤ 125841/50000 - y)
    (_hz1 : 0 ≤ z - 2) (_hz2 : 0 ≤ 125841/50000 - z) :
    0 ≤ 2*(x*z + x*y + y*z) - (x^2 + y^2 + z^2) := by sos

-- Sharp `≥ 12` bound on the `[2,4]³` interval.
example (x y z : ℝ)
    (_hx1 : 0 ≤ x - 2) (_hx2 : 0 ≤ 4 - x)
    (_hy1 : 0 ≤ y - 2) (_hy2 : 0 ≤ 4 - y)
    (_hz1 : 0 ≤ z - 2) (_hz2 : 0 ≤ 4 - z) :
    0 ≤ 2*(x*z + x*y + y*z) - (x^2 + y^2 + z^2) - 12 := by sos

/-! ### Equality-hypothesis ports

The default `maxDepth := 1` is enough to close the spherical
constraint forms and the discriminant identity. For the `xy = 1` forms
the natural certificate has a degree-1 cofactor; those close too. -/

-- `x²+y²+z² = 1 → 0 ≤ 3 − (x+y+z)²`. Cofactor `q := −3`
-- (degree 0, within the search's basis bound) and SOS residual
-- `(x−y)² + (y−z)² + (z−x)²`.
example (x y z : ℝ) (_h : x^2 + y^2 + z^2 = 1) :
    0 ≤ 3 - (x + y + z)^2 := by sos

-- Control: same conclusion without the equality fails (false at
-- `x := y := z := 2`).
example : True := by
  fail_if_success
    (have : ∀ x y z : ℝ, 0 ≤ 3 - (x + y + z)^2 := by sos)
  trivial

-- `w²+x²+y²+z² = 1 → (w+x+y+z)² ≤ 4`. Four-variable
-- analogue of the previous goal. Search finds σ₀ = Σ_{i<j} (vᵢ - vⱼ)² and q = -4.
example (w x y z : ℝ) (_h : w^2 + x^2 + y^2 + z^2 = 1) :
    0 ≤ 4 - (w + x + y + z)^2 := by sos

-- Control: false at `w = x = y = z := 10`.
example : True := by
  fail_if_success
    (have : ∀ w x y z : ℝ, 0 ≤ 4 - (w + x + y + z)^2 := by sos)
  trivial

-- Discriminant: `a·x²+b·x+c = 0 → 0 ≤ b² − 4ac`.
-- Identity: `b² − 4ac = (2ax + b)² + (−4a)·(ax² + bx + c)`. The
-- cofactor `−4a` has degree 1, so the default `maxDepth := 1` is
-- enough — pre-Newton this took ~2.5 min, now closes in ~10s.
example (a b c x : ℝ) (_h : a*x^2 + b*x + c = 0) :
    0 ≤ b^2 - 4*a*c := by sos

-- Control: false at `a = c := 1, b := 0`.
example : True := by
  fail_if_success
    (have : ∀ a b c : ℝ, 0 ≤ b^2 - 4*a*c := by sos)
  trivial

-- `x*y = 1 → 0 ≤ x² + y² − x*y*(x+y)`. Working modulo
-- `xy − 1` leaves the residual `x² + y² − x − y`, which is only
-- nonneg on the variety `V(xy = 1)` and needs degree-≥-2 SOS work to
-- certify globally; the default `maxDepth := 1` finds that certificate.
example (x y : ℝ) (_h : x*y = 1) :
    0 ≤ x^2 + y^2 - x*y*(x + y) := by sos

-- `0 ≤ x ∧ 0 ≤ y ∧ x*y = 1 ⇒ x + y ≤ x² + y²`. The
-- companion above drops the `0 ≤ x, 0 ≤ y`
-- hypotheses. Conclusion is written in the natural `a ≤ b` shape; the
-- reifier rewrites it as `0 ≤ b − a` via the sub-bridge.
example (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y) (_h : x*y = 1) :
    x + y ≤ x^2 + y^2 := by sos

/-! ### Negate-and-refute path

ℕ/ℤ goals whose polynomial inequality is *not* a Putinar consequence of
the constraints over ℝ — they hold only because the variables are
restricted to the integer points of the cone. The lift pre-pass tries
the direct Putinar path first; on failure it negates the conclusion,
applies the integer discreteness rewrite `¬ (a ≤ b) ⟺ b + 1 ≤ a`, and
hands the resulting system to the existing `.infeasible` SOS arm. See
`SOS.Lift.refuteToReal`. -/

-- The canonical example. The Putinar relaxation over ℝ fails: at `n = 0.5` (admissible, `n ≥ 0`)
-- the polynomial `n² − n = −0.25 < 0`. Refute path finds the rational
-- infeasibility cert `(5·↑n − 3)²/16 + (5/16)·↑n + (25/16)·(↑n − ↑n² −
-- 1) = −1`.
example : ∀ n : ℕ, n ≤ n * n := by sos

-- ℤ analogue with explicit non-negativity precondition.
example : ∀ n : ℤ, 0 ≤ n → n ≤ n * n := by sos

-- ℕ with a strict precondition `0 < n`. The discreteness rewrite
-- applied at every hypothesis turns `0 < n` into `1 ≤ n`; the
-- `0 ≤ ↑n` fact from `Nat.cast_nonneg` carries the search.
example : ∀ n : ℕ, 0 < n → n ≤ n * n := by sos

-- Control: the inequality goes the other way for almost all `n`,
-- so the search shouldn't find a refutation certificate.
example : True := by
  fail_if_success
    (have : ∀ n : ℕ, n * n ≤ n := by sos)
  trivial

-- `∀ m n : ℕ. 2·m + n = (n + m) + m`. Pure ring identity
-- over ℕ; exercises the ℕ-lift pre-pass on a degenerate (no SOS work
-- needed) equality goal.
example : ∀ m n : ℕ, 2*m + n = (n + m) + m := by sos
