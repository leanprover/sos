/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SOS

/-!
Regression tests for issue #95. On each goal below `sos` used to hand the
numerical solver a problem with an empty constraint row (`0 = bᵢ`) or a
zero-order block, which killed the Lean process. `sos` must return, here
with an ordinary "search failed" error.

The goals come from the Zulip discussion of `x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0`.
By default the forward direction fails: it needs a power refutation, such as
`−x² = −1 · x²` against `x² = 0` for `x ≤ 0`, which is off by default. The
failure message lists what each route tried. With `maxRefutationPower := 2`
all four goals close (see the end of this file).
-/

/-- error: sos: search failed to find a certificate
  closed: depth 0: the matrix inequality has no solution of moderate size, depth 1: the numerical solver did not converge
  closed, wider bounds: depth 0: the numerical solver did not converge -/
#guard_msgs in
example (x : ℝ) (h : x ^ 2 = 0) : x = 0 := by sos

/-- error: sos: search failed to find a certificate
  closed: depths 0–1: the matrix inequality has no solution of moderate size
  closed, wider bounds: depths 0–1: the numerical solver did not converge -/
#guard_msgs in
example (x : ℝ) (h : x ^ 2 ≤ 0) : x = 0 := by sos

/-- error: sos: search failed to find a certificate
  closed: depth 0: the matrix inequality has no solution of moderate size, depth 1: the numerical solver did not converge
  closed, wider bounds: depth 0: the numerical solver did not converge -/
#guard_msgs in
example (x : ℝ) (h : x ^ 2 = 0) : x ≤ 0 := by sos

/-- error: sos: search failed to find a certificate
  closed: depth 0: the matrix inequality has no solution of moderate size, depth 1: the coefficient equations have no solution; the numerical solver did not converge
  closed, wider bounds: depth 0: the numerical solver did not converge -/
#guard_msgs in
example (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) : x = 0 := by sos

-- A false goal with no hypotheses: the basis is empty, so the problem has
-- a single zero-order block.
/-- error: sos: search failed to find a certificate
  closed: depths 0–1: the coefficient equations have no solution
  refutation: depths 0–1: the matrix inequality has no solution of moderate size
  refutation, wider bounds: depths 0–1: the matrix inequality has no solution of moderate size -/
#guard_msgs in
example (x : ℝ) : x = 0 := by sos

-- `↔` is not in the fragment `sos` accepts: split it first.
/-- error: sos: goal not in supported fragment -/
#guard_msgs in
example (x y : ℝ) : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by sos

-- Neighbouring goals from the same discussion that `sos` does prove.
example (x : ℝ) (h : x = 0) : x = 0 := by sos
example (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) : x ^ 2 = 0 := by sos
example (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) : x ^ 2 = 0 ∧ y ^ 2 = 0 := by sos
example (x : ℝ) (h : x ^ 2 ≤ 0) : x ^ 2 = 0 := by sos
example (x y : ℝ) (hx : x = 0) (hy : y = 0) : x ^ 2 + y ^ 2 = 0 := by sos

/-! The same goals, with the power refutation enabled. -/

example (x : ℝ) (h : x ^ 2 = 0) : x ≤ 0 := by sos (config := { maxRefutationPower := 2 })
example (x : ℝ) (h : x ^ 2 = 0) : x = 0 := by sos (config := { maxRefutationPower := 2 })
example (x : ℝ) (h : x ^ 2 ≤ 0) : x = 0 := by sos (config := { maxRefutationPower := 2 })
example (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) : x = 0 := by
  sos (config := { maxRefutationPower := 2 })
