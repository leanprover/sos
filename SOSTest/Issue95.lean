/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SOS

/-!
Regression tests for issue #95. On each goal below `sos` used to hand CSDP
a problem with an empty constraint row (`0 = bᵢ`) or a zero-order block, and
CSDP called `exit()`, killing the Lean process. csdp-ffi's `CSDP.solve` now
removes or rejects those inputs, so `sos` returns: here, with an ordinary
"search failed" error.

The goals come from the Zulip discussion of `x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0`.
The forward direction is out of reach for the current search: it needs the
refutation `x > 0 ⊢ -(x ^ 2) = -1 · x ^ 2`, and the power-refutation route
(`maxRefutationPower`) does not thread equality hypotheses.
-/

/-- error: sos: search failed to find a certificate -/
#guard_msgs in
example (x : ℝ) (h : x ^ 2 = 0) : x = 0 := by sos

/-- error: sos: search failed to find a certificate -/
#guard_msgs in
example (x : ℝ) (h : x ^ 2 ≤ 0) : x = 0 := by sos

/-- error: sos: search failed to find a certificate -/
#guard_msgs in
example (x : ℝ) (h : x ^ 2 = 0) : x ≤ 0 := by sos

/-- error: sos: search failed to find a certificate -/
#guard_msgs in
example (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) : x = 0 := by sos

-- A false goal with no hypotheses: the basis is empty, so the SDP has a
-- single zero-order block (BLAS `dgemm` with `M = 0` used to exit).
/-- error: sos: search failed to find a certificate -/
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
