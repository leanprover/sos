/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Pure invariant checks for search / round / reconstruct helpers. These
exercise internal helpers (`monomialsUpTo`,
`LDL.reconstruct`, the rounding-denominator schedule) on degenerate
or boundary inputs, so a refactor that mis-handles the empty / null
case is caught here rather than only by the end-to-end `by sos`
examples in `SOSTest.Examples`.
-/
import SOS.Engine

open SOS CPoly

/-! ### Rounding-denominator schedule (#15, extended in #38, #77, #66)

The default schedule is `[1..31]` followed by the pure powers
`2^5, …, 2^66`. The search puts the denominators of the problem data in
front, and the `maxRoundingDenomLog2` config field (default exponent
`66`) caps the list. -/

open SOS.Numeric in
#guard defaultDenominators.length = 31 + 62
open SOS.Numeric in
#guard defaultDenominators.take 31 = (List.range 31).map (· + 1)
open SOS.Numeric in
#guard (defaultDenominators.drop 31).take 6 = [32, 64, 128, 256, 512, 1024]
open SOS.Numeric in
#guard defaultDenominators.getLast? = some (2 ^ 66)

-- Pure powers only — the densified `3·2^(k-1)` entries are gone.
#guard SOS.Numeric.defaultDenominators.contains 31
#guard SOS.Numeric.defaultDenominators.contains (2 ^ 5)
#guard !SOS.Numeric.defaultDenominators.contains 96

/-! ### `roundAt` regression: large-denominator precision

Before the hybrid rounding, the pure-`Float` path used
`Float.toUInt64` on `x * d + 0.5`, which saturates at `2^64 - 1`.
For denominators above roughly `2^53` this silently produced
nonsense rationals (e.g. `roundAt (2^66) 1.0 = (2^64-1)/2^66 ≈
1/4` instead of `1`). The exact-path fallback fixes this. -/

#guard SOS.Numeric.roundAt (2 ^ 66) 1.0 = 1
#guard SOS.Numeric.roundAt (2 ^ 66) 0.5 = 1 / 2
#guard SOS.Numeric.roundAt (2 ^ 60) (-1.0) = -1
#guard SOS.Numeric.roundAt (2 ^ 49) 1.0 = 1
-- Fast Float path still correct on schedule entries.
#guard SOS.Numeric.roundAt (2 ^ 24) 1.0 = 1
#guard SOS.Numeric.roundAt 3 0.5 = 2 / 3
#guard SOS.Numeric.roundAt 3 (-0.5) = -2 / 3

/-! ### `monomialsUpTo` -/

#guard (SOS.Search.monomialsUpTo 2 2).size = 6

#guard
  match (SOS.Search.monomialsUpTo 2 2)[1]? with
  | some m =>
    let a := CMvMonomial.degreeOf m ⟨0, by decide⟩
    let b := CMvMonomial.degreeOf m ⟨1, by decide⟩
    a = 1 ∧ b = 0
  | none => False

#guard
  let p : CMvPolynomial 1 Rat :=
    CMvPolynomial.X ⟨0, by decide⟩
  match p.monomials with
  | [m] => p.coeff m = 1
  | _ => false

/-! ### Degenerate `LDL.reconstruct` -/

#guard
  match SOS.LDL.reconstruct 2 (#[] : Array Rat)
      (#[] : Array (CMvPolynomial 1 Rat)) with
  | none => true
  | some _ => false
