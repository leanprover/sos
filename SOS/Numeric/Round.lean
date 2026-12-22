/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Conversions between `Rat` and `Float`, and rounding of floating-point
answers to rationals with a chosen denominator.
-/

namespace SOS.Numeric

/-- Bits needed to write `n` (`0` for `0`). -/
def natBits (n : Nat) : Nat := n.log2 + (if n == 0 then 0 else 1)

/-- A `Nat` as a `Float`, using only its leading 62 bits: cheap for huge
numbers, and accurate to well within a `Float`'s precision. -/
def natToFloat (n : Nat) : Float :=
  let b := natBits n
  if b ≤ 62 then n.toUInt64.toFloat
  else ((n >>> (b - 62)).toUInt64.toFloat).scaleB (b - 62 : Nat)

/-- A `Rat` as a `Float` (the nearest or nearly nearest; never trusted). -/
def ratToFloat (q : Rat) : Float :=
  let nb := natBits q.num.natAbs
  let db := natBits q.den
  -- shift both to at most 62 bits, keeping the exponent difference
  let ns := nb - min nb 62
  let ds := db - min db 62
  let n := (q.num.natAbs >>> ns).toUInt64.toFloat
  let d := (q.den >>> ds).toUInt64.toFloat
  let v := (n / d).scaleB ((ns : Int) - ds)
  if q.num < 0 then -v else v

/-- The exact value of a finite `Float` (`0` for NaN and infinities). -/
def floatToRat (x : Float) : Rat :=
  if !x.isFinite || x == 0 then 0
  else
    let (s, e) := x.abs.frExp           -- |x| = s * 2^e, s ∈ [1/2, 1)
    let mant : Nat := (s.scaleB 53).toUInt64.toNat
    let k : Int := e - 53
    let r : Rat :=
      if k ≥ 0 then (mant : Rat) * (2 : Rat) ^ k.toNat
      else (mant : Rat) / (2 : Rat) ^ (-k).toNat
    if x < 0 then -r else r

/-- Nearest integer, ties away from zero. -/
def roundRat (q : Rat) : Int :=
  let a : Nat := (2 * q.num.natAbs + q.den) / (2 * q.den)
  if q.num < 0 then -(a : Int) else a

def twoPow48 : Float := 281474976710656

/-- `x` rounded to the nearest multiple of `1 / d`, for a positive integer
`d`. Uses floating point when that is exact enough, and exact rationals
otherwise. -/
def roundAt (d : Nat) (x : Float) : Rat :=
  if !x.isFinite then 0
  else
    let df := natToFloat d
    let p := x.abs * df
    if d ≤ 2 ^ 48 && p < twoPow48 then
      let a : Nat := (p + 0.5).floor.toUInt64.toNat
      let n : Int := if x < 0 then -(a : Int) else a
      mkRat n d
    else
      mkRat (roundRat (floatToRat x * d)) d

/-- The default rounding schedule: small integers first, then powers of
two. Rounding to small denominators gives small certificates, and an
answer close to a point with small denominators usually rounds to it. -/
def defaultDenominators : List Nat :=
  (List.range 31).map (· + 1) ++ (List.range 62).map (fun i => 2 ^ (i + 5))

end SOS.Numeric
