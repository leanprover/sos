/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Rational LDLᵀ decomposition for weighted-square Gram reconstruction: the
decomposition itself is in `SOS.LDL.Decompose`; this module turns it
into a list of weighted squares of polynomials.

These are pure executable algorithms. Their *output* is verified
downstream (the certificate's polynomial identity, and the
non-negativity of each weighted-square coefficient, are checked by
`decide +kernel` against `Certificate.checks`); no Lean-side
correctness proofs are needed at this layer.
-/
import SOS.Certificate
import SOS.LDL.Decompose

namespace SOS.LDL

open CPoly

/-! ### Reconstruction: Gram matrix → list of weighted-square terms -/

/-- Compute `Lᵀ · z`. The result has length `ldl.n`; element `i` is
`Σ_k L[k,i] · z[k]`. -/
def transposeMulBasis {nVar : Nat} (ldl : LDLT)
    (basis : Array (CMvPolynomial nVar Rat)) :
    Option (Array (CMvPolynomial nVar Rat)) := Id.run do
  let n := ldl.n
  if basis.size ≠ n then return none
  let mut w : Array (CMvPolynomial nVar Rat) := Array.mkEmpty n
  for i in [0:n] do
    let mut acc : CMvPolynomial nVar Rat := CMvPolynomial.C 0
    for k in [0:n] do
      let lki := ldl.get k i
      if lki ≠ 0 then
        let some bk := basis[k]? | return none
        acc := acc + CMvPolynomial.C lki * bk
    w := w.push acc
  return some w

/-- Given a PSD rational matrix `Q` and a basis polynomial vector `z`,
produce a list of weighted-square terms `(Dᵢ, wᵢ)` representing
`Σᵢ Dᵢ · wᵢ²ᵢ` where `D` is LDLᵀ's diagonal and `w = Lᵀ · z`. Pivots
satisfy `Dᵢ ≥ 0` by `decompose`'s precondition; zero pivots are
dropped. -/
def reconstruct {nVar : Nat} (n : Nat) (Q : Array Rat)
    (basis : Array (CMvPolynomial nVar Rat)) :
    Option (List (Rat × CMvPolynomial nVar Rat)) := Id.run do
  if Q.size ≠ upperSize n then return none
  if basis.size ≠ n then return none
  let some ldl := decompose? n Q | return none
  let some w := transposeMulBasis ldl basis | return none
  let mut acc : Array (Rat × CMvPolynomial nVar Rat) := #[]
  for i in [0:n] do
    let Di := ldl.D[i]!
    let some wi := w[i]? | return none
    if Di ≠ 0 then
      acc := acc.push (Di, wi)
  return some acc.toList

end SOS.LDL
