/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Variable-permutation symmetries of a search problem
`target = σ₀ + Σ_S σ_S·∏ gᵢ + Σ qⱼ·pⱼ`. A permutation `π` of the
variables is a symmetry when it fixes `target`, permutes the inequality
hypotheses `gs` (by a permutation `τ` of their indices) and maps each
equality hypothesis to one up to sign. Then `π` maps the certificate's
blocks to blocks (block `S` to block `τ(S)`), and a certificate can be
averaged over the group, so the search may require
`Q_{τ(S)}[π̂ i, π̂ j] = Q_S[i, j]`, where `π̂` is the lift of `π` to the
block's monomial basis. `SOS.Gram` imposes those equalities.
-/
import SOS.Polynomial
import Std.Data.TreeMap

namespace SOS.Symmetry

open CPoly

/-- Maximum `n` for which we enumerate the full symmetric group `S_n`
(`5! = 120`). For more variables `candidatePermutations` tests a few
generators instead. -/
def maxSymmetryArity : Nat := 5

/-- All permutations of `[0, n)` as length-`n` arrays, in lex order
over the prefix. For `n > maxSymmetryArity` returns just the
identity. -/
partial def allPermutations (n : Nat) : Array (Array Nat) :=
  if n > maxSymmetryArity then
    #[Array.range n]
  else
    let rec go (rem : List Nat) (acc : Array Nat) : Array (Array Nat) :=
      match rem with
      | [] => #[acc]
      | _  => Id.run do
        let mut out : Array (Array Nat) := #[]
        for x in rem do
          out := out ++ go (rem.filter (· ≠ x)) (acc.push x)
        return out
    go (List.range n) #[]

variable {n : Nat}

/-- Local default: the all-zero monomial. Required for `Array.get!` /
`basis[i]!` lookups in this module — `Search.lean` provides the same
instance, but we declare it here too so `SOS.Symmetry` builds standalone. -/
private def zeroMono (n : Nat) : CMvMonomial n :=
  ⟨Array.replicate n 0, by simp⟩

instance : Inhabited (CMvMonomial n) := ⟨zeroMono n⟩

/-- Permute the exponent vector of a monomial under `π : Fin n → Fin n`
(encoded as `perm[i] = π i`): the new monomial `m'` satisfies
`m'[π i] = m[i]`, i.e., variable `Xᵢ` is renamed to `X_{π i}`. -/
def permuteMono (perm : Array Nat) (m : CMvMonomial n) : CMvMonomial n :=
  let invArr : Array Nat := Id.run do
    let mut inv : Array Nat := Array.replicate n 0
    for i in [0:n] do
      let pi := perm[i]?.getD i
      if pi < n then inv := inv.set! pi i
    return inv
  Vector.ofFn fun (j : Fin n) =>
    let k := invArr[j.val]?.getD j.val
    m[k]?.getD 0

/-- Apply a variable permutation to a polynomial: `(π · p)(X) = p(X_π)`.
The new polynomial has, for each support monomial `m` of `p`, the
coefficient of `m` moved onto `permuteMono perm m`. -/
def applyVarPerm (perm : Array Nat) (p : CMvPolynomial n Rat) :
    CMvPolynomial n Rat := Id.run do
  let mut acc : CMvPolynomial n Rat := 0
  for m in p.monomials do
    let c := p.coeff m
    if c ≠ 0 then
      acc := acc + CMvPolynomial.monomial (permuteMono perm m) c
  return acc

/-- Variable permutations worth testing: the whole symmetric group for
at most `maxSymmetryArity` variables; otherwise the adjacent
transpositions, the rotation and the reversal (their orbits are those of
the subgroup they generate, which is all the search uses). -/
def candidatePermutations (n : Nat) : Array (Array Nat) :=
  if n ≤ maxSymmetryArity then allPermutations n
  else Id.run do
    let mut out : Array (Array Nat) := #[]
    for i in [0:n - 1] do
      out := out.push (((Array.range n).set! i (i + 1)).set! (i + 1) i)
    out := out.push ((Array.range n).map fun i => (i + 1) % n)
    out := out.push ((Array.range n).map fun i => n - 1 - i)
    return out

/-- Symmetries of a problem, among the non-identity `candidatePermutations`
(so not necessarily all of them for more than `maxSymmetryArity`
variables): variable permutations `π` fixing
`target`, permuting the inequality hypotheses `gs` (returned as `τ`,
with `π · gs[i] = gs[τ[i]]`), and mapping each equality hypothesis to an
equality hypothesis up to sign. -/
def problemSymmetries (target : CMvPolynomial n Rat)
    (gs ps : List (CMvPolynomial n Rat)) : Array (Array Nat × Array Nat) := Id.run do
  let gsA := gs.toArray
  let mut out : Array (Array Nat × Array Nat) := #[]
  for π in candidatePermutations n do
    if π == Array.range n then continue
    if applyVarPerm π target != target then continue
    if !ps.all (fun p => let q := applyVarPerm π p; ps.any (fun r => r == q || r == -q)) then
      continue
    -- match each `π · gᵢ` with an unused equal hypothesis
    let mut τ : Array Nat := #[]
    let mut used : Array Bool := Array.replicate gsA.size false
    let mut ok := true
    for g in gsA do
      let h := applyVarPerm π g
      match (List.range gsA.size).find? (fun j => !used[j]! && gsA[j]! == h) with
      | some j =>
        τ := τ.push j
        used := used.set! j true
      | none =>
        ok := false
        break
    if ok then out := out.push (π, τ)
  return out

/-! ### Lifting a variable permutation to a block basis -/

/-- Map the monomial basis of one block into another's under a variable
permutation `π`: entry `i` is the index of `permuteMono π basis[i]` in
the target basis (`basisIndex`). `none` if some permuted monomial is
missing there, in which case the caller does not impose the symmetry on
that block. -/
def basisPermutation (perm : Array Nat) (basis : Array (CMvMonomial n))
    (basisIndex : Std.TreeMap (CMvMonomial n) Nat compare) :
    Option (Array Nat) := Id.run do
  let mut out : Array Nat := Array.mkEmpty basis.size
  for i in [0:basis.size] do
    let m := basis[i]!
    let permM := permuteMono perm m
    match basisIndex[permM]? with
    | some j => out := out.push j
    | none   => return none
  return some out

end SOS.Symmetry
