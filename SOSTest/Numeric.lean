/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Unit tests for the floating-point SDP solver.
-/
import SOS.LMI

open SOS.Numeric

/-- `min y` s.t. `[[y, 1], [1, y]] ⪰ 0`: optimum `y = 1`. -/
def tiny : SDP :=
  SDP.build #[{ n := 2 }] 1 ⟨#[1]⟩
    #[(some 0, 0, 0, 0, 1), (some 0, 0, 1, 1, 1), (none, 0, 0, 1, -1)]

#guard match (solveSDP tiny).status with | .converged => true | _ => false
#guard ((solveSDP tiny).y.get! 0 - 1).abs < 1e-6

/-- `min y` s.t. `[[y, 1], [1, -y]] ⪰ 0` has no feasible point: watched for
a primal ray (no feasible `y`). -/
def tinyInfeasible : SDP :=
  SDP.build #[{ n := 2 }] 1 ⟨#[1]⟩
    #[(some 0, 0, 0, 0, 1), (some 0, 0, 1, 1, -1), (none, 0, 0, 1, -1)]

#guard match (solveSDP tinyInfeasible { watch := { primalRay := some 1e-8 } }).status with
  | .stopped .primalRay => true | _ => false

/-- Diagonal and dense blocks together: `min y₁ + y₂` s.t. `y₁ ≥ 1`, `y₂ ≥ 2`,
`[[y₁, 1], [1, y₂]] ⪰ 0`; optimum `y = (1, 2)`. -/
def mixed : SDP :=
  SDP.build #[{ n := 1 }, { n := 1 }, { n := 2 }] 2 ⟨#[1, 1]⟩
    #[(some 0, 0, 0, 0, 1), (none, 0, 0, 0, 1), (some 1, 1, 0, 0, 1), (none, 1, 0, 0, 2),
      (some 0, 2, 0, 0, 1), (some 1, 2, 1, 1, 1), (none, 2, 0, 1, -1)]

#guard ((solveSDP mixed).dobj - 3).abs < 1e-6

/-! ### Dense kernels -/

#guard (Mat.cholesky ⟨2, ⟨#[4, 2, 2, 3]⟩⟩).map (·.data.data.toList) = some [2, 0, 1, 1.4142135623730951]
#guard (Mat.cholesky ⟨2, ⟨#[1, 2, 2, 1]⟩⟩).isNone
#guard ((Mat.cholInverse ((Mat.cholesky ⟨2, ⟨#[4, 2, 2, 3]⟩⟩).get!)).data.data.toList.zip
    [3/8, -1/4, -1/4, 1/2]).all fun (a, b) => (a - b).abs < 1e-12
#guard dot ⟨#[1, 2, 3, 4, 5, 6, 7]⟩ 1 ⟨#[1, 1, 1, 1, 1, 1, 1, 1]⟩ 0 6 = 27

/-! ### Rounding -/

#guard roundAt 3 0.33334 = 1/3
#guard roundAt 7 (-2.5 / 7) = -3/7
#guard roundAt (2 ^ 66) 1.0 = 1
#guard floatToRat 0.5 = 1/2
#guard defaultDenominators.length = 31 + 62

/-! ### LMI -/
open SOS

def lmiInterior : LMI :=  -- Gram matrices of x⁴ + 1 in the basis (1, x, x²)
  { sizes := #[3], m := 1,
    ents := #[(0, 0, 0, 0, 1), (0, 0, 2, 2, 1), (1, 0, 0, 2, 1), (1, 0, 1, 1, -2)] }
def lmiBoundary : LMI :=  -- [[1, 1], [1, y]]: feasible for y ≥ 1
  { sizes := #[2], m := 1, ents := #[(0, 0, 0, 0, 1), (0, 0, 0, 1, 1), (1, 0, 1, 1, 1)] }
def lmiInfeasible : LMI :=  -- [[y, 1], [1, -y]]
  { sizes := #[2], m := 1, ents := #[(1, 0, 0, 0, 1), (0, 0, 0, 1, 1), (1, 0, 1, 1, -1)] }
/-- Many parameters, one equation: `n × n` matrices with fixed trace `n`. -/
def lmiKernel (n : Nat) : LMI := Id.run do
  -- parameters: every upper entry except (n-1, n-1); G[n-1,n-1] = n − Σ others' diagonal
  let mut ents : Array LMIEntry := #[(0, 0, n-1, n-1, n)]
  let mut k := 1
  for i in [0:n] do
    for j in [i:n] do
      if i == n-1 && j == n-1 then continue
      ents := ents.push (k, 0, i, j, 1)
      if i == j then ents := ents.push (k, 0, n-1, n-1, -1)
      k := k + 1
  return { sizes := #[n], m := k - 1, ents }

def found (o : LMI.Outcome) : Bool := match o with | .found _ => true | _ => false
def infeasible (o : LMI.Outcome) : Bool := match o with | .infeasible _ => true | _ => false

#guard found lmiInterior.solve
#guard found lmiBoundary.solve
#guard infeasible lmiInfeasible.solve
#guard found (lmiKernel 4).solve
#guard (lmiKernel 4).kernel.eqs.size = 1 && (lmiKernel 4).m = 9
#guard found ((lmiKernel 4).solve { kernel := false })
#guard found (lmiInterior.solve { onePhase := false })
#guard infeasible (lmiInfeasible.solve { onePhase := false })
#guard found ((lmiKernel 4).solve { onePhase := false })

/-- `lmiKernel 4` beside the `1 × 1` blocks `y`, `y/2 − 1` and `0`, with
`y` a new parameter: kernel form, with scalar blocks merged into the
diagonal storage ahead of the phase-1 slack. Feasible for `y ≥ 2`. -/
def lmiKernelScalars : LMI :=
  let L := lmiKernel 4
  let y := L.m + 1
  { sizes := L.sizes ++ #[1, 1, 1], m := L.m + 1,
    ents := L.ents ++ #[(y, 1, 0, 0, 1), (y, 2, 0, 0, 1/2), (0, 2, 0, 0, -1)] }

#guard found (lmiKernelScalars.solve { onePhase := false })
#guard found lmiKernelScalars.solve

/-! ### Fraction-free LDLᵀ agrees with rational elimination -/

def ldlCases : List (Nat × Array Rat) :=
  [ (2, #[1, 1, 1]), (3, #[4, 2, 0, 3, 1, 5]), (3, #[1/2, 1/3, 0, 1/5, 0, 0]),
    (3, #[2, -1, 0, 2, -1, 2]), (2, #[1, 2, 1]), (3, #[0, 0, 0, 1, 1/7, 3/7]) ]

#guard ldlCases.all fun ((n : Nat), (Q : Array Rat)) =>
  let s := Q.foldl (fun acc (q : Rat) => Nat.lcm acc q.den) 1
  (LDL.decompose n Q).map (fun (l : LDL.LDLT) => (l.L, l.D)) ==
    (LDL.decomposeFF n Q s).map (fun (l : LDL.LDLT) => (l.L, l.D))
