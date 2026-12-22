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

#eval let r := solveSDP tiny; (repr r.status, r.y, r.dobj, r.pobj, r.err, r.iters)

/-! ### LMI -/
open SOS

def lmiInterior : LMI :=  -- x⁴ + 1 in basis (1, x, x²): interior at y = -1/2
  { sizes := #[3], m := 1,
    ents := #[(0, 0, 0, 0, 1), (0, 0, 2, 2, 1), (1, 0, 0, 2, 1), (1, 0, 1, 1, -2)] }
def lmiBoundary : LMI :=  -- [[1, y], [y, y^2]]-ish: [[1, y], [y, 1]] at y = ±1 only... use 2x2 with off 1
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

def describe (o : LMI.Outcome) : String :=
  match o with
  | .found s => s!"found y={s.y} d={s.denom}"
  | o => o.describe

#eval describe (lmiInterior.solve)
#eval describe (lmiBoundary.solve)
#eval describe (lmiInfeasible.solve)
#eval describe ((lmiKernel 4).solve)
#eval ((lmiKernel 4).kernel.eqs.size, (lmiKernel 4).m)
#eval describe ((lmiKernel 4).solve { kernel := false })
#eval describe (lmiInterior.solve { onePhase := false })
#eval describe (lmiInfeasible.solve { onePhase := false })
