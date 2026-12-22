/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

A plain-text format for the data of an `SDP`, used to record problems for
benchmarks and regression tests.

    sdp
    blocks 3 2 4d          -- block orders; `d` marks a diagonal block
    m 2                    -- number of constraints
    a <bits> <bits>        -- right-hand side
    c <block> <i> <j> <bits>          -- entry of C (i ≤ j)
    A <k> <block> <i> <j> <bits>      -- entry of A_k (i ≤ j)

Indices are 0-based. Each `<bits>` is the IEEE-754 bit pattern of a
`Float` as a decimal integer, so values survive a round trip exactly.
-/
import SOS.Numeric.SDP

namespace SOS.Numeric

/-- The data from which `SDP.build` assembles a problem. -/
structure SDPData where
  shapes : Array BlockShape
  m : Nat
  a : FloatArray
  ents : Array SDPEntry
  deriving Inhabited

namespace SDPData

def toSDP (d : SDPData) : SDP := SDP.build d.shapes d.m d.a d.ents

private def bits (x : Float) : String := toString x.toBits.toNat

def toText (d : SDPData) : String := Id.run do
  let shape (s : BlockShape) : String := toString s.n ++ (if s.diag then "d" else "")
  let mut out := "sdp\nblocks " ++ " ".intercalate (d.shapes.map shape).toList ++ "\n"
  out := out ++ s!"m {d.m}\n"
  out := out ++ "a " ++ " ".intercalate (d.a.data.map bits).toList ++ "\n"
  for (k?, b, i, j, v) in d.ents do
    match k? with
    | none => out := out ++ s!"c {b} {i} {j} {bits v}\n"
    | some k => out := out ++ s!"A {k} {b} {i} {j} {bits v}\n"
  return out

private def parseFloat (s : String) : Except String Float :=
  match s.toNat? with
  | some n => .ok (Float.ofBits n.toUInt64)
  | none => .error s!"bad value {s}"

private def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"bad index {s}"

def ofText (s : String) : Except String SDPData := do
  let mut shapes : Array BlockShape := #[]
  let mut m := 0
  let mut a : FloatArray := .empty
  let mut ents : Array SDPEntry := #[]
  for line in s.splitOn "\n" do
    let ws := (line.splitOn " ").filter (· ≠ "")
    match ws with
    | [] => pure ()
    | ["sdp"] => pure ()
    | "blocks" :: bs =>
      for b in bs do
        if b.endsWith "d" then
          shapes := shapes.push { n := ← parseNat (String.ofList (b.toList.dropLast)), diag := true }
        else shapes := shapes.push { n := ← parseNat b }
    | ["m", k] => m := ← parseNat k
    | "a" :: vs => for v in vs do a := a.push (← parseFloat v)
    | ["c", b, i, j, v] =>
      ents := ents.push (none, ← parseNat b, ← parseNat i, ← parseNat j, ← parseFloat v)
    | ["A", k, b, i, j, v] =>
      ents := ents.push (some (← parseNat k), ← parseNat b, ← parseNat i, ← parseNat j,
        ← parseFloat v)
    | _ => throw s!"cannot parse line: {line}"
  return { shapes, m, a, ents }

end SDPData

end SOS.Numeric
