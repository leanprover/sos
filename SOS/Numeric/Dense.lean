/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Dense floating-point linear algebra for the interior-point solver.

Nothing computed here is trusted: the search rounds every floating-point
answer to rationals and checks it exactly. The code is therefore written
for speed, not for proofs about its results.

Two primitives carry almost all of the work:

* `dot`: `Σₖ a[ia+k] * b[ib+k]` over a contiguous range;
* `axpy`: `y[iy+k] += α * x[ix+k]` over a contiguous range.

Each checks its index range once and then runs a loop over `USize`
indices whose accesses are proved in bounds, so the compiled loop does
no per-element bounds checks. `dot` keeps four independent partial sums,
which lets the C compiler vectorise it. If a range check fails (which
callers never intend), a slow checked loop computes the same value.

Matrices are square, dense and row-major. Every routine that multiplies
matrices only needs products `A * Bᵀ`, computed as dot products of rows;
since the matrices it is applied to are symmetric, this covers all the
products the solver needs.

Floating-point constants are top-level definitions: a literal inside a
function body is rebuilt from its decimal digits each time it is
evaluated.
-/

namespace SOS.Numeric

/-! ### Constants -/

def fZero : Float := 0
def fOne : Float := 1
def fHalf : Float := 0.5
def fTwo : Float := 2

/-! ### Index arithmetic -/

theorem usize_add_toNat {a b : USize} (h : a.toNat + b.toNat < USize.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt h]

theorem usize_lt_toNat {a b : USize} (h : a < b) : a.toNat < b.toNat :=
  USize.lt_iff_toNat_lt.mp h

theorem usize_lit_toNat (c : Nat) (hc : c < 2 ^ 32 := by decide) :
    (OfNat.ofNat c : USize).toNat = c := by
  have := USize.le_size
  exact USize.toNat_ofNat_of_lt' (by omega)

/-- `k + c` for a small literal `c`, without overflow. -/
theorem usize_add_lit {k : USize} (c : Nat) (h : k.toNat + c < USize.size)
    (hc : c < 2 ^ 32 := by decide) : (k + OfNat.ofNat c).toNat = k.toNat + c := by
  rw [usize_add_toNat (by rw [usize_lit_toNat c hc]; omega), usize_lit_toNat c hc]

theorem FloatArray.size_uset' (y : FloatArray) (i : USize) (v : Float)
    (h : i.toNat < y.size) : (y.uset i v h).size = y.size := by
  cases y; simp only [FloatArray.uset, FloatArray.size, Array.uset]; exact Array.size_set ..

/-! ### Dot product -/

/-- Remainder loop of `dot`: one product per step. -/
def dotTail (a b : FloatArray) (ia ib len : USize)
    (ha : ia.toNat + len.toNat ≤ a.size) (hb : ib.toNat + len.toNat ≤ b.size)
    (hsa : ia.toNat + len.toNat < USize.size) (hsb : ib.toNat + len.toNat < USize.size)
    (k : USize) (acc : Float) : Float :=
  if h : k < len then
    have hk := usize_lt_toNat h
    have e1 : (ia + k).toNat = ia.toNat + k.toNat := usize_add_toNat (by omega)
    have e2 : (ib + k).toNat = ib.toNat + k.toNat := usize_add_toNat (by omega)
    dotTail a b ia ib len ha hb hsa hsb (k + 1)
      (acc + a.uget (ia + k) (by omega) * b.uget (ib + k) (by omega))
  else acc
termination_by len.toNat - k.toNat
decreasing_by
  have _hk := usize_lt_toNat h
  have : (k + 1).toNat = k.toNat + 1 := usize_add_lit 1 (by omega)
  omega

/-- Main loop of `dot`: four products per step into four partial sums. -/
def dotQuad (a b : FloatArray) (ia ib len : USize)
    (ha : ia.toNat + len.toNat ≤ a.size) (hb : ib.toNat + len.toNat ≤ b.size)
    (hsa : ia.toNat + len.toNat < USize.size) (hsb : ib.toNat + len.toNat < USize.size)
    (k : USize) (s0 s1 s2 s3 : Float) : Float :=
  if h : k.toNat + 4 ≤ len.toNat then
    have h0 : (ia + k).toNat = ia.toNat + k.toNat := usize_add_toNat (by omega)
    have g0 : (ib + k).toNat = ib.toNat + k.toNat := usize_add_toNat (by omega)
    have k1 : (k + 1).toNat = k.toNat + 1 := usize_add_lit 1 (by omega)
    have k2 : (k + 2).toNat = k.toNat + 2 := usize_add_lit 2 (by omega)
    have k3 : (k + 3).toNat = k.toNat + 3 := usize_add_lit 3 (by omega)
    have k4 : (k + 4).toNat = k.toNat + 4 := usize_add_lit 4 (by omega)
    have h1 : (ia + (k + 1)).toNat = ia.toNat + k.toNat + 1 := by
      rw [usize_add_toNat (by omega)]; omega
    have h2 : (ia + (k + 2)).toNat = ia.toNat + k.toNat + 2 := by
      rw [usize_add_toNat (by omega)]; omega
    have h3 : (ia + (k + 3)).toNat = ia.toNat + k.toNat + 3 := by
      rw [usize_add_toNat (by omega)]; omega
    have g1 : (ib + (k + 1)).toNat = ib.toNat + k.toNat + 1 := by
      rw [usize_add_toNat (by omega)]; omega
    have g2 : (ib + (k + 2)).toNat = ib.toNat + k.toNat + 2 := by
      rw [usize_add_toNat (by omega)]; omega
    have g3 : (ib + (k + 3)).toNat = ib.toNat + k.toNat + 3 := by
      rw [usize_add_toNat (by omega)]; omega
    dotQuad a b ia ib len ha hb hsa hsb (k + 4)
      (s0 + a.uget (ia + k) (by omega) * b.uget (ib + k) (by omega))
      (s1 + a.uget (ia + (k + 1)) (by omega) * b.uget (ib + (k + 1)) (by omega))
      (s2 + a.uget (ia + (k + 2)) (by omega) * b.uget (ib + (k + 2)) (by omega))
      (s3 + a.uget (ia + (k + 3)) (by omega) * b.uget (ib + (k + 3)) (by omega))
  else
    dotTail a b ia ib len ha hb hsa hsb k ((s0 + s1) + (s2 + s3))
termination_by len.toNat - k.toNat
decreasing_by
  have : (k + 4).toNat = k.toNat + 4 := usize_add_lit 4 (by omega)
  omega

/-- Checked fallback for `dot`, used only if the range check fails. -/
def dotSlow (a : FloatArray) (ia : Nat) (b : FloatArray) (ib len : Nat) : Float := Id.run do
  let mut s := fZero
  for k in [0:len] do
    s := s + a.get! (ia + k) * b.get! (ib + k)
  return s

/-- `Σ_{k < len} a[ia + k] * b[ib + k]`. -/
def dot (a : FloatArray) (ia : Nat) (b : FloatArray) (ib len : Nat) : Float :=
  if h : ia + len ≤ a.size ∧ ib + len ≤ b.size ∧ ia + len < USize.size ∧
      ib + len < USize.size then
    have hia : ia < USize.size := by omega
    have hib : ib < USize.size := by omega
    have hl : len < USize.size := by omega
    have e1 : (USize.ofNat ia).toNat = ia := USize.toNat_ofNat_of_lt' hia
    have e2 : (USize.ofNat ib).toNat = ib := USize.toNat_ofNat_of_lt' hib
    have e3 : (USize.ofNat len).toNat = len := USize.toNat_ofNat_of_lt' hl
    dotQuad a b (USize.ofNat ia) (USize.ofNat ib) (USize.ofNat len)
      (by omega) (by omega) (by omega) (by omega) 0 fZero fZero fZero fZero
  else
    dotSlow a ia b ib len

/-! ### axpy -/

/-- Loop of `axpy`. -/
def axpyLoop (alpha : Float) (x : FloatArray) (ix iy len : USize)
    (hx : ix.toNat + len.toNat ≤ x.size)
    (hsx : ix.toNat + len.toNat < USize.size) (hsy : iy.toNat + len.toNat < USize.size)
    (k : USize) (y : FloatArray) (hy : iy.toNat + len.toNat ≤ y.size) : FloatArray :=
  if h : k < len then
    have hk := usize_lt_toNat h
    have e1 : (ix + k).toNat = ix.toNat + k.toNat := usize_add_toNat (by omega)
    have e2 : (iy + k).toNat = iy.toNat + k.toNat := usize_add_toNat (by omega)
    let v := y.uget (iy + k) (by omega) + alpha * x.uget (ix + k) (by omega)
    let y' := y.uset (iy + k) v (by omega)
    have hy' : iy.toNat + len.toNat ≤ y'.size := by simp only [y', FloatArray.size_uset']; omega
    axpyLoop alpha x ix iy len hx hsx hsy (k + 1) y' hy'
  else y
termination_by len.toNat - k.toNat
decreasing_by
  have _hk := usize_lt_toNat h
  have : (k + 1).toNat = k.toNat + 1 := usize_add_lit 1 (by omega)
  omega

/-- `y[iy + k] += alpha * x[ix + k]` for `k < len`. -/
def axpy (alpha : Float) (x : FloatArray) (ix : Nat) (y : FloatArray) (iy len : Nat) :
    FloatArray :=
  if h : ix + len ≤ x.size ∧ iy + len ≤ y.size ∧ ix + len < USize.size ∧
      iy + len < USize.size then
    have hix : ix < USize.size := by omega
    have hiy : iy < USize.size := by omega
    have hl : len < USize.size := by omega
    have e1 : (USize.ofNat ix).toNat = ix := USize.toNat_ofNat_of_lt' hix
    have e2 : (USize.ofNat iy).toNat = iy := USize.toNat_ofNat_of_lt' hiy
    have e3 : (USize.ofNat len).toNat = len := USize.toNat_ofNat_of_lt' hl
    axpyLoop alpha x (USize.ofNat ix) (USize.ofNat iy) (USize.ofNat len)
      (by omega) (by omega) (by omega) 0 y (by omega)
  else Id.run do
    let mut y := y
    for k in [0:len] do
      y := y.set! (iy + k) (y.get! (iy + k) + alpha * x.get! (ix + k))
    return y

/-! ### Sparse gather -/

/-- Loop of `gatherScatter`. -/
def gatherScatterLoop (val : FloatArray) (key pos : Array Nat) (W : FloatArray) (e : Nat)
    (he : e ≤ val.size ∧ e ≤ key.size ∧ e ≤ pos.size) (off : Nat)
    (t : Nat) (out : FloatArray) : FloatArray :=
  if h : t < e then
    let p := pos[t]'(by omega)
    let q := off + key[t]'(by omega)
    let w := if hp : p < W.size then W[p] else fZero
    let out := if hq : q < out.size then out.set q (out[q] + val[t]'(by omega) * w) hq
      else out
    gatherScatterLoop val key pos W e he off (t + 1) out
  else out
termination_by e - t

/-- `out[off + key[t]] += val[t] * W[pos[t]]` for `t ∈ [s, e)`. Out-of-range
positions read as zero and out-of-range targets are skipped. -/
def gatherScatter (val : FloatArray) (key pos : Array Nat) (W : FloatArray) (s e : Nat)
    (out : FloatArray) (off : Nat) : FloatArray :=
  if he : e ≤ val.size ∧ e ≤ key.size ∧ e ≤ pos.size then
    gatherScatterLoop val key pos W e he off s out
  else out

/-! ### Vectors -/

/-- A vector of `n` copies of `v`. -/
def vecReplicate (n : Nat) (v : Float) : FloatArray := Id.run do
  let mut a := FloatArray.emptyWithCapacity n
  for _ in [0:n] do a := a.push v
  return a

/-- `a + alpha * b`, elementwise; `b` must be at least as long as `a`. -/
@[inline] def vecAxpy (a : FloatArray) (alpha : Float) (b : FloatArray) : FloatArray :=
  axpy alpha b 0 a 0 a.size

/-- `alpha * a`, elementwise. -/
def vecScale (alpha : Float) (a : FloatArray) : FloatArray := Id.run do
  let mut r := a
  for i in [0:a.size] do r := r.set! i (alpha * a.get! i)
  return r

@[inline] def vecDot (a b : FloatArray) : Float := dot a 0 b 0 (min a.size b.size)

@[inline] def vecNorm (a : FloatArray) : Float := (vecDot a a).sqrt

/-- Largest absolute value of an entry (`0` for the empty vector). -/
def vecMaxAbs (a : FloatArray) : Float := Id.run do
  let mut m := fZero
  for i in [0:a.size] do
    let v := (a.get! i).abs
    if v > m then m := v
  return m

/-- Every entry finite (no NaN, no infinity). -/
def vecFinite (a : FloatArray) : Bool := Id.run do
  for i in [0:a.size] do
    if !(a.get! i).isFinite then return false
  return true

/-! ### Square matrices -/

/-- A dense `n × n` matrix, row-major. -/
structure Mat where
  n : Nat
  data : FloatArray
  deriving Inhabited

namespace Mat

def zero (n : Nat) : Mat := ⟨n, vecReplicate (n * n) fZero⟩

/-- `s * I`. -/
def scalarId (n : Nat) (s : Float) : Mat := Id.run do
  let mut d := vecReplicate (n * n) fZero
  for i in [0:n] do d := d.set! (i * n + i) s
  return ⟨n, d⟩

@[inline] def get (A : Mat) (i j : Nat) : Float := A.data.get! (i * A.n + j)

@[inline] def set (A : Mat) (i j : Nat) (v : Float) : Mat :=
  { A with data := A.data.set! (i * A.n + j) v }

@[inline] def add (A B : Mat) : Mat := { A with data := vecAxpy A.data fOne B.data }
@[inline] def sub (A B : Mat) : Mat := { A with data := vecAxpy A.data (-fOne) B.data }
/-- `A + alpha * B`. -/
@[inline] def axpyM (A : Mat) (alpha : Float) (B : Mat) : Mat :=
  { A with data := vecAxpy A.data alpha B.data }
@[inline] def scale (alpha : Float) (A : Mat) : Mat := { A with data := vecScale alpha A.data }

/-- `A + s * I`. -/
def addDiag (A : Mat) (s : Float) : Mat := Id.run do
  let mut d := A.data
  for i in [0:A.n] do
    let p := i * A.n + i
    d := d.set! p (d.get! p + s)
  return { A with data := d }

/-- Frobenius inner product `⟨A, B⟩ = Σ A[i,j] B[i,j]`. -/
@[inline] def inner (A B : Mat) : Float := vecDot A.data B.data

@[inline] def normF (A : Mat) : Float := vecNorm A.data

def trace (A : Mat) : Float := Id.run do
  let mut s := fZero
  for i in [0:A.n] do s := s + A.get i i
  return s

def transpose (A : Mat) : Mat := Id.run do
  let n := A.n
  let mut d := A.data
  for i in [0:n] do
    for j in [0:n] do
      d := d.set! (i * n + j) (A.data.get! (j * n + i))
  return ⟨n, d⟩

/-- `(A + Aᵀ) / 2`. -/
def symmetrize (A : Mat) : Mat := Id.run do
  let n := A.n
  let mut d := A.data
  for i in [0:n] do
    for j in [i+1:n] do
      let v := fHalf * (A.data.get! (i * n + j) + A.data.get! (j * n + i))
      d := d.set! (i * n + j) v
      d := d.set! (j * n + i) v
  return ⟨n, d⟩

/-- `A * Bᵀ`. For symmetric `B` this is `A * B`. -/
def mulT (A B : Mat) : Mat := Id.run do
  let n := A.n
  let mut d := vecReplicate (n * n) fZero
  for i in [0:n] do
    for j in [0:n] do
      d := d.set! (i * n + j) (dot A.data (i * n) B.data (j * n) n)
  return ⟨n, d⟩

/-- `A * Bᵀ` for matrices whose product is known to be symmetric: only
the upper triangle is computed. -/
def mulTSym (A B : Mat) : Mat := Id.run do
  let n := A.n
  let mut d := vecReplicate (n * n) fZero
  for i in [0:n] do
    for j in [i:n] do
      let v := dot A.data (i * n) B.data (j * n) n
      d := d.set! (i * n + j) v
      d := d.set! (j * n + i) v
  return ⟨n, d⟩

/-- `A * v`. -/
def mulVec (A : Mat) (v : FloatArray) : FloatArray := Id.run do
  let n := A.n
  let mut r := vecReplicate n fZero
  for i in [0:n] do
    r := r.set! i (dot A.data (i * n) v 0 n)
  return r

/-- Every entry finite. -/
@[inline] def finite (A : Mat) : Bool := vecFinite A.data

/-! ### Cholesky -/

/-- Off-diagonal mass, relative to the whole, below which the Jacobi
iteration stops. -/
def jacobiTol : Float := 1e-24

/-- Eigenvalues of a symmetric matrix and an orthonormal matrix whose
columns are corresponding eigenvectors, by cyclic Jacobi rotations. -/
def symEigen (A : Mat) (sweeps : Nat := 60) : FloatArray × Mat := Id.run do
  let n := A.n
  let mut a := A.data
  let mut v := (scalarId n fOne).data
  let total := vecDot a a
  for _ in [0:sweeps] do
    let mut off := fZero
    for p in [0:n] do
      for q in [p+1:n] do
        off := off + a.get! (p * n + q) * a.get! (p * n + q)
    if off ≤ jacobiTol * total then break
    for p in [0:n] do
      for q in [p+1:n] do
        let apq := a.get! (p * n + q)
        if apq != fZero then
          let θ := (a.get! (q * n + q) - a.get! (p * n + p)) / (fTwo * apq)
          let t := (if θ ≥ fZero then fOne else -fOne) / (θ.abs + (θ * θ + fOne).sqrt)
          let c := fOne / (t * t + fOne).sqrt
          let sn := t * c
          for k in [0:n] do
            let akp := a.get! (k * n + p)
            let akq := a.get! (k * n + q)
            a := (a.set! (k * n + p) (c * akp - sn * akq)).set! (k * n + q) (sn * akp + c * akq)
          for k in [0:n] do
            let apk := a.get! (p * n + k)
            let aqk := a.get! (q * n + k)
            a := (a.set! (p * n + k) (c * apk - sn * aqk)).set! (q * n + k) (sn * apk + c * aqk)
          for k in [0:n] do
            let vkp := v.get! (k * n + p)
            let vkq := v.get! (k * n + q)
            v := (v.set! (k * n + p) (c * vkp - sn * vkq)).set! (k * n + q) (sn * vkp + c * vkq)
  let mut ev := FloatArray.emptyWithCapacity n
  for i in [0:n] do ev := ev.push (a.get! (i * n + i))
  return (ev, ⟨n, v⟩)

/-- Lower-triangular Cholesky factor `L` with `A = L Lᵀ` (upper part zero),
or `none` if a pivot is not positive and finite (in particular, if `A` is
not positive definite). Only the lower triangle of `A` is read. -/
def cholesky (A : Mat) : Option Mat := Id.run do
  let n := A.n
  let mut L := vecReplicate (n * n) fZero
  for j in [0:n] do
    let s := A.data.get! (j * n + j) - dot L (j * n) L (j * n) j
    if !(s > fZero) || !s.isFinite then return none
    let d := s.sqrt
    L := L.set! (j * n + j) d
    for i in [j+1:n] do
      let t := A.data.get! (i * n + j) - dot L (i * n) L (j * n) j
      L := L.set! (i * n + j) (t / d)
  return some ⟨n, L⟩

/-- Positive definite, as decided by `cholesky`. -/
@[inline] def isPosDef (A : Mat) : Bool := (cholesky A).isSome

/-- Solve `L Lᵀ x = b` given the Cholesky factor `L`. -/
def cholSolve (L : Mat) (b : FloatArray) : FloatArray := Id.run do
  let n := L.n
  -- forward: L z = b
  let mut z := b
  for i in [0:n] do
    let s := z.get! i - dot L.data (i * n) z 0 i
    z := z.set! i (s / L.data.get! (i * n + i))
  -- backward: Lᵀ x = z, by columns of Lᵀ (= rows of L)
  let mut x := z
  for ii in [0:n] do
    let i := n - 1 - ii
    let xi := x.get! i / L.data.get! (i * n + i)
    x := x.set! i xi
    x := axpy (-xi) L.data (i * n) x 0 i
  return x

/-- `A⁻¹` from the Cholesky factor `L` of `A`.

Row `j` of `T = L⁻ᵀ` (upper triangular) is the solution of `L t = eⱼ`,
which vanishes before position `j`; then
`A⁻¹[p,q] = Σ_{k ≥ max p q} T[p,k] T[q,k]`. -/
def cholInverse (L : Mat) : Mat := Id.run do
  let n := L.n
  let mut T := vecReplicate (n * n) fZero
  for j in [0:n] do
    T := T.set! (j * n + j) (fOne / L.data.get! (j * n + j))
    for i in [j+1:n] do
      let s := dot L.data (i * n + j) T (j * n + j) (i - j)
      T := T.set! (j * n + i) (-s / L.data.get! (i * n + i))
  let mut d := vecReplicate (n * n) fZero
  for p in [0:n] do
    for q in [p:n] do
      let v := dot T (p * n + q) T (q * n + q) (n - q)
      d := d.set! (p * n + q) v
      d := d.set! (q * n + p) v
  return ⟨n, d⟩

/-- Number of bisection steps when a full step leaves the cone: the step
taken is shortened by a fixed fraction anyway, so a resolution of `1/64`
is plenty. -/
def stepBisections : Nat := 6

/-- Returned by the step-length routines when a full step stays inside
the cone. -/
def unblockedStep : Float := 2

/-- The largest `α ∈ [0, 1]` (up to bisection accuracy) such that
`X + α dX` is positive definite, given that `X` is; `unblockedStep` if
`X + dX` is positive definite. -/
def maxStep (X dX : Mat) (bisections : Nat := stepBisections) : Float := Id.run do
  if isPosDef (X.add dX) then return unblockedStep
  let mut lo := fZero
  let mut hi := fOne
  for _ in [0:bisections] do
    let mid := fHalf * (lo + hi)
    if isPosDef (X.axpyM mid dX) then lo := mid else hi := mid
  -- Very short steps: keep halving until something positive works.
  if lo == fZero then
    for _ in [0:60] do
      hi := fHalf * hi
      if isPosDef (X.axpyM hi dX) then return hi
  return lo

end Mat

/-- The supremum of the `α ∈ [0, 2]` with `x + α dx > 0` entrywise, given
`x > 0` (`2 = Mat.unblockedStep` if nothing blocks). -/
def vecMaxStep (x dx : FloatArray) : Float := Id.run do
  let mut a := Mat.unblockedStep
  for i in [0:x.size] do
    let d := dx.get! i
    if d < fZero then
      let r := -(x.get! i) / d
      if r < a then a := r
  return a

end SOS.Numeric
