/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Disc arithmetic over `ℂ` with integer centres, checked by the kernel

A disc `B : GB` has centre `(re + im·i)/S` and radius `rad/S`, `S = 2¹⁰⁰`, with `re im : ℤ` and
`rad : ℕ`; `B.Mem z` says `‖z − centre‖ ≤ rad/S`. The operations `add`, `sub`, `mul`, `div` (by a
natural number) and `ofInt` are computable, round the centre down to the grid, and enlarge the
radius to cover the rounding, so that `z ∈ A`, `w ∈ B` give `z + w ∈ A + B`, `z w ∈ A B`, and so on
(`mem_add`, `mem_mul`, `mem_div`, …). The bound `‖centre‖ ≤ nrm/S` used for products is checked:
`nrm` is a Newton square root with `re² + im² ≤ nrm²` verified (`le_sqrtUB_sq`).

Polynomial expressions `Pexp` with integer constants and division by natural numbers are evaluated
both in `ℂ` (`Pexp.eval`) and on discs (`Pexp.ball`), and `Pexp.mem_ball` says the value lies in
the disc. On top of this:

* `mem_exp`: `e^x` from a disc for `x`, by the Taylor polynomial in Horner form (`expH`) and the
  remainder bound `Complex.exp_bound'`;
* `norm_tail_le`, `mem_series`: the value of a series `Σ cₙ qⁿ` with `|cₙ| ≤ n²`, from a disc for
  `q`, the exact `cₙ` for `n < L` (Horner form, `horner`), and the tail bound
  `Σ_{n ≥ L} n² ρⁿ ≤ L⁴ ρ^L/(L² − (L + 1)² ρ)` for `‖q‖ ≤ ρ`;
* `ne_zero_of_mem`: a disc with `rad² < re² + im²` does not contain `0`.

All numbers are integers; the kernel evaluates the discs with `decide +kernel`.
-/

open Complex Finset

noncomputable section

namespace TauTrack.RankLadder.Rung3.Ball

/-! ## Discs -/

/-- The scale exponent. -/
def K : ℕ := 100

/-- The scale `S = 2¹⁰⁰`. -/
def S : ℕ := 2 ^ K

theorem S_pos : 0 < S := by unfold S; positivity

theorem S_real_pos : (0 : ℝ) < S := by exact_mod_cast S_pos

/-- A disc with centre `(re + im·i)/S` and radius `rad/S`. -/
structure GB where
  re : ℤ
  im : ℤ
  rad : ℕ
  deriving DecidableEq

/-- Newton's iteration for `⌊√n⌋`, with fuel. -/
def newtonAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if (x + n / x) / 2 < x then newtonAux n f ((x + n / x) / 2) else x

/-- An upper bound for `√n`, checked: `n ≤ sqrtUB n ^ 2` (`le_sqrtUB_sq`). -/
def sqrtUB (n : ℕ) : ℕ :=
  if n ≤ (newtonAux n 64 (2 ^ (Nat.log2 n / 2 + 1)) + 1) * (newtonAux n 64 (2 ^ (Nat.log2 n / 2 + 1)) + 1)
  then newtonAux n 64 (2 ^ (Nat.log2 n / 2 + 1)) + 1 else n + 1

theorem le_sqrtUB_sq (n : ℕ) : n ≤ sqrtUB n * sqrtUB n := by
  unfold sqrtUB
  split_ifs with h
  · exact h
  · nlinarith

namespace GB

/-- The centre `(re + im·i)/S`. -/
def center (B : GB) : ℂ := ⟨(B.re : ℝ) / S, (B.im : ℝ) / S⟩

/-- `z` lies in the disc: `‖z − centre‖ ≤ rad/S`. -/
def Mem (B : GB) (z : ℂ) : Prop := ‖z - B.center‖ ≤ (B.rad : ℝ) / S

/-- `S · ‖centre‖ ≤ nrm`. -/
def nrm (B : GB) : ℕ := sqrtUB (B.re.natAbs ^ 2 + B.im.natAbs ^ 2)

theorem norm_center_le (B : GB) : ‖B.center‖ ≤ (B.nrm : ℝ) / S := by
  have h := le_sqrtUB_sq (B.re.natAbs ^ 2 + B.im.natAbs ^ 2)
  have hz : ((B.re.natAbs ^ 2 + B.im.natAbs ^ 2 : ℕ) : ℤ) ≤ ((B.nrm * B.nrm : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at hz
  rw [sq_abs, sq_abs] at hz
  have hr : (B.re : ℝ) ^ 2 + (B.im : ℝ) ^ 2 ≤ (B.nrm : ℝ) ^ 2 := by
    have := (Int.cast_le (R := ℝ)).mpr hz
    push_cast at this
    nlinarith
  have hS := S_real_pos
  have h2 : ‖B.center‖ ^ 2 ≤ ((B.nrm : ℝ) / S) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk, center]
    simp only
    rw [div_pow]
    have : (B.re : ℝ) / S * ((B.re : ℝ) / S) + (B.im : ℝ) / S * ((B.im : ℝ) / S) =
        ((B.re : ℝ) ^ 2 + (B.im : ℝ) ^ 2) / (S : ℝ) ^ 2 := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_right hr (by positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h2

theorem norm_le_of_mem {B : GB} {z : ℂ} (h : B.Mem z) : ‖z‖ ≤ ((B.nrm + B.rad : ℕ) : ℝ) / S := by
  have h1 := norm_center_le B
  have h2 : ‖z‖ ≤ ‖z - B.center‖ + ‖B.center‖ := by
    simpa using norm_add_le (z - B.center) B.center
  rw [Nat.cast_add, add_div]
  unfold Mem at h
  linarith

/-! ### Rounding -/

theorem ediv_round (x : ℤ) {m : ℕ} (hm : 0 < m) :
    0 ≤ (x : ℝ) / m - ((x / (m : ℤ) : ℤ) : ℝ) ∧ (x : ℝ) / m - ((x / (m : ℤ) : ℤ) : ℝ) < 1 := by
  have h := Int.emod_add_ediv_mul x m
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
  have h1 : x % (m : ℤ) < m := Int.emod_lt_of_pos _ (by exact_mod_cast hm)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : (x : ℝ) = ((x % (m : ℤ) : ℤ) : ℝ) + m * ((x / (m : ℤ) : ℤ) : ℝ) := by
    rw [mul_comm]; exact_mod_cast h.symm
  have h0' : (0 : ℝ) ≤ ((x % (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast h0
  have h1' : ((x % (m : ℤ) : ℤ) : ℝ) < m := by exact_mod_cast h1
  have e : (x : ℝ) / m - ((x / (m : ℤ) : ℤ) : ℝ) = ((x % (m : ℤ) : ℤ) : ℝ) / m := by
    rw [hx]; field_simp; ring
  rw [e]
  exact ⟨div_nonneg h0' hmR.le, (div_lt_one hmR).mpr h1'⟩

theorem abs_ediv_round_le (x : ℤ) {m : ℕ} (hm : 0 < m) :
    |(x : ℝ) / m - ((x / (m : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  obtain ⟨h0, h1⟩ := ediv_round x hm
  rw [abs_of_nonneg h0]
  exact h1.le

theorem natDiv_le (X : ℕ) {m : ℕ} (hm : 0 < m) : (X : ℝ) / m ≤ ((X / m : ℕ) : ℝ) + 1 := by
  have h := Nat.div_add_mod X m
  have h1 := Nat.mod_lt X hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hX : (X : ℝ) = m * ((X / m : ℕ) : ℝ) + ((X % m : ℕ) : ℝ) := by exact_mod_cast h.symm
  have h1' : ((X % m : ℕ) : ℝ) < m := by exact_mod_cast h1
  rw [div_le_iff₀ hmR, hX]
  nlinarith

/-- A complex number whose two parts are at most `1/S` in absolute value has norm at most `2/S`. -/
theorem norm_le_two_div {z : ℂ} (h1 : |z.re| ≤ 1 / S) (h2 : |z.im| ≤ 1 / S) :
    ‖z‖ ≤ 2 / S := by
  have := Complex.norm_le_abs_re_add_abs_im z
  have e : (2 : ℝ) / S = 1 / S + 1 / S := by ring
  linarith

/-! ### Operations -/

/-- The integer `k`, exactly. -/
def ofInt (k : ℤ) : GB := ⟨k * S, 0, 0⟩

/-- Sum. -/
def add (A B : GB) : GB := ⟨A.re + B.re, A.im + B.im, A.rad + B.rad⟩

/-- Difference. -/
def sub (A B : GB) : GB := ⟨A.re - B.re, A.im - B.im, A.rad + B.rad⟩

/-- Product, the centre rounded down to the grid. -/
def mul (A B : GB) : GB :=
  ⟨(A.re * B.re - A.im * B.im) / (S : ℤ), (A.re * B.im + A.im * B.re) / (S : ℤ),
    (A.nrm * B.rad + B.nrm * A.rad + A.rad * B.rad) / S + 3⟩

/-- Quotient by a natural number, the centre rounded down to the grid. -/
def div (A : GB) (m : ℕ) : GB := ⟨A.re / (m : ℤ), A.im / (m : ℤ), A.rad / m + 3⟩

/-- The radius enlarged by `r/S`. -/
def widen (A : GB) (r : ℕ) : GB := ⟨A.re, A.im, A.rad + r⟩

theorem center_ofInt (k : ℤ) : (ofInt k).center = k := by
  have hS := S_real_pos.ne'
  apply Complex.ext <;> simp [center, ofInt, hS]

theorem mem_ofInt (k : ℤ) : (ofInt k).Mem k := by
  rw [Mem, center_ofInt, sub_self, norm_zero]
  simp [ofInt]

theorem center_add (A B : GB) : (add A B).center = A.center + B.center := by
  apply Complex.ext <;> simp [center, add, add_div]

theorem center_sub (A B : GB) : (sub A B).center = A.center - B.center := by
  apply Complex.ext <;> simp [center, sub, sub_div]

theorem mem_add {A B : GB} {z w : ℂ} (hz : A.Mem z) (hw : B.Mem w) : (add A B).Mem (z + w) := by
  unfold Mem at *
  rw [center_add]
  have e : z + w - (A.center + B.center) = (z - A.center) + (w - B.center) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  simp only [add, Nat.cast_add, add_div]
  linarith

theorem mem_sub {A B : GB} {z w : ℂ} (hz : A.Mem z) (hw : B.Mem w) : (sub A B).Mem (z - w) := by
  unfold Mem at *
  rw [center_sub]
  have e : z - w - (A.center - B.center) = (z - A.center) - (w - B.center) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  simp only [sub, Nat.cast_add, add_div]
  linarith

theorem norm_center_mul_sub_le (A B : GB) :
    ‖A.center * B.center - (mul A B).center‖ ≤ 2 / S := by
  have hS := S_pos
  have hSR := S_real_pos
  apply norm_le_two_div
  · have h := abs_ediv_round_le (A.re * B.re - A.im * B.im) hS
    have e : (A.center * B.center - (mul A B).center).re =
        (((A.re * B.re - A.im * B.im : ℤ) : ℝ) / S -
          (((A.re * B.re - A.im * B.im) / (S : ℤ) : ℤ) : ℝ)) / S := by
      simp only [Complex.sub_re, Complex.mul_re, center, mul]
      push_cast
      field_simp
    rw [e, abs_div, abs_of_pos hSR]
    exact div_le_div_of_nonneg_right h hSR.le
  · have h := abs_ediv_round_le (A.re * B.im + A.im * B.re) hS
    have e : (A.center * B.center - (mul A B).center).im =
        (((A.re * B.im + A.im * B.re : ℤ) : ℝ) / S -
          (((A.re * B.im + A.im * B.re) / (S : ℤ) : ℤ) : ℝ)) / S := by
      simp only [Complex.sub_im, Complex.mul_im, center, mul]
      push_cast
      field_simp
    rw [e, abs_div, abs_of_pos hSR]
    exact div_le_div_of_nonneg_right h hSR.le

theorem mem_mul {A B : GB} {z w : ℂ} (hz : A.Mem z) (hw : B.Mem w) : (mul A B).Mem (z * w) := by
  have hS := S_pos
  have hSR := S_real_pos
  have hc := norm_center_mul_sub_le A B
  have hA := norm_center_le A
  have hB := norm_center_le B
  unfold Mem at *
  set a := A.center
  set b := B.center
  have e : z * w - (mul A B).center = (a * b - (mul A B).center) + a * (w - b) + b * (z - a) +
      (z - a) * (w - b) := by ring
  rw [e]
  have h1 : ‖a * (w - b)‖ ≤ (A.nrm : ℝ) / S * ((B.rad : ℝ) / S) := by
    rw [norm_mul]; exact mul_le_mul hA hw (norm_nonneg _) (by positivity)
  have h2 : ‖b * (z - a)‖ ≤ (B.nrm : ℝ) / S * ((A.rad : ℝ) / S) := by
    rw [norm_mul]; exact mul_le_mul hB hz (norm_nonneg _) (by positivity)
  have h3 : ‖(z - a) * (w - b)‖ ≤ (A.rad : ℝ) / S * ((B.rad : ℝ) / S) := by
    rw [norm_mul]; exact mul_le_mul hz hw (norm_nonneg _) (by positivity)
  have hX := natDiv_le (A.nrm * B.rad + B.nrm * A.rad + A.rad * B.rad) hS
  push_cast at hX
  refine norm_add₄_le.trans ?_
  rw [show ((mul A B).rad : ℝ) =
    (((A.nrm * B.rad + B.nrm * A.rad + A.rad * B.rad) / S : ℕ) : ℝ) + 3 by simp [mul]]
  have key : (A.nrm : ℝ) / S * ((B.rad : ℝ) / S) + (B.nrm : ℝ) / S * ((A.rad : ℝ) / S) +
      (A.rad : ℝ) / S * ((B.rad : ℝ) / S) =
      ((A.nrm : ℝ) * B.rad + B.nrm * A.rad + A.rad * B.rad) / S / S := by
    field_simp
  have hX' : ((A.nrm : ℝ) * B.rad + B.nrm * A.rad + A.rad * B.rad) / S / S ≤
      ((((A.nrm * B.rad + B.nrm * A.rad + A.rad * B.rad) / S : ℕ) : ℝ) + 1) / S :=
    div_le_div_of_nonneg_right hX hSR.le
  have e2 : ((((A.nrm * B.rad + B.nrm * A.rad + A.rad * B.rad) / S : ℕ) : ℝ) + 3) / S =
      ((((A.nrm * B.rad + B.nrm * A.rad + A.rad * B.rad) / S : ℕ) : ℝ) + 1) / S + 2 / S := by
    ring
  rw [e2]
  linarith

theorem mem_div {A : GB} {z : ℂ} (hz : A.Mem z) (m : ℕ) : (div A m).Mem (z / m) := by
  have hSR := S_real_pos
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : (div A 0).center = 0 := by apply Complex.ext <;> simp [center, div]
    rw [Mem, h0, Nat.cast_zero, div_zero, sub_zero, norm_zero]
    positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold Mem at *
  have e : z / m - (div A m).center = (z - A.center) / m + (A.center / m - (div A m).center) := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(z - A.center) / m‖ ≤ (A.rad : ℝ) / S / m := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right hz hmR.le
  have h2 : ‖A.center / m - (div A m).center‖ ≤ 2 / S := by
    apply norm_le_two_div
    · have h := abs_ediv_round_le A.re hm
      have e : (A.center / m - (div A m).center).re =
          ((A.re : ℝ) / m - ((A.re / (m : ℤ) : ℤ) : ℝ)) / S := by
        simp only [Complex.sub_re, Complex.div_natCast_re, center, div]
        field_simp
      rw [e, abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right h hSR.le
    · have h := abs_ediv_round_le A.im hm
      have e : (A.center / m - (div A m).center).im =
          ((A.im : ℝ) / m - ((A.im / (m : ℤ) : ℤ) : ℝ)) / S := by
        simp only [Complex.sub_im, Complex.div_natCast_im, center, div]
        field_simp
      rw [e, abs_div, abs_of_pos hSR]
      exact div_le_div_of_nonneg_right h hSR.le
  have hX := natDiv_le A.rad hm
  have h3 : (A.rad : ℝ) / S / m ≤ (((A.rad / m : ℕ) : ℝ) + 1) / S := by
    rw [div_div, mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right hX hSR.le
  rw [show ((div A m).rad : ℝ) = ((A.rad / m : ℕ) : ℝ) + 3 by simp [div]]
  have e2 : (((A.rad / m : ℕ) : ℝ) + 3) / S = (((A.rad / m : ℕ) : ℝ) + 1) / S + 2 / S := by ring
  rw [e2]
  linarith

theorem mem_widen {A : GB} {y z : ℂ} (hy : A.Mem y) {r : ℕ} (h : ‖z - y‖ ≤ (r : ℝ) / S) :
    (widen A r).Mem z := by
  unfold Mem at *
  have hc : (widen A r).center = A.center := rfl
  have e : z - (widen A r).center = (z - y) + (y - A.center) := by rw [hc]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  simp only [widen, Nat.cast_add, add_div]
  linarith

/-- `A ⊆ B`: `‖centre A − centre B‖ + rad A ≤ rad B`, the distance bounded by `sqrtUB`. -/
def le (A B : GB) : Bool :=
  sqrtUB ((A.re - B.re).natAbs ^ 2 + (A.im - B.im).natAbs ^ 2) + A.rad ≤ B.rad

theorem mem_of_le {A B : GB} {z : ℂ} (h : A.Mem z) (hle : le A B = true) : B.Mem z := by
  have hSR := S_real_pos
  have hle' := of_decide_eq_true hle
  have hd := norm_center_le ⟨A.re - B.re, A.im - B.im, 0⟩
  have hc : (⟨A.re - B.re, A.im - B.im, 0⟩ : GB).center = A.center - B.center := by
    apply Complex.ext <;> simp [center, sub_div]
  rw [hc] at hd
  have hn : ((⟨A.re - B.re, A.im - B.im, 0⟩ : GB).nrm : ℝ) + A.rad ≤ B.rad := by
    exact_mod_cast hle'
  unfold Mem at *
  have e : z - B.center = (z - A.center) + (A.center - B.center) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have : ((⟨A.re - B.re, A.im - B.im, 0⟩ : GB).nrm : ℝ) / S + (A.rad : ℝ) / S ≤ (B.rad : ℝ) / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hn hSR.le
  linarith

/-- The disc misses `0`: `rad² < re² + im²`. -/
def excludesZero (B : GB) : Bool := B.rad * B.rad < B.re.natAbs ^ 2 + B.im.natAbs ^ 2

theorem ne_zero_of_mem {B : GB} {z : ℂ} (h : B.Mem z) (h0 : B.excludesZero = true) : z ≠ 0 := by
  rintro rfl
  have hSR := S_real_pos
  unfold excludesZero at h0
  have hz : (B.rad * B.rad : ℤ) < B.re ^ 2 + B.im ^ 2 := by
    have := of_decide_eq_true h0
    have h' : ((B.rad * B.rad : ℕ) : ℤ) < ((B.re.natAbs ^ 2 + B.im.natAbs ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast at h'
    rwa [sq_abs, sq_abs] at h'
  have hR : (B.rad : ℝ) * B.rad < (B.re : ℝ) ^ 2 + (B.im : ℝ) ^ 2 := by exact_mod_cast hz
  unfold Mem at h
  rw [zero_sub, norm_neg] at h
  have h2 : ‖B.center‖ ^ 2 ≤ ((B.rad : ℝ) / S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm, Complex.normSq_mk, center] at h2
  simp only at h2
  have e : (B.re : ℝ) / S * ((B.re : ℝ) / S) + (B.im : ℝ) / S * ((B.im : ℝ) / S) =
      ((B.re : ℝ) ^ 2 + (B.im : ℝ) ^ 2) / (S : ℝ) ^ 2 := by field_simp
  rw [e, div_pow, div_le_div_iff_of_pos_right (by positivity)] at h2
  nlinarith

/-- A real number between `(re − rad)/S` and `(re + rad)/S`. -/
theorem mem_ofReal {x : ℝ} {B : GB} (him : B.im = 0) (hlo : ((B.re : ℝ) - B.rad) / S ≤ x)
    (hhi : x ≤ ((B.re : ℝ) + B.rad) / S) : B.Mem (x : ℂ) := by
  have hSR := S_real_pos
  unfold Mem
  have e : (x : ℂ) - B.center = ((x - (B.re : ℝ) / S : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [center, him]
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · rw [sub_div] at hlo; linarith
  · rw [add_div] at hhi; linarith

end GB

/-! ## Polynomial expressions -/

/-- Polynomial expressions with integer constants and division by natural numbers. -/
inductive Pexp where
  | var : ℕ → Pexp
  | int : ℤ → Pexp
  | add : Pexp → Pexp → Pexp
  | sub : Pexp → Pexp → Pexp
  | mul : Pexp → Pexp → Pexp
  | div : Pexp → ℕ → Pexp

namespace Pexp

/-- The value in `ℂ`, variable `i` being `v[i]`. -/
def eval (v : List ℂ) : Pexp → ℂ
  | var i => v.getD i 0
  | int k => k
  | add a b => a.eval v + b.eval v
  | sub a b => a.eval v - b.eval v
  | mul a b => a.eval v * b.eval v
  | div a m => a.eval v / m

/-- The disc, variable `i` being `B[i]`. -/
def ball (B : List GB) : Pexp → GB
  | var i => B.getD i ⟨0, 0, 0⟩
  | int k => GB.ofInt k
  | add a b => GB.add (a.ball B) (b.ball B)
  | sub a b => GB.sub (a.ball B) (b.ball B)
  | mul a b => GB.mul (a.ball B) (b.ball B)
  | div a m => GB.div (a.ball B) m

theorem mem_zero : (⟨0, 0, 0⟩ : GB).Mem 0 := by
  have h : (⟨0, 0, 0⟩ : GB).center = 0 := by apply Complex.ext <;> simp [GB.center]
  rw [GB.Mem, h, sub_zero, norm_zero]
  simp

theorem mem_getD : ∀ {B : List GB} {v : List ℂ}, List.Forall₂ GB.Mem B v → ∀ i : ℕ,
    (B.getD i ⟨0, 0, 0⟩).Mem (v.getD i 0)
  | [], [], .nil, i => by simpa using mem_zero
  | _ :: _, _ :: _, .cons hab _, 0 => by simpa using hab
  | _ :: _, _ :: _, .cons _ h, i + 1 => by simpa using mem_getD h i

/-- **The value lies in the disc.** -/
theorem mem_ball {B : List GB} {v : List ℂ} (h : List.Forall₂ GB.Mem B v) :
    ∀ e : Pexp, (e.ball B).Mem (e.eval v)
  | var i => mem_getD h i
  | int k => GB.mem_ofInt k
  | add a b => GB.mem_add (mem_ball h a) (mem_ball h b)
  | sub a b => GB.mem_sub (mem_ball h a) (mem_ball h b)
  | mul a b => GB.mem_mul (mem_ball h a) (mem_ball h b)
  | div a m => GB.mem_div (mem_ball h a) m

end Pexp

/-! ## The exponential -/

/-- `1 + x/(k+1) · (1 + x/(k+2) · (⋯ (1 + x/(k+c))))` in the variable `0`. -/
def expH (k : ℕ) : ℕ → Pexp
  | 0 => .int 1
  | c + 1 => .add (.int 1) (.div (.mul (.var 0) (expH (k + 1) c)) (k + 1))

theorem eval_expH (x : ℂ) (c k : ℕ) :
    (expH k c).eval [x] = ∑ j ∈ range (c + 1), x ^ j * (k.factorial : ℂ) / ((k + j).factorial : ℂ) := by
  induction c generalizing k with
  | zero =>
    simp only [expH, Pexp.eval, zero_add, range_one, sum_singleton, pow_zero, one_mul, add_zero,
      Int.cast_one]
    exact (div_self (by exact_mod_cast (Nat.factorial_pos k).ne')).symm
  | succ c ih =>
    have hv : (Pexp.var 0).eval [x] = x := rfl
    rw [expH, Pexp.eval, Pexp.eval, Pexp.eval, Pexp.eval, ih, hv, sum_range_succ' _ (c + 1)]
    simp only [pow_zero, one_mul, add_zero, Int.cast_one]
    rw [div_self (by exact_mod_cast (Nat.factorial_pos k).ne'), add_comm, mul_sum, sum_div]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    have h1 : ((k + 1).factorial : ℂ) = (k + 1) * k.factorial := by
      push_cast [Nat.factorial_succ]; ring
    have h2 : k + 1 + j = k + (j + 1) := by ring
    rw [h1, h2]
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hf : (((k + (j + 1)).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    push_cast
    field_simp
    ring

theorem eval_expH_zero (x : ℂ) (M : ℕ) :
    (expH 0 M).eval [x] = ∑ m ∈ range (M + 1), x ^ m / (m.factorial : ℂ) := by
  rw [eval_expH]
  refine sum_congr rfl fun j _ ↦ ?_
  simp

/-- The radius of the Taylor remainder `2 ‖x‖^{M+1}/(M+1)!`, in units of `1/S`. -/
def expRem (Bx : GB) (M : ℕ) : ℕ := 2 * (Bx.nrm + Bx.rad) ^ (M + 1) / (S ^ M * (M + 1).factorial) + 1

/-- The condition of `Complex.exp_bound'`: `‖x‖/(M + 2) ≤ 1/2`. -/
def expOK (Bx : GB) (M : ℕ) : Bool := 2 * (Bx.nrm + Bx.rad) ≤ (M + 2) * S

/-- The disc for `e^x`. -/
def expBall (Bx : GB) (M : ℕ) : GB := ((expH 0 M).ball [Bx]).widen (expRem Bx M)

/-- **`e^x` lies in `expBall Bx M`** if `x` lies in `Bx`. -/
theorem mem_exp {Bx : GB} {x : ℂ} (hx : Bx.Mem x) {M : ℕ} (hok : expOK Bx M = true) :
    (expBall Bx M).Mem (Complex.exp x) := by
  have hSR := S_real_pos
  have hS := S_pos
  have hT := Pexp.mem_ball (List.Forall₂.cons hx List.Forall₂.nil) (expH 0 M)
  rw [eval_expH_zero] at hT
  refine GB.mem_widen hT ?_
  set u := Bx.nrm + Bx.rad
  have hxn : ‖x‖ ≤ (u : ℝ) / S := GB.norm_le_of_mem hx
  have hok' : (2 * u : ℝ) ≤ (M + 2) * S := by
    have := of_decide_eq_true hok
    exact_mod_cast this
  have hcond : ‖x‖ / (((M + 1).succ : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (u : ℝ) / S ≤ (M + 2) / 2 := by
      rw [div_le_iff₀ hSR]; linarith
    push_cast
    linarith
  have hb := Complex.exp_bound' hcond
  refine hb.trans ?_
  have hpow : ‖x‖ ^ (M + 1) ≤ ((u : ℝ) / S) ^ (M + 1) := pow_le_pow_left₀ (norm_nonneg _) hxn _
  have hf : (0 : ℝ) < (M + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hX := GB.natDiv_le (2 * u ^ (M + 1)) (m := S ^ M * (M + 1).factorial)
    (Nat.mul_pos (pow_pos hS _) (Nat.factorial_pos _))
  have e1 : ((u : ℝ) / S) ^ (M + 1) / (M + 1).factorial * 2 =
      ((2 * u ^ (M + 1) : ℕ) : ℝ) / ((S ^ M * (M + 1).factorial : ℕ) : ℝ) / S := by
    push_cast
    rw [div_pow, pow_succ (S : ℝ) M]
    field_simp
  calc ‖x‖ ^ (M + 1) / (M + 1).factorial * 2
      ≤ ((u : ℝ) / S) ^ (M + 1) / (M + 1).factorial * 2 := by gcongr
    _ = ((2 * u ^ (M + 1) : ℕ) : ℝ) / ((S ^ M * (M + 1).factorial : ℕ) : ℝ) / S := e1
    _ ≤ ((((2 * u ^ (M + 1)) / (S ^ M * (M + 1).factorial) : ℕ) : ℝ) + 1) / S :=
        div_le_div_of_nonneg_right hX hSR.le
    _ = (expRem Bx M : ℝ) / S := by simp [expRem, u]

/-! ## Series `Σ cₙ qⁿ` with `|cₙ| ≤ n²` -/

/-- `a₀ + q (a₁ + q (a₂ + ⋯))` in the variable `0`. -/
def horner : List ℤ → Pexp
  | [] => .int 0
  | a :: l => .add (.int a) (.mul (.var 0) (horner l))

theorem eval_horner (q : ℂ) (l : List ℤ) :
    (horner l).eval [q] = ∑ n ∈ range l.length, (l.getD n 0 : ℂ) * q ^ n := by
  induction l with
  | nil => simp [horner, Pexp.eval]
  | cons a l ih =>
    rw [horner, Pexp.eval, Pexp.eval, Pexp.eval, Pexp.eval, ih, List.length_cons,
      sum_range_succ', mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun n _ ↦ ?_
    ring

/-- **The tail bound** `‖Σ_{n ≥ L} cₙ qⁿ‖ ≤ L⁴ ρ^L/(L² − (L + 1)² ρ)` for `|cₙ| ≤ n²`,
`‖q‖ ≤ ρ`, `(L + 1)² ρ < L²`. -/
theorem norm_tail_le {c : ℕ → ℂ} {q f : ℂ} (hs : HasSum (fun n ↦ c n * q ^ n) f)
    (hc : ∀ n, ‖c n‖ ≤ (n : ℝ) ^ 2) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ‖q‖ ≤ ρ) {L : ℕ} (hL : 1 ≤ L)
    (hθ : ((L : ℝ) + 1) ^ 2 * ρ < (L : ℝ) ^ 2) :
    ‖f - ∑ n ∈ range L, c n * q ^ n‖ ≤ (L : ℝ) ^ 4 * ρ ^ L / ((L : ℝ) ^ 2 - ((L : ℝ) + 1) ^ 2 * ρ) := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  set θ := ((L : ℝ) + 1) ^ 2 * ρ / (L : ℝ) ^ 2 with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by rw [hθdef, div_lt_one hL2]; exact hθ
  have hs' := (hasSum_nat_add_iff' L).mpr hs
  have hg : HasSum (fun i : ℕ ↦ (L : ℝ) ^ 2 * ρ ^ L * θ ^ i) ((L : ℝ) ^ 2 * ρ ^ L * (1 - θ)⁻¹) :=
    (hasSum_geometric_of_lt_one hθ0 hθ1).mul_left _
  have hterm : ∀ i : ℕ, ((i + L : ℕ) : ℝ) ^ 2 * ρ ^ (i + L) ≤ (L : ℝ) ^ 2 * ρ ^ L * θ ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : ((i + 1 + L : ℕ) : ℝ) * L ≤ ((L : ℝ) + 1) * ((i + L : ℕ) : ℝ) := by
        push_cast; nlinarith
      have h2 : ((i + 1 + L : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 * ((i + L : ℕ) : ℝ) ^ 2 := by
        rw [← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h1 2
      have h3 : ((i + 1 + L : ℕ) : ℝ) ^ 2 * ρ ≤ θ * ((i + L : ℕ) : ℝ) ^ 2 := by
        rw [hθdef, div_mul_eq_mul_div, le_div_iff₀ hL2]
        have := mul_le_mul_of_nonneg_right h2 hρ0
        nlinarith [this]
      calc ((i + 1 + L : ℕ) : ℝ) ^ 2 * ρ ^ (i + 1 + L)
          = (((i + 1 + L : ℕ) : ℝ) ^ 2 * ρ) * ρ ^ (i + L) := by
            rw [show i + 1 + L = (i + L) + 1 by ring, pow_succ]; ring
        _ ≤ (θ * ((i + L : ℕ) : ℝ) ^ 2) * ρ ^ (i + L) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = θ * (((i + L : ℕ) : ℝ) ^ 2 * ρ ^ (i + L)) := by ring
        _ ≤ θ * ((L : ℝ) ^ 2 * ρ ^ L * θ ^ i) := mul_le_mul_of_nonneg_left ih hθ0
        _ = (L : ℝ) ^ 2 * ρ ^ L * θ ^ (i + 1) := by ring
  have hbound : ∀ i : ℕ, ‖c (i + L) * q ^ (i + L)‖ ≤ (L : ℝ) ^ 2 * ρ ^ L * θ ^ i := by
    intro i
    rw [norm_mul, norm_pow]
    refine le_trans ?_ (hterm i)
    exact mul_le_mul (by simpa using hc (i + L)) (pow_le_pow_left₀ (norm_nonneg _) hρ _)
      (by positivity) (by positivity)
  have hle := hs'.norm_le_of_bounded hg hbound
  refine hle.trans (le_of_eq ?_)
  have hD : (0 : ℝ) < (L : ℝ) ^ 2 - ((L : ℝ) + 1) ^ 2 * ρ := by linarith
  have e : 1 - θ = ((L : ℝ) ^ 2 - ((L : ℝ) + 1) ^ 2 * ρ) / (L : ℝ) ^ 2 := by
    rw [hθdef]; field_simp
  rw [e, inv_div]
  field_simp

/-- The radius of the tail bound `L⁴ ρ^L/(L² − (L + 1)² ρ)`, `ρ = (nrm + rad)/S`, in units of
`1/S`. -/
def tailRem (Bq : GB) (L : ℕ) : ℕ :=
  L ^ 4 * (Bq.nrm + Bq.rad) ^ L * S ^ 2 / (S ^ L * (L ^ 2 * S - (L + 1) ^ 2 * (Bq.nrm + Bq.rad))) + 1

/-- The conditions `1 ≤ L` and `(L + 1)² ρ < L²`. -/
def tailOK (Bq : GB) (L : ℕ) : Bool := decide (1 ≤ L) && decide ((L + 1) ^ 2 * (Bq.nrm + Bq.rad) < L ^ 2 * S)

/-- The disc for `Σ cₙ qⁿ` from the exact `cₙ`, `n < L`, and the tail bound. -/
def seriesBall (tbl : List ℤ) (Bq : GB) : GB := ((horner tbl).ball [Bq]).widen (tailRem Bq tbl.length)

/-- **`Σ cₙ qⁿ` lies in `seriesBall tbl Bq`** if `q` lies in `Bq`, `cₙ = tbl[n]` for
`n < length tbl`, and `|cₙ| ≤ n²`. -/
theorem mem_series {c : ℕ → ℂ} {q f : ℂ} {Bq : GB} (hq : Bq.Mem q)
    (hs : HasSum (fun n ↦ c n * q ^ n) f) (hc : ∀ n, ‖c n‖ ≤ (n : ℝ) ^ 2) {tbl : List ℤ}
    (htbl : ∀ n < tbl.length, c n = tbl.getD n 0) (hok : tailOK Bq tbl.length = true) :
    (seriesBall tbl Bq).Mem f := by
  have hSR := S_real_pos
  have hS := S_pos
  set L := tbl.length with hLdef
  set u := Bq.nrm + Bq.rad with hudef
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hL, hθN⟩ := hok
  rw [← hudef] at hθN
  have hT := Pexp.mem_ball (List.Forall₂.cons hq List.Forall₂.nil) (horner tbl)
  rw [eval_horner] at hT
  have hpart : ∑ n ∈ range L, c n * q ^ n = ∑ n ∈ range L, (tbl.getD n 0 : ℂ) * q ^ n :=
    sum_congr rfl fun n hn ↦ by rw [htbl n (mem_range.mp hn)]
  refine GB.mem_widen hT ?_
  rw [← hpart]
  have hρ : ‖q‖ ≤ (u : ℝ) / S := GB.norm_le_of_mem hq
  have hθR : ((L : ℝ) + 1) ^ 2 * ((u : ℝ) / S) < (L : ℝ) ^ 2 := by
    have : (((L + 1) ^ 2 * u : ℕ) : ℝ) < ((L ^ 2 * S : ℕ) : ℝ) := by exact_mod_cast hθN
    push_cast at this
    rw [← mul_div_assoc, div_lt_iff₀ hSR]
    linarith
  have htail := norm_tail_le hs hc (by positivity) hρ hL hθR
  refine htail.trans ?_
  have hden : 0 < S ^ L * (L ^ 2 * S - (L + 1) ^ 2 * u) :=
    Nat.mul_pos (pow_pos hS _) (Nat.sub_pos_of_lt hθN)
  have hX := GB.natDiv_le (L ^ 4 * u ^ L * S ^ 2) hden
  have hcast : (((L ^ 2 * S - (L + 1) ^ 2 * u : ℕ)) : ℝ) = (L : ℝ) ^ 2 * S - ((L : ℝ) + 1) ^ 2 * u := by
    rw [Nat.cast_sub hθN.le]; push_cast; ring
  have hD : (0 : ℝ) < (L : ℝ) ^ 2 * S - ((L : ℝ) + 1) ^ 2 * u := by
    rw [← hcast]; exact_mod_cast Nat.sub_pos_of_lt hθN
  have e1 : (L : ℝ) ^ 4 * ((u : ℝ) / S) ^ L / ((L : ℝ) ^ 2 - ((L : ℝ) + 1) ^ 2 * ((u : ℝ) / S)) =
      ((L ^ 4 * u ^ L * S ^ 2 : ℕ) : ℝ) / ((S ^ L * (L ^ 2 * S - (L + 1) ^ 2 * u) : ℕ) : ℝ) / S := by
    rw [Nat.cast_mul (S ^ L), hcast]
    push_cast
    have hD' : (L : ℝ) ^ 2 - ((L : ℝ) + 1) ^ 2 * ((u : ℝ) / S) =
        ((L : ℝ) ^ 2 * S - ((L : ℝ) + 1) ^ 2 * u) / S := by field_simp
    rw [hD', div_pow]
    field_simp
  rw [e1]
  calc ((L ^ 4 * u ^ L * S ^ 2 : ℕ) : ℝ) / ((S ^ L * (L ^ 2 * S - (L + 1) ^ 2 * u) : ℕ) : ℝ) / S
      ≤ ((((L ^ 4 * u ^ L * S ^ 2) / (S ^ L * (L ^ 2 * S - (L + 1) ^ 2 * u)) : ℕ) : ℝ) + 1) / S :=
        div_le_div_of_nonneg_right hX hSR.le
    _ = (tailRem Bq L : ℝ) / S := by simp [tailRem, u]

end TauTrack.RankLadder.Rung3.Ball
