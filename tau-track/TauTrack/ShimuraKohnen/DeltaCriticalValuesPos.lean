import TauTrack.ShimuraKohnen.KohnenZagierPosAllD
import TauTrack.RankinSelberg.SturmZagier
import TauTrack.Cohomology.DeltaEndValues

/-!
# Positivity of `L(Δ, n)` at every critical integer `1 ≤ n ≤ 11`

`KohnenZagierPosAllD.lean` proves `L(Δ, 2)`, `L(Δ, 4)`, `L(Δ, 6)` real and positive (Kohnen–Zagier
at `D = 1`). This file reaches the remaining critical integers:

* **`s = 3`** from the Petersson norm. `peterssonInner_discriminant` gives
  `⟨Δ, Δ⟩ = (225/2048) Λ(Δ, 2) Λ(Δ, 3)`; the left side is a positive real
  (`Haberland.peterssonInner_self_pos`) and `Λ(Δ, 2)` is a positive real, hence so is `Λ(Δ, 3)`
  (`ΛΔ_three_pos`).
* **`s = 5`, `s = 1`** from the period relations `14 Λ(Δ, 5) = 9 Λ(Δ, 3)` and
  `691 Λ(Δ, 1) = 1620 Λ(Δ, 3)`.
* **`s = 7, 8, 9, 10, 11`** from the symmetry `Λ(Δ, 12 − s) = Λ(Δ, s)` at the critical integers
  (`Λ_delta_symm`, `Λ_delta_eleven`).

Main statements:

* `ΛΔ_pos` : `0 < (Λ(Δ, n)).re ∧ (Λ(Δ, n)).im = 0` for every natural `1 ≤ n ≤ 11`;
* `LΔ_pos` : `0 < (L(Δ, n)).re ∧ (L(Δ, n)).im = 0` for every natural `1 ≤ n ≤ 11`;
* `LΔ_ne_zero` : `L(Δ, n) ≠ 0` for `1 ≤ n ≤ 11`;
* the individual statements `L_delta_one_pos`, `L_delta_three_pos`, `L_delta_five_pos`,
  `L_delta_seven_pos`, `L_delta_eight_pos`, `L_delta_nine_pos`, `L_delta_ten_pos`,
  `L_delta_eleven_pos`.

Every critical integer is reached; no hypothesis remains. The even values rest on Kohnen–Zagier,
the odd ones on the Petersson norm (Haberland's formula), the period relations and the functional
equation. No novelty claimed.
-/

open Complex
open scoped Real MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Cohomology

/-- A complex number that is a positive real. -/
def IsPosReal (z : ℂ) : Prop := 0 < z.re ∧ z.im = 0

theorem IsPosReal.ne_zero {z : ℂ} (h : IsPosReal z) : z ≠ 0 := by
  intro h0
  have := h.1
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl 0 this

theorem IsPosReal.eq_ofReal {z : ℂ} (h : IsPosReal z) : z = (z.re : ℂ) :=
  Complex.ext (by simp) (by simp [h.2])

theorem IsPosReal.ofReal_mul {z : ℂ} (h : IsPosReal z) {c : ℝ} (hc : 0 < c) :
    IsPosReal ((c : ℂ) * z) :=
  ⟨by rw [Complex.re_ofReal_mul]; exact mul_pos hc h.1,
    by rw [Complex.im_ofReal_mul, h.2, mul_zero]⟩

/-- Cancellation of a positive real factor. -/
theorem IsPosReal.of_ofReal_mul {z : ℂ} {c : ℝ} (hc : 0 < c) (h : IsPosReal ((c : ℂ) * z)) :
    IsPosReal z := by
  obtain ⟨h1, h2⟩ := h
  rw [Complex.re_ofReal_mul] at h1
  rw [Complex.im_ofReal_mul] at h2
  exact ⟨pos_of_mul_pos_right h1 hc.le, (mul_eq_zero.mp h2).resolve_left hc.ne'⟩

/-- `L(Δ, n + 1)` is a positive real exactly when `Λ(Δ, n + 1)` is: they differ by the factor
`(2π)^{n+1} / n!`. -/
theorem isPosReal_LΔ_iff (n : ℕ) :
    IsPosReal (LΔ ((n : ℂ) + 1)) ↔ IsPosReal (ΛΔ ((n : ℂ) + 1)) := by
  have hc : (0 : ℝ) < (2 * π) ^ (n + 1) / (n.factorial : ℝ) := by positivity
  have h : LΔ ((n : ℂ) + 1) =
      (((2 * π) ^ (n + 1) / (n.factorial : ℝ) : ℝ) : ℂ) * ΛΔ ((n : ℂ) + 1) := by
    rw [LΔ_natCast_add_one]
    push_cast
    ring
  rw [h]
  exact ⟨fun H ↦ H.of_ofReal_mul hc, fun H ↦ H.ofReal_mul hc⟩

/-! ## The even values `2, 4, 6` (Kohnen–Zagier) -/

theorem isPosReal_ΛΔ_two : IsPosReal (ΛΔ 2) := by
  have h := (isPosReal_LΔ_iff 1).mp
  norm_num at h
  exact h ⟨L_delta_two_pos, L_delta_two_im_eq_zero⟩

theorem isPosReal_ΛΔ_four : IsPosReal (ΛΔ 4) := by
  have h := (isPosReal_LΔ_iff 3).mp
  norm_num at h
  exact h ⟨L_delta_four_pos, L_delta_four_im_eq_zero⟩

theorem isPosReal_ΛΔ_six : IsPosReal (ΛΔ 6) := by
  have h := (isPosReal_LΔ_iff 5).mp
  norm_num at h
  exact h ⟨L_delta_six_pos, L_delta_six_im_eq_zero⟩

/-! ## The value at `3` from the Petersson norm -/

theorem cuspDiscriminant_ne_zero' : (CuspForm.discriminant : CuspForm 𝒮ℒ 12) ≠ 0 := fun h ↦
  ModularForm.discriminant_ne_zero UpperHalfPlane.I (by
    rw [← CuspForm.coe_discriminant, h]; rfl)

/-- **`Λ(Δ, 3)` is a positive real**, from `⟨Δ, Δ⟩ = (225/2048) Λ(Δ, 2) Λ(Δ, 3)`, `⟨Δ, Δ⟩ > 0`
and `Λ(Δ, 2) > 0`. -/
theorem isPosReal_ΛΔ_three : IsPosReal (ΛΔ 3) := by
  have hP := TauTrack.Haberland.peterssonInner_self_pos cuspDiscriminant_ne_zero'
  rw [TauTrack.RankinSelberg.peterssonInner_discriminant] at hP
  have h2 := isPosReal_ΛΔ_two
  have hc : (0 : ℝ) < 225 / 2048 * (ΛΔ 2).re := mul_pos (by norm_num) h2.1
  refine IsPosReal.of_ofReal_mul hc ?_
  have he : ((225 / 2048 * (ΛΔ 2).re : ℝ) : ℂ) * ΛΔ 3 = 225 / 2048 * ΛΔ 2 * ΛΔ 3 := by
    rw [h2.eq_ofReal]
    push_cast
    simp
  rw [he]
  exact ⟨(Complex.pos_iff.mp hP).1, (Complex.pos_iff.mp hP).2.symm⟩

/-! ## The remaining completed values -/

theorem isPosReal_ΛΔ_five : IsPosReal (ΛΔ 5) := by
  have h : ΛΔ 5 = ((9 / 14 : ℝ) : ℂ) * ΛΔ 3 := by
    push_cast
    linear_combination (1 / 14 : ℂ) * Λ_delta_five
  rw [h]
  exact isPosReal_ΛΔ_three.ofReal_mul (by norm_num)

theorem isPosReal_ΛΔ_one : IsPosReal (ΛΔ 1) := by
  have h : ΛΔ 1 = ((1620 / 691 : ℝ) : ℂ) * ΛΔ 3 := by
    push_cast
    linear_combination (1 / 691 : ℂ) * Λ_delta_one
  rw [h]
  exact isPosReal_ΛΔ_three.ofReal_mul (by norm_num)

theorem isPosReal_ΛΔ_seven : IsPosReal (ΛΔ 7) := by
  rw [Λ_delta_symm.2.2.1]; exact isPosReal_ΛΔ_five

theorem isPosReal_ΛΔ_eight : IsPosReal (ΛΔ 8) := by
  rw [Λ_delta_symm.1]; exact isPosReal_ΛΔ_four

theorem isPosReal_ΛΔ_nine : IsPosReal (ΛΔ 9) := by
  rw [Λ_delta_symm.2.2.2]; exact isPosReal_ΛΔ_three

theorem isPosReal_ΛΔ_ten : IsPosReal (ΛΔ 10) := by
  rw [Λ_delta_symm.2.1]; exact isPosReal_ΛΔ_two

theorem isPosReal_ΛΔ_eleven : IsPosReal (ΛΔ 11) := by
  rw [Λ_delta_eleven]; exact isPosReal_ΛΔ_one

/-- **`Λ(Δ, n)` is a positive real at every critical integer `1 ≤ n ≤ 11`.** -/
theorem ΛΔ_pos (n : ℕ) (h1 : 1 ≤ n) (h11 : n ≤ 11) :
    0 < (ΛΔ (n : ℂ)).re ∧ (ΛΔ (n : ℂ)).im = 0 := by
  change IsPosReal (ΛΔ (n : ℂ))
  interval_cases n
  · simpa using isPosReal_ΛΔ_one
  · simpa using isPosReal_ΛΔ_two
  · simpa using isPosReal_ΛΔ_three
  · simpa using isPosReal_ΛΔ_four
  · simpa using isPosReal_ΛΔ_five
  · simpa using isPosReal_ΛΔ_six
  · simpa using isPosReal_ΛΔ_seven
  · simpa using isPosReal_ΛΔ_eight
  · simpa using isPosReal_ΛΔ_nine
  · simpa using isPosReal_ΛΔ_ten
  · simpa using isPosReal_ΛΔ_eleven

/-- **`L(Δ, n)` is a positive real at every critical integer `1 ≤ n ≤ 11`**: the whole critical
strip of Ramanujan's `L`-function. -/
theorem LΔ_pos (n : ℕ) (h1 : 1 ≤ n) (h11 : n ≤ 11) :
    0 < (LΔ (n : ℂ)).re ∧ (LΔ (n : ℂ)).im = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  change IsPosReal (LΔ ((m + 1 : ℕ) : ℂ))
  have h := ΛΔ_pos (m + 1) h1 h11
  rw [Nat.cast_succ] at h ⊢
  exact (isPosReal_LΔ_iff m).mpr h

/-- **`L(Δ, n) ≠ 0` at every critical integer `1 ≤ n ≤ 11`.** -/
theorem LΔ_ne_zero (n : ℕ) (h1 : 1 ≤ n) (h11 : n ≤ 11) : LΔ (n : ℂ) ≠ 0 :=
  IsPosReal.ne_zero (LΔ_pos n h1 h11)

/-! ## The individual values -/

/-- **`L(Δ, 1) > 0`.** -/
theorem L_delta_one_pos : 0 < (LΔ 1).re ∧ (LΔ 1).im = 0 := by
  simpa using LΔ_pos 1 (by norm_num) (by norm_num)

/-- **`L(Δ, 3) > 0`.** -/
theorem L_delta_three_pos : 0 < (LΔ 3).re ∧ (LΔ 3).im = 0 := by
  simpa using LΔ_pos 3 (by norm_num) (by norm_num)

/-- **`L(Δ, 5) > 0`.** -/
theorem L_delta_five_pos : 0 < (LΔ 5).re ∧ (LΔ 5).im = 0 := by
  simpa using LΔ_pos 5 (by norm_num) (by norm_num)

/-- **`L(Δ, 7) > 0`.** -/
theorem L_delta_seven_pos : 0 < (LΔ 7).re ∧ (LΔ 7).im = 0 := by
  simpa using LΔ_pos 7 (by norm_num) (by norm_num)

/-- **`L(Δ, 8) > 0`.** -/
theorem L_delta_eight_pos : 0 < (LΔ 8).re ∧ (LΔ 8).im = 0 := by
  simpa using LΔ_pos 8 (by norm_num) (by norm_num)

/-- **`L(Δ, 9) > 0`.** -/
theorem L_delta_nine_pos : 0 < (LΔ 9).re ∧ (LΔ 9).im = 0 := by
  simpa using LΔ_pos 9 (by norm_num) (by norm_num)

/-- **`L(Δ, 10) > 0`.** -/
theorem L_delta_ten_pos : 0 < (LΔ 10).re ∧ (LΔ 10).im = 0 := by
  simpa using LΔ_pos 10 (by norm_num) (by norm_num)

/-- **`L(Δ, 11) > 0`.** -/
theorem L_delta_eleven_pos : 0 < (LΔ 11).re ∧ (LΔ 11).im = 0 := by
  simpa using LΔ_pos 11 (by norm_num) (by norm_num)

/-- The Petersson norm of `Δ` through the two periods, as an identity of positive reals:
`⟨Δ, Δ⟩ = (225/2048) Λ(Δ, 2) Λ(Δ, 3)` with all three quantities positive. -/
theorem peterssonInner_discriminant_re :
    (UpperHalfPlane.peterssonInner 12 ModularGroup.fd CuspForm.discriminant
        CuspForm.discriminant).re = 225 / 2048 * (ΛΔ 2).re * (ΛΔ 3).re := by
  rw [TauTrack.RankinSelberg.peterssonInner_discriminant, isPosReal_ΛΔ_two.eq_ofReal,
    isPosReal_ΛΔ_three.eq_ofReal]
  have : (225 / 2048 * ((ΛΔ 2).re : ℂ) * ((ΛΔ 3).re : ℂ)) =
      ((225 / 2048 * (ΛΔ 2).re * (ΛΔ 3).re : ℝ) : ℂ) := by push_cast; ring
  simp only [Complex.ofReal_re]
  rw [this, Complex.ofReal_re]


end TauTrack.ShimuraKohnen
