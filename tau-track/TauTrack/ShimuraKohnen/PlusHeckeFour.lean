import TauTrack.ShimuraKohnen.PosPlusSpace

/-!
# Kohnen's operator `T(4)` on the even-`λ` plus space

For `λ` even, the plus space `S⁺_{λ + 1/2}` is modelled by `PosPlusCuspForm lam`: coefficient
sequences `c(N)` supported on `N ≡ 0, 1 (mod 4)` whose two components
`h₀(τ) = Σ c(4m) e(mτ)`, `h₁(τ) = Σ c(4m + 1) e((m + 1/4)τ)` satisfy the `S`-law of the Weil
representation `posRep 1`.  This file constructs the Hecke operator at the prime `2`:

* `heckeFourCoeff`: the coefficient formula
  `c'(N) = c(4N) + (2/N) 2^{λ-1} c(N) + 2^{2λ-1} c(N/4)` for `N ≡ 0, 1 (mod 4)`, and `0` otherwise;
* `posComp_heckeFour_zero`, `posComp_heckeFour_one`: the components of the new sequence,
  `h₀' (τ) = ¼ Σ_j h₀((τ + j)/4) + 2^{2λ-1} (h₀(4τ) + h₁(4τ))` and
  `h₁' (τ) = ¼ Σ_j (-i)^j h₀((τ + j)/4) + 2^{λ-1} e(-1/8) h₁(τ + 1/2)`;
* `heckeFour : PosPlusCuspForm lam →ₗ[ℂ] PosPlusCuspForm lam`: the operator; the `S`-law of the
  image is verified from the `S`- and `T`-laws of `h₀`, `h₁` at the six points
  `(-1/τ + j)/4`, `-4/τ`, `-1/τ + 1/2`, each of which is a modular image of one of
  `4τ`, `(τ + j)/4`, `τ ± 1/2`;
* `heckeFour_coeff`, `heckeFour_coeff_one_mod_four`, `heckeFour_coeff_fundamental`: the
  coefficients, in particular
  `c'(D) = c(4D) + χ_D(2) 2^{λ-1} c(D)` at every fundamental discriminant `D > 0`.

No hypotheses beyond `Even lam`.
-/

open Complex Filter Topology
open scoped Real

namespace TauTrack.ShimuraKohnen.PlusHeckeFour

open TauTrack.Braiding.Metaplectic
open TauTrack.Siegel
open TauTrack.ShimuraKohnen.PosPlusSpace

open private hasSum_posComp_zero hasSum_posComp_one from TauTrack.ShimuraKohnen.PosPlusSpace

/-! ### Square roots on the upper half-plane -/

/-- A square root with positive imaginary part of a point of the upper half-plane is the
principal one. -/
theorem halfPow_eq_of_sq {z y : ℂ} (hz : 0 < z.im) (hy : 0 < y.im) (h : y ^ 2 = z) :
    halfPow z = y := by
  have h1 := halfPow_sq z
  have him := (halfPow_re_pos_im_pos hz).2
  have h0 : (halfPow z - y) * (halfPow z + y) = 0 := by linear_combination h1 - h
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact sub_eq_zero.mp h0
  · exfalso
    have h2 : (halfPow z + y).im = 0 := by rw [h0]; rfl
    rw [add_im] at h2
    linarith

/-- The product of two principal square roots of points of the upper half-plane is the square
root of the product that has positive imaginary part. -/
theorem halfPow_mul_halfPow {u w y : ℂ} (hu : 0 < u.im) (hw : 0 < w.im) (hy : 0 < y.im)
    (h : y ^ 2 = u * w) : halfPow u * halfPow w = y := by
  obtain ⟨hu1, hu2⟩ := halfPow_re_pos_im_pos hu
  obtain ⟨hw1, hw2⟩ := halfPow_re_pos_im_pos hw
  have him : 0 < (halfPow u * halfPow w).im := by
    rw [mul_im]
    positivity
  have h0 : (halfPow u * halfPow w - y) * (halfPow u * halfPow w + y) = 0 := by
    linear_combination (halfPow w) ^ 2 * halfPow_sq u + u * halfPow_sq w - h
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact sub_eq_zero.mp h0
  · exfalso
    have h2 : (halfPow u * halfPow w + y).im = 0 := by rw [h0]; rfl
    rw [add_im] at h2
    linarith

theorem I_pow_two_mul_add_one {lam : ℕ} (hlam : Even lam) : I ^ (2 * lam + 1) = I := by
  obtain ⟨r, rfl⟩ := hlam
  have : 2 * (r + r) + 1 = 4 * r + 1 := by ring
  rw [this, pow_succ, pow_mul, I_pow_four, one_pow, one_mul]

/-! ### Integer translates of the two components -/

section Translates

variable {lam : ℕ} (F : PosPlusCuspForm lam)

theorem hMu0_sub_one (τ : ℂ) : F.hMu0 (τ - 1) = F.hMu0 τ := by
  have h := F.hMu0_T (τ - 1)
  rw [sub_add_cancel] at h
  exact h.symm

theorem hMu0_add_four (τ : ℂ) : F.hMu0 (τ + 4) = F.hMu0 τ := by
  have h : τ + 4 = τ + 1 + 1 + 1 + 1 := by ring
  rw [h, F.hMu0_T, F.hMu0_T, F.hMu0_T, F.hMu0_T]

theorem hMu0_sub_four (τ : ℂ) : F.hMu0 (τ - 4) = F.hMu0 τ := by
  have h := hMu0_add_four F (τ - 4)
  rw [sub_add_cancel] at h
  exact h.symm

theorem hMu0_sub_two (τ : ℂ) : F.hMu0 (τ - 2) = F.hMu0 τ := by
  have h : τ = τ - 2 + 1 + 1 := by ring
  conv_rhs => rw [h, F.hMu0_T, F.hMu0_T]

theorem hMu1_add_four (τ : ℂ) : F.hMu1 (τ + 4) = F.hMu1 τ := by
  have h : τ + 4 = τ + 1 + 1 + 1 + 1 := by ring
  rw [h, F.hMu1_T, F.hMu1_T, F.hMu1_T, F.hMu1_T]
  linear_combination (F.hMu1 τ * (I ^ 2 - 1)) * I_sq

theorem hMu1_sub_four (τ : ℂ) : F.hMu1 (τ - 4) = F.hMu1 τ := by
  have h := hMu1_add_four F (τ - 4)
  rw [sub_add_cancel] at h
  exact h.symm

theorem hMu1_sub_two (τ : ℂ) : F.hMu1 (τ - 2) = -F.hMu1 τ := by
  have h : τ = τ - 2 + 1 + 1 := by ring
  have h2 : F.hMu1 τ = I * (I * F.hMu1 (τ - 2)) := by
    conv_lhs => rw [h, F.hMu1_T, F.hMu1_T]
  linear_combination h2 + F.hMu1 (τ - 2) * I_sq

theorem hMu1_sub_half (τ : ℂ) : F.hMu1 (τ - 1 / 2) = -I * F.hMu1 (τ + 1 / 2) := by
  have h : τ + 1 / 2 = τ - 1 / 2 + 1 := by ring
  rw [h, F.hMu1_T]
  linear_combination F.hMu1 (τ - 1 / 2) * I_sq

end Translates

/-! ### The modular images `-1/(-1/w + n)` -/

section Images

variable {lam : ℕ} (F : PosPlusCuspForm lam)

private theorem im_sub_ofNat {u : ℂ} (hu : 0 < u.im) (n : ℕ) : 0 < (u - (n : ℂ)).im := by
  simpa using hu

private theorem im_add_ofNat {u : ℂ} (hu : 0 < u.im) (n : ℕ) : 0 < (u + (n : ℂ)).im := by
  simpa using hu

theorem hMu0_image_sub_four {w : ℂ} (hw : 0 < w.im) :
    F.hMu0 (-1 / (-1 / w - 4)) =
      (halfPow (-1 / w - 4) * halfPow w) ^ (2 * lam + 1) * (-I) * F.hMu0 w := by
  have hu : 0 < (-1 / w - 4).im := by
    have := im_sub_ofNat (im_neg_inv_pos hw) 4
    simpa using this
  rw [F.hMu0_S hu, hMu0_sub_four, hMu1_sub_four, F.hMu0_S hw, F.hMu1_S hw, mul_pow]
  linear_combination
    (halfPow (-1 / w - 4) ^ (2 * lam + 1) * halfPow w ^ (2 * lam + 1) * F.hMu0 w / 2) * I_sq

theorem hMu0_image_add_four {w : ℂ} (hw : 0 < w.im) :
    F.hMu0 (-1 / (-1 / w + 4)) =
      (halfPow (-1 / w + 4) * halfPow w) ^ (2 * lam + 1) * (-I) * F.hMu0 w := by
  have hu : 0 < (-1 / w + 4).im := by
    have := im_add_ofNat (im_neg_inv_pos hw) 4
    simpa using this
  rw [F.hMu0_S hu, hMu0_add_four, hMu1_add_four, F.hMu0_S hw, F.hMu1_S hw, mul_pow]
  linear_combination
    (halfPow (-1 / w + 4) ^ (2 * lam + 1) * halfPow w ^ (2 * lam + 1) * F.hMu0 w / 2) * I_sq

theorem hMu0_image_sub_two {w : ℂ} (hw : 0 < w.im) :
    F.hMu0 (-1 / (-1 / w - 2)) =
      (halfPow (-1 / w - 2) * halfPow w) ^ (2 * lam + 1) * (-I) * F.hMu1 w := by
  have hu : 0 < (-1 / w - 2).im := by
    have := im_sub_ofNat (im_neg_inv_pos hw) 2
    simpa using this
  rw [F.hMu0_S hu, hMu0_sub_two, hMu1_sub_two, F.hMu0_S hw, F.hMu1_S hw, mul_pow]
  linear_combination
    (halfPow (-1 / w - 2) ^ (2 * lam + 1) * halfPow w ^ (2 * lam + 1) * F.hMu1 w / 2) * I_sq

theorem hMu1_image_sub_two {w : ℂ} (hw : 0 < w.im) :
    F.hMu1 (-1 / (-1 / w - 2)) =
      (halfPow (-1 / w - 2) * halfPow w) ^ (2 * lam + 1) * (-I) * F.hMu0 w := by
  have hu : 0 < (-1 / w - 2).im := by
    have := im_sub_ofNat (im_neg_inv_pos hw) 2
    simpa using this
  rw [F.hMu1_S hu, hMu0_sub_two, hMu1_sub_two, F.hMu0_S hw, F.hMu1_S hw, mul_pow]
  linear_combination
    (halfPow (-1 / w - 2) ^ (2 * lam + 1) * halfPow w ^ (2 * lam + 1) * F.hMu0 w / 2) * I_sq

end Images

/-! ### The six values at `-1/τ` -/

section Values

variable {lam : ℕ} (F : PosPlusCuspForm lam)

/-- `e(-1/8)`. -/
noncomputable def zeta8inv : ℂ := cexp (-(π * I / 4))

theorem sqrtTwo_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem sqrtTwo_pow (lam : ℕ) :
    ((Real.sqrt 2 : ℝ) : ℂ) ^ (2 * lam + 1) = 2 ^ lam * ((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [pow_succ, pow_mul, sqrtTwo_sq]

theorem zeta8inv_eq : zeta8inv = (1 - I) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  have h : -(π * I / 4) = ((-(π / 4) : ℝ) : ℂ) * I := by push_cast; ring
  rw [zeta8inv, h, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

private theorem ne_zero_of_im_pos {u : ℂ} (hu : 0 < u.im) : u ≠ 0 := fun h ↦ by
  rw [h] at hu; simp at hu

theorem hMu0_value_zero {τ : ℂ} (hτ : 0 < τ.im) :
    F.hMu0 (-1 / τ / 4) =
      2 ^ (2 * lam) * 2 *
        (halfPow τ ^ (2 * lam + 1) * ((1 - I) / 2) * (F.hMu0 (4 * τ) + F.hMu1 (4 * τ))) := by
  have hτ0 := ne_zero_of_im_pos hτ
  have h4 : 0 < (4 * τ).im := by simpa using hτ
  have hpt : -1 / τ / 4 = -1 / (4 * τ) := by field_simp
  have hy : 0 < (2 * halfPow τ).im := by
    simpa using (halfPow_re_pos_im_pos hτ).2
  have hh : halfPow (4 * τ) = 2 * halfPow τ :=
    halfPow_eq_of_sq h4 hy (by rw [mul_pow, halfPow_sq]; norm_num)
  rw [hpt, F.hMu0_S h4, hh]
  ring

theorem hMu0_value_one (hlam : Even lam) {τ : ℂ} (hτ : 0 < τ.im) :
    F.hMu0 ((-1 / τ + 1) / 4) = halfPow τ ^ (2 * lam + 1) * F.hMu0 ((τ + 3) / 4) := by
  have hτ0 := ne_zero_of_im_pos hτ
  have hw : 0 < ((τ - 1) / 4).im := by
    rw [Complex.div_ofNat_im]; simpa using hτ
  have hτ1 : τ - 1 ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
  have hu' : -1 / ((τ - 1) / 4) - 4 = -4 * τ / (τ - 1) := by field_simp; ring
  have hu : 0 < (-1 / ((τ - 1) / 4) - 4).im := by
    have := im_neg_inv_pos hw
    simpa using this
  have hpt : (-1 / τ + 1) / 4 = -1 / (-1 / ((τ - 1) / 4) - 4) := by
    rw [hu']; field_simp; ring
  have hy : 0 < (I * halfPow τ).im := by
    simpa using (halfPow_re_pos_im_pos hτ).1
  have hprod : halfPow (-1 / ((τ - 1) / 4) - 4) * halfPow ((τ - 1) / 4) = I * halfPow τ :=
    halfPow_mul_halfPow hu hw hy (by
      rw [hu', mul_pow, halfPow_sq, I_sq]; field_simp)
  have hshift : F.hMu0 ((τ - 1) / 4) = F.hMu0 ((τ + 3) / 4) := by
    rw [show (τ - 1) / 4 = (τ + 3) / 4 - 1 by ring, hMu0_sub_one]
  rw [hpt, hMu0_image_sub_four F hw, hprod, mul_pow, I_pow_two_mul_add_one hlam, hshift]
  linear_combination
    (-(halfPow τ ^ (2 * lam + 1) * F.hMu0 ((τ + 3) / 4))) * I_sq

theorem hMu0_value_three {τ : ℂ} (hτ : 0 < τ.im) :
    F.hMu0 ((-1 / τ + 3) / 4) = -I * halfPow τ ^ (2 * lam + 1) * F.hMu0 ((τ + 1) / 4) := by
  have hτ0 := ne_zero_of_im_pos hτ
  have hw : 0 < ((τ + 1) / 4).im := by
    rw [Complex.div_ofNat_im]; simpa using hτ
  have hτ1 : τ + 1 ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
  have hu' : -1 / ((τ + 1) / 4) + 4 = 4 * τ / (τ + 1) := by field_simp; ring
  have hu : 0 < (-1 / ((τ + 1) / 4) + 4).im := by
    have := im_neg_inv_pos hw
    simpa using this
  have hpt : (-1 / τ + 3) / 4 = -1 / (-1 / ((τ + 1) / 4) + 4) + 1 := by
    rw [hu']; field_simp; ring
  have hprod : halfPow (-1 / ((τ + 1) / 4) + 4) * halfPow ((τ + 1) / 4) = halfPow τ :=
    halfPow_mul_halfPow hu hw (halfPow_re_pos_im_pos hτ).2 (by
      rw [hu', halfPow_sq]; field_simp)
  rw [hpt, F.hMu0_T, hMu0_image_add_four F hw, hprod]
  ring

theorem hMu0_value_two (hlam : Even lam) {τ : ℂ} (hτ : 0 < τ.im) :
    F.hMu0 ((-1 / τ + 2) / 4) =
      2 ^ lam * 2 *
        (halfPow τ ^ (2 * lam + 1) * ((1 - I) / 2) * (zeta8inv * F.hMu1 (τ + 1 / 2))) := by
  have hτ0 := ne_zero_of_im_pos hτ
  have hw : 0 < (τ - 1 / 2).im := by simpa using hτ
  have hτ1 : τ - 1 / 2 ≠ 0 := ne_zero_of_im_pos hw
  have hτ1' : 2 * τ - 1 ≠ 0 := fun h ↦ hτ1 (by linear_combination h / 2)
  have hu' : -1 / (τ - 1 / 2) - 2 = -4 * τ / (2 * τ - 1) := by
    rw [show τ - 1 / 2 = (2 * τ - 1) / 2 by ring]; field_simp; ring
  have hu : 0 < (-1 / (τ - 1 / 2) - 2).im := by
    have := im_neg_inv_pos hw
    simpa using this
  have hpt : (-1 / τ + 2) / 4 = -1 / (-1 / (τ - 1 / 2) - 2) := by
    rw [hu']; field_simp; ring
  have hs0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hy : 0 < (I * ((Real.sqrt 2 : ℝ) : ℂ) * halfPow τ).im := by
    have := (halfPow_re_pos_im_pos hτ).1
    simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_re]
    nlinarith
  have hprod : halfPow (-1 / (τ - 1 / 2) - 2) * halfPow (τ - 1 / 2) =
      I * ((Real.sqrt 2 : ℝ) : ℂ) * halfPow τ :=
    halfPow_mul_halfPow hu hw hy (by
      rw [hu', mul_pow, mul_pow, halfPow_sq, I_sq, sqrtTwo_sq]; field_simp; ring)
  rw [hpt, hMu0_image_sub_two F hw, hprod, mul_pow, mul_pow, I_pow_two_mul_add_one hlam,
    sqrtTwo_pow, hMu1_sub_half, zeta8inv_eq]
  linear_combination
    (2 ^ lam * ((Real.sqrt 2 : ℝ) : ℂ) * halfPow τ ^ (2 * lam + 1) * F.hMu1 (τ + 1 / 2) *
      (I - 1 / 2)) * I_sq

theorem hMu_value_four {τ : ℂ} (hτ : 0 < τ.im) :
    2 ^ (2 * lam) / 2 * (F.hMu0 (4 * (-1 / τ)) + F.hMu1 (4 * (-1 / τ))) =
      halfPow τ ^ (2 * lam + 1) * ((1 - I) / 2) * F.hMu0 (τ / 4) / 2 := by
  have hτ0 := ne_zero_of_im_pos hτ
  have hq : 0 < (τ / 4).im := by
    rw [Complex.div_ofNat_im]; positivity
  have hpt : 4 * (-1 / τ) = -1 / (τ / 4) := by field_simp
  have hy : 0 < (halfPow τ / 2).im := by
    rw [Complex.div_ofNat_im]
    have := (halfPow_re_pos_im_pos hτ).2
    positivity
  have hh : halfPow (τ / 4) = halfPow τ / 2 :=
    halfPow_eq_of_sq hq hy (by rw [div_pow, halfPow_sq]; norm_num)
  have h2 : (2 : ℂ) ^ (2 * lam) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hpt, F.hMu0_S hq, F.hMu1_S hq, hh, div_pow]
  field_simp
  ring

theorem hMu1_value_half (hlam : Even lam) {τ : ℂ} (hτ : 0 < τ.im) :
    2 ^ lam / 2 * (zeta8inv * F.hMu1 (-1 / τ + 1 / 2)) =
      halfPow τ ^ (2 * lam + 1) * ((1 - I) / 2) * F.hMu0 ((τ + 2) / 4) / 2 := by
  have hτ0 := ne_zero_of_im_pos hτ
  have hw : 0 < ((τ - 2) / 4).im := by
    rw [Complex.div_ofNat_im]; simpa using hτ
  have hτ1 : τ - 2 ≠ 0 := fun h ↦ by rw [h] at hw; simp at hw
  have hu' : -1 / ((τ - 2) / 4) - 2 = -2 * τ / (τ - 2) := by field_simp; ring
  have hu : 0 < (-1 / ((τ - 2) / 4) - 2).im := by
    have := im_neg_inv_pos hw
    simpa using this
  have hpt : -1 / τ + 1 / 2 = -1 / (-1 / ((τ - 2) / 4) - 2) := by
    rw [hu']; field_simp; ring
  have hs0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hy : 0 < (I * ((Real.sqrt 2 : ℝ) : ℂ) * halfPow τ / 2).im := by
    have := (halfPow_re_pos_im_pos hτ).1
    rw [Complex.div_ofNat_im]
    simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_re]
    nlinarith
  have hprod : halfPow (-1 / ((τ - 2) / 4) - 2) * halfPow ((τ - 2) / 4) =
      I * ((Real.sqrt 2 : ℝ) : ℂ) * halfPow τ / 2 :=
    halfPow_mul_halfPow hu hw hy (by
      rw [hu', div_pow, mul_pow, mul_pow, halfPow_sq, I_sq, sqrtTwo_sq]; field_simp; ring)
  have hshift : F.hMu0 ((τ - 2) / 4) = F.hMu0 ((τ + 2) / 4) := by
    rw [show (τ - 2) / 4 = (τ + 2) / 4 - 1 by ring, hMu0_sub_one]
  have h2 : (2 : ℂ) ^ lam ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [hpt, hMu1_image_sub_two F hw, hprod, div_pow, mul_pow, mul_pow,
    I_pow_two_mul_add_one hlam, sqrtTwo_pow, hshift, zeta8inv_eq]
  have h3 : (2 : ℂ) ^ (2 * lam + 1) = 2 ^ lam * 2 ^ lam * 2 := by ring
  rw [h3]
  field_simp
  linear_combination
    (halfPow τ ^ (2 * lam + 1) * F.hMu0 ((τ + 2) / 4) * (I ^ 3 - I ^ 2)) * sqrtTwo_sq
    + (2 * (halfPow τ ^ (2 * lam + 1) * F.hMu0 ((τ + 2) / 4)) * (I - 1)) * I_sq

end Values

/-! ### The coefficient formula and the components of the image -/

section Coefficients

/-- **Kohnen's coefficient formula for `T(4)`**:
`c'(N) = c(4N) + 2^{2λ-1} c(N/4)` for `4 ∣ N`,
`c'(N) = c(4N) + (2/N) 2^{λ-1} c(N)` for `N ≡ 1 (mod 4)` (with `(2/N) = (-1)^{(N-1)/4}`),
and `c'(N) = 0` for `N ≡ 2, 3 (mod 4)`. -/
noncomputable def heckeFourCoeff (lam : ℕ) (c : ℕ → ℂ) (N : ℕ) : ℂ :=
  if N % 4 = 0 then c (4 * N) + (2 : ℂ) ^ (2 * lam) / 2 * c (N / 4)
  else if N % 4 = 1 then c (4 * N) + (-1) ^ (N / 4) * ((2 : ℂ) ^ lam / 2) * c N
  else 0

theorem heckeFourCoeff_four_mul (lam : ℕ) (c : ℕ → ℂ) (m : ℕ) :
    heckeFourCoeff lam c (4 * m) = c (4 * (4 * m)) + 2 ^ (2 * lam) / 2 * c m := by
  have h1 : (4 * m) % 4 = 0 := by omega
  have h2 : (4 * m) / 4 = m := by omega
  unfold heckeFourCoeff
  rw [ite_eq_left h1, h2]

theorem heckeFourCoeff_four_mul_add_one (lam : ℕ) (c : ℕ → ℂ) (m : ℕ) :
    heckeFourCoeff lam c (4 * m + 1) =
      c (4 * (4 * m + 1)) + (-1) ^ m * (2 ^ lam / 2) * c (4 * m + 1) := by
  have h0 : ¬ (4 * m + 1) % 4 = 0 := by omega
  have h1 : (4 * m + 1) % 4 = 1 := by omega
  have h2 : (4 * m + 1) / 4 = m := by omega
  unfold heckeFourCoeff
  rw [ite_eq_right h0, ite_eq_left h1, h2]

theorem heckeFourCoeff_plus (lam : ℕ) (c : ℕ → ℂ) (N : ℕ) (h : heckeFourCoeff lam c N ≠ 0) :
    N % 4 = 0 ∨ N % 4 = 1 := by
  unfold heckeFourCoeff at h
  split_ifs at h with h0 h1
  · exact Or.inl h0
  · exact Or.inr h1
  · exact absurd rfl h

variable {lam : ℕ} (F : PosPlusCuspForm lam)

theorem heckeFourCoeff_zero : heckeFourCoeff lam F.coeff 0 = 0 := by
  simp [heckeFourCoeff, F.coeff_zero]

theorem qsummable_heckeFourCoeff (y : ℝ) (hy : 0 < y) :
    Summable fun N : ℕ ↦ ‖heckeFourCoeff lam F.coeff N‖ * Real.exp (-(2 * π * N * y)) := by
  have hinj : Function.Injective (fun N : ℕ ↦ 4 * N) := fun a b hab ↦ by
    simp only at hab; omega
  have s1 : Summable fun N : ℕ ↦ ‖F.coeff (4 * N)‖ * Real.exp (-(2 * π * N * y)) := by
    have h := (F.qsummable (y / 4) (by positivity)).comp_injective hinj
    refine h.congr fun N ↦ ?_
    simp only [Function.comp_apply]
    congr 2
    push_cast
    ring
  have s2 := F.qsummable y hy
  have s3 : Summable fun N : ℕ ↦
      (if N % 4 = 0 then ‖F.coeff (N / 4)‖ else 0) * Real.exp (-(2 * π * N * y)) := by
    refine (hinj.summable_iff ?_).mp ?_
    · intro N hN
      have h4 : ¬ N % 4 = 0 := fun h ↦ hN ⟨N / 4, by simp only; omega⟩
      rw [ite_eq_right h4, zero_mul]
    · refine (F.qsummable (4 * y) (by positivity)).congr fun N ↦ ?_
      simp only [Function.comp_apply]
      have h1 : (4 * N) % 4 = 0 := by omega
      have h2 : (4 * N) / 4 = N := by omega
      rw [ite_eq_left h1, h2]
      congr 2
      push_cast
      ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun N ↦ ?_)
    (s1.add ((s3.mul_left (2 ^ (2 * lam) / 2)).add (s2.mul_left (2 ^ lam / 2))))
  have hE := (Real.exp_pos (-(2 * π * N * y))).le
  have hA : ‖(2 : ℂ) ^ (2 * lam) / 2‖ = 2 ^ (2 * lam) / 2 := by simp
  have hB : ‖(2 : ℂ) ^ lam / 2‖ = 2 ^ lam / 2 := by simp
  have hA0 : (0 : ℝ) ≤ 2 ^ (2 * lam) / 2 := by positivity
  have hB0 : (0 : ℝ) ≤ 2 ^ lam / 2 := by positivity
  have hb : ‖heckeFourCoeff lam F.coeff N‖ ≤ ‖F.coeff (4 * N)‖ +
      (2 ^ (2 * lam) / 2 * (if N % 4 = 0 then ‖F.coeff (N / 4)‖ else 0) +
        2 ^ lam / 2 * ‖F.coeff N‖) := by
    unfold heckeFourCoeff
    split_ifs with h0 h1
    · have h := norm_add_le (F.coeff (4 * N)) ((2 : ℂ) ^ (2 * lam) / 2 * F.coeff (N / 4))
      rw [norm_mul, hA] at h
      have := mul_nonneg hB0 (norm_nonneg (F.coeff N))
      linarith
    · have h := norm_add_le (F.coeff (4 * N))
        ((-1) ^ (N / 4) * ((2 : ℂ) ^ lam / 2) * F.coeff N)
      rw [norm_mul, norm_mul, hB, norm_pow, norm_neg, norm_one, one_pow, one_mul] at h
      linarith
    · rw [norm_zero]
      have := mul_nonneg hB0 (norm_nonneg (F.coeff N))
      have := norm_nonneg (F.coeff (4 * N))
      linarith
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hb hE) (by ring)

private theorem exp_quarter (n j : ℕ) (τ : ℂ) :
    cexp (2 * π * I * n * ((τ + j) / 4)) = cexp (2 * π * I * n * (τ / 4)) * I ^ (n * j) := by
  have h : 2 * π * I * n * ((τ + j) / 4) =
      2 * π * I * n * (τ / 4) + ((n * j : ℕ) : ℂ) * (π / 2 * I) := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]

private theorem sum_filter (r : ℕ) (hr : r < 2) (n : ℕ) :
    ∑ j ∈ Finset.range 4, (-I) ^ (r * j) / 4 * I ^ (n * j) = if n % 4 = r then 1 else 0 := by
  have hmod : ∀ j : ℕ, I ^ (n * j) = I ^ (n % 4 * j) := fun j ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    rw [add_mul, pow_add, mul_assoc, pow_mul, I_pow_four, one_pow, one_mul]
  simp only [hmod]
  have hs : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = s at hs
  interval_cases s <;> interval_cases r <;>
    simp [Finset.sum_range_succ] <;> ring_nf <;> simp <;> norm_num

private theorem hasSum_filter {τ : ℂ} (hτ : 0 < τ.im) (r : ℕ) (hr : r < 2) :
    HasSum (fun m : ℕ ↦ F.coeff (4 * (4 * m + r)) *
        cexp (2 * π * I * ((4 * m + r : ℕ) : ℂ) * (τ / 4)))
      (∑ j ∈ Finset.range 4, (-I) ^ (r * j) / 4 * F.hMu0 ((τ + (j : ℂ)) / 4)) := by
  have hj : ∀ j : ℕ, 0 < ((τ + (j : ℂ)) / 4).im := fun j ↦ by
    rw [Complex.div_ofNat_im]
    simpa using hτ
  have h1 : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range 4, (-I) ^ (r * j) / 4 *
        (F.coeff (4 * n) * cexp (2 * π * I * n * ((τ + (j : ℂ)) / 4))))
      (∑ j ∈ Finset.range 4, (-I) ^ (r * j) / 4 * F.hMu0 ((τ + (j : ℂ)) / 4)) :=
    hasSum_sum fun j _ ↦ (F.hasSum_hMu0_complex (hj j)).mul_left _
  have h2 : (fun n : ℕ ↦ ∑ j ∈ Finset.range 4, (-I) ^ (r * j) / 4 *
        (F.coeff (4 * n) * cexp (2 * π * I * n * ((τ + (j : ℂ)) / 4)))) =
      fun n : ℕ ↦ if n % 4 = r then F.coeff (4 * n) * cexp (2 * π * I * n * (τ / 4)) else 0 := by
    funext n
    have h3 : ∀ j ∈ Finset.range 4, (-I) ^ (r * j) / 4 *
        (F.coeff (4 * n) * cexp (2 * π * I * n * ((τ + (j : ℂ)) / 4))) =
        F.coeff (4 * n) * cexp (2 * π * I * n * (τ / 4)) *
          ((-I) ^ (r * j) / 4 * I ^ (n * j)) := fun j _ ↦ by
      rw [exp_quarter]; ring
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, sum_filter r hr n]
    split_ifs <;> simp
  rw [h2] at h1
  have hinj : Function.Injective (fun m : ℕ ↦ 4 * m + r) := fun a b hab ↦ by
    simp only at hab; omega
  have h3 := (hinj.hasSum_iff (fun n hn ↦ by
    rw [ite_eq_right]
    intro h
    exact hn ⟨n / 4, by simp only; omega⟩)).mpr h1
  refine h3.congr_fun fun m ↦ ?_
  have hm : (4 * m + r) % 4 = r := by omega
  simp only [Function.comp_apply, hm, ↓reduceIte]

private theorem hasSum_all {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ F.coeff m * cexp (2 * π * I * m * τ))
      (F.hMu0 (4 * τ) + F.hMu1 (4 * τ)) := by
  have h4 : 0 < (4 * τ).im := by simpa using hτ
  have inj0 : Function.Injective (fun k : ℕ ↦ 4 * k) := fun a b hab ↦ by
    simp only at hab; omega
  have inj1 : Function.Injective (fun k : ℕ ↦ 4 * k + 1) := fun a b hab ↦ by
    simp only at hab; omega
  have g0 : HasSum (fun n : ℕ ↦ if n % 4 = 0 then F.coeff n * cexp (2 * π * I * n * τ) else 0)
      (F.hMu0 (4 * τ)) := by
    refine (inj0.hasSum_iff (fun n hn ↦ ?_)).mp ?_
    · rw [ite_eq_right]
      intro h
      exact hn ⟨n / 4, by simp only; omega⟩
    · refine (F.hasSum_hMu0_complex h4).congr_fun fun k ↦ ?_
      have hk : (4 * k) % 4 = 0 := by omega
      simp only [Function.comp_apply, hk, ↓reduceIte]
      congr 2
      push_cast
      ring
  have g1 : HasSum (fun n : ℕ ↦ if n % 4 = 1 then F.coeff n * cexp (2 * π * I * n * τ) else 0)
      (F.hMu1 (4 * τ)) := by
    refine (inj1.hasSum_iff (fun n hn ↦ ?_)).mp ?_
    · rw [ite_eq_right]
      intro h
      exact hn ⟨n / 4, by simp only; omega⟩
    · refine (F.hasSum_hMu1_complex h4).congr_fun fun k ↦ ?_
      have hk : (4 * k + 1) % 4 = 1 := by omega
      simp only [Function.comp_apply, hk, ↓reduceIte]
      congr 2
      push_cast
      ring
  refine (g0.add g1).congr_fun fun n ↦ ?_
  by_cases h0 : n % 4 = 0
  · have h1 : ¬ n % 4 = 1 := by omega
    rw [ite_eq_left h0, ite_eq_right h1, add_zero]
  · by_cases h1 : n % 4 = 1
    · rw [ite_eq_right h0, ite_eq_left h1, zero_add]
    · have hc : F.coeff n = 0 := by
        by_contra hc
        rcases F.coeff_plus n hc with h | h
        · exact h0 h
        · exact h1 h
      rw [ite_eq_right h0, ite_eq_right h1, hc]
      simp

private theorem hasSum_twist {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ ↦ (-1) ^ m * F.coeff (4 * m + 1) * cexp (2 * π * I * (m + 1 / 4) * τ))
      (zeta8inv * F.hMu1 (τ + 1 / 2)) := by
  have hh : 0 < (τ + 1 / 2).im := by simpa using hτ
  refine ((F.hasSum_hMu1_complex hh).mul_left zeta8inv).congr_fun fun m ↦ ?_
  have h : 2 * π * I * (m + 1 / 4) * (τ + 1 / 2) =
      2 * π * I * (m + 1 / 4) * τ + ((m : ℂ) * (π * I) + π * I / 4) := by ring
  have hz : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h, Complex.exp_add, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I,
    zeta8inv]
  linear_combination
    (-((-1) ^ m * F.coeff (4 * m + 1) * cexp (2 * π * I * (m + 1 / 4) * τ))) * hz

/-- The `0`-th component of the image:
`h₀'(τ) = ¼ Σ_{j mod 4} h₀((τ + j)/4) + 2^{2λ-1} (h₀(4τ) + h₁(4τ))`. -/
theorem posComp_heckeFour_zero {τ : ℂ} (hτ : 0 < τ.im) :
    posComp (heckeFourCoeff lam F.coeff) 0 τ =
      (F.hMu0 (τ / 4) + F.hMu0 ((τ + 1) / 4) + F.hMu0 ((τ + 2) / 4) + F.hMu0 ((τ + 3) / 4)) / 4 +
        2 ^ (2 * lam) / 2 * (F.hMu0 (4 * τ) + F.hMu1 (4 * τ)) := by
  have hs := hasSum_posComp_zero (heckeFourCoeff_zero F) (qsummable_heckeFourCoeff F) hτ
  have hf := (hasSum_filter F hτ 0 (by norm_num)).add
    ((hasSum_all F hτ).mul_left (2 ^ (2 * lam) / 2))
  have hsum : ∑ j ∈ Finset.range 4, (-I) ^ (0 * j) / 4 * F.hMu0 ((τ + (j : ℂ)) / 4) =
      (F.hMu0 (τ / 4) + F.hMu0 ((τ + 1) / 4) + F.hMu0 ((τ + 2) / 4) +
        F.hMu0 ((τ + 3) / 4)) / 4 := by
    simp [Finset.sum_range_succ]
    ring
  rw [← hsum]
  refine hs.unique (hf.congr_fun fun m ↦ ?_)
  have he : cexp (2 * π * I * ((4 * m + 0 : ℕ) : ℂ) * (τ / 4)) = cexp (2 * π * I * m * τ) := by
    congr 1
    push_cast
    ring
  rw [heckeFourCoeff_four_mul, he]
  simp only [add_zero]
  ring

/-- The `1`-st component of the image:
`h₁'(τ) = ¼ Σ_{j mod 4} (-i)^j h₀((τ + j)/4) + 2^{λ-1} e(-1/8) h₁(τ + 1/2)`. -/
theorem posComp_heckeFour_one {τ : ℂ} (hτ : 0 < τ.im) :
    posComp (heckeFourCoeff lam F.coeff) 1 τ =
      (F.hMu0 (τ / 4) - I * F.hMu0 ((τ + 1) / 4) - F.hMu0 ((τ + 2) / 4) +
          I * F.hMu0 ((τ + 3) / 4)) / 4 +
        2 ^ lam / 2 * (zeta8inv * F.hMu1 (τ + 1 / 2)) := by
  have hs := hasSum_posComp_one (qsummable_heckeFourCoeff F) hτ
  have hf := (hasSum_filter F hτ 1 (by norm_num)).add
    ((hasSum_twist F hτ).mul_left (2 ^ lam / 2))
  have hsum : ∑ j ∈ Finset.range 4, (-I) ^ (1 * j) / 4 * F.hMu0 ((τ + (j : ℂ)) / 4) =
      (F.hMu0 (τ / 4) - I * F.hMu0 ((τ + 1) / 4) - F.hMu0 ((τ + 2) / 4) +
        I * F.hMu0 ((τ + 3) / 4)) / 4 := by
    simp [Finset.sum_range_succ]
    ring_nf
    simp
    ring
  rw [← hsum]
  refine hs.unique (hf.congr_fun fun m ↦ ?_)
  have he : cexp (2 * π * I * ((4 * m + 1 : ℕ) : ℂ) * (τ / 4)) =
      cexp (2 * π * I * (m + 1 / 4) * τ) := by
    congr 1
    push_cast
    ring
  rw [heckeFourCoeff_four_mul_add_one, he]
  ring

end Coefficients

/-! ### The operator -/

section Operator

variable {lam : ℕ}

/-- The image of a plus form under `T(4)`: the coefficient formula `heckeFourCoeff` again
satisfies the `S`-law. -/
noncomputable def heckeFourForm (hlam : Even lam) (F : PosPlusCuspForm lam) :
    PosPlusCuspForm lam where
  coeff := heckeFourCoeff lam F.coeff
  coeff_zero := heckeFourCoeff_zero F
  coeff_plus := heckeFourCoeff_plus lam F.coeff
  qsummable := qsummable_heckeFourCoeff F
  sLaw := fun τ hτ μ ↦ by
    have hσ := im_neg_inv_pos hτ
    have hμ : ∀ ν : ZMod 2, ν = 0 ∨ ν = 1 := by decide
    rcases hμ μ with rfl | rfl
    · rw [posComp_heckeFour_zero F hσ, posComp_heckeFour_zero F hτ, posComp_heckeFour_one F hτ,
        hMu0_value_zero F hτ, hMu0_value_one F hlam hτ, hMu0_value_two F hlam hτ,
        hMu0_value_three F hτ, hMu_value_four F hτ]
      simp only [↓reduceIte]
      linear_combination
        (halfPow τ ^ (2 * lam + 1) / 8 * (F.hMu0 ((τ + 3) / 4) - F.hMu0 ((τ + 1) / 4))) * I_sq
    · rw [posComp_heckeFour_one F hσ, posComp_heckeFour_zero F hτ, posComp_heckeFour_one F hτ,
        hMu0_value_zero F hτ, hMu0_value_one F hlam hτ, hMu0_value_two F hlam hτ,
        hMu0_value_three F hτ, hMu1_value_half F hlam hτ]
      simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
      linear_combination
        (-(halfPow τ ^ (2 * lam + 1) / 8 * (F.hMu0 ((τ + 1) / 4) + F.hMu0 ((τ + 3) / 4)))) * I_sq

@[simp] theorem heckeFourForm_coeff (hlam : Even lam) (F : PosPlusCuspForm lam) (N : ℕ) :
    (heckeFourForm hlam F).coeff N = heckeFourCoeff lam F.coeff N := rfl

/-- **Kohnen's Hecke operator `T(4)` on the even-`λ` plus space `S⁺_{λ + 1/2}`.** -/
noncomputable def heckeFour (hlam : Even lam) : PosPlusCuspForm lam →ₗ[ℂ] PosPlusCuspForm lam where
  toFun := heckeFourForm hlam
  map_add' F G := by
    ext N
    simp only [heckeFourForm_coeff, PosPlusCuspForm.add_coeff]
    unfold heckeFourCoeff
    simp only [PosPlusCuspForm.add_coeff]
    split_ifs <;> ring
  map_smul' a F := by
    ext N
    simp only [heckeFourForm_coeff, PosPlusCuspForm.smul_coeff, RingHom.id_apply]
    unfold heckeFourCoeff
    simp only [PosPlusCuspForm.smul_coeff]
    split_ifs <;> ring

/-- The coefficients of `T(4) F`. -/
theorem heckeFour_coeff (hlam : Even lam) (F : PosPlusCuspForm lam) (N : ℕ) :
    (heckeFour hlam F).coeff N = heckeFourCoeff lam F.coeff N := rfl

/-- `c_{T(4)F}(4m) = c_F(16m) + 2^{2λ-1} c_F(m)`. -/
theorem heckeFour_coeff_four_mul (hlam : Even lam) (F : PosPlusCuspForm lam) (m : ℕ) :
    (heckeFour hlam F).coeff (4 * m) =
      F.coeff (4 * (4 * m)) + 2 ^ (2 * lam) / 2 * F.coeff m :=
  heckeFourCoeff_four_mul lam F.coeff m

/-- `c_{T(4)F}(4m + 1) = c_F(4(4m + 1)) + (-1)^m 2^{λ-1} c_F(4m + 1)`. -/
theorem heckeFour_coeff_four_mul_add_one (hlam : Even lam) (F : PosPlusCuspForm lam) (m : ℕ) :
    (heckeFour hlam F).coeff (4 * m + 1) =
      F.coeff (4 * (4 * m + 1)) + (-1) ^ m * (2 ^ lam / 2) * F.coeff (4 * m + 1) :=
  heckeFourCoeff_four_mul_add_one lam F.coeff m

open TauCeti.Multiquadratic in
/-- **`T(4)` at a fundamental discriminant.**  For `D > 0` fundamental,
`c_{T(4)F}(D) = c_F(4D) + χ_D(2) 2^{λ-1} c_F(D)`. -/
theorem heckeFour_coeff_fundamental (hlam : Even lam) (F : PosPlusCuspForm lam) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) :
    (heckeFour hlam F).coeff D.natAbs =
      F.coeff (4 * D.natAbs) +
        ((fundamentalDiscriminantChar D hD (2 : ZMod D.natAbs) : ℤ) : ℂ) * (2 ^ lam / 2) *
          F.coeff D.natAbs := by
  have hchi := fundamentalDiscriminantChar_two hD
  rw [ZMod.χ₈_int_eq_if_mod_eight] at hchi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hDpos.le
  simp only [Int.natAbs_natCast] at hchi ⊢
  rw [hchi, heckeFour_coeff]
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h1, -⟩ | ⟨h0, -, h23⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 1 := ⟨n / 4, by omega⟩
    rw [heckeFourCoeff_four_mul_add_one]
    have h2 : ¬ ((4 * m + 1 : ℕ) : ℤ) % 2 = 0 := by omega
    rw [ite_eq_right h2]
    rcases Nat.even_or_odd m with hm | hm
    · have h8 : ((4 * m + 1 : ℕ) : ℤ) % 8 = 1 ∨ ((4 * m + 1 : ℕ) : ℤ) % 8 = 7 := by
        obtain ⟨r, rfl⟩ := hm; omega
      rw [ite_eq_left h8, hm.neg_one_pow]
      push_cast
      ring
    · have h8 : ¬ (((4 * m + 1 : ℕ) : ℤ) % 8 = 1 ∨ ((4 * m + 1 : ℕ) : ℤ) % 8 = 7) := by
        obtain ⟨r, rfl⟩ := hm; omega
      rw [ite_eq_right h8, hm.neg_one_pow]
      push_cast
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
    rw [heckeFourCoeff_four_mul]
    have h2 : ((4 * m : ℕ) : ℤ) % 2 = 0 := by omega
    rw [ite_eq_left h2]
    have hc : F.coeff m = 0 := by
      by_contra hc
      rcases F.coeff_plus m hc with h | h <;> omega
    rw [hc]
    push_cast
    ring

end Operator

end TauTrack.ShimuraKohnen.PlusHeckeFour
