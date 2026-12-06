import TauTrack.S73.BolzaThetaValues

/-!
# `θ[00; 00]` at Bolza's `Ω` from one genus-one theta constant

S73 (`docs/S73-PLAN.md` §8.26). The split (§8.22) writes `θ[00; 00](Ω)` through genus-one theta
constants at `τ₁ = 2√−2` and `τ₂ = (4 + 2√−2)/3`, the two classes of discriminant `−32`. Here
both are brought back to the one point `√−2`, the CM point of `ℚ(√−2)`.

## Genus one, from the split

* `θ₂_diag`: at `diag(τ, τ)` the genus-two theta constant is a product of two genus-one ones.
  With the split at `diag(τ, τ)` this gives **Landen's formulas** (`landen_three`, `landen_four`,
  `landen_two`): `θ₃(τ)² = θ₃(2τ)² + θ₂(2τ)²`, `θ₄(τ)² = θ₃(2τ)² − θ₂(2τ)²`,
  `θ₂(τ)² = 2θ₂(2τ)θ₃(2τ)`. Our split at `diag(τ, τ)` is the `2`-isogeny of genus one.
* `Θ_half_shift`: by the parity of `n`, `θ₃((τ + 1)/2) = θ₃(2τ) + iθ₂(2τ)` and
  `θ₄((τ + 1)/2) = θ₃(2τ) − iθ₂(2τ)`.
* `Θ_zero_zero_S`, `Θ_half_zero_S`: `θ₃(−1/τ) = (−iτ)^{1/2} θ₃(τ)` and
  `θ₂(−1/τ) = (−iτ)^{1/2} θ₄(τ)`, from Mathlib's `jacobiTheta₂_functional_equation`.
  `Θ_zero_zero_add_two`, `Θ_half_zero_add_two`: `θ₃(τ + 2) = θ₃(τ)`, `θ₂(τ + 2) = iθ₂(τ)`.

## At Bolza's point

With `z = (1 + √−2)/2`, `τ₁ = 2√−2` and `τ₂ = 2 − 1/z` (`τ₂_eq`). So the factors at `τ₂` are
`θ₃(τ₂) = s(θ₃(τ₁) + iθ₂(τ₁))` and `θ₂(τ₂) = is(θ₃(τ₁) − iθ₂(τ₁))`, `s = (−iz)^{1/2}`, and by
Landen at `√−2` (`θv_zero_eq_sB`)

  `θ[00; 00](Ω) = s (θ₃(√−2)² + i θ₂(√−2)²)`.

**The singular modulus** (`Θ_half_zero_ω_sq`): at `τ = √−2/2` both `−1/τ` and `2τ` are `√−2`. The
inversion gives `θ₃(√−2)² = (√2/2) θ₃(τ)²` and Landen gives `θ₃(τ)² = θ₃(√−2)² + θ₂(√−2)²`, so
`θ₂(√−2)² = (√2 − 1) θ₃(√−2)²`: the modulus `k = θ₂²/θ₃²` at `√−2` is `√2 − 1`.

* **`θv_zero_eq`**: `θ[00; 00](Ω) = ((√2 − i)/2)^{1/2} (1 + (√2 − 1)i) θ(√−2)²`, with Mathlib's
  `jacobiTheta θ(τ) = ∑ e^{πin²τ}`.
-/

open Complex Matrix
open scoped Real

namespace TauTrack.S73.BolzaThetaNull

open BolzaTheta BolzaThetaTransform BolzaThetaRatio BolzaThetaValues

/-! ## The product at `diag(τ, τ)` and Landen's formulas -/

/-- At `diag(τ, τ)`: `θ[a; b] = Θ[a₁/2; b₁/2](τ) Θ[a₂/2; b₂/2](τ)`. -/
theorem θ₂_diag (a b : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    θ₂ a b !![τ, 0; 0, τ] = Θ (a 0 / 2) (b 0 / 2) τ * Θ (a 1 / 2) (b 1 / 2) τ := by
  have hX := hasSum_thTerm (a 0 / 2) (b 0 / 2) hτ
  have hY := hasSum_thTerm (a 1 / 2) (b 1 / 2) hτ
  rw [θ₂]
  refine HasSum.tsum_eq ?_
  convert hX.mul hY (summable_mul_of_summable_norm hX.summable.norm hY.summable.norm) using 1
  ext ⟨s, t⟩
  simp only [thTerm2, thTerm, shiftPt, ← Complex.exp_add]
  congr 1
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- **The split at `diag(τ, τ)`**: a quadratic identity among genus-one theta constants at `τ`
and `2τ`. -/
theorem landen_gen (a₀ a₁ b₀ b₁ : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Θ (a₀ / 2) (b₀ / 2) τ * Θ (a₁ / 2) (b₁ / 2) τ =
      Θ ((a₀ + a₁) / 4) ((b₀ + b₁) / 2) (2 * τ) * Θ ((a₀ - a₁) / 4) ((b₀ - b₁) / 2) (2 * τ) +
        Θ ((a₀ + a₁) / 4 + 1 / 2) ((b₀ + b₁) / 2) (2 * τ) *
          Θ ((a₀ - a₁) / 4 + 1 / 2) ((b₀ - b₁) / 2) (2 * τ) := by
  have h := θ₂_split ![a₀, a₁] ![b₀, b₁] τ 0 (by simpa using hτ) (by simpa using hτ)
  rw [θ₂_diag _ _ hτ] at h
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, add_zero,
    sub_zero] using h

theorem cexp_two_pi_I_zero : cexp (2 * π * I * ((0 : ℝ) : ℂ)) = 1 := by simp

theorem cexp_two_pi_I_half : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
  rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]

/-- **Landen**: `θ₃(τ)² = θ₃(2τ)² + θ₂(2τ)²`. -/
theorem landen_three {τ : ℂ} (hτ : 0 < τ.im) :
    Θ 0 0 τ ^ 2 = Θ 0 0 (2 * τ) ^ 2 + Θ (1 / 2) 0 (2 * τ) ^ 2 := by
  have h := landen_gen 0 0 0 0 hτ
  norm_num at h ⊢
  linear_combination h

/-- **Landen**: `θ₄(τ)² = θ₃(2τ)² − θ₂(2τ)²`. -/
theorem landen_four {τ : ℂ} (hτ : 0 < τ.im) :
    Θ 0 (1 / 2) τ ^ 2 = Θ 0 0 (2 * τ) ^ 2 - Θ (1 / 2) 0 (2 * τ) ^ 2 := by
  have h := landen_gen 0 0 1 1 hτ
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, show ((0 : ℝ) + 0) / 4 = 0 by norm_num,
    show ((0 : ℝ) - 0) / 4 = 0 by norm_num, show ((1 : ℝ) - 1) / 2 = 0 by norm_num,
    show (0 : ℝ) / 2 = 0 by norm_num, zero_add, Θ_one_right, Θ_one_right, cexp_two_pi_I_zero,
    cexp_two_pi_I_half] at h
  linear_combination h

/-- **Landen**: `θ₂(τ)² = 2θ₂(2τ)θ₃(2τ)`. -/
theorem landen_two {τ : ℂ} (hτ : 0 < τ.im) :
    Θ (1 / 2) 0 τ ^ 2 = 2 * (Θ (1 / 2) 0 (2 * τ) * Θ 0 0 (2 * τ)) := by
  have h := landen_gen 1 1 0 0 hτ
  rw [show ((1 : ℝ) + 1) / 4 = 1 / 2 by norm_num, show ((1 : ℝ) - 1) / 4 = 0 by norm_num,
    show ((0 : ℝ) + 0) / 2 = 0 by norm_num, show ((0 : ℝ) - 0) / 2 = 0 by norm_num,
    show (0 : ℝ) / 2 = 0 by norm_num, add_halves, zero_add, Θ_one_zero] at h
  linear_combination h

/-! ## The parity half-shift -/

/-- `ℤ = 2ℤ ⊔ (2ℤ + 1)`. -/
def parityEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | .inl m => 2 * m
    | .inr m => 2 * m + 1
  invFun n := if n % 2 = 0 then .inl (n / 2) else .inr (n / 2)
  left_inv := by
    rintro (m | m)
    · have h : 2 * m % 2 = 0 := by omega
      simp only [h, ↓reduceIte, Sum.inl.injEq]
      omega
    · have h : ¬ (2 * m + 1) % 2 = 0 := by omega
      simp only [h, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv := by
    intro n
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]
      omega
    · simp only [h, ↓reduceIte]
      omega

theorem I_mul_cexp (w : ℂ) : I * cexp w = cexp (π / 2 * I + w) := by
  rw [Complex.exp_add, cexp_half_pi_I]

/-- **The half-shift**: `Θ[0; d]((τ + 1)/2) = Θ[0; 2d](2τ) + i Θ[½; 2d](2τ)`. -/
theorem Θ_half_shift (d : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    Θ 0 d ((τ + 1) / 2) = Θ 0 (2 * d) (2 * τ) + I * Θ (1 / 2) (2 * d) (2 * τ) := by
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  have h : HasSum (thTerm 0 d ((τ + 1) / 2))
      (Θ 0 (2 * d) (2 * τ) + I * Θ (1 / 2) (2 * d) (2 * τ)) := by
    rw [← parityEquiv.hasSum_iff]
    apply HasSum.sum
    · convert hasSum_thTerm 0 (2 * d) h2 using 1
      ext m
      simp only [Function.comp, parityEquiv, Equiv.coe_fn_mk, thTerm]
      exact cexp_eq_of_eq_add (m ^ 2) (by push_cast; ring)
    · convert (hasSum_thTerm (1 / 2) (2 * d) h2).mul_left I using 1
      ext m
      simp only [Function.comp, parityEquiv, Equiv.coe_fn_mk, thTerm]
      rw [I_mul_cexp]
      exact cexp_eq_of_eq_add (m ^ 2 + m) (by push_cast; ring)
  exact h.tsum_eq

theorem Θ_half_shift_zero {τ : ℂ} (hτ : 0 < τ.im) :
    Θ 0 0 ((τ + 1) / 2) = Θ 0 0 (2 * τ) + I * Θ (1 / 2) 0 (2 * τ) := by
  simpa using Θ_half_shift 0 hτ

theorem Θ_half_shift_half {τ : ℂ} (hτ : 0 < τ.im) :
    Θ 0 (1 / 2) ((τ + 1) / 2) = Θ 0 0 (2 * τ) - I * Θ (1 / 2) 0 (2 * τ) := by
  have h := Θ_half_shift (1 / 2) hτ
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Θ_one_right, Θ_one_right, cexp_two_pi_I_zero,
    cexp_two_pi_I_half] at h
  linear_combination h

/-! ## Inversion and translation -/

theorem im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hn : τ ≠ 0 := fun h => by simp [h] at hτ
  have : (-1 / τ).im = τ.im / Complex.normSq τ := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im]
    ring
  rw [this]
  exact div_pos hτ (Complex.normSq_pos.2 hn)

theorem cpow_half_ne_zero {w : ℂ} (hw : w ≠ 0) : w ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => hw h.1

theorem neg_I_mul_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : -I * τ ≠ 0 :=
  mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) fun h => by simp [h] at hτ

/-- `θ₃(−1/τ) = (−iτ)^{1/2} θ₃(τ)`. -/
theorem Θ_zero_zero_S {τ : ℂ} (hτ : 0 < τ.im) :
    Θ 0 0 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * Θ 0 0 τ := by
  rw [Θ_eq_jacobiTheta₂ 0 0 (im_neg_one_div_pos hτ), Θ_eq_jacobiTheta₂ 0 0 hτ]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [jacobiTheta₂_functional_equation 0 τ]
  have hs := cpow_half_ne_zero (neg_I_mul_ne_zero hτ)
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Complex.exp_zero, one_mul, mul_one]
  rw [← mul_assoc, mul_one_div_cancel hs, one_mul]

/-- `θ₂(−1/τ) = (−iτ)^{1/2} θ₄(τ)`. -/
theorem Θ_half_zero_S {τ : ℂ} (hτ : 0 < τ.im) :
    Θ (1 / 2) 0 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * Θ 0 (1 / 2) τ := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  rw [Θ_eq_jacobiTheta₂ (1 / 2) 0 (im_neg_one_div_pos hτ), Θ_eq_jacobiTheta₂ 0 (1 / 2) hτ]
  have e1 : jacobiTheta₂ (((1 / 2 : ℝ) : ℂ) * (-1 / τ) + ((0 : ℝ) : ℂ)) (-1 / τ) =
      jacobiTheta₂ ((((0 : ℝ) : ℂ) * τ + ((1 / 2 : ℝ) : ℂ)) / τ) (-1 / τ) := by
    rw [← jacobiTheta₂_neg_left]
    congr 1
    push_cast
    ring
  have e2 : cexp (π * I * (-1 / τ) * ((1 / 2 : ℝ) : ℂ) ^ 2 +
      2 * π * I * ((1 / 2 : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) =
      cexp (-π * I * (((0 : ℝ) : ℂ) * τ + ((1 / 2 : ℝ) : ℂ)) ^ 2 / τ) := by
    congr 1
    push_cast
    field_simp
    ring
  have e3 : cexp (π * I * τ * ((0 : ℝ) : ℂ) ^ 2 + 2 * π * I * ((0 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
      1 := by simp
  rw [e1, e2, e3, jacobiTheta₂_functional_equation (((0 : ℝ) : ℂ) * τ + ((1 / 2 : ℝ) : ℂ)) τ]
  have hs := cpow_half_ne_zero (neg_I_mul_ne_zero hτ)
  field_simp

/-- `θ₃(τ + 2) = θ₃(τ)`. -/
theorem Θ_zero_zero_add_two (τ : ℂ) : Θ 0 0 (τ + 2) = Θ 0 0 τ := by
  rw [Θ, Θ]
  refine tsum_congr fun s => ?_
  rw [thTerm, thTerm]
  exact cexp_eq_of_eq_add (s ^ 2) (by push_cast; ring)

/-- `θ₂(τ + 2) = i θ₂(τ)`. -/
theorem Θ_half_zero_add_two (τ : ℂ) : Θ (1 / 2) 0 (τ + 2) = I * Θ (1 / 2) 0 τ := by
  rw [Θ, Θ, ← tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [thTerm, thTerm, I_mul_cexp]
  exact cexp_eq_of_eq_add (s ^ 2 + s) (by push_cast; ring)

theorem Θ_zero_zero_eq_jacobiTheta {τ : ℂ} (hτ : 0 < τ.im) : Θ 0 0 τ = jacobiTheta τ := by
  rw [Θ_eq_jacobiTheta₂ 0 0 hτ, jacobiTheta_eq_jacobiTheta₂]
  simp

/-! ## At Bolza's point -/

/-- `z = (1 + √−2)/2`. -/
noncomputable def zB : ℂ := (BolzaPeriod.ω + 1) / 2

/-- `s = (−iz)^{1/2}`. -/
noncomputable def sB : ℂ := (-I * zB) ^ (1 / 2 : ℂ)

theorem ω_im_pos : 0 < BolzaPeriod.ω.im := by
  rw [BolzaPeriod.ω_im]
  positivity

theorem zB_im_pos : 0 < zB.im := by
  have : zB.im = BolzaPeriod.ω.im / 2 := by simp [zB]
  rw [this]
  linarith [ω_im_pos]

theorem τ₁_eq : 2 * (α₀ + β₀) = 2 * BolzaPeriod.ω := by
  simp only [α₀, β₀]
  ring

/-- `τ₂ = 2 − 1/z`. -/
theorem τ₂_eq : 2 * (α₀ - β₀) = -1 / zB + 2 := by
  have h : BolzaPeriod.ω + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [BolzaPeriod.ω] at this
  simp only [α₀, β₀, zB]
  field_simp
  linear_combination BolzaPeriod.ω_sq

theorem A3_eq : A3 = Θ 0 0 (2 * BolzaPeriod.ω) := by rw [A3, τ₁_eq]

theorem A2_eq : A2 = Θ (1 / 2) 0 (2 * BolzaPeriod.ω) := by rw [A2, τ₁_eq]

theorem B3_eq : B3 = sB * (Θ 0 0 (2 * BolzaPeriod.ω) + I * Θ (1 / 2) 0 (2 * BolzaPeriod.ω)) := by
  rw [B3, τ₂_eq, Θ_zero_zero_add_two, Θ_zero_zero_S zB_im_pos, sB, zB,
    Θ_half_shift_zero ω_im_pos]

theorem B2_eq :
    B2 = I * sB * (Θ 0 0 (2 * BolzaPeriod.ω) - I * Θ (1 / 2) 0 (2 * BolzaPeriod.ω)) := by
  rw [B2, τ₂_eq, Θ_half_zero_add_two, Θ_half_zero_S zB_im_pos, sB, zB,
    Θ_half_shift_half ω_im_pos]
  ring

/-- `θ[00; 00](Ω) = s (θ₃(√−2)² + i θ₂(√−2)²)`. -/
theorem θv_zero_eq_sB :
    θv 0 = sB * (Θ 0 0 BolzaPeriod.ω ^ 2 + I * Θ (1 / 2) 0 BolzaPeriod.ω ^ 2) := by
  rw [θv_split.1, A3_eq, A2_eq, B3_eq, B2_eq, landen_three ω_im_pos, landen_two ω_im_pos]
  linear_combination (-(sB * Θ (1 / 2) 0 (2 * BolzaPeriod.ω) ^ 2)) * Complex.I_sq

/-- **The singular modulus**: `θ₂(√−2)² = (√2 − 1) θ₃(√−2)²`. -/
theorem Θ_half_zero_ω_sq :
    Θ (1 / 2) 0 BolzaPeriod.ω ^ 2 = (Real.sqrt 2 - 1) * Θ 0 0 BolzaPeriod.ω ^ 2 := by
  have hτ : 0 < (BolzaPeriod.ω / 2).im := by
    have : (BolzaPeriod.ω / 2).im = BolzaPeriod.ω.im / 2 := by simp
    rw [this]
    linarith [ω_im_pos]
  have hω0 : BolzaPeriod.ω ≠ 0 := fun h => by simp [h] at hτ
  have h2 : 2 * (BolzaPeriod.ω / 2) = BolzaPeriod.ω := by ring
  have hS : -1 / (BolzaPeriod.ω / 2) = BolzaPeriod.ω := by
    field_simp
    linear_combination -BolzaPeriod.ω_sq
  have hL := landen_three hτ
  rw [h2] at hL
  have hS3 := Θ_zero_zero_S hτ
  rw [hS] at hS3
  have hr : ((-I * (BolzaPeriod.ω / 2)) ^ (1 / 2 : ℂ)) ^ 2 = (Real.sqrt 2 / 2 : ℂ) := by
    rw [← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by push_cast; norm_num,
      Complex.cpow_one, BolzaPeriod.ω]
    linear_combination (-(Real.sqrt 2 : ℂ) / 2) * Complex.I_sq
  have hX : Θ 0 0 BolzaPeriod.ω ^ 2 = (Real.sqrt 2 / 2 : ℂ) * Θ 0 0 (BolzaPeriod.ω / 2) ^ 2 := by
    rw [hS3, mul_pow, hr]
  rw [hL] at hX
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  linear_combination (-(Real.sqrt 2 : ℂ)) * hX -
    (Θ 0 0 BolzaPeriod.ω ^ 2 + Θ (1 / 2) 0 BolzaPeriod.ω ^ 2) / 2 * hsq

theorem neg_I_mul_zB : -I * zB = (Real.sqrt 2 - I) / 2 := by
  rw [zB, BolzaPeriod.ω]
  linear_combination (-(Real.sqrt 2 : ℂ) / 2) * Complex.I_sq

/-- **`θ[00; 00](Ω) = ((√2 − i)/2)^{1/2} (1 + (√2 − 1)i) θ₃(√−2)²`.** -/
theorem θv_zero_eq_Θ :
    θv 0 = ((Real.sqrt 2 - I) / 2) ^ (1 / 2 : ℂ) * (1 + (Real.sqrt 2 - 1) * I) *
      Θ 0 0 BolzaPeriod.ω ^ 2 := by
  rw [θv_zero_eq_sB, sB, neg_I_mul_zB, Θ_half_zero_ω_sq]
  ring

/-- **The same with Mathlib's `jacobiTheta`**: `θ[00; 00](Ω) = ((√2 − i)/2)^{1/2}
(1 + (√2 − 1)i) θ(√−2)²`, `θ(τ) = ∑ e^{πin²τ}`. -/
theorem θv_zero_eq :
    θv 0 = ((Real.sqrt 2 - I) / 2) ^ (1 / 2 : ℂ) * (1 + (Real.sqrt 2 - 1) * I) *
      jacobiTheta ((Real.sqrt 2 : ℂ) * I) ^ 2 := by
  rw [θv_zero_eq_Θ, Θ_zero_zero_eq_jacobiTheta ω_im_pos, BolzaPeriod.ω]

end TauTrack.S73.BolzaThetaNull
