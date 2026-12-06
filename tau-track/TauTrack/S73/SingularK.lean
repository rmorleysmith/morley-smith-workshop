import TauTrack.S73.ThetaAGM
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Algebraic

/-!
# `K(√2 − 1)` by Euler's beta integrals, and `θ₀₀` at Bolza's point

S73 (`docs/S73-PLAN.md` §8.26). The singular modulus `k₂ = √2 − 1 = tan(π/8)` has

* **`legendreK_k₂`**: `K(√2 − 1) = Γ(1/8) Γ(3/8) / (16 sin(π/8) √π)`,

the classical evaluation of the singular value `K(k₂)` (Chowla–Selberg 1967 for the field
`ℚ(√−2)`; the value itself goes back to the nineteenth-century tables of singular moduli).

**The substitution.** `σ(t) = (t² − k₂)/(k₂ √(1 + t⁴))` maps `[0, 1]` increasingly onto
`[−1, 1]`; with `k₂² = 1 − 2k₂` and `r² = 1 + t⁴` one has

  `(1 − σ²)(1 − k₂²σ²) = (2t/r²)² (1 − t⁴)`,  `σ' = 2t(1 + k₂t²)/(k₂ r³)`,

so `|σ'| ((1 − σ²)(1 − k₂²σ²))^{−1/2} = k₂⁻¹ (1 + k₂t²)(1 − t⁸)^{−1/2}`. Since the
integrand of `K` is even, `2K(k₂) = k₂⁻¹ ∫₀¹ (1 + k₂t²)(1 − t⁸)^{−1/2} dt`
(`two_mul_legendreK_k₂`, by Mathlib's one-dimensional change of variables, which needs no
continuity at the singular endpoints). The two pieces are Euler's `B(1/8, 1/2)/8` and
`B(3/8, 1/2)/8` (`integral_rpow_mul_one_sub_rpow_pow`, the substitution `u = t^p` in TauCeti's
beta integral), and reflection `Γ(s)Γ(1 − s) = π/sin(πs)` at `1/8` and `3/8` finishes, with
`sin(π/8) = k₂ cos(π/8)`.

Geometrically `∫₀¹ (1 − t⁸)^{−1/2} dt = ½ ∫₀¹ (u(1 − u⁴))^{−1/2} du` is a period of Bolza's
own curve `y² = u⁵ − u`, and `σ` is the quotient by an involution with fixed point `k₂`.

**At Bolza's point.** With §8.26's reduction `θ₀₀(Ω) = ((√2 − i)/2)^{1/2}(1 + k₂ i) θ₃(√−2)²`
(`BolzaThetaNull.θv_zero_eq_Θ`) and Jacobi's `θ₃(√−2)² = 2K(k₂)/π` (`ThetaAGM`):

* **`θv_zero_chowla_selberg`**: `θ₀₀(Ω) = e^{πi/8} ((√2 − i)/2)^{1/2} Γ(1/8) Γ(3/8) / (2π)^{3/2}`.

The other nine theta constants are fixed multiples of `θ₀₀(Ω)` (§8.25, `vtab`), so Igusa's
`χ₁₀ = −2⁻¹⁴ ∏ θ_m²` is `i 2⁻¹⁶ θ₀₀(Ω)²⁰` (`thetaChi10_eq`), and

* **`thetaChi10_chowla_selberg`**: `χ₁₀(Ω) = −2⁻¹⁶ ((√2 − i)/2)¹⁰ (Γ(1/8) Γ(3/8))²⁰ / (2π)³⁰`.
-/

open Real MeasureTheory Set ProbabilityTheory

namespace TauTrack.S73.SingularK

/-! ## The singular modulus `k₂ = √2 − 1` -/

/-- The singular modulus `k₂ = √2 − 1 = tan(π/8)` of `√−2`. -/
noncomputable def k₂ : ℝ := √2 - 1

theorem sqrt_two_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem one_lt_sqrt_two : 1 < √2 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem k₂_pos : 0 < k₂ := by
  rw [k₂]
  linarith [one_lt_sqrt_two]

theorem k₂_lt_one : k₂ < 1 := by
  rw [k₂]
  nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]

theorem k₂_sq : k₂ ^ 2 = 1 - 2 * k₂ := by
  rw [k₂]
  linear_combination sqrt_two_sq

theorem k₂_sq_lt_one : k₂ ^ 2 < 1 := by
  nlinarith [k₂_pos, k₂_lt_one]

/-! ## The substitution -/

/-- `σ(t) = (t² − k₂)/(k₂ √(1 + t⁴))`. -/
noncomputable def σ (t : ℝ) : ℝ := (t ^ 2 - k₂) / (k₂ * √(1 + t ^ 4))

/-- `σ'(t) = 2t(r² − t⁴ + k₂t²)/(k₂ r³)` with `r = √(1 + t⁴)`; `r² − t⁴ = 1`. -/
noncomputable def σ' (t : ℝ) : ℝ :=
  2 * t * (√(1 + t ^ 4) ^ 2 - t ^ 4 + k₂ * t ^ 2) / (k₂ * √(1 + t ^ 4) ^ 3)

theorem r_pos (t : ℝ) : 0 < √(1 + t ^ 4) := Real.sqrt_pos.2 (by positivity)

theorem r_sq (t : ℝ) : √(1 + t ^ 4) ^ 2 = 1 + t ^ 4 := Real.sq_sqrt (by positivity)

theorem hasDerivAt_σ (t : ℝ) : HasDerivAt σ (σ' t) t := by
  have hr := r_pos t
  have hk := k₂_pos
  have hs : HasDerivAt (fun y : ℝ => √(1 + y ^ 4)) (4 * t ^ 3 / (2 * √(1 + t ^ 4))) t := by
    convert ((hasDerivAt_pow 4 t).const_add 1).sqrt (by positivity : (1 + t ^ 4) ≠ 0) using 1
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 - k₂) (2 * t) t := by
    convert (hasDerivAt_pow 2 t).sub_const k₂ using 1
    norm_num
  have h := h1.div (hs.const_mul k₂) (by positivity)
  refine h.congr_deriv ?_
  rw [σ']
  field_simp
  ring

theorem σ'_eq {t : ℝ} : σ' t = 2 * t * (1 + k₂ * t ^ 2) / (k₂ * √(1 + t ^ 4) ^ 3) := by
  rw [σ', r_sq]
  ring

theorem σ'_pos {t : ℝ} (ht : 0 < t) : 0 < σ' t := by
  have hk := k₂_pos
  have hr := r_pos t
  rw [σ'_eq]
  positivity

theorem σ_zero : σ 0 = -1 := by
  have hk := k₂_pos
  rw [σ]
  norm_num
  field_simp

theorem σ_one : σ 1 = 1 := by
  have hk := k₂_pos
  rw [σ, div_eq_one_iff_eq (by positivity), show (1 : ℝ) + 1 ^ 4 = 2 by norm_num, k₂]
  linear_combination -sqrt_two_sq

theorem continuous_σ : Continuous σ :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_σ t).continuousAt

theorem strictMonoOn_σ : StrictMonoOn σ (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_σ.continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_σ t).deriv]
  exact σ'_pos ht.1

theorem σ_image : σ '' Icc 0 1 = Icc (-1) 1 := by
  apply Subset.antisymm
  · have := strictMonoOn_σ.monotoneOn.mapsTo_Icc.image_subset
    rwa [σ_zero, σ_one] at this
  · have := intermediate_value_Icc zero_le_one continuous_σ.continuousOn
    rwa [σ_zero, σ_one] at this

/-! ## The pointwise identity -/

/-- The algebraic integrand of `K(k₂)`. -/
noncomputable def g (s : ℝ) : ℝ := ((1 - s ^ 2) * (1 - k₂ ^ 2 * s ^ 2)) ^ (-1 / 2 : ℝ)

/-- `(x²y)^{−1/2} = x⁻¹ y^{−1/2}` for `x > 0`, `y ≥ 0`. -/
theorem sq_mul_rpow_neg_half {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (x ^ 2 * y) ^ (-1 / 2 : ℝ) = x⁻¹ * y ^ (-1 / 2 : ℝ) := by
  rw [Real.mul_rpow (by positivity) hy, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    show ((2 : ℕ) : ℝ) * (-1 / 2) = -1 by norm_num, Real.rpow_neg_one]

/-- `(1 − σ²)(1 − k₂²σ²) = (2t/r²)² (1 − t⁴)`. -/
theorem σ_product (t : ℝ) :
    (1 - σ t ^ 2) * (1 - k₂ ^ 2 * σ t ^ 2) = (2 * t / √(1 + t ^ 4) ^ 2) ^ 2 * (1 - t ^ 4) := by
  have hk := k₂_pos
  have hr := r_pos t
  have hr2 := r_sq t
  have hu : σ t * k₂ * √(1 + t ^ 4) = t ^ 2 - k₂ := by
    rw [σ]
    field_simp
  have e1 : k₂ ^ 2 * √(1 + t ^ 4) ^ 2 - (t ^ 2 - k₂) ^ 2 = 2 * k₂ * t ^ 2 * (1 - t ^ 2) := by
    rw [hr2]
    linear_combination t ^ 4 * k₂_sq
  have e2 : √(1 + t ^ 4) ^ 2 - (t ^ 2 - k₂) ^ 2 = 2 * k₂ * (1 + t ^ 2) := by
    rw [hr2]
    linear_combination (-1 : ℝ) * k₂_sq
  have key : (1 - σ t ^ 2) * (1 - k₂ ^ 2 * σ t ^ 2) * (k₂ ^ 2 * √(1 + t ^ 4) ^ 4) =
      2 * k₂ * t ^ 2 * (1 - t ^ 2) * (2 * k₂ * (1 + t ^ 2)) := by
    rw [← e1, ← e2, ← hu]
    ring
  have hne : k₂ ^ 2 * √(1 + t ^ 4) ^ 4 ≠ 0 := by positivity
  apply mul_right_cancel₀ hne
  rw [key]
  field_simp
  ring

/-- **The pointwise identity**: `|σ'| g(σ) = k₂⁻¹ (1 + k₂t²)(1 − t⁸)^{−1/2}` on `(0, 1)`. -/
theorem abs_σ'_smul {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |σ' t| • g (σ t) = k₂⁻¹ * ((1 + k₂ * t ^ 2) * (1 - t ^ 8) ^ (-1 / 2 : ℝ)) := by
  unfold g
  have hk := k₂_pos
  have hr := r_pos t
  have hr2 := r_sq t
  have ht0 : 0 < t := ht.1
  have ht4 : 0 ≤ 1 - t ^ 4 := by
    have : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le ht.2.le
    linarith
  have h8 : 1 - t ^ 8 = √(1 + t ^ 4) ^ 2 * (1 - t ^ 4) := by
    rw [hr2]
    ring
  rw [smul_eq_mul, abs_of_pos (σ'_pos ht0), σ_product, sq_mul_rpow_neg_half (by positivity) ht4,
    h8, sq_mul_rpow_neg_half hr ht4, σ'_eq]
  field_simp

/-! ## `2K(k₂)` as two beta integrals -/

theorem integral_Icc_g : ∫ s in Icc (-1 : ℝ) 1, g s = 2 * TauCeti.Real.legendreK k₂ := by
  have hI : IntegrableOn g (Icc (-1) 1) :=
    TauCeti.Real.integrableOn_legendreF_algebraic_integrand k₂_sq_lt_one
  have hneg : IntervalIntegrable g volume (-1) 0 :=
    (hI.mono_set (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc le_rfl (by norm_num))
      ).intervalIntegrable
  have hpos : IntervalIntegrable g volume 0 1 :=
    (hI.mono_set (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by norm_num) le_rfl)
      ).intervalIntegrable
  have hsym : ∫ s in (-1 : ℝ)..0, g s = ∫ s in (0 : ℝ)..1, g s := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) g
    simp only [g, neg_sq, neg_zero] at this
    exact this.symm
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals hneg hpos, hsym,
    TauCeti.Real.legendreK_eq_integral_algebraic]
  simp only [g]
  ring

/-- **The substitution**: `2K(k₂) = k₂⁻¹ ∫₀¹ (1 + k₂t²)(1 − t⁸)^{−1/2} dt`. -/
theorem two_mul_legendreK_k₂ :
    2 * TauCeti.Real.legendreK k₂ =
      k₂⁻¹ * ∫ t in (0 : ℝ)..1, (1 + k₂ * t ^ 2) * (1 - t ^ 8) ^ (-1 / 2 : ℝ) := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun t _ => (hasDerivAt_σ t).hasDerivWithinAt) strictMonoOn_σ.injOn g
  rw [σ_image, integral_Icc_g, integral_Icc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => abs_σ'_smul ht),
    integral_const_mul] at h
  rw [h, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-! ## Euler's beta integrals after `u = t^p` -/

/-- `∫₀¹ t^{pc − 1} (1 − t^p)^{b − 1} dt = B(c, b)/p`. -/
theorem integral_rpow_mul_one_sub_rpow_pow {p c b : ℝ} (hp : 0 < p) (hc : 0 < c) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (p * c - 1) * (1 - t ^ p) ^ (b - 1) = beta c b / p := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t (ht : t ∈ Ioo (0 : ℝ) 1) =>
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn hp.ne').mono fun _ ht => ht.1.le)
    (fun u : ℝ => u ^ (c - 1) * (1 - u) ^ (b - 1))
  rw [Real.image_rpow_Ioo_zero_one hp] at h
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
      |p * t ^ (p - 1)| • ((t ^ p) ^ (c - 1) * (1 - t ^ p) ^ (b - 1)) =
        p * (t ^ (p * c - 1) * (1 - t ^ p) ^ (b - 1)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    rw [smul_eq_mul, abs_of_pos (by positivity), ← Real.rpow_mul ht0.le]
    have e : t ^ (p - 1) * t ^ (p * (c - 1)) = t ^ (p * c - 1) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    linear_combination (p * (1 - t ^ p) ^ (b - 1)) * e
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul] at h
  have hB := TauCeti.integral_rpow_mul_one_sub_rpow hc hb
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hB
  rw [hB] at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h]
  field_simp

theorem integral_one_sub_pow_eight :
    ∫ t in (0 : ℝ)..1, (1 - t ^ 8) ^ (-1 / 2 : ℝ) = beta (1 / 8) (1 / 2) / 8 := by
  have h := integral_rpow_mul_one_sub_rpow_pow (p := 8) (c := 1 / 8) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  norm_num

theorem integral_sq_mul_one_sub_pow_eight :
    ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - t ^ 8) ^ (-1 / 2 : ℝ) = beta (3 / 8) (1 / 2) / 8 := by
  have h := integral_rpow_mul_one_sub_rpow_pow (p := 8) (c := 3 / 8) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  norm_num

theorem intervalIntegrable_one_sub_pow_eight :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 8) ^ (-1 / 2 : ℝ)) volume 0 1 := by
  have h := TauCeti.intervalIntegrable_one_sub_rpow_rpow (p := 8) (b := 1 / 2)
    (by norm_num) (by norm_num)
  exact h.congr fun t _ => by norm_num

theorem two_mul_legendreK_k₂_beta :
    2 * TauCeti.Real.legendreK k₂ =
      k₂⁻¹ * (beta (1 / 8) (1 / 2) / 8 + k₂ * (beta (3 / 8) (1 / 2) / 8)) := by
  rw [two_mul_legendreK_k₂, ← integral_one_sub_pow_eight, ← integral_sq_mul_one_sub_pow_eight]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      intervalIntegrable_one_sub_pow_eight
      ((intervalIntegrable_one_sub_pow_eight.continuousOn_mul
        (continuous_pow 2).continuousOn).const_mul k₂)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-! ## Reflection -/

theorem sin_pi_div_eight_eq : sin (π / 8) = k₂ * cos (π / 8) := by
  rw [sin_pi_div_eight, cos_pi_div_eight, k₂]
  have h2 : (0 : ℝ) ≤ 2 + √2 := by positivity
  have hnn : 0 ≤ (√2 - 1) * √(2 + √2) := mul_nonneg (by linarith [one_lt_sqrt_two]) (by positivity)
  have hsq : ((√2 - 1) * √(2 + √2)) ^ 2 = 2 - √2 := by
    rw [mul_pow, Real.sq_sqrt h2]
    linear_combination √2 * sqrt_two_sq
  rw [← hsq, Real.sqrt_sq hnn]
  ring

theorem sin_three_pi_div_eight : sin (π * (3 / 8)) = cos (π / 8) := by
  rw [show π * (3 / 8) = π / 2 - π / 8 by ring, sin_pi_div_two_sub]

/-- **Singular value**: `K(√2 − 1) = Γ(1/8) Γ(3/8) / (16 sin(π/8) √π)`. -/
theorem legendreK_k₂ :
    TauCeti.Real.legendreK k₂ = Gamma (1 / 8) * Gamma (3 / 8) / (16 * sin (π / 8) * √π) := by
  have hK := two_mul_legendreK_k₂_beta
  have hk := k₂_pos
  have h1 := Real.Gamma_mul_Gamma_one_sub (1 / 8)
  have h3 := Real.Gamma_mul_Gamma_one_sub (3 / 8)
  rw [sin_three_pi_div_eight, show (1 : ℝ) - 3 / 8 = 5 / 8 by norm_num] at h3
  rw [show π * (1 / 8) = π / 8 by ring, show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at h1
  rw [beta, beta, Real.Gamma_one_half_eq, show (1 : ℝ) / 8 + 1 / 2 = 5 / 8 by norm_num,
    show (3 : ℝ) / 8 + 1 / 2 = 7 / 8 by norm_num] at hK
  have hS : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hC : 0 < cos (π / 8) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hG1 : 0 < Gamma (1 / 8) := Gamma_pos_of_pos (by norm_num)
  have hG3 : 0 < Gamma (3 / 8) := Gamma_pos_of_pos (by norm_num)
  rw [eq_div_iff hC.ne'] at h3
  rw [eq_div_iff hS.ne'] at h1
  have hG5 : Gamma (5 / 8) = π / (cos (π / 8) * Gamma (3 / 8)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h3
  have hG7 : Gamma (7 / 8) = π / (sin (π / 8) * Gamma (1 / 8)) := by
    rw [eq_div_iff (by positivity)]
    linear_combination h1
  rw [hG5, hG7] at hK
  have hπ : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hsπ : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hCS : (cos (π / 8) + k₂ * sin (π / 8)) * sin (π / 8) = k₂ := by
    have hpy := sin_sq_add_cos_sq (π / 8)
    rw [sin_pi_div_eight_eq] at hpy ⊢
    linear_combination k₂ * hpy
  have hK2 : 16 * TauCeti.Real.legendreK k₂ * k₂ * π =
      Gamma (1 / 8) * √π * Gamma (3 / 8) * (cos (π / 8) + k₂ * sin (π / 8)) := by
    field_simp at hK
    linear_combination hK
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show k₂ * √π ≠ 0 by positivity)
  linear_combination sin (π / 8) * hK2 + 16 * TauCeti.Real.legendreK k₂ * k₂ * sin (π / 8) * hπ +
    Gamma (1 / 8) * Gamma (3 / 8) * √π * hCS

/-! ## `θ₀₀` at Bolza's point -/

theorem sin_pi_div_eight_pos : 0 < sin (π / 8) :=
  sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])

theorem cos_pi_div_eight_pos : 0 < cos (π / 8) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

theorem two_pi_rpow_three_halves : (2 * π) ^ (3 / 2 : ℝ) = 2 * √2 * π * √π := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  ring

/-- `8 sin(π/8) cos(π/8) = 4 sin(π/4) = 2√2`. -/
theorem eight_sin_mul_cos : 8 * sin (π / 8) * cos (π / 8) = 2 * √2 := by
  have h := Real.sin_two_mul (π / 8)
  rw [show 2 * (π / 8) = π / 4 by ring, sin_pi_div_four] at h
  linear_combination -4 * h

/-- **`θ₀₀(Ω)` by Gamma values**: `θ[00;00](Ω) = ((√2 − i)/2)^{1/2} (1 + (√2 − 1)i)
Γ(1/8)Γ(3/8)/(8 sin(π/8) π √π)`. -/
theorem θv_zero_gamma :
    BolzaThetaRatio.θv 0 = ((Real.sqrt 2 - Complex.I) / 2) ^ (1 / 2 : ℂ) *
      (1 + (Real.sqrt 2 - 1) * Complex.I) *
      ((Gamma (1 / 8) * Gamma (3 / 8) / (8 * sin (π / 8) * π * √π) : ℝ) : ℂ) := by
  have hK : TauCeti.Real.legendreK (√2 - 1) =
      Gamma (1 / 8) * Gamma (3 / 8) / (16 * sin (π / 8) * √π) := legendreK_k₂
  rw [BolzaThetaNull.θv_zero_eq_Θ, ThetaAGM.Θ_ω_sq_eq_legendreK, hK]
  congr 1
  push_cast
  ring

/-- **Chowla–Selberg at Bolza's point**:
`θ[00;00](Ω) = e^{πi/8} ((√2 − i)/2)^{1/2} Γ(1/8) Γ(3/8) / (2π)^{3/2}`. -/
theorem θv_zero_chowla_selberg :
    BolzaThetaRatio.θv 0 = Complex.exp (((π / 8 : ℝ) : ℂ) * Complex.I) *
      ((Real.sqrt 2 - Complex.I) / 2) ^ (1 / 2 : ℂ) *
      ((Gamma (1 / 8) * Gamma (3 / 8) / (2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [θv_zero_gamma, two_pi_rpow_three_halves, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  have hS := sin_pi_div_eight_pos
  have hC := cos_pi_div_eight_pos
  have hk := k₂_pos
  have hπ := pi_pos
  have hsπ : 0 < √π := Real.sqrt_pos.2 pi_pos
  set R₁ : ℝ := Gamma (1 / 8) * Gamma (3 / 8) / (8 * sin (π / 8) * π * √π) with hR₁
  set R₂ : ℝ := Gamma (1 / 8) * Gamma (3 / 8) / (2 * √2 * π * √π) with hR₂
  have e₁ : R₁ = cos (π / 8) * R₂ := by
    rw [hR₁, hR₂, ← eight_sin_mul_cos]
    field_simp
  have e₂ : k₂ * R₁ = sin (π / 8) * R₂ := by
    rw [hR₁, hR₂, ← eight_sin_mul_cos, sin_pi_div_eight_eq]
    field_simp
  have c₁ : (R₁ : ℂ) = (cos (π / 8) : ℂ) * (R₂ : ℂ) := by
    rw [← Complex.ofReal_mul, e₁]
  have c₂ : ((Real.sqrt 2 : ℂ) - 1) * (R₁ : ℂ) = (sin (π / 8) : ℂ) * (R₂ : ℂ) := by
    rw [← Complex.ofReal_mul, ← e₂, Complex.ofReal_mul, k₂]
    push_cast
    ring
  linear_combination ((Real.sqrt 2 - Complex.I) / 2) ^ (1 / 2 : ℂ) * c₁ +
    ((Real.sqrt 2 - Complex.I) / 2) ^ (1 / 2 : ℂ) * Complex.I * c₂

/-! ## Igusa's `χ₁₀` at `Ω` -/

/-- The ten theta constants at `Ω` as multiples of `θ₀₀(Ω)` (§8.25). -/
noncomputable def vtab : Fin 10 → ℂ :=
  ![1, 1, 1, BolzaThetaValues.κ, BolzaThetaValues.ζ8 * BolzaThetaValues.κ, 1,
    BolzaThetaValues.ζ8 * BolzaThetaValues.κ, 1, BolzaThetaValues.ζ8,
    Complex.I * BolzaThetaValues.κ]

theorem θv_eq_vtab (i : Fin 10) : BolzaThetaRatio.θv i = vtab i * BolzaThetaRatio.θv 0 := by
  obtain ⟨t1, t2, t5, t7, t8, t4, t6, t9, -⟩ := BolzaThetaValues.θv_values
  have t3 := BolzaThetaValues.θv_three
  fin_cases i <;> simp [vtab, t1, t2, t3, t4, t5, t6, t7, t8, t9] <;> ring

theorem θv_sq_eq_vtab (i : Fin 10) :
    BolzaThetaRatio.θv i ^ 2 = vtab i ^ 2 * BolzaThetaRatio.θv 0 ^ 2 := by
  rw [θv_eq_vtab i, mul_pow]

/-- `∏ (θ_m/θ₀₀)² = κ⁸ ζ₈⁶ i² = −i/4`. -/
theorem prod_vtab_sq : ∏ i : Fin 10, vtab i ^ 2 = -(Complex.I / 4) := by
  have hk : BolzaThetaValues.κ ^ 2 = (1 - Complex.I) / 2 := by
    linear_combination BolzaThetaValues.κ_sq / 2
  have hz := BolzaThetaValues.ζ8_sq
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, vtab, Matrix.cons_val_zero,
    Matrix.cons_val_succ]
  set k := BolzaThetaValues.κ
  set z := BolzaThetaValues.ζ8
  set i := Complex.I
  linear_combination (-i ^ 2 * z ^ 6 * (i - 2 * k ^ 2 - 1) * (i ^ 2 - 2 * i + 4 * k ^ 4 + 1) / 8) *
      hk + (i ^ 2 * (i - 1) ^ 4 * (i ^ 2 + i * z ^ 2 + z ^ 4) / 16) * hz +
    (i * (i ^ 2 - 2 * i + 2) * (i ^ 4 - 2 * i ^ 3 - i ^ 2 + 2 * i + 2) / 16) * Complex.I_sq

/-- **`χ₁₀(Ω) = i 2⁻¹⁶ θ₀₀(Ω)²⁰`** (Igusa's theta form `χ₁₀ = −2⁻¹⁴ ∏ θ_m²`). -/
theorem thetaChi10_eq :
    -(1 / 2 ^ 14 : ℂ) * ∏ i : Fin 10, BolzaThetaRatio.θv i ^ 2 =
      Complex.I / 2 ^ 16 * BolzaThetaRatio.θv 0 ^ 20 := by
  rw [Finset.prod_congr rfl (fun i _ => θv_sq_eq_vtab i), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, prod_vtab_sq]
  ring

/-- **`χ₁₀` at Bolza's point**:
`χ₁₀(Ω) = −2⁻¹⁶ ((√2 − i)/2)¹⁰ (Γ(1/8) Γ(3/8))²⁰ / (2π)³⁰`. -/
theorem thetaChi10_chowla_selberg :
    -(1 / 2 ^ 14 : ℂ) * ∏ i : Fin 10, BolzaThetaRatio.θv i ^ 2 =
      -(1 / 2 ^ 16) * ((Real.sqrt 2 - Complex.I) / 2) ^ 10 *
        ((Gamma (1 / 8) * Gamma (3 / 8) / (2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ^ 20 := by
  rw [thetaChi10_eq, θv_zero_chowla_selberg, mul_pow, mul_pow]
  have he : Complex.exp (((π / 8 : ℝ) : ℂ) * Complex.I) ^ 20 = Complex.I := by
    rw [← Complex.exp_natCast_mul, show ((20 : ℕ) : ℂ) * (((π / 8 : ℝ) : ℂ) * Complex.I) =
      π / 2 * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add,
      BolzaThetaValues.cexp_half_pi_I, Complex.exp_two_pi_mul_I, mul_one]
  have hs : (((Real.sqrt 2 - Complex.I) / 2) ^ (1 / 2 : ℂ)) ^ 20 =
      ((Real.sqrt 2 - Complex.I) / 2) ^ 10 := by
    rw [← Complex.cpow_nat_mul, show ((20 : ℕ) : ℂ) * (1 / 2) = ((10 : ℕ) : ℂ) by
      push_cast; norm_num, Complex.cpow_natCast]
  rw [he, hs]
  set W := ((Real.sqrt 2 - Complex.I) / 2) ^ 10
  set R : ℂ := ((Gamma (1 / 8) * Gamma (3 / 8) / (2 * π) ^ (3 / 2 : ℝ) : ℝ) : ℂ)
  linear_combination W * R ^ 20 / 2 ^ 16 * Complex.I_sq

end TauTrack.S73.SingularK
