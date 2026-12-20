module

public import TauTrack.ShimuraKohnen.PoincareTheta

/-!
# Round 14, steps (p5)–(p6): `⟨P₄, H⟩` and the value of `β`

**Pairs with the laws of a plus form.** `PlusLaws Y₀ Y₁` (the `S`- and `T`-laws of `(h₀, h₁)` in
weight `19/2`); `PlusLaws.jLaw` (`Ψ_Y` is a Jacobi form), `PlusLaws.nY_smul` (`(|Y₀|² + |Y₁|²)
v^{19/2}` is `SL₂(ℤ)`-invariant), `PlusLaws.exists_bound` (bounded once continuous and `O(1)` at
`i∞`, Mathlib's `ModularGroup.exists_bound_of_invariant_of_isBigO`). `PlusPair` packages the laws,
continuity of `Y₀` and the bound; `PlusPair.ofPlus H` for a plus cusp form.

**The `SL₂(ℤ)` unfolding.** `hasSum_uF` (the pair sum of `F_Y = (v^{19/2}/2) e(τ) Ȳ₀` is
`W_Y = (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁)`), `tsum_uF` (each `Γ∞`-coset twice,
`tsum_cosetOfPair_complex`), `exists_norm_uF_le` (`|F_Y| ≤ K v² e^{−πv}`),
**`integral_strip_uF_eq_fdo`** (`integral_strip_eq_fdo_tsum`).

**The strip integral.** If `∫₀¹ Y₀(x + iy) e(−x) dx = c e^{−2πy}`, then
`integral_strip_uF`: `∫_{strip} F_Y = c̄ κ/2`, and **`integral_fdo_uW`**:
`∫_{𝒟ᵒ} (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁) dμ = κ c̄`, `κ = Γ(17/2)/(4π)^{17/2}` (`kappaJ`).
`integral_hMu0_fourier` gives `c = c_H(4)` for `Y = H`.

**The value of `β`.** `plusInner_pjPlus`: `⟨P₄, H⟩ = 2·4^{−19/2} κ c̄_H(4)`;
`plusInner_self`; **`pjPlus_eq_betaJ`**: `P₄ = βh` with `β = −4κ/(4^{19/2}⟨h, h⟩)`
(`exists_pjPlus_eq_smul_hTen`, `c_h(4) = −2` from `hTen_coeff_four`), `betaJ_neg` (`β < 0`, so
`β ≠ 0`), `pjPlus_coeff_four` (`c_{P₄}(4) = −2β`).

No named inputs. No novelty is claimed.

**Links reached.** Petersson's coefficient formula for Poincaré series (`⟨P_m, g⟩` is
`Γ(k − 1)/(4πm)^{k−1}` times `c̄_g(m)`, here in weight `19/2`, `m = 4`, in the normalisation of
`plusPet`) `[memory]`; with `dim S⁺_{19/2} = 1` it fixes `P₄ = βh` with `β` explicit.

Sources: Petersson (1932) `[memory]`; Kohnen, *Fourier coefficients of modular forms of
half-integral weight*, Math. Ann. 271 (1985), §§1–2 `[memory]`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate Interval MatrixGroups UpperHalfPlane

namespace TauTrack.ShimuraKohnen

open TauTrack.RankinSelberg (Pairs pairLift strip GammaInf cosetOfPair measurableSet_strip pt
  im_pt coe_pt)
open TauTrack.Siegel (jmob jden JLaw jLaw_of_S_T csqrt_sq')
open TauTrack.Siegel.PlusSpace

theorem coe_smul_eq_jmob (g : SL(2, ℤ)) (z : ℍ) : ((g • z : ℍ) : ℂ) = jmob g z := by
  simp [jmob, jden, UpperHalfPlane.coe_specialLinearGroup_apply]

/-- The weight `v^{19/2}/2 = v^{10}/(2√v)`. -/
noncomputable def wv (v : ℝ) : ℝ := v ^ 10 / (2 * Real.sqrt v)

theorem wv_eq {v : ℝ} (hv : 0 < v) : wv v = v ^ ((19 : ℝ) / 2) / 2 := by
  rw [wv, Real.sqrt_eq_rpow, show (19 : ℝ) / 2 = ((10 : ℕ) : ℝ) - 1 / 2 by norm_num,
    Real.rpow_sub hv, Real.rpow_natCast]
  field_simp

theorem wv_nonneg (v : ℝ) : 0 ≤ wv v := by
  unfold wv
  rcases le_or_gt v 0 with h | h
  · have : Real.sqrt v = 0 := Real.sqrt_eq_zero'.mpr h
    simp [this]
  · positivity


/-! ## Pairs of components with the laws of `(h₀, h₁)` -/

/-- The laws of the components `(h₀, h₁)` of a plus form of weight `19/2` under `S` and `T`
(`PlusCuspForm.hMu0_S`, `hMu1_S`, `hMu0_T`, `hMu1_T`). -/
structure PlusLaws (Y0 Y1 : ℂ → ℂ) : Prop where
  S0 : ∀ τ : ℂ, 0 < τ.im →
    Y0 (-1 / τ) = Complex.sqrt τ ^ (19 : ℤ) * ((1 + I) / 2) * (Y0 τ + Y1 τ)
  S1 : ∀ τ : ℂ, 0 < τ.im →
    Y1 (-1 / τ) = Complex.sqrt τ ^ (19 : ℤ) * ((1 + I) / 2) * (Y0 τ - Y1 τ)
  T0 : ∀ τ : ℂ, Y0 (τ + 1) = Y0 τ
  T1 : ∀ τ : ℂ, Y1 (τ + 1) = -I * Y1 τ

section Laws

variable {Y0 Y1 : ℂ → ℂ}

theorem PlusLaws.psiY_S (h : PlusLaws Y0 Y1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    psiY Y0 Y1 (-1 / τ) (z / τ) =
      τ ^ (10 : ℤ) * cexp (2 * π * I * ((1 : ℤ) : ℂ) * (z ^ 2 / τ)) * psiY Y0 Y1 τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hs0 : Complex.sqrt τ ≠ 0 := fun h ↦ hτ0 (by rw [← csqrt_sq' hτ0, h]; ring)
  have hbr := cpow_half_mul_one_add_I hτ
  have hpow : Complex.sqrt τ ^ (19 : ℤ) * Complex.sqrt τ = τ ^ (10 : ℤ) := by
    rw [← zpow_add_one₀ hs0, show (19 : ℤ) + 1 = 2 * 10 by norm_num, zpow_mul, zpow_two,
      ← sq, csqrt_sq' hτ0]
  unfold psiY
  rw [thZ_zero, thZ_one, h.S0 τ hτ, h.S1 τ hτ, thetaMu0_S hτ, thetaMu1_S hτ, Int.cast_one,
    mul_one]
  linear_combination (Complex.sqrt τ ^ (19 : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) *
      (Y0 τ * thetaMu0 τ z + Y1 τ * thetaMu1 τ z)) * hbr +
    (cexp (2 * π * I * (z ^ 2 / τ)) * (Y0 τ * thetaMu0 τ z + Y1 τ * thetaMu1 τ z)) * hpow

theorem PlusLaws.psiY_T (h : PlusLaws Y0 Y1) (τ z : ℂ) : psiY Y0 Y1 (τ + 1) z = psiY Y0 Y1 τ z := by
  unfold psiY
  rw [thZ_zero, thZ_one, h.T0, h.T1, thetaMu0_T, thetaMu1_T]
  linear_combination (-(Y1 τ * thetaMu1 τ z)) * I_sq

/-- **`Ψ_Y` is a Jacobi form of weight `10`, index `1`** for every pair with the laws. -/
theorem PlusLaws.jLaw (h : PlusLaws Y0 Y1) (g : SL(2, ℤ)) : JLaw 10 1 (psiY Y0 Y1) g :=
  jLaw_of_S_T (fun _ hτ z ↦ h.psiY_S hτ z) (fun τ _ z ↦ h.psiY_T τ z) g

theorem psiY_elliptic (Y0 Y1 : ℂ → ℂ) (l n : ℤ) (τ z : ℂ) :
    psiY Y0 Y1 τ (z + l * τ + n) =
      cexp (-(2 * π * I * (l ^ 2 * τ + 2 * l * z))) * psiY Y0 Y1 τ z := by
  unfold psiY
  rw [thZ_zero, thZ_one, thetaMu0_elliptic, thetaMu1_elliptic]
  ring

theorem continuous_psiY (Y0 Y1 : ℂ → ℂ) {τ : ℂ} (hτ : 0 < τ.im) : Continuous (psiY Y0 Y1 τ) :=
  (continuous_const.mul (continuous_thZ 0 hτ)).add (continuous_const.mul (continuous_thZ 1 hτ))

/-- The Petersson density `(|Y₀|² + |Y₁|²) v^{19/2}`. -/
noncomputable def nY (Y0 Y1 : ℂ → ℂ) (τ : ℍ) : ℝ :=
  (‖Y0 τ‖ ^ 2 + ‖Y1 τ‖ ^ 2) * τ.im ^ ((19 : ℝ) / 2)

theorem nY_nonneg (Y0 Y1 : ℂ → ℂ) (τ : ℍ) : 0 ≤ nY Y0 Y1 τ := by
  have := τ.im_pos
  unfold nY
  positivity

theorem PlusLaws.nY_T (h : PlusLaws Y0 Y1) (τ : ℍ) :
    nY Y0 Y1 (ModularGroup.T • τ) = nY Y0 Y1 τ := by
  unfold nY
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im, UpperHalfPlane.coe_vadd]
  push_cast
  rw [add_comm (1 : ℂ), h.T0, h.T1, norm_mul, norm_neg, norm_I, one_mul]

theorem PlusLaws.nY_S (h : PlusLaws Y0 Y1) (τ : ℍ) :
    nY Y0 Y1 (ModularGroup.S • τ) = nY Y0 Y1 τ := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have hτ0 : (τ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hτ
  set N := ‖(τ : ℂ)‖ with hN
  have hNpos : 0 < N := norm_pos_iff.mpr hτ0
  have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  have hi : (ModularGroup.S • τ).im = τ.im / N ^ 2 := by
    rw [← UpperHalfPlane.coe_im, hc, hN, ← Complex.normSq_eq_norm_sq, neg_div, one_div, neg_im,
      inv_im, neg_div, neg_neg, UpperHalfPlane.coe_im]
  have hs : ‖Complex.sqrt τ‖ ^ 2 = N := by rw [← norm_pow, Complex.sq_sqrt]
  have hz : ‖Complex.sqrt τ ^ (19 : ℤ)‖ ^ 2 = N ^ (19 : ℤ) := by
    rw [norm_zpow, sq, ← mul_zpow, ← sq, hs]
  have hI : ‖(1 + I) / 2‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have hr : (τ.im / N ^ 2) ^ ((19 : ℝ) / 2) = τ.im ^ ((19 : ℝ) / 2) / N ^ (19 : ℤ) := by
    rw [Real.div_rpow τ.im_pos.le (sq_nonneg N), ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show ((2 : ℕ) : ℝ) * ((19 : ℝ) / 2) = (((19 : ℤ)) : ℝ) by norm_num, Real.rpow_intCast]
  have hNn : 0 < N ^ (19 : ℤ) := zpow_pos hNpos _
  have hpar : ‖Y0 τ + Y1 τ‖ ^ 2 + ‖Y0 τ - Y1 τ‖ ^ 2 = 2 * (‖Y0 τ‖ ^ 2 + ‖Y1 τ‖ ^ 2) := by
    rw [sq, sq, sq, sq]; linarith [parallelogram_law_with_norm ℝ (Y0 τ) (Y1 τ)]
  unfold nY
  rw [hc, hi, h.S0 _ hτ, h.S1 _ hτ, hr, norm_mul, norm_mul, norm_mul, norm_mul,
    mul_pow, mul_pow, mul_pow, mul_pow, hz, hI]
  field_simp
  linear_combination hpar

/-- **`SL₂(ℤ)`-invariance** of `(|Y₀|² + |Y₁|²) v^{19/2}`. -/
theorem PlusLaws.nY_smul (h : PlusLaws Y0 Y1) (g : SL(2, ℤ)) (τ : ℍ) :
    nY Y0 Y1 (g • τ) = nY Y0 Y1 τ := by
  have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤
      invariantSubgroup (nY Y0 Y1) := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact h.nY_S
    · exact h.nY_T
  rw [SpecialLinearGroup.SL2Z_generators] at hle
  exact hle (Subgroup.mem_top g) τ

/-- **Bounded on `ℍ`** once continuous and `O(1)` at `i∞`. -/
theorem PlusLaws.exists_bound (h : PlusLaws Y0 Y1) (hc : Continuous (nY Y0 Y1))
    (hO : nY Y0 Y1 =O[UpperHalfPlane.atImInfty] fun τ ↦ τ.im ^ (0 : ℝ)) :
    ∃ P, ∀ τ : ℍ, nY Y0 Y1 τ ≤ P := by
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_of_invariant_of_isBigO hc le_rfl hO h.nY_smul
  refine ⟨C, fun τ ↦ ?_⟩
  have := hC τ
  rwa [Real.rpow_zero, mul_one, Real.norm_of_nonneg (nY_nonneg _ _ τ)] at this

end Laws

/-- A pair `(Y₀, Y₁)` with the laws of `(h₀, h₁)`, `Y₀` continuous on `ℍ`, and
`(|Y₀|² + |Y₁|²) v^{19/2}` bounded. -/
structure PlusPair where
  Y0 : ℂ → ℂ
  Y1 : ℂ → ℂ
  laws : PlusLaws Y0 Y1
  cont0 : Continuous fun τ : ℍ ↦ Y0 τ
  bdd : ∃ P, ∀ τ : ℍ, nY Y0 Y1 τ ≤ P

theorem plusLaws_ofPlus (H : PlusCuspForm (((9 : ℕ) : ℤ) + 1)) : PlusLaws H.hMu0 H.hMu1 where
  S0 τ hτ := by
    have h := H.hMu0_S even_nine_add_one hτ
    rwa [show (2 * (((9 : ℕ) : ℤ) + 1) - 1) = (19 : ℤ) by norm_num] at h
  S1 τ hτ := by
    have h := H.hMu1_S even_nine_add_one hτ
    rwa [show (2 * (((9 : ℕ) : ℤ) + 1) - 1) = (19 : ℤ) by norm_num] at h
  T0 := H.hMu0_T
  T1 := H.hMu1_T

/-- The components of a plus cusp form of weight `19/2` as a `PlusPair`. -/
noncomputable def PlusPair.ofPlus (H : PlusCuspForm (((9 : ℕ) : ℤ) + 1)) : PlusPair where
  Y0 := H.hMu0
  Y1 := H.hMu1
  laws := plusLaws_ofPlus H
  cont0 := continuous_hMu0 H
  bdd := by
    obtain ⟨P, hP⟩ := exists_bound_petNorm H even_nine_add_one
    refine ⟨P, fun τ ↦ ?_⟩
    have h := hP τ
    unfold petNorm at h
    rwa [show ((((9 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - 1 / 2 = (19 : ℝ) / 2 by push_cast; norm_num] at h

variable (Y : PlusPair)

/-- The unfolded function `F_Y(τ) = (v^{19/2}/2) e(τ) \overline{Y₀(τ)}`. -/
noncomputable def uF (τ : ℍ) : ℂ := (wv τ.im : ℂ) * (cexp (2 * π * I * τ) * conj (Y.Y0 τ))

/-- The Petersson density `W_Y(τ) = (v^{19/2}/2)(P₀ Ȳ₀ + P₁ Ȳ₁)(τ)` of `P₄` against `Y`. -/
noncomputable def uW (τ : ℍ) : ℂ :=
  (wv τ.im : ℂ) * (pjPlus.hMu0 τ * conj (Y.Y0 τ) + pjPlus.hMu1 τ * conj (Y.Y1 τ))

theorem PlusPair.Y0_add_int (τ : ℂ) (n : ℤ) : Y.Y0 (τ + n) = Y.Y0 τ := by
  have hP : Function.Periodic Y.Y0 1 := Y.laws.T0
  simpa using hP.int_mul n τ

theorem uF_vadd (n : ℤ) (z : ℍ) : uF Y ((n : ℝ) +ᵥ z) = uF Y z := by
  have hc : (((n : ℝ) +ᵥ z : ℍ) : ℂ) = z + n := by
    rw [UpperHalfPlane.coe_vadd]; push_cast; ring
  have him : ((n : ℝ) +ᵥ z : ℍ).im = z.im := by
    rw [← UpperHalfPlane.coe_im, hc]; simp
  unfold uF
  rw [him, hc, Y.Y0_add_int, mul_add, Complex.exp_add,
    show 2 * π * I * (n : ℂ) = n * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The pair sum of `F_Y` is `W_Y`** (the fibre unfolding of `PoincareTheta`). -/
theorem hasSum_uF (z : ℍ) : HasSum (fun v : Pairs ↦ uF Y (pairLift v • z)) (uW Y z) := by
  have h := hasSum_pj_components Y.laws.jLaw (psiY_elliptic Y.Y0 Y.Y1)
    (fun _ hτ ↦ continuous_psiY Y.Y0 Y.Y1 hτ) z.im_pos
  convert h using 2 with v
  · unfold uF wv
    rw [← UpperHalfPlane.coe_im, coe_smul_eq_jmob]
  · rfl

/-- **Over the cosets of `Γ∞`**: `Σ_{q ∈ PSL₂(ℤ)/Γ∞} F_Y(q⁻¹ z) = W_Y(z)/2`. -/
theorem tsum_uF (z : ℍ) :
    ∑' q : PSL(2, ℤ) ⧸ GammaInf, uF Y ((q.out : PSL(2, ℤ))⁻¹ • z) = uW Y z / 2 := by
  have h := hasSum_uF Y z
  have hs : Summable fun v : Pairs ↦ uF Y (((cosetOfPair v).out : PSL(2, ℤ))⁻¹ • z) := by
    simp only [out_inv_smul_cosetOfPair (uF_vadd Y)]
    exact h.summable
  have e := tsum_cosetOfPair_complex (fun q ↦ uF Y ((q.out : PSL(2, ℤ))⁻¹ • z)) hs
  simp only [out_inv_smul_cosetOfPair (uF_vadd Y)] at e
  rw [h.tsum_eq] at e
  rw [e]
  ring

theorem continuous_uF : Continuous (uF Y) := by
  have h0 := Y.cont0
  have hi := UpperHalfPlane.continuous_im
  have hc := UpperHalfPlane.continuous_coe
  have hw : Continuous fun τ : ℍ ↦ wv τ.im := by
    unfold wv
    exact (hi.pow 10).div (continuous_const.mul (Real.continuous_sqrt.comp hi)) fun τ ↦
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr τ.im_pos).ne'
  unfold uF
  fun_prop

/-! ## Domination on the strip -/

theorem rpow_eleven_half_le {v : ℝ} (hv : 0 < v) : v ^ ((11 : ℝ) / 2) ≤ 1 + v ^ 6 := by
  rcases le_or_gt v 1 with h | h
  · have h1 := Real.rpow_le_one hv.le h (by norm_num : (0 : ℝ) ≤ 11 / 2)
    have : 0 ≤ v ^ 6 := by positivity
    linarith
  · have h1 : v ^ ((11 : ℝ) / 2) ≤ v ^ ((6 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
    rw [Real.rpow_natCast] at h1
    linarith

theorem re_two_pi_I_mul (τ : ℂ) : (2 * π * I * τ).re = -(2 * π * τ.im) := by
  simp [Complex.mul_re, Complex.mul_im]

/-- **`F_Y` is dominated by `K v² e^{−πv}`** (the bound `|Y₀|² v^{19/2} ≤ P` with
`v^{11/2} e^{−2πv} ≤ 1 + 6!/(2π)⁶`). -/
theorem exists_norm_uF_le : ∃ K, 0 ≤ K ∧ ∀ τ : ℍ,
    ‖uF Y τ‖ ≤ K * (τ.im ^ 2 * Real.exp (-(π * τ.im))) := by
  obtain ⟨P, hP⟩ := Y.bdd
  have hP0 : 0 ≤ P := (nY_nonneg _ _ UpperHalfPlane.I).trans (hP _)
  set B : ℝ := 1 + (6 : ℕ).factorial / (2 * π) ^ 6 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨Real.sqrt (P * B / 4), Real.sqrt_nonneg _, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set s := v ^ ((19 : ℝ) / 2) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hv.le _
  have hp := hP τ
  unfold nY at hp
  have h2 : ‖Y.Y0 τ‖ ^ 2 * s ≤ P := by
    have : 0 ≤ ‖Y.Y1 τ‖ ^ 2 * s := by positivity
    nlinarith
  set E := Real.exp (-(2 * π * v)) with hEdef
  set e := Real.exp (-(π * v)) with hedef
  set N := ‖Y.Y0 τ‖ with hN
  have hnorm : ‖uF Y τ‖ = s / 2 * E * N := by
    unfold uF
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wv_nonneg _), wv_eq hv,
      Complex.norm_conj, Complex.norm_exp, re_two_pi_I_mul, UpperHalfPlane.coe_im]
    rw [hs, hEdef, hN, hvdef]
    ring
  have hsplit : s = v ^ 4 * v ^ ((11 : ℝ) / 2) := by
    rw [hs, show (19 : ℝ) / 2 = ((4 : ℕ) : ℝ) + 11 / 2 by norm_num, Real.rpow_add hv,
      Real.rpow_natCast]
  have hE2 : E ^ 2 = E * e ^ 2 := by
    rw [hEdef, hedef, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have h6 : v ^ 6 * E ≤ (6 : ℕ).factorial / (2 * π) ^ 6 :=
    pow_mul_exp_neg_le 6 (by positivity) hv.le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hcore : (1 + v ^ 6) * E ≤ B := by rw [add_mul, one_mul]; linarith
  have hr := rpow_eleven_half_le hv
  have hsE : s * E ^ 2 ≤ v ^ 4 * B * e ^ 2 := by
    rw [hsplit, hE2]
    calc v ^ 4 * v ^ ((11 : ℝ) / 2) * (E * e ^ 2)
        ≤ v ^ 4 * (1 + v ^ 6) * (E * e ^ 2) := by gcongr
      _ = v ^ 4 * ((1 + v ^ 6) * E) * e ^ 2 := by ring
      _ ≤ v ^ 4 * B * e ^ 2 := by gcongr
  have hsq : ‖uF Y τ‖ ^ 2 ≤ (Real.sqrt (P * B / 4) * (v ^ 2 * e)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm]
    have hsE0 : 0 ≤ s * E ^ 2 := by positivity
    calc (s / 2 * E * N) ^ 2 = (N ^ 2 * s) * (s * E ^ 2) / 4 := by ring
      _ ≤ P * (v ^ 4 * B * e ^ 2) / 4 := by gcongr
      _ = P * B / 4 * (v ^ 2 * e) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

theorem lintegral_strip_uF_ne_top : ∫⁻ τ in strip, ‖uF Y τ‖ₑ ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_uF_le Y
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 Real.pi_pos)
    (lintegral_mono fun τ ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK τ)

theorem integrableOn_uF : IntegrableOn (uF Y) strip :=
  ⟨(continuous_uF Y).measurable.aestronglyMeasurable,
    lt_top_iff_ne_top.mpr (lintegral_strip_uF_ne_top Y)⟩

/-- **The `SL₂(ℤ)` unfolding**: `∫_{strip} F_Y dμ = ∫_{𝒟ᵒ} W_Y/2 dμ`. -/
theorem integral_strip_uF_eq_fdo :
    ∫ τ in strip, uF Y τ = ∫ τ in ModularGroup.fdo, uW Y τ / 2 := by
  rw [integral_strip_eq_fdo_tsum (continuous_uF Y).measurable (uF_vadd Y)
    (lintegral_strip_uF_ne_top Y)]
  exact setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ tsum_uF Y z

/-! ## The strip integral -/

/-- **The `e(τ)`-coefficient of `H₀` along a horizontal line**:
`∫₀¹ H₀(x + iy) e^{−2πix} dx = c_H(4) e^{−2πy}`. -/
theorem integral_hMu0_fourier (H : PlusCuspForm (((9 : ℕ) : ℤ) + 1)) {y : ℝ} (hy : 0 < y) :
    ∫ x in (0 : ℝ)..1, H.hMu0 (x + y * I) * cexp (-(2 * π * I * x)) =
      H.coeff 4 * Real.exp (-(2 * π * y)) := by
  have hτ : ∀ x : ℝ, 0 < ((x : ℂ) + y * I).im := fun x ↦ by simpa using hy
  have hF : ∀ (M : ℤ) (x : ℝ), H.coeff (4 * M) * cexp (2 * π * I * (M * ((x : ℂ) + y * I))) *
      cexp (-(2 * π * I * x)) = (H.coeff (4 * M) * cexp (2 * π * I * (M * (y * I)))) *
        cexp (2 * π * I * ((M - 1 : ℤ) : ℂ) * x) := by
    intro M x
    rw [mul_assoc (H.coeff (4 * M)), ← Complex.exp_add, mul_assoc (H.coeff (4 * M)),
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hval : ∀ M : ℤ, ∫ x in (0 : ℝ)..1, H.coeff (4 * M) *
      cexp (2 * π * I * (M * ((x : ℂ) + y * I))) * cexp (-(2 * π * I * x)) =
      H.coeff (4 * M) * cexp (2 * π * I * (M * (y * I))) * (if M - 1 = 0 then 1 else 0) := by
    intro M
    simp_rw [hF M]
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
  have hsum : Summable fun M : ℤ ↦ ‖H.coeff (4 * M)‖ * Real.exp (-(2 * π * M * y)) := by
    have h := H.qsummable (y / 4) (by positivity)
    have hi : Function.Injective (fun M : ℤ ↦ 4 * M) := fun a b h ↦ by simp only at h; omega
    convert h.comp_injective hi using 2 with M
    simp only [Function.comp_apply]
    push_cast
    ring_nf
  have hnM : ∀ M : ℤ, ‖cexp (2 * π * I * (M * (y * I)))‖ = Real.exp (-(2 * π * M * y)) := by
    intro M
    rw [TauTrack.Siegel.norm_cexp_qn]
    simp
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun (M : ℤ) (x : ℝ) ↦ H.coeff (4 * M) * cexp (2 * π * I * (M * ((x : ℂ) + y * I))) *
      cexp (-(2 * π * I * x)))
    (f := fun x : ℝ ↦ H.hMu0 (x + y * I) * cexp (-(2 * π * I * x)))
    (a := 0) (b := 1) (μ := volume) (fun M _ ↦ ‖H.coeff (4 * M)‖ * Real.exp (-(2 * π * M * y)))
    (fun M ↦ ?_) ?_ ?_ ?_ ?_
  · simp only [hval] at h
    have e : (fun M : ℤ ↦ H.coeff (4 * M) * cexp (2 * π * I * (M * (y * I))) *
        (if M - 1 = 0 then 1 else 0)) =
        fun M ↦ if M = 1 then H.coeff 4 * Real.exp (-(2 * π * y)) else 0 := by
      funext M
      by_cases hM : M = 1
      · subst hM
        have e1 : 2 * π * I * (((1 : ℤ) : ℂ) * (y * I)) = ((-(2 * π * y) : ℝ) : ℂ) := by
          push_cast
          linear_combination (2 * (π : ℂ) * y) * I_sq
        simp only [sub_self, ↓reduceIte, mul_one, e1, ← Complex.ofReal_exp]
      · have h1 : M - 1 ≠ 0 := sub_ne_zero.mpr hM
        simp only [h1, hM, ↓reduceIte, mul_zero]
    rw [e] at h
    exact h.unique (hasSum_ite_eq 1 _)
  · simp_rw [hF M]
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · intro M
    refine Eventually.of_forall fun x _ ↦ ?_
    rw [hF M, norm_mul, norm_mul, hnM]
    have h2 : ‖cexp (2 * π * I * ((M - 1 : ℤ) : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [h2, mul_one]
  · exact Eventually.of_forall fun _ _ ↦ hsum
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x _ ↦ (H.hasSum_hMu0 (hτ x)).mul_right _

theorem uF_pt (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uF Y (pt x hy) = ((wv y * Real.exp (-(2 * π * y)) : ℝ) : ℂ) *
      conj (Y.Y0 (x + y * I) * cexp (-(2 * π * I * x))) := by
  unfold uF
  rw [im_pt, coe_pt]
  have e1 : 2 * π * I * ((x : ℂ) + y * I) = 2 * π * I * x + ((-(2 * π * y) : ℝ) : ℂ) := by
    push_cast
    linear_combination (2 * (π : ℂ) * y) * I_sq
  have e2 : conj (cexp (-(2 * π * I * x))) = cexp (2 * π * I * x) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  rw [e1, Complex.exp_add, map_mul, e2, ← Complex.ofReal_exp]
  push_cast
  ring

theorem integral_Ico_uF (c : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, Y.Y0 (x + y * I) * cexp (-(2 * π * I * x)) =
      c * Real.exp (-(2 * π * y))) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ico (0 : ℝ) 1, uF Y (pt x hy) =
      ((wv y * Real.exp (-(4 * π * y)) : ℝ) : ℂ) * conj c := by
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ uF_pt Y x hy), integral_const_mul,
    integral_conj, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    hF y hy, map_mul, Complex.conj_ofReal]
  have e : Real.exp (-(4 * π * y)) = Real.exp (-(2 * π * y)) * Real.exp (-(2 * π * y)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  push_cast
  ring

/-- The constant `κ = Γ(17/2)/(4π)^{17/2}`. -/
noncomputable def kappaJ : ℝ := (1 / (4 * π)) ^ ((17 : ℝ) / 2) * Real.Gamma ((17 : ℝ) / 2)

theorem kappaJ_pos : 0 < kappaJ :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by norm_num))

/-- **The strip integral**: `∫_{strip} F_Y dμ = c̄ Γ(17/2)/(2(4π)^{17/2})` when the
`e(τ)`-coefficient of `Y₀` is `c`. -/
theorem integral_strip_uF (c : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, Y.Y0 (x + y * I) * cexp (-(2 * π * I * x)) =
      c * Real.exp (-(2 * π * y))) :
    ∫ τ in strip, uF Y τ = conj c * ((kappaJ / 2 : ℝ) : ℂ) := by
  rw [integral_strip_iterated _ (integrableOn_uF Y)]
  have hin : ∀ y ∈ Ioi (0 : ℝ), ∫ x in Ico (0 : ℝ) 1,
      TauTrack.Haberland.planeIntegrand (uF Y) (x, y) =
      ((y ^ ((17 : ℝ) / 2 - 1) * Real.exp (-(4 * π * y)) / 2 : ℝ) : ℂ) * conj c := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ planeIntegrand_pt _ x hy'),
      integral_const_mul, integral_Ico_uF Y c hF hy', ← mul_assoc]
    congr 1
    rw [wv_eq hy', ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    have hs : y ^ ((19 : ℝ) / 2) = y ^ 2 * y ^ ((17 : ℝ) / 2 - 1) := by
      rw [show (19 : ℝ) / 2 = ((2 : ℕ) : ℝ) + ((17 : ℝ) / 2 - 1) by norm_num, Real.rpow_add hy',
        Real.rpow_natCast]
    rw [hs]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_mul_const, integral_complex_ofReal,
    integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity), kappaJ]
  ring

/-- **The unfolded pairing**: `∫_{𝒟ᵒ} (v^{19/2}/2)(P₀Ȳ₀ + P₁Ȳ₁) dμ = κ c̄`. -/
theorem integral_fdo_uW (c : ℂ)
    (hF : ∀ y : ℝ, 0 < y → ∫ x in (0 : ℝ)..1, Y.Y0 (x + y * I) * cexp (-(2 * π * I * x)) =
      c * Real.exp (-(2 * π * y))) :
    ∫ τ in ModularGroup.fdo, uW Y τ = conj c * (kappaJ : ℂ) := by
  have h := integral_strip_uF_eq_fdo Y
  rw [integral_strip_uF Y c hF, integral_div] at h
  rw [eq_div_iff two_ne_zero] at h
  rw [← h]
  push_cast
  ring

/-! ## Kohnen–Zagier's pairing and the value of `β` -/

section Plus

variable (H : PlusCuspForm (((9 : ℕ) : ℤ) + 1))

/-- Kohnen–Zagier's pairing of plus cusp forms of weight `19/2`:
`⟨G, H⟩ = 4^{−19/2} ∫_{𝒟ᵒ} (G₀H̄₀ + G₁H̄₁) v^{19/2} dμ`. -/
noncomputable def plusInner (G H : PlusCuspForm (((9 : ℕ) : ℤ) + 1)) : ℂ :=
  (((4 : ℝ) ^ (-((19 : ℝ) / 2)) : ℝ) : ℂ) * ∫ τ in ModularGroup.fdo,
    (G.hMu0 τ * conj (H.hMu0 τ) + G.hMu1 τ * conj (H.hMu1 τ)) * ((τ.im ^ ((19 : ℝ) / 2) : ℝ) : ℂ)

theorem uW_eq (τ : ℍ) : uW (PlusPair.ofPlus H) τ = (pjPlus.hMu0 τ * conj (H.hMu0 τ) +
    pjPlus.hMu1 τ * conj (H.hMu1 τ)) * ((τ.im ^ ((19 : ℝ) / 2) : ℝ) : ℂ) / 2 := by
  unfold uW
  dsimp only [PlusPair.ofPlus]
  rw [wv_eq τ.im_pos]
  push_cast
  ring

/-- **The Poincaré series reproduces the fourth coefficient**:
`⟨P₄, H⟩ = 2·4^{−19/2} Γ(17/2)(4π)^{−17/2} c̄_H(4)` for every plus cusp form `H`. -/
theorem plusInner_pjPlus :
    plusInner pjPlus H =
      ((2 * (4 : ℝ) ^ (-((19 : ℝ) / 2)) * kappaJ : ℝ) : ℂ) * conj (H.coeff 4) := by
  have h := integral_fdo_uW (PlusPair.ofPlus H) (H.coeff 4)
    (fun _ hy ↦ integral_hMu0_fourier H hy)
  simp only [uW_eq] at h
  rw [integral_div, div_eq_iff two_ne_zero] at h
  unfold plusInner
  rw [h]
  push_cast
  ring

theorem plusInner_self (G : PlusCuspForm (((9 : ℕ) : ℤ) + 1)) :
    plusInner G G = (plusPet G : ℂ) := by
  unfold plusInner plusPet
  have hexp : ((((9 : ℕ) : ℤ) + 1 : ℤ) : ℝ) - 1 / 2 = (19 : ℝ) / 2 := by push_cast; norm_num
  rw [hexp, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
  unfold petNorm
  rw [hexp, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- `β = −4κ/(4^{19/2}⟨h, h⟩)`, with `κ = Γ(17/2)/(4π)^{17/2}`. -/
noncomputable def betaJ : ℝ := -4 * kappaJ / ((4 : ℝ) ^ ((19 : ℝ) / 2) * plusPet hTen)

theorem betaJ_neg : betaJ < 0 :=
  div_neg_of_neg_of_pos (by linarith [kappaJ_pos])
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) plusPet_hTen_pos)

theorem betaJ_ne_zero : betaJ ≠ 0 := betaJ_neg.ne

/-- **`P₄ = β h` with `β = −4Γ(17/2)/((4π)^{17/2} 4^{19/2} ⟨h, h⟩) < 0`** (the pairing
`⟨P₄, h⟩ = 2·4^{−19/2}κ c̄_h(4)` and `c_h(4) = −2`). -/
theorem pjPlus_eq_betaJ :
    pjPlus.coeff 4 = betaJ * hTen.coeff 4 ∧
      ∀ τ : ℂ, pjPlus.hMu0 τ = betaJ * hTen.hMu0 τ ∧ pjPlus.hMu1 τ = betaJ * hTen.hMu1 τ := by
  obtain ⟨c, h4, hc⟩ := exists_pjPlus_eq_smul_hTen
  have hI : ∫ τ in ModularGroup.fdo, (pjPlus.hMu0 τ * conj (hTen.hMu0 τ) +
      pjPlus.hMu1 τ * conj (hTen.hMu1 τ)) * ((τ.im ^ ((19 : ℝ) / 2) : ℝ) : ℂ) =
      c * ∫ τ in ModularGroup.fdo, (hTen.hMu0 τ * conj (hTen.hMu0 τ) +
        hTen.hMu1 τ * conj (hTen.hMu1 τ)) * ((τ.im ^ ((19 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
    rw [(hc τ).1, (hc τ).2]
    ring
  have h2 : plusInner pjPlus hTen = c * plusInner hTen hTen := by
    unfold plusInner
    rw [hI]
    ring
  have h1 := plusInner_pjPlus hTen
  rw [h2, plusInner_self, hTen_coeff_four] at h1
  have hP0 : plusPet hTen ≠ 0 := plusPet_hTen_pos.ne'
  have hcb : c = betaJ := by
    have hc' : c = ((2 * (4 : ℝ) ^ (-((19 : ℝ) / 2)) * kappaJ * (-2) / plusPet hTen : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hP0), h1]
      simp only [map_neg, map_ofNat]
      push_cast
      ring
    rw [hc', betaJ, Real.rpow_neg (by norm_num)]
    congr 1
    have h4p : (4 : ℝ) ^ ((19 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp
    ring
  subst hcb
  exact ⟨h4, hc⟩

theorem pjPlus_coeff_four : pjPlus.coeff 4 = -2 * betaJ := by
  rw [pjPlus_eq_betaJ.1, hTen_coeff_four]
  ring

end Plus

end TauTrack.ShimuraKohnen
