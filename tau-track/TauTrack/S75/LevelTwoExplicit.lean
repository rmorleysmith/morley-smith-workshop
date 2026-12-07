import TauTrack.S75.LevelTwoVonMangoldt
import TauTrack.S75.CuspExplicit
import TauTrack.S62.TatePole
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean

/-!
# S75 R2: the explicit formula for `L(f₂, s)`

`f₂ = η⁸(z)η⁸(2z)Θ_{D₄}` is the level-`2` newform of weight `10` (S73, `LevelTwoNewform`), and
S73 proved `Λ₂(10 − s) = Λ₂(s)` for `Λ₂(s) = 2^{s/2}(2π)^{−s}Γ(s)L(f₂, s)`. This file puts
`F(s) = Λ₂(s + 9/2)` into the generic shape `IsCuspCompletion` of `CuspExplicit` and reads off
Weil's explicit formula.

* **Order one.** Mathlib's strong FE pair for a cusp form gives `Λ` order at most one once the
  two theta-type functions decay; `f₂(it)` decays like `e^{−2πt}`, and the dual one is
  `(f₂|S)(iu) = −f₂(iu/2)/32` by S73's Fricke identity.
* **Nonvanishing at the edge.** On the imaginary axis
  `f₂(it) = (Re η(it))⁸ (Re η(2it))⁸ Θ_{D₄}(it) > 0`, since `η(it)` is real and positive and the
  coefficients of `Θ_{D₄}` are `≥ 0`. S62's positivity lemma then gives `L(f₂, x) > 0` for every
  real `x > 0`: in particular `F(1) = Λ₂(11/2) ≠ 0` and the central value `L(f₂, 5) > 0`.
* **The log-derivative.** `L(f₂, w) = Σ a(n) n^{−w}` on `Re w > 11/2` (identity theorem from
  Tau Ceti's half-plane `Re w > 6`), the Euler product keeps it nonzero there, and
  `−L′/L = Σ Λ_{f₂}(n) n^{−w}` with `Λ_{f₂}` from `LevelTwoVonMangoldt`.

Main statements: `isCuspCompletion_F2`, `levelTwoExplicitFormula`, `L_f2_five_pos`.
-/

open UpperHalfPlane hiding I
open Complex ModularForm TauCeti CongruenceSubgroup Filter Asymptotics MeasureTheory Set
open scoped Real ArithmeticFunction.sigma MatrixGroups

namespace TauTrack.S75.LevelTwoExplicit

open TauTrack.S73.LevelTwo TauTrack.S75.LevelTwoVM

/-! ## `f₂` on the imaginary axis -/

theorem sigma_two_mul_ge (m : ℕ) : 2 * σ 1 m ≤ σ 1 (2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  calc ∑ d ∈ m.divisors, 2 * d = ∑ e ∈ m.divisors.image (2 * ·), e := by
        rw [Finset.sum_image fun x _ y _ h ↦ by simpa using h]
    _ ≤ ∑ e ∈ (2 * m).divisors, e := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro e he
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
        rw [Nat.mem_divisors] at hd ⊢
        exact ⟨Nat.mul_dvd_mul_left 2 hd.1, by omega⟩) fun _ _ _ ↦ Nat.zero_le _

/-- The coefficients of `Θ_{D₄}` are nonnegative. -/
theorem th4_nonneg (n : ℕ) : 0 ≤ th4 n := by
  unfold th4
  split_ifs with h0 h2
  · norm_num
  · obtain ⟨m, rfl⟩ := h2
    rw [Nat.mul_div_cancel_left m two_pos]
    have h := sigma_two_mul_ge m
    have h' : (2 * σ 1 m : ℤ) ≤ σ 1 (2 * m) := by exact_mod_cast h
    push_cast
    linarith
  · have h : (0 : ℤ) ≤ (σ 1 n : ℤ) := Nat.cast_nonneg _
    push_cast
    linarith

/-- `q = e^{−2πt}` on the imaginary axis. -/
theorem qParam_imagAxis {t : ℝ} (ht : 0 < t) :
    Function.Periodic.qParam 1 ((ofComplex (I * t) : ℍ) : ℂ) = (Real.exp (-2 * π * t) : ℂ) := by
  rw [ofComplex_apply_of_im_pos (by simpa using ht), Function.Periodic.qParam, ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- The real `q`-series of `Θ_{D₄}(it)`. -/
noncomputable def theta4Real (t : ℝ) : ℝ := ∑' m : ℕ, (th4 m : ℝ) * Real.exp (-2 * π * t) ^ m

theorem hasSum_theta4_imagAxis {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ (((th4 m : ℝ) * Real.exp (-2 * π * t) ^ m : ℝ) : ℂ))
      (theta4 (ofComplex (I * t))) := by
  have h := ModularForm.hasSum_qExpansion (f := theta4) one_pos one_mem_strictPeriods_Γ₂
    (ofComplex (I * t))
  rw [qParam_imagAxis ht] at h
  convert h using 2 with m
  rw [coeff_theta4]
  push_cast
  rfl

/-- **`Θ_{D₄}(it) = Σ th4(m) e^{−2πmt}`**, a real number. -/
theorem theta4_imagAxis {t : ℝ} (ht : 0 < t) :
    theta4 (ofComplex (I * t)) = (theta4Real t : ℂ) := by
  have h := hasSum_theta4_imagAxis ht
  rw [← h.tsum_eq, theta4Real, ofReal_tsum]

/-- **`Θ_{D₄}(it) > 0`**: nonnegative coefficients and constant term `1`. -/
theorem theta4Real_pos {t : ℝ} (ht : 0 < t) : 0 < theta4Real t := by
  have hs := Complex.summable_ofReal.mp (hasSum_theta4_imagAxis ht).summable
  refine hs.tsum_pos (fun m ↦ mul_nonneg (by exact_mod_cast th4_nonneg m)
    (pow_nonneg (Real.exp_pos _).le _)) 0 ?_
  simp [th4]

theorem eta_re_sq_pos {y : ℝ} (hy : 0 < y) : 0 < (ModularForm.eta (I * (y : ℂ))).re ^ 2 := by
  have hne : ModularForm.eta (I * (y : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (by simpa using hy)
  have hre : (ModularForm.eta (I * (y : ℂ))).re ≠ 0 := fun h ↦
    hne (by rw [← eta_I_mul_re hy, h, ofReal_zero])
  exact Even.pow_pos (by decide) hre

/-- The real value of `f₂(it) = η(it)⁸η(2it)⁸Θ_{D₄}(it)`. -/
noncomputable def f2Real (t : ℝ) : ℝ :=
  ((ModularForm.eta (I * (t : ℂ))).re ^ 2 *
    (ModularForm.eta (I * ((2 * t : ℝ) : ℂ))).re ^ 2) ^ 4 * theta4Real t

theorem f2_imagAxis {t : ℝ} (ht : 0 < t) : f2 (ofComplex (I * t)) = (f2Real t : ℂ) := by
  have h2 : (0 : ℝ) < 2 * t := by positivity
  rw [coe_f2, Pi.mul_apply, delta2_eq_pow, theta4_imagAxis ht, g2, etaSq, etaSq,
    coe_scaleGL_smul, ofComplex_apply_of_im_pos (by simpa using ht)]
  have e2 : ((2 : ℕ) : ℂ) * (I * t) = I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
  rw [UpperHalfPlane.coe_mk, e2, ← eta_I_mul_re ht, ← eta_I_mul_re h2, f2Real]
  push_cast
  ring

/-- **`f₂(it) > 0` for every `t > 0`.** -/
theorem f2Real_pos {t : ℝ} (ht : 0 < t) : 0 < f2Real t :=
  mul_pos (pow_pos (mul_pos (eta_re_sq_pos ht) (eta_re_sq_pos (by positivity))) 4)
    (theta4Real_pos ht)

theorem hk10 : (0 : ℤ) < 10 := by norm_num

/-- **`L(f₂, x) > 0` for every real `x > 0`**: the Mellin integral of a positive function. -/
theorem L_f2_ofReal_pos {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 < r ∧ ModularForm.L hk10 f2₁ x = r :=
  S62.L_ofReal_pos_of_imagAxis hk10 f2₁ f2Real (fun _ ht ↦ f2_imagAxis ht)
    (fun _ ht ↦ f2Real_pos ht) hx

/-! ## Decay of the two kernels -/

theorem f2_isBigO_imagAxis :
    (fun u : ℝ ↦ f2 (ofComplex (I * u))) =O[atTop] fun u ↦ Real.exp (-(2 * π) * u ^ (1 : ℝ)) := by
  have h := CuspFormClass.exp_decay_atImInfty (f := f2) one_pos one_mem_strictPeriods_Γ₂
  refine (h.comp_tendsto tendsto_ofComplex_I_mul_atTop_atImInfty).trans
    (EventuallyEq.isBigO ?_)
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp only [Function.comp_apply, Real.rpow_one]
  rw [ofComplex_apply_of_im_pos (by simpa using hu)]
  simp only [UpperHalfPlane.im, mul_im, Complex.I_re, ofReal_im, mul_zero, Complex.I_im,
    ofReal_re, zero_add, div_one, one_mul]
  ring_nf

/-- The dual kernel of Mathlib's pair: `(f₂|S)(iu) = −f₂(iu/2)/32`, from
`f₂(−1/(2z)) = −32z¹⁰f₂(z)`. -/
theorem weakFEPair_g_f2 {u : ℝ} (hu : 0 < u) :
    (ModularForm.weakFEPair hk10 f2₁).g u = -(1 / 32) * f2 (ofComplex (I * ((u / 2 : ℝ) : ℂ))) := by
  rw [ModularForm.weakFEPair_g, ModularForm.coe_translate, ModularForm.slash_apply]
  set g : GL (Fin 2) ℝ :=
    Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))
      ModularGroup.S) with hg
  have hu2 : (0 : ℝ) < u / 2 := by positivity
  obtain ⟨w, hw, -, hfr⟩ := frickeGL_two_smul (ofComplex (I * ((u / 2 : ℝ) : ℂ)))
  have hz : ((ofComplex (I * ((u / 2 : ℝ) : ℂ)) : ℍ) : ℂ) = I * ((u / 2 : ℝ) : ℂ) := by
    rw [ofComplex_apply_of_im_pos (by simpa using hu2), UpperHalfPlane.coe_mk]
  have hτ : ((ofComplex (I * (u : ℂ)) : ℍ) : ℂ) = I * (u : ℂ) := by
    rw [ofComplex_apply_of_im_pos (by simpa using hu), UpperHalfPlane.coe_mk]
  have hwu : w = ofComplex (I * (u : ℂ)) := by
    apply UpperHalfPlane.ext
    rw [hw, hz, hτ]
    push_cast
    ring
  have hS : g • ofComplex (I * (u : ℂ)) = frickeGL ℝ 2 • ofComplex (I * ((u / 2 : ℝ) : ℂ)) := by
    rw [hfr, ← hwu]
    rfl
  have hcoe : ⇑f2₁ = ⇑f2 := rfl
  have hdet : (g.det : ℝ) = 1 := by simp [hg]
  have hσ : UpperHalfPlane.σ g = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, zero_lt_one, ↓reduceIte]
  have hden : denom g (ofComplex (I * (u : ℂ))) = I * (u : ℂ) := by
    rw [← hτ]
    simp [denom, hg, ModularGroup.S]
  rw [hS, hcoe, f2_fricke, hσ, hden, hdet, hz]
  have hI : I ^ 10 = -1 := by
    rw [show 10 = 2 * 5 by norm_num, pow_mul, I_sq]
    norm_num
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  simp only [ContinuousAlgEquiv.refl_apply, abs_one, ofReal_one, one_zpow, mul_one,
    show (-10 : ℤ) = -((10 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  push_cast
  rw [mul_pow, mul_pow, hI]
  field_simp
  ring

/-! ## The completed function `F(s) = Λ₂(s + 9/2)` -/

/-- The level `2` as a positive natural number. -/
abbrev N2 : ℕ+ := (2 : ℕ).toPNat (NeZero.pos 2)

/-- S73's completed `L`-function `Λ₂(s) = 2^{s/2}(2π)^{−s}Γ(s)L(f₂, s)`. -/
noncomputable def Λ2 (s : ℂ) : ℂ := CuspForm.frickeCompletedL f2₁ N2 s

/-- **`F(s) = Λ₂(s + 9/2)`**: centre `1/2`, one factor `Γ_ℂ(s + 9/2)`, conductor `2`. -/
noncomputable def F2 (s : ℂ) : ℂ := Λ2 (s + 9 / 2)

theorem Λ2_eq (w : ℂ) : Λ2 w = (2 : ℂ) ^ (w / 2) * ModularForm.Λ hk10 f2₁ w := by
  rw [Λ2, CuspForm.frickeCompletedL_eq_cpow_mul_Λ f2₁ N2 hk10 w]
  rfl

theorem Λ_eq_L {w : ℂ} (hw : 0 < w.re) :
    ModularForm.Λ hk10 f2₁ w = ModularForm.L hk10 f2₁ w * Gammaℂ w / 2 := by
  have hG := Complex.Gammaℂ_ne_zero_of_re_pos hw
  rw [ModularForm.L_apply_of_ne_zero hk10 f2₁ (Complex.ne_zero_of_re_pos hw)]
  field_simp

/-- **The functional equation `F(1 − s) = F(s)`**, from S73's `Λ₂(10 − s) = Λ₂(s)`. -/
theorem F2_one_sub (s : ℂ) : F2 (1 - s) = F2 s := by
  rw [F2, F2, Λ2, Λ2, show 1 - s + 9 / 2 = 10 - (s + 9 / 2) by ring]
  exact frickeCompletedL_f2_ten_sub (s + 9 / 2)

theorem differentiable_F2 : Differentiable ℂ F2 :=
  (CuspForm.differentiable_frickeCompletedL f2₁ N2).comp (differentiable_id.add_const _)

/-- `Λ` has order at most one: Mathlib's pair `(f₂(it), (f₂|S)(it))` decays like `e^{−πt}`. -/
theorem orderLE_Λ : OrderLE (ModularForm.Λ hk10 f2₁) 1 := by
  have hf : (ModularForm.weakFEPair hk10 f2₁).f =O[atTop]
      fun u ↦ Real.exp (-(2 * π) * u ^ (1 : ℝ)) := by
    have e : (ModularForm.weakFEPair hk10 f2₁).f = fun u : ℝ ↦ f2 (ofComplex (I * u)) := by
      funext u
      rw [ModularForm.weakFEPair_f]
      rfl
    rw [e]
    exact f2_isBigO_imagAxis
  have hg : (ModularForm.weakFEPair hk10 f2₁).g =O[atTop] fun u ↦ Real.exp (-π * u ^ (1 : ℝ)) := by
    have h1 : (ModularForm.weakFEPair hk10 f2₁).g =ᶠ[atTop]
        fun u ↦ -(1 / 32) * f2 (ofComplex (I * ((u / 2 : ℝ) : ℂ))) := by
      filter_upwards [eventually_gt_atTop 0] with u hu using weakFEPair_g_f2 hu
    have h2 : (fun u : ℝ ↦ f2 (ofComplex (I * ((u / 2 : ℝ) : ℂ)))) =O[atTop]
        fun u ↦ Real.exp (-(2 * π) * (u / 2) ^ (1 : ℝ)) :=
      f2_isBigO_imagAxis.comp_tendsto (tendsto_id.atTop_div_const two_pos)
    refine h1.isBigO.trans ((h2.const_mul_left _).trans (EventuallyEq.isBigO ?_))
    filter_upwards with u
    simp only [Real.rpow_one]
    ring_nf
  exact (CuspForm.isStrongFEPair hk10 f2₁).orderLE_Λ (by positivity) one_pos Real.pi_pos one_pos
    hf hg

theorem orderLE_F2 : OrderLE F2 1 := by
  have h := ((orderLE_cpow_mul (2 : ℂ) (1 / 2)).comp_mul_add 1 (9 / 2)).mul
    (orderLE_Λ.comp_mul_add 1 (9 / 2))
  have e : F2 = fun s ↦ (2 : ℂ) ^ (1 / 2 * (1 * s + 9 / 2)) *
      ModularForm.Λ hk10 f2₁ (1 * s + 9 / 2) := by
    funext s
    rw [F2, Λ2_eq, one_mul, show (s + 9 / 2) / 2 = 1 / 2 * (s + 9 / 2) by ring]
  rw [e]
  exact h

/-! ## The Dirichlet series on `Re s > 11/2` -/

/-- The coefficients of `f₂` as a complex sequence. -/
noncomputable abbrev aC : ℕ → ℂ := fun n ↦ (aR n : ℂ)

theorem coeff_f2₁ (n : ℕ) : (qExpansion 1 f2₁).coeff n = aC n := by
  show (qExpansion 1 f2).coeff n = _
  rw [TauTrack.Braiding.LevelTwoJoint.coeff_f2]
  show _ = ((aR n : ℝ) : ℂ)
  rw [aR_apply]
  push_cast
  rfl

/-- **`L(f₂, w) = Σ a(n) n^{−w}` on `Re w > 11/2`**, by the identity theorem from
`Re w > 6` (Mathlib's `CuspForm.hasSum_L` half-plane). -/
theorem L_f2_eq_LSeries {w : ℂ} (hw : 11 / 2 < w.re) :
    ModularForm.L hk10 f2₁ w = LSeries aC w := by
  have hL : AnalyticOnNhd ℂ (ModularForm.L hk10 f2₁) {z : ℂ | 11 / 2 < z.re} :=
    fun z _ ↦ (CuspForm.differentiable_L hk10 f2₁).analyticAt z
  have hG : AnalyticOnNhd ℂ (LSeries aC) {z : ℂ | 11 / 2 < z.re} :=
    (LSeries_analyticOnNhd aC).mono fun z hz ↦ abscissa_aR_le.trans_lt (by exact_mod_cast hz)
  have heq : ModularForm.L hk10 f2₁ =ᶠ[nhds (7 : ℂ)] LSeries aC := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (7 : ℂ) ∈ {z : ℂ | (6 : ℝ) < z.re} by norm_num)] with z hz
    have hz' : (6 : ℝ) < z.re := hz
    have h := CuspForm.LSeries_qExpansion_coeff_eq hk10 f2₁ (s := z) (by push_cast; linarith)
    simp only [strictWidthInfty_Gamma1, ofReal_one, one_cpow, one_mul] at h
    rw [← h]
    exact congrArg (LSeries · z) (funext coeff_f2₁)
  exact hL.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt _).isPreconnected
    (by norm_num) heq hw

/-- **`L(f₂, w) ≠ 0` on `Re w > 11/2`**: the Euler product, through Tau Ceti's recurrence
criterion. -/
theorem LSeries_aC_ne_zero {w : ℂ} (hw : 11 / 2 < w.re) : LSeries aC w ≠ 0 :=
  TauCeti.LSeries.LSeries_ne_zero_of_recurrence (c := fun p ↦ (cp p : ℂ))
    (by simp [aC, isMultiplicative_aR.map_one])
    (fun {m n} _ _ hmn ↦ by
      simp only [aC]
      rw [isMultiplicative_aR.map_mul_of_coprime hmn]
      push_cast
      rfl)
    (fun p hp r ↦ by
      simp only [aC]
      rw [aR_rec hp r, aR_prime hp]
      push_cast
      ring)
    (LSeriesSummable_aR hw)

/-- **`−L′/L(f₂, w) = Σ Λ_{f₂}(n) n^{−w}`** on `Re w > 11/2`. -/
theorem logDeriv_LSeries_aC {w : ℂ} (hw : 11 / 2 < w.re) :
    logDeriv (LSeries aC) w = -LSeries (fun n ↦ (vm n : ℂ)) w := by
  have h := LSeries_mul_LSeries_vm hw
  rw [logDeriv_apply, div_eq_iff (LSeries_aC_ne_zero hw)]
  linear_combination h

/-- The normalised coefficients `Λ_{f₂}(n) n^{−9/2}`. -/
noncomputable def a2 (n : ℕ) : ℂ := (vm n : ℂ) * (n : ℂ) ^ (-(9 / 2 : ℂ))

theorem term_a2 (s : ℂ) (n : ℕ) :
    LSeries.term a2 s n = LSeries.term (fun n ↦ (vm n : ℂ)) (s + 9 / 2) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, a2, cpow_add _ _ hn', cpow_neg]
  have h1 : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn')
  have h2 : (n : ℂ) ^ (9 / 2 : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn')
  field_simp

theorem LSeries_a2 (s : ℂ) : LSeries a2 s = LSeries (fun n ↦ (vm n : ℂ)) (s + 9 / 2) := by
  unfold LSeries
  exact tsum_congr (term_a2 s)

theorem LSeriesSummable_a2 {s : ℂ} (hs : 1 < s.re) : LSeriesSummable a2 s := by
  unfold LSeriesSummable
  rw [show LSeries.term a2 s = LSeries.term (fun n ↦ (vm n : ℂ)) (s + 9 / 2) from
    funext (term_a2 s)]
  exact LSeriesSummable_vm (by simp only [add_re]; norm_num; linarith)

/-! ## The logarithmic derivative of `F` -/

theorem F2_eq_of_re {s : ℂ} (hs : 1 < s.re) :
    F2 s = (2 : ℂ) ^ ((s + 9 / 2) / 2) / 2 * (Gammaℂ (s + 9 / 2) * LSeries aC (s + 9 / 2)) := by
  have hw : 11 / 2 < (s + 9 / 2).re := by simp only [add_re]; norm_num; linarith
  rw [F2, Λ2_eq, Λ_eq_L (by linarith), L_f2_eq_LSeries hw]
  ring

theorem F2_ne_zero {s : ℂ} (hs : 1 < s.re) : F2 s ≠ 0 := by
  have hw : 11 / 2 < (s + 9 / 2).re := by simp only [add_re]; norm_num; linarith
  rw [F2_eq_of_re hs]
  exact mul_ne_zero (div_ne_zero (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)) two_ne_zero)
    (mul_ne_zero (Complex.Gammaℂ_ne_zero_of_re_pos (by linarith)) (LSeries_aC_ne_zero hw))

/-- **`F(1) = Λ₂(11/2) ≠ 0`**: `L(f₂, 11/2) > 0` because `f₂(it) > 0`. -/
theorem F2_one_ne_zero : F2 1 ≠ 0 := by
  obtain ⟨r, hr, hL⟩ := L_f2_ofReal_pos (x := 11 / 2) (by norm_num)
  have e : (((11 / 2 : ℝ)) : ℂ) = 1 + 9 / 2 := by push_cast; norm_num
  rw [e] at hL
  have hw : (0 : ℝ) < (1 + 9 / 2 : ℂ).re := by norm_num
  rw [F2, Λ2_eq, Λ_eq_L hw, hL]
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))
    (div_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.Gammaℂ_ne_zero_of_re_pos hw))
      two_ne_zero)

theorem logDeriv_F2 {s : ℂ} (hs : 1 < s.re) :
    logDeriv F2 s = (Real.log 2 : ℂ) / 2 + logDeriv Gammaℂ (s + 9 / 2) - LSeries a2 s := by
  have hw : 11 / 2 < (s + 9 / 2).re := by simp only [add_re]; norm_num; linarith
  have hw0 : 0 < (s + 9 / 2).re := by linarith
  have hev : F2 =ᶠ[nhds s] fun z ↦ (2 : ℂ) ^ ((z + 9 / 2) / 2) / 2 *
      (Gammaℂ (z + 9 / 2) * LSeries aC (z + 9 / 2)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {z : ℂ | (1 : ℝ) < z.re} from hs)] with z hz
    exact F2_eq_of_re hz
  have hshift : HasDerivAt (fun z : ℂ ↦ z + 9 / 2) 1 s := (hasDerivAt_id s).add_const _
  have hA : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) ^ ((z + 9 / 2) / 2) / 2)
      ((2 : ℂ) ^ ((s + 9 / 2) / 2) * Complex.log 2 * (1 / 2) / 2) s :=
    ((((hasDerivAt_id s).add_const (9 / 2 : ℂ)).div_const 2).const_cpow
      (Or.inl two_ne_zero)).div_const 2
  have hG0 : Gammaℂ (s + 9 / 2) ≠ 0 := Complex.Gammaℂ_ne_zero_of_re_pos hw0
  have hC0 : LSeries aC (s + 9 / 2) ≠ 0 := LSeries_aC_ne_zero hw
  have hP0 : (2 : ℂ) ^ ((s + 9 / 2) / 2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hB0 : DifferentiableAt ℂ Gammaℂ (s + 9 / 2) := Complex.differentiableAt_Gammaℂ hG0
  have hB := hB0.hasDerivAt.comp s hshift
  have hC : HasDerivAt (fun z : ℂ ↦ LSeries aC (z + 9 / 2))
      (deriv (LSeries aC) (s + 9 / 2) * 1) s :=
    (LSeries_hasDerivAt (abscissa_aR_le.trans_lt (by exact_mod_cast hw))).differentiableAt
      |>.hasDerivAt.comp s hshift
  have hF := (hA.mul (hB.mul hC)).congr_of_eventuallyEq hev
  simp only [Pi.mul_apply, Function.comp_apply] at hF
  have hC' : deriv (LSeries aC) (s + 9 / 2) =
      -(LSeries aC (s + 9 / 2) * LSeries (fun n ↦ (vm n : ℂ)) (s + 9 / 2)) := by
    linear_combination LSeries_mul_LSeries_vm hw
  have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  rw [logDeriv_apply, hF.deriv, F2_eq_of_re hs, logDeriv_apply, LSeries_a2, hC', hlog2]
  generalize (2 : ℂ) ^ ((s + 9 / 2) / 2) = P at hP0 ⊢
  generalize Gammaℂ (s + 9 / 2) = G at hG0 ⊢
  generalize LSeries aC (s + 9 / 2) = C at hC0 ⊢
  field_simp
  ring

/-! ## The explicit formula -/

/-- **`F(s) = Λ₂(s + 9/2)` is a completion of the kind `IsCuspCompletion`**: one factor
`Γ_ℂ(s + 9/2)`, conductor `2`, root number `+1`, Dirichlet coefficients `Λ_{f₂}(n) n^{−9/2}`. -/
theorem isCuspCompletion_F2 : IsCuspCompletion (9 / 2) 2 a2 F2 where
  mu_pos := by norm_num
  conductor_pos := by norm_num
  differentiable := differentiable_F2
  orderLE := orderLE_F2
  functional_equation := ⟨1, one_ne_zero, fun s ↦ by rw [one_mul, F2_one_sub]⟩
  ne_zero_one := F2_one_ne_zero
  ne_zero_of_one_lt_re := fun _ hs ↦ F2_ne_zero hs
  summable := fun _ hs ↦ LSeriesSummable_a2 hs
  logDeriv_eq := fun s hs ↦ by
    rw [logDeriv_F2 hs]
    push_cast
    ring

/-- **The explicit formula for `L(f₂, s)`**, `f₂ = η⁸(z)η⁸(2z)Θ_{D₄}` the level-`2` newform of
weight `10`: for every `C²` test function `u` of compact support,
`Σ_ρ m_ρ û(ρ)`, over the zeros `ρ` of `Λ₂(s + 9/2)` (all in `0 ≤ Re ρ ≤ 1`), equals the
archimedean term of `Γ_ℂ(s + 9/2)` and conductor `2` minus
`Σ_n Λ_{f₂}(n) n^{−5} (u(log n) + u(−log n))`, where `Λ_{f₂}(pᵏ) = log p · (α_pᵏ + β_pᵏ)`.
There is no polar term: `Λ₂` is entire. -/
theorem levelTwoExplicitFormula :
    ExplicitFormulaFor F2 (fun _ ↦ 0) (cuspArchSide (9 / 2) 2) a2 a2 :=
  isCuspCompletion_F2.explicitFormula

/-- **The central value is positive**: `L(f₂, 5) > 0`, from `f₂(it) > 0`. -/
theorem L_f2_five_pos : ∃ r : ℝ, 0 < r ∧ ModularForm.L hk10 f2₁ 5 = r := by
  obtain ⟨r, hr, h⟩ := L_f2_ofReal_pos (x := 5) (by norm_num)
  exact ⟨r, hr, by simpa using h⟩

end TauTrack.S75.LevelTwoExplicit
