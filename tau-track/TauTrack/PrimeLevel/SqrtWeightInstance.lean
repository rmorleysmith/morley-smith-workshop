/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.WeightTwelveInstance

/-!
# One-call `DenomBridge` and `hU_lift` wrappers for half-weight `D² · x = A` charts

Mirrors `WeightTwelveInstance.ofWeightTwoHeckeTwoBridge_of_h` and `hU_lift_of_weight_eq` for
half-weight simple-zero bridges `D² · x = A` (`kD ∈ {2, 4, 6}`, `p * kD = 24`,
`d = D^p / E₀²`, `A_fn = A · D^{2p - 2} / E₀⁴`), kept separate from `GeneralWeightChart.lean`
to keep transitive imports light and every module's peak RSS well under the 8 GB cap.
-/

open UpperHalfPlane hiding I
open Complex Filter Topology CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open PowerSeries ModularForm WeierstrassCurve
open TauCeti TauCeti.ModularForm
open TauTrack.EichlerFricke TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.HeegnerDenom.PrimeLevelBridge TauTrack.Bridge37b TauTrack.PeriodBridge
open scoped MatrixGroups ModularForm PeriodPair Real Manifold Classical

noncomputable section

namespace TauTrack.PrimeLevel

private abbrev Γ0N (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)
local notation "𝒟" => Derivative.normalizedDerivOfComplex

private def swD {N kD : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (p : ℕ)
    (D : FrickeDualMF N kD) (τ : ℍ) : ℂ :=
  D.form τ ^ p / etaSymFormN N hN2 τ ^ 2

private def swA {N kD : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (p : ℕ)
    (D : FrickeDualMF N kD) (A : FrickeDualMF N (2 * kD)) (τ : ℍ) : ℂ :=
  A.form τ * D.form τ ^ (2 * p - 2) / etaSymFormN N hN2 τ ^ 4

private theorem swD_g0 {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (hpk : p * kD = 24) (D : FrickeDualMF N kD) : IsGamma0Fn N ℚ (swD hN2 p D) := by
  have h := FrickeDualMF.pow_div_pow_isGamma0Fn D (FrickeDualMF.etaSym N hN2) p 2
    (by omega) (etaSymFormN_ne_zero N hN2)
  exact h

private theorem swA_g0 {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (hp_pos : 0 < p) (hpk : p * kD = 24)
    (D : FrickeDualMF N kD) (A : FrickeDualMF N (2 * kD)) :
    IsGamma0Fn N ℚ (swA hN2 p D A) := by
  have hwt : 2 * kD + (2 * p - 2) * kD = 4 * 12 := by
    have h1 : 2 * p - 2 + 2 = 2 * p := by omega
    nlinarith
  exact FrickeDualMF.mul_pow_div_pow_isGamma0Fn A D (FrickeDualMF.etaSym N hN2)
    (2 * p - 2) 4 hwt (etaSymFormN_ne_zero N hN2)

private theorem mer_and_coeff_rat_pow_sw {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction 1 f) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 f ∈ coeffSeries ℚ) :
    ∀ n : ℕ, MeromorphicAt (cuspFunction 1 fun τ ↦ f τ ^ n) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ f τ ^ n) ∈ coeffSeries ℚ
  | 0 => mer_and_coeff_rat_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
      (mer_and_coeff_rat_const 1)
  | n + 1 => mer_and_coeff_rat_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp only [Pi.mul_apply, pow_succ]) (mer_and_coeff_rat_mul (mer_and_coeff_rat_pow_sw hf n) hf)

private theorem eventually_ne_zero_dual_of_form_sw {N : ℕ} [NeZero N] {k : ℕ}
    (F : FrickeDualMF N k) (hF : qExpansion 1 F.form ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, F.dual τ ≠ 0 := by
  have hper : Function.Periodic ((F.dual : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex F.dual
      (TauCeti.one_mem_strictPeriods_Gamma0_map N)
  have han : AnalyticAt ℂ (cuspFunction 1 F.dual) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero F.dual one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map N)
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
       Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exfalso
    have h0_ev : ∀ᶠ τ : ℍ in atImInfty, F.dual τ = 0 := by
      filter_upwards [(tendsto_nhdsWithin_iff.mp hq).1.eventually h0] with τ hτ
      rwa [UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper] at hτ
    obtain ⟨M, -, hM⟩ := atImInfty_basis.eventually_iff.mp h0_ev
    set z₀ : ℂ := Complex.I * (max M 1 + 1 : ℝ)
    have hz₀_im : 0 < z₀.im := by
      simp only [z₀, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul]
      positivity
    have hopen_gt : IsOpen {z : ℂ | max M 1 < z.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    have hz₀_mem : z₀ ∈ {z : ℂ | max M 1 < z.im} := by
      simp only [Set.mem_ofPred_eq, z₀, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul]
      linarith
    have h0_nhd : (⇑F.dual ∘ ofComplex) =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [hopen_gt.mem_nhds hz₀_mem] with z hz
      have hzim : 0 < z.im := lt_of_le_of_lt (le_trans (by norm_num) (le_max_right M 1)) hz
      have hMle : M ≤ (⟨z, hzim⟩ : ℍ).im := le_trans (le_max_left M 1) hz.le
      have h1 := hM hMle
      simpa only [Function.comp_apply, ofComplex_apply_of_im_pos hzim, Pi.zero_apply] using h1
    have hD_an : AnalyticOnNhd ℂ (⇑F.dual ∘ ofComplex) {z : ℂ | 0 < z.im} :=
      (UpperHalfPlane.mdifferentiable_iff.mp F.dual.holo').analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_im)
    have h0_all : Set.EqOn (⇑F.dual ∘ ofComplex) 0 {z : ℂ | 0 < z.im} :=
      hD_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_halfSpace_im_gt 0).isPreconnected hz₀_im h0_nhd
    obtain ⟨τ, hτ⟩ := (eventually_ne_zero_atImInfty F.form hF).exists
    have hzero_fr : F.dual (fricke N τ) = 0 := by
      have h1 := h0_all (fricke N τ).im_pos
      simpa only [Function.comp_apply, ofComplex_apply, Pi.zero_apply] using h1
    have hF_zero : F.form τ = 0 := by
      rw [← fricke_fricke N τ, F.fricke_eq, hzero_fr, mul_zero]
    exact hτ hF_zero
  · filter_upwards [hq.eventually hne] with τ hτ
    rwa [UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper] at hτ

/-- Product rule `𝒟 (D²)(τ) = 2 · D(τ) · 𝒟 D(τ)` on `ℍ` for any modular form `D`. -/
theorem normalizedDerivOfComplex_sq {N : ℕ} {k : ℤ} (D : ModularForm (Γ0N N) k) (τ : ℍ) :
    𝒟 (fun w : ℍ ↦ D w * D w) τ = 2 * D τ * 𝒟 (⇑D) τ := by
  have hmd : DifferentiableAt ℂ (⇑D ∘ ofComplex) (τ : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp D.holo' (τ : ℂ) τ.im_pos).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)
  have hcomp : (fun w : ℍ ↦ D w * D w) ∘ ofComplex =
      fun z : ℂ ↦ (⇑D ∘ ofComplex) z * (⇑D ∘ ofComplex) z := rfl
  simp only [Derivative.normalizedDerivOfComplex, hcomp]
  rw [deriv_fun_mul hmd hmd]
  simp only [Function.comp_apply, ofComplex_apply]
  ring

/-- One-call `DenomBridge` constructor for half-weight `D² · x = A` charts (`kD ∈ {2, 4, 6}`,
`p * kD = 24`): mirrors `ofWeightTwoHeckeTwoBridge_of_h` without per-curve `C₀` boilerplate. -/
def ofSqrtWeightBridge_of_h
    {N kD p : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (hp_pos : 0 < p) (hpk : p * kD = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (cusp : CuspForm (Γ0N N) 2)
    (hmod : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 cusp).coeff n)
    (D : FrickeDualMF N kD) (A : FrickeDualMF N (2 * kD))
    (φ : ModularForm (Γ0N N) 2) (hD : ModularForm (Γ0N N) (3 * kD + 2 : ℕ))
    (φZ hDZ : ℤ⟦X⟧)
    (hmapφ : PowerSeries.map (Int.castRingHom ℂ) φZ = qExpansion 1 φ)
    (hmaphD : PowerSeries.map (Int.castRingHom ℂ) hDZ = qExpansion 1 hD)
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hD_ne : qExpansion 1 D.form ≠ 0) (hφ_ne : qExpansion 1 φ ≠ 0) (hhD_ne : qExpansion 1 hD ≠ 0)
    (hA0 : (qExpansion 1 A.form).coeff 0 ≠ 0)
    (F : ModularForm (Γ0N N) (2 * kD : ℕ)) (h : ModularForm (Γ0N N) (2 * (2 * kD : ℕ) + 2 : ℤ))
    (hF_eq : ∀ τ : ℍ, F τ = D.form τ ^ 2)
    (hh_eq_mul : ∀ τ : ℍ, h τ = D.form τ * hD τ)
    (hF_ne : qExpansion 1 F ≠ 0) (hh_ne : qExpansion 1 h ≠ 0)
    (hF0 : (qExpansion 1 F).coeff 0 = 0)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F τ * 𝒟 (⇑A.form) τ - A.form τ * 𝒟 (⇑F) τ)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F τ * (4 * A.form τ ^ 3 +
      (W.b₂ : ℂ) * A.form τ ^ 2 * F τ + 2 * (W.b₄ : ℂ) * A.form τ * F τ ^ 2 +
      (W.b₆ : ℂ) * F τ ^ 3)))
    (fr : (periodBridge_of_weight_eq W cusp hmod F A.form φ h hφ_eq hh_eq hF_ne hφ_ne hh_ne hweq).FrickeRelation (-1))
    (hT₀ : fr.T₀ = 0) :
    DenomBridge N W := by
  let base := periodBridge_of_weight_eq W cusp hmod F A.form φ h hφ_eq hh_eq hF_ne hφ_ne hh_ne hweq
  let E0 := etaSymFormN N hN2
  have hE0_mc : MeromorphicAt (cuspFunction 1 E0) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 E0 ∈ coeffSeries ℚ :=
    mer_and_coeff_rat_of_mf E0 (etaSymZ N) (map_etaSymZ N hN2)
  have hφ_mc := mer_and_coeff_rat_of_mf φ φZ hmapφ
  have hhD_mc := mer_and_coeff_rat_of_mf hD hDZ hmaphD
  let C₀ : ℍ → ℂ := fun τ ↦
    (((2 : ℚ) : ℂ) * hD τ * (D.form τ ^ (3 * p - 3) / (E0 τ ^ 6 * φ τ)) -
      (W.a₁ : ℂ) * (A.form τ * D.form τ ^ (3 * p - 2) / E0 τ ^ 6) -
      (W.a₃ : ℂ) * (D.form τ ^ (3 * p) / E0 τ ^ 6)) / ((2 : ℚ) : ℂ)
  have hC₀_mer : MeromorphicAt (cuspFunction 1 C₀) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C₀ ∈ coeffSeries ℚ := by
    have hE0_6 := mer_and_coeff_rat_pow_sw hE0_mc 6
    have hD_1 := mer_and_coeff_rat_pow_sw ⟨D.mer, D.qRat⟩ (3 * p - 3)
    have hD_2 := mer_and_coeff_rat_pow_sw ⟨D.mer, D.qRat⟩ (3 * p - 2)
    have hD_3 := mer_and_coeff_rat_pow_sw ⟨D.mer, D.qRat⟩ (3 * p)
    have ht1 := mer_and_coeff_rat_mul
      (mer_and_coeff_rat_mul (mer_and_coeff_rat_const 2) hhD_mc)
      (mer_and_coeff_rat_div hD_1 (mer_and_coeff_rat_mul hE0_6 hφ_mc))
    have ht2 := mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₁)
      (mer_and_coeff_rat_div (mer_and_coeff_rat_mul ⟨A.mer, A.qRat⟩ hD_2) hE0_6)
    have ht3 := mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₃)
      (mer_and_coeff_rat_div hD_3 hE0_6)
    exact mer_and_coeff_rat_div (mer_and_coeff_rat_sub (mer_and_coeff_rat_sub ht1 ht2) ht3)
      (mer_and_coeff_rat_const 2)
  have hlift := lift_zero_of_weight_eq W cusp F A.form φ h hφ_eq hh_eq hF_ne hφ_ne hh_ne hF0 hA0 hweq
  have hswA := swA_g0 hN2 hp_pos hpk D A
  have hd_ev : ∀ᶠ τ : ℍ in atImInfty, swD hN2 p D τ ≠ 0 :=
    (eventually_ne_zero_atImInfty D.form hD_ne).mono fun τ hτ ↦
      div_ne_zero (pow_ne_zero p hτ) (pow_ne_zero 2 (etaSymFormN_ne_zero N hN2 τ))
  have hd_fr_ev : ∀ᶠ τ : ℍ in atImInfty, swD hN2 p D (fricke N τ) ≠ 0 := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    refine (eventually_ne_zero_dual_of_form_sw D hD_ne).mono fun τ hτ ↦ ?_
    rw [swD, D.fricke_eq, etaSymFormN_fricke N hN2, mul_pow, ← pow_mul, mul_comm kD p, hpk]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 24 τ.ne_zero) (pow_ne_zero p hτ))
      (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hN0) (pow_ne_zero 12 τ.ne_zero))
        (etaSymFormN_ne_zero N hN2 τ)))
  refine DenomBridge.ofA_of_T0_zero base fr hT₀ (swD hN2 p D) (swA hN2 p D A)
    (swD_g0 hN2 hpk D) hswA.mdiff hswA.inv hswA.mer hswA.coeff hd_ev hd_fr_ev
    (U_dom F φ h) (mem_closure_U_dom F φ h hF_ne hφ_ne hh_ne) (fun z hz ↦ ?_) C₀ hC₀_mer ?_
  · obtain ⟨hF', -, -⟩ := mem_U_dom hz
    have hD' : D.form (ofComplex z) ≠ 0 := fun h0 ↦ hF' (by rw [hF_eq, h0]; norm_num)
    obtain ⟨hnot, hp', -⟩ := hlift z hz
    refine ⟨hnot, ?_⟩
    dsimp only [swD, swA]
    have hwp : (℘[periodPair W] (eichler cusp (ofComplex z)) - (W.b₂ : ℂ) / 12) *
        D.form (ofComplex z) ^ 2 = A.form (ofComplex z) := by
      rw [hp']; simp only [pU, hF_eq]; field_simp [pow_ne_zero 2 hD']; ring
    have hd2 : (D.form (ofComplex z) ^ p / etaSymFormN N hN2 (ofComplex z) ^ 2) ^ 2 =
        D.form (ofComplex z) ^ (2 * p) / etaSymFormN N hN2 (ofComplex z) ^ 4 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p 2]
    have hpow : D.form (ofComplex z) ^ (2 * p) =
        D.form (ofComplex z) ^ 2 * D.form (ofComplex z) ^ (2 * p - 2) := by
      rw [← pow_add, show 2 + (2 * p - 2) = 2 * p by omega]
    rw [hd2, mul_div_assoc', hpow]
    change (℘[periodPair W] (eichler cusp (ofComplex z)) - (W.b₂ : ℂ) / 12) *
      (D.form (ofComplex z) ^ 2 * D.form (ofComplex z) ^ (2 * p - 2)) /
      etaSymFormN N hN2 (ofComplex z) ^ 4 = _
    exact congrArg (· / etaSymFormN N hN2 (ofComplex z) ^ 4)
      (by linear_combination D.form (ofComplex z) ^ (2 * p - 2) * hwp)
  · filter_upwards [eventually_ne_zero_atImInfty D.form hD_ne, eventually_ne_zero_atImInfty φ hφ_ne,
      eventually_ne_zero_atImInfty hD hhD_ne] with τ hDτ hφτ hhDτ
    have hτF : (τ : ℂ) ∈ U_dom F φ h :=
      mem_U_dom_coe.mpr ⟨by rw [hF_eq]; exact pow_ne_zero 2 hDτ, hφτ,
        by rw [hh_eq_mul]; exact mul_ne_zero hDτ hhDτ⟩
    obtain ⟨hnot, -, hq⟩ := hlift (τ : ℂ) hτF
    simp only [ofComplex_apply, qU, hF_eq, hh_eq_mul] at hnot hq
    refine ⟨hnot, ?_⟩
    change ℘'[periodPair W] (eichler cusp τ) * (D.form τ ^ p / E0 τ ^ 2) ^ 3 =
      2 * C₀ τ + (W.a₁ : ℂ) * (A.form τ * D.form τ ^ (2 * p - 2) / E0 τ ^ 4) *
        (D.form τ ^ p / E0 τ ^ 2) + (W.a₃ : ℂ) * (D.form τ ^ p / E0 τ ^ 2) ^ 3
    rw [hq]
    dsimp only [C₀]
    have hE0_ne : E0 τ ≠ 0 := etaSymFormN_ne_zero N hN2 τ
    have hpow1 : D.form τ ^ (3 * p) = D.form τ ^ 3 * D.form τ ^ (3 * p - 3) := by
      rw [← pow_add, show 3 + (3 * p - 3) = 3 * p by omega]
    have hpow2 : D.form τ ^ (2 * p - 2) * D.form τ ^ p = D.form τ ^ (3 * p - 2) := by
      rw [← pow_add, show 2 * p - 2 + p = 3 * p - 2 by omega]
    have hd3 : (D.form τ ^ p / E0 τ ^ 2) ^ 3 = D.form τ ^ (3 * p) / E0 τ ^ 6 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p 3]
    rw [hd3]
    push_cast
    have hterm1 : 2 * (D.form τ * hD τ) / ((D.form τ ^ 2) ^ 2 * φ τ) *
        (D.form τ ^ (3 * p) / E0 τ ^ 6) =
        2 * hD τ * (D.form τ ^ (3 * p - 3) / (E0 τ ^ 6 * φ τ)) := by
      rw [hpow1]; field_simp [hDτ, hφτ, hE0_ne]
    have hterm2 : (W.a₁ : ℂ) * (A.form τ * D.form τ ^ (2 * p - 2) / E0 τ ^ 4) *
        (D.form τ ^ p / E0 τ ^ 2) =
        (W.a₁ : ℂ) * (A.form τ * D.form τ ^ (3 * p - 2) / E0 τ ^ 6) := by
      rw [← hpow2]; field_simp [hE0_ne]
    rw [hterm1, hterm2]
    ring

@[simp] theorem ofSqrtWeightBridge_of_h_base
    {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (hp_pos : 0 < p) (hpk : p * kD = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (cusp hmod D A φ hD φZ hDZ hmapφ hmaphD hφ_eq
      hD_ne hφ_ne hhD_ne hA0 F h hF_eq hh_eq_mul hF_ne hh_ne hF0 hh_eq hweq fr hT₀) :
    (ofSqrtWeightBridge_of_h (W := W) hN2 hp_pos hpk cusp hmod D A φ hD φZ hDZ hmapφ hmaphD
      hφ_eq hD_ne hφ_ne hhD_ne hA0 F h hF_eq hh_eq_mul hF_ne hh_ne hF0 hh_eq
      hweq fr hT₀).base =
      periodBridge_of_weight_eq W cusp hmod F A.form φ h hφ_eq hh_eq hF_ne hφ_ne hh_ne hweq := rfl

@[simp] theorem ofSqrtWeightBridge_of_h_d
    {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (hp_pos : 0 < p) (hpk : p * kD = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (cusp hmod D A φ hD φZ hDZ hmapφ hmaphD hφ_eq
      hD_ne hφ_ne hhD_ne hA0 F h hF_eq hh_eq_mul hF_ne hh_ne hF0 hh_eq hweq fr hT₀)
    (τ : ℍ) :
    (ofSqrtWeightBridge_of_h (W := W) hN2 hp_pos hpk cusp hmod D A φ hD φZ hDZ hmapφ hmaphD
      hφ_eq hD_ne hφ_ne hhD_ne hA0 F h hF_eq hh_eq_mul hF_ne hh_ne hF0 hh_eq
      hweq fr hT₀).d τ = D.form τ ^ p / etaSymFormN N hN2 τ ^ 2 := rfl

@[simp] theorem ofSqrtWeightBridge_of_h_A
    {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (hp_pos : 0 < p) (hpk : p * kD = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (cusp hmod D A φ hD φZ hDZ hmapφ hmaphD hφ_eq
      hD_ne hφ_ne hhD_ne hA0 F h hF_eq hh_eq_mul hF_ne hh_ne hF0 hh_eq hweq fr hT₀)
    (τ : ℍ) :
    (ofSqrtWeightBridge_of_h (W := W) hN2 hp_pos hpk cusp hmod D A φ hD φZ hDZ hmapφ hmaphD
      hφ_eq hD_ne hφ_ne hhD_ne hA0 F h hF_eq hh_eq_mul hF_ne hh_ne hF0 hh_eq
      hweq fr hT₀).A τ = A.form τ * D.form τ ^ (2 * p - 2) / etaSymFormN N hN2 τ ^ 4 := rfl

/-- Helper supplying the `hU_lift` hypothesis of `heckeBaseOne_of_sqrt_wt{2,4,6}_cm_eval` directly
from `lift_zero_of_weight_eq` for half-weight `D² · x = A` charts. -/
theorem hU_lift_of_sqrt_weight_eq {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {kD p : ℕ}
    (D_br : DenomBridge N W) (cusp : CuspForm (Γ0N N) 2) (hf : D_br.base.f = cusp)
    (D : ModularForm (Γ0N N) (kD : ℤ)) (A : ModularForm (Γ0N N) ((2 * kD : ℕ) : ℤ))
    (φ : ModularForm (Γ0N N) 2) (hD : ModularForm (Γ0N N) ((3 * kD + 2 : ℕ) : ℤ))
    (F : ModularForm (Γ0N N) ((2 * kD : ℕ) : ℤ)) (h : ModularForm (Γ0N N) (2 * ((2 * kD : ℕ) : ℤ) + 2))
    (hd_eq : ∀ τ : ℍ, D_br.d τ = D τ ^ p / etaSymFormN N hN2 τ ^ 2)
    (hF_eq : ∀ τ : ℍ, F τ = D τ ^ 2)
    (hh_eq_mul : ∀ τ : ℍ, h τ = D τ * hD τ)
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F τ * 𝒟 (⇑A) τ - A τ * 𝒟 (⇑F) τ)
    (hF_ne : qExpansion 1 F ≠ 0) (hφ_ne : qExpansion 1 φ ≠ 0) (hh_ne : qExpansion 1 h ≠ 0)
    (hF0 : (qExpansion 1 F).coeff 0 = 0) (hA0 : (qExpansion 1 A).coeff 0 ≠ 0)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F τ * (4 * A τ ^ 3 +
      (W.b₂ : ℂ) * A τ ^ 2 * F τ + 2 * (W.b₄ : ℂ) * A τ * F τ ^ 2 + (W.b₆ : ℂ) * F τ ^ 3))) :
    ∀ z ∈ U_dom F φ h,
      D_br.d (ofComplex z) ≠ 0 ∧
      eichler D_br.base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler D_br.base.f (ofComplex z)) =
        2 * hD (ofComplex z) / (D (ofComplex z) ^ 3 * φ (ofComplex z)) ∧
      D (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0 := by
  have hlift := lift_zero_of_weight_eq W cusp F A φ h hφ_eq hh_eq hF_ne hφ_ne hh_ne hF0 hA0 hweq
  intro z hz
  obtain ⟨hF', hφ', -⟩ := mem_U_dom hz
  have hD' : D (ofComplex z) ≠ 0 := fun h0 ↦ hF' (by rw [hF_eq, h0]; norm_num)
  obtain ⟨hnot, -, hq⟩ := hlift z hz
  rw [hf]
  have hdne : D_br.d (ofComplex z) ≠ 0 := by
    rw [hd_eq]
    exact div_ne_zero (pow_ne_zero p hD') (pow_ne_zero 2 (etaSymFormN_ne_zero N hN2 _))
  refine ⟨hdne, hnot, ?_, hD', hφ'⟩
  rw [hq, qU, hF_eq, hh_eq_mul]
  field_simp [hD', hφ']

end TauTrack.PrimeLevel
