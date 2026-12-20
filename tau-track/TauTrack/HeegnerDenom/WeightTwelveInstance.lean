/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.WeightTwelveChart
public import TauTrack.HeegnerDenom.PrimeLevelBridge

/-!
# One-call `DenomBridge` constructors from `(F, G, φ, h)`

Packages `WeightTwelve.ofWeightFourFrickeBridge` / `WeightTwelve.ofWeightTwoHeckeTwoBridge` with
`PrimeLevelBridge.lift_zero_of_weight_eq` so each prime-level `Instance<N>.lean` needs only ONE
call (constructing `C₀`, `U_dom`, `F.dual ≠ 0`, and `G ≠ x₀ F` automatically).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open PowerSeries ModularForm TauCeti TauCeti.ModularForm
open TauTrack.Bridge37b TauTrack.EichlerFricke TauTrack.HeegnerBridge
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom
open TauTrack.HeegnerDenom.WeightTwelve TauTrack.HeegnerDenom.PrimeLevelBridge
open TauTrack.PeriodBridge
open scoped MatrixGroups PeriodPair

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.HeegnerDenom.WeightTwelveInstance

private theorem mer_and_coeff_rat_pow_wi {f : ℍ → ℂ}
    (hf : MeromorphicAt (cuspFunction 1 f) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 f ∈ coeffSeries ℚ) :
    ∀ n : ℕ, MeromorphicAt (cuspFunction 1 (fun τ ↦ f τ ^ n)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ f τ ^ n) ∈ coeffSeries ℚ
  | 0 => by
      simpa only [pow_zero, Rat.cast_one] using mer_and_coeff_rat_const (1 : ℚ)
  | n + 1 => by
      have ih := mer_and_coeff_rat_pow_wi hf n
      have hmul := mer_and_coeff_rat_mul ih hf
      refine mer_and_coeff_rat_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_) hmul
      simp only [Pi.mul_apply, pow_succ]

private theorem eventually_ne_zero_dual_of_form {N : ℕ} [NeZero N] {k : ℕ}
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

set_option maxHeartbeats 1000000 in
private theorem hx_ne_of_coeff_zero {N : ℕ} [NeZero N] {k : ℕ}
    (F G : FrickeDualMF N k)
    (hF0 : (qExpansion 1 F.form).coeff 0 = 0)
    (hG0 : (qExpansion 1 G.form).coeff 0 ≠ 0) (x₀ : ℚ) :
    ∀ᶠ τ : ℍ in atImInfty, G.form τ ≠ (x₀ : ℂ) * F.form τ := by
  let M : ModularForm (Γ0N N) (k : ℤ) := G.form - (x₀ : ℂ) • F.form
  have hM_ne : qExpansion 1 M ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 0) h0
    have hqM : qExpansion 1 M = qExpansion 1 G.form - (x₀ : ℂ) • qExpansion 1 F.form := by
      have haG := ModularFormClass.analyticAt_cuspFunction_zero G.form one_pos
        (TauCeti.one_mem_strictPeriods_Gamma0_map N)
      have haF := ModularFormClass.analyticAt_cuspFunction_zero F.form one_pos
        (TauCeti.one_mem_strictPeriods_Gamma0_map N)
      have haFs := ModularFormClass.analyticAt_cuspFunction_zero ((x₀ : ℂ) • F.form) one_pos
        (TauCeti.one_mem_strictPeriods_Gamma0_map N)
      change qExpansion 1 (⇑G.form - ⇑((x₀ : ℂ) • F.form)) = _
      rw [UpperHalfPlane.qExpansion_sub haG haFs]
      congr 1
      change qExpansion 1 ((x₀ : ℂ) • ⇑F.form) = _
      exact UpperHalfPlane.qExpansion_smul haF (x₀ : ℂ)
    rw [hqM, map_sub, map_smul, smul_eq_mul, hF0, mul_zero, sub_zero, map_zero] at hc
    exact hG0 hc
  filter_upwards [eventually_ne_zero_atImInfty M hM_ne] with τ hτ hEq
  exact hτ (sub_eq_zero.mpr hEq)

set_option maxHeartbeats 1000000 in
/-- **One-call weight-4 Fricke `DenomBridge` constructor**: builds `DenomBridge N W` directly from
`(F, G, φ, h)` and `fr : base.FrickeRelation (-1)`, constructing `C₀`, `hF_ne`, `hFd_ne`,
`hx_ne`, and `U_dom` automatically. -/
def ofWeightFourFrickeBridge_of_h
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (cusp : CuspForm (Γ0N N) 2)
    (hmod : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 cusp).coeff n)
    (F G : FrickeDualMF N 4) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 10)
    (φZ hZ : ℤ⟦X⟧)
    (hmapφ : PowerSeries.map (Int.castRingHom ℂ) φZ = qExpansion 1 φ)
    (hmaph : PowerSeries.map (Int.castRingHom ℂ) hZ = qExpansion 1 h)
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F.form τ * 𝒟 (⇑G.form) τ - G.form τ * 𝒟 (⇑F.form) τ)
    (hF : qExpansion 1 F.form ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0)
    (hF0 : (qExpansion 1 F.form).coeff 0 = 0) (hG0 : (qExpansion 1 G.form).coeff 0 ≠ 0)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F.form τ * (4 * G.form τ ^ 3 +
      (W.b₂ : ℂ) * G.form τ ^ 2 * F.form τ + 2 * (W.b₄ : ℂ) * G.form τ * F.form τ ^ 2 +
      (W.b₆ : ℂ) * F.form τ ^ 3)))
    (fr : (periodBridge_of_weight_eq W cusp hmod F.form G.form φ h hφ_eq hh_eq hF hφ hh hweq).FrickeRelation (-1)) :
    DenomBridge N W := by
  let base := periodBridge_of_weight_eq W cusp hmod F.form G.form φ h hφ_eq hh_eq hF hφ hh hweq
  let E0 := etaSymFormN N hN2
  have hE0_mc : MeromorphicAt (cuspFunction 1 E0) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 E0 ∈ coeffSeries ℚ :=
    mer_and_coeff_rat_of_mf E0 (etaSymZ N) (map_etaSymZ N hN2)
  have hφ_mc := mer_and_coeff_rat_of_mf φ φZ hmapφ
  have hh_mc := mer_and_coeff_rat_of_mf h hZ hmaph
  let C₀ : ℍ → ℂ := fun τ ↦
    (((2 : ℚ) : ℂ) * h τ * (F.form τ ^ 16 / (E0 τ ^ 6 * φ τ)) -
      (W.a₁ : ℂ) * (G.form τ * F.form τ ^ 17 / E0 τ ^ 6) -
      (W.a₃ : ℂ) * (F.form τ ^ 18 / E0 τ ^ 6)) / ((2 : ℚ) : ℂ)
  have hC₀_mer : MeromorphicAt (cuspFunction 1 C₀) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C₀ ∈ coeffSeries ℚ := by
    have hE0_6 := mer_and_coeff_rat_pow_wi hE0_mc 6
    have hF_16 := mer_and_coeff_rat_pow_wi ⟨F.mer, F.qRat⟩ 16
    have hF_17 := mer_and_coeff_rat_pow_wi ⟨F.mer, F.qRat⟩ 17
    have hF_18 := mer_and_coeff_rat_pow_wi ⟨F.mer, F.qRat⟩ 18
    have ht1 := mer_and_coeff_rat_mul
      (mer_and_coeff_rat_mul (mer_and_coeff_rat_const 2) hh_mc)
      (mer_and_coeff_rat_div hF_16 (mer_and_coeff_rat_mul hE0_6 hφ_mc))
    have ht2 := mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₁)
      (mer_and_coeff_rat_div (mer_and_coeff_rat_mul ⟨G.mer, G.qRat⟩ hF_17) hE0_6)
    have ht3 := mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₃)
      (mer_and_coeff_rat_div hF_18 hE0_6)
    exact mer_and_coeff_rat_div (mer_and_coeff_rat_sub (mer_and_coeff_rat_sub ht1 ht2) ht3)
      (mer_and_coeff_rat_const 2)
  have hlift := lift_zero_of_weight_eq W cusp F.form G.form φ h hφ_eq hh_eq hF hφ hh hF0 hG0 hweq
  refine ofWeightFourFrickeBridge hN2 base fr F G
    (eventually_ne_zero_atImInfty F.form hF)
    (eventually_ne_zero_dual_of_form F hF)
    (fun x₀ _ _ _ ↦ hx_ne_of_coeff_zero F G hF0 hG0 x₀)
    (U_dom F.form φ h)
    (mem_closure_U_dom F.form φ h hF hφ hh)
    (fun z hz ↦ ?_) C₀ hC₀_mer ?_
  · obtain ⟨hF', -, -⟩ := mem_U_dom hz
    obtain ⟨hnot, hp, -⟩ := hlift z hz
    refine ⟨hnot, hF', ?_⟩
    change (℘[periodPair W] (eichler cusp (ofComplex z)) - (W.b₂ : ℂ) / 12) *
        F.form (ofComplex z) = G.form (ofComplex z)
    rw [hp, pU]
    field_simp [hF']
    ring
  · filter_upwards [eventually_ne_zero_atImInfty F.form hF, eventually_ne_zero_atImInfty φ hφ,
      eventually_ne_zero_atImInfty h hh] with τ hFτ hφτ hhτ
    have hτU : (τ : ℂ) ∈ U_dom F.form φ h := mem_U_dom_coe.mpr ⟨hFτ, hφτ, hhτ⟩
    obtain ⟨hnot, -, hq⟩ := hlift (τ : ℂ) hτU
    simp only [ofComplex_apply, qU] at hnot hq
    refine ⟨hnot, ?_⟩
    change ℘'[periodPair W] (eichler cusp τ) * (F.form τ ^ 6 / E0 τ ^ 2) ^ 3 =
      2 * C₀ τ + (W.a₁ : ℂ) * (G.form τ * F.form τ ^ 11 / E0 τ ^ 4) *
        (F.form τ ^ 6 / E0 τ ^ 2) + (W.a₃ : ℂ) * (F.form τ ^ 6 / E0 τ ^ 2) ^ 3
    rw [hq]
    dsimp only [C₀]
    have hE0_ne : E0 τ ≠ 0 := etaSymFormN_ne_zero N hN2 τ
    push_cast
    field_simp [hFτ, hφτ, hE0_ne]
    ring

@[simp] theorem ofWeightFourFrickeBridge_of_h_base
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (cusp : CuspForm (Γ0N N) 2) (hmod)
    (F G : FrickeDualMF N 4) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 10)
    (φZ hZ hmapφ hmaph hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr) :
    (ofWeightFourFrickeBridge_of_h (W := W) hN2 cusp hmod F G φ h φZ hZ hmapφ hmaph
      hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr).base =
      periodBridge_of_weight_eq W cusp hmod F.form G.form φ h hφ_eq hh_eq hF hφ hh hweq := rfl

@[simp] theorem ofWeightFourFrickeBridge_of_h_d
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (cusp : CuspForm (Γ0N N) 2) (hmod)
    (F G : FrickeDualMF N 4) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 10)
    (φZ hZ hmapφ hmaph hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr) (τ : ℍ) :
    (ofWeightFourFrickeBridge_of_h (W := W) hN2 cusp hmod F G φ h φZ hZ hmapφ hmaph
      hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr).d τ =
      F.form τ ^ 6 / etaSymFormN N hN2 τ ^ 2 := rfl

@[simp] theorem ofWeightFourFrickeBridge_of_h_A
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (cusp : CuspForm (Γ0N N) 2) (hmod)
    (F G : FrickeDualMF N 4) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 10)
    (φZ hZ hmapφ hmaph hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr) (τ : ℍ) :
    (ofWeightFourFrickeBridge_of_h (W := W) hN2 cusp hmod F G φ h φZ hZ hmapφ hmaph
      hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr).A τ =
      G.form τ * F.form τ ^ 11 / etaSymFormN N hN2 τ ^ 4 := rfl

set_option maxHeartbeats 1000000 in
/-- **One-call weight-2 Hecke `ℓ = 2` `DenomBridge` constructor**: builds `DenomBridge N W`
directly from `(F, G, φ, h)` and `fr : base.FrickeRelation (-1)` with `fr.T₀ = 0`. -/
def ofWeightTwoHeckeTwoBridge_of_h
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (cusp : CuspForm (Γ0N N) 2)
    (hmod : ∀ n : ℕ, (W.LFunction n : ℂ) = (qExpansion 1 cusp).coeff n)
    (F G : FrickeDualMF N 2) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 6)
    (φZ hZ : ℤ⟦X⟧)
    (hmapφ : PowerSeries.map (Int.castRingHom ℂ) φZ = qExpansion 1 φ)
    (hmaph : PowerSeries.map (Int.castRingHom ℂ) hZ = qExpansion 1 h)
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F.form τ * 𝒟 (⇑G.form) τ - G.form τ * 𝒟 (⇑F.form) τ)
    (hF : qExpansion 1 F.form ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0)
    (hF0 : (qExpansion 1 F.form).coeff 0 = 0) (hG0 : (qExpansion 1 G.form).coeff 0 ≠ 0)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F.form τ * (4 * G.form τ ^ 3 +
      (W.b₂ : ℂ) * G.form τ ^ 2 * F.form τ + 2 * (W.b₄ : ℂ) * G.form τ * F.form τ ^ 2 +
      (W.b₆ : ℂ) * F.form τ ^ 3)))
    (fr : (periodBridge_of_weight_eq W cusp hmod F.form G.form φ h hφ_eq hh_eq hF hφ hh hweq).FrickeRelation (-1))
    (hT₀ : fr.T₀ = 0) :
    DenomBridge N W := by
  let base := periodBridge_of_weight_eq W cusp hmod F.form G.form φ h hφ_eq hh_eq hF hφ hh hweq
  let E0 := etaSymFormN N hN2
  have hE0_mc : MeromorphicAt (cuspFunction 1 E0) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 E0 ∈ coeffSeries ℚ :=
    mer_and_coeff_rat_of_mf E0 (etaSymZ N) (map_etaSymZ N hN2)
  have hφ_mc := mer_and_coeff_rat_of_mf φ φZ hmapφ
  have hh_mc := mer_and_coeff_rat_of_mf h hZ hmaph
  let C₀ : ℍ → ℂ := fun τ ↦
    (((2 : ℚ) : ℂ) * h τ * (F.form τ ^ 34 / (E0 τ ^ 6 * φ τ)) -
      (W.a₁ : ℂ) * (G.form τ * F.form τ ^ 35 / E0 τ ^ 6) -
      (W.a₃ : ℂ) * (F.form τ ^ 36 / E0 τ ^ 6)) / ((2 : ℚ) : ℂ)
  have hC₀_mer : MeromorphicAt (cuspFunction 1 C₀) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C₀ ∈ coeffSeries ℚ := by
    have hE0_6 := mer_and_coeff_rat_pow_wi hE0_mc 6
    have hF_34 := mer_and_coeff_rat_pow_wi ⟨F.mer, F.qRat⟩ 34
    have hF_35 := mer_and_coeff_rat_pow_wi ⟨F.mer, F.qRat⟩ 35
    have hF_36 := mer_and_coeff_rat_pow_wi ⟨F.mer, F.qRat⟩ 36
    have ht1 := mer_and_coeff_rat_mul
      (mer_and_coeff_rat_mul (mer_and_coeff_rat_const 2) hh_mc)
      (mer_and_coeff_rat_div hF_34 (mer_and_coeff_rat_mul hE0_6 hφ_mc))
    have ht2 := mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₁)
      (mer_and_coeff_rat_div (mer_and_coeff_rat_mul ⟨G.mer, G.qRat⟩ hF_35) hE0_6)
    have ht3 := mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₃)
      (mer_and_coeff_rat_div hF_36 hE0_6)
    exact mer_and_coeff_rat_div (mer_and_coeff_rat_sub (mer_and_coeff_rat_sub ht1 ht2) ht3)
      (mer_and_coeff_rat_const 2)
  have hlift := lift_zero_of_weight_eq W cusp F.form G.form φ h hφ_eq hh_eq hF hφ hh hF0 hG0 hweq
  refine ofWeightTwoHeckeTwoBridge hN2 base fr hT₀ F G
    (eventually_ne_zero_atImInfty F.form hF)
    (eventually_ne_zero_dual_of_form F hF)
    (U_dom F.form φ h)
    (mem_closure_U_dom F.form φ h hF hφ hh)
    (fun z hz ↦ ?_) C₀ hC₀_mer ?_
  · obtain ⟨hF', -, -⟩ := mem_U_dom hz
    obtain ⟨hnot, hp, -⟩ := hlift z hz
    refine ⟨hnot, hF', ?_⟩
    change (℘[periodPair W] (eichler cusp (ofComplex z)) - (W.b₂ : ℂ) / 12) *
        F.form (ofComplex z) = G.form (ofComplex z)
    rw [hp, pU]
    field_simp [hF']
    ring
  · filter_upwards [eventually_ne_zero_atImInfty F.form hF, eventually_ne_zero_atImInfty φ hφ,
      eventually_ne_zero_atImInfty h hh] with τ hFτ hφτ hhτ
    have hτU : (τ : ℂ) ∈ U_dom F.form φ h := mem_U_dom_coe.mpr ⟨hFτ, hφτ, hhτ⟩
    obtain ⟨hnot, -, hq⟩ := hlift (τ : ℂ) hτU
    simp only [ofComplex_apply, qU] at hnot hq
    refine ⟨hnot, ?_⟩
    change ℘'[periodPair W] (eichler cusp τ) * (F.form τ ^ 12 / E0 τ ^ 2) ^ 3 =
      2 * C₀ τ + (W.a₁ : ℂ) * (G.form τ * F.form τ ^ 23 / E0 τ ^ 4) *
        (F.form τ ^ 12 / E0 τ ^ 2) + (W.a₃ : ℂ) * (F.form τ ^ 12 / E0 τ ^ 2) ^ 3
    rw [hq]
    dsimp only [C₀]
    have hE0_ne : E0 τ ≠ 0 := etaSymFormN_ne_zero N hN2 τ
    push_cast
    field_simp [hFτ, hφτ, hE0_ne]
    ring

@[simp] theorem ofWeightTwoHeckeTwoBridge_of_h_base
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (cusp : CuspForm (Γ0N N) 2) (hmod)
    (F G : FrickeDualMF N 2) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 6)
    (φZ hZ hmapφ hmaph hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr hT₀) :
    (ofWeightTwoHeckeTwoBridge_of_h (W := W) hN2 cusp hmod F G φ h φZ hZ hmapφ hmaph
      hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr hT₀).base =
      periodBridge_of_weight_eq W cusp hmod F.form G.form φ h hφ_eq hh_eq hF hφ hh hweq := rfl

@[simp] theorem ofWeightTwoHeckeTwoBridge_of_h_d
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (cusp : CuspForm (Γ0N N) 2) (hmod)
    (F G : FrickeDualMF N 2) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 6)
    (φZ hZ hmapφ hmaph hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr hT₀) (τ : ℍ) :
    (ofWeightTwoHeckeTwoBridge_of_h (W := W) hN2 cusp hmod F G φ h φZ hZ hmapφ hmaph
      hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr hT₀).d τ =
      F.form τ ^ 12 / etaSymFormN N hN2 τ ^ 2 := rfl

@[simp] theorem ofWeightTwoHeckeTwoBridge_of_h_A
    {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (cusp : CuspForm (Γ0N N) 2) (hmod)
    (F G : FrickeDualMF N 2) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 6)
    (φZ hZ hmapφ hmaph hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr hT₀) (τ : ℍ) :
    (ofWeightTwoHeckeTwoBridge_of_h (W := W) hN2 cusp hmod F G φ h φZ hZ hmapφ hmaph
      hφ_eq hh_eq hF hφ hh hF0 hG0 hweq fr hT₀).A τ =
      G.form τ * F.form τ ^ 23 / etaSymFormN N hN2 τ ^ 4 := rfl

/-- Helper supplying the `hU_lift` hypothesis of `heckeBaseOne_of_wt{4,2}_cm_eval` directly from
`lift_zero_of_weight_eq` whenever `D.d τ = F τ ^ n / E₀ τ ^ 2`. -/
theorem hU_lift_of_weight_eq {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {k : ℤ} {n : ℕ}
    (D : DenomBridge N W) (cusp : CuspForm (Γ0N N) 2) (hf : D.base.f = cusp)
    (F G : ModularForm (Γ0N N) k) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) (2 * k + 2))
    (hd_eq : ∀ τ : ℍ, D.d τ = F τ ^ n / etaSymFormN N hN2 τ ^ 2)
    (hφ_eq : (⇑φ : ℍ → ℂ) = fun τ ↦ 2 * cusp τ)
    (hh_eq : (⇑h : ℍ → ℂ) = fun τ ↦ F τ * 𝒟 (⇑G) τ - G τ * 𝒟 (⇑F) τ)
    (hF : qExpansion 1 F ≠ 0) (hφ : qExpansion 1 φ ≠ 0) (hh : qExpansion 1 h ≠ 0)
    (hF0 : (qExpansion 1 F).coeff 0 = 0) (hG0 : (qExpansion 1 G).coeff 0 ≠ 0)
    (hweq : ∀ τ : ℍ, 4 * h τ ^ 2 = φ τ ^ 2 * (F τ * (4 * G τ ^ 3 +
      (W.b₂ : ℂ) * G τ ^ 2 * F τ + 2 * (W.b₄ : ℂ) * G τ * F τ ^ 2 + (W.b₆ : ℂ) * F τ ^ 3))) :
    ∀ z ∈ U_dom F φ h,
      D.d (ofComplex z) ≠ 0 ∧
      eichler D.base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler D.base.f (ofComplex z)) =
        2 * h (ofComplex z) / (F (ofComplex z) ^ 2 * φ (ofComplex z)) ∧
      F (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0 := by
  have hlift := lift_zero_of_weight_eq W cusp F G φ h hφ_eq hh_eq hF hφ hh hF0 hG0 hweq
  intro z hz
  obtain ⟨hF', hφ', -⟩ := mem_U_dom hz
  obtain ⟨hnot, -, hq⟩ := hlift z hz
  rw [hf]
  have hdne : D.d (ofComplex z) ≠ 0 := by
    rw [hd_eq]
    exact div_ne_zero (pow_ne_zero n hF') (pow_ne_zero 2 (etaSymFormN_ne_zero N hN2 _))
  exact ⟨hdne, hnot, hq, hF', hφ'⟩

end TauTrack.HeegnerDenom.WeightTwelveInstance
