/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.Bridge
import TauTrack.HeegnerDenom.Cert37b
import TauTrack.Bridge37b.FrickeSign
import TauTrack.Heegner.Level37

/-!
# The `DenomBridge` and `FrickeBezout` certificate for 37b1

Instantiates `DenomBridge 37 E37bQ` (`denom37b`) on top of `Bridge37b.bridge37b` using the
eta-unit denominator `d = t + 1` where `t(τ) = (η(τ)/η(37τ))² = η₁/η₀`, together with the
weight-12 modular forms `MA_scaledF`, `MC_scaledF` certified in `Cert37b.lean`:

* `t37_fricke`: `t(w₃₇ τ) = 37 / t(τ)` (from `etaSq_smul ModularGroup.S`, cancelling the
  common multiplier).
* `isGamma0Fn_t37`, `isGamma0Fn_d37b`: `t` and `d = t + 1` lie in `IsGamma0Fn 37 ℚ`.
* `A37b`, `C37b`: holomorphic weighted coordinates `A = (MA_scaledF / denA) / η_{9,3}` and
  `C = ((MC_scaledF / denC) / η_{8,4} − d³) / 2` in `IsGamma0Fn 37 ℚ`.
* `lift37b_zero`: the integration constant in `Bridge37b.exists_lift37b` lies in `Λ_{37b1}`,
  giving `(℘, ℘′)(𝓔_f(τ)) = (pU τ, qU τ)` on `U37`.
* `param_eq_some_37b`: wherever `d τ ≠ 0`, `bridge37b.param τ = (A37b τ / d τ², C37b τ / d τ³)`.
  At any `τ` with `d τ ≠ 0`, `𝓔_f(τ) ∉ Λ_{37b1}` follows by comparing the pole `(w − l)⁻²` of
  `℘` via `PeriodPair.weierstrassPExcept` against the finite limit of `A37b / d²`.
* `denom37b`: `DenomBridge 37 E37bQ`.
* `frickeBezout37b`: `denom37b.FrickeBezout fricke37b` with `m = 36` from
  `(t ∘ w₃₇) · (t + 1) + (−1) · (t ∘ w₃₇ + 1) = 36`.
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open PowerSeries ModularForm TauCeti TauCeti.ModularForm
open scoped MatrixGroups Manifold PeriodPair LaurentSeries

noncomputable section

namespace TauTrack.HeegnerDenom

open TauTrack.S52 TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThirtySevenB
open TauTrack.BSDLadder.EichlerShimura37b TauTrack.Heegner.Level37 TauTrack.Bridge37b
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.PeriodBridge
open TauTrack.EichlerFricke

/-! ## Field closure of `coeffSeries ℚ` and meromorphic `q`-expansions -/

private theorem coeffSeries_rat_inv {x : LaurentSeries ℂ} (hx : x ∈ coeffSeries ℚ) :
    x⁻¹ ∈ coeffSeries ℚ := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a⁻¹, map_inv₀ (HahnSeries.mapRingHom (algebraMap ℚ ℂ)) a⟩

private theorem coeffSeries_rat_div {x y : LaurentSeries ℂ}
    (hx : x ∈ coeffSeries ℚ) (hy : y ∈ coeffSeries ℚ) : x / y ∈ coeffSeries ℚ := by
  rw [div_eq_mul_inv]
  exact mul_mem hx (coeffSeries_rat_inv hy)

private theorem coeffSeries_rat_sub {x y : LaurentSeries ℂ}
    (hx : x ∈ coeffSeries ℚ) (hy : y ∈ coeffSeries ℚ) : x - y ∈ coeffSeries ℚ := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, map_sub (HahnSeries.mapRingHom (algebraMap ℚ ℂ)) a b⟩

private theorem coeffSeries_rat_neg {x : LaurentSeries ℂ} (hx : x ∈ coeffSeries ℚ) :
    -x ∈ coeffSeries ℚ := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, map_neg (HahnSeries.mapRingHom (algebraMap ℚ ℂ)) a⟩

private theorem coeffSeries_rat_const (c : ℚ) :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun _ : ℍ ↦ (c : ℂ)) ∈ coeffSeries ℚ := by
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_const]
  exact ⟨HahnSeries.C c, by simp⟩

/-- A modular form on `Γ₀(37)` with integral `q`-expansion is meromorphic at `i∞` with
`laurentQExpansion` in `coeffSeries ℚ`. -/
private theorem mer_and_coeff_rat_of_mf {k : ℤ} (M : ModularForm Γ₃₇ k) (MZ : ℤ⟦X⟧)
    (hM : PowerSeries.map (Int.castRingHom ℂ) MZ = qExpansion 1 M) :
    MeromorphicAt (cuspFunction 1 M) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 M ∈ coeffSeries ℚ := by
  have han : AnalyticAt ℂ (cuspFunction 1 M) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero M one_pos (one_mem_strictPeriods_Gamma0_map 37)
  refine ⟨han.meromorphicAt, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han, ← hM]
  refine ⟨(PowerSeries.map (Int.castRingHom ℚ) MZ : LaurentSeries ℚ), ?_⟩
  ext n
  simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, PowerSeries.coeff_coe]
  split_ifs with hn
  · simp
  · simp [PowerSeries.coeff_map]

private theorem mer_and_coeff_rat_div {F G : ℍ → ℂ}
    (hF : MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 (F / G)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (F / G) ∈ coeffSeries ℚ := by
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div hF.1 hG.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_div hF.1 hG.1]
  exact coeffSeries_rat_div hF.2 hG.2

private theorem mer_and_coeff_rat_add {F G : ℍ → ℂ}
    (hF : MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 (F + G)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (F + G) ∈ coeffSeries ℚ := by
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add hF.1 hG.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_add hF.1 hG.1]
  exact add_mem hF.2 hG.2

private theorem mer_and_coeff_rat_sub {F G : ℍ → ℂ}
    (hF : MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 (F - G)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (F - G) ∈ coeffSeries ℚ := by
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_sub hF.1 hG.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_sub hF.1 hG.1]
  exact coeffSeries_rat_sub hF.2 hG.2

private theorem mer_and_coeff_rat_mul {F G : ℍ → ℂ}
    (hF : MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 (F * G)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (F * G) ∈ coeffSeries ℚ := by
  refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul hF.1 hG.1, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul hF.1 hG.1]
  exact mul_mem hF.2 hG.2

private theorem mer_and_coeff_rat_const (c : ℚ) :
    MeromorphicAt (cuspFunction 1 (fun _ : ℍ ↦ (c : ℂ))) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun _ : ℍ ↦ (c : ℂ)) ∈ coeffSeries ℚ :=
  ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _, coeffSeries_rat_const c⟩

private theorem mer_and_coeff_rat_of_eventuallyEq {F G : ℍ → ℂ}
    (hFG : F =ᶠ[atImInfty] G)
    (hG : MeromorphicAt (cuspFunction 1 G) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 G ∈ coeffSeries ℚ) :
    MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ := by
  have hcf : cuspFunction 1 F =ᶠ[𝓝[≠] 0] cuspFunction 1 G := by
    filter_upwards [self_mem_nhdsWithin,
      (UpperHalfPlane.tendsto_comap_im_ofComplex.comp
        (Function.Periodic.invQParam_tendsto one_pos)).eventually hFG] with q hq hq'
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq]
    exact hq'
  refine ⟨hG.1.congr hcf.symm, ?_⟩
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq one_pos hFG]
  exact hG.2

private theorem mdiff_modularForm37 {k : ℤ} (M : ModularForm Γ₃₇ k) : MDiff (⇑M) := M.holo'

private theorem inv_div_modularForm37 {k : ℤ} (M N : ModularForm Γ₃₇ k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 37) (τ : ℍ) : M (γ • τ) / N (γ • τ) = M τ / N τ := by
  rw [apply_smul M hγ, apply_smul N hγ]
  have hd : denom γ τ ^ k ≠ 0 := zpow_ne_zero k (denom_ne_zero γ τ)
  field_simp [hd]

/-! ## The eta unit `t(τ) = η(τ)²/η(37τ)²` and denominator `d(τ) = t(τ) + 1` -/

/-- `t(τ) = η(τ)² / η(37τ)² = η₁(τ) / η₀(τ)`. -/
def t37 (τ : ℍ) : ℂ := eta1F τ / eta0F τ

/-- The denominator `d(τ) = t(τ) + 1` for 37b1. -/
def d37b (τ : ℍ) : ℂ := t37 τ + 1

theorem t37_eq_etaSq (τ : ℍ) : t37 τ = etaSq τ / etaSq (scaleGL 37 • τ) := by
  rw [t37, eta1F_apply, eta0F_apply]
  have hb := etaSq_scale_ne_zero τ
  field_simp [hb]

theorem t37_ne_zero (τ : ℍ) : t37 τ ≠ 0 := by
  rw [t37_eq_etaSq]
  exact div_ne_zero (etaSq_ne_zero' τ) (etaSq_scale_ne_zero τ)

private theorem fricke37_eq_S_scale (τ : ℍ) :
    fricke 37 τ = ModularGroup.S • (scaleGL 37 • τ) := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, UpperHalfPlane.coe_specialLinearGroup_apply, coe_scaleGL_smul]
  simp [ModularGroup.coe_S, div_eq_mul_inv]

private theorem scale_fricke37_eq_S (τ : ℍ) :
    scaleGL 37 • fricke 37 τ = ModularGroup.S • τ := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_fricke, UpperHalfPlane.coe_specialLinearGroup_apply]
  have h37 : (37 : ℂ) ≠ 0 := by norm_num
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  simp [ModularGroup.coe_S]
  field_simp

/-- **`t(w₃₇ τ) = 37 / t(τ)`**, from `etaSq_smul ModularGroup.S`. -/
theorem t37_fricke (τ : ℍ) : t37 (fricke 37 τ) = 37 / t37 τ := by
  rw [t37_eq_etaSq, t37_eq_etaSq, scale_fricke37_eq_S, fricke37_eq_S_scale,
    etaSq_smul ModularGroup.S (scaleGL 37 • τ), etaSq_smul ModularGroup.S τ]
  have hζ : ZMod.stdAddChar (etaSqExp ModularGroup.S) ≠ 0 := by
    intro h0
    have h := etaSq_smul ModularGroup.S τ
    rw [h0, zero_mul, zero_mul] at h
    exact etaSq_ne_zero' (ModularGroup.S • τ) h
  have hd1 : denom ModularGroup.S ((scaleGL 37 • τ : ℍ) : ℂ) = 37 * (τ : ℂ) := by
    rw [ModularGroup.denom_apply, coe_scaleGL_smul]
    simp [ModularGroup.coe_S]
  have hd2 : denom ModularGroup.S τ = (τ : ℂ) := by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.coe_S]
  rw [hd1, hd2]
  have ha := etaSq_ne_zero' τ
  have hb := etaSq_scale_ne_zero τ
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp [hζ, ha, hb, hτ]

theorem t37_mul_fricke (τ : ℍ) : t37 τ * t37 (fricke 37 τ) = 37 := by
  rw [t37_fricke]
  exact mul_div_cancel₀ _ (t37_ne_zero τ)

private theorem mer_and_coeff_t37 :
    MeromorphicAt (cuspFunction 1 t37) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 t37 ∈ coeffSeries ℚ :=
  mer_and_coeff_rat_div
    (mer_and_coeff_rat_of_mf eta1F (etaSeries 1 11) (map_etaSeries 1 11 rfl))
    (mer_and_coeff_rat_of_mf eta0F (etaSeries 0 12) (map_etaSeries 0 12 rfl))

theorem isGamma0Fn_t37 : IsGamma0Fn 37 ℚ t37 where
  mdiff := (mdiff_modularForm37 eta1F).div (mdiff_modularForm37 eta0F)
    (fun τ ↦ etaForm_ne_zero 0 12 rfl τ)
  inv γ hγ τ := inv_div_modularForm37 eta1F eta0F hγ τ
  mer := mer_and_coeff_t37.1
  coeff := mer_and_coeff_t37.2
  mer_fricke := by
    have h : t37 ∘ fricke 37 = (fun _ : ℍ ↦ ((37 : ℚ) : ℂ)) / t37 := by
      funext τ; simp [Function.comp_apply, t37_fricke]
    rw [h]
    exact (mer_and_coeff_rat_div (mer_and_coeff_rat_const 37) mer_and_coeff_t37).1
  coeff_fricke := by
    have h : t37 ∘ fricke 37 = (fun _ : ℍ ↦ ((37 : ℚ) : ℂ)) / t37 := by
      funext τ; simp [Function.comp_apply, t37_fricke]
    rw [h]
    exact (mer_and_coeff_rat_div (mer_and_coeff_rat_const 37) mer_and_coeff_t37).2

theorem isGamma0Fn_d37b : IsGamma0Fn 37 ℚ d37b :=
  isGamma0Fn_t37.add (IsGamma0Fn.const 1)

theorem D2F_eq (τ : ℍ) : D2F τ = d37b τ ^ 2 * etaForm 9 3 (by norm_num) τ := by
  have h11 : etaForm 11 1 (by norm_num) τ = t37 τ ^ 2 * etaForm 9 3 (by norm_num) τ := by
    rw [etaForm_eq_etaSq, etaForm_eq_etaSq, t37_eq_etaSq]
    have hb := etaSq_scale_ne_zero τ
    field_simp [hb]
  have h10 : etaForm 10 2 (by norm_num) τ = t37 τ * etaForm 9 3 (by norm_num) τ := by
    rw [etaForm_eq_etaSq, etaForm_eq_etaSq, t37_eq_etaSq]
    have hb := etaSq_scale_ne_zero τ
    field_simp [hb]
  have hD : D2F τ = etaForm 11 1 (by norm_num) τ + 2 * etaForm 10 2 (by norm_num) τ +
      etaForm 9 3 (by norm_num) τ := rfl
  rw [hD, h11, h10, d37b]
  ring

theorem D3F_eq (τ : ℍ) : D3F τ = d37b τ ^ 3 * etaForm 8 4 (by norm_num) τ := by
  have h11 : etaForm 11 1 (by norm_num) τ = t37 τ ^ 3 * etaForm 8 4 (by norm_num) τ := by
    rw [etaForm_eq_etaSq, etaForm_eq_etaSq, t37_eq_etaSq]
    have hb := etaSq_scale_ne_zero τ
    field_simp [hb]
  have h10 : etaForm 10 2 (by norm_num) τ = t37 τ ^ 2 * etaForm 8 4 (by norm_num) τ := by
    rw [etaForm_eq_etaSq, etaForm_eq_etaSq, t37_eq_etaSq]
    have hb := etaSq_scale_ne_zero τ
    field_simp [hb]
  have h9 : etaForm 9 3 (by norm_num) τ = t37 τ * etaForm 8 4 (by norm_num) τ := by
    rw [etaForm_eq_etaSq, etaForm_eq_etaSq, t37_eq_etaSq]
    have hb := etaSq_scale_ne_zero τ
    field_simp [hb]
  have hD : D3F τ = etaForm 11 1 (by norm_num) τ + 3 * etaForm 10 2 (by norm_num) τ +
      3 * etaForm 9 3 (by norm_num) τ + etaForm 8 4 (by norm_num) τ := rfl
  rw [hD, h11, h10, h9, d37b]
  ring

/-! ## Holomorphic weighted coordinates `A37b` and `C37b` -/

/-- Weighted `x`-coordinate `A = x_b · (t + 1)² = (MA_scaledF / denA) / η_{9,3}`. -/
def A37b (τ : ℍ) : ℂ := (MA_scaledF τ / (denA : ℂ)) / etaForm 9 3 (by norm_num) τ

/-- Weighted `y`-coordinate `C = y_b · (t + 1)³ = ((MC_scaledF / denC) / η_{8,4} − d³) / 2`. -/
def C37b (τ : ℍ) : ℂ :=
  ((MC_scaledF τ / (denC : ℂ)) / etaForm 8 4 (by norm_num) τ - d37b τ ^ 3) / 2

theorem FbF_mul_A37b (τ : ℍ) : FbF τ * A37b τ = GbF τ * d37b τ ^ 2 := by
  have hden : (denA : ℂ) ≠ 0 := by norm_num [denA]
  have heta : etaForm 9 3 (by norm_num) τ ≠ 0 := etaForm_ne_zero 9 3 (by norm_num) τ
  have hMA := apply_MA τ
  rw [D2F_eq] at hMA
  rw [A37b]
  field_simp [hden, heta]
  linear_combination hMA

theorem FbF_sq_phibF_mul_two_C37b (τ : ℍ) :
    FbF τ ^ 2 * phibF τ * (2 * C37b τ + d37b τ ^ 3) = 2 * hbF τ * d37b τ ^ 3 := by
  have hden : (denC : ℂ) ≠ 0 := by norm_num [denC]
  have heta : etaForm 8 4 (by norm_num) τ ≠ 0 := etaForm_ne_zero 8 4 (by norm_num) τ
  have hMC := apply_MC τ
  rw [D3F_eq] at hMC
  rw [C37b]
  have h2C : 2 * (((MC_scaledF τ / (denC : ℂ)) / etaForm 8 4 (by norm_num) τ - d37b τ ^ 3) / 2) +
      d37b τ ^ 3 = (MC_scaledF τ / (denC : ℂ)) / etaForm 8 4 (by norm_num) τ := by ring
  rw [h2C]
  field_simp [hden, heta]
  push_cast at hMC
  linear_combination hMC

theorem A37b_eq_on_U37 {z : ℂ} (hz : z ∈ U37) :
    A37b (ofComplex z) = (pU z - 1 / 3) * d37b (ofComplex z) ^ 2 := by
  obtain ⟨hF, -, -⟩ := mem_U37 hz
  have h := FbF_mul_A37b (ofComplex z)
  simp only [pU, add_sub_cancel_right]
  field_simp [hF]
  linear_combination h

theorem C37b_eq_on_U37 {z : ℂ} (hz : z ∈ U37) :
    2 * C37b (ofComplex z) + d37b (ofComplex z) ^ 3 = qU z * d37b (ofComplex z) ^ 3 := by
  obtain ⟨hF, hφ, -⟩ := mem_U37 hz
  have h := FbF_sq_phibF_mul_two_C37b (ofComplex z)
  simp only [qU]
  field_simp [hF, hφ]
  linear_combination h

theorem mdiff_A37b : MDiff A37b :=
  ((mdiff_modularForm37 MA_scaledF).div mdifferentiable_const
    (fun _ ↦ by norm_num [denA])).div (mdiff_modularForm37 (etaForm 9 3 (by norm_num)))
    (fun τ ↦ etaForm_ne_zero 9 3 (by norm_num) τ)

theorem mdiff_C37b : MDiff C37b :=
  ((((mdiff_modularForm37 MC_scaledF).div mdifferentiable_const
    (fun _ ↦ by norm_num [denC])).div (mdiff_modularForm37 (etaForm 8 4 (by norm_num)))
    (fun τ ↦ etaForm_ne_zero 8 4 (by norm_num) τ)).sub
    (isGamma0Fn_d37b.pow 3).mdiff).div mdifferentiable_const (fun _ ↦ two_ne_zero)

theorem A37b_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) (τ : ℍ) : A37b (γ • τ) = A37b τ := by
  simp only [A37b]
  have h := inv_div_modularForm37 MA_scaledF (etaForm 9 3 (by norm_num)) hγ τ
  have hden : (denA : ℂ) ≠ 0 := by norm_num [denA]
  have heta1 := etaForm_ne_zero 9 3 (by norm_num) (γ • τ)
  have heta2 := etaForm_ne_zero 9 3 (by norm_num) τ
  rw [div_right_comm, h, div_right_comm]

theorem C37b_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) (τ : ℍ) : C37b (γ • τ) = C37b τ := by
  simp only [C37b]
  have h := inv_div_modularForm37 MC_scaledF (etaForm 8 4 (by norm_num)) hγ τ
  rw [isGamma0Fn_d37b.inv γ hγ τ, div_right_comm, h, div_right_comm]

private theorem mer_and_coeff_A37b :
    MeromorphicAt (cuspFunction 1 A37b) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 A37b ∈ coeffSeries ℚ := by
  have h : A37b = ((⇑MA_scaledF) / (fun _ : ℍ ↦ ((denA : ℚ) : ℂ))) /
      (⇑(etaForm 9 3 (by norm_num))) := by
    funext τ; simp [A37b]
  rw [h]
  exact mer_and_coeff_rat_div
    (mer_and_coeff_rat_div (mer_and_coeff_rat_of_mf MA_scaledF MA_scaledPS map_MA_scaled)
      (mer_and_coeff_rat_const denA))
    (mer_and_coeff_rat_of_mf (etaForm 9 3 (by norm_num)) (etaSeries 9 3)
      (map_etaSeries 9 3 (by norm_num)))

private theorem mer_and_coeff_C37b :
    MeromorphicAt (cuspFunction 1 C37b) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C37b ∈ coeffSeries ℚ := by
  have hd3 : MeromorphicAt (cuspFunction 1 (d37b ^ 3)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (d37b ^ 3) ∈ coeffSeries ℚ :=
    ⟨(isGamma0Fn_d37b.pow 3).mer, (isGamma0Fn_d37b.pow 3).coeff⟩
  have h : C37b = ((((⇑MC_scaledF) / (fun _ : ℍ ↦ ((denC : ℚ) : ℂ))) /
      (⇑(etaForm 8 4 (by norm_num)))) - d37b ^ 3) / (fun _ : ℍ ↦ ((2 : ℚ) : ℂ)) := by
    funext τ; simp [C37b]
  rw [h]
  exact mer_and_coeff_rat_div
    (mer_and_coeff_rat_sub
      (mer_and_coeff_rat_div
        (mer_and_coeff_rat_div (mer_and_coeff_rat_of_mf MC_scaledF MC_scaledPS map_MC_scaled)
          (mer_and_coeff_rat_const denC))
        (mer_and_coeff_rat_of_mf (etaForm 8 4 (by norm_num)) (etaSeries 8 4)
          (map_etaSeries 8 4 (by norm_num))))
      hd3)
    (mer_and_coeff_rat_const 2)

/-! ## Pole orders at `i∞` and `c ∈ Λ_{37b1}` in `exists_lift37b` -/

private theorem orderTop_div_of_mf {k : ℤ} (N M : ModularForm Γ₃₇ k) (NZ MZ : ℤ⟦X⟧)
    {a b : ℕ}
    (hN : PowerSeries.map (Int.castRingHom ℂ) NZ = qExpansion 1 N)
    (hM : PowerSeries.map (Int.castRingHom ℂ) MZ = qExpansion 1 M)
    (hN0 : ∀ i < a, PowerSeries.coeff i NZ = 0) (hNa : PowerSeries.coeff a NZ ≠ 0)
    (hM0 : ∀ j < b, PowerSeries.coeff j MZ = 0) (hMb : PowerSeries.coeff b MZ ≠ 0) :
    meromorphicOrderAt (cuspFunction 1 (fun τ ↦ N τ / M τ)) 0 = ((a : ℤ) - (b : ℤ) : ℤ) := by
  have hanN := ModularFormClass.analyticAt_cuspFunction_zero N one_pos
    (one_mem_strictPeriods_Gamma0_map 37)
  have hanM := ModularFormClass.analyticAt_cuspFunction_zero M one_pos
    (one_mem_strictPeriods_Gamma0_map 37)
  have hmer : MeromorphicAt (cuspFunction 1 (fun τ ↦ N τ / M τ)) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div hanN.meromorphicAt hanM.meromorphicAt
  rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmer,
    show (fun τ ↦ N τ / M τ) = (⇑N) / (⇑M) from rfl,
    TauCeti.UpperHalfPlane.laurentQExpansion_div hanN.meromorphicAt hanM.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hanN,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hanM, ← hN, ← hM]
  set NC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) NZ
  set MC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) MZ
  have hordN : (NC : LaurentSeries ℂ).orderTop = ((a : ℤ) : WithTop ℤ) :=
    orderTop_powerSeries_coe_eq (d := a)
      (fun k hk ↦ by simp [NC, PowerSeries.coeff_map, hN0 k hk])
      (by simp [NC, PowerSeries.coeff_map, hNa])
  have hordM : (MC : LaurentSeries ℂ).orderTop = ((b : ℤ) : WithTop ℤ) :=
    orderTop_powerSeries_coe_eq (d := b)
      (fun k hk ↦ by simp [MC, PowerSeries.coeff_map, hM0 k hk])
      (by simp [MC, PowerSeries.coeff_map, hMb])
  have hMC_ne : (MC : LaurentSeries ℂ) ≠ 0 :=
    HahnSeries.orderTop_ne_top.mp (by rw [hordM]; exact WithTop.coe_ne_top)
  have hmul : ((NC : LaurentSeries ℂ) / (MC : LaurentSeries ℂ)) * (MC : LaurentSeries ℂ) =
      (NC : LaurentSeries ℂ) := div_mul_cancel₀ _ hMC_ne
  have hord_mul := congrArg HahnSeries.orderTop hmul
  rw [HahnSeries.orderTop_mul, hordM, hordN] at hord_mul
  cases hq : ((NC : LaurentSeries ℂ) / (MC : LaurentSeries ℂ)).orderTop with
  | top => rw [hq] at hord_mul; simp at hord_mul
  | coe m =>
    rw [hq] at hord_mul
    have hm : m + (b : ℤ) = (a : ℤ) := WithTop.coe_inj.mp hord_mul
    exact congrArg (WithTop.some : ℤ → WithTop ℤ) (by omega)

private theorem tendsto_cobounded_of_div_mf {k : ℤ} (N M : ModularForm Γ₃₇ k) (NZ MZ : ℤ⟦X⟧)
    {a b : ℕ} (hab : a < b)
    (hN : PowerSeries.map (Int.castRingHom ℂ) NZ = qExpansion 1 N)
    (hM : PowerSeries.map (Int.castRingHom ℂ) MZ = qExpansion 1 M)
    (hN0 : ∀ i < a, PowerSeries.coeff i NZ = 0) (hNa : PowerSeries.coeff a NZ ≠ 0)
    (hM0 : ∀ j < b, PowerSeries.coeff j MZ = 0) (hMb : PowerSeries.coeff b MZ ≠ 0) :
    Tendsto (fun τ : ℍ ↦ N τ / M τ) atImInfty (Bornology.cobounded ℂ) := by
  have hord := orderTop_div_of_mf N M NZ MZ hN hM hN0 hNa hM0 hMb
  have h1 := tendsto_cobounded_of_meromorphicOrderAt_neg (by
    rw [hord]
    exact WithTop.coe_lt_coe.mpr (by omega))
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
       Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
  have hper : Function.Periodic ((fun τ ↦ N τ / M τ) ∘ ofComplex) 1 :=
    periodic_of_Gamma0_inv 37 fun γ hγ τ ↦ inv_div_modularForm37 N M hγ τ
  exact (h1.comp hq).congr fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper

theorem tendsto_GbF_div_FbF :
    Tendsto (fun τ : ℍ ↦ GbF τ / FbF τ) atImInfty (Bornology.cobounded ℂ) :=
  tendsto_cobounded_of_div_mf GbF FbF Gb Fb (a := 3) (b := 5) (by norm_num)
    map_Gb map_Fb (fun _ hi ↦ coeff_Gb_lt hi) (by rw [coeff_three_Gb]; norm_num)
    (fun _ hj ↦ coeff_Fb_lt hj) (by rw [coeff_five_Fb]; norm_num)

private theorem coeff_etaSeries_lt (a b : ℕ) {i : ℕ} (hi : i < 37 - 3 * a) :
    PowerSeries.coeff i (etaSeries a b) = 0 := by
  rw [etaSeries, mul_assoc]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi

private theorem coeff_etaSeries_lead (a b : ℕ) :
    PowerSeries.coeff (37 - 3 * a) (etaSeries a b) = 1 := by
  rw [etaSeries, mul_assoc]
  have h := coeff_X_pow_mul
    (pentagonalSeries ℤ ^ (2 * a) * (PowerSeries.expand 37 (by norm_num) (pentagonalSeries ℤ)) ^ (2 * b))
    (37 - 3 * a) 0
  simp only [zero_add] at h
  rw [h, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow]
  have hp0 : constantCoeff (pentagonalSeries ℤ) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have h0 : (0 : ℕ) = pentagonal 0 := by simp [pentagonal_def]
    rw [h0, coeff_pentagonalSeries_pentagonal]
    simp
  have hex0 : constantCoeff (PowerSeries.expand 37 (by norm_num) (pentagonalSeries ℤ)) = 1 := by
    rw [PowerSeries.constantCoeff_expand, hp0]
  rw [hp0, hex0, one_pow, one_pow, one_mul]

theorem tendsto_t37 : Tendsto t37 atImInfty (Bornology.cobounded ℂ) :=
  tendsto_cobounded_of_div_mf eta1F eta0F (etaSeries 1 11) (etaSeries 0 12) (a := 34) (b := 37)
    (by norm_num) (map_etaSeries 1 11 rfl) (map_etaSeries 0 12 rfl)
    (fun _ hi ↦ coeff_etaSeries_lt 1 11 hi) (by rw [coeff_etaSeries_lead 1 11]; norm_num)
    (fun _ hj ↦ coeff_etaSeries_lt 0 12 hj) (by rw [coeff_etaSeries_lead 0 12]; norm_num)

theorem tendsto_eichler_cusp37b : Tendsto (eichler cusp37b) atImInfty (𝓝 0) :=
  isZeroAtImInfty_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex cusp37b (one_mem_strictPeriods_Gamma0_map 37))
    (ModularFormClass.holo cusp37b) (ModularFormClass.bdd_at_infty cusp37b) 0

/-- **The integration constant of `exists_lift37b` lies in `Λ_{37b1}`**:
`(℘, ℘′)(𝓔_{f_b}(τ)) = (pU τ, qU τ)` on `U37`. -/
theorem lift37b_zero : ∀ z ∈ U37, eU z ∉ (periodPair E37bQ).lattice ∧
    ℘[periodPair E37bQ] (eU z) = pU z ∧ ℘'[periodPair E37bQ] (eU z) = qU z := by
  set Λ := periodPair E37bQ
  obtain ⟨c, hc⟩ := exists_lift37b
  have hcΛ : c ∈ Λ.lattice := by
    by_contra hcn
    have h0 : Tendsto (fun τ : ℍ ↦ eichler cusp37b τ + c) atImInfty (𝓝 c) := by
      simpa using tendsto_eichler_cusp37b.add_const c
    have h1 := ((Λ.analyticOnNhd_weierstrassP c hcn).continuousAt.tendsto.comp h0).norm
    have hU_ev : ∀ᶠ τ : ℍ in atImInfty, (τ : ℂ) ∈ U37 := by
      filter_upwards [eventually_ne_zero_atImInfty FbF qExpansion_FbF_ne_zero,
        eventually_ne_zero_atImInfty phibF qExpansion_phibF_ne_zero,
        eventually_ne_zero_atImInfty hbF qExpansion_hbF_ne_zero] with τ h1 h2 h3
      exact mem_U37_coe.mpr ⟨h1, h2, h3⟩
    have hev : ∀ᶠ τ : ℍ in atImInfty,
        ‖℘[Λ] (eichler cusp37b τ + c)‖ = ‖GbF τ / FbF τ + 1 / 3‖ := by
      filter_upwards [hU_ev] with τ hτ
      have h := (hc (τ : ℂ) hτ).2.1
      simp only [eU, pU, Function.comp_apply, ofComplex_apply] at h
      rw [h]
    have h2 : Tendsto (fun τ : ℍ ↦ ‖GbF τ / FbF τ + 1 / 3‖) atImInfty (𝓝 ‖℘[Λ] c‖) :=
      h1.congr' hev
    have hp_cob : Tendsto (fun τ : ℍ ↦ ‖GbF τ / FbF τ + 1 / 3‖) atImInfty atTop := by
      have hG := tendsto_norm_atTop_iff_cobounded.mpr tendsto_GbF_div_FbF
      have hle : ∀ τ : ℍ, ‖GbF τ / FbF τ‖ - ‖(1 / 3 : ℂ)‖ ≤ ‖GbF τ / FbF τ + 1 / 3‖ := fun τ ↦ by
        have htri := norm_sub_le (GbF τ / FbF τ + 1 / 3) (1 / 3 : ℂ)
        rw [add_sub_cancel_right] at htri
        linarith
      exact tendsto_atTop_mono hle (hG.atTop_add tendsto_const_nhds)
    exact not_tendsto_atTop_of_tendsto_nhds h2 hp_cob
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hc z hz
  refine ⟨fun hmem ↦ h1 (add_mem hmem hcΛ), ?_, ?_⟩
  · exact (Λ.weierstrassP_add_coe (eU z) ⟨c, hcΛ⟩).symm.trans h2
  · exact (Λ.derivWeierstrassP_add_coe (eU z) ⟨c, hcΛ⟩).symm.trans h3

/-! ## Density of `U37`, weighted equation on `ℍ`, and agreement with `bridge37b.param` -/

theorem mem_closure_U37 (τ : ℍ) : (τ : ℂ) ∈ closure U37 := by
  by_contra hnot
  rw [mem_closure_iff_nhds] at hnot
  push Not at hnot
  obtain ⟨t, ht, hdisj⟩ := hnot
  have h0_ev : gU =ᶠ[𝓝 (τ : ℂ)] 0 := by
    filter_upwards [ht, isOpen_upper.mem_nhds τ.im_pos] with z hzt hzim
    by_contra hgne
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzt, hzim, hgne⟩
  have h0_all : EqOn gU 0 {z : ℂ | 0 < z.im} :=
    analyticOnNhd_gU.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected τ.im_pos h0_ev
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U37
  exact hτ₀.2 (h0_all hτ₀.1)

private theorem continuousAt_comp_ofComplex {F : ℍ → ℂ} (hF : MDiff F) (τ : ℍ) :
    ContinuousAt (F ∘ ofComplex) (τ : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_upper (τ : ℂ) τ.im_pos).continuousAt

/-- **Weighted Weierstrass equation for 37b1 on all of `ℍ`.** -/
theorem weighted_eq_37b (τ : ℍ) :
    C37b τ ^ 2 + (E37bQ.a₁ : ℂ) * A37b τ * C37b τ * d37b τ +
        (E37bQ.a₃ : ℂ) * C37b τ * d37b τ ^ 3 =
      A37b τ ^ 3 + (E37bQ.a₂ : ℂ) * A37b τ ^ 2 * d37b τ ^ 2 +
        (E37bQ.a₄ : ℂ) * A37b τ * d37b τ ^ 4 + (E37bQ.a₆ : ℂ) * d37b τ ^ 6 := by
  have hcoeffs : (E37bQ.a₁ : ℂ) = 0 ∧ (E37bQ.a₂ : ℂ) = 1 ∧ (E37bQ.a₃ : ℂ) = 1 ∧
      (E37bQ.a₄ : ℂ) = -23 ∧ (E37bQ.a₆ : ℂ) = -50 := by
    simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := hcoeffs
  rw [ha1, ha2, ha3, ha4, ha6]
  let lhs : ℂ → ℂ := fun z ↦
    (C37b ∘ ofComplex) z ^ 2 + (0 : ℂ) * (A37b ∘ ofComplex) z * (C37b ∘ ofComplex) z * (d37b ∘ ofComplex) z +
      (1 : ℂ) * (C37b ∘ ofComplex) z * (d37b ∘ ofComplex) z ^ 3
  let rhs : ℂ → ℂ := fun z ↦
    (A37b ∘ ofComplex) z ^ 3 + (1 : ℂ) * (A37b ∘ ofComplex) z ^ 2 * (d37b ∘ ofComplex) z ^ 2 +
      (-23 : ℂ) * (A37b ∘ ofComplex) z * (d37b ∘ ofComplex) z ^ 4 + (-50 : ℂ) * (d37b ∘ ofComplex) z ^ 6
  have hU : ∀ z ∈ U37, lhs z = rhs z := by
    intro z hz
    have hq := qU_sq hz
    rw [periodPair_g₂, periodPair_g₃, c₄_E37bQ, c₆_E37bQ] at hq
    have hA := A37b_eq_on_U37 hz
    have hC := C37b_eq_on_U37 hz
    simp only [lhs, rhs, Function.comp_apply]
    linear_combination (1 / 4 : ℂ) * (d37b (ofComplex z)) ^ 6 * hq +
      (1 / 4 : ℂ) * (2 * C37b (ofComplex z) + d37b (ofComplex z) ^ 3 + qU z * d37b (ofComplex z) ^ 3) * hC -
      (A37b (ofComplex z) ^ 2 + A37b (ofComplex z) * ((pU z - 1 / 3) * d37b (ofComplex z) ^ 2) +
        ((pU z - 1 / 3) * d37b (ofComplex z) ^ 2) ^ 2 +
        (A37b (ofComplex z) + (pU z - 1 / 3) * d37b (ofComplex z) ^ 2) * d37b (ofComplex z) ^ 2 -
        23 * d37b (ofComplex z) ^ 4) * hA
  have hA_c := continuousAt_comp_ofComplex mdiff_A37b τ
  have hC_c := continuousAt_comp_ofComplex mdiff_C37b τ
  have hd_c := continuousAt_comp_ofComplex isGamma0Fn_d37b.mdiff τ
  have hcont_l : ContinuousAt lhs (τ : ℂ) := by
    dsimp only [lhs]
    fun_prop
  have hcont_r : ContinuousAt rhs (τ : ℂ) := by
    dsimp only [rhs]
    fun_prop
  have : (𝓝[U37] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U37 τ)
  have heq := tendsto_nhds_unique
    ((hcont_l.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall hU))
    (hcont_r.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [lhs, rhs, Function.comp_apply, ofComplex_apply] using heq

/-- Wherever `d37b τ ≠ 0`, `𝓔_{f_b}(τ) ∉ Λ_{37b1}`. -/
theorem eichler_notMem_of_d37b_ne_zero {τ : ℍ} (hd : d37b τ ≠ 0) :
    eichler cusp37b τ ∉ (periodPair E37bQ).lattice := by
  set Λ := periodPair E37bQ
  intro hmem
  set l : ℂ := eichler cusp37b τ
  let δ : ℂ → ℂ := fun w ↦ eU w - l
  have he_cont : ContinuousAt eU (τ : ℂ) := (hasDerivAt_eU τ.im_pos).continuousAt
  have hδ_cont : ContinuousAt δ (τ : ℂ) := he_cont.sub continuousAt_const
  have hδ0 : δ (τ : ℂ) = 0 := by simp [δ, eU, l, ofComplex_apply]
  have hPex : ContinuousAt (fun w ↦ Λ.weierstrassPExcept 0 (δ w)) (τ : ℂ) := by
    have h1 := (Λ.analyticAt_weierstrassPExcept (0 : ℂ)).continuousAt
    nth_rewrite 2 [← hδ0] at h1
    exact h1.comp hδ_cont
  have hA_cont := continuousAt_comp_ofComplex mdiff_A37b τ
  have hd_cont := continuousAt_comp_ofComplex isGamma0Fn_d37b.mdiff τ
  have hd2_ne : (d37b ∘ ofComplex) (τ : ℂ) ^ 2 ≠ 0 := by
    simpa [Function.comp_apply, ofComplex_apply] using pow_ne_zero 2 hd
  have hLHS_tend : Tendsto (fun w ↦ δ w ^ 2 * ((A37b ∘ ofComplex) w / (d37b ∘ ofComplex) w ^ 2 + 1 / 3))
      (𝓝[U37] (τ : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt
        (fun w ↦ δ w ^ 2 * ((A37b ∘ ofComplex) w / (d37b ∘ ofComplex) w ^ 2 + 1 / 3)) (τ : ℂ) :=
      (hδ_cont.pow 2).mul ((hA_cont.div (hd_cont.pow 2) hd2_ne).add continuousAt_const)
    have hval : δ (τ : ℂ) ^ 2 * ((A37b ∘ ofComplex) (τ : ℂ) / (d37b ∘ ofComplex) (τ : ℂ) ^ 2 + 1 / 3) = 0 := by
      rw [hδ0]; ring
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hRHS_tend : Tendsto (fun w ↦ 1 + δ w ^ 2 * Λ.weierstrassPExcept 0 (δ w))
      (𝓝[U37] (τ : ℂ)) (𝓝 1) := by
    have hc : ContinuousAt (fun w ↦ 1 + δ w ^ 2 * Λ.weierstrassPExcept 0 (δ w)) (τ : ℂ) :=
      continuousAt_const.add ((hδ_cont.pow 2).mul hPex)
    have hval : 1 + δ (τ : ℂ) ^ 2 * Λ.weierstrassPExcept 0 (δ (τ : ℂ)) = 1 := by
      rw [hδ0]; ring
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := U37))
    rwa [hval] at h
  have hd_ne_ev : ∀ᶠ w in 𝓝 (τ : ℂ), d37b (ofComplex w) ≠ 0 :=
    hd_cont.eventually_ne (by simpa [Function.comp_apply, ofComplex_apply] using hd)
  have hagree : ∀ᶠ w in 𝓝[U37] (τ : ℂ),
      δ w ^ 2 * ((A37b ∘ ofComplex) w / (d37b ∘ ofComplex) w ^ 2 + 1 / 3) =
        1 + δ w ^ 2 * Λ.weierstrassPExcept 0 (δ w) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hd_ne_ev] with w hw hdw
    obtain ⟨hnot, hwp, -⟩ := lift37b_zero w hw
    have hδw_ne : δ w ≠ 0 := fun h0 ↦ hnot (by
      have : eU w = l := sub_eq_zero.mp h0
      rwa [this])
    have hwp_eq : ℘[Λ] (eU w) = (δ w ^ 2)⁻¹ + Λ.weierstrassPExcept 0 (δ w) := by
      have h1 : ℘[Λ] (eU w) = ℘[Λ] (δ w) := by
        have hadd : δ w + ((⟨l, hmem⟩ : Λ.lattice) : ℂ) = eU w := sub_add_cancel (eU w) l
        rw [← hadd, Λ.weierstrassP_add_coe (δ w) ⟨l, hmem⟩]
      have h2 := Λ.weierstrassPExcept_add ⟨0, Λ.lattice.zero_mem⟩ (δ w)
      simp only [sub_zero, one_div] at h2
      rw [h1, ← h2]
      ring
    have hA := A37b_eq_on_U37 hw
    have hp_eq : (A37b ∘ ofComplex) w / (d37b ∘ ofComplex) w ^ 2 + 1 / 3 = ℘[Λ] (eU w) := by
      simp only [Function.comp_apply]
      rw [hwp, hA]
      field_simp [hdw]
      ring
    rw [hp_eq, hwp_eq]
    field_simp [hδw_ne]
  have : (𝓝[U37] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U37 τ)
  exact zero_ne_one (tendsto_nhds_unique (hLHS_tend.congr' hagree) hRHS_tend)

/-- **Agreement of `(A37b / d37b², C37b / d37b³)` with `bridge37b.param` wherever `d37b τ ≠ 0`.** -/
theorem param_eq_some_37b (τ : ℍ) (hd : d37b τ ≠ 0) :
    ∃ h : (E37bQ⁄ℂ).toAffine.Nonsingular (A37b τ / d37b τ ^ 2) (C37b τ / d37b τ ^ 3),
      bridge37b.param τ = .some (A37b τ / d37b τ ^ 2) (C37b τ / d37b τ ^ 3) h := by
  set Λ := periodPair E37bQ
  have hnot : eichler cusp37b τ ∉ Λ.lattice := eichler_notMem_of_d37b_ne_zero hd
  have heq : (E37bQ⁄ℂ).toAffine.Equation (A37b τ / d37b τ ^ 2) (C37b τ / d37b τ ^ 3) := by
    rw [Affine.equation_iff]
    have h := weighted_eq_37b τ
    simp only [E37bQ, curve37b1, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
      map_a₆, eq_ratCast] at h ⊢
    have hd2 : d37b τ ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have hd3 : d37b τ ^ 3 ≠ 0 := pow_ne_zero 3 hd
    field_simp [hd, hd2, hd3]
    linear_combination h
  have hns : (E37bQ⁄ℂ).toAffine.Nonsingular (A37b τ / d37b τ ^ 2) (C37b τ / d37b τ ^ 3) :=
    Affine.equation_iff_nonsingular.mp heq
  refine ⟨hns, ?_⟩
  rw [bridge37b.param_eq, bridge37b_f, expCurve_eq_some_iff E37bQ hns]
  have hb₂ : ((E37bQ.b₂ : ℚ) : ℂ) = 4 := by
    simp [E37bQ, curve37b1, WeierstrassCurve.baseChange, WeierstrassCurve.b₂]
  have ha₁ : ((E37bQ.a₁ : ℚ) : ℂ) = 0 := by
    simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
  have ha₃ : ((E37bQ.a₃ : ℚ) : ℂ) = 1 := by
    simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
  have he_cont : ContinuousAt eU (τ : ℂ) := (hasDerivAt_eU τ.im_pos).continuousAt
  have hA_cont := continuousAt_comp_ofComplex mdiff_A37b τ
  have hC_cont := continuousAt_comp_ofComplex mdiff_C37b τ
  have hd_cont := continuousAt_comp_ofComplex isGamma0Fn_d37b.mdiff τ
  have hd_ne_ev : ∀ᶠ w in 𝓝 (τ : ℂ), d37b (ofComplex w) ≠ 0 :=
    hd_cont.eventually_ne (by simpa [Function.comp_apply, ofComplex_apply] using hd)
  have : (𝓝[U37] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U37 τ)
  have hwp_cont : ContinuousAt (fun w ↦ ℘[Λ] (eU w)) (τ : ℂ) :=
    (Λ.analyticOnNhd_weierstrassP _ (by simpa [eU, ofComplex_apply] using hnot)).continuousAt.comp
      he_cont
  have hwp'_cont : ContinuousAt (fun w ↦ ℘'[Λ] (eU w)) (τ : ℂ) :=
    (Λ.differentiableOn_derivWeierstrassP.differentiableAt
      (Λ.isClosed_lattice.isOpen_compl.mem_nhds
        (by simpa [eU, ofComplex_apply] using hnot))).continuousAt.comp he_cont
  have hP : ℘[Λ] (eichler cusp37b τ) = A37b τ / d37b τ ^ 2 + 1 / 3 := by
    have hcont_r : ContinuousAt
        (fun w ↦ (A37b ∘ ofComplex) w / (d37b ∘ ofComplex) w ^ 2 + 1 / 3) (τ : ℂ) :=
      (hA_cont.div (hd_cont.pow 2)
        (by simpa [Function.comp_apply, ofComplex_apply] using pow_ne_zero 2 hd)).add
        continuousAt_const
    have hev : ∀ᶠ w in 𝓝[U37] (τ : ℂ),
        ℘[Λ] (eU w) = (A37b ∘ ofComplex) w / (d37b ∘ ofComplex) w ^ 2 + 1 / 3 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hd_ne_ev] with w hw hdw
      rw [(lift37b_zero w hw).2.1, Function.comp_apply, Function.comp_apply, A37b_eq_on_U37 hw]
      field_simp [hdw]
      ring
    have heq' := tendsto_nhds_unique
      ((hwp_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hcont_r.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [eU, Function.comp_apply, ofComplex_apply] using heq'
  have hP' : ℘'[Λ] (eichler cusp37b τ) = 2 * (C37b τ / d37b τ ^ 3) + 1 := by
    have hcont_r : ContinuousAt
        (fun w ↦ 2 * ((C37b ∘ ofComplex) w / (d37b ∘ ofComplex) w ^ 3) + 1) (τ : ℂ) :=
      (continuousAt_const.mul (hC_cont.div (hd_cont.pow 3)
        (by simpa [Function.comp_apply, ofComplex_apply] using pow_ne_zero 3 hd))).add
        continuousAt_const
    have hev : ∀ᶠ w in 𝓝[U37] (τ : ℂ),
        ℘'[Λ] (eU w) = 2 * ((C37b ∘ ofComplex) w / (d37b ∘ ofComplex) w ^ 3) + 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hd_ne_ev] with w hw hdw
      rw [(lift37b_zero w hw).2.2, Function.comp_apply, Function.comp_apply]
      have hC := C37b_eq_on_U37 hw
      field_simp [hdw]
      linear_combination -hC
    have heq' := tendsto_nhds_unique
      ((hwp'_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hcont_r.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [eU, Function.comp_apply, ofComplex_apply] using heq'
  refine ⟨hnot, ?_, ?_⟩
  · rw [hb₂, hP]; ring
  · rw [ha₁, ha₃, hP']; ring

/-! ## Fricke `q`-expansions of `A37b`, `C37b`, and the `DenomBridge` instance -/

private theorem eventually_d37b_ne_zero : ∀ᶠ τ : ℍ in atImInfty, d37b τ ≠ 0 := by
  have h := (tendsto_norm_atTop_iff_cobounded.mpr tendsto_t37).eventually_gt_atTop (1 : ℝ)
  filter_upwards [h] with τ hτ h0
  rw [d37b] at h0
  have ht : t37 τ = -1 := by linear_combination h0
  rw [ht, norm_neg, norm_one] at hτ
  linarith

private theorem eventually_d37b_fricke_ne_zero :
    ∀ᶠ τ : ℍ in atImInfty, d37b (fricke 37 τ) ≠ 0 := by
  have h := (tendsto_norm_atTop_iff_cobounded.mpr tendsto_t37).eventually_gt_atTop (37 : ℝ)
  filter_upwards [h] with τ hτ h0
  rw [d37b, t37_fricke] at h0
  have ht_ne : t37 τ ≠ 0 := t37_ne_zero τ
  have ht : t37 τ = -37 := by
    have h1 : 37 + t37 τ = 0 := by
      have := mul_eq_zero_of_left h0 (t37 τ)
      field_simp [ht_ne] at this
      exact this
    linear_combination h1
  rw [ht, norm_neg] at hτ
  norm_num at hτ

private theorem eventually_x37b_ne_eight :
    ∀ᶠ τ : ℍ in atImInfty, A37b τ / d37b τ ^ 2 ≠ 8 := by
  have h1 := (tendsto_norm_atTop_iff_cobounded.mpr tendsto_GbF_div_FbF).eventually_gt_atTop (8 : ℝ)
  filter_upwards [h1, eventually_ne_zero_atImInfty FbF qExpansion_FbF_ne_zero,
    eventually_d37b_ne_zero] with τ hτ hF hd h8
  have hA := FbF_mul_A37b τ
  have heq : A37b τ / d37b τ ^ 2 = GbF τ / FbF τ := by
    field_simp [hF, hd]
    linear_combination hA
  rw [heq] at h8
  rw [h8] at hτ
  norm_num at hτ

private theorem fricke_coords_eventuallyEq :
    ∀ᶠ τ : ℍ in atImInfty,
      let x := A37b τ / d37b τ ^ 2
      let y := C37b τ / d37b τ ^ 3
      let s := ((-y - 1) - 18) / (x - 8)
      let x' := s ^ 2 - 1 - x - 8
      let y' := -(s * (x' - x) + (-y - 1)) - 1
      A37b (fricke 37 τ) = x' * d37b (fricke 37 τ) ^ 2 ∧
        C37b (fricke 37 τ) = y' * d37b (fricke 37 τ) ^ 3 := by
  filter_upwards [eventually_d37b_ne_zero, eventually_d37b_fricke_ne_zero,
    eventually_x37b_ne_eight] with τ hd hdf hx8
  obtain ⟨h1, e1⟩ := param_eq_some_37b τ hd
  obtain ⟨h2, e2⟩ := param_eq_some_37b (fricke 37 τ) hdf
  have hfr := fricke37b.param_fricke τ
  rw [fricke37b_T₀_eq, e1, e2, neg_one_zsmul] at hfr
  have hns8 : (E37bQ⁄ℂ).toAffine.Nonsingular (8 : ℂ) (18 : ℂ) := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    simp [E37bQ, curve37b1, WeierstrassCurve.baseChange]
    norm_num
  have hP8 : ratPointC E37bQ P8 = Affine.Point.some (8 : ℂ) (18 : ℂ) hns8 :=
    (ratPointC_some nonsingular_eight_eighteen hns8 (by norm_num) (by norm_num)).symm
  rw [hP8, Affine.Point.neg_some] at hfr
  have hne : A37b τ / d37b τ ^ 2 ≠ (8 : ℂ) := hx8
  rw [Affine.Point.add_of_X_ne hne, Affine.Point.some.injEq] at hfr
  obtain ⟨hx', hy'⟩ := hfr
  obtain ⟨ha1, ha2, ha3, -, -⟩ := E37bC_coeffs
  simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.slope_of_X_ne hne, Affine.negY,
    ha1, ha2, ha3, zero_mul, sub_zero] at hx' hy'
  have hdf2 : d37b (fricke 37 τ) ^ 2 ≠ 0 := pow_ne_zero 2 hdf
  have hdf3 : d37b (fricke 37 τ) ^ 3 ≠ 0 := pow_ne_zero 3 hdf
  constructor
  · have := congrArg (· * d37b (fricke 37 τ) ^ 2) hx'
    rw [div_mul_cancel₀ _ hdf2] at this
    convert this using 2
    ring
  · have := congrArg (· * d37b (fricke 37 τ) ^ 3) hy'
    rw [div_mul_cancel₀ _ hdf3] at this
    convert this using 2
    ring

private theorem mer_and_coeff_A37b_C37b_fricke :
    (MeromorphicAt (cuspFunction 1 (A37b ∘ fricke 37)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (A37b ∘ fricke 37) ∈ coeffSeries ℚ) ∧
    (MeromorphicAt (cuspFunction 1 (C37b ∘ fricke 37)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (C37b ∘ fricke 37) ∈ coeffSeries ℚ) := by
  have hd : MeromorphicAt (cuspFunction 1 d37b) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 d37b ∈ coeffSeries ℚ :=
    ⟨isGamma0Fn_d37b.mer, isGamma0Fn_d37b.coeff⟩
  have hdf : MeromorphicAt (cuspFunction 1 (d37b ∘ fricke 37)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (d37b ∘ fricke 37) ∈ coeffSeries ℚ :=
    ⟨isGamma0Fn_d37b.mer_fricke, isGamma0Fn_d37b.coeff_fricke⟩
  have hd2 := mer_and_coeff_rat_mul hd hd
  have hd3 := mer_and_coeff_rat_mul hd2 hd
  have hdf2 := mer_and_coeff_rat_mul hdf hdf
  have hdf3 := mer_and_coeff_rat_mul hdf2 hdf
  have hx := mer_and_coeff_rat_div mer_and_coeff_A37b hd2
  have hy := mer_and_coeff_rat_div mer_and_coeff_C37b hd3
  set xF : ℍ → ℂ := A37b / (d37b * d37b)
  set yF : ℍ → ℂ := C37b / ((d37b * d37b) * d37b)
  set c0 : ℍ → ℂ := fun _ ↦ ((0 : ℚ) : ℂ)
  set c1 : ℍ → ℂ := fun _ ↦ ((1 : ℚ) : ℂ)
  set c8 : ℍ → ℂ := fun _ ↦ ((8 : ℚ) : ℂ)
  set c18 : ℍ → ℂ := fun _ ↦ ((18 : ℚ) : ℂ)
  have hc0 := mer_and_coeff_rat_const 0
  have hc1 := mer_and_coeff_rat_const 1
  have hc8 := mer_and_coeff_rat_const 8
  have hc18 := mer_and_coeff_rat_const 18
  have hny := mer_and_coeff_rat_sub (mer_and_coeff_rat_sub hc0 hy) hc1
  have hs := mer_and_coeff_rat_div (mer_and_coeff_rat_sub hny hc18) (mer_and_coeff_rat_sub hx hc8)
  set sF : ℍ → ℂ := (((c0 - yF) - c1) - c18) / (xF - c8)
  have hx' := mer_and_coeff_rat_sub (mer_and_coeff_rat_sub (mer_and_coeff_rat_sub
    (mer_and_coeff_rat_mul hs hs) hc1) hx) hc8
  set x'F : ℍ → ℂ := ((sF * sF - c1) - xF) - c8
  have hy' := mer_and_coeff_rat_sub
    (mer_and_coeff_rat_sub hc0 (mer_and_coeff_rat_add (mer_and_coeff_rat_mul hs
      (mer_and_coeff_rat_sub hx' hx)) hny)) hc1
  set y'F : ℍ → ℂ := (c0 - (sF * (x'F - xF) + ((c0 - yF) - c1))) - c1
  have hAf := mer_and_coeff_rat_mul hx' hdf2
  have hCf := mer_and_coeff_rat_mul hy' hdf3
  refine ⟨mer_and_coeff_rat_of_eventuallyEq ?_ hAf, mer_and_coeff_rat_of_eventuallyEq ?_ hCf⟩
  · filter_upwards [fricke_coords_eventuallyEq] with τ hτ
    simpa [Function.comp_apply, x'F, sF, xF, yF, c0, c1, c8, c18, sq, pow_succ] using hτ.1
  · filter_upwards [fricke_coords_eventuallyEq] with τ hτ
    simpa [Function.comp_apply, y'F, x'F, sF, xF, yF, c0, c1, c8, c18, sq, pow_succ] using hτ.2

theorem isGamma0Fn_A37b : IsGamma0Fn 37 ℚ A37b where
  mdiff := mdiff_A37b
  inv _ hγ τ := A37b_smul hγ τ
  mer := mer_and_coeff_A37b.1
  coeff := mer_and_coeff_A37b.2
  mer_fricke := mer_and_coeff_A37b_C37b_fricke.1.1
  coeff_fricke := mer_and_coeff_A37b_C37b_fricke.1.2

theorem isGamma0Fn_C37b : IsGamma0Fn 37 ℚ C37b where
  mdiff := mdiff_C37b
  inv _ hγ τ := C37b_smul hγ τ
  mer := mer_and_coeff_C37b.1
  coeff := mer_and_coeff_C37b.2
  mer_fricke := mer_and_coeff_A37b_C37b_fricke.2.1
  coeff_fricke := mer_and_coeff_A37b_C37b_fricke.2.2

/-- **The `DenomBridge 37 E37bQ` for 37b1**, with denominator `d = t + 1` and holomorphic weighted
coordinates `(A37b, C37b)` in `IsGamma0Fn 37 ℚ`. -/
def denom37b : DenomBridge 37 E37bQ where
  base := bridge37b
  d := d37b
  A := A37b
  C := C37b
  hd := isGamma0Fn_d37b
  hA := isGamma0Fn_A37b
  hC := isGamma0Fn_C37b
  weighted_eq := weighted_eq_37b
  param_eq_some := param_eq_some_37b

/-- **The Fricke-Bézout certificate for `denom37b`**:
`(t ∘ w₃₇) · (t + 1) + (−1) · (t ∘ w₃₇ + 1) = 36`. -/
def frickeBezout37b : denom37b.FrickeBezout fricke37b :=
  DenomBridge.FrickeBezout.ofEtaUnit (Or.inr rfl) t37 isGamma0Fn_t37 37 (-1)
    (fun τ ↦ by simpa using t37_mul_fricke τ) (by norm_num)
    (fun τ ↦ by simp [denom37b, d37b, sub_neg_eq_add])

end TauTrack.HeegnerDenom
