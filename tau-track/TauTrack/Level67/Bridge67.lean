/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level67.Modularity67
public import TauTrack.Bridge37b.Connected
public import TauTrack.PeriodBridge.Manin
public import TauTrack.PeriodBridge.CentralValue
public import TauTrack.Szpiro.RealPeriodPositive
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The period bridge `X₀(67) → 67a1`, its Fricke relation (`T₀ = O`), and `L(67a1, 1) = Ω`

Constructs the period bridge `bridge67 : PeriodBridge 67 E67Q` from the weight-20 identity
`sturm20_67` on `U67 = {z ∈ ℍ : F₆₇(z) · φ₆₇(z) · h₆₇(z) ≠ 0}`, establishes its Fricke
relation `fricke67 : bridge67.FrickeRelation (-1)` with **`fricke67.T₀ = 0`** (from Manin's
relation at `p = 2` alone: `1 + 2 − a₂ = 1 ⇒ L ∈ Λ_{67a1}`), and proves:

* `lift67_zero`: `eichler cusp67 z ∉ Λ_{67a1}`, `℘(𝓔) = pU67`, `℘'(𝓔) = qU67` on `U67`.
* `L67_re_pos`, `L67_re_lt`: `0 < L(f₆₇, 1) ≤ 91/50`.
* `omega67_ge`: `20/21 ≤ ω₆₇ = Ω(67a1)`, hence `L(f₆₇, 1) < 2 Ω(67a1)` and
  `L(67a1, 1) = Ω(67a1)`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology MeasureTheory CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve PowerSeries ModularForm TauCeti
open scoped MatrixGroups Manifold PeriodPair ENNReal

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.Level67

open TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.Bridge37b TauTrack.EichlerFricke TauTrack.HeegnerBridge
open TauTrack.HeegnerBridge.Instances TauTrack.PeriodBridge TauTrack.Szpiro.RealPeriod

/-! ## Nonvanishing of `F₆₇`, `φ₆₇`, `h₆₇` and weight-20 evaluation on `ℍ` -/

private theorem coeff_add_mul_of_lt67 {R : Type*} [CommRing R] {A B : R⟦X⟧} {a b : ℕ}
    (hA : ∀ i < a, coeff i A = 0) (hB : ∀ j < b, coeff j B = 0) :
    coeff (a + b) (A * B) = coeff a A * coeff b B := by
  obtain ⟨A', rfl⟩ := X_pow_dvd_iff.mpr hA
  obtain ⟨B', rfl⟩ := X_pow_dvd_iff.mpr hB
  have e : X ^ a * A' * (X ^ b * B') = X ^ (a + b) * (A' * B') := by ring
  have h1 := coeff_X_pow_mul (A' * B') (a + b) 0
  have h2 := coeff_X_pow_mul A' a 0
  have h3 := coeff_X_pow_mul B' b 0
  simp only [zero_add] at h1 h2 h3
  rw [e, h1, h2, h3, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, map_mul]

theorem coeff_F67_lt {i : ℕ} (hi : i < 3) : coeff i F67 = 0 := by
  interval_cases i
  · exact coeff_F67_zero
  · exact coeff_F67_one
  · exact coeff_F67_two

theorem coeff_G67_lt {i : ℕ} (hi : i < 1) : coeff i G67 = 0 := by
  interval_cases i
  exact coeff_G67_zero

theorem coeff_four_h67 : coeff 4 h67 = -2048 := by
  have hF : ∀ j < 3, coeff j (Szpiro.Cartier.theta F67) = 0 := fun j hj ↦ by
    rw [Szpiro.Cartier.coeff_theta, coeff_F67_lt hj, mul_zero]
  have hG : ∀ j < 1, coeff j (Szpiro.Cartier.theta G67) = 0 := fun j hj ↦ by
    rw [Szpiro.Cartier.coeff_theta, coeff_G67_lt hj, mul_zero]
  have h1 : coeff 4 (F67 * Szpiro.Cartier.theta G67) =
      coeff 3 F67 * coeff 1 (Szpiro.Cartier.theta G67) :=
    coeff_add_mul_of_lt67 (a := 3) (b := 1) (fun _ h ↦ coeff_F67_lt h) hG
  have h2 : coeff 4 (G67 * Szpiro.Cartier.theta F67) =
      coeff 1 G67 * coeff 3 (Szpiro.Cartier.theta F67) :=
    coeff_add_mul_of_lt67 (a := 1) (b := 3) (fun _ h ↦ coeff_G67_lt h) hF
  rw [h67, map_sub, h1, h2, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    coeff_F67_three, coeff_G67_one]
  norm_num

theorem qExpansion_F67MF_ne_zero : qExpansion 1 F67MF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 3) map_F67
  rw [h0, coeff_map, coeff_F67_three, map_zero] at h
  norm_num at h

theorem qExpansion_phi67MF_ne_zero : qExpansion 1 phi67MF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 1) map_phi67
  rw [h0, coeff_map, map_zero] at h
  have h1 : ((coeff 1 phi67 : ℤ) : ℂ) = 4 := by
    rw [coeff_phi67_eq 1, qExpansion_cusp67_coeff_eq 1 (by norm_num)]
    norm_cast
  rw [eq_intCast, h1] at h
  norm_num at h

theorem qExpansion_h67MF_ne_zero : qExpansion 1 h67MF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 4) map_h67
  rw [h0, coeff_map, coeff_four_h67, map_zero] at h
  norm_num at h

theorem apply_weight20_67 (τ : ℍ) :
    16 * h67MF τ ^ 2 = phi67MF τ ^ 2 * (F67MF τ * (4 * G67MF τ ^ 3 + 4 * G67MF τ ^ 2 * F67MF τ -
      48 * G67MF τ * F67MF τ ^ 2 - 83 * F67MF τ ^ 3)) := by
  have h := congrArg (fun M : ModularForm (Γ 67) 20 ↦ M τ) sturm20_67
  change 16 * (h67MF τ * h67MF τ) = (phi67MF τ * phi67MF τ) * (F67MF τ *
    (4 * (G67MF τ * (G67MF τ * G67MF τ)) + 4 * ((G67MF τ * G67MF τ) * F67MF τ) +
      (-48) * (G67MF τ * (F67MF τ * F67MF τ)) + (-83) * (F67MF τ * (F67MF τ * F67MF τ)))) at h
  linear_combination h

theorem apply_smul67 {k : ℤ} (M : ModularForm (Γ 67) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 67)
    (w : ℍ) : M (γ • w) = denom γ w ^ k * M w := by
  have h := congrFun (M.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) w
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_slash_apply] at h
  have hd := denom_ne_zero γ w
  have h' : M (γ • w) * denom γ w ^ (-k) = M w := h
  rw [← h', _root_.zpow_neg]
  field_simp [hd]

/-! ## The domain `U67` and elliptic logarithm lift -/

private theorem isOpen_upper67 : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem analyticOnNhd_comp67 {k : ℤ} (M : ModularForm (Γ 67) k) :
    AnalyticOnNhd ℂ (⇑M ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp M.holo').analyticOnNhd isOpen_upper67

def gU67 (z : ℂ) : ℂ := F67MF (ofComplex z) * phi67MF (ofComplex z) * h67MF (ofComplex z)

/-- The open connected `Γ₀(67)`-stable domain `{z ∈ ℍ : F₆₇(z) · φ₆₇(z) · h₆₇(z) ≠ 0}`. -/
def U67 : Set ℂ := {z : ℂ | 0 < z.im ∧ gU67 z ≠ 0}

theorem analyticOnNhd_gU67 : AnalyticOnNhd ℂ gU67 {z : ℂ | 0 < z.im} := fun z hz ↦
  ((analyticOnNhd_comp67 F67MF z hz).mul (analyticOnNhd_comp67 phi67MF z hz)).mul
    (analyticOnNhd_comp67 h67MF z hz)

theorem gU67_coe (τ : ℍ) : gU67 τ = F67MF τ * phi67MF τ * h67MF τ := by
  simp only [gU67, ofComplex_apply]

theorem mem_U67_coe {τ : ℍ} : (τ : ℂ) ∈ U67 ↔ F67MF τ ≠ 0 ∧ phi67MF τ ≠ 0 ∧ h67MF τ ≠ 0 := by
  simp only [U67, Set.mem_ofPred_eq, gU67_coe, ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h ↦ ⟨h.2.1.1, h.2.1.2, h.2.2⟩, fun h ↦ ⟨τ.im_pos, ⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem mem_U67 {z : ℂ} (hz : z ∈ U67) :
    F67MF (ofComplex z) ≠ 0 ∧ phi67MF (ofComplex z) ≠ 0 ∧ h67MF (ofComplex z) ≠ 0 := by
  have h := hz.2
  simp only [gU67, ne_eq, mul_eq_zero, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem exists_mem_U67 : ∃ τ : ℍ, (τ : ℂ) ∈ U67 := by
  obtain ⟨τ, hτ⟩ := (((eventually_ne_zero_atImInfty F67MF qExpansion_F67MF_ne_zero).and
    (eventually_ne_zero_atImInfty phi67MF qExpansion_phi67MF_ne_zero)).and
    (eventually_ne_zero_atImInfty h67MF qExpansion_h67MF_ne_zero)).exists
  exact ⟨τ, mem_U67_coe.mpr ⟨hτ.1.1, hτ.1.2, hτ.2⟩⟩

theorem isOpen_U67 : IsOpen U67 := by
  have h := analyticOnNhd_gU67.continuousOn.isOpen_inter_preimage isOpen_upper67
    (isOpen_compl_singleton (x := (0 : ℂ)))
  have e : U67 = {z : ℂ | 0 < z.im} ∩ gU67 ⁻¹' {0}ᶜ := Set.ext fun _ ↦ Iff.rfl
  rw [e]
  exact h

theorem isPreconnected_U67 : IsPreconnected U67 := by
  obtain ⟨τ, hτ⟩ := exists_mem_U67
  exact isPreconnected_upper_setOf_ne_zero analyticOnNhd_gU67 τ.im_pos hτ.2

theorem mem_closure_U67 (τ : ℍ) : (τ : ℂ) ∈ closure U67 := by
  by_contra hnot
  rw [mem_closure_iff_nhds] at hnot
  push Not at hnot
  obtain ⟨t, ht, hdisj⟩ := hnot
  have h0_ev : gU67 =ᶠ[𝓝 (τ : ℂ)] 0 := by
    filter_upwards [ht, isOpen_upper67.mem_nhds τ.im_pos] with z hzt hzim
    by_contra hgne
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzt, hzim, hgne⟩
  have h0_all : EqOn gU67 0 {z : ℂ | 0 < z.im} :=
    analyticOnNhd_gU67.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected τ.im_pos h0_ev
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U67
  exact hτ₀.2 (h0_all hτ₀.1)

theorem smul_mem_U67 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 67) {τ : ℍ} (hτ : (τ : ℂ) ∈ U67) :
    ((γ • τ : ℍ) : ℂ) ∈ U67 := by
  obtain ⟨h1, h2, h3⟩ := mem_U67_coe.mp hτ
  have hd := denom_ne_zero γ τ
  rw [mem_U67_coe, apply_smul67 F67MF hγ, apply_smul67 phi67MF hγ, apply_smul67 h67MF hγ]
  exact ⟨mul_ne_zero (zpow_ne_zero _ hd) h1, mul_ne_zero (zpow_ne_zero _ hd) h2,
    mul_ne_zero (zpow_ne_zero _ hd) h3⟩

/-- `p = x + b₂ / 12 = G₆₇ / F₆₇ + 1/3`. -/
def pU67 (z : ℂ) : ℂ := G67MF (ofComplex z) / F67MF (ofComplex z) + 1 / 3

/-- `q = 2y + 1 = 4 h₆₇ / (F₆₇² φ₆₇)`. -/
def qU67 (z : ℂ) : ℂ := 4 * h67MF (ofComplex z) / (F67MF (ofComplex z) ^ 2 * phi67MF (ofComplex z))

/-- Eichler integral of `f₆₇` on `ℂ`. -/
def eU67 : ℂ → ℂ := eichler cusp67 ∘ ofComplex

theorem c₄_E67Q : (E67Q.c₄ : ℂ) = 592 := by
  simp only [E67Q, curve67a1, WeierstrassCurve.baseChange,
    WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem c₆_E67Q : (E67Q.c₆ : ℂ) = 14408 := by
  simp only [E67Q, curve67a1, WeierstrassCurve.baseChange,
    WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem g₂_E67Q : (periodPair E67Q).g₂ = ((148 / 3 : ℝ) : ℂ) := by
  rw [periodPair_g₂, c₄_E67Q]
  push_cast
  norm_num

theorem g₃_E67Q : (periodPair E67Q).g₃ = ((1801 / 27 : ℝ) : ℂ) := by
  rw [periodPair_g₃, c₆_E67Q]
  push_cast
  norm_num

theorem qU67_sq {z : ℂ} (hz : z ∈ U67) :
    qU67 z ^ 2 = 4 * pU67 z ^ 3 - (periodPair E67Q).g₂ * pU67 z - (periodPair E67Q).g₃ := by
  obtain ⟨hF, hφ, -⟩ := mem_U67 hz
  have h := apply_weight20_67 (ofComplex z)
  rw [g₂_E67Q, g₃_E67Q]
  simp only [qU67, pU67]
  push_cast
  have hmul : 4 * (G67MF (ofComplex z) / F67MF (ofComplex z) + 1 / 3) ^ 3 -
        (148 / 3 : ℂ) * (G67MF (ofComplex z) / F67MF (ofComplex z) + 1 / 3) - 1801 / 27 =
      (4 * G67MF (ofComplex z) ^ 3 + 4 * G67MF (ofComplex z) ^ 2 * F67MF (ofComplex z) -
        48 * G67MF (ofComplex z) * F67MF (ofComplex z) ^ 2 - 83 * F67MF (ofComplex z) ^ 3) /
        F67MF (ofComplex z) ^ 3 := by
    field_simp
    ring
  rw [hmul]
  field_simp
  linear_combination h

private theorem hasDerivAt_comp67 {k : ℤ} (M : ModularForm (Γ 67) k) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (⇑M ∘ ofComplex) (2 * π * I * 𝒟 (⇑M) (ofComplex z)) z := by
  have hd := ((analyticOnNhd_comp67 M z hz).differentiableAt).hasDerivAt
  have he := deriv_comp_ofComplex_eq (⇑M) (ofComplex z)
  rw [coe_ofComplex_of_im_pos hz] at he
  rwa [he] at hd

private theorem hasDerivAt_eU67 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt eU67 ((1 / 2 : ℂ) * π * I * phi67MF (ofComplex z)) z := by
  have h := hasDerivAt_eichler cusp67 hz
  rw [coe_phi67MF]
  refine h.congr_deriv ?_
  ring

theorem deriv_pU67 {z : ℂ} (hz : z ∈ U67) : deriv pU67 z = deriv eU67 z * qU67 z := by
  obtain ⟨hF, hφ, -⟩ := mem_U67 hz
  have hG := hasDerivAt_comp67 G67MF hz.1
  have hFd := hasDerivAt_comp67 F67MF hz.1
  have hp : HasDerivAt pU67
      ((2 * π * I * 𝒟 (⇑G67MF) (ofComplex z) * F67MF (ofComplex z) -
        G67MF (ofComplex z) * (2 * π * I * 𝒟 (⇑F67MF) (ofComplex z))) / F67MF (ofComplex z) ^ 2) z :=
    (hG.div hFd hF).add_const (1 / 3)
  have hh : h67MF (ofComplex z) = F67MF (ofComplex z) * 𝒟 (⇑G67MF) (ofComplex z) -
      G67MF (ofComplex z) * 𝒟 (⇑F67MF) (ofComplex z) := congrFun coe_h67MF (ofComplex z)
  rw [hp.deriv, (hasDerivAt_eU67 hz.1).deriv, qU67, hh]
  field_simp
  ring

theorem deriv_eU67_ne_zero {z : ℂ} (hz : z ∈ U67) : deriv eU67 z ≠ 0 := by
  obtain ⟨-, hφ, -⟩ := mem_U67 hz
  rw [(hasDerivAt_eU67 hz.1).deriv]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    I_ne_zero) hφ

/-- **Elliptic logarithm lift of `(pU67, qU67)` along `U67`.** -/
theorem exists_lift67 : ∃ c : ℂ, ∀ z ∈ U67, eU67 z + c ∉ (periodPair E67Q).lattice ∧
    ℘[periodPair E67Q] (eU67 z + c) = pU67 z ∧ ℘'[periodPair E67Q] (eU67 z + c) = qU67 z := by
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U67
  obtain ⟨hF₀, hφ₀, hh₀⟩ := mem_U67 hτ₀
  have hpD : DifferentiableOn ℂ pU67 U67 := fun z hz ↦
    (((hasDerivAt_comp67 G67MF hz.1).div (hasDerivAt_comp67 F67MF hz.1) (mem_U67 hz).1).add_const
      (1 / 3 : ℂ)).differentiableAt.differentiableWithinAt
  have heD : DifferentiableOn ℂ eU67 U67 := fun z hz ↦
    (hasDerivAt_eU67 hz.1).differentiableAt.differentiableWithinAt
  have hq : ContinuousAt qU67 (τ₀ : ℂ) := by
    have hH := analyticOnNhd_comp67 h67MF _ hτ₀.1
    have hFa := analyticOnNhd_comp67 F67MF _ hτ₀.1
    have hφa := analyticOnNhd_comp67 phi67MF _ hτ₀.1
    exact ((analyticAt_const.mul hH).div ((hFa.pow 2).mul hφa)
      (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)).continuousAt
  have hq₀ : qU67 (τ₀ : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hh₀) (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)
  exact Szpiro.CurveLift.exists_lift (periodPair E67Q) isOpen_U67 isPreconnected_U67 hpD heD
    (fun z hz ↦ qU67_sq hz) (fun z hz ↦ deriv_pU67 hz) (fun z hz ↦ deriv_eU67_ne_zero hz)
    hτ₀ hq hq₀

theorem pU67_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 67) {τ : ℍ} (hτ : (τ : ℂ) ∈ U67) :
    pU67 ((γ • τ : ℍ) : ℂ) = pU67 τ := by
  obtain ⟨hF, -, -⟩ := mem_U67_coe.mp hτ
  have hd := zpow_ne_zero (4 : ℤ) (denom_ne_zero γ τ)
  simp only [pU67, ofComplex_apply]
  rw [apply_smul67 G67MF hγ, apply_smul67 F67MF hγ]
  field_simp

theorem qU67_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 67) {τ : ℍ} (hτ : (τ : ℂ) ∈ U67) :
    qU67 ((γ • τ : ℍ) : ℂ) = qU67 τ := by
  obtain ⟨hF, hφ, -⟩ := mem_U67_coe.mp hτ
  have hd := denom_ne_zero γ τ
  simp only [qU67, ofComplex_apply]
  rw [apply_smul67 h67MF hγ, apply_smul67 F67MF hγ, apply_smul67 phi67MF hγ]
  have e10 : denom γ τ ^ (10 : ℤ) = (denom γ τ ^ (4 : ℤ)) ^ 2 * denom γ τ ^ (2 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hd]
    norm_num
  rw [e10]
  have h4 := zpow_ne_zero (4 : ℤ) hd
  have h2 := zpow_ne_zero (2 : ℤ) hd
  field_simp

/-- **The periods of `f₆₇` lie in `Λ_{67a1}`.** -/
theorem period_mem_periodLattice67 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 67) :
    2 * π * I * Manin.LevelN.period cusp67 γ ∈ (E67Q.baseChange ℂ).periodLattice := by
  have hlat : (periodPair E67Q).lattice = (E67Q.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange E67Q).choose_spec.1
  obtain ⟨c, hc⟩ := exists_lift67
  obtain ⟨τ, hτ⟩ := exists_mem_U67
  have hγτ := smul_mem_U67 hγ hτ
  obtain ⟨h1, h2, h3⟩ := hc _ hγτ
  obtain ⟨h1', h2', h3'⟩ := hc _ hτ
  have hsub := Szpiro.CurveLift.sub_mem_lattice_of_eq (periodPair E67Q) h1 h1'
    (by rw [h2, h2', pU67_smul hγ hτ]) (by rw [h3, h3', qU67_smul hγ hτ])
  have e : eU67 ((γ • τ : ℍ) : ℂ) + c - (eU67 τ + c) =
      2 * π * I * Manin.LevelN.period cusp67 γ := by
    simp only [eU67, Function.comp_apply, ofComplex_apply]
    rw [eichler_smul cusp67 hγ]
    ring
  rw [← hlat, ← e]
  exact hsub

/-! ## Lifting constant `c ∈ Λ_{67a1}` (`G₆₇ / F₆₇ → ∞` at `i∞` via `dslope`) -/

private theorem tendsto_G67MF_div_F67MF :
    Tendsto (fun τ : ℍ ↦ G67MF τ / F67MF τ) atImInfty (Bornology.cobounded ℂ) := by
  have hG_an := ModularFormClass.analyticAt_cuspFunction_zero G67MF one_pos
    (one_mem_strictPeriods_Gamma0_map 67)
  have hF_an := ModularFormClass.analyticAt_cuspFunction_zero F67MF one_pos
    (one_mem_strictPeriods_Gamma0_map 67)
  have hG0 : cuspFunction 1 G67MF 0 = 0 := by
    have h0 := congrArg (coeff 0) map_G67
    rw [coeff_map, coeff_G67_zero] at h0
    have hq0 : (qExpansion 1 G67MF).coeff 0 = cuspFunction 1 G67MF 0 := by
      rw [UpperHalfPlane.qExpansion_coeff]; simp [iteratedDeriv_zero]
    rw [← hq0, ← h0]; norm_num
  have hF0 : cuspFunction 1 F67MF 0 = 0 := by
    have h0 := congrArg (coeff 0) map_F67
    rw [coeff_map, coeff_F67_zero] at h0
    have hq0 : (qExpansion 1 F67MF).coeff 0 = cuspFunction 1 F67MF 0 := by
      rw [UpperHalfPlane.qExpansion_coeff]; simp [iteratedDeriv_zero]
    rw [← hq0, ← h0]; norm_num
  have hG1 : deriv (cuspFunction 1 G67MF) 0 = 32 := by
    have h1 := congrArg (coeff 1) map_G67
    rw [coeff_map, coeff_G67_one] at h1
    have hq1 : (qExpansion 1 G67MF).coeff 1 = deriv (cuspFunction 1 G67MF) 0 := by
      rw [UpperHalfPlane.qExpansion_coeff]; simp [iteratedDeriv_one]
    rw [← hq1, ← h1]; norm_num
  have hF1 : deriv (cuspFunction 1 F67MF) 0 = 0 := by
    have h1 := congrArg (coeff 1) map_F67
    rw [coeff_map, coeff_F67_one] at h1
    have hq1 : (qExpansion 1 F67MF).coeff 1 = deriv (cuspFunction 1 F67MF) 0 := by
      rw [UpperHalfPlane.qExpansion_coeff]; simp [iteratedDeriv_one]
    rw [← hq1, ← h1]; norm_num
  set g1 := dslope (cuspFunction 1 G67MF) 0
  set f1 := dslope (cuspFunction 1 F67MF) 0
  have hg1_an : AnalyticAt ℂ g1 0 := hG_an.dslope 0
  have hf1_an : AnalyticAt ℂ f1 0 := hF_an.dslope 0
  have hg1_0 : g1 0 = 32 := by simp only [g1, dslope_same, hG1]
  have hf1_0 : f1 0 = 0 := by simp only [f1, dslope_same, hF1]
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝 0) :=
    _root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos
  have hq_ne : ∀ τ : ℍ, Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := fun τ ↦
    Complex.exp_ne_zero _
  have hG_eq : ∀ τ : ℍ, G67MF τ = Function.Periodic.qParam 1 (τ : ℂ) *
      g1 (Function.Periodic.qParam 1 (τ : ℂ)) := fun τ ↦ by
    have hcf := UpperHalfPlane.eq_cuspFunction τ one_ne_zero
      (SlashInvariantFormClass.periodic_comp_ofComplex G67MF (one_mem_strictPeriods_Gamma0_map 67))
    rw [← hcf, show g1 (Function.Periodic.qParam 1 (τ : ℂ)) =
      (Function.Periodic.qParam 1 (τ : ℂ))⁻¹ * (cuspFunction 1 G67MF
        (Function.Periodic.qParam 1 (τ : ℂ)) - cuspFunction 1 G67MF 0) by
      simp only [g1, dslope_of_ne _ (hq_ne τ), slope_def_field, sub_zero, div_eq_inv_mul]]
    rw [hG0, sub_zero, ← mul_assoc, mul_inv_cancel₀ (hq_ne τ), one_mul]
  have hF_eq : ∀ τ : ℍ, F67MF τ = Function.Periodic.qParam 1 (τ : ℂ) *
      f1 (Function.Periodic.qParam 1 (τ : ℂ)) := fun τ ↦ by
    have hcf := UpperHalfPlane.eq_cuspFunction τ one_ne_zero
      (SlashInvariantFormClass.periodic_comp_ofComplex F67MF (one_mem_strictPeriods_Gamma0_map 67))
    rw [← hcf, show f1 (Function.Periodic.qParam 1 (τ : ℂ)) =
      (Function.Periodic.qParam 1 (τ : ℂ))⁻¹ * (cuspFunction 1 F67MF
        (Function.Periodic.qParam 1 (τ : ℂ)) - cuspFunction 1 F67MF 0) by
      simp only [f1, dslope_of_ne _ (hq_ne τ), slope_def_field, sub_zero, div_eq_inv_mul]]
    rw [hF0, sub_zero, ← mul_assoc, mul_inv_cancel₀ (hq_ne τ), one_mul]
  have hdiv_eq : (fun τ : ℍ ↦ G67MF τ / F67MF τ) =
      fun τ : ℍ ↦ g1 (Function.Periodic.qParam 1 (τ : ℂ)) /
        f1 (Function.Periodic.qParam 1 (τ : ℂ)) := by
    funext τ
    rw [hG_eq τ, hF_eq τ, mul_div_mul_left _ _ (hq_ne τ)]
  rw [hdiv_eq, ← tendsto_norm_atTop_iff_cobounded]
  have hg1_tend : Tendsto (fun τ : ℍ ↦ g1 (Function.Periodic.qParam 1 (τ : ℂ)))
      atImInfty (𝓝 32) := by
    simpa only [Function.comp_def, hg1_0] using hg1_an.continuousAt.tendsto.comp hq
  have hf1_tend : Tendsto (fun τ : ℍ ↦ f1 (Function.Periodic.qParam 1 (τ : ℂ)))
      atImInfty (𝓝 0) := by
    simpa only [Function.comp_def, hf1_0] using hf1_an.continuousAt.tendsto.comp hq
  have hf1_ne : ∀ᶠ τ : ℍ in atImInfty, f1 (Function.Periodic.qParam 1 (τ : ℂ)) ≠ 0 := by
    filter_upwards [eventually_ne_zero_atImInfty F67MF qExpansion_F67MF_ne_zero] with τ hτ
    intro h0
    exact hτ (by rw [hF_eq τ, h0, mul_zero])
  have hg1_ge : ∀ᶠ τ : ℍ in atImInfty, (16 : ℝ) ≤ ‖g1 (Function.Periodic.qParam 1 (τ : ℂ))‖ := by
    have h := hg1_tend.norm.eventually (Ioi_mem_nhds (by norm_num : (16 : ℝ) < ‖(32 : ℂ)‖))
    filter_upwards [h] with τ hτ; exact hτ.le
  have hf1_inv : Tendsto (fun τ : ℍ ↦ (‖f1 (Function.Periodic.qParam 1 (τ : ℂ))‖)⁻¹)
      atImInfty atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hf1_tend.norm.trans (by simp), ?_⟩)
    filter_upwards [hf1_ne] with τ hτ; exact norm_pos_iff.mpr hτ
  refine tendsto_atTop_mono' atImInfty ?_ (hf1_inv.const_mul_atTop (by norm_num : (0 : ℝ) < 16))
  filter_upwards [hg1_ge] with τ hτ
  rw [norm_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hτ (inv_nonneg.mpr (norm_nonneg _))

theorem tendsto_eichler_cusp67 : Tendsto (eichler cusp67) atImInfty (𝓝 0) :=
  isZeroAtImInfty_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex cusp67 (one_mem_strictPeriods_Gamma0_map 67))
    (ModularFormClass.holo cusp67) (ModularFormClass.bdd_at_infty cusp67) 0

/-- **The integration constant of `exists_lift67` lies in `Λ_{67a1}`.** -/
theorem lift67_zero : ∀ z ∈ U67, eU67 z ∉ (periodPair E67Q).lattice ∧
    ℘[periodPair E67Q] (eU67 z) = pU67 z ∧ ℘'[periodPair E67Q] (eU67 z) = qU67 z := by
  set Λ := periodPair E67Q
  obtain ⟨c, hc⟩ := exists_lift67
  have hcΛ : c ∈ Λ.lattice := by
    by_contra hcn
    have h0 : Tendsto (fun τ : ℍ ↦ eichler cusp67 τ + c) atImInfty (𝓝 c) := by
      simpa using tendsto_eichler_cusp67.add_const c
    have h1 := ((Λ.analyticOnNhd_weierstrassP c hcn).continuousAt.tendsto.comp h0).norm
    have hU_ev : ∀ᶠ τ : ℍ in atImInfty, (τ : ℂ) ∈ U67 := by
      filter_upwards [eventually_ne_zero_atImInfty F67MF qExpansion_F67MF_ne_zero,
        eventually_ne_zero_atImInfty phi67MF qExpansion_phi67MF_ne_zero,
        eventually_ne_zero_atImInfty h67MF qExpansion_h67MF_ne_zero] with τ h1 h2 h3
      exact mem_U67_coe.mpr ⟨h1, h2, h3⟩
    have hev : ∀ᶠ τ : ℍ in atImInfty,
        ‖℘[Λ] (eichler cusp67 τ + c)‖ = ‖G67MF τ / F67MF τ + 1 / 3‖ := by
      filter_upwards [hU_ev] with τ hτ
      have h := (hc (τ : ℂ) hτ).2.1
      simp only [eU67, pU67, Function.comp_apply, ofComplex_apply] at h
      rw [h]
    have h2 : Tendsto (fun τ : ℍ ↦ ‖G67MF τ / F67MF τ + 1 / 3‖) atImInfty (𝓝 ‖℘[Λ] c‖) :=
      h1.congr' hev
    have hp_cob : Tendsto (fun τ : ℍ ↦ ‖G67MF τ / F67MF τ + 1 / 3‖) atImInfty atTop := by
      have hG := tendsto_norm_atTop_iff_cobounded.mpr tendsto_G67MF_div_F67MF
      have hle : ∀ τ : ℍ, ‖G67MF τ / F67MF τ‖ - ‖(1 / 3 : ℂ)‖ ≤ ‖G67MF τ / F67MF τ + 1 / 3‖ := fun τ ↦ by
        have htri := norm_add_le (G67MF τ / F67MF τ + 1 / 3) (-(1 / 3 : ℂ))
        rw [add_neg_cancel_right, norm_neg] at htri
        linarith
      exact tendsto_atTop_mono hle (hG.atTop_add tendsto_const_nhds)
    exact not_tendsto_atTop_of_tendsto_nhds h2 hp_cob
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hc z hz
  refine ⟨fun hmem ↦ h1 (add_mem hmem hcΛ), ?_, ?_⟩
  · exact (Λ.weierstrassP_add_coe (eU67 z) ⟨c, hcΛ⟩).symm.trans h2
  · exact (Λ.derivWeierstrassP_add_coe (eU67 z) ⟨c, hcΛ⟩).symm.trans h3

/-! ## The period bridge `bridge67` and `fricke67` (`T₀ = 0` via Manin at `p = 2`) -/

/-- **The period bridge `X₀(67) → 67a1`**: `τ ↦ exp_W(𝓔_{f₆₇}(τ))`. -/
def bridge67 : PeriodBridge 67 E67Q :=
  PeriodBridge.ofLattice cusp67 modularity_E67Q fun _ hγ ↦ period_mem_periodLattice67 hγ

theorem bridge67_f : bridge67.f = cusp67 := rfl

theorem frickeEigen_cusp67 : FrickeEigen cusp67 (-1) :=
  frickeEigen_neg_one_of_slash cusp67 slash_fricke_cusp67

/-- `L(f₆₇, 1)`. -/
abbrev L67 : ℂ := ModularForm.L two_pos cusp67 1

theorem L67_eq_re : L67 = ((L67.re : ℝ) : ℂ) :=
  EichlerFricke.L_one_eq_re cusp67 frickeEigen_cusp67 bridge67.coeff_im_eq_zero

/-- **`L(f₆₇, 1) ∈ Λ_{67a1}`** by Manin's relation at `p = 2` alone (`1 + 2 − a₂ = 1`)! -/
theorem L67_mem_periodLattice : L67 ∈ (E67Q.baseChange ℂ).periodLattice := by
  have hT := table67.heckeT_prime Nat.prime_two (by decide)
  have h := manin_L_one_mem_omegaLattice cusp67 Nat.prime_two (by norm_num) hT
  have h' := bridge67.omegaLattice_le h
  have ha2 : table67.a 2 = 2 := by decide
  rw [ha2] at h'
  have e : (1 + ((2 : ℕ) : ℂ) - ((2 : ℤ) : ℂ)) * L67 = L67 := by push_cast; ring
  rwa [e] at h'

/-- **`exp_W(L(f₆₇, 1)) = O`** (`T₀ = 0`). -/
theorem expCurve_L67 : expCurve E67Q L67 = ratPointC E67Q 0 := by
  have hrat0 : ratPointC E67Q 0 = 0 := by
    rw [ratPointC]
    exact Affine.Point.mapAlong_zero (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [hrat0, GenusOneBSD.expCurve_eq_zero_iff]
  exact L67_mem_periodLattice

/-- **The Fricke relation for `bridge67`**: `param(w₆₇ τ) = −param(τ)` (`T₀ = O`). -/
def fricke67 : bridge67.FrickeRelation (-1) :=
  FrickeRelation.ofFrickeEigen bridge67 frickeEigen_cusp67 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, nsmul_zero 1⟩) expCurve_L67

theorem fricke67_T₀ : fricke67.T₀ = 0 := rfl

/-! ## Bounds `0 < L(f₆₇, 1) ≤ 91/50` and `20/21 ≤ Ω(67a1)` -/

/-- `q₆₇ = e^{−2π / √67}`. -/
def q67 : ℝ := Real.exp (-(2 * π * (1 / √(67 : ℝ))))

theorem q67_pos : 0 < q67 := Real.exp_pos _

/-- Real Fourier coefficients `aₘ` of `f₆₇`. -/
def cR67 (m : ℕ) : ℝ := ((coeff m phi67 : ℤ) : ℝ) / 4

theorem coeff_cusp67_eq_cR67 (m : ℕ) : (qExpansion 1 cusp67).coeff m = (cR67 m : ℂ) := by
  have h := coeff_phi67_eq m
  rw [cR67]
  push_cast
  linear_combination -h / 4

theorem cR67_eq_tab {m : ℕ} (hm : m ≤ 328) : cR67 m = (an67.getD m 0 : ℝ) := by
  have h := coeff_cusp67_eq_cR67 m
  rw [qExpansion_cusp67_coeff_eq m hm] at h
  exact_mod_cast h.symm

private theorem rep_le_four_m_add_one67 (c : TauTrack.Siegel.EvenQuatGram 67)
    (hA0 : 0 ≤ c.A 0 0) (hA1 : 0 ≤ c.A 1 1) (hA2 : 0 ≤ c.A 2 2) (hA3 : 0 ≤ c.A 3 3)
    (hB0 : c.A 0 0 ≤ 34) (hB1 : c.A 1 1 ≤ 34) (hB2 : c.A 2 2 ≤ 34) (hB3 : c.A 3 3 ≤ 34)
    (m : ℕ) : (c.lattice.representationNumber (2 * m) : ℝ) ≤ (4 * m + 1) ^ 4 := by
  have hlt (a : ℤ) (ha0 : 0 ≤ a) (ha : a ≤ 34) :
      ((2 * m : ℕ) : ℤ) * a < (67 : ℕ) * (((2 * m : ℕ) : ℤ) + 1) ^ 2 := by
    push_cast
    nlinarith
  have hr := c.representationNumber_eq_shellCount (2 * m) (2 * m) (2 * m) (2 * m) (2 * m)
    (hlt _ hA0 hB0) (hlt _ hA1 hB1) (hlt _ hA2 hB2) (hlt _ hA3 hB3)
  have hsc := shellCount_le c.G (2 * m) (2 * m) (2 * m) (2 * m) ((2 * m : ℕ) : ℤ)
  rw [← hr] at hsc
  have hscR : (c.lattice.representationNumber (2 * m) : ℝ) ≤
      (((2 * (2 * m) + 1) * ((2 * (2 * m) + 1) * ((2 * (2 * m) + 1) * (2 * (2 * m) + 1))) : ℕ) : ℝ) := by
    exact_mod_cast hsc
  push_cast at hscR
  linarith [show (2 * (2 * (m : ℝ)) + 1) * ((2 * (2 * m) + 1) * ((2 * (2 * m) + 1) *
    (2 * (2 * m) + 1))) = (4 * m + 1) ^ 4 by ring]

/-- Box bound `|aₘ(f₆₇)| ≤ (4m + 1)⁴`. -/
theorem abs_cR67_le (m : ℕ) : |cR67 m| ≤ (4 * m + 1) ^ 4 := by
  have h1 := rep_le_four_m_add_one67 g67_1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h3 := rep_le_four_m_add_one67 g67_3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h5 := rep_le_four_m_add_one67 g67_5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h10 : (0 : ℝ) ≤ g67_1.lattice.representationNumber (2 * m) := by positivity
  have h30 : (0 : ℝ) ≤ g67_3.lattice.representationNumber (2 * m) := by positivity
  have h50 : (0 : ℝ) ≤ g67_5.lattice.representationNumber (2 * m) := by positivity
  have hc : cR67 m = (-(2 * (g67_1.lattice.representationNumber (2 * m) : ℝ)) +
      (g67_3.lattice.representationNumber (2 * m) : ℝ) +
      (g67_5.lattice.representationNumber (2 * m) : ℝ)) / 4 := by
    have he := coeff_cusp67_eq_cR67 m
    rw [qExpansion_cusp67_coeff] at he
    apply Complex.ofReal_injective
    push_cast
    exact he.symm
  rw [hc, abs_le]
  constructor <;> linarith

private theorem poly_le_geom67 (m : ℕ) : (4 * (m : ℝ) + 1) ^ 4 ≤ 600000 * (5 / 4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 18
    · interval_cases k <;> norm_num
    · have hk18 : (18 : ℝ) ≤ k := by exact_mod_cast (show 18 ≤ k by omega)
      have hstep : (4 * ((k : ℝ) + 1) + 1) ^ 4 ≤ (5 / 4 : ℝ) * (4 * (k : ℝ) + 1) ^ 4 := by
        have hpos : (0 : ℝ) < 4 * (k : ℝ) + 1 := by linarith
        have h1 : 73 * (4 * (k : ℝ) + 5) ≤ 77 * (4 * (k : ℝ) + 1) := by linarith
        have h2 : (73 * (4 * (k : ℝ) + 5)) ^ 4 ≤ (77 * (4 * (k : ℝ) + 1)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
        have h3 : (77 : ℝ) ^ 4 ≤ (5 / 4) * (73 : ℝ) ^ 4 := by norm_num
        have h4 : (73 : ℝ) ^ 4 * (4 * (k : ℝ) + 5) ^ 4 ≤
            (5 / 4) * (73 : ℝ) ^ 4 * (4 * (k : ℝ) + 1) ^ 4 := by
          calc (73 : ℝ) ^ 4 * (4 * (k : ℝ) + 5) ^ 4
              = (73 * (4 * (k : ℝ) + 5)) ^ 4 := by ring
            _ ≤ (77 * (4 * (k : ℝ) + 1)) ^ 4 := h2
            _ = (77 : ℝ) ^ 4 * (4 * (k : ℝ) + 1) ^ 4 := by ring
            _ ≤ (5 / 4) * (73 : ℝ) ^ 4 * (4 * (k : ℝ) + 1) ^ 4 :=
                mul_le_mul_of_nonneg_right h3 (by positivity)
        have : (4 * ((k : ℝ) + 1) + 1) ^ 4 = (4 * (k : ℝ) + 5) ^ 4 := by ring
        rw [this]
        have h4' : (73 : ℝ) ^ 4 * (4 * (k : ℝ) + 5) ^ 4 ≤
            (73 : ℝ) ^ 4 * ((5 / 4) * (4 * (k : ℝ) + 1) ^ 4) := by linarith
        exact le_of_mul_le_mul_left h4' (by positivity)
      rw [Nat.cast_succ, pow_succ (5 / 4 : ℝ) k]
      nlinarith

/-- `4/9 ≤ q₆₇ ≤ 1/2`. -/
theorem q67_bounds : 4 / 9 ≤ q67 ∧ q67 ≤ 1 / 2 := by
  have hs0 : 0 < √(67 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : (818 / 100 : ℝ) < √(67 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(67 : ℝ) < 819 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(67 : ℝ)) = 2 * π / √(67 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(67 : ℝ) ≤ 10 / 13 := by
      rw [div_le_iff₀ hs0]; nlinarith
    have h113 : Real.exp (1 / 13 : ℝ) ≤ 13 / 12 := by
      have hb := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 13 : ℝ)) (by norm_num)
        (by norm_num)
      linarith [show (1 : ℝ) / (1 - 1 / 13) = 13 / 12 by norm_num]
    have h1013 : Real.exp (10 / 13 : ℝ) ≤ 9 / 4 := by
      have he : Real.exp (10 / 13 : ℝ) = Real.exp (1 / 13 : ℝ) ^ 10 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [he]
      calc Real.exp (1 / 13 : ℝ) ^ 10 ≤ (13 / 12 : ℝ) ^ 10 :=
            pow_le_pow_left₀ (Real.exp_pos _).le h113 10
        _ ≤ 9 / 4 := by norm_num
    have hle : Real.exp (2 * π / √(67 : ℝ)) ≤ 9 / 4 :=
      (Real.exp_le_exp.mpr harg).trans h1013
    rw [q67, ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith [show ((4 / 9 : ℝ))⁻¹ = 9 / 4 by norm_num]
  · have harg : 3 / 4 ≤ 2 * π / √(67 : ℝ) := by
      rw [le_div_iff₀ hs0]; nlinarith
    have h2 : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs
      linarith
    have hge : (2 : ℝ) ≤ Real.exp (2 * π / √(67 : ℝ)) :=
      h2.trans (Real.exp_le_exp.mpr harg)
    rw [q67, ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]

private theorem qParam_pow_eq67 (t : ℝ) (m : ℕ) :
    Function.Periodic.qParam 1 (Complex.I * (t : ℂ)) ^ m =
      ((Real.exp (-(2 * π * t)) ^ m : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_pow, Complex.ofReal_exp]
  congr 1
  rw [Complex.ofReal_one, div_one]
  congr 1
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (2 * (π : ℂ) * (t : ℂ)) * hI

theorem hasSum_eichler67_re :
    HasSum (fun m : ℕ ↦ cR67 m / m * q67 ^ m)
      (eichler cusp67 (GenusOneBSD.frickeFixedPoint 67)).re := by
  have hsum := TauCeti.hasSum_eichlerIntegral (f := cusp67) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex cusp67
      (TauCeti.one_mem_strictPeriods_Gamma0_map 67))
    (ModularFormClass.holo cusp67) (ModularFormClass.bdd_at_infty cusp67) 1
    (GenusOneBSD.frickeFixedPoint 67)
  have hre := ((Complex.hasSum_iff _ _).mp hsum).1
  refine hre.congr_fun fun m ↦ ?_
  have h1 : (GenusOneBSD.frickeFixedPoint 67 : ℂ) = Complex.I * ((1 / √(67 : ℝ) : ℝ) : ℂ) := by
    rw [GenusOneBSD.coe_frickeFixedPoint]; push_cast; ring
  have hq : Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint 67 : ℂ) ^ m =
      ((q67 ^ m : ℝ) : ℂ) := by
    rw [h1, qParam_pow_eq67]; rfl
  symm
  change (((1 : ℂ) / (m : ℂ)) ^ 1 * (qExpansion 1 cusp67).coeff m *
    Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint 67 : ℂ) ^ m).re = _
  rw [pow_one, coeff_cusp67_eq_cR67 m, hq]
  have hterm : (1 : ℂ) / (m : ℂ) * (cR67 m : ℂ) * ((q67 ^ m : ℝ) : ℂ) =
      ((cR67 m / m * q67 ^ m : ℝ) : ℂ) := by
    push_cast; ring
  rw [hterm, Complex.ofReal_re]

theorem L67_re_eq : L67.re = 2 * (eichler cusp67 (GenusOneBSD.frickeFixedPoint 67)).re := by
  have h := congrArg Complex.re (L_one_eq_two_mul_eichler cusp67 frickeEigen_cusp67)
  rw [h]; simp

set_option maxRecDepth 100000 in
private theorem finBound67Q :
    ∑ i ∈ Finset.range 42, ((an67.getD (i + 3) 0).natAbs : ℚ) /
      ((i + 3 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (i + 3) ≤ 3 / 20 := by
  decide +kernel

private theorem finBound67R :
    ∑ i ∈ Finset.range 42, ((an67.getD (i + 3) 0).natAbs : ℝ) /
      ((i + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (i + 3) ≤ 3 / 20 := by
  have h := (Rat.cast_le (K := ℝ)).2 finBound67Q
  push_cast at h ⊢
  exact h

/-- `|Re 𝓔_{f₆₇}(i/√67) − (q₆₇ + q₆₇²)| ≤ 4/25`. -/
theorem abs_eichler67_sub_le :
    |(eichler cusp67 (GenusOneBSD.frickeFixedPoint 67)).re - (q67 + q67 ^ 2)| ≤ 4 / 25 := by
  obtain ⟨_, hq_hi⟩ := q67_bounds
  have hq0 := q67_pos
  have h := hasSum_eichler67_re
  have hs := h.summable
  rw [← h.tsum_eq, ← hs.sum_add_tsum_nat_add 45,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : cR67 0 / ((0 : ℕ) : ℝ) * q67 ^ 0 = 0 := by simp
  have ha1 : an67.getD 1 0 = 1 := rfl
  have ha2 : an67.getD 2 0 = 2 := rfl
  have h1 : cR67 1 / ((1 : ℕ) : ℝ) * q67 ^ 1 = q67 := by
    rw [cR67_eq_tab (by norm_num), ha1]; norm_num
  have h2 : cR67 2 / ((2 : ℕ) : ℝ) * q67 ^ 2 = q67 ^ 2 := by
    rw [cR67_eq_tab (by norm_num), ha2]; norm_num
  have hfin : |∑ i ∈ Finset.range 42,
      cR67 (i + 3) / ((i + 3 : ℕ) : ℝ) * q67 ^ (i + 3)| ≤ 3 / 20 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans finBound67R
    have hi45 : i + 3 ≤ 328 := by rw [Finset.mem_range] at hi; omega
    have hc : |cR67 (i + 3)| = ((an67.getD (i + 3) 0).natAbs : ℝ) := by
      rw [cR67_eq_tab hi45, Nat.cast_natAbs, Int.cast_abs]
    have hp : q67 ^ (i + 3) ≤ (1 / 2 : ℝ) ^ (i + 3) := pow_le_pow_left₀ hq0.le hq_hi _
    have hm : (0 : ℝ) < ((i + 3 : ℕ) : ℝ) := by positivity
    rw [abs_mul, abs_div, abs_of_pos hm, abs_of_nonneg (pow_nonneg hq0.le _), hc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have htail : |∑' i : ℕ, cR67 (i + 45) / ((i + 45 : ℕ) : ℝ) * q67 ^ (i + 45)| ≤ 1 / 100 := by
    have e : (fun i : ℕ ↦ (600000 : ℝ) * (5 / 8 : ℝ) ^ (i + 45)) =
        fun i : ℕ ↦ ((600000 : ℝ) * (5 / 8 : ℝ) ^ 45) * (5 / 8 : ℝ) ^ i := by
      funext i; rw [pow_add]; ring
    have hg : Summable fun i : ℕ ↦ (600000 : ℝ) * (5 / 8 : ℝ) ^ (i + 45) := by
      rw [e]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ i : ℕ, ‖cR67 (i + 45) / ((i + 45 : ℕ) : ℝ) * q67 ^ (i + 45)‖ ≤
        (600000 : ℝ) * (5 / 8 : ℝ) ^ (i + 45) := fun i ↦ by
      have hm1 : (1 : ℝ) ≤ ((i + 45 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 45)
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((i + 45 : ℕ) : ℝ)),
        abs_of_nonneg (pow_nonneg hq0.le _)]
      have hdiv : |cR67 (i + 45)| / ((i + 45 : ℕ) : ℝ) ≤ |cR67 (i + 45)| :=
        div_le_self (abs_nonneg _) hm1
      have hbd : |cR67 (i + 45)| ≤ 600000 * (5 / 4 : ℝ) ^ (i + 45) :=
        (abs_cR67_le (i + 45)).trans (poly_le_geom67 (i + 45))
      have hqpow : q67 ^ (i + 45) ≤ (1 / 2 : ℝ) ^ (i + 45) := pow_le_pow_left₀ hq0.le hq_hi _
      calc |cR67 (i + 45)| / ((i + 45 : ℕ) : ℝ) * q67 ^ (i + 45)
          ≤ |cR67 (i + 45)| * q67 ^ (i + 45) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ (600000 * (5 / 4 : ℝ) ^ (i + 45)) * (1 / 2 : ℝ) ^ (i + 45) :=
            mul_le_mul hbd hqpow (by positivity) (by positivity)
        _ = (600000 : ℝ) * (5 / 8 : ℝ) ^ (i + 45) := by
            rw [mul_assoc, ← mul_pow]; norm_num
    have hsum_g : ∑' i : ℕ, (600000 : ℝ) * (5 / 8 : ℝ) ^ (i + 45) =
        1600000 * (5 / 8 : ℝ) ^ 45 := by
      rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hnum : (1600000 : ℝ) * (5 / 8 : ℝ) ^ 45 ≤ 1 / 100 := by norm_num
    refine (?_ : |∑' i : ℕ, _| ≤ ∑' i : ℕ, (600000 : ℝ) * (5 / 8 : ℝ) ^ (i + 45)).trans
      (by rw [hsum_g]; exact hnum)
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hg.hasSum hle
  have hsum_eq : ∑ i ∈ Finset.range 42, cR67 (i + 1 + 1 + 1) / ((i + 1 + 1 + 1 : ℕ) : ℝ) *
        q67 ^ (i + 1 + 1 + 1) =
      ∑ i ∈ Finset.range 42, cR67 (i + 3) / ((i + 3 : ℕ) : ℝ) * q67 ^ (i + 3) :=
    Finset.sum_congr rfl fun i _ ↦ rfl
  rw [h0, show (0 : ℕ) + 1 = 1 from rfl, h1, show (1 : ℕ) + 1 = 2 from rfl, h2, hsum_eq]
  have e : (∑ i ∈ Finset.range 42, cR67 (i + 3) / ((i + 3 : ℕ) : ℝ) * q67 ^ (i + 3)) +
      q67 ^ 2 + q67 + 0 +
      (∑' i : ℕ, cR67 (i + 45) / ((i + 45 : ℕ) : ℝ) * q67 ^ (i + 45)) - (q67 + q67 ^ 2) =
      (∑ i ∈ Finset.range 42, cR67 (i + 3) / ((i + 3 : ℕ) : ℝ) * q67 ^ (i + 3)) +
      (∑' i : ℕ, cR67 (i + 45) / ((i + 45 : ℕ) : ℝ) * q67 ^ (i + 45)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **`0 < L(f₆₇, 1)`.** -/
theorem L67_re_pos : 0 < L67.re := by
  obtain ⟨hlo, _⟩ := q67_bounds
  have h := (abs_le.mp abs_eichler67_sub_le).1
  rw [L67_re_eq]
  nlinarith

/-- **`L(f₆₇, 1) ≤ 91/50`.** -/
theorem L67_re_le : L67.re ≤ 91 / 50 := by
  obtain ⟨_, hhi⟩ := q67_bounds
  have h := (abs_le.mp abs_eichler67_sub_le).2
  have hq0 := q67_pos
  rw [L67_re_eq]
  nlinarith

/-! ## Real period lower bound `20/21 ≤ Ω(67a1)` -/

private theorem lintegral_Ioi_inv_sqrt_mul_cube67 {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (√(C * x ^ 3))⁻¹ = ENNReal.ofReal (2 / √(C * a)) := by
  have hfn_eq : ∀ x ∈ Ioi a, (√(C * x ^ 3))⁻¹ = (√C)⁻¹ * x ^ (-3 / 2 : ℝ) := fun x hx ↦ by
    have hx0 : 0 < x := ha.trans hx
    rw [Real.sqrt_mul hC.le, mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx0.le, ← Real.rpow_neg hx0.le]
    congr 1; norm_num
  have hint_rpow : IntegrableOn (fun x : ℝ ↦ (√C)⁻¹ * x ^ (-3 / 2 : ℝ)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) ha).const_mul _
  have hint_sqrt : IntegrableOn (fun x : ℝ ↦ (√(C * x ^ 3))⁻¹) (Ioi a) :=
    hint_rpow.congr_fun (fun x hx ↦ (hfn_eq x hx).symm) measurableSet_Ioi
  have hboch : ∫ x in Ioi a, (√(C * x ^ 3))⁻¹ = 2 / √(C * a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfn_eq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) ha]
    have ha_pow : a ^ (-3 / 2 + 1 : ℝ) = (√a)⁻¹ := by
      rw [show (-3 / 2 + 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ha.le,
        ← Real.sqrt_eq_rpow]
    rw [ha_pow, Real.sqrt_mul hC.le]
    have hsqC : √C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    have hsqa : √a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    field_simp; norm_num
  rw [← hboch]
  exact (ofReal_integral_eq_lintegral_ofReal hint_sqrt
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
      inv_nonneg.mpr (Real.sqrt_nonneg _))).symm

theorem isGlobalMinimal_E67Q : WeierstrassCurve.IsGlobalMinimal ℤ E67Q := by
  have hc4 : curve67a1.c₄ = 592 := by simp [c₄, b₂, b₄]
  have hcop : IsCoprime curve67a1.Δ curve67a1.c₄ := by
    rw [Δ_curve67a1, hc4, Int.isCoprime_iff_gcd_eq_one]
    norm_num
  exact WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve67a1 hcop

theorem Δ_E67Q : E67Q.Δ = -67 := by
  simp only [E67Q, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_curve67a1]
  norm_num

/-- The least positive real period `ω₆₇` of `67a1`. -/
def ω67 : ℝ := (exists_isRealPeriod_periodLattice E67Q).choose

theorem isRealPeriod_ω67 :
    S51.IsRealPeriod (E67Q.baseChange ℂ).periodLattice.toAddSubgroup ω67 :=
  (exists_isRealPeriod_periodLattice E67Q).choose_spec

/-- **`Ω(67a1) = ω₆₇`** (`Δ = −67 < 0`, one real component). -/
theorem minimalRealPeriod_E67Q_eq : E67Q.minimalRealPeriod = ω67 := by
  rw [isGlobalMinimal_E67Q.minimalRealPeriod_eq]
  exact realPeriod_baseChange_eq E67Q (by rw [Δ_E67Q]; norm_num)
    isRealPeriod_ω67.1 isRealPeriod_ω67.2.1 isRealPeriod_ω67.2.2

/-- **`20/21 ≤ ω₆₇ = Ω(67a1)`**: `e₆₇ < 17/4`, so `ω₆₇ / 2 ≥ ∫_{17/4}^∞ (4X³)^{-1/2} dX = 2/√17 ≥ 10/21`. -/
theorem omega67_ge : 20 / 21 ≤ ω67 := by
  have hω := isRealPeriod_ω67
  have hlat : (periodPair E67Q).lattice = (E67Q.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange E67Q).choose_spec.1
  have hreal : ∀ z ∈ (periodPair E67Q).lattice, z.im = 0 → ∃ n : ℤ, z = n * ω67 := by
    rw [hlat]; exact hω.2.2
  have hmem : (ω67 : ℂ) ∈ (periodPair E67Q).lattice := by rw [hlat]; exact hω.2.1
  set e : ℝ := reP (periodPair E67Q) (ω67 / 2)
  have hroot : 4 * e ^ 3 - (148 / 3) * e - 1801 / 27 = 0 :=
    cubic_reP_half _ hω.1 hreal hmem g₂_E67Q g₃_E67Q
  have hcubic_pos : ∀ X : ℝ, 17 / 4 ≤ X → 0 < 4 * X ^ 3 - (148 / 3) * X - 1801 / 27 := fun X hX ↦ by
    have hid : 4 * X ^ 3 - (148 / 3) * X - 1801 / 27 =
        (X - 17 / 4) * (4 * X ^ 2 + 17 * X + 275 / 12) + 13259 / 432 := by ring
    rw [hid]
    have hq : 0 ≤ 4 * X ^ 2 + 17 * X + 275 / 12 := by nlinarith
    nlinarith
  have he_lt : e < 17 / 4 := by
    by_contra hge
    exact (hcubic_pos e (not_lt.mp hge)).ne' hroot
  have hint := setLIntegral_Ioi_inv_sqrt_cubic _ hω.1 hreal hmem g₂_E67Q g₃_E67Q
  change ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - 148 / 3 * X - 1801 / 27))⁻¹ =
    ENNReal.ofReal (ω67 / 2) at hint
  have hsub : Ioi (17 / 4 : ℝ) ⊆ Ioi e := fun X hX ↦ lt_trans he_lt hX
  have hmono : ∫⁻ X in Ioi (17 / 4 : ℝ), ENNReal.ofReal (√(4 * X ^ 3))⁻¹ ≤
      ∫⁻ X in Ioi (17 / 4 : ℝ), ENNReal.ofReal (√(4 * X ^ 3 - 148 / 3 * X - 1801 / 27))⁻¹ := by
    refine setLIntegral_mono' measurableSet_Ioi fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
    have hCpos := hcubic_pos X hX.le
    have hCle : 4 * X ^ 3 - 148 / 3 * X - 1801 / 27 ≤ 4 * X ^ 3 := by linarith [hX.out]
    exact inv_anti₀ (Real.sqrt_pos.mpr hCpos) (Real.sqrt_le_sqrt hCle)
  have hval := lintegral_Ioi_inv_sqrt_mul_cube67 (a := (17 / 4 : ℝ)) (C := (4 : ℝ))
    (by norm_num) (by norm_num)
  have hge_half : (10 / 21 : ℝ) ≤ 2 / √(4 * (17 / 4 : ℝ)) := by
    have hsq17 : √(4 * (17 / 4 : ℝ)) ≤ 21 / 5 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hpos17 : 0 < √(4 * (17 / 4 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    rw [le_div_iff₀ hpos17]
    linarith
  have hsum : ENNReal.ofReal (10 / 21) ≤ ENNReal.ofReal (ω67 / 2) := by
    calc ENNReal.ofReal (10 / 21)
        ≤ ENNReal.ofReal (2 / √(4 * (17 / 4 : ℝ))) := ENNReal.ofReal_le_ofReal hge_half
      _ = ∫⁻ X in Ioi (17 / 4 : ℝ), ENNReal.ofReal (√(4 * X ^ 3))⁻¹ := hval.symm
      _ ≤ ∫⁻ X in Ioi (17 / 4 : ℝ), ENNReal.ofReal (√(4 * X ^ 3 - 148 / 3 * X - 1801 / 27))⁻¹ := hmono
      _ ≤ ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - 148 / 3 * X - 1801 / 27))⁻¹ :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal (ω67 / 2) := hint
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith [hω.1] : 0 ≤ ω67 / 2)).mp hsum
  linarith

/-- **`L(f₆₇, 1) < 2 Ω(67a1)`**. -/
theorem L67_re_lt_two_minimalRealPeriod : L67.re < 2 * E67Q.minimalRealPeriod := by
  rw [minimalRealPeriod_E67Q_eq]
  linarith [L67_re_le, omega67_ge]

end TauTrack.Level67
