/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level109.Modularity109
public import TauTrack.Bridge37b.Connected
public import TauTrack.PeriodBridge.Manin
public import TauTrack.PeriodBridge.CentralValue
public import TauTrack.Szpiro.RealPeriodPositive
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The period bridge `X₀(109) → 109a1`, its Fricke relation (`T₀ = O`), and `L(109a1, 1) = Ω`

Constructs the period bridge `bridge109 : PeriodBridge 109 E109Q` from the weight-12 identity
`sturm12_109` on `U109 = {z ∈ ℍ : F₁₀₉(z) · φ₁₀₉(z) · h₁₀₉(z) ≠ 0}`, establishes its Fricke
relation `fricke109 : bridge109.FrickeRelation (-1)` with **`fricke109.T₀ = 0`** (from Manin's
relation at `p = 2` and `p = 5`: `2 L, 3 L ∈ Λ_{109a1} ⇒ L ∈ Λ_{109a1}`), and proves:

* `lift109_zero`: `eichler cusp109 z ∉ Λ_{109a1}`, `℘(𝓔) = pU109`, `℘'(𝓔) = qU109` on `U109`.
* `L109_re_pos`, `L109_re_lt`: `0 < L(f₁₀₉, 1) < 2`.
* `omega109_gt_one`: `1 < ω₁₀₉ = Ω(109a1)`, hence `L(f₁₀₉, 1) < 2 Ω(109a1)` and
  `L(109a1, 1) = Ω(109a1)`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology MeasureTheory CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve PowerSeries ModularForm TauCeti
open scoped MatrixGroups Manifold PeriodPair ENNReal

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.Level109

open TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.Bridge37b TauTrack.EichlerFricke TauTrack.HeegnerBridge
open TauTrack.HeegnerBridge.Instances TauTrack.PeriodBridge TauTrack.Szpiro.RealPeriod

/-! ## Nonvanishing of `F₁₀₉`, `φ₁₀₉`, `h₁₀₉` and weight-12 evaluation on `ℍ` -/

private theorem coeff_add_mul_of_lt109 {R : Type*} [CommRing R] {A B : R⟦X⟧} {a b : ℕ}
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

theorem coeff_F109_lt {i : ℕ} (hi : i < 2) : coeff i F109 = 0 := by
  interval_cases i
  · exact coeff_F109_zero
  · exact coeff_F109_one

theorem coeff_two_h109 : coeff 2 h109 = -32 := by
  have hF : ∀ j < 2, coeff j (Szpiro.Cartier.theta F109) = 0 := fun j hj ↦ by
    rw [Szpiro.Cartier.coeff_theta, coeff_F109_lt hj, mul_zero]
  have h1 : coeff 2 (F109 * Szpiro.Cartier.theta G109) = 0 := by
    have ha := coeff_add_mul_of_lt109 (A := F109) (B := Szpiro.Cartier.theta G109) (a := 2) (b := 0)
      (fun _ h ↦ coeff_F109_lt h) (by intro j hj; omega)
    rw [add_zero, Szpiro.Cartier.coeff_theta, Nat.cast_zero, zero_mul, mul_zero] at ha
    exact ha
  have h2 : coeff 2 (G109 * Szpiro.Cartier.theta F109) =
      coeff 0 G109 * coeff 2 (Szpiro.Cartier.theta F109) :=
    coeff_add_mul_of_lt109 (a := 0) (b := 2) (by intro i hi; omega) hF
  rw [h109, map_sub, h1, h2, Szpiro.Cartier.coeff_theta, coeff_F109_two, coeff_G109_zero]
  norm_num

theorem qExpansion_F109MF_ne_zero : qExpansion 1 F109MF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 2) map_F109
  rw [h0, coeff_map, coeff_F109_two, map_zero] at h
  norm_num at h

theorem qExpansion_phi109MF_ne_zero : qExpansion 1 phi109MF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 1) map_phi109
  rw [h0, coeff_map, map_zero] at h
  have h1 : ((coeff 1 phi109 : ℤ) : ℂ) = 2 := by
    rw [coeff_phi109_eq 1, qExpansion_cusp109_coeff_eq 1 (by norm_num)]
    norm_cast
  rw [eq_intCast, h1] at h
  norm_num at h

theorem qExpansion_h109MF_ne_zero : qExpansion 1 h109MF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 2) map_h109
  rw [h0, coeff_map, coeff_two_h109, map_zero] at h
  norm_num at h

theorem apply_weight12_109 (τ : ℍ) :
    4 * h109MF τ ^ 2 = phi109MF τ ^ 2 * (F109MF τ * (4 * G109MF τ ^ 3 - 3 * G109MF τ ^ 2 * F109MF τ -
      32 * G109MF τ * F109MF τ ^ 2 - 28 * F109MF τ ^ 3)) := by
  have h := congrArg (fun M : ModularForm (Γ 109) 12 ↦ M τ) sturm12_109
  change 4 * (h109MF τ * h109MF τ) = (phi109MF τ * phi109MF τ) * (F109MF τ *
    (4 * (G109MF τ * (G109MF τ * G109MF τ)) + (-3) * ((G109MF τ * G109MF τ) * F109MF τ) +
      (-32) * (G109MF τ * (F109MF τ * F109MF τ)) + (-28) * (F109MF τ * (F109MF τ * F109MF τ)))) at h
  linear_combination h

theorem apply_smul109 {k : ℤ} (M : ModularForm (Γ 109) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 109)
    (w : ℍ) : M (γ • w) = denom γ w ^ k * M w := by
  have h := congrFun (M.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) w
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_slash_apply] at h
  have hd := denom_ne_zero γ w
  have h' : M (γ • w) * denom γ w ^ (-k) = M w := h
  rw [← h', _root_.zpow_neg]
  field_simp [hd]

/-! ## The domain `U109` and elliptic logarithm lift -/

private theorem isOpen_upper109 : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem analyticOnNhd_comp109 {k : ℤ} (M : ModularForm (Γ 109) k) :
    AnalyticOnNhd ℂ (⇑M ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp M.holo').analyticOnNhd isOpen_upper109

def gU109 (z : ℂ) : ℂ := F109MF (ofComplex z) * phi109MF (ofComplex z) * h109MF (ofComplex z)

/-- The open connected `Γ₀(109)`-stable domain `{z ∈ ℍ : F₁₀₉(z) · φ₁₀₉(z) · h₁₀₉(z) ≠ 0}`. -/
def U109 : Set ℂ := {z : ℂ | 0 < z.im ∧ gU109 z ≠ 0}

theorem analyticOnNhd_gU109 : AnalyticOnNhd ℂ gU109 {z : ℂ | 0 < z.im} := fun z hz ↦
  ((analyticOnNhd_comp109 F109MF z hz).mul (analyticOnNhd_comp109 phi109MF z hz)).mul
    (analyticOnNhd_comp109 h109MF z hz)

theorem gU109_coe (τ : ℍ) : gU109 τ = F109MF τ * phi109MF τ * h109MF τ := by
  simp only [gU109, ofComplex_apply]

theorem mem_U109_coe {τ : ℍ} : (τ : ℂ) ∈ U109 ↔ F109MF τ ≠ 0 ∧ phi109MF τ ≠ 0 ∧ h109MF τ ≠ 0 := by
  simp only [U109, Set.mem_ofPred_eq, gU109_coe, ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h ↦ ⟨h.2.1.1, h.2.1.2, h.2.2⟩, fun h ↦ ⟨τ.im_pos, ⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem mem_U109 {z : ℂ} (hz : z ∈ U109) :
    F109MF (ofComplex z) ≠ 0 ∧ phi109MF (ofComplex z) ≠ 0 ∧ h109MF (ofComplex z) ≠ 0 := by
  have h := hz.2
  simp only [gU109, ne_eq, mul_eq_zero, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem exists_mem_U109 : ∃ τ : ℍ, (τ : ℂ) ∈ U109 := by
  obtain ⟨τ, hτ⟩ := (((eventually_ne_zero_atImInfty F109MF qExpansion_F109MF_ne_zero).and
    (eventually_ne_zero_atImInfty phi109MF qExpansion_phi109MF_ne_zero)).and
    (eventually_ne_zero_atImInfty h109MF qExpansion_h109MF_ne_zero)).exists
  exact ⟨τ, mem_U109_coe.mpr ⟨hτ.1.1, hτ.1.2, hτ.2⟩⟩

theorem isOpen_U109 : IsOpen U109 := by
  have h := analyticOnNhd_gU109.continuousOn.isOpen_inter_preimage isOpen_upper109
    (isOpen_compl_singleton (x := (0 : ℂ)))
  have e : U109 = {z : ℂ | 0 < z.im} ∩ gU109 ⁻¹' {0}ᶜ := Set.ext fun _ ↦ Iff.rfl
  rw [e]
  exact h

theorem isPreconnected_U109 : IsPreconnected U109 := by
  obtain ⟨τ, hτ⟩ := exists_mem_U109
  exact isPreconnected_upper_setOf_ne_zero analyticOnNhd_gU109 τ.im_pos hτ.2

theorem mem_closure_U109 (τ : ℍ) : (τ : ℂ) ∈ closure U109 := by
  by_contra hnot
  rw [mem_closure_iff_nhds] at hnot
  push Not at hnot
  obtain ⟨t, ht, hdisj⟩ := hnot
  have h0_ev : gU109 =ᶠ[𝓝 (τ : ℂ)] 0 := by
    filter_upwards [ht, isOpen_upper109.mem_nhds τ.im_pos] with z hzt hzim
    by_contra hgne
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzt, hzim, hgne⟩
  have h0_all : EqOn gU109 0 {z : ℂ | 0 < z.im} :=
    analyticOnNhd_gU109.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected τ.im_pos h0_ev
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U109
  exact hτ₀.2 (h0_all hτ₀.1)

theorem smul_mem_U109 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 109) {τ : ℍ} (hτ : (τ : ℂ) ∈ U109) :
    ((γ • τ : ℍ) : ℂ) ∈ U109 := by
  obtain ⟨h1, h2, h3⟩ := mem_U109_coe.mp hτ
  have hd := denom_ne_zero γ τ
  rw [mem_U109_coe, apply_smul109 F109MF hγ, apply_smul109 phi109MF hγ, apply_smul109 h109MF hγ]
  exact ⟨mul_ne_zero (zpow_ne_zero _ hd) h1, mul_ne_zero (zpow_ne_zero _ hd) h2,
    mul_ne_zero (zpow_ne_zero _ hd) h3⟩

/-- `p = x + b₂ / 12 = G₁₀₉ / F₁₀₉ − 1/4`. -/
def pU109 (z : ℂ) : ℂ := G109MF (ofComplex z) / F109MF (ofComplex z) - 1 / 4

/-- `q = 2y + x = 2 h₁₀₉ / (F₁₀₉² φ₁₀₉)`. -/
def qU109 (z : ℂ) : ℂ := 2 * h109MF (ofComplex z) / (F109MF (ofComplex z) ^ 2 * phi109MF (ofComplex z))

/-- Eichler integral of `f₁₀₉` on `ℂ`. -/
def eU109 : ℂ → ℂ := eichler cusp109 ∘ ofComplex

theorem c₄_E109Q : (E109Q.c₄ : ℂ) = 393 := by
  simp only [E109Q, curve109a1, WeierstrassCurve.baseChange,
    WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem c₆_E109Q : (E109Q.c₆ : ℂ) = 7803 := by
  simp only [E109Q, curve109a1, WeierstrassCurve.baseChange,
    WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem g₂_E109Q : (periodPair E109Q).g₂ = ((131 / 4 : ℝ) : ℂ) := by
  rw [periodPair_g₂, c₄_E109Q]
  push_cast
  norm_num

theorem g₃_E109Q : (periodPair E109Q).g₃ = ((289 / 8 : ℝ) : ℂ) := by
  rw [periodPair_g₃, c₆_E109Q]
  push_cast
  norm_num

theorem qU109_sq {z : ℂ} (hz : z ∈ U109) :
    qU109 z ^ 2 = 4 * pU109 z ^ 3 - (periodPair E109Q).g₂ * pU109 z - (periodPair E109Q).g₃ := by
  obtain ⟨hF, hφ, -⟩ := mem_U109 hz
  have h := apply_weight12_109 (ofComplex z)
  rw [g₂_E109Q, g₃_E109Q]
  simp only [qU109, pU109]
  push_cast
  have hmul : 4 * (G109MF (ofComplex z) / F109MF (ofComplex z) - 1 / 4) ^ 3 -
        (131 / 4 : ℂ) * (G109MF (ofComplex z) / F109MF (ofComplex z) - 1 / 4) - 289 / 8 =
      (4 * G109MF (ofComplex z) ^ 3 - 3 * G109MF (ofComplex z) ^ 2 * F109MF (ofComplex z) -
        32 * G109MF (ofComplex z) * F109MF (ofComplex z) ^ 2 - 28 * F109MF (ofComplex z) ^ 3) /
        F109MF (ofComplex z) ^ 3 := by
    field_simp
    ring
  rw [hmul]
  field_simp
  linear_combination h

private theorem hasDerivAt_comp109 {k : ℤ} (M : ModularForm (Γ 109) k) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (⇑M ∘ ofComplex) (2 * π * I * 𝒟 (⇑M) (ofComplex z)) z := by
  have hd := ((analyticOnNhd_comp109 M z hz).differentiableAt).hasDerivAt
  have he := deriv_comp_ofComplex_eq (⇑M) (ofComplex z)
  rw [coe_ofComplex_of_im_pos hz] at he
  rwa [he] at hd

private theorem hasDerivAt_eU109 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt eU109 (π * I * phi109MF (ofComplex z)) z := by
  have h := hasDerivAt_eichler cusp109 hz
  rw [coe_phi109MF]
  refine h.congr_deriv ?_
  ring

theorem deriv_pU109 {z : ℂ} (hz : z ∈ U109) : deriv pU109 z = deriv eU109 z * qU109 z := by
  obtain ⟨hF, hφ, -⟩ := mem_U109 hz
  have hG := hasDerivAt_comp109 G109MF hz.1
  have hFd := hasDerivAt_comp109 F109MF hz.1
  have hp : HasDerivAt pU109
      ((2 * π * I * 𝒟 (⇑G109MF) (ofComplex z) * F109MF (ofComplex z) -
        G109MF (ofComplex z) * (2 * π * I * 𝒟 (⇑F109MF) (ofComplex z))) / F109MF (ofComplex z) ^ 2) z :=
    (hG.div hFd hF).sub_const (1 / 4)
  have hh : h109MF (ofComplex z) = F109MF (ofComplex z) * 𝒟 (⇑G109MF) (ofComplex z) -
      G109MF (ofComplex z) * 𝒟 (⇑F109MF) (ofComplex z) := congrFun coe_h109MF (ofComplex z)
  rw [hp.deriv, (hasDerivAt_eU109 hz.1).deriv, qU109, hh]
  field_simp

theorem deriv_eU109_ne_zero {z : ℂ} (hz : z ∈ U109) : deriv eU109 z ≠ 0 := by
  obtain ⟨-, hφ, -⟩ := mem_U109 hz
  rw [(hasDerivAt_eU109 hz.1).deriv]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero) hφ

/-- **Elliptic logarithm lift of `(pU109, qU109)` along `U109`.** -/
theorem exists_lift109 : ∃ c : ℂ, ∀ z ∈ U109, eU109 z + c ∉ (periodPair E109Q).lattice ∧
    ℘[periodPair E109Q] (eU109 z + c) = pU109 z ∧ ℘'[periodPair E109Q] (eU109 z + c) = qU109 z := by
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U109
  obtain ⟨hF₀, hφ₀, hh₀⟩ := mem_U109 hτ₀
  have hpD : DifferentiableOn ℂ pU109 U109 := fun z hz ↦
    (((hasDerivAt_comp109 G109MF hz.1).div (hasDerivAt_comp109 F109MF hz.1) (mem_U109 hz).1).sub_const
      (1 / 4 : ℂ)).differentiableAt.differentiableWithinAt
  have heD : DifferentiableOn ℂ eU109 U109 := fun z hz ↦
    (hasDerivAt_eU109 hz.1).differentiableAt.differentiableWithinAt
  have hq : ContinuousAt qU109 (τ₀ : ℂ) := by
    have hH := analyticOnNhd_comp109 h109MF _ hτ₀.1
    have hFa := analyticOnNhd_comp109 F109MF _ hτ₀.1
    have hφa := analyticOnNhd_comp109 phi109MF _ hτ₀.1
    exact ((analyticAt_const.mul hH).div ((hFa.pow 2).mul hφa)
      (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)).continuousAt
  have hq₀ : qU109 (τ₀ : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hh₀) (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)
  exact Szpiro.CurveLift.exists_lift (periodPair E109Q) isOpen_U109 isPreconnected_U109 hpD heD
    (fun z hz ↦ qU109_sq hz) (fun z hz ↦ deriv_pU109 hz) (fun z hz ↦ deriv_eU109_ne_zero hz)
    hτ₀ hq hq₀

theorem pU109_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 109) {τ : ℍ} (hτ : (τ : ℂ) ∈ U109) :
    pU109 ((γ • τ : ℍ) : ℂ) = pU109 τ := by
  obtain ⟨hF, -, -⟩ := mem_U109_coe.mp hτ
  have hd := zpow_ne_zero (2 : ℤ) (denom_ne_zero γ τ)
  simp only [pU109, ofComplex_apply]
  rw [apply_smul109 G109MF hγ, apply_smul109 F109MF hγ]
  field_simp

theorem qU109_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 109) {τ : ℍ} (hτ : (τ : ℂ) ∈ U109) :
    qU109 ((γ • τ : ℍ) : ℂ) = qU109 τ := by
  obtain ⟨hF, hφ, -⟩ := mem_U109_coe.mp hτ
  have hd := denom_ne_zero γ τ
  simp only [qU109, ofComplex_apply]
  rw [apply_smul109 h109MF hγ, apply_smul109 F109MF hγ, apply_smul109 phi109MF hγ]
  have e6 : denom γ τ ^ (6 : ℤ) = (denom γ τ ^ (2 : ℤ)) ^ 2 * denom γ τ ^ (2 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hd]
    norm_num
  rw [e6]
  have h2 := zpow_ne_zero (2 : ℤ) hd
  field_simp

/-- **The periods of `f₁₀₉` lie in `Λ_{109a1}`.** -/
theorem period_mem_periodLattice109 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 109) :
    2 * π * I * Manin.LevelN.period cusp109 γ ∈ (E109Q.baseChange ℂ).periodLattice := by
  have hlat : (periodPair E109Q).lattice = (E109Q.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange E109Q).choose_spec.1
  obtain ⟨c, hc⟩ := exists_lift109
  obtain ⟨τ, hτ⟩ := exists_mem_U109
  have hγτ := smul_mem_U109 hγ hτ
  obtain ⟨h1, h2, h3⟩ := hc _ hγτ
  obtain ⟨h1', h2', h3'⟩ := hc _ hτ
  have hsub := Szpiro.CurveLift.sub_mem_lattice_of_eq (periodPair E109Q) h1 h1'
    (by rw [h2, h2', pU109_smul hγ hτ]) (by rw [h3, h3', qU109_smul hγ hτ])
  have e : eU109 ((γ • τ : ℍ) : ℂ) + c - (eU109 τ + c) =
      2 * π * I * Manin.LevelN.period cusp109 γ := by
    simp only [eU109, Function.comp_apply, ofComplex_apply]
    rw [eichler_smul cusp109 hγ]
    ring
  rw [← hlat, ← e]
  exact hsub

/-! ## Lifting constant `c ∈ Λ_{109a1}` (`G₁₀₉ / F₁₀₉ → ∞` at `i∞`) -/

private theorem tendsto_G109MF_div_F109MF :
    Tendsto (fun τ : ℍ ↦ G109MF τ / F109MF τ) atImInfty (Bornology.cobounded ℂ) := by
  have hG_an := ModularFormClass.analyticAt_cuspFunction_zero G109MF one_pos
    (one_mem_strictPeriods_Gamma0_map 109)
  have hF_an := ModularFormClass.analyticAt_cuspFunction_zero F109MF one_pos
    (one_mem_strictPeriods_Gamma0_map 109)
  have hG0 : cuspFunction 1 G109MF 0 = 4 := by
    have h0 := congrArg (coeff 0) map_G109
    rw [coeff_map, coeff_G109_zero] at h0
    have hq0 : (qExpansion 1 G109MF).coeff 0 = cuspFunction 1 G109MF 0 := by
      rw [UpperHalfPlane.qExpansion_coeff]
      simp [iteratedDeriv_zero]
    rw [← hq0, ← h0]; norm_num
  have hF0 : cuspFunction 1 F109MF 0 = 0 := by
    have h0 := congrArg (coeff 0) map_F109
    rw [coeff_map, coeff_F109_zero] at h0
    have hq0 : (qExpansion 1 F109MF).coeff 0 = cuspFunction 1 F109MF 0 := by
      rw [UpperHalfPlane.qExpansion_coeff]
      simp [iteratedDeriv_zero]
    rw [← hq0, ← h0]; norm_num
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝 0) :=
    _root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos
  have hG_tend : Tendsto (fun τ : ℍ ↦ G109MF τ) atImInfty (𝓝 4) := by
    have h1 := hG_an.continuousAt.tendsto.comp hq
    rw [hG0] at h1
    exact h1.congr fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero
      (SlashInvariantFormClass.periodic_comp_ofComplex G109MF (one_mem_strictPeriods_Gamma0_map 109))
  have hF_tend : Tendsto (fun τ : ℍ ↦ F109MF τ) atImInfty (𝓝 0) := by
    have h1 := hF_an.continuousAt.tendsto.comp hq
    rw [hF0] at h1
    exact h1.congr fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero
      (SlashInvariantFormClass.periodic_comp_ofComplex F109MF (one_mem_strictPeriods_Gamma0_map 109))
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hF_ne : ∀ᶠ τ : ℍ in atImInfty, F109MF τ ≠ 0 :=
    eventually_ne_zero_atImInfty F109MF qExpansion_F109MF_ne_zero
  have hG_ge : ∀ᶠ τ : ℍ in atImInfty, (2 : ℝ) ≤ ‖G109MF τ‖ := by
    have h := hG_tend.norm.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ) < ‖(4 : ℂ)‖))
    filter_upwards [h] with τ hτ; exact hτ.le
  have hF_inv : Tendsto (fun τ : ℍ ↦ (‖F109MF τ‖)⁻¹) atImInfty atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hF_tend.norm.trans (by simp), ?_⟩)
    filter_upwards [hF_ne] with τ hτ; exact norm_pos_iff.mpr hτ
  refine tendsto_atTop_mono' atImInfty ?_ (hF_inv.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [hG_ge] with τ hτ
  rw [norm_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hτ (inv_nonneg.mpr (norm_nonneg _))

theorem tendsto_eichler_cusp109 : Tendsto (eichler cusp109) atImInfty (𝓝 0) :=
  isZeroAtImInfty_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex cusp109 (one_mem_strictPeriods_Gamma0_map 109))
    (ModularFormClass.holo cusp109) (ModularFormClass.bdd_at_infty cusp109) 0

/-- **The integration constant of `exists_lift109` lies in `Λ_{109a1}`.** -/
theorem lift109_zero : ∀ z ∈ U109, eU109 z ∉ (periodPair E109Q).lattice ∧
    ℘[periodPair E109Q] (eU109 z) = pU109 z ∧ ℘'[periodPair E109Q] (eU109 z) = qU109 z := by
  set Λ := periodPair E109Q
  obtain ⟨c, hc⟩ := exists_lift109
  have hcΛ : c ∈ Λ.lattice := by
    by_contra hcn
    have h0 : Tendsto (fun τ : ℍ ↦ eichler cusp109 τ + c) atImInfty (𝓝 c) := by
      simpa using tendsto_eichler_cusp109.add_const c
    have h1 := ((Λ.analyticOnNhd_weierstrassP c hcn).continuousAt.tendsto.comp h0).norm
    have hU_ev : ∀ᶠ τ : ℍ in atImInfty, (τ : ℂ) ∈ U109 := by
      filter_upwards [eventually_ne_zero_atImInfty F109MF qExpansion_F109MF_ne_zero,
        eventually_ne_zero_atImInfty phi109MF qExpansion_phi109MF_ne_zero,
        eventually_ne_zero_atImInfty h109MF qExpansion_h109MF_ne_zero] with τ h1 h2 h3
      exact mem_U109_coe.mpr ⟨h1, h2, h3⟩
    have hev : ∀ᶠ τ : ℍ in atImInfty,
        ‖℘[Λ] (eichler cusp109 τ + c)‖ = ‖G109MF τ / F109MF τ - 1 / 4‖ := by
      filter_upwards [hU_ev] with τ hτ
      have h := (hc (τ : ℂ) hτ).2.1
      simp only [eU109, pU109, Function.comp_apply, ofComplex_apply] at h
      rw [h]
    have h2 : Tendsto (fun τ : ℍ ↦ ‖G109MF τ / F109MF τ - 1 / 4‖) atImInfty (𝓝 ‖℘[Λ] c‖) :=
      h1.congr' hev
    have hp_cob : Tendsto (fun τ : ℍ ↦ ‖G109MF τ / F109MF τ - 1 / 4‖) atImInfty atTop := by
      have hG := tendsto_norm_atTop_iff_cobounded.mpr tendsto_G109MF_div_F109MF
      have hle : ∀ τ : ℍ, ‖G109MF τ / F109MF τ‖ - ‖(1 / 4 : ℂ)‖ ≤ ‖G109MF τ / F109MF τ - 1 / 4‖ := fun τ ↦ by
        have htri := norm_add_le (G109MF τ / F109MF τ - 1 / 4) (1 / 4 : ℂ)
        rw [sub_add_cancel] at htri
        linarith
      exact tendsto_atTop_mono hle (hG.atTop_add tendsto_const_nhds)
    exact not_tendsto_atTop_of_tendsto_nhds h2 hp_cob
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hc z hz
  refine ⟨fun hmem ↦ h1 (add_mem hmem hcΛ), ?_, ?_⟩
  · exact (Λ.weierstrassP_add_coe (eU109 z) ⟨c, hcΛ⟩).symm.trans h2
  · exact (Λ.derivWeierstrassP_add_coe (eU109 z) ⟨c, hcΛ⟩).symm.trans h3

/-! ## The period bridge `bridge109` and `fricke109` (`T₀ = 0` via Manin at `p = 2, 5`) -/

/-- **The period bridge `X₀(109) → 109a1`**: `τ ↦ exp_W(𝓔_{f₁₀₉}(τ))`. -/
def bridge109 : PeriodBridge 109 E109Q :=
  PeriodBridge.ofLattice cusp109 modularity_E109Q fun _ hγ ↦ period_mem_periodLattice109 hγ

theorem bridge109_f : bridge109.f = cusp109 := rfl

theorem frickeEigen_cusp109 : FrickeEigen cusp109 (-1) :=
  frickeEigen_neg_one_of_slash cusp109 slash_fricke_cusp109

/-- `L(f₁₀₉, 1)`. -/
abbrev L109 : ℂ := ModularForm.L two_pos cusp109 1

theorem L109_eq_re : L109 = ((L109.re : ℝ) : ℂ) :=
  EichlerFricke.L_one_eq_re cusp109 frickeEigen_cusp109 bridge109.coeff_im_eq_zero

/-- **`L(f₁₀₉, 1) ∈ Λ_{109a1}`** by Manin's relation at `p = 2` (`1 + 2 − a₂ = 2`) and
`p = 5` (`1 + 5 − a₅ = 3`): `L = 3L − 2L ∈ Λ_{109a1}`! -/
theorem L109_mem_periodLattice : L109 ∈ (E109Q.baseChange ℂ).periodLattice := by
  have h2 : 2 * L109 ∈ (E109Q.baseChange ℂ).periodLattice := by
    have hT := table109.heckeT_prime Nat.prime_two (by decide)
    have h := manin_L_one_mem_omegaLattice cusp109 Nat.prime_two (by norm_num) hT
    have h' := bridge109.omegaLattice_le h
    have ha2 : table109.a 2 = 1 := by decide
    rw [ha2] at h'
    have e : (1 + ((2 : ℕ) : ℂ) - ((1 : ℤ) : ℂ)) * L109 = 2 * L109 := by push_cast; ring
    rwa [e] at h'
  have h5 : 3 * L109 ∈ (E109Q.baseChange ℂ).periodLattice := by
    have hT := table109.heckeT_prime (by norm_num : Nat.Prime 5) (by decide)
    have h := manin_L_one_mem_omegaLattice cusp109 (by norm_num : Nat.Prime 5) (by norm_num) hT
    have h' := bridge109.omegaLattice_le h
    have ha5 : table109.a 5 = 3 := by decide
    rw [ha5] at h'
    have e : (1 + ((5 : ℕ) : ℂ) - ((3 : ℤ) : ℂ)) * L109 = 3 * L109 := by push_cast; ring
    rwa [e] at h'
  have hsub := (E109Q.baseChange ℂ).periodLattice.sub_mem h5 h2
  convert hsub using 1
  ring

/-- **`exp_W(L(f₁₀₉, 1)) = O`** (`T₀ = 0`). -/
theorem expCurve_L109 : expCurve E109Q L109 = ratPointC E109Q 0 := by
  have hrat0 : ratPointC E109Q 0 = 0 := by
    rw [ratPointC]
    exact Affine.Point.mapAlong_zero (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [hrat0, GenusOneBSD.expCurve_eq_zero_iff]
  exact L109_mem_periodLattice

/-- **The Fricke relation for `bridge109`**: `param(w₁₀₉ τ) = −param(τ)` (`T₀ = O`). -/
def fricke109 : bridge109.FrickeRelation (-1) :=
  FrickeRelation.ofFrickeEigen bridge109 frickeEigen_cusp109 0
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, nsmul_zero 1⟩) expCurve_L109

theorem fricke109_T₀ : fricke109.T₀ = 0 := rfl

/-! ## Bounds `0 < L(f₁₀₉, 1) < 2` and `1 < Ω(109a1)` -/

/-- `q₁₀₉ = e^{−2π / √109}`. -/
def q109 : ℝ := Real.exp (-(2 * π * (1 / √(109 : ℝ))))

theorem q109_pos : 0 < q109 := Real.exp_pos _

/-- Real Fourier coefficients `aₘ` of `f₁₀₉`. -/
def cR109 (m : ℕ) : ℝ := ((coeff m phi109 : ℤ) : ℝ) / 2

theorem coeff_cusp109_eq_cR109 (m : ℕ) : (qExpansion 1 cusp109).coeff m = (cR109 m : ℂ) := by
  have h := coeff_phi109_eq m
  rw [cR109]
  push_cast
  linear_combination -h / 2

theorem cR109_eq_tab {m : ℕ} (hm : m ≤ 348) : cR109 m = (an109.getD m 0 : ℝ) := by
  have h := coeff_cusp109_eq_cR109 m
  rw [qExpansion_cusp109_coeff_eq m hm] at h
  exact_mod_cast h.symm

private theorem rep_le_four_m_add_one109 (c : TauTrack.Siegel.EvenQuatGram 109)
    (hA0 : 0 ≤ c.A 0 0) (hA1 : 0 ≤ c.A 1 1) (hA2 : 0 ≤ c.A 2 2) (hA3 : 0 ≤ c.A 3 3)
    (hB0 : c.A 0 0 ≤ 56) (hB1 : c.A 1 1 ≤ 56) (hB2 : c.A 2 2 ≤ 56) (hB3 : c.A 3 3 ≤ 56)
    (m : ℕ) : (c.lattice.representationNumber (2 * m) : ℝ) ≤ (4 * m + 1) ^ 4 := by
  have hlt (a : ℤ) (ha0 : 0 ≤ a) (ha : a ≤ 56) :
      ((2 * m : ℕ) : ℤ) * a < (109 : ℕ) * (((2 * m : ℕ) : ℤ) + 1) ^ 2 := by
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

/-- Box bound `|aₘ(f₁₀₉)| ≤ 4 · (4m + 1)⁴`. -/
theorem abs_cR109_le (m : ℕ) : |cR109 m| ≤ 4 * (4 * m + 1) ^ 4 := by
  have h2 := rep_le_four_m_add_one109 g109_2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h3 := rep_le_four_m_add_one109 g109_3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h5 := rep_le_four_m_add_one109 g109_5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h8 := rep_le_four_m_add_one109 g109_8 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h20 : (0 : ℝ) ≤ g109_2.lattice.representationNumber (2 * m) := by positivity
  have h30 : (0 : ℝ) ≤ g109_3.lattice.representationNumber (2 * m) := by positivity
  have h50 : (0 : ℝ) ≤ g109_5.lattice.representationNumber (2 * m) := by positivity
  have h80 : (0 : ℝ) ≤ g109_8.lattice.representationNumber (2 * m) := by positivity
  have hc : cR109 m = ((g109_2.lattice.representationNumber (2 * m) : ℝ) +
        g109_8.lattice.representationNumber (2 * m)) / 2 +
      (g109_3.lattice.representationNumber (2 * m) : ℝ) -
      2 * (g109_5.lattice.representationNumber (2 * m) : ℝ) := by
    have he := coeff_cusp109_eq_cR109 m
    rw [qExpansion_cusp109_coeff] at he
    apply Complex.ofReal_injective
    push_cast
    exact he.symm
  rw [hc, abs_le]
  constructor <;> linarith

private theorem poly_le_geom109 (m : ℕ) : (4 * (m : ℝ) + 1) ^ 4 ≤ 600000 * (5 / 4 : ℝ) ^ m := by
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

/-- `1/2 ≤ q₁₀₉ ≤ 3/5`. -/
theorem q109_bounds : 1 / 2 ≤ q109 ∧ q109 ≤ 3 / 5 := by
  have hs0 : 0 < √(109 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : (1044 / 100 : ℝ) < √(109 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(109 : ℝ) < 1045 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(109 : ℝ)) = 2 * π / √(109 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(109 : ℝ) ≤ 5 / 8 := by
      rw [div_le_iff₀ hs0]; nlinarith
    have h18 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have hb := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 8 : ℝ)) (by norm_num)
        (by norm_num)
      linarith [show (1 : ℝ) / (1 - 1 / 8) = 8 / 7 by norm_num]
    have h58 : Real.exp (5 / 8 : ℝ) ≤ 2 := by
      have he : Real.exp (5 / 8 : ℝ) = Real.exp (1 / 8 : ℝ) ^ 5 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [he]
      calc Real.exp (1 / 8 : ℝ) ^ 5 ≤ (8 / 7 : ℝ) ^ 5 :=
            pow_le_pow_left₀ (Real.exp_pos _).le h18 5
        _ ≤ 2 := by norm_num
    have hle : Real.exp (2 * π / √(109 : ℝ)) ≤ 2 :=
      (Real.exp_le_exp.mpr harg).trans h58
    rw [q109, ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
  · have harg : 6 / 10 ≤ 2 * π / √(109 : ℝ) := by
      rw [le_div_iff₀ hs0]; nlinarith
    have h53 : (5 / 3 : ℝ) ≤ Real.exp (6 / 10 : ℝ) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (6 / 10 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs
      linarith
    have hge : (5 / 3 : ℝ) ≤ Real.exp (2 * π / √(109 : ℝ)) :=
      h53.trans (Real.exp_le_exp.mpr harg)
    rw [q109, ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [show ((3 / 5 : ℝ))⁻¹ = 5 / 3 by norm_num]

private theorem qParam_pow_eq109 (t : ℝ) (m : ℕ) :
    Function.Periodic.qParam 1 (Complex.I * (t : ℂ)) ^ m =
      ((Real.exp (-(2 * π * t)) ^ m : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_pow, Complex.ofReal_exp]
  congr 1
  rw [Complex.ofReal_one, div_one]
  congr 1
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (2 * (π : ℂ) * (t : ℂ)) * hI

theorem hasSum_eichler109_re :
    HasSum (fun m : ℕ ↦ cR109 m / m * q109 ^ m)
      (eichler cusp109 (GenusOneBSD.frickeFixedPoint 109)).re := by
  have hsum := TauCeti.hasSum_eichlerIntegral (f := cusp109) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex cusp109
      (TauCeti.one_mem_strictPeriods_Gamma0_map 109))
    (ModularFormClass.holo cusp109) (ModularFormClass.bdd_at_infty cusp109) 1
    (GenusOneBSD.frickeFixedPoint 109)
  have hre := ((Complex.hasSum_iff _ _).mp hsum).1
  refine hre.congr_fun fun m ↦ ?_
  have h1 : (GenusOneBSD.frickeFixedPoint 109 : ℂ) = Complex.I * ((1 / √(109 : ℝ) : ℝ) : ℂ) := by
    rw [GenusOneBSD.coe_frickeFixedPoint]; push_cast; ring
  have hq : Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint 109 : ℂ) ^ m =
      ((q109 ^ m : ℝ) : ℂ) := by
    rw [h1, qParam_pow_eq109]; rfl
  symm
  change (((1 : ℂ) / (m : ℂ)) ^ 1 * (qExpansion 1 cusp109).coeff m *
    Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint 109 : ℂ) ^ m).re = _
  rw [pow_one, coeff_cusp109_eq_cR109 m, hq]
  have hterm : (1 : ℂ) / (m : ℂ) * (cR109 m : ℂ) * ((q109 ^ m : ℝ) : ℂ) =
      ((cR109 m / m * q109 ^ m : ℝ) : ℂ) := by
    push_cast; ring
  rw [hterm, Complex.ofReal_re]

theorem L109_re_eq : L109.re = 2 * (eichler cusp109 (GenusOneBSD.frickeFixedPoint 109)).re := by
  have h := congrArg Complex.re (L_one_eq_two_mul_eichler cusp109 frickeEigen_cusp109)
  rw [h]; simp

set_option maxRecDepth 100000 in
private theorem finBound109Q :
    ∑ i ∈ Finset.range 67, ((an109.getD (i + 3) 0).natAbs : ℚ) /
      ((i + 3 : ℕ) : ℚ) * (3 / 5 : ℚ) ^ (i + 3) ≤ 1 / 10 := by
  decide +kernel

private theorem finBound109R :
    ∑ i ∈ Finset.range 67, ((an109.getD (i + 3) 0).natAbs : ℝ) /
      ((i + 3 : ℕ) : ℝ) * (3 / 5 : ℝ) ^ (i + 3) ≤ 1 / 10 := by
  have h := (Rat.cast_le (K := ℝ)).2 finBound109Q
  push_cast at h ⊢
  exact h

/-- `|Re 𝓔_{f₁₀₉}(i/√109) − (q₁₀₉ + q₁₀₉²/2)| ≤ 3/25`. -/
theorem abs_eichler109_sub_le :
    |(eichler cusp109 (GenusOneBSD.frickeFixedPoint 109)).re - (q109 + q109 ^ 2 / 2)| ≤ 3 / 25 := by
  obtain ⟨_, hq_hi⟩ := q109_bounds
  have hq0 := q109_pos
  have h := hasSum_eichler109_re
  have hs := h.summable
  rw [← h.tsum_eq, ← hs.sum_add_tsum_nat_add 70,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : cR109 0 / ((0 : ℕ) : ℝ) * q109 ^ 0 = 0 := by simp
  have ha1 : an109.getD 1 0 = 1 := rfl
  have ha2 : an109.getD 2 0 = 1 := rfl
  have h1 : cR109 1 / ((1 : ℕ) : ℝ) * q109 ^ 1 = q109 := by
    rw [cR109_eq_tab (by norm_num), ha1]; norm_num
  have h2 : cR109 2 / ((2 : ℕ) : ℝ) * q109 ^ 2 = q109 ^ 2 / 2 := by
    rw [cR109_eq_tab (by norm_num), ha2]; norm_num; ring
  have hfin : |∑ i ∈ Finset.range 67,
      cR109 (i + 3) / ((i + 3 : ℕ) : ℝ) * q109 ^ (i + 3)| ≤ 1 / 10 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans finBound109R
    have hi70 : i + 3 ≤ 348 := by rw [Finset.mem_range] at hi; omega
    have hc : |cR109 (i + 3)| = ((an109.getD (i + 3) 0).natAbs : ℝ) := by
      rw [cR109_eq_tab hi70, Nat.cast_natAbs, Int.cast_abs]
    have hp : q109 ^ (i + 3) ≤ (3 / 5 : ℝ) ^ (i + 3) := pow_le_pow_left₀ hq0.le hq_hi _
    have hm : (0 : ℝ) < ((i + 3 : ℕ) : ℝ) := by positivity
    rw [abs_mul, abs_div, abs_of_pos hm, abs_of_nonneg (pow_nonneg hq0.le _), hc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have htail : |∑' i : ℕ, cR109 (i + 70) / ((i + 70 : ℕ) : ℝ) * q109 ^ (i + 70)| ≤ 1 / 50 := by
    have e : (fun i : ℕ ↦ (2400000 : ℝ) * (3 / 4 : ℝ) ^ (i + 70)) =
        fun i : ℕ ↦ ((2400000 : ℝ) * (3 / 4 : ℝ) ^ 70) * (3 / 4 : ℝ) ^ i := by
      funext i; rw [pow_add]; ring
    have hg : Summable fun i : ℕ ↦ (2400000 : ℝ) * (3 / 4 : ℝ) ^ (i + 70) := by
      rw [e]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ i : ℕ, ‖cR109 (i + 70) / ((i + 70 : ℕ) : ℝ) * q109 ^ (i + 70)‖ ≤
        (2400000 : ℝ) * (3 / 4 : ℝ) ^ (i + 70) := fun i ↦ by
      have hm1 : (1 : ℝ) ≤ ((i + 70 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 70)
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((i + 70 : ℕ) : ℝ)),
        abs_of_nonneg (pow_nonneg hq0.le _)]
      have hdiv : |cR109 (i + 70)| / ((i + 70 : ℕ) : ℝ) ≤ |cR109 (i + 70)| :=
        div_le_self (abs_nonneg _) hm1
      have hbd : |cR109 (i + 70)| ≤ 2400000 * (5 / 4 : ℝ) ^ (i + 70) := by
        have := abs_cR109_le (i + 70)
        have := poly_le_geom109 (i + 70)
        linarith
      have hqpow : q109 ^ (i + 70) ≤ (3 / 5 : ℝ) ^ (i + 70) := pow_le_pow_left₀ hq0.le hq_hi _
      calc |cR109 (i + 70)| / ((i + 70 : ℕ) : ℝ) * q109 ^ (i + 70)
          ≤ |cR109 (i + 70)| * q109 ^ (i + 70) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ (2400000 * (5 / 4 : ℝ) ^ (i + 70)) * (3 / 5 : ℝ) ^ (i + 70) :=
            mul_le_mul hbd hqpow (by positivity) (by positivity)
        _ = (2400000 : ℝ) * (3 / 4 : ℝ) ^ (i + 70) := by
            rw [mul_assoc, ← mul_pow]; norm_num
    have hsum_g : ∑' i : ℕ, (2400000 : ℝ) * (3 / 4 : ℝ) ^ (i + 70) =
        9600000 * (3 / 4 : ℝ) ^ 70 := by
      rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hnum : (9600000 : ℝ) * (3 / 4 : ℝ) ^ 70 ≤ 1 / 50 := by norm_num
    refine (?_ : |∑' i : ℕ, _| ≤ ∑' i : ℕ, (2400000 : ℝ) * (3 / 4 : ℝ) ^ (i + 70)).trans
      (by rw [hsum_g]; exact hnum)
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hg.hasSum hle
  have hsum_eq : ∑ i ∈ Finset.range 67, cR109 (i + 1 + 1 + 1) / ((i + 1 + 1 + 1 : ℕ) : ℝ) *
        q109 ^ (i + 1 + 1 + 1) =
      ∑ i ∈ Finset.range 67, cR109 (i + 3) / ((i + 3 : ℕ) : ℝ) * q109 ^ (i + 3) :=
    Finset.sum_congr rfl fun i _ ↦ rfl
  rw [h0, show (0 : ℕ) + 1 = 1 from rfl, h1, show (1 : ℕ) + 1 = 2 from rfl, h2, hsum_eq]
  have e : (∑ i ∈ Finset.range 67, cR109 (i + 3) / ((i + 3 : ℕ) : ℝ) * q109 ^ (i + 3)) +
      q109 ^ 2 / 2 + q109 + 0 +
      (∑' i : ℕ, cR109 (i + 70) / ((i + 70 : ℕ) : ℝ) * q109 ^ (i + 70)) - (q109 + q109 ^ 2 / 2) =
      (∑ i ∈ Finset.range 67, cR109 (i + 3) / ((i + 3 : ℕ) : ℝ) * q109 ^ (i + 3)) +
      (∑' i : ℕ, cR109 (i + 70) / ((i + 70 : ℕ) : ℝ) * q109 ^ (i + 70)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **`0 < L(f₁₀₉, 1)`.** -/
theorem L109_re_pos : 0 < L109.re := by
  obtain ⟨hlo, _⟩ := q109_bounds
  have h := (abs_le.mp abs_eichler109_sub_le).1
  rw [L109_re_eq]
  nlinarith

/-- **`L(f₁₀₉, 1) < 2`.** -/
theorem L109_re_lt_two : L109.re < 2 := by
  obtain ⟨_, hhi⟩ := q109_bounds
  have h := (abs_le.mp abs_eichler109_sub_le).2
  have hq0 := q109_pos
  rw [L109_re_eq]
  nlinarith

/-! ## Real period lower bound `1 < Ω(109a1)` -/

private theorem lintegral_Ioi_inv_sqrt_mul_cube109 {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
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

theorem isGlobalMinimal_E109Q : WeierstrassCurve.IsGlobalMinimal ℤ E109Q := by
  have hc4 : curve109a1.c₄ = 393 := by simp [c₄, b₂, b₄]
  have hcop : IsCoprime curve109a1.Δ curve109a1.c₄ := by
    rw [Δ_curve109a1, hc4, Int.isCoprime_iff_gcd_eq_one]
    norm_num
  exact WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve109a1 hcop

theorem Δ_E109Q : E109Q.Δ = -109 := by
  simp only [E109Q, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_curve109a1]
  norm_num

/-- The least positive real period `ω₁₀₉` of `109a1`. -/
def ω109 : ℝ := (exists_isRealPeriod_periodLattice E109Q).choose

theorem isRealPeriod_ω109 :
    S51.IsRealPeriod (E109Q.baseChange ℂ).periodLattice.toAddSubgroup ω109 :=
  (exists_isRealPeriod_periodLattice E109Q).choose_spec

/-- **`Ω(109a1) = ω₁₀₉`** (`Δ = −109 < 0`, one real component). -/
theorem minimalRealPeriod_E109Q_eq : E109Q.minimalRealPeriod = ω109 := by
  rw [isGlobalMinimal_E109Q.minimalRealPeriod_eq]
  exact realPeriod_baseChange_eq E109Q (by rw [Δ_E109Q]; norm_num)
    isRealPeriod_ω109.1 isRealPeriod_ω109.2.1 isRealPeriod_ω109.2.2

/-- **`1 ≤ ω₁₀₉ = Ω(109a1)`**: `e₁₀₉ < 7/2`, so `ω₁₀₉ / 2 ≥ ∫_{7/2}^∞ (4X³)^{-1/2} dX = 2/√14 > 1/2`. -/
theorem one_le_omega109 : 1 ≤ ω109 := by
  have hω := isRealPeriod_ω109
  have hlat : (periodPair E109Q).lattice = (E109Q.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange E109Q).choose_spec.1
  have hreal : ∀ z ∈ (periodPair E109Q).lattice, z.im = 0 → ∃ n : ℤ, z = n * ω109 := by
    rw [hlat]; exact hω.2.2
  have hmem : (ω109 : ℂ) ∈ (periodPair E109Q).lattice := by rw [hlat]; exact hω.2.1
  set e : ℝ := reP (periodPair E109Q) (ω109 / 2)
  have hroot : 4 * e ^ 3 - (131 / 4) * e - 289 / 8 = 0 :=
    cubic_reP_half _ hω.1 hreal hmem g₂_E109Q g₃_E109Q
  have hcubic_pos : ∀ X : ℝ, 7 / 2 ≤ X → 0 < 4 * X ^ 3 - (131 / 4) * X - 289 / 8 := fun X hX ↦ by
    have hid : 4 * X ^ 3 - (131 / 4) * X - 289 / 8 =
        (X - 7 / 2) * (4 * X ^ 2 + 14 * X + 65 / 4) + 83 / 4 := by ring
    rw [hid]
    have hq : 0 ≤ 4 * X ^ 2 + 14 * X + 65 / 4 := by nlinarith
    nlinarith
  have he_lt : e < 7 / 2 := by
    by_contra hge
    exact (hcubic_pos e (not_lt.mp hge)).ne' hroot
  have hint := setLIntegral_Ioi_inv_sqrt_cubic _ hω.1 hreal hmem g₂_E109Q g₃_E109Q
  change ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - 131 / 4 * X - 289 / 8))⁻¹ =
    ENNReal.ofReal (ω109 / 2) at hint
  have hsub : Ioi (7 / 2 : ℝ) ⊆ Ioi e := fun X hX ↦ lt_trans he_lt hX
  have hmono : ∫⁻ X in Ioi (7 / 2 : ℝ), ENNReal.ofReal (√(4 * X ^ 3))⁻¹ ≤
      ∫⁻ X in Ioi (7 / 2 : ℝ), ENNReal.ofReal (√(4 * X ^ 3 - 131 / 4 * X - 289 / 8))⁻¹ := by
    refine setLIntegral_mono' measurableSet_Ioi fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
    have hCpos := hcubic_pos X hX.le
    have hCle : 4 * X ^ 3 - 131 / 4 * X - 289 / 8 ≤ 4 * X ^ 3 := by linarith [hX.out]
    exact inv_anti₀ (Real.sqrt_pos.mpr hCpos) (Real.sqrt_le_sqrt hCle)
  have hval := lintegral_Ioi_inv_sqrt_mul_cube109 (a := (7 / 2 : ℝ)) (C := (4 : ℝ))
    (by norm_num) (by norm_num)
  have hge_half : (1 / 2 : ℝ) ≤ 2 / √(4 * (7 / 2 : ℝ)) := by
    have hsq14 : √(4 * (7 / 2 : ℝ)) ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hpos14 : 0 < √(4 * (7 / 2 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
    rw [le_div_iff₀ hpos14]
    linarith
  have hsum : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (ω109 / 2) := by
    calc ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal (2 / √(4 * (7 / 2 : ℝ))) := ENNReal.ofReal_le_ofReal hge_half
      _ = ∫⁻ X in Ioi (7 / 2 : ℝ), ENNReal.ofReal (√(4 * X ^ 3))⁻¹ := hval.symm
      _ ≤ ∫⁻ X in Ioi (7 / 2 : ℝ), ENNReal.ofReal (√(4 * X ^ 3 - 131 / 4 * X - 289 / 8))⁻¹ := hmono
      _ ≤ ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - 131 / 4 * X - 289 / 8))⁻¹ :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal (ω109 / 2) := hint
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith [hω.1] : 0 ≤ ω109 / 2)).mp hsum
  linarith

/-- **`L(f₁₀₉, 1) < 2 Ω(109a1)`**. -/
theorem L109_re_lt_two_minimalRealPeriod : L109.re < 2 * E109Q.minimalRealPeriod := by
  rw [minimalRealPeriod_E109Q_eq]
  linarith [L109_re_lt_two, one_le_omega109]

end TauTrack.Level109
