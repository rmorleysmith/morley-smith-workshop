/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level73.Modularity73
public import TauTrack.Bridge37b.Connected
public import TauTrack.PeriodBridge.Manin
public import TauTrack.PeriodBridge.CentralValue
public import TauTrack.Szpiro.RealPeriodPositive
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Tactic.TermCongr
import all TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.LSeries.Continuation
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.Padics.RingHoms
import all TauCeti.Topology.Algebra.Group.Profinite.ZHat.Component
import all TauCeti.Topology.PathComponent
import all TauTrack.BSDBridge.Statements
import all TauTrack.GenusOneBSD.CentralValuePeriod
import all TauTrack.HeegnerBridge.Instances.GenusOneFricke
import all TauTrack.HeegnerBridge.SystemConj
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Level73.Modularity73
import all TauTrack.Level73.Newform73
import all TauTrack.Level73.X0SeventyThree
import all TauTrack.Manin.LevelN
import all TauTrack.PeriodBridge.Basic
import all TauTrack.PeriodBridge.EichlerFricke
import all TauTrack.S51.ManinInput
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.Siegel.EvenQuatGram
import all TauTrack.Siegel.Form
import all TauTrack.Szpiro.CartierHasse
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.HeegnerDenom.PrimeLevelBridge

/-!
# The period bridge `X₀(73) → 73a1`, its Fricke relation, and `L(73a1, 1) = Ω / 2`

Constructs the period bridge `bridge73 : PeriodBridge 73 E73Q` from the weight-20 identity
`sturm20_73` on `U73 = {z ∈ ℍ : F₇₃(z) · φ₇₃(z) · h₇₃(z) ≠ 0}`, establishes its Fricke relation
`fricke73 : bridge73.FrickeRelation (-1)` with `T₀ = (3/4, −3/8)` of exact order 2, and proves
`L(73a1, 1) = Ω / 2`:

* `period_mem_periodLattice73`: `2πi ∫_{i∞}^{γ i∞} f₇₃(z) dz ∈ Λ_{73a1}` for every `γ ∈ Γ₀(73)`.
* `bridge73 : PeriodBridge 73 E73Q`.
* `L73_re_gt`, `L73_re_lt`: `0 < L(f₇₃, 1) < 3/2` from the Fricke series at `i / √73`
  (`4/9 ≤ q₇₃ ≤ 1/2`, exact first 60 terms, geometric tail).
* `omega73_ge`: `5/3 ≤ ω₇₃ = Ω(73a1)` from `e₇₃ = ℘(ω/2) = 1/2`, `C(1/2 + u) ≤ 36 u` on `(0, 1)`,
  and `C(X) ≤ 8 X³` on `(2, ∞)`.
* `fricke73 : bridge73.FrickeRelation (-1)` with `fricke73.T₀ = T₀73 = (3/4, −3/8)`,
  `addOrderOf T₀73 = 2`.
* `L_cusp73_one_eq_period_div_two`, `continuation_E73Q_one_eq_period_div_two`:
  `L(73a1, 1) = Ω(73a1) / 2`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology MeasureTheory CongruenceSubgroup Matrix.SpecialLinearGroup
open WeierstrassCurve PowerSeries ModularForm TauCeti
open scoped MatrixGroups Manifold PeriodPair ENNReal

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.Level73

open TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.Bridge37b TauTrack.EichlerFricke TauTrack.HeegnerBridge
open TauTrack.HeegnerBridge.Instances TauTrack.PeriodBridge TauTrack.Szpiro.RealPeriod

/-! ## Nonvanishing of `F₇₃`, `φ₇₃`, `h₇₃` and weight-20 evaluation on `ℍ` -/

private theorem coeff_add_mul_of_lt {R : Type*} [CommRing R] {A B : R⟦X⟧} {a b : ℕ}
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

theorem coeff_F73_lt {i : ℕ} (hi : i < 3) : coeff i F73 = 0 := by
  interval_cases i
  · exact coeff_F73_zero
  · exact coeff_F73_one
  · exact coeff_F73_two

theorem coeff_G73_lt {i : ℕ} (hi : i < 1) : coeff i G73 = 0 := by
  interval_cases i
  exact coeff_G73_zero

theorem coeff_four_h73 : coeff 4 h73 = -32 := by
  have hG : ∀ j < 1, coeff j (Szpiro.Cartier.theta G73) = 0 := fun j hj ↦ by
    rw [Szpiro.Cartier.coeff_theta, coeff_G73_lt hj, mul_zero]
  have hF : ∀ j < 3, coeff j (Szpiro.Cartier.theta F73) = 0 := fun j hj ↦ by
    rw [Szpiro.Cartier.coeff_theta, coeff_F73_lt hj, mul_zero]
  have h1 : coeff 4 (F73 * Szpiro.Cartier.theta G73) =
      coeff 3 F73 * coeff 1 (Szpiro.Cartier.theta G73) :=
    coeff_add_mul_of_lt (a := 3) (b := 1) (fun _ h ↦ coeff_F73_lt h) hG
  have h2 : coeff 4 (G73 * Szpiro.Cartier.theta F73) =
      coeff 1 G73 * coeff 3 (Szpiro.Cartier.theta F73) :=
    coeff_add_mul_of_lt (a := 1) (b := 3) (fun _ h ↦ coeff_G73_lt h) hF
  rw [h73, map_sub, h1, h2, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    coeff_F73_three, coeff_G73_one]
  norm_num

theorem qExpansion_F73MF_ne_zero : qExpansion 1 F73MF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 3) map_F73
  rw [h0, coeff_map, coeff_F73_three, map_zero] at h
  norm_num at h

theorem qExpansion_phi73MF_ne_zero : qExpansion 1 phi73MF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 1) map_phi73
  rw [h0, coeff_map, map_zero] at h
  have h1 : ((coeff 1 phi73 : ℤ) : ℂ) = 2 := by
    rw [coeff_phi73_eq 1, qExpansion_cusp73_coeff_eq 1 (by norm_num)]
    norm_cast
  rw [eq_intCast, h1] at h
  norm_num at h

theorem qExpansion_h73MF_ne_zero : qExpansion 1 h73MF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 4) map_h73
  rw [h0, coeff_map, coeff_four_h73, map_zero] at h
  norm_num at h

theorem apply_weight20_73 (τ : ℍ) :
    4 * h73MF τ ^ 2 = phi73MF τ ^ 2 * (F73MF τ * (4 * G73MF τ ^ 3 - 3 * G73MF τ ^ 2 * F73MF τ +
      16 * G73MF τ * F73MF τ ^ 2 - 12 * F73MF τ ^ 3)) := by
  have h := congrArg (fun M : ModularForm (Γ 73) 20 ↦ M τ) sturm20_73
  change 4 * (h73MF τ * h73MF τ) = (phi73MF τ * phi73MF τ) * (F73MF τ *
    (4 * (G73MF τ * (G73MF τ * G73MF τ)) + (-3) * ((G73MF τ * G73MF τ) * F73MF τ) +
      16 * (G73MF τ * (F73MF τ * F73MF τ)) + (-12) * (F73MF τ * (F73MF τ * F73MF τ)))) at h
  linear_combination h

theorem apply_smul73 {k : ℤ} (M : ModularForm (Γ 73) k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 73)
    (w : ℍ) : M (γ • w) = denom γ w ^ k * M w := by
  have h := congrFun (M.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) w
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_slash_apply] at h
  have hd := denom_ne_zero γ w
  have h' : M (γ • w) * denom γ w ^ (-k) = M w := h
  rw [← h', _root_.zpow_neg]
  field_simp [hd]

/-! ## The domain `U73` and elliptic logarithm lift -/

private theorem isOpen_upper73 : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem analyticOnNhd_comp73 {k : ℤ} (M : ModularForm (Γ 73) k) :
    AnalyticOnNhd ℂ (⇑M ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp M.holo').analyticOnNhd isOpen_upper73

def gU73 (z : ℂ) : ℂ := F73MF (ofComplex z) * phi73MF (ofComplex z) * h73MF (ofComplex z)

/-- The open connected `Γ₀(73)`-stable domain `{z ∈ ℍ : F₇₃(z) · φ₇₃(z) · h₇₃(z) ≠ 0}`. -/
def U73 : Set ℂ := {z : ℂ | 0 < z.im ∧ gU73 z ≠ 0}

theorem analyticOnNhd_gU73 : AnalyticOnNhd ℂ gU73 {z : ℂ | 0 < z.im} := fun z hz ↦
  ((analyticOnNhd_comp73 F73MF z hz).mul (analyticOnNhd_comp73 phi73MF z hz)).mul
    (analyticOnNhd_comp73 h73MF z hz)

theorem gU73_coe (τ : ℍ) : gU73 τ = F73MF τ * phi73MF τ * h73MF τ := by
  simp only [gU73, ofComplex_apply]

theorem mem_U73_coe {τ : ℍ} : (τ : ℂ) ∈ U73 ↔ F73MF τ ≠ 0 ∧ phi73MF τ ≠ 0 ∧ h73MF τ ≠ 0 := by
  simp only [U73, Set.mem_ofPred_eq, gU73_coe, ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h ↦ ⟨h.2.1.1, h.2.1.2, h.2.2⟩, fun h ↦ ⟨τ.im_pos, ⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem mem_U73 {z : ℂ} (hz : z ∈ U73) :
    F73MF (ofComplex z) ≠ 0 ∧ phi73MF (ofComplex z) ≠ 0 ∧ h73MF (ofComplex z) ≠ 0 := by
  have h := hz.2
  simp only [gU73, ne_eq, mul_eq_zero, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem exists_mem_U73 : ∃ τ : ℍ, (τ : ℂ) ∈ U73 := by
  obtain ⟨τ, hτ⟩ := (((eventually_ne_zero_atImInfty F73MF qExpansion_F73MF_ne_zero).and
    (eventually_ne_zero_atImInfty phi73MF qExpansion_phi73MF_ne_zero)).and
    (eventually_ne_zero_atImInfty h73MF qExpansion_h73MF_ne_zero)).exists
  exact ⟨τ, mem_U73_coe.mpr ⟨hτ.1.1, hτ.1.2, hτ.2⟩⟩

theorem isOpen_U73 : IsOpen U73 := by
  have h := analyticOnNhd_gU73.continuousOn.isOpen_inter_preimage isOpen_upper73
    (isOpen_compl_singleton (x := (0 : ℂ)))
  have e : U73 = {z : ℂ | 0 < z.im} ∩ gU73 ⁻¹' {0}ᶜ := Set.ext fun _ ↦ Iff.rfl
  rw [e]
  exact h

theorem isPreconnected_U73 : IsPreconnected U73 := by
  obtain ⟨τ, hτ⟩ := exists_mem_U73
  exact isPreconnected_upper_setOf_ne_zero analyticOnNhd_gU73 τ.im_pos hτ.2

theorem smul_mem_U73 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 73) {τ : ℍ} (hτ : (τ : ℂ) ∈ U73) :
    ((γ • τ : ℍ) : ℂ) ∈ U73 := by
  obtain ⟨h1, h2, h3⟩ := mem_U73_coe.mp hτ
  have hd := denom_ne_zero γ τ
  rw [mem_U73_coe, apply_smul73 F73MF hγ, apply_smul73 phi73MF hγ, apply_smul73 h73MF hγ]
  exact ⟨mul_ne_zero (zpow_ne_zero _ hd) h1, mul_ne_zero (zpow_ne_zero _ hd) h2,
    mul_ne_zero (zpow_ne_zero _ hd) h3⟩

/-- `p = x + b₂ / 12 = G₇₃ / F₇₃ − 1/4`. -/
def pU73 (z : ℂ) : ℂ := G73MF (ofComplex z) / F73MF (ofComplex z) - 1 / 4

/-- `q = 2y + x = 2 h₇₃ / (F₇₃² φ₇₃)`. -/
def qU73 (z : ℂ) : ℂ := 2 * h73MF (ofComplex z) / (F73MF (ofComplex z) ^ 2 * phi73MF (ofComplex z))

/-- Eichler integral of `f₇₃` on `ℂ`. -/
def eU73 : ℂ → ℂ := eichler cusp73 ∘ ofComplex

theorem c₄_E73Q : (E73Q.c₄ : ℂ) = -183 := by
  simp only [E73Q, curve73a1, WeierstrassCurve.baseChange,
    WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem c₆_E73Q : (E73Q.c₆ : ℂ) = 1755 := by
  simp only [E73Q, curve73a1, WeierstrassCurve.baseChange,
    WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

theorem g₂_E73Q : (periodPair E73Q).g₂ = ((-61 / 4 : ℝ) : ℂ) := by
  rw [periodPair_g₂, c₄_E73Q]
  push_cast
  norm_num

theorem g₃_E73Q : (periodPair E73Q).g₃ = ((65 / 8 : ℝ) : ℂ) := by
  rw [periodPair_g₃, c₆_E73Q]
  push_cast
  norm_num

theorem qU73_sq {z : ℂ} (hz : z ∈ U73) :
    qU73 z ^ 2 = 4 * pU73 z ^ 3 - (periodPair E73Q).g₂ * pU73 z - (periodPair E73Q).g₃ := by
  obtain ⟨hF, hφ, -⟩ := mem_U73 hz
  have h := apply_weight20_73 (ofComplex z)
  rw [g₂_E73Q, g₃_E73Q]
  simp only [qU73, pU73]
  push_cast
  have hmul : 4 * (G73MF (ofComplex z) / F73MF (ofComplex z) - 1 / 4) ^ 3 -
        (-61 / 4 : ℂ) * (G73MF (ofComplex z) / F73MF (ofComplex z) - 1 / 4) - 65 / 8 =
      (4 * G73MF (ofComplex z) ^ 3 - 3 * G73MF (ofComplex z) ^ 2 * F73MF (ofComplex z) +
        16 * G73MF (ofComplex z) * F73MF (ofComplex z) ^ 2 - 12 * F73MF (ofComplex z) ^ 3) /
        F73MF (ofComplex z) ^ 3 := by
    field_simp
    ring
  rw [hmul]
  field_simp
  linear_combination h

private theorem hasDerivAt_comp73 {k : ℤ} (M : ModularForm (Γ 73) k) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (⇑M ∘ ofComplex) (2 * π * I * 𝒟 (⇑M) (ofComplex z)) z := by
  have hd := ((analyticOnNhd_comp73 M z hz).differentiableAt).hasDerivAt
  have he := deriv_comp_ofComplex_eq (⇑M) (ofComplex z)
  rw [coe_ofComplex_of_im_pos hz] at he
  rwa [he] at hd

private theorem hasDerivAt_eU73 {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt eU73 (π * I * phi73MF (ofComplex z)) z := by
  have h := hasDerivAt_eichler cusp73 hz
  rw [coe_phi73MF]
  refine h.congr_deriv ?_
  ring

theorem deriv_pU73 {z : ℂ} (hz : z ∈ U73) : deriv pU73 z = deriv eU73 z * qU73 z := by
  obtain ⟨hF, hφ, -⟩ := mem_U73 hz
  have hG := hasDerivAt_comp73 G73MF hz.1
  have hFd := hasDerivAt_comp73 F73MF hz.1
  have hp : HasDerivAt pU73
      ((2 * π * I * 𝒟 (⇑G73MF) (ofComplex z) * F73MF (ofComplex z) -
        G73MF (ofComplex z) * (2 * π * I * 𝒟 (⇑F73MF) (ofComplex z))) / F73MF (ofComplex z) ^ 2) z :=
    (hG.div hFd hF).sub_const (1 / 4)
  have hh : h73MF (ofComplex z) = F73MF (ofComplex z) * 𝒟 (⇑G73MF) (ofComplex z) -
      G73MF (ofComplex z) * 𝒟 (⇑F73MF) (ofComplex z) := congrFun coe_h73MF (ofComplex z)
  rw [hp.deriv, (hasDerivAt_eU73 hz.1).deriv, qU73, hh]
  field_simp

theorem deriv_eU73_ne_zero {z : ℂ} (hz : z ∈ U73) : deriv eU73 z ≠ 0 := by
  obtain ⟨-, hφ, -⟩ := mem_U73 hz
  rw [(hasDerivAt_eU73 hz.1).deriv]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero) hφ

/-- **Elliptic logarithm lift of `(pU73, qU73)` along `U73`.** -/
theorem exists_lift73 : ∃ c : ℂ, ∀ z ∈ U73, eU73 z + c ∉ (periodPair E73Q).lattice ∧
    ℘[periodPair E73Q] (eU73 z + c) = pU73 z ∧ ℘'[periodPair E73Q] (eU73 z + c) = qU73 z := by
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U73
  obtain ⟨hF₀, hφ₀, hh₀⟩ := mem_U73 hτ₀
  have hpD : DifferentiableOn ℂ pU73 U73 := fun z hz ↦
    (((hasDerivAt_comp73 G73MF hz.1).div (hasDerivAt_comp73 F73MF hz.1) (mem_U73 hz).1).sub_const
      (1 / 4 : ℂ)).differentiableAt.differentiableWithinAt
  have heD : DifferentiableOn ℂ eU73 U73 := fun z hz ↦
    (hasDerivAt_eU73 hz.1).differentiableAt.differentiableWithinAt
  have hq : ContinuousAt qU73 (τ₀ : ℂ) := by
    have hH := analyticOnNhd_comp73 h73MF _ hτ₀.1
    have hFa := analyticOnNhd_comp73 F73MF _ hτ₀.1
    have hφa := analyticOnNhd_comp73 phi73MF _ hτ₀.1
    exact ((analyticAt_const.mul hH).div ((hFa.pow 2).mul hφa)
      (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)).continuousAt
  have hq₀ : qU73 (τ₀ : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hh₀) (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)
  exact Szpiro.CurveLift.exists_lift (periodPair E73Q) isOpen_U73 isPreconnected_U73 hpD heD
    (fun z hz ↦ qU73_sq hz) (fun z hz ↦ deriv_pU73 hz) (fun z hz ↦ deriv_eU73_ne_zero hz)
    hτ₀ hq hq₀

theorem pU73_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 73) {τ : ℍ} (hτ : (τ : ℂ) ∈ U73) :
    pU73 ((γ • τ : ℍ) : ℂ) = pU73 τ := by
  obtain ⟨hF, -, -⟩ := mem_U73_coe.mp hτ
  have hd := zpow_ne_zero (4 : ℤ) (denom_ne_zero γ τ)
  simp only [pU73, ofComplex_apply]
  rw [apply_smul73 G73MF hγ, apply_smul73 F73MF hγ]
  field_simp

theorem qU73_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 73) {τ : ℍ} (hτ : (τ : ℂ) ∈ U73) :
    qU73 ((γ • τ : ℍ) : ℂ) = qU73 τ := by
  obtain ⟨hF, hφ, -⟩ := mem_U73_coe.mp hτ
  have hd := denom_ne_zero γ τ
  simp only [qU73, ofComplex_apply]
  rw [apply_smul73 h73MF hγ, apply_smul73 F73MF hγ, apply_smul73 phi73MF hγ]
  have e10 : denom γ τ ^ (10 : ℤ) = (denom γ τ ^ (4 : ℤ)) ^ 2 * denom γ τ ^ (2 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hd]
    norm_num
  rw [e10]
  have h4 := zpow_ne_zero (4 : ℤ) hd
  have h2 := zpow_ne_zero (2 : ℤ) hd
  field_simp

/-- **The periods of `f₇₃` lie in `Λ_{73a1}`.** -/
theorem period_mem_periodLattice73 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 73) :
    2 * π * I * Manin.LevelN.period cusp73 γ ∈ (E73Q.baseChange ℂ).periodLattice := by
  have hlat : (periodPair E73Q).lattice = (E73Q.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange E73Q).choose_spec.1
  obtain ⟨c, hc⟩ := exists_lift73
  obtain ⟨τ, hτ⟩ := exists_mem_U73
  have hγτ := smul_mem_U73 hγ hτ
  obtain ⟨h1, h2, h3⟩ := hc _ hγτ
  obtain ⟨h1', h2', h3'⟩ := hc _ hτ
  have hsub := Szpiro.CurveLift.sub_mem_lattice_of_eq (periodPair E73Q) h1 h1'
    (by rw [h2, h2', pU73_smul hγ hτ]) (by rw [h3, h3', qU73_smul hγ hτ])
  have e : eU73 ((γ • τ : ℍ) : ℂ) + c - (eU73 τ + c) =
      2 * π * I * Manin.LevelN.period cusp73 γ := by
    simp only [eU73, Function.comp_apply, ofComplex_apply]
    rw [eichler_smul cusp73 hγ]
    ring
  rw [← hlat, ← e]
  exact hsub

/-! ## The period bridge `bridge73` and Manin relation at `p = 2` -/

/-- **The period bridge `X₀(73) → 73a1`**: `τ ↦ exp_W(𝓔_{f₇₃}(τ))`. -/
def bridge73 : PeriodBridge 73 E73Q :=
  PeriodBridge.ofLattice cusp73 modularity_E73Q fun _ hγ ↦ period_mem_periodLattice73 hγ

theorem bridge73_f : bridge73.f = cusp73 := rfl

theorem frickeEigen_cusp73 : FrickeEigen cusp73 (-1) :=
  frickeEigen_neg_one_of_slash cusp73 slash_fricke_cusp73

/-- `L(f₇₃, 1)`. -/
abbrev L73 : ℂ := ModularForm.L two_pos cusp73 1

theorem L73_eq_re : L73 = ((L73.re : ℝ) : ℂ) :=
  EichlerFricke.L_one_eq_re cusp73 frickeEigen_cusp73 bridge73.coeff_im_eq_zero

/-- **`2 · L(f₇₃, 1) ∈ Λ_{73a1}`** by Manin's relation at `p = 2` (`1 + 2 − a₂ = 2`). -/
theorem two_mul_L73_mem : 2 * L73 ∈ (E73Q.baseChange ℂ).periodLattice := by
  have hT := table73.heckeT_prime Nat.prime_two (by decide)
  have h := manin_L_one_mem_omegaLattice cusp73 Nat.prime_two (by norm_num) hT
  have h' := bridge73.omegaLattice_le h
  have ha2 : table73.a 2 = 1 := by decide
  rw [ha2] at h'
  have e : (1 + ((2 : ℕ) : ℂ) - ((1 : ℤ) : ℂ)) * ModularForm.L two_pos cusp73 1 = 2 * L73 := by
    push_cast
    ring
  rwa [e] at h'

theorem two_nsmul_expCurve_L73 : 2 • expCurve E73Q L73 = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, GenusOneBSD.expCurve_eq_zero_iff]
  exact two_mul_L73_mem

/-! ## Bounds `0 < L(f₇₃, 1) < 3/2` -/

/-- `q₇₃ = e^{−2π / √73}`. -/
def q73 : ℝ := Real.exp (-(2 * π * (1 / √(73 : ℝ))))

theorem q73_pos : 0 < q73 := Real.exp_pos _

/-- Real Fourier coefficients `aₘ` of `f₇₃`. -/
def cR73 (m : ℕ) : ℝ := ((coeff m phi73 : ℤ) : ℝ) / 2

theorem coeff_cusp73_eq_cR73 (m : ℕ) : (qExpansion 1 cusp73).coeff m = (cR73 m : ℂ) := by
  have h := coeff_phi73_eq m
  rw [cR73]
  push_cast
  linear_combination -h / 2

theorem cR73_eq_tab {m : ℕ} (hm : m ≤ 222) : cR73 m = (an73.getD m 0 : ℝ) := by
  have h := coeff_cusp73_eq_cR73 m
  rw [qExpansion_cusp73_coeff_eq m hm] at h
  exact_mod_cast h.symm

private theorem rep_le_four_m_add_one (c : TauTrack.Siegel.EvenQuatGram 73)
    (hA0 : 0 ≤ c.A 0 0) (hA1 : 0 ≤ c.A 1 1) (hA2 : 0 ≤ c.A 2 2) (hA3 : 0 ≤ c.A 3 3)
    (hB0 : c.A 0 0 ≤ 44) (hB1 : c.A 1 1 ≤ 44) (hB2 : c.A 2 2 ≤ 44) (hB3 : c.A 3 3 ≤ 44)
    (m : ℕ) : (c.lattice.representationNumber (2 * m) : ℝ) ≤ (4 * m + 1) ^ 4 := by
  have hlt (a : ℤ) (ha0 : 0 ≤ a) (ha : a ≤ 44) :
      ((2 * m : ℕ) : ℤ) * a < (73 : ℕ) * (((2 * m : ℕ) : ℤ) + 1) ^ 2 := by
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

/-- Box bound `|aₘ(f₇₃)| ≤ 2 · (4m + 1)⁴`. -/
theorem abs_cR73_le (m : ℕ) : |cR73 m| ≤ 2 * (4 * m + 1) ^ 4 := by
  have h0 := rep_le_four_m_add_one g73_0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h1 := rep_le_four_m_add_one g73_1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h2 := rep_le_four_m_add_one g73_2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h3 := rep_le_four_m_add_one g73_3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) m
  have h00 : (0 : ℝ) ≤ g73_0.lattice.representationNumber (2 * m) := by positivity
  have h10 : (0 : ℝ) ≤ g73_1.lattice.representationNumber (2 * m) := by positivity
  have h20 : (0 : ℝ) ≤ g73_2.lattice.representationNumber (2 * m) := by positivity
  have h30 : (0 : ℝ) ≤ g73_3.lattice.representationNumber (2 * m) := by positivity
  have hc : cR73 m = ((g73_0.lattice.representationNumber (2 * m) : ℝ) -
        g73_1.lattice.representationNumber (2 * m)) / 2 +
      ((g73_2.lattice.representationNumber (2 * m) : ℝ) -
        g73_3.lattice.representationNumber (2 * m)) := by
    have he := coeff_cusp73_eq_cR73 m
    rw [qExpansion_cusp73_coeff] at he
    exact_mod_cast he.symm
  rw [hc, abs_le]
  constructor <;> linarith

private theorem poly_le_geom (m : ℕ) : (4 * (m : ℝ) + 1) ^ 4 ≤ 50000 * (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 20
    · interval_cases k <;> norm_num
    · have hk20 : (20 : ℝ) ≤ k := by exact_mod_cast (show 20 ≤ k by omega)
      have hstep : (4 * ((k : ℝ) + 1) + 1) ^ 4 ≤ (3 / 2 : ℝ) * (4 * (k : ℝ) + 1) ^ 4 := by
        have hpos : (0 : ℝ) < 4 * (k : ℝ) + 1 := by linarith
        have h1 : 81 * (4 * (k : ℝ) + 5) ≤ 85 * (4 * (k : ℝ) + 1) := by linarith
        have h2 : (81 * (4 * (k : ℝ) + 5)) ^ 4 ≤ (85 * (4 * (k : ℝ) + 1)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
        have h3 : (85 : ℝ) ^ 4 ≤ (3 / 2) * (81 : ℝ) ^ 4 := by norm_num
        have h4 : (81 : ℝ) ^ 4 * (4 * (k : ℝ) + 5) ^ 4 ≤
            (3 / 2) * (81 : ℝ) ^ 4 * (4 * (k : ℝ) + 1) ^ 4 := by
          calc (81 : ℝ) ^ 4 * (4 * (k : ℝ) + 5) ^ 4
              = (81 * (4 * (k : ℝ) + 5)) ^ 4 := by ring
            _ ≤ (85 * (4 * (k : ℝ) + 1)) ^ 4 := h2
            _ = (85 : ℝ) ^ 4 * (4 * (k : ℝ) + 1) ^ 4 := by ring
            _ ≤ (3 / 2) * (81 : ℝ) ^ 4 * (4 * (k : ℝ) + 1) ^ 4 :=
                mul_le_mul_of_nonneg_right h3 (by positivity)
        have : (4 * ((k : ℝ) + 1) + 1) ^ 4 = (4 * (k : ℝ) + 5) ^ 4 := by ring
        rw [this]
        have h4' : (81 : ℝ) ^ 4 * (4 * (k : ℝ) + 5) ^ 4 ≤
            (81 : ℝ) ^ 4 * ((3 / 2) * (4 * (k : ℝ) + 1) ^ 4) := by linarith
        exact le_of_mul_le_mul_left h4' (by positivity)
      rw [Nat.cast_succ, pow_succ (3 / 2 : ℝ) k]
      nlinarith

/-- `4/9 ≤ q₇₃ ≤ 1/2`. -/
theorem q73_bounds : 4 / 9 ≤ q73 ∧ q73 ≤ 1 / 2 := by
  have hs0 : 0 < √(73 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : (8544 / 1000 : ℝ) < √(73 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √(73 : ℝ) < 8545 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have ha : 2 * π * (1 / √(73 : ℝ)) = 2 * π / √(73 : ℝ) := by ring
  constructor
  · have harg : 2 * π / √(73 : ℝ) ≤ 3 / 4 := by
      rw [div_le_iff₀ hs0]; nlinarith
    have h18 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have hb := Real.exp_bound_div_one_sub_of_interval' (x := (1 / 8 : ℝ)) (by norm_num)
        (by norm_num)
      linarith [show (1 : ℝ) / (1 - 1 / 8) = 8 / 7 by norm_num]
    have h34 : Real.exp (3 / 4 : ℝ) ≤ 9 / 4 := by
      have he : Real.exp (3 / 4 : ℝ) = Real.exp (1 / 8 : ℝ) ^ 6 := by
        rw [← Real.exp_natCast_mul]; norm_num
      rw [he]
      calc Real.exp (1 / 8 : ℝ) ^ 6 ≤ (8 / 7 : ℝ) ^ 6 :=
            pow_le_pow_left₀ (Real.exp_pos _).le h18 6
        _ ≤ 9 / 4 := by norm_num
    have hle : Real.exp (2 * π / √(73 : ℝ)) ≤ 9 / 4 :=
      (Real.exp_le_exp.mpr harg).trans h34
    rw [q73, ha, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith [show ((4 / 9 : ℝ))⁻¹ = 9 / 4 by norm_num]
  · have harg : 735 / 1000 ≤ 2 * π / √(73 : ℝ) := by
      rw [le_div_iff₀ hs0]; nlinarith
    have h2 : (2 : ℝ) ≤ Real.exp (735 / 1000 : ℝ) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (735 / 1000 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs
      linarith
    have hge : (2 : ℝ) ≤ Real.exp (2 * π / √(73 : ℝ)) :=
      h2.trans (Real.exp_le_exp.mpr harg)
    rw [q73, ha, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]

private theorem qParam_pow_eq73 (t : ℝ) (m : ℕ) :
    Function.Periodic.qParam 1 (Complex.I * (t : ℂ)) ^ m =
      ((Real.exp (-(2 * π * t)) ^ m : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_pow, Complex.ofReal_exp]
  congr 1
  rw [Complex.ofReal_one, div_one]
  congr 1
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (2 * (π : ℂ) * (t : ℂ)) * hI

theorem hasSum_eichler73_re :
    HasSum (fun m : ℕ ↦ cR73 m / m * q73 ^ m)
      (eichler cusp73 (GenusOneBSD.frickeFixedPoint 73)).re := by
  have hsum := TauCeti.hasSum_eichlerIntegral (f := cusp73) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex cusp73
      (TauCeti.one_mem_strictPeriods_Gamma0_map 73))
    (ModularFormClass.holo cusp73) (ModularFormClass.bdd_at_infty cusp73) 1
    (GenusOneBSD.frickeFixedPoint 73)
  have hre := ((Complex.hasSum_iff _ _).mp hsum).1
  refine hre.congr_fun fun m ↦ ?_
  have h1 : (GenusOneBSD.frickeFixedPoint 73 : ℂ) = Complex.I * ((1 / √(73 : ℝ) : ℝ) : ℂ) := by
    rw [GenusOneBSD.coe_frickeFixedPoint]; push_cast; ring
  have hq : Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint 73 : ℂ) ^ m =
      ((q73 ^ m : ℝ) : ℂ) := by
    rw [h1, qParam_pow_eq73]; rfl
  symm
  change (((1 : ℂ) / (m : ℂ)) ^ 1 * (qExpansion 1 cusp73).coeff m *
    Function.Periodic.qParam 1 (GenusOneBSD.frickeFixedPoint 73 : ℂ) ^ m).re = _
  rw [pow_one, coeff_cusp73_eq_cR73 m, hq]
  have hterm : (1 : ℂ) / (m : ℂ) * (cR73 m : ℂ) * ((q73 ^ m : ℝ) : ℂ) =
      ((cR73 m / m * q73 ^ m : ℝ) : ℂ) := by
    push_cast; ring
  rw [hterm, Complex.ofReal_re]

theorem L73_re_eq : L73.re = 2 * (eichler cusp73 (GenusOneBSD.frickeFixedPoint 73)).re := by
  have h := congrArg Complex.re (L_one_eq_two_mul_eichler cusp73 frickeEigen_cusp73)
  rw [h]; simp

set_option maxRecDepth 100000 in
private theorem finBound73Q :
    ∑ i ∈ Finset.range 57, ((an73.getD (i + 3) 0).natAbs : ℚ) /
      ((i + 3 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ (i + 3) ≤ 1 / 20 := by
  decide +kernel

private theorem finBound73R :
    ∑ i ∈ Finset.range 57, ((an73.getD (i + 3) 0).natAbs : ℝ) /
      ((i + 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (i + 3) ≤ 1 / 20 := by
  have h := (Rat.cast_le (K := ℝ)).2 finBound73Q
  push_cast at h ⊢
  exact h

/-- `|Re 𝓔_{f₇₃}(i/√73) − (q₇₃ + q₇₃²/2)| ≤ 7/100`. -/
theorem abs_eichler73_sub_le :
    |(eichler cusp73 (GenusOneBSD.frickeFixedPoint 73)).re - (q73 + q73 ^ 2 / 2)| ≤ 7 / 100 := by
  obtain ⟨_, hq_hi⟩ := q73_bounds
  have hq0 := q73_pos
  have h := hasSum_eichler73_re
  have hs := h.summable
  rw [← h.tsum_eq, ← hs.sum_add_tsum_nat_add 60,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : cR73 0 / ((0 : ℕ) : ℝ) * q73 ^ 0 = 0 := by simp
  have ha1 : an73.getD 1 0 = 1 := rfl
  have ha2 : an73.getD 2 0 = 1 := rfl
  have h1 : cR73 1 / ((1 : ℕ) : ℝ) * q73 ^ 1 = q73 := by
    rw [cR73_eq_tab (by norm_num), ha1]; norm_num
  have h2 : cR73 2 / ((2 : ℕ) : ℝ) * q73 ^ 2 = q73 ^ 2 / 2 := by
    rw [cR73_eq_tab (by norm_num), ha2]; norm_num; ring
  have hfin : |∑ i ∈ Finset.range 57,
      cR73 (i + 3) / ((i + 3 : ℕ) : ℝ) * q73 ^ (i + 3)| ≤ 1 / 20 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans finBound73R
    have hi60 : i + 3 ≤ 222 := by rw [Finset.mem_range] at hi; omega
    have hc : |cR73 (i + 3)| = ((an73.getD (i + 3) 0).natAbs : ℝ) := by
      rw [cR73_eq_tab hi60, Nat.cast_natAbs, Int.cast_abs]
    have hp : q73 ^ (i + 3) ≤ (1 / 2 : ℝ) ^ (i + 3) := pow_le_pow_left₀ hq0.le hq_hi _
    have hm : (0 : ℝ) < ((i + 3 : ℕ) : ℝ) := by positivity
    rw [abs_mul, abs_div, abs_of_pos hm, abs_of_nonneg (pow_nonneg hq0.le _), hc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have htail : |∑' i : ℕ, cR73 (i + 60) / ((i + 60 : ℕ) : ℝ) * q73 ^ (i + 60)| ≤ 1 / 50 := by
    have e : (fun i : ℕ ↦ (100000 : ℝ) * (3 / 4 : ℝ) ^ (i + 60)) =
        fun i : ℕ ↦ ((100000 : ℝ) * (3 / 4 : ℝ) ^ 60) * (3 / 4 : ℝ) ^ i := by
      funext i; rw [pow_add]; ring
    have hg : Summable fun i : ℕ ↦ (100000 : ℝ) * (3 / 4 : ℝ) ^ (i + 60) := by
      rw [e]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ∀ i : ℕ, ‖cR73 (i + 60) / ((i + 60 : ℕ) : ℝ) * q73 ^ (i + 60)‖ ≤
        (100000 : ℝ) * (3 / 4 : ℝ) ^ (i + 60) := fun i ↦ by
      have hm1 : (1 : ℝ) ≤ ((i + 60 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 60)
      rw [Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((i + 60 : ℕ) : ℝ)),
        abs_of_nonneg (pow_nonneg hq0.le _)]
      have hdiv : |cR73 (i + 60)| / ((i + 60 : ℕ) : ℝ) ≤ |cR73 (i + 60)| :=
        div_le_self (abs_nonneg _) hm1
      have hbd : |cR73 (i + 60)| ≤ 100000 * (3 / 2 : ℝ) ^ (i + 60) := by
        have := abs_cR73_le (i + 60)
        have := poly_le_geom (i + 60)
        linarith
      have hqpow : q73 ^ (i + 60) ≤ (1 / 2 : ℝ) ^ (i + 60) := pow_le_pow_left₀ hq0.le hq_hi _
      calc |cR73 (i + 60)| / ((i + 60 : ℕ) : ℝ) * q73 ^ (i + 60)
          ≤ |cR73 (i + 60)| * q73 ^ (i + 60) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ (100000 * (3 / 2 : ℝ) ^ (i + 60)) * (1 / 2 : ℝ) ^ (i + 60) :=
            mul_le_mul hbd hqpow (by positivity) (by positivity)
        _ = (100000 : ℝ) * (3 / 4 : ℝ) ^ (i + 60) := by
            rw [mul_assoc, ← mul_pow]; norm_num
    have hsum_g : ∑' i : ℕ, (100000 : ℝ) * (3 / 4 : ℝ) ^ (i + 60) =
        400000 * (3 / 4 : ℝ) ^ 60 := by
      rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hnum : (400000 : ℝ) * (3 / 4 : ℝ) ^ 60 ≤ 1 / 50 := by norm_num
    refine (?_ : |∑' i : ℕ, _| ≤ ∑' i : ℕ, (100000 : ℝ) * (3 / 4 : ℝ) ^ (i + 60)).trans
      (by rw [hsum_g]; exact hnum)
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hg.hasSum hle
  have hsum_eq : ∑ i ∈ Finset.range 57, cR73 (i + 1 + 1 + 1) / ((i + 1 + 1 + 1 : ℕ) : ℝ) *
        q73 ^ (i + 1 + 1 + 1) =
      ∑ i ∈ Finset.range 57, cR73 (i + 3) / ((i + 3 : ℕ) : ℝ) * q73 ^ (i + 3) :=
    Finset.sum_congr rfl fun i _ ↦ rfl
  rw [h0, show (0 : ℕ) + 1 = 1 from rfl, h1, show (1 : ℕ) + 1 = 2 from rfl, h2, hsum_eq]
  have e : (∑ i ∈ Finset.range 57, cR73 (i + 3) / ((i + 3 : ℕ) : ℝ) * q73 ^ (i + 3)) +
      q73 ^ 2 / 2 + q73 + 0 +
      (∑' i : ℕ, cR73 (i + 60) / ((i + 60 : ℕ) : ℝ) * q73 ^ (i + 60)) - (q73 + q73 ^ 2 / 2) =
      (∑ i ∈ Finset.range 57, cR73 (i + 3) / ((i + 3 : ℕ) : ℝ) * q73 ^ (i + 3)) +
      (∑' i : ℕ, cR73 (i + 60) / ((i + 60 : ℕ) : ℝ) * q73 ^ (i + 60)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **`0 < L(f₇₃, 1)`.** -/
theorem L73_re_pos : 0 < L73.re := by
  obtain ⟨hlo, _⟩ := q73_bounds
  have h := (abs_le.mp abs_eichler73_sub_le).1
  rw [L73_re_eq]
  nlinarith

/-- **`L(f₇₃, 1) < 3/2`.** -/
theorem L73_re_lt : L73.re < 3 / 2 := by
  obtain ⟨_, hhi⟩ := q73_bounds
  have h := (abs_le.mp abs_eichler73_sub_le).2
  have hq0 := q73_pos
  rw [L73_re_eq]
  nlinarith

/-! ## Real period lower bound `5/3 ≤ ω₇₃ = Ω(73a1)` -/

private theorem lintegral_Ioi_inv_sqrt_mul_cube73 {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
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

private theorem lintegral_Ioo_inv_sqrt73 :
    ∫⁻ X in Ioo (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (√(36 * (X - 1 / 2)))⁻¹ =
      ENNReal.ofReal (1 / 3) := by
  have hshift : ∫⁻ X in Ioo (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (√(36 * (X - 1 / 2)))⁻¹ =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (√(36 * u))⁻¹ := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    have h : (Ioo (1 / 2 : ℝ) (3 / 2)).indicator (fun X ↦ ENNReal.ofReal (√(36 * (X - 1 / 2)))⁻¹) =
        fun X ↦ (Ioo (0 : ℝ) 1).indicator (fun u ↦ ENNReal.ofReal (√(36 * u))⁻¹) (X - 1 / 2) := by
      funext X
      simp only [indicator, mem_Ioo]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; exact h2 ⟨by linarith, by linarith⟩
      · exfalso; exact h1 ⟨by linarith, by linarith⟩
      · rfl
    rw [h, lintegral_sub_right_eq_self]
  rw [hshift, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hfn : ∀ u ∈ Ioc (0 : ℝ) 1, (√(36 * u))⁻¹ = (1 / 6 : ℝ) * u ^ (-(1 / 2) : ℝ) := fun u hu ↦ by
    rw [Real.sqrt_mul (by norm_num), show √(36 : ℝ) = 6 by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      mul_inv, Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow, one_div]
  have hii := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ (-(1 / 2) : ℝ)) (Ioc 0 1) :=
    hii.1.const_mul _
  have hint_sqrt : IntegrableOn (fun u : ℝ ↦ (√(36 * u))⁻¹) (Ioc 0 1) :=
    hint_rpow.congr_fun (fun u hu ↦ (hfn u hu).symm) measurableSet_Ioc
  have hval : ∫ u in Ioc (0 : ℝ) 1, (√(36 * u))⁻¹ = 1 / 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioc hfn, integral_const_mul,
      ← intervalIntegral.integral_of_le (by norm_num), integral_rpow (Or.inl (by norm_num))]
    have h0 : (0 : ℝ) ^ (-(1 / 2) + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [Real.one_rpow, h0]
    norm_num
  rw [← hval]
  exact (ofReal_integral_eq_lintegral_ofReal hint_sqrt
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦
      inv_nonneg.mpr (Real.sqrt_nonneg _))).symm

theorem isGlobalMinimal_E73Q : WeierstrassCurve.IsGlobalMinimal ℤ E73Q := by
  have hc4 : curve73a1.c₄ = -183 := by simp [c₄, b₂, b₄]
  have hcop : IsCoprime curve73a1.Δ curve73a1.c₄ := by
    rw [Δ_curve73a1, hc4, Int.isCoprime_iff_gcd_eq_one]
    norm_num
  exact WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve73a1 hcop

theorem Δ_E73Q : E73Q.Δ = -(73 ^ 2) := by
  simp only [E73Q, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_curve73a1]
  norm_num

/-- The least positive real period `ω₇₃` of `73a1`. -/
def ω73 : ℝ := (exists_isRealPeriod_periodLattice E73Q).choose

theorem isRealPeriod_ω73 :
    S51.IsRealPeriod (E73Q.baseChange ℂ).periodLattice.toAddSubgroup ω73 :=
  (exists_isRealPeriod_periodLattice E73Q).choose_spec

/-- **`Ω(73a1) = ω₇₃`** (`Δ = −73² < 0`, one real component). -/
theorem minimalRealPeriod_E73Q_eq : E73Q.minimalRealPeriod = ω73 := by
  rw [isGlobalMinimal_E73Q.minimalRealPeriod_eq]
  exact realPeriod_baseChange_eq E73Q (by rw [Δ_E73Q]; norm_num)
    isRealPeriod_ω73.1 isRealPeriod_ω73.2.1 isRealPeriod_ω73.2.2

/-- **`5/3 ≤ ω₇₃`**: `℘(ω/2) = 1/2`, giving `ω/2 ≥ 1/3 + 1/2 = 5/6`. -/
theorem omega73_ge : 5 / 3 ≤ ω73 := by
  have hω := isRealPeriod_ω73
  have hlat : (periodPair E73Q).lattice = (E73Q.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange E73Q).choose_spec.1
  have hreal : ∀ z ∈ (periodPair E73Q).lattice, z.im = 0 → ∃ n : ℤ, z = n * ω73 := by
    rw [hlat]; exact hω.2.2
  have hmem : (ω73 : ℂ) ∈ (periodPair E73Q).lattice := by rw [hlat]; exact hω.2.1
  set e : ℝ := reP (periodPair E73Q) (ω73 / 2)
  have hroot : 4 * e ^ 3 - (-61 / 4) * e - 65 / 8 = 0 :=
    cubic_reP_half _ hω.1 hreal hmem g₂_E73Q g₃_E73Q
  have he : e = 1 / 2 := by
    have hfac : (e - 1 / 2) * ((2 * e + 1 / 2) ^ 2 + 16) = 0 := by linear_combination hroot
    have hpos : (2 * e + 1 / 2) ^ 2 + 16 ≠ 0 := by nlinarith [sq_nonneg (2 * e + 1 / 2)]
    linarith [(mul_eq_zero.mp hfac).resolve_right hpos]
  have hint := setLIntegral_Ioi_inv_sqrt_cubic _ hω.1 hreal hmem g₂_E73Q g₃_E73Q
  change ∫⁻ X in Ioi e, ENNReal.ofReal (√(4 * X ^ 3 - -61 / 4 * X - 65 / 8))⁻¹ =
    ENNReal.ofReal (ω73 / 2) at hint
  rw [he] at hint
  have hdisj : Disjoint (Ioo (1 / 2 : ℝ) (3 / 2)) (Ioi (2 : ℝ)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [mem_Ioo] at hx1; rw [mem_Ioi] at hx2; linarith
  have hsub : Ioo (1 / 2 : ℝ) (3 / 2) ∪ Ioi (2 : ℝ) ⊆ Ioi (1 / 2 : ℝ) :=
    Set.union_subset (fun x hx ↦ hx.1) (fun x hx ↦ by rw [mem_Ioi] at hx ⊢; linarith)
  have hmono1 : ∫⁻ X in Ioo (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (√(36 * (X - 1 / 2)))⁻¹ ≤
      ∫⁻ X in Ioo (1 / 2 : ℝ) (3 / 2),
        ENNReal.ofReal (√(4 * X ^ 3 - (-61 / 4) * X - 65 / 8))⁻¹ := by
    refine setLIntegral_mono' measurableSet_Ioo fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
    have hCpos : 0 < 4 * X ^ 3 - (-61 / 4) * X - 65 / 8 := by
      have hid : 4 * X ^ 3 - (-61 / 4) * X - 65 / 8 =
          (X - 1 / 2) * ((2 * X + 1 / 2) ^ 2 + 16) := by ring
      rw [hid]; exact mul_pos (by linarith [hX.1]) (by nlinarith [sq_nonneg (2 * X + 1 / 2)])
    have hCle : 4 * X ^ 3 - (-61 / 4) * X - 65 / 8 ≤ 36 * (X - 1 / 2) := by
      have h1 : 0 < X - 1 / 2 := by linarith [hX.1]
      have h2 : X - 1 / 2 < 1 := by linarith [hX.2]
      have hid : 36 * (X - 1 / 2) - (4 * X ^ 3 - (-61 / 4) * X - 65 / 8) =
          (X - 1 / 2) * (71 / 4 - 6 * (X - 1 / 2) - 4 * (X - 1 / 2) ^ 2) := by ring
      nlinarith [sq_nonneg (X - 1 / 2)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hCpos) (Real.sqrt_le_sqrt hCle)
  have hmono2 : ∫⁻ X in Ioi (2 : ℝ), ENNReal.ofReal (√(8 * X ^ 3))⁻¹ ≤
      ∫⁻ X in Ioi (2 : ℝ), ENNReal.ofReal (√(4 * X ^ 3 - (-61 / 4) * X - 65 / 8))⁻¹ := by
    refine setLIntegral_mono' measurableSet_Ioi fun X hX ↦ ENNReal.ofReal_le_ofReal ?_
    have hX2 : 2 < X := hX
    have hX2_sq : 4 < X ^ 2 := by nlinarith
    have hCpos : 0 < 4 * X ^ 3 - (-61 / 4) * X - 65 / 8 := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < X) (by linarith : (0 : ℝ) < X ^ 2)]
    have hCle : 4 * X ^ 3 - (-61 / 4) * X - 65 / 8 ≤ 8 * X ^ 3 := by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < X) (show (0 : ℝ) < X ^ 2 - 4 by linarith)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hCpos) (Real.sqrt_le_sqrt hCle)
  have h2val : ∫⁻ X in Ioi (2 : ℝ), ENNReal.ofReal (√(8 * X ^ 3))⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [lintegral_Ioi_inv_sqrt_mul_cube73 (by norm_num) (by norm_num)]
    congr 1
    rw [show (8 : ℝ) * 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsum : ENNReal.ofReal (5 / 6) ≤ ENNReal.ofReal (ω73 / 2) := by
    calc ENNReal.ofReal (5 / 6)
        = ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ = (∫⁻ X in Ioo (1 / 2 : ℝ) (3 / 2), ENNReal.ofReal (√(36 * (X - 1 / 2)))⁻¹) +
          (∫⁻ X in Ioi (2 : ℝ), ENNReal.ofReal (√(8 * X ^ 3))⁻¹) := by
            rw [lintegral_Ioo_inv_sqrt73, h2val]
      _ ≤ (∫⁻ X in Ioo (1 / 2 : ℝ) (3 / 2),
            ENNReal.ofReal (√(4 * X ^ 3 - (-61 / 4) * X - 65 / 8))⁻¹) +
          (∫⁻ X in Ioi (2 : ℝ),
            ENNReal.ofReal (√(4 * X ^ 3 - (-61 / 4) * X - 65 / 8))⁻¹) := add_le_add hmono1 hmono2
      _ = ∫⁻ X in Ioo (1 / 2 : ℝ) (3 / 2) ∪ Ioi (2 : ℝ),
            ENNReal.ofReal (√(4 * X ^ 3 - (-61 / 4) * X - 65 / 8))⁻¹ :=
            (lintegral_union measurableSet_Ioi hdisj).symm
      _ ≤ ∫⁻ X in Ioi (1 / 2 : ℝ),
            ENNReal.ofReal (√(4 * X ^ 3 - (-61 / 4) * X - 65 / 8))⁻¹ :=
            lintegral_mono_set hsub
      _ = ENNReal.ofReal (ω73 / 2) := hint
  have hle := (ENNReal.ofReal_le_ofReal_iff (by linarith [hω.1] : 0 ≤ ω73 / 2)).mp hsum
  linarith

/-! ## `T₀ = (3/4, −3/8)`, `fricke73`, and `L(73a1, 1) = Ω / 2` -/

theorem nonsingular_T₀73 : E73Q.toAffine.Nonsingular (3 / 4) (-3 / 8) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp [E73Q, curve73a1, WeierstrassCurve.baseChange]
  norm_num

/-- **The rational 2-torsion point `T₀ = (3/4, −3/8)` of `73a1(ℚ)`.** -/
def T₀73 : E73Q.toAffine.Point := .some (3 / 4) (-3 / 8) nonsingular_T₀73

theorem two_nsmul_T₀73 : 2 • T₀73 = 0 := by
  rw [two_nsmul, T₀73, Affine.Point.add_self_of_Y_eq]
  simp [Affine.negY, E73Q, curve73a1, WeierstrassCurve.baseChange]
  norm_num

theorem T₀73_ne_zero : T₀73 ≠ 0 := Affine.Point.some_ne_zero _

theorem addOrderOf_T₀73 : addOrderOf T₀73 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact addOrderOf_eq_prime two_nsmul_T₀73 T₀73_ne_zero

theorem L73_notMem : L73 ∉ (E73Q.baseChange ℂ).periodLattice := by
  intro h
  rw [L73_eq_re] at h
  obtain ⟨n, hn⟩ := isRealPeriod_ω73.2.2 _ h (Complex.ofReal_im _)
  have hn' : L73.re = n * ω73 := by exact_mod_cast hn
  have h1 := L73_re_pos
  have h2 := L73_re_lt
  have h3 := omega73_ge
  have a : (0 : ℝ) < n := by by_contra h; nlinarith [not_lt.mp h]
  have b : (n : ℝ) < 1 := by by_contra h; nlinarith [not_lt.mp h]
  have a' : (0 : ℤ) < n := by exact_mod_cast a
  have b' : n < 1 := by exact_mod_cast b
  omega

/-- **`exp_W(L(f₇₃, 1)) = (3/4, −3/8)`**: the unique nonzero real 2-torsion point of `73a1`. -/
theorem expCurve_L73 : expCurve E73Q L73 = ratPointC E73Q T₀73 := by
  classical
  have h2 := two_nsmul_expCurve_L73
  have hne : expCurve E73Q L73 ≠ 0 := by
    rw [Ne, GenusOneBSD.expCurve_eq_zero_iff]; exact L73_notMem
  generalize hP : expCurve E73Q L73 = P at h2 hne
  cases P with
  | zero => exact absurd rfl hne
  | some x y hns =>
    obtain ⟨-, hp, hp'⟩ := (expCurve_eq_some_iff E73Q hns).mp hP
    have hb₂ : ((E73Q.b₂ : ℚ) : ℂ) = -3 := by
      simp [E73Q, curve73a1, WeierstrassCurve.baseChange, WeierstrassCurve.b₂]; norm_num
    have ha₁ : ((E73Q.a₁ : ℚ) : ℂ) = 1 := by
      simp [E73Q, curve73a1, WeierstrassCurve.baseChange]
    have ha₃ : ((E73Q.a₃ : ℚ) : ℂ) = 0 := by
      simp [E73Q, curve73a1, WeierstrassCurve.baseChange]
    rw [hb₂] at hp
    rw [ha₁, ha₃] at hp'
    set ℓ := L73.re
    rw [L73_eq_re] at hp hp'
    rw [weierstrassP_ofReal _ g₂_E73Q g₃_E73Q] at hp
    rw [derivWeierstrassP_ofReal _ g₂_E73Q g₃_E73Q] at hp'
    set X := (℘[periodPair E73Q] (ℓ : ℂ)).re + 1 / 4
    set Y := ((℘'[periodPair E73Q] (ℓ : ℂ)).re - X) / 2
    have hx : x = (X : ℂ) := by simp only [X]; push_cast; linear_combination -hp
    have hy : y = (Y : ℂ) := by
      simp only [Y]; rw [hx] at hp'; push_cast; linear_combination -hp' / 2
    have hneg : y = (E73Q.baseChange ℂ).toAffine.negY x y := by
      by_contra hny
      rw [two_nsmul, Affine.Point.add_self_of_Y_ne hny] at h2
      exact Affine.Point.some_ne_zero _ h2
    have ha1C : (E73Q.baseChange ℂ).toAffine.a₁ = 1 := by
      simp [E73Q, WeierstrassCurve.baseChange]
    have ha3C : (E73Q.baseChange ℂ).toAffine.a₃ = 0 := by
      simp [E73Q, WeierstrassCurve.baseChange]
    have h2yx : 2 * Y + X = 0 := by
      have h0 : 2 * y + x = 0 := by
        simp only [Affine.negY, ha1C, ha3C] at hneg
        linear_combination hneg
      rw [hx, hy] at h0
      exact_mod_cast h0
    have heq : Y ^ 2 + X * Y = X ^ 3 - X ^ 2 + 4 * X - 3 := by
      have h0 := hns.1
      rw [Affine.equation_iff] at h0
      simp only [E73Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        _root_.map_zero, map_one, map_neg, map_ofNat] at h0
      rw [hx, hy] at h0
      have h0' : Y ^ 2 + 1 * X * Y + 0 * Y = X ^ 3 + (-1) * X ^ 2 + 4 * X + (-3) := by
        exact_mod_cast h0
      linear_combination h0'
    have hfac : (4 * X - 3) * (X ^ 2 + 4) = 0 := by
      linear_combination (2 * Y + X) * h2yx - 4 * heq
    have hX : X = 3 / 4 := by
      have hpos : X ^ 2 + 4 ≠ 0 := by nlinarith [sq_nonneg X]
      linarith [(mul_eq_zero.mp hfac).resolve_right hpos]
    have hY : Y = -3 / 8 := by linarith
    have hxQ : x = ((3 / 4 : ℚ) : ℂ) := by rw [hx, hX]; push_cast; norm_num
    have hyQ : y = ((-3 / 8 : ℚ) : ℂ) := by rw [hy, hY]; push_cast; norm_num
    subst hxQ hyQ
    rfl

/-- **The Fricke relation for `bridge73`**: `param(w₇₃ τ) = −param(τ) + (3/4, −3/8)`. -/
def fricke73 : bridge73.FrickeRelation (-1) :=
  FrickeRelation.ofFrickeEigen bridge73 frickeEigen_cusp73 T₀73
    (addOrderOf_pos_iff.mp (by rw [addOrderOf_T₀73]; norm_num)) expCurve_L73

theorem fricke73_T₀ : fricke73.T₀ = T₀73 := rfl

/-- **`L(f₇₃, 1) = Ω(73a1) / 2`.** -/
theorem L_cusp73_one_eq_period_div_two :
    L73 = ((E73Q.minimalRealPeriod / 2 : ℝ) : ℂ) :=
  fricke73.L_one_eq_minimalRealPeriod_div_of_lt isGlobalMinimal_E73Q (by rw [Δ_E73Q]; norm_num)
    L73_re_pos (m := 2) (r := 3) addOrderOf_T₀73
    (fun k hk hcop ↦ by
      have hne2 : k ≠ 2 := by
        rintro rfl; rw [Nat.coprime_self] at hcop; omega
      omega)
    (by
      rw [minimalRealPeriod_E73Q_eq]
      have h1 := L73_re_lt
      have h2 := omega73_ge
      change (2 : ℝ) * L73.re < 3 * ω73
      linarith)

/-- **Every continuation of `L(73a1, s)` takes the value `Ω / 2` at `s = 1`.** -/
theorem continuation_E73Q_one_eq_period_div_two ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ E73Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((E73Q.minimalRealPeriod / 2 : ℝ) : ℂ) := by
  rw [bridge73.eqOn_L hF h₁]
  exact L_cusp73_one_eq_period_div_two

end TauTrack.Level73
