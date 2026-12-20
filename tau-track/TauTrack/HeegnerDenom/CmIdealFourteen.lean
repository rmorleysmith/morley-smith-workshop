/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.WeightTwelveChart
public import TauTrack.HeegnerDenom.BaseOneCoord
public import TauTrack.HeegnerDenom.SplitNeg7
public import TauTrack.HeegnerDenom.SingularModuli

/-!
# Weight-14 CM ideal evaluation and `HeckeBaseOne` constructors

Evaluates `Γ₀(N)` modular forms of weights `2, 4, 6, 10` at a conductor-1 CM point `τ₁`
(`τ₁ = γ₁ • τ₀`, `N τ₁ = γ_N • τ₀`, `denom γ₁ τ₀ = π · denom γ_N τ₀`, `j(τ₁) = j₀ ∉ {0, 1728}`)
purely from weight-14 modular-form identities in the ideal `⟨Z₄, Z₆, Z_Δ⟩`
(`Z₄ = E₄ − π⁴ E₄_N`, `Z₆ = E₆ − π⁶ E₆_N`, `Z_Δ = E₄³ − j₀ Δ`), without ever computing the
eta unit `t_N`, `η(τ₁)`, or resultant eliminations:

* `eval_of_cm_ideal_fourteen_scaled`: from the `1`- and `ω`-parts of a weight-14 decomposition
  `D · M = c · (E₄² E₆) + A₁ Z₄ + A₂ Z₆ + A₃ Z_Δ` over a quadratic field `K = ℚ(ω)` with
  `ω² = d_K + t_K ω`, deduces `D · M(τ₁) = (c₀ + c₁ ω) · E₄(τ₁)² E₆(τ₁)`.
* `denomBridge_C_mul_F_sq_phi_eq`: transfers the elliptic-logarithm relation
  `(2 C + a₁ A d + a₃ d³) F² φ = 2 h d³` from any dense open subset `U_dom` (`∀ τ, τ ∈ closure U_dom`)
  to every point `τ : ℍ`.
* `heckeBaseOne_of_wt4_cm_eval` / `heckeBaseOne_of_wt2_cm_eval`: packages the 4 CM evaluations
  `(F, G, φ, h)` at `τ₁` into a full `HeckeBaseOne D fr K hK` (extracting `d(τ₁) ∈ ιK(Kˣ)` via
  `d_weightFour_cm` / `d_weightTwo_cm`, pinning `D.base.param τ₁ = mapPointKToC yK`, and calling
  `HeckeBaseOne.ofDVal`).
* `hconj_of_fricke_gammaJ`: proves `conj(param(τ₁)) = ε • param(τ₁) + T₀` from a single
  `γ_J ∈ Γ₀(N)` satisfying `fricke N (γ_J • τ₁) = J • τ₁`.
* `heegnerPrime_Kneg2_of_split`, `heegnerPrime_Kneg7_of_split`: generic split-prime constructors
  in `Kneg2` and `Kneg7` (plus `hlat_top_Kneg2`, `hlat_bot_Kneg2`, `hlat_top_Kneg7`,
  `hlat_bot_Kneg7`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex NumberField QuadraticAlgebra Matrix Matrix.SpecialLinearGroup WeierstrassCurve
open CongruenceSubgroup Filter Topology ModularForm
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.Level11 (s7 s7_sq s7_im tau0 coe_tau0)
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open TauTrack.Kolyvagin TauTrack.PeriodBridge TauTrack.EichlerFricke
open scoped MatrixGroups PeriodPair Real NumberField Manifold

noncomputable section

namespace TauTrack.HeegnerDenom.CmIdealFourteen

private abbrev Γ0N (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)

/-! ## 1. `E₄(τ)`, `E₆(τ)` nonvanishing and weight-14 CM ideal evaluation -/

/-- `E₄(τ)³ = j(τ) · Δ(τ)` for every `τ : ℍ`. -/
theorem E4_cube_eq_j_mul_discriminant (τ : ℍ) :
    ModularForm.E₄ τ ^ 3 = j τ * ModularForm.discriminant τ := by
  have hj := TauCeti.ModularForm.j_apply τ
  have hΔ : ModularForm.discriminant τ ≠ 0 := deltaFormN_ne_zero 1 τ
  rw [hj, div_mul_cancel₀ _ hΔ]

/-- `E₄(τ) ≠ 0` whenever `j(τ) = j₀ ≠ 0`. -/
theorem E4_ne_zero_of_j_eq {τ : ℍ} {j₀ : ℂ} (hj : j τ = j₀) (hj0 : j₀ ≠ 0) :
    ModularForm.E₄ τ ≠ 0 := by
  intro h0
  have h := E4_cube_eq_j_mul_discriminant τ
  rw [h0, zero_pow (by norm_num), hj] at h
  exact mul_ne_zero hj0 (deltaFormN_ne_zero 1 τ) h.symm

/-- `E₆(τ) ≠ 0` whenever `j(τ) = j₀ ≠ 1728`. -/
theorem E6_ne_zero_of_j_eq {τ : ℍ} {j₀ : ℂ} (hj : j τ = j₀) (hj1728 : j₀ ≠ 1728) :
    ModularForm.E₆ τ ≠ 0 := by
  intro h0
  have hrel : ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 = 1728 * ModularForm.discriminant τ := by
    have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
    linear_combination -1728 * h
  rw [h0, zero_pow (by norm_num), sub_zero, E4_cube_eq_j_mul_discriminant, hj] at hrel
  have hsub : (j₀ - 1728) * ModularForm.discriminant τ = 0 := by linear_combination hrel
  exact mul_ne_zero (sub_ne_zero.mpr hj1728) (deltaFormN_ne_zero 1 τ) hsub

/-- **Weight-14 CM ideal evaluation (scaled form)**: from the `1`-part and `ω`-part of a weight-14
relation `D · M = (c₀ + c₁ ω) · E₄² E₆ + A₁ (E₄ − π⁴ E₄_N) + A₂ (E₆ − π⁶ E₆_N) + A₃ (E₄³ − j₀ Δ)`
evaluated at `τ₁`, deduces `D · M = (c₀ + c₁ ω) · E₄(τ₁)² E₆(τ₁)`. -/
theorem eval_of_cm_ideal_fourteen_scaled
    {N : ℕ} [NeZero N] {τ₀ τ₁ : ℍ} {γ₁ γ_N : SL(2, ℤ)}
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    {πC ωC j₀ d_K t_K p4₀ p4₁ p6₀ p6₁ D c₀ c₁ : ℂ}
    (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀)
    (hπ4 : πC ^ 4 = p4₀ + p4₁ * ωC)
    (hπ6 : πC ^ 6 = p6₀ + p6₁ * ωC)
    (hω_sq : ωC ^ 2 = d_K + t_K * ωC)
    (hj : j τ₁ = j₀)
    {M A₁₀ A₁₁ A₂₀ A₂₁ A₃₀ A₃₁ : ℂ}
    (h_re : D * M = c₀ * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁) +
      (A₁₀ * ModularForm.E₄ τ₁ -
        (p4₀ * A₁₀ + d_K * p4₁ * A₁₁) * ModularForm.E₄ (scaleGL N • τ₁)) +
      (A₂₀ * ModularForm.E₆ τ₁ -
        (p6₀ * A₂₀ + d_K * p6₁ * A₂₁) * ModularForm.E₆ (scaleGL N • τ₁)) +
      A₃₀ * (ModularForm.E₄ τ₁ ^ 3 - j₀ * ModularForm.discriminant τ₁))
    (h_im : 0 = c₁ * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁) +
      (A₁₁ * ModularForm.E₄ τ₁ -
        (p4₁ * A₁₀ + (p4₀ + t_K * p4₁) * A₁₁) * ModularForm.E₄ (scaleGL N • τ₁)) +
      (A₂₁ * ModularForm.E₆ τ₁ -
        (p6₁ * A₂₀ + (p6₀ + t_K * p6₁) * A₂₁) * ModularForm.E₆ (scaleGL N • τ₁)) +
      A₃₁ * (ModularForm.E₄ τ₁ ^ 3 - j₀ * ModularForm.discriminant τ₁)) :
    D * M = (c₀ + c₁ * ωC) * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁) := by
  have hE4 : ModularForm.E₄ τ₁ = (p4₀ + p4₁ * ωC) * ModularForm.E₄ (scaleGL N • τ₁) := by
    rw [← hπ4]; exact E4_div_E4N_of_smul h1 hN hπ
  have hE6 : ModularForm.E₆ τ₁ = (p6₀ + p6₁ * ωC) * ModularForm.E₆ (scaleGL N • τ₁) := by
    rw [← hπ6]; exact E6_div_E6N_of_smul h1 hN hπ
  have hΔ : ModularForm.E₄ τ₁ ^ 3 - j₀ * ModularForm.discriminant τ₁ = 0 := by
    rw [E4_cube_eq_j_mul_discriminant, hj, sub_self]
  linear_combination h_re + ωC * h_im + (A₁₀ + A₁₁ * ωC) * hE4 + (A₂₀ + A₂₁ * ωC) * hE6 +
    (A₃₀ + A₃₁ * ωC) * hΔ +
    (p4₁ * A₁₁ * ModularForm.E₄ (scaleGL N • τ₁) + p6₁ * A₂₁ * ModularForm.E₆ (scaleGL N • τ₁)) *
      hω_sq

/-- Weight-14 CM ideal evaluation dividing out a nonzero scalar `D`:
returns `M = ((c₀ + c₁ ω) / D) · E₄(τ₁)² E₆(τ₁)`. -/
theorem eval_of_cm_ideal_fourteen
    {N : ℕ} [NeZero N] {τ₀ τ₁ : ℍ} {γ₁ γ_N : SL(2, ℤ)}
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    {πC ωC j₀ d_K t_K p4₀ p4₁ p6₀ p6₁ D c₀ c₁ : ℂ} (hD : D ≠ 0)
    (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀)
    (hπ4 : πC ^ 4 = p4₀ + p4₁ * ωC)
    (hπ6 : πC ^ 6 = p6₀ + p6₁ * ωC)
    (hω_sq : ωC ^ 2 = d_K + t_K * ωC)
    (hj : j τ₁ = j₀)
    {M A₁₀ A₁₁ A₂₀ A₂₁ A₃₀ A₃₁ : ℂ}
    (h_re : D * M = c₀ * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁) +
      (A₁₀ * ModularForm.E₄ τ₁ -
        (p4₀ * A₁₀ + d_K * p4₁ * A₁₁) * ModularForm.E₄ (scaleGL N • τ₁)) +
      (A₂₀ * ModularForm.E₆ τ₁ -
        (p6₀ * A₂₀ + d_K * p6₁ * A₂₁) * ModularForm.E₆ (scaleGL N • τ₁)) +
      A₃₀ * (ModularForm.E₄ τ₁ ^ 3 - j₀ * ModularForm.discriminant τ₁))
    (h_im : 0 = c₁ * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁) +
      (A₁₁ * ModularForm.E₄ τ₁ -
        (p4₁ * A₁₀ + (p4₀ + t_K * p4₁) * A₁₁) * ModularForm.E₄ (scaleGL N • τ₁)) +
      (A₂₁ * ModularForm.E₆ τ₁ -
        (p6₁ * A₂₀ + (p6₀ + t_K * p6₁) * A₂₁) * ModularForm.E₆ (scaleGL N • τ₁)) +
      A₃₁ * (ModularForm.E₄ τ₁ ^ 3 - j₀ * ModularForm.discriminant τ₁)) :
    M = ((c₀ + c₁ * ωC) / D) * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁) := by
  have h := eval_of_cm_ideal_fourteen_scaled h1 hN hπ hπ4 hπ6 hω_sq hj h_re h_im
  apply mul_left_cancel₀ hD
  rw [h]; field_simp [hD]

/-! ## 2. Density transfer of `(2 C + a₁ A d + a₃ d³) F² φ = 2 h d³` on `ℍ` -/

private theorem continuousOn_of_mdiff {f : ℍ → ℂ} (hf : MDiff f) :
    ContinuousOn (f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp hf).continuousOn

/-- **Global `C`-coordinate relation on `ℍ`**: from `℘'(eichler D.base.f z) = 2 h / (F² φ)` and
`D.d z ≠ 0` on a subset `U_dom ⊆ ℍ` with `∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom`, deduces
`(2 D.C τ + a₁ D.A τ · D.d τ + a₃ D.d τ³) · F τ² · φ τ = 2 h τ · D.d τ³` at **every** `τ : ℍ`. -/
theorem denomBridge_C_mul_F_sq_phi_eq
    {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : DenomBridge N W)
    {kF kφ kh : ℤ}
    (F : ModularForm (Γ0N N) kF) (φ : ModularForm (Γ0N N) kφ) (h : ModularForm (Γ0N N) kh)
    (U_dom : Set ℂ)
    (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hU_lift : ∀ z ∈ U_dom,
      D.d (ofComplex z) ≠ 0 ∧
      eichler D.base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler D.base.f (ofComplex z)) =
        2 * h (ofComplex z) / (F (ofComplex z) ^ 2 * φ (ofComplex z)) ∧
      F (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0)
    (τ : ℍ) :
    (2 * D.C τ + (W.a₁ : ℂ) * D.A τ * D.d τ + (W.a₃ : ℂ) * D.d τ ^ 3) *
        (F τ ^ 2 * φ τ) =
      2 * h τ * D.d τ ^ 3 := by
  let lhs : ℂ → ℂ := fun z ↦
    (2 * (D.C ∘ ofComplex) z + (W.a₁ : ℂ) * (D.A ∘ ofComplex) z * (D.d ∘ ofComplex) z +
      (W.a₃ : ℂ) * (D.d ∘ ofComplex) z ^ 3) *
      ((⇑F ∘ ofComplex) z ^ 2 * (⇑φ ∘ ofComplex) z)
  let rhs : ℂ → ℂ := fun z ↦ 2 * (⇑h ∘ ofComplex) z * (D.d ∘ ofComplex) z ^ 3
  have hC_cont : ContinuousOn (D.C ∘ ofComplex) {z : ℂ | 0 < z.im} := continuousOn_of_mdiff D.hC.mdiff
  have hA_cont : ContinuousOn (D.A ∘ ofComplex) {z : ℂ | 0 < z.im} := continuousOn_of_mdiff D.hA.mdiff
  have hd_cont : ContinuousOn (D.d ∘ ofComplex) {z : ℂ | 0 < z.im} := continuousOn_of_mdiff D.hd.mdiff
  have hF_cont : ContinuousOn (⇑F ∘ ofComplex) {z : ℂ | 0 < z.im} := continuousOn_of_mdiff F.holo'
  have hφ_cont : ContinuousOn (⇑φ ∘ ofComplex) {z : ℂ | 0 < z.im} := continuousOn_of_mdiff φ.holo'
  have hh_cont : ContinuousOn (⇑h ∘ ofComplex) {z : ℂ | 0 < z.im} := continuousOn_of_mdiff h.holo'
  have hlhs_cont : ContinuousOn lhs {z : ℂ | 0 < z.im} :=
    (((continuousOn_const.mul hC_cont).add ((continuousOn_const.mul hA_cont).mul hd_cont)).add
      (continuousOn_const.mul (hd_cont.pow 3))).mul ((hF_cont.pow 2).mul hφ_cont)
  have hrhs_cont : ContinuousOn rhs {z : ℂ | 0 < z.im} :=
    (continuousOn_const.mul hh_cont).mul (hd_cont.pow 3)
  have hEqOn : Set.EqOn lhs rhs U_dom := by
    intro z hz
    obtain ⟨hd_ne, hnot, hwp', hF_ne, hφ_ne⟩ := hU_lift z hz
    set w : ℍ := ofComplex z
    obtain ⟨hns, eparam⟩ := D.param_eq_some w hd_ne
    rw [D.base.param_eq, expCurve_eq_some_iff W hns] at eparam
    obtain ⟨_, _, hP'_eq⟩ := eparam
    have hY_eq' : 2 * h w / (F w ^ 2 * φ w) =
        2 * (D.C w / D.d w ^ 3) + (W.a₁ : ℂ) * (D.A w / D.d w ^ 2) + (W.a₃ : ℂ) :=
      hwp'.symm.trans hP'_eq
    change (2 * D.C w + (W.a₁ : ℂ) * D.A w * D.d w + (W.a₃ : ℂ) * D.d w ^ 3) * (F w ^ 2 * φ w) =
      2 * h w * D.d w ^ 3
    have hden : F w ^ 2 * φ w ≠ 0 := mul_ne_zero (pow_ne_zero 2 hF_ne) hφ_ne
    have hmul := congrArg (· * (D.d w ^ 3 * (F w ^ 2 * φ w))) hY_eq'
    field_simp [hd_ne, hden] at hmul ⊢
    linear_combination -hmul
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hlhs_at : ContinuousAt lhs (τ : ℂ) := hlhs_cont.continuousAt (hopen.mem_nhds τ.im_pos)
  have hrhs_at : ContinuousAt rhs (τ : ℂ) := hrhs_cont.continuousAt (hopen.mem_nhds τ.im_pos)
  have : (𝓝[U_dom] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_closure τ)
  have h1 : Tendsto lhs (𝓝[U_dom] (τ : ℂ)) (𝓝 (lhs (τ : ℂ))) :=
    hlhs_at.continuousWithinAt.tendsto
  have h2 : Tendsto rhs (𝓝[U_dom] (τ : ℂ)) (𝓝 (rhs (τ : ℂ))) :=
    hrhs_at.continuousWithinAt.tendsto
  have h1' : Tendsto rhs (𝓝[U_dom] (τ : ℂ)) (𝓝 (lhs (τ : ℂ))) :=
    h1.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ hEqOn hz)
  have heq : lhs (τ : ℂ) = rhs (τ : ℂ) := tendsto_nhds_unique h1' h2
  simpa only [lhs, rhs, Function.comp_apply, ofComplex_apply] using heq

/-! ## 3. Weight-4 and Weight-2 CM `HeckeBaseOne` constructors -/

/-- **Weight-4 CM `HeckeBaseOne` constructor** (`89b1 / 113a1 / 233a1`):
from the 4 weight-14 CM evaluations `(f₀, g₀, φ₀, h₀)` at `τ₁`, produces `HeckeBaseOne D fr K hK`
with ZERO `t_N` or `η(τ₁)` evaluations! -/
def heckeBaseOne_of_wt4_cm_eval
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : DenomBridge N W) {ε : ℤ} (fr : D.base.FrickeRelation ε)
    (F G : ModularForm (Γ0N N) 4) (φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 10)
    (hd_eq : ∀ τ : ℍ, D.d τ = F τ ^ 6 / etaSymFormN N hN2 τ ^ 2)
    (hA_eq : ∀ τ : ℍ, D.A τ = G τ * F τ ^ 11 / etaSymFormN N hN2 τ ^ 4)
    (U_dom : Set ℂ)
    (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hU_lift : ∀ z ∈ U_dom,
      D.d (ofComplex z) ≠ 0 ∧
      eichler D.base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler D.base.f (ofComplex z)) =
        2 * h (ofComplex z) / (F (ofComplex z) ^ 2 * φ (ofComplex z)) ∧
      F (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1)
    (H : HeegnerPrime K N) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (ιK : K →+* ℂ) (τ₀ τ₁ : ℍ) (γ₁ γ_N : SL(2, ℤ))
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    (πK : K) (hπ : denom γ₁ τ₀ = ιK πK * denom γ_N τ₀) (hπ_ne : πK ≠ 0)
    (j₀ : ℚ) (hj₀ : j τ₁ = (j₀ : ℂ)) (hj0_ne : j₀ ≠ 0) (hj1728_ne : j₀ ≠ 1728)
    (hlat_top : ((scaleGL N • τ₁).periodPair.lattice : Set ℂ) =
      ιK '' (Set.range (algebraMap (𝓞 K) K)))
    (hlat_bot : (((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) •
      τ₁.periodPair).lattice : Set ℂ) =
      ιK '' (algebraMap (𝓞 K) K '' (H.𝔫' : Set (𝓞 K))))
    (hconj_τ₁ : conjPointC W (D.base.param τ₁) = ε • D.base.param τ₁ + ratPointC W fr.T₀)
    (f₀ g₀ φ₀ h₀ : K) (hf₀_ne : f₀ ≠ 0) (hφ₀_ne : φ₀ ≠ 0)
    (hf₀ : F τ₁ = ιK f₀ * ModularForm.E₄ τ₁)
    (hg₀ : G τ₁ = ιK g₀ * ModularForm.E₄ τ₁)
    (hφ₀ : φ τ₁ * ModularForm.E₄ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁)
    (hh₀ : h τ₁ = ιK h₀ * (ModularForm.E₄ τ₁ * ModularForm.E₆ τ₁))
    (xK yK_coord : K) (hns : (W⁄K).toAffine.Nonsingular xK yK_coord)
    (hxK : xK * f₀ = g₀)
    (hyK : (2 * yK_coord + (W.a₁ : K) * xK + (W.a₃ : K)) * (f₀ ^ 2 * φ₀) = 2 * h₀) :
    HeckeBaseOne D fr K hK := by
  have hj0C : (j₀ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hj0_ne
  have hj1728C : (j₀ : ℂ) ≠ 1728 := by exact_mod_cast hj1728_ne
  have hE4_ne : ModularForm.E₄ τ₁ ≠ 0 := E4_ne_zero_of_j_eq hj₀ hj0C
  have hE6_ne : ModularForm.E₆ τ₁ ≠ 0 := E6_ne_zero_of_j_eq hj₀ hj1728C
  have hπC_ne : ιK πK ≠ 0 := (map_ne_zero ιK).mpr hπ_ne
  have hfC_ne : ιK f₀ ≠ 0 := (map_ne_zero ιK).mpr hf₀_ne
  have hφC_ne : ιK φ₀ ≠ 0 := (map_ne_zero ιK).mpr hφ₀_ne
  set d₀ : K := f₀ ^ 6 * (j₀ : K) ^ 2 * πK ^ 12
  have hd₀_ne : d₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hf₀_ne) (pow_ne_zero 2 (Rat.cast_ne_zero.mpr hj0_ne)))
      (pow_ne_zero 12 hπ_ne)
  have hd₀ : ιK d₀ = D.d τ₁ := by
    rw [hd_eq τ₁, d_weightFour_cm hN2 h1 hN hπ hπC_ne (by rw [hj₀]; exact hj0C) hE4_ne hf₀, hj₀]
    simp only [d₀, map_mul, map_pow, map_ratCast]
  have hd_ne : D.d τ₁ ≠ 0 := by rw [← hd₀]; exact (map_ne_zero ιK).mpr hd₀_ne
  have hF_ne : F τ₁ ≠ 0 := by rw [hf₀]; exact mul_ne_zero hfC_ne hE4_ne
  have hφ_ne : φ τ₁ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hφ₀
    exact mul_ne_zero hφC_ne hE6_ne hφ₀.symm
  have hx_eq : D.A τ₁ / D.d τ₁ ^ 2 = ιK xK := by
    have hE0_ne : etaSymFormN N hN2 τ₁ ≠ 0 := etaSymFormN_ne_zero N hN2 τ₁
    have hAD : D.A τ₁ / D.d τ₁ ^ 2 = G τ₁ / F τ₁ := by
      rw [hA_eq τ₁, hd_eq τ₁]; field_simp [hE0_ne, hF_ne]
    rw [hAD, hg₀, hf₀]
    have hxC : ιK xK * ιK f₀ = ιK g₀ := by rw [← map_mul, hxK]
    field_simp [hE4_ne, hfC_ne]
    linear_combination -hxC
  have hy_eq : D.C τ₁ / D.d τ₁ ^ 3 = ιK yK_coord := by
    have hbr := denomBridge_C_mul_F_sq_phi_eq D F φ h U_dom hU_closure hU_lift τ₁
    have hA_mul : D.A τ₁ = ιK xK * D.d τ₁ ^ 2 := by
      rw [← hx_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne)]
    have hbr2 : (2 * (D.C τ₁ / D.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (F τ₁ ^ 2 * φ τ₁) = 2 * h τ₁ := by
      have hd3 : D.d τ₁ ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne
      apply mul_right_cancel₀ hd3
      have h1' : (2 * (D.C τ₁ / D.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
          (F τ₁ ^ 2 * φ τ₁) * D.d τ₁ ^ 3 =
          (2 * D.C τ₁ + (W.a₁ : ℂ) * D.A τ₁ * D.d τ₁ + (W.a₃ : ℂ) * D.d τ₁ ^ 3) *
            (F τ₁ ^ 2 * φ τ₁) := by
        rw [hA_mul]; field_simp [hd_ne]
      rw [h1', hbr]
    have hF2φ : F τ₁ ^ 2 * φ τ₁ = ιK f₀ ^ 2 * ιK φ₀ * (ModularForm.E₄ τ₁ * ModularForm.E₆ τ₁) := by
      have hφ1 : φ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁ :=
        eq_div_of_mul_eq hE4_ne hφ₀
      rw [hf₀, hφ1]; field_simp [hE4_ne]
    rw [hF2φ, hh₀] at hbr2
    have hE46 : ModularForm.E₄ τ₁ * ModularForm.E₆ τ₁ ≠ 0 := mul_ne_zero hE4_ne hE6_ne
    have hbr3 : (2 * (D.C τ₁ / D.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (ιK f₀ ^ 2 * ιK φ₀) = 2 * ιK h₀ := by
      apply mul_right_cancel₀ hE46
      linear_combination hbr2
    have hyC : (2 * ιK yK_coord + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) * (ιK f₀ ^ 2 * ιK φ₀) =
        2 * ιK h₀ := by
      have hm := congrArg ιK hyK
      simp only [map_mul, map_add, map_pow, map_ofNat, map_ratCast] at hm
      exact hm
    have hff : ιK f₀ ^ 2 * ιK φ₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hfC_ne) hφC_ne
    have hsub : 2 * (D.C τ₁ / D.d τ₁ ^ 3 - ιK yK_coord) * (ιK f₀ ^ 2 * ιK φ₀) = 0 := by
      linear_combination hbr3 - hyC
    have h0 := (mul_eq_zero.mp hsub).resolve_right hff
    have h0' := (mul_eq_zero.mp h0).resolve_left two_ne_zero
    exact sub_eq_zero.mp h0'
  have hyK_C : mapPointKToC W K ιK (.some xK yK_coord hns) = D.base.param τ₁ := by
    obtain ⟨_, e1⟩ := mapPointKToC_some W K ιK hns
    obtain ⟨_, e2⟩ := D.param_eq_some τ₁ hd_ne
    rw [e1, e2, Affine.Point.some.injEq]
    exact ⟨hx_eq.symm, hy_eq.symm⟩
  exact HeckeBaseOne.ofDVal hK hdiscr hCl H hmul hne ιK τ₁ (.some xK yK_coord hns) hyK_C
    hlat_top hlat_bot hconj_τ₁ d₀ hd₀ hd₀_ne

/-- **Weight-2 CM `HeckeBaseOne` constructor** (`139a1 / 179a1`):
from the 4 weight-14 CM evaluations `(f₀, g₀, φ₀, h₀)` at `τ₁`, produces `HeckeBaseOne D fr K hK`
with ZERO `t_N` or `η(τ₁)` evaluations! -/
def heckeBaseOne_of_wt2_cm_eval
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : DenomBridge N W) {ε : ℤ} (fr : D.base.FrickeRelation ε)
    (F G φ : ModularForm (Γ0N N) 2) (h : ModularForm (Γ0N N) 6)
    (hd_eq : ∀ τ : ℍ, D.d τ = F τ ^ 12 / etaSymFormN N hN2 τ ^ 2)
    (hA_eq : ∀ τ : ℍ, D.A τ = G τ * F τ ^ 23 / etaSymFormN N hN2 τ ^ 4)
    (U_dom : Set ℂ)
    (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hU_lift : ∀ z ∈ U_dom,
      D.d (ofComplex z) ≠ 0 ∧
      eichler D.base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler D.base.f (ofComplex z)) =
        2 * h (ofComplex z) / (F (ofComplex z) ^ 2 * φ (ofComplex z)) ∧
      F (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1)
    (H : HeegnerPrime K N) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (ιK : K →+* ℂ) (τ₀ τ₁ : ℍ) (γ₁ γ_N : SL(2, ℤ))
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    (πK : K) (hπ : denom γ₁ τ₀ = ιK πK * denom γ_N τ₀) (hπ_ne : πK ≠ 0)
    (j₀ : ℚ) (hj₀ : j τ₁ = (j₀ : ℂ)) (hj0_ne : j₀ ≠ 0) (hj1728_ne : j₀ ≠ 1728)
    (hlat_top : ((scaleGL N • τ₁).periodPair.lattice : Set ℂ) =
      ιK '' (Set.range (algebraMap (𝓞 K) K)))
    (hlat_bot : (((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) •
      τ₁.periodPair).lattice : Set ℂ) =
      ιK '' (algebraMap (𝓞 K) K '' (H.𝔫' : Set (𝓞 K))))
    (hconj_τ₁ : conjPointC W (D.base.param τ₁) = ε • D.base.param τ₁ + ratPointC W fr.T₀)
    (f₀ g₀ φ₀ h₀ : K) (hf₀_ne : f₀ ≠ 0) (hφ₀_ne : φ₀ ≠ 0)
    (hf₀ : F τ₁ * ModularForm.E₄ τ₁ = ιK f₀ * ModularForm.E₆ τ₁)
    (hg₀ : G τ₁ * ModularForm.E₄ τ₁ = ιK g₀ * ModularForm.E₆ τ₁)
    (hφ₀ : φ τ₁ * ModularForm.E₄ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁)
    (hh₀ : h τ₁ = ιK h₀ * ModularForm.E₆ τ₁)
    (xK yK_coord : K) (hns : (W⁄K).toAffine.Nonsingular xK yK_coord)
    (hxK : xK * f₀ = g₀)
    (hyK : (2 * yK_coord + (W.a₁ : K) * xK + (W.a₃ : K)) * (f₀ ^ 2 * φ₀) * ((j₀ : K) - 1728) =
      2 * h₀ * (j₀ : K)) :
    HeckeBaseOne D fr K hK := by
  have hj0C : (j₀ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hj0_ne
  have hj1728C : (j₀ : ℂ) ≠ 1728 := by exact_mod_cast hj1728_ne
  have hj_subC : (j₀ : ℂ) - 1728 ≠ 0 := sub_ne_zero.mpr hj1728C
  have hj_subK : (j₀ : K) - 1728 ≠ 0 := by
    intro h0; apply hj1728_ne
    have : ((j₀ - 1728 : ℚ) : K) = 0 := by simpa using h0
    exact sub_eq_zero.mp (Rat.cast_eq_zero.mp this)
  have hE4_ne : ModularForm.E₄ τ₁ ≠ 0 := E4_ne_zero_of_j_eq hj₀ hj0C
  have hE6_ne : ModularForm.E₆ τ₁ ≠ 0 := E6_ne_zero_of_j_eq hj₀ hj1728C
  have hπC_ne : ιK πK ≠ 0 := (map_ne_zero ιK).mpr hπ_ne
  have hfC_ne : ιK f₀ ≠ 0 := (map_ne_zero ιK).mpr hf₀_ne
  have hφC_ne : ιK φ₀ ≠ 0 := (map_ne_zero ιK).mpr hφ₀_ne
  set d₀ : K := f₀ ^ 12 * ((j₀ : K) - 1728) ^ 6 / (j₀ : K) ^ 4 * πK ^ 12
  have hd₀_ne : d₀ ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 12 hf₀_ne) (pow_ne_zero 6 hj_subK))
      (pow_ne_zero 4 (Rat.cast_ne_zero.mpr hj0_ne))) (pow_ne_zero 12 hπ_ne)
  have hd₀ : ιK d₀ = D.d τ₁ := by
    rw [hd_eq τ₁, d_weightTwo_cm hN2 h1 hN hπ hπC_ne (by rw [hj₀]; exact hj0C) hE4_ne hf₀, hj₀]
    simp only [d₀, map_mul, map_div₀, map_pow, map_sub, map_ratCast, map_ofNat]
  have hd_ne : D.d τ₁ ≠ 0 := by rw [← hd₀]; exact (map_ne_zero ιK).mpr hd₀_ne
  have hF1 : F τ₁ = ιK f₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁ := eq_div_of_mul_eq hE4_ne hf₀
  have hG1 : G τ₁ = ιK g₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁ := eq_div_of_mul_eq hE4_ne hg₀
  have hφ1 : φ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁ := eq_div_of_mul_eq hE4_ne hφ₀
  have hF_ne : F τ₁ ≠ 0 := by rw [hF1]; exact div_ne_zero (mul_ne_zero hfC_ne hE6_ne) hE4_ne
  have hx_eq : D.A τ₁ / D.d τ₁ ^ 2 = ιK xK := by
    have hE0_ne : etaSymFormN N hN2 τ₁ ≠ 0 := etaSymFormN_ne_zero N hN2 τ₁
    have hAD : D.A τ₁ / D.d τ₁ ^ 2 = G τ₁ / F τ₁ := by
      rw [hA_eq τ₁, hd_eq τ₁]; field_simp [hE0_ne, hF_ne]
    rw [hAD, hG1, hF1]
    have hxC : ιK xK * ιK f₀ = ιK g₀ := by rw [← map_mul, hxK]
    field_simp [hE4_ne, hE6_ne, hfC_ne]
    linear_combination -hxC
  have hy_eq : D.C τ₁ / D.d τ₁ ^ 3 = ιK yK_coord := by
    have hbr := denomBridge_C_mul_F_sq_phi_eq D F φ h U_dom hU_closure hU_lift τ₁
    have hA_mul : D.A τ₁ = ιK xK * D.d τ₁ ^ 2 := by
      rw [← hx_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne)]
    have hbr2 : (2 * (D.C τ₁ / D.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (F τ₁ ^ 2 * φ τ₁) = 2 * h τ₁ := by
      have hd3 : D.d τ₁ ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne
      apply mul_right_cancel₀ hd3
      have h1' : (2 * (D.C τ₁ / D.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
          (F τ₁ ^ 2 * φ τ₁) * D.d τ₁ ^ 3 =
          (2 * D.C τ₁ + (W.a₁ : ℂ) * D.A τ₁ * D.d τ₁ + (W.a₃ : ℂ) * D.d τ₁ ^ 3) *
            (F τ₁ ^ 2 * φ τ₁) := by
        rw [hA_mul]; field_simp [hd_ne]
      rw [h1', hbr]
    have hE6_sq : ModularForm.E₆ τ₁ ^ 2 / ModularForm.E₄ τ₁ ^ 3 = ((j₀ : ℂ) - 1728) / (j₀ : ℂ) := by
      rw [E6_sq_div_E4_cube τ₁ hE4_ne, hj₀]
    have hF2φ : F τ₁ ^ 2 * φ τ₁ =
        (ιK f₀ ^ 2 * ιK φ₀) * (((j₀ : ℂ) - 1728) / (j₀ : ℂ)) * ModularForm.E₆ τ₁ := by
      rw [hF1, hφ1, ← hE6_sq]
      field_simp [hE4_ne]
    rw [hF2φ, hh₀] at hbr2
    have hbr3 : (2 * (D.C τ₁ / D.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (ιK f₀ ^ 2 * ιK φ₀) * ((j₀ : ℂ) - 1728) = 2 * ιK h₀ * (j₀ : ℂ) := by
      have h3 : (2 * (D.C τ₁ / D.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
          (ιK f₀ ^ 2 * ιK φ₀) * (((j₀ : ℂ) - 1728) / (j₀ : ℂ)) = 2 * ιK h₀ := by
        apply mul_right_cancel₀ hE6_ne
        linear_combination hbr2
      have h4 := congrArg (· * (j₀ : ℂ)) h3
      field_simp [hj0C] at h4 ⊢
      linear_combination h4
    have hyC : (2 * ιK yK_coord + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) * (ιK f₀ ^ 2 * ιK φ₀) *
        ((j₀ : ℂ) - 1728) = 2 * ιK h₀ * (j₀ : ℂ) := by
      have hm := congrArg ιK hyK
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_ratCast] at hm
      exact hm
    have hff : (ιK f₀ ^ 2 * ιK φ₀) * ((j₀ : ℂ) - 1728) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hfC_ne) hφC_ne) hj_subC
    have hsub : 2 * (D.C τ₁ / D.d τ₁ ^ 3 - ιK yK_coord) *
        ((ιK f₀ ^ 2 * ιK φ₀) * ((j₀ : ℂ) - 1728)) = 0 := by
      linear_combination hbr3 - hyC
    have h0 := (mul_eq_zero.mp hsub).resolve_right hff
    have h0' := (mul_eq_zero.mp h0).resolve_left two_ne_zero
    exact sub_eq_zero.mp h0'
  have hyK_C : mapPointKToC W K ιK (.some xK yK_coord hns) = D.base.param τ₁ := by
    obtain ⟨_, e1⟩ := mapPointKToC_some W K ιK hns
    obtain ⟨_, e2⟩ := D.param_eq_some τ₁ hd_ne
    rw [e1, e2, Affine.Point.some.injEq]
    exact ⟨hx_eq.symm, hy_eq.symm⟩
  exact HeckeBaseOne.ofDVal hK hdiscr hCl H hmul hne ιK τ₁ (.some xK yK_coord hns) hyK_C
    hlat_top hlat_bot hconj_τ₁ d₀ hd₀ hd₀_ne

/-! ## 4. Complex conjugation at `τ₁` via `γ_J ∈ Γ₀(N)` -/

/-- **Generic conjugation relation at `τ₁`**: if `γ_J ∈ Γ₀(N)` satisfies
`fricke N (γ_J • τ₁) = J • τ₁` and `D.d τ₁ ≠ 0`, then
`conjPointC W (D.base.param τ₁) = ε • D.base.param τ₁ + ratPointC W fr.T₀`. -/
theorem hconj_of_fricke_gammaJ
    {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : DenomBridge N W) {ε : ℤ} (fr : D.base.FrickeRelation ε)
    {τ₁ : ℍ} (hd : D.d τ₁ ≠ 0)
    (γJ : SL(2, ℤ)) (hγJ : γJ ∈ Gamma0 N)
    (hfrJ : fricke N (γJ • τ₁) = UpperHalfPlane.J • τ₁) :
    conjPointC W (D.base.param τ₁) = ε • D.base.param τ₁ + ratPointC W fr.T₀ := by
  rw [← D.param_J_smul_of_d_ne_zero hd, ← hfrJ]
  exact (fr.param_fricke (γJ • τ₁)).trans (by rw [D.base.param_smul γJ hγJ τ₁])

/-! ## 5. Generic split-prime `HeegnerPrime` constructors for `Kneg2` and `Kneg7` -/

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Index11.fact_neg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7

private theorem one_le_sq_of_ne_zero {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  rcases lt_or_gt_of_ne hx with h | h <;> nlinarith

/-- Principal integer `a + bω ∈ 𝓞 Kneg2`. -/
def intKneg2 (a b : ℤ) : 𝓞 Kneg2 := ⟨⟨(a : ℚ), (b : ℚ)⟩, isIntegral_mk_int_Kneg2 a b⟩

private theorem intKneg2_mul_conj {N : ℕ} {a b : ℤ} (hN : a ^ 2 + 2 * b ^ 2 = (N : ℤ)) :
    intKneg2 a b * intKneg2 a (-b) = (N : 𝓞 Kneg2) := by
  apply RingOfIntegers.ext
  change (⟨(a : ℚ), (b : ℚ)⟩ : Kneg2) * ⟨(a : ℚ), ((-b : ℤ) : ℚ)⟩ = (N : Kneg2)
  have hNK : (N : Kneg2) = ⟨(N : ℚ), 0⟩ := (map_natCast (algebraMap ℚ Kneg2) N).symm
  rw [hNK]
  ext
  · change (a : ℚ) * (a : ℚ) + (-2) * (b : ℚ) * ((-b : ℤ) : ℚ) = (N : ℚ)
    have hQ : ((a ^ 2 + 2 * b ^ 2 : ℤ) : ℚ) = (N : ℚ) := by exact_mod_cast hN
    push_cast at hQ ⊢; linarith
  · change (a : ℚ) * ((-b : ℤ) : ℚ) + (b : ℚ) * (a : ℚ) + 0 * (b : ℚ) * ((-b : ℤ) : ℚ) = 0
    push_cast; ring

private theorem absNorm_span_intKneg2_pair {N : ℕ} (hp : N.Prime) {a b : ℤ}
    (hN : a ^ 2 + 2 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) :
    Ideal.absNorm (Ideal.span {intKneg2 a b}) = N ∧
    Ideal.absNorm (Ideal.span {intKneg2 a (-b)}) = N := by
  have hmul : Ideal.span {intKneg2 a b} * Ideal.span {intKneg2 a (-b)} =
      Ideal.span {(N : 𝓞 Kneg2)} := by
    rw [Ideal.span_singleton_mul_span_singleton, intKneg2_mul_conj hN]
  have hprod : Ideal.absNorm (Ideal.span {intKneg2 a b}) *
      Ideal.absNorm (Ideal.span {intKneg2 a (-b)}) = N ^ 2 := by
    rw [← map_mul, hmul, Ideal.absNorm_span_singleton]
    have hcast : (N : 𝓞 Kneg2) = algebraMap ℤ (𝓞 Kneg2) (N : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis Kneg2),
      ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, finrank_Kneg2]
    simp [Int.natAbs_pow]
  have hne_one : ∀ s : ℤ, s ^ 2 = 1 → Ideal.absNorm (Ideal.span {intKneg2 a (s * b)}) ≠ 1 := by
    intro s hs h1
    have htop := Ideal.absNorm_eq_one_iff.mp h1
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 Kneg2, intKneg2 a (s * b) * c = 1 :=
      ⟨(u⁻¹ : (𝓞 Kneg2)ˣ), by rw [← hu, Units.mul_inv]⟩
    have hNs : a ^ 2 + 2 * (s * b) ^ 2 = (N : ℤ) := by
      have : (s * b) ^ 2 = b ^ 2 := by rw [mul_pow, hs, one_mul]
      linarith
    have hNc : (N : 𝓞 Kneg2) * c = intKneg2 a (-(s * b)) := by
      rw [← intKneg2_mul_conj hNs, mul_comm (intKneg2 a (s * b)), mul_assoc, hc, mul_one]
    obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg2 c
    have hK := congrArg (algebraMap (𝓞 Kneg2) Kneg2) hNc
    change (N : Kneg2) * (c : Kneg2) = (⟨(a : ℚ), ((-(s * b) : ℤ) : ℚ)⟩ : Kneg2) at hK
    rw [hmn] at hK
    have him := congrArg QuadraticAlgebra.im hK
    have hNK : (N : Kneg2) = ⟨(N : ℚ), 0⟩ := (map_natCast (algebraMap ℚ Kneg2) N).symm
    rw [hNK] at him
    change (N : ℚ) * (n : ℚ) + 0 * (m : ℚ) + 0 * 0 * (n : ℚ) = ((-(s * b) : ℤ) : ℚ) at him
    have hZ : (N : ℤ) * n = -(s * b) := by
      exact_mod_cast (by linarith : (N : ℚ) * (n : ℚ) = ((-(s * b) : ℤ) : ℚ))
    have hsb_ne : s * b ≠ 0 := mul_ne_zero (by nlinarith) hb
    have hn_ne : n ≠ 0 := by intro hn0; rw [hn0, mul_zero] at hZ; exact hsb_ne (by linarith)
    have hn2 : 1 ≤ n ^ 2 := one_le_sq_of_ne_zero hn_ne
    have hsq : (N : ℤ) ^ 2 ≤ (s * b) ^ 2 := by
      have : ((N : ℤ) * n) ^ 2 = (-(s * b)) ^ 2 := congrArg (· ^ 2) hZ
      nlinarith [sq_nonneg (N : ℤ)]
    have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hp.two_le
    nlinarith [sq_nonneg a]
  have hne1 : Ideal.absNorm (Ideal.span {intKneg2 a b}) ≠ 1 := by
    simpa using hne_one 1 (by norm_num)
  have hne1' : Ideal.absNorm (Ideal.span {intKneg2 a (-b)}) ≠ 1 := by
    simpa using hne_one (-1) (by norm_num)
  have hdvd : Ideal.absNorm (Ideal.span {intKneg2 a b}) ∣ N ^ 2 := ⟨_, hprod.symm⟩
  rw [Nat.dvd_prime_pow hp] at hdvd
  obtain ⟨k, hk2, hk⟩ := hdvd
  have hk1 : k = 1 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact absurd (by simpa using hk) hne1
    · rfl
    · rw [hk] at hprod
      have hN2pos : 0 < N ^ 2 := pow_pos hp.pos 2
      have : Ideal.absNorm (Ideal.span {intKneg2 a (-b)}) = 1 := by nlinarith
      exact absurd this hne1'
  subst hk1
  have ha : Ideal.absNorm (Ideal.span {intKneg2 a b}) = N := by simpa using hk
  refine ⟨ha, ?_⟩
  rw [ha] at hprod
  have hNpos : 0 < N := hp.pos
  nlinarith

/-- **Generic split-prime `HeegnerPrime Kneg2 N`** for any prime `N = a² + 2b²` with `b ≠ 0`:
`𝔫 = (a + bω)`, `𝔫' = (a − bω)`. -/
def heegnerPrime_Kneg2_of_split {N : ℕ} (hp : N.Prime) (a b : ℤ)
    (hN : a ^ 2 + 2 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) : HeegnerPrime Kneg2 N where
  𝔫 := Ideal.span {intKneg2 a b}
  𝔫' := Ideal.span {intKneg2 a (-b)}
  absNorm_𝔫 := (absNorm_span_intKneg2_pair hp hN hb).1
  absNorm_𝔫' := (absNorm_span_intKneg2_pair hp hN hb).2

theorem heegnerPrime_Kneg2_mul {N : ℕ} (hp : N.Prime) (a b : ℤ)
    (hN : a ^ 2 + 2 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) :
    (heegnerPrime_Kneg2_of_split hp a b hN hb).𝔫 *
      (heegnerPrime_Kneg2_of_split hp a b hN hb).𝔫' = Ideal.span {(N : 𝓞 Kneg2)} := by
  simp only [heegnerPrime_Kneg2_of_split, Ideal.span_singleton_mul_span_singleton,
    intKneg2_mul_conj hN]

theorem heegnerPrime_Kneg2_ne {N : ℕ} (hp : N.Prime) (hN2 : N ≠ 2) (a b : ℤ)
    (hN : a ^ 2 + 2 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) :
    (heegnerPrime_Kneg2_of_split hp a b hN hb).𝔫 ≠
      (heegnerPrime_Kneg2_of_split hp a b hN hb).𝔫' := by
  intro heq
  have hmem : intKneg2 a (-b) ∈ Ideal.span {intKneg2 a b} := by
    rw [show Ideal.span {intKneg2 a b} = (heegnerPrime_Kneg2_of_split hp a b hN hb).𝔫 from rfl,
      heq]
    exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hNc : (N : 𝓞 Kneg2) * c = intKneg2 a (-b) * intKneg2 a (-b) := by
    calc (N : 𝓞 Kneg2) * c
        = intKneg2 a (-b) * (intKneg2 a b * c) := by
            rw [← mul_assoc, mul_comm (intKneg2 a (-b)), intKneg2_mul_conj hN]
      _ = intKneg2 a (-b) * intKneg2 a (-b) := by rw [← hc]
  obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg2 c
  have hK := congrArg (algebraMap (𝓞 Kneg2) Kneg2) hNc
  change (N : Kneg2) * (c : Kneg2) = (⟨(a : ℚ), ((-b : ℤ) : ℚ)⟩ : Kneg2) * ⟨(a : ℚ), ((-b : ℤ) : ℚ)⟩ at hK
  rw [hmn] at hK
  have him := congrArg QuadraticAlgebra.im hK
  have hNK : (N : Kneg2) = ⟨(N : ℚ), 0⟩ := (map_natCast (algebraMap ℚ Kneg2) N).symm
  rw [hNK] at him
  change (N : ℚ) * (n : ℚ) + 0 * (m : ℚ) + 0 * 0 * (n : ℚ) =
    (a : ℚ) * ((-b : ℤ) : ℚ) + ((-b : ℤ) : ℚ) * (a : ℚ) + 0 * ((-b : ℤ) : ℚ) * ((-b : ℤ) : ℚ) at him
  have hZ : (N : ℤ) * n = -(2 * a * b) := by
    have hQ : ((N : ℤ) * n : ℚ) = ((-(2 * a * b) : ℤ) : ℚ) := by push_cast at him ⊢; linarith
    exact_mod_cast hQ
  have hdvd : (N : ℤ) ∣ 2 * a * b := ⟨-n, by linarith⟩
  have hpZ : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd_ab : (N : ℤ) ∣ a * b := by
    rcases hpZ.dvd_or_dvd (show (N : ℤ) ∣ 2 * (a * b) by simpa [mul_assoc] using hdvd) with h2 | hab
    · exfalso
      have h2' : N ∣ 2 := Int.ofNat_dvd.mp h2
      have hle : N ≤ 2 := Nat.le_of_dvd (by norm_num) h2'
      have := hp.two_le
      omega
    · exact hab
  have hN2' : (3 : ℤ) ≤ (N : ℤ) := by have := hp.two_le; omega
  rcases hpZ.dvd_or_dvd hdvd_ab with ha | hb_dvd
  · obtain ⟨k, rfl⟩ := ha
    have hk0 : k = 0 := by
      by_contra hk
      have h1 : 1 ≤ k ^ 2 := one_le_sq_of_ne_zero hk
      nlinarith [sq_nonneg b, sq_nonneg (N : ℤ)]
    subst hk0
    have h2N : 2 * b ^ 2 = (N : ℤ) := by linarith
    have h2dvd : 2 ∣ N := Int.ofNat_dvd.mp ⟨b ^ 2, by push_cast; linarith⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
    exact hN2 this.symm
  · obtain ⟨k, rfl⟩ := hb_dvd
    have hk0 : k = 0 := by
      by_contra hk
      have h1 : 1 ≤ k ^ 2 := one_le_sq_of_ne_zero hk
      nlinarith [sq_nonneg a, sq_nonneg (N : ℤ)]
    subst hk0; exact hb (by simp)

/-- Principal integer `a + bω ∈ 𝓞 Kneg7` (where `ω = (1 + √−7)/2`). -/
def intKneg7 (a b : ℤ) : 𝓞 Kneg7 := ⟨⟨(a : ℚ), (b : ℚ)⟩, isIntegral_mk_int_Kneg7 a b⟩

private theorem intKneg7_mul_conj {N : ℕ} {a b : ℤ} (hN : a ^ 2 + a * b + 2 * b ^ 2 = (N : ℤ)) :
    intKneg7 a b * intKneg7 (a + b) (-b) = (N : 𝓞 Kneg7) := by
  apply RingOfIntegers.ext
  change (⟨(a : ℚ), (b : ℚ)⟩ : Kneg7) * ⟨((a + b : ℤ) : ℚ), ((-b : ℤ) : ℚ)⟩ = (N : Kneg7)
  have hNK : (N : Kneg7) = ⟨(N : ℚ), 0⟩ := (map_natCast (algebraMap ℚ Kneg7) N).symm
  rw [hNK]
  ext
  · change (a : ℚ) * ((a + b : ℤ) : ℚ) + (-2) * (b : ℚ) * ((-b : ℤ) : ℚ) = (N : ℚ)
    have hQ : ((a ^ 2 + a * b + 2 * b ^ 2 : ℤ) : ℚ) = (N : ℚ) := by exact_mod_cast hN
    push_cast at hQ ⊢; linarith
  · change (a : ℚ) * ((-b : ℤ) : ℚ) + (b : ℚ) * ((a + b : ℤ) : ℚ) +
      1 * (b : ℚ) * ((-b : ℤ) : ℚ) = 0
    push_cast; ring

private theorem absNorm_span_intKneg7_pair {N : ℕ} (hp : N.Prime) {a b : ℤ}
    (hN : a ^ 2 + a * b + 2 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) :
    Ideal.absNorm (Ideal.span {intKneg7 a b}) = N ∧
    Ideal.absNorm (Ideal.span {intKneg7 (a + b) (-b)}) = N := by
  have hmul : Ideal.span {intKneg7 a b} * Ideal.span {intKneg7 (a + b) (-b)} =
      Ideal.span {(N : 𝓞 Kneg7)} := by
    rw [Ideal.span_singleton_mul_span_singleton, intKneg7_mul_conj hN]
  have hprod : Ideal.absNorm (Ideal.span {intKneg7 a b}) *
      Ideal.absNorm (Ideal.span {intKneg7 (a + b) (-b)}) = N ^ 2 := by
    rw [← map_mul, hmul, Ideal.absNorm_span_singleton]
    have hcast : (N : 𝓞 Kneg7) = algebraMap ℤ (𝓞 Kneg7) (N : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis Kneg7),
      ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, finrank_Kneg7]
    simp [Int.natAbs_pow]
  have hne_one : ∀ a' b' : ℤ, a' ^ 2 + a' * b' + 2 * b' ^ 2 = (N : ℤ) → b' ≠ 0 →
      Ideal.absNorm (Ideal.span {intKneg7 a' b'}) ≠ 1 := by
    intro a' b' hN' hb' h1
    have htop := Ideal.absNorm_eq_one_iff.mp h1
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 Kneg7, intKneg7 a' b' * c = 1 :=
      ⟨(u⁻¹ : (𝓞 Kneg7)ˣ), by rw [← hu, Units.mul_inv]⟩
    have hNc : (N : 𝓞 Kneg7) * c = intKneg7 (a' + b') (-b') := by
      rw [← intKneg7_mul_conj hN', mul_comm (intKneg7 a' b'), mul_assoc, hc, mul_one]
    obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg7 c
    have hK := congrArg (algebraMap (𝓞 Kneg7) Kneg7) hNc
    change (N : Kneg7) * (c : Kneg7) = (⟨((a' + b' : ℤ) : ℚ), ((-b' : ℤ) : ℚ)⟩ : Kneg7) at hK
    rw [hmn] at hK
    have him := congrArg QuadraticAlgebra.im hK
    have hNK : (N : Kneg7) = ⟨(N : ℚ), 0⟩ := (map_natCast (algebraMap ℚ Kneg7) N).symm
    rw [hNK] at him
    change (N : ℚ) * (n : ℚ) + 0 * (m : ℚ) + 1 * 0 * (n : ℚ) = ((-b' : ℤ) : ℚ) at him
    have hZ : (N : ℤ) * n = -b' := by
      exact_mod_cast (by linarith : (N : ℚ) * (n : ℚ) = ((-b' : ℤ) : ℚ))
    have hn_ne : n ≠ 0 := by intro hn0; rw [hn0, mul_zero] at hZ; exact hb' (by linarith)
    have hn2 : 1 ≤ n ^ 2 := one_le_sq_of_ne_zero hn_ne
    have hsq : (N : ℤ) ^ 2 ≤ b' ^ 2 := by
      have : ((N : ℤ) * n) ^ 2 = (-b') ^ 2 := congrArg (· ^ 2) hZ
      nlinarith [sq_nonneg (N : ℤ)]
    have h4N : 4 * (N : ℤ) = (2 * a' + b') ^ 2 + 7 * b' ^ 2 := by linarith
    have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hp.two_le
    nlinarith [sq_nonneg (2 * a' + b')]
  have hne1 : Ideal.absNorm (Ideal.span {intKneg7 a b}) ≠ 1 := hne_one a b hN hb
  have hne1' : Ideal.absNorm (Ideal.span {intKneg7 (a + b) (-b)}) ≠ 1 :=
    hne_one (a + b) (-b) (by linarith) (neg_ne_zero.mpr hb)
  have hdvd : Ideal.absNorm (Ideal.span {intKneg7 a b}) ∣ N ^ 2 := ⟨_, hprod.symm⟩
  rw [Nat.dvd_prime_pow hp] at hdvd
  obtain ⟨k, hk2, hk⟩ := hdvd
  have hk1 : k = 1 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact absurd (by simpa using hk) hne1
    · rfl
    · rw [hk] at hprod
      have hN2pos : 0 < N ^ 2 := pow_pos hp.pos 2
      have : Ideal.absNorm (Ideal.span {intKneg7 (a + b) (-b)}) = 1 := by nlinarith
      exact absurd this hne1'
  subst hk1
  have ha : Ideal.absNorm (Ideal.span {intKneg7 a b}) = N := by simpa using hk
  refine ⟨ha, ?_⟩
  rw [ha] at hprod
  have hNpos : 0 < N := hp.pos
  nlinarith

/-- **Generic split-prime `HeegnerPrime Kneg7 N`** for any prime `N = a² + ab + 2b²` with `b ≠ 0`:
`𝔫 = (a + bω)`, `𝔫' = ((a + b) − bω)`. -/
def heegnerPrime_Kneg7_of_split {N : ℕ} (hp : N.Prime) (a b : ℤ)
    (hN : a ^ 2 + a * b + 2 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) : HeegnerPrime Kneg7 N where
  𝔫 := Ideal.span {intKneg7 a b}
  𝔫' := Ideal.span {intKneg7 (a + b) (-b)}
  absNorm_𝔫 := (absNorm_span_intKneg7_pair hp hN hb).1
  absNorm_𝔫' := (absNorm_span_intKneg7_pair hp hN hb).2

theorem heegnerPrime_Kneg7_mul {N : ℕ} (hp : N.Prime) (a b : ℤ)
    (hN : a ^ 2 + a * b + 2 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) :
    (heegnerPrime_Kneg7_of_split hp a b hN hb).𝔫 *
      (heegnerPrime_Kneg7_of_split hp a b hN hb).𝔫' = Ideal.span {(N : 𝓞 Kneg7)} := by
  simp only [heegnerPrime_Kneg7_of_split, Ideal.span_singleton_mul_span_singleton,
    intKneg7_mul_conj hN]

theorem heegnerPrime_Kneg7_ne {N : ℕ} (hp : N.Prime) (hN7 : N ≠ 7) (a b : ℤ)
    (hN : a ^ 2 + a * b + 2 * b ^ 2 = (N : ℤ)) (hb : b ≠ 0) :
    (heegnerPrime_Kneg7_of_split hp a b hN hb).𝔫 ≠
      (heegnerPrime_Kneg7_of_split hp a b hN hb).𝔫' := by
  intro heq
  have hmem : intKneg7 (a + b) (-b) ∈ Ideal.span {intKneg7 a b} := by
    rw [show Ideal.span {intKneg7 a b} = (heegnerPrime_Kneg7_of_split hp a b hN hb).𝔫 from rfl,
      heq]
    exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hNc : (N : 𝓞 Kneg7) * c = intKneg7 (a + b) (-b) * intKneg7 (a + b) (-b) := by
    calc (N : 𝓞 Kneg7) * c
        = intKneg7 (a + b) (-b) * (intKneg7 a b * c) := by
            rw [← mul_assoc, mul_comm (intKneg7 (a + b) (-b)), intKneg7_mul_conj hN]
      _ = intKneg7 (a + b) (-b) * intKneg7 (a + b) (-b) := by rw [← hc]
  obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg7 c
  have hK := congrArg (algebraMap (𝓞 Kneg7) Kneg7) hNc
  change (N : Kneg7) * (c : Kneg7) =
    (⟨((a + b : ℤ) : ℚ), ((-b : ℤ) : ℚ)⟩ : Kneg7) * ⟨((a + b : ℤ) : ℚ), ((-b : ℤ) : ℚ)⟩ at hK
  rw [hmn] at hK
  have him := congrArg QuadraticAlgebra.im hK
  have hNK : (N : Kneg7) = ⟨(N : ℚ), 0⟩ := (map_natCast (algebraMap ℚ Kneg7) N).symm
  rw [hNK] at him
  change (N : ℚ) * (n : ℚ) + 0 * (m : ℚ) + 1 * 0 * (n : ℚ) =
    ((a + b : ℤ) : ℚ) * ((-b : ℤ) : ℚ) + ((-b : ℤ) : ℚ) * ((a + b : ℤ) : ℚ) +
      1 * ((-b : ℤ) : ℚ) * ((-b : ℤ) : ℚ) at him
  have hZ : (N : ℤ) * n = -((2 * a + b) * b) := by
    have hQ : ((N : ℤ) * n : ℚ) = ((-((2 * a + b) * b) : ℤ) : ℚ) := by push_cast at him ⊢; linarith
    exact_mod_cast hQ
  have hdvd : (N : ℤ) ∣ (2 * a + b) * b := ⟨-n, by linarith⟩
  have hpZ : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h4N : 4 * (N : ℤ) = (2 * a + b) ^ 2 + 7 * b ^ 2 := by linarith
  have hb2 : 1 ≤ b ^ 2 := one_le_sq_of_ne_zero hb
  rcases hpZ.dvd_or_dvd hdvd with h2ab | hb_dvd
  · obtain ⟨k, hk⟩ := h2ab
    have hk0 : k = 0 := by
      by_contra hk_ne
      have h1 : 1 ≤ k ^ 2 := one_le_sq_of_ne_zero hk_ne
      rw [hk] at h4N
      nlinarith [sq_nonneg ((N : ℤ) - 2), sq_nonneg (N : ℤ)]
    rw [hk0, mul_zero] at hk
    rw [hk] at h4N
    have h7dvd : (7 : ℤ) ∣ 4 * (N : ℤ) := ⟨b ^ 2, by linarith⟩
    have h7N : 7 ∣ N := by
      have hp7 : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
      rcases hp7.dvd_or_dvd h7dvd with h4 | hN'
      · exfalso; obtain ⟨m, hm⟩ := h4; omega
      · exact Int.ofNat_dvd.mp hN'
    exact hN7 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h7N).symm
  · obtain ⟨k, hk⟩ := hb_dvd
    have hk0 : k = 0 := by
      by_contra hk_ne
      have h1 : 1 ≤ k ^ 2 := one_le_sq_of_ne_zero hk_ne
      have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hp.two_le
      rw [hk] at h4N
      nlinarith [sq_nonneg (2 * a + (N : ℤ) * k), sq_nonneg (N : ℤ)]
    rw [hk0, mul_zero] at hk
    exact hb hk

end TauTrack.HeegnerDenom.CmIdealFourteen
