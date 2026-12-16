/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.BSDLadder.EichlerShimura37
import TauTrack.Heegner.Level37
import TauTrack.PeriodBridge.Basic
import TauTrack.HeegnerBridge.SystemConj
import TauTrack.Szpiro.CurveLift
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic `ModularBridge 37 E37aQ`, Fricke relation (`ε = +1`), and `PeriodBridge` for `37a1`

Constructs the complete holomorphic modular parametrization of `E37aQ = 37a1 = [0, 0, 1, -1, 0]`
(`Δ = 37`):

* `x37Ext`, `y37Ext : ℍ → ℂ`: holomorphic extensions of `X37 = g4F / phiF²` and
  `Y37 = hF / phiF⁴ − 1/2` (`Heegner/Level37.lean`) across the isolated zeros of `phiF` on `ℍ`.
  The already-proved weight-20 eta identity `r1` gives the monic cubic `cC (X37 τ) (sig37 τ) = 0`
  (`Level37.relations`), showing `X37` is locally bounded near every zero of `phiF`; Riemann's
  removable singularity theorem extends `X37` holomorphically to all of `ℍ`, and
  `y37Ext = 6 − 5 x37Ext − sig37` extends `Y37` automatically.
* `eich_notMem_lattice_37a`: `eichler cusp37a τ ∉ Λ_{37a1}` for every `τ ∈ ℍ`, with
  `℘(eichler cusp37a τ) = x37Ext τ` and `℘'(eichler cusp37a τ) = 2 y37Ext τ + 1`, proved via
  `CurveLift.exists_lift` on `{Im τ > R}` and a clopen argument on `ℍ` using
  `CurveLift.tendsto_weierstrassP_cobounded` and continuity of `x37Ext`.
* `eichler_fricke_cusp37a`: `eichler cusp37a (fricke 37 τ) = eichler cusp37a τ` (from
  `slash_fricke_newform37` and the fixed point `i/√37`), immediately giving
  `x37Ext (fricke 37 τ) = x37Ext τ` and `y37Ext (fricke 37 τ) = y37Ext τ`.
* `bridge37a : ModularBridge 37 E37aQ`, `fricke37a : bridge37a.FrickeRelation 1` (`T₀ = 0`),
  `periodBridge37a : PeriodBridge 37 E37aQ`, and `heckeTCuspNat_cusp37a`.
-/

open UpperHalfPlane hiding I periodPair
open Complex Real Set Filter Topology Matrix PowerSeries ModularForm WeierstrassCurve
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open TauTrack TauTrack.S52 TauTrack.BSDLadder TauTrack.BSDLadder.X0ThirtySeven
open TauTrack.BSDLadder.Newform37 TauTrack.BSDLadder.EichlerShimura37
open TauTrack.Heegner.Level37 TauTrack.HeegnerBridge
open TauTrack.HeegnerBridge.Instances hiding phiF
open TauTrack.PeriodBridge TauTrack.EichlerFricke TauTrack.Szpiro
open scoped MatrixGroups Manifold PeriodPair LaurentSeries

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.KolyvaginDeep

/-- Rational Weierstrass model `37a1 : y² + y = x³ − x` (`[0, 0, 1, -1, 0]`, `Δ = 37`). -/
abbrev E37aQ : WeierstrassCurve ℚ := TauTrack.S51.E37Q

/-- Exact `a`-invariants of `E37aQ = 37a1`: `[0, 0, 1, -1, 0]`, verified by `rfl`. -/
theorem E37aQ_invariants :
    (E37aQ.a₁, E37aQ.a₂, E37aQ.a₃, E37aQ.a₄, E37aQ.a₆) = (0, 0, 1, -1, 0) := rfl

instance fact_prime_37 : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem E37aQ_coeffs_C :
    (E37aQ.baseChange ℂ).a₁ = 0 ∧ (E37aQ.baseChange ℂ).a₂ = 0 ∧ (E37aQ.baseChange ℂ).a₃ = 1 ∧
      (E37aQ.baseChange ℂ).a₄ = -1 ∧ (E37aQ.baseChange ℂ).a₆ = 0 := by
  simp [E37aQ, TauTrack.S51.E37Q, TauCeti.WorkedExamples.curve37a1, WeierstrassCurve.baseChange]

private theorem E37aQ_b_coeffs :
    (E37aQ.b₂ : ℂ) = 0 ∧ (E37aQ.c₄ : ℂ) = 48 ∧ (E37aQ.c₆ : ℂ) = -216 := by
  simp [E37aQ, TauTrack.S51.E37Q, TauCeti.WorkedExamples.curve37a1, WeierstrassCurve.baseChange,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.c₄,
    WeierstrassCurve.c₆]
  norm_num

private theorem periodPair_E37aQ_g₂ : (periodPair E37aQ).g₂ = 4 := by
  rw [periodPair_g₂, E37aQ_b_coeffs.2.1]; norm_num

private theorem periodPair_E37aQ_g₃ : (periodPair E37aQ).g₃ = -1 := by
  rw [periodPair_g₃, E37aQ_b_coeffs.2.2]; norm_num

private theorem phiF_eq_two_mul_cusp37a (τ : ℍ) : phiF τ = 2 * cusp37a τ := by
  change (gramC.thetaForm - gramD.thetaForm) τ =
    2 * ((1 / 2 : ℂ) * (gramC.thetaForm τ - gramD.thetaForm τ))
  simp only [sub_apply]
  ring

/-! ### Section 1: Removable-singularity holomorphic extensions `x37Ext` and `y37Ext` -/

/-- `X37` extended across the isolated zeros of `phiF` by `limUnder`. -/
def x37Ext (τ : ℍ) : ℂ :=
  if phiF τ = 0 then limUnder (𝓝[≠] (τ : ℂ)) (X37 ∘ ofComplex) else X37 τ

/-- `Y37` extended holomorphically to all of `ℍ` via `r1`: `y = 6 − 5x − σ`. -/
def y37Ext (τ : ℍ) : ℂ := 6 - 5 * x37Ext τ - sig37 τ

theorem x37Ext_of_ne_zero {τ : ℍ} (h : phiF τ ≠ 0) : x37Ext τ = X37 τ := by
  simp [x37Ext, h]

theorem y37Ext_of_ne_zero {τ : ℍ} (h : phiF τ ≠ 0) : y37Ext τ = Y37 τ := by
  rw [y37Ext, x37Ext_of_ne_zero h, (relations τ h).1]

/-- Monic cubic satisfied by `X37 τ` over `ℂ[sig37 τ]` whenever `phiF τ ≠ 0`. -/
private theorem X37_cubic {τ : ℍ} (hφ : phiF τ ≠ 0) :
    X37 τ ^ 3 + (-25) * X37 τ ^ 2 + (64 - 10 * sig37 τ) * X37 τ +
      (-(sig37 τ ^ 2 - 13 * sig37 τ + 42)) = 0 := by
  have hc := (relations τ hφ).2.1
  unfold cC at hc
  linear_combination hc

/-- Elementary Cauchy root bound for a monic cubic `z³ + a z² + b z + c = 0`. -/
private theorem norm_le_of_cubic_zero {z a b c : ℂ} (h : z ^ 3 + a * z ^ 2 + b * z + c = 0) :
    ‖z‖ ≤ max 1 (‖a‖ + ‖b‖ + ‖c‖) := by
  by_cases hz : ‖z‖ ≤ 1
  · exact hz.trans (le_max_left _ _)
  · have h1lt : 1 < ‖z‖ := not_le.mp hz
    have heq : z ^ 3 = -(a * z ^ 2 + b * z + c) := by linear_combination h
    have hnorm : ‖z‖ ^ 3 ≤ ‖a‖ * ‖z‖ ^ 2 + ‖b‖ * ‖z‖ + ‖c‖ := by
      calc ‖z‖ ^ 3 = ‖z ^ 3‖ := (norm_pow z 3).symm
        _ = ‖-(a * z ^ 2 + b * z + c)‖ := congrArg norm heq
        _ = ‖a * z ^ 2 + b * z + c‖ := norm_neg _
        _ ≤ ‖a * z ^ 2 + b * z‖ + ‖c‖ := norm_add_le _ _
        _ ≤ (‖a * z ^ 2‖ + ‖b * z‖) + ‖c‖ := add_le_add_left (norm_add_le _ _) _
        _ = ‖a‖ * ‖z‖ ^ 2 + ‖b‖ * ‖z‖ + ‖c‖ := by rw [norm_mul, norm_pow, norm_mul]
    have hsq : 1 ≤ ‖z‖ ^ 2 := by nlinarith
    have hlin : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
    have hna : 0 ≤ ‖a‖ := norm_nonneg a
    have hnb : 0 ≤ ‖b‖ := norm_nonneg b
    have hnc : 0 ≤ ‖c‖ := norm_nonneg c
    have h2 : ‖z‖ ^ 2 * ‖z‖ ≤ ‖z‖ ^ 2 * (‖a‖ + ‖b‖ + ‖c‖) := by nlinarith
    exact (le_of_mul_le_mul_left h2 (by nlinarith : 0 < ‖z‖ ^ 2)).trans (le_max_right _ _)

private theorem isOpen_H_37a : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private theorem mdiff_sig37 : MDiff sig37 := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have h0 : DifferentiableAt ℂ (eta0F ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp eta0F.holo').differentiableAt (isOpen_H_37a.mem_nhds hz)
  have h1 : DifferentiableAt ℂ (eta1F ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp eta1F.holo').differentiableAt (isOpen_H_37a.mem_nhds hz)
  have h2 : DifferentiableAt ℂ (eta2F ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp eta2F.holo').differentiableAt (isOpen_H_37a.mem_nhds hz)
  have hne : (eta1F ∘ ofComplex) z ≠ 0 := etaForm_ne_zero 1 11 rfl (ofComplex z)
  exact ((h2.add (h0.const_mul 37)).div h1 hne).differentiableWithinAt

private theorem eventually_phiF_ofComplex_ne_zero {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    ∀ᶠ z in 𝓝[≠] z₀, 0 < z.im ∧ phiF (ofComplex z) ≠ 0 := by
  have han : AnalyticOnNhd ℂ (phiF ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp phiF.holo').analyticOnNhd isOpen_H_37a
  have hnot_zero : ¬ ((phiF ∘ ofComplex) =ᶠ[𝓝 z₀] 0) := by
    intro h0
    have hpre : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
    have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz₀ h0
    apply phiF_ne_zero_fun
    funext τ
    have h := heq τ.im_pos
    simpa [Function.comp_apply, ofComplex_apply] using h
  have hne : ∀ᶠ z in 𝓝[≠] z₀, phiF (ofComplex z) ≠ 0 :=
    (han z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_zero
  exact Filter.Eventually.and (nhdsWithin_le_nhds (isOpen_H_37a.mem_nhds hz₀)) hne

/-- **`x37Ext` is holomorphic (`MDiff`) on all of `ℍ`** by Riemann's removable singularity theorem. -/
theorem mdiff_x37Ext : MDiff x37Ext := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z₀ hz₀
  set τ₀ : ℍ := ⟨z₀, hz₀⟩
  have hdiff_at : ∀ z : ℂ, 0 < z.im → phiF (ofComplex z) ≠ 0 →
      DifferentiableAt ℂ (X37 ∘ ofComplex) z := fun z hz hne ↦ by
    have hg : DifferentiableAt ℂ (g4F ∘ ofComplex) z :=
      (UpperHalfPlane.mdifferentiable_iff.mp g4F.holo').differentiableAt (isOpen_H_37a.mem_nhds hz)
    have hφ : DifferentiableAt ℂ (phiF ∘ ofComplex) z :=
      (UpperHalfPlane.mdifferentiable_iff.mp phiF.holo').differentiableAt (isOpen_H_37a.mem_nhds hz)
    exact hg.div (hφ.pow 2) (pow_ne_zero 2 hne)
  by_cases hφ0 : phiF τ₀ = 0
  · have hev := eventually_phiF_ofComplex_ne_zero hz₀
    rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp isOpen_H_37a z₀ hz₀
    set r : ℝ := min (r₁ / 2) (r₂ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
    have hcb_sub_H : Metric.closedBall z₀ r ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦
      hr₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos)))
    have hball_ne : ∀ z ∈ Metric.ball z₀ r \ {z₀},
        0 < z.im ∧ phiF (ofComplex z) ≠ 0 := fun z hz ↦
      hr₁ (lt_trans (Metric.mem_ball.mp hz.1)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))) hz.2
    have hsig_cont : ContinuousOn (sig37 ∘ ofComplex) (Metric.closedBall z₀ r) :=
      (UpperHalfPlane.mdifferentiable_iff.mp mdiff_sig37).continuousOn.mono hcb_sub_H
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hsig_cont
    set B : ℝ := max 1 (25 + (64 + 10 * max M 0) + ((max M 0) ^ 2 + 13 * max M 0 + 42))
    have hbdd : BddAbove (norm ∘ (X37 ∘ ofComplex) '' (Metric.ball z₀ r \ {z₀})) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hle := norm_le_of_cubic_zero (X37_cubic (hball_ne z hz).2)
      have hsM : ‖sig37 (ofComplex z)‖ ≤ max M 0 :=
        (hM z (Metric.ball_subset_closedBall hz.1)).trans (le_max_left M 0)
      have hM0 : 0 ≤ max M 0 := le_max_right M 0
      have hb1 : ‖(-25 : ℂ)‖ = 25 := by norm_num
      have hb2 : ‖(64 : ℂ) - 10 * sig37 (ofComplex z)‖ ≤ 64 + 10 * max M 0 := by
        calc ‖(64 : ℂ) - 10 * sig37 (ofComplex z)‖
            ≤ ‖(64 : ℂ)‖ + ‖(10 : ℂ) * sig37 (ofComplex z)‖ := norm_sub_le _ _
          _ = 64 + 10 * ‖sig37 (ofComplex z)‖ := by simp
          _ ≤ 64 + 10 * max M 0 := by linarith
      have hb3 : ‖-(sig37 (ofComplex z) ^ 2 - 13 * sig37 (ofComplex z) + 42)‖ ≤
          (max M 0) ^ 2 + 13 * max M 0 + 42 := by
        rw [norm_neg]
        calc ‖sig37 (ofComplex z) ^ 2 - 13 * sig37 (ofComplex z) + 42‖
            ≤ ‖sig37 (ofComplex z) ^ 2 - 13 * sig37 (ofComplex z)‖ + ‖(42 : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖sig37 (ofComplex z) ^ 2‖ + ‖(13 : ℂ) * sig37 (ofComplex z)‖) + 42 := by
              gcongr; exact norm_sub_le _ _; norm_num
          _ = ‖sig37 (ofComplex z)‖ ^ 2 + 13 * ‖sig37 (ofComplex z)‖ + 42 := by simp
          _ ≤ (max M 0) ^ 2 + 13 * max M 0 + 42 := by nlinarith [norm_nonneg (sig37 (ofComplex z))]
      exact hle.trans (max_le_max_left 1 (by linarith))
    have hdiff_on : DifferentiableOn ℂ (X37 ∘ ofComplex) (Metric.ball z₀ r \ {z₀}) :=
      fun z hz ↦ (hdiff_at z (hball_ne z hz).1 (hball_ne z hz).2).differentiableWithinAt
    have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds z₀ hr_pos) hdiff_on hbdd
    have hagree : (x37Ext ∘ ofComplex) =ᶠ[𝓝 z₀]
        Function.update (X37 ∘ ofComplex) z₀ (limUnder (𝓝[≠] z₀) (X37 ∘ ofComplex)) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
      by_cases hzz : z = z₀
      · subst hzz
        have hφ' : phiF (ofComplex z) = 0 := by
          simpa [show ofComplex z = τ₀ from UpperHalfPlane.ext (coe_ofComplex_of_im_pos hz₀)]
            using hφ0
        simp only [Function.comp_apply, x37Ext, Function.update_self, hφ', ↓reduceIte,
          coe_ofComplex_of_im_pos hz₀]
      · have hne : phiF (ofComplex z) ≠ 0 := (hball_ne z ⟨hz, hzz⟩).2
        simp only [Function.comp_apply, x37Ext, Function.update_of_ne hzz, hne, ↓reduceIte]
    exact ((hupd.differentiableAt (Metric.ball_mem_nhds z₀ hr_pos)).congr_of_eventuallyEq
      hagree).differentiableWithinAt
  · have hφ_c : ContinuousAt (phiF ∘ ofComplex) z₀ :=
      ((UpperHalfPlane.mdifferentiable_iff.mp phiF.holo').differentiableAt
        (isOpen_H_37a.mem_nhds hz₀)).continuousAt
    have hφ_z₀ : phiF (ofComplex z₀) ≠ 0 := by
      simpa [show ofComplex z₀ = τ₀ from UpperHalfPlane.ext (coe_ofComplex_of_im_pos hz₀)] using hφ0
    have hne_ev : ∀ᶠ z in 𝓝 z₀, phiF (ofComplex z) ≠ 0 :=
      hφ_c.eventually (isOpen_ne.mem_nhds hφ_z₀)
    have hagree : (x37Ext ∘ ofComplex) =ᶠ[𝓝 z₀] (X37 ∘ ofComplex) := by
      filter_upwards [hne_ev] with z hz
      simp only [Function.comp_apply, x37Ext, hz, ↓reduceIte]
    exact ((hdiff_at z₀ hz₀ hφ_z₀).congr_of_eventuallyEq hagree).differentiableWithinAt

theorem mdiff_y37Ext : MDiff y37Ext :=
  (mdifferentiable_const.sub (mdifferentiable_const.mul mdiff_x37Ext)).sub mdiff_sig37

private theorem X37_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) (τ : ℍ) :
    X37 (γ • τ) = X37 τ := by
  have hg := SlashInvariantForm.slash_action_eqn_SL'' g4F hγ τ
  have hφ := SlashInvariantForm.slash_action_eqn_SL'' phiF hγ τ
  have hdn : denom γ τ ≠ 0 := denom_ne_zero γ τ
  rw [X37, X37, hg, hφ]
  have hpow : denom γ τ ^ (4 : ℤ) = (denom γ τ ^ (2 : ℤ)) ^ (2 : ℕ) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]; rfl
  rw [hpow, mul_pow]
  by_cases h0 : phiF τ = 0
  · simp [h0]
  · field_simp [h0, zpow_ne_zero 2 hdn]

private theorem sig37_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) (τ : ℍ) :
    sig37 (γ • τ) = sig37 τ := by
  have h0 := SlashInvariantForm.slash_action_eqn_SL'' eta0F hγ τ
  have h1 := SlashInvariantForm.slash_action_eqn_SL'' eta1F hγ τ
  have h2 := SlashInvariantForm.slash_action_eqn_SL'' eta2F hγ τ
  have hdn : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hne : eta1F τ ≠ 0 := etaForm_ne_zero 1 11 rfl τ
  rw [sig37, sig37, h0, h1, h2]
  field_simp [hne, zpow_ne_zero 12 hdn]

theorem inv_x37Ext {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) (τ : ℍ) :
    x37Ext (γ • τ) = x37Ext τ := by
  have hsmul_cont : Continuous (fun w : ℍ ↦ γ • w) := by
    rw [continuous_induced_rng]
    have h : (UpperHalfPlane.coe ∘ fun w : ℍ ↦ γ • w) =
        fun w : ℍ ↦ ((γ 0 0 : ℂ) * (w : ℂ) + (γ 0 1 : ℂ)) /
          ((γ 1 0 : ℂ) * (w : ℂ) + (γ 1 1 : ℂ)) := by
      funext w
      change ((γ • w : ℍ) : ℂ) = _
      rw [coe_specialLinearGroup_apply]
      simp
    have hcoe : Continuous (fun w : ℍ ↦ (w : ℂ)) := continuous_induced_dom
    rw [h]
    exact ((continuous_const.mul hcoe).add continuous_const).div
      ((continuous_const.mul hcoe).add continuous_const)
      fun w ↦ by simpa [ModularGroup.denom_apply] using denom_ne_zero γ w
  have hc1 : Continuous (fun w : ℍ ↦ x37Ext (γ • w)) := mdiff_x37Ext.continuous.comp hsmul_cont
  have hc2 : Continuous x37Ext := mdiff_x37Ext.continuous
  have hne_smul : ∀ w : ℍ, phiF w ≠ 0 → phiF (γ • w) ≠ 0 := fun w hw ↦ by
    rw [SlashInvariantForm.slash_action_eqn_SL'' phiF hγ w]
    exact mul_ne_zero (zpow_ne_zero 2 (denom_ne_zero γ w)) hw
  have hev : (fun w : ℍ ↦ x37Ext (γ • w)) =ᶠ[𝓝[≠] τ] x37Ext :=
    (eventually_phiF_ne_zero τ).mono fun w hw ↦ by
      dsimp only
      rw [x37Ext_of_ne_zero (hne_smul w hw), x37Ext_of_ne_zero hw, X37_smul hγ w]
  exact tendsto_nhds_unique
    ((hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

theorem inv_y37Ext {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) (τ : ℍ) :
    y37Ext (γ • τ) = y37Ext τ := by
  rw [y37Ext, y37Ext, inv_x37Ext hγ, sig37_smul hγ]

theorem equation_x37Ext_y37Ext (τ : ℍ) :
    (E37aQ⁄ℂ).toAffine.Equation (x37Ext τ) (y37Ext τ) := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := E37aQ_coeffs_C
  rw [Affine.equation_iff]
  simp only [a1, a2, a3, a4, a6, zero_mul, add_zero, one_mul, neg_one_mul]
  have hcont : Continuous (fun w : ℍ ↦ y37Ext w ^ 2 + y37Ext w - (x37Ext w ^ 3 - x37Ext w)) :=
    ((mdiff_y37Ext.continuous.pow 2).add mdiff_y37Ext.continuous).sub
      ((mdiff_x37Ext.continuous.pow 3).sub mdiff_x37Ext.continuous)
  have hev : (fun w : ℍ ↦ y37Ext w ^ 2 + y37Ext w - (x37Ext w ^ 3 - x37Ext w)) =ᶠ[𝓝[≠] τ]
      fun _ ↦ (0 : ℂ) :=
    (eventually_phiF_ne_zero τ).mono fun w hw ↦ by
      dsimp only
      rw [x37Ext_of_ne_zero hw, y37Ext_of_ne_zero hw]
      have hc := curve_apply w
      have hx : g4F w = X37 w * phiF w ^ 2 := by rw [X37]; field_simp [hw]
      have hy : hF w = (2 * Y37 w + 1) / 2 * phiF w ^ 4 := by rw [Y37]; field_simp [hw]; ring
      have h8 : phiF w ^ 8 * (Y37 w ^ 2 + Y37 w - (X37 w ^ 3 - X37 w)) = 0 := by
        rw [hx, hy] at hc
        linear_combination hc / 4
      exact (mul_eq_zero.mp h8).resolve_left (pow_ne_zero 8 hw)
  have h0 := tendsto_nhds_unique
    ((hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    tendsto_const_nhds
  linear_combination h0

/-! ### Section 2: `eichler cusp37a τ ∉ Λ_{37a1}` and uniformization `(x37Ext, y37Ext) = exp_W ∘ 𝓔` -/

private theorem coeff_lt_P2Z {j : ℕ} (hj : j < 2) : PowerSeries.coeff j P2Z = 0 := by
  interval_cases j <;> (rw [ag_p2 _ (by norm_num)]; decide)

private theorem coeff_two_P2Z : PowerSeries.coeff 2 P2Z = 4 := by
  rw [ag_p2 2 (by norm_num)]; decide

private theorem coeff_lt_P4Z {j : ℕ} (hj : j < 4) : PowerSeries.coeff j P4Z = 0 := by
  interval_cases j <;> (rw [ag_p4 _ (by norm_num)]; decide)

private theorem coeff_four_P4Z : PowerSeries.coeff 4 P4Z = 16 := by
  rw [ag_p4 4 (by norm_num)]; decide

private theorem eventually_im_gt_37a (R : ℝ) : ∀ᶠ τ : ℍ in atImInfty, R < τ.im :=
  Filter.eventually_comap.mpr ((Filter.eventually_gt_atTop R).mono fun _ hb _ ha ↦ ha ▸ hb)

private theorem tendsto_eichler_cusp37a : Tendsto (eichler cusp37a) atImInfty (𝓝 0) :=
  isZeroAtImInfty_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex cusp37a (one_mem_strictPeriods_Gamma0_map 37))
    (ModularFormClass.holo cusp37a) (ModularFormClass.bdd_at_infty cusp37a) 0

private theorem exists_im_phiF_ne_zero : ∃ R : ℝ, 0 < R ∧ ∀ τ : ℍ, R < τ.im → phiF τ ≠ 0 := by
  have han : AnalyticAt ℂ (cuspFunction 1 (⇑phiF)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero phiF one_pos
      (one_mem_strictPeriods_Gamma0_map 37)
  have hord : meromorphicOrderAt (cuspFunction 1 (⇑phiF)) 0 = (1 : ℤ) := by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion han.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han, ← qe_phi]
    exact orderTop_powerSeries_coe_eq (d := 1)
      (fun k hk ↦ by
        have : k = 0 := by omega
        subst this; simp [PowerSeries.coeff_map, coeff_zero_phi2])
      (by simp [PowerSeries.coeff_map, coeff_one_phi2])
  have hne : ∀ᶠ q : ℂ in 𝓝[≠] 0, cuspFunction 1 (⇑phiF) q ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero han.meromorphicAt).mp
      (by rw [hord]; exact WithTop.coe_ne_top)
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
       Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
  have hper : Function.Periodic ((⇑phiF) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex phiF (one_mem_strictPeriods_Gamma0_map 37)
  have hev : ∀ᶠ τ : ℍ in atImInfty, phiF τ ≠ 0 :=
    (hq.eventually hne).mono fun τ hτ ↦ by
      rwa [UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper] at hτ
  rw [atImInfty, Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  refine ⟨max R₀ 1, by positivity, fun τ hτ ↦ ?_⟩
  exact hR₀ τ.im (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hτ)) τ rfl

private theorem eich_lift_high_37a :
    ∃ R : ℝ, 0 < R ∧ ∀ τ : ℍ, R < τ.im →
      phiF τ ≠ 0 ∧ eichler cusp37a τ ∉ (periodPair E37aQ).lattice ∧
        ℘[periodPair E37aQ] (eichler cusp37a τ) = X37 τ ∧
        ℘'[periodPair E37aQ] (eichler cusp37a τ) = 2 * Y37 τ + 1 := by
  set Λ := periodPair E37aQ
  obtain ⟨R, hRpos, hRphi⟩ := exists_im_phiF_ne_zero
  set U : Set ℂ := {z : ℂ | R < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt R).isPreconnected
  have hUpos : ∀ z ∈ U, 0 < z.im := fun z hz ↦ lt_trans hRpos hz
  have hof : ∀ z ∈ U, ((ofComplex z : ℍ) : ℂ) = z := fun z hz ↦
    coe_ofComplex_of_im_pos (hUpos z hz)
  have hphi_ne : ∀ z ∈ U, phiF (ofComplex z) ≠ 0 := fun z hz ↦ by
    refine hRphi (ofComplex z) ?_
    change R < ((ofComplex z : ℍ) : ℂ).im
    rw [hof z hz]; exact hz
  let pFun : ℂ → ℂ := X37 ∘ ofComplex
  let qFun : ℂ → ℂ := fun z ↦ 2 * Y37 (ofComplex z) + 1
  let eFun : ℂ → ℂ := eichler cusp37a ∘ ofComplex
  have hUsub : U ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ hUpos z hz
  have hgD : DifferentiableOn ℂ (g4F ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp g4F.holo').mono hUsub
  have hhD : DifferentiableOn ℂ (hF ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp hF.holo').mono hUsub
  have hφD : DifferentiableOn ℂ (phiF ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp phiF.holo').mono hUsub
  have heD : DifferentiableOn ℂ eFun U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eichler cusp37a)).mono hUsub
  have hpD : DifferentiableOn ℂ pFun U :=
    hgD.div (hφD.pow 2) fun z hz ↦ pow_ne_zero 2 (hphi_ne z hz)
  have hqD : DifferentiableOn ℂ qFun U := by
    have heq : EqOn qFun (fun z ↦ 2 * hF (ofComplex z) / phiF (ofComplex z) ^ 4) U := fun z _ ↦ by
      simp only [qFun, Y37]; ring
    exact (((differentiableOn_const 2).mul hhD).div (hφD.pow 4)
      fun z hz ↦ pow_ne_zero 4 (hphi_ne z hz)).congr heq
  have hcurve : ∀ z ∈ U, qFun z ^ 2 = 4 * pFun z ^ 3 - Λ.g₂ * pFun z - Λ.g₃ := by
    intro z hz
    have hφ0 := hphi_ne z hz
    have hc := curve_apply (ofComplex z)
    rw [periodPair_E37aQ_g₂, periodPair_E37aQ_g₃]
    simp only [pFun, qFun, Function.comp_apply, X37, Y37]
    field_simp [hφ0]
    linear_combination hc
  have hder : ∀ z ∈ U, deriv pFun z = deriv eFun z * qFun z := by
    intro z hz
    have hτ : ((ofComplex z : ℍ) : ℂ) = z := hof z hz
    have hfg : HasDerivAt (g4F ∘ ofComplex)
        (2 * Real.pi * Complex.I * 𝒟 (⇑g4F) (ofComplex z)) z := by
      have hd := (hgD.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
      have he := deriv_comp_ofComplex_eq g4F (ofComplex z)
      rw [hτ] at he; rwa [he] at hd
    have hfφ : HasDerivAt (phiF ∘ ofComplex)
        (2 * Real.pi * Complex.I * 𝒟 (⇑phiF) (ofComplex z)) z := by
      have hd := (hφD.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
      have he := deriv_comp_ofComplex_eq phiF (ofComplex z)
      rw [hτ] at he; rwa [he] at hd
    have hfφ2 : HasDerivAt (fun w ↦ phiF (ofComplex w) ^ 2)
        (2 * phiF (ofComplex z) * (2 * Real.pi * Complex.I * 𝒟 (⇑phiF) (ofComplex z))) z :=
      ((hfφ.mul hfφ).congr_deriv (by dsimp only [Function.comp_apply]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp [sq])
    have hpd : HasDerivAt pFun
        ((2 * Real.pi * Complex.I * 𝒟 (⇑g4F) (ofComplex z) * phiF (ofComplex z) ^ 2 -
          g4F (ofComplex z) *
            (2 * phiF (ofComplex z) * (2 * Real.pi * Complex.I * 𝒟 (⇑phiF) (ofComplex z)))) /
          (phiF (ofComplex z) ^ 2) ^ 2) z :=
      hfg.div hfφ2 (pow_ne_zero 2 (hphi_ne z hz))
    have hed : deriv eFun z = 2 * Real.pi * Complex.I * cusp37a (ofComplex z) := by
      have he := deriv_comp_ofComplex_eq (eichler cusp37a) (ofComplex z)
      rw [hτ, D_eichler] at he; exact he
    have hh := hF_apply (ofComplex z)
    rw [hpd.deriv, hed, show cusp37a (ofComplex z) = phiF (ofComplex z) / 2 by
      rw [phiF_eq_two_mul_cusp37a]; ring]
    simp only [qFun, Y37]
    have hφ0 := hphi_ne z hz
    rw [hh]
    field_simp [hφ0]
    ring
  have he' : ∀ z ∈ U, deriv eFun z ≠ 0 := by
    intro z hz
    have he := deriv_comp_ofComplex_eq (eichler cusp37a) (ofComplex z)
    rw [hof z hz, D_eichler] at he
    rw [he]
    have hc0 : cusp37a (ofComplex z) ≠ 0 := fun h0 ↦
      hphi_ne z hz (by rw [phiF_eq_two_mul_cusp37a, h0, mul_zero])
    exact mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) hc0
  have hmer_x : MeromorphicAt (cuspFunction 1 (fun τ ↦ g4F τ / p2F τ)) 0 := by
    have han_g := ModularFormClass.analyticAt_cuspFunction_zero g4F one_pos
      (one_mem_strictPeriods_Gamma0_map 37)
    have han_p := ModularFormClass.analyticAt_cuspFunction_zero p2F one_pos
      (one_mem_strictPeriods_Gamma0_map 37)
    refine (han_g.meromorphicAt.div han_p.meromorphicAt).congr ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    change cuspFunction 1 (⇑g4F) q / cuspFunction 1 (⇑p2F) q = _
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq,
      UpperHalfPlane.cuspFunction_of_ne_zero hq]
  have hord_x : meromorphicOrderAt (cuspFunction 1 (fun τ ↦ g4F τ / p2F τ)) 0 = (-2 : ℤ) := by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmer_x]
    have han_g := ModularFormClass.analyticAt_cuspFunction_zero g4F one_pos
      (one_mem_strictPeriods_Gamma0_map 37)
    have han_p := ModularFormClass.analyticAt_cuspFunction_zero p2F one_pos
      (one_mem_strictPeriods_Gamma0_map 37)
    rw [show (fun τ ↦ g4F τ / p2F τ) = (⇑g4F) / (⇑p2F) from rfl,
      TauCeti.UpperHalfPlane.laurentQExpansion_div han_g.meromorphicAt han_p.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_g,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_p, ← qe_g4, ← qe_p2]
    set gC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) g4
    set pC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) P2Z
    have hord_g : (gC : LaurentSeries ℂ).orderTop = ((0 : ℤ) : WithTop ℤ) :=
      orderTop_powerSeries_coe_eq (d := 0) (fun k hk ↦ by omega) (by
        simp only [gC, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply, constantCoeff_g4]
        norm_num)
    have hord_p : (pC : LaurentSeries ℂ).orderTop = ((2 : ℤ) : WithTop ℤ) :=
      orderTop_powerSeries_coe_eq (d := 2)
        (fun k hk ↦ by simp [pC, PowerSeries.coeff_map, coeff_lt_P2Z hk])
        (by simp only [pC, PowerSeries.coeff_map, coeff_two_P2Z]; norm_num)
    have hpC_ne : (pC : LaurentSeries ℂ) ≠ 0 :=
      HahnSeries.orderTop_ne_top.mp (by rw [hord_p]; exact WithTop.coe_ne_top)
    have hord_mul := congrArg HahnSeries.orderTop (div_mul_cancel₀ (gC : LaurentSeries ℂ) hpC_ne)
    rw [HahnSeries.orderTop_mul, hord_p, hord_g] at hord_mul
    cases hq : ((gC : LaurentSeries ℂ) / (pC : LaurentSeries ℂ)).orderTop with
    | top => rw [hq] at hord_mul; simp at hord_mul
    | coe m =>
      rw [hq] at hord_mul
      have hm : m + 2 = 0 := WithTop.coe_inj.mp hord_mul
      exact congrArg (WithTop.some : ℤ → WithTop ℤ) (by omega)
  have hp_tendsto : Tendsto X37 atImInfty (Bornology.cobounded ℂ) := by
    have h1 := tendsto_cobounded_of_meromorphicOrderAt_neg (by rw [hord_x]; decide)
    have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
         Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
    have hper : Function.Periodic ((fun τ ↦ g4F τ / p2F τ) ∘ ofComplex) 1 := by
      have hpg := SlashInvariantFormClass.periodic_comp_ofComplex g4F
        (one_mem_strictPeriods_Gamma0_map 37)
      have hpp := SlashInvariantFormClass.periodic_comp_ofComplex p2F
        (one_mem_strictPeriods_Gamma0_map 37)
      intro z
      change g4F (ofComplex (z + 1)) / p2F (ofComplex (z + 1)) =
        g4F (ofComplex z) / p2F (ofComplex z)
      have hg1 : g4F (ofComplex (z + 1)) = g4F (ofComplex z) := by
        simpa [Complex.ofReal_one] using hpg z
      have hp1 : p2F (ofComplex (z + 1)) = p2F (ofComplex z) := by
        simpa [Complex.ofReal_one] using hpp z
      rw [hg1, hp1]
    have h2 : Tendsto (fun τ ↦ g4F τ / p2F τ) atImInfty (Bornology.cobounded ℂ) :=
      (h1.comp hq).congr fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper
    refine h2.congr fun τ ↦ ?_
    change g4F τ / (phiF τ * phiF τ) = g4F τ / phiF τ ^ 2
    rw [sq]
  obtain ⟨z₀, hz₀U, hq₀⟩ : ∃ z₀ ∈ U, qFun z₀ ≠ 0 := by
    have hcubic : Tendsto (fun w : ℂ ↦ ‖4 * w ^ 3 - Λ.g₂ * w - Λ.g₃‖) (Bornology.cobounded ℂ) atTop := by
      have hev : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, ‖w‖ ^ 3 ≤ ‖4 * w ^ 3 - Λ.g₂ * w - Λ.g₃‖ := by
        have hM : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, max 1 (‖Λ.g₂‖ + ‖Λ.g₃‖ + 1) ≤ ‖w‖ :=
          (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id).eventually_ge_atTop _
        filter_upwards [hM] with w hw
        have hw1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hw
        have hwM : ‖Λ.g₂‖ + ‖Λ.g₃‖ + 1 ≤ ‖w‖ := le_trans (le_max_right _ _) hw
        have htri1 := norm_sub_norm_le (4 * w ^ 3) (Λ.g₂ * w + Λ.g₃)
        have htri2 := norm_add_le (Λ.g₂ * w) Λ.g₃
        have h3 : ‖4 * w ^ 3 - (Λ.g₂ * w + Λ.g₃)‖ = ‖4 * w ^ 3 - Λ.g₂ * w - Λ.g₃‖ := by
          congr 1; ring
        rw [h3] at htri1
        simp only [norm_mul, norm_pow, Complex.norm_ofNat] at htri1 htri2
        have hsq : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith
        have hcb : ‖w‖ ^ 2 ≤ ‖w‖ ^ 3 := by nlinarith
        nlinarith [norm_nonneg Λ.g₂, norm_nonneg Λ.g₃]
      exact tendsto_atTop_mono' _ hev
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id))
    have hcomp := (hcubic.comp hp_tendsto).eventually_gt_atTop (0 : ℝ)
    obtain ⟨τ₀, hτ₀_pos, hτ₀_im⟩ := (hcomp.and (eventually_im_gt_37a R)).exists
    refine ⟨(τ₀ : ℂ), hτ₀_im, fun hq0 ↦ ?_⟩
    have hsq := hcurve (τ₀ : ℂ) hτ₀_im
    rw [hq0, zero_pow two_ne_zero] at hsq
    have hnorm0 : ‖4 * pFun (τ₀ : ℂ) ^ 3 - Λ.g₂ * pFun (τ₀ : ℂ) - Λ.g₃‖ = 0 := by
      rw [← hsq, _root_.norm_zero]
    have hp_eq : pFun (τ₀ : ℂ) = X37 τ₀ := by simp [pFun, ofComplex_apply]
    rw [hp_eq] at hnorm0
    dsimp only [Function.comp_apply] at hτ₀_pos
    linarith [hτ₀_pos]
  obtain ⟨c, hc⟩ := CurveLift.exists_lift Λ hUo hUc hpD heD hcurve hder he' hz₀U
    (hqD.differentiableAt (hUo.mem_nhds hz₀U)).continuousAt hq₀
  have hcΛ : c ∈ Λ.lattice := by
    by_contra hcn
    have h0 : Tendsto (fun τ : ℍ ↦ eichler cusp37a τ + c) atImInfty (𝓝 c) := by
      simpa using tendsto_eichler_cusp37a.add_const c
    have h1 := ((Λ.analyticOnNhd_weierstrassP c hcn).continuousAt.tendsto.comp h0).norm
    have hev : ∀ᶠ τ : ℍ in atImInfty, ‖℘[Λ] (eichler cusp37a τ + c)‖ = ‖X37 τ‖ := by
      filter_upwards [eventually_im_gt_37a R] with τ hτ
      have h := (hc (τ : ℂ) hτ).2.1
      simp only [eFun, pFun, Function.comp_apply, ofComplex_apply] at h
      rw [h]
    have h2 : Tendsto (fun τ : ℍ ↦ ‖X37 τ‖) atImInfty (𝓝 ‖℘[Λ] c‖) := h1.congr' hev
    exact not_tendsto_atTop_of_tendsto_nhds h2 (tendsto_norm_atTop_iff_cobounded.mpr hp_tendsto)
  refine ⟨R, hRpos, fun τ hτ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc (τ : ℂ) hτ
  simp only [eFun, pFun, qFun, Function.comp_apply, ofComplex_apply] at h1 h2 h3
  refine ⟨hRphi τ hτ, fun hmem ↦ h1 (add_mem hmem hcΛ), ?_, ?_⟩
  · exact (Λ.weierstrassP_add_coe (eichler cusp37a τ) ⟨c, hcΛ⟩).symm.trans h2
  · exact (Λ.derivWeierstrassP_add_coe (eichler cusp37a τ) ⟨c, hcΛ⟩).symm.trans h3

private theorem lift_extends_to_H (Λ : PeriodPair) (e px py : ℂ → ℂ)
    (he_an : AnalyticOnNhd ℂ e {z : ℂ | 0 < z.im})
    (hpx_an : AnalyticOnNhd ℂ px {z : ℂ | 0 < z.im})
    (hpy_an : AnalyticOnNhd ℂ py {z : ℂ | 0 < z.im})
    (R : ℝ) (hRpos : 0 < R)
    (hR : ∀ w : ℂ, R < w.im → e w ∉ Λ.lattice ∧ ℘[Λ] (e w) = px w ∧ ℘'[Λ] (e w) = py w)
    {z : ℂ} (hz : 0 < z.im) :
    e z ∉ Λ.lattice ∧ ℘[Λ] (e z) = px z ∧ ℘'[Λ] (e z) = py z := by
  let H : Set ℂ := {w : ℂ | 0 < w.im}
  have hHo : IsOpen H := isOpen_H_37a
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  let S : Set ℂ :=
    {w ∈ H | ∀ᶠ u in 𝓝 w, e u ∉ Λ.lattice ∧ ℘[Λ] (e u) = px u ∧ ℘'[Λ] (e u) = py u}
  have hS_sub : S ⊆ H := fun _ hw ↦ hw.1
  have hS_open : IsOpen S := by
    rw [isOpen_iff_eventually]
    intro w hw
    filter_upwards [hHo.mem_nhds hw.1, hw.2.eventually_nhds] with u huH hu
    exact ⟨huH, hu⟩
  have hS_ne : S.Nonempty := by
    let z₀ : ℂ := ((R + 1 : ℝ) : ℂ) * Complex.I
    have hz₀_im : R < z₀.im := by simp [z₀]
    refine ⟨z₀, lt_trans hRpos hz₀_im, ?_⟩
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀_im] with w hw
    exact hR w hw
  have hS_closed : closure S ∩ H ⊆ S := by
    intro z₀ ⟨hz₀_cl, hz₀_H⟩
    have hnot : e z₀ ∉ Λ.lattice := by
      intro hmem
      have : (𝓝[S] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₀_cl
      have he_tend : Tendsto e (𝓝[S] z₀) (𝓝[≠] (e z₀)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(he_an z₀ hz₀_H).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun w hw hEq ↦ ?_⟩
        exact hw.2.self_of_nhds.1 (hEq ▸ hmem)
      have hcob : Tendsto (fun w ↦ ℘[Λ] (e w)) (𝓝[S] z₀) (Bornology.cobounded ℂ) :=
        (CurveLift.tendsto_weierstrassP_cobounded Λ hmem).comp he_tend
      have hconv : Tendsto (fun w ↦ ℘[Λ] (e w)) (𝓝[S] z₀) (𝓝 (px z₀)) :=
        ((hpx_an z₀ hz₀_H).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (eventually_nhdsWithin_of_forall fun w hw ↦ hw.2.self_of_nhds.2.1.symm)
      exact not_tendsto_atTop_of_tendsto_nhds hconv.norm
        (tendsto_norm_atTop_iff_cobounded.mpr hcob)
    have he_not_ev : ∀ᶠ w in 𝓝 z₀, w ∈ H ∧ e w ∉ Λ.lattice :=
      Filter.Eventually.and (hHo.mem_nhds hz₀_H)
        ((he_an z₀ hz₀_H).continuousAt.eventually (Λ.isClosed_lattice.isOpen_compl.mem_nhds hnot))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp he_not_ev
    let B : Set ℂ := Metric.ball z₀ r
    have hB_pre : IsPreconnected B := (convex_ball z₀ r).isPreconnected
    have hB_sub : B ⊆ H := fun w hw ↦ (hr hw).1
    have hwp_an : AnalyticOnNhd ℂ (fun w ↦ ℘[Λ] (e w)) B := fun w hw ↦
      (Λ.analyticOnNhd_weierstrassP (e w) (hr hw).2).comp (he_an w (hB_sub hw))
    have hwp'_an : AnalyticOnNhd ℂ (fun w ↦ ℘'[Λ] (e w)) B := fun w hw ↦
      (Λ.analyticOnNhd_derivWeierstrassP (e w) (hr hw).2).comp (he_an w (hB_sub hw))
    obtain ⟨w₁, hw₁S, hw₁d⟩ := Metric.mem_closure_iff.mp hz₀_cl r hr_pos
    have hw₁B : w₁ ∈ B := by rwa [Metric.mem_ball, dist_comm]
    have hEq_p : EqOn (fun w ↦ ℘[Λ] (e w)) px B :=
      hwp_an.eqOn_of_preconnected_of_eventuallyEq (hpx_an.mono hB_sub) hB_pre hw₁B
        (hw₁S.2.mono fun _ hw ↦ hw.2.1)
    have hEq_q : EqOn (fun w ↦ ℘'[Λ] (e w)) py B :=
      hwp'_an.eqOn_of_preconnected_of_eventuallyEq (hpy_an.mono hB_sub) hB_pre hw₁B
        (hw₁S.2.mono fun _ hw ↦ hw.2.2)
    refine ⟨hz₀_H, ?_⟩
    filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with w hw
    exact ⟨(hr hw).2, hEq_p hw, hEq_q hw⟩
  have hS_eq : S = H := by
    have hne' : (H ∩ S).Nonempty := by
      obtain ⟨w, hwS⟩ := hS_ne
      exact ⟨w, hS_sub hwS, hwS⟩
    exact Set.Subset.antisymm hS_sub
      (hHc.subset_of_closure_inter_subset hS_open hne' hS_closed)
  have hz_mem : z ∈ S := hS_eq.symm ▸ hz
  exact hz_mem.2.self_of_nhds

/-- **`eichler cusp37a τ ∉ Λ_{37a1}` for EVERY `τ ∈ ℍ`**, with
`℘(eichler cusp37a τ) = x37Ext τ` and `℘'(eichler cusp37a τ) = 2 * y37Ext τ + 1`. -/
theorem eich_notMem_lattice_37a (τ : ℍ) :
    eichler cusp37a τ ∉ (periodPair E37aQ).lattice ∧
      ℘[periodPair E37aQ] (eichler cusp37a τ) = x37Ext τ ∧
      ℘'[periodPair E37aQ] (eichler cusp37a τ) = 2 * y37Ext τ + 1 := by
  obtain ⟨R, hRpos, hR⟩ := eich_lift_high_37a
  have he_an : AnalyticOnNhd ℂ (eichler cusp37a ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eichler cusp37a)).analyticOnNhd isOpen_H_37a
  have hpx_an : AnalyticOnNhd ℂ (x37Ext ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp mdiff_x37Ext).analyticOnNhd isOpen_H_37a
  have hpy_an : AnalyticOnNhd ℂ (fun z ↦ 2 * y37Ext (ofComplex z) + 1) {z : ℂ | 0 < z.im} :=
    (((differentiableOn_const 2).mul (UpperHalfPlane.mdifferentiable_iff.mp mdiff_y37Ext)).add
      (differentiableOn_const 1)).analyticOnNhd isOpen_H_37a
  have hhigh : ∀ w : ℂ, R < w.im →
      (eichler cusp37a ∘ ofComplex) w ∉ (periodPair E37aQ).lattice ∧
        ℘[periodPair E37aQ] ((eichler cusp37a ∘ ofComplex) w) = (x37Ext ∘ ofComplex) w ∧
        ℘'[periodPair E37aQ] ((eichler cusp37a ∘ ofComplex) w) =
          2 * y37Ext (ofComplex w) + 1 := fun w hw ↦ by
    have hw_im : R < (ofComplex w).im := by
      change R < ((ofComplex w : ℍ) : ℂ).im
      rw [coe_ofComplex_of_im_pos (lt_trans hRpos hw)]; exact hw
    obtain ⟨hφ, hnot, hp, hq⟩ := hR (ofComplex w) hw_im
    exact ⟨hnot, hp.trans (x37Ext_of_ne_zero hφ).symm, by
      dsimp only [Function.comp_apply]
      rw [hq, y37Ext_of_ne_zero hφ]⟩
  have hres := lift_extends_to_H (periodPair E37aQ) (eichler cusp37a ∘ ofComplex)
    (x37Ext ∘ ofComplex) (fun z ↦ 2 * y37Ext (ofComplex z) + 1)
    he_an hpx_an hpy_an R hRpos hhigh τ.im_pos
  simpa [Function.comp_apply, ofComplex_apply] using hres

/-! ### Section 3: Fricke invariance (`ε = +1`, `T₀ = O`), `ModularBridge 37 E37aQ`, and `PeriodBridge` -/

/-- **`eichler cusp37a (fricke 37 τ) = eichler cusp37a τ`**: `cusp37a ∣₂ W₃₇ = +cusp37a` forces
the constant difference to vanish at the fixed point `i/√37`. -/
theorem eichler_fricke_cusp37a (τ : ℍ) : eichler cusp37a (fricke 37 τ) = eichler cusp37a τ := by
  have hfe : FrickeEigen cusp37a 1 :=
    frickeEigen_of_slash cusp37a
      (by rw [one_smul]; exact TauTrack.BSDLadder.Rank37.slash_fricke_newform37)
  obtain ⟨κ, hκ⟩ := exists_eichler_fricke_sub_eq cusp37a hfe
  have h0 := hκ (GenusOneBSD.frickeFixedPoint 37)
  rw [GenusOneBSD.fricke_frickeFixedPoint, one_mul, sub_self] at h0
  linear_combination hκ τ - h0

theorem x37Ext_fricke (τ : ℍ) : x37Ext (fricke 37 τ) = x37Ext τ := by
  rw [← (eich_notMem_lattice_37a (fricke 37 τ)).2.1, eichler_fricke_cusp37a,
    (eich_notMem_lattice_37a τ).2.1]

theorem y37Ext_fricke (τ : ℍ) : y37Ext (fricke 37 τ) = y37Ext τ := by
  have h1 := (eich_notMem_lattice_37a (fricke 37 τ)).2.2
  have h2 := (eich_notMem_lattice_37a τ).2.2
  rw [eichler_fricke_cusp37a] at h1
  linear_combination (h2 - h1) / 2

private theorem mer_and_coeff_rat_of_div {k : ℤ} {num den : ModularForm Γ₃₇ k}
    {numZ denZ : ℤ⟦X⟧} (hnum : QE num numZ) (hden : QE den denZ)
    {F : ℍ → ℂ} (hF : F =ᶠ[atImInfty] (fun τ ↦ num τ / den τ)) :
    MeromorphicAt (cuspFunction 1 F) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 F ∈ coeffSeries ℚ := by
  have han_num : AnalyticAt ℂ (cuspFunction 1 (⇑num)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero num one_pos (one_mem_strictPeriods_Gamma0_map 37)
  have han_den : AnalyticAt ℂ (cuspFunction 1 (⇑den)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero den one_pos (one_mem_strictPeriods_Gamma0_map 37)
  have hcf_div : cuspFunction 1 (fun τ ↦ num τ / den τ) =ᶠ[𝓝[≠] 0]
      fun q ↦ cuspFunction 1 (⇑num) q / cuspFunction 1 (⇑den) q := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq,
      UpperHalfPlane.cuspFunction_of_ne_zero hq]
  have hcf_F : cuspFunction 1 F =ᶠ[𝓝[≠] 0] cuspFunction 1 (fun τ ↦ num τ / den τ) := by
    filter_upwards [self_mem_nhdsWithin,
      (UpperHalfPlane.tendsto_comap_im_ofComplex.comp
        (Function.Periodic.invQParam_tendsto one_pos)).eventually hF] with q hq hq'
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq]
    exact hq'
  have hmer : MeromorphicAt (cuspFunction 1 F) 0 :=
    (han_num.meromorphicAt.div han_den.meromorphicAt).congr (hcf_F.trans hcf_div).symm
  have hlq : TauCeti.UpperHalfPlane.laurentQExpansion 1 F =
      (PowerSeries.map (Int.castRingHom ℂ) numZ : LaurentSeries ℂ) /
        (PowerSeries.map (Int.castRingHom ℂ) denZ : LaurentSeries ℂ) := by
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_eventuallyEq one_pos hF,
      show (fun τ ↦ num τ / den τ) = (⇑num) / (⇑den) from rfl,
      TauCeti.UpperHalfPlane.laurentQExpansion_div han_num.meromorphicAt han_den.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_num,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_den, hnum, hden]
  let numQ : LaurentSeries ℚ := (PowerSeries.map (Int.castRingHom ℚ) numZ : PowerSeries ℚ)
  let denQ : LaurentSeries ℚ := (PowerSeries.map (Int.castRingHom ℚ) denZ : PowerSeries ℚ)
  have hmap_ps : ∀ A : ℤ⟦X⟧,
      HahnSeries.mapRingHom (algebraMap ℚ ℂ)
        ((PowerSeries.map (Int.castRingHom ℚ) A : PowerSeries ℚ) : LaurentSeries ℚ) =
      (PowerSeries.map (Int.castRingHom ℂ) A : LaurentSeries ℂ) := by
    intro A; ext n
    simp only [HahnSeries.mapRingHom_apply, HahnSeries.map_coeff, PowerSeries.coeff_coe]
    split_ifs <;> simp [PowerSeries.coeff_map]
  refine ⟨hmer, ?_⟩
  rw [hlq]
  refine ⟨numQ / denQ, ?_⟩
  change HahnSeries.mapRingHom (algebraMap ℚ ℂ) (numQ / denQ) = _
  rw [map_div₀, hmap_ps numZ, hmap_ps denZ]

private theorem p2F_apply_eq (τ : ℍ) : p2F τ = phiF τ ^ 2 := by
  change phiF τ * phiF τ = phiF τ ^ 2; rw [sq]

private theorem p4F_apply_eq (τ : ℍ) : p4F τ = phiF τ ^ 4 := by
  change (phiF τ * phiF τ) * (phiF τ * phiF τ) = phiF τ ^ 4; ring

theorem isGamma0Fn_rat_x37Ext : IsGamma0Fn 37 ℚ x37Ext := by
  obtain ⟨R, _, hRphi⟩ := exists_im_phiF_ne_zero
  have hinf : x37Ext =ᶠ[atImInfty] fun τ ↦ g4F τ / p2F τ := by
    filter_upwards [eventually_im_gt_37a R] with τ hτ
    rw [x37Ext_of_ne_zero (hRphi τ hτ), X37, p2F_apply_eq]
  have h1 := mer_and_coeff_rat_of_div qe_g4 qe_p2 hinf
  have hfr : x37Ext ∘ fricke 37 = x37Ext := funext x37Ext_fricke
  refine ⟨mdiff_x37Ext, fun _ hγ τ ↦ inv_x37Ext hγ τ, h1.1, h1.2, ?_, ?_⟩
  · rw [hfr]; exact h1.1
  · rw [hfr]; exact h1.2

theorem isGamma0Fn_rat_y37Ext : IsGamma0Fn 37 ℚ y37Ext := by
  obtain ⟨R, _, hRphi⟩ := exists_im_phiF_ne_zero
  have hinf : y37Ext =ᶠ[atImInfty] fun τ ↦ (((2 : ℂ) • hF - p4F) τ) / (((2 : ℂ) • p4F) τ) := by
    filter_upwards [eventually_im_gt_37a R] with τ hτ
    have hφ := hRphi τ hτ
    rw [y37Ext_of_ne_zero hφ, Y37]
    change hF τ / phiF τ ^ 4 - 1 / 2 = (2 * hF τ - p4F τ) / (2 * p4F τ)
    rw [p4F_apply_eq]
    field_simp [hφ]
  have hnum : QE ((2 : ℂ) • hF - p4F) (2 * hint - P4Z) := (qe_h.smul 2).sub qe_p4
  have hden : QE ((2 : ℂ) • p4F) (2 * P4Z) := qe_p4.smul 2
  have h1 := mer_and_coeff_rat_of_div hnum hden hinf
  have hfr : y37Ext ∘ fricke 37 = y37Ext := funext y37Ext_fricke
  refine ⟨mdiff_y37Ext, fun _ hγ τ ↦ inv_y37Ext hγ τ, h1.1, h1.2, ?_, ?_⟩
  · rw [hfr]; exact h1.1
  · rw [hfr]; exact h1.2

/-- **The holomorphic modular bridge `ModularBridge 37 E37aQ`** for `37a1`. -/
def bridge37a : ModularBridge 37 E37aQ where
  x := x37Ext
  y := y37Ext
  hx := isGamma0Fn_rat_x37Ext
  hy := isGamma0Fn_rat_y37Ext
  equation := equation_x37Ext_y37Ext

/-- **`bridge37a.pointC τ = expCurve E37aQ (eichler cusp37a τ)`** for every `τ : ℍ`. -/
theorem bridge37a_pointC_eq_expCurve (τ : ℍ) :
    bridge37a.pointC τ = expCurve E37aQ (eichler cusp37a τ) := by
  symm
  rw [ModularBridge.pointC, expCurve_eq_some_iff]
  obtain ⟨hnot, hp, hq⟩ := eich_notMem_lattice_37a τ
  refine ⟨hnot, ?_, ?_⟩
  · change ℘[periodPair E37aQ] (eichler cusp37a τ) = x37Ext τ + (E37aQ.b₂ : ℂ) / 12
    rw [hp, E37aQ_b_coeffs.1]; ring
  · change ℘'[periodPair E37aQ] (eichler cusp37a τ) =
      2 * y37Ext τ + (E37aQ.a₁ : ℂ) * x37Ext τ + (E37aQ.a₃ : ℂ)
    have ha1 : (E37aQ.a₁ : ℂ) = 0 := by
      simp [E37aQ, TauTrack.S51.E37Q, TauCeti.WorkedExamples.curve37a1, WeierstrassCurve.baseChange]
    have ha3 : (E37aQ.a₃ : ℂ) = 1 := by
      simp [E37aQ, TauTrack.S51.E37Q, TauCeti.WorkedExamples.curve37a1, WeierstrassCurve.baseChange]
    rw [hq, ha1, ha3]; ring

/-- **Fricke relation `bridge37a.FrickeRelation 1`** with `ε = +1` and `T₀ = 0`. -/
def fricke37a : bridge37a.FrickeRelation 1 where
  T₀ := 0
  isOfFinAddOrder_T₀ := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, nsmul_zero 1⟩
  pointC_fricke τ := by
    have h0 : ratPointC E37aQ 0 = 0 := rfl
    rw [one_zsmul, h0, add_zero, ModularBridge.pointC, ModularBridge.pointC]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨x37Ext_fricke τ, y37Ext_fricke τ⟩

/-- **The period bridge `PeriodBridge 37 E37aQ`** attached to `bridge37a` and `cusp37a`. -/
def periodBridge37a : PeriodBridge 37 E37aQ :=
  PeriodBridge.ofModularBridge bridge37a cusp37a
    (fun n ↦ by simpa [coe_newform37] using modularity_E37Q n)
    bridge37a_pointC_eq_expCurve

/-- Hecke eigenvalue equation for `cusp37a` at every prime `ℓ`. -/
theorem heckeTCuspNat_cusp37a {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := 37) 2 ℓ (Manin.LevelN.res cusp37a) =
      ((qExpansion 1 cusp37a).coeff ℓ) • Manin.LevelN.res cusp37a := by
  have hres : newform37.toCuspForm = Manin.LevelN.res cusp37a := by
    ext τ
    exact congrFun coe_newform37 τ
  have hT := newform37.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ
  rw [hres] at hT
  exact hT

end TauTrack.KolyvaginDeep
