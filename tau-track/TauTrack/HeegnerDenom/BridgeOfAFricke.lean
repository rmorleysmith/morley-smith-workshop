/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.BridgeOfA
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Analysis.Complex.Periodic
import all Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import all Mathlib.Analysis.Meromorphic.Basic
import all Mathlib.Data.Set.Defs
import all Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import all Mathlib.NumberTheory.ModularForms.QExpansion
import all Mathlib.Topology.Defs.Basic
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Laurent
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
import all TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import all TauCeti.RingTheory.Huber.Basic
import all TauTrack.Heegner.CMPoints
import all TauTrack.HeegnerBridge.Instances.GenusOneFricke
import all TauTrack.HeegnerBridge.SystemConj
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.HeegnerDenom.Bridge
import all TauTrack.HeegnerDenom.BridgeOfA
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Manin.LevelN
import all TauTrack.PeriodBridge.Basic
import all TauTrack.PeriodBridge.EichlerFricke
import all TauTrack.S54.Gauss32
import TauCeti.Algebra.Order.Group.ConvexSubgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.Chord
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.FixedField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.IsAlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.LocalRing
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Cover
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LateDiscriminant
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Contour.Residue.RegularPart
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Constructing `DenomBridge` from `A = x · d²` alone for ANY rational `fr.T₀`

Generalises `HeegnerDenom.DenomBridge.ofA_of_T0_zero` (`BridgeOfA.lean`) from `fr.T₀ = 0` to an
arbitrary rational point `fr.T₀ : W.toAffine.Point` (covering in particular the 2-torsion point
`T₀ ≠ O` of the Neumann–Setzer curves `73a1, 89b1, 113a1, 233a1`):

1. Just as in `BridgeOfA.lean`, `Yd(τ) = ℘'[Λ_W](𝓔_f(τ)) · d(τ)³` extends holomorphically across
   the discrete pole set `{𝓔_f(τ) ∈ Λ_W}` by Riemann's removable singularity theorem, yielding
   `C = (Yd − a₁ A d − a₃ d³) / 2` with `MDiff C`, `Γ₀(N)`-invariance, the weighted Weierstrass
   equation on `ℍ`, and agreement with `base.param` away from `{d τ = 0}`.
2. When `fr.T₀ = 0`, Fricke cusp meromorphicity and rationality at `w_N(i∞) = 0` follow from
   negation (`x(w_N τ) = x(τ)`, `y(w_N τ) = −y(τ) − a₁ x(τ) − a₃`).
3. When `fr.T₀ = .some x₀ y₀ hns`, provided `x(τ) ≠ x₀` eventually at `i∞` (i.e.
   `A τ ≠ x₀ · d τ²`), the affine chord addition law for `−P + T₀` expresses `x(w_N τ)` and
   `y(w_N τ)` as rational functions over `ℚ` of `(x(τ), y(τ))`, transferring `MeromorphicAt` and
   `laurentQExpansion 1 ∈ coeffSeries ℚ` automatically to both `A ∘ w_N` and `C ∘ w_N`.

## Main definitions

* `DenomBridge.ofA_of_rat_T0`: builds `DenomBridge N W` from `(d, A)` and a `q`-expansion model
  `C₀` of `C` at `i∞`, for any `fr : base.FrickeRelation (-1)` with arbitrary rational `fr.T₀`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open ModularForm TauCeti TauCeti.ModularForm
open scoped MatrixGroups Manifold PeriodPair LaurentSeries

noncomputable section

namespace TauTrack.HeegnerDenom

open TauTrack TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances
open TauTrack.PeriodBridge TauTrack.EichlerFricke

section BuildFromARat

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

private theorem isOpen_H' : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private theorem analyticOnNhd_comp_of_mdiff' {F : ℍ → ℂ} (hF : MDiff F) :
    AnalyticOnNhd ℂ (F ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_H'

private theorem analyticOnNhd_eichler' (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    AnalyticOnNhd ℂ (eichler f ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  have hd : DifferentiableOn ℂ (eichler f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    fun _ hz ↦ (hasDerivAt_eichler f hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_H'

def weightedR' (W : WeierstrassCurve ℚ) (A d : ℂ) : ℂ :=
  4 * A ^ 3 + (W.b₂ : ℂ) * A ^ 2 * d ^ 2 + 2 * (W.b₄ : ℂ) * A * d ^ 4 + (W.b₆ : ℂ) * d ^ 6

theorem weightedR'_eq_weierstrassP_poly (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (A d : ℂ) :
    weightedR' W A d =
      4 * (A + (W.b₂ : ℂ) / 12 * d ^ 2) ^ 3 -
        (periodPair W).g₂ * (A + (W.b₂ : ℂ) / 12 * d ^ 2) * d ^ 4 -
        (periodPair W).g₃ * d ^ 6 := by
  rw [weightedR', periodPair_g₂, periodPair_g₃]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  push_cast
  ring

private theorem weighted_eq_of_sq_eq_weightedR' (W : WeierstrassCurve ℚ) (A Yd d : ℂ)
    (hsq : Yd ^ 2 = weightedR' W A d) :
    let C := (Yd - (W.a₁ : ℂ) * A * d - (W.a₃ : ℂ) * d ^ 3) / 2
    C ^ 2 + (W.a₁ : ℂ) * A * C * d + (W.a₃ : ℂ) * C * d ^ 3 =
      A ^ 3 + (W.a₂ : ℂ) * A ^ 2 * d ^ 2 + (W.a₄ : ℂ) * A * d ^ 4 + (W.a₆ : ℂ) * d ^ 6 := by
  dsimp only
  rw [weightedR'] at hsq
  have hb₂ : (W.b₂ : ℂ) = (W.a₁ : ℂ) ^ 2 + 4 * (W.a₂ : ℂ) := by simp [WeierstrassCurve.b₂]
  have hb₄ : (W.b₄ : ℂ) = 2 * (W.a₄ : ℂ) + (W.a₁ : ℂ) * (W.a₃ : ℂ) := by simp [WeierstrassCurve.b₄]
  have hb₆ : (W.b₆ : ℂ) = (W.a₃ : ℂ) ^ 2 + 4 * (W.a₆ : ℂ) := by simp [WeierstrassCurve.b₆]
  rw [hb₂, hb₄, hb₆] at hsq
  linear_combination hsq / 4

def ydRaw' (base : PeriodBridge N W) (d : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ℘'[periodPair W] (eichler base.f τ) * d τ ^ 3

open scoped Classical in
def ydExt' (base : PeriodBridge N W) (d : ℍ → ℂ) (τ : ℍ) : ℂ :=
  if eichler base.f τ ∈ (periodPair W).lattice then
    limUnder (𝓝[≠] (τ : ℂ)) (ydRaw' base d ∘ ofComplex)
  else
    ydRaw' base d τ

private def cOfA' (base : PeriodBridge N W) (d A : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (ydExt' base d τ - (W.a₁ : ℂ) * A τ * d τ - (W.a₃ : ℂ) * d τ ^ 3) / 2

private theorem eventually_eichler_notMem_nhdsNE'
    (base : PeriodBridge N W) (U : Set ℂ)
    (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hU_notMem : ∀ z ∈ U, eichler base.f (ofComplex z) ∉ (periodPair W).lattice)
    (τ₀ : ℍ) :
    ∀ᶠ z in 𝓝[≠] (τ₀ : ℂ), 0 < z.im ∧ eichler base.f (ofComplex z) ∉ (periodPair W).lattice := by
  set Λ := (periodPair W).lattice
  set e : ℂ → ℂ := eichler base.f ∘ ofComplex
  have he_an : AnalyticOnNhd ℂ e {z : ℂ | 0 < z.im} := analyticOnNhd_eichler' base.f
  have him_ev : ∀ᶠ z in 𝓝[≠] (τ₀ : ℂ), 0 < z.im :=
    nhdsWithin_le_nhds (isOpen_H'.mem_nhds τ₀.im_pos)
  by_cases hmem : e (τ₀ : ℂ) ∈ Λ
  · have hnot_ev : ¬ (e =ᶠ[𝓝 (τ₀ : ℂ)] fun _ ↦ e (τ₀ : ℂ)) := by
      intro hev
      have hconst : EqOn e (fun _ ↦ e (τ₀ : ℂ)) {z : ℂ | 0 < z.im} :=
        he_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_halfSpace_im_gt 0).isPreconnected τ₀.im_pos hev
      have hne_U : (U ∩ {z : ℂ | 0 < z.im}).Nonempty := by
        have hI : (UpperHalfPlane.I : ℂ) ∈ closure U := hU_closure UpperHalfPlane.I
        rw [mem_closure_iff_nhds] at hI
        obtain ⟨z, hzH, hzU⟩ := hI {z : ℂ | 0 < z.im} (isOpen_H'.mem_nhds UpperHalfPlane.I.im_pos)
        exact ⟨z, hzU, hzH⟩
      obtain ⟨z, hzU, hzH⟩ := hne_U
      have hz_eq : e z = e (τ₀ : ℂ) := hconst hzH
      apply hU_notMem z hzU
      change e z ∈ Λ
      rw [hz_eq]
      exact hmem
    have hne_ev : ∀ᶠ z in 𝓝[≠] (τ₀ : ℂ), e z ≠ e (τ₀ : ℂ) :=
      ((he_an (τ₀ : ℂ) τ₀.im_pos).eventually_eq_or_eventually_ne analyticAt_const).resolve_left
        hnot_ev
    have hdisc : IsDiscrete (Λ : Set ℂ) :=
      isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology Λ))
    have hmem_nhdsWithin : ({e (τ₀ : ℂ)} : Set ℂ) ∈ 𝓝[(Λ : Set ℂ)] (e (τ₀ : ℂ)) := by
      rw [hdisc.nhdsWithin (e (τ₀ : ℂ)) hmem, Filter.mem_pure]
      exact Set.mem_singleton _
    rw [mem_nhdsWithin] at hmem_nhdsWithin
    obtain ⟨V, hVo, hV_mem, hV_sub⟩ := hmem_nhdsWithin
    have heV : ∀ᶠ z in 𝓝[≠] (τ₀ : ℂ), e z ∈ V :=
      nhdsWithin_le_nhds ((he_an (τ₀ : ℂ) τ₀.im_pos).continuousAt.eventually (hVo.mem_nhds hV_mem))
    filter_upwards [him_ev, hne_ev, heV] with z hzH hzne hzV
    refine ⟨hzH, fun hzl ↦ hzne ?_⟩
    exact Set.mem_singleton_iff.mp (hV_sub ⟨hzV, hzl⟩)
  · have hopen : IsOpen ((Λ : Set ℂ)ᶜ) := (periodPair W).isClosed_lattice.isOpen_compl
    have he_ev : ∀ᶠ z in 𝓝 (τ₀ : ℂ), e z ∉ Λ :=
      (he_an (τ₀ : ℂ) τ₀.im_pos).continuousAt.eventually (hopen.mem_nhds hmem)
    filter_upwards [him_ev, nhdsWithin_le_nhds he_ev] with z hzH hznot
    exact ⟨hzH, hznot⟩

private theorem wp_sub_mul_d_sq_eq_A_of_notMem'
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd_mdiff : MDiff d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z))
    {τ : ℍ} (hnot : eichler base.f τ ∉ (periodPair W).lattice) :
    (℘[periodPair W] (eichler base.f τ) - (W.b₂ : ℂ) / 12) * d τ ^ 2 = A τ := by
  set Λ := periodPair W
  have he_c : ContinuousAt (eichler base.f ∘ ofComplex) (τ : ℂ) :=
    (hasDerivAt_eichler base.f τ.im_pos).continuousAt
  have hwp_c : ContinuousAt (fun z ↦ ℘[Λ] (eichler base.f (ofComplex z))) (τ : ℂ) :=
    (Λ.analyticOnNhd_weierstrassP _ (by simpa [ofComplex_apply] using hnot)).continuousAt.comp he_c
  have hd_c : ContinuousAt (d ∘ ofComplex) (τ : ℂ) :=
    (analyticOnNhd_comp_of_mdiff' hd_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hA_c : ContinuousAt (A ∘ ofComplex) (τ : ℂ) :=
    (analyticOnNhd_comp_of_mdiff' hA_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hlhs_c : ContinuousAt
      (fun z ↦ (℘[Λ] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * (d ∘ ofComplex) z ^ 2)
      (τ : ℂ) :=
    (hwp_c.sub continuousAt_const).mul (hd_c.pow 2)
  have : (𝓝[U] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_closure τ)
  have heq := tendsto_nhds_unique
    ((hlhs_c.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun z hz ↦ (hA_U z hz).2))
    (hA_c.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [Function.comp_apply, ofComplex_apply] using heq

private theorem ydRaw'_sq_eq_weightedR'
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd_mdiff : MDiff d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z))
    {τ : ℍ} (hnot : eichler base.f τ ∉ (periodPair W).lattice) :
    ydRaw' base d τ ^ 2 = weightedR' W (A τ) (d τ) := by
  have hP := wp_sub_mul_d_sq_eq_A_of_notMem' base d A hd_mdiff hA_mdiff U hU_closure hA_U hnot
  have hsq := (periodPair W).derivWeierstrassP_sq (eichler base.f τ) hnot
  rw [weightedR'_eq_weierstrassP_poly, ydRaw']
  have hPd : ℘[periodPair W] (eichler base.f τ) * d τ ^ 2 =
      A τ + (W.b₂ : ℂ) / 12 * d τ ^ 2 := by
    linear_combination hP
  have hmul : (℘'[periodPair W] (eichler base.f τ) * d τ ^ 3) ^ 2 =
      4 * (℘[periodPair W] (eichler base.f τ) * d τ ^ 2) ^ 3 -
        (periodPair W).g₂ * (℘[periodPair W] (eichler base.f τ) * d τ ^ 2) * d τ ^ 4 -
        (periodPair W).g₃ * d τ ^ 6 := by
    linear_combination d τ ^ 6 * hsq
  rw [hmul, hPd]

private theorem mdiff_ydExt'
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd_mdiff : MDiff d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z)) :
    MDiff (ydExt' base d) := by
  set Λ := periodPair W
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z₀ hz₀
  set τ₀ : ℍ := ⟨z₀, hz₀⟩
  have hτ₀_coe : (τ₀ : ℂ) = z₀ := rfl
  have hdiff_at : ∀ z : ℂ, 0 < z.im → eichler base.f (ofComplex z) ∉ Λ.lattice →
      DifferentiableAt ℂ (ydRaw' base d ∘ ofComplex) z := fun z hz hnot ↦ by
    have he_d : DifferentiableAt ℂ (eichler base.f ∘ ofComplex) z :=
      (hasDerivAt_eichler base.f hz).differentiableAt
    have hwp'_d : DifferentiableAt ℂ (fun w ↦ ℘'[Λ] (eichler base.f (ofComplex w))) z := by
      have h1 : DifferentiableAt ℂ ℘'[Λ] ((eichler base.f ∘ ofComplex) z) :=
        Λ.differentiableOn_derivWeierstrassP.differentiableAt
          (Λ.isClosed_lattice.isOpen_compl.mem_nhds hnot)
      exact h1.comp z he_d
    have hd_d : DifferentiableAt ℂ (d ∘ ofComplex) z :=
      (analyticOnNhd_comp_of_mdiff' hd_mdiff z hz).differentiableAt
    exact hwp'_d.mul (hd_d.pow 3)
  by_cases hmem : eichler base.f τ₀ ∈ Λ.lattice
  · have hev := eventually_eichler_notMem_nhdsNE' base U hU_closure (fun z hz ↦ (hA_U z hz).1) τ₀
    rw [hτ₀_coe, nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp isOpen_H' z₀ hz₀
    set r : ℝ := min (r₁ / 2) (r₂ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
    have hcb_sub_H : Metric.closedBall z₀ r ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦
      hr₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos)))
    have hball_ne : ∀ z ∈ Metric.ball z₀ r \ {z₀},
        0 < z.im ∧ eichler base.f (ofComplex z) ∉ Λ.lattice := fun z hz ↦
      hr₁ (lt_trans (Metric.mem_ball.mp hz.1)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))) hz.2
    have hR_cont : ContinuousOn (fun z ↦ weightedR' W (A (ofComplex z)) (d (ofComplex z)))
        (Metric.closedBall z₀ r) := by
      intro z hz
      have hzH : 0 < z.im := hcb_sub_H hz
      have hAc : ContinuousWithinAt (A ∘ ofComplex) (Metric.closedBall z₀ r) z :=
        (analyticOnNhd_comp_of_mdiff' hA_mdiff z hzH).continuousAt.continuousWithinAt
      have hdc : ContinuousWithinAt (d ∘ ofComplex) (Metric.closedBall z₀ r) z :=
        (analyticOnNhd_comp_of_mdiff' hd_mdiff z hzH).continuousAt.continuousWithinAt
      dsimp only [weightedR']
      exact ((((continuousWithinAt_const.mul (hAc.pow 3)).add
        ((continuousWithinAt_const.mul (hAc.pow 2)).mul (hdc.pow 2))).add
        ((continuousWithinAt_const.mul hAc).mul (hdc.pow 4))).add
        (continuousWithinAt_const.mul (hdc.pow 6)))
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hR_cont
    have hbdd : BddAbove (norm ∘ (ydRaw' base d ∘ ofComplex) '' (Metric.ball z₀ r \ {z₀})) := by
      refine ⟨max M 0 + 1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, hnot⟩ := hball_ne z hz
      have hsq := ydRaw'_sq_eq_weightedR' base d A hd_mdiff hA_mdiff U hU_closure hA_U
        (τ := ofComplex z) hnot
      have hRle : ‖weightedR' W (A (ofComplex z)) (d (ofComplex z))‖ ≤ max M 0 :=
        (hM z (Metric.ball_subset_closedBall hz.1)).trans (le_max_left M 0)
      have hnsq : ‖ydRaw' base d (ofComplex z)‖ ^ 2 ≤ max M 0 := by
        rw [← norm_pow, hsq]; exact hRle
      change ‖ydRaw' base d (ofComplex z)‖ ≤ max M 0 + 1
      nlinarith [le_max_right M 0, sq_nonneg (‖ydRaw' base d (ofComplex z)‖ - 1)]
    have hdiff_on : DifferentiableOn ℂ (ydRaw' base d ∘ ofComplex) (Metric.ball z₀ r \ {z₀}) :=
      fun z hz ↦ (hdiff_at z (hball_ne z hz).1 (hball_ne z hz).2).differentiableWithinAt
    have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds z₀ hr_pos) hdiff_on hbdd
    have hagree : (ydExt' base d ∘ ofComplex) =ᶠ[𝓝 z₀]
        Function.update (ydRaw' base d ∘ ofComplex) z₀
          (limUnder (𝓝[≠] z₀) (ydRaw' base d ∘ ofComplex)) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
      by_cases hzz : z = z₀
      · subst hzz
        have hmem' : eichler base.f (ofComplex z) ∈ (periodPair W).lattice := by
          simpa [ofComplex_apply_of_im_pos hz₀] using hmem
        simp only [Function.comp_apply, ydExt', Function.update_self, coe_ofComplex_of_im_pos hz₀]
        split_ifs
        rfl
      · have hnot : eichler base.f (ofComplex z) ∉ (periodPair W).lattice := (hball_ne z ⟨hz, hzz⟩).2
        simp only [Function.comp_apply, ydExt', Function.update_of_ne hzz]
        split_ifs
        rfl
    exact ((hupd.differentiableAt (Metric.ball_mem_nhds z₀ hr_pos)).congr_of_eventuallyEq
      hagree).differentiableWithinAt
  · have he_c : ContinuousAt (eichler base.f ∘ ofComplex) z₀ :=
      (hasDerivAt_eichler base.f hz₀).continuousAt
    have hnot_z₀ : eichler base.f (ofComplex z₀) ∉ Λ.lattice := by
      simpa [ofComplex_apply_of_im_pos hz₀] using hmem
    have hnot_ev : ∀ᶠ z in 𝓝 z₀, eichler base.f (ofComplex z) ∉ Λ.lattice :=
      he_c.eventually (Λ.isClosed_lattice.isOpen_compl.mem_nhds hnot_z₀)
    have hagree : (ydExt' base d ∘ ofComplex) =ᶠ[𝓝 z₀] (ydRaw' base d ∘ ofComplex) := by
      filter_upwards [hnot_ev] with z hz
      simp only [Function.comp_apply, ydExt']
      split_ifs with h
      · exact absurd h hz
      · rfl
    exact ((hdiff_at z₀ hz₀ hnot_z₀).congr_of_eventuallyEq hagree).differentiableWithinAt

theorem ydExt'_smul
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd : IsGamma0Fn N ℚ d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    ydExt' base d (γ • τ) = ydExt' base d τ := by
  set Λ := periodPair W
  have hlat : Λ.lattice = (W.baseChange ℂ).periodLattice :=
    (Szpiro.RealPeriod.exists_periodPair_baseChange W).choose_spec.1
  have hmd : MDiff (ydExt' base d) :=
    mdiff_ydExt' base d A hd.mdiff hA_mdiff U hU_closure hA_U
  have hcont_r : ContinuousAt (ydExt' base d ∘ ofComplex) (τ : ℂ) :=
    (analyticOnNhd_comp_of_mdiff' hmd (τ : ℂ) τ.im_pos).continuousAt
  have hcont_l : ContinuousAt (fun z ↦ ydExt' base d (γ • ofComplex z)) (τ : ℂ) := by
    set a : ℂ := ((γ 0 0 : ℤ) : ℂ)
    set b : ℂ := ((γ 0 1 : ℤ) : ℂ)
    set c : ℂ := ((γ 1 0 : ℤ) : ℂ)
    set d' : ℂ := ((γ 1 1 : ℤ) : ℂ)
    let mob : ℂ → ℂ := fun z ↦ (a * z + b) / (c * z + d')
    have hden_ne : c * (τ : ℂ) + d' ≠ 0 := by
      simpa [c, d', denom, ModularGroup.denom_apply] using denom_ne_zero γ τ
    have hmob_c : ContinuousAt mob (τ : ℂ) := by
      have hnum : ContinuousAt (fun z : ℂ ↦ a * z + b) (τ : ℂ) :=
        (continuousAt_const.mul continuousAt_id).add continuousAt_const
      have hden : ContinuousAt (fun z : ℂ ↦ c * z + d') (τ : ℂ) :=
        (continuousAt_const.mul continuousAt_id).add continuousAt_const
      exact hnum.div hden hden_ne
    have hsm_ev : (fun z : ℂ ↦ ((γ • ofComplex z : ℍ) : ℂ)) =ᶠ[𝓝 (τ : ℂ)] mob := by
      filter_upwards [isOpen_H'.mem_nhds τ.im_pos] with z hz
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_ofComplex_of_im_pos hz]
      rfl
    have hsm : ContinuousAt (fun z : ℂ ↦ ((γ • ofComplex z : ℍ) : ℂ)) (τ : ℂ) :=
      hmob_c.congr hsm_ev.symm
    have h3 : ContinuousAt (ydExt' base d ∘ ofComplex) ((γ • τ : ℍ) : ℂ) :=
      (analyticOnNhd_comp_of_mdiff' hmd ((γ • τ : ℍ) : ℂ) (γ • τ).im_pos).continuousAt
    have h4 : ContinuousAt (fun z ↦ (ydExt' base d ∘ ofComplex) ((γ • ofComplex z : ℍ) : ℂ))
        (τ : ℂ) := by
      have : ((γ • ofComplex (τ : ℂ) : ℍ) : ℂ) = ((γ • τ : ℍ) : ℂ) := by rw [ofComplex_apply]
      rw [← this] at h3
      exact ContinuousAt.comp (g := ydExt' base d ∘ ofComplex)
        (f := fun z : ℂ ↦ ((γ • ofComplex z : ℍ) : ℂ)) h3 hsm
    exact h4.congr (Filter.Eventually.of_forall fun z ↦ by simp only [Function.comp_apply, ofComplex_apply])
  have hU_eq : ∀ z ∈ U, ydExt' base d (γ • ofComplex z) = ydExt' base d (ofComplex z) := by
    intro z hz
    have hnot : eichler base.f (ofComplex z) ∉ (periodPair W).lattice := (hA_U z hz).1
    have hper : eichler base.f (γ • ofComplex z) - eichler base.f (ofComplex z) ∈
        (periodPair W).lattice := by
      rw [hlat, ← GenusOneBSD.expCurve_eq_zero_iff, map_sub, ← base.param_eq, ← base.param_eq,
        base.param_smul γ hγ, sub_self]
    have hnotγ : eichler base.f (γ • ofComplex z) ∉ (periodPair W).lattice := fun hmem ↦
      hnot (by
        have := (periodPair W).lattice.sub_mem hmem hper
        simpa using this)
    rw [ydExt', ydExt']
    split_ifs
    simp only [ydRaw', hd.inv γ hγ]
    have hadd : eichler base.f (ofComplex z) +
        ((⟨eichler base.f (γ • ofComplex z) - eichler base.f (ofComplex z), hper⟩ :
          (periodPair W).lattice) : ℂ) =
        eichler base.f (γ • ofComplex z) := by
      simp
    rw [← hadd, (periodPair W).derivWeierstrassP_add_coe]
  have : (𝓝[U] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_closure τ)
  have heq := tendsto_nhds_unique
    ((hcont_l.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall hU_eq))
    (hcont_r.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [Function.comp_apply, ofComplex_apply] using heq

theorem ydExt'_sq_eq_weightedR'
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd_mdiff : MDiff d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z))
    (τ : ℍ) :
    ydExt' base d τ ^ 2 = weightedR' W (A τ) (d τ) := by
  have hmd := mdiff_ydExt' base d A hd_mdiff hA_mdiff U hU_closure hA_U
  have hYc := (analyticOnNhd_comp_of_mdiff' hmd (τ : ℂ) τ.im_pos).continuousAt
  have hAc := (analyticOnNhd_comp_of_mdiff' hA_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hdc := (analyticOnNhd_comp_of_mdiff' hd_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hlhs_c : ContinuousAt (fun z ↦ (ydExt' base d ∘ ofComplex) z ^ 2) (τ : ℂ) := hYc.pow 2
  have hrhs_c : ContinuousAt (fun z ↦ weightedR' W ((A ∘ ofComplex) z) ((d ∘ ofComplex) z))
      (τ : ℂ) := by
    dsimp only [weightedR']
    exact ((((continuousAt_const.mul (hAc.pow 3)).add
      ((continuousAt_const.mul (hAc.pow 2)).mul (hdc.pow 2))).add
      ((continuousAt_const.mul hAc).mul (hdc.pow 4))).add
      (continuousAt_const.mul (hdc.pow 6)))
  have hU_eq : ∀ z ∈ U,
      (ydExt' base d ∘ ofComplex) z ^ 2 = weightedR' W ((A ∘ ofComplex) z) ((d ∘ ofComplex) z) := by
    intro z hz
    have hnot := (hA_U z hz).1
    simp only [Function.comp_apply, ydExt', hnot, ↓reduceIte]
    exact ydRaw'_sq_eq_weightedR' base d A hd_mdiff hA_mdiff U hU_closure hA_U hnot
  have : (𝓝[U] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_closure τ)
  have heq := tendsto_nhds_unique
    ((hlhs_c.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall hU_eq))
    (hrhs_c.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [Function.comp_apply, ofComplex_apply] using heq

private theorem eichler_notMem_of_d_ne_zero'
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd_mdiff : MDiff d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z))
    {τ : ℍ} (hd : d τ ≠ 0) :
    eichler base.f τ ∉ (periodPair W).lattice := by
  set Λ := periodPair W
  intro hmem
  set l : ℂ := eichler base.f τ
  let δ : ℂ → ℂ := fun w ↦ eichler base.f (ofComplex w) - l
  have he_c : ContinuousAt (eichler base.f ∘ ofComplex) (τ : ℂ) :=
    (hasDerivAt_eichler base.f τ.im_pos).continuousAt
  have hδ_c : ContinuousAt δ (τ : ℂ) := he_c.sub continuousAt_const
  have hδ0 : δ (τ : ℂ) = 0 := by simp [δ, l, ofComplex_apply]
  have hPex : ContinuousAt (fun w ↦ Λ.weierstrassPExcept 0 (δ w)) (τ : ℂ) := by
    have h1 := (Λ.analyticAt_weierstrassPExcept (0 : ℂ)).continuousAt
    nth_rewrite 2 [← hδ0] at h1
    exact h1.comp hδ_c
  have hA_c := (analyticOnNhd_comp_of_mdiff' hA_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hd_c := (analyticOnNhd_comp_of_mdiff' hd_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hd2_ne : (d ∘ ofComplex) (τ : ℂ) ^ 2 ≠ 0 := by
    simpa [Function.comp_apply, ofComplex_apply] using pow_ne_zero 2 hd
  have hLHS_tend : Tendsto
      (fun w ↦ δ w ^ 2 * ((A ∘ ofComplex) w / (d ∘ ofComplex) w ^ 2 + (W.b₂ : ℂ) / 12))
      (𝓝[U] (τ : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt
        (fun w ↦ δ w ^ 2 * ((A ∘ ofComplex) w / (d ∘ ofComplex) w ^ 2 + (W.b₂ : ℂ) / 12))
        (τ : ℂ) :=
      (hδ_c.pow 2).mul ((hA_c.div (hd_c.pow 2) hd2_ne).add continuousAt_const)
    have hval : δ (τ : ℂ) ^ 2 *
        ((A ∘ ofComplex) (τ : ℂ) / (d ∘ ofComplex) (τ : ℂ) ^ 2 + (W.b₂ : ℂ) / 12) = 0 := by
      rw [hδ0]; ring
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hRHS_tend : Tendsto (fun w ↦ 1 + δ w ^ 2 * Λ.weierstrassPExcept 0 (δ w))
      (𝓝[U] (τ : ℂ)) (𝓝 1) := by
    have hc : ContinuousAt (fun w ↦ 1 + δ w ^ 2 * Λ.weierstrassPExcept 0 (δ w)) (τ : ℂ) :=
      continuousAt_const.add ((hδ_c.pow 2).mul hPex)
    have hval : 1 + δ (τ : ℂ) ^ 2 * Λ.weierstrassPExcept 0 (δ (τ : ℂ)) = 1 := by
      rw [hδ0]; ring
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := U))
    rwa [hval] at h
  have hd_ne_ev : ∀ᶠ w in 𝓝 (τ : ℂ), d (ofComplex w) ≠ 0 :=
    hd_c.eventually_ne (by simpa [Function.comp_apply, ofComplex_apply] using hd)
  have hagree : ∀ᶠ w in 𝓝[U] (τ : ℂ),
      δ w ^ 2 * ((A ∘ ofComplex) w / (d ∘ ofComplex) w ^ 2 + (W.b₂ : ℂ) / 12) =
        1 + δ w ^ 2 * Λ.weierstrassPExcept 0 (δ w) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hd_ne_ev] with w hw hdw
    obtain ⟨hnot, hA⟩ := hA_U w hw
    have hδw_ne : δ w ≠ 0 := fun h0 ↦ hnot (by
      have : eichler base.f (ofComplex w) = l := sub_eq_zero.mp h0
      rwa [this])
    have hwp_eq : ℘[Λ] (eichler base.f (ofComplex w)) = (δ w ^ 2)⁻¹ + Λ.weierstrassPExcept 0 (δ w) := by
      have h1 : ℘[Λ] (eichler base.f (ofComplex w)) = ℘[Λ] (δ w) := by
        have hadd : δ w + ((⟨l, hmem⟩ : Λ.lattice) : ℂ) = eichler base.f (ofComplex w) :=
          sub_add_cancel _ l
        rw [← hadd, Λ.weierstrassP_add_coe (δ w) ⟨l, hmem⟩]
      have h2 := Λ.weierstrassPExcept_add ⟨0, Λ.lattice.zero_mem⟩ (δ w)
      simp only [sub_zero, one_div] at h2
      rw [h1, ← h2]; ring
    have hp_eq : (A ∘ ofComplex) w / (d ∘ ofComplex) w ^ 2 + (W.b₂ : ℂ) / 12 =
        ℘[Λ] (eichler base.f (ofComplex w)) := by
      simp only [Function.comp_apply]
      field_simp [hdw]
      linear_combination -12 * hA
    rw [hp_eq, hwp_eq]
    field_simp [hδw_ne]
  have : (𝓝[U] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_closure τ)
  exact zero_ne_one (tendsto_nhds_unique (hLHS_tend.congr' hagree) hRHS_tend)

private def chordYneg (W : WeierstrassCurve ℚ) (Xf Yf : ℍ → ℂ) : ℍ → ℂ :=
  ((fun _ : ℍ ↦ ((0 : ℚ) : ℂ)) - Yf) - (fun _ : ℍ ↦ (W.a₁ : ℂ)) * Xf -
    fun _ : ℍ ↦ (W.a₃ : ℂ)

private def chordLam (W : WeierstrassCurve ℚ) (x₀ y₀ : ℚ) (Xf Yf : ℍ → ℂ) : ℍ → ℂ :=
  (chordYneg W Xf Yf - fun _ : ℍ ↦ (y₀ : ℂ)) / (Xf - fun _ : ℍ ↦ (x₀ : ℂ))

private def chordXnew (W : WeierstrassCurve ℚ) (x₀ y₀ : ℚ) (Xf Yf : ℍ → ℂ) : ℍ → ℂ :=
  (((chordLam W x₀ y₀ Xf Yf * chordLam W x₀ y₀ Xf Yf +
    (fun _ : ℍ ↦ (W.a₁ : ℂ)) * chordLam W x₀ y₀ Xf Yf) -
    fun _ : ℍ ↦ (W.a₂ : ℂ)) - Xf) - fun _ : ℍ ↦ (x₀ : ℂ)

private def chordYnew (W : WeierstrassCurve ℚ) (x₀ y₀ : ℚ) (Xf Yf : ℍ → ℂ) : ℍ → ℂ :=
  (((fun _ : ℍ ↦ ((0 : ℚ) : ℂ)) -
    (chordLam W x₀ y₀ Xf Yf * (chordXnew W x₀ y₀ Xf Yf - Xf) + chordYneg W Xf Yf)) -
    (fun _ : ℍ ↦ (W.a₁ : ℂ)) * chordXnew W x₀ y₀ Xf Yf) - fun _ : ℍ ↦ (W.a₃ : ℂ)

private theorem mer_and_coeff_rat_chord (W : WeierstrassCurve ℚ) (x₀ y₀ : ℚ) {Xf Yf : ℍ → ℂ}
    (hx_mc : MeromorphicAt (cuspFunction 1 Xf) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 Xf ∈ coeffSeries ℚ)
    (hy_mc : MeromorphicAt (cuspFunction 1 Yf) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 Yf ∈ coeffSeries ℚ) :
    (MeromorphicAt (cuspFunction 1 (chordXnew W x₀ y₀ Xf Yf)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (chordXnew W x₀ y₀ Xf Yf) ∈ coeffSeries ℚ) ∧
    (MeromorphicAt (cuspFunction 1 (chordYnew W x₀ y₀ Xf Yf)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (chordYnew W x₀ y₀ Xf Yf) ∈ coeffSeries ℚ) := by
  have hYneg_mc : MeromorphicAt (cuspFunction 1 (chordYneg W Xf Yf)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (chordYneg W Xf Yf) ∈ coeffSeries ℚ :=
    mer_and_coeff_rat_sub
      (mer_and_coeff_rat_sub
        (mer_and_coeff_rat_sub (mer_and_coeff_rat_const 0) hy_mc)
        (mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₁) hx_mc))
      (mer_and_coeff_rat_const W.a₃)
  have hlam_mc : MeromorphicAt (cuspFunction 1 (chordLam W x₀ y₀ Xf Yf)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (chordLam W x₀ y₀ Xf Yf) ∈ coeffSeries ℚ :=
    mer_and_coeff_rat_div
      (mer_and_coeff_rat_sub hYneg_mc (mer_and_coeff_rat_const y₀))
      (mer_and_coeff_rat_sub hx_mc (mer_and_coeff_rat_const x₀))
  have hXnew_mc : MeromorphicAt (cuspFunction 1 (chordXnew W x₀ y₀ Xf Yf)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (chordXnew W x₀ y₀ Xf Yf) ∈ coeffSeries ℚ :=
    mer_and_coeff_rat_sub
      (mer_and_coeff_rat_sub
        (mer_and_coeff_rat_sub
          (mer_and_coeff_rat_add (mer_and_coeff_rat_mul hlam_mc hlam_mc)
            (mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₁) hlam_mc))
          (mer_and_coeff_rat_const W.a₂))
        hx_mc)
      (mer_and_coeff_rat_const x₀)
  have hYnew_mc : MeromorphicAt (cuspFunction 1 (chordYnew W x₀ y₀ Xf Yf)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (chordYnew W x₀ y₀ Xf Yf) ∈ coeffSeries ℚ :=
    mer_and_coeff_rat_sub
      (mer_and_coeff_rat_sub
        (mer_and_coeff_rat_sub (mer_and_coeff_rat_const 0)
          (mer_and_coeff_rat_add (mer_and_coeff_rat_mul hlam_mc
            (mer_and_coeff_rat_sub hXnew_mc hx_mc)) hYneg_mc))
        (mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₁) hXnew_mc))
      (mer_and_coeff_rat_const W.a₃)
  exact ⟨hXnew_mc, hYnew_mc⟩

theorem fricke_cusp_rat_T0
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1))
    (d A C : ℍ → ℂ) (hd : IsGamma0Fn N ℚ d)
    (hA_mc : MeromorphicAt (cuspFunction 1 A) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 A ∈ coeffSeries ℚ)
    (hC_mc : MeromorphicAt (cuspFunction 1 C) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C ∈ coeffSeries ℚ)
    (hd_ev : ∀ᶠ τ : ℍ in atImInfty, d τ ≠ 0)
    (hdf_ev : ∀ᶠ τ : ℍ in atImInfty, d (fricke N τ) ≠ 0)
    (hx_ne : ∀ x₀ y₀ hns, fr.T₀ = .some x₀ y₀ hns →
      ∀ᶠ τ : ℍ in atImInfty, A τ ≠ (x₀ : ℂ) * d τ ^ 2)
    (hparam : ∀ τ : ℍ, d τ ≠ 0 →
      ∃ h : (W⁄ℂ).toAffine.Nonsingular (A τ / d τ ^ 2) (C τ / d τ ^ 3),
        base.param τ = .some (A τ / d τ ^ 2) (C τ / d τ ^ 3) h) :
    (MeromorphicAt (cuspFunction 1 (A ∘ fricke N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (A ∘ fricke N) ∈ coeffSeries ℚ) ∧
    (MeromorphicAt (cuspFunction 1 (C ∘ fricke N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (C ∘ fricke N) ∈ coeffSeries ℚ) := by
  have hd_mc : MeromorphicAt (cuspFunction 1 d) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 d ∈ coeffSeries ℚ := ⟨hd.mer, hd.coeff⟩
  have hdf_mc : MeromorphicAt (cuspFunction 1 (d ∘ fricke N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (d ∘ fricke N) ∈ coeffSeries ℚ :=
    ⟨hd.mer_fricke, hd.coeff_fricke⟩
  have hd2_mc := mer_and_coeff_rat_mul hd_mc hd_mc
  have hd3_mc := mer_and_coeff_rat_mul hd2_mc hd_mc
  have hdf2_mc := mer_and_coeff_rat_mul hdf_mc hdf_mc
  have hdf3_mc := mer_and_coeff_rat_mul hdf2_mc hdf_mc
  have hx_mc := mer_and_coeff_rat_div hA_mc hd2_mc
  have hy_mc := mer_and_coeff_rat_div hC_mc hd3_mc
  have ha1 : (W⁄ℂ).toAffine.a₁ = (W.a₁ : ℂ) := by simp [WeierstrassCurve.baseChange]
  have ha2 : (W⁄ℂ).toAffine.a₂ = (W.a₂ : ℂ) := by simp [WeierstrassCurve.baseChange]
  have ha3 : (W⁄ℂ).toAffine.a₃ = (W.a₃ : ℂ) := by simp [WeierstrassCurve.baseChange]
  cases hT₀ : fr.T₀ with
  | zero =>
    have hfr_ev : ∀ᶠ τ : ℍ in atImInfty,
        A (fricke N τ) = (A τ / (d τ * d τ)) * (d (fricke N τ) * d (fricke N τ)) ∧
        C (fricke N τ) =
          (((0 : ℚ) : ℂ) - C τ / (d τ * d τ * d τ) -
            (W.a₁ : ℂ) * (A τ / (d τ * d τ)) - (W.a₃ : ℂ)) *
          (d (fricke N τ) * d (fricke N τ) * d (fricke N τ)) := by
      filter_upwards [hd_ev, hdf_ev] with τ hdτ hdfτ
      obtain ⟨_, e1⟩ := hparam τ hdτ
      obtain ⟨_, e2⟩ := hparam (fricke N τ) hdfτ
      have hfr := fr.param_fricke τ
      have hrat0 : ratPointC W fr.T₀ = 0 := by
        rw [hT₀, ratPointC]
        exact Affine.Point.mapAlong_zero (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      rw [hrat0, add_zero, neg_one_zsmul, e1, e2, Affine.Point.neg_some,
        Affine.Point.some.injEq] at hfr
      obtain ⟨hx', hy'⟩ := hfr
      simp only [Affine.negY, ha1, ha3] at hy'
      constructor
      · have := congrArg (· * d (fricke N τ) ^ 2) hx'
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hdfτ)] at this
        simpa only [sq] using this
      · have := congrArg (· * d (fricke N τ) ^ 3) hy'
        rw [div_mul_cancel₀ _ (pow_ne_zero 3 hdfτ)] at this
        rw [this]; push_cast; ring
    refine ⟨mer_and_coeff_rat_of_eventuallyEq
        (by filter_upwards [hfr_ev] with τ hτ; exact hτ.1)
        (mer_and_coeff_rat_mul hx_mc hdf2_mc),
      mer_and_coeff_rat_of_eventuallyEq
        (by filter_upwards [hfr_ev] with τ hτ; exact hτ.2)
        (mer_and_coeff_rat_mul
          (mer_and_coeff_rat_sub
            (mer_and_coeff_rat_sub
              (mer_and_coeff_rat_sub (mer_and_coeff_rat_const 0) hy_mc)
              (mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₁) hx_mc))
            (mer_and_coeff_rat_const W.a₃))
          hdf3_mc)⟩
  | some x₀ y₀ hns₀ =>
    set Xf : ℍ → ℂ := A / (d * d)
    set Yf : ℍ → ℂ := C / (d * d * d)
    obtain ⟨hXnew_mc, hYnew_mc⟩ := mer_and_coeff_rat_chord W x₀ y₀ hx_mc hy_mc
    have hfr_ev : ∀ᶠ τ : ℍ in atImInfty,
        A (fricke N τ) = chordXnew W x₀ y₀ Xf Yf τ * (d (fricke N τ) * d (fricke N τ)) ∧
        C (fricke N τ) = chordYnew W x₀ y₀ Xf Yf τ * (d (fricke N τ) * d (fricke N τ) * d (fricke N τ)) := by
      filter_upwards [hd_ev, hdf_ev, hx_ne x₀ y₀ hns₀ hT₀] with τ hdτ hdfτ hneτ
      obtain ⟨_, e1⟩ := hparam τ hdτ
      obtain ⟨_, e2⟩ := hparam (fricke N τ) hdfτ
      have hfr := fr.param_fricke τ
      have hnsC : (W⁄ℂ).toAffine.Nonsingular (x₀ : ℂ) (y₀ : ℂ) :=
        (Affine.map_nonsingular W.toAffine (algebraMap ℚ ℂ).injective x₀ y₀).mpr hns₀
      have hratT : ratPointC W fr.T₀ = .some (x₀ : ℂ) (y₀ : ℂ) hnsC := by
        rw [hT₀, ratPointC, Affine.Point.mapAlong_some]
        rfl
      have hXne : A τ / d τ ^ 2 ≠ (x₀ : ℂ) := by
        intro hEq
        apply hneτ
        have := congrArg (· * d τ ^ 2) hEq
        rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hdτ)] at this
      rw [hratT, neg_one_zsmul, e1, e2, Affine.Point.neg_some,
        Affine.Point.add_of_X_ne hXne, Affine.Point.some.injEq] at hfr
      obtain ⟨hx', hy'⟩ := hfr
      have hXf : Xf τ = A τ / d τ ^ 2 := by simp [Xf, sq]
      have hYf : Yf τ = C τ / d τ ^ 3 := by simp [Yf, pow_succ]
      have hYneg_eq : chordYneg W Xf Yf τ = (W⁄ℂ).toAffine.negY (A τ / d τ ^ 2) (C τ / d τ ^ 3) := by
        simp only [chordYneg, Pi.sub_apply, Pi.mul_apply, hXf, hYf, Affine.negY, ha1, ha3]
        push_cast; ring
      have hlam_eq : chordLam W x₀ y₀ Xf Yf τ =
          (W⁄ℂ).toAffine.slope (A τ / d τ ^ 2) (x₀ : ℂ)
            ((W⁄ℂ).toAffine.negY (A τ / d τ ^ 2) (C τ / d τ ^ 3)) (y₀ : ℂ) := by
        rw [Affine.slope_of_X_ne hXne]
        simp only [chordLam, Pi.div_apply, Pi.sub_apply, hXf, hYneg_eq]
      have hXnew_eq : chordXnew W x₀ y₀ Xf Yf τ = A (fricke N τ) / d (fricke N τ) ^ 2 := by
        rw [hx', Affine.addX, ha1, ha2]
        simp only [chordXnew, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hlam_eq, hXf]
        ring
      have hYnew_eq : chordYnew W x₀ y₀ Xf Yf τ = C (fricke N τ) / d (fricke N τ) ^ 3 := by
        rw [hy', Affine.addY, Affine.negY, Affine.negAddY, ha1, ha3]
        simp only [chordYnew, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, hlam_eq, hYneg_eq, hXf]
        rw [hXnew_eq, ← hx']
        push_cast; ring
      constructor
      · have := congrArg (· * d (fricke N τ) ^ 2) hXnew_eq.symm
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hdfτ)] at this
        rw [this]; ring
      · have := congrArg (· * d (fricke N τ) ^ 3) hYnew_eq.symm
        rw [div_mul_cancel₀ _ (pow_ne_zero 3 hdfτ)] at this
        rw [this]; ring
    refine ⟨mer_and_coeff_rat_of_eventuallyEq
        (by filter_upwards [hfr_ev] with τ hτ; exact hτ.1)
        (mer_and_coeff_rat_mul hXnew_mc hdf2_mc),
      mer_and_coeff_rat_of_eventuallyEq
        (by filter_upwards [hfr_ev] with τ hτ; exact hτ.2)
        (mer_and_coeff_rat_mul hYnew_mc hdf3_mc)⟩

/-- **General `DenomBridge` constructor from `A = x · d²` alone for ANY rational `fr.T₀`**:
automatically builds `C = y · d³` by Riemann's removable singularity theorem and automatically
proves the Fricke cusp meromorphicity and rationality for both `A` and `C` via the rational
chord-addition formula for `P ↦ −P + T₀`. -/
@[no_expose] def DenomBridge.ofA_of_rat_T0
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1))
    (d A : ℍ → ℂ) (hd : IsGamma0Fn N ℚ d)
    (hA_mdiff : MDiff A)
    (hA_inv : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, A (γ • τ) = A τ)
    (hA_mer : MeromorphicAt (cuspFunction 1 A) 0)
    (hA_coeff : TauCeti.UpperHalfPlane.laurentQExpansion 1 A ∈ coeffSeries ℚ)
    (hd_ev : ∀ᶠ τ : ℍ in atImInfty, d τ ≠ 0)
    (hdf_ev : ∀ᶠ τ : ℍ in atImInfty, d (fricke N τ) ≠ 0)
    (hx_ne : ∀ x₀ y₀ hns, fr.T₀ = .some x₀ y₀ hns →
      ∀ᶠ τ : ℍ in atImInfty, A τ ≠ (x₀ : ℂ) * d τ ^ 2)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z))
    (C₀ : ℍ → ℂ)
    (hC₀_mer : MeromorphicAt (cuspFunction 1 C₀) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C₀ ∈ coeffSeries ℚ)
    (hC₀_ev : ∀ᶠ τ : ℍ in atImInfty,
      eichler base.f τ ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler base.f τ) * d τ ^ 3 =
        2 * C₀ τ + (W.a₁ : ℂ) * A τ * d τ + (W.a₃ : ℂ) * d τ ^ 3) :
    DenomBridge N W := by
  let C : ℍ → ℂ := cOfA' base d A
  have hYd_mdiff : MDiff (ydExt' base d) :=
    mdiff_ydExt' base d A hd.mdiff hA_mdiff U hU_closure hA_U
  have hC_mdiff : MDiff C := by
    refine ((hYd_mdiff.sub ((mdifferentiable_const.mul hA_mdiff).mul hd.mdiff)).sub
      (mdifferentiable_const.mul (hd.mdiff.pow 3))).div mdifferentiable_const fun _ ↦ two_ne_zero
  have hC_inv : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, C (γ • τ) = C τ := fun γ hγ τ ↦ by
    dsimp only [C, cOfA']
    rw [ydExt'_smul base d A hd hA_mdiff U hU_closure hA_U hγ τ, hA_inv γ hγ τ, hd.inv γ hγ τ]
  have hweq : ∀ τ : ℍ,
      C τ ^ 2 + (W.a₁ : ℂ) * A τ * C τ * d τ + (W.a₃ : ℂ) * C τ * d τ ^ 3 =
        A τ ^ 3 + (W.a₂ : ℂ) * A τ ^ 2 * d τ ^ 2 + (W.a₄ : ℂ) * A τ * d τ ^ 4 +
          (W.a₆ : ℂ) * d τ ^ 6 := fun τ ↦
    weighted_eq_of_sq_eq_weightedR' W (A τ) (ydExt' base d τ) (d τ)
      (ydExt'_sq_eq_weightedR' base d A hd.mdiff hA_mdiff U hU_closure hA_U τ)
  have hparam : ∀ τ : ℍ, d τ ≠ 0 →
      ∃ h : (W⁄ℂ).toAffine.Nonsingular (A τ / d τ ^ 2) (C τ / d τ ^ 3),
        base.param τ = .some (A τ / d τ ^ 2) (C τ / d τ ^ 3) h := by
    intro τ hdτ
    have hnot := eichler_notMem_of_d_ne_zero' base d A hd.mdiff hA_mdiff U hU_closure hA_U hdτ
    have heq : (W⁄ℂ).toAffine.Equation (A τ / d τ ^ 2) (C τ / d τ ^ 3) := by
      rw [Affine.equation_iff]
      simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, eq_ratCast]
      have hd2 := pow_ne_zero 2 hdτ
      have hd3 := pow_ne_zero 3 hdτ
      field_simp [hdτ, hd2, hd3]
      linear_combination hweq τ
    have hns : (W⁄ℂ).toAffine.Nonsingular (A τ / d τ ^ 2) (C τ / d τ ^ 3) :=
      Affine.equation_iff_nonsingular.mp heq
    refine ⟨hns, ?_⟩
    rw [base.param_eq, expCurve_eq_some_iff W hns]
    refine ⟨hnot, ?_, ?_⟩
    · have hP := wp_sub_mul_d_sq_eq_A_of_notMem' base d A hd.mdiff hA_mdiff U hU_closure hA_U hnot
      field_simp [pow_ne_zero 2 hdτ]
      linear_combination 12 * hP
    · have hYd : ydExt' base d τ = ℘'[periodPair W] (eichler base.f τ) * d τ ^ 3 := by
        simp only [ydExt', hnot, ↓reduceIte, ydRaw']
      dsimp only [C, cOfA']
      rw [hYd]
      field_simp [pow_ne_zero 3 hdτ]
      ring
  have hC_mer_coeff : MeromorphicAt (cuspFunction 1 C) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C ∈ coeffSeries ℚ := by
    refine mer_and_coeff_rat_of_eventuallyEq ?_ hC₀_mer
    filter_upwards [hC₀_ev] with τ ⟨hnot, hC₀⟩
    dsimp only [C, cOfA']
    rw [show ydExt' base d τ = ℘'[periodPair W] (eichler base.f τ) * d τ ^ 3 by
      simp only [ydExt', hnot, ↓reduceIte, ydRaw'], hC₀]
    ring
  have hACf_mc := fricke_cusp_rat_T0 base fr d A C hd ⟨hA_mer, hA_coeff⟩ hC_mer_coeff
    hd_ev hdf_ev hx_ne hparam
  exact
    { base := base
      d := d
      A := A
      C := C
      hd := hd
      hA :=
        { mdiff := hA_mdiff
          inv := hA_inv
          mer := hA_mer
          coeff := hA_coeff
          mer_fricke := hACf_mc.1.1
          coeff_fricke := hACf_mc.1.2 }
      hC :=
        { mdiff := hC_mdiff
          inv := hC_inv
          mer := hC_mer_coeff.1
          coeff := hC_mer_coeff.2
          mer_fricke := hACf_mc.2.1
          coeff_fricke := hACf_mc.2.2 }
      weighted_eq := hweq
      param_eq_some := hparam }

@[simp]
theorem DenomBridge.ofA_of_rat_T0_base
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1))
    (d A : ℍ → ℂ) (hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev hx_ne U hU_closure hA_U C₀ hC₀_mer hC₀_ev) :
    (DenomBridge.ofA_of_rat_T0 base fr d A hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev hx_ne
      U hU_closure hA_U C₀ hC₀_mer hC₀_ev).base = base := by rfl

@[simp]
theorem DenomBridge.ofA_of_rat_T0_d
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1))
    (d A : ℍ → ℂ) (hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev hx_ne U hU_closure hA_U C₀ hC₀_mer hC₀_ev) :
    (DenomBridge.ofA_of_rat_T0 base fr d A hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev hx_ne
      U hU_closure hA_U C₀ hC₀_mer hC₀_ev).d = d := by rfl

@[simp]
theorem DenomBridge.ofA_of_rat_T0_A
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1))
    (d A : ℍ → ℂ) (hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev hx_ne U hU_closure hA_U C₀ hC₀_mer hC₀_ev) :
    (DenomBridge.ofA_of_rat_T0 base fr d A hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev hx_ne
      U hU_closure hA_U C₀ hC₀_mer hC₀_ev).A = A := by rfl

end BuildFromARat

end TauTrack.HeegnerDenom
