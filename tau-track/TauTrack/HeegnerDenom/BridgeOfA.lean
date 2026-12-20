/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.EtaUnitPoly
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.JInvariant
public import Mathlib.Analysis.Complex.RemovableSingularity
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Analysis.Complex.Periodic
import all Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import all Mathlib.Analysis.Meromorphic.Basic
import all Mathlib.Data.Set.Defs
import all Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import all Mathlib.NumberTheory.ModularForms.QExpansion
import all Mathlib.Tactic.Monotonicity.Attr
import all Mathlib.Topology.Defs.Basic
import all TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import all TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import all TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import all TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.GroupTheory.Abelianization.Transfer
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import all TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
import all TauCeti.RingTheory.Huber.Basic
import all TauTrack.Heegner.CMPoints
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.HeegnerBridge.Instances.GenusOneFricke
import all TauTrack.HeegnerBridge.SystemConj
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.HeegnerDenom.Bridge
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Manin.LevelN
import all TauTrack.PeriodBridge.Basic
import all TauTrack.PeriodBridge.EichlerFricke
import all TauTrack.S54.Gauss32
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Residue.Quadratic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.StarredReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.AlgClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.ThirdPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Equation
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation

/-!
# Constructing `DenomBridge` from `A = x · d²` alone when `T₀ = O`

When `A = x · d²` is holomorphic on `ℍ`, `Γ₀(N)`-invariant, and meromorphic with rational
`q`-expansion at `∞`, the weighted `y`-coordinate `C = y · d³` does **not** require a separate
high-weight modular-form certificate:

1. Away from the discrete pole set `{τ ∈ ℍ : 𝓔_f(τ) ∈ Λ_W}`, `Yd(τ) := ℘'[Λ_W](𝓔_f(τ)) · d(τ)³`
   satisfies `Yd(τ)² = 4 A(τ)³ + b₂ A(τ)² d(τ)² + 2 b₄ A(τ) d(τ)⁴ + b₆ d(τ)⁶`, whose right-hand
   side is holomorphic on all of `ℍ`.
2. Hence `Yd` is bounded near every isolated pole of `℘' ∘ 𝓔_f`, so Riemann's removable singularity
   theorem (`Complex.differentiableOn_update_limUnder_of_bddAbove`) extends `Yd` holomorphically to
   all of `ℍ`, giving `C = (Yd − a₁ A d − a₃ d³) / 2` with `MDiff C`, `Γ₀(N)`-invariance, the
   weighted Weierstrass equation on `ℍ`, and agreement with `base.param` wherever `d τ ≠ 0`.
3. When the Fricke relation has `ε = −1` and `T₀ = O` (`param(w_N τ) = −param(τ)`), the negation
   formulas `x(w_N τ) = x(τ)` and `y(w_N τ) = −y(τ) − a₁ x(τ) − a₃` automatically transfer
   meromorphicity and rationality of the `q`-expansion at `w_N(i∞) = 0` for both `A` and `C`.

## Main definitions and results

* `tendsto_j_atImInfty`, `tendsto_j_fricke_atImInfty`: `j τ → ∞` and `j (w_N τ) → ∞` at `i∞`.
* `eventually_aeval_j_ne_zero`, `eventually_aeval_j_fricke_ne_zero`: for any nonzero `D ∈ ℚ[X]`,
  `D(j τ) ≠ 0` and `D(j (w_N τ)) ≠ 0` eventually at `i∞`.
* `DenomBridge.ofA_of_T0_zero`: builds `DenomBridge N W` from `(d, A)` and a `q`-expansion model
  `C₀` of `C` at `i∞`, with no separate modular-form certificate for `C` and no manual Fricke
  `q`-expansion calculation for `A` or `C`.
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

/-! ## Asymptotics of `j` and nonzero polynomials `D(j)` at `i∞` and `0` -/

/-- `j(τ) → ∞` (cobounded) as `Im τ → ∞`. -/
theorem tendsto_j_atImInfty : Tendsto j atImInfty (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hsub := tendsto_j_sub_inv_qParam_atImInfty
  have hq : Tendsto (fun τ : ℍ ↦ ‖(Function.Periodic.qParam 1 (τ : ℂ))⁻¹‖) atImInfty atTop := by
    have hnorm : ∀ τ : ℍ, ‖(Function.Periodic.qParam 1 (τ : ℂ))⁻¹‖ =
        Real.exp (2 * Real.pi * τ.im) := fun τ ↦ by
      rw [norm_inv, Function.Periodic.norm_qParam]
      have harg : -2 * Real.pi * (τ : ℂ).im / 1 = -(2 * Real.pi * τ.im) := by
        change -2 * Real.pi * τ.im / 1 = _; ring
      rw [harg, Real.exp_neg, inv_inv]
    simp_rw [hnorm]
    exact Real.tendsto_exp_atTop.comp
      ((tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.pi)).comp tendsto_comap)
  have hbd : ∀ᶠ τ : ℍ in atImInfty, ‖j τ - (Function.Periodic.qParam 1 (τ : ℂ))⁻¹‖ ≤ 745 := by
    have h1 : ∀ᶠ τ : ℍ in atImInfty,
        j τ - (Function.Periodic.qParam 1 (τ : ℂ))⁻¹ ∈ Metric.ball (744 : ℂ) 1 :=
      hsub.eventually (Metric.ball_mem_nhds (744 : ℂ) zero_lt_one)
    filter_upwards [h1] with τ hτ
    rw [Metric.mem_ball, dist_eq_norm] at hτ
    have htri := norm_add_le ((j τ - (Function.Periodic.qParam 1 (τ : ℂ))⁻¹) - 744) (744 : ℂ)
    rw [sub_add_cancel] at htri
    have h744 : ‖(744 : ℂ)‖ = 744 := by norm_num
    linarith
  refine tendsto_atTop_mono' atImInfty ?_ (hq.atTop_add (tendsto_const_nhds (x := (-745 : ℝ))))
  filter_upwards [hbd] with τ hτ
  have htri := norm_add_le (j τ) (-(j τ - (Function.Periodic.qParam 1 (τ : ℂ))⁻¹))
  have hsub' : j τ + -(j τ - (Function.Periodic.qParam 1 (τ : ℂ))⁻¹) =
      (Function.Periodic.qParam 1 (τ : ℂ))⁻¹ := by ring
  rw [hsub', norm_neg] at htri
  linarith

/-- `j(w_N τ) → ∞` (cobounded) as `Im τ → ∞` (since `j(w_N τ) = j(N τ)`). -/
theorem tendsto_j_fricke_atImInfty (N : ℕ) [NeZero N] :
    Tendsto (fun τ : ℍ ↦ j (fricke N τ)) atImInfty (Bornology.cobounded ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let mulN : ℍ → ℍ := fun τ ↦
    ⟨(N : ℂ) * (τ : ℂ), by
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul]
      exact mul_pos hNpos τ.im_pos⟩
  have hcomp : Tendsto mulN atImInfty atImInfty := by
    rw [atImInfty, Filter.tendsto_comap_iff]
    have him : (UpperHalfPlane.im ∘ mulN) = fun τ : ℍ ↦ (N : ℝ) * τ.im := by
      funext τ
      change ((N : ℂ) * (τ : ℂ)).im = (N : ℝ) * τ.im
      rw [show (N : ℂ) = ((N : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul]
      rfl
    rw [him]
    exact (tendsto_id.const_mul_atTop hNpos).comp tendsto_comap
  have heq : (fun τ : ℍ ↦ j (fricke N τ)) = fun τ : ℍ ↦ j (mulN τ) := by
    funext τ
    have hS : fricke N τ = ModularGroup.S • (mulN τ) := by
      apply UpperHalfPlane.ext
      rw [coe_fricke, UpperHalfPlane.modular_S_smul]
      simp only [mulN, inv_neg, neg_div, one_div]
    rw [hS, j_smul_SL2Z]
  rw [heq]
  exact tendsto_j_atImInfty.comp hcomp

private theorem eventually_aeval_ne_zero_of_tendsto_cobounded {f : ℍ → ℂ}
    (hf : Tendsto f atImInfty (Bornology.cobounded ℂ)) {D : Polynomial ℚ} (hD : D ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, Polynomial.aeval (f τ) D ≠ 0 := by
  let Dc : Polynomial ℂ := D.map (algebraMap ℚ ℂ)
  have hDc : Dc ≠ 0 := Polynomial.map_ne_zero hD
  have hfin : {z : ℂ | Dc.IsRoot z}.Finite :=
    (Multiset.finite_toSet Dc.roots).subset fun z hz ↦ (Polynomial.mem_roots hDc).mpr hz
  obtain ⟨R, hR⟩ := hfin.isBounded.subset_closedBall (0 : ℂ)
  have hnorm : Tendsto (fun τ : ℍ ↦ ‖f τ‖) atImInfty atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr hf
  filter_upwards [hnorm.eventually_gt_atTop R] with τ hτ hzero
  have hroot : Dc.IsRoot (f τ) := by rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  have hle : ‖f τ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hroot
  linarith

/-- Any nonzero `D ∈ ℚ[X]` satisfies `D(j τ) ≠ 0` eventually at `i∞`. -/
theorem eventually_aeval_j_ne_zero {D : Polynomial ℚ} (hD : D ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, Polynomial.aeval (j τ) D ≠ 0 :=
  eventually_aeval_ne_zero_of_tendsto_cobounded tendsto_j_atImInfty hD

/-- Any nonzero `D ∈ ℚ[X]` satisfies `D(j (w_N τ)) ≠ 0` eventually at `i∞`. -/
theorem eventually_aeval_j_fricke_ne_zero (N : ℕ) [NeZero N] {D : Polynomial ℚ} (hD : D ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, Polynomial.aeval (j (fricke N τ)) D ≠ 0 :=
  eventually_aeval_ne_zero_of_tendsto_cobounded (tendsto_j_fricke_atImInfty N) hD

/-! ## Removable-singularity construction of `C = y · d³` from `A = x · d²` -/

section BuildFromA

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

private theorem isOpen_H : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private theorem analyticOnNhd_comp_of_mdiff {F : ℍ → ℂ} (hF : MDiff F) :
    AnalyticOnNhd ℂ (F ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_H

private theorem analyticOnNhd_eichler (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    AnalyticOnNhd ℂ (eichler f ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  have hd : DifferentiableOn ℂ (eichler f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    fun _ hz ↦ (hasDerivAt_eichler f hz).differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_H

/-- Weighted Weierstrass polynomial `R(A, d) = 4 A³ + b₂ A² d² + 2 b₄ A d⁴ + b₆ d⁶`. -/
def weightedR (W : WeierstrassCurve ℚ) (A d : ℂ) : ℂ :=
  4 * A ^ 3 + (W.b₂ : ℂ) * A ^ 2 * d ^ 2 + 2 * (W.b₄ : ℂ) * A * d ^ 4 + (W.b₆ : ℂ) * d ^ 6

private theorem weightedR_eq_weierstrassP_poly (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (A d : ℂ) :
    weightedR W A d =
      4 * (A + (W.b₂ : ℂ) / 12 * d ^ 2) ^ 3 -
        (periodPair W).g₂ * (A + (W.b₂ : ℂ) / 12 * d ^ 2) * d ^ 4 -
        (periodPair W).g₃ * d ^ 6 := by
  rw [weightedR, periodPair_g₂, periodPair_g₃]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  push_cast
  ring

theorem weighted_eq_of_sq_eq_weightedR (W : WeierstrassCurve ℚ) (A Yd d : ℂ)
    (hsq : Yd ^ 2 = weightedR W A d) :
    let C := (Yd - (W.a₁ : ℂ) * A * d - (W.a₃ : ℂ) * d ^ 3) / 2
    C ^ 2 + (W.a₁ : ℂ) * A * C * d + (W.a₃ : ℂ) * C * d ^ 3 =
      A ^ 3 + (W.a₂ : ℂ) * A ^ 2 * d ^ 2 + (W.a₄ : ℂ) * A * d ^ 4 + (W.a₆ : ℂ) * d ^ 6 := by
  dsimp only
  rw [weightedR] at hsq
  have hb₂ : (W.b₂ : ℂ) = (W.a₁ : ℂ) ^ 2 + 4 * (W.a₂ : ℂ) := by
    simp [WeierstrassCurve.b₂]
  have hb₄ : (W.b₄ : ℂ) = 2 * (W.a₄ : ℂ) + (W.a₁ : ℂ) * (W.a₃ : ℂ) := by
    simp [WeierstrassCurve.b₄]
  have hb₆ : (W.b₆ : ℂ) = (W.a₃ : ℂ) ^ 2 + 4 * (W.a₆ : ℂ) := by
    simp [WeierstrassCurve.b₆]
  rw [hb₂, hb₄, hb₆] at hsq
  linear_combination hsq / 4

/-- Raw weighted `℘'`-function `℘'[Λ](𝓔_f(τ)) · d(τ)³` (valid off `{𝓔_f(τ) ∈ Λ}`). -/
def ydRaw (base : PeriodBridge N W) (d : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ℘'[periodPair W] (eichler base.f τ) * d τ ^ 3

open scoped Classical in
/-- Holomorphic extension of `ydRaw` across the discrete pole set `{𝓔_f(τ) ∈ Λ}`. -/
def ydExt (base : PeriodBridge N W) (d : ℍ → ℂ) (τ : ℍ) : ℂ :=
  if eichler base.f τ ∈ (periodPair W).lattice then
    limUnder (𝓝[≠] (τ : ℂ)) (ydRaw base d ∘ ofComplex)
  else
    ydRaw base d τ

/-- Weighted `y`-coordinate `C = (Yd − a₁ A d − a₃ d³) / 2` built from `(A, d)`. -/
def cOfA (base : PeriodBridge N W) (d A : ℍ → ℂ) (τ : ℍ) : ℂ :=
  (ydExt base d τ - (W.a₁ : ℂ) * A τ * d τ - (W.a₃ : ℂ) * d τ ^ 3) / 2

/-- Whenever `U` is dense in `ℍ` and `eichler base.f` avoids `Λ` on `U`, `eichler base.f` is
eventually outside `Λ` on every punctured neighbourhood in `ℍ`. -/
private theorem eventually_eichler_notMem_nhdsNE
    (base : PeriodBridge N W) (U : Set ℂ)
    (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hU_notMem : ∀ z ∈ U, eichler base.f (ofComplex z) ∉ (periodPair W).lattice)
    (τ₀ : ℍ) :
    ∀ᶠ z in 𝓝[≠] (τ₀ : ℂ), 0 < z.im ∧ eichler base.f (ofComplex z) ∉ (periodPair W).lattice := by
  set Λ := (periodPair W).lattice
  set e : ℂ → ℂ := eichler base.f ∘ ofComplex
  have he_an : AnalyticOnNhd ℂ e {z : ℂ | 0 < z.im} := analyticOnNhd_eichler base.f
  have him_ev : ∀ᶠ z in 𝓝[≠] (τ₀ : ℂ), 0 < z.im :=
    nhdsWithin_le_nhds (isOpen_H.mem_nhds τ₀.im_pos)
  by_cases hmem : e (τ₀ : ℂ) ∈ Λ
  · -- `e` is not constantly `e τ₀` on `ℍ` (since `U` is nonempty and misses `Λ`).
    have hnot_ev : ¬ (e =ᶠ[𝓝 (τ₀ : ℂ)] fun _ ↦ e (τ₀ : ℂ)) := by
      intro hev
      have hconst : EqOn e (fun _ ↦ e (τ₀ : ℂ)) {z : ℂ | 0 < z.im} :=
        he_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_halfSpace_im_gt 0).isPreconnected τ₀.im_pos hev
      have hne_U : (U ∩ {z : ℂ | 0 < z.im}).Nonempty := by
        have hI : (UpperHalfPlane.I : ℂ) ∈ closure U := hU_closure UpperHalfPlane.I
        rw [mem_closure_iff_nhds] at hI
        obtain ⟨z, hzH, hzU⟩ := hI {z : ℂ | 0 < z.im} (isOpen_H.mem_nhds UpperHalfPlane.I.im_pos)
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
    -- By discreteness of `Λ`, a neighbourhood `V` of `e τ₀` meets `Λ` only at `e τ₀`.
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

/-- On the entire open set `{τ : 𝓔_f(τ) ∉ Λ}`, `(℘[Λ](𝓔_f(τ)) − b₂/12) · d(τ)² = A(τ)`. -/
private theorem wp_sub_mul_d_sq_eq_A_of_notMem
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
    (analyticOnNhd_comp_of_mdiff hd_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hA_c : ContinuousAt (A ∘ ofComplex) (τ : ℂ) :=
    (analyticOnNhd_comp_of_mdiff hA_mdiff (τ : ℂ) τ.im_pos).continuousAt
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

/-- On `{τ : 𝓔_f(τ) ∉ Λ}`, `ydRaw(τ)² = weightedR W (A τ) (d τ)`. -/
private theorem ydRaw_sq_eq_weightedR
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd_mdiff : MDiff d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z))
    {τ : ℍ} (hnot : eichler base.f τ ∉ (periodPair W).lattice) :
    ydRaw base d τ ^ 2 = weightedR W (A τ) (d τ) := by
  have hP := wp_sub_mul_d_sq_eq_A_of_notMem base d A hd_mdiff hA_mdiff U hU_closure hA_U hnot
  have hsq := (periodPair W).derivWeierstrassP_sq (eichler base.f τ) hnot
  rw [weightedR_eq_weierstrassP_poly, ydRaw]
  have hPd : ℘[periodPair W] (eichler base.f τ) * d τ ^ 2 =
      A τ + (W.b₂ : ℂ) / 12 * d τ ^ 2 := by
    linear_combination hP
  have hmul : (℘'[periodPair W] (eichler base.f τ) * d τ ^ 3) ^ 2 =
      4 * (℘[periodPair W] (eichler base.f τ) * d τ ^ 2) ^ 3 -
        (periodPair W).g₂ * (℘[periodPair W] (eichler base.f τ) * d τ ^ 2) * d τ ^ 4 -
        (periodPair W).g₃ * d τ ^ 6 := by
    linear_combination d τ ^ 6 * hsq
  rw [hmul, hPd]

/-- `ydExt` is holomorphic (`MDiff`) on all of `ℍ` by Riemann's removable singularity theorem. -/
theorem mdiff_ydExt
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd_mdiff : MDiff d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z)) :
    MDiff (ydExt base d) := by
  set Λ := periodPair W
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z₀ hz₀
  set τ₀ : ℍ := ⟨z₀, hz₀⟩
  have hτ₀_coe : (τ₀ : ℂ) = z₀ := rfl
  have hdiff_at : ∀ z : ℂ, 0 < z.im → eichler base.f (ofComplex z) ∉ Λ.lattice →
      DifferentiableAt ℂ (ydRaw base d ∘ ofComplex) z := fun z hz hnot ↦ by
    have he_d : DifferentiableAt ℂ (eichler base.f ∘ ofComplex) z :=
      (hasDerivAt_eichler base.f hz).differentiableAt
    have hwp'_d : DifferentiableAt ℂ (fun w ↦ ℘'[Λ] (eichler base.f (ofComplex w))) z := by
      have h1 : DifferentiableAt ℂ ℘'[Λ] ((eichler base.f ∘ ofComplex) z) :=
        Λ.differentiableOn_derivWeierstrassP.differentiableAt
          (Λ.isClosed_lattice.isOpen_compl.mem_nhds hnot)
      exact h1.comp z he_d
    have hd_d : DifferentiableAt ℂ (d ∘ ofComplex) z :=
      (analyticOnNhd_comp_of_mdiff hd_mdiff z hz).differentiableAt
    exact hwp'_d.mul (hd_d.pow 3)
  by_cases hmem : eichler base.f τ₀ ∈ Λ.lattice
  · -- Removable singularity at `z₀`: `ydRaw ∘ ofComplex` is holomorphic and bounded on a
    -- punctured ball around `z₀`, so its `limUnder` update is differentiable at `z₀`.
    have hev := eventually_eichler_notMem_nhdsNE base U hU_closure (fun z hz ↦ (hA_U z hz).1) τ₀
    rw [hτ₀_coe, nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp isOpen_H z₀ hz₀
    set r : ℝ := min (r₁ / 2) (r₂ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
    have hcb_sub_H : Metric.closedBall z₀ r ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦
      hr₂ (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos)))
    have hball_ne : ∀ z ∈ Metric.ball z₀ r \ {z₀},
        0 < z.im ∧ eichler base.f (ofComplex z) ∉ Λ.lattice := fun z hz ↦
      hr₁ (lt_trans (Metric.mem_ball.mp hz.1)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))) hz.2
    -- `weightedR (A z) (d z)` is continuous on the compact closed ball, hence bounded by `M`.
    have hR_cont : ContinuousOn (fun z ↦ weightedR W (A (ofComplex z)) (d (ofComplex z)))
        (Metric.closedBall z₀ r) := by
      intro z hz
      have hzH : 0 < z.im := hcb_sub_H hz
      have hAc : ContinuousWithinAt (A ∘ ofComplex) (Metric.closedBall z₀ r) z :=
        (analyticOnNhd_comp_of_mdiff hA_mdiff z hzH).continuousAt.continuousWithinAt
      have hdc : ContinuousWithinAt (d ∘ ofComplex) (Metric.closedBall z₀ r) z :=
        (analyticOnNhd_comp_of_mdiff hd_mdiff z hzH).continuousAt.continuousWithinAt
      dsimp only [weightedR]
      exact ((((continuousWithinAt_const.mul (hAc.pow 3)).add
        ((continuousWithinAt_const.mul (hAc.pow 2)).mul (hdc.pow 2))).add
        ((continuousWithinAt_const.mul hAc).mul (hdc.pow 4))).add
        (continuousWithinAt_const.mul (hdc.pow 6)))
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn hR_cont
    have hbdd : BddAbove (norm ∘ (ydRaw base d ∘ ofComplex) '' (Metric.ball z₀ r \ {z₀})) := by
      refine ⟨max M 0 + 1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hzH, hnot⟩ := hball_ne z hz
      have hsq := ydRaw_sq_eq_weightedR base d A hd_mdiff hA_mdiff U hU_closure hA_U
        (τ := ofComplex z) hnot
      have hRle : ‖weightedR W (A (ofComplex z)) (d (ofComplex z))‖ ≤ max M 0 :=
        (hM z (Metric.ball_subset_closedBall hz.1)).trans (le_max_left M 0)
      have hnsq : ‖ydRaw base d (ofComplex z)‖ ^ 2 ≤ max M 0 := by
        rw [← norm_pow, hsq]; exact hRle
      change ‖ydRaw base d (ofComplex z)‖ ≤ max M 0 + 1
      nlinarith [le_max_right M 0, sq_nonneg (‖ydRaw base d (ofComplex z)‖ - 1)]
    have hdiff_on : DifferentiableOn ℂ (ydRaw base d ∘ ofComplex) (Metric.ball z₀ r \ {z₀}) :=
      fun z hz ↦ (hdiff_at z (hball_ne z hz).1 (hball_ne z hz).2).differentiableWithinAt
    have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds z₀ hr_pos) hdiff_on hbdd
    have hagree : (ydExt base d ∘ ofComplex) =ᶠ[𝓝 z₀]
        Function.update (ydRaw base d ∘ ofComplex) z₀
          (limUnder (𝓝[≠] z₀) (ydRaw base d ∘ ofComplex)) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
      by_cases hzz : z = z₀
      · subst hzz
        have hmem' : eichler base.f (ofComplex z) ∈ (periodPair W).lattice := by
          simpa [ofComplex_apply_of_im_pos hz₀] using hmem
        simp only [Function.comp_apply, ydExt, Function.update_self, coe_ofComplex_of_im_pos hz₀]
        split_ifs
        rfl
      · have hnot : eichler base.f (ofComplex z) ∉ (periodPair W).lattice := (hball_ne z ⟨hz, hzz⟩).2
        simp only [Function.comp_apply, ydExt, Function.update_of_ne hzz]
        split_ifs
        rfl
    exact ((hupd.differentiableAt (Metric.ball_mem_nhds z₀ hr_pos)).congr_of_eventuallyEq
      hagree).differentiableWithinAt
  · -- Regular point `eichler base.f τ₀ ∉ Λ`: `ydExt` locally agrees with `ydRaw`.
    have he_c : ContinuousAt (eichler base.f ∘ ofComplex) z₀ :=
      (hasDerivAt_eichler base.f hz₀).continuousAt
    have hnot_z₀ : eichler base.f (ofComplex z₀) ∉ Λ.lattice := by
      simpa [ofComplex_apply_of_im_pos hz₀] using hmem
    have hnot_ev : ∀ᶠ z in 𝓝 z₀, eichler base.f (ofComplex z) ∉ Λ.lattice :=
      he_c.eventually (Λ.isClosed_lattice.isOpen_compl.mem_nhds hnot_z₀)
    have hagree : (ydExt base d ∘ ofComplex) =ᶠ[𝓝 z₀] (ydRaw base d ∘ ofComplex) := by
      filter_upwards [hnot_ev] with z hz
      simp only [Function.comp_apply, ydExt]
      split_ifs with h
      · exact absurd h hz
      · rfl
    exact ((hdiff_at z₀ hz₀ hnot_z₀).congr_of_eventuallyEq hagree).differentiableWithinAt

/-- `ydExt` is `Γ₀(N)`-invariant on all of `ℍ`. -/
private theorem ydExt_smul
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd : IsGamma0Fn N ℚ d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    ydExt base d (γ • τ) = ydExt base d τ := by
  set Λ := periodPair W
  have hlat : Λ.lattice = (W.baseChange ℂ).periodLattice :=
    (Szpiro.RealPeriod.exists_periodPair_baseChange W).choose_spec.1
  have hmd : MDiff (ydExt base d) :=
    mdiff_ydExt base d A hd.mdiff hA_mdiff U hU_closure hA_U
  have hcont_r : ContinuousAt (ydExt base d ∘ ofComplex) (τ : ℂ) :=
    (analyticOnNhd_comp_of_mdiff hmd (τ : ℂ) τ.im_pos).continuousAt
  have hcont_l : ContinuousAt (fun z ↦ ydExt base d (γ • ofComplex z)) (τ : ℂ) := by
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
      filter_upwards [isOpen_H.mem_nhds τ.im_pos] with z hz
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_ofComplex_of_im_pos hz]
      rfl
    have hsm : ContinuousAt (fun z : ℂ ↦ ((γ • ofComplex z : ℍ) : ℂ)) (τ : ℂ) :=
      hmob_c.congr hsm_ev.symm
    have h3 : ContinuousAt (ydExt base d ∘ ofComplex) ((γ • τ : ℍ) : ℂ) :=
      (analyticOnNhd_comp_of_mdiff hmd ((γ • τ : ℍ) : ℂ) (γ • τ).im_pos).continuousAt
    have h4 : ContinuousAt (fun z ↦ (ydExt base d ∘ ofComplex) ((γ • ofComplex z : ℍ) : ℂ))
        (τ : ℂ) := by
      have : ((γ • ofComplex (τ : ℂ) : ℍ) : ℂ) = ((γ • τ : ℍ) : ℂ) := by rw [ofComplex_apply]
      rw [← this] at h3
      exact ContinuousAt.comp (g := ydExt base d ∘ ofComplex)
        (f := fun z : ℂ ↦ ((γ • ofComplex z : ℍ) : ℂ)) h3 hsm
    exact h4.congr (Filter.Eventually.of_forall fun z ↦ by simp only [Function.comp_apply, ofComplex_apply])
  have hU_eq : ∀ z ∈ U, ydExt base d (γ • ofComplex z) = ydExt base d (ofComplex z) := by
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
    rw [ydExt, ydExt]
    split_ifs
    simp only [ydRaw, hd.inv γ hγ]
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

/-- `ydExt(τ)² = weightedR W (A τ) (d τ)` on all of `ℍ`. -/
private theorem ydExt_sq_eq_weightedR
    (base : PeriodBridge N W) (d A : ℍ → ℂ) (hd_mdiff : MDiff d) (hA_mdiff : MDiff A)
    (U : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U)
    (hA_U : ∀ z ∈ U,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * d (ofComplex z) ^ 2 =
        A (ofComplex z))
    (τ : ℍ) :
    ydExt base d τ ^ 2 = weightedR W (A τ) (d τ) := by
  have hmd := mdiff_ydExt base d A hd_mdiff hA_mdiff U hU_closure hA_U
  have hYc := (analyticOnNhd_comp_of_mdiff hmd (τ : ℂ) τ.im_pos).continuousAt
  have hAc := (analyticOnNhd_comp_of_mdiff hA_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hdc := (analyticOnNhd_comp_of_mdiff hd_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hlhs_c : ContinuousAt (fun z ↦ (ydExt base d ∘ ofComplex) z ^ 2) (τ : ℂ) := hYc.pow 2
  have hrhs_c : ContinuousAt (fun z ↦ weightedR W ((A ∘ ofComplex) z) ((d ∘ ofComplex) z))
      (τ : ℂ) := by
    dsimp only [weightedR]
    exact ((((continuousAt_const.mul (hAc.pow 3)).add
      ((continuousAt_const.mul (hAc.pow 2)).mul (hdc.pow 2))).add
      ((continuousAt_const.mul hAc).mul (hdc.pow 4))).add
      (continuousAt_const.mul (hdc.pow 6)))
  have hU_eq : ∀ z ∈ U,
      (ydExt base d ∘ ofComplex) z ^ 2 = weightedR W ((A ∘ ofComplex) z) ((d ∘ ofComplex) z) := by
    intro z hz
    have hnot := (hA_U z hz).1
    simp only [Function.comp_apply, ydExt, hnot, ↓reduceIte]
    exact ydRaw_sq_eq_weightedR base d A hd_mdiff hA_mdiff U hU_closure hA_U hnot
  have : (𝓝[U] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_closure τ)
  have heq := tendsto_nhds_unique
    ((hlhs_c.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall hU_eq))
    (hrhs_c.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [Function.comp_apply, ofComplex_apply] using heq

/-- Wherever `d τ ≠ 0`, `𝓔_f(τ) ∉ Λ_W` (from `A` alone via `weierstrassPExcept`). -/
theorem eichler_notMem_of_d_ne_zero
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
  have hA_c := (analyticOnNhd_comp_of_mdiff hA_mdiff (τ : ℂ) τ.im_pos).continuousAt
  have hd_c := (analyticOnNhd_comp_of_mdiff hd_mdiff (τ : ℂ) τ.im_pos).continuousAt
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

/-- **General `DenomBridge` constructor from `A = x · d²` alone when `fr.T₀ = 0`**:
automatically builds `C = y · d³` by Riemann's removable singularity theorem and automatically
proves the Fricke cusp meromorphicity and rationality for both `A` and `C`. -/
@[no_expose] def DenomBridge.ofA_of_T0_zero
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (d A : ℍ → ℂ) (hd : IsGamma0Fn N ℚ d)
    (hA_mdiff : MDiff A)
    (hA_inv : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, A (γ • τ) = A τ)
    (hA_mer : MeromorphicAt (cuspFunction 1 A) 0)
    (hA_coeff : TauCeti.UpperHalfPlane.laurentQExpansion 1 A ∈ coeffSeries ℚ)
    (hd_ev : ∀ᶠ τ : ℍ in atImInfty, d τ ≠ 0)
    (hdf_ev : ∀ᶠ τ : ℍ in atImInfty, d (fricke N τ) ≠ 0)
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
  let C : ℍ → ℂ := cOfA base d A
  have hYd_mdiff : MDiff (ydExt base d) :=
    mdiff_ydExt base d A hd.mdiff hA_mdiff U hU_closure hA_U
  have hC_mdiff : MDiff C := by
    refine ((hYd_mdiff.sub ((mdifferentiable_const.mul hA_mdiff).mul hd.mdiff)).sub
      (mdifferentiable_const.mul (hd.mdiff.pow 3))).div mdifferentiable_const fun _ ↦ two_ne_zero
  have hC_inv : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, C (γ • τ) = C τ := fun γ hγ τ ↦ by
    dsimp only [C, cOfA]
    rw [ydExt_smul base d A hd hA_mdiff U hU_closure hA_U hγ τ, hA_inv γ hγ τ, hd.inv γ hγ τ]
  have hweq : ∀ τ : ℍ,
      C τ ^ 2 + (W.a₁ : ℂ) * A τ * C τ * d τ + (W.a₃ : ℂ) * C τ * d τ ^ 3 =
        A τ ^ 3 + (W.a₂ : ℂ) * A τ ^ 2 * d τ ^ 2 + (W.a₄ : ℂ) * A τ * d τ ^ 4 +
          (W.a₆ : ℂ) * d τ ^ 6 := fun τ ↦
    weighted_eq_of_sq_eq_weightedR W (A τ) (ydExt base d τ) (d τ)
      (ydExt_sq_eq_weightedR base d A hd.mdiff hA_mdiff U hU_closure hA_U τ)
  have hparam : ∀ τ : ℍ, d τ ≠ 0 →
      ∃ h : (W⁄ℂ).toAffine.Nonsingular (A τ / d τ ^ 2) (C τ / d τ ^ 3),
        base.param τ = .some (A τ / d τ ^ 2) (C τ / d τ ^ 3) h := by
    intro τ hdτ
    have hnot := eichler_notMem_of_d_ne_zero base d A hd.mdiff hA_mdiff U hU_closure hA_U hdτ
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
    · have hP := wp_sub_mul_d_sq_eq_A_of_notMem base d A hd.mdiff hA_mdiff U hU_closure hA_U hnot
      field_simp [pow_ne_zero 2 hdτ]
      linear_combination 12 * hP
    · have hYd : ydExt base d τ = ℘'[periodPair W] (eichler base.f τ) * d τ ^ 3 := by
        simp only [ydExt, hnot, ↓reduceIte, ydRaw]
      dsimp only [C, cOfA]
      rw [hYd]
      field_simp [pow_ne_zero 3 hdτ]
      ring
  have hC_mer_coeff : MeromorphicAt (cuspFunction 1 C) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C ∈ coeffSeries ℚ := by
    refine mer_and_coeff_rat_of_eventuallyEq ?_ hC₀_mer
    filter_upwards [hC₀_ev] with τ ⟨hnot, hC₀⟩
    dsimp only [C, cOfA]
    rw [show ydExt base d τ = ℘'[periodPair W] (eichler base.f τ) * d τ ^ 3 by
      simp only [ydExt, hnot, ↓reduceIte, ydRaw], hC₀]
    ring
  have hfr_ev : ∀ᶠ τ : ℍ in atImInfty,
      A (fricke N τ) = (A τ / (d τ * d τ)) * (d (fricke N τ) * d (fricke N τ)) ∧
      C (fricke N τ) =
        (((0 : ℚ) : ℂ) - C τ / (d τ * d τ * d τ) -
          (W.a₁ : ℂ) * (A τ / (d τ * d τ)) - (W.a₃ : ℂ)) *
        (d (fricke N τ) * d (fricke N τ) * d (fricke N τ)) := by
    filter_upwards [hd_ev, hdf_ev] with τ hdτ hdfτ
    obtain ⟨h1, e1⟩ := hparam τ hdτ
    obtain ⟨h2, e2⟩ := hparam (fricke N τ) hdfτ
    have hfr := fr.param_fricke τ
    have hrat0 : ratPointC W fr.T₀ = 0 := by
      rw [hT₀, ratPointC]
      exact Affine.Point.mapAlong_zero (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    rw [hrat0, add_zero, neg_one_zsmul, e1, e2, Affine.Point.neg_some,
      Affine.Point.some.injEq] at hfr
    obtain ⟨hx', hy'⟩ := hfr
    have ha1 : (W⁄ℂ).toAffine.a₁ = (W.a₁ : ℂ) := by simp [WeierstrassCurve.baseChange]
    have ha3 : (W⁄ℂ).toAffine.a₃ = (W.a₃ : ℂ) := by simp [WeierstrassCurve.baseChange]
    simp only [Affine.negY, ha1, ha3] at hy'
    have hdf2 := pow_ne_zero 2 hdfτ
    have hdf3 := pow_ne_zero 3 hdfτ
    constructor
    · have := congrArg (· * d (fricke N τ) ^ 2) hx'
      rw [div_mul_cancel₀ _ hdf2] at this
      simpa only [sq] using this
    · have := congrArg (· * d (fricke N τ) ^ 3) hy'
      rw [div_mul_cancel₀ _ hdf3] at this
      rw [this]
      push_cast
      ring
  have hd_mc : MeromorphicAt (cuspFunction 1 d) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 d ∈ coeffSeries ℚ := ⟨hd.mer, hd.coeff⟩
  have hdf_mc : MeromorphicAt (cuspFunction 1 (d ∘ fricke N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (d ∘ fricke N) ∈ coeffSeries ℚ :=
    ⟨hd.mer_fricke, hd.coeff_fricke⟩
  have hd2_mc := mer_and_coeff_rat_mul hd_mc hd_mc
  have hd3_mc := mer_and_coeff_rat_mul hd2_mc hd_mc
  have hdf2_mc := mer_and_coeff_rat_mul hdf_mc hdf_mc
  have hdf3_mc := mer_and_coeff_rat_mul hdf2_mc hdf_mc
  have hx_mc := mer_and_coeff_rat_div ⟨hA_mer, hA_coeff⟩ hd2_mc
  have hy_mc := mer_and_coeff_rat_div hC_mer_coeff hd3_mc
  have hAf_mc : MeromorphicAt (cuspFunction 1 (A ∘ fricke N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (A ∘ fricke N) ∈ coeffSeries ℚ :=
    mer_and_coeff_rat_of_eventuallyEq
      (by filter_upwards [hfr_ev] with τ hτ; exact hτ.1)
      (mer_and_coeff_rat_mul hx_mc hdf2_mc)
  have hCf_mc : MeromorphicAt (cuspFunction 1 (C ∘ fricke N)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (C ∘ fricke N) ∈ coeffSeries ℚ :=
    mer_and_coeff_rat_of_eventuallyEq
      (by filter_upwards [hfr_ev] with τ hτ; exact hτ.2)
      (mer_and_coeff_rat_mul
        (mer_and_coeff_rat_sub
          (mer_and_coeff_rat_sub
            (mer_and_coeff_rat_sub (mer_and_coeff_rat_const 0) hy_mc)
            (mer_and_coeff_rat_mul (mer_and_coeff_rat_const W.a₁) hx_mc))
          (mer_and_coeff_rat_const W.a₃))
        hdf3_mc)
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
          mer_fricke := hAf_mc.1
          coeff_fricke := hAf_mc.2 }
      hC :=
        { mdiff := hC_mdiff
          inv := hC_inv
          mer := hC_mer_coeff.1
          coeff := hC_mer_coeff.2
          mer_fricke := hCf_mc.1
          coeff_fricke := hCf_mc.2 }
      weighted_eq := hweq
      param_eq_some := hparam }

@[simp]
theorem DenomBridge.ofA_of_T0_zero_base
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (d A : ℍ → ℂ) (hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev U hU_closure hA_U C₀ hC₀_mer hC₀_ev) :
    (DenomBridge.ofA_of_T0_zero base fr hT₀ d A hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev
      U hU_closure hA_U C₀ hC₀_mer hC₀_ev).base = base := by rfl

@[simp]
theorem DenomBridge.ofA_of_T0_zero_d
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (d A : ℍ → ℂ) (hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev U hU_closure hA_U C₀ hC₀_mer hC₀_ev) :
    (DenomBridge.ofA_of_T0_zero base fr hT₀ d A hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev
      U hU_closure hA_U C₀ hC₀_mer hC₀_ev).d = d := by rfl

@[simp]
theorem DenomBridge.ofA_of_T0_zero_A
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (d A : ℍ → ℂ) (hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev U hU_closure hA_U C₀ hC₀_mer hC₀_ev) :
    (DenomBridge.ofA_of_T0_zero base fr hT₀ d A hd hA_mdiff hA_inv hA_mer hA_coeff hd_ev hdf_ev
      U hU_closure hA_U C₀ hC₀_mer hC₀_ev).A = A := by rfl

end BuildFromA

end TauTrack.HeegnerDenom
