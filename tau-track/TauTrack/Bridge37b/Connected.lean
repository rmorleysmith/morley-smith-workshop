/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Topology.DiscreteSubset
public import TauTrack.HeegnerBridge.Instances.GenusOneBridge

/-!
# The upper half-plane minus the zeros of a holomorphic function is connected

Let `V = {z ∈ ℂ : Im z > 0}`. A holomorphic function `g` on `V` that does not vanish identically has
a discrete, hence countable, zero set (the identity theorem), and `V` minus a countable set is
connected: `V` is the image of `ℂ` under the homeomorphism `z ↦ Re z + i·e^{Im z}`, and the
complement of a countable set in `ℂ ≅ ℝ²` is connected (Mathlib's
`Set.Countable.isConnected_compl_of_one_lt_rank`).

This is the domain on which a modular parametrisation with poles in `ℍ` can be continued: the
coordinates `x = G/F`, `y` of a parametrisation `X₀(N) → E` are holomorphic on `V` minus the zeros
of `F`, and an identity proved near `i∞` extends to all of it.

## Main results

* `isPreconnected_upper_diff_countable`: `V \ S` is preconnected for countable `S`.
* `countable_zeros_upper`: the zeros in `V` of a holomorphic `g ≢ 0` form a countable set.
* `isPreconnected_upper_setOf_ne_zero`: **`{z ∈ V : g z ≠ 0}` is preconnected.**
* `eventually_ne_zero_atImInfty`: a modular form of level `Γ₀(N)` with nonzero `q`-expansion does
  not vanish high in `ℍ`.
-/

@[expose] public section

open Complex Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace TauTrack.Bridge37b

/-! ### The upper half-plane as a homeomorphic image of `ℂ` -/

/-- `z ↦ Re z + i·e^{Im z}`, a bijection of `ℂ` onto the upper half-plane. -/
def upperExp (z : ℂ) : ℂ := (z.re : ℂ) + (Real.exp z.im : ℂ) * Complex.I

theorem re_upperExp (z : ℂ) : (upperExp z).re = z.re := by simp [upperExp]

theorem im_upperExp (z : ℂ) : (upperExp z).im = Real.exp z.im := by
  simp [upperExp, Complex.exp_ofReal_re]

theorem continuous_upperExp : Continuous upperExp := by
  unfold upperExp
  fun_prop

theorem upperExp_injective : Function.Injective upperExp := by
  intro z w h
  have h1 : z.re = w.re := by rw [← re_upperExp, h, re_upperExp]
  have h2 : Real.exp z.im = Real.exp w.im := by rw [← im_upperExp, h, im_upperExp]
  exact Complex.ext h1 (Real.exp_injective h2)

theorem range_upperExp : range upperExp = {z : ℂ | 0 < z.im} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    change 0 < (upperExp z).im
    rw [im_upperExp]
    exact Real.exp_pos z.im
  · intro hw
    refine ⟨⟨w.re, Real.log w.im⟩, ?_⟩
    apply Complex.ext
    · rw [re_upperExp]
    · rw [im_upperExp]
      exact Real.exp_log hw

/-- **The upper half-plane minus a countable set is preconnected.** -/
theorem isPreconnected_upper_diff_countable {S : Set ℂ} (hS : S.Countable) :
    IsPreconnected ({z : ℂ | 0 < z.im} \ S) := by
  have hc : (upperExp ⁻¹' S).Countable := hS.preimage upperExp_injective
  have hconn : IsConnected (upperExp ⁻¹' S)ᶜ :=
    hc.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have himg : upperExp '' (upperExp ⁻¹' S)ᶜ = {z : ℂ | 0 < z.im} \ S := by
    rw [← range_upperExp]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_range_self z, hz⟩
    · rintro ⟨⟨z, rfl⟩, hz⟩
      exact ⟨z, hz, rfl⟩
  rw [← himg]
  exact (hconn.image _ continuous_upperExp.continuousOn).isPreconnected

/-! ### The zeros of a holomorphic function -/

/-- The zeros in the upper half-plane of a holomorphic function that does not vanish identically
form a countable set. -/
theorem countable_zeros_upper {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.im})
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (hgz₀ : g z₀ ≠ 0) :
    (g ⁻¹' {0} ∩ {z : ℂ | 0 < z.im}).Countable := by
  have hV : IsConnected {z : ℂ | 0 < z.im} :=
    ⟨⟨z₀, hz₀⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  have hcod := hg.preimage_zero_mem_codiscreteWithin hgz₀ hz₀ hV
  have hdisc : IsDiscrete (g ⁻¹' {0} ∩ {z : ℂ | 0 < z.im}) :=
    isDiscrete_of_codiscreteWithin (by simpa [preimage_compl] using hcod)
  have := isDiscrete_iff_discreteTopology.mp hdisc
  have hcount : Countable (g ⁻¹' {0} ∩ {z : ℂ | 0 < z.im} : Set ℂ) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact Set.countable_coe_iff.mp hcount

/-- **The upper half-plane minus the zeros of a holomorphic `g ≢ 0` is preconnected.** -/
theorem isPreconnected_upper_setOf_ne_zero {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.im}) {z₀ : ℂ} (hz₀ : 0 < z₀.im) (hgz₀ : g z₀ ≠ 0) :
    IsPreconnected {z : ℂ | 0 < z.im ∧ g z ≠ 0} := by
  have h := isPreconnected_upper_diff_countable (countable_zeros_upper hg hz₀ hgz₀)
  have e : {z : ℂ | 0 < z.im} \ (g ⁻¹' {0} ∩ {z : ℂ | 0 < z.im}) =
      {z : ℂ | 0 < z.im ∧ g z ≠ 0} := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      exact ⟨hz, fun h0 ↦ hz0 ⟨h0, hz⟩⟩
    · rintro ⟨hz, hz0⟩
      exact ⟨hz, fun h0 ↦ hz0 h0.1⟩
  rwa [e] at h

/-! ### Nonvanishing high in `ℍ` -/

/-- **A modular form with nonzero `q`-expansion does not vanish high in `ℍ`.** -/
theorem eventually_ne_zero_atImInfty {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (hf : qExpansion 1 f ≠ 0) : ∀ᶠ τ : ℍ in atImInfty, f τ ≠ 0 := by
  have hper : Function.Periodic ((f : ℍ → ℂ) ∘ ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f
      (TauCeti.one_mem_strictPeriods_Gamma0_map N)
  have han : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero f one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map N)
  have hne_ev : ∀ᶠ q in 𝓝[≠] (0 : ℂ), cuspFunction 1 f q ≠ 0 := by
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exfalso
      apply hf
      ext m
      have h0' : cuspFunction 1 f =ᶠ[𝓝 0] 0 := h0
      rw [qExpansion_coeff, map_zero, h0'.iteratedDeriv_eq m]
      simp
    · exact h0
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
       Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
  filter_upwards [hq.eventually hne_ev] with τ hτ
  rwa [UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper] at hτ

end TauTrack.Bridge37b
