/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.Instances.GenusOneFricke
import all Mathlib.Data.Nat.Prime.Defs
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauTrack.BSDLadder.NewformHalfDiff
import all TauTrack.HeegnerBridge.Instances.GenusOneFricke
import all TauTrack.Szpiro.X0ElevenParametrization
import Aesop.Search.Queue
import TauCeti.Algebra.Prime.Basic
import TauCeti.Data.Nat.Pow
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Multiplicity
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauTrack.HeegnerBridge.Roots
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Algebra.GroupWithZero.Units.Basic
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.KolyvaginDeep.Main

/-!
# Generic `ModularBridge`, Fricke relation, and Eichler–Shimura for genus-one theta curves

Let `N` be a prime, `D : HalfDiffData N`, `P : Params`, `WZ : WeierstrassCurve ℤ`, and
`H : GenusOneCurve D P WZ` (such as `19a1` and `17a1` from `TauTrack.BSDLadder`).
Suppose further that the second quaternary lattice `D.b : EvenQuatGram N` admits an integral
Fricke isometry `Pᵀ * D.b.G * P = D.b.A` with `P ∈ GL₄(ℤ)`.

This module constructs, uniformly for every such curve:

* `eich_notMem_lattice`: `eich D τ ∉ (periodPair (WZ⁄ℚ)).lattice` for every `τ : ℍ`, via
  `CurveLift.exists_lift` on a high half-plane and a `3k` vs `≥ 3k + 1` analytic-order argument.
* `modularBridge`: the `ModularBridge N (WZ⁄ℚ)` whose coordinates lie in `IsGamma0Fn N (AwayInt 2)`.
* `frickeRelation`: `B.FrickeRelation (-1)` from the cusp-`0` leading coefficients of `gFrickeZ`
  and `hFrickeZ` and a rational torsion point `T₀`.
* `frobeniusTraceAt_baseChange_eq` and `sum_pointC_primitiveReps_eq`: the Eichler–Shimura Hecke
  relation `∑_{A ∈ primitiveReps ℓ} P(A • τ) = a_ℓ • P(τ)` at every good prime `ℓ ≠ N`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Filter Topology Set Matrix PowerSeries ModularForm WeierstrassCurve
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup
open TauCeti TauCeti.ModularForm TauCeti.IntegralLattice FixedDetMatrices HeckeRing.GL2
open TauTrack.Siegel TauTrack.BSDLadder TauTrack.BSDLadder.GenusOne
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence
open TauTrack.Szpiro TauTrack.Manin.LevelN TauTrack.Kolyvagin
open IsDedekindDomain IsLocalRing ValuativeRel
open scoped MatrixGroups Manifold PeriodPair LaurentSeries AdicCompletionExtension NumberField

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.HeegnerBridge.Instances

/-! ## Section 1: High-`Im` lift and global avoidance of the period lattice -/

section LatticeAvoidance

variable {N : ℕ} [NeZero N] [Fact N.Prime] {D : HalfDiffData N} {P : Params}
  {WZ : WeierstrassCurve ℤ}

theorem exists_lift_high (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] :
    ∃ R : ℝ, 0 < R ∧ ∀ τ : ℍ, R < τ.im →
      phiMF D.a D.b τ ≠ 0 ∧
      eich D τ ∉ (periodPair (curveQ WZ)).lattice ∧
      ℘[periodPair (curveQ WZ)] (eich D τ) =
        gMF D.a D.b P τ / fMF D.a D.b τ + ((curveQ WZ).b₂ : ℂ) / 12 ∧
      ℘'[periodPair (curveQ WZ)] (eich D τ) =
        2 * hMF D.a D.b P τ / (fMF D.a D.b τ ^ 2 * phiMF D.a D.b τ) := by
  set W := curveQ WZ
  set Λ := periodPair W
  obtain ⟨R, hRpos, hRphi⟩ := exists_im_phiMF_ne_zero D
  set U : Set ℂ := {z : ℂ | R < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt R).isPreconnected
  have hUpos : ∀ z ∈ U, 0 < z.im := fun z hz ↦ lt_trans hRpos hz
  have hof : ∀ z ∈ U, ((ofComplex z : ℍ) : ℂ) = z := fun z hz ↦
    coe_ofComplex_of_im_pos (hUpos z hz)
  have hphi_ne : ∀ z ∈ U, phiMF D.a D.b (ofComplex z) ≠ 0 := fun z hz ↦ by
    refine hRphi (ofComplex z) ?_
    change R < ((ofComplex z : ℍ) : ℂ).im
    rw [hof z hz]; exact hz
  have hf_ne : ∀ z ∈ U, fMF D.a D.b (ofComplex z) ≠ 0 := fun z hz ↦ by
    change phiMF D.a D.b (ofComplex z) *
      (phiMF D.a D.b (ofComplex z) * phiMF D.a D.b (ofComplex z)) ≠ 0
    exact mul_ne_zero (hphi_ne z hz) (mul_ne_zero (hphi_ne z hz) (hphi_ne z hz))
  let pFun : ℂ → ℂ := fun z ↦
    gMF D.a D.b P (ofComplex z) / fMF D.a D.b (ofComplex z) + (W.b₂ : ℂ) / 12
  let qFun : ℂ → ℂ := fun z ↦
    2 * hMF D.a D.b P (ofComplex z) /
      (fMF D.a D.b (ofComplex z) ^ 2 * phiMF D.a D.b (ofComplex z))
  let eFun : ℂ → ℂ := eich D ∘ ofComplex
  have hUsub : U ⊆ {z : ℂ | 0 < z.im} := fun z hz ↦ hUpos z hz
  have hgD : DifferentiableOn ℂ (gMF D.a D.b P ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (gMF D.a D.b P).holo').mono hUsub
  have hfD : DifferentiableOn ℂ (fMF D.a D.b ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (fMF D.a D.b).holo').mono hUsub
  have hhD : DifferentiableOn ℂ (hMF D.a D.b P ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (hMF D.a D.b P).holo').mono hUsub
  have hφD : DifferentiableOn ℂ (phiMF D.a D.b ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (phiMF D.a D.b).holo').mono hUsub
  have heD : DifferentiableOn ℂ eFun U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eich D)).mono hUsub
  have hpD : DifferentiableOn ℂ pFun U := (hgD.div hfD hf_ne).add (differentiableOn_const _)
  have hqD : DifferentiableOn ℂ qFun U :=
    ((differentiableOn_const _).mul hhD).div ((hfD.pow 2).mul hφD)
      fun z hz ↦ mul_ne_zero (pow_ne_zero 2 (hf_ne z hz)) (hphi_ne z hz)
  have hcurve : ∀ z ∈ U, qFun z ^ 2 = 4 * pFun z ^ 3 - Λ.g₂ * pFun z - Λ.g₃ := by
    intro z hz
    have h28 := weight28_apply H (ofComplex z)
    have hφ0 := hphi_ne z hz
    have hf0 := hf_ne z hz
    have hg2 : Λ.g₂ = (W.c₄ : ℂ) / 12 := periodPair_g₂ W
    have hg3 : Λ.g₃ = (W.c₆ : ℂ) / 216 := periodPair_g₃ W
    have hc2 : (P.c2 : ℂ) = (W.b₂ : ℂ) := by
      have hb : W.b₂ = (WZ.b₂ : ℚ) := by
        change (WZ.map (Int.castRingHom ℚ)).b₂ = _
        rw [WeierstrassCurve.map_b₂]; rfl
      rw [hb, H.b2]; push_cast; rfl
    have hc4 : (P.c4 : ℂ) = 2 * (W.b₄ : ℂ) := by
      have hb : W.b₄ = (WZ.b₄ : ℚ) := by
        change (WZ.map (Int.castRingHom ℚ)).b₄ = _
        rw [WeierstrassCurve.map_b₄]; rfl
      rw [hb, ← H.b4]; push_cast; ring
    have hc6 : (P.c6 : ℂ) = (W.b₆ : ℂ) := by
      have hb : W.b₆ = (WZ.b₆ : ℚ) := by
        change (WZ.map (Int.castRingHom ℚ)).b₆ = _
        rw [WeierstrassCurve.map_b₆]; rfl
      rw [hb, H.b6]; push_cast; rfl
    have hc4_def : (W.c₄ : ℂ) = (W.b₂ : ℂ) ^ 2 - 24 * (W.b₄ : ℂ) := by
      simp [WeierstrassCurve.c₄]
    have hc6_def : (W.c₆ : ℂ) =
        -((W.b₂ : ℂ) ^ 3) + 36 * (W.b₂ : ℂ) * (W.b₄ : ℂ) - 216 * (W.b₆ : ℂ) := by
      simp [WeierstrassCurve.c₆]
    simp only [pFun, qFun, hg2, hg3, hc4_def, hc6_def]
    rw [hc2, hc4, hc6] at h28
    field_simp [hφ0, hf0]
    linear_combination (12 ^ 3 * 216 : ℂ) * h28
  have hder : ∀ z ∈ U, deriv pFun z = deriv eFun z * qFun z := by
    intro z hz
    have hτ : ((ofComplex z : ℍ) : ℂ) = z := hof z hz
    have hfg : HasDerivAt (gMF D.a D.b P ∘ ofComplex)
        (2 * Real.pi * Complex.I * 𝒟 (⇑(gMF D.a D.b P)) (ofComplex z)) z := by
      have hd := (hgD.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
      have he := deriv_comp_ofComplex_eq (gMF D.a D.b P) (ofComplex z)
      rw [hτ] at he; rwa [he] at hd
    have hff : HasDerivAt (fMF D.a D.b ∘ ofComplex)
        (2 * Real.pi * Complex.I * 𝒟 (⇑(fMF D.a D.b)) (ofComplex z)) z := by
      have hd := (hfD.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
      have he := deriv_comp_ofComplex_eq (fMF D.a D.b) (ofComplex z)
      rw [hτ] at he; rwa [he] at hd
    have hpd : HasDerivAt pFun
        ((2 * Real.pi * Complex.I * 𝒟 (⇑(gMF D.a D.b P)) (ofComplex z) * fMF D.a D.b (ofComplex z) -
          gMF D.a D.b P (ofComplex z) * (2 * Real.pi * Complex.I * 𝒟 (⇑(fMF D.a D.b)) (ofComplex z))) /
          fMF D.a D.b (ofComplex z) ^ 2) z := by
      simpa [pFun] using (hfg.div hff (hf_ne z hz)).add_const ((W.b₂ : ℂ) / 12)
    have hed : deriv eFun z = 2 * Real.pi * Complex.I * D.cusp (ofComplex z) := by
      have he := deriv_comp_ofComplex_eq (eich D) (ofComplex z)
      rw [hτ, D_eich] at he; exact he
    have hh_eq : hMF D.a D.b P (ofComplex z) =
        fMF D.a D.b (ofComplex z) * 𝒟 (⇑(gMF D.a D.b P)) (ofComplex z) -
          gMF D.a D.b P (ofComplex z) * 𝒟 (⇑(fMF D.a D.b)) (ofComplex z) :=
      congrFun (coe_bracket 14 (by norm_num) (fMF D.a D.b) (gMF D.a D.b P)) (ofComplex z)
    rw [hpd.deriv, hed, show D.cusp (ofComplex z) = phiMF D.a D.b (ofComplex z) / 2 by
      rw [phiMF_eq_two_mul_cusp D]; ring]
    simp only [qFun, hh_eq]
    have hφ0 := hphi_ne z hz
    have hf0 := hf_ne z hz
    field_simp [hφ0, hf0]
  have he' : ∀ z ∈ U, deriv eFun z ≠ 0 := by
    intro z hz
    have he := deriv_comp_ofComplex_eq (eich D) (ofComplex z)
    rw [hof z hz, D_eich] at he
    rw [he]
    have hc0 : D.cusp (ofComplex z) ≠ 0 := fun h0 ↦
      hphi_ne z hz (by rw [phiMF_eq_two_mul_cusp D, h0, mul_zero])
    exact mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) hc0
  have hmer_x : MeromorphicAt (cuspFunction 1 (fun τ ↦ gMF D.a D.b P τ / fMF D.a D.b τ)) 0 := by
    have han_g := ModularFormClass.analyticAt_cuspFunction_zero (gMF D.a D.b P) one_pos
      (one_mem_strictPeriods_Gamma0_map N)
    have han_f := ModularFormClass.analyticAt_cuspFunction_zero (fMF D.a D.b) one_pos
      (one_mem_strictPeriods_Gamma0_map N)
    refine (han_g.meromorphicAt.div han_f.meromorphicAt).congr ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    change cuspFunction 1 (⇑(gMF D.a D.b P)) q / cuspFunction 1 (⇑(fMF D.a D.b)) q = _
    rw [UpperHalfPlane.cuspFunction_of_ne_zero hq, UpperHalfPlane.cuspFunction_of_ne_zero hq,
      UpperHalfPlane.cuspFunction_of_ne_zero hq]
  have hord_x :
      meromorphicOrderAt (cuspFunction 1 (fun τ ↦ gMF D.a D.b P τ / fMF D.a D.b τ)) 0 = (-2 : ℤ) := by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmer_x]
    have han_g := ModularFormClass.analyticAt_cuspFunction_zero (gMF D.a D.b P) one_pos
      (one_mem_strictPeriods_Gamma0_map N)
    have han_f := ModularFormClass.analyticAt_cuspFunction_zero (fMF D.a D.b) one_pos
      (one_mem_strictPeriods_Gamma0_map N)
    rw [show (fun τ ↦ gMF D.a D.b P τ / fMF D.a D.b τ) = (⇑(gMF D.a D.b P)) / (⇑(fMF D.a D.b)) from rfl,
      TauCeti.UpperHalfPlane.laurentQExpansion_div han_g.meromorphicAt han_f.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_g,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt han_f,
      ← map_gZ, ← map_fZ]
    set gC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) (gZ D.a D.b P)
    set fC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) (fZ D.a D.b)
    have hord_g : (gC : LaurentSeries ℂ).orderTop = ((1 : ℤ) : WithTop ℤ) :=
      orderTop_powerSeries_coe_eq (d := 1)
        (fun k hk ↦ by
          have hk0 : k = 0 := by omega
          subst hk0
          simp [gC, PowerSeries.coeff_map, coeff_zero_gZ])
        (by
          simp only [gC, PowerSeries.coeff_map, coeff_one_gZ P D.coeff_one_phiZ, H.gd]
          norm_num)
    have hord_f : (fC : LaurentSeries ℂ).orderTop = ((3 : ℤ) : WithTop ℤ) :=
      orderTop_powerSeries_coe_eq (d := 3)
        (fun k hk ↦ by simp [fC, PowerSeries.coeff_map, coeff_lt_fZ hk])
        (by
          simp only [fC, PowerSeries.coeff_map, coeff_three_fZ D.coeff_one_phiZ]
          norm_num)
    have hfC_ne : (fC : LaurentSeries ℂ) ≠ 0 :=
      HahnSeries.orderTop_ne_top.mp (by rw [hord_f]; exact WithTop.coe_ne_top)
    have hmul_gf : ((gC : LaurentSeries ℂ) / (fC : LaurentSeries ℂ)) * (fC : LaurentSeries ℂ) =
        (gC : LaurentSeries ℂ) := div_mul_cancel₀ _ hfC_ne
    have hord_mul := congrArg HahnSeries.orderTop hmul_gf
    rw [HahnSeries.orderTop_mul, hord_f, hord_g] at hord_mul
    cases hq : ((gC : LaurentSeries ℂ) / (fC : LaurentSeries ℂ)).orderTop with
    | top => rw [hq] at hord_mul; simp at hord_mul
    | coe m =>
      rw [hq] at hord_mul
      have hm : m + 3 = 1 := WithTop.coe_inj.mp hord_mul
      exact congrArg (WithTop.some : ℤ → WithTop ℤ) (by omega)
  have hp_tendsto : Tendsto (fun τ : ℍ ↦ gMF D.a D.b P τ / fMF D.a D.b τ + (W.b₂ : ℂ) / 12)
      atImInfty (Bornology.cobounded ℂ) := by
    have h1 := tendsto_cobounded_of_meromorphicOrderAt_neg (by rw [hord_x]; decide)
    have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
         Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
    have hper_div : Function.Periodic ((fun τ ↦ gMF D.a D.b P τ / fMF D.a D.b τ) ∘ ofComplex) 1 := by
      have hpg := SlashInvariantFormClass.periodic_comp_ofComplex (gMF D.a D.b P)
        (one_mem_strictPeriods_Gamma0_map N)
      have hpf := SlashInvariantFormClass.periodic_comp_ofComplex (fMF D.a D.b)
        (one_mem_strictPeriods_Gamma0_map N)
      intro z
      change gMF D.a D.b P (ofComplex (z + 1)) / fMF D.a D.b (ofComplex (z + 1)) =
        gMF D.a D.b P (ofComplex z) / fMF D.a D.b (ofComplex z)
      have hg1 : gMF D.a D.b P (ofComplex (z + 1)) = gMF D.a D.b P (ofComplex z) := by
        simpa [Complex.ofReal_one] using hpg z
      have hf1 : fMF D.a D.b (ofComplex (z + 1)) = fMF D.a D.b (ofComplex z) := by
        simpa [Complex.ofReal_one] using hpf z
      rw [hg1, hf1]
    have h2 : Tendsto (fun τ : ℍ ↦ gMF D.a D.b P τ / fMF D.a D.b τ) atImInfty
        (Bornology.cobounded ℂ) :=
      (h1.comp hq).congr fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper_div
    rw [← tendsto_norm_atTop_iff_cobounded] at h2 ⊢
    have hle : ∀ τ : ℍ, ‖gMF D.a D.b P τ / fMF D.a D.b τ‖ - ‖(W.b₂ : ℂ) / 12‖ ≤
        ‖gMF D.a D.b P τ / fMF D.a D.b τ + (W.b₂ : ℂ) / 12‖ := fun τ ↦ by
      have htri := norm_sub_le (gMF D.a D.b P τ / fMF D.a D.b τ + (W.b₂ : ℂ) / 12) ((W.b₂ : ℂ) / 12)
      rw [add_sub_cancel_right] at htri
      linarith
    exact tendsto_atTop_mono hle (h2.atTop_add tendsto_const_nhds)
  obtain ⟨z₀, hz₀U, hq₀⟩ : ∃ z₀ ∈ U, qFun z₀ ≠ 0 := by
    have hcubic : Tendsto (fun w : ℂ ↦ ‖4 * w ^ 3 - Λ.g₂ * w - Λ.g₃‖) (Bornology.cobounded ℂ) atTop := by
      have hev : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, ‖w‖ ^ 3 ≤ ‖4 * w ^ 3 - Λ.g₂ * w - Λ.g₃‖ := by
        have hM : ∀ᶠ w : ℂ in Bornology.cobounded ℂ,
            max 1 (‖Λ.g₂‖ + ‖Λ.g₃‖ + 1) ≤ ‖w‖ :=
          (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id).eventually_ge_atTop _
        filter_upwards [hM] with w hw
        have hw1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hw
        have hwM : ‖Λ.g₂‖ + ‖Λ.g₃‖ + 1 ≤ ‖w‖ := le_trans (le_max_right _ _) hw
        have htri1 := norm_sub_norm_le (4 * w ^ 3) (Λ.g₂ * w + Λ.g₃)
        have htri2 := norm_add_le (Λ.g₂ * w) Λ.g₃
        have h1 : ‖4 * w ^ 3‖ = 4 * ‖w‖ ^ 3 := by simp
        have h2 : ‖Λ.g₂ * w‖ = ‖Λ.g₂‖ * ‖w‖ := norm_mul _ _
        have h3 : ‖4 * w ^ 3 - (Λ.g₂ * w + Λ.g₃)‖ = ‖4 * w ^ 3 - Λ.g₂ * w - Λ.g₃‖ := by
          congr 1; ring
        rw [h3, h1] at htri1
        have hsq : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith
        have hcb : ‖w‖ ^ 2 ≤ ‖w‖ ^ 3 := by nlinarith
        nlinarith [norm_nonneg Λ.g₂, norm_nonneg Λ.g₃]
      have hpow : Tendsto (fun w : ℂ ↦ ‖w‖ ^ 3) (Bornology.cobounded ℂ) atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
          (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id)
      exact tendsto_atTop_mono' _ hev hpow
    have hcomp := (hcubic.comp hp_tendsto).eventually_gt_atTop (0 : ℝ)
    obtain ⟨τ₀, hτ₀_pos, hτ₀_im⟩ := (hcomp.and (eventually_im_gt R)).exists
    refine ⟨(τ₀ : ℂ), hτ₀_im, ?_⟩
    intro hq0
    have hsq := hcurve (τ₀ : ℂ) hτ₀_im
    rw [hq0, zero_pow two_ne_zero] at hsq
    have hnorm0 : ‖4 * pFun (τ₀ : ℂ) ^ 3 - Λ.g₂ * pFun (τ₀ : ℂ) - Λ.g₃‖ = 0 := by
      rw [← hsq, _root_.norm_zero]
    have hp_eq : pFun (τ₀ : ℂ) = gMF D.a D.b P τ₀ / fMF D.a D.b τ₀ + (W.b₂ : ℂ) / 12 := by
      simp [pFun, ofComplex_apply]
    rw [hp_eq] at hnorm0
    dsimp only [Function.comp_apply] at hτ₀_pos
    linarith [hτ₀_pos]
  obtain ⟨c, hc⟩ := CurveLift.exists_lift Λ hUo hUc hpD heD hcurve hder he' hz₀U
    (hqD.differentiableAt (hUo.mem_nhds hz₀U)).continuousAt hq₀
  have hcΛ : c ∈ Λ.lattice := by
    by_contra hcn
    have h0 : Tendsto (fun τ : ℍ ↦ eich D τ + c) atImInfty (𝓝 c) := by
      simpa using (tendsto_eich D).add_const c
    have h1 := ((Λ.analyticOnNhd_weierstrassP c hcn).continuousAt.tendsto.comp h0).norm
    have hev : ∀ᶠ τ : ℍ in atImInfty,
        ‖℘[Λ] (eich D τ + c)‖ = ‖gMF D.a D.b P τ / fMF D.a D.b τ + (W.b₂ : ℂ) / 12‖ := by
      filter_upwards [eventually_im_gt R] with τ hτ
      have h := (hc (τ : ℂ) hτ).2.1
      simp only [eFun, pFun, Function.comp_apply, ofComplex_apply] at h
      rw [h]
    have h2 : Tendsto (fun τ : ℍ ↦ ‖gMF D.a D.b P τ / fMF D.a D.b τ + (W.b₂ : ℂ) / 12‖)
        atImInfty (𝓝 ‖℘[Λ] c‖) := h1.congr' hev
    exact not_tendsto_atTop_of_tendsto_nhds h2 (tendsto_norm_atTop_iff_cobounded.mpr hp_tendsto)
  refine ⟨R, hRpos, fun τ hτ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hc (τ : ℂ) hτ
  simp only [eFun, pFun, qFun, Function.comp_apply, ofComplex_apply] at h1 h2 h3
  refine ⟨hRphi τ hτ, fun hmem ↦ h1 (add_mem hmem hcΛ), ?_, ?_⟩
  · exact (Λ.weierstrassP_add_coe (eich D τ) ⟨c, hcΛ⟩).symm.trans h2
  · exact (Λ.derivWeierstrassP_add_coe (eich D τ) ⟨c, hcΛ⟩).symm.trans h3

/-- Auxiliary analytic-order lower bound `k - 1 ≤ analyticOrderAt (gMF ∘ ofComplex) z₁` when
`analyticOrderAt (phiMF ∘ ofComplex) z₁ = k ≥ 1`. -/
private theorem analyticOrderAt_gF_ge {N : ℕ} [NeZero N] (D : HalfDiffData N) (P : Params)
    {z₁ : ℂ} (hz₁U : 0 < z₁.im) {k : ℕ} (hkpos : 0 < k)
    (hk_eq : analyticOrderAt (⇑(phiMF D.a D.b) ∘ ofComplex) z₁ = (k : ℕ∞)) :
    ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (⇑(gMF D.a D.b P) ∘ ofComplex) z₁ := by
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let φF : ℂ → ℂ := phiMF D.a D.b ∘ ofComplex
  let gF : ℂ → ℂ := gMF D.a D.b P ∘ ofComplex
  let aF : ℂ → ℂ := D.a.thetaForm ∘ ofComplex
  have hφU : AnalyticOnNhd ℂ φF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (phiMF D.a D.b).holo').analyticOnNhd hUo
  have haU : AnalyticOnNhd ℂ aF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp D.a.thetaForm.holo').analyticOnNhd hUo
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hg_ev : gF =ᶠ[𝓝 z₁] fun w ↦
      ((P.α : ℂ) * φF w ^ 3 + (P.β : ℂ) * (aF w * φF w ^ 2) +
        (P.γ : ℂ) * (aF w ^ 2 * φF w)) +
      (P.δ : ℂ) * ((2 * Real.pi * Complex.I)⁻¹ * (φF w * deriv aF w - aF w * deriv φF w)) := by
    filter_upwards [hUo.mem_nhds hz₁U] with w hw
    have hofw : ((ofComplex w : ℍ) : ℂ) = w := coe_ofComplex_of_im_pos hw
    have hDa : deriv aF w = 2 * Real.pi * Complex.I * 𝒟 (⇑D.a.thetaForm) (ofComplex w) := by
      have h := deriv_comp_ofComplex_eq D.a.thetaForm (ofComplex w)
      rwa [hofw] at h
    have hDφ : deriv φF w = 2 * Real.pi * Complex.I * 𝒟 (⇑(phiMF D.a D.b)) (ofComplex w) := by
      have h := deriv_comp_ofComplex_eq (phiMF D.a D.b) (ofComplex w)
      rwa [hofw] at h
    have hDb : 𝒟 (⇑D.b.thetaForm) (ofComplex w) =
        𝒟 (⇑D.a.thetaForm) (ofComplex w) - 𝒟 (⇑(phiMF D.a D.b)) (ofComplex w) := by
      have hsub : (⇑(phiMF D.a D.b) ∘ ofComplex) =
          (⇑D.a.thetaForm ∘ ofComplex) - (⇑D.b.thetaForm ∘ ofComplex) := by
        funext y; rfl
      have hd1 := (haU w hw).differentiableAt
      have hd2 := (UpperHalfPlane.mdifferentiable_iff.mp D.b.thetaForm.holo').differentiableAt
        (hUo.mem_nhds hw)
      have hdφ : deriv φF w = deriv aF w - deriv (⇑D.b.thetaForm ∘ ofComplex) w := by
        change deriv (⇑(phiMF D.a D.b) ∘ ofComplex) w = _
        rw [hsub]
        exact deriv_sub hd1 hd2
      have hDb' : deriv (⇑D.b.thetaForm ∘ ofComplex) w =
          2 * Real.pi * Complex.I * 𝒟 (⇑D.b.thetaForm) (ofComplex w) := by
        have h := deriv_comp_ofComplex_eq D.b.thetaForm (ofComplex w)
        rwa [hofw] at h
      rw [hDa, hDφ, hDb'] at hdφ
      apply mul_left_cancel₀ h2pi
      linear_combination hdφ
    have hw_eq : wMF D.a D.b (ofComplex w) =
        (2 * Real.pi * Complex.I)⁻¹ * (φF w * deriv aF w - aF w * deriv φF w) := by
      have hbr := congrFun (coe_bracket 6 (by norm_num) D.a.thetaForm D.b.thetaForm) (ofComplex w)
      change wMF D.a D.b (ofComplex w) =
        D.a.thetaForm (ofComplex w) * 𝒟 (⇑D.b.thetaForm) (ofComplex w) -
          D.b.thetaForm (ofComplex w) * 𝒟 (⇑D.a.thetaForm) (ofComplex w) at hbr
      have hb_eq : D.b.thetaForm (ofComplex w) = aF w - φF w := by
        change D.b.thetaForm (ofComplex w) =
          D.a.thetaForm (ofComplex w) - (D.a.thetaForm (ofComplex w) - D.b.thetaForm (ofComplex w))
        ring
      rw [hbr, hDb, hb_eq, hDa, hDφ]
      change aF w * _ - _ = _
      field_simp [h2pi]
      ring
    change (P.α : ℂ) * (φF w * (φF w * φF w)) +
        (P.β : ℂ) * (aF w * (φF w * φF w)) +
        (P.γ : ℂ) * ((aF w * aF w) * φF w) +
        (P.δ : ℂ) * wMF D.a D.b (ofComplex w) = _
    rw [hw_eq]
    ring
  rw [analyticOrderAt_congr hg_ev]
  have hle_k : ((k - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := by norm_cast; omega
  have hφ_ge : ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt φF z₁ := hk_eq ▸ hle_k
  have hφ2_ge : ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ φF w ^ 2) z₁ := by
    change _ ≤ analyticOrderAt (φF ^ 2) z₁
    rw [analyticOrderAt_pow (hφU z₁ hz₁U), hk_eq, nsmul_eq_mul]; norm_cast; omega
  have hφ3_ge : ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ φF w ^ 3) z₁ := by
    change _ ≤ analyticOrderAt (φF ^ 3) z₁
    rw [analyticOrderAt_pow (hφU z₁ hz₁U), hk_eq, nsmul_eq_mul]; norm_cast; omega
  have hDφ_ge : ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (deriv φF) z₁ := by
    have hφ0 : φF z₁ = 0 :=
      (AnalyticAt.analyticOrderAt_ne_zero (hφU z₁ hz₁U)).mp
        (by rw [hk_eq]; exact_mod_cast hkpos.ne')
    have h1 := AnalyticAt.analyticOrderAt_deriv_add_one (hφU z₁ hz₁U)
    have hsub : (fun y ↦ φF y - φF z₁) = φF := by funext y; simp [hφ0]
    rw [hsub, hk_eq] at h1
    have h2 : analyticOrderAt (deriv φF) z₁ = ((k - 1 : ℕ) : ℕ∞) := by
      cases h : analyticOrderAt (deriv φF) z₁ with
      | top => rw [h] at h1; simp at h1
      | coe m =>
        rw [h] at h1
        norm_cast at h1 ⊢
        omega
    exact h2.ge
  have hmul_ge : ∀ {f₁ f₂ : ℂ → ℂ}, AnalyticAt ℂ f₁ z₁ → AnalyticAt ℂ f₂ z₁ →
      ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f₂ z₁ →
      ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ f₁ w * f₂ w) z₁ :=
    fun {f₁ f₂} hf₁ hf₂ h2 ↦ by
      change _ ≤ analyticOrderAt (f₁ * f₂) z₁
      rw [analyticOrderAt_mul hf₁ hf₂]
      exact le_trans h2 le_add_self
  have hconst_ge : ∀ (c : ℂ) {f : ℂ → ℂ}, AnalyticAt ℂ f z₁ →
      ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f z₁ →
      ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ c * f w) z₁ := fun c f hf h ↦ by
    by_cases hc0 : c = 0
    · simp [hc0]
    · change _ ≤ analyticOrderAt ((fun _ ↦ c) * f) z₁
      rw [analyticOrderAt_mul analyticAt_const hf,
        (AnalyticAt.analyticOrderAt_eq_zero analyticAt_const).mpr hc0, zero_add]
      exact h
  refine le_trans ?_ (le_analyticOrderAt_add (z₀ := z₁))
  refine le_min ?_ ?_
  · refine le_trans ?_ (le_analyticOrderAt_add (z₀ := z₁))
    refine le_min ?_ ?_
    · refine le_trans ?_ (le_analyticOrderAt_add (z₀ := z₁))
      refine le_min ?_ ?_
      · exact hconst_ge _ ((hφU z₁ hz₁U).pow 3) hφ3_ge
      · exact hconst_ge _ ((haU z₁ hz₁U).mul ((hφU z₁ hz₁U).pow 2))
          (hmul_ge (haU z₁ hz₁U) ((hφU z₁ hz₁U).pow 2) hφ2_ge)
    · exact hconst_ge _ (((haU z₁ hz₁U).pow 2).mul (hφU z₁ hz₁U))
        (hmul_ge ((haU z₁ hz₁U).pow 2) (hφU z₁ hz₁U) hφ_ge)
  · refine hconst_ge _ (analyticAt_const.mul
      (((hφU z₁ hz₁U).mul (haU z₁ hz₁U).deriv).sub ((haU z₁ hz₁U).mul (hφU z₁ hz₁U).deriv))) ?_
    refine hconst_ge _ (((hφU z₁ hz₁U).mul (haU z₁ hz₁U).deriv).sub
      ((haU z₁ hz₁U).mul (hφU z₁ hz₁U).deriv)) ?_
    refine le_trans ?_ (le_analyticOrderAt_sub (z₀ := z₁))
    refine le_min ?_ ?_
    · change _ ≤ analyticOrderAt (φF * deriv aF) z₁
      rw [analyticOrderAt_mul (hφU z₁ hz₁U) (haU z₁ hz₁U).deriv]
      exact le_trans hφ_ge le_self_add
    · exact hmul_ge (haU z₁ hz₁U) (hφU z₁ hz₁U).deriv hDφ_ge

private theorem eich_notMem_lattice_first (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] :
    ∀ τ : ℍ, eich D τ ∉ (periodPair (curveQ WZ)).lattice ∧
      fMF D.a D.b τ * (℘[periodPair (curveQ WZ)] (eich D τ) - ((curveQ WZ).b₂ : ℂ) / 12) =
        gMF D.a D.b P τ := by
  set W := curveQ WZ
  set Λ := periodPair W
  obtain ⟨R, hRpos, hR⟩ := exists_lift_high H
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hopenL : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  let eF : ℂ → ℂ := eich D ∘ ofComplex
  let φF : ℂ → ℂ := phiMF D.a D.b ∘ ofComplex
  let fF : ℂ → ℂ := fMF D.a D.b ∘ ofComplex
  let gF : ℂ → ℂ := gMF D.a D.b P ∘ ofComplex
  have heU : AnalyticOnNhd ℂ eF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eich D)).analyticOnNhd hUo
  have hφU : AnalyticOnNhd ℂ φF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (phiMF D.a D.b).holo').analyticOnNhd hUo
  have hfU : AnalyticOnNhd ℂ fF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (fMF D.a D.b).holo').analyticOnNhd hUo
  have hgU : AnalyticOnNhd ℂ gF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (gMF D.a D.b P).holo').analyticOnNhd hUo
  set S : Set ℂ :=
    {z | ∀ᶠ w in 𝓝 z, w ∈ U ∧ eF w ∉ Λ.lattice ∧
      fF w * (℘[Λ] (eF w) - (W.b₂ : ℂ) / 12) = gF w}
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hz₀_mem : ((R + 1 : ℝ) : ℂ) * Complex.I ∈ U ∩ S := by
    have him : R < (((R + 1 : ℝ) : ℂ) * Complex.I).im := by simp
    refine ⟨lt_trans hRpos him, ?_⟩
    have hopenR : IsOpen {w : ℂ | R < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopenR.mem_nhds him] with w hw
    have hwpos : 0 < w.im := lt_trans hRpos hw
    have hof : ((ofComplex w : ℍ) : ℂ) = w := coe_ofComplex_of_im_pos hwpos
    have hw_im : R < (ofComplex w : ℍ).im := by change R < ((ofComplex w : ℍ) : ℂ).im; rwa [hof]
    obtain ⟨hφne, hnot, hwp, -⟩ := hR (ofComplex w) hw_im
    have hfne : fF w ≠ 0 := by
      change phiMF D.a D.b (ofComplex w) *
        (phiMF D.a D.b (ofComplex w) * phiMF D.a D.b (ofComplex w)) ≠ 0
      exact mul_ne_zero hφne (mul_ne_zero hφne hφne)
    refine ⟨hwpos, hnot, ?_⟩
    change fMF D.a D.b (ofComplex w) * (℘[periodPair (curveQ WZ)] (eich D (ofComplex w)) -
        ((curveQ WZ).b₂ : ℂ) / 12) = gMF D.a D.b P (ofComplex w)
    rw [hwp, add_sub_cancel_right]
    exact mul_div_cancel₀ _ hfne
  have hUS : U ⊆ S := by
    refine hUc.subset_of_closure_inter_subset hSo ⟨_, hz₀_mem⟩ ?_
    rintro z₁ ⟨hz₁S, hz₁U⟩
    by_cases hmem : eF z₁ ∈ Λ.lattice
    · exfalso
      set l : ℂ := eF z₁
      let δ : ℂ → ℂ := fun w ↦ eF w - l
      let u : ℂ → ℂ := fun w ↦ 1 + δ w ^ 2 * (Λ.weierstrassPExcept 0 (δ w) - (W.b₂ : ℂ) / 12)
      have hδA : AnalyticAt ℂ δ z₁ := (heU z₁ hz₁U).sub analyticAt_const
      have hδ0 : δ z₁ = 0 := sub_self l
      have hPex : AnalyticAt ℂ (fun w ↦ Λ.weierstrassPExcept 0 (δ w)) z₁ := by
        have h1 := Λ.analyticAt_weierstrassPExcept (0 : ℂ)
        nth_rewrite 2 [← hδ0] at h1
        exact AnalyticAt.comp (g := Λ.weierstrassPExcept 0) (f := δ) h1 hδA
      have huA : AnalyticAt ℂ u z₁ :=
        analyticAt_const.add ((hδA.pow 2).mul (hPex.sub analyticAt_const))
      have hu1 : u z₁ = 1 := by simp [u, hδ0]
      have hV_nhds : {w | w ∈ U ∧ AnalyticAt ℂ (fun y ↦ Λ.weierstrassPExcept 0 (δ y)) w} ∈ 𝓝 z₁ :=
        Filter.Eventually.and (hUo.mem_nhds hz₁U) hPex.eventually_analyticAt
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
      have hLHS_an : AnalyticOnNhd ℂ (fun w ↦ fF w * u w) (Metric.ball z₁ ε) := fun w hw ↦
        (hfU w (hball hw).1).mul
          (analyticAt_const.add ((((heU w (hball hw).1).sub analyticAt_const).pow 2).mul
            ((hball hw).2.sub analyticAt_const)))
      have hRHS_an : AnalyticOnNhd ℂ (fun w ↦ δ w ^ 2 * gF w) (Metric.ball z₁ ε) := fun w hw ↦
        (((heU w (hball hw).1).sub analyticAt_const).pow 2).mul (hgU w (hball hw).1)
      obtain ⟨z₂, hz₂B, hz₂S⟩ :=
        (mem_closure_iff.mp hz₁S) _ Metric.isOpen_ball (Metric.mem_ball_self hε)
      have hz₂_eq : (fun w ↦ fF w * u w) =ᶠ[𝓝 z₂] (fun w ↦ δ w ^ 2 * gF w) := by
        filter_upwards [hz₂S] with w ⟨_, hwnot, hweq⟩
        have hδw_ne : δ w ≠ 0 := fun h0 ↦ hwnot (by
          have : eF w = l := sub_eq_zero.mp h0
          rwa [this])
        have hwp_eq : ℘[Λ] (eF w) = (δ w ^ 2)⁻¹ + Λ.weierstrassPExcept 0 (δ w) := by
          have h1 : ℘[Λ] (eF w) = ℘[Λ] (δ w) := by
            have hadd : δ w + ((⟨l, hmem⟩ : Λ.lattice) : ℂ) = eF w := sub_add_cancel (eF w) l
            rw [← hadd, Λ.weierstrassP_add_coe (δ w) ⟨l, hmem⟩]
          have h2 := Λ.weierstrassPExcept_add ⟨0, Λ.lattice.zero_mem⟩ (δ w)
          simp only [sub_zero, one_div] at h2
          rw [h1, ← h2]
          simp [add_comm]
        have hu_eq : u w = δ w ^ 2 * (℘[Λ] (eF w) - (W.b₂ : ℂ) / 12) := by
          simp only [u, hwp_eq]
          field_simp [hδw_ne]
          ring
        rw [hu_eq]
        linear_combination δ w ^ 2 * hweq
      have hglob_ball := hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an
        (convex_ball z₁ ε).isPreconnected hz₂B hz₂_eq
      have hev_z1 : (fun w ↦ fF w * u w) =ᶠ[𝓝 z₁] (fun w ↦ δ w ^ 2 * gF w) :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds z₁ hε) hglob_ball
      have hφ_ord_ne_top : analyticOrderAt φF z₁ ≠ ⊤ := by
        intro htop
        have h0_ev : φF =ᶠ[𝓝 z₁] 0 := (_root_.analyticOrderAt_eq_top).mp htop
        have h0_U := hφU.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hz₁U h0_ev
        have hpt : ((R + 1 : ℝ) : ℂ) * Complex.I ∈ U := lt_trans hRpos (by simp)
        have hzero := h0_U hpt
        have him : R < (ofComplex (((R + 1 : ℝ) : ℂ) * Complex.I) : ℍ).im := by
          change R < ((ofComplex (((R + 1 : ℝ) : ℂ) * Complex.I) : ℍ) : ℂ).im
          rw [coe_ofComplex_of_im_pos hpt]; simp
        exact (hR _ him).1 hzero
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hφ_ord_ne_top
      have hk_eq : analyticOrderAt φF z₁ = (k : ℕ∞) := hk.symm
      have hf_eq_pow : ∀ w, fF w = φF w ^ 3 := fun w ↦ by
        change phiMF D.a D.b (ofComplex w) *
          (phiMF D.a D.b (ofComplex w) * phiMF D.a D.b (ofComplex w)) =
          phiMF D.a D.b (ofComplex w) ^ 3
        ring
      have hord_LHS : analyticOrderAt (fun w ↦ fF w * u w) z₁ = ((3 * k : ℕ) : ℕ∞) := by
        change analyticOrderAt (fF * u) z₁ = _
        rw [analyticOrderAt_mul (hfU z₁ hz₁U) huA,
          show fF = φF ^ 3 from funext hf_eq_pow,
          analyticOrderAt_pow (hφU z₁ hz₁U), hk_eq,
          (AnalyticAt.analyticOrderAt_eq_zero huA).mpr (by rw [hu1]; exact one_ne_zero), add_zero]
        norm_cast
      have hδ_deriv_eq : deriv δ =ᶠ[𝓝 z₁] fun w ↦ (Real.pi * Complex.I) * φF w := by
        filter_upwards [hUo.mem_nhds hz₁U] with w hw
        have hd : deriv δ w = deriv eF w := deriv_sub_const l
        rw [hd]
        have he := deriv_comp_ofComplex_eq (eich D) (ofComplex w)
        rw [coe_ofComplex_of_im_pos hw, D_eich] at he
        rw [he, show D.cusp (ofComplex w) = phiMF D.a D.b (ofComplex w) / 2 by
          rw [phiMF_eq_two_mul_cusp D]; ring]
        change _ = (Real.pi * Complex.I) * phiMF D.a D.b (ofComplex w)
        ring
      have hord_δ : analyticOrderAt δ z₁ = ((k + 1 : ℕ) : ℕ∞) := by
        have h1 := AnalyticAt.analyticOrderAt_deriv_add_one hδA
        have hsub : (fun y ↦ δ y - δ z₁) = δ := by funext y; simp [hδ0]
        rw [hsub] at h1
        rw [← h1, analyticOrderAt_congr hδ_deriv_eq]
        change analyticOrderAt ((fun _ ↦ (Real.pi * Complex.I : ℂ)) * φF) z₁ + 1 = _
        rw [analyticOrderAt_mul analyticAt_const (hφU z₁ hz₁U),
          (AnalyticAt.analyticOrderAt_eq_zero analyticAt_const).mpr
            (by simp [Real.pi_ne_zero, Complex.I_ne_zero]),
          zero_add, hk_eq]
        norm_cast
      have hord_δ2 : analyticOrderAt (δ ^ 2) z₁ = ((2 * k + 2 : ℕ) : ℕ∞) := by
        rw [analyticOrderAt_pow hδA, hord_δ]
        norm_cast
      have hord_RHS_ge : ((3 * k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w ↦ δ w ^ 2 * gF w) z₁ := by
        change _ ≤ analyticOrderAt (δ ^ 2 * gF) z₁
        rw [analyticOrderAt_mul (hδA.pow 2) (hgU z₁ hz₁U), hord_δ2]
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp only [Nat.mul_zero, zero_add]
          exact le_trans (by norm_cast) le_self_add
        · have hg_ge : ((k - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt gF z₁ :=
            analyticOrderAt_gF_ge D P hz₁U hkpos hk_eq
          have hadd : ((2 * k + 2 : ℕ) : ℕ∞) + ((k - 1 : ℕ) : ℕ∞) ≤
              ((2 * k + 2 : ℕ) : ℕ∞) + analyticOrderAt gF z₁ := add_le_add le_rfl hg_ge
          refine le_trans ?_ hadd
          norm_cast
          omega
      rw [← analyticOrderAt_congr hev_z1, hord_LHS] at hord_RHS_ge
      norm_cast at hord_RHS_ge
      omega
    · have hV : IsOpen (U ∩ eF ⁻¹' (Λ.lattice : Set ℂ)ᶜ) :=
        heU.continuousOn.isOpen_inter_preimage hUo hopenL
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV z₁ ⟨hz₁U, hmem⟩
      obtain ⟨z₂, hz₂B, hz₂S⟩ :=
        (mem_closure_iff.mp hz₁S) _ Metric.isOpen_ball (Metric.mem_ball_self hε)
      have han1 : AnalyticOnNhd ℂ (fun w ↦ fF w * (℘[Λ] (eF w) - (W.b₂ : ℂ) / 12))
          (Metric.ball z₁ ε) := fun w hw ↦
        (hfU w (hball hw).1).mul
          ((AnalyticAt.comp (g := ℘[Λ]) (f := eF)
              (Λ.analyticOnNhd_weierstrassP (eF w) (hball hw).2) (heU w (hball hw).1)).sub
            analyticAt_const)
      have han2 : AnalyticOnNhd ℂ gF (Metric.ball z₁ ε) := fun w hw ↦ hgU w (hball hw).1
      have hz₂_eq : (fun w ↦ fF w * (℘[Λ] (eF w) - (W.b₂ : ℂ) / 12)) =ᶠ[𝓝 z₂] gF :=
        hz₂S.mono fun _ hw ↦ hw.2.2
      have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2
        (convex_ball z₁ ε).isPreconnected hz₂B hz₂_eq
      filter_upwards [Metric.ball_mem_nhds z₁ hε] with w hw
      exact ⟨(hball hw).1, (hball hw).2, heq hw⟩
  have hnot_all : ∀ z ∈ U, eF z ∉ Λ.lattice := fun z hz ↦ ((hUS hz).self_of_nhds).2.1
  have hgx_all : ∀ z ∈ U, fF z * (℘[Λ] (eF z) - (W.b₂ : ℂ) / 12) = gF z :=
    fun z hz ↦ ((hUS hz).self_of_nhds).2.2
  intro τ
  have h1 := hnot_all (τ : ℂ) τ.im_pos
  have h2 := hgx_all (τ : ℂ) τ.im_pos
  simp only [eF, fF, gF, Function.comp_apply, ofComplex_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- **Global avoidance of the period lattice**: `eich D τ ∉ (periodPair (WZ⁄ℚ)).lattice` for EVERY
`τ : ℍ`, and the identities `fMF * (℘(eich) - b₂/12) = gMF` and
`fMF² * φ * ℘'(eich) = 2 hMF` hold globally on `ℍ`. -/
theorem eich_notMem_lattice (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] :
    ∀ τ : ℍ, eich D τ ∉ (periodPair (curveQ WZ)).lattice ∧
      fMF D.a D.b τ * (℘[periodPair (curveQ WZ)] (eich D τ) - ((curveQ WZ).b₂ : ℂ) / 12) =
        gMF D.a D.b P τ ∧
      fMF D.a D.b τ ^ 2 * phiMF D.a D.b τ * ℘'[periodPair (curveQ WZ)] (eich D τ) =
        2 * hMF D.a D.b P τ := by
  set W := curveQ WZ
  set Λ := periodPair W
  obtain ⟨R, hRpos, hR⟩ := exists_lift_high H
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let eF : ℂ → ℂ := eich D ∘ ofComplex
  let φF : ℂ → ℂ := phiMF D.a D.b ∘ ofComplex
  let fF : ℂ → ℂ := fMF D.a D.b ∘ ofComplex
  let hF : ℂ → ℂ := hMF D.a D.b P ∘ ofComplex
  have heU : AnalyticOnNhd ℂ eF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eich D)).analyticOnNhd hUo
  have hφU : AnalyticOnNhd ℂ φF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (phiMF D.a D.b).holo').analyticOnNhd hUo
  have hfU : AnalyticOnNhd ℂ fF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (fMF D.a D.b).holo').analyticOnNhd hUo
  have hhU : AnalyticOnNhd ℂ hF U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (hMF D.a D.b P).holo').analyticOnNhd hUo
  have hnot_all : ∀ z ∈ U, eF z ∉ Λ.lattice := fun z _ ↦
    (eich_notMem_lattice_first H (ofComplex z)).1
  have hhy_all : ∀ z ∈ U,
      fF z ^ 2 * φF z * ℘'[Λ] (eF z) = 2 * hF z := by
    have hanL : AnalyticOnNhd ℂ (fun w ↦ fF w ^ 2 * φF w * ℘'[Λ] (eF w)) U := fun w hw ↦
      (((hfU w hw).pow 2).mul (hφU w hw)).mul
        (AnalyticAt.comp (g := ℘'[Λ]) (f := eF)
          (Λ.analyticOnNhd_derivWeierstrassP (eF w) (hnot_all w hw)) (heU w hw))
    have hanR : AnalyticOnNhd ℂ (fun w ↦ (2 : ℂ) * hF w) U := fun w hw ↦
      (analyticAt_const (v := (2 : ℂ))).mul (hhU w hw)
    have hpt : ((R + 1 : ℝ) : ℂ) * Complex.I ∈ U := lt_trans hRpos (by simp)
    have hev : (fun w ↦ fF w ^ 2 * φF w * ℘'[Λ] (eF w)) =ᶠ[𝓝 (((R + 1 : ℝ) : ℂ) * Complex.I)]
        (fun w ↦ 2 * hF w) := by
      have hopenR : IsOpen {w : ℂ | R < w.im} := isOpen_lt continuous_const Complex.continuous_im
      filter_upwards [hopenR.mem_nhds (by simp : R < (((R + 1 : ℝ) : ℂ) * Complex.I).im)] with w hw
      have hwpos : 0 < w.im := lt_trans hRpos hw
      have hof : ((ofComplex w : ℍ) : ℂ) = w := coe_ofComplex_of_im_pos hwpos
      have hw_im : R < (ofComplex w : ℍ).im := by change R < ((ofComplex w : ℍ) : ℂ).im; rwa [hof]
      obtain ⟨hφne, -, -, hwp'⟩ := hR (ofComplex w) hw_im
      have hfne : fMF D.a D.b (ofComplex w) ≠ 0 := by
        change phiMF D.a D.b (ofComplex w) *
          (phiMF D.a D.b (ofComplex w) * phiMF D.a D.b (ofComplex w)) ≠ 0
        exact mul_ne_zero hφne (mul_ne_zero hφne hφne)
      change fMF D.a D.b (ofComplex w) ^ 2 * phiMF D.a D.b (ofComplex w) *
          ℘'[Λ] (eich D (ofComplex w)) = 2 * hMF D.a D.b P (ofComplex w)
      rw [hwp']
      exact mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hfne) hφne)
    exact hanL.eqOn_of_preconnected_of_eventuallyEq hanR hUc hpt hev
  intro τ
  have h12 := eich_notMem_lattice_first H τ
  have h3 := hhy_all (τ : ℂ) τ.im_pos
  simp only [eF, fF, φF, hF, Function.comp_apply, ofComplex_apply] at h3
  exact ⟨h12.1, h12.2, h3⟩

/-! ## Section 2: The `ModularBridge` and `IsGamma0Fn N (AwayInt 2)` -/

/-- The `x`-coordinate of the genus-one modular bridge: `x(τ) = ℘[Λ](eich D τ) - b₂/12`. -/
def bridgeX (D : HalfDiffData N) (WZ : WeierstrassCurve ℤ) [(curveQ WZ).IsElliptic] (τ : ℍ) : ℂ :=
  ℘[periodPair (curveQ WZ)] (eich D τ) - ((curveQ WZ).b₂ : ℂ) / 12

/-- The `y`-coordinate of the genus-one modular bridge:
`y(τ) = (℘'[Λ](eich D τ) - a₁ x(τ) - a₃) / 2`. -/
def bridgeY (D : HalfDiffData N) (WZ : WeierstrassCurve ℤ) [(curveQ WZ).IsElliptic] (τ : ℍ) : ℂ :=
  (℘'[periodPair (curveQ WZ)] (eich D τ) -
    ((curveQ WZ).a₁ : ℂ) * bridgeX D WZ τ - ((curveQ WZ).a₃ : ℂ)) / 2

theorem mdiff_bridgeX (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] :
    MDiff (bridgeX D WZ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have heU := (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eich D)).analyticOnNhd hUo
  intro z hz
  have hnot : eich D (ofComplex z) ∉ (periodPair (curveQ WZ)).lattice :=
    (eich_notMem_lattice H (ofComplex z)).1
  have h1 : AnalyticAt ℂ (℘[periodPair (curveQ WZ)] ∘ (eich D ∘ ofComplex)) z :=
    AnalyticAt.comp (g := ℘[periodPair (curveQ WZ)]) (f := eich D ∘ ofComplex)
      ((periodPair (curveQ WZ)).analyticOnNhd_weierstrassP _ hnot) (heU z hz)
  have han : AnalyticAt ℂ (bridgeX D WZ ∘ ofComplex) z := h1.sub analyticAt_const
  exact han.differentiableAt.differentiableWithinAt

theorem mdiff_bridgeY (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] :
    MDiff (bridgeY D WZ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have heU := (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eich D)).analyticOnNhd hUo
  have hxU := (UpperHalfPlane.mdifferentiable_iff.mp (mdiff_bridgeX H)).analyticOnNhd hUo
  intro z hz
  have hnot : eich D (ofComplex z) ∉ (periodPair (curveQ WZ)).lattice :=
    (eich_notMem_lattice H (ofComplex z)).1
  have h1 : AnalyticAt ℂ (℘'[periodPair (curveQ WZ)] ∘ (eich D ∘ ofComplex)) z :=
    AnalyticAt.comp (g := ℘'[periodPair (curveQ WZ)]) (f := eich D ∘ ofComplex)
      ((periodPair (curveQ WZ)).analyticOnNhd_derivWeierstrassP _ hnot) (heU z hz)
  have han : AnalyticAt ℂ (bridgeY D WZ ∘ ofComplex) z :=
    ((h1.sub (analyticAt_const.mul (hxU z hz))).sub analyticAt_const).div_const
  exact han.differentiableAt.differentiableWithinAt

theorem equation_bridge (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    (τ : ℍ) : ((curveQ WZ)⁄ℂ).toAffine.Equation (bridgeX D WZ τ) (bridgeY D WZ τ) := by
  set W := curveQ WZ
  set Λ := periodPair W
  have hsq := Λ.derivWeierstrassP_sq (eich D τ) (eich_notMem_lattice H τ).1
  have hg2 := periodPair_g₂ W
  have hg3 := periodPair_g₃ W
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_ratCast]
  have hwp : ℘[Λ] (eich D τ) = bridgeX D WZ τ + (W.b₂ : ℂ) / 12 := by
    dsimp only [bridgeX, Λ, W]; ring
  have hwp' : ℘'[Λ] (eich D τ) =
      2 * bridgeY D WZ τ + (W.a₁ : ℂ) * bridgeX D WZ τ + (W.a₃ : ℂ) := by
    dsimp only [bridgeY, Λ, W]; ring
  rw [hwp, hwp', hg2, hg3] at hsq
  have hc4 : (W.c₄ : ℂ) = (W.b₂ : ℂ) ^ 2 - 24 * (W.b₄ : ℂ) := by simp [WeierstrassCurve.c₄]
  have hc6 : (W.c₆ : ℂ) =
      -((W.b₂ : ℂ) ^ 3) + 36 * (W.b₂ : ℂ) * (W.b₄ : ℂ) - 216 * (W.b₆ : ℂ) := by
    simp [WeierstrassCurve.c₆]
  have hb2 : (W.b₂ : ℂ) = (W.a₁ : ℂ) ^ 2 + 4 * (W.a₂ : ℂ) := by simp [WeierstrassCurve.b₂]
  have hb4 : (W.b₄ : ℂ) = (W.a₁ : ℂ) * (W.a₃ : ℂ) + 2 * (W.a₄ : ℂ) := by
    simp [WeierstrassCurve.b₄]; ring
  have hb6 : (W.b₆ : ℂ) = (W.a₃ : ℂ) ^ 2 + 4 * (W.a₆ : ℂ) := by simp [WeierstrassCurve.b₆]
  rw [hc4, hc6, hb2, hb4, hb6] at hsq
  linear_combination hsq / 4

/-- `Γ₀(N)`-invariance of `bridgeX`. -/
theorem inv_bridgeX (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    bridgeX D WZ (γ • τ) = bridgeX D WZ τ := by
  have hslash : ∀ {k : ℤ} (F : ModularForm (Γ0 N) k) (w : ℍ),
      F (γ • w) = denom γ w ^ k * F w := fun {k} F w ↦ by
    have h := congrFun (F.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) w
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply] at h
    have hd := denom_ne_zero γ w
    have h' : F (γ • w) * denom γ w ^ (-k) = F w := h
    rw [← h', _root_.zpow_neg]
    field_simp [hd]
  have hprod : ∀ w : ℍ, fMF D.a D.b w * (bridgeX D WZ (γ • w) - bridgeX D WZ w) = 0 := by
    intro w
    have h1 := (eich_notMem_lattice H (γ • w)).2.1
    have h2 := (eich_notMem_lattice H w).2.1
    change fMF D.a D.b (γ • w) * bridgeX D WZ (γ • w) = gMF D.a D.b P (γ • w) at h1
    change fMF D.a D.b w * bridgeX D WZ w = gMF D.a D.b P w at h2
    rw [hslash (fMF D.a D.b) w, hslash (gMF D.a D.b P) w] at h1
    have hd : denom γ w ^ (6 : ℤ) ≠ 0 := zpow_ne_zero 6 (denom_ne_zero γ w)
    apply mul_left_cancel₀ hd
    linear_combination h1 - denom γ w ^ (6 : ℤ) * h2
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have han : AnalyticOnNhd ℂ (fun z ↦ bridgeX D WZ (γ • ofComplex z) - bridgeX D WZ (ofComplex z)) U := by
    have h1 : MDiff (fun w : ℍ ↦ bridgeX D WZ (γ • w) - bridgeX D WZ w) :=
      ((mdiff_bridgeX H).comp
        (UpperHalfPlane.mdifferentiable_smul (by simp : 0 < (mapGL ℝ γ).det.val))).sub
        (mdiff_bridgeX H)
    exact (UpperHalfPlane.mdifferentiable_iff.mp h1).analyticOnNhd hUo
  obtain ⟨R, hRpos, hRphi⟩ := exists_im_phiMF_ne_zero D
  have hpt : ((R + 1 : ℝ) : ℂ) * Complex.I ∈ U := lt_trans hRpos (by simp)
  have hev : (fun z ↦ bridgeX D WZ (γ • ofComplex z) - bridgeX D WZ (ofComplex z)) =ᶠ[
      𝓝 (((R + 1 : ℝ) : ℂ) * Complex.I)] 0 := by
    have hopenR : IsOpen {w : ℂ | R < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopenR.mem_nhds (by simp : R < (((R + 1 : ℝ) : ℂ) * Complex.I).im)] with z hz
    have hzpos : 0 < z.im := lt_trans hRpos hz
    have hφne : phiMF D.a D.b (ofComplex z) ≠ 0 := by
      refine hRphi (ofComplex z) ?_
      change R < ((ofComplex z : ℍ) : ℂ).im
      rw [coe_ofComplex_of_im_pos hzpos]; exact hz
    have hfne : fMF D.a D.b (ofComplex z) ≠ 0 := by
      change phiMF D.a D.b (ofComplex z) *
        (phiMF D.a D.b (ofComplex z) * phiMF D.a D.b (ofComplex z)) ≠ 0
      exact mul_ne_zero hφne (mul_ne_zero hφne hφne)
    exact (mul_eq_zero.mp (hprod (ofComplex z))).resolve_left hfne
  have h0 := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hpt hev τ.im_pos
  simpa [ofComplex_apply] using sub_eq_zero.mp h0

/-- `Γ₀(N)`-invariance of `bridgeY`. -/
theorem inv_bridgeY (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (τ : ℍ) :
    bridgeY D WZ (γ • τ) = bridgeY D WZ τ := by
  have hslash : ∀ {k : ℤ} (F : ModularForm (Γ0 N) k) (w : ℍ),
      F (γ • w) = denom γ w ^ k * F w := fun {k} F w ↦ by
    have h := congrFun (F.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) w
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      ModularForm.SL_slash_apply] at h
    have hd := denom_ne_zero γ w
    have h' : F (γ • w) * denom γ w ^ (-k) = F w := h
    rw [← h', _root_.zpow_neg]
    field_simp [hd]
  have hprod : ∀ w : ℍ,
      fMF D.a D.b w ^ 2 * phiMF D.a D.b w *
        (℘'[periodPair (curveQ WZ)] (eich D (γ • w)) - ℘'[periodPair (curveQ WZ)] (eich D w)) = 0 := by
    intro w
    have h1 := (eich_notMem_lattice H (γ • w)).2.2
    have h2 := (eich_notMem_lattice H w).2.2
    rw [hslash (fMF D.a D.b) w, hslash (phiMF D.a D.b) w, hslash (hMF D.a D.b P) w] at h1
    have hd : denom γ w ^ (14 : ℤ) ≠ 0 := zpow_ne_zero 14 (denom_ne_zero γ w)
    have hpow : (denom γ w ^ (6 : ℤ)) ^ 2 * denom γ w ^ (2 : ℤ) = denom γ w ^ (14 : ℤ) := by
      rw [← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add₀ (denom_ne_zero γ w)]
      norm_num
    apply mul_left_cancel₀ hd
    rw [mul_pow] at h1
    have h1' : (denom γ w ^ (6 : ℤ)) ^ 2 * denom γ w ^ (2 : ℤ) *
        (fMF D.a D.b w ^ 2 * phiMF D.a D.b w * ℘'[periodPair (curveQ WZ)] (eich D (γ • w))) =
        denom γ w ^ (14 : ℤ) * (2 * hMF D.a D.b P w) := by
      linear_combination h1
    rw [hpow] at h1'
    linear_combination h1' - denom γ w ^ (14 : ℤ) * h2
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have han : AnalyticOnNhd ℂ (fun z ↦ bridgeY D WZ (γ • ofComplex z) - bridgeY D WZ (ofComplex z)) U := by
    have h1 : MDiff (fun w : ℍ ↦ bridgeY D WZ (γ • w) - bridgeY D WZ w) :=
      ((mdiff_bridgeY H).comp
        (UpperHalfPlane.mdifferentiable_smul (by simp : 0 < (mapGL ℝ γ).det.val))).sub
        (mdiff_bridgeY H)
    exact (UpperHalfPlane.mdifferentiable_iff.mp h1).analyticOnNhd hUo
  obtain ⟨R, hRpos, hRphi⟩ := exists_im_phiMF_ne_zero D
  have hpt : ((R + 1 : ℝ) : ℂ) * Complex.I ∈ U := lt_trans hRpos (by simp)
  have hev : (fun z ↦ bridgeY D WZ (γ • ofComplex z) - bridgeY D WZ (ofComplex z)) =ᶠ[
      𝓝 (((R + 1 : ℝ) : ℂ) * Complex.I)] 0 := by
    have hopenR : IsOpen {w : ℂ | R < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopenR.mem_nhds (by simp : R < (((R + 1 : ℝ) : ℂ) * Complex.I).im)] with z hz
    have hzpos : 0 < z.im := lt_trans hRpos hz
    have hφne : phiMF D.a D.b (ofComplex z) ≠ 0 := by
      refine hRphi (ofComplex z) ?_
      change R < ((ofComplex z : ℍ) : ℂ).im
      rw [coe_ofComplex_of_im_pos hzpos]; exact hz
    have hfne : fMF D.a D.b (ofComplex z) ≠ 0 := by
      change phiMF D.a D.b (ofComplex z) *
        (phiMF D.a D.b (ofComplex z) * phiMF D.a D.b (ofComplex z)) ≠ 0
      exact mul_ne_zero hφne (mul_ne_zero hφne hφne)
    have hwp' := sub_eq_zero.mp ((mul_eq_zero.mp (hprod (ofComplex z))).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hfne) hφne))
    have hx := inv_bridgeX H hγ (ofComplex z)
    simp only [bridgeY, hwp', hx, sub_self, Pi.zero_apply]
  have h0 := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hpt hev τ.im_pos
  simpa [ofComplex_apply] using sub_eq_zero.mp h0

/-- Exact Fricke formula for `bridgeX` from the Gram isometry of `D.b`. -/
theorem bridgeX_fricke_eq (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A) (τ : ℍ) :
    fMF D.a D.b τ * bridgeX D WZ (fricke N τ) = gFrickeMF D P τ := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h1 := (eich_notMem_lattice H (fricke N τ)).2.1
  change fMF D.a D.b (fricke N τ) * bridgeX D WZ (fricke N τ) = gMF D.a D.b P (fricke N τ) at h1
  rw [fMF_fricke D τ, gMF_fricke_of_b D P hPQ hQP hiso τ] at h1
  have hfac : -((N : ℂ) ^ 3 * (τ : ℂ) ^ 6) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 hN0) (pow_ne_zero 6 hτ0))
  exact mul_left_cancel₀ hfac (by linear_combination h1)

/-- High-`Im` Fricke formula for `2 bridgeY + a₁ bridgeX + a₃` via differentiation of `bridgeX ∘ w_N`. -/
theorem bridgeY_fricke_eventuallyEq (H : GenusOneCurve D P WZ)
    [(curveQ WZ).IsElliptic] {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ}
    (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1) (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A) :
    (fun τ : ℍ ↦ 2 * bridgeY D WZ (fricke N τ) +
        ((curveQ WZ).a₁ : ℂ) * bridgeX D WZ (fricke N τ) + ((curveQ WZ).a₃ : ℂ)) =ᶠ[atImInfty]
      fun τ : ℍ ↦ (-2 : ℂ) * hFrickeMF D P τ / (fMF D.a D.b τ ^ 2 * phiMF D.a D.b τ) := by
  set W := curveQ WZ
  set Λ := periodPair W
  obtain ⟨R, hRpos, hRphi⟩ := exists_im_phiMF_ne_zero D
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  filter_upwards [eventually_im_gt R] with τ hτ
  have hφne : phiMF D.a D.b τ ≠ 0 := hRphi τ hτ
  have hfne : fMF D.a D.b τ ≠ 0 := by
    change phiMF D.a D.b τ * (phiMF D.a D.b τ * phiMF D.a D.b τ) ≠ 0
    exact mul_ne_zero hφne (mul_ne_zero hφne hφne)
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have heU := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eich D)
  have hfU : DifferentiableOn ℂ (⇑(fMF D.a D.b) ∘ ofComplex) U :=
    UpperHalfPlane.mdifferentiable_iff.mp (fMF D.a D.b).holo'
  have hgFrU : DifferentiableOn ℂ (⇑(gFrickeMF D P) ∘ ofComplex) U :=
    UpperHalfPlane.mdifferentiable_iff.mp (gFrickeMF D P).holo'
  obtain ⟨κ₀, hκ₀⟩ := exists_eich_fricke_add_eq D
  have hway1 : HasDerivAt (bridgeX D WZ ∘ fricke N ∘ ofComplex)
      (℘'[Λ] (eich D (fricke N τ)) * (-(2 * Real.pi * Complex.I * D.cusp τ))) (τ : ℂ) := by
    have h1 : HasDerivAt (eich D ∘ ofComplex) (2 * Real.pi * Complex.I * D.cusp τ) (τ : ℂ) := by
      have hd := (heU.differentiableAt (hUo.mem_nhds τ.im_pos)).hasDerivAt
      rwa [deriv_comp_ofComplex_eq (eich D) τ, D_eich] at hd
    have h2 : HasDerivAt (fun z : ℂ ↦ κ₀ - (eich D ∘ ofComplex) z)
        (-(2 * Real.pi * Complex.I * D.cusp τ)) (τ : ℂ) :=
      ((hasDerivAt_const (τ : ℂ) κ₀).sub h1).congr_deriv (zero_sub _)
    have heq_eich : (fun z : ℂ ↦ eich D (fricke N (ofComplex z))) =ᶠ[𝓝 (τ : ℂ)]
        (fun z : ℂ ↦ κ₀ - (eich D ∘ ofComplex) z) := by
      filter_upwards [hUo.mem_nhds τ.im_pos] with z _
      exact eq_sub_of_add_eq (hκ₀ (ofComplex z))
    have h3 : HasDerivAt (eich D ∘ fricke N ∘ ofComplex)
        (-(2 * Real.pi * Complex.I * D.cusp τ)) (τ : ℂ) := h2.congr_of_eventuallyEq heq_eich
    have hnot : (eich D ∘ fricke N ∘ ofComplex) (τ : ℂ) ∉ Λ.lattice := by
      simp only [Function.comp_apply, ofComplex_apply]
      exact (eich_notMem_lattice H (fricke N τ)).1
    have h4 := HasDerivAt.comp (h₂ := ℘[Λ]) (h := eich D ∘ fricke N ∘ ofComplex)
      (τ : ℂ) (Λ.hasDerivAt_weierstrassP hnot) h3
    have h5 := h4.sub_const ((W.b₂ : ℂ) / 12)
    have h5eq : ((eich D ∘ fricke N ∘ ofComplex) (τ : ℂ)) = eich D (fricke N τ) := by
      simp only [Function.comp_apply, ofComplex_apply]
    rw [h5eq] at h5
    exact h5
  have hway2 : HasDerivAt (bridgeX D WZ ∘ fricke N ∘ ofComplex)
      (2 * Real.pi * Complex.I * hFrickeMF D P τ / fMF D.a D.b τ ^ 2) (τ : ℂ) := by
    have hopenR : IsOpen {z : ℂ | R < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hev : (bridgeX D WZ ∘ fricke N ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        (fun z : ℂ ↦ gFrickeMF D P (ofComplex z) / fMF D.a D.b (ofComplex z)) := by
      filter_upwards [hopenR.mem_nhds hτ] with z hz
      have hzpos : 0 < z.im := lt_trans hRpos hz
      have hofz : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hzpos
      have hφz : phiMF D.a D.b (ofComplex z) ≠ 0 := by
        refine hRphi (ofComplex z) ?_
        change R < ((ofComplex z : ℍ) : ℂ).im; rwa [hofz]
      have hfz : fMF D.a D.b (ofComplex z) ≠ 0 := by
        change phiMF D.a D.b (ofComplex z) *
          (phiMF D.a D.b (ofComplex z) * phiMF D.a D.b (ofComplex z)) ≠ 0
        exact mul_ne_zero hφz (mul_ne_zero hφz hφz)
      have hmul := bridgeX_fricke_eq H hPQ hQP hiso (ofComplex z)
      exact eq_div_of_mul_eq hfz (by rw [mul_comm]; exact hmul)
    have hd_g : HasDerivAt (gFrickeMF D P ∘ ofComplex)
        (2 * Real.pi * Complex.I * 𝒟 (⇑(gFrickeMF D P)) τ) (τ : ℂ) := by
      have hd := (hgFrU.differentiableAt (hUo.mem_nhds τ.im_pos)).hasDerivAt
      rwa [deriv_comp_ofComplex_eq (gFrickeMF D P) τ] at hd
    have hd_f : HasDerivAt (fMF D.a D.b ∘ ofComplex)
        (2 * Real.pi * Complex.I * 𝒟 (⇑(fMF D.a D.b)) τ) (τ : ℂ) := by
      have hd := (hfU.differentiableAt (hUo.mem_nhds τ.im_pos)).hasDerivAt
      rwa [deriv_comp_ofComplex_eq (fMF D.a D.b) τ] at hd
    have hfne' : (⇑(fMF D.a D.b) ∘ ofComplex) (τ : ℂ) ≠ 0 := by
      simp only [Function.comp_apply, ofComplex_apply]
      exact hfne
    have hdiv := hd_g.div hd_f hfne'
    have hh_eq : hFrickeMF D P τ =
        fMF D.a D.b τ * 𝒟 (⇑(gFrickeMF D P)) τ - gFrickeMF D P τ * 𝒟 (⇑(fMF D.a D.b)) τ :=
      congrFun (coe_bracket 14 (by norm_num) (fMF D.a D.b) (gFrickeMF D P)) τ
    refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Function.comp_apply, ofComplex_apply, hh_eq]
    ring
  have heq := hway1.unique hway2
  have hwp' : 2 * bridgeY D WZ (fricke N τ) + (W.a₁ : ℂ) * bridgeX D WZ (fricke N τ) + (W.a₃ : ℂ) =
      ℘'[Λ] (eich D (fricke N τ)) := by
    dsimp only [bridgeY, Λ, W]; ring
  rw [hwp']
  rw [show D.cusp τ = phiMF D.a D.b τ / 2 by rw [phiMF_eq_two_mul_cusp D]; ring] at heq
  have h1 : ℘'[Λ] (eich D (fricke N τ)) * (-(phiMF D.a D.b τ / 2)) =
      hFrickeMF D P τ / fMF D.a D.b τ ^ 2 := by
    apply mul_left_cancel₀ h2pi
    linear_combination heq
  have h2 : ℘'[Λ] (eich D (fricke N τ)) * (fMF D.a D.b τ ^ 2 * phiMF D.a D.b τ) =
      (-2 : ℂ) * hFrickeMF D P τ := by
    have h1' := congrArg (fun z : ℂ ↦ fMF D.a D.b τ ^ 2 * z) h1
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hfne)] at h1'
    linear_combination -2 * h1'
  exact eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hfne) hφne) h2

/-- **`IsGamma0Fn N (AwayInt 2)` for `bridgeX`**. -/
theorem isGamma0Fn_away2_bridgeX (H : GenusOneCurve D P WZ)
    [(curveQ WZ).IsElliptic] {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ}
    (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1) (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A) :
    IsGamma0Fn N (AwayInt 2) (bridgeX D WZ) := by
  obtain ⟨R, _, hRphi⟩ := exists_im_phiMF_ne_zero D
  have hinf : bridgeX D WZ =ᶠ[atImInfty] fun τ ↦ gMF D.a D.b P τ / fMF D.a D.b τ := by
    filter_upwards [eventually_im_gt R] with τ hτ
    have hφ := hRphi τ hτ
    have hf : fMF D.a D.b τ ≠ 0 := by
      change phiMF D.a D.b τ * (phiMF D.a D.b τ * phiMF D.a D.b τ) ≠ 0
      exact mul_ne_zero hφ (mul_ne_zero hφ hφ)
    have h1 := (eich_notMem_lattice H τ).2.1
    exact eq_div_of_mul_eq hf (by rw [mul_comm]; exact h1)
  have hfr : (bridgeX D WZ ∘ fricke N) =ᶠ[atImInfty] fun τ ↦ gFrickeMF D P τ / fMF D.a D.b τ := by
    filter_upwards [eventually_im_gt R] with τ hτ
    have hφ := hRphi τ hτ
    have hf : fMF D.a D.b τ ≠ 0 := by
      change phiMF D.a D.b τ * (phiMF D.a D.b τ * phiMF D.a D.b τ) ≠ 0
      exact mul_ne_zero hφ (mul_ne_zero hφ hφ)
    exact eq_div_of_mul_eq hf (by rw [mul_comm]; exact bridgeX_fricke_eq H hPQ hQP hiso τ)
  have hf3 : IsUnit ((PowerSeries.coeff 3 (fZ D.a D.b) : ℤ) : AwayInt 2) := by
    rw [coeff_three_fZ D.coeff_one_phiZ]
    simpa using isUnit_two_pow_away2 3
  have h1 := mer_and_coeff_away2_of_div (map_gZ D.a D.b P) (map_fZ D.a D.b)
    (fun j hj ↦ coeff_lt_fZ hj) hf3 hinf
  have h2 := mer_and_coeff_away2_of_div (map_gFrickeZ D P) (map_fZ D.a D.b)
    (fun j hj ↦ coeff_lt_fZ hj) hf3 hfr
  exact ⟨(mdiff_bridgeX H), fun _ hγ τ ↦ inv_bridgeX H hγ τ, h1.1, h1.2.1, h2.1, h2.2.1⟩

/-- Auxiliary integral power series `fZ² * phiZ = 128 q^7 + ⋯`. -/
def denYZ (D : HalfDiffData N) : ℤ⟦X⟧ := (fZ D.a D.b * fZ D.a D.b) * phiZ D.a D.b

/-- Auxiliary modular form `fMF² * phiMF` of weight 14. -/
def denYMF (D : HalfDiffData N) : ModularForm (Γ0 N) 14 :=
  ModularForm.mcast (by norm_num) (((fMF D.a D.b).mul (fMF D.a D.b)).mul (phiMF D.a D.b))

omit [Fact N.Prime] in
theorem map_denYZ (D : HalfDiffData N) :
    PowerSeries.map (Int.castRingHom ℂ) (denYZ D) = qExpansion 1 (denYMF D) := by
  rw [denYZ, denYMF, ModularForm.qExpansion_mcast, qExpansion_mulN, qExpansion_mulN, map_mul,
    map_mul, map_fZ, map_phiZ]

omit [Fact N.Prime] in
theorem coeff_lt_denYZ (D : HalfDiffData N) {j : ℕ} (hj : j < 7) :
    PowerSeries.coeff j (denYZ D) = 0 := by
  have h : denYZ D = X ^ 7 * (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (phiZ D.a D.b)) ^ 7 := by
    rw [denYZ, fZ]
    nth_rewrite 1 2 3 4 5 6 7 [phiZ_eq_X_mul]
    ring
  rw [h, coeff_X_pow_mul']
  simp [show ¬ 7 ≤ j by omega]

omit [Fact N.Prime] in
theorem coeff_seven_denYZ (D : HalfDiffData N) :
    PowerSeries.coeff 7 (denYZ D) = 128 := by
  have h : denYZ D = X ^ 7 * (PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (phiZ D.a D.b)) ^ 7 := by
    rw [denYZ, fZ]
    nth_rewrite 1 2 3 4 5 6 7 [phiZ_eq_X_mul]
    ring
  rw [h, coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self]
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
    zero_add, D.coeff_one_phiZ]
  norm_num

/-- **`IsGamma0Fn N (AwayInt 2)` for `bridgeY`**. -/
theorem isGamma0Fn_away2_bridgeY (H : GenusOneCurve D P WZ)
    [(curveQ WZ).IsElliptic] {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ}
    (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1) (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A) :
    IsGamma0Fn N (AwayInt 2) (bridgeY D WZ) := by
  set W := curveQ WZ
  obtain ⟨R, _, hRphi⟩ := exists_im_phiMF_ne_zero D
  let linY : ℍ → ℂ := fun τ ↦ 2 * bridgeY D WZ τ + (W.a₁ : ℂ) * bridgeX D WZ τ + (W.a₃ : ℂ)
  have hlinY_eq : ∀ τ : ℍ, linY τ = ℘'[periodPair W] (eich D τ) := fun τ ↦ by
    dsimp only [linY, bridgeY, W]; ring
  have hinf : linY =ᶠ[atImInfty] fun τ ↦ ((2 : ℂ) • hMF D.a D.b P) τ / denYMF D τ := by
    filter_upwards [eventually_im_gt R] with τ hτ
    have hφ := hRphi τ hτ
    have hf : fMF D.a D.b τ ≠ 0 := by
      change phiMF D.a D.b τ * (phiMF D.a D.b τ * phiMF D.a D.b τ) ≠ 0
      exact mul_ne_zero hφ (mul_ne_zero hφ hφ)
    have hden : denYMF D τ ≠ 0 := by
      change (fMF D.a D.b τ * fMF D.a D.b τ) * phiMF D.a D.b τ ≠ 0
      exact mul_ne_zero (mul_ne_zero hf hf) hφ
    have h2 := (eich_notMem_lattice H τ).2.2
    rw [hlinY_eq]
    apply eq_div_of_mul_eq hden
    change ℘'[periodPair W] (eich D τ) * ((fMF D.a D.b τ * fMF D.a D.b τ) * phiMF D.a D.b τ) =
      2 * hMF D.a D.b P τ
    linear_combination h2
  have hfr : (linY ∘ fricke N) =ᶠ[atImInfty] fun τ ↦ ((-2 : ℂ) • hFrickeMF D P) τ / denYMF D τ := by
    filter_upwards [bridgeY_fricke_eventuallyEq H hPQ hQP hiso] with τ hτ
    change 2 * bridgeY D WZ (fricke N τ) + (W.a₁ : ℂ) * bridgeX D WZ (fricke N τ) + (W.a₃ : ℂ) = _
    rw [hτ]
    change (-2 : ℂ) * hFrickeMF D P τ / (fMF D.a D.b τ ^ 2 * phiMF D.a D.b τ) =
      (-2 : ℂ) * hFrickeMF D P τ / ((fMF D.a D.b τ * fMF D.a D.b τ) * phiMF D.a D.b τ)
    rw [sq]
  have hden7 : IsUnit ((PowerSeries.coeff 7 (denYZ D) : ℤ) : AwayInt 2) := by
    rw [coeff_seven_denYZ]
    simpa using isUnit_two_pow_away2 7
  have hnum1 : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.C 2 * hintZ D.a D.b P) =
      qExpansion 1 ⇑((2 : ℂ) • hMF D.a D.b P) := by
    rw [map_mul, PowerSeries.map_C, qExpansion_smulN (2 : ℂ) (hMF D.a D.b P), map_hintZ]; simp
  have hnum2 : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.C (-2) * hFrickeZ D P) =
      qExpansion 1 ⇑((-2 : ℂ) • hFrickeMF D P) := by
    rw [map_mul, PowerSeries.map_C, qExpansion_smulN (-2 : ℂ) (hFrickeMF D P), map_hFrickeZ]; simp
  have h1 := mer_and_coeff_away2_of_div hnum1 (map_denYZ D) (fun j hj ↦ coeff_lt_denYZ D hj) hden7 hinf
  have h2 := mer_and_coeff_away2_of_div hnum2 (map_denYZ D) (fun j hj ↦ coeff_lt_denYZ D hj) hden7 hfr
  have hlin_fn : IsGamma0Fn N (AwayInt 2) linY :=
    { mdiff := ((mdifferentiable_const.mul (mdiff_bridgeY H)).add
        (mdifferentiable_const.mul (mdiff_bridgeX H))).add mdifferentiable_const
      inv := fun γ hγ τ ↦ by simp only [linY, inv_bridgeX H hγ, inv_bridgeY H hγ]
      mer := h1.1
      coeff := h1.2.1
      mer_fricke := h2.1
      coeff_fricke := h2.2.1 }
  have hx_fn := isGamma0Fn_away2_bridgeX H hPQ hQP hiso
  have hhalf : algebraMap (AwayInt 2) ℂ (AwayInt.invM 2) = (2 : ℂ)⁻¹ := by
    rw [AwayInt.algebraMap_complex_apply, AwayInt.val_invM]
    push_cast
    rfl
  have ha1 : algebraMap (AwayInt 2) ℂ (WZ.a₁ : AwayInt 2) = (W.a₁ : ℂ) := by
    rw [map_intCast]; simp [W, WeierstrassCurve.baseChange]
  have ha3 : algebraMap (AwayInt 2) ℂ (WZ.a₃ : AwayInt 2) = (W.a₃ : ℂ) := by
    rw [map_intCast]; simp [W, WeierstrassCurve.baseChange]
  have hsub := isGamma0Fn_sub
    (isGamma0Fn_sub hlin_fn (isGamma0Fn_smul (WZ.a₁ : AwayInt 2) hx_fn))
    (IsGamma0Fn.const (N := N) (WZ.a₃ : AwayInt 2))
  have hscaled := isGamma0Fn_smul (AwayInt.invM 2) hsub
  convert hscaled using 1
  funext τ
  simp only [Pi.sub_apply, hhalf, ha1, ha3, linY]
  ring

/-- **The modular bridge `ModularBridge N (WZ⁄ℚ)`** for any genus-one theta curve with a Fricke
isometry on `D.b`. -/
def modularBridge (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A) :
    ModularBridge N (curveQ WZ) where
  x := bridgeX D WZ
  y := bridgeY D WZ
  hx := (isGamma0Fn_away2_bridgeX H hPQ hQP hiso).baseChange ℚ
  hy := (isGamma0Fn_away2_bridgeY H hPQ hQP hiso).baseChange ℚ
  equation := equation_bridge H

open scoped Classical in
/-- **`B.pointC τ = expCurve W (eich D τ)`** for every `τ : ℍ`. -/
theorem pointC_eq_expCurve (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A) (τ : ℍ) :
    (modularBridge H hPQ hQP hiso).pointC τ = expCurve (curveQ WZ) (eich D τ) := by
  symm
  rw [ModularBridge.pointC, expCurve_eq_some_iff]
  refine ⟨(eich_notMem_lattice H τ).1, ?_, ?_⟩
  · change ℘[periodPair (curveQ WZ)] (eich D τ) = bridgeX D WZ τ + ((curveQ WZ).b₂ : ℂ) / 12
    dsimp only [bridgeX]; ring
  · change ℘'[periodPair (curveQ WZ)] (eich D τ) =
      2 * bridgeY D WZ τ + ((curveQ WZ).a₁ : ℂ) * bridgeX D WZ τ + ((curveQ WZ).a₃ : ℂ)
    dsimp only [bridgeY]; ring

/-! ## Section 3: The Fricke relation `ModularBridge.FrickeRelation B (-1)` -/

open scoped Classical in
theorem frickeRelation_pointC (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (x₀ y₀ : ℤ) (hns : (curveQ WZ).toAffine.Nonsingular (x₀ : ℚ) (y₀ : ℚ))
    (hgFr0 : ∀ j < 3, PowerSeries.coeff j (gFrickeZ D P) = 0)
    (hgFr3 : PowerSeries.coeff 3 (gFrickeZ D P) = 8 * x₀)
    (hhFr0 : ∀ j < 7, PowerSeries.coeff j (hFrickeZ D P) = 0)
    (hhFr7 : -2 * PowerSeries.coeff 7 (hFrickeZ D P) =
      128 * (2 * y₀ + WZ.a₁ * x₀ + WZ.a₃))
    (τ : ℍ) :
    (modularBridge H hPQ hQP hiso).pointC (fricke N τ) =
      (-1 : ℤ) • (modularBridge H hPQ hQP hiso).pointC τ +
        ratPointC (curveQ WZ) (.some (x₀ : ℚ) (y₀ : ℚ) hns) := by
  set W := curveQ WZ
  set Λ := periodPair W
  set B := modularBridge H hPQ hQP hiso
  obtain ⟨κ₀, hκ₀⟩ := exists_eich_fricke_add_eq D
  have heich_lim : Tendsto (fun τ' : ℍ ↦ eich D (fricke N τ')) atImInfty (𝓝 κ₀) := by
    have h := (tendsto_const_nhds (x := κ₀)).sub (tendsto_eich D)
    rw [sub_zero] at h
    exact h.congr fun τ' ↦ (eq_sub_of_add_eq (hκ₀ τ')).symm
  obtain ⟨R, _, hRphi⟩ := exists_im_phiMF_ne_zero D
  have hx_fr_ev : (bridgeX D WZ ∘ fricke N) =ᶠ[atImInfty] fun τ' ↦ gFrickeMF D P τ' / fMF D.a D.b τ' := by
    filter_upwards [eventually_im_gt R] with τ' hτ'
    have hφ := hRphi τ' hτ'
    have hf : fMF D.a D.b τ' ≠ 0 := by
      change phiMF D.a D.b τ' * (phiMF D.a D.b τ' * phiMF D.a D.b τ') ≠ 0
      exact mul_ne_zero hφ (mul_ne_zero hφ hφ)
    exact eq_div_of_mul_eq hf (by rw [mul_comm]; exact bridgeX_fricke_eq H hPQ hQP hiso τ')
  have hper_xfr : Function.Periodic ((bridgeX D WZ ∘ fricke N) ∘ ofComplex) 1 :=
    (B.hx.fricke).periodic
  have hx_lim : Tendsto (bridgeX D WZ ∘ fricke N) atImInfty (𝓝 (x₀ : ℂ)) :=
    tendsto_atImInfty_of_div_leading (map_gFrickeZ D P) (map_fZ D.a D.b)
      hgFr0 (fun j hj ↦ coeff_lt_fZ hj)
      (by rw [coeff_three_fZ D.coeff_one_phiZ]; norm_num)
      (by rw [coeff_three_fZ D.coeff_one_phiZ, hgFr3]) hper_xfr hx_fr_ev
  let linY : ℍ → ℂ := fun τ' ↦ 2 * bridgeY D WZ τ' + (W.a₁ : ℂ) * bridgeX D WZ τ' + (W.a₃ : ℂ)
  have hper_linfr : Function.Periodic ((linY ∘ fricke N) ∘ ofComplex) 1 := by
    have hpx := (B.hx.fricke).periodic
    have hpy := (B.hy.fricke).periodic
    intro z
    change 2 * ((B.y ∘ fricke N) ∘ ofComplex) (z + 1) +
        (W.a₁ : ℂ) * ((B.x ∘ fricke N) ∘ ofComplex) (z + 1) + (W.a₃ : ℂ) = _
    rw [hpx z, hpy z]
    rfl
  have hlin_ev : (linY ∘ fricke N) =ᶠ[atImInfty] fun τ' ↦ ((-2 : ℂ) • hFrickeMF D P) τ' / denYMF D τ' := by
    filter_upwards [bridgeY_fricke_eventuallyEq H hPQ hQP hiso] with τ' hτ'
    change 2 * bridgeY D WZ (fricke N τ') + (W.a₁ : ℂ) * bridgeX D WZ (fricke N τ') + (W.a₃ : ℂ) = _
    rw [hτ']
    change (-2 : ℂ) * hFrickeMF D P τ' / (fMF D.a D.b τ' ^ 2 * phiMF D.a D.b τ') =
      (-2 : ℂ) * hFrickeMF D P τ' / ((fMF D.a D.b τ' * fMF D.a D.b τ') * phiMF D.a D.b τ')
    rw [sq]
  have hnum2 : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.C (-2) * hFrickeZ D P) =
      qExpansion 1 ⇑((-2 : ℂ) • hFrickeMF D P) := by
    rw [map_mul, PowerSeries.map_C, qExpansion_smulN (-2 : ℂ) (hFrickeMF D P), map_hFrickeZ]; simp
  have hlin_lim : Tendsto (linY ∘ fricke N) atImInfty
      (𝓝 ((2 * y₀ + WZ.a₁ * x₀ + WZ.a₃ : ℤ) : ℂ)) :=
    tendsto_atImInfty_of_div_leading hnum2 (map_denYZ D)
      (fun j hj ↦ by rw [coeff_C_mul, hhFr0 j hj, mul_zero])
      (fun j hj ↦ coeff_lt_denYZ D hj)
      (by rw [coeff_seven_denYZ]; norm_num)
      (by rw [coeff_C_mul, coeff_seven_denYZ, hhFr7]) hper_linfr hlin_ev
  have hκ₀_not : κ₀ ∉ Λ.lattice := by
    intro hmem
    have hne : ∀ᶠ τ' : ℍ in atImInfty, eich D (fricke N τ') ≠ κ₀ :=
      Eventually.of_forall fun τ' h ↦ (eich_notMem_lattice H (fricke N τ')).1 (h ▸ hmem)
    have h2 : Tendsto (fun τ' : ℍ ↦ eich D (fricke N τ')) atImInfty (𝓝[≠] κ₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨heich_lim, hne⟩
    have h3 := (CurveLift.tendsto_weierstrassP_cobounded Λ hmem).comp h2
    have h4 : Tendsto (fun τ' : ℍ ↦ ℘[Λ] (eich D (fricke N τ'))) atImInfty
        (𝓝 ((x₀ : ℂ) + (W.b₂ : ℂ) / 12)) := by
      have h := hx_lim.add_const ((W.b₂ : ℂ) / 12)
      exact h.congr fun τ' ↦ by dsimp only [Function.comp_apply, bridgeX, Λ, W]; ring
    exact not_tendsto_atTop_of_tendsto_nhds h4.norm (tendsto_norm_atTop_iff_cobounded.mpr h3)
  have hwp_κ₀ : ℘[Λ] κ₀ = (x₀ : ℂ) + (W.b₂ : ℂ) / 12 := by
    have h1 := (Λ.analyticOnNhd_weierstrassP κ₀ hκ₀_not).continuousAt.tendsto.comp heich_lim
    have h2 : Tendsto (fun τ' : ℍ ↦ ℘[Λ] (eich D (fricke N τ'))) atImInfty
        (𝓝 ((x₀ : ℂ) + (W.b₂ : ℂ) / 12)) :=
      (hx_lim.add_const ((W.b₂ : ℂ) / 12)).congr fun τ' ↦ by
        dsimp only [Function.comp_apply, bridgeX, Λ, W]; ring
    exact tendsto_nhds_unique h1 h2
  have hwp'_κ₀ : ℘'[Λ] κ₀ = 2 * (y₀ : ℂ) + (W.a₁ : ℂ) * (x₀ : ℂ) + (W.a₃ : ℂ) := by
    have h1 := (Λ.analyticOnNhd_derivWeierstrassP κ₀ hκ₀_not).continuousAt.tendsto.comp heich_lim
    have h2 : Tendsto (fun τ' : ℍ ↦ ℘'[Λ] (eich D (fricke N τ'))) atImInfty
        (𝓝 ((2 * y₀ + WZ.a₁ * x₀ + WZ.a₃ : ℤ) : ℂ)) :=
      hlin_lim.congr fun τ' ↦ by dsimp only [Function.comp_apply, linY, bridgeY, Λ, W]; ring
    have heq := tendsto_nhds_unique h1 h2
    rw [heq]
    have ha1 : (W.a₁ : ℂ) = (WZ.a₁ : ℂ) := by simp [W, WeierstrassCurve.baseChange]
    have ha3 : (W.a₃ : ℂ) = (WZ.a₃ : ℂ) := by simp [W, WeierstrassCurve.baseChange]
    rw [ha1, ha3]
    push_cast
    ring
  have hexp_κ₀ : expCurve W κ₀ = ratPointC W (.some (x₀ : ℚ) (y₀ : ℚ) hns) := by
    rcases h : ratPointC W (.some (x₀ : ℚ) (y₀ : ℚ) hns) with _ | ⟨xC, yC, hnsC⟩
    · rw [ratPointC, Affine.Point.mapAlong_some] at h
      exact absurd h (Affine.Point.some_ne_zero _)
    · rw [ratPointC, Affine.Point.mapAlong_some] at h
      have hxy := Affine.Point.some.inj h
      rw [expCurve_eq_some_iff]
      have hxC : xC = (x₀ : ℂ) := by simpa [eq_ratCast] using hxy.1.symm
      have hyC : yC = (y₀ : ℂ) := by simpa [eq_ratCast] using hxy.2.symm
      rw [hxC, hyC]
      exact ⟨hκ₀_not, hwp_κ₀, hwp'_κ₀⟩
  rw [pointC_eq_expCurve H hPQ hQP hiso (fricke N τ), pointC_eq_expCurve H hPQ hQP hiso τ,
    ← hexp_κ₀, neg_one_zsmul, ← map_neg, ← map_add]
  congr 1
  linear_combination hκ₀ τ

/-- **The Fricke relation `ModularBridge.FrickeRelation B (-1)`** from the cusp-`0` leading
coefficients of `gFrickeZ` and `hFrickeZ` and a rational torsion point `T₀ = (x₀, y₀)`. -/
def frickeRelation (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic]
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (x₀ y₀ : ℤ) (hns : (curveQ WZ).toAffine.Nonsingular (x₀ : ℚ) (y₀ : ℚ))
    (hfin : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some (x₀ : ℚ) (y₀ : ℚ) hns))
    (hgFr0 : ∀ j < 3, PowerSeries.coeff j (gFrickeZ D P) = 0)
    (hgFr3 : PowerSeries.coeff 3 (gFrickeZ D P) = 8 * x₀)
    (hhFr0 : ∀ j < 7, PowerSeries.coeff j (hFrickeZ D P) = 0)
    (hhFr7 : -2 * PowerSeries.coeff 7 (hFrickeZ D P) =
      128 * (2 * y₀ + WZ.a₁ * x₀ + WZ.a₃)) :
    (modularBridge H hPQ hQP hiso).FrickeRelation (-1) where
  T₀ := .some (x₀ : ℚ) (y₀ : ℚ) hns
  isOfFinAddOrder_T₀ := hfin
  pointC_fricke := frickeRelation_pointC H hPQ hQP hiso x₀ y₀ hns hgFr0 hgFr3 hhFr0 hhFr7

end LatticeAvoidance

/-! ## Section 4: Frobenius trace bridge and Eichler–Shimura Hecke relation `hHecke` -/

section HeckeAndTrace

private theorem frobeniusTrace_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [Finite F₁] [Finite F₂] (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    (W.map e.toRingHom).frobeniusTrace = W.frobeniusTrace := by
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.frobeniusTrace_def,
    WeierstrassCurve.pointCount_def, WeierstrassCurve.pointCount_def,
    Nat.card_congr e.symm.toEquiv]
  congr 1
  have hbij :
      {p : F₁ × F₁ // W.toAffine.Equation p.1 p.2} ≃
        {p : F₂ × F₂ // (W.map e.toRingHom).toAffine.Equation p.1 p.2} :=
    (Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv fun ⟨x, y⟩ => by
      simp only [Equiv.prodCongr_apply, Prod.map_apply,
        WeierstrassCurve.Affine.equation_iff, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
      constructor
      · intro h; simpa [map_add, map_mul, map_pow] using congrArg e h
      · intro h; apply e.injective; simpa [map_add, map_mul, map_pow] using h
  exact congrArg (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) (Nat.card_congr hbij).symm

/-- For ANY integral Weierstrass curve `WZ : WeierstrassCurve ℤ` and rational place `v` where
`WZ⁄ℚ` has good reduction, `frobeniusTraceAt (WZ⁄ℚ) v hgood` equals the classical Frobenius trace
of `WZ mod q`, where `q = primesEquiv v`. -/
theorem frobeniusTraceAt_baseChange_eq (WZ : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hgood : HasGoodReductionAt (WZ.baseChange ℚ) v) :
    frobeniusTraceAt (WZ.baseChange ℚ) v hgood =
      (WZ.map (Int.castRingHom (ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ)))).frobeniusTrace := by
  set q : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hq : q.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have : Fact q.Prime := ⟨hq⟩
  let kv := v.adicCompletion ℚ
  let O := 𝒪[kv]
  let _ : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  let _ : IsIntegral O (ratAdicBaseChange (WZ.baseChange ℚ) v) := hgood.choose
  have hbase : (WZ.map (Int.castRingHom O)).baseChange kv =
      ratAdicBaseChange (WZ.baseChange ℚ) v := by
    simp only [ratAdicBaseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    exact congrArg WZ.map (RingHom.ext_int _ _)
  have hred : reducedCurveAt (WZ.baseChange ℚ) v hgood = WZ.map (Int.castRingHom 𝓀[kv]) := by
    unfold reducedCurveAt
    rw [integralModel_eq_of_baseChange_eq hbase, WeierstrassCurve.map_map]
    exact congrArg WZ.map (RingHom.ext_int _ _)
  have hcard : Nat.card 𝓀[kv] = q := natCard_residueField_rat_eq_primesEquiv v
  have hchar : CharP 𝓀[kv] q := by
    refine (CharP.charP_iff_prime_eq_zero hq).mpr ?_
    have hq0 : ((q : ℕ) • (1 : 𝓀[kv])) = 0 := by
      rw [← hcard]; exact card_nsmul_eq_zero' (x := (1 : 𝓀[kv]))
    simpa [nsmul_eq_mul] using hq0
  let f : ZMod q →+* 𝓀[kv] := ZMod.castHom (dvd_refl q) 𝓀[kv]
  have hf_bij : Function.Bijective f := by
    have : Fintype 𝓀[kv] := Fintype.ofFinite _
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, ?_⟩
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]
  let e : ZMod q ≃+* 𝓀[kv] := RingEquiv.ofBijective f hf_bij
  have hmap : WZ.map (Int.castRingHom 𝓀[kv]) =
      (WZ.map (Int.castRingHom (ZMod q))).map e.toRingHom := by
    rw [WeierstrassCurve.map_map]
    exact congrArg WZ.map (RingHom.ext_int _ _)
  rw [frobeniusTraceAt, hred, hmap, frobeniusTrace_map_ringEquiv e]

variable {N : ℕ} [NeZero N] [Fact N.Prime] {D : HalfDiffData N} {P : Params}
  {WZ : WeierstrassCurve ℤ}

omit [Fact N.Prime] in
/-- Pointwise Hecke action on `D.cusp` for any prime `ℓ ≠ N`:
`ℓ · f(ℓτ) + ∑_{k < ℓ} ℓ⁻¹ · f((τ + k)/ℓ) = a_ℓ · f(τ)`. -/
theorem cusp_hecke_pointwise (D : HalfDiffData N) {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓN : ℓ ≠ N) (τ : ℍ) :
    (ℓ : ℂ) * D.cusp (scaleGL ℓ • τ) +
      ∑ k : Fin ℓ, (ℓ : ℂ)⁻¹ *
        D.cusp (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ) =
      D.ac ℓ * D.cusp τ := by
  have hcop : Nat.Coprime ℓ N := (Nat.coprime_primes hℓ D.prime).mpr hℓN
  have hndvd : ¬ ℓ ∣ N := fun hd ↦ hℓN ((Nat.prime_dvd_prime_iff_eq hℓ D.prime).mp hd)
  obtain ⟨ev, hev⟩ := D.heckeGen_fχ_eq_smul ℓ
  have hev_eq : ev = D.ac ℓ := by
    have hrec := HalfDiffData.coeff_prime_mul_of_heckeGen_eq_smul hℓ hcop hev 1
    simp only [mul_one, hℓ.not_dvd_one, ↓reduceIte, sub_zero, D.coeff_fχ_one] at hrec
    exact hrec.symm
  rw [hev_eq] at hev
  have hT : heckeTCuspNat (N := N) 2 ℓ (Manin.LevelN.res D.cusp) =
      D.ac ℓ • Manin.LevelN.res D.cusp := by
    have h := congrArg Subtype.val hev
    rw [HalfDiffData.coe_heckeGen hℓ] at h
    exact h
  have hfn := congrFun (Manin.LevelN.slash_diagRep_add_heckeSlashUpperTri D.cusp hℓ hndvd hT) τ
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heckeSlashUpperTri_apply] at hfn
  rw [← hfn]
  congr 1
  · rw [show Manin.diagRep ℓ = scaleRep ℓ from (scaleRep_def ℓ).symm,
      ModularForm.rat_slash_apply_of_det_pos 2 (det_scaleRep_pos ℓ)]
    have hmat : (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![(ℓ : ℝ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_scaleRep ℓ hℓ.pos]
    have hdet : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ)).det : ℝ) = (ℓ : ℝ) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hmat, Matrix.det_fin_two_of]; ring
    have hden : denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ)) τ = 1 := by
      simp [UpperHalfPlane.denom, coe_scaleRep ℓ hℓ.pos]
    have hsm : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ) • τ = scaleGL ℓ • τ := by
      apply UpperHalfPlane.ext
      have hdetp : 0 < ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ)).det : ℝ) := by
        rw [hdet]; exact_mod_cast hℓ.pos
      rw [UpperHalfPlane.coe_smul_of_det_pos hdetp, coe_scaleGL_smul]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, coe_scaleRep ℓ hℓ.pos]
    rw [hdet, hden, hsm, abs_of_nonneg (Nat.cast_nonneg ℓ), Complex.ofReal_natCast]
    norm_num; ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [slash_upperTriRep_apply]
    congr 2
    apply UpperHalfPlane.ext
    rw [show toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ = shift ℓ k τ from rfl,
      coe_shift]
    have hmatk : (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep ℓ k) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![(1 : ℝ), ((k : ℕ) : ℝ); 0, (ℓ : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdetp : 0 < ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep ℓ k)).det : ℝ) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hmatk, Matrix.det_fin_two_of]
      simp; exact_mod_cast hℓ.pos
    rw [UpperHalfPlane.coe_smul_of_det_pos hdetp]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom]

omit [Fact N.Prime] in
/-- **Hecke identity on the Eichler integral** over `primitiveReps (ℓ : ℤ)` for every prime `ℓ ≠ N`. -/
theorem sum_eich_primitiveReps (D : HalfDiffData N) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓN : ℓ ≠ N) (τ : ℍ) :
    ∑ A ∈ primitiveReps (ℓ : ℤ),
        eich D (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ) =
      D.ac ℓ * eich D τ := by
  classical
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hsum_split : ∀ τ' : ℍ,
      ∑ A ∈ primitiveReps (ℓ : ℤ),
          eich D (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ') =
        eich D (scaleGL ℓ • τ') +
          ∑ k : Fin ℓ, eich D (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ') := by
    intro τ'
    rw [primitiveReps_eq_image_orbitMat hℓ,
      Finset.sum_image (fun a _ b _ h ↦ orbitMat_injective ℓ hℓ.one_lt h), Fin.sum_univ_succ]
    congr 1
  rw [hsum_split τ]
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let ψ : ℂ → ℂ := fun z ↦
    (eich D ∘ ofComplex) ((ℓ : ℂ) * z) +
      (∑ k : Fin ℓ, (eich D ∘ ofComplex) ((z + (k : ℂ)) / (ℓ : ℂ))) -
      D.ac ℓ * (eich D ∘ ofComplex) z
  have hψ_of : ∀ z ∈ U,
      ψ z = eich D (scaleGL ℓ • ofComplex z) +
        (∑ k : Fin ℓ, eich D (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z)) -
        D.ac ℓ * eich D (ofComplex z) := by
    intro z hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have hsc : ((scaleGL ℓ • ofComplex z : ℍ) : ℂ) = (ℓ : ℂ) * z := by rw [coe_scaleGL_smul, h1]
    have hut : ∀ k : Fin ℓ,
        ((toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z : ℍ) : ℂ) =
          (z + (k : ℂ)) / (ℓ : ℂ) := fun k ↦ by
      rw [show toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z =
        shift ℓ k (ofComplex z) from rfl, coe_shift, h1]
    simp only [ψ, Function.comp_apply, ← hsc, ← hut, ofComplex_apply]
  have hE := UpperHalfPlane.mdifferentiable_iff.mp (mdiff_eich D)
  have hψ_deriv : ∀ z ∈ U, HasDerivAt ψ 0 z := by
    intro z hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have hsc_coe : ((scaleGL ℓ • ofComplex z : ℍ) : ℂ) = (ℓ : ℂ) * z := by rw [coe_scaleGL_smul, h1]
    have hsc_im : 0 < ((ℓ : ℂ) * z).im := by rw [← hsc_coe]; exact (scaleGL ℓ • ofComplex z).im_pos
    have hd_sc : HasDerivAt (fun s ↦ (eich D ∘ ofComplex) ((ℓ : ℂ) * s))
        (2 * Real.pi * Complex.I * ((ℓ : ℂ) * D.cusp (scaleGL ℓ • ofComplex z))) z := by
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hsc_im)).hasDerivAt
      have he := deriv_comp_ofComplex_eq (eich D) (scaleGL ℓ • ofComplex z)
      rw [hsc_coe, D_eich] at he; rw [he] at hdiff
      have hm : HasDerivAt (fun s : ℂ ↦ (ℓ : ℂ) * s) (ℓ : ℂ) z :=
        ((hasDerivAt_id z).const_mul (ℓ : ℂ)).congr_deriv (mul_one _)
      exact (HasDerivAt.comp (h₂ := eich D ∘ ofComplex) (h := fun s : ℂ ↦ (ℓ : ℂ) * s)
        z hdiff hm).congr_deriv (by ring)
    have hd_ut : ∀ k : Fin ℓ,
        HasDerivAt (fun s ↦ (eich D ∘ ofComplex) ((s + (k : ℂ)) / (ℓ : ℂ)))
          (2 * Real.pi * Complex.I * ((ℓ : ℂ)⁻¹ *
            D.cusp (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z))) z := by
      intro k
      have hk_coe :
          ((toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z : ℍ) : ℂ) =
            (z + (k : ℂ)) / (ℓ : ℂ) := by
        rw [show toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z =
          shift ℓ k (ofComplex z) from rfl, coe_shift, h1]
      have hk_im : 0 < ((z + (k : ℂ)) / (ℓ : ℂ)).im := by
        rw [← hk_coe]
        exact (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z).im_pos
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hk_im)).hasDerivAt
      have he := deriv_comp_ofComplex_eq (eich D)
        (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z)
      rw [hk_coe, D_eich] at he; rw [he] at hdiff
      have ha : HasDerivAt (fun s : ℂ ↦ (s + (k : ℂ)) / (ℓ : ℂ)) (1 / (ℓ : ℂ)) z :=
        ((hasDerivAt_id z).add_const (k : ℂ)).div_const (ℓ : ℂ)
      refine (HasDerivAt.comp (h₂ := eich D ∘ ofComplex)
        (h := fun s : ℂ ↦ (s + (k : ℂ)) / (ℓ : ℂ)) z hdiff ha).congr_deriv ?_
      rw [one_div]; ring
    have hd_z : HasDerivAt (fun s ↦ D.ac ℓ * (eich D ∘ ofComplex) s)
        (2 * Real.pi * Complex.I * (D.ac ℓ * D.cusp (ofComplex z))) z := by
      have hdiff := (hE.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
      have he := deriv_comp_ofComplex_eq (eich D) (ofComplex z)
      rw [h1, D_eich] at he; rw [he] at hdiff
      exact (hdiff.const_mul (D.ac ℓ)).congr_deriv (by ring)
    have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hd_ut k
    refine ((hd_sc.add hd_sum).sub hd_z).congr_deriv ?_
    have hpt := cusp_hecke_pointwise D hℓ hℓN (ofComplex z)
    rw [← Finset.mul_sum, ← mul_add, hpt, sub_self]
  obtain ⟨c, hc⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz ↦ (hψ_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hψ_deriv z hz).deriv)
  have hconst : ∀ τ' : ℍ,
      eich D (scaleGL ℓ • τ') +
        (∑ k : Fin ℓ, eich D (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ')) -
        D.ac ℓ * eich D τ' = c := by
    intro τ'
    have h := hc (τ' : ℂ) τ'.im_pos
    rw [hψ_of (τ' : ℂ) τ'.im_pos, ofComplex_apply] at h
    exact h
  have hscale_lim : Tendsto (fun τ' : ℍ ↦ scaleGL ℓ • τ') atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    have him : ∀ τ' : ℍ, (scaleGL ℓ • τ').im = (ℓ : ℝ) * τ'.im := fun τ' ↦ by
      show ((scaleGL ℓ • τ' : ℍ) : ℂ).im = _; rw [coe_scaleGL_smul]; simp
    simp_rw [Function.comp_def, him]
    exact tendsto_comap.const_mul_atTop (Nat.cast_pos.mpr hℓ.pos)
  have hshift_lim : ∀ k : Fin ℓ,
      Tendsto (fun τ' : ℍ ↦ toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ')
        atImInfty atImInfty := fun k ↦ by
    rw [atImInfty, tendsto_comap_iff]
    have him : ∀ τ' : ℍ,
        (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ').im = τ'.im / (ℓ : ℝ) := fun τ' ↦ by
      show ((shift ℓ k τ' : ℍ) : ℂ).im = _
      rw [coe_shift, show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) from by norm_cast, Complex.div_ofReal_im]
      simp
    simp_rw [Function.comp_def, him]
    exact tendsto_comap.atTop_div_const (Nat.cast_pos.mpr hℓ.pos)
  have hlim : Tendsto (fun τ' : ℍ ↦
      eich D (scaleGL ℓ • τ') +
        (∑ k : Fin ℓ, eich D (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ')) -
        D.ac ℓ * eich D τ') atImInfty (𝓝 0) := by
    have h1 := (tendsto_eich D).comp hscale_lim
    have h2 : ∀ s : Finset (Fin ℓ), Tendsto (fun τ' : ℍ ↦ ∑ k ∈ s,
        eich D (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ')) atImInfty (𝓝 0) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using ((tendsto_eich D).comp (hshift_lim a)).add ih
    have h3 : Tendsto (fun τ' : ℍ ↦ D.ac ℓ * eich D τ') atImInfty (𝓝 0) := by
      simpa using (tendsto_eich D).const_mul (D.ac ℓ)
    simpa using (h1.add (h2 Finset.univ)).sub h3
  have hc0 : c = 0 := tendsto_nhds_unique (by simp [hconst]) hlim
  exact sub_eq_zero.mp ((hconst τ).trans hc0)

open scoped Classical in
/-- **Eichler–Shimura Hecke relation `hHecke` on `W(ℂ)`** at every rational place `v` of prime
characteristic `ℓ ≠ N` where `WZ⁄ℚ` has good reduction. -/
theorem sum_pointC_primitiveReps_eq (H : GenusOneCurve D P WZ)
    [(curveQ WZ).IsElliptic] {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ}
    (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1) (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hgood : HasGoodReductionAt (curveQ WZ) v)
    (hvN : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ N) (τ : ℍ) :
    ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
        (modularBridge H hPQ hQP hiso).pointC
          (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
      frobeniusTraceAt (curveQ WZ) v hgood • (modularBridge H hPQ hQP hiso).pointC τ := by
  set ℓ : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hℓ : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have ha : D.ac ℓ = (frobeniusTraceAt (curveQ WZ) v hgood : ℂ) := by
    rw [frobeniusTraceAt_baseChange_eq WZ v hgood]
    exact (H.traces ℓ).symm
  have h := congrArg (expCurve (curveQ WZ)) (sum_eich_primitiveReps D hℓ hvN τ)
  rw [map_sum, ha, ← zsmul_eq_mul, map_zsmul] at h
  simpa only [pointC_eq_expCurve H hPQ hQP hiso] using h

end HeckeAndTrace

end TauTrack.HeegnerBridge.Instances
