/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDLadder.Curve17a1
public import TauTrack.HeegnerBridge.Instances.Bridge19

/-!
# Modular bridge, Fricke relation, and Eichler–Shimura for `17a1`

Instantiates the generic construction of `GenusOneBridge` for the elliptic curve
`E17Q = 17a1 : y² + xy + y = x³ − x² − x − 14` (`Δ = −17⁴`) over `ℚ`:

* `bridge17 : ModularBridge 17 E17Q`, with coordinates in `IsGamma0Fn 17 (AwayInt 2)`.
* `T17`: the rational 4-torsion point `(7, −21) ∈ E17Q(ℚ)`.
* `fricke17 : bridge17.FrickeRelation (-1)`.
* `badPrimes17 := {2, 17}`, `finite_badPrimes17`, `hasGoodReductionAt_E17Q_of_not_mem`,
  and `hecke17` (Eichler–Shimura Hecke relation at every `v ∉ badPrimes17`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Matrix PowerSeries WeierstrassCurve IsDedekindDomain
open TauCeti FixedDetMatrices
open TauTrack.Siegel TauTrack.BSDLadder TauTrack.BSDLadder.GenusOne
open TauTrack.BSDLadder.Level17
open TauTrack.BSDLadder.X0ThirtySeven (zN)
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence
open TauTrack.Kolyvagin
open scoped NumberField

namespace TauTrack.HeegnerBridge.Instances

section Level17Bridge

theorem frickeIso17 : frickeMatᵀ * Level17.gB.G * frickeMat = Level17.gB.A :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- **The modular bridge `ModularBridge 17 E17Q`** for `17a1`. -/
noncomputable def bridge17 : ModularBridge 17 E17Q :=
  modularBridge genusOne17 frickeMat_mul_neg neg_frickeMat_mul frickeIso17

theorem isGamma0Fn_away2_bridge17_x : IsGamma0Fn 17 (AwayInt 2) bridge17.x :=
  isGamma0Fn_away2_bridgeX genusOne17 frickeMat_mul_neg neg_frickeMat_mul frickeIso17

theorem isGamma0Fn_away2_bridge17_y : IsGamma0Fn 17 (AwayInt 2) bridge17.y :=
  isGamma0Fn_away2_bridgeY genusOne17 frickeMat_mul_neg neg_frickeMat_mul frickeIso17

/-- Nonsingularity of `T₁₇ = (7, −21)` on `E17Q`. -/
theorem nonsingular_T17 : E17Q.toAffine.Nonsingular ((7 : ℤ) : ℚ) ((-21 : ℤ) : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
  norm_num

/-- The rational 4-torsion point `T₁₇ = (7, −21) ∈ E17Q(ℚ)`. -/
def T17 : E17Q.toAffine.Point :=
  .some ((7 : ℤ) : ℚ) ((-21 : ℤ) : ℚ) nonsingular_T17

private theorem nonsingular_twoT17 :
    E17Q.toAffine.Nonsingular (11 / 4 : ℚ) (-15 / 8 : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
  norm_num

theorem isOfFinAddOrder_T17 : IsOfFinAddOrder T17 := by
  let P2 : E17Q.toAffine.Point := .some (11 / 4 : ℚ) (-15 / 8 : ℚ) nonsingular_twoT17
  have hy_ne : (((-21 : ℤ) : ℚ) ≠ E17Q.toAffine.negY ((7 : ℤ) : ℚ) ((-21 : ℤ) : ℚ)) := by
    simp [E17Q, curve17a1, WeierstrassCurve.baseChange, WeierstrassCurve.Affine.negY]
    norm_num
  have h2 : T17 + T17 = P2 := by
    rw [T17, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp [E17Q, curve17a1, WeierstrassCurve.baseChange, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY]
    norm_num
  have h2neg : -P2 = P2 := by
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    simp [E17Q, curve17a1, WeierstrassCurve.baseChange, WeierstrassCurve.Affine.negY]
    norm_num
  have h4 : 4 • T17 = 0 := by
    have h4' : (4 : ℕ) • T17 = (T17 + T17) + (T17 + T17) := by
      simp [succ_nsmul, add_assoc]
    rw [h4', h2]
    nth_rewrite 2 [← h2neg]
    exact add_neg_cancel P2
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by norm_num, h4⟩

private theorem coeff_gFrickeZ17 {n : ℕ} (hn : n ≤ 7) :
    PowerSeries.coeff n (gFrickeZ data17 P17) =
      gFrickeF (zN Level17.shA) (zN Level17.shB) P17 n :=
  coeff_gFrickeZ_of_agree data17 P17
    (fun k hk ↦ Level17.agreeA k (hk.trans (by norm_num)))
    (fun k hk ↦ Level17.agreeB k (hk.trans (by norm_num))) hn

private theorem coeff_hFrickeZ17 {n : ℕ} (hn : n ≤ 7) :
    PowerSeries.coeff n (hFrickeZ data17 P17) =
      hFrickeF (zN Level17.shA) (zN Level17.shB) P17 n :=
  coeff_hFrickeZ_of_agree data17 P17
    (fun k hk ↦ Level17.agreeA k (hk.trans (by norm_num)))
    (fun k hk ↦ Level17.agreeB k (hk.trans (by norm_num))) hn

/-- **The Fricke relation `bridge17.FrickeRelation (-1)`** with rational 4-torsion shift
`T₁₇ = (7, −21)`. -/
noncomputable def fricke17 : bridge17.FrickeRelation (-1) :=
  frickeRelation genusOne17 frickeMat_mul_neg neg_frickeMat_mul frickeIso17
    7 (-21) nonsingular_T17 isOfFinAddOrder_T17
    (fun j hj ↦ by
      rw [coeff_gFrickeZ17 (by omega)]
      interval_cases j <;> decide)
    (by
      rw [coeff_gFrickeZ17 (by norm_num)]
      decide)
    (fun j hj ↦ by
      rw [coeff_hFrickeZ17 (by omega)]
      interval_cases j <;> decide)
    (by
      rw [coeff_hFrickeZ17 (by norm_num)]
      decide)

/-- The finite set `{2, 17}` of excluded rational primes for `17a1`. -/
def badPrimes17 : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∈ ({2, 17} : Finset ℕ)}

theorem finite_badPrimes17 : badPrimes17.Finite := by
  refine Set.Finite.preimage ?_ (Finset.finite_toSet ({2, 17} : Finset ℕ))
  exact (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn

theorem hasGoodReductionAt_E17Q_of_not_mem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes17) : HasGoodReductionAt E17Q v := by
  refine hasGoodReductionAt_of_not_dvd curve17a1 v ?_
  have hq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hq17 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ 17 := fun h ↦
    hv (by simp [badPrimes17, h])
  exact not_dvd_Δ_curve17a1 hq hq17

theorem prime_ne_17_of_not_mem_badPrimes17 {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ badPrimes17) : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ 17 :=
  fun h ↦ hv (by simp [badPrimes17, h])

theorem prime_ne_two_of_not_mem_badPrimes17 {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ badPrimes17) : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ 2 :=
  fun h ↦ hv (by simp [badPrimes17, h])

open scoped Classical in
/-- **The Eichler–Shimura Hecke relation `hHecke` for `bridge17`** at every rational place
`v ∉ badPrimes17`. -/
theorem hecke17 (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ badPrimes17) (τ : ℍ) :
    ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
        bridge17.pointC
          (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
      frobeniusTraceAt E17Q v (hasGoodReductionAt_E17Q_of_not_mem v hv) • bridge17.pointC τ :=
  sum_pointC_primitiveReps_eq genusOne17 frickeMat_mul_neg neg_frickeMat_mul frickeIso17
    v (hasGoodReductionAt_E17Q_of_not_mem v hv) (prime_ne_17_of_not_mem_badPrimes17 hv) τ

end Level17Bridge

end TauTrack.HeegnerBridge.Instances
