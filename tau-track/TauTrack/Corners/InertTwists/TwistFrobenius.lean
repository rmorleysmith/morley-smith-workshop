/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.Instances.GenusOneBridge
public import TauTrack.Corners.ShaAmplitude.TwistOdd
public import TauTrack.GrossPrime.PrimeD
import all Mathlib.Data.ZMod.Defs
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Data.ZMod.BinaryQuadraticForm
import TauCeti.Data.ZMod.Eight
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.MulCastHom.Sum
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.NumberTheory.LegendreSymbol.ZModChar

/-!
# The Frobenius sign in the Heegner norm relation

For an integral model and an odd fundamental discriminant, pass the point-count
twist formula to the good-place trace used by Kolyvagin. The place over two
also works. There are just 32 Weierstrass equations over the binary field,
so we can check the missing sign once for all models.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Multiquadratic IsDedekindDomain
open TauTrack.Kolyvagin TauTrack.HeegnerBridge.Instances TauTrack.Corners.ShaAmplitude
open TauTrack.GrossPrime
open scoped NumberField

namespace TauTrack.Corners.InertTwists

private def binaryTrace (V : WeierstrassCurve (ZMod 2)) : ℤ :=
  2 - Fintype.card {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + V.a₁ * q.1 * q.2 + V.a₃ * q.2 =
    q.1 ^ 3 + V.a₂ * q.1 ^ 2 + V.a₄ * q.1 + V.a₆}

-- The affine point count of RankTwoTwist.Rule.frobeniusTrace_map_eq_card, over 𝔽₂ directly.
private theorem binaryTrace_eq (V : WeierstrassCurve (ZMod 2)) :
    V.frobeniusTrace = binaryTrace V := by
  have hc : Nat.card {q : ZMod 2 × ZMod 2 // V.toAffine.Equation q.1 q.2} =
      Fintype.card {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + V.a₁ * q.1 * q.2 + V.a₃ * q.2 =
        q.1 ^ 3 + V.a₂ * q.1 ^ 2 + V.a₄ * q.1 + V.a₆} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by rw [Affine.equation_iff])
  rw [frobeniusTrace_def, pointCount_def, hc, Nat.card_zmod, binaryTrace]
  push_cast
  ring

private theorem binary_trace_twist (V : WeierstrassCurve (ZMod 2)) :
    (V.quadraticTwistOf 1 1).frobeniusTrace = -V.frobeniusTrace := by
  rw [binaryTrace_eq, binaryTrace_eq]
  have H : ∀ a b c d e : ZMod 2,
      binaryTrace ((⟨a,b,c,d,e⟩ : WeierstrassCurve (ZMod 2)).quadraticTwistOf 1 1) =
        -binaryTrace ⟨a,b,c,d,e⟩ := by decide +kernel
  exact H V.a₁ V.a₂ V.a₃ V.a₄ V.a₆

/-- The odd discriminant trace formula at every rational prime, including two. -/
theorem frobeniusTrace_twist (V : WeierstrassCurve ℤ) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) {t n : ℤ} (h : t ^ 2 - 4 * n = D)
    (ho : D % 4 = 1) (p : ℕ) [Fact p.Prime] :
    ((V.quadraticTwistOf t n).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      chiZ hD p * (V.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  by_cases hp : p = 2
  · subst p
    have ht : t % 2 = 1 := by
      by_contra he
      have ht : t = 2 * (t / 2) := by omega
      rw [ht] at h
      have hd : D = 4 * ((t / 2) ^ 2 - n) := by linear_combination -h
      omega
    refine frobeniusTrace_two_twist V hD h ht ?_ ?_
    · rw [quadraticTwistOf_one_zero]
    · rw [map_quadraticTwistOf, map_one]
      exact binary_trace_twist _
  exact frobeniusTrace_twist_odd V hD h hp

/-- Quadratic twisting multiplies the good-place Heegner coefficient by the discriminant
character. Only good reduction of the two given integral models is required. -/
theorem frobeniusTraceAt_twist (V : WeierstrassCurve ℤ) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) {t n : ℤ} (h : t ^ 2 - 4 * n = D)
    (ho : D % 4 = 1) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : HasGoodReductionAt (V⁄ℚ) v)
    (hw : HasGoodReductionAt ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) v) :
    frobeniusTraceAt _ v hw =
      chiZ hD (Rat.HeightOneSpectrum.primesEquiv v : ℕ) * frobeniusTraceAt _ v hv := by
  have hb : (V.quadraticTwistOf t n)⁄ℚ =
      (V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ) := by rw [baseChange_quadraticTwistOf]; rfl
  revert hw
  rw [← hb]
  intro hw
  rw [frobeniusTraceAt_baseChange_eq, frobeniusTraceAt_baseChange_eq]
  exact frobeniusTrace_twist V hD h ho _

/-- For the family of negative prime discriminants the sign is the Legendre symbol
modulo the twisting prime. -/
theorem frobeniusTraceAt_neg_prime (V : WeierstrassCurve ℤ) {q : ℕ} [hq : Fact q.Prime]
    (h4 : q % 4 = 3) {t n : ℤ} (h : t ^ 2 - 4 * n = -(q : ℤ))
    (v : HeightOneSpectrum (𝓞 ℚ)) (hv : HasGoodReductionAt (V⁄ℚ) v)
    (hw : HasGoodReductionAt ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) v) :
    frobeniusTraceAt _ v hw =
      legendreSym q ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) *
        frobeniusTraceAt _ v hv := by
  have hD := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  rw [frobeniusTraceAt_twist V hD h (by omega) v hv hw]
  congr 1
  have hc := chiD_natCast_of_neg_prime hq.out h4 rfl hD (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  rw [← legendreSym_eq_eulerChi (by omega), TauTrack.S75.TwistFricke.chiD,
    fundamentalDiscriminantCharCast_apply] at hc
  unfold chiZ
  exact_mod_cast hc

end TauTrack.Corners.InertTwists
