/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistedPoint
public import TauTrack.Corners.InertTwists.GlobalInput

public import TauTrack.HeegnerBridge.Instances.Bridge17
public import TauTrack.Level73.System73
public import TauTrack.Level89.Instance89
public import TauTrack.Level113.Instance113

/-!
# Prime-level inputs shared by every negative prime twist

Use the discriminant support and the Hecke relation of the original model.
The integral trace comparison then supplies the coefficient of the twist.
The two-chart calculation follows HeegnerDenom.Packaging.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open scoped MatrixGroups Manifold

open ModularForm Matrix.SpecialLinearGroup ModularGroup HeckeRing.GL2
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom TauTrack.Manin.LevelN
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

structure PrimeModel (N : ℕ) [Fact N.Prime] [NeZero N] (V : WeierstrassCurve ℤ)
    [(V⁄ℚ).IsElliptic] where
  B : CMChart N (V⁄ℚ)
  discr : ∃ e : ℕ, V.Δ = -((N : ℤ)^e)
  hecke : ∀ (v : HeightOneSpectrum (𝓞 ℚ)), (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ N →
    ∀ (hv : HasGoodReductionAt (V⁄ℚ) v) (τ : ℍ),
    ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
      B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
      frobeniusTraceAt (V⁄ℚ) v hv • B.pointC τ

def PrimeModel.ofFricke {N : ℕ} [hN : Fact N.Prime] [NeZero N]
    (V : WeierstrassCurve ℤ) [(V⁄ℚ).IsElliptic] {D : DenomBridge N (V⁄ℚ)}
    {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
    (hd : ∃ e : ℕ, V.Δ = -((N : ℤ)^e))
    (ht : ∀ p : ℕ, ∀ [Fact p.Prime],
      ((V.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = (qExpansion 1 D.base.f).coeff p)
    (he : ∀ {p : ℕ}, ∀ [NeZero p], p.Prime →
      heckeTCuspNat (N := N) 2 p (res D.base.f) =
        ((qExpansion 1 D.base.f).coeff p) • res D.base.f) : PrimeModel N V where
  B := .fricke bez
  discr := hd
  hecke v hn hv τ := by
    let p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hn' : ¬ p ∣ N := fun h => hn ((Nat.prime_dvd_prime_iff_eq hp hN.out).mp h)
    have hT : heckeTCuspNat (N := N) 2 p (res D.base.f) =
        (frobeniusTraceAt (V⁄ℚ) v hv : ℂ) • res D.base.f := by
      rw [frobeniusTraceAt_baseChange_eq V v hv, ht p]
      exact he hp
    exact PeriodBridge.sum_param_primitiveReps_of_heckeT D.base hp hn' _ hT τ

def model17 : PrimeModel 17 curve17a1 where
  B := .regular bridge17
  discr := ⟨4, by rw [Δ_curve17a1]; norm_num⟩
  hecke v hn hv τ :=
    sum_pointC_primitiveReps_eq genusOne17 frickeMat_mul_neg neg_frickeMat_mul frickeIso17 v hv hn τ

local instance : Fact (Nat.Prime 73) := ⟨prime_73⟩

def model73 : PrimeModel 73 curve73a1 :=
  .ofFricke _ frickeBezout73 ⟨2, Δ_curve73a1⟩ traces73 heckeT_cusp73_prime

def model89 : PrimeModel 89 curve89 :=
  .ofFricke _ bezout89 ⟨2, by rw [Δ_curve89]; norm_num⟩ traces89 heckeT_cusp89_prime

def model113 : PrimeModel 113 curve113 :=
  .ofFricke _ bezout113 ⟨2, by rw [Δ_curve113]; norm_num⟩ traces113 heckeT_cusp113_prime

/-- All good-place and Hecke data are supplied before choosing any Kolyvagin set. -/
structure ReadySource {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    extends PrimeSource hK hd N q E W where
  supported : Supported W N q
  good : ∀ v : HeightOneSpectrum (𝓞 ℚ), (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ N →
    HasGoodReductionAt E v
  hecke : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (hn : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ N)
    (τ : ℍ), ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
      B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
        frobeniusTraceAt E v (good v hn) • B.pointC τ

def PrimeModel.twist {N q : ℕ} [hN : Fact N.Prime] [NeZero N] [Fact q.Prime]
    {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic] (A : PrimeModel N V)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2)
    (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (h4 : q % 4 = 3) {t n : ℤ} (h : t^2 - 4*n = -(q : ℤ))
    [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1) (hNq : ¬ N ∣ q) :
    ReadySource hK hd N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) where
  toPrimeSource := .ofIntegral hK hd V h4 h A.B ψ H hN1 hnd1 hNq
  supported := by
    obtain ⟨e, he⟩ := A.discr
    refine ⟨V.quadraticTwistOf t n, by rw [baseChange_quadraticTwistOf]; rfl, e, ?_⟩
    rw [Δ_quadraticTwistOf, h, he]
    ring
  good v hn := by
    apply hasGoodReductionAt_of_not_dvd V v
    obtain ⟨e, he⟩ := A.discr
    rw [he, dvd_neg]
    have hp := (Rat.HeightOneSpectrum.primesEquiv v).property
    exact fun h => hn ((Nat.prime_dvd_prime_iff_eq hp hN.out).mp
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h)))
  hecke v hn := A.hecke v hn _

end TauTrack.Corners.InertTwists
