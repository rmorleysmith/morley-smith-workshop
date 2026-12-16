/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerBridge.BaseOne.SystemOne
import TauTrack.KolyvaginDeep.Interface

/-!
# Depth-`n` level-free class-number-one Heegner system (`RingClassHeegnerPointsDeep`)

Extends `TauTrack.HeegnerBridge.BaseOne.ringClassHeegnerPointsOfBase` and
`ringClassHeegnerPointsOfBaseAway` from depth two (`s.card ≤ 2`) to **arbitrary finite sets `s`**
of Kolyvagin places (`RingClassHeegnerPointsDeep`), for any holomorphic `ModularBridge N W` with a
Fricke relation and class-number-one base datum `HeegnerBaseOne`.

Every constituent theorem of `HeegnerBridge/BaseOne/SystemOne.lean` (`baseSystemPoint`,
`trace_y_empty_baseSystemPoint`, `trace_baseSystemPoint`, `frob_cong_baseSystemPoint_of_away`,
`baseConjSigma`, `conjTorsion`, `isOfFinAddOrder_conjTorsion`, and `conj_baseSystemPoint`) is
already uniform in `s : Finset (KolyvaginPlaceAway K W p B₁)` with no cardinality bound.
-/

open UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve IsDedekindDomain
open TauCeti FixedDetMatrices
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Congruence
open TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open scoped NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

open scoped Classical in
/-- **Depth-`n` level-free class-number-one `RingClassHeegnerPointsDeep` constructor with explicit
denominator bound `M`**: discharges `(S1)`–`(S5)` for **all** finite sets `s` of Kolyvagin places. -/
def ringClassHeegnerPointsDeepOfBaseAway
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (B : ModularBridge N W) {ε : ℤ} (F : B.FrickeRelation ε)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hM : M ≠ 0) (hxM : IsGamma0Fn N (AwayInt M) B.x) (hyM : IsGamma0Fn N (AwayInt M) B.y)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • B.pointC τ) :
    RingClassHeegnerPointsDeep hK base.hdiscr σ₀ W p B₁ hgood ε base.yK :=
  let ψ : SeparableClosure K →+* ℂ := embK σ₀ hK base.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK :=
    RingHom.ext (embK_algebraMap σ₀ hK base.ιK)
  { y := fun s ↦ baseSystemPoint B F hK base ψ hB₁_small s
    trace_y_empty := trace_y_empty_baseSystemPoint B F hK base ψ hB₁_small
    trace := fun s q hq ↦ trace_baseSystemPoint B F hK base ψ hψ hB₁_small hgood hHecke s q hq
    frob_cong := fun s q hq γ ↦
      frob_cong_baseSystemPoint_of_away B F hK base ψ hψ hM hxM hyM hB₁_small hB₁_M hgood s q hq γ
    τ₀ := complexConj σ₀ ψ
    τ₀_not_mem := complexConj_not_mem_fixingSubgroup σ₀ ψ
    σ' := fun s ↦ baseConjSigma B F hK base ψ s
    t := fun s ↦ conjTorsion F.T₀ s
    isOfFinAddOrder_t := fun s ↦ isOfFinAddOrder_conjTorsion F.isOfFinAddOrder_T₀ s
    conj_y := fun s ↦
      conj_baseSystemPoint B F hK base ψ hψ (isComplexConj_complexConj σ₀ ψ)
        (complexConj_not_mem_fixingSubgroup σ₀ ψ) hB₁_small s }

open scoped Classical in
/-- **Automatic depth-`n` level-free class-number-one `RingClassHeegnerPointsDeep` constructor**:
extracts `M = bridgeDenomInt B` via `BoundedDenom.lean`, enlarges `B₀` to
`baseOneBadPrimes B₀ N K B`, and discharges `(S1)`–`(S5)` for **all** finite sets `s`. -/
def ringClassHeegnerPointsDeepOfBase
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (B : ModularBridge N W) {ε : ℤ} (F : B.FrickeRelation ε)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
    {p : ℕ} [Fact p.Prime] (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p (baseOneBadPrimes B₀ N K B)) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p (baseOneBadPrimes B₀ N K B) q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood₀ q.1.v fun h ↦ q.2 (Or.inl (Or.inl h))) • B.pointC τ) :
    RingClassHeegnerPointsDeep hK base.hdiscr σ₀ W p (baseOneBadPrimes B₀ N K B)
      (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl h))) ε base.yK :=
  ringClassHeegnerPointsDeepOfBaseAway B F hK base
    (bridgeDenomInt_ne_zero B) (bridge_isGamma0Fn_away_x B) (bridge_isGamma0Fn_away_y B)
    (smallPrimes_subset_baseOneBadPrimes B₀ N K B)
    (fun _ hv ↦ not_dvd_bridgeDenomInt_of_not_mem_baseOneBadPrimes B₀ N K B hv)
    σ₀ (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl h))) hHecke

end TauTrack.HeegnerDenom
