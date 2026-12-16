/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.HeegnerDenom.SystemHecke
import TauTrack.HeegnerDenom.SystemDenom
import TauTrack.KolyvaginDeep.Interface

/-!
# Depth-`n` Heegner-point constructors from `HeegnerDenom`

Extends `SystemHecke` and `SystemDenom` from depth two (`s.card ≤ 2`) to **all** finite sets
`s : Finset (KolyvaginPlaceAway K W p B₁)` of Kolyvagin places:

* `ringClassHeegnerPointsDeepOfHeckeBaseAway` & `ringClassHeegnerPointsDeepOfHeckeBase`:
  produces `RingClassHeegnerPointsMulDeep` from any `DenomBridge`, `HeckeBezout ℓ`, and
  `HeckeBaseOne`, with the same finite bad-prime set `heckeBadPrimes`.
* `exists_ringClassHeegnerPointsDeep_of_two_hecke`: two-prime coprime Hecke cover for all depths.
* `ringClassHeegnerPointsDeepOfDenomBaseAway` & `ringClassHeegnerPointsDeepOfDenomBase`:
  produces `RingClassHeegnerPointsDeep` from any `DenomBridge`, `FrickeBezout`, and `DenomBaseOne`,
  with the same finite bad-prime set `denomBadPrimes`.

All underlying point constructions, trace relations, Frobenius congruences, and conjugation laws in
`SystemHecke` and `SystemDenom` are already uniform in `s`.
-/

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open IsDedekindDomain
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerBridge.BaseOne
open TauTrack.KolyvaginDeep
open scoped MatrixGroups Manifold NumberField

namespace TauTrack.HeegnerDenom

noncomputable section DeepConstructors

open scoped Classical in
/-- **Depth-`n` `RingClassHeegnerPointsMulDeep` constructor from an explicit `HeckeAwayWitness`**,
uniform in all finite sets `s` of Kolyvagin places. -/
def ringClassHeegnerPointsDeepOfHeckeBaseAway
    {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezout ℓ)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : HeckeAwayWitness hb M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_small_ℓ : baseOneSmallPrimes (N * ℓ) K ⊆ B₁)
    (hB₁_ℓ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ ℓ)
    (hB₁_deg : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (heckePolyJ hb).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ))
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ hb.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (hb.m.den : ℤ)))
    (hB₁_d₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.trace ℚ K base.d₀).den : ℤ)) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (Algebra.norm ℚ base.d₀).num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.norm ℚ base.d₀).den : ℤ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • D.base.param τ) :
    RingClassHeegnerPointsMulDeep hK base.hdiscr σ₀ W p B₁ hgood ε hb.a_ℓ base.yK :=
  let ψ : SeparableClosure K →+* ℂ := embK σ₀ hK base.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK :=
    RingHom.ext (embK_algebraMap σ₀ hK base.ιK)
  { y := fun s ↦ heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg s
    trace_y_empty := trace_y_empty_heckeSystemPoint hb hK base ψ hB₁_small hB₁_deg
    trace := fun s q hq ↦
      trace_heckeSystemPoint hb hK base ψ hψ hB₁_small hB₁_deg hgood hHecke s q hq
    frob_cong_mul := fun s q hq γ ↦
      frob_cong_heckeSystemPoint_of_away hb hK base ψ hψ hW hB₁_small hB₁_small_ℓ hB₁_ℓ
        hB₁_deg hB₁_M hB₁_m hB₁_d₀ hgood s q hq γ
    τ₀ := complexConj σ₀ ψ
    τ₀_not_mem := complexConj_not_mem_fixingSubgroup σ₀ ψ
    σ' := fun s ↦ heckeConjSigma hK base ψ s
    t := fun s ↦ conjTorsion fr.T₀ s
    isOfFinAddOrder_t := fun s ↦ isOfFinAddOrder_conjTorsion fr.isOfFinAddOrder_T₀ s
    conj_y := fun s ↦
      conj_heckeSystemPoint hb hK base ψ hψ (isComplexConj_complexConj σ₀ ψ)
        (complexConj_not_mem_fixingSubgroup σ₀ ψ) hB₁_small hB₁_deg s }

open scoped Classical in
/-- **Automatic depth-`n` `RingClassHeegnerPointsMulDeep` constructor for a Hecke chart**
at any prime level `N` with finite bad-prime set `B₁ = heckeBadPrimes B₀ N ℓ K hb base`. -/
def ringClassHeegnerPointsDeepOfHeckeBase
    {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezout ℓ)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [Fact p.Prime] (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p (heckeBadPrimes B₀ N ℓ K hb base)) (τ : ℍ),
      ∑ A ∈ primitiveReps
          ((kolyvaginPrime K W p (heckeBadPrimes B₀ N ℓ K hb base) q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood₀ q.1.v fun h ↦
              q.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) •
            D.base.param τ) :
    RingClassHeegnerPointsMulDeep hK base.hdiscr σ₀ W p (heckeBadPrimes B₀ N ℓ K hb base)
      (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
      ε hb.a_ℓ base.yK :=
  ringClassHeegnerPointsDeepOfHeckeBaseAway hb hK base (heckeAwayWitness_heckeAwayInt hb)
    (fun _ hv ↦ Or.inl (Or.inr hv))
    Set.subset_union_right
    (fun _ hv h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    (fun _ hv ↦ not_lt.mp fun h ↦ hv (Or.inl (Or.inl (Or.inr h))))
    (fun _ hv h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _)))))))
    (fun _ hv ↦
      ⟨fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)))))),
       fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right h _) _) _) _))))))⟩)
    (fun _ hv ↦
      ⟨fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)))))),
       fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)))))),
       fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (dvd_mul_of_dvd_right h _))))))⟩)
    σ₀ (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) hHecke

open scoped Classical in
/-- **Two-prime coprime Hecke cover at all depths**: given two Hecke–Bézout certificates
`hb₁`, `hb₂` with coprime Hecke eigenvalues, every prime `p` is served by a
`RingClassHeegnerPointsMulDeep` with finite bad-prime set and `(k : ZMod p) ≠ 0`. -/
theorem exists_ringClassHeegnerPointsDeep_of_two_hecke
    {N ℓ₁ ℓ₂ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε}
    (hb₁ : D.HeckeBezout ℓ₁) (hb₂ : D.HeckeBezout ℓ₂) (hcop : IsCoprime hb₁.a_ℓ hb₂.a_ℓ)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [hp : Fact p.Prime] {B₀ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₀ : B₀.Finite)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke₀ : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ B₀) (τ : ℍ),
      ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)
          A • τ) =
          frobeniusTraceAt W v (hgood₀ v hv) • D.base.param τ) :
    ∃ (B₁ : Set (HeightOneSpectrum (𝓞 ℚ))) (_ : B₁.Finite)
      (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v) (k : ℤ),
      (k : ZMod p) ≠ 0 ∧
        Nonempty (RingClassHeegnerPointsMulDeep hK base.hdiscr σ₀ W p B₁ hgood ε k base.yK) := by
  by_cases h1 : (hb₁.a_ℓ : ZMod p) ≠ 0
  · refine ⟨heckeBadPrimes B₀ N ℓ₁ K hb₁ base, finite_heckeBadPrimes hB₀ N ℓ₁ K hb₁ base,
      fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))),
      hb₁.a_ℓ, h1, ⟨ringClassHeegnerPointsDeepOfHeckeBase hb₁ hK base B₀ σ₀ hgood₀
        fun q τ ↦ hHecke₀ q.1.v (fun h ↦ q.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) τ⟩⟩
  · push Not at h1
    have h2 : (hb₂.a_ℓ : ZMod p) ≠ 0 := by
      intro h2'
      obtain ⟨u, v, huv⟩ := hcop
      have h0 : (1 : ZMod p) = 0 := by
        have hc := congrArg (Int.cast : ℤ → ZMod p) huv
        simp only [Int.cast_add, Int.cast_mul, Int.cast_one, h1, h2', mul_zero, add_zero] at hc
        exact hc.symm
      have : NeZero p := ⟨hp.out.ne_zero⟩
      exact one_ne_zero h0
    refine ⟨heckeBadPrimes B₀ N ℓ₂ K hb₂ base, finite_heckeBadPrimes hB₀ N ℓ₂ K hb₂ base,
      fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))),
      hb₂.a_ℓ, h2, ⟨ringClassHeegnerPointsDeepOfHeckeBase hb₂ hK base B₀ σ₀ hgood₀
        fun q τ ↦ hHecke₀ q.1.v (fun h ↦ q.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))) τ⟩⟩

open scoped Classical in
/-- **Depth-`n` `RingClassHeegnerPointsDeep` constructor for a Fricke–Bézout chart**
from an explicit `AwayWitness`. -/
def ringClassHeegnerPointsDeepOfDenomBaseAway
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : DenomBaseOne D fr bez K hK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : AwayWitness bez M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bez.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (bez.m.den : ℤ)))
    (hB₁_T : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      RatPointGoodAt W (Rat.HeightOneSpectrum.primesEquiv v : ℕ) fr.T₀)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • D.base.param τ) :
    RingClassHeegnerPointsDeep hK base.hdiscr σ₀ W p B₁ hgood ε base.yK :=
  let ψ : SeparableClosure K →+* ℂ := embK σ₀ hK base.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK :=
    RingHom.ext (embK_algebraMap σ₀ hK base.ιK)
  { y := fun s ↦ denomSystemPoint bez hK base ψ hB₁_small s
    trace_y_empty := trace_y_empty_denomSystemPoint bez hK base ψ hB₁_small
    trace := fun s q hq ↦ trace_denomSystemPoint bez hK base ψ hψ hB₁_small hgood hHecke s q hq
    frob_cong := fun s q hq γ ↦
      frob_cong_denomSystemPoint_of_away bez hK base ψ hψ hW hB₁_small hB₁_M hB₁_m hB₁_T hgood s q
        hq γ
    τ₀ := complexConj σ₀ ψ
    τ₀_not_mem := complexConj_not_mem_fixingSubgroup σ₀ ψ
    σ' := fun s ↦ denomConjSigma bez hK base ψ s
    t := fun s ↦ conjTorsion fr.T₀ s
    isOfFinAddOrder_t := fun s ↦ isOfFinAddOrder_conjTorsion fr.isOfFinAddOrder_T₀ s
    conj_y := fun s ↦
      conj_denomSystemPoint bez hK base ψ hψ (isComplexConj_complexConj σ₀ ψ)
        (complexConj_not_mem_fixingSubgroup σ₀ ψ) hB₁_small s }

open scoped Classical in
/-- **Automatic depth-`n` `RingClassHeegnerPointsDeep` constructor for `DenomBridge` +
`FrickeBezout`**, with finite bad-prime set `B₁ = denomBadPrimes B₀ N K bez`. -/
def ringClassHeegnerPointsDeepOfDenomBase
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : DenomBaseOne D fr bez K hK)
    {p : ℕ} [Fact p.Prime] (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p (denomBadPrimes B₀ N K bez)) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p (denomBadPrimes B₀ N K bez) q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood₀ q.1.v fun h ↦ q.2 (Or.inl (Or.inl h))) •
            D.base.param τ) :
    RingClassHeegnerPointsDeep hK base.hdiscr σ₀ W p (denomBadPrimes B₀ N K bez)
      (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl h))) ε base.yK :=
  ringClassHeegnerPointsDeepOfDenomBaseAway bez hK base (awayWitness_denomAwayInt bez)
    Set.subset_union_right
    (fun _ hv h ↦ hv (Or.inl (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h _) _) _))))
    (fun _ hv ↦ ⟨fun h ↦ hv (Or.inl (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h _) _) _))),
      fun h ↦ hv (Or.inl (Or.inr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)))⟩)
    (fun _ hv ↦ ratPointGoodAt_of_not_dvd_ratPointDenom fr.T₀
      fun h ↦ hv (Or.inl (Or.inr (dvd_mul_of_dvd_right h _))))
    σ₀ (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl (Or.inl h))) hHecke

end DeepConstructors

end TauTrack.HeegnerDenom
