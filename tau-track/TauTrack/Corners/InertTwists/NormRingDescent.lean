/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormLocal
import TauTrack.Corners.InertTwists.RingAnnihilator

/-!
# The secondary class in a deep ring class tower

The ramification argument is adapted from KolyvaginDeep.Main,
deepHeegnerSystem_isSelmerAway. It applies also when the depth d of
descent is strictly smaller than the Heegner precision N.
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

open TauCeti.Multiquadratic MonoidAlgebra IsLocalRing ValuativeRel

namespace SecondTrace
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 5000

theorem ring_away (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N d : ℕ} (hd : d ≤ N) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N) (hρ : RhoBarSurjective W p)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p ^ d) w)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁)) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    have hmN : IsUnit ((p ^ d : ℕ) : K) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero d hp.out.ne_zero)).isUnit
    let hAN : ∀ (t : Finset (KolyvaginPlacePowAway K W p N B₁)),
        ∀ a : ((W⁄K)⁄(ringClassFieldOf K
          (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))).toAffine.Point,
          p ^ d • a = 0 → a = 0 :=
      fun t a ha ↦ nsmul_pow_eq_zero_of_nsmul_eq_zero
        (torsion_eq_zero_of_isAbelianGalois hp2 hK hρ hpK
          (ringClassFieldOf K (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))) d a ha
    ∀ h : normPoint H s s.card ∈ nsmulRange (p^d),
    IsSelmerAway (W⁄K) (p ^ d) ((s.image (fun ℓ ↦ ℓ.1.w) : Finset _) : Set _)
      (secondary H s hp.out (by have := hp.out.two_le; omega) hd h (hAN s) hmN) := by
  intro H hpK hmN hAN h v hv
  let D := datum H s hp.out (by have := hp.out.two_le; omega) hd h (hAN s)
  let emb := kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p) (B₁ := B₁) hN
  rcases v with w | w
  · have hw : w ∉ (s.image (fun ℓ ↦ ℓ.1.w) : Set _) := fun h ↦ hv ⟨w, h, rfl⟩
    have hw_ndvd : ¬ w.asIdeal ∣ Ideal.span {(kolyvaginConductor (s.map emb) : 𝓞 K)} := by
      intro hdvd
      have hspan : Ideal.span {(kolyvaginConductor (s.map emb) : 𝓞 K)} =
          ∏ ℓ ∈ s.map emb, ℓ.1.w.asIdeal := by
        rw [kolyvaginConductor, conductorOf, Nat.cast_prod, ← Ideal.prod_span_singleton]
        exact Finset.prod_congr rfl fun ℓ _ ↦ (kolyvaginPlace_asIdeal_eq hK ℓ).symm
      rw [hspan] at hdvd
      have hmem_s : ∀ u : Finset (KolyvaginPlaceAway K W p B₁),
          w.asIdeal ∣ ∏ ℓ ∈ u, ℓ.1.w.asIdeal → ∃ ℓ ∈ u, w.asIdeal ∣ ℓ.1.w.asIdeal := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty]
          intro h1'
          exact absurd (Ideal.isUnit_iff.mp (isUnit_of_dvd_one h1')) w.isPrime.ne_top
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          intro hmul
          rcases w.prime.dvd_or_dvd hmul with hwa | hwt
          · exact ⟨a, Finset.mem_insert_self a t, hwa⟩
          · obtain ⟨ℓ, hℓ, hwℓ⟩ := ih hwt
            exact ⟨ℓ, Finset.mem_insert_of_mem hℓ, hwℓ⟩
      obtain ⟨ℓ, hℓ, hwℓ⟩ := hmem_s (s.map emb) hdvd
      obtain ⟨q, hqs, rfl⟩ := Finset.mem_map.mp hℓ
      have heqw : w = q.1.w := HeightOneSpectrum.ext
        (q.1.w.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp hwℓ)).symm
      exact hw (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hqs, heqw.symm⟩))
    rw [toPointH1, secondary,DescentDatum.kappa,DescentDatum.explicitCoeff1_descentClass, map_neg, neg_eq_zero,
      (W⁄K).pointRes_eq_pointRes (placeEmb (Sum.inl w)) (localization w)]
    exact hloc w (kolyvaginConductor (s.map emb)) hw_ndvd D
  · have : Subsingleton (AbsoluteGaloisGroup w.Completion) :=
      subsingleton_absoluteGaloisGroup_of_isComplex w (IsTotallyComplex.isComplex w)
    set y := (W⁄K).pointRes (placeEmb (Sum.inr w)) (toPointH1 (W⁄K) (p ^ d) (secondary H s hp.out (by have := hp.out.two_le; omega) hd h (hAN s) hmN))
    induction y using QuotientAddGroup.induction_on with
    | H z' =>
      change H1pi _ _ z' = 0
      rw [← map_zero (H1pi _ _)]
      congr 1
      refine Subtype.ext (funext fun g ↦ ?_)
      rw [Subsingleton.elim g 1]
      have h1 := (mem_Z1_iff.mp z'.2).2 1 1
      rw [mul_one, one_smul] at h1
      have h0 : z'.1 1 = 0 := add_right_cancel (by rw [zero_add]; exact h1.symm)
      exact h0

end SecondTrace
end TauTrack.Corners.InertTwists
