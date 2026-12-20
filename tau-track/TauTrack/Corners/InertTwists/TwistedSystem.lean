/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrimeModels
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative

/-!
# Distribution at arbitrary Kolyvagin depth

All subsets give the same product law, with the empty product acting by
the identity. The lifted norm equality uses the actual chosen generator
in KolyvaginDeep.Interface. No assertion of non-torsion is needed here.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

private theorem trace_refl {K : Type} [Field K] (V : WeierstrassCurve K)
    (L : IntermediateField K (SeparableClosure K)) [FiniteDimensional K L]
    [IsAbelianGalois K L] (P : (V⁄L).toAffine.Point) :
    relTrace V (le_refl L) P = P := by
  apply (abelianGaloisLevel V L).incl_injective
  rw [incl_relTrace, orbitSum, Finset.sum_eq_single 1]
  · simp
  · intro b _ hb
    exact (hb (Subtype.ext ((abelianGalProj_refl b.val).symm.trans b.property))).elim
  · simp

namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  (D : ReadySource hK hd N q E W)

variable {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
  (hB : twoPlaces N q ⊆ B₁)

local notation "Place" => KolyvaginPlaceAway K W p B₁
local notation "r" => kolyvaginPrime K W p B₁

include D hB in
theorem goodAt (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ B₁) :
    HasGoodReductionAt W v :=
  D.supported.good Fact.out Fact.out v (fun h => hv (hB h))

variable [IsGalois ℚ K]

/-- S1 at every finite set, including the empty conductor product. -/
def system (s : Finset Place) :=
  D.point (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK D.H s)

theorem trace_erase (s : Finset Place) (u : Place) (hu : u ∈ s) :
    relTrace (W⁄K) (ringClassFieldOf_le hK
      (conductorOf_dvd_of_subset r (Finset.erase_subset u s))) (D.system s) =
      frobeniusTraceAt W u.1.v (D.goodAt hB u.1.v u.2) • D.system (s.erase u) := by
  have hp := kolyvaginPrime_prime u
  have : Fact (r u).Prime := ⟨hp⟩
  have hn : r u ≠ N := fun h => u.2 (hB (Or.inl h))
  have hq : ¬ r u ∣ q := fun h => u.2 (hB (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Fact.out).mp h)))
  have hnd := not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s u
  have he : kolyvaginConductor s = kolyvaginConductor (s.erase u) * r u :=
    (Finset.mul_prod_erase s r hu).symm.trans (mul_comm _ _)
  rw [D.coeff u.1.v (D.good u.1.v hn)]
  exact D.trace_point _ _ (r u) he (fun h => (hp.dvd_mul.mp h).elim hq hnd)
    u.1.w (kolyvaginPlace_asIdeal_eq hK u) (not_dvd_kolyvaginConductor hK D.H _)
    (not_dvd_kolyvaginConductor hK D.H _) _ (D.hecke u.1.v hn)

/-- The scale factor for any interval of the conductor lattice. -/
theorem trace_subset (s t : Finset Place) (ht : t ⊆ s) :
    relTrace (W⁄K) (ringClassFieldOf_le hK (conductorOf_dvd_of_subset r ht)) (D.system s) =
      (∏ u ∈ s \ t, frobeniusTraceAt W u.1.v (D.goodAt hB u.1.v u.2)) • D.system t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s ⊆ t
    · have he := Finset.Subset.antisymm h ht
      subst s
      rw [trace_refl, Finset.sdiff_self, Finset.prod_empty, one_smul]
    obtain ⟨u, hu, hut⟩ := Finset.not_subset.mp h
    have hte : t ⊆ s.erase u := Finset.subset_erase.mpr ⟨ht, hut⟩
    have hdiff : (s \ t).erase u = s.erase u \ t := by ext; simp; tauto
    rw [← relTrace_trans _ (ringClassFieldOf_le hK (conductorOf_dvd_of_subset r hte))
      (ringClassFieldOf_le hK (conductorOf_dvd_of_subset r (Finset.erase_subset u s))),
      D.trace_erase hB s u hu, map_zsmul, ih _ (Finset.erase_ssubset hu) hte, ← mul_smul,
      ← hdiff, Finset.mul_prod_erase _
        (fun z : Place => frobeniusTraceAt W z.1.v (D.goodAt hB z.1.v z.2)) (Finset.mem_sdiff.mpr ⟨hu, hut⟩)]

/-- S2 in the exact group-ring normalisation used for derivatives. -/
theorem lifted_trace (s : Finset (KolyvaginPlaceAway K W p B₁))
    (u : KolyvaginPlaceAway K W p B₁) (hu : u ∈ s) :
    (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor s))).incl
      (groupRingAct _ _
        (liftedNorm ℤ
          (ringClassGen hK hd kolyvaginPrime_prime (kolyvaginPrime_injective hK)
            (fun ℓ => ℓ.1.w) (kolyvaginPlace_asIdeal_eq hK) s u)
          (kolyvaginPrime K W p B₁ u + 1))
        (D.system s)) =
      frobeniusTraceAt W u.1.v (D.goodAt hB u.1.v u.2) •
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.erase u)))).incl
          (D.system (s.erase u)) := by
  have : Fact (r u).Prime := ⟨kolyvaginPrime_prime u⟩
  have he : kolyvaginConductor s = kolyvaginConductor (s.erase u) * r u :=
    (Finset.mul_prod_erase s r hu).symm.trans (mul_comm _ _)
  have hc := (inertKernel hK hd _ _ (r u) he
    (not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s u)
    u.1.w (kolyvaginPlace_asIdeal_eq hK u)).1
  have hm := ringClassGen_mem_ker_erase hK hd kolyvaginPrime_prime
    (kolyvaginPrime_injective hK) (fun v => v.1.w) (kolyvaginPlace_asIdeal_eq hK) s hu
  have ho := orderOf_ringClassGen hK hd kolyvaginPrime_prime
    (kolyvaginPrime_injective hK) (fun v => v.1.w) (kolyvaginPlace_asIdeal_eq hK) s hu
  rw [← map_zsmul, ← D.trace_erase hB s u hu, incl_relTrace,
    orbitSum_eq_powers _ _ _ _ hm ho hc, liftedNorm, map_sum, LinearMap.sum_apply]
  simp_rw [groupRingAct_of]

/-- S5. This point is chosen once, independent of p and the auxiliary set. -/
def basePoint : (W⁄K).toAffine.Point :=
  let L := ringClassFieldOf K 1
  letI : Finite (AbelianGal K L) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  letI : Fintype (AbelianGal K L) := Fintype.ofFinite _
  (exists_basePointCoeff_eq_incl_sum (W⁄K) L (D.point 1 D.hN1)).choose

omit [IsGalois ℚ K] in
private theorem trace_one (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) (he : f = 1) :
    letI : Finite (AbelianGal K (ringClassFieldOf K f)) :=
      Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
    letI : Fintype (AbelianGal K (ringClassFieldOf K f)) := Fintype.ofFinite _
    (W⁄K).basePointCoeff D.basePoint =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl
        (∑ γ : AbelianGal K (ringClassFieldOf K f),
          γ • D.point f hf) := by
  subst f
  let _ : Finite (AbelianGal K (ringClassFieldOf K 1)) :=
    Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K 1)) := Fintype.ofFinite _
  exact (exists_basePointCoeff_eq_incl_sum (W⁄K) (ringClassFieldOf K 1)
    (D.point 1 D.hN1)).choose_spec

theorem trace_empty (p : ℕ) [Fact p.Prime] (B₁ : Set (HeightOneSpectrum (𝓞 ℚ))) :
    letI : Finite (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) :=
      Finite.of_injective AbelianGal.val (fun _ _ h => AbelianGal.ext h)
    letI : Fintype (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) := Fintype.ofFinite _
    (W⁄K).basePointCoeff D.basePoint =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K
        (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))).incl
        (∑ γ : AbelianGal K (ringClassFieldOf K
          (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁)))),
          γ • D.system ∅) :=
  D.trace_one _ (not_dvd_kolyvaginConductor hK D.H (∅ : Finset (KolyvaginPlaceAway K W p B₁)))
    (by simp [kolyvaginConductor, conductorOf])

end ReadySource

end TauTrack.Corners.InertTwists
