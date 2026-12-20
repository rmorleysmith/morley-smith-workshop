/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistedDescent
public import TauTrack.Corners.InertTwists.ConductorSquare
public import TauTrack.HeegnerDenom.RedFunctoriality

/-!
# Descending a Frobenius congruence through the signed trace

At g = f r, match the terms of the two relative traces by restriction
from K[qg] to K[qf]. The twist contributes χ(r) to Frobenius, while
the signed trace contributes χ(g). Their product is χ(f). The resulting
congruence pulls back faithfully to K[g], with the same multiplier k.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

section Square

variable {K : Type} [Field K] (V : WeierstrassCurve K)
  {A B C D : IntermediateField K (SeparableClosure K)}
  [FiniteDimensional K A] [IsAbelianGalois K A]
  [FiniteDimensional K B] [IsAbelianGalois K B]
  [FiniteDimensional K C] [IsAbelianGalois K C]
  [FiniteDimensional K D] [IsAbelianGalois K D]

private theorem map_trace (ac : A ≤ C) (P : (V⁄C).toAffine.Point)
    (σ : AbelianGal K C) (a : ℤ) :
    Affine.Point.map (W' := V.toAffine) (IntermediateField.inclusion ac)
        (abelianGalProj ac σ • (a • relTrace V ac P)) =
      a • (σ • orbitSum V ac P) := by
  apply (abelianGaloisLevel V C).incl_injective
  rw [abelianGaloisLevel_incl_map, smul_comm (abelianGalProj ac σ) a,
    map_zsmul, incl_smul_relTrace, map_zsmul]

private theorem match_traces (ab : A ≤ B) (ac : A ≤ C) (bd : B ≤ D) (cd : C ≤ D)
    (e : (abelianGalProj bd).ker ≃* (abelianGalProj ac).ker)
    (he : ∀ σ, (e σ).val = abelianGalProj cd σ.val)
    {R : Type*} [AddCommGroup R]
    (red : (V⁄D).toAffine.Point →+ R) (frob : (V⁄C).toAffine.Point →+ R)
    (P : (V⁄D).toAffine.Point) (Q : (V⁄C).toAffine.Point)
    (a b c k : ℤ) (hs : a * c = b)
    (h : ∀ δ : AbelianGal K D,
      k • red (δ • P) = k • (c • frob (abelianGalProj cd δ • Q)))
    (γ : AbelianGal K B) :
    k • red (Affine.Point.map (W' := V.toAffine) (IntermediateField.inclusion bd)
      (γ • (a • relTrace V bd P))) =
    k • frob (Affine.Point.map (W' := V.toAffine) (IntermediateField.inclusion ac)
      (abelianGalProj ab γ • (b • relTrace V ac Q))) := by
  obtain ⟨δ, rfl⟩ := abelianGalProj_surjective bd γ
  rw [abelianGalProj_comp, ← abelianGalProj_comp ac cd, map_trace, map_trace]
  simp only [orbitSum, Finset.smul_sum, map_sum]
  refine Fintype.sum_bijective e e.bijective _ _ fun σ => ?_
  rw [he, map_zsmul, map_zsmul, ← mul_smul δ, smul_comm k a, h,
    smul_comm a k, ← mul_smul a c, hs, map_mul, mul_smul (abelianGalProj cd δ)]

end Square

namespace ReadySource

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  {hK : Module.finrank ℚ K = 2}
  {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
  {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  (D : ReadySource hK hd N q E W)

/-- The twisted CM point before taking its relative trace. -/
def upperTwist (f : ℕ) [NeZero f] (hf : ¬ N ∣ f) :=
  D.d.atLevel (ringClassFieldOf_le hK (dvd_mul_right q f) D.mem) (D.upper f hf)

variable [IsGalois ℚ K] {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
  (hB : twoPlaces N q ⊆ B₁)

local notation "Place" => KolyvaginPlaceAway K W p B₁
local notation "r" => kolyvaginPrime K W p B₁

omit [IsTotallyComplex K] [Fact N.Prime] [NeZero N] [E.IsElliptic] [W.IsElliptic] in
include hB in
private theorem fresh (hK : Module.finrank ℚ K = 2) (s : Finset Place) (u : Place) :
    ¬ r u ∣ q * kolyvaginConductor (s.erase u) := by
  have hp := kolyvaginPrime_prime u
  have hq : ¬ r u ∣ q := fun h => u.2 (hB (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Fact.out).mp h)))
  have hf := not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s u
  exact fun h => (hp.dvd_mul.mp h).elim hq hf

omit [IsTotallyComplex K] [Fact N.Prime] [NeZero N] [E.IsElliptic] [W.IsElliptic] in
include hB in
theorem upperSplit (hK : Module.finrank ℚ K = 2) (s : Finset Place) (u : Place)
    (g : AbsoluteGaloisGroup (u.1.w.adicCompletion K)) :
    absoluteGaloisGroupMap (localization u.1.w) g ∈
      (ringClassFieldOf K (q * kolyvaginConductor (s.erase u))).fixingSubgroup :=
  localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert hK _
    (fresh hB hK s u) (kolyvaginPlace_asIdeal_eq hK u) (localization u.1.w) g

/-- The remaining reduction hypothesis is on one CM point and all of its translates. -/
def UpperFrob (s : Finset Place) (u : Place) (k : ℤ) : Prop :=
  ∀ γ : AbelianGal K (ringClassFieldOf K (q * kolyvaginConductor s)),
    k • ringClassRedAt W u.1 (D.goodAt hB u.1.v u.2) (q * kolyvaginConductor s)
      (γ • D.upperTwist _ (not_dvd_kolyvaginConductor hK D.H s)) =
    k • (legendreSym q (r u : ℤ) • ringClassFrobRedAt W u.1 (D.goodAt hB u.1.v u.2)
      (q * kolyvaginConductor s) (q * kolyvaginConductor (s.erase u)) (upperSplit hB hK s u)
      (abelianGalProj (ringClassFieldOf_le hK (mul_dvd_mul_left q
        (conductorOf_dvd_of_subset r (Finset.erase_subset u s)))) γ •
        D.upperTwist _ (not_dvd_kolyvaginConductor hK D.H (s.erase u))))

/-- S3 with exactly the multiplier from the congruence before the q-trace. -/
theorem trace_frob (s : Finset Place) (u : Place) (hu : u ∈ s) (k : ℤ)
    (h : D.UpperFrob hB s u k)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    k • ringClassRedAt W u.1 (D.goodAt hB u.1.v u.2) (kolyvaginConductor s) (γ • D.system s) =
      k • ringClassFrobRedAt W u.1 (D.goodAt hB u.1.v u.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase u)) (kolyvagin_localGalois_le_erase hK s u)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset r (Finset.erase_subset u s))) γ •
            D.system (s.erase u)) := by
  let g := kolyvaginConductor s
  let f := kolyvaginConductor (s.erase u)
  have he : g = f * r u := (Finset.mul_prod_erase s r hu).symm.trans (mul_comm _ _)
  have hp := kolyvaginPrime_prime u
  have : Fact (r u).Prime := ⟨hp⟩
  have hr := fresh hB hK s u
  have hs : legendreSym q (g : ℤ) * legendreSym q (r u : ℤ) = legendreSym q (f : ℤ) := by
    have hn : ((r u : ℤ) : ZMod q) ≠ 0 := by
      rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hp]
      exact fun h => u.2 (hB (Or.inr h.symm))
    rw [he, Nat.cast_mul, legendreSym.mul, mul_assoc]
    rcases legendreSym.eq_one_or_neg_one q hn with hχ | hχ <;> simp [hχ]
  let ab := ringClassFieldOf_le hK (conductorOf_dvd_of_subset r (Finset.erase_subset u s))
  let ac := ringClassFieldOf_le hK (dvd_mul_left f q)
  let bd := ringClassFieldOf_le hK (dvd_mul_left g q)
  let cd := ringClassFieldOf_le hK
    (mul_dvd_mul_left q (conductorOf_dvd_of_subset r (Finset.erase_subset u s)))
  let e := conductorSquare hK hd q f g (r u) he hr u.1.w (kolyvaginPlace_asIdeal_eq hK u)
  apply TauTrack.HeegnerDenom.eq_of_ringClassRedAt_ext_eq W u.1 _ bd ac _
    (upperSplit hB hK s u)
  exact match_traces (W⁄K) ab ac bd cd e (fun _ => rfl)
    (ringClassRedAt W u.1 (D.goodAt hB u.1.v u.2) (q*g))
    (ringClassFrobRedAt W u.1 (D.goodAt hB u.1.v u.2) (q*g) (q*f) (upperSplit hB hK s u))
    (D.upperTwist g (not_dvd_kolyvaginConductor hK D.H s))
    (D.upperTwist f (not_dvd_kolyvaginConductor hK D.H (s.erase u)))
    _ _ _ k hs h γ

end ReadySource

end TauTrack.Corners.InertTwists
