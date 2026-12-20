/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FixedSelmer
public import TauTrack.Level73.StrongBSD73
public import TauTrack.Level89.StrongBSD89
public import TauTrack.Level113.StrongBSD113
public import TauTrack.BSDBridge.StrongBSDCurves
public import TauTrack.GenusOneBSD.Selmer17a1

/-!
# Removing the rational summand in the definite setting

For an imaginary quadratic extension, fixed Selmer classes descend including
the local conditions. If the base curve has trivial Ш and rational point
group of order prime to the modulus, its entire quadratic Selmer group
therefore has negative sign. A twist isomorphism on Selmer groups reversing
conjugation then identifies that group with the rational twist layer.

The sign-reversing change of coordinates is an input. No reciprocity law,
primitivity, or finiteness of the full twist Ш is assumed.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

variable {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]

/-- The base curve contributes no classes, including at the odd primes
where a Galois image condition might fail. -/
theorem base_selmer_zero {m : ℕ} (hm : m ≠ 0)
    (hE : E.sha = ⊥) (hc : m.Coprime (Nat.card E.toAffine.Point))
    (s : E.selmerGroup (placeEmb (K := ℚ)) m) : s = 0 := by
  have hu : IsUnit (m : ℚ) := (Nat.cast_ne_zero.mpr hm).isUnit
  have hz : E.selmerShaMap (placeEmb (K := ℚ)) m s = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    have h := (E.selmerShaMap (placeEmb (K := ℚ)) m s).1.property
    have he : E.shafarevichTateGroup (placeEmb (K := ℚ)) = ⊥ :=
      (E.sha_eq_shafarevichTateGroup _).symm.trans hE
    exact (show ∀ x ∈ E.shafarevichTateGroup (placeEmb (K := ℚ)), x = 0 by
      rw [he]; exact fun _ hx => hx) _ h
  obtain ⟨x, rfl⟩ := (E.exact_kummerSelmerMap_selmerShaMap (placeEmb (K := ℚ)) hu s).mp hz
  have hx : x = 0 := by
    induction x using QuotientAddGroup.induction_on with
    | _ P =>
      have h : m • QuotientAddGroup.mk P = (0 : E.toAffine.Point ⧸ (nsmulAddMonoidHom
          (α := E.toAffine.Point) m).range) := by
        rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
        exact ⟨P,rfl⟩
      have ho := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h)
        ((addOrderOf_map_dvd (QuotientAddGroup.mk' _) P).trans (addOrderOf_dvd_natCard P))
      rw [hc, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at ho
      exact ho
  rw [hx, map_zero]

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

/-- Every Selmer class over the quadratic field has negative sign. -/
theorem quadratic_selmer_neg (hK : Module.finrank ℚ K = 2)
    (hg : g ∉ σ.fieldRange.fixingSubgroup) (hgg : g * g = 1)
    {m : ℕ} (hm : Odd m) (hE : E.sha = ⊥) (hc : m.Coprime (Nat.card E.toAffine.Point))
    (s : (E⁄K).selmerGroup (placeEmb (K := K)) m) :
    galoisConj ℚ K σ E m g s.1 = -s.1 := by
  have hh : g * g ∈ σ.fieldRange.fixingSubgroup := hgg.symm ▸ one_mem _
  obtain ⟨y,hy⟩ := fixed_selmer_lift hK σ E hm hg _
    (add_mem (galoisConj_mem_selmerGroup σ E m g s.property) s.property)
    (by rw [map_add, galoisConj_galoisConj ℚ K σ E m hh, add_comm])
  rw [base_selmer_zero (by obtain ⟨k,hk⟩ := hm; omega) hE hc y] at hy
  apply eq_neg_of_add_eq_zero_left
  exact hy.symm.trans (map_zero _)

/-- The geometric input required of the twist over the quadratic field.
Only the sign reversal on the quadratic Selmer group is requested. -/
structure SelmerTwist (σ : K →ₐ[ℚ] SeparableClosure ℚ) (g : AbsoluteGaloisGroup ℚ)
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] (m : ℕ) where
  equiv : (E⁄K).selmerGroup (placeEmb (K := K)) m ≃+
    (W⁄K).selmerGroup (placeEmb (K := K)) m
  sign : ∀ s, galoisConj ℚ K σ W m g (equiv s).1 =
    -(equiv ⟨galoisConj ℚ K σ E m g s.1, galoisConj_mem_selmerGroup σ E m g s.property⟩).1

namespace SelmerTwist

variable {p n : ℕ} [hp : Fact p.Prime] (t : SelmerTwist σ g E W (p ^ n))
    (hK : Module.finrank ℚ K = 2) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (hgg : g * g = 1) (hp2 : p ≠ 2) (hE : E.sha = ⊥)
    (hc : p.Coprime (Nat.card E.toAffine.Point))

/-- Restriction to the quadratic field becomes surjective after twisting. -/
def descend :
    (E⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) ≃+
      W.selmerGroup (placeEmb (K := ℚ)) (p ^ n) := by
  let res : W.selmerGroup (placeEmb (K := ℚ)) (p ^ n) →+
      (W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) :=
    { toFun := fun s ↦ ⟨W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p ^ n) s.1,
        torsionRes_sepEquiv_mem_selmerGroup_pow σ W (p ^ n) s.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  refine t.equiv.trans (AddEquiv.ofBijective res ⟨?_, ?_⟩).symm
  · exact fun _ _ h ↦ Subtype.ext
      (torsionRes_sepEquiv_injective_pow hK σ W hp2 n (congrArg Subtype.val h))
  · intro x
    obtain ⟨s, rfl⟩ := t.equiv.surjective x
    have ho := (hp.out.odd_of_ne_two hp2).pow (n := n)
    have hd := quadratic_selmer_neg hK hg hgg ho hE (hc.pow_left n) s
    have hf : galoisConj ℚ K σ W (p ^ n) g (t.equiv s).1 = (t.equiv s).1 := by
      rw [t.sign, show (⟨_,galoisConj_mem_selmerGroup σ E (p ^ n) g s.property⟩ :
        (E⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) = -s from Subtype.ext hd, map_neg]
      exact neg_neg _
    obtain ⟨y, hy⟩ := fixed_selmer_lift hK σ W ho hg _ (t.equiv s).property hf
    exact ⟨y, Subtype.ext hy⟩

/-- With two rational points on the twist, this is precisely its Ш layer. -/
def shaLayer (hw : Nat.card W.toAffine.Point = 2) :
    (E⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) ≃+ AddSubgroup.torsionBy W.sha (p ^ n) :=
  (t.descend hK hg hgg hp2 hE hc).trans (oddSelmerEquiv hw (hp.out.odd_of_ne_two hp2).pow)

include t hK hg hgg hp2 hE hc in
theorem selmerSize_eq_quadratic :
    selmerSize W (p ^ n) = Nat.card ((E⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) :=
  (Nat.card_congr (t.descend hK hg hgg hp2 hE hc).toEquiv).symm

end SelmerTwist

open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
open TauTrack.IsogenyBSD TauTrack.NeumannSetzer

/-- Inputs for eliminating the base summand at every odd modulus. -/
def OddBase (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop :=
  E.sha = ⊥ ∧ ∀ m : ℕ, Odd m → m.Coprime (Nat.card E.toAffine.Point)

theorem oddBase17 : OddBase E17Q := by
  refine ⟨TauTrack.BSDBridge.sha_E17Q_eq_bot, fun m hm => ?_⟩
  rw [card_point_eq_card_torsion_of_finrank_eq_zero E17Q
    TauTrack.GenusOneBSD.finrank_point_E17Q, TauTrack.GenusOneBSD.card_torsion_E17Q]
  exact (Nat.coprime_two_right.mpr hm).pow_right 2

theorem oddBase73 : OddBase E73Q := by
  refine ⟨sha_E73Q_eq_bot, fun m hm => ?_⟩
  rw [card_point_eq_card_torsion_of_finrank_eq_zero E73Q finrank_point_E73Q,
    card_torsion_E73Q]
  exact Nat.coprime_two_right.mpr hm

theorem oddBase89 : OddBase E89Q := by
  refine ⟨strongBSD_ns_89_pair.1.2.1, fun m hm => ?_⟩
  rw [card_point_eq_card_torsion_of_finrank_eq_zero E89Q strongBSD_ns_89_pair.1.1,
    show Nat.card (AddCommGroup.torsion E89Q.toAffine.Point) = 2 from
      card_torsion_nsE1 (k := 1) (N := 89) (by decide) (by decide)]
  exact Nat.coprime_two_right.mpr hm

theorem oddBase113 : OddBase E113Q := by
  refine ⟨strongBSD_ns_113_pair.1.2.1, fun m hm => ?_⟩
  rw [card_point_eq_card_torsion_of_finrank_eq_zero E113Q strongBSD_ns_113_pair.1.1,
    show Nat.card (AddCommGroup.torsion E113Q.toAffine.Point) = 2 from
      card_torsion_nsE1 (k := -2) (N := 113) (by decide) (by decide)]
  exact Nat.coprime_two_right.mpr hm

/-- Feed the count over the imaginary quadratic field to the rational
odd-layer tests, uniformly for each of the four base certificates above. -/
theorem OddBase.selmerSize_eq (b : OddBase E)
    {p n : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hK : Module.finrank ℚ K = 2) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (hgg : g * g = 1) (t : SelmerTwist σ g E W (p ^ n)) :
    selmerSize W (p ^ n) = Nat.card ((E⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) :=
  t.selmerSize_eq_quadratic hK hg hgg hp2 b.1 (b.2 p (hp.out.odd_of_ne_two hp2))

end TauTrack.Corners.InertTwists
