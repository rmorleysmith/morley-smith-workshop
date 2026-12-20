/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormTrace

/-!
# A secondary cohomology class at any layer of vanishing

We use the existing Galois level and its Kummer descent on the twice
traced point. Neither nonvanishing nor divisibility by the class number
is assumed. The class is compared with direct descent when available.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists
open Polynomial Finset TauCeti TauTrack.Kolyvagin WeierstrassCurve

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N d : ℕ}

variable (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)

namespace SecondTrace
open TauCeti.ContCohomology

variable (hp : p.Prime) (odd : 2 < p) (hd : d ≤ N)
    (h : normPoint H s s.card ∈ nsmulRange (p^d))
    (hA : ∀ a : A s, p^d • a = 0 → a = 0)

def datum : DescentDatum (H.level s).N (p^d) ((H.level s).incl (twice H s)) :=
  (H.level s).descentDatum hA (invariant H s hp odd hd h)

variable [E.IsElliptic] (hu : IsUnit ((p^d : ℕ) : F))

def secondary : H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff (p^d)) :=
  (datum H s hp odd hd h hA).kappa hu

theorem class_congr {x y : A s}
    (D : DescentDatum (H.level s).N (p^d) ((H.level s).incl x))
    (D' : DescentDatum (H.level s).N (p^d) ((H.level s).incl y))
    (a : ℕ) (he : y - a • x ∈ nsmulRange (p^d)) :
    D'.kappa hu = a • D.kappa hu := by
  obtain ⟨u,hu'⟩ := he
  change p^d • u = y - a • x at hu'
  have ht : (H.level s).incl y = (a : ℤ) • (H.level s).incl x + p^d • (H.level s).incl u := by
    rw [natCast_zsmul,← map_nsmul,← map_nsmul,hu',← map_add,add_sub_cancel]
  unfold DescentDatum.kappa
  rw [D.descentClass_eq_zsmul _ D' _ a (fun _ hn => (H.level s).smul_incl_of_mem u hn) ht,
    natCast_zsmul]

theorem class_independent (hs : s.Nonempty) {U T : Finset (Γ s)}
    (hu' : Reps (conductor H s) U) (ht : Reps (conductor H s) T)
    (D : DescentDatum (H.level s).N (p^d)
      ((H.level s).incl (orbit T (orbit U (raw H s (s.card+1)))))) :
    D.kappa hu = secondary H s hp odd hd h hA hu := by
  have e := class_congr H s hu (datum H s hp odd hd h hA) D 1
    (by rw [one_smul]; exact independent H s hp odd hd hs h hu' ht)
  rwa [one_smul] at e

theorem compare_direct (hg : ∀ g : Γ s, g • next H s - next H s ∈ nsmulRange (p^d)) :
    secondary H s hp odd hd h hA hu =
      (H.R s).card • ((H.level s).descentDatum hA hg).kappa hu := by
  apply class_congr H s hu
  rw [twice,orbit,← Finset.sum_const,← Finset.sum_sub_distrib]
  exact AddSubgroup.sum_mem _ (fun g _ => hg g)

/-- Applies to every iterated trace at the same level. -/
theorem datum_zero {x : A s}
    (D : DescentDatum (H.level s).N (p^d) ((H.level s).incl x)) :
    D.kappa hu = 0 ↔ x ∈ nsmulRange (p^d) := by
  obtain ⟨R,hR⟩ := exists_nsmul_eq_of_isUnit (W := E) hu ((H.level s).incl x)
  rw [D.kappa_eq_descentClass hu hR]
  constructor
  · intro hz
    rw [DescentDatum.descentClass, H1pi, QuotientAddGroup.mk'_apply, H1pi_eq_zero_iff, mem_B1_iff] at hz
    obtain ⟨T,hT⟩ := hz
    have hf (n) (hn : n ∈ (H.level s).N) : n • (R - T.val) = R - T.val := by
      have he : n • T.val - T.val = n • R - R :=
        (congrArg Subtype.val (hT n)).trans (D.coe_descentCocycle_of_mem hR hn)
      rw [smul_sub]
      rw [← sub_eq_zero, show n • R - n • T.val - (R - T.val) =
        (n • R - R) - (n • T.val - T.val) by abel, he, sub_self]
    obtain ⟨a,ha⟩ := (H.level s).exists_incl_eq _ hf
    refine ⟨a,(H.level s).incl_injective ?_⟩
    rw [nsmulAddMonoidHom_apply,map_nsmul,ha,smul_sub,AddSubgroup.torsionBy.nsmul_iff.mp T.2,
      sub_zero,hR]
  rintro ⟨a,ha⟩
  have he := D.descentClass_eq_zsmul hR D hR 0
    (T := (H.level s).incl a) (fun _ hn => (H.level s).smul_incl_of_mem a hn)
    (by rw [zero_smul, zero_add, ← map_nsmul]; exact congrArg (H.level s).incl ha.symm)
  rwa [zero_zsmul] at he

theorem secondary_zero :
    secondary H s hp odd hd h hA hu = 0 ↔ twice H s ∈ nsmulRange (p^d) :=
  datum_zero H s hu (datum H s hp odd hd h hA)

end SecondTrace
end TauTrack.Corners.InertTwists
