/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ResidualTransfer

/-!
# The Frobenius fixed line at a rational auxiliary prime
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

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

/-- A nonzero proper subgroup of a group of order p² has order p. -/
theorem card_line {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V]
    (count : Nat.card V = p^2) {U : AddSubgroup V} (ne : U ≠ ⊥) (proper : U ≠ ⊤) :
    Nat.card U = p := by
  have : Finite V := Nat.finite_of_card_ne_zero (by rw [count]; exact pow_ne_zero _ hp.out.ne_zero)
  have hd : Nat.card U ∣ Nat.card V := ⟨U.index,by rw [mul_comm,U.index_mul_card]⟩
  rw [count] at hd
  obtain ⟨n,hn,en⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  interval_cases n
  · exact (ne ((AddSubgroup.eq_bot_iff_card U).mpr (by simpa using en))).elim
  · simpa using en
  exact (proper (AddSubgroup.eq_top_of_card_eq U (en.trans count.symm))).elim

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    {W : WeierstrassCurve k} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}

/-- The non-scalar Frobenius involution has a nonzero proper fixed
subgroup on W[p]. The index-two subgroup acts trivially. -/
theorem rational_torsion_line (i : KolyvaginPlacePow K W p (m+1)) :
    Nat.card (AddSubgroup.torsionBy (W⁄(i.v.adicCompletion k)).toAffine.Point p) = p := by
  let F := i.v.adicCompletion k
  let L := i.w.adicCompletion K
  let E := W⁄F
  let σ := localEmb i.v i.w
  let Φ := frobLift F
  let T := E.TorsionCoeff p
  let H := H0 (AbsoluteGaloisGroup F) T
  have fix (g : AbsoluteGaloisGroup F) (hg : g ∈ σ.fieldRange.fixingSubgroup) (x : T) :
      g • x = x := by
    obtain ⟨a,ha⟩ := (absoluteGaloisGroupEquivFixingSubgroup F L σ).surjective ⟨g,hg⟩
    apply (torsionEquiv F L σ E p).injective
    rw [← show (absoluteGaloisGroupEquivFixingSubgroup F L σ a : AbsoluteGaloisGroup F) = g
      from congrArg Subtype.val ha]
    refine (torsionEquiv_smul F L σ E p a x).trans ?_
    have h : ∀ y : (E⁄L).TorsionCoeff (p^1), a • y = y :=
      fun y => (i.ofLe (show 1 ≤ m+1 from Nat.succ_pos m)).smul_torsionCoeff_eq_self y a
    rw [pow_one] at h
    exact h _
  have deg : Module.finrank F L = 2 := by
    rw [← ramificationIndex_mul_inertiaDegree,i.isKolyvagin.ramificationIndex_eq,
      i.isKolyvagin.inertiaDegree_eq,one_mul]
  have out : Φ ∉ σ.fieldRange.fixingSubgroup :=
    frobLift_not_mem_fixingSubgroup σ (by rw [i.isKolyvagin.inertiaDegree_eq]; decide)
  rw [Nat.card_congr (E.baseTorsionEquivInvariants p).toEquiv]
  apply card_line (E.natCard_torsionCoeff (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit)
  · obtain ⟨x,hx⟩ := i.isKolyvagin.frob_ne (-1) (by simp)
    have sq : Φ • Φ • x = x := (i.toKolyvaginPlace (Nat.succ_pos m)).isKolyvagin.frob_sq x
    have mem : Φ • x + x ∈ H := by
      intro g
      by_cases hg : g ∈ σ.fieldRange.fixingSubgroup
      · exact fix _ hg _
      have h := fix _ (inv_mul_mem_of_not_mem σ deg hg out) (Φ • x + x)
      rw [mul_smul,inv_smul_eq_iff,smul_add Φ,sq,add_comm x] at h
      exact h
    intro e
    apply hx
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (AddSubgroup.mem_bot.mp (e ▸ mem))
  obtain ⟨x,hx⟩ := i.isKolyvagin.frob_ne 1 (by simp)
  intro e
  have mem : x ∈ H := by rw [show H = ⊤ from e]; trivial
  exact hx (by rw [one_smul]; exact mem Φ)

end TauTrack.Corners.InertTwists
