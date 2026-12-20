/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.BipartiteMatching
public import TauTrack.Corners.InertTwists.BipartiteThree
public import TauTrack.Corners.InertTwists.OddMatching

/-!
# Comparing the definite and derivative tests at one prime

Both constructions see the same rational primary group. The comparison
is primewise and requires no common auxiliary field or trace lattice.
-/

@[expose] public section

open TauTrack.BSDBridge WeierstrassCurve TauCeti TauTrack.KolyvaginDeep
open scoped Classical

noncomputable section
namespace TauTrack.Corners.InertTwists.Bipartite

variable {p k m : ℕ} [hp : Fact p.Prime] {W : WeierstrassCurve ℚ} [W.IsElliptic] {A : ℤ}

theorem kill_paired (c : Fin k → ℕ) (x : Paired p c) :
    p^(tailLen c 0) • x = 0 := by
  funext i j
  have hr := peel c j.val
  have hn := tail_mono c j.val
  have le : row c j.val ≤ tailLen c 0 := by omega
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_of_nsmul_eq_zero
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := row c j.val) (x i j))).trans
        (pow_dvd_pow _ le))

omit hp in
private theorem kill_all {G : Type*} [AddCommGroup G] {d : ℕ}
    (hd : d < k) (kill : ∀ x : G, p^k • x = 0 → p^d • x = 0)
    (x : G) (hm : p^m • x = 0) : p^d • x = 0 := by
  induction m generalizing x with
  | zero => simp only [pow_zero,one_smul] at hm; rw [hm,smul_zero]
  | succ m ih =>
    have hx := ih (p • x) (by rw [← mul_smul,← pow_succ]; exact hm)
    rw [← mul_smul,← pow_succ] at hx
    exact kill _ (addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_of_nsmul_eq_zero hx).trans (pow_dvd_pow _ hd)))

namespace Layer
variable (L : Layer W A p)

/-- Even a single layer bounds the exponent of the entire primary
component, regardless of the existence of systems at other primes. -/
theorem primary (h : FamilyData W A) (h2 : p ≠ 2) (hm : L.D.mass ∅ ≤ m) :
    AddSubgroup.torsionBy W.sha (p^m : ℕ) = AddCommGroup.primaryComponent W.sha p := by
  obtain ⟨_,hk⟩ := L.initial h
  have hl := (L.D.visible hk).1
  have hs : L.D.mass ∅ < precision A p := by omega
  have kill (x : W.sha) (hx : p^precision A p • x = 0) : p^(L.D.mass ∅) • x = 0 := by
    let y : AddSubgroup.torsionBy W.sha (p^precision A p) :=
      ⟨x,AddSubgroup.torsionBy.nsmul_iff.mpr hx⟩
    let e := (oddSelmerEquiv h.points ((hp.out.odd_of_ne_two h2).pow
      (n := precision A p))).symm.trans L.paired
    have hz : p^(L.D.mass ∅) • y = 0 := by
      apply e.injective
      rw [map_nsmul,map_zero]
      exact kill_paired _ _
    exact congrArg Subtype.val hz
  ext x
  rw [AddSubgroup.torsionBy.nsmul_iff, AddCommGroup.mem_primaryComponent]
  refine ⟨fun hx => ⟨m,hx⟩, ?_⟩
  rintro ⟨r,hr⟩
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_of_nsmul_eq_zero (kill_all hs kill x hr)).trans (pow_dvd_pow _ hm))

theorem size (h : FamilyData W A) (h2 : p ≠ 2) (hm : L.D.mass ∅ ≤ m) :
    selmerSize W (p^m) = p^(2 * L.D.mass ∅) := by
  have hc : selmerSize W (p^precision A p) = p ^ (2 * L.D.mass ∅) :=
    (Nat.card_congr L.paired.toEquiv).trans (card_paired _)
  have hk := (L.initial h).2
  have := (L.D.visible hk).1
  rw [← hc,selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),
    selmerSize_eq h.points ((hp.out.odd_of_ne_two h2).pow),L.primary h h2 hm,
    L.primary h h2 (m := precision A p) (by omega)]

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- At one prime the exact extra input for the auxiliary route is
the trace witness. The definite test needs none. -/
theorem peaks_iff (h : LocalFamily q W A) (h2 : p ≠ 2) :
    OddPeakTest N q E W p ((A/2).natAbs.factorization p) ↔
      TraceWitness N q E W (p^((A/2).natAbs.factorization p+1)) ∧ L.UnitTest := by
  obtain ⟨he,hk⟩ := L.initial h.toFamilyData
  have hm := (L.D.visible hk).1
  rw [← chain_iff_odd_peaks h h2, chain_iff_trace_lower h h2]
  refine and_congr_right fun _ => ?_
  rw [L.size h.toFamilyData h2 (by omega),← L.lower_iff h.toFamilyData,
    testOrder, L.size h.toFamilyData h2 (by unfold precision at hk; omega),
    predicted_valuation,Nat.pow_dvd_pow_iff_le_right hp.out.one_lt,
    Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
  omega

/-- At valuation one a single nonzero residual class suffices, with
no trace comparison and no search for a raised unit. -/
theorem residual_iff (h : FamilyData W A) (h2 : p ≠ 2)
    (h1 : (A/2).natAbs.factorization p = 1) :
    L.UnitTest ↔ selmerSize W p ≠ 1 := by
  obtain ⟨he,hk⟩ := L.initial h
  have hm := (L.D.visible hk).1
  have hsize := L.size h h2 (m := 1) (by omega)
  rw [pow_one] at hsize
  have hz : p^(2 * L.D.mass ∅) = 1 ↔ 2 * L.D.mass ∅ = 0 := by
    exact (show p^(2 * L.D.mass ∅) = p^0 ↔ _ from
      (Nat.pow_right_injective hp.out.two_le).eq_iff)
  rw [hsize,ne_eq,hz,UnitTest,predicted_valuation,← he,← L.D.bounded_unit hk,
    L.D.primitive_iff hk]
  omega

end Layer

/-- Specialization to both nonunit examples. Only a 3-layer is requested.
The other primes may use any independent method of proof. -/
theorem pair_iff_nine (h : FamilyData W A) (hA : (A/2).natAbs = 3) (L : Layer W A 3) :
    FormalConjectures.StrongBSD W.toAffine ↔
      (∃ s : Finset L.Site, s.card = 2 ∧ IsUnit (L.D.value s)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → selmerSize W p = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have v : (predicted A).factorization 3 = 2 := by
    rw [predicted_valuation,hA,Nat.Prime.factorization_self Nat.prime_three]
  rw [h.strong_iff_nine hA]
  apply and_congr_left'
  have hu : selmerSize W (testOrder (predicted A) 3) ∣ 3 ^ (predicted A).factorization 3 :=
    ⟨_,(L.count h).symm⟩
  have hl := L.lower_iff h
  unfold Layer.UnitTest testOrder at hl
  unfold testOrder at hu
  rw [v] at hu hl
  exact (show selmerSize W 27 = 9 ↔ 9 ∣ selmerSize W 27 from
    ⟨fun he => he.symm.dvd,fun hd => Nat.dvd_antisymm hu hd⟩).trans hl

theorem residual_iff_nine (h : FamilyData W A) (hA : (A/2).natAbs = 3) (L : Layer W A 3) :
    FormalConjectures.StrongBSD W.toAffine ↔
      selmerSize W 3 ≠ 1 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → selmerSize W p = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : (A/2).natAbs.factorization 3 = 1 := by
    rw [hA,Nat.Prime.factorization_self Nat.prime_three]
  rw [pair_iff_nine h hA L,← L.residual_iff h (by decide) h1, Layer.UnitTest,
    predicted_valuation,h1]

end TauTrack.Corners.InertTwists.Bipartite
