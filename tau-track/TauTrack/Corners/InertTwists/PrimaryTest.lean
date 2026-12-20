/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Group.Primary.Card
public import TauTrack.Unramified.H1Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField

/-!
# One finite test per prime

If G is torsion and G[N] is finite, an upper bound at p^(v_p(N)+1) for every
prime already forces finiteness and #G ∣ N. Indeed a larger p-part of the
order of a single element would give an element of order p^(v_p(N)+1)
in the tested group. Once the order of G is bounded the same layers are
its full primary components. This applies even before finiteness of Ш is known.
-/

@[expose] public section

open WeierstrassCurve TauCeti
namespace TauTrack.Corners.InertTwists

variable {G : Type*} [AddCommGroup G] {N : ℕ}

/-- Look one step beyond the proposed valuation, including at primes outside N. -/
def testOrder (N p : ℕ) := p ^ (N.factorization p + 1)

theorem bounded_orders (ht : IsAddTorsion G) (hn : N ≠ 0)
    (hb : ∀ p : ℕ, p.Prime →
      Nat.card (AddSubgroup.torsionBy G (testOrder N p)) ∣ p ^ N.factorization p)
    (x : G) : addOrderOf x ∣ N := by
  have hx := (ht x).addOrderOf_pos.ne'
  rw [← Nat.factorization_prime_le_iff_dvd hx hn]
  intro p hp
  by_contra! hl
  have hd : testOrder N p ∣ addOrderOf x :=
    (hp.pow_dvd_iff_le_factorization hx).mpr hl
  let y := (addOrderOf x / testOrder N p) • x
  have hy : addOrderOf y = testOrder N p := addOrderOf_nsmul_addOrderOf_sub hx hd
  have hm : y ∈ AddSubgroup.torsionBy G (testOrder N p) :=
    AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← hy, addOrderOf_nsmul_eq_zero])
  have hc := addOrderOf_dvd_natCard (⟨y, hm⟩ : AddSubgroup.torsionBy G (testOrder N p))
  rw [← AddSubgroup.addOrderOf_coe, hy] at hc
  exact Nat.pow_succ_factorization_not_dvd hn hp ((hc.trans (hb p hp)).trans
    (Nat.ordProj_dvd N p))

theorem primary_eq_layer {p : ℕ} (hp : p.Prime) (hn : N ≠ 0) (h : ∀ x : G, addOrderOf x ∣ N) :
    AddCommGroup.primaryComponent G p = AddSubgroup.torsionBy G (testOrder N p) := by
  let : Fact p.Prime := ⟨hp⟩
  ext x
  rw [AddSubgroup.torsionBy.nsmul_iff]
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := AddCommGroup.mem_primaryComponent_iff_addOrderOf.mp hx
    have hd := h x
    rw [hk, hp.pow_dvd_iff_le_factorization hn] at hd
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by
      rw [hk]; exact pow_dvd_pow _ (Nat.le_succ_of_le hd))
  · intro hx
    exact ⟨_, hx⟩

theorem finite_and_card_dvd_of_layers (ht : IsAddTorsion G) (hn : N ≠ 0)
    (hf : Finite (AddSubgroup.torsionBy G N))
    (hb : ∀ p : ℕ, p.Prime →
      Nat.card (AddSubgroup.torsionBy G (testOrder N p)) ∣ p ^ N.factorization p) :
    Finite G ∧ Nat.card G ∣ N := by
  have ho := bounded_orders ht hn hb
  have hall : AddSubgroup.torsionBy G N = ⊤ := by
    ext x
    simp only [AddSubgroup.mem_top, iff_true, AddSubgroup.torsionBy.nsmul_iff]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (ho x)
  have hfin : Finite G := by
    rw [hall] at hf
    exact Finite.of_surjective (fun x : (⊤ : AddSubgroup G) ↦ (x : G)) fun x ↦ ⟨⟨x,trivial⟩,rfl⟩
  refine ⟨hfin, (Nat.factorization_prime_le_iff_dvd Nat.card_pos.ne' hn).mp ?_⟩
  intro p hp
  apply (hp.pow_dvd_iff_le_factorization hn).mp
  rw [← TauCeti.AddCommGroup.natCard_primaryComponent G hp, primary_eq_layer hp hn ho]
  exact (hb p hp).trans (Nat.ordProj_dvd N p)

theorem card_eq_iff_layers (ht : IsAddTorsion G) (hn : N ≠ 0)
    (hf : Finite (AddSubgroup.torsionBy G N)) :
    Nat.card G = N ↔ ∀ p : ℕ, p.Prime →
      Nat.card (AddSubgroup.torsionBy G (testOrder N p)) = p ^ N.factorization p := by
  constructor
  · intro h p hp
    have : Finite G := Nat.finite_of_card_ne_zero (h.symm ▸ hn)
    have ho (x : G) : addOrderOf x ∣ N := h ▸ addOrderOf_dvd_natCard x
    rw [← primary_eq_layer hp hn ho, TauCeti.AddCommGroup.natCard_primaryComponent G hp, h]
  · intro h
    have hb := fun p hp ↦ (h p hp).dvd
    obtain ⟨hfin,hd⟩ := finite_and_card_dvd_of_layers ht hn hf hb
    refine Nat.dvd_antisymm hd ((Nat.factorization_prime_le_iff_dvd hn Nat.card_pos.ne').mp ?_)
    intro p hp
    apply (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp
    rw [← h p hp]
    exact AddSubgroup.card_addSubgroup_dvd_card _

theorem sha_torsion (W : WeierstrassCurve ℚ) : IsAddTorsion W.sha := by
  intro x
  exact (AddSubmonoid.isOfFinAddOrder_coe (H := W.sha.toAddSubmonoid) (x := x)).mp
    (TauTrack.Unramified.isAddTorsion_H1 (AbsoluteGaloisGroup ℚ) W.PointCoeff x.val)

end TauTrack.Corners.InertTwists
