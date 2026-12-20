/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.BipartiteRigidity

/-!
# All even minima, the first unit, and an explicit search depth

The two-prime operation gives simultaneous equality in every column.
The valuation at the empty support must be visible at the chosen precision.
No limit over coefficient rings is taken.
-/

@[expose] public section

open TauTrack.KolyvaginDeep
noncomputable section
namespace TauTrack.Corners.InertTwists.Bipartite

variable {ι : Type} [DecidableEq ι] {p k : ℕ} [hp : Fact p.Prime]

theorem unit_iff (x : ZMod (p^k)) : IsUnit x ↔ divExp p k x = 0 := by
  have hn := pow_ne_zero k hp.out.ne_zero
  let : NeZero (p^k) := ⟨hn⟩
  have hx := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) x
  have hd := ordExp_add_divExp hx
  have h : IsUnit x ↔ addOrderOf x = p^k := by
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, ZMod.addOrderOf_coe _ hn,
      Nat.div_eq_self, or_iff_right hn, Nat.coprime_comm]
  rw [h,addOrderOf_eq_pow_ordExp hx,(Nat.pow_right_injective hp.out.two_le).eq_iff]
  omega

namespace System

variable (D : System ι p k)

def Primitive : Prop := ∃ s, Even s.card ∧ IsUnit (D.value s)

omit hp in
/-- All supports, including those obtained in a different order. -/
theorem interlace_all (s : Finset ι) (j : Fin k) :
    D.col ∅ j ≤ D.col s j + (s.card + 1) / 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    have e : Adj s (insert i s) := .inl ⟨i,hi,rfl⟩
    rcases Nat.even_or_odd s.card with hs | hs
    · have h := (D.interlace _ _ hs e j).2
      rw [Nat.even_iff] at hs
      omega
    have he : Even (insert i s).card := by
      rw [Finset.card_insert_of_notMem hi]; exact hs.add_one
    have h := (D.interlace _ _ he e.symm j).1
    omega

/-- The defect is calculated at the root once its coefficient is nonzero. -/
def defect := D.depth ∅ - D.mass ∅

theorem visible (h : D.depth ∅ < k) :
    D.depth ∅ = D.defect + D.mass ∅ ∧
    ∀ s, D.depth s = min k (D.defect + D.mass s) := by
  obtain ⟨δ,_,_,hv⟩ := D.rigidity (by omega)
  have root := hv ∅
  have eq : D.defect = δ := by unfold defect; omega
  rw [eq]
  exact ⟨by omega,hv⟩

def minimumAt (r : ℕ) := D.defect + tailLen (D.col ∅) r

/-- A lower bound even through size 2r, attained at exactly that size. -/
theorem minimum (h : D.depth ∅ < k) (r : ℕ) :
    (∀ s : Finset ι, s.card ≤ 2*r → D.minimumAt r ≤ D.depth s) ∧
    ∃ s : Finset ι, s.card = 2*r ∧ D.depth s = D.minimumAt r := by
  obtain ⟨hr,hv⟩ := D.visible h
  have le : D.minimumAt r < k := by
    have hh : tailLen (D.col ∅) r ≤ D.mass ∅ := tail_mono _ _
    unfold minimumAt
    omega
  constructor
  · intro s hs
    have hm : tailLen (D.col ∅) r ≤ D.mass s := by
      unfold mass tailLen
      apply Finset.sum_le_sum
      intro j _
      have := D.interlace_all s j
      omega
    rw [hv]
    exact le_min le.le (Nat.add_le_add_left hm _)
  obtain ⟨s,_,_,hs,hc⟩ := D.extend (s := ∅) (by simp) r
  have hm : D.mass s = tailLen (D.col ∅) r := by simp [mass,tailLen,hc]
  exact ⟨s,by simpa using hs,by rw [hv,hm]; exact min_eq_right le.le⟩

omit hp in
/-- The differences are the paired exponents, including strict decreases. -/
theorem successive (r : ℕ) : D.minimumAt r = D.minimumAt (r+1) + row (D.col ∅) r := by
  unfold minimumAt
  rw [peel _ r,add_assoc]

/-- Exact criterion for the first definite unit. -/
theorem unit_through (h : D.depth ∅ < k) (r : ℕ) :
    (∃ s, Even s.card ∧ s.card ≤ 2*r ∧ IsUnit (D.value s)) ↔
      D.defect = 0 ∧ ∀ j, D.col ∅ j ≤ r := by
  obtain ⟨hl,s,hs,he⟩ := D.minimum h r
  rw [← tail_zero]
  constructor
  · rintro ⟨t,_,ht,hu⟩
    have hd : D.depth t = 0 := (unit_iff _).mp hu
    have z := hl t ht
    unfold minimumAt at z
    omega
  rintro ⟨hz,hc⟩
  refine ⟨s,hs.symm ▸ even_two_mul r,hs.le,(unit_iff _).mpr ?_⟩
  change D.depth s = 0
  rw [he,minimumAt,hz,hc,add_zero]

theorem primitive_iff (h : D.depth ∅ < k) : D.Primitive ↔ D.defect = 0 := by
  constructor
  · rintro ⟨s,hs,hu⟩
    exact ((D.unit_through h s.card).mp ⟨s,hs,by omega,hu⟩).1
  intro hz
  obtain ⟨s,hs,_,hu⟩ := (D.unit_through h (D.mass ∅)).mpr ⟨hz,column_le _⟩
  exact ⟨s,hs,hu⟩

/-- Bounded support size, without any bound on the primes themselves. -/
theorem bounded_unit (h : D.depth ∅ < k) : D.Primitive ↔
    ∃ s : Finset ι, s.card = 2 * D.depth ∅ ∧ IsUnit (D.value s) := by
  constructor
  · intro prim
    have hz := (D.primitive_iff h).mp prim
    have hm := (D.visible h).1
    obtain ⟨s,hs,he⟩ := (D.minimum h (D.depth ∅)).2
    have ht : tailLen (D.col ∅) (D.depth ∅) = 0 :=
      (tail_zero _).mpr fun j => (column_le _ j).trans (show D.mass ∅ ≤ D.depth ∅ by omega)
    refine ⟨s,hs,(unit_iff _).mpr ?_⟩
    change D.depth s = 0
    rw [he,minimumAt,ht,hz,add_zero]
  rintro ⟨s,hs,hu⟩
  exact ⟨s,by rw [hs]; exact even_two_mul _,hu⟩

end System
end TauTrack.Corners.InertTwists.Bipartite
