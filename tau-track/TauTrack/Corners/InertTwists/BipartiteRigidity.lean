/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.BipartiteColumns
public import TauTrack.Corners.InertTwists.BipartiteCore

/-!
# Finite bipartite rigidity from local data

Numerical form of Howard, *Bipartite Euler systems*, §§2.3–2.5. The
reciprocity input is an equality of orders on each edge, with no global
choice of units. Both directions of level raising occur in the same field.
No common defect, connectedness, global minimum or BSD bound is assumed.
-/

@[expose] public section

open TauTrack.KolyvaginDeep

noncomputable section
namespace TauTrack.Corners.InertTwists.Bipartite

variable {ι : Type} [DecidableEq ι] {p k : ℕ}

theorem Adj.symm {s t : Finset ι} (h : Adj s t) : Adj t s := Or.symm h

theorem Adj.odd {s t : Finset ι} (h : Adj s t) (hs : Even s.card) : Odd t.card := by
  rcases h with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [Finset.card_insert_of_notMem hi]
    exact hs.add_one
  rw [Finset.card_insert_of_notMem hi] at hs
  rw [Nat.even_iff] at hs
  rw [Nat.odd_iff]; omega

/-- The coefficient at an odd vertex is expressed on a free line. On an
edge from odd t to even s, y is the local image of its generator (up to a
unit). Its index is bounded below by the half-length difference. Equality
is needed only when the even half-length is strictly below precision. -/
structure System (ι : Type) [DecidableEq ι] (p k : ℕ) where
  col : Finset ι → Fin k → ℕ
  value : Finset ι → ZMod (p^k)
  interlace : ∀ s t, Even s.card → Adj s t → ∀ j, col t j ≤ col s j ∧ col s j ≤ col t j + 1
  detect : ∀ s, Even s.card → ∃ i ∉ s,
    tailLen (col (insert i s)) 0 + row (col s) 0 ≤ tailLen (col s) 0
  /-- A fresh site detecting the free generator isomorphically. -/
  free : ∀ t, Odd t.card → ∃ i ∉ t, tailLen (col (insert i t)) 0 ≤ tailLen (col t) 0 ∧
    ordExp p (value (insert i t)) = ordExp p (value t)
  residual : Residual (fun s => tailLen (col s) 0 = 0)
  reciprocity : ∀ s t, Even s.card → Adj s t →
    ∃ y : ZMod (p^k),
      tailLen (col s) 0 - tailLen (col t) 0 ≤ divExp p k y ∧
      (tailLen (col s) 0 < k → divExp p k y = tailLen (col s) 0 - tailLen (col t) 0) ∧
      ordExp p (value s) = ordExp p (p ^ divExp p k (value t) • y)

namespace System

variable (D : System ι p k) {s t : Finset ι}

def mass (s : Finset ι) := tailLen (D.col s) 0

def depth (s : Finset ι) := divExp p k (D.value s)

theorem edge_le (hs : Even s.card) (e : Adj s t) : D.mass t ≤ D.mass s :=
  by
    unfold mass tailLen
    exact Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right (D.interlace s t hs e j).1 0

/-- An odd vertex returns to an even one with all paired columns unchanged. -/
theorem same (ht : Odd t.card) :
    ∃ i ∉ t, Even (insert i t).card ∧ D.col (insert i t) = D.col t ∧
      D.depth (insert i t) = D.depth t := by
  obtain ⟨i,hi,h,hv⟩ := D.free t ht
  have he : Even (insert i t).card := by
    rw [Finset.card_insert_of_notMem hi]
    exact ht.add_one
  refine ⟨i,hi,he,?_,congrArg (k - ·) hv⟩
  have le (j) := (D.interlace _ _ he (.inr ⟨i,hi,rfl⟩) j).1
  funext j
  by_contra hn
  simp only [tailLen, Nat.sub_zero] at h
  exact (not_lt.mpr h) (Finset.sum_lt_sum (fun a _ => le a)
    ⟨j,Finset.mem_univ j,lt_of_le_of_ne (le j) (Ne.symm hn)⟩)

/-- The same two insertions remove a full row, including at a strict drop. -/
theorem step (hs : Even s.card) :
    ∃ t u : Finset ι, Adj s t ∧ Adj u t ∧ Even u.card ∧ s ⊆ u ∧
      u.card = s.card + 2 ∧ D.col u = D.col t ∧ D.depth u = D.depth t ∧
      ∀ j, D.col u j = D.col s j - 1 := by
  obtain ⟨i,hi,h⟩ := D.detect s hs
  have e : Adj s (insert i s) := .inl ⟨i,hi,rfl⟩
  obtain ⟨r,hr,he,hc,hv⟩ := D.same (e.odd hs)
  refine ⟨_,_,e,.inr ⟨r,hr,rfl⟩,he,
    (Finset.subset_insert _ _).trans (Finset.subset_insert _ _),?_,hc,hv,?_⟩
  · rw [Finset.card_insert_of_notMem hr, Finset.card_insert_of_notMem hi]
  rw [hc]
  exact sharp_columns (fun j => (D.interlace _ _ hs e j).2) h

theorem extend (hs : Even s.card) (r : ℕ) :
    ∃ u, Even u.card ∧ s ⊆ u ∧ u.card = s.card + 2*r ∧ ∀ j, D.col u j = D.col s j - r := by
  induction r with
  | zero => exact ⟨s,hs,Finset.Subset.refl _,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨t,ht,hst,hct,hc⟩ := ih
    obtain ⟨_,u,_,_,hu,htu,hcu,_,_,hf⟩ := D.step ht
    refine ⟨u,hu,hst.trans htu,by omega,fun j => ?_⟩
    rw [hf,hc,Nat.sub_sub]

theorem core_exists : ∃ t, D.mass t = 0 ∧ Even t.card := by
  obtain ⟨u,hu,_,_,hc⟩ := D.extend (s := ∅) (by simp) (D.mass ∅)
  refine ⟨u,(tail_zero _).mpr fun j => ?_,hu⟩
  rw [hc, mass, Nat.sub_eq_zero_of_le (column_le _ _)]

variable [Fact p.Prime]

theorem transport (hs : Even s.card) (e : Adj s t) :
    min k (D.depth t + (D.mass s - D.mass t)) ≤ D.depth s ∧
    (D.mass s < k → D.depth s = min k (D.depth t + (D.mass s - D.mass t))) := by
  obtain ⟨y,hb,hsh,hl⟩ := D.reciprocity s t hs e
  exact local_reading (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) y) hb hsh
    (congrArg (k - ·) hl)

theorem flat (hs : Even s.card) (e : Adj s t) (h : D.mass s = D.mass t)
    (hk : D.mass s < k) : D.depth s = D.depth t := by
  rw [(D.transport hs e).2 hk,h,Nat.sub_self,add_zero]
  exact min_eq_right (divExp_le _ _ _)

theorem core_eq (hk : 0 < k) (hs : D.mass s = 0) (ht : D.mass t = 0)
    (he : Even t.card) : D.depth s = D.depth t := by
  apply core_const (fun u => D.mass u = 0) D.depth _ _ D.residual.closer hs ht he
  · intro a b e ha hb
    rcases Nat.even_or_odd a.card with h | h
    · exact D.flat h e (ha.trans hb.symm) (ha.symm ▸ hk)
    have h' : Even b.card := by
      rcases e with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · rw [Finset.card_insert_of_notMem hi]; exact h.add_one
      rw [Finset.card_insert_of_notMem hi, Nat.odd_iff] at h
      rw [Nat.even_iff]; omega
    exact (D.flat h' e.symm (hb.trans ha.symm) (hb.symm ▸ hk)).symm
  · intro a b ha h e
    exact Nat.eq_zero_of_le_zero ((D.edge_le h e).trans ha.le)

private theorem even_formula {s : Finset ι} (hk : 0 < k) (ht : D.mass t = 0) (he : Even t.card)
    (hs : Even s.card) : D.depth s = min k (D.depth t + D.mass s) := by
  by_cases h : D.mass s = 0
  · rw [D.core_eq hk h ht he,h,add_zero]
    exact (min_eq_right (divExp_le _ _ _)).symm
  obtain ⟨o,u,e,_,hu,_,_,hc,hv,hf⟩ := D.step hs
  have drop : D.mass u < D.mass s := by
    have hmass : D.mass u = tailLen (D.col s) 1 := by
      unfold mass tailLen
      simp only [Nat.sub_zero,hf]
    have hp := row_pos _ h
    have heq := peel (D.col s) 0
    simp only [zero_add] at heq
    rw [hmass]
    rw [mass,heq]; exact Nat.lt_add_of_pos_right hp
  have ih := even_formula hk ht he hu
  have eq : D.mass u = D.mass o := by rw [mass,mass,hc]
  obtain ⟨hl,hr⟩ := D.transport hs e
  have hb : D.depth s ≤ k := divExp_le _ _ _
  by_cases hm : D.mass s < k
  · specialize hr hm
    omega
  omega
termination_by D.mass s

/-- Howard's common defect, proved at one finite precision. -/
theorem rigidity (hk : 0 < k) : ∃ δ : ℕ, δ ≤ k ∧
    (∃ t, Even t.card ∧ D.mass t = 0 ∧ D.depth t = δ) ∧
    ∀ s, D.depth s = min k (δ + D.mass s) := by
  obtain ⟨t,ht,he⟩ := D.core_exists
  refine ⟨D.depth t,divExp_le _ _ _,⟨t,he,ht,rfl⟩,fun s => ?_⟩
  rcases Nat.even_or_odd s.card with h | h
  · exact D.even_formula hk ht he h
  obtain ⟨i,_,hi,hc,hv⟩ := D.same h
  rw [← hv,D.even_formula hk ht he hi,mass,hc]
  rfl

end System
end TauTrack.Corners.InertTwists.Bipartite
