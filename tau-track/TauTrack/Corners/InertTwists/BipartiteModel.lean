/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.BipartiteProfile

/-!
# Synthetic supports for arbitrary paired columns

Countermodel suggested by Claude in review of 629b8c0f. All sites are
natural numbers. The readings depend only on cardinality except for the
choice of the scalar at the empty set. No arithmetic input enters here.
-/

open TauTrack.KolyvaginDeep
noncomputable section
namespace TauTrack.Corners.InertTwists.Bipartite.Model

variable {p k : ℕ} (c : Fin k → ℕ)

def cols (s : Finset ℕ) (j : Fin k) := c j - (s.card + 1) / 2

@[simp] theorem cols_empty : cols c ∅ = c := by
  funext j
  simp [cols]

def Core (s : Finset ℕ) := tailLen (cols c s) 0 = 0

theorem mono {s t : Finset ℕ} (h : s ⊆ t) (hs : Core c s) : Core c t := by
  unfold Core at *
  rw [tail_zero] at *
  have := Finset.card_le_card h
  intro j
  specialize hs j
  unfold cols at *
  omega

abbrev X := {s : Finset ℕ // Core c s ∧ Odd s.card}

def off (i : ℕ) (x : X c) := i ∉ x.val ∨ ¬ Core c (x.val.erase i)

/-- On cores the local conditions select exactly the given subset. -/
theorem unique {s : Finset ℕ} (hs : Core c s) (x : X c)
    (hx : ∀ j, satisfies (fun i (t : X c) => i ∈ t.val) (off c) s x j) : s = x.val := by
  have sub : s ⊆ x.val := fun i hi => by simpa [satisfies,hi] using hx i
  refine Finset.Subset.antisymm sub ?_
  intro i hi
  by_contra hn
  have h : off c i x := by simpa [satisfies,hn] using hx i
  apply h.resolve_left (not_not.mpr hi)
  apply mono c _ hs
  intro j hj
  exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,sub hj⟩

def residual : Residual (Core c) where
  X := X c
  onSite i x := i ∈ x.val
  offSite := off c
  odd_class s hs ho := by
    refine ⟨⟨s,hs,ho⟩,fun i => ?_⟩
    by_cases hi : i ∈ s <;> simp [satisfies,hi,off]
  even_vanish s hs he x hx := by
    rw [unique c hs x hx] at he
    exact Nat.not_even_iff_odd.mpr x.property.2 he
  exchange s hs _ x hx i hi := by
    by_cases h : i ∈ s
    · rw [flipSite,ite_eq_left h] at hi ⊢
      by_contra hn
      apply hi
      rw [satisfies,ite_eq_right (Finset.notMem_erase _ _)]
      exact Or.inr (by rwa [← unique c hs x hx])
    rw [flipSite,ite_eq_right h]
    exact mono c (Finset.subset_insert _ _) hs

theorem adjacent {s t : Finset ℕ} (hs : Even s.card) (e : Adj s t) (j : Fin k) :
    cols c t j ≤ cols c s j ∧ cols c s j ≤ cols c t j + 1 := by
  rw [Nat.even_iff] at hs
  unfold cols
  rcases e with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
    rw [Finset.card_insert_of_notMem hi] at * <;> omega

theorem loss {s t : Finset ℕ} (hs : Even s.card) (e : Adj s t) :
    tailLen (cols c t) 0 ≤ tailLen (cols c s) 0 ∧
    tailLen (cols c s) 0 ≤ tailLen (cols c t) 0 + k := by
  have le := fun j => adjacent c hs e j
  simp only [tailLen, Nat.sub_zero]
  refine ⟨Finset.sum_le_sum (fun j _ => (le j).1),?_⟩
  simpa [Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => (le j).2)

variable [hp : Fact p.Prime]

def digit (p k d : ℕ) : ZMod (p^k) := p^d • (1 : ZMod (p^k))

theorem digit_order (d : ℕ) : ordExp p (digit p k d) = k-d := by
  rw [digit,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) _)]
  simp [ordExp,ZMod.addOrderOf_one,hp.out.factorization_pow]

def reading (δ : ℕ) (b : ZMod (p^k)) (s : Finset ℕ) :=
  if s = ∅ then b else digit p k (δ + tailLen (cols c s) 0)

variable (δ : ℕ) (b : ZMod (p^k)) (hb : divExp p k b = min k (δ + tailLen c 0))

include hb in
theorem order (s : Finset ℕ) :
    ordExp p (reading c δ b s) = k - (δ + tailLen (cols c s) 0) := by
  unfold reading
  split
  · subst s
    rw [cols_empty]
    have := ordExp_add_divExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) b)
    omega
  exact digit_order _

def system (hb : divExp p k b = min k (δ + tailLen c 0)) : System ℕ p k where
  col := cols c
  value := reading c δ b
  interlace _ _ hs e := adjacent c hs e
  residual := residual c
  detect s hs := by
    obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset s
    refine ⟨i,hi,?_⟩
    have he : tailLen (cols c (insert i s)) 0 = tailLen (cols c s) 1 := by
      unfold tailLen
      apply Finset.sum_congr rfl
      intro j _
      unfold cols
      rw [Finset.card_insert_of_notMem hi]
      rw [Nat.even_iff] at hs
      omega
    rw [he]
    exact (peel _ 0).symm.le
  free t ht := by
    obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset t
    have he : cols c (insert i t) = cols c t := by
      funext j
      unfold cols
      rw [Finset.card_insert_of_notMem hi]
      rw [Nat.odd_iff] at ht
      omega
    refine ⟨i,hi,he ▸ le_rfl,?_⟩
    rw [order c δ b hb,order c δ b hb,he]
  reciprocity s t hs e := by
    let d := tailLen (cols c s) 0 - tailLen (cols c t) 0
    obtain ⟨le,ub⟩ := loss c hs e
    have hd : divExp p k (digit p k d) = d := by
      rw [divExp,digit_order]
      unfold d
      omega
    refine ⟨digit p k d,hd.ge,fun _ => hd,?_⟩
    rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := k) _),
      digit_order,divExp,order c δ b hb,order c δ b hb]
    unfold d
    omega

end TauTrack.Corners.InertTwists.Bipartite.Model
