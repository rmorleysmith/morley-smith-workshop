/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic

/-!
# Shortest paths between bipartite core vertices

Compare B. Howard, *Bipartite Euler systems*, §2.4. Fix an even core as target.
An even core may change any differing prime. At an odd core a nonzero residual
class must violate some local condition of the target, since that target has
zero residual Selmer group. Switching at that prime keeps us in the core.
Thus a path within the core can shorten the symmetric difference at every step.
-/

@[expose] public section

namespace TauTrack.Corners.InertTwists.Bipartite

open scoped symmDiff

variable {ι : Type} [DecidableEq ι]

def Adj (s t : Finset ι) : Prop :=
  (∃ i, i ∉ s ∧ t = insert i s) ∨ (∃ i, i ∉ t ∧ s = insert i t)

def flipSite (s : Finset ι) (i : ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

theorem flipSite_adj (s : Finset ι) (i : ι) : Adj s (flipSite s i) := by
  by_cases hi : i ∈ s
  · rw [flipSite, ite_eq_left hi]
    exact Or.inr ⟨i, Finset.notMem_erase _ _, (Finset.insert_erase hi).symm⟩
  rw [flipSite, ite_eq_right hi]
  exact Or.inl ⟨i, hi, rfl⟩

theorem flipSite_closer {s t : Finset ι} {i : ι} (hi : i ∈ s ∆ t) :
    (flipSite s i ∆ t).card < (s ∆ t).card := by
  have h : flipSite s i ∆ t = (s ∆ t).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      rcases Finset.mem_symmDiff.mp hi with ⟨hs, ht⟩ | ⟨ht, hs⟩ <;>
        simp [Finset.mem_symmDiff, flipSite, hs, ht]
    by_cases hs : i ∈ s <;> simp [Finset.mem_symmDiff, flipSite, hs, hj]
  rw [h]
  exact Finset.card_erase_lt_of_mem hi

/-- The varying local condition, with all common conditions absorbed in the
ambient type of nonzero residual classes. -/
def satisfies {X : Type} (onSite offSite : ι → X → Prop) (s : Finset ι) (x : X) (i : ι) : Prop :=
  if i ∈ s then onSite i x else offSite i x

/-- A local exchange criterion. A nonzero residual class at an odd core which
fails the other condition at a site detects a move to an even core. -/
structure Residual (core : Finset ι → Prop) where
  X : Type
  onSite : ι → X → Prop
  offSite : ι → X → Prop
  odd_class : ∀ s, core s → Odd s.card → ∃ x, ∀ i, satisfies onSite offSite s x i
  even_vanish : ∀ t, core t → Even t.card → ∀ x, ¬ ∀ i, satisfies onSite offSite t x i
  exchange : ∀ s, core s → Odd s.card → ∀ x, (∀ j, satisfies onSite offSite s x j) →
    ∀ i, ¬ satisfies onSite offSite (flipSite s i) x i → core (flipSite s i)

theorem Residual.closer {core : Finset ι → Prop} (R : Residual core)
    (s t : Finset ι) (hs : core s) (hso : Odd s.card) (ht : core t) (hte : Even t.card) :
    ∃ u, Adj s u ∧ core u ∧ (u ∆ t).card < (s ∆ t).card := by
  obtain ⟨x, hx⟩ := R.odd_class s hs hso
  obtain ⟨i, hi⟩ := not_forall.mp (R.even_vanish t ht hte x)
  have hd : i ∈ s ∆ t := by
    apply Finset.mem_symmDiff.mpr
    by_cases hs' : i ∈ s <;> by_cases ht' : i ∈ t
    · exact (hi (by simpa [satisfies, hs', ht'] using hx i)).elim
    · exact Or.inl ⟨hs', ht'⟩
    · exact Or.inr ⟨ht', hs'⟩
    · exact (hi (by simpa [satisfies, hs', ht'] using hx i)).elim
  refine ⟨_, flipSite_adj s i, R.exchange s hs hso x hx i ?_, flipSite_closer hd⟩
  rcases Finset.mem_symmDiff.mp hd with ⟨hs', ht'⟩ | ⟨ht', hs'⟩ <;>
    simpa [satisfies, flipSite, hs', ht'] using hi

/-- A local equality on edges of the core propagates to every core vertex. -/
theorem core_const (core : Finset ι → Prop) (v : Finset ι → ℕ)
    (edge : ∀ s u, Adj s u → core s → core u → v s = v u)
    (even : ∀ s u, core s → Even s.card → Adj s u → core u)
    (odd : ∀ s t, core s → Odd s.card → core t → Even t.card →
      ∃ u, Adj s u ∧ core u ∧ (u ∆ t).card < (s ∆ t).card)
    {s t : Finset ι} (hs : core s) (ht : core t) (he : Even t.card) : v s = v t := by
  by_cases h : s = t
  · rw [h]
  have step : ∃ u, Adj s u ∧ core u ∧ (u ∆ t).card < (s ∆ t).card := by
    rcases Nat.even_or_odd s.card with hse | hso
    · obtain ⟨i, hi⟩ := Finset.symmDiff_nonempty.mpr h
      exact ⟨_, flipSite_adj s i, even s _ hs hse (flipSite_adj s i), flipSite_closer hi⟩
    exact odd s t hs hso ht he
  obtain ⟨u, ha, hu, hlt⟩ := step
  exact (edge s u ha hs hu).trans (core_const core v edge even odd hu ht he)
termination_by (s ∆ t).card

end TauTrack.Corners.InertTwists.Bipartite
