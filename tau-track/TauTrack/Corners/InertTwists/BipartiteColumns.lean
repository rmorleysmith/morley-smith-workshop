/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.KolyvaginDeep.ModuleOrder
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Removing one row of a paired Selmer group

Finite-precision version of the minimisation in Chan-Ho Kim, arXiv:2203.12161,
Theorem 4.24. A column counts pairs surviving a given power of p. We isolate
the local rank-change and detection inputs from the global minimum argument.
-/

@[expose] public section

namespace TauTrack.Corners.InertTwists.Bipartite

variable {k : ℕ}

/-- Half the length of the paired part after removing the first r rows. -/
def tailLen (c : Fin k → ℕ) (r : ℕ) := ∑ j, (c j - r)

/-- Exponent of the next pair, padded by zero. -/
def row (c : Fin k → ℕ) (r : ℕ) := ∑ j, if r < c j then 1 else 0

theorem peel (c : Fin k → ℕ) (r : ℕ) :
    tailLen c r = tailLen c (r+1) + row c r := by
  unfold tailLen row
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split <;> omega

theorem tail_mono (c : Fin k → ℕ) (r : ℕ) : tailLen c r ≤ tailLen c 0 :=
  Finset.sum_le_sum fun _ _ => by omega

theorem column_le (c : Fin k → ℕ) (j : Fin k) : c j ≤ tailLen c 0 := by
  simpa [tailLen] using Finset.single_le_sum (f := fun i => c i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem tail_zero (c : Fin k → ℕ) {r : ℕ} :
    tailLen c r = 0 ↔ ∀ j, c j ≤ r := by
  simp [tailLen, Nat.sub_eq_zero_iff_le]

theorem row_pos (c : Fin k → ℕ) (h : tailLen c 0 ≠ 0) : 0 < row c 0 := by
  rw [ne_eq, tail_zero] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hh := Finset.single_le_sum (f := fun i => if 0 < c i then 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [ite_eq_left hj] at hh
  exact hh

/-- Saturation of a sum forces simultaneous saturation in every column.
The odd vertex carries an additional free line, omitted from the columns. -/
theorem sharp_columns {c d : Fin k → ℕ} (h : ∀ j, c j ≤ d j + 1)
    (hs : tailLen d 0 + row c 0 ≤ tailLen c 0) : ∀ j, d j = c j - 1 := by
  have le : ∀ j, c j - 1 ≤ d j := fun j => by specialize h j; omega
  have eq := peel c 0
  simp only [zero_add] at eq
  have total : (∑ j, d j) ≤ ∑ j, (c j - 1) := by
    have he : tailLen d 0 ≤ tailLen c 1 := by omega
    simpa [tailLen] using he
  intro j
  by_contra hn
  exact (not_lt.mpr total) (Finset.sum_lt_sum (fun i _ => le i)
    ⟨j,Finset.mem_univ j,lt_of_le_of_ne (le j) (Ne.symm hn)⟩)

open TauTrack.KolyvaginDeep

/-- A local free generator loses at least b digits, and exactly b when
the even stub is nonzero. Reciprocity identifies the order of the localized
multiple with that of the adjacent scalar. The conclusion keeps truncation. -/
theorem local_reading {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    {y : G} (hy : p^k • y = 0) {b m a v : ℕ}
    (bound : b ≤ k - ordExp p y) (sharp : m < k → k - ordExp p y = b)
    (law : v = k - ordExp p (p^a • y)) :
    min k (a+b) ≤ v ∧ (m < k → v = min k (a+b)) := by
  rw [ordExp_nsmul_pow hy] at law
  have := ordExp_le_of_pow_nsmul hy
  constructor
  · omega
  · intro hm
    specialize sharp hm
    omega

end TauTrack.Corners.InertTwists.Bipartite
