/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Ring

/-! # The mass outside the trivial class character -/

open Finset Fintype
open scoped ComplexConjugate
noncomputable section

namespace TauTrack.Corners.InertTwists.ThetaMass

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Evaluate the integral coefficient vector in additive notation. -/
def period (f : G → ℤ) (χ : AddChar G ℂ) : ℂ := ∑ x, (f x : ℂ) * χ x

private lemma expand (f : G → ℤ) (χ : AddChar G ℂ) :
    period f χ * conj (period f χ) =
      ∑ x, ∑ y, (f x : ℂ) * f y * χ (y - x) := by
  unfold period
  simp only [map_sum, map_mul, map_intCast, sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
    AddChar.inv_apply_eq_conj]
  ring

/-- Unnormalized Parseval, including the trivial character. -/
theorem parseval (f : G → ℤ) :
    ∑ χ : AddChar G ℂ, period f χ * conj (period f χ) =
      (Fintype.card G : ℂ) * ∑ x, (f x : ℂ) ^ 2 := by
  classical
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp [mul_ite]
  ring

/-- Remove the augmentation summand. -/
theorem missing (f : G → ℤ) :
    ∑ χ ∈ (univ : Finset (AddChar G ℂ)).erase 0, period f χ * conj (period f χ) =
      (Fintype.card G : ℂ) * ∑ x, (f x : ℂ) ^ 2 - (∑ x, (f x : ℂ)) ^ 2 := by
  rw [← parseval, sum_erase_eq_sub (mem_univ _)]
  simp [period, sq]

section TwoCorners
variable {ι : Type} [Fintype ι] (f : ι → ℤ)

def hex : Finset ι := univ.filter fun i => f i = -3

variable (hf : ∀ i, f i = 1 ∨ f i = -3)
include hf

theorem augmentation : ∑ i, f i = (Fintype.card ι : ℤ) - 4 * (hex f).card := by
  have h : ∀ i, f i = 1 - (if f i = -3 then 4 else 0) := by
    intro i
    rcases hf i with h|h <;> simp [h]
  rw [sum_congr rfl (fun i _ => h i), sum_sub_distrib, ← sum_filter]
  simp [hex, mul_comm]

theorem mass :
    (Fintype.card ι : ℤ) * ∑ i, f i ^ 2 - (∑ i, f i) ^ 2 =
      16 * (hex f).card * ((Fintype.card ι : ℤ) - (hex f).card) := by
  have h : ∀ i, f i ^ 2 = 3 - 2 * f i := by
    intro i
    rcases hf i with h|h <;> simp [h]
  rw [sum_congr rfl (fun i _ => h i), sum_sub_distrib, ← mul_sum, augmentation f hf,
    sum_const, card_univ, nsmul_eq_mul]
  ring

theorem bounds :
    -3 * (Fintype.card ι : ℤ) ≤ ∑ i, f i ∧ ∑ i, f i ≤ (Fintype.card ι : ℤ) ∧
    ((∑ i, f i) = -3 * (Fintype.card ι : ℤ) ↔ hex f = univ) ∧
    ((∑ i, f i) = (Fintype.card ι : ℤ) ↔ hex f = ∅) := by
  have h := card_le_univ (hex f)
  rw [augmentation f hf, ← card_eq_zero, ← card_eq_iff_eq_univ]
  omega

end TwoCorners
end TauTrack.Corners.InertTwists.ThetaMass
