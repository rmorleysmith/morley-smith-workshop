/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.ThetaMass
import Mathlib.Algebra.Order.Chebyshev

/-! The fourth character moment, additive energy and the lower bound on
the number of surviving nontrivial characters. -/
open Finset Complex
open scoped ComplexConjugate
noncomputable section

namespace TauTrack.Corners.InertTwists.ThetaMass
variable {G : Type} [AddCommGroup G] [Fintype G]

def corr (f : G → ℤ) (t : G) := ∑ y, f y * f (t+y)

theorem corr_period (f : G → ℤ) (χ : AddChar G ℂ) :
    period (corr f) χ = period f χ * conj (period f χ) := by
  unfold period corr
  simp only [Int.cast_sum, Int.cast_mul, sum_mul, map_sum, map_mul, map_intCast, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => (f x : ℂ)*χ x * ((f y : ℂ)*conj (χ y)))]
  refine sum_congr rfl fun t _ => ?_
  have hc : χ y * conj (χ y) = 1 := by
    rw [← AddChar.inv_apply_eq_conj, mul_inv_cancel₀ (by intro h; have he := χ.norm_apply y; rw [h, norm_zero] at he; exact zero_ne_one he)]
  simp only [Equiv.coe_addRight, AddChar.map_add_eq_mul]
  linear_combination -(f y : ℂ) * f (t+y) * χ t * hc

theorem fourth (f : G → ℤ) :
    ∑ χ : AddChar G ℂ, ‖period f χ‖ ^ 4 =
      (Fintype.card G : ℝ) * ∑ t, (corr f t : ℝ)^2 := by
  apply ofReal_inj.mp
  push_cast
  rw [← parseval]
  refine sum_congr rfl fun χ _ => ?_
  rw [corr_period, map_mul, starRingEnd_self_apply, show 4 = 2 * 2 from rfl, pow_mul,
    ← ofReal_pow, Complex.sq_norm, normSq_eq_conj_mul_self]
  ring

def live (f : G → ℤ) := (univ.erase (0 : AddChar G ℂ)).filter (fun χ => period f χ ≠ 0)

lemma restrict_live (f : G → ℤ) (k : ℕ) (hk : k ≠ 0) :
    ∑ χ ∈ live f, ‖period f χ‖ ^ k =
      ∑ χ ∈ univ.erase (0 : AddChar G ℂ), ‖period f χ‖ ^ k := by
  rw [live, sum_filter]
  refine sum_congr rfl fun χ _ => ?_
  split
  · rfl
  · rename_i h
    simp [not_ne_iff.mp h, hk]

lemma fourth_missing (f : G → ℤ) :
    ∑ χ ∈ univ.erase (0 : AddChar G ℂ), ‖period f χ‖ ^ 4 =
      (Fintype.card G : ℝ) * ∑ t, (corr f t : ℝ)^2 - (∑ y, (f y : ℝ))^4 := by
  rw [sum_erase_eq_sub (mem_univ _), fourth]
  have h : period f 0 = ((∑ y, (f y : ℝ)) : ℝ) := by simp [period]
  rw [h, norm_real, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]

theorem support_bound (f : G → ℤ) :
    (∑ χ ∈ univ.erase (0 : AddChar G ℂ), ‖period f χ‖ ^ 2)^2 ≤
    (live f).card * ((Fintype.card G : ℝ) * ∑ t, (corr f t : ℝ)^2 - (∑ y, (f y : ℝ))^4) := by
  rw [← fourth_missing, ← restrict_live f 2 (by decide), ← restrict_live f 4 (by decide)]
  simpa only [show 4 = 2 * 2 from rfl, pow_mul] using
    (sq_sum_le_card_mul_sum_sq (s := live f) (f := fun χ => ‖period f χ‖ ^ 2))

def hit (f : G → ℤ) (y : G) : ℤ := if f y = -3 then 1 else 0

theorem energy (f : G → ℤ) (hf : ∀ y, f y = 1 ∨ f y = -3) :
    ∑ χ ∈ univ.erase (0 : AddChar G ℂ), ‖period f χ‖ ^ 4 =
    256 * ((Fintype.card G : ℝ) * ∑ t, (corr (hit f) t : ℝ)^2 - ((hex f).card : ℝ)^4) := by
  have hcard : ∑ y, (hit f y : ℝ) = (hex f).card := by
    simp [hit, hex]
  rw [← hcard, ← fourth_missing, mul_sum]
  refine sum_congr rfl fun χ hχ => ?_
  have hz : ∑ y, χ y = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr (mem_erase.mp hχ).1
  have eq : ∀ y, (f y : ℂ) = 1 - 4 * (hit f y : ℂ) := by
    intro y
    rcases hf y with h|h <;> norm_num [hit, h]
  have he : period f χ = -4 * period (hit f) χ := by
    simp only [period, eq, sub_mul, one_mul, mul_assoc, sum_sub_distrib, hz, ← mul_sum]
    ring
  rw [he, norm_mul, mul_pow]
  norm_num

end TauTrack.Corners.InertTwists.ThetaMass
