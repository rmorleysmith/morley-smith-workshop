/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level139.Theta139_0_Raw
import TauTrack.Level139.Theta139_1_Raw
import TauTrack.Level139.Theta139_2_Raw
import TauTrack.Level139.Theta139_3_Raw
import TauTrack.Level139.Theta139_4_Raw
import TauTrack.Level139.Theta139_5_Raw
import TauTrack.Level139.Theta139_6_Raw
import TauTrack.Level139.Theta139_7_Raw
import TauTrack.Level139.Theta139_8_Raw
import TauTrack.Level139.Theta139_9_Raw
import TauTrack.Level139.Theta139_10_Raw
import TauTrack.Level139.Theta139_11_Raw
import TauTrack.Level139.Theta139_12_Raw
import TauTrack.Level139.Theta139_13_Raw

/-!
# Zero-import length, bound, and newform-combination checks for `sh139_0..13`
-/

namespace TauTrack.Level139

/-- Coefficients `a₀, …, a_529` of `f_139`. -/
def an139 : List Int := [
    0, 1, 1, 2, -1, -1, 2, 3, -3, 1, -1, 5, -2, -7, 3, -2,
    -1, -6, 1, -2, 1, 6, 5, 2, -6, -4, -7, -4, -3, 9, -2, 9,
    5, 10, -6, -3, -1, 2, -2, -14, 3, -6, 6, -4, -5, -1, 2, 8,
    -2, 2, -4, -12, 7, 0, -4, -5, -9, -4, 9, 6, 2, 4, 9, 3,
    7, 7, 10, 5, 6, 4, -3, 5, -3, -6, 2, -8, 2, 15, -14, -5,
    1, -11, -6, 7, -6, 6, -4, 18, -15, 7, -1, -21, -2, 18, 8, 2,
    10, -12, 2, 5, 4, 2, -12, -16, 21, -6, 0, 4, 4, -10, -5, 4,
    -3, 1, -4, -2, -9, -7, 6, -18, 6, 14, 4, -12, -9, 9, 3, 5,
    -3, -8, 7, -9, -10, -6, 5, 4, 18, -3, 4, 1, 3, 16, 5, -35,
    -1, -9, -6, 4, -2, -2, -8, -2, 6, -6, 15, -9, 14, -22, -5, 0,
    -5, 6, -11, 11, 6, -10, 7, -8, -18, 36, 6, -2, 4, 9, 18, -12,
    -5, 12, 7, -18, 1, 3, -21, 8, -6, -2, 18, -30, -8, -12, 2, 4,
    14, -11, -12, 14, -2, 0, 5, 0, 12, 10, 2, 27, 12, 6, -16, 2,
    7, -10, -6, 10, 0, 10, 4, 4, 12, 27, -10, -12, 5, 42, 4, 20,
    15, -4, 1, 20, 4, -28, -2, 30, -27, -6, -7, -8, -6, -10, -18, -16,
    2, -6, 14, -10, -4, -2, -12, 14, -27, 14, 9, 15, -3, 10, 5, 12,
    -17, -19, -8, 6, -7, 9, -9, -1, -30, 0, -6, 14, -5, -6, 4, 16,
    6, -42, -3, -20, -4, 12, 1, 9, 9, 0, 16, 16, -5, 4, -35, -18,
    5, 19, -9, -24, 6, 0, 4, -6, -6, -20, -2, -14, 8, -12, -2, 4,
    2, -4, -6, -16, -15, -32, -9, -6, 42, -10, -22, -3, 5, -18, 0, 45,
    -7, 8, 6, 12, 11, 28, 11, -20, 18, 24, -10, 4, -7, 2, -8, -5,
    -6, 14, 36, 2, -6, 45, -2, -15, 12, -4, 9, -13, -18, 27, -12, 28,
    25, -18, 12, -5, -7, -36, -18, 27, 3, -15, 3, 28, 21, 6, 8, 5,
    -2, -6, -2, 0, -18, -4, -30, 18, -24, -63, -12, 16, -2, 10, 4, 24,
    -6, -15, -11, -4, 12, 36, 14, -12, -6, -18, 0, 5, -5, 32, 0, -12,
    4, -4, 10, -63, -2, 11, 27, 10, 36, -37, 6, -6, 16, 18, 2, -7,
    -35, 2, -10, 20, 6, 17, 10, 8, 0, 24, 10, 12, -4, -70, 4, -18,
    4, 7, 27, -18, 10, -4, -12, -2, 15, 2, 42, 12, -4, -7, 20, -4,
    21, -6, -4, -30, -1, -4, 20, 21, 12, -32, -28, 24, 2, -25, 30, 36,
    -9, -18, -6, 8, 7, 15, -8, -44, -18, -20, -10, 8, 18, 0, -16, -18,
    -10, -14, -6, 12, -14, 12, -10, 12, -12, 22, -2, 22, 12, -54, 14, -5,
    -9, 15, 14, 4, -9, -16, 15, -31, -9, -2, 10, 72, -5, 8, 12, -18,
    -11, 8, -19, 16, 8, 40, 6, 18, -21, 28, 9, 28, 9, -24, -1, -54,
    -10, -19]

set_option maxRecDepth 100000 in
theorem sh139_0_len : sh139_0.length = 530 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_1_len : sh139_1.length = 530 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_2_len : sh139_2.length = 530 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_3_len : sh139_3.length = 530 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_4_len : sh139_4.length = 530 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_5_len : sh139_5.length = 530 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_6_len : sh139_6.length = 282 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_7_len : sh139_7.length = 282 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_8_len : sh139_8.length = 282 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_9_len : sh139_9.length = 282 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_10_len : sh139_10.length = 282 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_11_len : sh139_11.length = 282 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_12_len : sh139_12.length = 282 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_13_len : sh139_13.length = 282 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sh139_0_lt : ∀ x ∈ sh139_0, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_1_lt : ∀ x ∈ sh139_1, x < 2 ^ 19 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_2_lt : ∀ x ∈ sh139_2, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_3_lt : ∀ x ∈ sh139_3, x < 2 ^ 19 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_4_lt : ∀ x ∈ sh139_4, x < 2 ^ 19 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_5_lt : ∀ x ∈ sh139_5, x < 2 ^ 19 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_6_lt : ∀ x ∈ sh139_6, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_7_lt : ∀ x ∈ sh139_7, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_8_lt : ∀ x ∈ sh139_8, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_9_lt : ∀ x ∈ sh139_9, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_10_lt : ∀ x ∈ sh139_10, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_11_lt : ∀ x ∈ sh139_11, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_12_lt : ∀ x ∈ sh139_12, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh139_13_lt : ∀ x ∈ sh139_13, x < 2 ^ 17 := by decide +kernel

private def scaleList (c : Int) : List Nat → List Int
  | [] => []
  | x :: xs => (c * (x : Int)) :: scaleList c xs

private theorem scaleList_length (c : Int) : ∀ xs : List Nat, (scaleList c xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (scaleList_length c xs)

private theorem scaleList_getD (c : Int) : ∀ (xs : List Nat) (m : Nat),
    m < xs.length → (scaleList c xs).getD m 0 = c * (xs.getD m 0 : Int)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, m + 1, h => scaleList_getD c xs m (Nat.lt_of_succ_lt_succ h)

private def addScaled (c : Int) : List Nat → List Int → List Int
  | x :: xs, a :: acc => (a + c * (x : Int)) :: addScaled c xs acc
  | _, _ => []

private theorem addScaled_length (c : Int) : ∀ (xs : List Nat) (acc : List Int),
    xs.length = acc.length → (addScaled c xs acc).length = acc.length
  | [], [], _ => rfl
  | _ :: xs, _ :: acc, h => congrArg Nat.succ (addScaled_length c xs acc (Nat.succ.inj h))
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h

private theorem addScaled_getD (c : Int) : ∀ (xs : List Nat) (acc : List Int) (m : Nat),
    m < xs.length → m < acc.length →
    (addScaled c xs acc).getD m 0 = acc.getD m 0 + c * (xs.getD m 0 : Int)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: xs, _ :: acc, m + 1, hx, ha =>
      addScaled_getD c xs acc m (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ ha)

private def eqScaled (d : Int) : List Int → List Int → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x = d * y) && eqScaled d xs ys
  | _, _ => false

private theorem eqScaled_sound (d : Int) : ∀ (xs ys : List Int),
    eqScaled d xs ys = true → ∀ m < xs.length, xs.getD m 0 = d * ys.getD m 0
  | [], [], _, _, hm => absurd hm (Nat.not_lt_zero _)
  | _ :: xs, _ :: ys, h, m, hm => by
      simp only [eqScaled, Bool.and_eq_true, decide_eq_true_eq] at h
      cases m with
      | zero => exact h.1
      | succ k => exact eqScaled_sound d xs ys h.2 k (Nat.lt_of_succ_lt_succ hm)
  | [], _ :: _, h, _, _ => Bool.noConfusion h
  | _ :: _, [], h, _, _ => Bool.noConfusion h

private def combAcc139_0 : List Int := scaleList (1) sh139_0
private theorem combAcc139_0_len : combAcc139_0.length = 530 := by
  rw [combAcc139_0, scaleList_length, sh139_0_len]
private def combAcc139_1 : List Int := addScaled (-1) sh139_1 combAcc139_0
private theorem combAcc139_1_len : combAcc139_1.length = 530 := by
  rw [combAcc139_1, addScaled_length _ _ _ (by rw [sh139_1_len, combAcc139_0_len]), combAcc139_0_len]
private def combAcc139_2 : List Int := addScaled (1) sh139_2 combAcc139_1
private theorem combAcc139_2_len : combAcc139_2.length = 530 := by
  rw [combAcc139_2, addScaled_length _ _ _ (by rw [sh139_2_len, combAcc139_1_len]), combAcc139_1_len]
private def combAcc139_3 : List Int := addScaled (-1) sh139_3 combAcc139_2
private theorem combAcc139_3_len : combAcc139_3.length = 530 := by
  rw [combAcc139_3, addScaled_length _ _ _ (by rw [sh139_3_len, combAcc139_2_len]), combAcc139_2_len]
private def combAcc139_4 : List Int := addScaled (-1) sh139_4 combAcc139_3
private theorem combAcc139_4_len : combAcc139_4.length = 530 := by
  rw [combAcc139_4, addScaled_length _ _ _ (by rw [sh139_4_len, combAcc139_3_len]), combAcc139_3_len]
private def combAcc139_5 : List Int := addScaled (1) sh139_5 combAcc139_4
private theorem combAcc139_5_len : combAcc139_5.length = 530 := by
  rw [combAcc139_5, addScaled_length _ _ _ (by rw [sh139_5_len, combAcc139_4_len]), combAcc139_4_len]

set_option maxRecDepth 200000 in
private theorem sh139_comb_ok : eqScaled 2 combAcc139_5 an139 = true := by decide +kernel

theorem sh139_comb : ∀ m ≤ 529,
    ((((((1) * (sh139_0.getD m 0 : Int)) + (-1) * (sh139_1.getD m 0 : Int)) + (1) * (sh139_2.getD m 0 : Int)) + (-1) * (sh139_3.getD m 0 : Int)) + (-1) * (sh139_4.getD m 0 : Int)) + (1) * (sh139_5.getD m 0 : Int) = 2 * an139.getD m 0 := by
  intro m hm
  have h := eqScaled_sound 2 combAcc139_5 an139 sh139_comb_ok m (by rw [combAcc139_5_len]; exact Nat.lt_succ_of_le hm)
  rw [combAcc139_5, addScaled_getD _ _ _ m (by rw [sh139_5_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc139_4_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc139_4, addScaled_getD _ _ _ m (by rw [sh139_4_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc139_3_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc139_3, addScaled_getD _ _ _ m (by rw [sh139_3_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc139_2_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc139_2, addScaled_getD _ _ _ m (by rw [sh139_2_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc139_1_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc139_1, addScaled_getD _ _ _ m (by rw [sh139_1_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc139_0_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc139_0, scaleList_getD _ _ m (by rw [sh139_0_len]; exact Nat.lt_succ_of_le hm)] at h
  exact h

/-- The 14 theta shell lists indexed by `Nat`. -/
def sh139 : Nat → List Nat
  | 0 => sh139_0
  | 1 => sh139_1
  | 2 => sh139_2
  | 3 => sh139_3
  | 4 => sh139_4
  | 5 => sh139_5
  | 6 => sh139_6
  | 7 => sh139_7
  | 8 => sh139_8
  | 9 => sh139_9
  | 10 => sh139_10
  | 11 => sh139_11
  | 12 => sh139_12
  | _ => sh139_13

end TauTrack.Level139
