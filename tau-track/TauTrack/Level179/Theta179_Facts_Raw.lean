/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level179.Theta179_0_Raw
import TauTrack.Level179.Theta179_1_Raw
import TauTrack.Level179.Theta179_2_Raw
import TauTrack.Level179.Theta179_3_Raw
import TauTrack.Level179.Theta179_4_Raw
import TauTrack.Level179.Theta179_5_Raw
import TauTrack.Level179.Theta179_6_Raw
import TauTrack.Level179.Theta179_7_Raw
import TauTrack.Level179.Theta179_8_Raw
import TauTrack.Level179.Theta179_9_Raw
import TauTrack.Level179.Theta179_10_Raw
import TauTrack.Level179.Theta179_11_Raw
import TauTrack.Level179.Theta179_12_Raw
import TauTrack.Level179.Theta179_13_Raw
import TauTrack.Level179.Theta179_14_Raw
import TauTrack.Level179.Theta179_15_Raw
import TauTrack.Level179.Theta179_16_Raw
import TauTrack.Level179.Theta179_17_Raw
import TauTrack.Level179.Theta179_18_Raw

/-!
# Zero-import length, bound, and newform-combination checks for `sh179_0..18`
-/

namespace TauTrack.Level179

/-- Coefficients `a₀, …, a_900` of `f_179`. -/
def an179 : List Int := [
    0, 1, 2, 0, 2, 3, 0, -4, 0, -3, 6, 4, 0, -1, -8, 0,
    -4, 1, -6, -3, 6, 0, 8, 6, 0, 4, -2, 0, -8, 3, 0, -8,
    -8, 0, 2, -12, -6, 2, -6, 0, 0, 12, 0, -11, 8, -9, 12, 1,
    0, 9, 8, 0, -2, 0, 0, 12, 0, 0, 6, -5, 0, 14, -16, 12,
    -8, -3, 0, -9, 2, 0, -24, 0, 0, 10, 4, 0, -6, -16, 0, 10,
    -12, 9, 24, 17, 0, 3, -22, 0, 0, -1, -18, 4, 12, 0, 2, -9,
    0, -14, 18, -12, 8, 9, 0, -6, 0, 0, 0, -4, 0, -14, 24, 0,
    16, -4, 0, 18, 6, 3, -10, -4, 0, 5, 28, 0, -16, -3, 24, -8,
    0, 0, -6, -6, 0, 12, -18, 0, 0, -10, 0, 7, -24, 0, 0, -4,
    12, 9, 20, 0, 4, -18, 0, 21, 0, -3, -32, -24, 0, 4, 20, 0,
    -24, -24, 18, -20, 24, 0, 34, 10, 0, -12, 6, 9, -22, -14, 0, -16,
    -16, 0, -2, 1, -18, 2, 8, 0, 0, 6, 0, 4, 2, 0, -18, -13,
    0, -6, -28, 0, 18, -2, -24, 17, 0, 0, 18, -12, 0, 36, -12, -18,
    4, -12, 0, -8, 0, 0, -8, -33, 0, 32, -28, 0, 24, -1, 0, -26,
    32, -12, -8, 21, 0, 8, 36, 0, 0, 24, 6, 3, -10, 0, -8, 0,
    0, 4, 10, 0, 28, 27, 0, 3, 0, 0, -6, 0, 24, 24, -16, 0,
    16, -6, 0, -8, -6, -9, -12, -4, 0, 0, 24, 0, -18, 18, 0, 10,
    -4, 0, -20, 16, 0, -14, 14, 24, 0, 0, 0, -2, 0, 0, -8, -48,
    24, -16, 18, 0, 20, -8, 0, -15, 0, 0, -36, -6, 0, 44, 42, 0,
    12, 42, -6, 6, -32, 0, -48, 0, 0, -8, 8, 36, 20, 29, 0, 12,
    -24, 0, -48, -3, 18, -4, -40, 0, 0, -4, 0, 20, 34, -6, 20, -27,
    0, -34, -24, 0, 6, -32, 18, -8, 0, 0, -28, 15, 0, -18, -32, 0,
    -32, -24, 0, 0, -2, 0, 2, 32, 0, -10, 4, 0, 8, 30, 0, -11,
    -24, -36, 12, 0, 0, 37, 8, 0, 0, -3, 0, -18, -18, 0, -26, 21,
    0, -48, -12, 33, -28, 15, 0, 6, 0, 0, -4, 30, -24, -13, 34, 0,
    -16, 22, 0, 8, 18, 27, -24, 8, 0, -17, 72, 0, -12, 20, -36, 51,
    8, 0, -24, 11, 0, 0, -16, -3, 0, 4, 0, -56, -8, 0, -66, -22,
    0, -21, 64, 0, -28, -18, 0, 27, 0, -27, -2, 3, 0, -3, -52, 0,
    32, 8, -24, 48, -8, 0, 42, 12, 0, -8, 16, 0, 36, 42, 0, -16,
    -12, 0, 48, 16, 6, 36, 6, 0, 0, -44, 0, -12, -8, 0, 0, 33,
    0, -2, 8, 0, 10, -42, 0, 27, 0, 0, 54, -6, 0, 3, 6, -36,
    32, 0, 0, -28, -6, 0, 0, 40, 0, 27, 48, 0, -16, -15, 0, -40,
    32, 0, -12, -18, 0, 4, -16, 0, 0, 0, -18, -16, -12, 0, -8, -8,
    0, 13, 0, 15, 24, -12, 0, -12, 0, 0, 36, 36, 0, -18, 20, 0,
    -8, -42, 0, -28, -20, -42, 32, -9, 0, -40, -28, 0, 14, -29, 48, 11,
    48, 0, 0, -38, 0, -12, -4, -36, 0, 8, 0, 18, -8, 0, -96, 24,
    24, 32, -32, 0, 18, -68, 0, 0, 0, 9, -16, -34, 0, 24, -30, 0,
    -8, 26, 0, -12, -36, 0, -12, 20, 0, 7, 88, 27, 42, 15, 0, 1,
    24, 0, 84, -1, -6, 31, 12, 0, 0, -13, 0, 35, -48, 0, 0, 4,
    0, -29, -16, 0, 8, 2, 72, 18, 0, 0, 58, -24, 0, -9, 24, 0,
    0, 28, 0, -19, -48, 0, -6, 32, 0, -20, -8, 0, -40, 1, 0, -18,
    -48, -30, -8, -42, 0, 29, 40, 0, 0, 36, -12, 18, 20, 0, -54, 56,
    0, -18, -68, 0, -24, 0, 0, 56, 0, 0, -64, 9, 18, -30, -16, 0,
    44, 0, 0, -10, -28, 48, 30, 21, 0, 12, -36, 0, -32, 34, 0, -6,
    -32, 0, -48, -36, 0, 31, 0, -30, 0, -48, 0, -12, 2, 0, 64, 19,
    36, 24, -20, 0, 4, 12, 0, -24, 0, -27, 60, -11, 0, -13, -22, 0,
    -48, -36, -72, 4, 12, 0, 0, -33, 0, -54, 74, -51, 8, 16, 0, -30,
    -4, 0, -6, 63, 0, 44, -36, 0, 0, -35, 0, 56, -26, -9, 42, 5,
    0, -14, -96, 0, -12, 26, 66, -32, 0, 0, 30, -36, 0, 0, 12, 0,
    -36, 12, 0, 26, -4, 0, 60, 16, 0, -14, -26, 0, 34, 6, 0, 1,
    -32, 3, 44, 40, 0, -72, 16, 0, 0, 41, 54, -19, -24, 0, 16, -60,
    0, 33, -34, -12, 72, -42, 0, -7, 0, 0, 40, 8, -36, 30, 102, 0,
    8, 9, 0, 30, -24, 0, 22, 30, 0, -20, 0, 0, -16, -36, -6, -20,
    0, 0, 8, 12, 0, -8, -112, 27, 0, -5, 0, 16, -66, 0, -44, 33,
    0, -42, -42, 0, 64, 40, 0, 9, 0, 42, -36, 12, 0, 5, 54, 0,
    -48, -18, -54, -10, -2, 0, 6, -15, 0, 32, -6, 36, -52, -3, 0, 3,
    0, 0, 16, -24, -24]

set_option maxRecDepth 100000 in
theorem sh179_0_len : sh179_0.length = 901 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_1_len : sh179_1.length = 901 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_2_len : sh179_2.length = 901 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_3_len : sh179_3.length = 901 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_4_len : sh179_4.length = 901 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_5_len : sh179_5.length = 901 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_6_len : sh179_6.length = 901 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_7_len : sh179_7.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_8_len : sh179_8.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_9_len : sh179_9.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_10_len : sh179_10.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_11_len : sh179_11.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_12_len : sh179_12.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_13_len : sh179_13.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_14_len : sh179_14.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_15_len : sh179_15.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_16_len : sh179_16.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_17_len : sh179_17.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_18_len : sh179_18.length = 362 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sh179_0_lt : ∀ x ∈ sh179_0, x < 2 ^ 20 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_1_lt : ∀ x ∈ sh179_1, x < 2 ^ 20 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_2_lt : ∀ x ∈ sh179_2, x < 2 ^ 20 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_3_lt : ∀ x ∈ sh179_3, x < 2 ^ 20 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_4_lt : ∀ x ∈ sh179_4, x < 2 ^ 20 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_5_lt : ∀ x ∈ sh179_5, x < 2 ^ 20 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_6_lt : ∀ x ∈ sh179_6, x < 2 ^ 20 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_7_lt : ∀ x ∈ sh179_7, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_8_lt : ∀ x ∈ sh179_8, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_9_lt : ∀ x ∈ sh179_9, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_10_lt : ∀ x ∈ sh179_10, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_11_lt : ∀ x ∈ sh179_11, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_12_lt : ∀ x ∈ sh179_12, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_13_lt : ∀ x ∈ sh179_13, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_14_lt : ∀ x ∈ sh179_14, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_15_lt : ∀ x ∈ sh179_15, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_16_lt : ∀ x ∈ sh179_16, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_17_lt : ∀ x ∈ sh179_17, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh179_18_lt : ∀ x ∈ sh179_18, x < 2 ^ 17 := by decide +kernel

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

private def combAcc179_0 : List Int := scaleList (1) sh179_0
private theorem combAcc179_0_len : combAcc179_0.length = 901 := by
  rw [combAcc179_0, scaleList_length, sh179_0_len]
private def combAcc179_1 : List Int := addScaled (1) sh179_1 combAcc179_0
private theorem combAcc179_1_len : combAcc179_1.length = 901 := by
  rw [combAcc179_1, addScaled_length _ _ _ (by rw [sh179_1_len, combAcc179_0_len]), combAcc179_0_len]
private def combAcc179_2 : List Int := addScaled (-2) sh179_2 combAcc179_1
private theorem combAcc179_2_len : combAcc179_2.length = 901 := by
  rw [combAcc179_2, addScaled_length _ _ _ (by rw [sh179_2_len, combAcc179_1_len]), combAcc179_1_len]
private def combAcc179_3 : List Int := addScaled (-1) sh179_3 combAcc179_2
private theorem combAcc179_3_len : combAcc179_3.length = 901 := by
  rw [combAcc179_3, addScaled_length _ _ _ (by rw [sh179_3_len, combAcc179_2_len]), combAcc179_2_len]
private def combAcc179_4 : List Int := addScaled (-1) sh179_4 combAcc179_3
private theorem combAcc179_4_len : combAcc179_4.length = 901 := by
  rw [combAcc179_4, addScaled_length _ _ _ (by rw [sh179_4_len, combAcc179_3_len]), combAcc179_3_len]
private def combAcc179_5 : List Int := addScaled (1) sh179_5 combAcc179_4
private theorem combAcc179_5_len : combAcc179_5.length = 901 := by
  rw [combAcc179_5, addScaled_length _ _ _ (by rw [sh179_5_len, combAcc179_4_len]), combAcc179_4_len]
private def combAcc179_6 : List Int := addScaled (1) sh179_6 combAcc179_5
private theorem combAcc179_6_len : combAcc179_6.length = 901 := by
  rw [combAcc179_6, addScaled_length _ _ _ (by rw [sh179_6_len, combAcc179_5_len]), combAcc179_5_len]

set_option maxRecDepth 200000 in
private theorem sh179_comb_ok : eqScaled 2 combAcc179_6 an179 = true := by decide +kernel

theorem sh179_comb : ∀ m ≤ 900,
    (((((((1) * (sh179_0.getD m 0 : Int)) + (1) * (sh179_1.getD m 0 : Int)) + (-2) * (sh179_2.getD m 0 : Int)) + (-1) * (sh179_3.getD m 0 : Int)) + (-1) * (sh179_4.getD m 0 : Int)) + (1) * (sh179_5.getD m 0 : Int)) + (1) * (sh179_6.getD m 0 : Int) = 2 * an179.getD m 0 := by
  intro m hm
  have h := eqScaled_sound 2 combAcc179_6 an179 sh179_comb_ok m (by rw [combAcc179_6_len]; exact Nat.lt_succ_of_le hm)
  rw [combAcc179_6, addScaled_getD _ _ _ m (by rw [sh179_6_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc179_5_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc179_5, addScaled_getD _ _ _ m (by rw [sh179_5_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc179_4_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc179_4, addScaled_getD _ _ _ m (by rw [sh179_4_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc179_3_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc179_3, addScaled_getD _ _ _ m (by rw [sh179_3_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc179_2_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc179_2, addScaled_getD _ _ _ m (by rw [sh179_2_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc179_1_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc179_1, addScaled_getD _ _ _ m (by rw [sh179_1_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc179_0_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc179_0, scaleList_getD _ _ m (by rw [sh179_0_len]; exact Nat.lt_succ_of_le hm)] at h
  exact h

/-- The 19 theta shell lists indexed by `Nat`. -/
def sh179 : Nat → List Nat
  | 0 => sh179_0
  | 1 => sh179_1
  | 2 => sh179_2
  | 3 => sh179_3
  | 4 => sh179_4
  | 5 => sh179_5
  | 6 => sh179_6
  | 7 => sh179_7
  | 8 => sh179_8
  | 9 => sh179_9
  | 10 => sh179_10
  | 11 => sh179_11
  | 12 => sh179_12
  | 13 => sh179_13
  | 14 => sh179_14
  | 15 => sh179_15
  | 16 => sh179_16
  | 17 => sh179_17
  | _ => sh179_18

end TauTrack.Level179
