/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level233.Theta233_0_Raw
import TauTrack.Level233.Theta233_1_Raw
import TauTrack.Level233.Theta233_2_Raw
import TauTrack.Level233.Theta233_3_Raw
import TauTrack.Level233.Theta233_4_Raw
import TauTrack.Level233.Theta233_5_Raw
import TauTrack.Level233.Theta233_6_Raw
import TauTrack.Level233.Theta233_7_Raw
import TauTrack.Level233.Theta233_8_Raw
import TauTrack.Level233.Theta233_9_Raw
import TauTrack.Level233.Theta233_10_Raw
import TauTrack.Level233.Theta233_11_Raw
import TauTrack.Level233.Theta233_12_Raw
import TauTrack.Level233.Theta233_13_Raw
import TauTrack.Level233.Theta233_14_Raw
import TauTrack.Level233.Theta233_15_Raw
import TauTrack.Level233.Theta233_16_Raw
import TauTrack.Level233.Theta233_17_Raw
import TauTrack.Level233.Theta233_18_Raw
import TauTrack.Level233.Theta233_19_Raw
import TauTrack.Level233.Theta233_20_Raw
import TauTrack.Level233.Theta233_21_Raw
import TauTrack.Level233.Theta233_22_Raw
import TauTrack.Level233.Theta233_23_Raw
import TauTrack.Level233.Theta233_24_Raw
import TauTrack.Level233.Theta233_25_Raw
import TauTrack.Level233.Theta233_26_Raw

/-!
# Zero-import length, bound, and newform-combination checks for `sh233_0..26`
-/

namespace TauTrack.Level233

/-- Coefficients `a₀, …, a_1521` of `f_233`. -/
def an233 : List Int := [
    0, 1, 1, -2, -1, 2, -2, 4, -3, 1, 2, 6, 2, 6, 4, -4,
    -1, -6, 1, -4, -2, -8, 6, 0, 6, -1, 6, 4, -4, -2, -4, 4,
    5, -12, -6, 8, -1, -6, -4, -12, -6, 2, -8, -2, -6, 2, 0, 2,
    2, 9, -1, 12, -6, -6, 4, 12, -12, 8, -2, -10, 4, -6, 4, 4,
    7, 12, -12, 10, 6, 0, 8, -8, -3, -14, -6, 2, 4, 24, -12, 2,
    -2, -11, 2, 2, 8, -12, -2, 4, -18, 10, 2, 24, 0, -8, 2, -8,
    -10, 10, 9, 6, 1, -6, 12, 18, -18, -16, -6, -4, -4, -14, 12, 12,
    -4, -10, 8, 0, 2, 6, -10, -24, 12, 25, -6, -4, -4, -12, 4, 2,
    -3, 4, 12, -12, 12, -16, 10, 8, 18, -6, 0, 18, -8, -4, -8, 36,
    -1, -4, -14, -18, 6, -14, 2, -10, 12, -6, 24, 8, 12, 2, 2, 12,
    10, 0, -11, 2, -2, -24, 2, -12, 24, 23, -12, -4, 2, 18, 4, -4,
    -6, 20, 10, -22, -2, -2, 24, 12, 0, -12, -8, -36, -2, 16, -8, -6,
    -14, 10, 10, -24, -9, -6, 6, -14, 3, -20, -6, -8, -12, 4, 18, 0,
    -6, -24, -16, -10, 6, 16, -4, -4, -12, 16, -14, 28, -12, -36, 12, 22,
    20, -1, -10, 14, -8, -6, 0, -48, 6, 1, 6, 4, 10, -4, -24, 14,
    4, 30, 25, 10, 6, 18, -4, -24, -12, -4, -12, 0, -4, 0, 2, 24,
    -17, 26, 4, -24, -12, -2, -12, -4, 36, -12, -16, -20, -10, -10, 8, 8,
    6, -48, -6, -6, 0, -14, 18, 4, -24, -6, -4, 16, 8, 16, 36, 8,
    5, 19, -4, -20, 14, 14, -18, -20, 18, 24, -14, 0, -2, -8, -10, 12,
    4, -12, -6, -4, -24, -36, 8, -22, 36, 26, 2, 8, -2, 18, 12, -12,
    14, 8, 0, 24, 11, -6, 2, 28, -6, 8, -24, 4, -2, -6, -12, 20,
    8, 22, 23, 20, 12, 24, -4, 8, 6, 0, 18, -2, -4, 2, -4, 24,
    30, 18, 20, -16, -10, 48, -22, -8, -6, -3, -2, -50, -24, -28, 12, 18,
    0, 2, -12, -24, 8, -6, -36, 24, -6, -12, 16, 14, 8, -4, -6, 26,
    6, 48, 10, -2, -10, 10, -24, 0, -27, 24, -6, 4, -6, -22, -14, 32,
    1, -30, -20, 24, 6, -22, -8, -36, -36, -14, 4, 12, -18, -40, 0, 4,
    30, -36, -24, 18, 16, -22, -10, 2, 18, 6, 16, -24, 4, -72, -4, -6,
    -4, -26, 16, 8, 14, 0, 28, 18, -36, 9, -36, -20, -12, 20, 22, 28,
    28, 18, -1, 12, 10, 20, 14, 48, -24, 10, -6, -24, 0, 42, -48, 6,
    2, -16, 1, -28, -6, 40, 4, -4, 30, -12, -4, 4, 24, -6, 14, 4,
    -20, -36, 30, 0, -25, 20, 10, 42, 18, -4, 18, 0, 4, 12, -24, 12,
    -4, -32, -4, -8, 12, 24, 0, -24, -12, -12, 0, -46, -2, 18, 24, -56,
    -11, -16, 26, 36, -4, 12, -24, -36, -36, -34, -2, -34, 12, 8, -4, -24,
    12, -23, -12, -10, 16, 12, -20, -8, -30, 44, -10, 54, -8, 2, 8, 4,
    -30, -28, -48, -4, 6, -6, -6, 8, 0, 8, -14, 24, -18, -2, 4, -12,
    -8, 72, -6, 42, 4, -20, 16, -44, 24, 18, 16, 20, -36, 12, 8, 0,
    7, -14, 19, -20, 4, 8, -20, -36, 42, 12, 14, 16, 18, -16, -20, 12,
    6, 10, 24, -48, 14, 28, 0, 12, -6, -26, -8, 10, 10, 50, 12, -32,
    -20, 16, -12, 12, 6, 26, -4, -8, -72, -6, -36, -26, -8, 0, -22, 40,
    12, -19, 26, 48, -2, 36, 8, 34, -6, 20, 18, 4, -12, 54, -12, -8,
    -6, -46, 8, -16, 0, 8, 24, -20, 33, -60, -6, -32, -2, -18, 28, -24,
    -2, -14, 8, 22, 24, 10, 4, 72, -6, -32, -6, 0, 12, -44, 20, -36,
    -40, 34, 22, -4, -23, 18, 20, 40, 36, -28, 24, -12, 4, -12, 8, 12,
    2, -36, 0, 28, -18, 24, -2, 36, -12, -12, 2, -2, 4, 2, 24, 24,
    42, -8, 18, -24, -20, 2, -16, 2, -30, 0, 48, 72, 22, -28, -8, -18,
    -2, 72, -3, -60, 2, 2, -50, -20, -72, 13, -28, 12, -12, -6, 18, -36,
    0, 60, 2, -34, 12, 48, -24, 46, 24, -28, -6, 2, 36, -16, 24, 28,
    -2, 0, -12, -20, -16, 22, 14, 0, 24, -34, -4, -56, 6, -12, 26, -60,
    34, 42, 48, -52, -10, -6, -2, -4, -30, 48, 10, -8, 24, -48, 0, -8,
    -9, 4, 24, 22, 6, 8, 4, -40, -18, -36, -22, 24, 14, -30, 32, -12,
    -5, 10, -30, -84, 20, 0, 24, 20, 18, -6, -22, -8, 8, -16, -36, 4,
    -12, 8, -14, 24, -4, 2, 12, 12, -54, 12, -40, -36, 0, -6, 4, 28,
    42, -54, -36, -24, 24, 16, 18, 2, 48, -25, -22, 12, 10, 46, 2, 100,
    6, -32, 6, 0, -16, -6, -24, -8, 12, 18, -72, -50, 4, -16, -6, 54,
    20, 36, -26, -38, -16, 12, 8, 60, 42, 10, 0, -48, -28, -46, 18, -28,
    -12, -14, 9, 44, 36, 40, -20, 2, -36, 8, 20, -66, -22, -8, 28, -44,
    -12, 0, 18, -8, 1, 36, 12, 16, 30, -4, 20, 56, -14, -6, 48, -22,
    -8, 12, 10, 24, 6, -48, -24, 12, 0, 8, 42, -48, 48, 6, 6, 18,
    -10, 18, -16, -36, -1, 44, -28, -72, -18, -14, 40, -52, -4, 38, -4, 0,
    10, 32, -12, 24, 4, -84, 4, -36, 72, -14, -6, -12, -14, 24, 4, -24,
    -28, -15, -36, -4, -30, 20, 0, -22, -75, -48, 20, 10, -10, 72, 42, 12,
    6, -46, -4, 60, -18, -14, 0, 8, 12, -12, 12, -16, 24, 0, 12, 54,
    20, -8, -32, -28, 4, 2, -8, -24, 36, 144, 24, 60, 0, -40, -24, 24,
    -4, 26, -12, -44, 0, -58, -46, -16, -6, -10, 18, 14, -24, 50, -56, -48,
    23, -2, -16, 12, -26, -16, 36, 2, -12, -22, 12, 0, 24, 36, -36, -40,
    -12, 4, -34, -56, 2, -48, -34, -4, 36, 38, 8, -18, 4, -66, -24, -20,
    -60, -40, -23, -36, 12, 58, -10, 32, 48, 32, 12, 60, 20, -30, -8, -24,
    -10, 12, 44, 2, 10, 16, 54, 12, -24, 0, 2, 6, -8, 32, 4, 50,
    -42, 25, -28, -4, 48, -38, -4, 56, 18, 58, -6, 8, 6, -36, 8, 36,
    0, -72, 8, 8, 14, 10, 24, -36, -54, 48, -2, 44, -4, -38, -12, 12,
    40, 40, 72, -54, 6, -12, 42, 0, 12, 30, -20, 24, -16, 108, -44, 28,
    8, -28, 18, -60, -16, 8, 20, 2, -108, -12, 12, -24, -8, -52, 0, -12,
    -3, 50, -14, -96, -19, 60, -20, 24, 12, -8, 8, -36, 20, 2, -36, -20,
    14, -48, 12, 22, -14, 0, 16, -2, 54, -24, -16, -12, 20, -18, 12, 92,
    -30, -8, 10, -18, -24, -4, -48, 44, 42, 46, 28, 28, 0, -16, 12, -84,
    -2, 34, -26, 60, 8, 60, 10, 48, 30, -48, 50, 72, -12, -30, -32, 20,
    -28, 22, 16, 0, 12, 72, 12, 0, 18, -9, 26, 28, 4, 18, -8, 28,
    -24, -6, -6, -48, 36, 42, -26, 80, -24, 84, 0, -60, 22, -8, 40, 4,
    -60, -14, -19, 18, -26, -88, 48, 0, -6, -36, 36, 18, -8, 60, 34, 44,
    -2, 0, 20, -8, -18, 8, 4, 8, -36, -40, 54, -12, 12, -26, -8, -34,
    -34, 48, -46, 30, -8, 52, -16, 36, 0, -2, 8, 12, -24, 12, -20, -48,
    11, -58, -60, 52, 6, -70, -32, -66, -6, -4, -18, -36, -28, -144, -24, 0,
    10, -36, -14, -8, -8, -36, 22, 18, 72, 50, 10, 36, -4, 6, 72, 24,
    -2, 40, -32, 84, 6, -8, 0, -40, 36, -24, -44, 108, -20, -14, -36, -12,
    -56, -20, 34, -36, -22, 32, -4, 40, -69, -24, 18, 16, -20, 0, 40, -10,
    12, -2, -28, -4, -24, -96, -12, 12, 12, -1, -12, -20, -8, 6, 12, -72,
    -10, 66, -36, -24, 0, 10, 28, -84, -54, -28, 24, 56, 2, -12, 36, -24,
    -4, -56, -12, 8, -2, 12, -2, -48, 12, 56, 2, 0, -24, -12, 24, -80,
    -18, 18, -8, -12, -18, 2, -24, 32, -60, -84, 2, 24, 16, -18, 2, 4,
    -10, -8, 0, 28, -48, 58, 72, -24, 66, 42, -28, 16, 8, -8, -18, 54,
    10, -72, 72, 72, 3, 38, -60, -48, 6, 0, 2, 18, 50, -58, -20, -40,
    -24, 8, 13, 22, 28, -84, 12, -96, -36, 28, -6, 2, -18, -60, -36, -10,
    0, 0, 60, 10, -2, -40, -34, -24, 36, 10, 48, -12, 24, 48, 46, -60,
    8, 34, -28, 64, 6, -46, 2, 0, 108, 16, -16, 24, -24, -8, 28, -12,
    10, -16, 0, -36, 12, 48, -20, 12, -48, -60, 22, 24, -14, -12, 0, 36,
    8, 23]

set_option maxRecDepth 100000 in
theorem sh233_0_len : sh233_0.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_1_len : sh233_1.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_2_len : sh233_2.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_3_len : sh233_3.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_4_len : sh233_4.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_5_len : sh233_5.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_6_len : sh233_6.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_7_len : sh233_7.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_8_len : sh233_8.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_9_len : sh233_9.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_10_len : sh233_10.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_11_len : sh233_11.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_12_len : sh233_12.length = 1522 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_13_len : sh233_13.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_14_len : sh233_14.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_15_len : sh233_15.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_16_len : sh233_16.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_17_len : sh233_17.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_18_len : sh233_18.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_19_len : sh233_19.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_20_len : sh233_20.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_21_len : sh233_21.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_22_len : sh233_22.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_23_len : sh233_23.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_24_len : sh233_24.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_25_len : sh233_25.length = 391 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_26_len : sh233_26.length = 391 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sh233_0_lt : ∀ x ∈ sh233_0, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_1_lt : ∀ x ∈ sh233_1, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_2_lt : ∀ x ∈ sh233_2, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_3_lt : ∀ x ∈ sh233_3, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_4_lt : ∀ x ∈ sh233_4, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_5_lt : ∀ x ∈ sh233_5, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_6_lt : ∀ x ∈ sh233_6, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_7_lt : ∀ x ∈ sh233_7, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_8_lt : ∀ x ∈ sh233_8, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_9_lt : ∀ x ∈ sh233_9, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_10_lt : ∀ x ∈ sh233_10, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_11_lt : ∀ x ∈ sh233_11, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_12_lt : ∀ x ∈ sh233_12, x < 2 ^ 21 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_13_lt : ∀ x ∈ sh233_13, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_14_lt : ∀ x ∈ sh233_14, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_15_lt : ∀ x ∈ sh233_15, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_16_lt : ∀ x ∈ sh233_16, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_17_lt : ∀ x ∈ sh233_17, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_18_lt : ∀ x ∈ sh233_18, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_19_lt : ∀ x ∈ sh233_19, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_20_lt : ∀ x ∈ sh233_20, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_21_lt : ∀ x ∈ sh233_21, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_22_lt : ∀ x ∈ sh233_22, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_23_lt : ∀ x ∈ sh233_23, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_24_lt : ∀ x ∈ sh233_24, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_25_lt : ∀ x ∈ sh233_25, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh233_26_lt : ∀ x ∈ sh233_26, x < 2 ^ 17 := by decide +kernel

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

private def combAcc233_0 : List Int := scaleList (1) sh233_0
private theorem combAcc233_0_len : combAcc233_0.length = 1522 := by
  rw [combAcc233_0, scaleList_length, sh233_0_len]
private def combAcc233_1 : List Int := addScaled (1) sh233_1 combAcc233_0
private theorem combAcc233_1_len : combAcc233_1.length = 1522 := by
  rw [combAcc233_1, addScaled_length _ _ _ (by rw [sh233_1_len, combAcc233_0_len]), combAcc233_0_len]
private def combAcc233_2 : List Int := addScaled (-2) sh233_2 combAcc233_1
private theorem combAcc233_2_len : combAcc233_2.length = 1522 := by
  rw [combAcc233_2, addScaled_length _ _ _ (by rw [sh233_2_len, combAcc233_1_len]), combAcc233_1_len]
private def combAcc233_3 : List Int := addScaled (2) sh233_3 combAcc233_2
private theorem combAcc233_3_len : combAcc233_3.length = 1522 := by
  rw [combAcc233_3, addScaled_length _ _ _ (by rw [sh233_3_len, combAcc233_2_len]), combAcc233_2_len]
private def combAcc233_4 : List Int := addScaled (-6) sh233_4 combAcc233_3
private theorem combAcc233_4_len : combAcc233_4.length = 1522 := by
  rw [combAcc233_4, addScaled_length _ _ _ (by rw [sh233_4_len, combAcc233_3_len]), combAcc233_3_len]
private def combAcc233_5 : List Int := addScaled (2) sh233_5 combAcc233_4
private theorem combAcc233_5_len : combAcc233_5.length = 1522 := by
  rw [combAcc233_5, addScaled_length _ _ _ (by rw [sh233_5_len, combAcc233_4_len]), combAcc233_4_len]
private def combAcc233_6 : List Int := addScaled (2) sh233_6 combAcc233_5
private theorem combAcc233_6_len : combAcc233_6.length = 1522 := by
  rw [combAcc233_6, addScaled_length _ _ _ (by rw [sh233_6_len, combAcc233_5_len]), combAcc233_5_len]
private def combAcc233_7 : List Int := addScaled (2) sh233_7 combAcc233_6
private theorem combAcc233_7_len : combAcc233_7.length = 1522 := by
  rw [combAcc233_7, addScaled_length _ _ _ (by rw [sh233_7_len, combAcc233_6_len]), combAcc233_6_len]
private def combAcc233_8 : List Int := addScaled (-1) sh233_8 combAcc233_7
private theorem combAcc233_8_len : combAcc233_8.length = 1522 := by
  rw [combAcc233_8, addScaled_length _ _ _ (by rw [sh233_8_len, combAcc233_7_len]), combAcc233_7_len]
private def combAcc233_9 : List Int := addScaled (-2) sh233_9 combAcc233_8
private theorem combAcc233_9_len : combAcc233_9.length = 1522 := by
  rw [combAcc233_9, addScaled_length _ _ _ (by rw [sh233_9_len, combAcc233_8_len]), combAcc233_8_len]
private def combAcc233_10 : List Int := addScaled (3) sh233_10 combAcc233_9
private theorem combAcc233_10_len : combAcc233_10.length = 1522 := by
  rw [combAcc233_10, addScaled_length _ _ _ (by rw [sh233_10_len, combAcc233_9_len]), combAcc233_9_len]
private def combAcc233_11 : List Int := addScaled (-3) sh233_11 combAcc233_10
private theorem combAcc233_11_len : combAcc233_11.length = 1522 := by
  rw [combAcc233_11, addScaled_length _ _ _ (by rw [sh233_11_len, combAcc233_10_len]), combAcc233_10_len]
private def combAcc233_12 : List Int := addScaled (1) sh233_12 combAcc233_11
private theorem combAcc233_12_len : combAcc233_12.length = 1522 := by
  rw [combAcc233_12, addScaled_length _ _ _ (by rw [sh233_12_len, combAcc233_11_len]), combAcc233_11_len]

set_option maxRecDepth 200000 in
private theorem sh233_comb_ok : eqScaled 2 combAcc233_12 an233 = true := by decide +kernel

theorem sh233_comb : ∀ m ≤ 1521,
    (((((((((((((1) * (sh233_0.getD m 0 : Int)) + (1) * (sh233_1.getD m 0 : Int)) + (-2) * (sh233_2.getD m 0 : Int)) + (2) * (sh233_3.getD m 0 : Int)) + (-6) * (sh233_4.getD m 0 : Int)) + (2) * (sh233_5.getD m 0 : Int)) + (2) * (sh233_6.getD m 0 : Int)) + (2) * (sh233_7.getD m 0 : Int)) + (-1) * (sh233_8.getD m 0 : Int)) + (-2) * (sh233_9.getD m 0 : Int)) + (3) * (sh233_10.getD m 0 : Int)) + (-3) * (sh233_11.getD m 0 : Int)) + (1) * (sh233_12.getD m 0 : Int) = 2 * an233.getD m 0 := by
  intro m hm
  have h := eqScaled_sound 2 combAcc233_12 an233 sh233_comb_ok m (by rw [combAcc233_12_len]; exact Nat.lt_succ_of_le hm)
  rw [combAcc233_12, addScaled_getD _ _ _ m (by rw [sh233_12_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_11_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_11, addScaled_getD _ _ _ m (by rw [sh233_11_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_10_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_10, addScaled_getD _ _ _ m (by rw [sh233_10_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_9_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_9, addScaled_getD _ _ _ m (by rw [sh233_9_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_8_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_8, addScaled_getD _ _ _ m (by rw [sh233_8_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_7_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_7, addScaled_getD _ _ _ m (by rw [sh233_7_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_6_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_6, addScaled_getD _ _ _ m (by rw [sh233_6_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_5_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_5, addScaled_getD _ _ _ m (by rw [sh233_5_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_4_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_4, addScaled_getD _ _ _ m (by rw [sh233_4_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_3_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_3, addScaled_getD _ _ _ m (by rw [sh233_3_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_2_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_2, addScaled_getD _ _ _ m (by rw [sh233_2_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_1_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_1, addScaled_getD _ _ _ m (by rw [sh233_1_len]; exact Nat.lt_succ_of_le hm) (by rw [combAcc233_0_len]; exact Nat.lt_succ_of_le hm)] at h
  rw [combAcc233_0, scaleList_getD _ _ m (by rw [sh233_0_len]; exact Nat.lt_succ_of_le hm)] at h
  exact h

/-- The 27 theta shell lists indexed by `Nat`. -/
def sh233 : Nat → List Nat
  | 0 => sh233_0
  | 1 => sh233_1
  | 2 => sh233_2
  | 3 => sh233_3
  | 4 => sh233_4
  | 5 => sh233_5
  | 6 => sh233_6
  | 7 => sh233_7
  | 8 => sh233_8
  | 9 => sh233_9
  | 10 => sh233_10
  | 11 => sh233_11
  | 12 => sh233_12
  | 13 => sh233_13
  | 14 => sh233_14
  | 15 => sh233_15
  | 16 => sh233_16
  | 17 => sh233_17
  | 18 => sh233_18
  | 19 => sh233_19
  | 20 => sh233_20
  | 21 => sh233_21
  | 22 => sh233_22
  | 23 => sh233_23
  | 24 => sh233_24
  | 25 => sh233_25
  | _ => sh233_26

end TauTrack.Level233
