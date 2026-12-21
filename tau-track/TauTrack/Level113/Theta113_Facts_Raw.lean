/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level113.Theta113_0_Raw
public import TauTrack.Level113.Theta113_1_Raw
public import TauTrack.Level113.Theta113_2_Raw
public import TauTrack.Level113.Theta113_3_Raw
public import TauTrack.Level113.Theta113_4_Raw
public import TauTrack.Level113.Theta113_5_Raw
public import TauTrack.Level113.Theta113_6_Raw
public import TauTrack.Level113.Theta113_7_Raw
public import TauTrack.Level113.Theta113_8_Raw
public import TauTrack.Level113.Theta113_9_Raw
public import TauTrack.Level113.Theta113_10_Raw
public import TauTrack.Level113.Theta113_11_Raw
public import TauTrack.Level113.Theta113_12_Raw
public import TauTrack.Level113.Theta113_13_Raw
public import TauTrack.Level113.Theta113_14_Raw
public import TauTrack.Level113.Theta113_15_Raw
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.Level109.Theta109_Facts_Raw

/-!
# Zero-import length, bound, and newform-combination checks for `sh113_0..15`
-/

@[expose] public section

namespace TauTrack.Level113

/-- Coefficients `a₀, …, a_361` of `f_113`. -/
def an113 : List Int := [
    0, 1, -1, 2, -1, 2, -2, 0, 3, 1, -2, 0, -2, 2, 0, 4,
    -1, -6, -1, 6, -2, 0, 0, -6, 6, -1, -2, -4, 0, -6, -4, -4,
    -5, 0, 6, 0, -1, 2, -6, 4, 6, -2, 0, 6, 0, 2, 6, 6,
    -2, -7, 1, -12, -2, 10, 4, 0, 0, 12, 6, 6, -4, 6, 4, 0,
    7, 4, 0, 2, 6, -12, 0, -6, 3, 2, -2, -2, -6, 0, -4, 10,
    -2, -11, 2, -4, 0, -12, -6, -12, 0, -14, -2, 0, 6, -8, -6, 12,
    -10, -14, 7, 0, 1, -6, 12, 14, 6, 0, -10, 18, 4, 18, 0, 4,
    0, 1, -12, -12, 6, 2, -6, 0, 12, -11, -6, -4, 4, -12, 0, 16,
    3, 12, -4, 8, 0, 0, -2, -8, -18, -14, 12, -16, 0, 12, 6, 0,
    -1, -12, -2, -14, -2, 14, 2, -2, 18, -6, 0, -8, -4, 2, -10, 20,
    -10, 0, 11, 16, 2, 0, 4, 14, 0, -9, 12, 6, -6, -14, 12, 0,
    0, 12, 14, -18, -2, 18, 0, 12, -18, 4, 8, 0, -6, 0, -12, -10,
    14, -14, 14, 8, 7, 18, 0, -26, -3, 4, 6, 0, 12, -4, -14, -6,
    -2, 0, 0, 12, -10, -12, -18, 12, -12, 0, -18, 4, 0, -12, -4, 26,
    0, -1, -1, 4, -12, -14, 12, 0, -18, 22, -2, 12, -6, 20, 0, -12,
    -4, 14, 11, -10, -6, -14, 4, 12, -12, -8, 12, 16, 0, 0, -16, -24,
    -17, -14, -12, 0, -4, -6, -8, -10, 0, 20, 0, -28, -2, 18, 8, 10,
    6, 0, 14, 0, 12, -18, 16, -4, 0, -6, -12, -20, 6, 24, 0, 0,
    -5, 19, 12, -28, -2, -6, 14, 12, 6, 0, -14, -12, 2, 0, 2, -12,
    -6, 12, 6, -20, 0, 28, 8, 0, 12, 30, -2, 0, -10, 18, -20, 0,
    14, 36, 0, -36, 11, -2, -16, 36, -6, 0, 0, -20, 4, 2, -14, 4,
    0, -2, 9, 2, 12, 0, -6, 0, 18, -24, 14, 20, 12, -22, 0, -8,
    0, 14, -12, -12, 14, 0, 18, 6, 6, 17]

set_option maxRecDepth 100000 in
theorem sh113_0_len : sh113_0.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_1_len : sh113_1.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_2_len : sh113_2.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_3_len : sh113_3.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_4_len : sh113_4.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_5_len : sh113_5.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_6_len : sh113_6.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_7_len : sh113_7.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_8_len : sh113_8.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_9_len : sh113_9.length = 362 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_10_len : sh113_10.length = 191 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_11_len : sh113_11.length = 191 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_12_len : sh113_12.length = 191 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_13_len : sh113_13.length = 191 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_14_len : sh113_14.length = 191 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_15_len : sh113_15.length = 191 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sh113_0_lt : ∀ x ∈ sh113_0, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_1_lt : ∀ x ∈ sh113_1, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_2_lt : ∀ x ∈ sh113_2, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_3_lt : ∀ x ∈ sh113_3, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_4_lt : ∀ x ∈ sh113_4, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_5_lt : ∀ x ∈ sh113_5, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_6_lt : ∀ x ∈ sh113_6, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_7_lt : ∀ x ∈ sh113_7, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_8_lt : ∀ x ∈ sh113_8, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_9_lt : ∀ x ∈ sh113_9, x < 2 ^ 18 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_10_lt : ∀ x ∈ sh113_10, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_11_lt : ∀ x ∈ sh113_11, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_12_lt : ∀ x ∈ sh113_12, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_13_lt : ∀ x ∈ sh113_13, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_14_lt : ∀ x ∈ sh113_14, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh113_15_lt : ∀ x ∈ sh113_15, x < 2 ^ 17 := by decide +kernel

set_option maxRecDepth 200000 in
theorem sh113_comb : ∀ m ≤ 361,
    -(sh113_0.getD m 0 : Int) + (sh113_1.getD m 0 : Int) + (sh113_2.getD m 0 : Int) + (sh113_3.getD m 0 : Int) - (sh113_4.getD m 0 : Int) - (sh113_5.getD m 0 : Int) - (sh113_6.getD m 0 : Int) - (sh113_7.getD m 0 : Int) + (sh113_8.getD m 0 : Int) + (sh113_9.getD m 0 : Int) = 2 * an113.getD m 0 := by
  decide +kernel

/-- The 16 theta shell lists indexed by `Nat`. -/
def sh113 : Nat → List Nat
  | 0 => sh113_0
  | 1 => sh113_1
  | 2 => sh113_2
  | 3 => sh113_3
  | 4 => sh113_4
  | 5 => sh113_5
  | 6 => sh113_6
  | 7 => sh113_7
  | 8 => sh113_8
  | 9 => sh113_9
  | 10 => sh113_10
  | 11 => sh113_11
  | 12 => sh113_12
  | 13 => sh113_13
  | 14 => sh113_14
  | _ => sh113_15

end TauTrack.Level113
