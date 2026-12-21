/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level109.Theta109_0_Raw
public import TauTrack.Level109.Theta109_1_Raw
public import TauTrack.Level109.Theta109_2_Raw
public import TauTrack.Level109.Theta109_3_Raw
public import TauTrack.Level109.Theta109_4_Raw
public import TauTrack.Level109.Theta109_5_Raw
public import TauTrack.Level109.Theta109_6_Raw
public import TauTrack.Level109.Theta109_7_Raw
public import TauTrack.Level109.Theta109_8_Raw
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.Level67.Theta67_Facts_Raw

/-!
# Zero-import length, bound, and newform-combination checks for `sh109_0..8`
-/

@[expose] public section

namespace TauTrack.Level109

/-- Coefficients `a₀, …, a_348` of `f₁₀₉ = (θ₂ + θ₈)/2 + θ₃ − 2θ₅`. -/
def an109 : List Int := [
    0, 1, 1, 0, -1, 3, 0, 2, -3, -3, 3, 1, 0, 0, 2, 0, -1, -8,
    -3, -5, -3, 0, 1, 7, 0, 4, 0, 0, -2, -5, 0, 6, 5, 0, -8, 6,
    3, 2, -5, 0, -9, 2, 0, -4, -1, -9, 7, 9, 0, -3, 4, 0, 0, 12,
    0, 3, -6, 0, -5, 12, 0, -5, 6, -6, 7, 0, 0, -12, 8, 0, 6, -6,
    9, -5, 2, 0, 5, 2, 0, 8, -3, 9, 2, -2, 0, -24, -4, 0, -3, 1,
    -9, 0, -7, 0, 9, -15, 0, 1, -3, -3, -4, 12, 0, -11, 0, 0, 12, 3,
    0, 1, 3, 0, -2, -18, 0, 21, 5, 0, 12, -16, 0, -10, -5, 0, -6, -3,
    -6, -7, -3, 0, 0, 0, 0, -10, -12, 0, 24, 1, 0, 16, -6, 0, -6, 0,
    3, -15, -5, 0, -2, 6, 0, 1, 15, 24, 2, 18, 0, 17, 8, 0, 15, 14,
    9, -13, -2, 0, -2, 8, 0, -13, -24, 15, 4, 6, 0, 8, -1, 0, 1, 11,
    9, -10, 0, 0, -21, 6, 0, -8, -9, 0, -15, 12, 0, -13, 1, 0, 3, -17,
    -3, 16, -12, 0, 12, -10, 0, 6, -11, -21, 0, -5, 0, 18, -12, 0, 3, -12,
    0, 12, 1, 0, -3, 0, 0, -2, 10, -12, -18, -14, 0, -4, 21, 0, 15, 9,
    0, 27, -12, 0, -16, -6, 0, -10, -10, 0, 5, -9, 0, 0, -18, 0, -3, 23,
    6, 7, -7, 0, -17, -24, 0, 4, 0, 15, 0, -26, 0, 36, -10, 0, 12, 4,
    0, -25, 8, 0, 1, 4, 0, 12, 16, -18, -18, 27, 0, -23, 6, 0, 0, 4,
    -15, 47, -15, 0, 5, 9, 0, 36, -6, 0, 6, 0, 0, -8, 1, 0, 5, -15,
    24, -8, -2, 0, 18, -30, 0, 28, 17, -18, -8, -24, 0, -5, 21, 0, 14, 40,
    -9, 0, -13, 0, -6, 18, 0, -20, 2, -6, 8, -36, 0, -32, -13, 0, 24, 6,
    15, -20, 12, 0, 6, 6, 0]

set_option maxRecDepth 100000 in
theorem sh109_0_len : sh109_0.length = 349 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_1_len : sh109_1.length = 349 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_2_len : sh109_2.length = 349 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_3_len : sh109_3.length = 349 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_4_len : sh109_4.length = 349 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_5_len : sh109_5.length = 349 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_6_len : sh109_6.length = 349 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_7_len : sh109_7.length = 349 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_8_len : sh109_8.length = 349 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sh109_0_lt : ∀ x ∈ sh109_0, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_1_lt : ∀ x ∈ sh109_1, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_2_lt : ∀ x ∈ sh109_2, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_3_lt : ∀ x ∈ sh109_3, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_4_lt : ∀ x ∈ sh109_4, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_5_lt : ∀ x ∈ sh109_5, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_6_lt : ∀ x ∈ sh109_6, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_7_lt : ∀ x ∈ sh109_7, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh109_8_lt : ∀ x ∈ sh109_8, x < 2 ^ 17 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sh109_comb : ∀ m ≤ 348,
    ((sh109_2.getD m 0 : Int) + (sh109_8.getD m 0 : Int)) +
      2 * (sh109_3.getD m 0 : Int) - 4 * (sh109_5.getD m 0 : Int) = 2 * an109.getD m 0 := by
  decide +kernel

/-- The 9 theta shell lists indexed by `Nat`. -/
def sh109 : Nat → List Nat
  | 0 => sh109_0
  | 1 => sh109_1
  | 2 => sh109_2
  | 3 => sh109_3
  | 4 => sh109_4
  | 5 => sh109_5
  | 6 => sh109_6
  | 7 => sh109_7
  | _ => sh109_8

end TauTrack.Level109
