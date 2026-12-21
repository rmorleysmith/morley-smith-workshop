/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.Level89.Theta89_0_Raw
public import TauTrack.Level89.Theta89_1_Raw
public import TauTrack.Level89.Theta89_2_Raw
public import TauTrack.Level89.Theta89_3_Raw
public import TauTrack.Level89.Theta89_4_Raw
public import TauTrack.Level89.Theta89_5_Raw
public import TauTrack.Level89.Theta89_6_Raw
public import TauTrack.Level89.Theta89_7_Raw
public import TauTrack.Level89.Theta89_8_Raw
public import TauTrack.Level89.Theta89_9_Raw
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.Level109.Theta109_Facts_Raw

/-!
# Zero-import length, bound, and newform-combination checks for `sh89_0..9`
-/

@[expose] public section

namespace TauTrack.Level89

/-- Coefficients `a₀, …, a_225` of `f_89`. -/
def an89 : List Int := [
    0, 1, 1, 2, -1, -2, 2, 2, -3, 1, -2, -4, -2, 2, 2, -4,
    -1, 6, 1, -2, 2, 4, -4, 2, -6, -1, 2, -4, -2, -6, -4, 6,
    5, -8, 6, -4, -1, 10, -2, 4, 6, -6, 4, 2, 4, -2, 2, 12,
    -2, -3, -1, 12, -2, -6, -4, 8, -6, -4, -6, -10, 4, -6, 6, 2,
    7, -4, -8, 12, -6, 4, -4, 4, -3, 10, 10, -2, 2, -8, 4, -12,
    2, -11, -6, -6, -4, -12, 2, -12, 12, 1, -2, 4, -2, 12, 12, 4,
    10, -18, -3, -4, 1, -6, 12, -6, -6, -8, -6, -8, 4, 2, 8, 20,
    -2, -14, -4, -4, 6, 2, -10, 12, 12, 5, -6, -12, -6, 12, 2, 6,
    -3, 4, -4, 8, 8, -4, 12, 8, -18, 10, 4, 4, 4, 24, 4, -8,
    -1, 12, 10, -6, -10, 2, -2, 22, 6, 6, -8, -12, -4, -14, -12, -12,
    -10, 4, -11, 22, 6, 16, -6, 0, -12, -9, -12, -2, -2, 22, -12, -2,
    4, -20, 1, 4, 2, -14, 4, -12, -6, -20, 12, -24, -12, -8, 4, 6,
    14, -14, -18, -8, 3, 10, -4, 20, 3, 24, -6, -12, -12, 12, -6, 2,
    -2, 8, -8, 18, 6, 8, -8, -4, 12, 12, 2, 20, -8, 12, 20, -16,
    10, -1]

set_option maxRecDepth 100000 in
theorem sh89_0_len : sh89_0.length = 226 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_1_len : sh89_1.length = 226 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_2_len : sh89_2.length = 226 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_3_len : sh89_3.length = 226 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_4_len : sh89_4.length = 226 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_5_len : sh89_5.length = 226 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_6_len : sh89_6.length = 226 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_7_len : sh89_7.length = 226 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_8_len : sh89_8.length = 151 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_9_len : sh89_9.length = 151 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sh89_0_lt : ∀ x ∈ sh89_0, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_1_lt : ∀ x ∈ sh89_1, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_2_lt : ∀ x ∈ sh89_2, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_3_lt : ∀ x ∈ sh89_3, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_4_lt : ∀ x ∈ sh89_4, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_5_lt : ∀ x ∈ sh89_5, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_6_lt : ∀ x ∈ sh89_6, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_7_lt : ∀ x ∈ sh89_7, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_8_lt : ∀ x ∈ sh89_8, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh89_9_lt : ∀ x ∈ sh89_9, x < 2 ^ 17 := by decide +kernel

set_option maxRecDepth 200000 in
theorem sh89_comb : ∀ m ≤ 225,
    (sh89_0.getD m 0 : Int) + (sh89_1.getD m 0 : Int) - (sh89_2.getD m 0 : Int) - (sh89_3.getD m 0 : Int) - (sh89_4.getD m 0 : Int) + (sh89_5.getD m 0 : Int) + (sh89_6.getD m 0 : Int) - (sh89_7.getD m 0 : Int) = 2 * an89.getD m 0 := by
  decide +kernel

/-- The 10 theta shell lists indexed by `Nat`. -/
def sh89 : Nat → List Nat
  | 0 => sh89_0
  | 1 => sh89_1
  | 2 => sh89_2
  | 3 => sh89_3
  | 4 => sh89_4
  | 5 => sh89_5
  | 6 => sh89_6
  | 7 => sh89_7
  | 8 => sh89_8
  | _ => sh89_9

end TauTrack.Level89
