/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level67.Theta67_0_Raw
public import TauTrack.Level67.Theta67_1_Raw
public import TauTrack.Level67.Theta67_2_Raw
public import TauTrack.Level67.Theta67_3_Raw
public import TauTrack.Level67.Theta67_4_Raw
public import TauTrack.Level67.Theta67_5_Raw
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.Level89.Theta89_6_Raw

/-!
# Zero-import length, bound, and newform-combination checks for `sh67_0..5`
-/

@[expose] public section

namespace TauTrack.Level67

/-- Coefficients `a₀, …, a_328` of `f₆₇ = (−2θ₁ + θ₃ + θ₅)/4`. -/
def an67 : List Int := [
    0, 1, 2, -2, 2, 2, -4, -2, 0, 1, 4, -4, -4, 2, -4, -4, -4, 3,
    2, 7, 4, 4, -8, 9, 0, -1, 4, 4, -4, -5, -8, -10, -8, 8, 6, -4,
    2, -1, 14, -4, 0, 0, 8, -2, -8, 2, 18, -1, 8, -3, -2, -6, 4, 10,
    8, -8, 0, -14, -10, 9, -8, -2, -20, -2, -8, 4, 16, 1, 6, -18, -8, 0,
    0, -7, -2, 2, 14, 8, -8, -8, -8, -11, 0, 4, 8, 6, -4, 10, 0, 7,
    4, -4, 18, 20, -2, 14, 16, 0, -6, -4, -2, 2, -12, -16, 0, 8, 20, -7,
    8, 2, -16, 2, 8, -12, -28, 18, -10, 2, 18, -6, 0, 5, -4, 0, -20, -12,
    -4, 7, 0, 4, 8, -12, 16, -14, 2, 8, 0, 12, -36, 22, -8, 2, 0, -8,
    -4, -10, -14, 6, -2, 21, 4, 3, 0, 3, 16, -20, -8, 9, -16, -20, -16, -18,
    -22, 19, 0, 16, 8, 24, 0, -9, 12, 7, -4, 11, 20, 2, 16, -18, 14, -12,
    4, 7, -8, 4, 0, -2, 40, -12, -2, -8, 28, -6, 16, -23, 0, -8, -6, -2,
    -8, 7, 0, -2, 4, 10, -12, 0, -32, 9, -8, -28, 16, -12, 20, 0, -14, -4,
    0, 20, 4, 14, -16, 6, 4, 11, 16, -1, -24, 3, -28, 4, 36, -16, 0, 10,
    4, -2, 18, 16, -12, -20, 16, -19, 10, 10, -4, -6, 0, 14, 0, -8, -24, -2,
    -4, -36, 14, -12, 16, -1, 8, 2, 8, -5, -24, 16, 0, 20, -28, -14, 2, 2,
    16, 8, -12, 8, 24, 4, -36, -2, 44, -10, 0, -18, 4, -3, 0, -28, -16, 0,
    -8, -8, -20, 0, -14, 18, 12, 18, 0, -16, 42, 18, 4, 4, 6, -4, -28, -4,
    6, -25, 16, 32, -40, 18, 0, -16, 18, -4, -16, -18, -40, 20, -16, 14, -36, 21,
    -22, -2, 38, -4, 0]

set_option maxRecDepth 100000 in
theorem sh67_0_len : sh67_0.length = 329 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_1_len : sh67_1.length = 329 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_2_len : sh67_2.length = 329 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_3_len : sh67_3.length = 329 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_4_len : sh67_4.length = 329 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_5_len : sh67_5.length = 329 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sh67_0_lt : ∀ x ∈ sh67_0, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_1_lt : ∀ x ∈ sh67_1, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_2_lt : ∀ x ∈ sh67_2, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_3_lt : ∀ x ∈ sh67_3, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_4_lt : ∀ x ∈ sh67_4, x < 2 ^ 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem sh67_5_lt : ∀ x ∈ sh67_5, x < 2 ^ 17 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sh67_comb : ∀ m ≤ 328,
    -(2 * (sh67_1.getD m 0 : Int)) + (sh67_3.getD m 0 : Int) + (sh67_5.getD m 0 : Int) =
      4 * an67.getD m 0 := by
  decide +kernel

/-- The 6 theta shell lists indexed by `Nat`. -/
def sh67 : Nat → List Nat
  | 0 => sh67_0
  | 1 => sh67_1
  | 2 => sh67_2
  | 3 => sh67_3
  | 4 => sh67_4
  | _ => sh67_5

end TauTrack.Level67
