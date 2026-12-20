/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.HeegnerDenom.BoxSlicePure

/-!
# Zero-import even-halved packed histogram for level-89 lattice `g89_9` up to `q^150`
-/

@[expose] public section

namespace TauTrack.Level89

open TauTrack.HeegnerDenom.BoxSlicePure

/-- `r_9(2m)`, `m ≤ 150`, for `g89_9`. -/
def sh89_9 : List Nat := [
    1, 0, 2, 2, 4, 2, 2, 8, 2, 6, 2, 4, 4, 2, 2, 6, 12, 2,
    8, 12, 6, 4, 4, 0, 16, 14, 14, 6, 12, 6, 22, 20, 26, 10, 18, 10,
    26, 12, 14, 20, 26, 10, 32, 18, 20, 16, 30, 28, 26, 8, 24, 24, 30, 14,
    40, 20, 46, 14, 22, 12, 56, 10, 16, 20, 32, 22, 46, 8, 34, 30, 40, 32,
    56, 14, 28, 26, 38, 16, 40, 32, 42, 28, 38, 8, 60, 30, 28, 32, 48, 2,
    68, 36, 58, 26, 28, 28, 62, 14, 50, 40, 58, 30, 66, 34, 50, 56, 38, 36,
    84, 50, 72, 44, 68, 30, 62, 40, 62, 56, 50, 52, 104, 44, 54, 44, 54, 38,
    92, 34, 74, 42, 66, 20, 98, 28, 64, 72, 54, 60, 74, 48, 86, 46, 56, 48,
    110, 46, 74, 68, 60, 40, 102]

def q89_9 (a b c d : Int) : Int :=
  4 * a * a + 6 * b * b + 8 * c * c + 48 * d * d + (-2) * a * b + (2) * a * c + (2) * a * d + (0) * b * c + (-6) * b * d + (8) * c * d

private theorem q89_9_even (a b c d : Int) :
    q89_9 (-a) (-b) (-c) (-d) = q89_9 a b c d := by
  simp only [q89_9, Int.mul_neg, Int.neg_mul, Int.neg_neg]

private def sl89_9_zero : List Nat := [
    1, 0, 0, 2, 2, 0, 0, 4, 0, 0, 0, 0, 2, 0, 0, 0, 6, 0,
    0, 4, 0, 0, 0, 0, 8, 0, 0, 2, 4, 0, 8, 4, 8, 0, 0, 0,
    2, 0, 8, 4, 0, 0, 8, 4, 0, 0, 0, 0, 14, 0, 8, 0, 4, 0,
    8, 0, 0, 0, 0, 0, 8, 0, 0, 4, 6, 0, 8, 4, 8, 0, 0, 0,
    8, 0, 0, 2, 4, 0, 8, 4, 0, 0, 0, 0, 20, 0, 0, 0, 0, 2,
    8, 8, 12, 4, 0, 0, 8, 0, 0, 0, 2, 4, 0, 4, 8, 12, 0, 0,
    26, 0, 8, 4, 12, 0, 8, 0, 4, 8, 0, 0, 8, 0, 16, 0, 4, 4,
    0, 4, 8, 0, 0, 0, 16, 0, 0, 0, 0, 12, 8, 4, 8, 8, 0, 0,
    14, 0, 0, 6, 4, 0, 16]

set_option maxRecDepth 100000 in
private theorem hist89_9_zero :
    boxPowSliceP (2 ^ 17) 150 q89_9 8 7 6 2 8 1 =
      packP (2 ^ 17) sl89_9_zero := by
  decide +kernel

private def sl89_9_0 : List Nat := [
    0, 0, 1, 0, 1, 1, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 3, 1,
    2, 2, 3, 2, 2, 0, 2, 3, 7, 2, 2, 3, 7, 4, 7, 5, 7, 5,
    8, 4, 3, 2, 9, 5, 6, 5, 6, 2, 11, 5, 5, 3, 7, 5, 8, 5,
    7, 4, 6, 3, 3, 5, 12, 1, 5, 2, 8, 7, 9, 0, 8, 1, 6, 5,
    11, 3, 9, 6, 6, 3, 5, 2, 9, 3, 9, 1, 6, 9, 10, 4, 7, 0,
    8, 8, 3, 7, 8, 3, 10, 6, 9, 5, 12, 6, 12, 8, 13, 8, 12, 7,
    6, 10, 17, 11, 10, 6, 5, 10, 10, 13, 10, 9, 12, 8, 12, 4, 11, 4,
    11, 3, 7, 3, 16, 6, 13, 6, 14, 9, 3, 6, 11, 7, 16, 7, 11, 12,
    13, 7, 9, 4, 12, 7, 12]

set_option maxRecDepth 100000 in
private theorem hist89_9_0 :
    boxPowSliceP (2 ^ 17) 150 q89_9 8 7 6 2 9 2 =
      packP (2 ^ 17) sl89_9_0 := by
  decide +kernel

private def sl89_9_1 : List Nat := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    2, 2, 0, 0, 0, 0, 2, 4, 0, 0, 2, 0, 0, 4, 2, 0, 2, 0,
    4, 2, 0, 6, 4, 0, 6, 2, 4, 6, 4, 8, 0, 0, 0, 6, 4, 2,
    8, 6, 16, 2, 6, 0, 12, 2, 2, 6, 4, 4, 10, 0, 4, 10, 10, 8,
    8, 0, 0, 4, 8, 0, 8, 6, 10, 8, 6, 0, 10, 2, 4, 8, 10, 0,
    12, 0, 12, 0, 2, 6, 4, 0, 8, 8, 10, 4, 8, 2, 4, 10, 2, 6,
    10, 4, 4, 8, 14, 4, 12, 2, 8, 8, 10, 12, 22, 6, 2, 6, 2, 8,
    20, 4, 12, 8, 10, 0, 16, 6, 10, 14, 12, 4, 4, 4, 14, 4, 0, 4,
    22, 6, 8, 20, 4, 8, 10]

set_option maxRecDepth 100000 in
private theorem hist89_9_1 :
    boxPowSliceP (2 ^ 17) 150 q89_9 8 7 6 2 11 2 =
      packP (2 ^ 17) sl89_9_1 := by
  decide +kernel

private def sl89_9_2 : List Nat := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0,
    1, 0, 1, 2, 2, 1, 0, 2, 1, 0, 1, 0, 0, 2, 1, 4, 4, 3,
    5, 4, 5, 2, 3, 5, 3, 6, 2, 3, 4, 3, 4, 4, 0, 4, 7, 0,
    10, 5, 8, 3, 3, 4, 11, 1, 6, 7, 5, 2, 13, 5, 3, 2, 4, 4,
    12, 9, 10, 0, 4, 4, 8, 2, 9, 3, 4, 0, 10, 5, 1, 7, 5, 3,
    11, 7, 11, 5, 4, 0, 9, 1, 6, 6, 6, 10, 16, 8, 2, 4, 9, 5,
    4, 8, 13, 5, 8, 2, 17]

set_option maxRecDepth 100000 in
private theorem hist89_9_2 :
    boxPowSliceP (2 ^ 17) 150 q89_9 8 7 6 2 13 2 =
      packP (2 ^ 17) sl89_9_2 := by
  decide +kernel

private def sl89_9_3 : List Nat := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 1, 1, 1, 2, 0, 2, 0, 1, 1, 0, 0, 1, 2, 1, 1,
    1, 2, 1, 1, 0, 1, 2, 6, 2, 0, 1, 5, 4, 3, 4, 5, 7, 2,
    4, 1, 3, 5, 3, 4, 3, 1, 2, 7, 6, 4, 2, 3, 7, 4, 8, 3,
    9, 2, 7, 2, 4, 3, 4]

set_option maxRecDepth 100000 in
private theorem hist89_9_3 :
    boxPowSliceP (2 ^ 17) 150 q89_9 8 7 6 2 15 2 =
      packP (2 ^ 17) sl89_9_3 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hist89_9_pure : boxPowP (2 ^ 17) 150 q89_9 8 7 6 2 = packP (2 ^ 17) sh89_9 := by
  rw [boxPowP_eq_even_slicesP _ _ _ q89_9_even _ _ _ _ [2, 2, 2, 2] (by decide)]
  simp only [boxPowSlicesP, Nat.reduceAdd, hist89_9_zero, hist89_9_0, hist89_9_1, hist89_9_2, hist89_9_3]
  rw [Nat.add_zero]
  rw [packP_add _ _ _ (by decide +kernel)]
  rw [packP_add _ _ _ (by decide +kernel)]
  rw [packP_add _ _ _ (by decide +kernel)]
  rw [mul_packP, packP_add _ _ _ (by decide +kernel)]
  exact congrArg (packP (2 ^ 17)) (by decide +kernel)

end TauTrack.Level89
