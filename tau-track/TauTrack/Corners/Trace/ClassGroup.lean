/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.Trace.Shapes
public import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.ClassNumber

/-!
# The shapes are ideal classes of quadratic orders

`classNo n` (`Shapes.lean`) counts the primitive reduced forms of discriminant `−n`. Through
TauCeti's correspondence between forms and ideals:

* `classNo_eq_card_pic`: **`classNo n = #Pic(O_{−n})`**, the class number of the quadratic order
  of discriminant `−n`;
* `classNo_mul_cornerWeight_eq`: **`h(−n)·w(−n) = 2·#Pic(O_{−n})/#O_{−n}^×`**: the corner weights
  `½` and `⅓` are `2/#O^×` at the orders `ℤ[i]` (4 units) and `ℤ[ρ]` (6 units).

So each term `h(d)·w(d)·(1 − (d/p))` of `H_p` (`shapeCount`) is `#Pic(O_d)/u(d)` times the local
factor at `p`, `u(d) = #O_d^×/2`, as in Eichler's trace formula.
-/

@[expose] public section

namespace TauTrack.Corners.Trace

open TauCeti TauCeti.BinaryQuadraticForm GlobalNumberFields

/-- **`h(−n)` is the order of the Picard group** of the quadratic order of discriminant `−n`. -/
theorem classNo_eq_card_pic (n : ℕ) [NeZero n] (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    classNo n = Nat.card (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) :=
  (nat_card_pic n hn).symm

/-- **The corner weight is `2/#O^×`**: `h(−n)·w(−n) = 2·#Pic(O_{−n})/#O_{−n}^×`. -/
theorem classNo_mul_cornerWeight_eq (n : ℕ) [NeZero n]
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) :
    (classNo n : ℚ) * cornerWeight n =
      2 * Nat.card (Pic (QuadraticOrder.numberFieldOrder (-n) hn)) /
        Nat.card (QuadraticOrder.numberFieldOrder (-n) hn).toSubalgebraˣ := by
  rw [classNo_mul_cornerWeight, sum_reducedFormWeight_primitiveReducedForms_eq_card_pic_div_card_units]

end TauTrack.Corners.Trace
