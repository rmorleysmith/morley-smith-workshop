/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDFamilies.Definitions

/-!
# The four discriminant identities used in the statements

The Challenge writes the cast and numerical proofs inline in the types of
the twelve theorems. Lean abstracts them into four named theorems, sharing
the first across all nine family statements. Comparator compares these
constants and their proof terms too. Reprove them with the same Mathlib
imports, before loading the additional instances of the workshop.
-/

public section
namespace BSDFamilies

-- These are the four names required by the compared statements at this pin.
set_option linter.auxLemma false

/-- An integral presentation of the twisting discriminant is also a rational one. -/
theorem unconditional17._proof_1 {q : ℕ} {t n : ℤ} (ht : t ^ 2 - 4 * n = -(q : ℤ)) :
    (t : ℚ) ^ 2 - 4 * (n : ℚ) = -(q : ℚ) := by
  exact_mod_cast ht

/-- The discriminant of the rational presentation (1, 2) is −7. -/
theorem member17_7._proof_1 : (1 : ℚ) ^ 2 - 4 * 2 = -((7 : ℕ) : ℚ) := by norm_num

/-- The discriminant of the rational presentation (1, 6) is −23. -/
theorem member89_23._proof_1 : (1 : ℚ) ^ 2 - 4 * 6 = -((23 : ℕ) : ℚ) := by norm_num

/-- The discriminant of the rational presentation (1, 35) is −139. -/
theorem member17_139._proof_1 : (1 : ℚ) ^ 2 - 4 * 35 = -((139 : ℕ) : ℚ) := by norm_num

end BSDFamilies
