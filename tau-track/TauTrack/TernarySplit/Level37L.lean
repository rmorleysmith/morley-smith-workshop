import TauTrack.TernarySplit.Level37
import TauTrack.GrossZagier.GrossHeight37ClK

/-!
# The orbital `37b` Böcherer sum, the class number, and `L(f_{37b} ⊗ χ_D, 1)`

Combining the factorization `orbitalBochererSum37b_eq_of_fundamental` (`TernarySplit/Level37.lean`)
with two corpus theorems at a negative fundamental discriminant `D` with `χ_D(37) = −1`,

* Eichler's embedding count `GrossHeight37.eichler_count_37_allD`:
  `embA(D) + 2·embC(D) = 2·h(ℚ(√D))`, and
* Gross's formula `GrossDefiniteFormula.L_twist_cusp37b_one_eq_zero_iff`:
  `L(f_{37b} ⊗ χ_D, 1) = 0 ↔ grossM(D) = 0`,

gives

* `orbitalBochererSum37b_eq_classNumber`:
  **`∑_{T ∈ Cl(D)} y_{37b}(T)/#Aut(T) = ε(|D|)·grossM(D)·h(ℚ(√D))`**, and
* `orbitalBochererSum37b_eq_zero_iff_L`:
  **the orbital `37b` sum vanishes iff `L(f_{37b} ⊗ χ_D, 1) = 0`**.

The first is the explicit Böcherer–Schulze-Pillot form for this Yoshida-type combination: the cusp
ternary coefficient (Gross) times the Eisenstein ternary coefficient (the class number); the
second is the orbital form of Böcherer's conjecture for it (Waldspurger, Gross 1987). Classical
results; the link made here is the ternary gluing that produces the product.
-/

open scoped BigOperators

namespace TauTrack.TernarySplit

open TauTrack.GrossZagier TauTrack.GrossZagier.BochererBridge
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.PrimeLevelDuality

/-- **The orbital `37b` Böcherer sum at a fundamental discriminant inert at `37`**:
`∑_T y_{37b}(T)/#Aut(T) = ε(|D|)·grossM(D)·h(ℚ(√D))`. -/
theorem orbitalBochererSum37b_eq_classNumber {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ∑ T ∈ reducedEvenForms D, yoshidaCoeff37b T / (autSL2Card T : ℚ) =
      eps 37 D.natAbs * (grossM D : ℚ) *
        (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℚ) := by
  have hm : 0 < D.natAbs := by omega
  have hD : D = -(D.natAbs : ℤ) := by omega
  have key := orbitalBochererSum37b_eq_of_fundamental hm (hD ▸ hD_fund)
  rw [← hD] at key
  have he := GrossHeight37.eichler_count_37_allD hD_neg hD_fund hχ37
  have he' : (embA D : ℚ) + 2 * embC D =
      2 * (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℚ) := by
    exact_mod_cast he
  rw [key, he']
  ring

/-- **The orbital `37b` Böcherer sum vanishes iff `L(f_{37b} ⊗ χ_D, 1) = 0`**, for every negative
fundamental discriminant `D` with `χ_D(37) = −1`. -/
theorem orbitalBochererSum37b_eq_zero_iff_L {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχ37 : TauTrack.S75.TwistFricke.chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ∑ T ∈ reducedEvenForms D, yoshidaCoeff37b T / (autSL2Card T : ℚ) = 0 ↔
      ModularForm.L two_pos
        (RankinSelbergOne.twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 = 0 := by
  rw [orbitalBochererSum37b_eq_classNumber hD_neg hD_fund hχ37,
    GrossDefiniteFormula.L_twist_cusp37b_one_eq_zero_iff hD_neg hD_fund hχ37]
  have heps : eps 37 D.natAbs ≠ 0 := by unfold eps; split_ifs <;> norm_num
  have hh : (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (NumberField.classNumber_ne_zero _)
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h heps
      · exact_mod_cast h
    · exact absurd h hh
  · intro h
    rw [h]
    simp

end TauTrack.TernarySplit
