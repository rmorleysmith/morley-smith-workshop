import TauTrack.Corners.InertTwists.ClassObstruction
import TauTrack.RankLadder.Rung4.Rule17m30199

/-!
# Level 17 at discriminant −30199

The kernel counts (120,120) of RankLadder recover the class number by Eichler's
orbit count. Gross's Proposition 6.4 from the same embedding construction removes
the analytic premise of the rank-ladder result. This establishes two lower bounds.
-/

open UpperHalfPlane hiding I
open TauCeti TauCeti.Multiquadratic ModularForm
open TauTrack.RankLadder.Rung4.Neg30199 TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.BSDLadder.Level17 (cusp17)
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.TernarySplit.Q17 TauTrack.MassFormula.Level17 TauTrack.GrossPrime.Q17
open TauTrack.GrossZagier.QuadFieldConj

namespace TauTrack.Corners.InertTwists

theorem inert17_m30199 : chiD fund_m30199 (17 : ZMod (-30199 : ℤ).natAbs) = -1 := by
  have h := chi17_m30199
  norm_num only [Nat.cast_ofNat] at h
  rw [chiD, fundamentalDiscriminantCharCast_apply, h]
  norm_num

/-- The class number from the two oriented fibres of sizes 20 and 60. -/
theorem classNumber_m30199 :
    letI : Fact (¬ IsSquare (↑(-30199 : ℤ) : ℚ)) := ⟨not_isSquare_rat_of_neg (by decide)⟩
    NumberField.classNumber (QuadraticAlgebra ℚ (↑(-30199 : ℤ) : ℚ) 0) = 80 := by
  let : Fact (¬ IsSquare (↑(-30199 : ℤ) : ℚ)) := ⟨not_isSquare_rat_of_neg (by decide)⟩
  obtain ⟨n, hcard, hc⟩ := exists_oriented_counts classList17 (by decide) fund_m30199 inert17_m30199
  have hS (i : Fin 2) : (classList17.glue i i).S₁ = S17 i := (glueAll17_spec i i).2.1
  have he := emb17_m30199
  unfold emb17 at he
  have h0 := hc 0
  have h1 := hc 1
  rw [hS, congrFun he 0, QuadraticOrder.card_units_of_neg _ _ (by decide)] at h0
  rw [hS, congrFun he 1, QuadraticOrder.card_units_of_neg _ _ (by decide)] at h1
  change 120 * 2 = 4 * 3 * n 0 at h0
  change 120 * 2 = 4 * 1 * n 1 at h1
  rw [Fin.sum_univ_two] at hcard
  omega

/-- The algebraic rank is at least four and the analytic order is at least two. -/
theorem rung4_unconditional :
    4 ≤ Module.finrank ℤ TQ.toAffine.Point ∧
      (∀ m, (qExpansion 1 (twistChiD 17 fund_m30199 cusp17)).coeff m = (TQ.LFunction m : ℂ)) ∧
      (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 17 fund_m30199 cusp17)) 1 :=
  rung4_17m30199 (grossProp64_17_all (by decide) fund_m30199 inert17_m30199)

end TauTrack.Corners.InertTwists
