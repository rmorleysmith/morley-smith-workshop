/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung4.Geometric17m30199
import TauTrack.RankLadder.Rung4.Curve17m30199
import TauTrack.Corners.ShaAmplitude.TwistOdd
import TauTrack.Corners.ShaAmplitude.Minimal

/-!
# Rung `4` at `17a1 ⊗ χ₋₃₀₁₉₉`: the inequality form of the rule

Let `T = 17a1.quadraticTwistOf 1 7550` (TauCeti's twist model, `1 − 4 · 7550 = −30199`), isomorphic
over `ℤ` to the minimal model `E` of `Rung4.Curve17m30199` (`Neg30199.varT_smul`).

* `LFunction_TQ`, `coeff_twist_eq_LFunction`: **`aₙ(T) = χ₋₃₀₁₉₉(n) aₙ(17a1)`, the coefficients of
  `f₁₇ ⊗ χ₋₃₀₁₉₉`** (`Corners.ShaAmplitude.LFunction_twist_odd` with the modularity of 17a1,
  `BSDLadder.Level17.modularity17`; the trace relation at `2` is two kernel counts).
* `four_le_finrank_point_TQ`: **`rank T(ℚ) ≥ 4`**, unconditionally (four points, independent by
  functionals modulo `3`).
* `rung4_17m30199`: **the inequality form of the rung-`4` rule**: `rank T(ℚ) ≥ 4`, the `L`-series
  of `T` is that of `f₁₇ ⊗ χ₋₃₀₁₉₉`, and `ord_{s=1} L(f₁₇ ⊗ χ₋₃₀₁₉₉, s) ≥ 2` from the vanishing
  amplitude `t_D = 0` (`Neg30199.amp_m30199`). The last uses one named hypothesis, Gross's
  Proposition 6.4 for the Gross point at `D = −30199` (`hP`; B. Gross 1987, see
  `Rung4.Geometric17m30199`).

What is not here: `ord ≥ 4` (two Kolyvagin primes deeper, or a certified `L⁗`), and
`rank ≤ 4` (PARI's `ellrank` upper bound uses GRH through class groups of the `2`-division field).
-/

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti ModularForm
open TauTrack.GrossPrime (GrossProp64 grossPoint)
open TauTrack.GrossPrime.Q17 (emb17)
open TauTrack.TernarySplit.Q17 (latAll17 w17)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD qExpansion_twistChiD_coeff)
open TauTrack.BSDLadder.Level17 (curve17a1 cusp17 E17Q modularity17 not_dvd_Δ_curve17a1
  Δ_curve17a1)
open TauTrack.Corners.ShaAmplitude (chiZ LFunction_twist_odd hcoeff_twist_odd
  frobeniusTrace_two_twist not_sq_dvd_of_isFundamentalDiscr)
open TauTrack.RankTwoTwist.Rule (frobeniusTrace_map_eq_card)

namespace TauTrack.RankLadder.Rung4.Neg30199

/-- TauCeti's twist model of `17a1` by `ℚ(√−30199)`: `quadraticTwistOf 1 7550`. -/
abbrev curveT : WeierstrassCurve ℤ := curve17a1.quadraticTwistOf 1 7550

/-- The twist model over `ℚ`. -/
abbrev TQ : WeierstrassCurve ℚ := curveT.baseChange ℚ

private instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### The coefficients -/

theorem frobeniusTrace_two_twist17_zero :
    ((curve17a1.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (curve17a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

theorem frobeniusTrace_two_twist17_one :
    ((curve17a1.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(curve17a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(T) = χ₋₃₀₁₉₉(n) aₙ(17a1)` for every `n`.** -/
theorem LFunction_TQ (m : ℕ) : TQ.LFunction m = chiZ fund_m30199 m * E17Q.LFunction m :=
  LFunction_twist_odd curve17a1 fund_m30199
    (not_sq_dvd_of_isFundamentalDiscr fund_m30199 (by norm_num)) (N := 17) (by norm_num)
    (by norm_num) (t := 1) (n := 7550) (by norm_num) (fun p hp h ↦ not_dvd_Δ_curve17a1 hp h)
    (by rw [Δ_curve17a1]; norm_num) (by rw [Δ_curve17a1]; norm_num)
    (frobeniusTrace_two_twist curve17a1 fund_m30199 (by norm_num) (by norm_num)
      frobeniusTrace_two_twist17_zero frobeniusTrace_two_twist17_one) m

/-- **The coefficients of `f₁₇ ⊗ χ₋₃₀₁₉₉` are those of `T`.** -/
theorem coeff_twist_eq_LFunction (m : ℕ) :
    (qExpansion 1 (twistChiD 17 fund_m30199 cusp17)).coeff m = (TQ.LFunction m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, hcoeff_twist_odd fund_m30199 modularity17 LFunction_TQ m]

/-! ### The rank -/

theorem varT_smul_Q : (varT.map (algebraMap ℤ ℚ)) • TQ = EQ := by
  have h := map_variableChange (W := curveT) varT (algebraMap ℤ ℚ)
  rw [varT_smul] at h
  change (varT.map (algebraMap ℤ ℚ)) • curveT.map (algebraMap ℤ ℚ) = curveE.map (algebraMap ℤ ℚ)
  exact h

/-- The points of `T` and of `E` correspond under `varT`. -/
noncomputable def pointEquivT : TQ.toAffine.Point ≃+ EQ.toAffine.Point := by
  rw [← varT_smul_Q]
  exact (Affine.Point.addEquivVariableChange TQ _).symm

/-- **`rank T(ℚ) ≥ 4`.** -/
theorem four_le_finrank_point_TQ : 4 ≤ Module.finrank ℤ TQ.toAffine.Point := by
  rw [pointEquivT.toIntLinearEquiv.finrank_eq]
  exact four_le_finrank_point_EQ

/-! ### The rule -/

/-- **The inequality form of the rung-`4` rule at `17a1 ⊗ χ₋₃₀₁₉₉`**: `rank ≥ 4`, the `L`-series
of the twist is that of `f₁₇ ⊗ χ₋₃₀₁₉₉`, and `ord_{s=1} ≥ 2` from `t_D = 0`, given Gross's
Proposition 6.4 for the Gross point at `D = −30199`. -/
theorem rung4_17m30199
    (hP : GrossProp64 17 latAll17 fund_m30199 (grossPoint w17 (emb17 (-30199)))) :
    4 ≤ Module.finrank ℤ TQ.toAffine.Point ∧
      (∀ m, (qExpansion 1 (twistChiD 17 fund_m30199 cusp17)).coeff m = (TQ.LFunction m : ℂ)) ∧
      (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD 17 fund_m30199 cusp17)) 1 :=
  ⟨four_le_finrank_point_TQ, coeff_twist_eq_LFunction, two_le_ord_17_m30199 hP⟩

end TauTrack.RankLadder.Rung4.Neg30199
