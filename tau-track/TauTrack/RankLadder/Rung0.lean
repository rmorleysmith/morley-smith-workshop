/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rule
import TauTrack.Corners.Twists.WeakBSD99
import TauTrack.ElevenFunctionalEquation.Fricke

/-!
# Rung `0`: `E₉₉ = 11a3 ⊗ χ₋₃` through the rule

`N = 11` is inert in `ℚ(√−3)` (`11 ≡ 2 mod 3`), so `π₋₃ = 0`. Gross's formula at the corner `ρ`
(`Corners.Twists.Q11.corner_formula_rho_11`) has amplitude `Σ ψᵢ eᵢ(−3) = 2ψ₁ = −2 ≠ 0`, so the rule
gives `ord_{s=1} L(f₁₁ ⊗ χ₋₃, s) = 0 + 2·0 = 0`, and with `rank E₉₉(ℚ) = 0`
(`Corners.Twists.Descent99`) weak BSD for `E₉₉` (STRUCTURES 1.332).

* `hasRootNumber_eta11`: `f₁₁(−1/(11z)) = −11 z² f₁₁(z)`.
* `grossDatum99`: Gross's formula at `(11, −3)` with `t = 2ψ₁ = −2`.
* `ord_twist99`: **`ord_{s=1} L(f₁₁ ⊗ χ₋₃, s) = 0`**, by `analyticOrderAt_twist_eq_parity_add_two_mul`.
* `ladder99`, `weakBSD_E99_of_rule`: **weak BSD for `E₉₉`** by `weakBSD_of_amplitude`, which runs
  through `Corners.Twists.weakBSD_of_analyticRankZeroTwist`.
-/

open ModularForm TauCeti
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.Corners.Twists (Corner)
open TauTrack.Corners.Twists.Twist99 (E99 hcoeff_curve99)
open TauTrack.TernarySplit.Q11 TauTrack.GrossPrime.Q11

noncomputable section

namespace TauTrack.RankLadder.Rung0

/-- `f₁₁` has root number `+1`. -/
theorem hasRootNumber_eta11 : HasRootNumber TauTrack.eta11Form 11 1 :=
  hasRootNumber_one_iff.2 fun z ↦ by
    rw [TauTrack.coe_eta11Form, TauTrack.eta11_frickeGL_smul]
    push_cast
    ring

/-- `π₋₃ = 0`: `11` is inert in `ℚ(√−3)`. -/
theorem parityBit_99 : parityBit Corner.rho.fund 11 = 0 :=
  parityBit_eq_zero_of_chiD (Corner.chiD_of_inert Corner.rho (N := 11) (by decide))

/-- **Gross's formula at `(11, −3)`**, amplitude `t = Σ ψᵢ eᵢ(−3) = 2ψ₁`
(`Corners.Twists.Q11.corner_formula_rho_11`). -/
def grossDatum99 : GrossInertDatum Corner.rho.fund TauTrack.eta11Form where
  t := 2 * (psi11_0 1 : ℚ)
  q := TauTrack.GrossPrime.wpair thetaData11.w (fun j ↦ (psi11_0 j : ℚ)) (fun j ↦ (psi11_0 j : ℚ))
  hq := TauTrack.GrossPrime.wpair_self_ne_zero thetaData11.w_pos (i₀ := 1) (by
    rw [TauTrack.Corners.Twists.Q11.psi_corner_rho_11]
    norm_num)
  formula := by
    rw [TauTrack.Corners.Twists.Q11.corner_formula_rho_11]
    push_cast
    ring

/-- The amplitude `t = −2` does not vanish. -/
theorem grossDatum99_t : grossDatum99.t ≠ 0 := by
  simp only [grossDatum99, TauTrack.Corners.Twists.Q11.psi_corner_rho_11]
  norm_num

theorem grossDatum99_not_vanishes :
    ¬ Amplitude.vanishes (Sum.inl grossDatum99 : Amplitude Corner.rho.fund TauTrack.eta11Form) :=
  grossDatum99_t

/-- **`ord_{s=1} L(f₁₁ ⊗ χ₋₃, s) = 0`, by the rule.** -/
theorem ord_twist99 :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 11 Corner.rho.fund TauTrack.eta11Form)) 1 =
      0 := by
  have hv : ¬ Amplitude.vanishes (Sum.inl grossDatum99 : Amplitude Corner.rho.fund _) :=
    grossDatum99_t
  have h := analyticOrderAt_twist_eq_parity_add_two_mul (Sum.inl grossDatum99) trivial
    hasRootNumber_eta11 (coeff_one_ne_zero hcoeff_curve99) (Corner.D_neg _) (by decide)
    parityBit_99 TauTrack.Corners.Twists.Q11.central_values_ne_zero_rho_11.1
    (coeff_twist_real hcoeff_curve99) (TauTrack.TwistFamily.abs_LFunction_le_sq E99)
    (fun h ↦ absurd h hv)
  rw [h, parityBit_99, (Amplitude.ampBit_eq_zero_iff _).2 hv]
  rfl

/-- **The ladder certificate of `E₉₉`**, rung `(0, 0)`. -/
def ladder99 : LadderCertificate :=
  LadderCertificate.ofAmplitude (Sum.inl grossDatum99) trivial hasRootNumber_eta11
    TauTrack.Corners.Twists.Q11.central_values_ne_zero_rho_11.1 (Corner.D_neg _) (by decide)
    parityBit_99 hcoeff_curve99
    (fun h ↦ absurd h grossDatum99_not_vanishes)
    (by
      rw [parityBit_99, (Amplitude.ampBit_eq_zero_iff _).2 grossDatum99_not_vanishes]
      exact TauTrack.Corners.Twists.Descent99.finrank_point_E99)

theorem ladder99_E : ladder99.E = E99 := rfl

/-- **Weak BSD for `E₉₉`, through the rule** (rung `0`). -/
theorem weakBSD_E99_of_rule : TauTrack.BSDBridge.FormalConjectures.WeakBSD E99.toAffine :=
  weakBSD_of_ladderCertificate ladder99

end TauTrack.RankLadder.Rung0
