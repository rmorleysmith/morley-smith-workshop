/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.Analytic
import TauTrack.GrossPrime.Q19GrossPrimeD

/-!
# `L(19a1 ⊗ χ₋₂₃, s)` vanishes to order exactly two at `s = 1`

* `L_formT_one`: **`L(f₁₉ ⊗ χ₋₂₃, 1) = 0`**, Gross's formula at `D = −23`
  (`GrossPrime.Q19.twist_central_value_eq_zero_19_m23`: the quaternionic Gross vector of the
  definite quaternion algebra ramified at `19` and `∞` is zero in the `χ₋₂₃` component;
  B. Gross, *Heights and the special values of L-series*, 1987).
* `analyticOrderAt_L_formT`: with the certificate of `Analytic.lean`, **`L(f₁₉ ⊗ χ₋₂₃, s)` has a
  zero of order exactly two at `s = 1`**.
* `analyticOrderAt_continuation_ETQ`: **every continuation of `L(E, s)` to an open set containing
  `1` vanishes there to order exactly two**, `E = 19a1 ⊗ χ₋₂₃` (`Twist.lean`).
* `weakBSD_ETQ_of_finrank_eq_two`: weak BSD for `E` from `rank E(ℚ) = 2` (the rank is
  `DescentRank.lean`; the lower bound `2 ≤ rank` is `Curve.lean`). The unconditional statement is
  `WeakBSD.weakBSD_ETQ`.
-/

open WeierstrassCurve ModularForm

namespace TauTrack.RankTwoTwist

/-- **`L(f₁₉ ⊗ χ₋₂₃, 1) = 0`** (Gross's formula). -/
theorem L_formT_one : ModularForm.L two_pos formT 1 = 0 :=
  TauTrack.GrossPrime.Q19.twist_central_value_eq_zero_19_m23

/-- **`L(f₁₉ ⊗ χ₋₂₃, s)` vanishes to order exactly two at `s = 1`.** -/
theorem analyticOrderAt_L_formT : analyticOrderAt (ModularForm.L two_pos formT) 1 = 2 :=
  analyticOrderAt_L_formT_eq_two L_formT_one

/-- **`L″(f₁₉ ⊗ χ₋₂₃, 1) > 0`.** -/
theorem deriv_deriv_L_formT_pos' : 0 < (deriv (deriv (ModularForm.L two_pos formT)) 1).re :=
  deriv_deriv_L_formT_pos L_formT_one

/-- **Every continuation of `L(E, s)` to an open set containing `1` vanishes there to order
exactly two.** -/
theorem analyticOrderAt_continuation_ETQ {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ ETQ.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = 2 := by
  have hev : F =ᶠ[nhds 1] ModularForm.L two_pos formT :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) (continuation_ETQ_eq_L hF)
  rw [analyticOrderAt_congr hev, analyticOrderAt_L_formT]

/-- Weak BSD for `E = 19a1 ⊗ χ₋₂₃` from `rank E(ℚ) = 2`. -/
theorem weakBSD_ETQ_of_finrank_eq_two (h : Module.finrank ℤ ETQ.toAffine.Point = 2) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD ETQ.toAffine :=
  TauTrack.BSDBridge.weakBSD_of_analyticOrderAt_eq_finrank ETQ exists_isContinuationOn_univ_ETQ
    fun _ _ hF h₁ ↦ by rw [analyticOrderAt_continuation_ETQ hF h₁, h]; rfl

end TauTrack.RankTwoTwist
