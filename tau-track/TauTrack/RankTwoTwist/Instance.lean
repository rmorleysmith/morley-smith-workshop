/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.Rule
import TauTrack.RankTwoTwist.WeakBSD
import TauTrack.S56.ShaTransfer

/-!
# `19a1 ⊗ χ₋₂₃` as an instance of the rank-two rule; `Ш(E/ℚ)[2] = 0`

* `grossCertT`: the data of `E = 19a1 ⊗ χ₋₂₃` (`y² + y = x³ + x² − 4937x + 140415`) as a
  `Rule.GrossTwistCertificate`: `L(f₁₉, 1) ≠ 0` and `L(f₁₉, 1) · L(f₁₉ ⊗ χ₋₂₃, 1) = 0` from
  Gross's formula (`GrossPrime.Q19`), the coefficients (`Twist.lean`), the series certificate
  (`Analytic.lean`) and the rank (`DescentRank.lean`).
* `weakBSD_ETQ_of_rule`: weak BSD for `E` from the rule (the statement of `weakBSD_ETQ`).
* `sha_torsionBy_two_ETQ`: **`Ш(E/ℚ)[2] = 0`** for `E` itself, carried from the descent model
  `Y² = X³ − 92X² − 76176X + 11485648` across the change of variables (`S56/ShaTransfer.lean`).
-/

open ModularForm

namespace TauTrack.RankTwoTwist

/-- **`19a1 ⊗ χ₋₂₃` as a `GrossTwistCertificate`.** -/
noncomputable def grossCertT : Rule.GrossTwistCertificate where
  N := 19
  f := TauTrack.BSDLadder.Level19.cusp19
  hf := TauTrack.TwistFamily.halfDiff_cusp_frickeGL_smul TauTrack.BSDLadder.Level19.data19
  D := -23
  hD := fundT
  hcop := coprime_19_23
  hχ := chiT_neg_nineteen
  hL := TauTrack.GrossPrime.Q19.central_values_ne_zero_19_m7.1
  hGross := TauTrack.GrossPrime.Q19.central_values_mul_eq_zero_19_m23
  E := ETQ
  hcoeff n := (coeff_formT n).trans
    (TauTrack.GrossZagier.RankinSelbergOne.qExpansion_twistChiD_coeff 19 fundT _ n)
  hseries := seriesT_pos
  hrank := Descent.finrank_point_ETQ

/-- Weak BSD for `E = 19a1 ⊗ χ₋₂₃`, as an instance of the rank-two rule. -/
theorem weakBSD_ETQ_of_rule : TauTrack.BSDBridge.FormalConjectures.WeakBSD ETQ.toAffine :=
  Rule.weakBSD_of_grossTwistCertificate grossCertT

/-- **`Ш(E/ℚ)[2] = 0`** for `E = 19a1 ⊗ χ₋₂₃` (`y² + y = x³ + x² − 4937x + 140415`). -/
theorem sha_torsionBy_two_ETQ : AddSubgroup.torsionBy ETQ.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange Descent.varW Descent.varW_smul 2
    Descent.sha_torsionBy_two_modelW

end TauTrack.RankTwoTwist
