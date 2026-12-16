/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.Rule
import TauTrack.RankTwoTwist.P109m67.Series
import TauTrack.RankTwoTwist.P109m67.DescentRank
import TauTrack.GrossPrime.Q109GrossPrimeD
import TauTrack.Level109.Bridge109
import TauTrack.S56.ShaTransfer

/-!
# Weak BSD for `109a1 ⊗ χ₋₆₇`, and `Ш(E/ℚ)[2] = 0`

`E = 109a1 ⊗ χ₋₆₇ : y² + xy + y = x³ − x² − 36754x + 2725454`, of conductor
`109 · 67² = 489301`, is an instance of the rank-two rule `Rule.weakBSD_of_grossTwistCertificate`:

* `f₁₀₉ ∣₂ W₁₀₉ = −f₁₀₉` (`Level109.frickeEigen_cusp109`), so `L(f₁₀₉, s)` has root number `+1`;
* `L(f₁₀₉, 1) ≠ 0` and `L(f₁₀₉, 1) · L(f₁₀₉ ⊗ χ₋₆₇, 1) = 0` are Gross's formula (Gross 1987) at
  the discriminants `−11` and `−67` (`GrossPrime.Q109`);
* `χ₋₆₇(−109) = (25/67) = 1`, so the twist has root number `+1`;
* `aₙ(E) = χ₋₆₇(n) aₙ(f₁₀₉)` (`P109m67.Twist`, from the point counts of TauCeti and the
  modularity of `109a1`, `Level109.modularity_E109Q`);
* the `L″` series certificate `Σ aₘ K(m x) > 0` (`P109m67.Series`, after Buhler–Gross–Zagier);
* `rank E(ℚ) = 2` (`P109m67.DescentRank`, Cassels–Cremona 2-descent).

* `weakBSD_EQ`: **weak BSD for `E`**, with no hypotheses.
* `sha_torsionBy_two_EQ`: **`Ш(E/ℚ)[2] = 0`** for `E` itself, carried from the descent model
  `Y² = X³ + 201X² − 574592X + 134741824` across the change of variables
  (`S56/ShaTransfer.lean`).
-/

open ModularForm

namespace TauTrack.RankTwoTwist.P109m67

open TauTrack.GrossPrime.Q109 (fund_m67)

/-- **The rank-two certificate for `109a1 ⊗ χ₋₆₇`.** -/
noncomputable def grossCert : Rule.GrossTwistCertificate where
  N := 109
  f := TauTrack.Level109.cusp109
  hf z := (TauTrack.Level109.frickeEigen_cusp109 z).trans (by ring)
  D := -67
  hD := fund_m67
  hcop := by decide
  hχ := by
    rw [Rule.chi_neg_natCast (q := 67) (by norm_num) (by norm_num) fund_m67 109 25 (by norm_num)]
    decide
  hL := TauTrack.GrossPrime.Q109.central_values_ne_zero_109_m11.1
  hGross := TauTrack.GrossPrime.Q109.central_values_mul_eq_zero_109_m67
  E := EQ
  hcoeff := Rule.hcoeff_of_twist (q := 67) (by norm_num) (by norm_num) fund_m67
    TauTrack.Level109.modularity_E109Q LFunction_EQ
  hseries := series_pos
  hrank := Descent.finrank_point_EQ

/-- **Weak BSD for `E = 109a1 ⊗ χ₋₆₇`**: `ord_{s=1} L(E, s) = rank E(ℚ) = 2`. -/
theorem weakBSD_EQ : TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  Rule.weakBSD_of_grossTwistCertificate grossCert

/-- **`Ш(E/ℚ)[2] = 0`** for `E = 109a1 ⊗ χ₋₆₇`, transported from the descent model. -/
theorem sha_torsionBy_two_EQ : AddSubgroup.torsionBy EQ.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange Descent.varW Descent.varW_smul 2
    Descent.sha_torsionBy_two_modelW

end TauTrack.RankTwoTwist.P109m67
