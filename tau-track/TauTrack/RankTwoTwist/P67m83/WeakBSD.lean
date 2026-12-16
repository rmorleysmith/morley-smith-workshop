/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.Rule
import TauTrack.RankTwoTwist.P67m83.Series
import TauTrack.RankTwoTwist.P67m83.DescentRank
import TauTrack.GrossPrime.Q67GrossPrimeD
import TauTrack.Level67.Bridge67
import TauTrack.S56.ShaTransfer

/-!
# Weak BSD for `67a1 ⊗ χ₋₈₃`, and `Ш(E/ℚ)[2] = 0`

`E = 67a1 ⊗ χ₋₈₃ : y² + y = x³ + x² − 84964x + 9506756`, of conductor `67 · 83² = 461563`, is an
instance of the rank-two rule `Rule.weakBSD_of_grossTwistCertificate`:

* `f₆₇ ∣₂ W₆₇ = −f₆₇` (`Level67.slash_fricke_cusp67`), so `L(f₆₇, s)` has root number `+1`;
* `L(f₆₇, 1) ≠ 0` and `L(f₆₇, 1) · L(f₆₇ ⊗ χ₋₈₃, 1) = 0` are Gross's formula (Gross 1987) at the
  discriminants `−19` and `−83` (`GrossPrime.Q67`);
* `χ₋₈₃(−67) = (16/83) = 1`, so the twist has root number `+1`;
* `aₙ(E) = χ₋₈₃(n) aₙ(f₆₇)` (`P67m83.Twist`, from the point counts of TauCeti and the
  modularity of `67a1`, `Level67.modularity_E67Q`);
* the `L″` series certificate `Σ aₘ K(m x) > 0` (`P67m83.Series`, after Buhler–Gross–Zagier);
* `rank E(ℚ) = 2` (`P67m83.DescentRank`, Cassels–Cremona 2-descent).

* `weakBSD_EQ`: **weak BSD for `E`**, with no hypotheses.
* `sha_torsionBy_two_EQ`: **`Ш(E/ℚ)[2] = 0`** for `E` itself, carried from the descent model
  `Y² = X³ − 332X² − 1322688X + 759333136` across the change of variables (`S56/ShaTransfer.lean`).
-/

open ModularForm

namespace TauTrack.RankTwoTwist.P67m83

open TauTrack.GrossPrime.Q67 (fund_m83)

/-- **The rank-two certificate for `67a1 ⊗ χ₋₈₃`.** -/
noncomputable def grossCert : Rule.GrossTwistCertificate where
  N := 67
  f := TauTrack.Level67.cusp67
  hf z := (TauTrack.Level67.frickeEigen_cusp67 z).trans (by ring)
  D := -83
  hD := fund_m83
  hcop := by decide
  hχ := by
    rw [Rule.chi_neg_natCast (q := 83) (by norm_num) (by norm_num) fund_m83 67 16 (by norm_num)]
    decide
  hL := TauTrack.GrossPrime.Q67.central_values_ne_zero_67_m19.1
  hGross := TauTrack.GrossPrime.Q67.central_values_mul_eq_zero_67_m83
  E := EQ
  hcoeff := Rule.hcoeff_of_twist (q := 83) (by norm_num) (by norm_num) fund_m83
    TauTrack.Level67.modularity_E67Q LFunction_EQ
  hseries := series_pos
  hrank := Descent.finrank_point_EQ

/-- **Weak BSD for `E = 67a1 ⊗ χ₋₈₃`**: `ord_{s=1} L(E, s) = rank E(ℚ) = 2`. -/
theorem weakBSD_EQ : TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  Rule.weakBSD_of_grossTwistCertificate grossCert

/-- **`Ш(E/ℚ)[2] = 0`** for `E = 67a1 ⊗ χ₋₈₃`, transported from the descent model. -/
theorem sha_torsionBy_two_EQ : AddSubgroup.torsionBy EQ.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange Descent.varW Descent.varW_smul 2
    Descent.sha_torsionBy_two_modelW

end TauTrack.RankTwoTwist.P67m83
