/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.Rule
import TauTrack.RankTwoTwist.P11m103.Series
import TauTrack.RankTwoTwist.P11m103.DescentRank
import TauTrack.GrossPrime.Q11GrossPrimeD
import TauTrack.ElevenFunctionalEquation.Fricke
import TauTrack.Szpiro.EichlerShimura11
import TauTrack.S56.ShaTransfer

/-!
# Weak BSD for `11a1 ⊗ χ₋₁₀₃`, and `Ш(E/ℚ)[2] = 0`

`E = 11a1 ⊗ χ₋₁₀₃ : y² + y = x³ + x² − 109626x + 25268182`, of conductor `11 · 103² = 116699`, is
an instance of the rank-two rule `Rule.weakBSD_of_grossTwistCertificate`:

* `f₁₁(−1/(11z)) = −11 z² f₁₁(z)` (`eta11_frickeGL_smul`), so `L(f₁₁, s)` has root number `+1`;
* `L(f₁₁, 1) ≠ 0` and `L(f₁₁, 1) · L(f₁₁ ⊗ χ₋₁₀₃, 1) = 0` are Gross's formula (Gross 1987) at the
  discriminants `−23` and `−103` (`GrossPrime.Q11`);
* `χ₋₁₀₃(−11) = (92/103) = 1`, so the twist has root number `+1`;
* `aₙ(E) = χ₋₁₀₃(n) aₙ(f₁₁)` (`P11m103.Twist`, from the point counts of TauCeti, and the
  Eichler–Shimura relation for `11a1`, `Szpiro.EichlerShimura.modularity_E11Q`);
* the `L″` series certificate `Σ aₘ K(m x) > 0` (`P11m103.Series`, after Buhler–Gross–Zagier);
* `rank E(ℚ) = 2` (`P11m103.DescentRank`, Cassels–Cremona 2-descent).

* `weakBSD_EQ`: **weak BSD for `E`**, with no hypotheses.
* `sha_torsionBy_two_EQ`: **`Ш(E/ℚ)[2] = 0`** for `E` itself, carried from the descent model
  `Y² = X³ + 412X² − 1697440X + 1381206928` across the change of variables (`S56/ShaTransfer.lean`).
-/

open ModularForm TauCeti.WorkedExamples

namespace TauTrack.RankTwoTwist.P11m103

open TauTrack.GrossPrime.Q11 (fund_m103)

/-- `aₙ(11a1) = aₙ(f₁₁)`: the Eichler–Shimura relation and the `q`-expansion of `η(z)²η(11z)²`. -/
theorem modularity11 (n : ℕ) :
    ((curve11a2.baseChange ℚ).LFunction n : ℂ) =
      (UpperHalfPlane.qExpansion 1 eta11Form).coeff n := by
  rw [newform11_spec]
  exact_mod_cast TauTrack.Szpiro.EichlerShimura.modularity_E11Q n

/-- **The rank-two certificate for `11a1 ⊗ χ₋₁₀₃`.** -/
noncomputable def grossCert : Rule.GrossTwistCertificate where
  N := 11
  f := eta11Form
  hf z := by
    rw [coe_eta11Form, eta11_frickeGL_smul]
    push_cast
    ring
  D := -103
  hD := fund_m103
  hcop := by decide
  hχ := by
    rw [Rule.chi_neg_natCast (q := 103) (by norm_num) (by norm_num) fund_m103 11 92 (by norm_num)]
    decide
  hL := TauTrack.GrossPrime.Q11.central_values_ne_zero_11_m23.1
  hGross := TauTrack.GrossPrime.Q11.central_values_mul_eq_zero_11_m103
  E := EQ
  hcoeff := Rule.hcoeff_of_twist (q := 103) (by norm_num) (by norm_num) fund_m103 modularity11
    LFunction_EQ
  hseries := series_pos
  hrank := Descent.finrank_point_EQ

/-- **Weak BSD for `E = 11a1 ⊗ χ₋₁₀₃`**: `ord_{s=1} L(E, s) = rank E(ℚ) = 2`. -/
theorem weakBSD_EQ : TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  Rule.weakBSD_of_grossTwistCertificate grossCert

/-- **`Ш(E/ℚ)[2] = 0`** for `E = 11a1 ⊗ χ₋₁₀₃`, transported from the descent model. -/
theorem sha_torsionBy_two_EQ : AddSubgroup.torsionBy EQ.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange Descent.varW Descent.varW_smul 2
    Descent.sha_torsionBy_two_modelW

end TauTrack.RankTwoTwist.P11m103
