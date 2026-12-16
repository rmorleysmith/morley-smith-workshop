/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.Rule
import TauTrack.RankTwoTwist.P19m83.Series
import TauTrack.RankTwoTwist.P19m83.DescentRank
import TauTrack.GrossPrime.Q19GrossPrimeD
import TauTrack.S56.ShaTransfer

/-!
# Weak BSD for `19a1 ⊗ χ₋₈₃`, and `Ш(E/ℚ)[2] = 0`

`E = 19a1 ⊗ χ₋₈₃ : y² + y = x³ + x² − 64297x + 6654710`, of conductor `19 · 83² = 130891`, is an
instance of the rank-two rule `Rule.weakBSD_of_grossTwistCertificate`:

* `L(f₁₉, 1) ≠ 0` and `L(f₁₉, 1) · L(f₁₉ ⊗ χ₋₈₃, 1) = 0` are Gross's formula (Gross 1987) at the
  discriminants `−7` and `−83` (`GrossPrime.Q19`);
* `χ₋₈₃(−19) = (64/83) = 1`, so the twist has root number `+1`;
* `aₙ(E) = χ₋₈₃(n) aₙ(f₁₉)` (`P19m83.Twist`, from the point counts of TauCeti);
* the `L″` series certificate `Σ aₘ K(m x) > 0` (`P19m83.Series`, after Buhler–Gross–Zagier);
* `rank E(ℚ) = 2` (`P19m83.DescentRank`, Cassels–Cremona 2-descent).

* `weakBSD_EQ`: **weak BSD for `E`**, with no hypotheses.
* `sha_torsionBy_two_EQ`: **`Ш(E/ℚ)[2] = 0`** for `E` itself, carried from the descent model
  `Y² = X³ − 332X² − 992016X + 539766928` across the change of variables (`S56/ShaTransfer.lean`).
-/

open ModularForm

namespace TauTrack.RankTwoTwist.P19m83

open TauTrack.GrossPrime.Q19 (fund_m83)

/-- `E` is elliptic over every commutative `ℚ`-algebra (`Δ = −19³ · 83⁶`). -/
instance instIsEllipticBaseChangeCurveE {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveE.baseChange R).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ,
    Δ_curveE, map_neg, map_ofNat, ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-2242484020937971 : ℚ) (by norm_num)).map _

/-- **`19a1 ⊗ χ₋₈₃` as a `GrossTwistCertificate`.** -/
noncomputable def grossCert : Rule.GrossTwistCertificate where
  N := 19
  f := TauTrack.BSDLadder.Level19.cusp19
  hf := TauTrack.TwistFamily.halfDiff_cusp_frickeGL_smul TauTrack.BSDLadder.Level19.data19
  D := -83
  hD := fund_m83
  hcop := by decide
  hχ := by
    rw [Rule.chi_neg_natCast (q := 83) (by norm_num) (by norm_num) fund_m83 19 64 (by norm_num)]
    decide
  hL := TauTrack.GrossPrime.Q19.central_values_ne_zero_19_m7.1
  hGross := TauTrack.GrossPrime.Q19.central_values_mul_eq_zero_19_m83
  E := EQ
  hcoeff := Rule.hcoeff_of_twist (q := 83) (by norm_num) (by norm_num) fund_m83
    TauTrack.BSDLadder.Level19.modularity19 LFunction_EQ
  hseries := series_pos
  hrank := Descent.finrank_point_EQ

/-- **Weak BSD for `E = 19a1 ⊗ χ₋₈₃`** (`y² + y = x³ + x² − 64297x + 6654710`):
`ord_{s=1} L(E, s) = rank E(ℚ) = 2`. -/
theorem weakBSD_EQ : TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  Rule.weakBSD_of_grossTwistCertificate grossCert

/-- **`Ш(E/ℚ)[2] = 0`** for `E = 19a1 ⊗ χ₋₈₃`. -/
theorem sha_torsionBy_two_EQ : AddSubgroup.torsionBy EQ.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange Descent.varW Descent.varW_smul 2
    Descent.sha_torsionBy_two_modelW

end TauTrack.RankTwoTwist.P19m83
