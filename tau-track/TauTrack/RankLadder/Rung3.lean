/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rule
import TauTrack.RankThree.Neg139.Instance

/-!
# Rung `3`: `37b1 ⊗ χ₋₁₃₉` through the rule

`N = 37` splits in `ℚ(√−139)` (`χ₋₁₃₉(−37) = −1`, so `π₋₁₃₉ = 1`), and the Heegner system
`heegnerQ` (`β = 3`, class number `3`) of `RankThree.Neg139.Heegner` gives the split amplitude
datum. The `L‴` certificate `Σ aₘ K₃(m x) > 0` is `RankThree.Neg139.series_pos`, and
`rank E(ℚ) ≥ 3` is `three_le_finrank_point_EQ` (STRUCTURES 1.325).

The open items of 1.325 stay hypotheses, as in `RankThree.Neg139.weakBSD_EQ_of`:

* `htors`: the Heegner trace `Σᵢ φ(τ_{Qᵢ})` on `37b1` has finite order;
* `hGZ : RankThree.GrossZagier bridge37b`: the Gross–Zagier formula for the period bridge, in the
  torsion direction (Gross–Zagier 1986, Theorem V.2.1; Yuan–Zhang–Zhang 2013);
* `hrank`: `rank E(ℚ) ≤ 3`.

Results:

* `heegnerDatum139`: the split datum.
* `ord_139`: **`ord_{s=1} L(f_b ⊗ χ₋₁₃₉, s) = 3`**, given `htors` and `hGZ`, by
  `analyticOrderAt_twist_eq_parity_add_two_mul`.
* `weakBSD_139_of_rule`: **weak BSD for `E`**, given `hrank`, `htors`, `hGZ`, by
  `weakBSD_of_amplitude` (split datum, `y_D` torsion).
* `ladder139`, `weakBSD_139_of_ladder`: the same through `LadderCertificate.ofHeegnerTwistCertificate`
  and `weakBSD_of_ladderCertificate`, which runs through `RankThree.weakBSD_of_rankThreeCertificate`.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.S52 (cusp37b)
open TauTrack.BSDLadder.EichlerShimura37b (E37bQ modularity_37b1)
open TauTrack.Bridge37b (bridge37b frickeEigen_cusp37b)
open TauTrack.RankThree (GrossZagier heegnerTrace)
open TauTrack.RankThree.Neg139

noncomputable section

namespace TauTrack.RankLadder.Rung3

/-- `f_b` (the newform of `37b1`) has root number `+1`. -/
theorem hasRootNumber_cusp37b : HasRootNumber cusp37b 37 1 :=
  hasRootNumber_one_iff.2 fun z ↦ (frickeEigen_cusp37b z).trans (by ring)

/-- `aₙ(E) = χ₋₁₃₉(n) aₙ(f_b)`. -/
theorem hcoeff_139 (n : ℕ) :
    (EQ.LFunction n : ℂ) =
      TauTrack.S75.TwistFricke.chiD fund_m139 n * (qExpansion 1 cusp37b).coeff n :=
  TauTrack.RankTwoTwist.Rule.hcoeff_of_twist (q := 139) (by norm_num) (by norm_num) fund_m139
    modularity_37b1 LFunction_EQ n

/-- `π₋₁₃₉ = 1`: `37` splits in `ℚ(√−139)`. -/
theorem parityBit_139 : parityBit fund_m139 37 = 1 :=
  parityBit_eq_of_chi_neg fund_m139 (by norm_num) (by decide) le_rfl
    (by rw [pow_one]; exact chi_m139_neg37)

/-- **The split datum at `(37, −139)`**: the period bridge of `37b1` and the Heegner system
`heegnerQ`, `β = 3`. -/
def heegnerDatum139 : HeegnerDatum fund_m139 cusp37b where
  W := E37bQ
  B := bridge37b
  hB := rfl
  β := 3
  hβ := by decide
  h := 3
  Q := heegnerQ
  hQ := isHeegnerSystem

/-- **`ord_{s=1} L(f_b ⊗ χ₋₁₃₉, s) = 3`, by the rule**, given that the Heegner trace has finite
order and `RankThree.GrossZagier bridge37b`. -/
theorem ord_139 (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace bridge37b heegnerQ = 0)
    (hGZ : GrossZagier bridge37b) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 37 fund_m139 cusp37b)) 1 = 3 := by
  have hv : Amplitude.vanishes (Sum.inr heegnerDatum139 : Amplitude fund_m139 cusp37b) := htors
  have h := analyticOrderAt_twist_eq_parity_add_two_mul (Sum.inr heegnerDatum139)
    ⟨fun _ ↦ hGZ, fun hnt ↦ absurd htors hnt⟩ hasRootNumber_cusp37b
    (coeff_one_ne_zero hcoeff_139) (by norm_num) (by decide) parityBit_139
    TauTrack.GrossZagier.GrossDefiniteFormula.L_cusp37b_one_ne_zero (coeff_twist_real hcoeff_139)
    (TauTrack.TwistFamily.abs_LFunction_le_sq EQ)
    (fun _ ↦ by rw [parityBit_139]; exact series_pos.ne')
  rw [h, parityBit_139, (Amplitude.ampBit_eq_one_iff _).2 hv]
  rfl

/-- **Weak BSD for `E = 37b1 ⊗ χ₋₁₃₉`, through the rule**, given `rank E(ℚ) ≤ 3`, the finiteness
of the order of the Heegner trace and `RankThree.GrossZagier bridge37b`. -/
theorem weakBSD_139_of_rule (hrank : Module.finrank ℤ EQ.toAffine.Point ≤ 3)
    (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace bridge37b heegnerQ = 0)
    (hGZ : GrossZagier bridge37b) : TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine := by
  have hv : Amplitude.vanishes (Sum.inr heegnerDatum139 : Amplitude fund_m139 cusp37b) := htors
  refine weakBSD_of_amplitude (Sum.inr heegnerDatum139) ⟨fun _ ↦ hGZ, fun hnt ↦ absurd htors hnt⟩
    hasRootNumber_cusp37b TauTrack.GrossZagier.GrossDefiniteFormula.L_cusp37b_one_ne_zero
    (by norm_num) (by decide) parityBit_139 hcoeff_139
    (fun _ ↦ by rw [parityBit_139]; exact series_pos) ?_
  rw [parityBit_139, (Amplitude.ampBit_eq_one_iff _).2 hv]
  exact le_antisymm hrank three_le_finrank_point_EQ

/-- **The ladder certificate of `37b1 ⊗ χ₋₁₃₉`**, rung `(1, 1)`, from the corpus's
`HeegnerTwistCertificate`. -/
def ladder139 (hrank : Module.finrank ℤ EQ.toAffine.Point ≤ 3)
    (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace bridge37b heegnerQ = 0)
    (hGZ : GrossZagier bridge37b) : LadderCertificate :=
  LadderCertificate.ofHeegnerTwistCertificate (heegnerCert hrank htors) hGZ

/-- **Weak BSD for `E = 37b1 ⊗ χ₋₁₃₉`, through the ladder certificate.** -/
theorem weakBSD_139_of_ladder (hrank : Module.finrank ℤ EQ.toAffine.Point ≤ 3)
    (htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace bridge37b heegnerQ = 0)
    (hGZ : GrossZagier bridge37b) : TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  weakBSD_of_ladderCertificate (ladder139 hrank htors hGZ)

end TauTrack.RankLadder.Rung3
