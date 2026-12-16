/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P109m67.Curve
import TauTrack.RankTwoTwist.Tables.Table109

/-!
# `109a ⊗ χ₋67`: the coefficients

TauCeti's integral twist of `curve109a1` by `(t, n) = (1, 17)`, `t² − 4n = −67`, is carried to
`E = curveE` by the change of variables `(u, r, s, t) = (1, -17, 0, 9)` (`varT_smul`). `E` is
good outside `{109, 67}`, multiplicative at 109 and additive at 67, so `TwistRule.LFunction_twist`
gives

* `LFunction_EQ`: **`aₙ(E) = (n/67) aₙ(curve109a1)` for every `n`**;
* `LFunction_EQ_eq_vE`: with the table of `curve109a1`, **`aₙ(E) = vE[n]` for `n ≤ 1050`**, where
  `vE = twistList 67 0 tbl109`.
-/

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.Level109 (curve109a1 Δ_curve109a1)

namespace TauTrack.RankTwoTwist.P109m67

open TauTrack.RankTwoTwist.Rule

instance fact_prime_67 : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- The change of variables `(u, r, s, t) = (1, -17, 0, 9)`. -/
def varT : VariableChange ℤ := ⟨1, -17, 0, 9⟩

/-- **`E` is the twist of `curve109a1` by `χ₋67`.** -/
theorem varT_smul : varT • curve109a1.quadraticTwistOf 1 17 = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2. -/
theorem frobeniusTrace_two :
    (curveE.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 67 2 *
        (curve109a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [Tables.trace109_two, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E) = (n/67) aₙ(curve109a1)`** for every `n`. -/
theorem LFunction_EQ (m : ℕ) :
    EQ.LFunction m = TauTrack.GrossPrime.eulerChi 67 m * (curve109a1.baseChange ℚ).LFunction m :=
  LFunction_twist (N := 109) (by norm_num) (by norm_num) (by norm_num) varT (t := 1) (n := 17)
    (by norm_num) varT_smul
    (forall_not_dvd_of_eq_one (a := 1) (by norm_num) (Or.inr (by rw [Δ_curve109a1]; norm_num)))
    (forall_not_dvd_of_eq_two (a := 1) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curveE_eq]; norm_num)))
    (by rw [Δ_curve109a1]; norm_num) (by rw [Δ_curve109a1]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [c₄_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    frobeniusTrace_two m

/-- `aₙ(E)`, `n ≤ 1050`: the table of `curve109a1` twisted by `(·/67)`. -/
def vE : List ℤ := (Table.twistList 67 0 Tables.tbl109).take 1051

/-- **`aₙ(E) = vE[n]` for `n ≤ 1050`.** -/
theorem LFunction_EQ_eq_vE {m : ℕ} (hm : m ≤ 1050) : EQ.LFunction m = vE.getD m 0 := by
  have hm' : m < 1051 := by omega
  rw [LFunction_EQ, Tables.LFunction_E109Q_eq (hm.trans (by norm_num)), vE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hm', ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Table.getD_twistList, zero_add]

end TauTrack.RankTwoTwist.P109m67
