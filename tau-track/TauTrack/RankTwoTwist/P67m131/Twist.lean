/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P67m131.Curve
import TauTrack.RankTwoTwist.Tables.Table67

/-!
# `67a ⊗ χ₋131`: the coefficients

TauCeti's integral twist of `curve67a1` by `(t, n) = (1, 33)`, `t² − 4n = −131`, is carried to
`E = curveE` by the change of variables `(u, r, s, t) = (1, 44, 0, 66)` (`varT_smul`). `E` is
good outside `{67, 131}`, multiplicative at 67 and additive at 131, so `TwistRule.LFunction_twist`
gives

* `LFunction_EQ`: **`aₙ(E) = (n/131) aₙ(curve67a1)` for every `n`**;
* `LFunction_EQ_eq_vE`: with the table of `curve67a1`, **`aₙ(E) = vE[n]` for `n ≤ 1700`**, where
  `vE = twistList 131 0 tbl67`.
-/

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.Level67 (curve67a1 Δ_curve67a1)

namespace TauTrack.RankTwoTwist.P67m131

open TauTrack.RankTwoTwist.Rule

instance fact_prime_131 : Fact (Nat.Prime 131) := ⟨by norm_num⟩

/-- The change of variables `(u, r, s, t) = (1, 44, 0, 66)`. -/
def varT : VariableChange ℤ := ⟨1, 44, 0, 66⟩

/-- **`E` is the twist of `curve67a1` by `χ₋131`.** -/
theorem varT_smul : varT • curve67a1.quadraticTwistOf 1 33 = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2. -/
theorem frobeniusTrace_two :
    (curveE.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 131 2 *
        (curve67a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [Tables.trace67_two, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E) = (n/131) aₙ(curve67a1)`** for every `n`. -/
theorem LFunction_EQ (m : ℕ) :
    EQ.LFunction m = TauTrack.GrossPrime.eulerChi 131 m * (curve67a1.baseChange ℚ).LFunction m :=
  LFunction_twist (N := 67) (by norm_num) (by norm_num) (by norm_num) varT (t := 1) (n := 33)
    (by norm_num) varT_smul
    (forall_not_dvd_of_eq_one (a := 1) (by norm_num) (Or.inr (by rw [Δ_curve67a1]; norm_num)))
    (forall_not_dvd_of_eq_two (a := 1) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curveE_eq]; norm_num)))
    (by rw [Δ_curve67a1]; norm_num) (by rw [Δ_curve67a1]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [c₄_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    frobeniusTrace_two m

/-- `aₙ(E)`, `n ≤ 1700`: the table of `curve67a1` twisted by `(·/131)`. -/
def vE : List ℤ := (Table.twistList 131 0 Tables.tbl67).take 1701

/-- **`aₙ(E) = vE[n]` for `n ≤ 1700`.** -/
theorem LFunction_EQ_eq_vE {m : ℕ} (hm : m ≤ 1700) : EQ.LFunction m = vE.getD m 0 := by
  have hm' : m < 1701 := by omega
  rw [LFunction_EQ, Tables.LFunction_E67Q_eq (hm.trans (by norm_num)), vE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hm', ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Table.getD_twistList, zero_add]

end TauTrack.RankTwoTwist.P67m131
