/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P11m103.Curve
import TauTrack.RankTwoTwist.Tables.Table11

/-!
# `11a ⊗ χ₋103`: the coefficients

TauCeti's integral twist of `curve11a2` by `(t, n) = (1, 26)`, `t² − 4n = −103`, is carried to
`E = curveE` by the change of variables `(u, r, s, t) = (1, -34, 0, 52)` (`varT_smul`). `E` is
good outside `{11, 103}`, multiplicative at 11 and additive at 103, so `TwistRule.LFunction_twist`
gives

* `LFunction_EQ`: **`aₙ(E) = (n/103) aₙ(curve11a2)` for every `n`**;
* `LFunction_EQ_eq_vE`: with the table of `curve11a2`, **`aₙ(E) = vE[n]` for `n ≤ 420`**, where
  `vE = twistList 103 0 tbl11`.
-/

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauCeti.WorkedExamples (curve11a2 Δ_curve11a2)

namespace TauTrack.RankTwoTwist.P11m103

open TauTrack.RankTwoTwist.Rule

instance fact_prime_103 : Fact (Nat.Prime 103) := ⟨by norm_num⟩

/-- The change of variables `(u, r, s, t) = (1, -34, 0, 52)`. -/
def varT : VariableChange ℤ := ⟨1, -34, 0, 52⟩

/-- **`E` is the twist of `curve11a2` by `χ₋103`.** -/
theorem varT_smul : varT • curve11a2.quadraticTwistOf 1 26 = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2. -/
theorem frobeniusTrace_two :
    (curveE.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 103 2 *
        (curve11a2.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [Tables.trace11_two, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E) = (n/103) aₙ(curve11a2)`** for every `n`. -/
theorem LFunction_EQ (m : ℕ) :
    EQ.LFunction m = TauTrack.GrossPrime.eulerChi 103 m * (curve11a2.baseChange ℚ).LFunction m :=
  LFunction_twist (N := 11) (by norm_num) (by norm_num) (by norm_num) varT (t := 1) (n := 26)
    (by norm_num) varT_smul
    (forall_not_dvd_of_eq_one (a := 5) (by norm_num) (Or.inr (by rw [Δ_curve11a2]; norm_num)))
    (forall_not_dvd_of_eq_two (a := 5) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curveE_eq]; norm_num)))
    (by rw [Δ_curve11a2]; norm_num) (by rw [Δ_curve11a2]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [c₄_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    frobeniusTrace_two m

/-- `aₙ(E)`, `n ≤ 420`: the table of `curve11a2` twisted by `(·/103)`. -/
def vE : List ℤ := (Table.twistList 103 0 Tables.tbl11).take 421

/-- **`aₙ(E) = vE[n]` for `n ≤ 420`.** -/
theorem LFunction_EQ_eq_vE {m : ℕ} (hm : m ≤ 420) : EQ.LFunction m = vE.getD m 0 := by
  have hm' : m < 421 := by omega
  rw [LFunction_EQ, Tables.LFunction_E11Q_eq (hm.trans (by norm_num)), vE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hm', ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Table.getD_twistList, zero_add]

end TauTrack.RankTwoTwist.P11m103
