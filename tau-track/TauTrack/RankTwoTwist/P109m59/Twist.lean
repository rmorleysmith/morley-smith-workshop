/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P109m59.Curve
import TauTrack.RankTwoTwist.Tables.Table109

/-!
# `109a ⊗ χ₋59`: the coefficients

TauCeti's integral twist of `curve109a1` by `(t, n) = (1, 15)`, `t² − 4n = −59`, is carried to
`E = curveE` by the change of variables `(u, r, s, t) = (1, -15, 0, 8)` (`varT_smul`). `E` is
good outside `{109, 59}`, multiplicative at 109 and additive at 59, so `TwistRule.LFunction_twist`
gives

* `LFunction_EQ`: **`aₙ(E) = (n/59) aₙ(curve109a1)` for every `n`**;
* `LFunction_EQ_eq_vE`: with the table of `curve109a1`, **`aₙ(E) = vE[n]` for `n ≤ 820`**, where
  `vE = twistList 59 0 tbl109`.
-/

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.Level109 (curve109a1 Δ_curve109a1)

namespace TauTrack.RankTwoTwist.P109m59

open TauTrack.RankTwoTwist.Rule

instance fact_prime_59 : Fact (Nat.Prime 59) := ⟨by norm_num⟩

/-- The change of variables `(u, r, s, t) = (1, -15, 0, 8)`. -/
def varT : VariableChange ℤ := ⟨1, -15, 0, 8⟩

/-- **`E` is the twist of `curve109a1` by `χ₋59`.** -/
theorem varT_smul : varT • curve109a1.quadraticTwistOf 1 15 = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2. -/
theorem frobeniusTrace_two :
    (curveE.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 59 2 *
        (curve109a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [Tables.trace109_two, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E) = (n/59) aₙ(curve109a1)`** for every `n`. -/
theorem LFunction_EQ (m : ℕ) :
    EQ.LFunction m = TauTrack.GrossPrime.eulerChi 59 m * (curve109a1.baseChange ℚ).LFunction m :=
  LFunction_twist (N := 109) (by norm_num) (by norm_num) (by norm_num) varT (t := 1) (n := 15)
    (by norm_num) varT_smul
    (forall_not_dvd_of_eq_one (a := 1) (by norm_num) (Or.inr (by rw [Δ_curve109a1]; norm_num)))
    (forall_not_dvd_of_eq_two (a := 1) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curveE_eq]; norm_num)))
    (by rw [Δ_curve109a1]; norm_num) (by rw [Δ_curve109a1]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [c₄_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    frobeniusTrace_two m

/-- `aₙ(E)`, `n ≤ 820`: the table of `curve109a1` twisted by `(·/59)`. -/
def vE : List ℤ := (Table.twistList 59 0 Tables.tbl109).take 821

/-- **`aₙ(E) = vE[n]` for `n ≤ 820`.** -/
theorem LFunction_EQ_eq_vE {m : ℕ} (hm : m ≤ 820) : EQ.LFunction m = vE.getD m 0 := by
  have hm' : m < 821 := by omega
  rw [LFunction_EQ, Tables.LFunction_E109Q_eq (hm.trans (by norm_num)), vE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hm', ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Table.getD_twistList, zero_add]

end TauTrack.RankTwoTwist.P109m59
