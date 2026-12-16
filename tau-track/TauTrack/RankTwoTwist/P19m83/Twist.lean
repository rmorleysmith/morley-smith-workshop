/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.P19m83.Curve
import TauTrack.RankTwoTwist.Tables.Table19

/-!
# `19a1 ⊗ χ₋₈₃`: the coefficients

TauCeti's integral twist of `19a1` by `(t, n) = (1, 21)`, `t² − 4n = −83`, is
`y² − 83y = x³ − 83x² − 62001x + 8432136`; the change of variables `x ↦ x + 28`, `y ↦ y + 42`
carries it to `E = curveE` (`varT_smul`). `E` is good outside `{19, 83}`, multiplicative at 19
and additive at 83, so `TwistRule.LFunction_twist` gives

* `LFunction_EQ`: **`aₙ(E) = (n/83) aₙ(19a1)` for every `n`**;
* `LFunction_EQ_eq_vE`: with the table of `19a1`, **`aₙ(E) = vE[n]` for `n ≤ 450`**, where
  `vE = twistList 83 0 tbl19` (the kernel recomputes the list).
-/

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.BSDLadder.Level19 (curve19a1 Δ_curve19a1)

namespace TauTrack.RankTwoTwist.P19m83

open TauTrack.RankTwoTwist.Rule

instance fact_prime_83 : Fact (Nat.Prime 83) := ⟨by norm_num⟩

/-- The change of variables `x ↦ x + 28`, `y ↦ y + 42`. -/
def varT : VariableChange ℤ := ⟨1, 28, 0, 42⟩

/-- **`E` is the twist of `19a1` by `χ₋₈₃`.** -/
theorem varT_smul : varT • curve19a1.quadraticTwistOf 1 21 = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2: both are `0`. -/
theorem frobeniusTrace_two :
    (curveE.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 83 2 *
        (curve19a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [Tables.trace19_two, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E) = (n/83) aₙ(19a1)`** for every `n`. -/
theorem LFunction_EQ (m : ℕ) :
    EQ.LFunction m = TauTrack.GrossPrime.eulerChi 83 m * (curve19a1.baseChange ℚ).LFunction m :=
  LFunction_twist (N := 19) (by norm_num) (by norm_num) (by norm_num) varT (t := 1) (n := 21)
    (by norm_num) varT_smul
    (forall_not_dvd_of_eq_one (a := 3) (by norm_num) (Or.inr (by rw [Δ_curve19a1]; norm_num)))
    (forall_not_dvd_of_eq_two (a := 3) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curveE_eq]; norm_num)))
    (by rw [Δ_curve19a1]; norm_num) (by rw [Δ_curve19a1]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [c₄_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    frobeniusTrace_two m

/-- `aₙ(E)`, `n ≤ 450`: the table of `19a1` twisted by `(·/83)`. -/
def vE : List ℤ := Table.twistList 83 0 Tables.tbl19

/-- **`aₙ(E) = vE[n]` for `n ≤ 450`.** -/
theorem LFunction_EQ_eq_vE {m : ℕ} (hm : m ≤ 450) : EQ.LFunction m = vE.getD m 0 := by
  rw [LFunction_EQ, Tables.LFunction_E19Q_eq hm, vE, Table.getD_twistList, zero_add]

end TauTrack.RankTwoTwist.P19m83
