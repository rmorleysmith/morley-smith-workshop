/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankThree.Neg139.Curve
import TauTrack.RankThree.Neg139.Table37b
import TauTrack.RankTwoTwist.TwistRule

/-!
# `37b1 ⊗ χ₋₁₃₉`: the coefficients

TauCeti's integral twist of `curve37b1` by `(t, n) = (1, 35)`, `t² − 4n = −139`, is carried to
`E = curveE` by the change of variables `(u, r, s, t) = (1, 46, 0, 70)` (`varT_smul`). `E` is
good outside `{37, 139}`, multiplicative at 37 and additive at 139, so `TwistRule.LFunction_twist`
gives

* `LFunction_EQ`: **`aₙ(E) = (n/139) aₙ(curve37b1)` for every `n`**;
* `LFunction_EQ_eq_vE`: with the table of `curve37b1`, **`aₙ(E) = vE[n]` for `n ≤ 900`**, where
  `vE = twistList 139 0 tbl37b`.

The template is `RankTwoTwist/P109m67/Twist.lean`.
-/

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.BSDLadder.EichlerShimura37b (curve37b1 Δ_curve37b1)

namespace TauTrack.RankThree.Neg139

open TauTrack.RankTwoTwist TauTrack.RankTwoTwist.Rule

instance fact_prime_139 : Fact (Nat.Prime 139) := ⟨by norm_num⟩

/-- The change of variables `(u, r, s, t) = (1, 46, 0, 70)`. -/
def varT : VariableChange ℤ := ⟨1, 46, 0, 70⟩

/-- **`E` is the twist of `curve37b1` by `χ₋₁₃₉`.** -/
theorem varT_smul : varT • curve37b1.quadraticTwistOf 1 35 = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2. -/
theorem frobeniusTrace_two :
    (curveE.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 139 2 *
        (curve37b1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [trace37b_two, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E) = (n/139) aₙ(curve37b1)`** for every `n`. -/
theorem LFunction_EQ (m : ℕ) :
    EQ.LFunction m = TauTrack.GrossPrime.eulerChi 139 m * (curve37b1.baseChange ℚ).LFunction m :=
  LFunction_twist (N := 37) (by norm_num) (by norm_num) (by norm_num) varT (t := 1) (n := 35)
    (by norm_num) varT_smul
    (forall_not_dvd_of_eq_one (a := 3) (by norm_num) (Or.inl (by rw [Δ_curve37b1]; norm_num)))
    (forall_not_dvd_of_eq_two (a := 3) (b := 6) (by norm_num) (by norm_num)
      (Or.inl (by rw [Δ_curveE_eq]; norm_num)))
    (by rw [Δ_curve37b1]; norm_num) (by rw [Δ_curve37b1]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [c₄_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    frobeniusTrace_two m

/-- `aₙ(E)`, `n ≤ 900`: the table of `curve37b1` twisted by `(·/139)`. -/
def vE : List ℤ := (Table.twistList 139 0 tbl37b).take 901

/-- **`aₙ(E) = vE[n]` for `n ≤ 900`.** -/
theorem LFunction_EQ_eq_vE {m : ℕ} (hm : m ≤ 900) : EQ.LFunction m = vE.getD m 0 := by
  have hm' : m < 901 := by omega
  rw [LFunction_EQ, LFunction_E37bQ_eq (hm.trans (by norm_num)), vE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hm', ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Table.getD_twistList, zero_add]

end TauTrack.RankThree.Neg139
