/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rule
import TauTrack.RankTwoTwist.Instance
import TauTrack.RankTwoTwist.P11m47.WeakBSD
import TauTrack.RankTwoTwist.P11m103.WeakBSD
import TauTrack.RankTwoTwist.P19m83.WeakBSD
import TauTrack.RankTwoTwist.P109m59.WeakBSD
import TauTrack.RankTwoTwist.P67m83.WeakBSD
import TauTrack.RankTwoTwist.P109m67.WeakBSD
import TauTrack.RankTwoTwist.P67m131.WeakBSD

/-!
# Rung `2`: the eight rank-two twists through the rule

For the eight pairs `(N, D)` of STRUCTURES 1.322, `(19, −23)`, `(11, −47)`, `(11, −103)`,
`(19, −83)`, `(109, −59)`, `(67, −83)`, `(109, −67)`, `(67, −131)`, the prime `N` is inert in
`ℚ(√D)` (`π_D = 0`) and Gross's formula at `(N, D)` has amplitude `Σ ψᵢ eᵢ(D) = 0`
(`GrossPrime.Q11`, `Q19`, `Q67`, `Q109`). The rule gives `ord_{s=1} L(f ⊗ χ_D, s) = 0 + 2·1 = 2`
with the `L″` certificate `Σ aₘ K₂(m x) > 0` and `rank E(ℚ) = 2` of the corpus's
`GrossTwistCertificate`s.

For each pair:

* `grossDatum_N_mD`: Gross's formula at `(N, D)` with amplitude `0`;
* `ladder_N_mD`, `ord_N_mD`: the ladder certificate, rung `(0, 1)`, and
  **`ord_{s=1} L(f ⊗ χ_D, s) = 2`**;
* `weakBSD_N_mD_of_rule`: **weak BSD for `f ⊗ χ_D`** by `weakBSD_of_amplitude` (inert datum,
  `t_D = 0`), which runs through `RankTwoTwist.Rule.weakBSD_of_grossTwistCertificate`.
-/

open ModularForm

noncomputable section

namespace TauTrack.RankLadder.Rung2

/-! ### `(19, −23)` -/

/-- **Gross's formula at `(19, −23)`**, amplitude `Σ ψᵢ eᵢ(−23) = 0`, `⟨ψ, ψ⟩ = 3`
(`GrossPrime.Q19.gross_formula_19_m23`). -/
def grossDatum_19_m23 : GrossInertDatum TauTrack.RankTwoTwist.grossCertT.hD TauTrack.RankTwoTwist.grossCertT.f where
  t := 0
  q := 3
  hq := by norm_num
  formula := TauTrack.GrossPrime.Q19.gross_formula_19_m23

/-- The ladder certificate of `E = f_{19} ⊗ χ₋23`, rung `(0, 1)`. -/
def ladder_19_m23 : LadderCertificate :=
  LadderCertificate.ofGrossTwistCertificate TauTrack.RankTwoTwist.grossCertT (show (-23 : ℤ) < 0 by norm_num)

/-- **`ord_{s=1} L(f_{19} ⊗ χ₋23, s) = 2`.** -/
theorem ord_19_m23 : analyticOrderAt (ModularForm.L two_pos ladder_19_m23.F) 1 = 2 :=
  ladder_19_m23.ord_eq_parity_add_two_mul

/-- **Weak BSD for `f_{19} ⊗ χ₋23`, through the rule**: inert, `t = 0`. -/
theorem weakBSD_19_m23_of_rule :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD TauTrack.RankTwoTwist.ETQ.toAffine :=
  weakBSD_of_grossTwistCertificate_of_grossDatum TauTrack.RankTwoTwist.grossCertT (show (-23 : ℤ) < 0 by norm_num)
    grossDatum_19_m23 rfl

/-! ### `(11, −47)` -/

/-- **Gross's formula at `(11, −47)`**, amplitude `Σ ψᵢ eᵢ(−47) = 0`, `⟨ψ, ψ⟩ = 5`
(`GrossPrime.Q11.gross_formula_11_m47`). -/
def grossDatum_11_m47 : GrossInertDatum TauTrack.RankTwoTwist.P11m47.grossCert.hD TauTrack.RankTwoTwist.P11m47.grossCert.f where
  t := 0
  q := 5
  hq := by norm_num
  formula := TauTrack.GrossPrime.Q11.gross_formula_11_m47

/-- The ladder certificate of `E = f_{11} ⊗ χ₋47`, rung `(0, 1)`. -/
def ladder_11_m47 : LadderCertificate :=
  LadderCertificate.ofGrossTwistCertificate TauTrack.RankTwoTwist.P11m47.grossCert (show (-47 : ℤ) < 0 by norm_num)

/-- **`ord_{s=1} L(f_{11} ⊗ χ₋47, s) = 2`.** -/
theorem ord_11_m47 : analyticOrderAt (ModularForm.L two_pos ladder_11_m47.F) 1 = 2 :=
  ladder_11_m47.ord_eq_parity_add_two_mul

/-- **Weak BSD for `f_{11} ⊗ χ₋47`, through the rule**: inert, `t = 0`. -/
theorem weakBSD_11_m47_of_rule :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD TauTrack.RankTwoTwist.P11m47.EQ.toAffine :=
  weakBSD_of_grossTwistCertificate_of_grossDatum TauTrack.RankTwoTwist.P11m47.grossCert (show (-47 : ℤ) < 0 by norm_num)
    grossDatum_11_m47 rfl

/-! ### `(11, −103)` -/

/-- **Gross's formula at `(11, −103)`**, amplitude `Σ ψᵢ eᵢ(−103) = 0`, `⟨ψ, ψ⟩ = 5`
(`GrossPrime.Q11.gross_formula_11_m103`). -/
def grossDatum_11_m103 : GrossInertDatum TauTrack.RankTwoTwist.P11m103.grossCert.hD TauTrack.RankTwoTwist.P11m103.grossCert.f where
  t := 0
  q := 5
  hq := by norm_num
  formula := TauTrack.GrossPrime.Q11.gross_formula_11_m103

/-- The ladder certificate of `E = f_{11} ⊗ χ₋103`, rung `(0, 1)`. -/
def ladder_11_m103 : LadderCertificate :=
  LadderCertificate.ofGrossTwistCertificate TauTrack.RankTwoTwist.P11m103.grossCert (show (-103 : ℤ) < 0 by norm_num)

/-- **`ord_{s=1} L(f_{11} ⊗ χ₋103, s) = 2`.** -/
theorem ord_11_m103 : analyticOrderAt (ModularForm.L two_pos ladder_11_m103.F) 1 = 2 :=
  ladder_11_m103.ord_eq_parity_add_two_mul

/-- **Weak BSD for `f_{11} ⊗ χ₋103`, through the rule**: inert, `t = 0`. -/
theorem weakBSD_11_m103_of_rule :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD TauTrack.RankTwoTwist.P11m103.EQ.toAffine :=
  weakBSD_of_grossTwistCertificate_of_grossDatum TauTrack.RankTwoTwist.P11m103.grossCert (show (-103 : ℤ) < 0 by norm_num)
    grossDatum_11_m103 rfl

/-! ### `(19, −83)` -/

/-- **Gross's formula at `(19, −83)`**, amplitude `Σ ψᵢ eᵢ(−83) = 0`, `⟨ψ, ψ⟩ = 3`
(`GrossPrime.Q19.gross_formula_19_m83`). -/
def grossDatum_19_m83 : GrossInertDatum TauTrack.RankTwoTwist.P19m83.grossCert.hD TauTrack.RankTwoTwist.P19m83.grossCert.f where
  t := 0
  q := 3
  hq := by norm_num
  formula := TauTrack.GrossPrime.Q19.gross_formula_19_m83

/-- The ladder certificate of `E = f_{19} ⊗ χ₋83`, rung `(0, 1)`. -/
def ladder_19_m83 : LadderCertificate :=
  LadderCertificate.ofGrossTwistCertificate TauTrack.RankTwoTwist.P19m83.grossCert (show (-83 : ℤ) < 0 by norm_num)

/-- **`ord_{s=1} L(f_{19} ⊗ χ₋83, s) = 2`.** -/
theorem ord_19_m83 : analyticOrderAt (ModularForm.L two_pos ladder_19_m83.F) 1 = 2 :=
  ladder_19_m83.ord_eq_parity_add_two_mul

/-- **Weak BSD for `f_{19} ⊗ χ₋83`, through the rule**: inert, `t = 0`. -/
theorem weakBSD_19_m83_of_rule :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD TauTrack.RankTwoTwist.P19m83.EQ.toAffine :=
  weakBSD_of_grossTwistCertificate_of_grossDatum TauTrack.RankTwoTwist.P19m83.grossCert (show (-83 : ℤ) < 0 by norm_num)
    grossDatum_19_m83 rfl

/-! ### `(109, −59)` -/

/-- **Gross's formula at `(109, −59)`**, amplitude `Σ ψᵢ eᵢ(−59) = 0`, `⟨ψ, ψ⟩ = 4`
(`GrossPrime.Q109.gross_formula_109_m59`). -/
def grossDatum_109_m59 : GrossInertDatum TauTrack.RankTwoTwist.P109m59.grossCert.hD TauTrack.RankTwoTwist.P109m59.grossCert.f where
  t := 0
  q := 4
  hq := by norm_num
  formula := TauTrack.GrossPrime.Q109.gross_formula_109_m59

/-- The ladder certificate of `E = f_{109} ⊗ χ₋59`, rung `(0, 1)`. -/
def ladder_109_m59 : LadderCertificate :=
  LadderCertificate.ofGrossTwistCertificate TauTrack.RankTwoTwist.P109m59.grossCert (show (-59 : ℤ) < 0 by norm_num)

/-- **`ord_{s=1} L(f_{109} ⊗ χ₋59, s) = 2`.** -/
theorem ord_109_m59 : analyticOrderAt (ModularForm.L two_pos ladder_109_m59.F) 1 = 2 :=
  ladder_109_m59.ord_eq_parity_add_two_mul

/-- **Weak BSD for `f_{109} ⊗ χ₋59`, through the rule**: inert, `t = 0`. -/
theorem weakBSD_109_m59_of_rule :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD TauTrack.RankTwoTwist.P109m59.EQ.toAffine :=
  weakBSD_of_grossTwistCertificate_of_grossDatum TauTrack.RankTwoTwist.P109m59.grossCert (show (-59 : ℤ) < 0 by norm_num)
    grossDatum_109_m59 rfl

/-! ### `(67, −83)` -/

/-- **Gross's formula at `(67, −83)`**, amplitude `Σ ψᵢ eᵢ(−83) = 0`, `⟨ψ, ψ⟩ = 5`
(`GrossPrime.Q67.gross_formula_67_m83`). -/
def grossDatum_67_m83 : GrossInertDatum TauTrack.RankTwoTwist.P67m83.grossCert.hD TauTrack.RankTwoTwist.P67m83.grossCert.f where
  t := 0
  q := 5
  hq := by norm_num
  formula := TauTrack.GrossPrime.Q67.gross_formula_67_m83

/-- The ladder certificate of `E = f_{67} ⊗ χ₋83`, rung `(0, 1)`. -/
def ladder_67_m83 : LadderCertificate :=
  LadderCertificate.ofGrossTwistCertificate TauTrack.RankTwoTwist.P67m83.grossCert (show (-83 : ℤ) < 0 by norm_num)

/-- **`ord_{s=1} L(f_{67} ⊗ χ₋83, s) = 2`.** -/
theorem ord_67_m83 : analyticOrderAt (ModularForm.L two_pos ladder_67_m83.F) 1 = 2 :=
  ladder_67_m83.ord_eq_parity_add_two_mul

/-- **Weak BSD for `f_{67} ⊗ χ₋83`, through the rule**: inert, `t = 0`. -/
theorem weakBSD_67_m83_of_rule :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD TauTrack.RankTwoTwist.P67m83.EQ.toAffine :=
  weakBSD_of_grossTwistCertificate_of_grossDatum TauTrack.RankTwoTwist.P67m83.grossCert (show (-83 : ℤ) < 0 by norm_num)
    grossDatum_67_m83 rfl

/-! ### `(109, −67)` -/

/-- **Gross's formula at `(109, −67)`**, amplitude `Σ ψᵢ eᵢ(−67) = 0`, `⟨ψ, ψ⟩ = 4`
(`GrossPrime.Q109.gross_formula_109_m67`). -/
def grossDatum_109_m67 : GrossInertDatum TauTrack.RankTwoTwist.P109m67.grossCert.hD TauTrack.RankTwoTwist.P109m67.grossCert.f where
  t := 0
  q := 4
  hq := by norm_num
  formula := TauTrack.GrossPrime.Q109.gross_formula_109_m67

/-- The ladder certificate of `E = f_{109} ⊗ χ₋67`, rung `(0, 1)`. -/
def ladder_109_m67 : LadderCertificate :=
  LadderCertificate.ofGrossTwistCertificate TauTrack.RankTwoTwist.P109m67.grossCert (show (-67 : ℤ) < 0 by norm_num)

/-- **`ord_{s=1} L(f_{109} ⊗ χ₋67, s) = 2`.** -/
theorem ord_109_m67 : analyticOrderAt (ModularForm.L two_pos ladder_109_m67.F) 1 = 2 :=
  ladder_109_m67.ord_eq_parity_add_two_mul

/-- **Weak BSD for `f_{109} ⊗ χ₋67`, through the rule**: inert, `t = 0`. -/
theorem weakBSD_109_m67_of_rule :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD TauTrack.RankTwoTwist.P109m67.EQ.toAffine :=
  weakBSD_of_grossTwistCertificate_of_grossDatum TauTrack.RankTwoTwist.P109m67.grossCert (show (-67 : ℤ) < 0 by norm_num)
    grossDatum_109_m67 rfl

/-! ### `(67, −131)` -/

/-- **Gross's formula at `(67, −131)`**, amplitude `Σ ψᵢ eᵢ(−131) = 0`, `⟨ψ, ψ⟩ = 5`
(`GrossPrime.Q67.gross_formula_67_m131`). -/
def grossDatum_67_m131 : GrossInertDatum TauTrack.RankTwoTwist.P67m131.grossCert.hD TauTrack.RankTwoTwist.P67m131.grossCert.f where
  t := 0
  q := 5
  hq := by norm_num
  formula := TauTrack.GrossPrime.Q67.gross_formula_67_m131

/-- The ladder certificate of `E = f_{67} ⊗ χ₋131`, rung `(0, 1)`. -/
def ladder_67_m131 : LadderCertificate :=
  LadderCertificate.ofGrossTwistCertificate TauTrack.RankTwoTwist.P67m131.grossCert (show (-131 : ℤ) < 0 by norm_num)

/-- **`ord_{s=1} L(f_{67} ⊗ χ₋131, s) = 2`.** -/
theorem ord_67_m131 : analyticOrderAt (ModularForm.L two_pos ladder_67_m131.F) 1 = 2 :=
  ladder_67_m131.ord_eq_parity_add_two_mul

/-- **Weak BSD for `f_{67} ⊗ χ₋131`, through the rule**: inert, `t = 0`. -/
theorem weakBSD_67_m131_of_rule :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD TauTrack.RankTwoTwist.P67m131.EQ.toAffine :=
  weakBSD_of_grossTwistCertificate_of_grossDatum TauTrack.RankTwoTwist.P67m131.grossCert (show (-131 : ℤ) < 0 by norm_num)
    grossDatum_67_m131 rfl

end TauTrack.RankLadder.Rung2
