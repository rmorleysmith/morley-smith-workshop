/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rule
import TauTrack.TwistFamily.Deriv17
import TauTrack.TwistFamily.Twist17
import TauTrack.GrossPrime.Q17GrossSmall

/-!
# Rung `1`: `M17 = 17a1 ⊗ χ₋₈` through the ladder certificate

`N = 17` splits in `ℚ(√−2)` (`χ₋₈(17) = 1`), so `π₋₈ = 1` and `f₁₇ ⊗ χ₋₈` has root number `−1`.
The rung-`(1, 0)` certificate is `L′(f₁₇ ⊗ χ₋₈, 1) ≠ 0` (`TwistFamily.Deriv17`, the `J`-series of
STRUCTURES 1.296), and `rank M17(ℚ) = 1` (`TwistFamily.Twist17`). `L(f₁₇, 1) ≠ 0` is Gross's
formula at `(17, −3)` (`GrossPrime.Q17`).

* `ladder17`: the ladder certificate, rung `(1, 0)`.
* `ord_twist17`: **`ord_{s=1} L(f₁₇ ⊗ χ₋₈, s) = 1`**.
* `weakBSD_M17_of_rule`: **weak BSD for `M17`** by `weakBSD_of_ladderCertificate`, which runs
  through `weakBSD_of_rankOneTwist` (the corpus's `TwistFamily.weakBSD_of_twist` is its case
  `D = −8`).
-/

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti ModularForm
open TauTrack.HeegnerBridge.Instances TauTrack.BSDLadder.Level17
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD qExpansion_twistChiD_coeff)
open TauTrack.TwistFamily (hD8 twist17 chi8_neg_17)

noncomputable section

namespace TauTrack.RankLadder.Rung1

/-- `f₁₇` has root number `+1`. -/
theorem hasRootNumber_cusp17 : HasRootNumber cusp17 17 1 :=
  hasRootNumber_one_iff.2 (TauTrack.TwistFamily.halfDiff_cusp_frickeGL_smul data17)

/-- The corpus's `twist17` is `f₁₇ ⊗ χ₋₈`. -/
theorem twistChiD_cusp17 : twistChiD 17 hD8 cusp17 = twist17 := rfl

/-- `aₙ(M17) = χ₋₈(n) aₙ(f₁₇)`. -/
theorem hcoeff_M17 (n : ℕ) :
    ((M17⁄ℚ).LFunction n : ℂ) = chiD hD8 n * (qExpansion 1 cusp17).coeff n := by
  rw [TauTrack.TwistFamily.qExpansion_twist17_coeff' n, ← twistChiD_cusp17,
    qExpansion_twistChiD_coeff]

/-- `π₋₈ = 1`: `17` splits in `ℚ(√−2)`. -/
theorem parityBit_17 : parityBit hD8 17 = 1 :=
  parityBit_eq_of_chi_neg hD8 (by norm_num) (by decide) le_rfl (by rw [pow_one]; exact chi8_neg_17)

/-- **The ladder certificate of `M17`**, rung `(1, 0)`. -/
def ladder17 : LadderCertificate where
  N := 17
  f := cusp17
  hf := hasRootNumber_cusp17
  hL := TauTrack.GrossPrime.Q17.central_values_ne_zero_17_neg_three.1
  D := -8
  hD := hD8
  hneg := by norm_num
  hcop := by decide
  E := M17⁄ℚ
  hcoeff := hcoeff_M17
  parity := 1
  hparity := le_rfl
  hχ := by rw [pow_one]; exact chi8_neg_17
  amp := 0
  hamp := zero_le_one
  cert := rungCert_one_zero.2 TauTrack.TwistFamily.Deriv17.deriv_L_twist17_ne_zero
  hrank := TauTrack.TwistFamily.finrank_point_twist17_eq_one

/-- **`ord_{s=1} L(f₁₇ ⊗ χ₋₈, s) = 1`.** -/
theorem ord_twist17 :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 17 hD8 cusp17)) 1 = 1 :=
  ladder17.ord_eq_parity_add_two_mul

/-- **Weak BSD for `M17`, through the ladder rule** (rung `1`). -/
theorem weakBSD_M17_of_rule : TauTrack.BSDBridge.FormalConjectures.WeakBSD (M17⁄ℚ).toAffine :=
  weakBSD_of_ladderCertificate ladder17

end TauTrack.RankLadder.Rung1
