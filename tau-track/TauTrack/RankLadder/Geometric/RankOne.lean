/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung1
import TauTrack.RankLadder.Geometric.Level17
import TauTrack.RankLadder.Geometric.Level19
import TauTrack.TwistFamily.Deriv19
import TauTrack.TwistFamily.Twist19
import TauTrack.GrossPrime.Q19GrossSmall

/-!
# Rung `1` across the corpus: the rank-one twists, and where their CM points live

The corpus has two rank-one quadratic twists with both an `L′ ≠ 0` certificate and the rank
(searched in `TwistFamily/`, the `Deriv*` files and every `finrank … = 1` of `TauTrack`; the
search is recorded in `docs/RANK-LADDER-LEAN-2.md`):

| curve | `(N, D)` | `L′(f ⊗ χ_D, 1) ≠ 0` | `rank = 1` |
|-------|----------|-----------------------|------------|
| `M17 = 17a1 ⊗ χ₋₈` | `(17, −8)` | `TwistFamily.Deriv17.deriv_L_twist17_ne_zero` | `TwistFamily.finrank_point_twist17_eq_one` |
| `M19 = 19a1 ⊗ χ₋₈` | `(19, −8)` | `TwistFamily.Deriv19.deriv_L_twist19_ne_zero` | `TwistFamily.finrank_point_twist19_eq_one` |

* `weakBSD_M17_of_rankOneTwist`, `weakBSD_M19_of_rankOneTwist`: **weak BSD** for both, as
  instances of `RankLadder.weakBSD_of_rankOneTwist`.
* `ladder19`, `ord_twist19`: the ladder certificate of `M19`, rung `(1, 0)`, and
  `ord_{s=1} L(f₁₉ ⊗ χ₋₈, s) = 1`; `weakBSD_M19_of_rule`.
* `emb17_m8`, `emb19_m8`: **`e(−8) = 0` at 17 and at 19**: `ℚ(√−2)` embeds in no maximal order of
  the quaternion algebras ramified at `17` or `19`; its CM points lie on `X₀(17)` and `X₀(19)`.
* `ladder17_parity_eq`, `ladder19_parity_eq`: **the parity bit of both certificates is `[e(−8) = 0]`**
  (`LadderCertificate.parity_eq_ite`), and `odd_ord_twist17_of_geometry`,
  `odd_ord_twist19_of_geometry`: the order at `s = 1` is odd from `e(−8) = 0` alone.
-/

open UpperHalfPlane hiding I
open WeierstrassCurve TauCeti ModularForm
open TauTrack.HeegnerBridge.Instances TauTrack.BSDLadder.Level19
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD qExpansion_twistChiD_coeff)
open TauTrack.TwistFamily (hD8 twist17 twist19 chi8_neg_17 chi8_neg_19)

noncomputable section

namespace TauTrack.RankLadder.Geometric.RankOne

open TauTrack.RankLadder

/-! ### `M17` -/

/-- **Weak BSD for `M17 = 17a1 ⊗ χ₋₈`**, as an instance of `weakBSD_of_rankOneTwist`. -/
theorem weakBSD_M17_of_rankOneTwist :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD (M17⁄ℚ).toAffine :=
  weakBSD_of_rankOneTwist (hD := hD8) Rung1.hasRootNumber_cusp17 (by decide) chi8_neg_17
    (by rw [Rung1.twistChiD_cusp17]; exact TauTrack.TwistFamily.Deriv17.deriv_L_twist17_ne_zero)
    Rung1.hcoeff_M17 TauTrack.TwistFamily.finrank_point_twist17_eq_one

/-! ### `M19` -/

/-- `f₁₉` has root number `+1`. -/
theorem hasRootNumber_cusp19 : HasRootNumber cusp19 19 1 :=
  hasRootNumber_one_iff.2 (TauTrack.TwistFamily.halfDiff_cusp_frickeGL_smul data19)

/-- The corpus's `twist19` is `f₁₉ ⊗ χ₋₈`. -/
theorem twistChiD_cusp19 : twistChiD 19 hD8 cusp19 = twist19 := rfl

/-- `aₙ(M19) = χ₋₈(n) aₙ(f₁₉)`. -/
theorem hcoeff_M19 (n : ℕ) :
    ((M19⁄ℚ).LFunction n : ℂ) = chiD hD8 n * (qExpansion 1 cusp19).coeff n := by
  rw [TauTrack.TwistFamily.qExpansion_twist19_coeff n, ← twistChiD_cusp19,
    qExpansion_twistChiD_coeff]

/-- **Weak BSD for `M19 = 19a1 ⊗ χ₋₈`**, as an instance of `weakBSD_of_rankOneTwist`. -/
theorem weakBSD_M19_of_rankOneTwist :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD (M19⁄ℚ).toAffine :=
  weakBSD_of_rankOneTwist (hD := hD8) hasRootNumber_cusp19 (by decide) chi8_neg_19
    (by rw [twistChiD_cusp19]; exact TauTrack.TwistFamily.Deriv19.deriv_L_twist19_ne_zero)
    hcoeff_M19 TauTrack.TwistFamily.finrank_point_twist19_eq_one

/-- **The ladder certificate of `M19`**, rung `(1, 0)`. -/
def ladder19 : LadderCertificate where
  N := 19
  f := cusp19
  hf := hasRootNumber_cusp19
  hL := TauTrack.GrossPrime.Q19.central_values_ne_zero_19_neg_four.1
  D := -8
  hD := hD8
  hneg := by norm_num
  hcop := by decide
  E := M19⁄ℚ
  hcoeff := hcoeff_M19
  parity := 1
  hparity := le_rfl
  hχ := by rw [pow_one]; exact chi8_neg_19
  amp := 0
  hamp := zero_le_one
  cert := rungCert_one_zero.2 TauTrack.TwistFamily.Deriv19.deriv_L_twist19_ne_zero
  hrank := TauTrack.TwistFamily.finrank_point_twist19_eq_one

/-- **`ord_{s=1} L(f₁₉ ⊗ χ₋₈, s) = 1`.** -/
theorem ord_twist19 :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 19 hD8 cusp19)) 1 = 1 :=
  ladder19.ord_eq_parity_add_two_mul

/-- **Weak BSD for `M19`, through the ladder rule** (rung `1`). -/
theorem weakBSD_M19_of_rule : TauTrack.BSDBridge.FormalConjectures.WeakBSD (M19⁄ℚ).toAffine :=
  weakBSD_of_ladderCertificate ladder19

/-! ### Where the CM points of discriminant `−8` live -/

/-- **`e(−8) = 0` at 17**: `17` splits in `ℚ(√−2)`. -/
theorem emb17_m8 : TauTrack.GrossPrime.Q17.emb17 (-8) = 0 := by
  rw [L17.emb_m8]
  decide

/-- **`e(−8) = 0` at 19**: `19` splits in `ℚ(√−2)`. -/
theorem emb19_m8 : TauTrack.GrossPrime.Q19.emb19 (-8) = 0 := by
  rw [L19.emb_m8]
  decide

/-- **The parity bit of `M17` is `[e(−8) = 0]`.** -/
theorem ladder17_parity_eq :
    Rung1.ladder17.parity = if TauTrack.GrossPrime.Q17.emb17 (-8) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite Rung1.ladder17 _
    (L17.emb_eq_zero_iff hD8 (by norm_num) (by norm_num))

/-- **The parity bit of `M19` is `[e(−8) = 0]`.** -/
theorem ladder19_parity_eq :
    ladder19.parity = if TauTrack.GrossPrime.Q19.emb19 (-8) = 0 then 1 else 0 :=
  LadderCertificate.parity_eq_ite ladder19 _ (L19.emb_eq_zero_iff hD8 (by norm_num) (by norm_num))

/-- `a₁(f₁₇) = 1`. -/
theorem coeff_one_cusp17 : (qExpansion 1 TauTrack.BSDLadder.Level17.cusp17).coeff 1 ≠ 0 :=
  coeff_one_ne_zero Rung1.hcoeff_M17

/-- `a₁(f₁₉) = 1`. -/
theorem coeff_one_cusp19 : (qExpansion 1 cusp19).coeff 1 ≠ 0 :=
  coeff_one_ne_zero hcoeff_M19

/-- **`ord_{s=1} L(f₁₇ ⊗ χ₋₈, s)` is odd, from `e(−8) = 0` alone.** -/
theorem odd_ord_twist17_of_geometry :
    Odd (analyticOrderNatAt (ModularForm.L two_pos
      (twistChiD 17 hD8 TauTrack.BSDLadder.Level17.cusp17)) 1) :=
  GrossLevel.odd_analyticOrderNatAt_of_emb_eq_zero (Λ := L17.level) Rung1.hasRootNumber_cusp17
    (by norm_num) (by decide) coeff_one_cusp17 (L17.eichlerVanishing hD8 (by norm_num) (by norm_num))
    emb17_m8

/-- **`ord_{s=1} L(f₁₉ ⊗ χ₋₈, s)` is odd, from `e(−8) = 0` alone.** -/
theorem odd_ord_twist19_of_geometry :
    Odd (analyticOrderNatAt (ModularForm.L two_pos (twistChiD 19 hD8 cusp19)) 1) :=
  GrossLevel.odd_analyticOrderNatAt_of_emb_eq_zero (Λ := L19.level) hasRootNumber_cusp19
    (by norm_num) (by decide) coeff_one_cusp19 (L19.eichlerVanishing hD8 (by norm_num) (by norm_num))
    emb19_m8

end TauTrack.RankLadder.Geometric.RankOne
