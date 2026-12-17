/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.Twist17
import TauTrack.TwistFamily.Twist19
import TauTrack.TwistFamily.Deriv17
import TauTrack.TwistFamily.Deriv19
import TauTrack.BSDBridge.StrongBSDCurves
import TauTrack.RankLadder.Rung1
import TauTrack.RankLadder.Geometric.RankOne

/-!
# Rung `1` at levels `17` and `19`: the Heegner systems over `ℚ(√−2)`

The class-number-one imaginary quadratic fields in which `17` splits are `ℚ(√−1)`, `ℚ(√−2)`,
`ℚ(√−19)`, `ℚ(√−43)` and `ℚ(√−67)`; for `19` they are `ℚ(√−3)`, `ℚ(√−2)` and `ℚ(√−67)`. The
corpus's Heegner systems for 17a1 and 19a1 with an explicit base point
(`HeegnerBridge.Instances.ringClassHeegnerPoints17Base`, `ringClassHeegnerPoints19Base`, from the
CM evaluations `HeegnerBase17`, `HeegnerBase19`) are over `K = ℚ(√−2)`. This file states the
rung-`1` rule there in the shape of `Rung1.Level11.rung1_level11`, from the corpus's theorems:

* `rung1_level17`: for every odd prime `p`, **`rank 17a1(K) = 1`, `Ш(17a1/K)[p] = 0`,
  `rank 17a1(ℚ) = 0`, `Ш(17a1/ℚ)[p] = 0`, `rank M17(ℚ) = 1`, `Ш(M17/ℚ)[p] = 0`**, with
  `M17 = 17a1 ⊗ χ₋₈` (`TwistFamily.Twist17`, `BSDBridge.kolyvagin_17a1`).
* `rung1_level19`: the same for 19a1 and `M19 = 19a1 ⊗ χ₋₈`, `p ≠ 2, 3`.
* `ord_and_weakBSD_M17`, `ord_and_weakBSD_M19`: **`ord_{s=1} L(f ⊗ χ₋₈, s) = 1` and weak BSD for
  `M17` and `M19`, with no hypothesis** (`RankLadder.Rung1.ord_twist17`,
  `Geometric.RankOne.ord_twist19`, and the `L′` certificates `TwistFamily.Deriv17.weakBSD_M17`,
  `TwistFamily.Deriv19.weakBSD_M19`).

The other class-number-one fields carry no Heegner system for 17a1 or 19a1 in the corpus: the
generic constructors (`ringClassHeegnerPoints17_of_field`, `ringClassHeegnerPoints19_of_field`)
need the classes of `𝔫` and `𝔫'` in `Pic(O_K)` to differ, which fails when `Pic(O_K)` is trivial,
and a `HeegnerBaseOne` needs the value of the modular parametrisation at the CM point.

Sources: V. A. Kolyvagin, *Euler systems*, The Grothendieck Festschrift II, Progr. Math. 87
(1990), 435–483; B. Gross, *Kolyvagin's work on modular elliptic curves*, L-functions and
Arithmetic (Durham, 1989), LMS Lecture Note Ser. 153 (1991), 235–256 (all used through the
corpus's formal proof in `Kolyvagin/`).
-/

open WeierstrassCurve Module

namespace TauTrack.RankLadder.Rung1.Level17_19

open TauTrack.TwistFamily TauTrack.Kolyvagin TauTrack.BSDLadder TauTrack.BSDBridge
open TauTrack.HeegnerBridge.Instances (M17 M19)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2
  TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-- **The rung-`1` rule at level `17`**, `K = ℚ(√−2)`, at every odd prime `p`. -/
theorem rung1_level17 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    finrank ℤ (Level17.E17Q⁄Kneg2).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy (Level17.E17Q⁄Kneg2).sha p = ⊥ ∧
      finrank ℤ Level17.E17Q.toAffine.Point = 0 ∧
      AddSubgroup.torsionBy Level17.E17Q.sha p = ⊥ ∧
      finrank ℤ (M17⁄ℚ).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy (M17⁄ℚ).sha p = ⊥ := by
  have hQ : finrank ℤ Level17.E17Q.toAffine.Point = 0 ∧
      AddSubgroup.torsionBy Level17.E17Q.sha p = ⊥ := by
    by_cases hp17 : p = 17
    · subst hp17; exact kolyvagin_17a1_at_17
    · exact kolyvagin_17a1 hp2 hp17
  exact ⟨finrank_point_K_E17Q_eq_one, sha_K_E17Q_eq_bot hp2, hQ.1, hQ.2,
    finrank_point_twist17_eq_one, sha_twist17_eq_bot hp2⟩

/-- **The rung-`1` rule at level `19`**, `K = ℚ(√−2)`, at every prime `p ≠ 2, 3`. -/
theorem rung1_level19 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    finrank ℤ (Level19.E19Q⁄Kneg2).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy (Level19.E19Q⁄Kneg2).sha p = ⊥ ∧
      finrank ℤ Level19.E19Q.toAffine.Point = 0 ∧
      AddSubgroup.torsionBy Level19.E19Q.sha p = ⊥ ∧
      finrank ℤ (M19⁄ℚ).toAffine.Point = 1 ∧
      AddSubgroup.torsionBy (M19⁄ℚ).sha p = ⊥ := by
  have hQ : finrank ℤ Level19.E19Q.toAffine.Point = 0 ∧
      AddSubgroup.torsionBy Level19.E19Q.sha p = ⊥ := by
    by_cases hp19 : p = 19
    · subst hp19; exact kolyvagin_19a1_at_19
    · exact kolyvagin_19a1 hp2 hp3 hp19
  exact ⟨finrank_point_K_E19Q_eq_one, sha_K_E19Q_eq_bot hp2 hp3, hQ.1, hQ.2,
    finrank_point_twist19_eq_one, sha_twist19_eq_bot hp2 hp3⟩

/-- **`ord_{s=1} L(f₁₇ ⊗ χ₋₈, s) = 1` and weak BSD for `M17 = 17a1 ⊗ χ₋₈`**, no hypothesis. -/
theorem ord_and_weakBSD_M17 :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 17 hD8 Level17.cusp17)) 1 = 1 ∧
      FormalConjectures.WeakBSD (M17⁄ℚ).toAffine :=
  ⟨TauTrack.RankLadder.Rung1.ord_twist17, Deriv17.weakBSD_M17⟩

/-- **`ord_{s=1} L(f₁₉ ⊗ χ₋₈, s) = 1` and weak BSD for `M19 = 19a1 ⊗ χ₋₈`**, no hypothesis. -/
theorem ord_and_weakBSD_M19 :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 19 hD8 Level19.cusp19)) 1 = 1 ∧
      FormalConjectures.WeakBSD (M19⁄ℚ).toAffine :=
  ⟨TauTrack.RankLadder.Geometric.RankOne.ord_twist19, Deriv19.weakBSD_M19⟩

end TauTrack.RankLadder.Rung1.Level17_19
