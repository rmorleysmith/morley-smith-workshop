/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GenusOneBSD.Velu19
public import TauTrack.GenusOneBSD.Selmer17a1

/-!
# Genus-one modular curves `X₀(19)` (`19a1`) and `X₀(17)` (`17a1`): rank 0, `Ш[2] = 0`, and `WeakBSD`

This Milestone 1 barrel module collects the unconditional 2-descent, rank-0, 2-primary
Tate–Shafarevich vanishing, and weak Birch–Swinnerton-Dyer theorems for Cremona's curves `19a1`
(`Level19.E19Q : y² + y = x³ + x² − 9x − 15`) and `17a1`
(`Level17.E17Q : y² + xy + y = x³ − x² − x − 14`).

## Headline theorems (exported in `namespace TauTrack.GenusOneBSD`)

From `TauTrack.GenusOneBSD.Velu19` (via `Selmer19a3` and Vélu's 3-isogeny `19a3 → 19a1`):
* `finrank_point_E19Q`: `Module.finrank ℤ Level19.E19Q.toAffine.Point = 0`
* `sha_torsionBy_two_E19Q`: `AddSubgroup.torsionBy Level19.E19Q.sha 2 = ⊥`
* `weakBSD_curve19a1`: `BSDBridge.FormalConjectures.WeakBSD Level19.E19Q.toAffine`

From `TauTrack.GenusOneBSD.Selmer17a1` (via 2-descent on `Y² = X(X² + 30X + 289)` with
`ℚ[X]/(X² + 30X + 289) ≃ ℚ(i)` and local conditions at `ℚ₁₇` and `ℚ₂`):
* `finrank_point_E17Q`: `Module.finrank ℤ Level17.E17Q.toAffine.Point = 0`
* `sha_torsionBy_two_E17Q`: `AddSubgroup.torsionBy Level17.E17Q.sha 2 = ⊥`
* `weakBSD_curve17a1`: `BSDBridge.FormalConjectures.WeakBSD Level17.E17Q.toAffine`

## Summary theorems in this file

* `analyticOrderAt_eq_finrank_E19Q`, `analyticOrderAt_eq_finrank_E17Q`: Tau Ceti's rank clause
  `ord_{s=1} L(E, s) = rank E(ℚ)` for every analytic continuation of `L(E, s)` near `1`.
* `milestone1_19a1_17a1`: single conjunction packaging rank 0, `Ш[2] = 0`, and unconditional
  `FormalConjectures.WeakBSD` for both `19a1` and `17a1`.
-/

@[expose] public section

namespace TauTrack.GenusOneBSD

open TauTrack.BSDLadder

/-- **BSD rank clause for `19a1`** (`y² + y = x³ + x² − 9x − 15`): for every analytic continuation
`F` of `L(19a1, s)` to an open set containing `1`, `analyticOrderAt F 1 = rank 19a1(ℚ)`. -/
theorem analyticOrderAt_eq_finrank_E19Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ Level19.E19Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ Level19.E19Q.toAffine.Point := by
  rw [Level19.analyticOrderAt_E19Q hF h₁, finrank_point_E19Q, Nat.cast_zero]

/-- **BSD rank clause for `17a1`** (`y² + xy + y = x³ − x² − x − 14`): for every analytic
continuation `F` of `L(17a1, s)` to an open set containing `1`,
`analyticOrderAt F 1 = rank 17a1(ℚ)`. -/
theorem analyticOrderAt_eq_finrank_E17Q {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ Level17.E17Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt F 1 = Module.finrank ℤ Level17.E17Q.toAffine.Point := by
  rw [Level17.analyticOrderAt_E17Q hF h₁, finrank_point_E17Q, Nat.cast_zero]

/-- **Milestone 1 summary**: rank 0, `Ш[2] = 0`, and unconditional `WeakBSD` for both
`19a1` and `17a1`. -/
theorem milestone1_19a1_17a1 :
    Module.finrank ℤ Level19.E19Q.toAffine.Point = 0 ∧
    Module.finrank ℤ Level17.E17Q.toAffine.Point = 0 ∧
    AddSubgroup.torsionBy Level19.E19Q.sha 2 = ⊥ ∧
    AddSubgroup.torsionBy Level17.E17Q.sha 2 = ⊥ ∧
    BSDBridge.FormalConjectures.WeakBSD Level19.E19Q.toAffine ∧
    BSDBridge.FormalConjectures.WeakBSD Level17.E17Q.toAffine :=
  ⟨finrank_point_E19Q, finrank_point_E17Q, sha_torsionBy_two_E19Q, sha_torsionBy_two_E17Q,
    weakBSD_curve19a1, weakBSD_curve17a1⟩

end TauTrack.GenusOneBSD
