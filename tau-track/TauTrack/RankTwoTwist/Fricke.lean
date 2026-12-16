/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.Twist

/-!
# The Fricke relation of `f₁₉ ⊗ χ₋₂₃` at level `10051`: root number `+1`

`f₁₉` satisfies `f₁₉(−1/(19z)) = −19 z² f₁₉(z)` (Fricke sign `−1`, `a₁₉ = 1`;
`TwistFamily.halfDiff_cusp_frickeGL_smul`). Birch's twisting lemma
(`CentralValue32.FrickeLevel.twistForm_fricke_apply`) with `c₀ = −19`, `r = 23`, `N r² = 10051` and
`χ₋₂₃(−19) = χ₋₂₃(4) = 1` gives

  `F(−1/(10051 z)) = −10051 z² F(z)`  (`formT_fricke`),

for `F = f₁₉ ⊗ χ₋₂₃` (`formT`): `F ∣₂ W₁₀₀₅₁ = −F`, and the root number of `L(F, s)` is `+1`. This
is the sign that makes the central zero of Gross's formula (`twist_central_value_eq_zero_19_m23`)
a zero of even order.
-/

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic ModularForm CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.BSDLadder.Level19 (cusp19 data19)

namespace TauTrack.RankTwoTwist

/-- `formT` is Birch's twist `twistForm cusp19 χ₋₂₃` of `CentralValue32/TwistFrickeLevel.lean`. -/
theorem formT_eq_twistForm :
    formT = TauTrack.CentralValue32.FrickeLevel.twistForm cusp19 (chiD fundT) :=
  rfl

theorem coprime_19_23 : Nat.Coprime 19 (-23 : ℤ).natAbs := by decide

/-- `χ₋₂₃(−19) = χ₋₂₃(4) = 1`. -/
theorem chiT_neg_nineteen : chiT (-((19 : ℕ) : ZMod (-23 : ℤ).natAbs)) = 1 := by
  rw [show -((19 : ℕ) : ZMod (-23 : ℤ).natAbs) = ((4 : ℕ) : ZMod (-23 : ℤ).natAbs) by decide,
    chiT_natCast]
  decide

/-- The level `N′ = 19 · 23² = 10051`. -/
theorem level_eq : 19 * (-23 : ℤ).natAbs ^ 2 = 10051 := by decide

/-- **The Fricke relation of `f₁₉ ⊗ χ₋₂₃`**: `F(−1/(N′z)) = −N′ z² F(z)`, `N′ = 10051`. -/
theorem formT_fricke (z : ℍ) :
    formT (frickeGL ℝ (19 * (-23 : ℤ).natAbs ^ 2) • z) =
      -((19 * (-23 : ℤ).natAbs ^ 2 : ℕ) : ℂ) * (z : ℂ) ^ 2 * formT z := by
  rw [formT_eq_twistForm, TauTrack.CentralValue32.FrickeLevel.twistForm_fricke_apply cusp19
    (TauTrack.TwistFamily.halfDiff_cusp_frickeGL_smul data19)
    (isPrimitive_fundamentalDiscriminantCharCast fundT)
    (fundamentalDiscriminantCharCast_isQuadratic fundT) coprime_19_23 z, chiD,
    fundamentalDiscriminantCharCast_apply, chiT_neg_nineteen]
  push_cast
  ring

end TauTrack.RankTwoTwist
