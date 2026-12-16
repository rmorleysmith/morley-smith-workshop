import TauTrack.Corners.Twists.RankZero
import TauTrack.Corners.Twists.Inert11
import TauTrack.Corners.Twists.Descent99

/-!
# Weak BSD for the corner twist `11a3 ⊗ χ₋₃` (conductor 99)

The hexagonal corner `ρ` (`D = −3`) of level 11 has `ψ₁₁(c_ρ) = −1 ≠ 0`, so the inert corner rule
gives `L(f₁₁ ⊗ χ₋₃, 1) ≠ 0` (`Q11.central_values_ne_zero_rho_11`). The curve
`E₉₉ = 11a3 ⊗ χ₋₃ : y² − 3y = x³ + 3x² − 9` has `aₙ(E₉₉) = χ₋₃(n) aₙ(f₁₁)`
(`Twist99.hcoeff_curve99`), so its `L`-function is `L(f₁₁ ⊗ χ₋₃, s)` and does not vanish at
`s = 1`; the 2-descent (`Descent99.finrank_point_E99`) gives `rank E₉₉(ℚ) = 0`.

* `analytic99`: the data of the rank-zero rule for `E₉₉`.
* `weakBSD_E99_iff`: weak BSD for `E₉₉` is equivalent to `rank E₉₉(ℚ) = 0`.
* `weakBSD_E99`: **weak BSD holds for `E₉₉`**: every continuation of `L(E₉₉, s)` vanishes at
  `s = 1` to order `0 = rank E₉₉(ℚ)`.

The analytic input is Gross's formula at the corner (Gross 1987), made unconditional here by the
finite `SmallD` check at level 11; the arithmetic input is Cassels' and Cremona's 2-descent.
-/

open TauTrack.BSDBridge.FormalConjectures (WeakBSD)

namespace TauTrack.Corners.Twists.WeakBSD99

open Twist99

/-- **The rank-zero data of `E₉₉`**: `L(f₁₁ ⊗ χ₋₃, 1) ≠ 0` from the corner `ρ` of level 11, and
`aₙ(E₉₉) = χ₋₃(n) aₙ(f₁₁)`. -/
noncomputable def analytic99 : AnalyticRankZeroTwist where
  N := 11
  f := TauTrack.eta11Form
  D := Corner.rho.D
  neZero_D := ⟨by decide⟩
  hD := Corner.rho.fund
  hL := Q11.central_values_ne_zero_rho_11.2
  E := E99
  hcoeff := hcoeff_curve99

/-- **Weak BSD for `E₉₉` is `rank E₉₉(ℚ) = 0`.** -/
theorem weakBSD_E99_iff : WeakBSD E99.toAffine ↔ Module.finrank ℤ E99.toAffine.Point = 0 :=
  weakBSD_iff_finrank_eq_zero_of_twist analytic99

/-- **Weak BSD for `E₉₉ = 11a3 ⊗ χ₋₃`** (conductor 99): `L(E₉₉, s)` has a continuation whose order
at `s = 1` is `rank E₉₉(ℚ) = 0`. -/
theorem weakBSD_E99 : WeakBSD E99.toAffine :=
  weakBSD_of_analyticRankZeroTwist analytic99 Descent99.finrank_point_E99

end TauTrack.Corners.Twists.WeakBSD99
