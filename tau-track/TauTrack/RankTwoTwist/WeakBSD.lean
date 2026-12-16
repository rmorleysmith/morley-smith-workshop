/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.Order
import TauTrack.RankTwoTwist.DescentRank

/-!
# Weak BSD for `E = 19a1 ⊗ χ₋₂₃`, a curve of rank two

`E : y² + y = x³ + x² − 4937x + 140415`, of conductor `10051 = 19 · 23²`, is the quadratic twist of
`19a1` by the character of `ℚ(√−23)` (`Twist.lean`).

* **Analytic rank two** (`Order.analyticOrderAt_continuation_ETQ`): `L(E, 1) = 0` by Gross's
  formula (B. Gross, *Heights and the special values of L-series*, 1987: the Gross vector of the
  definite quaternion algebra ramified at 19 and `∞` vanishes in the `χ₋₂₃` component,
  `GrossPrime.Q19`); the root number is `+1` (`Fricke.lean`), so `L′(E, 1) = 0`; and
  `L″(E, 1) > 0` by an exact rational certificate for the series `2x Σ aₙ K(nx)`,
  `x = 2π/√10051` (`Analytic.lean`, after Buhler–Gross–Zagier's computation for `5077a1`).
* **Algebraic rank two** (`Descent.finrank_point_ETQ`): the points of `x`-coordinate 15 and 61
  are independent (`Curve.lean`), and a 2-descent over the cubic field of discriminant `−76`
  (Birch's and Cassels' method, in Cremona's form) gives `#Sel₂(E/ℚ) ≤ 4` (`DescentRank.lean`).

Hence **weak BSD for `E`** (`weakBSD_ETQ`), in the vocabulary of
`google-deepmind/formal-conjectures`, with no hypotheses.
-/

namespace TauTrack.RankTwoTwist

/-- **Unconditional weak BSD for `E = 19a1 ⊗ χ₋₂₃`** (`y² + y = x³ + x² − 4937x + 140415`,
conductor `10051`, rank `2`): every continuation of `L(E, s)` to an open set containing `1` vanishes
there to order `rank E(ℚ) = 2`. -/
theorem weakBSD_ETQ : TauTrack.BSDBridge.FormalConjectures.WeakBSD ETQ.toAffine :=
  weakBSD_ETQ_of_finrank_eq_two Descent.finrank_point_ETQ

end TauTrack.RankTwoTwist
