/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.Rule

/-!
# Birch's lemma on the Heegner side: `f ⊗ χ_D` has root number `−1` when `χ_D(−N) = −1`

Let `f ∈ S₂(Γ₀(N))` satisfy `f(−1/(Nz)) = −N z² f(z)` (`f ∣₂ W_N = −f`, root number `+1`) and let
`D` be a fundamental discriminant prime to `N`. Birch's twisting lemma
(`CentralValue32.FrickeLevel.twistForm_fricke_apply`) gives

  `F(−1/(N D² z)) = −N D² z² χ_D(−N) F(z)`,  `F = f ⊗ χ_D`.

`RankTwoTwist.Rule.twistChiD_fricke` is the case `χ_D(−N) = +1` (`N` inert or the definite side).
This file records the other case.

* `twistChiD_fricke_neg`: **if `χ_D(−N) = −1` then `F(−1/(N D² z)) = N D² z² F(z)`**, i.e.
  `F ∣₂ W_{ND²} = F` for the normalised Fricke involution: the root number of `L(F, s)` is `−1`
  (`ThirdDeriv.frickeCompletedL_two_sub`: `Λ(2 − s) = −Λ(s)`).
* `chi_neg_eq_neg_one_of_chi_eq_one`: for `D < 0`, `χ_D(−1) = −1`, so `χ_D(N) = +1` (the Heegner
  condition at a prime `N` prime to `D`: `N` splits in `ℚ(√D)`) gives `χ_D(−N) = −1`.

The twisting lemma is B. Birch's (*Elliptic curves and modular functions*, Symp. Math. 4 (1970));
the sign `χ_D(−N)` of the twist is that of Gross–Zagier, Invent. Math. 84 (1986), §IV.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)

namespace TauTrack.RankThree

variable {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]

/-- **Birch's lemma on the Heegner side**: from `f(−1/(Nz)) = −N z² f(z)` and `χ_D(−N) = −1`,
`F(−1/(N D² z)) = N D² z² F(z)` for `F = f ⊗ χ_D`. -/
theorem twistChiD_fricke_neg (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * f z)
    (hcop : Nat.Coprime N D.natAbs)
    (hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = -1) (z : ℍ) :
    twistChiD N hD f (frickeGL ℝ (N * D.natAbs ^ 2) • z) =
      ((N * D.natAbs ^ 2 : ℕ) : ℂ) * (z : ℂ) ^ 2 * twistChiD N hD f z := by
  rw [TauTrack.RankTwoTwist.Rule.twistChiD_eq_twistForm,
    TauTrack.CentralValue32.FrickeLevel.twistForm_fricke_apply f hf
      (isPrimitive_fundamentalDiscriminantCharCast hD)
      (fundamentalDiscriminantCharCast_isQuadratic hD) hcop z,
    chiD, fundamentalDiscriminantCharCast_apply, hχ]
  push_cast
  ring

omit [NeZero N] [NeZero D.natAbs] in
/-- **The Heegner condition gives the sign `−1`**: for `D < 0`, `χ_D(N) = 1` implies
`χ_D(−N) = −1` (`χ_D(−1) = sign D`). -/
theorem chi_neg_eq_neg_one_of_chi_eq_one (hD : Int.IsFundamentalDiscr D) (hneg : D < 0)
    (h : fundamentalDiscriminantChar D hD ((N : ℕ) : ZMod D.natAbs) = 1) :
    fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = -1 := by
  rw [neg_eq_neg_one_mul, map_mul, h, mul_one, fundamentalDiscriminantChar_neg_one hD,
    Int.sign_eq_neg_one_of_neg hneg]

end TauTrack.RankThree
