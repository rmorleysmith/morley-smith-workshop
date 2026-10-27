module

public import Mathlib

/-!
# Challenge: `L(1, χ₋₄) = π/4`

The Dirichlet L-function of the non-trivial character modulo 4, evaluated at `s = 1`, equals
`π/4`. Equivalently, Leibniz's series `1 − 1/3 + 1/5 − 1/7 + ⋯` sums to `π/4`, read as an
L-value. The character is Mathlib's `ZMod.χ₄`, with values in `ℤ`, pushed to `ℂ`.

This file states the result only; the proof is in `Solution.lean`.
-/

@[expose] public section

namespace Leibniz

theorem LFunction_chi4_one :
    DirichletCharacter.LFunction
        (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 1 =
      (Real.pi / 4 : ℂ) := by
  sorry

end Leibniz
