module

public import Mathlib
public import Workshop.Leibniz.Basic

/-!
# Solution: `L(1, χ₋₄) = π/4`

Restates `Challenge.lean` verbatim and proves it from `Workshop.Leibniz.Basic`.
-/

@[expose] public section

namespace Leibniz

theorem LFunction_chi4_one :
    DirichletCharacter.LFunction
        (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) 1 =
      (Real.pi / 4 : ℂ) :=
  Workshop.Leibniz.LFunction_chi4_one

end Leibniz
