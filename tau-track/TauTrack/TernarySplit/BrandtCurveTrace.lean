module

public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius traces of an integral Weierstrass model by counting points

For an integral Weierstrass model `W : y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` and a prime `ℓ`,
`frobeniusTrace_map_int`: **`a_ℓ(W) = ℓ − #{(x, y) ∈ 𝔽_ℓ² : y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆}`**
(TauCeti's `WeierstrassCurve.frobeniusTrace`, `ℓ + 1 − #W(𝔽_ℓ)` with the point at infinity), with
the equation written through the integer coefficients, so that the count is one kernel evaluation
for a numeric model (`Nat.card_eq_fintype_card`, then `decide`). This is the computation of
`BSDLadder/Curve43a1.lean` and its siblings, stated once for every model. It is used by the eigenline modules `Q{p}Eigen` of
`scripts/numerics/ternary_split/gen_quat_eigen.py`. No novelty is claimed.
-/

@[expose] public section

namespace TauTrack.TernarySplit.CurveTrace

open WeierstrassCurve

/-- The affine points of the integral model `W` over `ℤ/ℓ`, by the equation in the integer
coefficients. -/
abbrev Pts (W : WeierstrassCurve ℤ) (ℓ : ℕ) : Type :=
  {q : ZMod ℓ × ZMod ℓ // q.2 ^ 2 + (W.a₁ : ZMod ℓ) * q.1 * q.2 + (W.a₃ : ZMod ℓ) * q.2 =
    q.1 ^ 3 + (W.a₂ : ZMod ℓ) * q.1 ^ 2 + (W.a₄ : ZMod ℓ) * q.1 + (W.a₆ : ZMod ℓ)}

theorem map_equation_iff (W : WeierstrassCurve ℤ) (ℓ : ℕ) (x y : ZMod ℓ) :
    (W.map (Int.castRingHom (ZMod ℓ))).toAffine.Equation x y ↔
      y ^ 2 + (W.a₁ : ZMod ℓ) * x * y + (W.a₃ : ZMod ℓ) * y =
        x ^ 3 + (W.a₂ : ZMod ℓ) * x ^ 2 + (W.a₄ : ZMod ℓ) * x + (W.a₆ : ZMod ℓ) := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, eq_intCast]

/-- **`a_ℓ(W) = ℓ − #{(x, y) ∈ 𝔽_ℓ² : y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆}`.** -/
theorem frobeniusTrace_map_int (W : WeierstrassCurve ℤ) (ℓ : ℕ) [Fact ℓ.Prime] :
    (W.map (Int.castRingHom (ZMod ℓ))).frobeniusTrace = (ℓ : ℤ) - Nat.card (Pts W ℓ) := by
  rw [frobeniusTrace_def, pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
    fun q : ZMod ℓ × ZMod ℓ ↦ map_equation_iff W ℓ q.1 q.2), Nat.card_zmod]
  push_cast
  ring

end TauTrack.TernarySplit.CurveTrace
