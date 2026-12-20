module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Range
public import Mathlib.Tactic

/-!
# Integrality descends along multiplication by `n`

Let `W` be a Weierstrass equation over `ℤ`, elliptic over `ℚ`. If `R ∈ W(ℚ)` and `n • R` is an
affine point with integral `x`-coordinate, then `R` is an affine point with integral
`x`-coordinate (`exists_intCast_eq_of_nsmul_eq_some`).

For each prime `u` of `ℤ`, the points of `W(ℚ_u)` that are zero or have a pole in `x` form a
subgroup: TauCeti's `range_formalPointHomAdicCompletion` identifies this set with the image of the
formal group of `W` over `ℤ_u`, at every prime, of good reduction or not. So a pole of `x(R)` at
`u` persists in `x(n • R)` (`valuation_le_one_of_nsmul_eq_some`). A rational number with no pole at
any prime is an integer (`HeightOneSpectrum.mem_integers_of_valuation_le_one`).
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain

namespace TauTrack.Index11

-- `ℚ_u` is a `ℚ`-algebra as a completion of `ℚ`; the instance from characteristic zero is removed
-- so that `algebraMap ℚ ℚ_u` is the completion map.
attribute [-instance] DivisionRing.toRatAlgebra

section Local

variable (u : HeightOneSpectrum ℤ)

open scoped Classical in
/-- Over `ℚ_u`, the points that are zero or have a pole in `x` are stable under multiplication by
`n`, for any model `C` over `ℤ_u`. -/
theorem eq_zero_or_one_lt_valuation_xCoord_nsmul
    (C : WeierstrassCurve (u.adicCompletionIntegers ℚ))
    [(C.baseChange (u.adicCompletion ℚ)).IsElliptic] (n : ℕ)
    {P : (C.baseChange (u.adicCompletion ℚ)).toAffine.Point}
    (hP : P = 0 ∨ 1 < Valued.v (Affine.Point.xCoord P)) :
    n • P = 0 ∨ 1 < Valued.v (Affine.Point.xCoord (n • P)) := by
  have hmem : ∀ Q : (C.baseChange (u.adicCompletion ℚ)).toAffine.Point,
      Q ∈ (C.formalPointHomAdicCompletion u).range ↔
        Q = 0 ∨ 1 < Valued.v (Affine.Point.xCoord Q) :=
    fun Q ↦ Set.ext_iff.mp (C.range_formalPointHomAdicCompletion u) Q
  exact (hmem _).mp (AddSubgroup.nsmul_mem _ ((hmem P).mpr hP) n)

open scoped Classical in
/-- The same for a curve `E` over `ℚ_u` equal to the base change of a model over `ℤ_u`. -/
theorem eq_zero_or_one_lt_valuation_xCoord_nsmul_of_eq
    (C : WeierstrassCurve (u.adicCompletionIntegers ℚ)) (E : WeierstrassCurve (u.adicCompletion ℚ))
    (hC : C.baseChange (u.adicCompletion ℚ) = E) [E.IsElliptic] (n : ℕ) {P : E.toAffine.Point}
    (hP : P = 0 ∨ 1 < Valued.v (Affine.Point.xCoord P)) :
    n • P = 0 ∨ 1 < Valued.v (Affine.Point.xCoord (n • P)) := by
  subst hC
  exact eq_zero_or_one_lt_valuation_xCoord_nsmul u C n hP

end Local

variable (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]

/-- A pole of `x(R)` at the prime `u` persists in `x(n • R)`: if `n • R = (X, Y)` with `X`
integral, then `x(R)` is integral at `u`. -/
theorem valuation_le_one_of_nsmul_eq_some (u : HeightOneSpectrum ℤ) {n : ℕ} {x y Y : ℚ} {X : ℤ}
    (h : (W.baseChange ℚ).toAffine.Nonsingular x y)
    (hX : (W.baseChange ℚ).toAffine.Nonsingular (X : ℚ) Y)
    (hR : n • (Affine.Point.some x y h) = Affine.Point.some (X : ℚ) Y hX) :
    u.valuation ℚ x ≤ 1 := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hE : (W.baseChange (u.adicCompletion ℚ)).IsElliptic := by
    have h0 : W.Δ ≠ 0 := by
      intro h0
      have := (W.baseChange ℚ).isUnit_Δ
      rw [WeierstrassCurve.baseChange, map_Δ, h0, map_zero] at this
      exact not_isUnit_zero this
    rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ]
    exact IsUnit.mk0 _ (by simpa using h0)
  have hC : (W.map (algebraMap ℤ (u.adicCompletionIntegers ℚ))).baseChange (u.adicCompletion ℚ) =
      W.baseChange (u.adicCompletion ℚ) := by
    simp only [WeierstrassCurve.baseChange, map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  let f : ℚ →ₐ[ℤ] u.adicCompletion ℚ := IsScalarTower.toAlgHom ℤ ℚ (u.adicCompletion ℚ)
  have hval : ∀ q : ℚ, Valued.v (f q) = u.valuation ℚ q := by
    intro q
    change Valued.v (algebraMap ℚ (u.adicCompletion ℚ) q) = u.valuation ℚ q
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have hpole : Affine.Point.map (W' := W.toAffine) f (Affine.Point.some x y h) = 0 ∨
      1 < Valued.v (Affine.Point.xCoord
        (Affine.Point.map (W' := W.toAffine) f (Affine.Point.some x y h))) := by
    right
    rw [Affine.Point.map_some, Affine.Point.xCoord_some, hval]
    exact hlt
  have key := eq_zero_or_one_lt_valuation_xCoord_nsmul_of_eq u _ _ hC n hpole
  rw [← map_nsmul, hR, Affine.Point.map_some] at key
  rcases key with h0 | h1
  · exact Affine.Point.some_ne_zero _ h0
  · rw [Affine.Point.xCoord_some, hval] at h1
    exact absurd (u.valuation_le_one (K := ℚ) X) (by simpa using h1)

/-- **Integrality descends along multiplication by `n`.** If `n • R` is an affine point with
integral `x`-coordinate, so is `R`. -/
theorem exists_intCast_eq_of_nsmul_eq_some {n : ℕ} (R : (W.baseChange ℚ).toAffine.Point)
    {X : ℤ} {Y : ℚ} (hX : (W.baseChange ℚ).toAffine.Nonsingular (X : ℚ) Y)
    (hR : n • R = Affine.Point.some (X : ℚ) Y hX) :
    ∃ (X' : ℤ) (Y' : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular (X' : ℚ) Y'),
      R = Affine.Point.some (X' : ℚ) Y' h := by
  rcases R with _ | ⟨x, y, h⟩
  · exact absurd hR.symm (by
      rw [show (Affine.Point.zero : (W.baseChange ℚ).toAffine.Point) = 0 from rfl, nsmul_zero]
      exact Affine.Point.some_ne_zero _)
  · obtain ⟨X', hX'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ x
      fun u ↦ valuation_le_one_of_nsmul_eq_some W u h hX hR
    have hx : x = (X' : ℚ) := by simpa using hX'.symm
    subst hx
    exact ⟨X', y, h, rfl⟩

end TauTrack.Index11
