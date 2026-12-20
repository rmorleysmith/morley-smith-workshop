/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Unramified.Node
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.Algebra.Hom
import all Mathlib.Algebra.Field.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Finite.Defs
import all Mathlib.Data.Fintype.Card
import all Mathlib.Data.Fintype.Defs
import all Mathlib.FieldTheory.Finite.Basic
import all Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
import all TauTrack.Unramified.Approximation

/-!
# Norm-zero points of a cuspidal cubic over a finite field

Let `C` be a Weierstrass cubic over a finite field `F` with `q` elements, with a singular point
`(x₀, y₀)` at which the tangent quadratic `T² + a₁ T - (3 x₀ + a₂)` has zero discriminant
`a₁² + 4 (3 x₀ + a₂)` (a cusp). For a finite extension `k / F` of degree `n` and the `q`-power map
`π` on `C(k)`, a nonsingular point `a` with `a + π a + ⋯ + π^(n-1) a = 0` is `π c - c` for some
nonsingular `c ∈ C(k)`.

The proof is Lang's argument on the nonsingular locus, as for a node
(`TauTrack.Corners.BSD99.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isNode`). Over an
algebraic closure `Ω` of `k` the tangent quadratic has a double root `α`, fixed by the Frobenius,
and the cusp parameter `t = (x - x₀) / (y - y₀ - α (x - x₀))` identifies `C_ns(Ω)` with the
additive group of `Ω` (`WeierstrassCurve.Affine.Point.cuspAddEquiv`), on which `π` acts as
`t ↦ t^q`. The Artin–Schreier map `t ↦ t^q - t` is onto `Ω`, so `a = π c - c` with `c ∈ C(Ω)`;
the norm of `a` being zero, `c` is fixed by `π^n`, and its coordinates lie in `k`.

## Main result

* `TauTrack.Corners.BSD99.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isCusp`.
-/

@[expose] public section

namespace TauTrack.Corners.BSD99

open WeierstrassCurve WeierstrassCurve.Affine Finset TauTrack.Unramified

variable {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
  [DecidableEq k]

/-- **Norm-zero points of a cuspidal cubic over a finite extension of a finite field.** Let `C` be
a Weierstrass cubic over a finite field `F` with a singular point `(x₀, y₀)` whose tangent
quadratic `T² + a₁ T - (3 x₀ + a₂)` has zero discriminant. For a finite extension `k / F` of degree
`n`, a nonsingular point `a` of `C(k)` whose norm `∑ i < n, π^i a` under the `q`-power map `π`
vanishes is `π c - c` for a nonsingular point `c` of `C(k)`. -/
theorem exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isCusp (C : WeierstrassCurve F)
    {x₀ y₀ : F} (h : C.toAffine.IsSingular x₀ y₀)
    (hd : C.a₁ ^ 2 + 4 * (3 * x₀ + C.a₂) = 0)
    {a : (C⁄k).toAffine.Point}
    (hN : cyclicNorm (Point.map (W' := C) (FiniteField.frobeniusAlgHom F k))
      (Module.finrank F k) a = 0) :
    ∃ c : (C⁄k).toAffine.Point, a = Point.map (W' := C) (FiniteField.frobeniusAlgHom F k) c - c := by
  classical
  set n := Module.finrank F k with hn
  let Ω := AlgebraicClosure k
  set ι : (C⁄k).toAffine.Point →+ (C⁄Ω).toAffine.Point :=
    Point.map (W' := C) (IsScalarTower.toAlgHom F k Ω) with hι
  have hιinj : Function.Injective ι := Point.map_injective _
  set πk : (C⁄k).toAffine.Point →+ (C⁄k).toAffine.Point :=
    Point.map (W' := C) (FiniteField.frobeniusAlgHom F k) with hπk
  set πΩ : (C⁄Ω).toAffine.Point →+ (C⁄Ω).toAffine.Point :=
    Point.map (W' := C) (FiniteField.frobeniusAlgHom F Ω) with hπΩ
  have hcomm : ∀ P, ι (πk P) = πΩ (ι P) := by
    intro P
    rw [hι, hπk, hπΩ, Point.map_map, Point.map_map]
    congr 1
    ext x
    simp
  have hcommi : ∀ (i : ℕ) P, ι ((πk^[i]) P) = (πΩ^[i]) (ι P) := by
    intro i
    induction i with
    | zero => intro P; rfl
    | succ i ih => intro P; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hcomm, ih]
  -- coefficients from `F` are fixed by the Frobenius
  have hfx : ∀ t : F, (FiniteField.frobeniusAlgHom F Ω) (algebraMap F Ω t) = algebraMap F Ω t :=
    fun t => by rw [FiniteField.frobeniusAlgHom_apply, ← map_pow, FiniteField.pow_card]
  -- a root of the tangent quadratic in `Ω`; it is a double root
  obtain ⟨α, hα⟩ : ∃ α : Ω, α ^ 2 + algebraMap F Ω C.a₁ * α -
      (3 * algebraMap F Ω x₀ + algebraMap F Ω C.a₂) = 0 := by
    let p : Polynomial Ω := Polynomial.X ^ 2 + Polynomial.C (algebraMap F Ω C.a₁) * Polynomial.X -
      Polynomial.C (3 * algebraMap F Ω x₀ + algebraMap F Ω C.a₂)
    have hdeg : p.degree = 2 := by
      have : p = Polynomial.C 1 * Polynomial.X ^ 2 +
          Polynomial.C (algebraMap F Ω C.a₁) * Polynomial.X +
          Polynomial.C (-(3 * algebraMap F Ω x₀ + algebraMap F Ω C.a₂)) := by
        simp only [p, map_one, one_mul, map_neg]; ring
      rw [this, Polynomial.degree_quadratic one_ne_zero]
    obtain ⟨α, hroot⟩ := IsAlgClosed.exists_root p (by rw [hdeg]; norm_num)
    refine ⟨α, ?_⟩
    simpa [p, Polynomial.IsRoot] using hroot
  have hcα : 2 * α + algebraMap F Ω C.a₁ = 0 := by
    have hdΩ : algebraMap F Ω (C.a₁ ^ 2 + 4 * (3 * x₀ + C.a₂)) = 0 := by rw [hd, map_zero]
    simp only [map_add, map_pow, map_mul, map_ofNat] at hdΩ
    have : (2 * α + algebraMap F Ω C.a₁) ^ 2 = 0 := by linear_combination hdΩ + 4 * hα
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  -- the cusp over `Ω`
  have hsing : (C⁄Ω).toAffine.IsSingular (algebraMap F Ω x₀) (algebraMap F Ω y₀) := by
    simpa using h.baseChange (Algebra.ofId F Ω)
  have ha₁Ω : (C⁄Ω).a₁ = algebraMap F Ω C.a₁ := by
    simp only [WeierstrassCurve.baseChange, map_a₁]
  have ha₂Ω : (C⁄Ω).a₂ = algebraMap F Ω C.a₂ := by
    simp only [WeierstrassCurve.baseChange, map_a₂]
  have hαΩ : α ^ 2 + (C⁄Ω).a₁ * α - (3 * algebraMap F Ω x₀ + (C⁄Ω).a₂) = 0 := by
    rw [ha₁Ω, ha₂Ω]; exact hα
  have hcΩ : 2 * α + (C⁄Ω).a₁ = 0 := by rw [ha₁Ω]; exact hcα
  set e := Point.cuspAddEquiv hsing hαΩ hcΩ with he
  -- the Frobenius fixes the double root
  have hαq : (FiniteField.frobeniusAlgHom F Ω) α = α := by
    have h1 := congrArg (FiniteField.frobeniusAlgHom F Ω) hα
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, map_ofNat, hfx] at h1
    have h2 : ((FiniteField.frobeniusAlgHom F Ω) α - α) *
        ((FiniteField.frobeniusAlgHom F Ω) α + α + algebraMap F Ω C.a₁) = 0 := by
      linear_combination h1 - hα
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · linear_combination h3 - hcα
  -- the Frobenius on the cusp parameter is the `q`-power map
  have hkey : ∀ P, e (πΩ P) = e P ^ Fintype.card F := by
    intro P
    rcases P with _ | ⟨x, y, hxy⟩
    · rw [← Point.zero_def, map_zero, map_zero, zero_pow Fintype.card_ne_zero]
    rw [hπΩ, Point.map_some, Point.cuspAddEquiv_some, Point.cuspAddEquiv_some,
      ← FiniteField.frobeniusAlgHom_apply (K := F), map_div₀]
    simp only [map_sub, map_mul, hfx, hαq]
  -- `π - 1` is onto `C(Ω)`: the Artin–Schreier polynomial `T^q - T - b` has a root in `Ω`
  obtain ⟨v, hv⟩ : ∃ v : Ω, v ^ Fintype.card F - v = e (ι a) := by
    let p : Polynomial Ω := Polynomial.X ^ Fintype.card F - Polynomial.X - Polynomial.C (e (ι a))
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hdeg : p.degree = (Fintype.card F : WithBot ℕ) := by
      have h1 : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial Ω).degree =
          (Fintype.card F : WithBot ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;>
          simp only [Polynomial.degree_X_pow, Polynomial.degree_X]
        exact_mod_cast (show 1 < Fintype.card F by omega)
      rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [h1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < Fintype.card F by omega))
    obtain ⟨v, hroot⟩ := IsAlgClosed.exists_root p (by
      rw [hdeg]; exact_mod_cast (show Fintype.card F ≠ 0 by omega))
    refine ⟨v, ?_⟩
    have := hroot
    simp only [p, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at this
    exact sub_eq_zero.1 this
  set c' := e.symm v with hc'
  have hc'' : ι a = πΩ c' - c' := by
    apply e.injective
    rw [map_sub, hkey, hc', AddEquiv.apply_symm_apply, hv]
  -- `c'` is fixed by the `n`-th power of Frobenius
  have hfix : (πΩ^[n]) c' = c' := by
    have h1 : cyclicNorm πΩ n (ι a) = 0 := by
      have h2 : cyclicNorm πΩ n (ι a) = ι (cyclicNorm πk n a) := by
        rw [cyclicNorm, cyclicNorm, map_sum]
        exact Finset.sum_congr rfl fun i _ => (hcommi i a).symm
      rw [h2, hN, map_zero]
    rw [hc'', cyclicNorm_map_sub_self, sub_eq_zero] at h1
    exact h1
  -- so `c'` descends to `k`
  have hπx : ∀ Q : (C⁄Ω).toAffine.Point,
      Point.xCoord (πΩ Q) = Point.xCoord Q ^ Fintype.card F := fun Q => by
    rw [hπΩ, Point.xCoord_map, FiniteField.frobeniusAlgHom_apply]
  have hπy : ∀ Q : (C⁄Ω).toAffine.Point,
      Point.yCoord (πΩ Q) = Point.yCoord Q ^ Fintype.card F := fun Q => by
    rw [hπΩ, Point.yCoord_map, FiniteField.frobeniusAlgHom_apply]
  have hcoord : ∀ (i : ℕ) (P : (C⁄Ω).toAffine.Point),
      Point.xCoord ((πΩ^[i]) P) = Point.xCoord P ^ Fintype.card F ^ i ∧
        Point.yCoord ((πΩ^[i]) P) = Point.yCoord P ^ Fintype.card F ^ i := by
    intro i
    induction i with
    | zero => intro P; simp
    | succ i ih =>
      intro P
      rw [Function.iterate_succ_apply', hπx, hπy, (ih P).1, (ih P).2, ← pow_mul, ← pow_mul,
        ← pow_succ]
      exact ⟨rfl, rfl⟩
  have hcard : Nat.card k = Fintype.card F ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := k), Nat.card_eq_fintype_card]
  have hx : Point.xCoord c' ^ Nat.card k = Point.xCoord c' := by
    rw [hcard, ← (hcoord n c').1, hfix]
  have hy : Point.yCoord c' ^ Nat.card k = Point.yCoord c' := by
    rw [hcard, ← (hcoord n c').2, hfix]
  obtain ⟨c, hc⟩ := (Point.exists_map_eq_iff (W := C) c' (IsScalarTower.toAlgHom F k Ω)).2
    ⟨by rw [IsScalarTower.coe_toAlgHom']
        exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).1 hx,
      by rw [IsScalarTower.coe_toAlgHom']
         exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).1 hy⟩
  refine ⟨c, hιinj ?_⟩
  rw [_root_.map_sub, hcomm]
  change ι a = πΩ (ι c) - ι c
  rw [show ι c = c' from hc]
  exact hc''

end TauTrack.Corners.BSD99
