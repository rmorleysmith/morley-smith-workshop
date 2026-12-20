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
import all Mathlib.Algebra.Group.TypeTags.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Finite.Defs
import all Mathlib.Data.Fintype.Defs
import all Mathlib.FieldTheory.Finite.Basic
import all Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
import all TauTrack.Unramified.Approximation

/-!
# Norm-zero points of a nodal cubic over a finite field, split or not

Let `C` be a Weierstrass cubic over a finite field `F` with `q` elements, with a singular point
`(x₀, y₀)` at which the tangent quadratic `T² + a₁ T - (3 x₀ + a₂)` has nonzero discriminant
`a₁² + 4 (3 x₀ + a₂)` (a node). The tangent slopes need not lie in `F`. For a finite extension
`k / F` of degree `n` and the `q`-power map `π` on `C(k)`, a point `a` with
`a + π a + ⋯ + π^(n-1) a = 0` is `π c - c` for some `c ∈ C(k)`.

The proof is Lang's argument on the nonsingular locus. Over an algebraic closure `Ω` of `k` the
tangent quadratic has a root `α`, and the node parameter
`t = (y - y₀ - α (x - x₀)) / (y - y₀ + (a₁ + α) (x - x₀))` identifies `C_ns(Ω)` with `Ωˣ`
(`WeierstrassCurve.Affine.Point.nodeAddEquiv`). The Frobenius sends `α` to a root of the same
quadratic, `α` or `-a₁ - α`. In the first case (split node) `π` acts on the parameter as `u ↦ u^q`;
in the second (nonsplit node) it acts as `u ↦ u^(-q)`, because exchanging the two slopes inverts
`t`. Either way `π - 1` is a power map `u ↦ u^s` with `s ∈ {q - 1, -q - 1}`, onto `Ωˣ` since `Ω`
is algebraically closed. So `a = π c - c` with `c ∈ C(Ω)`; the norm of `a` being zero, `c` is fixed
by `π^n`, and its coordinates lie in `k` (`TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap`).

The split case is `TauTrack.Unramified.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_node`,
proved there by Hilbert's Theorem 90 for `kˣ`; the argument here needs no root in `F`.

## Main result

* `TauTrack.Corners.BSD99.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isNode`.
-/

@[expose] public section

namespace TauTrack.Corners.BSD99

open WeierstrassCurve WeierstrassCurve.Affine Finset TauTrack.Unramified

/-- In an algebraically closed field every unit has an `m`-th root for every integer `m ≠ 0`,
written additively. -/
theorem exists_zsmul_eq_of_isAlgClosed {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℤ}
    (hm : m ≠ 0) (u : Additive Ωˣ) : ∃ v : Additive Ωˣ, m • v = u := by
  have key : ∀ (k : ℕ), 0 < k → ∀ w : Additive Ωˣ, ∃ v : Additive Ωˣ, (k : ℤ) • v = w := by
    intro k hk w
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((w.toMul : Ωˣ) : Ω) hk
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hk.ne'] at hz
      exact (w.toMul).ne_zero hz.symm
    refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    simp [hz]
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · obtain ⟨v, hv⟩ := key m.natAbs (Int.natAbs_pos.mpr hm) (-u)
    refine ⟨v, ?_⟩
    have : (m.natAbs : ℤ) = -m := by omega
    rw [this, neg_smul, neg_eq_iff_eq_neg] at hv
    exact hv
  · obtain ⟨v, hv⟩ := key m.natAbs (Int.natAbs_pos.mpr hm) u
    refine ⟨v, ?_⟩
    have : (m.natAbs : ℤ) = m := by omega
    rwa [this] at hv

variable {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
  [DecidableEq k]

/-- **Norm-zero points of a nodal cubic over a finite extension of a finite field.** Let `C` be a
Weierstrass cubic over a finite field `F` with a singular point `(x₀, y₀)` whose tangent quadratic
`T² + a₁ T - (3 x₀ + a₂)` has nonzero discriminant; its roots need not lie in `F`. For a finite
extension `k / F` of degree `n`, a nonsingular point `a` of `C(k)` whose norm `∑ i < n, π^i a`
under the `q`-power map `π` vanishes is `π c - c` for a nonsingular point `c` of `C(k)`. -/
theorem exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isNode (C : WeierstrassCurve F)
    {x₀ y₀ : F} (h : C.toAffine.IsSingular x₀ y₀)
    (hd : C.a₁ ^ 2 + 4 * (3 * x₀ + C.a₂) ≠ 0)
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
  -- a root of the tangent quadratic in `Ω`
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
  have hnα : 2 * α + algebraMap F Ω C.a₁ ≠ 0 := by
    intro h0
    have hdΩ : algebraMap F Ω (C.a₁ ^ 2 + 4 * (3 * x₀ + C.a₂)) = 0 := by
      simp only [map_add, map_pow, map_mul, map_ofNat]
      linear_combination (2 * α + algebraMap F Ω C.a₁) * h0 - 4 * hα
    exact hd ((map_eq_zero_iff _ (algebraMap F Ω).injective).1 hdΩ)
  -- the node over `Ω`
  have hsing : (C⁄Ω).toAffine.IsSingular (algebraMap F Ω x₀) (algebraMap F Ω y₀) := by
    simpa using h.baseChange (Algebra.ofId F Ω)
  have ha₁Ω : (C⁄Ω).a₁ = algebraMap F Ω C.a₁ := by
    simp only [WeierstrassCurve.baseChange, map_a₁]
  have ha₂Ω : (C⁄Ω).a₂ = algebraMap F Ω C.a₂ := by
    simp only [WeierstrassCurve.baseChange, map_a₂]
  have hαΩ : α ^ 2 + (C⁄Ω).a₁ * α - (3 * algebraMap F Ω x₀ + (C⁄Ω).a₂) = 0 := by
    rw [ha₁Ω, ha₂Ω]; exact hα
  have hnΩ : 2 * α + (C⁄Ω).a₁ ≠ 0 := by rw [ha₁Ω]; exact hnα
  set e := Point.nodeAddEquiv hsing hαΩ hnΩ with he
  -- the Frobenius permutes the two tangent slopes
  have hαq : (FiniteField.frobeniusAlgHom F Ω) α = α ∨
      (FiniteField.frobeniusAlgHom F Ω) α = -algebraMap F Ω C.a₁ - α := by
    have h1 := congrArg (FiniteField.frobeniusAlgHom F Ω) hα
    simp only [map_sub, map_add, map_mul, map_pow, map_zero, map_ofNat, hfx] at h1
    have h2 : ((FiniteField.frobeniusAlgHom F Ω) α - α) *
        ((FiniteField.frobeniusAlgHom F Ω) α + α + algebraMap F Ω C.a₁) = 0 := by
      linear_combination h1 - hα
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.1 h3)
    · exact Or.inr (by linear_combination h3)
  -- the Frobenius on the node parameter
  obtain ⟨s, hs1, hkey⟩ : ∃ s : ℤ, s ≠ 1 ∧ ∀ P, e (πΩ P) = s • e P := by
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rcases hαq with hsplit | hnonsplit
    · refine ⟨Fintype.card F, by omega, fun P => ?_⟩
      rcases P with _ | ⟨x, y, hxy⟩
      · rw [← Point.zero_def, map_zero, map_zero, smul_zero]
      apply Additive.toMul.injective
      apply Units.ext
      rw [natCast_zsmul, toMul_nsmul, Units.val_pow_eq_pow_val, hπΩ, Point.map_some,
        Point.val_toMul_nodeAddEquiv_some, Point.val_toMul_nodeAddEquiv_some,
        ← FiniteField.frobeniusAlgHom_apply (K := F), map_div₀]
      simp only [map_sub, map_add, map_mul, hfx, ha₁Ω, hsplit]
    · refine ⟨-(Fintype.card F : ℤ), by omega, fun P => ?_⟩
      rcases P with _ | ⟨x, y, hxy⟩
      · rw [← Point.zero_def, map_zero, map_zero, smul_zero]
      apply Additive.toMul.injective
      apply Units.ext
      rw [neg_smul, natCast_zsmul, toMul_neg, toMul_nsmul, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, hπΩ, Point.map_some,
        Point.val_toMul_nodeAddEquiv_some, Point.val_toMul_nodeAddEquiv_some,
        ← FiniteField.frobeniusAlgHom_apply (K := F), map_div₀]
      simp only [map_sub, map_add, map_mul, hfx, ha₁Ω, hnonsplit]
      rw [inv_div]
      congr 1 <;> ring
  -- `π - 1` is onto `C(Ω)`
  obtain ⟨v, hv⟩ := exists_zsmul_eq_of_isAlgClosed (sub_ne_zero.2 hs1) (e (ι a))
  set c' := e.symm v with hc'
  have hc'' : ι a = πΩ c' - c' := by
    apply e.injective
    rw [map_sub, hkey, hc', AddEquiv.apply_symm_apply, ← hv, sub_smul, one_smul]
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
