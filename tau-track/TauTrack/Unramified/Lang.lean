module

public import TauTrack.Unramified.Approximation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.FiniteExtension
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauTrack.Unramified.Approximation

/-!
# Norm-zero points of an elliptic curve over a finite extension of a finite field

Let `C` be an elliptic curve over a finite field `F` with `q` elements, `k / F` a finite extension
of degree `n` and `π` the `q`-power map on `C(k)`. A point `a ∈ C(k)` with
`a + π a + ⋯ + π^(n-1) a = 0` is of the form `π c - c` with `c ∈ C(k)`.

Over an algebraic closure `Ω` of `k` the endomorphism `1 - π` is a nonzero isogeny, hence onto on
`C(Ω)` (Lang's theorem, here `TauCeti.Isogeny.Hom.pointMap_surjective`): `a = π c - c` with
`c ∈ C(Ω)`. Then `π^n c - c` is the norm of `a`, which is zero, so that `c` is fixed by `π^n` and
therefore lies in `C(k)`.

## Main result

* `TauTrack.Unramified.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero`.
-/

@[expose] public section

namespace TauTrack.Unramified

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny TauCeti.Isogeny.Hom

variable {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
  [DecidableEq k]

/-- **Norm-zero points over a finite extension of a finite field.** For an elliptic curve `C`
over a finite field `F` and a finite extension `k / F` of degree `n`, a point `a` of `C(k)` whose
norm `∑ i < n, π^i a` under the `q`-power map `π` vanishes is `π c - c` for some `c ∈ C(k)`. -/
theorem exists_eq_frobenius_sub_of_cyclicNorm_eq_zero (C : WeierstrassCurve.Affine F)
    [C.IsElliptic] {a : (C⁄k).toAffine.Point}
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
  set Φ : Hom (C⁄Ω).toAffine (C⁄Ω).toAffine := ofIsogeny (baseChangeFrobenius Ω C) with hΦ
  have hΦpt : ∀ P, Φ.pointMap P = πΩ P := pointMap_ofIsogeny_baseChangeFrobenius (K := Ω) C
  have hne : (1 : Hom (C⁄Ω).toAffine (C⁄Ω).toAffine) - Φ ≠ 0 := by
    have h := one_sub_pow_ofIsogeny_baseChangeFrobenius_ne_zero (K := Ω) C 1 one_pos
    rwa [pow_one] at h
  obtain ⟨c', hc'⟩ := pointMap_surjective hne (-ι a)
  have hc'' : ι a = πΩ c' - c' := by
    rw [sub_pointMap, hΦpt] at hc'
    have h1 : (1 : Hom (C⁄Ω).toAffine (C⁄Ω).toAffine).pointMap c' = c' := id_pointMap c'
    rw [h1] at hc'
    rw [← neg_sub, hc', neg_neg]
  -- `c'` is fixed by the `n`-th power of Frobenius
  have hfix : (πΩ^[n]) c' = c' := by
    have h1 : cyclicNorm πΩ n (ι a) = 0 := by
      have h2 : cyclicNorm πΩ n (ι a) = ι (cyclicNorm πk n a) := by
        rw [cyclicNorm, cyclicNorm, map_sum]
        exact Finset.sum_congr rfl fun i _ => (hcommi i a).symm
      rw [h2, hN, map_zero]
    rw [hc'', cyclicNorm_map_sub_self, sub_eq_zero] at h1
    exact h1
  have hfix' : (Φ ^ Module.finrank F k).pointMap c' = c' := by
    rw [pow_pointMap, show Φ.pointMap = πΩ from funext hΦpt]
    exact hfix
  obtain ⟨c, rfl⟩ :=
    (pow_ofIsogeny_baseChangeFrobenius_pointMap_eq_self_iff_mem_range_map (E := k) (K := Ω) C
      c').1 hfix'
  refine ⟨c, hιinj ?_⟩
  rw [_root_.map_sub, hcomm]
  exact hc''

end TauTrack.Unramified
