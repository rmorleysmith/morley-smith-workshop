module

public import TauTrack.Unramified.Approximation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Extension

/-!
# Norm-zero points of a split nodal cubic over a finite extension of a finite field

Let `C` be a Weierstrass cubic over a finite field `F` with `q` elements which has a node with
tangent slopes in `F`, let `k / F` be a finite extension of degree `n`, and let `π` be the
`q`-power map on the group `C_ns(k)` of nonsingular points. A point `a ∈ C_ns(k)` with
`a + π a + ⋯ + π^(n-1) a = 0` is of the form `π c - c` with `c ∈ C_ns(k)`.

The parameter of `WeierstrassCurve.Affine.Point.nodeAddEquiv` identifies `C_ns(k)` with `kˣ` and
`π` with the `q`-th power, so the statement is Hilbert's Theorem 90 for the cyclic group `kˣ`: an
element `u` of order dividing `(q^n - 1) / (q - 1)` is a `(q - 1)`-th power.

## Main results

* `TauTrack.Unramified.exists_pow_eq_mul_of_prod_pow_eq_one`: Hilbert 90 for `kˣ`.
* `TauTrack.Unramified.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_node`.
-/

@[expose] public section

namespace TauTrack.Unramified

open WeierstrassCurve WeierstrassCurve.Affine Finset

/-- **Hilbert's Theorem 90 for the units of a finite field.** If `k` has `q ^ n` elements and
`u ∈ kˣ` satisfies `∏ i < n, u ^ q ^ i = 1`, then `u = v ^ q / v` for some `v ∈ kˣ`. -/
theorem exists_pow_eq_mul_of_prod_pow_eq_one {k : Type*} [Field k] [Finite k] (q n : ℕ)
    (hcard : Nat.card k = q ^ n) {u : kˣ} (hu : ∏ i ∈ range n, u ^ q ^ i = 1) :
    ∃ v : kˣ, v ^ q = u * v := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    have h1 : 1 < Nat.card k := Finite.one_lt_card
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hcard, pow_zero] at h1
      exact lt_irrefl _ h1
    · rw [hcard, zero_pow hn.ne'] at h1
      exact Nat.not_lt_zero _ h1
  set S := ∑ i ∈ range n, q ^ i with hS
  have hgeom : S * (q - 1) + 1 = q ^ n := by
    have := geom_sum_mul_add (q - 1) n
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq0)] at this
  have hS0 : 0 < S := by
    rcases Nat.eq_zero_or_pos S with h | h
    · have h1 : 1 < Nat.card k := Finite.one_lt_card
      rw [hcard, ← hgeom, h, zero_mul, zero_add] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  have hord : orderOf g = S * (q - 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcard, ← hgeom,
      Nat.add_sub_cancel]
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, g ^ j = u := by
    have := hg u
    rwa [← mem_powers_iff_mem_zpowers] at this
  have hprod : ∏ i ∈ range n, (g ^ j) ^ q ^ i = g ^ (S * j) := by
    rw [prod_pow_eq_pow_sum, ← pow_mul, mul_comm]
  rw [hprod] at hu
  have hdvd : S * (q - 1) ∣ S * j := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hu
  obtain ⟨j', rfl⟩ := Nat.dvd_of_mul_dvd_mul_left hS0 hdvd
  refine ⟨g ^ j', ?_⟩
  rw [← pow_mul, ← pow_add]
  congr 1
  have := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq0)
  calc j' * q = j' * (q - 1 + 1) := by rw [this]
    _ = (q - 1) * j' + j' := by ring

variable {F k : Type*} [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
  [DecidableEq k]

/-- **Norm-zero points of a split nodal cubic over a finite extension of a finite field.** Let
`C` be a Weierstrass cubic over a finite field `F` with a singular point `(x₀, y₀)` whose tangent
quadratic `T² + a₁ T - (3 x₀ + a₂)` has two distinct roots `α`, `-a₁ - α` in `F`. For a finite
extension `k / F` of degree `n`, a nonsingular point `a` of `C(k)` whose norm `∑ i < n, π^i a`
under the `q`-power map `π` vanishes is `π c - c` for a nonsingular point `c` of `C(k)`. -/
theorem exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_node (C : WeierstrassCurve F)
    {x₀ y₀ α : F} (h : C.toAffine.IsSingular x₀ y₀)
    (hα : α ^ 2 + C.a₁ * α - (3 * x₀ + C.a₂) = 0) (hn : 2 * α + C.a₁ ≠ 0)
    {a : (C⁄k).toAffine.Point}
    (hN : cyclicNorm (Point.map (W' := C) (FiniteField.frobeniusAlgHom F k))
      (Module.finrank F k) a = 0) :
    ∃ c : (C⁄k).toAffine.Point, a = Point.map (W' := C) (FiniteField.frobeniusAlgHom F k) c - c := by
  set π := Point.map (W' := C) (FiniteField.frobeniusAlgHom F k) with hπ
  have hfix : ∀ t : F, algebraMap F k t ^ Fintype.card F = algebraMap F k t := fun t => by
    rw [← map_pow, FiniteField.pow_card]
  have hk : (C⁄k).toAffine.IsSingular (algebraMap F k x₀) (algebraMap F k y₀) := by
    simpa using h.baseChange (Algebra.ofId F k)
  have hαk : algebraMap F k α ^ 2 + (C⁄k).a₁ * algebraMap F k α -
      (3 * algebraMap F k x₀ + (C⁄k).a₂) = 0 := by
    have := congrArg (algebraMap F k) hα
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at this
    simpa only [WeierstrassCurve.baseChange, map_a₁, map_a₂] using this
  have hnk : 2 * algebraMap F k α + (C⁄k).a₁ ≠ 0 := by
    have : 2 * algebraMap F k α + (C⁄k).a₁ = algebraMap F k (2 * α + C.a₁) := by
      simp only [WeierstrassCurve.baseChange, map_a₁, map_add, map_mul, map_ofNat]
    rw [this]
    exact (map_ne_zero _).2 hn
  set e := Point.nodeAddEquiv hk hαk hnk with he
  -- the `q`-power map is multiplication by `q` on the parameter
  have hkey : ∀ P, e (π P) = Fintype.card F • e P := by
    intro P
    rcases P with _ | ⟨x, y, hxy⟩
    · rw [← Point.zero_def, map_zero, map_zero, smul_zero]
    apply Additive.toMul.injective
    apply Units.ext
    have ha₁ : (C⁄k).a₁ ^ Fintype.card F = (C⁄k).a₁ := by
      simp only [WeierstrassCurve.baseChange, map_a₁]
      exact hfix _
    rw [toMul_nsmul, Units.val_pow_eq_pow_val, hπ, Point.map_some,
      Point.val_toMul_nodeAddEquiv_some, Point.val_toMul_nodeAddEquiv_some]
    have := map_div₀ (FiniteField.frobeniusAlgHom F k)
      (y - algebraMap F k y₀ - algebraMap F k α * (x - algebraMap F k x₀))
      (y - algebraMap F k y₀ + ((C⁄k).a₁ + algebraMap F k α) * (x - algebraMap F k x₀))
    simpa only [map_sub, map_add, map_mul, FiniteField.frobeniusAlgHom_apply, hfix, ha₁]
      using this.symm
  have hkeyi : ∀ (i : ℕ) P, e ((π^[i]) P) = Fintype.card F ^ i • e P := by
    intro i
    induction i with
    | zero => intro P; simp
    | succ i ih => intro P; rw [Function.iterate_succ_apply', hkey, ih, smul_smul, pow_succ']
  -- the norm, read on the parameter
  set u : kˣ := (e a).toMul with hu
  have hprod : ∏ i ∈ range (Module.finrank F k), u ^ Fintype.card F ^ i = 1 := by
    have := congrArg (fun P => (e P).toMul) hN
    simp only [cyclicNorm, map_sum, hkeyi, toMul_sum, toMul_nsmul, map_zero, toMul_zero] at this
    exact this
  have hcard : Nat.card k = Fintype.card F ^ Module.finrank F k := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := k), Fintype.card_eq_nat_card]
  obtain ⟨v, hv⟩ := exists_pow_eq_mul_of_prod_pow_eq_one _ _ hcard hprod
  refine ⟨e.symm (Additive.ofMul v), e.injective ?_⟩
  rw [map_sub, hkey, AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  rw [toMul_sub, toMul_nsmul, toMul_ofMul, ← hu, eq_div_iff_mul_eq']
  exact hv.symm

end TauTrack.Unramified
