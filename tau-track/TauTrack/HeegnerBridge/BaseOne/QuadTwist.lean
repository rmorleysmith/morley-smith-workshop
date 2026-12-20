/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.Tactic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import all Mathlib.Algebra.Algebra.Defs
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Field.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.SetTheory.ZFC.PSet

/-!
# Quadratic twists of arbitrary integral Weierstrass curves and minus-part descent

Generalizes `TauTrack.Index11.Twist` and `TauTrack.Index11.MinusPartFields` to **any** integral
Weierstrass curve `W : WeierstrassCurve ℤ` (in particular allowing `W.a₁ ≠ 0` and `W.a₃ ≠ 0`,
covering both `19a1` and `17a1`).

For `W : WeierstrassCurve ℤ` and `D : ℤ`:

* `quadTwist W D := ⟨0, D * W.b₂, 0, 8 * D ^ 2 * W.b₄, 16 * D ^ 3 * W.b₆⟩`, with
  `Δ_quadTwist : (quadTwist W D).Δ = (4 * D) ^ 6 * W.Δ`.
* Over a field `K` of characteristic `0` containing `t` with `t ^ 2 = D` (`D ≠ 0`):
  - `quadTwistVarChange`: the change of variables `u = 2 t`, `r = 0`, `s = t * a₁`,
    `t' = 4 D t * a₃` satisfying `quadTwistVarChange • (((quadTwist W D)⁄ℚ)⁄K) = ((W⁄ℚ)⁄K)`.
  - `quadTwistEquiv`: the group isomorphism `((W⁄ℚ)⁄K)(K) ≃+ (((quadTwist W D)⁄ℚ)⁄K)(K)`,
    acting on affine points as `(x, y) ↦ (4 D x, 4 D t (2 y + a₁ x + a₃))`.
  - `map_quadTwistEquiv`: anti-equivariance `σ(ψ(P)) = -ψ(σ(P))` whenever `σ t = -t`.
  - `exists_rat_of_sub_conj`: over a quadratic extension `K / ℚ`, `ψ(Q - σ Q)` lies in the image
    of `((quadTwist W D)⁄ℚ)(ℚ)` for every `Q ∈ ((W⁄ℚ)⁄K)(K)`.
  - `ne_nsmul_of_twistEquiv_sub`: if `ψ(yK - σ yK)` is the base change of `P_m ∈ E^D(ℚ)` and
    `P_m ∉ n E^D(ℚ)`, then `yK ∉ n E(K)` (with **no** torsion-freeness hypothesis).
* `ne_nsmul_two_nsmul_of_odd`: for odd `n`, non-divisibility of `G` by `n` implies
  non-divisibility of `2 • G` by `n` (with **no** torsion-freeness hypothesis).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.HeegnerBridge.BaseOne

/-! ## The quadratic twist model and its discriminant -/

/-- The quadratic twist of an arbitrary integral Weierstrass curve `W` by `D : ℤ`:
`V² = U³ + (D b₂) U² + (8 D² b₄) U + (16 D³ b₆)`. -/
abbrev quadTwist (W : WeierstrassCurve ℤ) (D : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, D * W.b₂, 0, 8 * D ^ 2 * W.b₄, 16 * D ^ 3 * W.b₆⟩

/-- The discriminant of `quadTwist W D` is `(4 D)⁶ · W.Δ`. -/
theorem Δ_quadTwist (W : WeierstrassCurve ℤ) (D : ℤ) :
    (quadTwist W D).Δ = (4 * D) ^ 6 * W.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- If `W⁄ℚ` is elliptic and `D ≠ 0`, then `(quadTwist W D)⁄ℚ` is elliptic. -/
theorem isElliptic_quadTwist (W : WeierstrassCurve ℤ) [(W⁄ℚ).IsElliptic] {D : ℤ} (hD : D ≠ 0) :
    ((quadTwist W D)⁄ℚ).IsElliptic := by
  have hΔW : (W.Δ : ℚ) ≠ 0 := by
    have hu := (W⁄ℚ).isUnit_Δ
    simpa [WeierstrassCurve.baseChange] using hu.ne_zero
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, map_Δ, Δ_quadTwist]
  push_cast
  exact IsUnit.mk0 _ (mul_ne_zero (pow_ne_zero 6 (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hD)))
    hΔW)

/-! ## The twist isomorphism over `K` containing `√D` -/

section QuadTwist

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]

omit [Algebra ℚ K] in
theorem two_mul_ne_zero_of_sq_eq {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) : 2 * t ≠ 0 := by
  refine mul_ne_zero two_ne_zero ?_
  rintro rfl
  have : ((D : ℤ) : K) = 0 := by rw [← ht]; ring
  exact hD (by exact_mod_cast this)

/-- The change of variables `(u, r, s, t') = (2t, 0, t a₁, 4 D t a₃)` carrying `(quadTwist W D)⁄K`
to `W⁄K`, where `t² = D`. -/
def quadTwistVarChange (W : WeierstrassCurve ℤ) {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) :
    VariableChange K where
  u := Units.mk0 (2 * t) (two_mul_ne_zero_of_sq_eq hD ht)
  r := 0
  s := t * (W.a₁ : K)
  t := 4 * (D : K) * t * (W.a₃ : K)

theorem quadTwistVarChange_smul (W : WeierstrassCurve ℤ) {D : ℤ} (hD : D ≠ 0) {t : K}
    (ht : t ^ 2 = D) :
    quadTwistVarChange W hD ht • (((quadTwist W D)⁄ℚ)⁄K) = ((W⁄ℚ)⁄K) := by
  have h2t := two_mul_ne_zero_of_sq_eq hD ht
  have ht0 : t ≠ 0 := right_ne_zero_of_mul h2t
  ext <;>
    simp [quadTwistVarChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]
  all_goals (try simp only [← ht])
  all_goals field_simp
  all_goals ring

variable [DecidableEq K]

/-- **The quadratic twist isomorphism** `ψ : ((W⁄ℚ)⁄K)(K) ≃+ (((quadTwist W D)⁄ℚ)⁄K)(K)`,
sending `(x, y) ↦ (4 D x, 4 D t (2 y + a₁ x + a₃))`. -/
noncomputable def quadTwistEquiv (W : WeierstrassCurve ℤ) {D : ℤ} (hD : D ≠ 0) {t : K}
    (ht : t ^ 2 = D) :
    ((W⁄ℚ)⁄K).toAffine.Point ≃+ (((quadTwist W D)⁄ℚ)⁄K).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
    (quadTwistVarChange_smul W hD ht).symm).trans
    (Affine.Point.addEquivVariableChange (((quadTwist W D)⁄ℚ)⁄K) (quadTwistVarChange W hD ht))

omit [DecidableEq K] in
/-- The twist of a nonsingular point of `W` is nonsingular on `quadTwist W D`. -/
theorem nonsingular_quadTwist (W : WeierstrassCurve ℤ) {D : ℤ} (hD : D ≠ 0) {t : K}
    (ht : t ^ 2 = D) {x y : K} (h : ((W⁄ℚ)⁄K).toAffine.Nonsingular x y) :
    (((quadTwist W D)⁄ℚ)⁄K).toAffine.Nonsingular (4 * (D : K) * x)
      (4 * (D : K) * t * (2 * y + (W.a₁ : K) * x + (W.a₃ : K))) := by
  have hx : ((quadTwistVarChange W hD ht).u : K) ^ 2 * x + (quadTwistVarChange W hD ht).r =
      4 * (D : K) * x := by
    simp only [quadTwistVarChange, Units.val_mk0, ← ht]; ring
  have hy : ((quadTwistVarChange W hD ht).u : K) ^ 3 * y +
      ((quadTwistVarChange W hD ht).u : K) ^ 2 * (quadTwistVarChange W hD ht).s * x +
      (quadTwistVarChange W hD ht).t =
      4 * (D : K) * t * (2 * y + (W.a₁ : K) * x + (W.a₃ : K)) := by
    simp only [quadTwistVarChange, Units.val_mk0, ← ht]; ring
  exact hx ▸ hy ▸ (Affine.variableChange_nonsingular _ _ x y).mpr
    ((quadTwistVarChange_smul W hD ht).symm ▸ h)

/-- Explicit coordinates of `quadTwistEquiv`:
`(x, y) ↦ (4 D x, 4 D t (2 y + a₁ x + a₃))`. -/
theorem quadTwistEquiv_some (W : WeierstrassCurve ℤ) {D : ℤ} (hD : D ≠ 0) {t : K}
    (ht : t ^ 2 = D) {x y : K} (h : ((W⁄ℚ)⁄K).toAffine.Nonsingular x y) :
    quadTwistEquiv W hD ht (.some x y h) = .some _ _ (nonsingular_quadTwist W hD ht h) := by
  rw [quadTwistEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (quadTwistVarChange_smul W hD ht).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
    Affine.Point.some.injEq]
  constructor <;> simp only [quadTwistVarChange, Units.val_mk0, ← ht] <;> ring

/-- **Anti-equivariance of `quadTwistEquiv`**: `σ(ψ(P)) = -ψ(σ(P))` whenever `σ t = -t`. -/
theorem map_quadTwistEquiv (W : WeierstrassCurve ℤ) {D : ℤ} (hD : D ≠ 0) {t : K}
    (ht : t ^ 2 = D) (σ : K ≃ₐ[ℚ] K) (hσt : σ t = -t) (P : ((W⁄ℚ)⁄K).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (quadTwistEquiv W hD ht P) =
      -quadTwistEquiv W hD ht (Affine.Point.map σ.toAlgHom P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · simp only [quadTwistEquiv_some, Affine.Point.map_some, Affine.Point.neg_some,
      Affine.Point.some.injEq]
    constructor
    · simp [map_ofNat]
    · simp only [map_mul, map_add, map_intCast, map_ofNat, AlgEquiv.coe_toAlgHom, hσt, Affine.negY,
        WeierstrassCurve.baseChange, map_a₁, map_a₃, map_zero, zero_mul, sub_zero]
      ring

omit [CharZero K] in
/-- Base change of rational points from `ℚ` to `K`, for a curve over `ℚ`. -/
noncomputable abbrev bcRat (K : Type*) [Field K] [Algebra ℚ K] [DecidableEq K]
    (W : WeierstrassCurve ℚ) : W.toAffine.Point →+ (W⁄K).toAffine.Point :=
  Affine.Point.baseChange (W' := W.toAffine) ℚ K

omit [CharZero K] in
theorem bcRat_injective (W : WeierstrassCurve ℚ) : Function.Injective (bcRat K W) :=
  Affine.Point.map_injective _

omit [CharZero K] in
/-- Over a quadratic extension `K / ℚ`, every `ℚ`-automorphism acts as an involution on points of
a curve defined over `ℚ`. -/
theorem map_map_of_quadratic [Algebra.IsQuadraticExtension ℚ K] {W : WeierstrassCurve ℚ}
    (σ : K ≃ₐ[ℚ] K) (P : (W⁄K).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom P) = P := by
  rw [Affine.Point.map_map]
  have hσ : σ.toAlgHom.comp σ.toAlgHom = AlgHom.id ℚ K := by
    ext x
    exact congrArg (fun τ : K ≃ₐ[ℚ] K ↦ τ x)
      (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ K σ)
  rw [hσ]
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

/-- **Minus-part descent**: for every `Q ∈ ((W⁄ℚ)⁄K)(K)`, `ψ(Q - σ Q)` lies in the image of
`((quadTwist W D)⁄ℚ)(ℚ)` under base change. -/
theorem exists_rat_of_sub_conj [Algebra.IsQuadraticExtension ℚ K] (W : WeierstrassCurve ℤ)
    {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1)
    (hσt : σ t = -t) (Q : ((W⁄ℚ)⁄K).toAffine.Point) :
    ∃ R : ((quadTwist W D)⁄ℚ).toAffine.Point,
      bcRat K ((quadTwist W D)⁄ℚ) R =
        quadTwistEquiv W hD ht (Q - Affine.Point.map σ.toAlgHom Q) := by
  refine Affine.Point.exists_baseChange_eq_of_map_eq K hσ
    (R := quadTwistEquiv W hD ht (Q - Affine.Point.map σ.toAlgHom Q)) ?_
  rw [map_quadTwistEquiv W hD ht σ hσt, map_sub, map_map_of_quadratic, ← map_neg, neg_sub]

/-- **Non-divisibility from the minus part (no torsion-freeness needed)**: if `ψ(yK - σ yK)` is
the base change of `P_m ∈ E^D(ℚ)` and `P_m ∉ n E^D(ℚ)`, then `yK ∉ n E(K)`. -/
theorem ne_nsmul_of_twistEquiv_sub [Algebra.IsQuadraticExtension ℚ K] (W : WeierstrassCurve ℤ)
    {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1)
    (hσt : σ t = -t) {yK : ((W⁄ℚ)⁄K).toAffine.Point}
    {Pm : ((quadTwist W D)⁄ℚ).toAffine.Point}
    (hyK : quadTwistEquiv W hD ht (yK - Affine.Point.map σ.toAlgHom yK) =
      bcRat K ((quadTwist W D)⁄ℚ) Pm)
    {n : ℕ} (hPm : ∀ R : ((quadTwist W D)⁄ℚ).toAffine.Point, n • R ≠ Pm)
    (Q : ((W⁄ℚ)⁄K).toAffine.Point) : n • Q ≠ yK := by
  intro hQ
  obtain ⟨R, hR⟩ := exists_rat_of_sub_conj W hD ht hσ hσt Q
  have hbc : bcRat K ((quadTwist W D)⁄ℚ) (n • R) = bcRat K ((quadTwist W D)⁄ℚ) Pm := by
    rw [map_nsmul, hR, ← map_nsmul, nsmul_sub, ← map_nsmul, hQ, hyK]
  exact hPm R (bcRat_injective (K := K) _ hbc)

end QuadTwist

/-! ## Abelian group and affine arithmetic helpers -/

/-- **Odd-`n` generator reduction (no torsion-freeness needed)**: if `n` is odd and `G` is not
divisible by `n`, then `2 • G` is not divisible by `n`. -/
theorem ne_nsmul_two_nsmul_of_odd {A : Type*} [AddCommGroup A] {n : ℕ} (hn : Odd n) {G : A}
    (hG : ∀ R : A, n • R ≠ G) (R : A) : n • R ≠ 2 • G := by
  intro h
  obtain ⟨k, rfl⟩ := hn
  refine hG (G - k • R) ?_
  rw [nsmul_sub, smul_comm, h, smul_smul, add_nsmul, one_nsmul, mul_comm]
  abel

/-- Transport of non-divisibility along an additive equivalence. -/
theorem ne_nsmul_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    {n : ℕ} {P : A} (hP : ∀ R : A, n • R ≠ P) (Q : B) : n • Q ≠ e P := by
  intro h
  refine hP (e.symm Q) ?_
  apply e.injective
  rw [map_nsmul, AddEquiv.apply_symm_apply, h]

/-- Sum of two affine points with distinct `x`-coordinates, given the slope `ℓ`. -/
theorem some_add_some {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    {x₁ y₁ x₂ y₂ x₃ y₃ ℓ : F} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₃ : W.toAffine.Nonsingular x₃ y₃) (hx : x₁ ≠ x₂)
    (hℓ : y₁ - y₂ = ℓ * (x₁ - x₂)) (hx₃ : x₃ = W.toAffine.addX x₁ x₂ ℓ)
    (hy₃ : y₃ = W.toAffine.addY x₁ x₂ y₁ ℓ) :
    Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
  rw [Point.add_of_X_ne hx, Point.some.injEq]
  have hsl : W.toAffine.slope x₁ x₂ y₁ y₂ = ℓ := by
    rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    exact hℓ
  rw [hsl]
  exact ⟨hx₃.symm, hy₃.symm⟩

end TauTrack.HeegnerBridge.BaseOne
