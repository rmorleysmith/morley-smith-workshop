module

public import TauTrack.S48.HeegnerInfiniteOrder
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# The twist map of 11a1 over a quadratic field, and the minus part

`E = 11a1 : y² + y = x³ − x² − 10x − 20` (TauCeti's `curve11a2`) and its quadratic twist by `D`,
`E^D : V² = U³ − 4DU² − 160D²U − 1264D³` (S48's `twistModel D`). Over a field `K ⊇ ℚ` containing
`t` with `t² = D`:

* `twistChange`, `twistChange_smul`: the change of variables `u = 2t`, `r = s = 0`, `t′ = 4Dt`
  carries `E^D` to `E`.
* `twistEquiv`: **the twist map** `ψ : E(K) ≃+ E^D(K)`, a group isomorphism (TauCeti's
  `addEquivVariableChange`), with `twistEquiv_some`: `ψ(x, y) = (4Dx, 4Dt(2y + 1))`.
* `map_twistEquiv`: **`ψ` is anti-equivariant**, `σψ(P) = −ψ(σP)` when `σt = −t`.
* `map_map_of_quadratic`: on a quadratic extension every automorphism acts as an involution.
* `exists_minus`, `exists_plus`: **descent**. `ψ(P − σP)` is a point of `E^D(ℚ)` and `P + σP` a
  point of `E(ℚ)` (TauCeti's `exists_baseChange_eq_of_map_eq`).

S79 stage K3, lane A (`docs/CS-K3-INDEX-11.md`).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.WorkedExamples TauTrack.S48

namespace TauTrack.Index11

section Twist

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K]

/-- 11a1 over `K`, the base change of the curve over `ℚ`. -/
abbrev curveK (K : Type*) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  (curve11a2.baseChange ℚ).baseChange K

/-- The twist of 11a1 by `D` over `K`. -/
abbrev twistK (D : ℤ) (K : Type*) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  ((twistModel D).baseChange ℚ).baseChange K

omit [Algebra ℚ K] in
theorem two_mul_ne_zero_of_sq_eq {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) : 2 * t ≠ 0 := by
  refine mul_ne_zero two_ne_zero ?_
  rintro rfl
  have : ((D : ℤ) : K) = 0 := by rw [← ht]; ring
  exact hD (by exact_mod_cast this)

/-- The change of variables `u = 2t`, `r = s = 0`, `t' = 4Dt` (with `t² = D`). -/
def twistChange {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) : VariableChange K where
  u := Units.mk0 _ (two_mul_ne_zero_of_sq_eq hD ht)
  r := 0
  s := 0
  t := 4 * D * t

theorem twistChange_smul {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) :
    twistChange hD ht • twistK D K = curveK K := by
  have h2t := two_mul_ne_zero_of_sq_eq hD ht
  have ht0 : t ≠ 0 := right_ne_zero_of_mul h2t
  ext <;> simp [twistChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, twistModel, curve11a2]
  all_goals (simp only [← ht]; field_simp; ring)

variable [DecidableEq K]

/-- **The twist map** `ψ : E(K) ≃+ E^D(K)`, `(x, y) ↦ (4Dx, 4Dt(2y + 1))`. -/
noncomputable def twistEquiv {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) :
    (curveK K).toAffine.Point ≃+ (twistK D K).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
    (twistChange_smul hD ht).symm).trans
    (Affine.Point.addEquivVariableChange (twistK D K) (twistChange hD ht))

omit [DecidableEq K] in
/-- The twist of a point of 11a1 is a point of the twist. -/
theorem nonsingular_twist {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) {x y : K}
    (h : (curveK K).toAffine.Nonsingular x y) :
    (twistK D K).toAffine.Nonsingular (4 * D * x) (4 * D * t * (2 * y + 1)) := by
  have hx : ((twistChange hD ht).u : K) ^ 2 * x + (twistChange hD ht).r = 4 * D * x := by
    simp only [twistChange, Units.val_mk0, ← ht]; ring
  have hy : ((twistChange hD ht).u : K) ^ 3 * y + ((twistChange hD ht).u : K) ^ 2 *
      (twistChange hD ht).s * x + (twistChange hD ht).t = 4 * D * t * (2 * y + 1) := by
    simp only [twistChange, Units.val_mk0, ← ht]; ring
  exact hx ▸ hy ▸ (Affine.variableChange_nonsingular _ _ x y).mpr
    ((twistChange_smul hD ht).symm ▸ h)

/-- The twist map on coordinates: `(x, y) ↦ (4Dx, 4Dt(2y + 1))`. -/
theorem twistEquiv_some {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) {x y : K}
    (h : (curveK K).toAffine.Nonsingular x y) :
    twistEquiv hD ht (.some x y h) = .some _ _ (nonsingular_twist hD ht h) := by
  rw [twistEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (twistChange_smul hD ht).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
    Affine.Point.some.injEq]
  constructor <;> simp only [twistChange, Units.val_mk0, ← ht] <;> ring

omit [CharZero K] in
/-- An automorphism of `K` over `ℚ` acts on points over `K` of a curve over `ℚ`; on a quadratic
extension it is an involution. -/
theorem map_map_of_quadratic [Algebra.IsQuadraticExtension ℚ K] {W : WeierstrassCurve ℚ}
    (σ : K ≃ₐ[ℚ] K) (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (Affine.Point.map σ.toAlgHom P) = P := by
  rw [Affine.Point.map_map]
  have hσ : σ.toAlgHom.comp σ.toAlgHom = AlgHom.id ℚ K := by
    ext x
    exact congrArg (fun τ : K ≃ₐ[ℚ] K ↦ τ x) (Algebra.IsQuadraticExtension.algEquiv_mul_self ℚ K σ)
  rw [hσ]
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

/-- **The twist map is anti-equivariant**: `σψ(P) = −ψ(σP)` when `σt = −t`. -/
theorem map_twistEquiv {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) (σ : K ≃ₐ[ℚ] K)
    (hσt : σ t = -t) (P : (curveK K).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (twistEquiv hD ht P) =
      -twistEquiv hD ht (Affine.Point.map σ.toAlgHom P) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [← Affine.Point.zero_def]
  · simp only [twistEquiv_some, Affine.Point.map_some, Affine.Point.neg_some,
      Affine.Point.some.injEq]
    constructor
    · simp [map_ofNat]
    · simp [hσt, twistModel, Affine.negY, map_ofNat]

omit [CharZero K] in
/-- Base change of points from `ℚ` to `K`, for a curve over `ℚ`. -/
noncomputable abbrev bcK (K : Type*) [Field K] [Algebra ℚ K] [DecidableEq K]
    (W : WeierstrassCurve ℚ) : W.toAffine.Point →+ (W.baseChange K).toAffine.Point :=
  Affine.Point.baseChange (W' := W.toAffine) ℚ K

/-- **The minus part descends**: `ψ(P − σP)` is the base change of a point of `E^D(ℚ)`. -/
theorem exists_minus [Algebra.IsQuadraticExtension ℚ K] {D : ℤ} (hD : D ≠ 0) {t : K}
    (ht : t ^ 2 = D) {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (hσt : σ t = -t)
    (P : (curveK K).toAffine.Point) :
    ∃ R : ((twistModel D).baseChange ℚ).toAffine.Point,
      bcK K _ R = twistEquiv hD ht (P - Affine.Point.map σ.toAlgHom P) := by
  obtain ⟨R, hR⟩ := Affine.Point.exists_baseChange_eq_of_map_eq K hσ
    (R := twistEquiv hD ht (P - Affine.Point.map σ.toAlgHom P)) (by
      rw [map_twistEquiv hD ht σ hσt, map_sub, map_map_of_quadratic, ← map_neg, neg_sub])
  exact ⟨R, hR⟩

omit [CharZero K] in
/-- **The plus part descends**: `P + σP` is the base change of a point of `E(ℚ)`. -/
theorem exists_plus [Algebra.IsQuadraticExtension ℚ K] {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1)
    (P : (curveK K).toAffine.Point) :
    ∃ R : (curve11a2.baseChange ℚ).toAffine.Point,
      bcK K _ R = P + Affine.Point.map σ.toAlgHom P := by
  obtain ⟨R, hR⟩ := Affine.Point.exists_baseChange_eq_of_map_eq K hσ
    (R := P + Affine.Point.map σ.toAlgHom P) (by
      rw [map_add, map_map_of_quadratic, add_comm])
  exact ⟨R, hR⟩

end Twist

end TauTrack.Index11
