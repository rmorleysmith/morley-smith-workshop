module

public import TauTrack.S75.TateHom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Complex multiplication by `ℤ[ρ]` on `y² + a₃y = x³ + a₆`, on points and on `T_ℓ`

TauCeti's complex multiplication API has the Gaussian integers only (`gaussianIntCMAction`, on
`y² = x³ + a₄x`; S75's `GaussianCM.lean` puts it on `T_ℓ`). This file builds the Eisenstein twin,
for the curves `y² + a₃y = x³ + a₆` (`IsJZeroNF`: `a₁ = a₂ = a₄ = 0`), among them
`E_ρ : y² + y = x³` (Cremona 27a3), `y² = x³ + 1` (36a1) and `y² = x³ + 16`.

`ℤ[ρ]` is Mathlib's `QuadraticAlgebra ℤ (−1) (−1)` (`EisInt`): `ω² = −1 − ω`, so
`ω ↦ ρ = e^{2πi/3}`, conjugation `ω̄ = −1 − ω` (`star_omega`) and norm `a² − ab + b²`
(`norm_eisInt`).

* `cubeAut W hζ`: for `ζ` with `ζ² + ζ + 1 = 0`, **`[ζ](x, y) = (ζx, y)`** (`cubeAut_some`), as a
  group automorphism of the points: the change of variables `(u, r, s, t) = (ζ², 0, 0, 0)` fixes
  the equation, and TauCeti's `addEquivVariableChange` makes it additive.
* `cubeAut_cubeAut_add`: **`[ζ]²P + [ζ]P + P = 0`**. The three points `(ζ²x, y)`, `(ζx, y)`,
  `(x, y)` lie on the horizontal line through `P`; when `x = 0` that line is the tangent at a
  flex. This is the relation `ρ² + ρ + 1 = 0` on points; it needs `3 ≠ 0` (in characteristic `3`
  the curve is singular, `three_ne_zero_of_isElliptic`).
* `map_cubeAut`: for `W` over `F`, `ζ ∈ L` and `σ ∈ Aut(L/F)`, **`σ([ζ]P) = [σζ](σP)`**.
* `tateEis W ℓ hζ`: **`T_ℓ` of the Eisenstein action**, a ring homomorphism
  `ℤ[ρ] → End_{ℤ_ℓ}(T_ℓ E)` sending `ω` to `T_ℓ[ζ]` (`QuadraticAlgebra.lift`).
* `tate_eisCM_galois`: **`σ ∘ T_ℓ[α]_ζ = T_ℓ[α]_{σζ} ∘ σ` for every `α ∈ ℤ[ρ]`.**
* `tateEis_other_root`: **`T_ℓ[α]_{ζ'} = T_ℓ[ᾱ]_ζ`** for the other root `ζ' = −1 − ζ = ζ²`; so a
  `σ` moving `ζ` conjugates `T_ℓ[α]` to `T_ℓ[ᾱ]`.
* `tateEis_injective`: **`α ↦ T_ℓ[α]` is injective** over a separably closed field with `ℓ ≠ 0`
  (norm trick: `T_ℓ[αᾱ] = N(α)` on the nonzero torsion-free module `T_ℓ E`).

Classical: Silverman, *AEC* III.10.1 (the automorphisms of `j = 0`), III.7 (`End(E) → End(T_ℓ E)`);
*Advanced Topics*, II.2 (the Galois conjugate of a CM endomorphism).
-/

@[expose] public section

open TauCeti WeierstrassCurve WeierstrassCurve.Affine QuadraticAlgebra
open scoped WeierstrassCurve

namespace TauTrack.HodgeRho

/-! ### The Eisenstein integers -/

/-- **The Eisenstein integers** `ℤ[ρ]`: Mathlib's `QuadraticAlgebra ℤ (−1) (−1)`, `ω² = −1 − ω`. -/
abbrev EisInt : Type := QuadraticAlgebra ℤ (-1) (-1)

/-- The norm of `a + bω` is `a² − ab + b²`. -/
theorem norm_eisInt (α : EisInt) : α.norm = α.re ^ 2 - α.re * α.im + α.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- The norm form is positive definite. -/
theorem eq_zero_of_norm_eq_zero {α : EisInt} (h : α.norm = 0) : α = 0 := by
  rw [norm_eisInt] at h
  have h1 : α.re = 0 := by nlinarith [sq_nonneg (α.re - 2 * α.im), sq_nonneg α.re]
  have h2 : α.im = 0 := by nlinarith [sq_nonneg (2 * α.re - α.im), sq_nonneg α.im]
  ext <;> simp [h1, h2]

/-- **`ω̄ = −1 − ω`**: conjugation swaps the two primitive cube roots of unity. -/
theorem star_omega : star (ω : EisInt) = -1 - ω := by
  ext <;> simp

/-- `ω² + ω + 1 = 0`. -/
theorem omega_sq_add : (ω : EisInt) * ω + ω + 1 = 0 := by
  ext <;> simp

/-! ### Curves of the form `y² + a₃y = x³ + a₆` -/

/-- **`y² + a₃y = x³ + a₆`**: a Weierstrass equation with `a₁ = a₂ = a₄ = 0`. Away from
characteristics `2` and `3` every curve with `j = 0` has such a model (Silverman, *AEC*
III.10.1). -/
class IsJZeroNF {R : Type*} [CommRing R] (W : WeierstrassCurve R) : Prop where
  a₁ : W.a₁ = 0
  a₂ : W.a₂ = 0
  a₄ : W.a₄ = 0

section Instances

variable {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R) [IsJZeroNF W]

instance isJZeroNF_map (f : R →+* S) : IsJZeroNF (W.map f) :=
  ⟨by simp [IsJZeroNF.a₁], by simp [IsJZeroNF.a₂], by simp [IsJZeroNF.a₄]⟩

instance isJZeroNF_baseChange [Algebra R S] : IsJZeroNF (W.baseChange S) :=
  isJZeroNF_map W (algebraMap R S)

end Instances

/-- **An elliptic curve `y² + a₃y = x³ + a₆` has `3 ≠ 0`**: its discriminant is
`−27(a₃² + 4a₆)²`. -/
theorem three_ne_zero_of_isElliptic {K : Type*} [Field K] (W : WeierstrassCurve K) [IsJZeroNF W]
    [W.IsElliptic] : (3 : K) ≠ 0 := by
  intro h3
  have hΔ : W.Δ = -27 * (W.a₃ ^ 2 + 4 * W.a₆) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, IsJZeroNF.a₁, IsJZeroNF.a₂, IsJZeroNF.a₄]
    ring
  have hu := W.isUnit_Δ
  rw [hΔ, show (-27 : K) = -(3 * 9) by norm_num, h3] at hu
  simp at hu

/-! ### The change of variables `(ζ², 0, 0, 0)` -/

section Cube

variable {L : Type*} [Field L] {ζ : L}

theorem cube_eq_one (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ ^ 3 = 1 := by
  linear_combination (ζ - 1) * hζ

/-- The unit `ζ²`, with inverse `ζ`. -/
def cubeUnit (hζ : ζ ^ 2 + ζ + 1 = 0) : Lˣ :=
  ⟨ζ ^ 2, ζ, by linear_combination (ζ - 1) * hζ, by linear_combination (ζ - 1) * hζ⟩

/-- **The change of variables `(u, r, s, t) = (ζ², 0, 0, 0)`**: `x = ζ⁴x′ = ζx′`,
`y = ζ⁶y′ = y′`. -/
def cubeChange (hζ : ζ ^ 2 + ζ + 1 = 0) : VariableChange L :=
  ⟨cubeUnit hζ, 0, 0, 0⟩

/-- **The change of variables fixes `y² + a₃y = x³ + a₆`**: it multiplies `a₃` by `ζ³ = 1` and `a₆`
by `ζ⁶ = 1`. -/
theorem cubeChange_smul (W : WeierstrassCurve L) [IsJZeroNF W] (hζ : ζ ^ 2 + ζ + 1 = 0) :
    cubeChange hζ • W = W := by
  have h3 := cube_eq_one hζ
  have h6 : ζ ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, h3, one_pow]
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, cubeChange, cubeUnit, IsJZeroNF.a₁, IsJZeroNF.a₂, IsJZeroNF.a₄, h3, h6]

/-- `(ζx, y)` is a nonsingular point with `(x, y)`. -/
theorem nonsingular_cube (W : WeierstrassCurve L) [IsJZeroNF W] (hζ : ζ ^ 2 + ζ + 1 = 0)
    {x y : L} (h : W.toAffine.Nonsingular x y) : W.toAffine.Nonsingular (ζ * x) y := by
  have h3 := cube_eq_one hζ
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at h3
  rw [nonsingular_iff', equation_iff] at h ⊢
  simp only [IsJZeroNF.a₁, IsJZeroNF.a₂, IsJZeroNF.a₄, zero_mul, add_zero, zero_sub] at h ⊢
  obtain ⟨he, hn⟩ := h
  refine ⟨by linear_combination he - x ^ 3 * h3, ?_⟩
  rcases hn with hn | hn
  · left
    intro h0
    apply hn
    have : ζ ^ 2 * (3 * x ^ 2) = 0 := by linear_combination -h0
    simpa [hζ0] using this
  · exact Or.inr hn

variable [DecidableEq L]

/-- **The automorphism `[ζ] : (x, y) ↦ (ζx, y)`** of the points of `y² + a₃y = x³ + a₆`, a group
automorphism (TauCeti's `addEquivVariableChange` for `cubeChange`). -/
noncomputable def cubeAut (W : WeierstrassCurve L) [IsJZeroNF W] (hζ : ζ ^ 2 + ζ + 1 = 0) :
    W.toAffine.Point ≃+ W.toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve L ↦ V.toAffine.Point)
    (cubeChange_smul W hζ).symm).trans (Affine.Point.addEquivVariableChange W (cubeChange hζ))

/-- **`[ζ](x, y) = (ζx, y)`.** -/
theorem cubeAut_some (W : WeierstrassCurve L) [IsJZeroNF W] (hζ : ζ ^ 2 + ζ + 1 = 0) {x y : L}
    (h : W.toAffine.Nonsingular x y) :
    cubeAut W hζ (.some x y h) = .some (ζ * x) y (nonsingular_cube W hζ h) := by
  have h3 := cube_eq_one hζ
  rw [cubeAut, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (cubeChange_smul W hζ).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some,
    Affine.Point.some.injEq]
  simp only [cubeChange, cubeUnit, Units.val_mk]
  exact ⟨by linear_combination ζ * x * h3, by linear_combination (ζ ^ 3 + 1) * y * h3⟩

theorem cubeAut_zero (W : WeierstrassCurve L) [IsJZeroNF W] (hζ : ζ ^ 2 + ζ + 1 = 0) :
    cubeAut W hζ 0 = 0 :=
  map_zero _

/-- **`[ζ]²P + [ζ]P + P = 0`**: `ρ² + ρ + 1 = 0` on points. For `P = (x, y)` with `x ≠ 0` the
points `(ζ²x, y)`, `(ζx, y)`, `(x, y)` are the three intersections of the curve with the line
`Y = y`; for `x = 0` that line is the tangent at the flex `P`. -/
theorem cubeAut_cubeAut_add (W : WeierstrassCurve L) [IsJZeroNF W] (h3 : (3 : L) ≠ 0)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (P : W.toAffine.Point) :
    cubeAut W hζ (cubeAut W hζ P) + cubeAut W hζ P + P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, cubeAut_zero, cubeAut_zero, add_zero, add_zero]
  rw [cubeAut_some, cubeAut_some]
  have hζ1 : ζ ≠ 1 := by
    rintro rfl
    exact h3 (by linear_combination hζ)
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  by_cases hx : x = 0
  · subst hx
    -- all three points are the flex `(0, y)`
    have e1 : (Affine.Point.some (ζ * (ζ * 0)) y (nonsingular_cube W hζ (nonsingular_cube W hζ h))
        : W.toAffine.Point) = .some 0 y h := by
      rw [Affine.Point.some.injEq]; simp
    have e2 : (Affine.Point.some (ζ * 0) y (nonsingular_cube W hζ h) : W.toAffine.Point) =
        .some 0 y h := by
      rw [Affine.Point.some.injEq]; simp
    rw [e1, e2]
    have hny : y ≠ W.toAffine.negY 0 y := by
      have hn := ((nonsingular_iff _ _).mp h).2
      simp only [IsJZeroNF.a₁, IsJZeroNF.a₂, IsJZeroNF.a₄, zero_mul, mul_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, not_true_eq_false,
        false_or] at hn
      simpa [negY, IsJZeroNF.a₁] using hn
    rw [Affine.Point.add_self_of_Y_ne' hny]
    have e3 : (Affine.Point.some _ _ (nonsingular_negAdd h h fun hxy ↦ hny hxy.right) :
        W.toAffine.Point) = .some 0 y h := by
      rw [Affine.Point.some.injEq, slope_of_Y_ne rfl hny]
      simp [IsJZeroNF.a₁, IsJZeroNF.a₂, IsJZeroNF.a₄]
    rw [e3, neg_add_cancel]
  · have hne : ζ * (ζ * x) ≠ ζ * x := by
      intro he
      have : ζ * x * (ζ - 1) = 0 := by linear_combination he
      simp [hζ0, hx, sub_eq_zero, hζ1] at this
    rw [Affine.Point.add_of_X_ne' hne]
    have e3 : (Affine.Point.some _ _ (nonsingular_negAdd (nonsingular_cube W hζ
        (nonsingular_cube W hζ h)) (nonsingular_cube W hζ h) fun hxy ↦ hne hxy.left) :
        W.toAffine.Point) = .some x y h := by
      rw [Affine.Point.some.injEq, slope_of_X_ne hne]
      simp only [sub_self, zero_div, addX, negAddY, IsJZeroNF.a₁, IsJZeroNF.a₂]
      exact ⟨by linear_combination (-x) * hζ, by ring⟩
    rw [e3, neg_add_cancel]

end Cube

/-! ### Galois conjugation of `[ζ]` -/

section Galois

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [IsJZeroNF W]

omit [DecidableEq L] in
theorem sq_add_algEquiv_apply {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) (σ : L ≃ₐ[F] L) :
    σ ζ ^ 2 + σ ζ + 1 = 0 := by
  rw [← map_pow, ← map_add, ← map_one σ, ← map_add, hζ, map_zero]

/-- **Galois conjugation of `[ζ]` on points**: `σ([ζ]P) = [σζ](σP)`. -/
theorem map_cubeAut {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) (σ : L ≃ₐ[F] L) {ζ' : L}
    (hζ' : ζ' ^ 2 + ζ' + 1 = 0) (hσ : σ ζ = ζ') (P : (W⁄L).toAffine.Point) :
    Affine.Point.map σ.toAlgHom (cubeAut (W⁄L) hζ P) =
      cubeAut (W⁄L) hζ' (Affine.Point.map σ.toAlgHom P) := by
  subst hσ
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, cubeAut_zero, map_zero, cubeAut_zero]
  rw [cubeAut_some, Affine.Point.map_some, Affine.Point.map_some, cubeAut_some,
    Affine.Point.some.injEq]
  exact ⟨map_mul _ _ _, rfl⟩

/-! ### On the Tate module -/

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`T_ℓ[ζ]`**, the endomorphism of `T_ℓ E` induced by `[ζ]`. -/
noncomputable def tateCube {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Module.End ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point) :=
  TateModule.mapLinearMap (cubeAut (W⁄L) hζ).toAddMonoidHom

theorem coe_proj_tateCube {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : TateModule ℓ (W⁄L).toAffine.Point) (n : ℕ) :
    (TateModule.proj n (tateCube W ℓ hζ x) : (W⁄L).toAffine.Point) =
      cubeAut (W⁄L) hζ (TateModule.proj n x) := by
  rw [tateCube, TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply]
  rfl

variable [W.IsElliptic]

/-- **`T_ℓ[ζ]² + T_ℓ[ζ] + 1 = 0`**, from `cubeAut_cubeAut_add` on every level. -/
theorem tateCube_mul_self {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    tateCube W ℓ hζ * tateCube W ℓ hζ = (-1 : ℤ) • 1 + (-1 : ℤ) • tateCube W ℓ hζ := by
  have h3 : (3 : L) ≠ 0 := three_ne_zero_of_isElliptic (W⁄L)
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  have key := cubeAut_cubeAut_add (W⁄L) h3 hζ (TateModule.proj n x : (W⁄L).toAffine.Point)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_add, map_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
    coe_proj_tateCube]
  rw [neg_one_zsmul, neg_one_zsmul]
  rw [← sub_eq_zero]
  convert key using 1
  abel

/-- **`T_ℓ` of the Eisenstein action**: the ring homomorphism `ℤ[ρ] → End_{ℤ_ℓ}(T_ℓ E)` with
`ω ↦ T_ℓ[ζ]`. -/
noncomputable def tateEis {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    EisInt →+* Module.End ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point) :=
  (QuadraticAlgebra.lift ⟨tateCube W ℓ hζ, tateCube_mul_self W ℓ hζ⟩).toRingHom

theorem tateEis_apply {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) (α : EisInt) :
    tateEis W ℓ hζ α = α.re • 1 + α.im • tateCube W ℓ hζ := by
  simp [tateEis]

theorem tateEis_omega {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    tateEis W ℓ hζ ω = tateCube W ℓ hζ := by
  simp [tateEis_apply]

omit [W.IsElliptic] in
/-- **Galois conjugation of `T_ℓ[ζ]`**: `σ ∘ T_ℓ[ζ] = T_ℓ[σζ] ∘ σ`. -/
theorem tateCube_galois {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) (σ : L ≃ₐ[F] L) {ζ' : L}
    (hζ' : ζ' ^ 2 + ζ' + 1 = 0) (hσ : σ ζ = ζ') :
    W.tateModuleGaloisRepresentation ℓ σ * tateCube W ℓ hζ =
      tateCube W ℓ hζ' * W.tateModuleGaloisRepresentation ℓ σ := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, coe_proj_tateModuleGaloisRepresentation, coe_proj_tateCube]
  exact map_cubeAut W hζ σ hζ' hσ _

/-- **Galois conjugation of the Eisenstein action on `T_ℓ`**: `σ ∘ T_ℓ[α]_ζ = T_ℓ[α]_{σζ} ∘ σ` for
every `α ∈ ℤ[ρ]`. -/
theorem tate_eisCM_galois {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) (σ : L ≃ₐ[F] L) {ζ' : L}
    (hζ' : ζ' ^ 2 + ζ' + 1 = 0) (hσ : σ ζ = ζ') (α : EisInt) :
    W.tateModuleGaloisRepresentation ℓ σ * tateEis W ℓ hζ α =
      tateEis W ℓ hζ' α * W.tateModuleGaloisRepresentation ℓ σ := by
  rw [tateEis_apply, tateEis_apply, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_mul_assoc, tateCube_galois W ℓ hζ σ hζ' hσ, mul_one, one_mul]

/-- **`T_ℓ[ζ′] = −1 − T_ℓ[ζ]`** for the other root `ζ′ = −1 − ζ`: since `ζ′ = ζ²`, `[ζ′] = [ζ]²`. -/
theorem tateCube_other_root {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hζ' : (-1 - ζ) ^ 2 + (-1 - ζ) + 1 = 0) :
    tateCube W ℓ hζ' = -1 - tateCube W ℓ hζ := by
  have h3 : (3 : L) ≠ 0 := three_ne_zero_of_isElliptic (W⁄L)
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  have key := cubeAut_cubeAut_add (W⁄L) h3 hζ (TateModule.proj n x : (W⁄L).toAffine.Point)
  have hsq (P : (W⁄L).toAffine.Point) :
      cubeAut (W⁄L) hζ' P = cubeAut (W⁄L) hζ (cubeAut (W⁄L) hζ P) := by
    rcases P with _ | ⟨a, b, h⟩
    · rw [← Affine.Point.zero_def, cubeAut_zero, cubeAut_zero, cubeAut_zero]
    rw [cubeAut_some, cubeAut_some, cubeAut_some, Affine.Point.some.injEq]
    exact ⟨by linear_combination (-a) * hζ, rfl⟩
  simp only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.neg_apply, map_sub, map_neg,
    AddSubgroup.coe_sub, AddSubgroup.coe_neg, coe_proj_tateCube, hsq]
  rw [← sub_eq_zero]
  convert key using 1
  abel

/-- **`T_ℓ[α]_{ζ′} = T_ℓ[ᾱ]_ζ`**: replacing `ζ` by the other root conjugates the Eisenstein
action. -/
theorem tateEis_other_root {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hζ' : (-1 - ζ) ^ 2 + (-1 - ζ) + 1 = 0) (α : EisInt) :
    tateEis W ℓ hζ' α = tateEis W ℓ hζ (star α) := by
  rw [tateEis_apply, tateEis_apply, tateCube_other_root W ℓ hζ hζ']
  simp only [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  module

/-- **`α ↦ T_ℓ[α]` is injective** over a separably closed field in which `ℓ` is invertible:
`T_ℓ[α] = 0` gives `N(α) = T_ℓ[αᾱ] = 0` on the nonzero torsion-free `ℤ_ℓ`-module `T_ℓ E`. -/
theorem tateEis_injective [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0) {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Function.Injective (tateEis W ℓ hζ) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  have hN : tateEis W ℓ hζ (algebraMap ℤ EisInt α.norm) = 0 := by
    rw [algebraMap_norm_eq_mul_star, map_mul, hα, zero_mul]
  rw [eq_intCast, map_intCast] at hN
  have hrank : Module.finrank ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point) = 2 := by
    obtain rfl : ‹DecidableEq L› = Classical.decEq L := Subsingleton.elim _ _
    exact (W⁄L).finrank_tateModule hℓ
  have : Nontrivial (TateModule ℓ (W⁄L).toAffine.Point) :=
    Module.nontrivial_of_finrank_pos (R := ℤ_[ℓ]) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : TateModule ℓ (W⁄L).toAffine.Point)
  have h1 : ((α.norm : ℤ) : ℤ_[ℓ]) • v = 0 := by
    have := LinearMap.congr_fun hN v
    rwa [intCast_apply_eq_smul, LinearMap.zero_apply, ← Int.cast_smul_eq_zsmul ℤ_[ℓ]] at this
  have h2 : ((α.norm : ℤ) : ℤ_[ℓ]) = 0 := (smul_eq_zero.mp h1).resolve_right hv
  exact eq_zero_of_norm_eq_zero (by exact_mod_cast h2)

end Galois

end TauTrack.HodgeRho
