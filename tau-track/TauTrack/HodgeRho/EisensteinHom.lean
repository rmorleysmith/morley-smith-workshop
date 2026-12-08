import TauTrack.HodgeRho.EisensteinCM
import TauTrack.S75.GaussianCM
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# `ℤ[ρ]` as a TauCeti `CMAction` on `y² + a₃y = x³ + a₆`

`EisensteinCM.lean` builds the Eisenstein action on points (`cubeAut`) and on `T_ℓ` (`tateEis`)
without endomorphisms. Here it becomes an action by endomorphisms, TauCeti's `CMAction`, the
twin of TauCeti's `gaussianIntCMAction`, and `tateEis` is shown to be `T_ℓ` of it.

* `rhoChange hζ`: the change of variables `(u, r, s, t) = (ζ, 0, 0, 0)`, fixing the equation
  (`rhoChange_smul`); `rhoHom W hζ`: its isogeny as an endomorphism `[ρ] ∈ End(E)`.
* `rhoIsogeny_pullback_X`, `rhoIsogeny_pullback_root`: `[ρ]` pulls `x` back to `ζx` and `y` to `y`.
* `tautologicalPoint_rhoHom`: **the tautological point of `[ρ]` is `[ζ]G`**, `G` the generic
  point over the function field.
* `rhoHom_mul_self_add`: **`[ρ]² + [ρ] + 1 = 0` in `End(E)`**. Addition in TauCeti's `Hom` is
  addition of tautological points, and the tautological point of `[ρ] ∘ [ρ]` is the image of `[ζ]G`
  under the function-field pullback of `[ρ]` (`Hom.tautologicalPoint_comp_ofIsogeny`), which is
  `[ζ]²G`; so the relation is `cubeAut_cubeAut_add` over the function field. No separating lemma is
  needed beyond `Hom.ext_tautologicalPoint`.
* `eisHom`, `eisHom_injective`, **`eisCM W hζ : CMAction EisInt W`**: `ω ↦ [ρ]`
  (`QuadraticAlgebra.lift`), faithful by the norm trick (`End(E)` has characteristic zero).
* `pointMap_rhoHom_some`: **`[ρ](x, y) = (ζx, y)`**, and `pointMap_rhoHom`: `[ρ] = cubeAut` on
  points (the method of S75's `pointMap_gaussianIntCMAction_sqrtd_some`).
* `tateHom_rhoHom`, **`tateEis_eq_tateEnd_comp`: `tateEis = tateEnd ∘ eisCM`**: the Eisenstein
  action on `T_ℓ` is the image of the `CMAction` under `End(E) → End_{ℤ_ℓ}(T_ℓ E)`.
* `exists_cubeRoot_of_isSepClosed`, **`hasGeometricCM_of_isJZeroNF`: every elliptic curve
  `y² + a₃y = x³ + a₆` has geometric complex multiplication**, the twin of TauCeti's
  `hasGeometricCM_of_a₆_eq_zero` (characteristic `2` included: `X² + X + 1` is separable whenever
  `3 ≠ 0`).

`EisensteinCM`'s `cubeChange` has `u = ζ²` and acts on points through `addEquivVariableChange`;
the isogeny of a change of variables acts by the inverse substitution, so `rhoChange` takes
`u = ζ` to give the same `[ζ] : (x, y) ↦ (ζx, y)`.

Classical: Silverman, *AEC* III.10.1 (`Aut(E) = μ₆` for `j = 0`), III.4 (`End(E)`), III.7
(`End(E) → End(T_ℓ E)`); *Advanced Topics*, II.1.1.
-/

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine Polynomial QuadraticAlgebra
open TauTrack.S75
open scoped WeierstrassCurve

namespace TauTrack.HodgeRho

section Change

variable {L : Type*} [Field L] {ζ : L}

/-- The unit `ζ`, with inverse `ζ²`. -/
def rhoUnit (hζ : ζ ^ 2 + ζ + 1 = 0) : Lˣ :=
  ⟨ζ, ζ ^ 2, by linear_combination (ζ - 1) * hζ, by linear_combination (ζ - 1) * hζ⟩

/-- **The change of variables `(u, r, s, t) = (ζ, 0, 0, 0)`**: `x = ζ²x′`, `y = ζ³y′ = y′`. -/
def rhoChange (hζ : ζ ^ 2 + ζ + 1 = 0) : VariableChange L :=
  ⟨rhoUnit hζ, 0, 0, 0⟩

theorem rhoChange_smul (W : WeierstrassCurve L) [IsJZeroNF W] (hζ : ζ ^ 2 + ζ + 1 = 0) :
    rhoChange hζ • W = W := by
  have h3 := cube_eq_one hζ
  have h3' : (ζ ^ 2) ^ 3 = 1 := by linear_combination (ζ ^ 3 + 1) * h3
  have h6' : (ζ ^ 2) ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, h3', one_pow]
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, rhoChange, rhoUnit, IsJZeroNF.a₁, IsJZeroNF.a₂, IsJZeroNF.a₄, h3', h6']

variable (W : WeierstrassCurve L) [IsJZeroNF W]

/-- The isogeny of `rhoChange`. -/
noncomputable def rhoIsogeny (hζ : ζ ^ 2 + ζ + 1 = 0) : Isogeny W.toAffine W.toAffine :=
  variableChangeIsogeny (rhoChange hζ) (rhoChange_smul W hζ)

theorem rhoIsogeny_pullback_X (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (rhoIsogeny W hζ).pullback (AdjoinRoot.of W.toAffine.polynomial X) =
      algebraMap L W.toAffine.FunctionField ζ * genericX W.toAffine := by
  have h3 := cube_eq_one hζ
  have h4 : (ζ ^ 2) ^ 2 = ζ := by linear_combination ζ * h3
  simp [rhoIsogeny, rhoChange, rhoUnit, VariableChange.inv_def, ← map_pow, genericX_def,
    CoordinateRing.mk, h4,
    ← IsScalarTower.algebraMap_apply L W.toAffine.CoordinateRing W.toAffine.FunctionField]

theorem rhoIsogeny_pullback_root (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (rhoIsogeny W hζ).pullback (AdjoinRoot.root W.toAffine.polynomial) =
      genericY W.toAffine := by
  have h3 : (ζ ^ 2) ^ 3 = 1 := by linear_combination (ζ ^ 3 + 1) * cube_eq_one hζ
  simp [rhoIsogeny, rhoChange, rhoUnit, VariableChange.inv_def, ← map_pow, genericY_def,
    CoordinateRing.mk, h3]

/-- `ζ` stays a root of `X² + X + 1` in every `L`-algebra. -/
theorem sq_add_algebraMap (A : Type*) [CommRing A] [Algebra L A] (hζ : ζ ^ 2 + ζ + 1 = 0) :
    algebraMap L A ζ ^ 2 + algebraMap L A ζ + 1 = 0 := by
  rw [← map_pow, ← map_add, ← map_one (algebraMap L A), ← map_add, hζ, map_zero]

/-- **The endomorphism `[ρ]`** of `y² + a₃y = x³ + a₆` attached to `ζ`, the isogeny of
`rhoChange`. -/
noncomputable def rhoHom (hζ : ζ ^ 2 + ζ + 1 = 0) : Hom W.toAffine W.toAffine :=
  Hom.ofIsogeny (rhoIsogeny W hζ)

variable [W.IsElliptic]

open scoped Classical in
/-- **The tautological point of `[ρ]`** is `[ζ]` applied to the generic point. -/
theorem tautologicalPoint_rhoHom (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (rhoHom W hζ).tautologicalPoint =
      cubeAut (W⁄W.toAffine.FunctionField) (sq_add_algebraMap _ hζ) (genericPoint W.toAffine) := by
  rw [rhoHom, Hom.tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _), genericPoint_eq_some,
    cubeAut_some, Point.some.injEq, CoordinatePullback.xCoord_tautologicalPoint,
    CoordinatePullback.yCoord_tautologicalPoint, rhoIsogeny_pullback_X, rhoIsogeny_pullback_root]
  exact ⟨rfl, rfl⟩

omit [W.IsElliptic] in
/-- `[ζ]` commutes with every `L`-algebra map of the coordinates. -/
theorem map_cubeAut_algebraMap {A B : Type*} [Field A] [Field B] [DecidableEq A] [DecidableEq B]
    [Algebra L A] [Algebra L B] (f : A →ₐ[L] B) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (P : (W⁄A).toAffine.Point) :
    Point.map f (cubeAut (W⁄A) (sq_add_algebraMap A hζ) P) =
      cubeAut (W⁄B) (sq_add_algebraMap B hζ) (Point.map f P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, cubeAut_zero, map_zero, cubeAut_zero]
  rw [cubeAut_some, Point.map_some, Point.map_some, cubeAut_some, Point.some.injEq]
  exact ⟨by rw [map_mul, AlgHom.commutes], rfl⟩

/-- **`[ρ]² + [ρ] + 1 = 0` in `End(E)`**: on tautological points it is `[ζ]²G + [ζ]G + G = 0` for
the generic point `G` (`cubeAut_cubeAut_add` over the function field), and a morphism is
determined by its tautological point (`Hom.ext_tautologicalPoint`). -/
theorem rhoHom_mul_self_add (hζ : ζ ^ 2 + ζ + 1 = 0) :
    rhoHom W hζ * rhoHom W hζ + rhoHom W hζ + 1 = 0 := by
  classical
  have h3 : (3 : W.toAffine.FunctionField) ≠ 0 := by
    intro h0
    apply three_ne_zero_of_isElliptic W
    apply (algebraMap L W.toAffine.FunctionField).injective
    rw [map_ofNat, h0, map_zero]
  have hid : (Hom.id W.toAffine).tautologicalPoint = genericPoint W.toAffine := by
    rw [Hom.id_def, Hom.tautologicalPoint_ofIsogeny]
    exact CoordinatePullback.tautologicalPoint_id _
  have hmap : Point.map (rhoIsogeny W hζ).fieldPullback (genericPoint W.toAffine) =
      cubeAut _ (sq_add_algebraMap _ hζ) (genericPoint W.toAffine) := by
    have h := Hom.tautologicalPoint_comp_ofIsogeny (Hom.id W.toAffine) (rhoIsogeny W hζ)
    rw [Hom.id_comp, hid] at h
    rw [← h, ← tautologicalPoint_rhoHom]
    rfl
  apply Hom.ext_tautologicalPoint
  rw [Hom.tautologicalPoint_add, Hom.tautologicalPoint_add, Hom.tautologicalPoint_zero,
    Hom.one_def, hid, Hom.mul_def,
    show (rhoHom W hζ).comp (rhoHom W hζ) =
      (rhoHom W hζ).comp (Hom.ofIsogeny (rhoIsogeny W hζ)) from rfl,
    Hom.tautologicalPoint_comp_ofIsogeny, tautologicalPoint_rhoHom, map_cubeAut_algebraMap W _ hζ,
    hmap]
  exact cubeAut_cubeAut_add _ h3 _ _

/-- `[ρ]² = −1 − [ρ]`, in the form `QuadraticAlgebra.lift` takes. -/
theorem rhoHom_mul_self (hζ : ζ ^ 2 + ζ + 1 = 0) :
    rhoHom W hζ * rhoHom W hζ = (-1 : ℤ) • 1 + (-1 : ℤ) • rhoHom W hζ := by
  rw [← sub_eq_zero, ← rhoHom_mul_self_add W hζ]
  abel

/-- **The ring homomorphism `ℤ[ρ] → End(E)`**, `ω ↦ [ρ]`. -/
noncomputable def eisHom (hζ : ζ ^ 2 + ζ + 1 = 0) : EisInt →+* Hom W.toAffine W.toAffine :=
  (QuadraticAlgebra.lift ⟨rhoHom W hζ, rhoHom_mul_self W hζ⟩).toRingHom

theorem eisHom_apply (hζ : ζ ^ 2 + ζ + 1 = 0) (α : EisInt) :
    eisHom W hζ α = α.re • 1 + α.im • rhoHom W hζ := by
  simp [eisHom]

/-- **`ℤ[ρ]` acts faithfully**: `[α] = 0` gives `N(α) = [αᾱ] = 0` in `End(E)`, which has
characteristic zero. -/
theorem eisHom_injective (hζ : ζ ^ 2 + ζ + 1 = 0) : Function.Injective (eisHom W hζ) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  have hN : eisHom W hζ (algebraMap ℤ EisInt α.norm) = 0 := by
    rw [algebraMap_norm_eq_mul_star, map_mul, hα, zero_mul]
  rw [eq_intCast, map_intCast] at hN
  exact eq_zero_of_norm_eq_zero (by exact_mod_cast hN)

/-- **Complex multiplication by the Eisenstein integers** on `y² + a₃y = x³ + a₆` over a field
containing a root `ζ` of `X² + X + 1`: a TauCeti `CMAction` with `ω` acting by `[ρ]`. -/
noncomputable def eisCM (hζ : ζ ^ 2 + ζ + 1 = 0) : CMAction EisInt W.toAffine :=
  ⟨eisHom W hζ, eisHom_injective W hζ⟩

theorem eisCM_apply (hζ : ζ ^ 2 + ζ + 1 = 0) (α : EisInt) : eisCM W hζ α = eisHom W hζ α :=
  rfl

theorem eisCM_omega (hζ : ζ ^ 2 + ζ + 1 = 0) : eisCM W hζ ω = rhoHom W hζ := by
  simp [eisCM_apply, eisHom_apply]

/-! ### `[ρ]` on points -/

variable [DecidableEq L]

/-- **`[ρ](x, y) = (ζx, y)`**, from `Hom.pointMap_eq_iff` (the image of `P` is the reduction of the
tautological point at the place of `P`) and the pullback formulas. -/
theorem pointMap_rhoHom_some (hζ : ζ ^ 2 + ζ + 1 = 0) {x y : L} (h : W.toAffine.Nonsingular x y) :
    (rhoHom W hζ).pointMap (.some x y h) = .some (ζ * x) y (nonsingular_cube W hζ h) := by
  rw [rhoHom, Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _),
    Point.equivBaseChangeSelf_some, some_sub_baseChange_mem_polePoints_iff,
    coe_pointEquivDegreeOnePlace_some, CoordinatePullback.xCoord_tautologicalPoint,
    CoordinatePullback.yCoord_tautologicalPoint, rhoIsogeny_pullback_X, rhoIsogeny_pullback_root]
  refine ⟨?_, valuation_pointPlace_genericY_sub_lt_one _ h.1⟩
  rw [show algebraMap L W.toAffine.FunctionField ζ * genericX W.toAffine -
      algebraMap L W.toAffine.FunctionField (ζ * x) = algebraMap L W.toAffine.FunctionField ζ *
        (genericX W.toAffine - algebraMap L W.toAffine.FunctionField x) by rw [map_mul]; ring,
    Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (Place.algebraMap_mem_integers _ ζ))
    (valuation_pointPlace_genericX_sub_lt_one _ h.1)

/-- **`[ρ]` acts on points as `[ζ]`** (`cubeAut`, `EisensteinCM.lean`). -/
theorem pointMap_rhoHom (hζ : ζ ^ 2 + ζ + 1 = 0) (P : W.toAffine.Point) :
    (rhoHom W hζ).pointMap P = cubeAut W hζ P := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, Hom.pointMap_zero, cubeAut_zero]
  · rw [pointMap_rhoHom_some, cubeAut_some]

end Change

/-! ### On the Tate module: `T_ℓ[α] = T_ℓ(eisCM α)` -/

section Tate

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [IsJZeroNF W] [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
  {ζ : L} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- **`T_ℓ[ρ] = T_ℓ[ζ]`**: the endomorphism `[ρ]` induces `tateCube` on the Tate module. -/
theorem tateHom_rhoHom : tateHom ℓ (rhoHom (W⁄L) hζ) = tateCube W ℓ hζ := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  rw [coe_proj_tateCube, ← pointMap_rhoHom]
  simp only [tateHom_apply, TateModule.proj_map, TateModule.levelMap_apply, Hom.pointMapHom_apply]

/-- **The Eisenstein action on `T_ℓ` is `T_ℓ` of the `CMAction`**:
`tateEis = tateEnd ∘ eisCM`, so `T_ℓ[α]` (`EisensteinCM.lean`, built on points) is the image of the
endomorphism `[α] ∈ End(E)` under `End(E) → End_{ℤ_ℓ}(T_ℓ E)`. -/
theorem tateEis_eq_tateEnd_comp :
    tateEis W ℓ hζ = (tateEnd ℓ).comp (eisCM (W⁄L) hζ).toRingHom := by
  refine RingHom.ext fun α ↦ ?_
  rw [tateEis_apply, RingHom.comp_apply, CMAction.coe_toRingHom, eisCM_apply, eisHom_apply,
    map_add, map_zsmul, map_zsmul, map_one, tateEnd_apply, tateHom_rhoHom]

end Tate

/-! ### Geometric complex multiplication -/

section Geometric

/-- **A separably closed field with `3 ≠ 0` contains a root of `X² + X + 1`**: the polynomial is
separable, `(4/3)(X² + X + 1) − (1/3)(2X + 1)² = 1` (discriminant `−3`). -/
theorem exists_cubeRoot_of_isSepClosed {L : Type*} [Field L] [IsSepClosed L] (h3 : (3 : L) ≠ 0) :
    ∃ ζ : L, ζ ^ 2 + ζ + 1 = 0 := by
  have hc : (3 : L[X]) * C 3⁻¹ = 1 := by
    rw [show (3 : L[X]) = C 3 from (map_ofNat C 3).symm, ← Polynomial.C_mul, mul_inv_cancel₀ h3,
      C_1]
  have hd : derivative (X ^ 2 + X + 1 : L[X]) = 2 * X + 1 := by
    simp only [derivative_add, derivative_X_pow, derivative_X, derivative_one]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, add_zero, map_ofNat]
  have hsep : (X ^ 2 + X + 1 : L[X]).Separable := by
    rw [Polynomial.separable_def, hd]
    exact ⟨4 * C 3⁻¹, -(C 3⁻¹ * (2 * X + 1)), by linear_combination hc⟩
  have hdeg : (X ^ 2 + X + 1 : L[X]).degree ≠ 0 := by
    rw [show (X ^ 2 + X + 1 : L[X]).degree = 2 by compute_degree!]
    decide
  obtain ⟨z, hz⟩ := IsSepClosed.exists_root _ hdeg hsep
  exact ⟨z, by simpa using hz⟩

/-- **Every curve `y² + a₃y = x³ + a₆` has geometric complex multiplication** (the twin of TauCeti's
`hasGeometricCM_of_a₆_eq_zero`): over a separable closure the action `eisCM` is defined, and `ω`
does not act by an integer. -/
theorem hasGeometricCM_of_isJZeroNF {K : Type*} [Field K] (W : WeierstrassCurve K) [IsJZeroNF W]
    [W.IsElliptic] : W.HasGeometricCM := by
  have h3 : (3 : SeparableClosure K) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (SeparableClosure K)) 3]
    exact (_root_.map_ne_zero _).mpr (three_ne_zero_of_isElliptic W)
  obtain ⟨ζ, hζ⟩ := exists_cubeRoot_of_isSepClosed h3
  refine ⟨eisCM (W.baseChange (SeparableClosure K)) hζ ω,
    (TauCeti.CMAction.apply_mem_range_intCast_iff _).not.mpr ?_⟩
  rintro ⟨n, hn⟩
  simpa using congrArg QuadraticAlgebra.im hn

end Geometric

end TauTrack.HodgeRho
