import TauTrack.HodgeRho.LocalInertia
import TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.NegOne.Ramification
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Extension
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.NumberTheory.LocalField.Eisenstein.PowerBasis
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Local property (iv) at `2`: inertia acts on `V_ℓ(E_i)` through a quartic twist

LocalInertia reduced `dim (⋀⁴ V_ℓ)^{I_2} = 20` to its local property (iv): an element of inertia
at `2` that fixes `i` and acts on `V_ℓ(E_i)`, `E_i : y² = x³ − x`, by neither `1` nor `−1`. This
file proves (iv) for every prime `ℓ ≠ 2`.

## The argument

Over `ℚ₂(i)` let `δ⁴ = 1 + 2i`. The change of variables `u = (1 + i)/δ`, `r = 1/δ²`, `s = i/δ`,
`t = (1 + 3i)/δ³` carries `E_i` to the model `W' = [1 + i, −2i, 1 − 2i, −2 + i, 1 + i]` over
`ℤ₂[i]`, of discriminant `−(1 + 2i)³`, a unit (`Cδ_smul`, `isUnit_W2_Δ`). By TauCeti's good
reduction step, inertia `I(ℚ₂(i))` fixes the points of `W'` of odd order; read on `E_i` this says
`σx = (δ/σδ)²x` and `σy = (δ/σδ)³y` (`act_some`). When `σ` moves `δ² = √(1 + 2i)`, `(δ/σδ)² = −1`
and `σ` acts on `E_i[n]`, `n` odd, as the automorphism `[±i] : (x, y) ↦ (−x, ±iy)`, the element of
`μ₄ ⊂ Q₈ ⊂ Aut(Ẽ)` that commutes with the complex multiplication; so `σ² = [−1]`
(`glob_sq_neg`).

Such a `σ` exists (`exists_inertia_moves`): `y = (√(1 + 2i) − i)/(1 + i)` is a root of the
Eisenstein polynomial `X² + (1 + i)X + (i − 1)`, so `ℚ₂(i)(y)` has ramification index `2` and is
not fixed by inertia. Through `K̄₂ ≅ ℚ̄₂` (`phi`) the element `σ` becomes `tr σ ∈ I(ℚ₂)`
(TauCeti's `RingEquiv.mem_inertiaSubgroup_iff_of_semiconj`), and `g = glob (tr σ) ∈ inertiaAt 2`
fixes `i`, since `σ` fixes `ℚ₂(i)`.

## Main results

* `act_some`: **inertia of `ℚ₂(i)` acts on `E_i[n]`, `n` odd, through the quartic twist.**
* `exists_inertia_moves`: **inertia of `ℚ₂(i)` moves `√(1 + 2i)`.**
* `glob_sq_neg`: **`g² = [−1]` on `E_i(ℚ̄)[n]`, `n` odd.**
* `tate_sq_neg`, `rhoI_mul_self`, `rhoI_ne`: **`ρ_i(g)² = −1`, so `ρ_i(g) ≠ ±1`.**
* `hdiag_two`: **local property (iv) at `2`.**
* `finrank_inertia_two_actual`: **`dim (⋀⁴ V_ℓ)^{I_2} = 20` for the actual inertia group at
  `2`**, `ℓ ≠ 2`, with all four local properties discharged.

The classical route is Serre–Tate: after good reduction over a finite extension, inertia acts on
`V_ℓ` through `Aut(Ẽ) ≅ SL₂(𝔽₃)`, with image `Q₈` (Kraus). The explicit twist replaces the
comparison with `Aut(Ẽ)`, and the Eisenstein polynomial replaces the computation of the image of
inertia.

Classical sources: Serre–Tate, *Good reduction of abelian varieties* (1968), §2; Silverman,
*The Arithmetic of Elliptic Curves*, VII §7 and X §5 (twists); Kraus, *Sur le défaut de
semi-stabilité des courbes elliptiques à réduction additive* (1990); Serre, *Local Fields*, I §6
(Eisenstein polynomials).
-/

open Module TauCeti WeierstrassCurve ValuativeRel IsLocalRing Polynomial
open scoped Classical TensorProduct IntermediateField

namespace TauTrack.HodgeRho.InertiaTwist

open LocalFrobenius LocalInertia DyadicSqrtNegOne

local notation "Qbar" => AlgebraicClosure ℚ
local notation "K2" => DyadicSqrtNegOne
local notation "K2bar" => AlgebraicClosure DyadicSqrtNegOne

theorem i_sq : (i : K2) ^ 2 = -1 := by simp [i, QuadraticAlgebra.omega_pow_two_eq_add]

/-- `i` in the integer ring of `ℚ₂(i)`. -/
noncomputable def iO : 𝒪[K2] := integerOneAddI - 1

theorem coe_iO : (iO : K2) = i := by simp [iO]

theorem iO_sq : iO ^ 2 = -1 := Subtype.ext (by simp [coe_iO, i_sq])

/-- **The good model** `[1 + i, −2i, 1 − 2i, −2 + i, 1 + i]` over `ℤ₂[i]`. -/
noncomputable def W2 : WeierstrassCurve 𝒪[K2] := ⟨1 + iO, -2 * iO, 1 - 2 * iO, -2 + iO, 1 + iO⟩

theorem W2_Δ : W2.Δ = -(1 + 2 * iO) ^ 3 := by
  simp only [W2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination (5 * iO ^ 5 - 67 * iO ^ 4 + 551 * iO ^ 3 - 608 * iO ^ 2 + 639 * iO - 592) *
    iO_sq

theorem integerOneAddI_mem : integerOneAddI ∈ maximalIdeal 𝒪[K2] :=
  (mem_maximalIdeal _).2 irreducible_integerOneAddI.not_isUnit

theorem two_eq : (2 : 𝒪[K2]) = -iO * integerOneAddI * integerOneAddI := by
  have h : integerOneAddI = iO + 1 := by simp [iO]
  rw [h]
  linear_combination (iO + 2) * iO_sq

theorem isUnit_one_add_two_iO : IsUnit (1 + 2 * iO) := by
  refine (notMem_maximalIdeal (R := 𝒪[K2])).1 fun h ↦ (maximalIdeal.isMaximal 𝒪[K2]).ne_top ?_
  have h2 : (2 : 𝒪[K2]) ∈ maximalIdeal 𝒪[K2] := by
    rw [two_eq]
    exact Ideal.mul_mem_left _ _ integerOneAddI_mem
  have h1 : (1 : 𝒪[K2]) ∈ maximalIdeal 𝒪[K2] := by
    have := Ideal.sub_mem _ h (Ideal.mul_mem_right iO _ h2)
    simp at this
  exact (Ideal.eq_top_iff_one _).2 h1

theorem isUnit_W2_Δ : IsUnit W2.Δ := by
  rw [W2_Δ]
  exact (isUnit_one_add_two_iO.pow 3).neg

instance : IsIntegral 𝒪[K2] (W2⁄K2) := ⟨⟨W2, rfl⟩⟩

theorem integralModel_W2 : integralModel 𝒪[K2] (W2⁄K2) = W2 :=
  WeierstrassCurve.map_injective (IsFractionRing.injective 𝒪[K2] K2)
    (baseChange_integralModel_eq 𝒪[K2] (W2⁄K2))

instance : (integralModel 𝒪[K2] (W2⁄K2)).IsElliptic := by
  rw [integralModel_W2]
  exact ⟨isUnit_W2_Δ⟩

/-! ### The quartic twist -/

theorem iota_sq : (algebraMap K2 K2bar i) ^ 2 = -1 := by
  rw [← map_pow, i_sq, map_neg, map_one]

theorem one_add_two_i_ne : (1 + 2 * i : K2) ≠ 0 := by
  simpa using oneAddTwoI.ne_zero

theorem one_add_iota_ne : (1 + algebraMap K2 K2bar i) ≠ 0 := by
  intro h
  have h2 := iota_sq
  rw [show algebraMap K2 K2bar i = -1 by linear_combination h] at h2
  norm_num at h2

section Twist

variable {δ : K2bar} (hδ : δ ^ 4 = algebraMap K2 K2bar (1 + 2 * i))
include hδ

theorem delta_ne : δ ≠ 0 := by
  rintro rfl
  have h := hδ.symm
  rw [zero_pow (by norm_num), map_eq_zero_iff _ (algebraMap K2 K2bar).injective] at h
  exact one_add_two_i_ne h

/-- **The change of variables `E_i ≅ W'` over `ℚ₂(i, δ)`**, `δ⁴ = 1 + 2i`:
`u = (1 + i)/δ`, `r = 1/δ²`, `s = i/δ`, `t = (1 + 3i)/δ³`. -/
noncomputable def Cδ : VariableChange K2bar where
  u := Units.mk0 ((1 + algebraMap K2 K2bar i) / δ)
    (div_ne_zero one_add_iota_ne (delta_ne hδ))
  r := 1 / δ ^ 2
  s := algebraMap K2 K2bar i / δ
  t := (1 + 3 * algebraMap K2 K2bar i) / δ ^ 3

omit hδ in
theorem alg_iO : algebraMap 𝒪[K2] K2bar iO = algebraMap K2 K2bar i := by
  rw [IsScalarTower.algebraMap_apply 𝒪[K2] K2 K2bar, ← coe_iO]
  rfl

theorem Cδ_smul : Cδ hδ • ((CurveX3SubX.curve ℚ)⁄K2bar) = (W2⁄K2)⁄K2bar := by
  have hι := iota_sq
  have hδ0 := delta_ne hδ
  have hπ := one_add_iota_ne
  have hδ' : δ ^ 4 = 1 + 2 * algebraMap K2 K2bar i := by
    rw [hδ, map_add, map_one, map_mul, map_ofNat]
  ext <;> simp [Cδ, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, W2, alg_iO, map_ofNat] <;> generalize algebraMap K2 K2bar i = ι at * <;>
    field_simp
  · linear_combination (-1) * hι
  · linear_combination (2 * ι + 3) * hι
  · linear_combination (2 * ι ^ 2 + 5 * ι + 1) * hι
  · linear_combination (-1) * hδ' + (-ι ^ 3 - 2 * ι ^ 2 + 3 * ι + 4) * hι
  · linear_combination (-1) * hδ' +
      (-ι ^ 5 - 7 * ι ^ 4 - 20 * ι ^ 3 - 28 * ι ^ 2 - 15 * ι - 2) * hι

/-- **The transport `W'(K̄₂) ≅ E_i(K̄₂)`** along `Cδ`. -/
noncomputable def eδ :
    ((W2⁄K2)⁄K2bar).toAffine.Point ≃+ ((CurveX3SubX.curve ℚ)⁄K2bar).toAffine.Point :=
  (ptCast (Cδ_smul hδ).symm).trans (Affine.Point.addEquivVariableChange _ (Cδ hδ))

/-- **Inertia acts on `E_i[n]` through the quartic twist**: for `σ ∈ I(K̄₂/ℚ₂(i))` and a point
`(x, y)` of order prime to `2`, `σx = (δ/σδ)²x` and `σy = (δ/σδ)³y`. -/
theorem act_some {σ : K2bar ≃ₐ[K2] K2bar} (hσ : σ ∈ inertiaSubgroup K2) {n : ℕ}
    (hn : (n : 𝓀[K2]) ≠ 0) {x y : K2bar}
    (h : ((CurveX3SubX.curve ℚ)⁄K2bar).toAffine.Nonsingular x y)
    (hP : n • Affine.Point.some x y h = 0) :
    σ x = (δ / σ δ) ^ 2 * x ∧ σ y = (δ / σ δ) ^ 3 * y := by
  obtain ⟨Q, hQ⟩ := (eδ hδ).surjective (.some x y h)
  have hQ0 : n • Q = 0 := (eδ hδ).injective (by rw [map_nsmul, hQ, hP, map_zero])
  have hfix := Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure (W := W2⁄K2) hn
    hσ (P := Q) (by rw [hQ0, map_zero])
  have hδ0 := delta_ne hδ
  have hσδ : σ δ ≠ 0 := (map_ne_zero_iff _ σ.injective).2 hδ0
  have hι : σ (algebraMap K2 K2bar i) = algebraMap K2 K2bar i := σ.commutes i
  cases Q with
  | zero =>
    rw [show (Affine.Point.zero : ((W2⁄K2)⁄K2bar).toAffine.Point) = 0 from rfl, map_zero] at hQ
    exact absurd hQ (by simp)
  | some x' y' h' =>
    simp only [eδ, AddEquiv.trans_apply, ptCast_some, Affine.Point.coe_addEquivVariableChange,
      Affine.Point.equivVariableChange_some, Affine.Point.some.injEq] at hQ
    simp only [Affine.Point.map_some, Affine.Point.some.injEq, AlgEquiv.toAlgHom_apply] at hfix
    obtain ⟨rfl, rfl⟩ := hQ
    simp only [Cδ, Units.val_mk0, map_add, map_mul, map_div₀, map_pow, map_one, map_ofNat, hι,
      hfix.1, hfix.2]
    generalize σ δ = δ' at *
    generalize algebraMap K2 K2bar i = ι at *
    constructor <;> field_simp

end Twist

/-! ### An inertia element moving `√(1 + 2i)` -/

theorem isUnit_iO : IsUnit iO := IsUnit.of_mul_eq_one (-iO) (by linear_combination -iO_sq)

/-- `i − 1 = i(1 + i)` is a uniformizer of `ℚ₂(i)`. -/
theorem irreducible_iO_sub_one : Irreducible (iO - 1) := by
  have h : iO - 1 = iO * integerOneAddI := by
    rw [show integerOneAddI = iO + 1 by simp [iO]]
    linear_combination -iO_sq
  rw [h]
  exact (irreducible_isUnit_mul isUnit_iO).2 irreducible_integerOneAddI

/-- **`ℚ₂(i, √(1 + 2i))/ℚ₂(i)` is ramified**: inertia moves `√(1 + 2i)`. Our argument: `y =
(s − i)/(1 + i)` is a root of the Eisenstein polynomial `X² + (1 + i)X + (i − 1)`, so
`ℚ₂(i)(y)` has ramification index `2`; were `s` fixed by inertia, so would `y` be, and
`ℚ₂(i)(y)` would be unramified. -/
theorem exists_inertia_moves {s : K2bar} (hs : s ^ 2 = algebraMap K2 K2bar (1 + 2 * i)) :
    ∃ σ : K2bar ≃ₐ[K2] K2bar, σ ∈ inertiaSubgroup K2 ∧ σ s ≠ s := by
  by_contra! h
  have hι := iota_sq
  have hπ := one_add_iota_ne
  set y : K2bar := (s - algebraMap K2 K2bar i) / (1 + algebraMap K2 K2bar i) with hy_def
  set E := K2⟮y⟯
  have hint : IsIntegral K2 y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional K2 E := IntermediateField.adjoin.finiteDimensional hint
  let := algebraicExtensionValuativeRel K2 E
  let := algebraicExtensionNormedFieldTopology K2 E
  have := finiteExtension_isNonarchimedeanLocalField K2 E
  have := algebraicExtension_valuativeExtension K2 E
  have hle : inertiaSubgroup K2 ≤ E.fixingSubgroup := by
    refine (IntermediateField.le_fixedField_iff_le_fixingSubgroup (inertiaSubgroup K2) E).1
      (IntermediateField.adjoin_simple_le_iff.2 ((IntermediateField.mem_fixedField_iff _ _).2
        fun σ hσ ↦ ?_))
    simp only [hy_def, map_div₀, map_sub, map_add, map_one, h σ hσ, AlgEquiv.commutes]
  have he := (isUnramified_iff_ramificationIndex_eq_one K2 E).1
    ((inertiaSubgroup_le_fixingSubgroup_iff E).1 hle)
  have hf : (X ^ 2 + C integerOneAddI * X + C (iO - 1) : 𝒪[K2][X]).IsEisensteinAt 𝓂[K2] :=
    isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible integerOneAddI_mem
      irreducible_iO_sub_one le_rfl
  have hy : y ^ 2 + (1 + algebraMap K2 K2bar i) * y + (algebraMap K2 K2bar i - 1) = 0 := by
    have hs' : s ^ 2 = 1 + 2 * algebraMap K2 K2bar i := by
      rw [hs, map_add, map_one, map_mul, map_ofNat]
    rw [hy_def]
    field_simp
    linear_combination hs' + s * hι
  set g := IntermediateField.AdjoinSimple.gen K2 y
  have hg : g ^ 2 + algebraMap K2 E ((integerOneAddI : 𝒪[K2]) : K2) * g +
      algebraMap K2 E ((iO - 1 : 𝒪[K2]) : K2) = 0 := by
    apply Subtype.ext
    simpa [g, coe_iO, ← IsScalarTower.algebraMap_apply] using hy
  have hgi : IsIntegral 𝒪[K2] g := by
    refine ⟨X ^ 2 + C integerOneAddI * X + C (iO - 1), by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
    exact hg
  let ξ : 𝒪[E] := ⟨g, (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation K2)) _).mp hgi⟩
  have hroot : ((X ^ 2 + C integerOneAddI * X + C (iO - 1) : 𝒪[K2][X]).map
      (algebraMap 𝒪[K2] 𝒪[E])).IsRoot ξ := by
    apply Subtype.ext
    simpa [ξ, Valuation.HasExtension.val_algebraMap] using hg
  have h2 := ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top _ hf ξ hroot
    (IntermediateField.adjoin_adjoinSimple_gen_eq_top y)
  have hdeg : (X ^ 2 + C integerOneAddI * X + C (iO - 1) : 𝒪[K2][X]).natDegree = 2 := by
    compute_degree!
  omega

/-! ### Transport to `ℚ̄₂` and `ℚ̄` -/

/-- The `ℚ₂`-algebra structure of `ℚ₂(i)`, named so that instance search does not detour through
`FinitePadicExtension`. -/
noncomputable local instance (priority := high) algK2 : Algebra ℚ_[2] K2 :=
  QuadraticAlgebra.instAlgebra

instance : IsAlgClosure ℚ_[2] K2bar := by
  have : Algebra.IsAlgebraic ℚ_[2] K2bar := Algebra.IsAlgebraic.trans ℚ_[2] K2 K2bar
  exact ⟨inferInstance, inferInstance⟩

/-- `K̄₂ ≅ ℚ̄₂` over `ℚ₂`. -/
noncomputable def phi : K2bar ≃ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2] := IsAlgClosure.equiv ℚ_[2] _ _

/-- `σ ∈ Gal(K̄₂/ℚ₂(i))`, read in `Gal(ℚ̄₂/ℚ₂)` through `phi`. -/
noncomputable def tr (σ : K2bar ≃ₐ[K2] K2bar) : Gal(AlgebraicClosure ℚ_[2]/ℚ_[2]) :=
  phi.symm.trans ((σ.restrictScalars ℚ_[2]).trans phi)

theorem tr_mem {σ : K2bar ≃ₐ[K2] K2bar} (hσ : σ ∈ inertiaSubgroup K2) :
    tr σ ∈ inertiaSubgroup ℚ_[2] :=
  (phi.toRingEquiv.mem_inertiaSubgroup_iff_of_semiconj (τ := σ) (σ := tr σ)
    fun z ↦ by simp [tr]).2 hσ

/-- The embedding `ℚ̄ → K̄₂`: `iota` followed by `phi⁻¹`. -/
noncomputable def jj : Qbar →ₐ[ℚ] K2bar :=
  (phi.symm.toAlgHom.restrictScalars ℚ).comp (iota (p := 2))

theorem jj_glob (σ : K2bar ≃ₐ[K2] K2bar) (x : Qbar) : jj (glob (tr σ) x) = σ (jj x) := by
  simp [jj, iota_glob, tr]

/-! ### `g² = −1` on `E_i[n]` -/

/-- An element squaring to `−1` is `±i`, so `Gal(K̄₂/ℚ₂(i))` fixes it. -/
theorem fix_of_sq (σ : K2bar ≃ₐ[K2] K2bar) {c : K2bar} (hc : c ^ 2 = -1) : σ c = c := by
  have hι := iota_sq
  have h : (c - algebraMap K2 K2bar i) * (c + algebraMap K2 K2bar i) = 0 := by
    linear_combination hc - hι
  rcases mul_eq_zero.1 h with h | h
  · rw [sub_eq_zero.1 h, σ.commutes]
  · rw [eq_neg_of_add_eq_zero_left h, map_neg, σ.commutes]

/-- **An inertia element moving `√(1 + 2i)` squares to `−1` on `E_i[n]`, `n` odd**: if
`σ ∈ I(ℚ₂(i))` moves `δ²`, then `g = glob(tr σ)` satisfies `g²P = −P`. -/
theorem glob_sq_neg {δ : K2bar} (hδ : δ ^ 4 = algebraMap K2 K2bar (1 + 2 * i))
    {σ : K2bar ≃ₐ[K2] K2bar} (hσ : σ ∈ inertiaSubgroup K2) (hσδ : σ (δ ^ 2) ≠ δ ^ 2) {n : ℕ}
    (hn : (n : 𝓀[K2]) ≠ 0) {P : ((CurveX3SubX.curve ℚ)⁄Qbar).toAffine.Point} (hP : n • P = 0) :
    Affine.Point.map (glob (tr σ)).toAlgHom (Affine.Point.map (glob (tr σ)).toAlgHom P) = -P := by
  have hδ0 := delta_ne hδ
  have hσδ0 : σ δ ≠ 0 := (map_ne_zero_iff _ σ.injective).2 hδ0
  have hneg : σ δ ^ 2 = -δ ^ 2 := by
    have h4 : σ (δ ^ 2) ^ 2 = (δ ^ 2) ^ 2 := by
      rw [← map_pow, ← pow_mul, hδ, AlgEquiv.commutes]
    rw [← map_pow]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 h4).resolve_left hσδ
  have hc2 : (δ / σ δ) ^ 2 = -1 := by
    rw [div_pow, hneg, div_neg, div_self (pow_ne_zero 2 hδ0)]
  have hc3 : σ ((δ / σ δ) ^ 3) = (δ / σ δ) ^ 3 := by
    rw [map_pow, fix_of_sq σ hc2]
  cases P with
  | zero => rfl
  | some x y h =>
    have hP' := congrArg (Affine.Point.map jj) hP
    rw [map_nsmul, map_zero, Affine.Point.map_some] at hP'
    obtain ⟨hx, hy⟩ := act_some hδ hσ hn _ hP'
    rw [hc2] at hx
    have hinj : Function.Injective (jj : Qbar → K2bar) := jj.injective
    simp only [Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq,
      AlgEquiv.toAlgHom_apply]
    constructor
    · rw [← hinj.eq_iff, jj_glob, jj_glob, hx, map_mul, map_neg, map_one, hx]
      ring
    · have hneg' : jj (((CurveX3SubX.curve ℚ)⁄Qbar).toAffine.negY x y) = -jj y := by
        simp [Affine.negY, CurveX3SubX.curve]
      rw [← hinj.eq_iff, jj_glob, jj_glob, hy, map_mul, hc3, hy, hneg']
      linear_combination ((δ / σ δ) ^ 4 - (δ / σ δ) ^ 2 + 1) * jj y * hc2

/-- `2 = 0` in the residue field of `ℚ₂(i)`, so odd integers are nonzero there. -/
theorem natCast_ne_zero_of_odd {m : ℕ} (hm : Odd m) : (m : 𝓀[K2]) ≠ 0 := by
  obtain ⟨t, rfl⟩ := hm
  have h2 : (2 : 𝓀[K2]) = 0 := by
    rw [← map_ofNat (residue 𝒪[K2]) 2, residue_eq_zero_iff, two_eq]
    exact Ideal.mul_mem_left _ _ integerOneAddI_mem
  push_cast
  rw [h2, zero_mul, zero_add]
  exact one_ne_zero

/-! ### The Tate module -/

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type*) [Field k] [Algebra ℤ_[ℓ] k]

/-- If `g² = −1` on every `ℓ`-power torsion point, then `ρ(g)² = −1` on `T_ℓ`. -/
theorem tate_sq_neg (E : WeierstrassCurve ℚ) (g : Qbar ≃ₐ[ℚ] Qbar)
    (h : ∀ n, ∀ P : (E⁄Qbar).toAffine.Point, (ℓ ^ n) • P = 0 →
      Affine.Point.map g.toAlgHom (Affine.Point.map g.toAlgHom P) = -P) :
    E.tateModuleGaloisRepresentation ℓ g * E.tateModuleGaloisRepresentation ℓ g = -1 := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, coe_proj_tateModuleGaloisRepresentation,
    coe_proj_tateModuleGaloisRepresentation, LinearMap.neg_apply, one_apply_eq_self, map_neg]
  exact h n _ (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n x).2)

open FourfoldGalois in
/-- `ρ_i(g)² = −1` from `g² = −1` on `E_i[ℓ^∞]`. -/
theorem rhoI_mul_self {g : Qbar ≃ₐ[ℚ] Qbar}
    (h : ∀ n, ∀ P : ((CurveX3SubX.curve ℚ)⁄Qbar).toAffine.Point, (ℓ ^ n) • P = 0 →
      Affine.Point.map g.toAlgHom (Affine.Point.map g.toAlgHom P) = -P) :
    rhoI ℓ k g * rhoI ℓ k g = -1 := by
  rw [rhoI, ← LinearMap.baseChange_mul, tate_sq_neg ℓ _ g h, LinearMap.baseChange_neg,
    LinearMap.baseChange_one]

open FourfoldGalois in
/-- An endomorphism of `V_i` squaring to `−1` is neither `1` nor `−1`. -/
theorem rhoI_ne [CharZero k] {g : Qbar ≃ₐ[ℚ] Qbar} (hg : rhoI ℓ k g * rhoI ℓ k g = -1) :
    rhoI ℓ k g ≠ 1 ∧ rhoI ℓ k g ≠ -1 := by
  have key (v : Vi ℓ k) (h2 : v = -v) : v = 0 := by
    have h3 : (2 : k) • v = 0 := by rw [two_smul]; nth_rw 1 [h2]; exact neg_add_cancel v
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have : Nontrivial (Vi ℓ k) := Module.nontrivial_of_finrank_pos (by rw [finrank_Vi]; norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : Vi ℓ k)
  have hgv := LinearMap.congr_fun hg v
  rw [mul_apply_eq_comp, LinearMap.neg_apply, one_apply_eq_self] at hgv
  refine ⟨fun h ↦ hv (key v ?_), fun h ↦ hv (key v ?_)⟩ <;>
    simpa only [h, LinearMap.neg_apply, one_apply_eq_self, neg_neg] using hgv

open FourfoldGalois in
/-- **Local property (iv) at `2`**: an element `g` of inertia at `2` fixes `i` and acts on `V_i`
by neither `1` nor `−1`; indeed `ρ_i(g)² = −1`. Here `g` comes from an inertia element of
`ℚ₂(i)` moving `√(1 + 2i)`, which acts on `E_i[n]`, `n` odd, through the quartic twist. -/
theorem hdiag_two [CharZero k] (hℓ : ℓ ≠ 2) {ξ : Qbar} (hξ : IsPrimitiveRoot ξ 12) :
    ∃ σ ∈ inertiaAt 2, σ (ξ ^ 3) = ξ ^ 3 ∧ rhoI ℓ k σ ≠ 1 ∧ rhoI ℓ k σ ≠ -1 := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K2 K2bar (1 + 2 * i))
    (by norm_num : 0 < 4)
  obtain ⟨σ, hσ, hmove⟩ := exists_inertia_moves (s := δ ^ 2) (by rw [← pow_mul, hδ])
  have hodd (n : ℕ) : Odd (ℓ ^ n) := (Nat.Prime.odd_of_ne_two Fact.out hℓ).pow
  refine ⟨glob (tr σ), ⟨tr σ, tr_mem hσ, rfl⟩, ?_, rhoI_ne ℓ k (rhoI_mul_self ℓ k
    fun n P hP ↦ glob_sq_neg hδ hσ hmove (natCast_ne_zero_of_odd (hodd n)) hP)⟩
  have hinj : Function.Injective (jj : Qbar → K2bar) := jj.injective
  have h6 : ξ ^ 3 * ξ ^ 3 = -1 := by
    rw [← pow_add]
    exact (hξ.pow_of_dvd (by norm_num) (by norm_num : 6 ∣ 12)).eq_neg_one_of_two_right
  rw [← hinj.eq_iff, jj_glob]
  exact fix_of_sq σ (by rw [sq, ← map_mul, h6, map_neg, map_one])

open FourfoldGalois InertiaInvariants CMEigenbasis in
/-- **`dim (⋀⁴ V_ℓ)^{I_2} = 20` for the actual inertia group at `2`**, `ℓ ≠ 2`, with all four
local properties discharged: LocalInertia's `finrank_inertia_two_glob` with (iv) from
`hdiag_two`. -/
theorem finrank_inertia_two_actual [CharZero k] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12} {li : k}
    {ei : Basis (Fin 2) k (Vi ℓ k)} (hli : li ^ 2 = -1)
    (hei : IsEigenbasis (cmI ℓ hξ k) li (-li) ei) (er : Basis (Fin 2) k (Vr ℓ k)) (hℓ : ℓ ≠ 2) :
    finrank k (fixed4 (galV ℓ k) (inertiaAt 2)) = 20 :=
  finrank_inertia_two_glob hli hei er hℓ (hdiag_two ℓ k hℓ hξ)

end TauTrack.HodgeRho.InertiaTwist
