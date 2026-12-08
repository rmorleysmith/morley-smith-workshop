import TauTrack.HodgeRho.InertiaTwistTwo
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Local property (iv) at `3`: inertia acts on `V_ℓ(E_ρ)` through a sextic twist

LocalInertia reduced `dim (⋀⁴ V_ℓ)^{I_3} = 20` to its local property (iv): an element of inertia
at `3` that fixes `ρ` and acts on `V_ℓ(E_ρ)`, `E_ρ : y² + y = x³`, by neither `1` nor `−1`. This
file proves (iv) for every prime `ℓ ≠ 3`.

## The argument

Let `K₃ = ℚ₃(λ)`, `λ² = −3` (`K3`, with `λ` a uniformizer, `irreducible_lamO`), and over it
let `β³ = η² = 4λ³`. The change of variables `u = λβ/η`, `r = −λ/β`, `s = 0`, `t = −1/2`
carries `E_ρ` to the model `W' : y² = x³ + λx² − x` over `ℤ₃[ρ]`, of discriminant `16`, a unit
(`C3_smul`, `isUnit_W3_Δ`). By TauCeti's good reduction step, inertia `I(K₃)` fixes the points
of `W'` of order prime to `3`; read on `E_ρ` this says `σx = (β/σβ)x` and
`σy + 1/2 = (η/ση)(y + 1/2)` (`act_some3`). Here `ω = β/σβ` is a cube root of unity and
`η/ση = ±1`, so `σ` acts on `E_ρ[n]` as `[ω] : (x, y) ↦ (ωx, y)` or as `−[ω]`, an element of the
order-`6` group `μ₆ ⊂ Aut(Ẽ)` (`glob_eq_cube`, `glob_eq_neg_cube`). When `σ` moves `β`, `ω` is
primitive, and the element `±[ω]` has order `3` or `6`: it is not `±1`.

Such a `σ` exists (`exists_inertia_moves3`): `z = λ²/(β − λ)` is a root of the Eisenstein cubic
`X³ − λX² − λ²X + λ`, so `K₃(z)` has ramification index `3` and is not fixed by inertia. Through
`K̄₃ ≅ ℚ̄₃` (`phi3`) the element `σ` becomes `tr3 σ ∈ I(ℚ₃)`, and `g = glob (tr3 σ) ∈ inertiaAt 3`
fixes `ρ`, since the cube roots of unity lie in `K₃` (`fix_of_cube`).

## Main results

* `irreducible_lamO`, `isUnit_W3_Δ`: **`ℚ₃(√−3)` and the good model `W'` of `E_ρ`.**
* `act_some3`: **inertia of `ℚ₃(√−3)` acts on `E_ρ[n]`, `3 ∤ n`, through the sextic twist.**
* `exists_inertia_moves3`: **inertia of `ℚ₃(√−3)` moves `∛(4λ³)`.**
* `tate_eq_cube`, `tate_eq_neg_cube`: **`ρ_ρ(g) = ±T_ℓ[ζ]`**, `ζ` a primitive cube root of unity.
* `hdiag_three`: **local property (iv) at `3`.**
* `finrank_inertia_three_actual`: **`dim (⋀⁴ V_ℓ)^{I_3} = 20` for the actual inertia group at
  `3`**, `ℓ ≠ 3`, with all four local properties discharged.

The classical route is Serre–Tate: after good reduction over a finite extension, inertia acts on
`V_ℓ` through `Aut(Ẽ)`; the inertia of `ℚ₃(ρ)` has image `μ₆` (Kraus). The
explicit twist replaces the comparison with `Aut(Ẽ)`, and the Eisenstein cubic replaces the
computation of the image of inertia.

Classical sources: Serre–Tate, *Good reduction of abelian varieties* (1968), §2; Silverman,
*The Arithmetic of Elliptic Curves*, VII §7 and X §5 (twists); Kraus, *Sur le défaut de
semi-stabilité des courbes elliptiques à réduction additive* (1990); Serre, *Local Fields*, I §6
(Eisenstein polynomials).
-/

open Module TauCeti WeierstrassCurve ValuativeRel IsLocalRing Polynomial
open scoped Classical TensorProduct IntermediateField

namespace TauTrack.HodgeRho.InertiaTwist

open LocalFrobenius LocalInertia

local notation "Qbar" => AlgebraicClosure ℚ

/-! ### The local field `ℚ₃(√−3)` -/

/-- **`ℚ₃(√−3) = ℚ₃(ρ)`**, obtained by adjoining a root of `X² + 3` to `ℚ₃`. -/
def K3 : Type := AdjoinRoot (X ^ 2 - C (-3) : ℚ_[3][X])

local notation "K3bar" => AlgebraicClosure K3

namespace K3

instance fact_irreducible : Fact (Irreducible (X ^ 2 - C (-3) : ℚ_[3][X])) :=
  ⟨by
    have h := X_pow_sub_C_irreducible_of_irreducible (R := ℤ_[3]) (K := ℚ_[3])
      (PadicInt.prime_p (p := 3)).neg.irreducible two_ne_zero
    rw [map_neg, map_natCast, Nat.cast_ofNat] at h
    exact h⟩

noncomputable instance : Field K3 :=
  inferInstanceAs (Field (AdjoinRoot (X ^ 2 - C (-3) : ℚ_[3][X])))

noncomputable instance : Algebra ℚ_[3] K3 :=
  inferInstanceAs (Algebra ℚ_[3] (AdjoinRoot (X ^ 2 - C (-3) : ℚ_[3][X])))

noncomputable def powerBasis : PowerBasis ℚ_[3] K3 :=
  AdjoinRoot.powerBasis (Fact.out : Irreducible (X ^ 2 - C (-3) : ℚ_[3][X])).ne_zero

instance : FiniteDimensional ℚ_[3] K3 := powerBasis.finite

instance : CharZero K3 := charZero_of_injective_algebraMap (algebraMap ℚ_[3] K3).injective

noncomputable instance : ValuativeRel K3 := algebraicExtensionValuativeRel ℚ_[3] K3

noncomputable instance : TopologicalSpace K3 := algebraicExtensionNormedFieldTopology ℚ_[3] K3

instance : ValuativeExtension ℚ_[3] K3 := algebraicExtension_valuativeExtension ℚ_[3] K3

instance : IsNonarchimedeanLocalField K3 := finiteExtension_isNonarchimedeanLocalField ℚ_[3] K3

/-- `λ = √−3`, the class of `X`. -/
noncomputable def lam : K3 := AdjoinRoot.root (X ^ 2 - C (-3) : ℚ_[3][X])

theorem lam_sq : lam ^ 2 = -3 :=
  (AdjoinRoot.root_X_pow_sub_C_pow 2 (-3 : ℚ_[3])).trans
    ((map_neg _ _).trans (congrArg _ (map_ofNat _ 3)))

theorem adjoin_lam_eq_top : ℚ_[3]⟮lam⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _

theorem integral_lam : IsIntegral 𝒪[ℚ_[3]] lam :=
  ⟨X ^ 2 - C (-3), by monicity!, by simp [map_ofNat, lam_sq]⟩

/-- `λ` in the integer ring. -/
noncomputable def lamO : 𝒪[K3] :=
  ⟨lam, (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation ℚ_[3])) _).1 integral_lam⟩

@[simp] theorem coe_lamO : (lamO : K3) = lam := rfl

@[simp] theorem coe_three : ((3 : 𝒪[K3]) : K3) = 3 := map_ofNat (Subring.subtype 𝒪[K3]) 3

theorem lamO_sq : lamO ^ 2 = -3 := Subtype.ext (by simp [lam_sq])

theorem irreducible_neg_three : Irreducible (-3 : 𝒪[ℚ_[3]]) := by
  have h := (irreducible_mul_isUnit (isUnit_one.neg (α := 𝒪[ℚ_[3]]))).2
    (Padic.irreducible_natCast_self 3)
  rwa [Nat.cast_ofNat, mul_neg_one] at h

theorem isEisensteinAt_lam : (X ^ 2 - C (-3) : 𝒪[ℚ_[3]][X]).IsEisensteinAt 𝓂[ℚ_[3]] :=
  isEisensteinAt_X_pow_sub_C_of_irreducible irreducible_neg_three (by norm_num)

theorem isRoot_lamO :
    ((X ^ 2 - C (-3) : 𝒪[ℚ_[3]][X]).map (algebraMap 𝒪[ℚ_[3]] 𝒪[K3])).IsRoot lamO := by
  apply Subtype.ext
  simp [map_ofNat, lam_sq]

/-- **`λ = √−3` is a uniformizer of `ℚ₃(√−3)`.** -/
theorem irreducible_lamO : Irreducible lamO :=
  irreducible_of_eisenstein_adjoin_eq_top _ isEisensteinAt_lam _ isRoot_lamO adjoin_lam_eq_top

end K3

open K3

theorem lamO_mem : lamO ∈ 𝓂[K3] := (mem_maximalIdeal _).2 irreducible_lamO.not_isUnit

theorem three_mem : (3 : 𝒪[K3]) ∈ maximalIdeal 𝒪[K3] := by
  rw [show (3 : 𝒪[K3]) = -(lamO * lamO) by linear_combination lamO_sq]
  exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ lamO_mem)

theorem isUnit_two : IsUnit (2 : 𝒪[K3]) := by
  refine (notMem_maximalIdeal (R := 𝒪[K3])).1 fun h ↦ (maximalIdeal.isMaximal 𝒪[K3]).ne_top ?_
  have h3 := three_mem
  have h1 : (1 : 𝒪[K3]) ∈ maximalIdeal 𝒪[K3] := by
    have := Ideal.sub_mem _ h3 h
    norm_num at this
  exact (Ideal.eq_top_iff_one _).2 h1

/-- **The good model** `y² = x³ + λx² − x` over `ℤ₃[ρ]`, of discriminant `16`. -/
noncomputable def W3 : WeierstrassCurve 𝒪[K3] := ⟨0, lamO, 0, -1, 0⟩

theorem W3_Δ : W3.Δ = 16 := by
  simp only [W3, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination 16 * lamO_sq

theorem isUnit_W3_Δ : IsUnit W3.Δ := by
  rw [W3_Δ, show (16 : 𝒪[K3]) = 2 ^ 4 by norm_num]
  exact isUnit_two.pow 4

instance : IsIntegral 𝒪[K3] (W3⁄K3) := ⟨⟨W3, rfl⟩⟩

theorem integralModel_W3 : integralModel 𝒪[K3] (W3⁄K3) = W3 :=
  WeierstrassCurve.map_injective (IsFractionRing.injective 𝒪[K3] K3)
    (baseChange_integralModel_eq 𝒪[K3] (W3⁄K3))

instance : (integralModel 𝒪[K3] (W3⁄K3)).IsElliptic := by
  rw [integralModel_W3]
  exact ⟨isUnit_W3_Δ⟩

/-! ### The sextic twist -/

theorem lam'_sq : (algebraMap K3 K3bar lam) ^ 2 = -3 := by
  rw [← map_pow, lam_sq, map_neg, map_ofNat]

theorem lam_ne : lam ≠ 0 := by
  intro h
  have := lam_sq
  rw [h] at this
  norm_num at this

theorem alg_lamO : algebraMap 𝒪[K3] K3bar lamO = algebraMap K3 K3bar lam := by
  rw [IsScalarTower.algebraMap_apply 𝒪[K3] K3 K3bar]
  rfl

theorem lam'_ne : algebraMap K3 K3bar lam ≠ 0 := by
  intro h
  have := lam'_sq
  rw [h] at this
  norm_num at this

section Twist

variable {β η : K3bar} (hβ : β ^ 3 = algebraMap K3 K3bar (4 * lam ^ 3))
  (hη : η ^ 2 = algebraMap K3 K3bar (4 * lam ^ 3))

include hβ in
theorem beta_ne : β ≠ 0 := by
  rintro rfl
  have h := hβ.symm
  rw [zero_pow (by norm_num), map_eq_zero_iff _ (algebraMap K3 K3bar).injective] at h
  have := lam'_ne
  simp_all

include hη in
theorem eta_ne : η ≠ 0 := by
  rintro rfl
  have h := hη.symm
  rw [zero_pow (by norm_num), map_eq_zero_iff _ (algebraMap K3 K3bar).injective] at h
  have := lam'_ne
  simp_all

include hβ hη

/-- **The change of variables `E_ρ ≅ W'` over `ℚ₃(√−3, β, η)`**, `β³ = η² = 4λ³`:
`u = λβ/η`, `r = −λ/β`, `s = 0`, `t = −1/2`. -/
noncomputable def C3 : VariableChange K3bar where
  u := Units.mk0 (algebraMap K3 K3bar lam * β / η)
    (div_ne_zero (mul_ne_zero lam'_ne (beta_ne hβ)) (eta_ne hη))
  r := -algebraMap K3 K3bar lam / β
  s := 0
  t := -1 / 2

theorem C3_smul : C3 hβ hη • ((TauTrack.S54.curve27 ℚ)⁄K3bar) = (W3⁄K3)⁄K3bar := by
  have hl := lam'_sq
  have hβ0 := beta_ne hβ
  have hη0 := eta_ne hη
  have hl0 := lam'_ne
  have hβ' : β ^ 3 = 4 * algebraMap K3 K3bar lam ^ 3 := by
    rw [hβ, map_mul, map_pow, map_ofNat]
  have hη' : η ^ 2 = 4 * algebraMap K3 K3bar lam ^ 3 := by
    rw [hη, map_mul, map_pow, map_ofNat]
  ext <;> simp [C3, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, W3, TauTrack.S54.curve27, alg_lamO, hβ0, hη0, lam_ne] <;>
    generalize algebraMap K3 K3bar lam = l at * <;> field_simp
  · linear_combination -3 * hη' - l ^ 2 * hβ' - 4 * l ^ 3 * hl
  · ring
  · linear_combination 3 * (η ^ 2 + 4 * l ^ 3) * hη' + l ^ 2 * (β ^ 3 + 4 * l ^ 3) * hβ' +
      16 * l ^ 6 * hl
  · linear_combination hβ'

/-- **The transport `W'(K̄₃) ≅ E_ρ(K̄₃)`** along `C3`. -/
noncomputable def e3 :
    ((W3⁄K3)⁄K3bar).toAffine.Point ≃+ ((TauTrack.S54.curve27 ℚ)⁄K3bar).toAffine.Point :=
  (ptCast (C3_smul hβ hη).symm).trans (Affine.Point.addEquivVariableChange _ (C3 hβ hη))

/-- **Inertia acts on `E_ρ[n]` through the sextic twist**: for `σ ∈ I(K̄₃/ℚ₃(√−3))` and a point
`(x, y)` of order prime to `3`, `σx = (β/σβ)x` and `σy + 1/2 = (η/ση)(y + 1/2)`. -/
theorem act_some3 {σ : K3bar ≃ₐ[K3] K3bar} (hσ : σ ∈ inertiaSubgroup K3) {n : ℕ}
    (hn : (n : 𝓀[K3]) ≠ 0) {x y : K3bar}
    (h : ((TauTrack.S54.curve27 ℚ)⁄K3bar).toAffine.Nonsingular x y)
    (hP : n • Affine.Point.some x y h = 0) :
    σ x = β / σ β * x ∧ σ y + 1 / 2 = η / σ η * (y + 1 / 2) := by
  obtain ⟨Q, hQ⟩ := (e3 hβ hη).surjective (.some x y h)
  have hQ0 : n • Q = 0 := (e3 hβ hη).injective (by rw [map_nsmul, hQ, hP, map_zero])
  have hfix := Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure (W := W3⁄K3) hn
    hσ (P := Q) (by rw [hQ0, map_zero])
  have hβ0 := beta_ne hβ
  have hη0 := eta_ne hη
  have hl0 := lam'_ne
  have hσβ : σ β ≠ 0 := (map_ne_zero_iff _ σ.injective).2 hβ0
  have hση : σ η ≠ 0 := (map_ne_zero_iff _ σ.injective).2 hη0
  have hl : σ (algebraMap K3 K3bar lam) = algebraMap K3 K3bar lam := σ.commutes lam
  have hβσ : σ β ^ 3 = β ^ 3 := by rw [← map_pow, hβ, AlgEquiv.commutes]
  have hησ : σ η ^ 2 = η ^ 2 := by rw [← map_pow, hη, AlgEquiv.commutes]
  cases Q with
  | zero =>
    rw [show (Affine.Point.zero : ((W3⁄K3)⁄K3bar).toAffine.Point) = 0 from rfl, map_zero] at hQ
    exact absurd hQ (by simp)
  | some x' y' h' =>
    simp only [e3, AddEquiv.trans_apply, ptCast_some, Affine.Point.coe_addEquivVariableChange,
      Affine.Point.equivVariableChange_some, Affine.Point.some.injEq] at hQ
    simp only [Affine.Point.map_some, Affine.Point.some.injEq, AlgEquiv.toAlgHom_apply] at hfix
    obtain ⟨rfl, rfl⟩ := hQ
    simp only [C3, Units.val_mk0, map_add, map_mul, map_div₀, map_pow, map_one, map_neg,
      map_ofNat, map_zero, hl, hfix.1, hfix.2]
    generalize σ β = β' at *
    generalize σ η = η' at *
    generalize algebraMap K3 K3bar lam = l at *
    constructor <;> field_simp
    · linear_combination l * x' * (η ^ 2 * hβσ - β ^ 3 * hησ)
    · linear_combination 2 * l ^ 3 * y' * (η ^ 2 * hβσ - β ^ 3 * hησ)

end Twist

/-! ### An inertia element moving `∛(4λ³)` -/

/-- The cubic `X³ − λX² − λ²X + λ` over `ℤ₃[ρ]`. -/
noncomputable def cubic : 𝒪[K3][X] := X ^ 3 - C lamO * X ^ 2 - C (lamO ^ 2) * X + C lamO

theorem natDegree_cubic : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem monic_cubic : cubic.Monic := by
  unfold cubic
  monicity!

/-- **`X³ − λX² − λ²X + λ` is Eisenstein** at `(λ)`. -/
theorem isEisensteinAt_cubic : cubic.IsEisensteinAt 𝓂[K3] := by
  have hv : IsDiscreteValuationRing.addVal 𝒪[K3] lamO = 1 :=
    IsDiscreteValuationRing.addVal_uniformizer irreducible_lamO
  refine ⟨?_, ?_, ?_⟩
  · rw [monic_cubic.leadingCoeff]
    exact Ideal.one_notMem _
  · intro n hn
    rw [natDegree_cubic] at hn
    have hu := irreducible_lamO.not_isUnit
    interval_cases n <;> simp only [cubic, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C] <;> norm_num <;> simp [hu]
  · have hc : cubic.coeff 0 = lamO := by simp [cubic, coeff_X, coeff_C, coeff_X_pow]
    rw [hc, TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal, hv]
    norm_num

/-- **`ℚ₃(√−3, ∛(4λ³))/ℚ₃(√−3)` is ramified**: inertia moves `β`, `β³ = 4λ³`. Our argument:
`z = λ²/(β − λ)` is a root of the Eisenstein cubic `X³ − λX² − λ²X + λ`, so `ℚ₃(√−3)(z)` has
ramification index `3`; were `β` fixed by inertia, so would `z` be. -/
theorem exists_inertia_moves3 {β : K3bar} (hβ : β ^ 3 = algebraMap K3 K3bar (4 * lam ^ 3)) :
    ∃ σ : K3bar ≃ₐ[K3] K3bar, σ ∈ inertiaSubgroup K3 ∧ σ β ≠ β := by
  by_contra! h
  have hl := lam'_sq
  have hl0 := lam'_ne
  have hβ' : β ^ 3 = 4 * algebraMap K3 K3bar lam ^ 3 := by rw [hβ, map_mul, map_pow, map_ofNat]
  have hβl : β - algebraMap K3 K3bar lam ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at hβ'
    have h3 : (3 : K3bar) * algebraMap K3 K3bar lam ^ 3 = 0 := by linear_combination -hβ'
    exact hl0 (pow_eq_zero_iff (n := 3) (by norm_num) |>.1
      ((mul_eq_zero.1 h3).resolve_left (by norm_num)))
  set z : K3bar := algebraMap K3 K3bar lam ^ 2 / (β - algebraMap K3 K3bar lam) with hz_def
  set E := K3⟮z⟯
  have hint : IsIntegral K3 z := Algebra.IsIntegral.isIntegral z
  have : FiniteDimensional K3 E := IntermediateField.adjoin.finiteDimensional hint
  let := algebraicExtensionValuativeRel K3 E
  let := algebraicExtensionNormedFieldTopology K3 E
  have := finiteExtension_isNonarchimedeanLocalField K3 E
  have := algebraicExtension_valuativeExtension K3 E
  have hle : inertiaSubgroup K3 ≤ E.fixingSubgroup := by
    refine (IntermediateField.le_fixedField_iff_le_fixingSubgroup (inertiaSubgroup K3) E).1
      (IntermediateField.adjoin_simple_le_iff.2 ((IntermediateField.mem_fixedField_iff _ _).2
        fun σ hσ ↦ ?_))
    simp only [hz_def, map_div₀, map_sub, map_pow, h σ hσ, AlgEquiv.commutes]
  have he := (isUnramified_iff_ramificationIndex_eq_one K3 E).1
    ((inertiaSubgroup_le_fixingSubgroup_iff E).1 hle)
  have hz : z ^ 3 - algebraMap K3 K3bar lam * z ^ 2 - algebraMap K3 K3bar lam ^ 2 * z +
      algebraMap K3 K3bar lam = 0 := by
    rw [hz_def]
    generalize algebraMap K3 K3bar lam = l at *
    field_simp
    linear_combination l * hβ' + (-β ^ 2 * l ^ 2 + β * l ^ 3 + l ^ 4) * hl
  set g := IntermediateField.AdjoinSimple.gen K3 z
  have hg : g ^ 3 - algebraMap K3 E ((lamO : 𝒪[K3]) : K3) * g ^ 2 -
      algebraMap K3 E ((lamO ^ 2 : 𝒪[K3]) : K3) * g + algebraMap K3 E ((lamO : 𝒪[K3]) : K3) =
      0 := by
    apply Subtype.ext
    simpa [g, ← IsScalarTower.algebraMap_apply] using hz
  have hgi : IsIntegral 𝒪[K3] g := by
    refine ⟨cubic, monic_cubic, ?_⟩
    simp only [cubic, eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
    exact hg
  let ξ : 𝒪[E] := ⟨g, (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation K3)) _).mp hgi⟩
  have hroot : (cubic.map (algebraMap 𝒪[K3] 𝒪[E])).IsRoot ξ := by
    apply Subtype.ext
    simpa [ξ, cubic, Valuation.HasExtension.val_algebraMap] using hg
  have h3 := ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top _ isEisensteinAt_cubic ξ
    hroot (IntermediateField.adjoin_adjoinSimple_gen_eq_top z)
  rw [he, natDegree_cubic] at h3
  omega

/-! ### Transport to `ℚ̄₃` and `ℚ̄` -/

instance : IsAlgClosure ℚ_[3] K3bar := by
  have : Algebra.IsAlgebraic ℚ_[3] K3bar := Algebra.IsAlgebraic.trans ℚ_[3] K3 K3bar
  exact ⟨inferInstance, inferInstance⟩

/-- `K̄₃ ≅ ℚ̄₃` over `ℚ₃`. -/
noncomputable def phi3 : K3bar ≃ₐ[ℚ_[3]] AlgebraicClosure ℚ_[3] := IsAlgClosure.equiv ℚ_[3] _ _

/-- `σ ∈ Gal(K̄₃/ℚ₃(√−3))`, read in `Gal(ℚ̄₃/ℚ₃)` through `phi3`. -/
noncomputable def tr3 (σ : K3bar ≃ₐ[K3] K3bar) : Gal(AlgebraicClosure ℚ_[3]/ℚ_[3]) :=
  phi3.symm.trans ((σ.restrictScalars ℚ_[3]).trans phi3)

theorem tr3_mem {σ : K3bar ≃ₐ[K3] K3bar} (hσ : σ ∈ inertiaSubgroup K3) :
    tr3 σ ∈ inertiaSubgroup ℚ_[3] :=
  (phi3.toRingEquiv.mem_inertiaSubgroup_iff_of_semiconj (τ := σ) (σ := tr3 σ)
    fun z ↦ by simp [tr3]).2 hσ

/-- The embedding `ℚ̄ → K̄₃`: `iota` followed by `phi3⁻¹`. -/
noncomputable def jj3 : Qbar →ₐ[ℚ] K3bar :=
  (phi3.symm.toAlgHom.restrictScalars ℚ).comp (iota (p := 3))

theorem jj3_glob (σ : K3bar ≃ₐ[K3] K3bar) (x : Qbar) : jj3 (glob (tr3 σ) x) = σ (jj3 x) := by
  simp [jj3, iota_glob, tr3]

/-! ### `g = ±[ζ]` on `E_ρ[n]` -/

/-- The cube roots of unity lie in `ℚ₃(√−3)`, so `Gal(K̄₃/ℚ₃(√−3))` fixes them. -/
theorem fix_of_cube (σ : K3bar ≃ₐ[K3] K3bar) {c : K3bar} (hc : c ^ 2 + c + 1 = 0) : σ c = c := by
  have hl := lam'_sq
  have h : (2 * c + 1 - algebraMap K3 K3bar lam) * (2 * c + 1 + algebraMap K3 K3bar lam) = 0 := by
    linear_combination 4 * hc - hl
  rcases mul_eq_zero.1 h with h | h
  · rw [show c = (algebraMap K3 K3bar lam - 1) / 2 by linear_combination h / 2, map_div₀, map_sub,
      map_one, map_ofNat, σ.commutes]
  · rw [show c = (-algebraMap K3 K3bar lam - 1) / 2 by linear_combination h / 2, map_div₀,
      map_sub, map_neg, map_one, map_ofNat, σ.commutes]

/-- `3 = 0` and `2 ≠ 0` in the residue field of `ℚ₃(√−3)`, so integers prime to `3` are nonzero
there. -/
theorem natCast_ne_zero3 {m : ℕ} (hm : ¬ 3 ∣ m) : (m : 𝓀[K3]) ≠ 0 := by
  have h3 : (3 : 𝓀[K3]) = 0 := by
    rw [← map_ofNat (residue 𝒪[K3]) 3, residue_eq_zero_iff]
    exact three_mem
  have h2 : (2 : 𝓀[K3]) ≠ 0 := by
    rw [← map_ofNat (residue 𝒪[K3]) 2, ne_eq, residue_eq_zero_iff]
    exact fun h ↦ (mem_maximalIdeal _).1 h isUnit_two
  rw [← Nat.div_add_mod m 3]
  push_cast
  rw [h3, zero_mul, zero_add]
  rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h | h <;> rw [h]
  · exact one_ne_zero
  · exact_mod_cast h2

section Global

variable {β η : K3bar} (hβ : β ^ 3 = algebraMap K3 K3bar (4 * lam ^ 3))
  (hη : η ^ 2 = algebraMap K3 K3bar (4 * lam ^ 3)) {σ : K3bar ≃ₐ[K3] K3bar}
  (hσ : σ ∈ inertiaSubgroup K3) {ζ : Qbar} (hζ : ζ ^ 2 + ζ + 1 = 0) (hjζ : jj3 ζ = β / σ β)
  {n : ℕ} (hn : (n : 𝓀[K3]) ≠ 0)
include hβ hη hσ hjζ hn

/-- **`g = [ζ]` on `E_ρ[n]` when `σ` fixes `η`**, `g = glob(tr3 σ)`. -/
theorem glob_eq_cube (hε : η / σ η = 1) {P : ((TauTrack.S54.curve27 ℚ)⁄Qbar).toAffine.Point}
    (hP : n • P = 0) : Affine.Point.map (glob (tr3 σ)).toAlgHom P = cubeAut _ hζ P := by
  have hinj : Function.Injective (jj3 : Qbar → K3bar) := jj3.injective
  cases P with
  | zero => rw [← Affine.Point.zero_def, cubeAut_zero, map_zero]
  | some x y h =>
    have hP' := congrArg (Affine.Point.map jj3) hP
    rw [map_nsmul, map_zero, Affine.Point.map_some] at hP'
    obtain ⟨hx, hy⟩ := act_some3 hβ hη hσ hn _ hP'
    rw [Affine.Point.map_some, cubeAut_some, Affine.Point.some.injEq]
    constructor
    · rw [AlgEquiv.toAlgHom_apply, ← hinj.eq_iff, jj3_glob, hx, map_mul, hjζ]
    · rw [AlgEquiv.toAlgHom_apply, ← hinj.eq_iff, jj3_glob]
      linear_combination hy + (jj3 y + 1 / 2) * hε

/-- **`g = −[ζ]` on `E_ρ[n]` when `σ` negates `η`**. -/
theorem glob_eq_neg_cube (hε : η / σ η = -1) {P : ((TauTrack.S54.curve27 ℚ)⁄Qbar).toAffine.Point}
    (hP : n • P = 0) : Affine.Point.map (glob (tr3 σ)).toAlgHom P = -cubeAut _ hζ P := by
  have hinj : Function.Injective (jj3 : Qbar → K3bar) := jj3.injective
  cases P with
  | zero => rw [← Affine.Point.zero_def, cubeAut_zero, map_zero, neg_zero]
  | some x y h =>
    have hP' := congrArg (Affine.Point.map jj3) hP
    rw [map_nsmul, map_zero, Affine.Point.map_some] at hP'
    obtain ⟨hx, hy⟩ := act_some3 hβ hη hσ hn _ hP'
    rw [Affine.Point.map_some, cubeAut_some, Affine.Point.neg_some, Affine.Point.some.injEq]
    constructor
    · rw [AlgEquiv.toAlgHom_apply, ← hinj.eq_iff, jj3_glob, hx, map_mul, hjζ]
    · have hneg : jj3 (((TauTrack.S54.curve27 ℚ)⁄Qbar).toAffine.negY (ζ * x) y) =
          -jj3 y - 1 := by
        simp [Affine.negY, TauTrack.S54.curve27]
      rw [AlgEquiv.toAlgHom_apply, ← hinj.eq_iff, jj3_glob, hneg]
      linear_combination hy + (jj3 y + 1 / 2) * hε

end Global

/-! ### The Tate module -/

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type*) [Field k] [Algebra ℤ_[ℓ] k]

/-- If `g = [ζ]` on every `ℓ`-power torsion point of `E_ρ`, then `ρ(g) = T_ℓ[ζ]`. -/
theorem tate_eq_cube {g : Qbar ≃ₐ[ℚ] Qbar} {ζ : Qbar} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (h : ∀ n, ∀ P : ((TauTrack.S54.curve27 ℚ)⁄Qbar).toAffine.Point, (ℓ ^ n) • P = 0 →
      Affine.Point.map g.toAlgHom P = cubeAut _ hζ P) :
    (TauTrack.S54.curve27 ℚ).tateModuleGaloisRepresentation ℓ g =
      tateCube (TauTrack.S54.curve27 ℚ) ℓ hζ := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  rw [coe_proj_tateModuleGaloisRepresentation, coe_proj_tateCube]
  exact h n _ (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n x).2)

/-- If `g = −[ζ]` on every `ℓ`-power torsion point of `E_ρ`, then `ρ(g) = −T_ℓ[ζ]`. -/
theorem tate_eq_neg_cube {g : Qbar ≃ₐ[ℚ] Qbar} {ζ : Qbar} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (h : ∀ n, ∀ P : ((TauTrack.S54.curve27 ℚ)⁄Qbar).toAffine.Point, (ℓ ^ n) • P = 0 →
      Affine.Point.map g.toAlgHom P = -cubeAut _ hζ P) :
    (TauTrack.S54.curve27 ℚ).tateModuleGaloisRepresentation ℓ g =
      -tateCube (TauTrack.S54.curve27 ℚ) ℓ hζ := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  simp only [coe_proj_tateModuleGaloisRepresentation, LinearMap.neg_apply, map_neg,
    NegMemClass.coe_neg, coe_proj_tateCube]
  exact h n _ (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n x).2)

/-- `B² = −1 − B` for `B = T_ℓ[ζ] ⊗ k`. -/
theorem cube_bc_mul_self {ζ : Qbar} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (tateCube (TauTrack.S54.curve27 ℚ) ℓ hζ).baseChange k *
        (tateCube (TauTrack.S54.curve27 ℚ) ℓ hζ).baseChange k =
      -1 - (tateCube (TauTrack.S54.curve27 ℚ) ℓ hζ).baseChange k := by
  rw [← LinearMap.baseChange_mul, tateCube_mul_self, neg_one_zsmul, neg_one_zsmul,
    LinearMap.baseChange_add, LinearMap.baseChange_neg, LinearMap.baseChange_neg,
    LinearMap.baseChange_one]
  abel

/-- An endomorphism of a nonzero `k`-space with `A² + cA + 1 = 0`, `c² ≠ 4`, is not `±1`. -/
theorem ne_pm_one_of [CharZero k] {V : Type*} [AddCommGroup V] [Module k V] [Nontrivial V]
    {A : Module.End k V} {c : k} (hA : A * A + c • A + 1 = 0) (hc : c ^ 2 ≠ 4) :
    A ≠ 1 ∧ A ≠ -1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hAv := LinearMap.congr_fun hA v
  refine ⟨fun h ↦ hc ?_, fun h ↦ hc ?_⟩ <;> subst h
  · simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.zero_apply] at hAv
    have h2 : (2 + c) • v = 0 := by
      rw [add_smul, two_smul, ← hAv]
      abel
    rw [show c = -2 by linear_combination (smul_eq_zero.1 h2).resolve_right hv]
    norm_num
  · simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearMap.neg_apply, smul_neg, neg_neg, LinearMap.zero_apply] at hAv
    have h2 : (2 - c) • v = 0 := by
      rw [sub_smul, two_smul, ← hAv]
      abel
    rw [show c = 2 by linear_combination -(smul_eq_zero.1 h2).resolve_right hv]
    norm_num

open FourfoldGalois in
/-- **Local property (iv) at `3`**: an element `g` of inertia at `3` fixes `ρ` and acts on `V_ρ`
by neither `1` nor `−1`; indeed `ρ_ρ(g) = ±T_ℓ[ζ]` for a primitive cube root of unity `ζ`. Here
`g` comes from an inertia element of `ℚ₃(√−3)` moving `∛(4λ³)`, which acts on `E_ρ[n]`, `3 ∤ n`,
through the sextic twist. -/
theorem hdiag_three [CharZero k] (hℓ : ℓ ≠ 3) {ξ : Qbar} (hξ : IsPrimitiveRoot ξ 12) :
    ∃ σ ∈ inertiaAt 3, σ (ξ ^ 4) = ξ ^ 4 ∧ rhoR ℓ k σ ≠ 1 ∧ rhoR ℓ k σ ≠ -1 := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K3 K3bar (4 * lam ^ 3))
    (by norm_num : 0 < 3)
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K3 K3bar (4 * lam ^ 3))
    (by norm_num : 0 < 2)
  obtain ⟨σ, hσ, hmove⟩ := exists_inertia_moves3 hβ
  have hσβ : σ β ≠ 0 := (map_ne_zero_iff _ σ.injective).2 (beta_ne hβ)
  have hση : σ η ≠ 0 := (map_ne_zero_iff _ σ.injective).2 (eta_ne hη)
  have hβσ : σ β ^ 3 = β ^ 3 := by rw [← map_pow, hβ, AlgEquiv.commutes]
  have hησ : σ η ^ 2 = η ^ 2 := by rw [← map_pow, hη, AlgEquiv.commutes]
  have hω : (β / σ β) ^ 2 + β / σ β + 1 = 0 := by
    have h1 : β / σ β ≠ 1 := fun h ↦ hmove ((div_eq_one_iff_eq hσβ).1 h).symm
    have h3 : (β / σ β) ^ 3 = 1 := by rw [div_pow, ← hβσ, div_self (pow_ne_zero 3 hσβ)]
    have : (β / σ β - 1) * ((β / σ β) ^ 2 + β / σ β + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  have hz' : jj3 (ξ ^ 4) ^ 2 + jj3 (ξ ^ 4) + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one jj3, ← map_add, sq_zeta hξ, map_zero]
  obtain ⟨ζ, hζ, hjζ⟩ : ∃ ζ : Qbar, ζ ^ 2 + ζ + 1 = 0 ∧ jj3 ζ = β / σ β := by
    have : (β / σ β - jj3 (ξ ^ 4)) * (β / σ β + jj3 (ξ ^ 4) + 1) = 0 := by
      linear_combination hω - hz'
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨ξ ^ 4, sq_zeta hξ, (sub_eq_zero.1 h).symm⟩
    · refine ⟨-1 - ξ ^ 4, by linear_combination sq_zeta hξ, ?_⟩
      rw [map_sub, map_neg, map_one]
      linear_combination -h
  have hε : η / σ η = 1 ∨ η / σ η = -1 :=
    mul_self_eq_one_iff.1 (by rw [← sq, div_pow, hησ, div_self (pow_ne_zero 2 (eta_ne hη))])
  have hn (m : ℕ) : ((ℓ ^ m : ℕ) : 𝓀[K3]) ≠ 0 := natCast_ne_zero3 (not_dvd_pow ℓ hℓ m)
  have hinj : Function.Injective (jj3 : Qbar → K3bar) := jj3.injective
  refine ⟨glob (tr3 σ), ⟨tr3 σ, tr3_mem hσ, rfl⟩, ?_, ?_⟩
  · rw [← hinj.eq_iff, jj3_glob]
    exact fix_of_cube σ hz'
  have : Nontrivial (Vr ℓ k) := Module.nontrivial_of_finrank_pos (by rw [finrank_Vr]; norm_num)
  have hB := ne_pm_one_of k (c := 1) (by rw [cube_bc_mul_self ℓ k hζ, one_smul]; abel)
    (by norm_num)
  rcases hε with hε | hε
  · rwa [rhoR, tate_eq_cube ℓ hζ fun m P hP ↦ glob_eq_cube hβ hη hσ hζ hjζ (hn m) hε hP]
  · rw [rhoR, tate_eq_neg_cube ℓ hζ fun m P hP ↦ glob_eq_neg_cube hβ hη hσ hζ hjζ (hn m) hε hP,
      LinearMap.baseChange_neg]
    refine ⟨fun h ↦ hB.2 (LinearMap.ext fun v ↦ ?_), fun h ↦ hB.1 (LinearMap.ext fun v ↦ ?_)⟩
    · have hv := LinearMap.congr_fun h v
      rw [LinearMap.neg_apply, one_apply_eq_self] at hv
      rw [LinearMap.neg_apply, one_apply_eq_self]
      exact neg_eq_iff_eq_neg.mp hv
    · have hv := LinearMap.congr_fun h v
      rw [LinearMap.neg_apply, LinearMap.neg_apply, one_apply_eq_self, neg_inj] at hv
      rw [one_apply_eq_self, hv]

open FourfoldGalois InertiaInvariants CMEigenbasis in
/-- **`dim (⋀⁴ V_ℓ)^{I_3} = 20` for the actual inertia group at `3`**, `ℓ ≠ 3`, with all four
local properties discharged: LocalInertia's `finrank_inertia_three_glob` with (iv) from
`hdiag_three`. -/
theorem finrank_inertia_three_actual [CharZero k] {ξ : Qbar} {hξ : IsPrimitiveRoot ξ 12}
    {lr : k} {er : Basis (Fin 2) k (Vr ℓ k)} (hlr : lr ^ 2 + lr + 1 = 0)
    (her : IsEigenbasis (cmR ℓ hξ k) lr (-1 - lr) er) (ei : Basis (Fin 2) k (Vi ℓ k))
    (hℓ : ℓ ≠ 3) :
    finrank k (fixed4 (galV ℓ k) (inertiaAt 3)) = 20 :=
  finrank_inertia_three_glob hlr her ei hℓ (hdiag_three ℓ k hℓ hξ)

end TauTrack.HodgeRho.InertiaTwist
