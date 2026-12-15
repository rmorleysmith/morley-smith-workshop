/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.GenusOneBSD.Selmer17a1
import TauTrack.TwistFamily.Twist17

/-!
# The 2-Selmer group of `M17`, `#Sel₂ = 4`, and `Ш(M17/ℚ)[2] = 0`

`M17 : y² = x³ − 44x + 7120` (`HeegnerBridge.Instances.M17`, `Δ = −2¹⁸ · 17⁴`), the quadratic twist
of `17a1` by `−8` (conductor `1088`), is carried by `changeM = ⟨1, −20, 0, 0⟩` (`x = X − 20`) to the
characteristic-`≠ 2` normal form

  `modelM17 : Y² = f(X) = X³ − 60X² + 1156X = X · (X² − 60X + 1156)`,

the twist of `curve17a1Model : Y² = X(X² + 30X + 289)` by `−2`, with `disc f = −2¹⁴ · 17⁴`. Its
étale algebra splits as `A = ℚ[X]⧸(f) ≃ ℚ × KM`, where `KM = ℚ[X]⧸(X² − 60X + 1156)`.

* `eKM`: the field isomorphism `KM ≃+* K17` sending `i' = (T − 30)/16` to `i = (T + 15)/8`. Through
  it the descent reuses the Gaussian-integer machinery of `GenusOneBSD.Selmer17a1` (`K17ModSq`,
  `mkGaussModSq`, `genProd`, `gaussianInt_mod_sq_of_even_outside`), and the ring of integers of
  `KM` is `ℤ[i]` (`factorQuadMRingEquiv`).
* `selmerGroup₂_modelM17_le_selmerGroupA`, `psiM17_mem_gen_of_mem_selmerGroupA`: every 2-Selmer
  class is unramified outside `{2, 17}`, so its `KM`-component `psiM17 m ∈ K17ˣ / (K17ˣ)²` lies in
  `⟨i, 1 + i, 4 + i, 4 − i⟩`.
* `psiM17_injective_on_ker_normM`: the norm condition `a · N(α) ∈ (ℚˣ)²` determines the `ℚ`-factor
  from the `KM`-factor, so `Sel₂` embeds into `K17ˣ / (K17ˣ)²`.
* **Local condition at `ℚ₁₇`**: `−2 ≡ 7²` is a square in `ℚ₁₇`, so `modelM17` and `curve17a1Model`
  are isomorphic over `ℚ₁₇`. The embedding `embPos : K17 →+* ℚ₁₇` (`i ↦ i17`, `i17 ≡ 4 (mod 17)`),
  composed with `eKM`, sends `T` to the unit root `ρ = 30 + 16 i17 = 2(4 + i17)²` of
  `X² − 60X + 1156`, and the `ρ`-component of `μ(P)` is a square for every `P ∈ (W/ℚ₁₇)(ℚ₁₇)`
  (`isSquare_evRhoM_of_localCondition`). The generators `i ↦ i17 ≡ 2²` and `4 + i ↦ 4 + i17 ≡ 5²`
  survive, while `1 + i ↦ 1 + i17 ≡ 5` (a non-square unit) and `4 − i ↦ 4 − i17` (valuation 1) are
  killed, so `psiM17` maps `Sel₂` into `{1, [i], [4 + i], [i(4 + i)]}`
  (`psiM17_mem_four_of_mem_selmerGroup₂`).
* `card_selmerGroup₂_modelM17_le_four`: **`#Sel₂ ≤ 4`**. No condition at `ℚ₂` is needed: since
  `rank M17(ℚ) = 1` (`finrank_point_twist17_eq_one`) and `T₀ = (0, 0)` is a nonzero rational
  2-torsion point, `2¹ · 2 ≤ #Sel₂ ≤ 4`, yielding:
  - `card_ker_nsmul_two_modelM17`, `card_selmerGroup₂_modelM17_eq_four`: **`#M17(ℚ)[2] = 2`** and
    **`#Sel₂ = 4`**;
  - `sha_torsionBy_two_modelM17`, `sha_torsionBy_two_M17`: **`Ш(M17/ℚ)[2] = 0`**;
  - `sha_torsionBy_prime_M17`: with `sha_twist17_eq_bot`, **`Ш(M17/ℚ)[p] = 0` for every prime `p`**.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open TauTrack.HeegnerBridge.Instances (M17)
open scoped NumberField

namespace TauTrack.TwistFamily.ShaTwo17

/-! ### 1. The short model `Y² = X³ − 60X² + 1156X` of `M17` and change of variables -/

/-- The characteristic-`≠ 2` normal form `Y² = X³ − 60X² + 1156X = X · (X² − 60X + 1156)` of
`M17`, the quadratic twist of `curve17a1Model` by `−2`. -/
abbrev modelM17 : WeierstrassCurve ℚ := ⟨0, -60, 0, 1156, 0⟩

instance : modelM17.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_modelM17 : modelM17.Δ = -21894529024 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : modelM17.IsElliptic := by
  rw [isElliptic_iff, Δ_modelM17]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `x = X − 20` carrying `M17 : y² = x³ − 44x + 7120` to `modelM17`. -/
def changeM : VariableChange ℚ := ⟨1, -20, 0, 0⟩

theorem changeM_smul : changeM • (M17⁄ℚ) = modelM17 := by
  ext <;>
    simp [changeM, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange] <;>
    norm_num

theorem f_modelM17' : modelM17.toAffine.f = X ^ 3 + C (-60) * X ^ 2 + C 1156 * X := by
  simp only [Affine.f, map_zero, add_zero]

theorem f_modelM17 : modelM17.toAffine.f = X ^ 3 - C 60 * X ^ 2 + C 1156 * X := by
  rw [f_modelM17', map_neg]
  ring

theorem f_modelM17_eq_mul : modelM17.toAffine.f = X * (X ^ 2 - C 60 * X + C 1156) := by
  rw [f_modelM17]
  ring

theorem discr_f_modelM17 : modelM17.toAffine.f.discr = -(2 ^ 14 * 17 ^ 4) := by
  rw [f_modelM17, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-! ### 2. The factors of `f` and the isomorphism `ℚ[X]/(X² − 60X + 1156) ≃ K17` -/

/-- The quadratic factor `X² − 60X + 1156 = (X − 30)² + 16²` of `f`. -/
noncomputable abbrev quadM : ℚ[X] := X ^ 2 - C 60 * X + C 1156

theorem monic_quadM : quadM.Monic := by
  unfold quadM
  monicity!

theorem natDegree_quadM : quadM.natDegree = 2 := by
  unfold quadM
  compute_degree!

theorem irreducible_quadM : Irreducible quadM := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_quadM]; decide)
    fun x hx => ?_
  simp only [IsRoot, quadM, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hx
  nlinarith [sq_nonneg (x - 30)]

/-- The linear factor `p₀ = X` of `f`. -/
noncomputable def factorZeroM : modelM17.toAffine.f.Factors :=
  ⟨X, irreducible_X, monic_X, by rw [f_modelM17_eq_mul]; exact dvd_mul_right _ _⟩

/-- The quadratic factor `p₁ = X² − 60X + 1156` of `f`. -/
noncomputable def factorQuadM : modelM17.toAffine.f.Factors :=
  ⟨quadM, irreducible_quadM, monic_quadM, by rw [f_modelM17_eq_mul]; exact dvd_mul_left _ _⟩

theorem factorZeroM_ne_factorQuadM : factorZeroM ≠ factorQuadM := by
  intro h
  have hd := congrArg (fun p : modelM17.toAffine.f.Factors => (p : ℚ[X]).natDegree) h
  rw [show (factorZeroM : ℚ[X]) = X from rfl, show (factorQuadM : ℚ[X]) = quadM from rfl,
    natDegree_X, natDegree_quadM] at hd
  exact absurd hd (by norm_num)

theorem factor_eq_zero_or_quadM (p : modelM17.toAffine.f.Factors) :
    p = factorZeroM ∨ p = factorQuadM := by
  have hdvd : (p : ℚ[X]) ∣ X * quadM := by
    rw [← f_modelM17_eq_mul]
    exact p.dvd
  rcases (p.irreducible.prime.dvd_or_dvd hdvd) with h0 | h1
  · left
    exact Subtype.ext (eq_of_monic_of_associated p.monic monic_X
      (p.irreducible.associated_of_dvd irreducible_X h0))
  · right
    exact Subtype.ext (eq_of_monic_of_associated p.monic monic_quadM
      (p.irreducible.associated_of_dvd irreducible_quadM h1))

noncomputable instance : Fintype modelM17.toAffine.f.Factors where
  elems := {factorZeroM, factorQuadM}
  complete p := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact factor_eq_zero_or_quadM p

private theorem factorZeroM_val : (factorZeroM : ℚ[X]) = X := rfl

/-- `ℚ[X]/(X) ≃ₐ[ℚ] ℚ` sending `X ↦ 0` (using `AdjoinRoot.instAlgebra` so it matches
`projFactor`). -/
noncomputable def equivZeroM :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom (factorZeroM : ℚ[X]) (AlgHom.id ℚ ℚ) (0 : ℚ)
      (by rw [factorZeroM_val, eval₂_X]))
    (@Algebra.ofId ℚ (AdjoinRoot (factorZeroM : ℚ[X])) _ _ (AdjoinRoot.instAlgebra _))
    (AlgHom.ext fun q => by simp)
    (AdjoinRoot.algHom_ext <| by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root, map_zero]
      have h0 : AdjoinRoot.root (factorZeroM : ℚ[X]) = 0 := by
        have h := AdjoinRoot.eval₂_root (factorZeroM : ℚ[X])
        rw [factorZeroM_val, eval₂_X] at h
        exact h
      exact h0.symm)

/-- The quadratic field factor `KM = ℚ[X]/(X² − 60X + 1156) ≃ ℚ(i)`. -/
abbrev KM : Type := AdjoinRoot (factorQuadM : ℚ[X])

theorem root_factorQuadM_eq :
    AdjoinRoot.root (factorQuadM : ℚ[X]) ^ 2 - 60 * AdjoinRoot.root (factorQuadM : ℚ[X]) +
      1156 = 0 := by
  have h : aeval (AdjoinRoot.root (factorQuadM : ℚ[X])) quadM = 0 :=
    (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa [quadM] using h

/-- `i' = (T − 30) / 16` in `KM`. -/
noncomputable def quadIM : KM :=
  (AdjoinRoot.root (factorQuadM : ℚ[X]) - 30) / 16

theorem quadIM_sq : quadIM ^ 2 = -1 := by
  unfold quadIM
  have h := root_factorQuadM_eq
  have h16 : (16 : KM) ≠ 0 := by norm_num
  field_simp
  linear_combination h

/-- `T ↦ 30 + 16 i`, i.e. `i' ↦ i`: the ring homomorphism `KM →+* K17`. -/
noncomputable def toK17 : KM →+* K17 :=
  AdjoinRoot.lift (algebraMap ℚ K17) (30 + 16 * quadI) (by
    rw [show (factorQuadM : ℚ[X]) = quadM from rfl]
    simp only [quadM, eval₂_add, eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_ofNat]
    linear_combination 256 * quadI_sq)

/-- `T ↦ −15 + 8 i'`, i.e. `i ↦ i'`: the ring homomorphism `K17 →+* KM`. -/
noncomputable def ofK17 : K17 →+* KM :=
  AdjoinRoot.lift (algebraMap ℚ KM) (-15 + 8 * quadIM) (by
    rw [show (factorQuad17 : ℚ[X]) = quad17 from rfl]
    simp only [quad17, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_ofNat]
    linear_combination 64 * quadIM_sq)

theorem toK17_root : toK17 (AdjoinRoot.root (factorQuadM : ℚ[X])) = 30 + 16 * quadI :=
  AdjoinRoot.lift_root _

theorem ofK17_root : ofK17 (AdjoinRoot.root (factorQuad17 : ℚ[X])) = -15 + 8 * quadIM :=
  AdjoinRoot.lift_root _

theorem toK17_quadIM : toK17 quadIM = quadI := by
  rw [quadIM, map_div₀, map_sub, toK17_root]
  simp only [map_ofNat]
  have h16 : (16 : K17) ≠ 0 := by norm_num
  field_simp
  ring

theorem ofK17_quadI : ofK17 quadI = quadIM := by
  rw [quadI, map_div₀, map_add, ofK17_root]
  simp only [map_ofNat]
  have h8 : (8 : KM) ≠ 0 := by norm_num
  field_simp
  ring

theorem toK17_comp_ofK17 : toK17.comp ofK17 = RingHom.id K17 := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · rw [RingHom.comp_apply, ofK17_root, RingHom.id_apply]
    simp only [map_add, map_mul, map_neg, map_ofNat, toK17_quadIM]
    rw [quadI]
    have h8 : (8 : K17) ≠ 0 := by norm_num
    field_simp
    ring

theorem ofK17_comp_toK17 : ofK17.comp toK17 = RingHom.id KM := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · rw [RingHom.comp_apply, toK17_root, RingHom.id_apply]
    simp only [map_add, map_mul, map_ofNat, ofK17_quadI]
    rw [quadIM]
    have h16 : (16 : KM) ≠ 0 := by norm_num
    field_simp
    ring

/-- The field isomorphism `eKM : KM ≃+* K17`, `i' = (T − 30)/16 ↦ i = (T + 15)/8`. -/
noncomputable def eKM : KM ≃+* K17 :=
  RingEquiv.ofRingHom toK17 ofK17 toK17_comp_ofK17 ofK17_comp_toK17

theorem eKM_apply (x : KM) : eKM x = toK17 x := rfl

theorem eKM_symm_apply (x : K17) : eKM.symm x = ofK17 x := rfl

/-- The embedding `ℤ[i] →+* KM` sending `i ↦ (T − 30) / 16`. -/
noncomputable def gaussIntToQuadM : GaussianInt →+* KM :=
  Zsqrtd.lift ⟨quadIM, by simpa [sq] using quadIM_sq⟩

theorem gaussIntToQuadM_injective : Function.Injective gaussIntToQuadM :=
  Zsqrtd.lift_injective _ fun n h => by nlinarith

theorem gaussIntToQuadM_mk (a b : ℤ) :
    gaussIntToQuadM ⟨a, b⟩ = (a : KM) + (b : KM) * quadIM := rfl

theorem eKM_gaussIntToQuadM (z : GaussianInt) : eKM (gaussIntToQuadM z) = gaussIntToQuad z := by
  obtain ⟨a, b⟩ := z
  rw [gaussIntToQuadM_mk, gaussIntToQuad_mk, eKM_apply, map_add, map_mul, map_intCast,
    map_intCast, toK17_quadIM]

/-- `KM` is the field of fractions of `ℤ[i]` via `gaussIntToQuadM`. -/
theorem exists_gaussInt_div_KM (x : KM) :
    ∃ a b : GaussianInt, b ≠ 0 ∧ gaussIntToQuadM a / gaussIntToQuadM b = x := by
  obtain ⟨a, b, hb, hab⟩ := exists_gaussInt_div_K17 (eKM x)
  refine ⟨a, b, hb, eKM.injective ?_⟩
  rw [map_div₀, eKM_gaussIntToQuadM, eKM_gaussIntToQuadM, hab]

/-! ### 3. Integral closure `ringOfIntegersFactor p₁ ≃+* ℤ[i]` -/

theorem isIntegral_KM_iff (x : KM) :
    IsIntegral ℤ x ↔ ∃ z : GaussianInt, gaussIntToQuadM z = x := by
  let _ : Algebra GaussianInt KM := gaussIntToQuadM.toAlgebra
  have _ : FaithfulSMul GaussianInt KM :=
    (faithfulSMul_iff_algebraMap_injective GaussianInt KM).mpr gaussIntToQuadM_injective
  have _ : IsFractionRing GaussianInt KM :=
    IsFractionRing.of_field GaussianInt KM fun w => by
      obtain ⟨a, b, -, hab⟩ := exists_gaussInt_div_KM w
      exact ⟨a, b, hab.symm⟩
  constructor
  · intro hx
    have hxG : IsIntegral GaussianInt x := hx.tower_top
    exact IsIntegrallyClosed.isIntegral_iff.mp hxG
  · rintro ⟨z, rfl⟩
    exact (isIntegral_gaussianInt z).map (RingHom.toIntAlgHom gaussIntToQuadM)

instance isIntegralClosure_factorQuadM :
    IsIntegralClosure (modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM) ℤ KM := by
  have : IsIntegralClosure (modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM) (𝓞 ℚ)
      KM := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

private theorem isIntegral_algebraMap_factorQuadM
    (b : modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM) :
    IsIntegral ℤ (algebraMap _ KM b) :=
  (IsIntegralClosure.isIntegral_iff (R := ℤ)
    (A := modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM) (B := KM)).mpr ⟨b, rfl⟩

/-- The ring of integers of `KM = AdjoinRoot factorQuadM` is isomorphic to `GaussianInt`. -/
noncomputable def factorQuadMRingEquiv :
    modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM ≃+* GaussianInt := by
  have hfwd : ∀ b : modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM,
      ∃ z : GaussianInt, gaussIntToQuadM z = algebraMap _ KM b := fun b =>
    (isIntegral_KM_iff _).mp (isIntegral_algebraMap_factorQuadM b)
  have hbwd : ∀ z : GaussianInt,
      ∃ b : modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM,
        algebraMap _ KM b = gaussIntToQuadM z := fun z =>
    (IsIntegralClosure.isIntegral_iff (R := ℤ)
        (A := modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM) (B := KM)).mp
      ((isIntegral_KM_iff _).mpr ⟨z, rfl⟩)
  let toF := fun b => (hfwd b).choose
  let invF := fun z => (hbwd z).choose
  have hto : ∀ b, gaussIntToQuadM (toF b) = algebraMap _ KM b := fun b => (hfwd b).choose_spec
  have hinv : ∀ z, algebraMap _ KM (invF z) = gaussIntToQuadM z := fun z => (hbwd z).choose_spec
  have hinjR : Function.Injective
      (algebraMap (modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM) KM) :=
    IsIntegralClosure.algebraMap_injective _ ℤ KM
  exact {
    toFun := toF
    invFun := invF
    left_inv := fun b => hinjR <| by rw [hinv, hto]
    right_inv := fun z => gaussIntToQuadM_injective <| by rw [hto, hinv]
    map_mul' := fun a b => gaussIntToQuadM_injective <| by
      rw [hto, RingHom.map_mul, RingHom.map_mul, ← hto, ← hto]
    map_add' := fun a b => gaussIntToQuadM_injective <| by
      rw [hto, RingHom.map_add, RingHom.map_add, ← hto, ← hto] }

theorem gaussIntToQuadM_factorQuadMRingEquiv
    (b : modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM) :
    gaussIntToQuadM (factorQuadMRingEquiv b) = algebraMap _ KM b :=
  ((isIntegral_KM_iff (algebraMap _ KM b)).mp (isIntegral_algebraMap_factorQuadM b)).choose_spec

theorem algebraMap_factorQuadMRingEquiv_symm (z : GaussianInt) :
    algebraMap (modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM) KM
        (factorQuadMRingEquiv.symm z) = gaussIntToQuadM z := by
  have h := gaussIntToQuadM_factorQuadMRingEquiv (factorQuadMRingEquiv.symm z)
  rw [RingEquiv.apply_symm_apply] at h
  exact h.symm


/-! ### 4. Projection to `K17ˣ / (K17ˣ)²`, norm injectivity, and unramifiedness outside `{2, 17}` -/

/-- Every 2-Selmer class of `modelM17` is unramified outside `{2, 17}`. -/
theorem selmerGroup₂_modelM17_le_selmerGroupA {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    modelM17.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      modelM17.toAffine.selmerGroupA (𝓞 ℚ) placesTwoSeventeen := by
  refine modelM17.toAffine.selmerGroup₂_le_selmerGroupA Loc
    (S := placesTwoSeventeen) ?_ ?_ ?_ ?_
  · intro v _
    change v.valuation ℚ (-60) ≤ 1
    rw [Valuation.map_neg, ← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 60, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 60
  · intro v _
    change v.valuation ℚ 1156 ≤ 1
    rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 1156, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 1156
  · intro v _
    change v.valuation ℚ 0 ≤ 1
    rw [map_zero]
    exact zero_le
  · intro v hv
    rw [discr_f_modelM17, Valuation.map_neg, map_mul, map_pow, map_pow,
      valuation_two_of_notMem_2_17 hv, valuation_seventeen_of_notMem_2_17 hv]
    simp only [one_pow, mul_one]
    exact WithZero.exp_le_one_iff.mpr (by norm_num)

/-- The projection `W.A →ₐ[ℚ] KM` onto the quadratic factor. -/
noncomputable abbrev projKM :=
  AdjoinRoot.projFactor modelM17.toAffine.f_ne_zero modelM17.toAffine.squarefree_f factorQuadM

/-- The square-class group `KMˣ / (KMˣ)²`. -/
abbrev KMModSq : Type :=
  KMˣ ⧸ (powMonoidHom 2 : KMˣ →* KMˣ).range

/-- The `KM`-component `W.M →* KMˣ / (KMˣ)²`. -/
noncomputable def psiKM : modelM17.toAffine.M →* KMModSq :=
  (Pi.evalMonoidHom _ factorQuadM).comp
    (AdjoinRoot.modPowEquivPiFactors modelM17.toAffine.f_ne_zero
      modelM17.toAffine.squarefree_f 2).toMonoidHom

theorem psiKM_mk (u : modelM17.toAffine.Aˣ) :
    psiKM (QuotientGroup.mk u) =
      QuotientGroup.mk (Units.map projKM.toRingHom.toMonoidHom u) := by
  simp only [psiKM, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Pi.evalMonoidHom_apply,
    AdjoinRoot.modPowEquivPiFactors_mk]

/-- The square-class map `KMˣ / (KMˣ)² →* K17ˣ / (K17ˣ)²` induced by `eKM`. -/
noncomputable def modSqMap : KMModSq →* K17ModSq :=
  QuotientGroup.map _ _ (Units.map eKM.toRingHom.toMonoidHom) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨Units.map eKM.toRingHom.toMonoidHom y, by
      rw [powMonoidHom_apply, powMonoidHom_apply, map_pow]⟩)

/-- The homomorphism `psiM17 : W.M →* K17ˣ / (K17ˣ)²`: the `KM`-component transported to `K17`
by `eKM`. -/
noncomputable def psiM17 : modelM17.toAffine.M →* K17ModSq :=
  modSqMap.comp psiKM

theorem psiM17_mk (u : modelM17.toAffine.Aˣ) :
    psiM17 (QuotientGroup.mk u) =
      QuotientGroup.mk (Units.map (eKM.toRingHom.comp projKM.toRingHom).toMonoidHom u) := by
  rw [psiM17, MonoidHom.comp_apply, psiKM_mk]
  rfl

theorem val_psiM17_unit (u : modelM17.toAffine.Aˣ) :
    ((Units.map (eKM.toRingHom.comp projKM.toRingHom).toMonoidHom u : K17ˣ) : K17) =
      eKM (projKM (u : modelM17.toAffine.A)) := rfl

/-- **Norm injectivity**: on `ker(normM)`, a class in `W.M` is uniquely determined by
`psiM17 m`. -/
theorem psiM17_injective_on_ker_normM {m₁ m₂ : modelM17.toAffine.M}
    (h1 : modelM17.toAffine.normM m₁ = 1) (h2 : modelM17.toAffine.normM m₂ = 1)
    (heq : psiM17 m₁ = psiM17 m₂) : m₁ = m₂ := by
  suffices h : m₁ * m₂⁻¹ = 1 from mul_inv_eq_one.mp h
  have hN : modelM17.toAffine.normM (m₁ * m₂⁻¹) = 1 := by
    rw [map_mul, map_inv, h1, h2, inv_one, mul_one]
  have hpsi : psiM17 (m₁ * m₂⁻¹) = 1 := by
    rw [map_mul, map_inv, heq, mul_inv_cancel]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (m₁ * m₂⁻¹)
  rw [← hu] at hN hpsi ⊢
  rw [psiM17_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hpsi
  obtain ⟨γ₀, hγ₀⟩ := hpsi
  set γ : KM := eKM.symm γ₀ with hγ_def
  have hγ' : γ ^ 2 = AdjoinRoot.projFactor modelM17.toAffine.f_ne_zero
      modelM17.toAffine.squarefree_f factorQuadM (u : modelM17.toAffine.A) := by
    have h : γ₀ ^ 2 = eKM (projKM (u : modelM17.toAffine.A)) := hγ₀
    rw [hγ_def, ← map_pow, h, RingEquiv.symm_apply_apply]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hγ'
    exact (u.isUnit.map projKM).ne_zero hγ'.symm
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨c, hc⟩ := hN
  have hc' : c ^ 2 = Algebra.norm ℚ (u : modelM17.toAffine.A) := hc
  have hprod := AdjoinRoot.norm_eq_prod_norm_projFactor modelM17.toAffine.f_ne_zero
    modelM17.toAffine.squarefree_f (u : modelM17.toAffine.A)
  have huniv : (Finset.univ : Finset modelM17.toAffine.f.Factors) =
      {factorZeroM, factorQuadM} := rfl
  rw [huniv, Finset.prod_pair factorZeroM_ne_factorQuadM, ← hγ', map_pow] at hprod
  have hnorm0 : @Algebra.norm ℚ (AdjoinRoot (factorZeroM : ℚ[X])) _ _ (AdjoinRoot.instAlgebra _)
        (AdjoinRoot.projFactor modelM17.toAffine.f_ne_zero
          modelM17.toAffine.squarefree_f factorZeroM (u : modelM17.toAffine.A)) =
      equivZeroM (AdjoinRoot.projFactor modelM17.toAffine.f_ne_zero
        modelM17.toAffine.squarefree_f factorZeroM (u : modelM17.toAffine.A)) := by
    rw [← Algebra.norm_eq_of_algEquiv equivZeroM, Algebra.norm_self]
    rfl
  set Nγ : ℚ := @Algebra.norm ℚ (AdjoinRoot (factorQuadM : ℚ[X])) _ _ (AdjoinRoot.instAlgebra _) γ
  have hNγ_ne : Nγ ≠ 0 :=
    (Algebra.norm_ne_zero_iff_of_basis
      (AdjoinRoot.powerBasis factorQuadM.irreducible.ne_zero).basis).mpr hγ_ne
  have h0_sq : (equivZeroM.symm (c / Nγ)) ^ 2 =
      AdjoinRoot.projFactor modelM17.toAffine.f_ne_zero
        modelM17.toAffine.squarefree_f factorZeroM (u : modelM17.toAffine.A) := by
    apply equivZeroM.injective
    rw [map_pow, AlgEquiv.apply_symm_apply, ← hnorm0, div_pow, hc', hprod,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hNγ_ne)]
  rw [AdjoinRoot.modPow_mk_eq_one_iff_forall_factors modelM17.toAffine.f_ne_zero
    modelM17.toAffine.squarefree_f 2 u]
  intro p
  rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  rcases factor_eq_zero_or_quadM p with rfl | rfl
  · exact ⟨equivZeroM.symm (c / Nγ), h0_sq⟩
  · exact ⟨γ, hγ'⟩

/-- Every element of `A({2, 17}, 2)` projects under `psiM17` into `⟨i, 1 + i, 4 + i, 4 − i⟩`. -/
theorem psiM17_mem_gen_of_mem_selmerGroupA {m : modelM17.toAffine.M}
    (hm : m ∈ modelM17.toAffine.selmerGroupA (𝓞 ℚ) placesTwoSeventeen) :
    ∃ bI b2 b4p b4m : Bool, psiM17 m = genProd bI b2 b4p b4m := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  have hfac := (mem_selmerGroupA_iff _ _ _ _).mp hm factorQuadM
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hfac
  set u₁ : KMˣ := Units.map projKM.toRingHom.toMonoidHom u with hu₁_def
  obtain ⟨x, y, hy0, hxy⟩ := exists_gaussInt_div_KM (u₁ : KM)
  have hyK : gaussIntToQuadM y ≠ 0 := (map_ne_zero_iff _ gaussIntToQuadM_injective).mpr hy0
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero, zero_div] at hxy
    exact u₁.ne_zero hxy.symm
  let z : GaussianInt := x * y
  have hz0 : z ≠ 0 := mul_ne_zero hx0 hy0
  have hz_eq : gaussIntToQuadM z = (u₁ : KM) * (gaussIntToQuadM y) ^ 2 := by
    dsimp [z]
    rw [map_mul, ← hxy]
    field_simp [hyK]
  have hyK' : gaussIntToQuad y ≠ 0 := (map_ne_zero_iff _ gaussIntToQuad_injective).mpr hy0
  have hu₁K : eKM (u₁ : KM) ≠ 0 := (map_ne_zero eKM).mpr u₁.ne_zero
  have hz_eq' : gaussIntToQuad z = eKM (u₁ : KM) * (gaussIntToQuad y) ^ 2 := by
    rw [← eKM_gaussIntToQuadM, ← eKM_gaussIntToQuadM, hz_eq, map_mul, map_pow]
  have hpsi_eq : psiM17 (QuotientGroup.mk u) = mkGaussModSq z hz0 := by
    rw [psiM17_mk, mkGaussModSq, QuotientGroup.eq]
    refine ⟨Units.mk0 (gaussIntToQuad y) hyK', ?_⟩
    apply Units.ext
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, Units.val_mk0, val_psiM17_unit]
    change _ = (eKM (u₁ : KM))⁻¹ * _
    rw [hz_eq']
    field_simp
  rw [hpsi_eq]
  refine gaussianInt_mod_sq_of_even_outside z.norm.natAbs z hz0 rfl ?_
  intro π hπ hπ2 hπ17 k a hza hna
  let R₁ := modelM17.toAffine.ringOfIntegersFactor (𝓞 ℚ) factorQuadM
  let e := factorQuadMRingEquiv
  let πR : R₁ := e.symm π
  have hπR_prime : Prime πR := by
    refine ⟨fun h0 => hπ.ne_zero (by simpa [πR] using congrArg e h0),
      fun hu => hπ.not_isUnit (by simpa [πR] using hu.map e), fun a b hab => ?_⟩
    have hab' : π ∣ e a * e b := by
      obtain ⟨c, hc⟩ := hab
      refine ⟨e c, ?_⟩
      have := congrArg e hc
      simpa [πR, map_mul] using this
    rcases hπ.dvd_or_dvd hab' with ha | hb
    · left
      obtain ⟨c, hc⟩ := ha
      refine ⟨e.symm c, ?_⟩
      have := congrArg e.symm hc
      simpa [πR, map_mul] using this
    · right
      obtain ⟨c, hc⟩ := hb
      refine ⟨e.symm c, ?_⟩
      have := congrArg e.symm hc
      simpa [πR, map_mul] using this
  have hw_prime : (Ideal.span {πR}).IsPrime :=
    (Ideal.span_singleton_prime hπR_prime.ne_zero).mpr hπR_prime
  have hw_bot : Ideal.span {πR} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hπR_prime.ne_zero
  let w : HeightOneSpectrum R₁ := ⟨Ideal.span {πR}, hw_prime, hw_bot⟩
  have hw_notMem : w ∉ HeightOneSpectrum.primesAbove (𝓞 ℚ) R₁ placesTwoSeventeen := by
    rw [HeightOneSpectrum.mem_primesAbove_iff]
    rintro (h2w | h17w)
    · have h2R : (2 : R₁) ∈ w.asIdeal := by
        rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h2w
        exact h2w
      rw [show w.asIdeal = Ideal.span {πR} from rfl, Ideal.mem_span_singleton] at h2R
      obtain ⟨c, hc⟩ := h2R
      apply hπ2
      refine ⟨e c, ?_⟩
      have hc' := congrArg e hc
      rw [map_ofNat, map_mul, RingEquiv.apply_symm_apply] at hc'
      exact hc'
    · have h17R : (17 : R₁) ∈ w.asIdeal := by
        rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h17w
        exact h17w
      rw [show w.asIdeal = Ideal.span {πR} from rfl, Ideal.mem_span_singleton] at h17R
      obtain ⟨c, hc⟩ := h17R
      apply hπ17
      refine ⟨e c, ?_⟩
      have hc' := congrArg e hc
      rw [map_ofNat, map_mul, RingEquiv.apply_symm_apply] at hc'
      exact hc'
  have h2dvd : (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u₁) := hfac w hw_notMem
  have hzK : algebraMap R₁ KM (e.symm z) = (u₁ : KM) * (algebraMap R₁ KM (e.symm y)) ^ 2 := by
    rw [algebraMap_factorQuadMRingEquiv_symm z, algebraMap_factorQuadMRingEquiv_symm y]
    exact hz_eq
  have ha_notMem : e.symm a ∉ w.asIdeal := by
    rw [show w.asIdeal = Ideal.span {πR} from rfl, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    apply hna
    refine ⟨e c, ?_⟩
    have hc' := congrArg e hc
    rw [map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply] at hc'
    exact hc'
  have hval_z : w.valuation KM (algebraMap R₁ KM (e.symm z)) = WithZero.exp (-(k : ℤ)) := by
    have hzaR : e.symm z = πR ^ k * e.symm a := by
      rw [hza, map_mul, map_pow]
    rw [hzaR, map_mul, map_pow, map_mul, map_pow, w.valuation_of_algebraMap,
      w.intValuation_singleton hπR_prime.ne_zero rfl,
      (w.valuation_eq_one_iff_notMem (K := KM)).mpr ha_notMem, mul_one, ← WithZero.exp_nsmul]
    simp
  have hval_u₁ : w.valuation KM (u₁ : KM) =
      WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero u₁)) := by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq]
    rfl
  have hyK_ne : algebraMap R₁ KM (e.symm y) ≠ 0 := by
    rw [algebraMap_factorQuadMRingEquiv_symm]
    exact hyK
  obtain ⟨vy, hvy⟩ := WithZero.ne_zero_iff_exists.mp
    ((Valuation.ne_zero_iff (w.valuation KM)).mpr hyK_ne)
  have hval_eq := congrArg (w.valuation KM) hzK
  rw [hval_z, map_mul, map_pow, hval_u₁, ← hvy, ← WithZero.coe_pow] at hval_eq
  have hval_eq' : ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) =
      ((Multiplicative.ofAdd (Multiplicative.toAdd (w.valuationOfNeZero u₁)) * vy ^ 2 :
        Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [WithZero.coe_mul]
    exact hval_eq
  have hlog : (-(k : ℤ)) = Multiplicative.toAdd (w.valuationOfNeZero u₁) +
      2 * Multiplicative.toAdd vy := by
    have h'' := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp hval_eq')
    simpa [toAdd_mul, toAdd_pow] using h''
  obtain ⟨t, ht⟩ := h2dvd
  have h2k : (2 : ℤ) ∣ (k : ℤ) := ⟨-(t + Multiplicative.toAdd vy), by omega⟩
  obtain ⟨s, hs⟩ := h2k
  refine ⟨s.toNat, ?_⟩
  omega

/-! ### 5. Local condition at `ℚ₁₇`: eliminating `1 + i` and `4 − i` -/

section Local17

attribute [local instance 10000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion
local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private theorem padicInt_coe_ofNat' (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : ℤ_[17]) : ℚ_[17]) = OfNat.ofNat n := by
  rw [← Nat.cast_ofNat (R := ℤ_[17]), PadicInt.coe_natCast, Nat.cast_ofNat]

private theorem coe_int_add_mul_i17 (a b : ℤ) :
    (((a : ℤ_[17]) + (b : ℤ_[17]) * i17 : ℤ_[17]) : ℚ_[17]) =
      (a : ℚ_[17]) + (b : ℚ_[17]) * (i17 : ℚ_[17]) := by
  rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_intCast, PadicInt.coe_intCast]

private theorem toZMod_int_add_mul_i17 (a b : ℤ) :
    PadicInt.toZMod ((a : ℤ_[17]) + (b : ℤ_[17]) * i17) = (a : ZMod 17) + (b : ZMod 17) * 4 := by
  rw [map_add, map_mul, map_intCast, map_intCast, toZMod_i17]

/-- `a + b i17` is a square in `ℚ_[17]` when `a + 4b` is a nonzero square modulo 17. -/
theorem isSquare_int_add_mul_i17 (a b : ℤ) (c : ZMod 17) (hc : c ≠ 0)
    (h : (a : ZMod 17) + (b : ZMod 17) * 4 = c ^ 2) :
    IsSquare ((a : ℚ_[17]) + (b : ℚ_[17]) * (i17 : ℚ_[17])) := by
  have hsq := isSquare_of_toZMod_eq_sq (u := (a : ℤ_[17]) + (b : ℤ_[17]) * i17) hc
    (by rw [toZMod_int_add_mul_i17, h])
  rwa [coe_int_add_mul_i17] at hsq

/-- `‖a + b i17‖ = 1` when `a + 4b ≢ 0 (mod 17)`. -/
theorem norm_int_add_mul_i17_eq_one (a b : ℤ) (h : (a : ZMod 17) + (b : ZMod 17) * 4 ≠ 0) :
    ‖(a : ℚ_[17]) + (b : ℚ_[17]) * (i17 : ℚ_[17])‖ = 1 := by
  have hn := (toZMod_ne_zero_iff_norm_eq_one ((a : ℤ_[17]) + (b : ℤ_[17]) * i17)).mp
    (by rw [toZMod_int_add_mul_i17]; exact h)
  rwa [PadicInt.norm_def, coe_int_add_mul_i17] at hn

/-- `‖a + b i17‖ < 1` when `a + 4b ≡ 0 (mod 17)`. -/
theorem norm_int_add_mul_i17_lt_one (a b : ℤ) (h : (a : ZMod 17) + (b : ZMod 17) * 4 = 0) :
    ‖(a : ℚ_[17]) + (b : ℚ_[17]) * (i17 : ℚ_[17])‖ < 1 := by
  have hn := (toZMod_eq_zero_iff_norm_lt_one ((a : ℤ_[17]) + (b : ℤ_[17]) * i17)).mp
    (by rw [toZMod_int_add_mul_i17]; exact h)
  rwa [PadicInt.norm_def, coe_int_add_mul_i17] at hn

/-- The field embedding `embPos : K17 →+* ℚ_[17]` sending `T ↦ r₁ = −15 + 8 i17` (so
`i ↦ i17`). -/
noncomputable def embPos : K17 →+* ℚ_[17] :=
  AdjoinRoot.lift (algebraMap ℚ ℚ_[17]) r1_17 (by
    rw [show (factorQuad17 : ℚ[X]) = quad17 from rfl]
    simp only [quad17, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_C]
    simp only [map_ofNat]
    unfold r1_17
    linear_combination 64 * i17_coe_sq)

theorem embPos_root : embPos (AdjoinRoot.root (factorQuad17 : ℚ[X])) = r1_17 :=
  AdjoinRoot.lift_root _

theorem embPos_quadI : embPos quadI = (i17 : ℚ_[17]) := by
  rw [quadI, map_div₀, map_add, embPos_root, r1_17]
  simp only [map_ofNat]
  have h8 : (8 : ℚ_[17]) ≠ 0 := by norm_num
  field_simp
  ring

theorem embPos_mk (a b : ℤ) :
    embPos (gaussIntToQuad ⟨a, b⟩) = (a : ℚ_[17]) + (b : ℚ_[17]) * (i17 : ℚ_[17]) := by
  rw [gaussIntToQuad_mk, map_add, map_mul, map_intCast, map_intCast, embPos_quadI]

theorem embPos_gaussInt_ne_zero {z : GaussianInt} (hz : z ≠ 0) :
    embPos (gaussIntToQuad z) ≠ 0 := by
  intro h0
  have h1 : gaussIntToQuad z = 0 := embPos.injective (h0.trans (map_zero embPos).symm)
  exact hz (gaussIntToQuad_injective (h1.trans (map_zero gaussIntToQuad).symm))

/-- The two roots of `X² − 60X + 1156` in `ℚ_[17]`: `ρ = 30 + 16 i17 = 2(4 + i17)²`, a unit,
and `ρ' = 30 − 16 i17 = 2(4 − i17)²`, with `v₁₇(ρ') = 2`. -/
noncomputable def rhoM : ℚ_[17] := 30 + 16 * (i17 : ℚ_[17])
noncomputable def rhoM' : ℚ_[17] := 30 - 16 * (i17 : ℚ_[17])

theorem f_baseChange_17M :
    (modelM17.baseChange ℚ_[17]).toAffine.f = X * (X - C rhoM') * (X - C rhoM) := by
  have h1 : rhoM' + rhoM = 60 := by unfold rhoM rhoM'; ring
  have h2 : rhoM' * rhoM = 1156 := by unfold rhoM rhoM'; linear_combination -256 * i17_coe_sq
  rw [baseChange_f, f_modelM17]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  have h60 : algebraMap ℚ ℚ_[17] 60 = rhoM' + rhoM := by rw [h1]; norm_num
  have h1156 : algebraMap ℚ ℚ_[17] 1156 = rhoM' * rhoM := by rw [h2]; norm_num
  rw [h60, h1156, map_add, map_mul]
  ring

theorem eval_f_17M (x : ℚ_[17]) :
    (modelM17.baseChange ℚ_[17]).toAffine.f.eval x = x * (x - rhoM') * (x - rhoM) := by
  rw [f_baseChange_17M]
  simp

/-- Evaluation of `(modelM17 ⁄ ℚ₁₇).A` at `ρ = 30 + 16 i17`, composed with
`completionSeventeenEquiv`. -/
noncomputable def evRhoM :
    (modelM17.baseChange (placeSeventeen.adicCompletion ℚ)).toAffine.A →+* ℚ_[17] :=
  AdjoinRoot.lift completionSeventeenEquiv.toRingHom rhoM (by
    have hmap : (modelM17.baseChange (placeSeventeen.adicCompletion ℚ)).toAffine.f.map
        completionSeventeenEquiv.toRingHom =
        (modelM17.baseChange ℚ_[17]).toAffine.f := by
      rw [baseChange_f, baseChange_f, Polynomial.map_map]
      congr 1
      exact RingHom.ext_rat _ _
    rw [← Polynomial.eval_map, hmap, eval_f_17M]
    simp)

theorem evRhoM_comp_mapA :
    evRhoM.comp (modelM17.toAffine.mapA (placeSeventeen.adicCompletion ℚ)) =
      embPos.comp (eKM.toRingHom.comp projKM.toRingHom) := by
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext_rat _ _
  · show evRhoM (modelM17.toAffine.mapA (placeSeventeen.adicCompletion ℚ)
        (AdjoinRoot.root modelM17.toAffine.f)) =
      embPos (eKM (projKM (AdjoinRoot.root modelM17.toAffine.f)))
    have h1 : modelM17.toAffine.mapA (placeSeventeen.adicCompletion ℚ)
        (AdjoinRoot.root modelM17.toAffine.f) =
        AdjoinRoot.root (modelM17.baseChange (placeSeventeen.adicCompletion ℚ)).toAffine.f := by
      rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
    have h2 : projKM (AdjoinRoot.root modelM17.toAffine.f) =
        AdjoinRoot.root (factorQuadM : ℚ[X]) := by
      rw [projKM, ← AdjoinRoot.mk_X, AdjoinRoot.projFactor_mk, AdjoinRoot.mk_X]
    rw [h1, h2, eKM_apply, toK17_root, evRhoM, AdjoinRoot.lift_root]
    simp only [map_add, map_mul, map_ofNat, embPos_quadI]
    rfl

open scoped Classical in
/-- **Core 17-adic computation**: for every point `P` of `modelM17` over `ℚ₁₇`, the
`ρ`-component of `μ(P)` is a square in `ℚ_[17]`. -/
theorem isSquare_evRhoM_of_localCondition {u : modelM17.toAffine.Aˣ}
    (hu : (QuotientGroup.mk u : modelM17.toAffine.M) ∈
      modelM17.toAffine.localCondition (placeSeventeen.adicCompletion ℚ)) :
    IsSquare (embPos (eKM (projKM (u : modelM17.toAffine.A)))) := by
  let L := placeSeventeen.adicCompletion ℚ
  let e := completionSeventeenEquiv
  have hev : embPos (eKM (projKM (u : modelM17.toAffine.A))) =
      evRhoM (modelM17.toAffine.mapA L (u : modelM17.toAffine.A)) :=
    (RingHom.congr_fun evRhoM_comp_mapA (u : modelM17.toAffine.A)).symm
  rw [hev]
  rw [mem_localCondition_iff, localRes_mk] at hu
  obtain ⟨P, hP⟩ := hu
  have hP' : (modelM17.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      (QuotientGroup.mk (Units.map (modelM17.toAffine.mapA L).toMonoidHom u) :
        (modelM17.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  have sq_of_eq : ∀ {a : (modelM17.baseChange L).toAffine.Aˣ},
      (QuotientGroup.mk a : (modelM17.baseChange L).toAffine.M) =
        (QuotientGroup.mk (Units.map (modelM17.toAffine.mapA L).toMonoidHom u) :
          (modelM17.baseChange L).toAffine.M) →
      IsSquare (evRhoM (a : (modelM17.baseChange L).toAffine.A)) →
      IsSquare (evRhoM (modelM17.toAffine.mapA L (u : modelM17.toAffine.A))) := by
    intro a ha ⟨s, hs⟩
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp ha
    have hu_eq : Units.map (modelM17.toAffine.mapA L).toMonoidHom u = a * z ^ 2 := by
      have hz' : z ^ 2 = a⁻¹ * Units.map (modelM17.toAffine.mapA L).toMonoidHom u := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg (fun x : _ˣ => evRhoM (x : (modelM17.baseChange L).toAffine.A)) hu_eq
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mul,
      Units.val_pow_eq_pow_val, map_mul, map_pow, hs] at hv
    exact ⟨s * evRhoM (z : _), by rw [hv]; ring⟩
  have hrho_eq : -rhoM = ((-30 : ℤ) : ℚ_[17]) + ((-16 : ℤ) : ℚ_[17]) * (i17 : ℚ_[17]) := by
    unfold rhoM
    push_cast
    ring
  have hnormrho : ‖rhoM‖ = 1 := by
    rw [← norm_neg, hrho_eq]
    exact norm_int_add_mul_i17_eq_one (-30) (-16) (by decide)
  have hrho0 : rhoM ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnormrho
    norm_num at hnormrho
  have hsq_neg_rho : IsSquare (-rhoM) := by
    rw [hrho_eq]
    exact isSquare_int_add_mul_i17 (-30) (-16) 5 (by decide) (by decide)
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt, ← Point.zero_def, μ₀_zero] at hP'
    exact sq_of_eq hP' ⟨1, by simp⟩
  · rw [hPt, μ₀_some] at hP'
    set x' : ℚ_[17] := e x
    set y' : ℚ_[17] := e y
    have hevalf : e ((modelM17.baseChange L).toAffine.f.eval x) =
        (modelM17.baseChange ℚ_[17]).toAffine.f.eval x' := by
      rw [baseChange_f, baseChange_f, f_modelM17]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
        map_add, map_sub, map_mul, map_pow]
      rw [e.commutes, e.commutes]
    have heq' : y' ^ 2 = x' * (x' - rhoM') * (x' - rhoM) := by
      have heqL := (equation_iff_eval_f_eq_sq _ x y).mp hxy.1
      have h1 := congrArg e heqL
      rw [hevalf, eval_f_17M, map_pow] at h1
      exact h1.symm
    by_cases hfx : (modelM17.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hfx] at hP'
      refine sq_of_eq hP' ?_
      have hx' : x' * (x' - rhoM') * (x' - rhoM) = 0 := by
        rw [← eval_f_17M, ← hevalf, hfx, map_zero]
      have hev_mk : ∀ q : L[X],
          evRhoM (AdjoinRoot.mk (modelM17.baseChange L).toAffine.f q) =
            (q.map e.toRingHom).eval rhoM := fun q => by
        rw [evRhoM, AdjoinRoot.lift_mk, Polynomial.eval_map]
      have hC : evRhoM (AdjoinRoot.mk (modelM17.baseChange L).toAffine.f (C x)) = x' := by
        rw [hev_mk, Polynomial.map_C, Polynomial.eval_C]; rfl
      have hX : evRhoM (AdjoinRoot.mk (modelM17.baseChange L).toAffine.f X) = rhoM := by
        rw [hev_mk, Polynomial.map_X, Polynomial.eval_X]
      have hfc : evRhoM (AdjoinRoot.mk (modelM17.baseChange L).toAffine.f
            ((modelM17.baseChange L).toAffine.fCofactor x)) =
          rhoM ^ 2 + (x' + -60) * rhoM + (x' ^ 2 + -60 * x' + 1156) := by
        rw [hev_mk]
        simp only [Affine.fCofactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C,
          map_add, map_mul, map_pow]
        have ha2 : e.toRingHom (modelM17.baseChange L).toAffine.a₂ = -60 := by
          change e (algebraMap ℚ L (-60)) = -60
          rw [e.commutes]; norm_num
        have ha4 : e.toRingHom (modelM17.baseChange L).toAffine.a₄ = 1156 := by
          change e (algebraMap ℚ L 1156) = 1156
          rw [e.commutes]; norm_num
        have hx : e.toRingHom x = x' := rfl
        rw [ha2, ha4, hx]
      rw [IsUnit.unit_spec, map_add, map_sub, map_add evRhoM, map_sub evRhoM, hC, hX, hfc]
      rcases mul_eq_zero.mp hx' with h01 | hr
      · rcases mul_eq_zero.mp h01 with hx0 | hr'
        · -- `x = 0`: the value is `−ρ`
          rw [hx0]
          convert hsq_neg_rho using 1
          unfold rhoM
          linear_combination 256 * i17_coe_sq
        · -- `x = ρ'`: the value is `ρ' − ρ = −32 i17`
          rw [sub_eq_zero.mp hr']
          convert isSquare_int_add_mul_i17 0 (-32) 5 (by decide) (by decide) using 1
          unfold rhoM rhoM'
          push_cast
          linear_combination 256 * i17_coe_sq
      · -- `x = ρ`: the value is `f'(ρ) = −512 + 960 i17`
        rw [sub_eq_zero.mp hr]
        convert isSquare_int_add_mul_i17 (-512) 960 8 (by decide) (by decide) using 1
        unfold rhoM
        push_cast
        linear_combination 768 * i17_coe_sq
    · rw [μX_of_eval_f_ne_zero hfx] at hP'
      refine sq_of_eq hP' ?_
      have hC : evRhoM (AdjoinRoot.mk (modelM17.baseChange L).toAffine.f (C x)) = x' := by
        rw [evRhoM, AdjoinRoot.lift_mk, Polynomial.eval₂_C]; rfl
      have hX : evRhoM (AdjoinRoot.mk (modelM17.baseChange L).toAffine.f X) = rhoM := by
        rw [evRhoM, AdjoinRoot.lift_mk, Polynomial.eval₂_X]
      rw [IsUnit.unit_spec, map_sub, map_sub evRhoM, hC, hX]
      have hy'0 : y' ≠ 0 := by
        intro h0
        have hfx' : (modelM17.baseChange ℚ_[17]).toAffine.f.eval x' = 0 := by
          rw [eval_f_17M, ← heq', h0, zero_pow two_ne_zero]
        exact hfx (e.injective (by rw [hevalf, hfx', map_zero]))
      by_cases hxnorm : ‖x'‖ < 1
      · -- `x' − ρ = (−ρ)(1 − x'/ρ)` with `−ρ` a unit square
        have hlt : ‖-(x' / rhoM)‖ < 1 := by
          rw [norm_neg, norm_div, hnormrho, div_one]
          exact hxnorm
        have hmul : x' - rhoM = -rhoM * (1 + -(x' / rhoM)) := by
          field_simp
          ring
        rw [hmul]
        exact hsq_neg_rho.mul (isSquare_one_add_of_norm_lt_one hlt)
      · -- `x'(x' − ρ')` is a square, hence so is `x' − ρ = y'² / (x'(x' − ρ'))`
        have hx1 : 1 ≤ ‖x'‖ := not_lt.mp hxnorm
        have hx'0 : x' ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hx1; norm_num at hx1
        have hrho'_lt : ‖rhoM'‖ < 1 := by
          have h : rhoM' = ((30 : ℤ) : ℚ_[17]) + ((-16 : ℤ) : ℚ_[17]) * (i17 : ℚ_[17]) := by
            unfold rhoM'
            push_cast
            ring
          rw [h]
          exact norm_int_add_mul_i17_lt_one 30 (-16) (by decide)
        have hlt : ‖-(rhoM' * x'⁻¹)‖ < 1 := by
          rw [norm_neg, norm_mul, norm_inv]
          have hinv : ‖x'‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
          calc ‖rhoM'‖ * ‖x'‖⁻¹ ≤ ‖rhoM'‖ * 1 :=
                mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
            _ < 1 := by linarith
        obtain ⟨s, hs⟩ := isSquare_one_add_of_norm_lt_one hlt
        have hxx : x' * (x' - rhoM') = (x' * s) ^ 2 := by
          have h1 : 1 - rhoM' * x'⁻¹ = s * s := by
            simpa [sub_eq_add_neg] using hs
          calc x' * (x' - rhoM') = x' ^ 2 * (1 - rhoM' * x'⁻¹) := by field_simp [hx'0]
            _ = x' ^ 2 * (s * s) := by rw [h1]
            _ = (x' * s) ^ 2 := by ring
        have hxs0 : x' * s ≠ 0 := by
          intro h0
          rw [h0, zero_pow two_ne_zero] at hxx
          rw [hxx, zero_mul] at heq'
          exact hy'0 (sq_eq_zero_iff.mp heq')
        refine ⟨y' / (x' * s), ?_⟩
        rw [← sq, div_pow, ← hxx, heq',
          mul_div_cancel_left₀ _ (by rw [hxx]; exact pow_ne_zero 2 hxs0)]

/-- `embPos i = i17` is a nonzero square in `ℚ_[17]` (`4 = 2²`). -/
theorem isSquare_embPos_gI : IsSquare (embPos (gaussIntToQuad gI)) := by
  rw [embPos_mk]
  exact isSquare_int_add_mul_i17 0 1 2 (by decide) (by decide)

/-- `embPos (4 + i) = 4 + i17` is a nonzero square in `ℚ_[17]` (`4 + 4 = 8 = 5²`). -/
theorem isSquare_embPos_gFourPlusI : IsSquare (embPos (gaussIntToQuad gFourPlusI)) := by
  rw [embPos_mk]
  exact isSquare_int_add_mul_i17 4 1 5 (by decide) (by decide)

/-- `embPos (1 + i) = 1 + i17` is a 17-adic unit that is NOT a square (`1 + 4 = 5`, a non-square
mod 17). -/
theorem not_isSquare_embPos_gOnePlusI : ¬ IsSquare (embPos (gaussIntToQuad gOnePlusI)) := by
  rintro ⟨z, hz⟩
  have h1 : embPos (gaussIntToQuad gOnePlusI) = ((1 + i17 : ℤ_[17]) : ℚ_[17]) := by
    rw [embPos_mk]; simp
  rw [h1] at hz
  have hnorm1 : ‖(1 + i17 : ℤ_[17])‖ = 1 :=
    (toZMod_ne_zero_iff_norm_eq_one (1 + i17)).mp (by
      simp only [map_add, map_one, toZMod_i17]; decide)
  have hznorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      have h := congrArg norm hz
      rw [norm_mul, ← sq, ← PadicInt.norm_def, hnorm1] at h
      exact h.symm
    nlinarith [norm_nonneg z]
  let zZ : ℤ_[17] := ⟨z, hznorm.le⟩
  have hzZ : (1 + i17 : ℤ_[17]) = zZ * zZ := by
    apply Subtype.ext
    change ((1 + i17 : ℤ_[17]) : ℚ_[17]) = z * z
    exact hz
  have hmod := congrArg PadicInt.toZMod hzZ
  simp only [map_add, map_one, map_mul, toZMod_i17] at hmod
  have hno : ∀ c : ZMod 17, (1 + 4 : ZMod 17) ≠ c * c := by decide
  exact hno (PadicInt.toZMod zZ) hmod

/-- `v₁₇(embPos (4 − i)) = 1`. -/
theorem valuation_embPos_gFourMinusI :
    Padic.valuation (embPos (gaussIntToQuad gFourMinusI)) = 1 := by
  have h4m : embPos (gaussIntToQuad gFourMinusI) = ((4 - i17 : ℤ_[17]) : ℚ_[17]) := by
    rw [embPos_mk, PadicInt.coe_sub, padicInt_coe_ofNat']
    push_cast
    ring
  have hprod : (4 - i17 : ℤ_[17]) * (4 + i17 : ℤ_[17]) = ((17 : ℕ) : ℤ_[17]) := by
    push_cast
    linear_combination -i17_sq
  have h4p_norm : ‖(4 + i17 : ℤ_[17])‖ = 1 :=
    (toZMod_ne_zero_iff_norm_eq_one (4 + i17)).mp (by
      simp only [map_add, map_ofNat, toZMod_i17]; decide)
  have h4p_ne : (4 + i17 : ℤ_[17]) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h4p_norm; norm_num at h4p_norm
  have h4p_val : (4 + i17 : ℤ_[17]).valuation = 0 := by
    by_contra hne
    have hpos : 1 ≤ (4 + i17 : ℤ_[17]).valuation := Nat.one_le_iff_ne_zero.mpr hne
    have hle := (PadicInt.norm_le_pow_iff_le_valuation (4 + i17) h4p_ne 1).mpr hpos
    rw [h4p_norm] at hle
    norm_num at hle
  have h4m_ne : (4 - i17 : ℤ_[17]) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (by norm_num : (0 : ℤ_[17]) ≠ ((17 : ℕ) : ℤ_[17])) hprod
  have hval_prod := congrArg PadicInt.valuation hprod
  rw [PadicInt.valuation_mul h4m_ne h4p_ne, h4p_val, add_zero, PadicInt.valuation_p] at hval_prod
  rw [h4m, PadicInt.valuation_coe, hval_prod]
  rfl

/-- `v₁₇(embPos (1 + i)) = 0`. -/
theorem valuation_embPos_gOnePlusI :
    Padic.valuation (embPos (gaussIntToQuad gOnePlusI)) = 0 := by
  have h1 : embPos (gaussIntToQuad gOnePlusI) = ((1 + i17 : ℤ_[17]) : ℚ_[17]) := by
    rw [embPos_mk]; simp
  have hnorm : ‖(1 + i17 : ℤ_[17])‖ = 1 :=
    (toZMod_ne_zero_iff_norm_eq_one (1 + i17)).mp (by
      simp only [map_add, map_one, toZMod_i17]; decide)
  have hne : (1 + i17 : ℤ_[17]) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hval : (1 + i17 : ℤ_[17]).valuation = 0 := by
    by_contra hne0
    have hpos : 1 ≤ (1 + i17 : ℤ_[17]).valuation := Nat.one_le_iff_ne_zero.mpr hne0
    have hle := (PadicInt.norm_le_pow_iff_le_valuation (1 + i17) hne 1).mpr hpos
    rw [hnorm] at hle
    norm_num at hle
  rw [h1, PadicInt.valuation_coe, hval]
  rfl

private theorem modSq_one_mul (c : K17ModSq) : 1 * c = c := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_one, ← QuotientGroup.mk_mul, one_mul]

private theorem modSq_mul_one (c : K17ModSq) : c * 1 = c := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
  rw [← QuotientGroup.mk_one, ← QuotientGroup.mk_mul, mul_one]

open scoped Classical in
/-- **After imposing the 17-adic condition, `psiM17 m` lies in `{1, [i], [4 + i], [i(4 + i)]}`.** -/
theorem psiM17_mem_four_of_mem_selmerGroup₂ {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)]
    {m : modelM17.toAffine.M} (hm : m ∈ modelM17.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) :
    psiM17 m = 1 ∨ psiM17 m = clsI ∨ psiM17 m = cls4pI ∨ psiM17 m = clsI * cls4pI := by
  have hmA := selmerGroup₂_modelM17_le_selmerGroupA Loc hm
  obtain ⟨bI, b2, b4p, b4m, hpsi_orig⟩ := psiM17_mem_gen_of_mem_selmerGroupA hmA
  have hloc17 := ((modelM17.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).2.1 placeSeventeen
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  have hsq_u : IsSquare (embPos (eKM (projKM (u : modelM17.toAffine.A)))) :=
    isSquare_evRhoM_of_localCondition hloc17
  let g1 : GaussianInt := if bI then gI else 1
  let g2 : GaussianInt := if b2 then gOnePlusI else 1
  let g3 : GaussianInt := if b4p then gFourPlusI else 1
  let g4 : GaussianInt := if b4m then gFourMinusI else 1
  have hg1 : g1 ≠ 0 := by dsimp [g1]; cases bI <;> decide
  have hg2 : g2 ≠ 0 := by dsimp [g2]; cases b2 <;> decide
  have hg3 : g3 ≠ 0 := by dsimp [g3]; cases b4p <;> decide
  have hg4 : g4 ≠ 0 := by dsimp [g4]; cases b4m <;> decide
  let prodG : GaussianInt := g1 * g2 * g3 * g4
  have hprodG_ne : prodG ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hg1 hg2) hg3) hg4
  have hmk_prod : mkGaussModSq prodG hprodG_ne = genProd bI b2 b4p b4m := by
    have h1 : mkGaussModSq g1 hg1 = if bI then clsI else 1 := by
      dsimp [g1]; cases bI <;> simp [clsI, mkGaussModSq_one]
    have h2 : mkGaussModSq g2 hg2 = if b2 then cls1pI else 1 := by
      dsimp [g2]; cases b2 <;> simp [cls1pI, mkGaussModSq_one]
    have h3 : mkGaussModSq g3 hg3 = if b4p then cls4pI else 1 := by
      dsimp [g3]; cases b4p <;> simp [cls4pI, mkGaussModSq_one]
    have h4 : mkGaussModSq g4 hg4 = if b4m then cls4mI else 1 := by
      dsimp [g4]; cases b4m <;> simp [cls4mI, mkGaussModSq_one]
    dsimp [prodG, genProd]
    rw [mkGaussModSq_mul (mul_ne_zero (mul_ne_zero hg1 hg2) hg3) hg4,
      mkGaussModSq_mul (mul_ne_zero hg1 hg2) hg3, mkGaussModSq_mul hg1 hg2, h1, h2, h3, h4]
  have hpsi := hpsi_orig
  rw [← hmk_prod, psiM17_mk, mkGaussModSq, QuotientGroup.eq] at hpsi
  obtain ⟨z, hz⟩ := hpsi
  have hval_eq : gaussIntToQuad prodG =
      eKM (projKM (u : modelM17.toAffine.A)) * (z : K17) ^ 2 := by
    have hz' : Units.mk0 (gaussIntToQuad prodG)
          ((map_ne_zero_iff _ gaussIntToQuad_injective).mpr hprodG_ne) =
        Units.map (eKM.toRingHom.comp projKM.toRingHom).toMonoidHom u * z ^ 2 := by
      have h : z ^ 2 = (Units.map (eKM.toRingHom.comp projKM.toRingHom).toMonoidHom u)⁻¹ *
          Units.mk0 (gaussIntToQuad prodG) _ := hz
      rw [h, mul_inv_cancel_left]
    have hv := congrArg Units.val hz'
    rw [Units.val_mk0, Units.val_mul, Units.val_pow_eq_pow_val, val_psiM17_unit] at hv
    exact hv
  have hsq_prod : IsSquare (embPos (gaussIntToQuad prodG)) := by
    rw [hval_eq, map_mul, map_pow]
    obtain ⟨s, hs⟩ := hsq_u
    exact ⟨s * embPos (z : K17), by rw [hs]; ring⟩
  have hsq_rem : IsSquare (embPos (gaussIntToQuad (g2 * g4))) := by
    have hfactor : embPos (gaussIntToQuad prodG) =
        embPos (gaussIntToQuad g1) * embPos (gaussIntToQuad g3) *
        embPos (gaussIntToQuad (g2 * g4)) := by
      dsimp [prodG]
      simp only [map_mul]
      ring
    have hsqI : IsSquare (embPos (gaussIntToQuad g1)) := by
      dsimp [g1]; cases bI
      · exact ⟨1, by simp⟩
      · exact isSquare_embPos_gI
    have hsq4p : IsSquare (embPos (gaussIntToQuad g3)) := by
      dsimp [g3]; cases b4p
      · exact ⟨1, by simp⟩
      · exact isSquare_embPos_gFourPlusI
    have hneI : embPos (gaussIntToQuad g1) ≠ 0 := embPos_gaussInt_ne_zero hg1
    have hne4p : embPos (gaussIntToQuad g3) ≠ 0 := embPos_gaussInt_ne_zero hg3
    obtain ⟨s, hs⟩ := hsq_prod
    obtain ⟨s1, hs1⟩ := hsqI
    obtain ⟨s2, hs2⟩ := hsq4p
    have hs1_ne : s1 ≠ 0 := by rintro rfl; rw [mul_zero] at hs1; exact hneI hs1
    have hs2_ne : s2 ≠ 0 := by rintro rfl; rw [mul_zero] at hs2; exact hne4p hs2
    refine ⟨s / (s1 * s2), ?_⟩
    rw [hfactor, hs1, hs2] at hs
    field_simp [hs1_ne, hs2_ne]
    linear_combination hs
  have hb4m_false : b4m = false := by
    by_contra hb4m
    have hb4m' : b4m = true := Bool.eq_true_of_not_eq_false hb4m
    have hg4_eq : g4 = gFourMinusI := by dsimp [g4]; rw [hb4m']; simp
    rw [hg4_eq] at hsq_rem
    obtain ⟨w, hw⟩ := hsq_rem
    have hne1 : embPos (gaussIntToQuad g2) ≠ 0 := embPos_gaussInt_ne_zero hg2
    have hne4m : embPos (gaussIntToQuad gFourMinusI) ≠ 0 :=
      embPos_gaussInt_ne_zero gFourMinusI_ne_zero
    have hval_lhs : Padic.valuation (embPos (gaussIntToQuad (g2 * gFourMinusI))) = 1 := by
      rw [map_mul, map_mul, Padic.valuation_mul hne1 hne4m, valuation_embPos_gFourMinusI]
      dsimp [g2]
      cases b2
      · simp
      · simp [valuation_embPos_gOnePlusI]
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [mul_zero, map_mul, map_mul] at hw
      exact mul_ne_zero hne1 hne4m hw
    have hval_rhs : Padic.valuation (w * w) = 2 * Padic.valuation w := by
      rw [Padic.valuation_mul hw0 hw0]; omega
    rw [hw, hval_rhs] at hval_lhs
    omega
  have hb2_false : b2 = false := by
    by_contra hb2
    have hb2' : b2 = true := Bool.eq_true_of_not_eq_false hb2
    have hg2_eq : g2 = gOnePlusI := by dsimp [g2]; rw [hb2']; simp
    have hg4_eq : g4 = 1 := by dsimp [g4]; rw [hb4m_false]; simp
    rw [hg2_eq, hg4_eq, mul_one] at hsq_rem
    exact not_isSquare_embPos_gOnePlusI hsq_rem
  rw [hpsi_orig, hb2_false, hb4m_false]
  cases bI <;> cases b4p <;> simp [genProd, modSq_one_mul, modSq_mul_one]

end Local17

/-! ### 6. `#Sel₂ = 4`, `#M17(ℚ)[2] = 2`, and `Ш(M17)[2] = 0` -/

open scoped Classical in
/-- **`#Sel₂(modelM17/ℚ) ≤ 4`**, for every auxiliary family `Loc`. -/
theorem card_selmerGroup₂_modelM17_le_four {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (modelM17.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) ≤ 4 := by
  let S := modelM17.toAffine.selmerGroup₂ (𝓞 ℚ) Loc
  let g : Fin 4 → K17ModSq := ![1, clsI, cls4pI, clsI * cls4pI]
  have hex : ∀ m : S, ∃ k : Fin 4, psiM17 (m : modelM17.toAffine.M) = g k := fun m => by
    rcases psiM17_mem_four_of_mem_selmerGroup₂ Loc m.property with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
  choose k hk using hex
  have hk_inj : Function.Injective k := by
    intro m₁ m₂ hkeq
    have h1 := ((modelM17.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp m₁.property).1
    have h2 := ((modelM17.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp m₂.property).1
    exact Subtype.ext (psiM17_injective_on_ker_normM h1 h2 (by rw [hk, hk, hkeq]))
  exact (Nat.card_le_card_of_injective k hk_inj).trans (by simp)

theorem nonsingular_T0_modelM17 : modelM17.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_iff', Affine.equation_iff']
  norm_num

/-- The rational 2-torsion point `T₀ = (0, 0)` on `modelM17` (the image of `T2_M17 = (−20, 0)`). -/
noncomputable def T0_modelM17 : modelM17.toAffine.Point :=
  .some 0 0 nonsingular_T0_modelM17

theorem T0_modelM17_ne_zero : T0_modelM17 ≠ 0 := Point.some_ne_zero _

theorem two_nsmul_T0_modelM17 [DecidableEq ℚ] : 2 • T0_modelM17 = 0 := by
  rw [two_nsmul, T0_modelM17, Point.add_self_of_Y_eq (by simp [Affine.negY])]

/-- The points of `modelM17` and `M17` correspond under `changeM`. -/
noncomputable def pointEquivM : modelM17.toAffine.Point ≃+ (M17⁄ℚ).toAffine.Point := by
  rw [← changeM_smul]
  exact Point.addEquivVariableChange (M17⁄ℚ) changeM

private theorem finrank_point_modelM17_default : finrank ℤ modelM17.toAffine.Point = 1 := by
  rw [pointEquivM.toIntLinearEquiv.finrank_eq]
  exact finrank_point_twist17_eq_one

/-- **The rank of `modelM17` over `ℚ` is 1**, whichever decidable equality the group law uses. -/
theorem finrank_point_modelM17 [DecidableEq ℚ] : finrank ℤ modelM17.toAffine.Point = 1 := by
  convert finrank_point_modelM17_default

section RankClassical
noncomputable local instance (priority := high) : DecidableEq ℚ :=
  fun a b => Classical.propDecidable (a = b)

private theorem finrank_point_modelM17_cl : finrank ℤ modelM17.toAffine.Point = 1 :=
  finrank_point_modelM17

private theorem card_range_μ_modelM17_le_four_cl :
    Nat.card (μ (W := modelM17.toAffine)).range ≤ 4 := by
  have : Finite (modelM17.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ)) :=
    modelM17.toAffine.finite_selmerGroup₂ _
  exact (Subgroup.card_le_of_le
    (modelM17.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ))).trans
    (card_selmerGroup₂_modelM17_le_four (fun _ : Unit => ℝ))

private theorem two_le_card_ker_nsmul_two_modelM17_cl :
    2 ≤ Nat.card (nsmulAddMonoidHom (α := modelM17.toAffine.Point) 2).ker := by
  have hfg : AddGroup.FG modelM17.toAffine.Point :=
    fg_point_of_numberField (W := modelM17.toAffine)
  have hfin_sel : Finite (modelM17.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ)) :=
    modelM17.toAffine.finite_selmerGroup₂ _
  have hfin_rng : Finite (μ (W := modelM17.toAffine)).range :=
    Finite.of_injective _ (Subgroup.inclusion_injective
      (modelM17.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit => ℝ)))
  have hpos : 0 < Nat.card (μ (W := modelM17.toAffine)).range := Nat.card_pos
  rw [modelM17.toAffine.card_range_μ] at hpos
  have hker_ne : Nat.card (nsmulAddMonoidHom (α := modelM17.toAffine.Point) 2).ker ≠ 0 :=
    right_ne_zero_of_mul hpos.ne'
  have : Finite (nsmulAddMonoidHom (α := modelM17.toAffine.Point) 2).ker :=
    Nat.finite_of_card_ne_zero hker_ne
  refine Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨0, ⟨T0_modelM17, ?_⟩, ?_⟩⟩
  · rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
    exact two_nsmul_T0_modelM17
  · intro h
    exact T0_modelM17_ne_zero (congrArg Subtype.val h).symm

private theorem card_ker_nsmul_two_modelM17_cl :
    Nat.card (nsmulAddMonoidHom (α := modelM17.toAffine.Point) 2).ker = 2 := by
  have hfg : AddGroup.FG modelM17.toAffine.Point :=
    fg_point_of_numberField (W := modelM17.toAffine)
  have hle := card_range_μ_modelM17_le_four_cl
  rw [modelM17.toAffine.card_range_μ, finrank_point_modelM17_cl, pow_one] at hle
  have hker := two_le_card_ker_nsmul_two_modelM17_cl
  omega

end RankClassical

/-- **`#modelM17(ℚ)[2] = 2`**. -/
theorem card_ker_nsmul_two_modelM17 [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := modelM17.toAffine.Point) 2).ker = 2 := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact card_ker_nsmul_two_modelM17_cl

open scoped Classical in
/-- **`#Sel₂(modelM17/ℚ) = 4`**, for every auxiliary family `Loc`. -/
theorem card_selmerGroup₂_modelM17_eq_four {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    Nat.card (modelM17.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) = 4 := by
  have hle := card_selmerGroup₂_modelM17_le_four Loc
  have hge := modelM17.toAffine.pow_rank_le_card_selmerGroup₂ Loc
  rw [finrank_point_modelM17_cl, card_ker_nsmul_two_modelM17_cl] at hge
  omega

/-- **`Ш(modelM17)[2] = 0`**. -/
theorem sha_torsionBy_two_modelM17 :
    AddSubgroup.torsionBy modelM17.sha 2 = ⊥ := by
  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [card_selmerGroup₂_modelM17_eq_four, finrank_point_modelM17, card_ker_nsmul_two_modelM17]
  norm_num

/-- **`Ш(M17/ℚ)[2] = 0`** for `M17 : y² = x³ − 44x + 7120`, the twist of `17a1` by `−8`. -/
theorem sha_torsionBy_two_M17 : AddSubgroup.torsionBy (M17⁄ℚ).sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange changeM changeM_smul 2
    sha_torsionBy_two_modelM17

/-- **`Ш(M17/ℚ)[p] = 0` for every prime `p`**: `p = 2` here, odd `p` by `sha_twist17_eq_bot`. -/
theorem sha_torsionBy_prime_M17 {p : ℕ} [Fact p.Prime] :
    AddSubgroup.torsionBy (M17⁄ℚ).sha p = ⊥ := by
  by_cases hp2 : p = 2
  · subst hp2
    exact sha_torsionBy_two_M17
  · exact sha_twist17_eq_bot hp2

end TauTrack.TwistFamily.ShaTwo17
