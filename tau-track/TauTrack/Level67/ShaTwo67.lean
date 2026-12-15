/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level67.Cubic268
import TauTrack.Level67.Modularity67
import TauTrack.S51.Rank389Exact
import TauTrack.S51.ShaTwo
import TauTrack.S52.ParityObstruction
import TauTrack.S56.ShaTransfer
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The 2-Selmer group of `67a1` is trivial, rank 0, and `Ш(67a1)[2] = 0`

`67a1 : y² + y = x³ + x² − 12x − 21` (`Δ = −67`). Completing the square `y ↦ y − 1/2`
gives the model `W : y² = f(x) = x³ + x² − 12x − 83/4`, and `β = 4x² − 6x − 35` satisfies
`β³ − β² − 3β + 5 = 0` (`x = (β² − 3β − 2)/2`), so the étale algebra `A = ℚ[T]⧸(f)` of the
2-descent is the cubic field of polynomial discriminant `−268` (`Cubic268`: class number 1,
unit rank 1, `(β − 1)` the only prime above 2).

* `selmerGroup₂_curve67a1Model_le_selmerGroupA_empty`: every 2-Selmer class is unramified
  everywhere (the norm condition eliminates 2 via `Cubic268`).
* `card_selmerGroupA_empty_curve67a1Model`: `#A(∅, 2) = 2^(1+1) = 4`.
* `unitEta67`: the unit `η = β + 2 = 4T² − 6T − 33`, with inverse `2T + 5` and norm `1`.
* Over any field `L ⊇ ℚ` with a valuation subring `O` and a ring homomorphism `ρ : O →+* ZMod 4`
  (in particular `ℚ₂`), `[η]` is not in `localCondition L` (`unitEta67_notMem_localCondition`):
  in coordinates `4s = U + Vβ + Wβ²`, both `1 = η·s²` and `x − T = η·s²` force all scaled
  coordinates to be even modulo 4.
* `selmerGroup₂_curve67a1Model_eq_bot`: **`Sel₂(W/ℚ) = 1`**.
* `finrank_point_E67Q`: **`rank 67a1(ℚ) = 0`**.
* `sha_torsionBy_two_E67Q`: **`Ш(67a1)[2] = 0`**.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.S51 (placesAboveTwo valuation_two_of_notMem NormClass)
open scoped NumberField

namespace TauTrack.Level67

/-! ### The short model `y² = x³ + x² − 12x − 83/4` of `67a1` -/

/-- The model `y² = x³ + x² − 12x − 83/4` of `67a1`. -/
abbrev curve67a1Model : WeierstrassCurve ℚ := ⟨0, 1, 0, -12, -83 / 4⟩

instance : curve67a1Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve67a1Model : curve67a1Model.Δ = -67 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve67a1Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve67a1Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `y ↦ y − 1/2` (`u = 1`, `r = s = 0`, `t = −1/2`) from `67a1`. -/
def variableChange67 : VariableChange ℚ := ⟨1, 0, 0, -1 / 2⟩

theorem variableChange67_smul : variableChange67 • E67Q = curve67a1Model := by
  ext <;> simp [variableChange67, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, E67Q, curve67a1] <;> norm_num

theorem f_curve67a1Model : curve67a1Model.toAffine.f = X ^ 3 + X ^ 2 - 12 * X - C (83 / 4) := by
  change X ^ 3 + C 1 * X ^ 2 + C (-12) * X + C (-83 / 4) = X ^ 3 + X ^ 2 - 12 * X - C (83 / 4)
  rw [show (-83 / 4 : ℚ) = -(83 / 4) by norm_num, map_one, one_mul, map_neg, map_neg, map_ofNat]
  ring

theorem discr_f_curve67a1Model : curve67a1Model.toAffine.f.discr = -(67 / 16) := by
  rw [f_curve67a1Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_mul, coeff_X_pow, coeff_X, coeff_C]

/-! ### The cubic field: `f` is irreducible and `β = 4T² − 6T − 35` satisfies `X³ − X² − 3X + 5` -/

private theorem irreducible_map_cubic268 :
    Irreducible ((X ^ 3 - X ^ 2 - 3 * X + 5 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h4 := congrArg (Int.cast : ℤ → ZMod 4) hm
    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h4
    generalize (m : ZMod 4) = y at h4
    revert y
    decide

/-- `X³ − X² − 3X + 5` is irreducible over `ℤ` (no root modulo 4, and Gauss's lemma). -/
theorem irreducible_cubic268_int : Irreducible (X ^ 3 - X ^ 2 - 3 * X + 5 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 - X ^ 2 - 3 * X + 5 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic268

/-- `X³ − X² − 3X + 5` is irreducible over `ℚ`. -/
theorem irreducible_cubic268_rat : Irreducible (X ^ 3 - X ^ 2 - 3 * X + 5 : ℚ[X]) := by
  simpa using irreducible_map_cubic268

/-- `f` has no rational root: a root `x` would give the root `4x² − 6x − 35` of `X³ − X² − 3X + 5`. -/
theorem eval_f_curve67a1Model_ne_zero (x : ℚ) : curve67a1Model.toAffine.f.eval x ≠ 0 := by
  rw [f_curve67a1Model]
  intro hx
  have hroot : IsRoot (X ^ 3 - X ^ 2 - 3 * X + 5 : ℚ[X]) (4 * x ^ 2 - 6 * x - 35) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_ofNat] at hx ⊢
    linear_combination (64 * x ^ 3 - 352 * x ^ 2 - 144 * x + 2120) * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic268_rat hroot)
  have h3 : (X ^ 3 - X ^ 2 - 3 * X + 5 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- `f = X³ + X² − 12X − 83/4` is irreducible over `ℚ`. -/
theorem irreducible_f_curve67a1Model : Irreducible curve67a1Model.toAffine.f := by
  have hd : curve67a1Model.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_curve67a1Model_ne_zero x hx

/-- The étale algebra of the descent is a field: its only factor is `f`. -/
noncomputable instance : Unique curve67a1Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve67a1Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve67a1Model p.dvd

theorem coe_factor_curve67a1Model (p : curve67a1Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + X ^ 2 - 12 * X - C (83 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curve67a1Model

instance (p : curve67a1Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve67a1Model_eq (p : curve67a1Model.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 + AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      12 * AdjoinRoot.root (p : ℚ[X]) - 83 / 4 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X]))
      (X ^ 3 + X ^ 2 - 12 * X - C (83 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve67a1Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_div₀, map_ofNat] at h
  exact h

/-- **The generator `β = 4T² − 6T − 35` of the field factor**, an integer of minimal polynomial
`X³ − X² − 3X + 5` that generates the field: the hypotheses of `Cubic268`. -/
theorem exists_generator_curve67a1Model (p : curve67a1Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - X ^ 2 - 3 * X + 5 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) =
        4 * AdjoinRoot.root (p : ℚ[X]) ^ 2 - 6 * AdjoinRoot.root (p : ℚ[X]) - 35 := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve67a1Model_eq p
  have hri : _root_.IsIntegral ℤ (4 * r ^ 2 - 6 * r - 35) :=
    ⟨X ^ 3 - X ^ 2 - 3 * X + 5, by monicity!, by
      rw [← aeval_def]
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
      linear_combination (64 * r ^ 3 - 352 * r ^ 2 - 144 * r + 2120) * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨4 * r ^ 2 - 6 * r - 35, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = 4 * r ^ 2 - 6 * r - 35 := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - X ^ 2 - 3 * X + 5 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination (64 * r ^ 3 - 352 * r ^ 2 - 144 * r + 2120) * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic268_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = (1 / 2 : ℚ) • ((θ : AdjoinRoot (p : ℚ[X])) ^ 2 -
        (3 : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) - algebraMap ℚ _ 2) := by
      rw [hθ, Algebra.smul_def, Algebra.smul_def]
      simp only [map_div₀, map_one, map_ofNat]
      linear_combination -(8 * r - 32) * hr
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.sub_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) 2)
      (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _))
      (Subalgebra.algebraMap_mem _ _)) _

/-! ### Every Selmer class is unramified, at 2 too -/

theorem valuation_a₂_curve67a1Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve67a1Model.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ 1 ≤ 1
  rw [map_one]

theorem valuation_a₄_curve67a1Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve67a1Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ ((-12 : ℤ) : ℚ) ≤ 1
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  exact v.valuation_le_one _

theorem valuation_a₆_curve67a1Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve67a1Model.toAffine.a₆ ≤ 1 := by
  change v.valuation ℚ (-83 / 4) ≤ 1
  rw [div_eq_mul_inv, map_mul, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow,
    valuation_two_of_notMem hv, one_pow, inv_one, mul_one,
    show (-83 : ℚ) = algebraMap (𝓞 ℚ) ℚ (-83 : ℤ) by rw [map_intCast]; norm_num]
  exact v.valuation_le_one _

theorem exp_neg_one_le_valuation_discr_curve67a1Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    WithZero.exp (-1) ≤ v.valuation ℚ curve67a1Model.toAffine.f.discr := by
  have hsq : Squarefree (67 : ℤ) :=
    Int.squarefree_natAbs.mp prime_67.squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curve67a1Model, Valuation.map_neg, div_eq_mul_inv, map_mul, map_inv₀,
    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem hv, one_pow, inv_one,
    mul_one]
  exact_mod_cast h

/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_curve67a1Model (p : curve67a1Model.toAffine.f.Factors) :
    IsIntegralClosure (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivCurve67a1Model (p : curve67a1Model.toAffine.f.Factors) :
    curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurve67a1Model (p : curve67a1Model.toAffine.f.Factors)
    (b : curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurve67a1Model p b) =
      algebraMap (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- **The parity at 2, in TauCeti's factor ring**, for the field of discriminant `−268`. -/
theorem two_dvd_of_mem_primesAbove_curve67a1Model (p : curve67a1Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) _ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve67a1Model p
  let e := factorEquivCurve67a1Model p
  have he := algebraMap_factorEquivCurve67a1Model p
  have h2w : (2 : curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm (θ - 1)} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic268.eq_span_sub_one_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm (θ - 1)} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.S51.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ ((θ - 1 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic268.norm_sub_one hmin hgen,
      show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]
    exact padicValRat.self (by norm_num)
  · have ha' : e a ∉ Ideal.span {θ - 1} := fun h ↦ ha <| by
      rw [hθw, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (Cubic268.odd_norm_of_notMem_span_sub_one hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-- The norm condition, componentwise, in the single field factor. -/
theorem isSquare_norm_projFactor_curve67a1Model (u : curve67a1Model.toAffine.Aˣ)
    (hN : curve67a1Model.toAffine.normM (u : curve67a1Model.toAffine.M) = 1)
    (p : curve67a1Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve67a1Model.toAffine.f_ne_zero
      curve67a1Model.toAffine.squarefree_f p (u : curve67a1Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve67a1Model.toAffine.f_ne_zero
    curve67a1Model.toAffine.squarefree_f (u : curve67a1Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  exact hz.symm

open scoped Classical in
/-- **Every 2-Selmer class of the model lies in `A(∅, 2)`**. -/
theorem selmerGroup₂_curve67a1Model_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve67a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := curve67a1Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)
    (fun v _ ↦ valuation_a₂_curve67a1Model v)
    (fun v _ ↦ valuation_a₄_curve67a1Model v)
    (fun v hv ↦ valuation_a₆_curve67a1Model_of_notMem hv)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_curve67a1Model_of_notMem hv) hm
  have hN := ((curve67a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwo
  · exact two_dvd_of_mem_primesAbove_curve67a1Model p w hw _
      (by simpa using isSquare_norm_projFactor_curve67a1Model u hN p)
  · exact hSp w hw

/-! ### `#A(∅, 2) = 4` -/

/-- **`#A(∅, 2) = 4`**: the field factor has unit rank 1 and class number 1 (`Cubic268`). -/
theorem card_selmerGroupA_empty_curve67a1Model :
    Nat.card (curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve67a1Model (default : curve67a1Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic268.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic268.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ### The unit `η = β + 2 = 4T² − 6T − 33` with inverse `2T + 5` -/

section UnitEta

local notation "𝐀" => curve67a1Model.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve67a1Model.toAffine.f

theorem root_A_curve67a1Model_eq : 4 * 𝐓 ^ 3 + 4 * 𝐓 ^ 2 - 48 * 𝐓 - 83 = 0 := by
  have h : aeval 𝐓 (X ^ 3 + X ^ 2 - 12 * X - C (83 / 4) : ℚ[X]) = 0 := by
    rw [← f_curve67a1Model]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at h
  have h4 : (4 : 𝐀) * algebraMap ℚ 𝐀 (83 / 4) = 83 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul, show (4 : ℚ) * (83 / 4) = 83 by norm_num,
      map_ofNat]
  linear_combination 4 * h + h4

/-- The unit `η = 4T² − 6T − 33 = β + 2` of `W.A`, with linear inverse `2T + 5`. -/
noncomputable def unitEta67 : curve67a1Model.toAffine.Aˣ where
  val := 4 * 𝐓 ^ 2 - 6 * 𝐓 - 33
  inv := 2 * 𝐓 + 5
  val_inv := by linear_combination 2 * root_A_curve67a1Model_eq
  inv_val := by linear_combination 2 * root_A_curve67a1Model_eq

theorem val_unitEta67 : (unitEta67 : 𝐀) = 4 * 𝐓 ^ 2 - 6 * 𝐓 - 33 := rfl

theorem inv_unitEta67 : ((unitEta67⁻¹ : curve67a1Model.toAffine.Aˣ) : 𝐀) = 2 * 𝐓 + 5 := rfl

/-- `N(2T + 5) = (−2)³ · f(−5/2) = 1`, hence `N(η) = 1`. -/
theorem norm_unitEta67 : Algebra.norm ℚ (unitEta67 : 𝐀) = 1 := by
  have hinv : ((unitEta67⁻¹ : curve67a1Model.toAffine.Aˣ) : 𝐀) = algebraMap ℚ 𝐀 (-2) *
      (AdjoinRoot.of curve67a1Model.toAffine.f (-5 / 2) - 𝐓) := by
    rw [inv_unitEta67, ← AdjoinRoot.algebraMap_eq, mul_sub, ← map_mul,
      show (-2 : ℚ) * (-5 / 2) = 5 by norm_num]
    simp only [map_neg, map_ofNat]
    ring
  have hfin : finrank ℚ 𝐀 = 3 := by
    rw [(AdjoinRoot.powerBasis curve67a1Model.toAffine.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_f]
  have hninv : Algebra.norm ℚ ((unitEta67⁻¹ : curve67a1Model.toAffine.Aˣ) : 𝐀) = 1 := by
    rw [hinv, map_mul, Algebra.norm_algebraMap, hfin,
      AdjoinRoot.norm_algebraMap_sub_root curve67a1Model.toAffine.monic_f, f_curve67a1Model]
    norm_num
  have hprod : Algebra.norm ℚ (unitEta67 : 𝐀) *
      Algebra.norm ℚ ((unitEta67⁻¹ : curve67a1Model.toAffine.Aˣ) : 𝐀) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [hninv, mul_one] at hprod
  exact hprod

/-- `η` is a unit of the ring of integers (`θ + 2` with inverse `θ² − 3θ + 3`), so its class
is unramified everywhere. -/
theorem unitEta67_mem_selmerGroupA :
    ((unitEta67 : curve67a1Model.toAffine.Aˣ) : curve67a1Model.toAffine.M) ∈
      curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve67a1Model p
  have hθ' : algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) θ =
      4 * AdjoinRoot.root (p : ℚ[X]) ^ 2 - 6 * AdjoinRoot.root (p : ℚ[X]) - 35 := hθ
  have heq := Cubic268.generator_eq hmin
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨θ + 2, θ ^ 2 - 3 * θ + 3, by linear_combination heq, by linear_combination heq⟩
  have hb : Units.map (algebraMap (curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurve67a1Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curve67a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curve67a1Model.toAffine.f_ne_zero
        curve67a1Model.toAffine.squarefree_f p).toRingHom.toMonoidHom unitEta67 := by
    ext
    have hroot := AdjoinRoot.projFactor_mk curve67a1Model.toAffine.f_ne_zero
      curve67a1Model.toAffine.squarefree_f X p
    simp only [AdjoinRoot.mk_X] at hroot
    have hproj : AdjoinRoot.projFactor curve67a1Model.toAffine.f_ne_zero
        curve67a1Model.toAffine.squarefree_f p (4 * 𝐓 ^ 2 - 6 * 𝐓 - 33) =
        4 * AdjoinRoot.root (p : ℚ[X]) ^ 2 - 6 * AdjoinRoot.root (p : ℚ[X]) - 33 := by
      rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_ofNat, map_ofNat, hroot]
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    rw [← algebraMap_factorEquivCurve67a1Model, RingEquiv.apply_symm_apply, val_unitEta67]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (θ + 2) =
      AdjoinRoot.projFactor curve67a1Model.toAffine.f_ne_zero
        curve67a1Model.toAffine.squarefree_f p (4 * 𝐓 ^ 2 - 6 * 𝐓 - 33)
    rw [map_add, map_ofNat, hθ', hproj]
    ring
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

end UnitEta

/-! ### Local 2-adic obstruction modulo 4 -/

section LocalObstruction

/-- Modulo 4, the equations of a point with class `β + 2` force every coordinate to be even. -/
private theorem even_of_point67_mod_four : ∀ a b c d : ZMod 4,
    a ^ 2 + 10 * a * b + 24 * a * c + 12 * b ^ 2 + 44 * b * c + 33 * c ^ 2 = 0 →
    2 * (2 * a * b + 6 * a * c + 3 * b ^ 2 + 12 * b * c + 10 * c ^ 2) = -(d ^ 2) →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

/-- Modulo 4, the equations of `1 = (β + 2)·s²` force every coordinate to be even. -/
private theorem even_of_one67_mod_four : ∀ a b c d : ZMod 4,
    a ^ 2 + 4 * a * b + 6 * a * c + 3 * b ^ 2 + 8 * b * c + 3 * c ^ 2 = 0 →
    2 * a * b + 6 * a * c + 3 * b ^ 2 + 12 * b * c + 10 * c ^ 2 = 0 →
    2 * a ^ 2 - 10 * a * c - 5 * b ^ 2 - 30 * b * c - 30 * c ^ 2 = d ^ 2 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

private theorem no_point67_of_valuationSubring {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 4) (U V W D : L) (hD : D ≠ 0)
    (h1 : U ^ 2 + 10 * U * V + 24 * U * W + 12 * V ^ 2 + 44 * V * W + 33 * W ^ 2 = 0)
    (h2 : 2 * (2 * U * V + 6 * U * W + 3 * V ^ 2 + 12 * V * W + 10 * W ^ 2) = -(D ^ 2)) :
    False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : a ^ 2 + 10 * a * b + 24 * a * c + 12 * b ^ 2 + 44 * b * c + 33 * c ^ 2 = 0 := by
    apply Subtype.ext
    push_cast
    change (U * t) ^ 2 + 10 * (U * t) * (V * t) + 24 * (U * t) * (W * t) +
      12 * (V * t) ^ 2 + 44 * (V * t) * (W * t) + 33 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : 2 * (2 * a * b + 6 * a * c + 3 * b ^ 2 + 12 * b * c + 10 * c ^ 2) = -(d ^ 2) := by
    apply Subtype.ext
    push_cast
    change 2 * (2 * (U * t) * (V * t) + 6 * (U * t) * (W * t) + 3 * (V * t) ^ 2 +
      12 * (V * t) * (W * t) + 10 * (W * t) ^ 2) = -((D * t) ^ 2)
    linear_combination t ^ 2 * h2
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  simp only [map_add, map_neg, map_mul, map_pow, map_ofNat, map_zero] at E1 E2
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_point67_mod_four _ _ _ _ E1 E2
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

private theorem no_one67_of_valuationSubring {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 4) (U V W D : L) (hD : D ≠ 0)
    (h1 : U ^ 2 + 4 * U * V + 6 * U * W + 3 * V ^ 2 + 8 * V * W + 3 * W ^ 2 = 0)
    (h2 : 2 * U * V + 6 * U * W + 3 * V ^ 2 + 12 * V * W + 10 * W ^ 2 = 0)
    (h3 : 2 * U ^ 2 - 10 * U * W - 5 * V ^ 2 - 30 * V * W - 30 * W ^ 2 = D ^ 2) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : a ^ 2 + 4 * a * b + 6 * a * c + 3 * b ^ 2 + 8 * b * c + 3 * c ^ 2 = 0 := by
    apply Subtype.ext
    push_cast
    change (U * t) ^ 2 + 4 * (U * t) * (V * t) + 6 * (U * t) * (W * t) +
      3 * (V * t) ^ 2 + 8 * (V * t) * (W * t) + 3 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : 2 * a * b + 6 * a * c + 3 * b ^ 2 + 12 * b * c + 10 * c ^ 2 = 0 := by
    apply Subtype.ext
    push_cast
    change 2 * (U * t) * (V * t) + 6 * (U * t) * (W * t) + 3 * (V * t) ^ 2 +
      12 * (V * t) * (W * t) + 10 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h2
  have e3 : 2 * a ^ 2 - 10 * a * c - 5 * b ^ 2 - 30 * b * c - 30 * c ^ 2 = d ^ 2 := by
    apply Subtype.ext
    push_cast
    change 2 * (U * t) ^ 2 - 10 * (U * t) * (W * t) - 5 * (V * t) ^ 2 -
      30 * (V * t) * (W * t) - 30 * (W * t) ^ 2 = (D * t) ^ 2
    linear_combination t ^ 2 * h3
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  have E3 := congrArg ρ e3
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at E1 E2 E3
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_one67_mod_four _ _ _ _ E1 E2 E3
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

private theorem cubic268_ne_zero_of_valuationSubring {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 4) (h5 : (5 : L) ≠ 0) (β : L) :
    β ^ 3 - β ^ 2 - 3 * β + 5 ≠ 0 := by
  intro h
  have key1 : ∀ z : ZMod 4, z ^ 3 - z ^ 2 - 3 * z + 5 ≠ 0 := by decide
  have key2 : ∀ z : ZMod 4, 1 - z - 3 * z ^ 2 + 5 * z ^ 3 ≠ 0 := by decide
  rcases O.mem_or_inv_mem β with hβ | hβ
  · let b : O := ⟨β, hβ⟩
    have e : b ^ 3 - b ^ 2 - 3 * b + 5 = 0 := by
      apply Subtype.ext
      push_cast
      exact h
    have E := congrArg ρ e
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at E
    exact key1 _ E
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      apply h5
      linear_combination h
    let g : O := ⟨β⁻¹, hβ⟩
    have e : 1 - g - 3 * g ^ 2 + 5 * g ^ 3 = 0 := by
      apply Subtype.ext
      push_cast
      change 1 - β⁻¹ - 3 * β⁻¹ ^ 2 + 5 * β⁻¹ ^ 3 = 0
      field_simp
      linear_combination h
    have E := congrArg ρ e
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one] at E
    exact key2 _ E

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (curve67a1Model.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (curve67a1Model.baseChange L).toAffine.f

theorem f_curve67a1Model_baseChange :
    (curve67a1Model.baseChange L).toAffine.f =
      X ^ 3 + X ^ 2 - 12 * X - C (algebraMap ℚ L (83 / 4)) := by
  rw [baseChange_f, f_curve67a1Model]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat]

theorem root_A_curve67a1Model_baseChange_eq : 4 * 𝐓 ^ 3 + 4 * 𝐓 ^ 2 - 48 * 𝐓 - 83 = 0 := by
  have h : aeval 𝐓 (X ^ 3 + X ^ 2 - 12 * X - C (algebraMap ℚ L (83 / 4)) : L[X]) = 0 := by
    rw [← f_curve67a1Model_baseChange]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at h
  have h4 : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (83 / 4)) = 83 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul,
      show (4 : ℚ) * (83 / 4) = 83 by norm_num, map_ofNat, map_ofNat]
  linear_combination 4 * h + h4

private noncomputable abbrev β67 : 𝐀 := 4 * 𝐓 ^ 2 - 6 * 𝐓 - 35

private theorem β67_cube : β67 L ^ 3 - β67 L ^ 2 - 3 * β67 L + 5 = 0 := by
  simp only [β67]
  linear_combination (16 * 𝐓 ^ 3 - 88 * 𝐓 ^ 2 - 36 * 𝐓 + 530) *
    root_A_curve67a1Model_baseChange_eq L

private theorem two_mul_T_eq_β67 : 2 * 𝐓 = β67 L ^ 2 - 3 * β67 L - 2 := by
  simp only [β67]
  linear_combination -(4 * 𝐓 - 16) * root_A_curve67a1Model_baseChange_eq L

/-- Coordinates over `L`: `4s = U + Vβ + Wβ²` with `β = 4T² − 6T − 35`. -/
theorem exists_coords_baseChange67 (s : 𝐀) : ∃ U V W : L,
    4 * s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * β67 L + algebraMap L 𝐀 W * β67 L ^ 2 := by
  have hmonic := (curve67a1Model.baseChange L).toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (curve67a1Model.baseChange L).toAffine.f
        (p %ₘ (curve67a1Model.baseChange L).toAffine.f) =
      AdjoinRoot.mk (curve67a1Model.baseChange L).toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic
      (AdjoinRoot.mk (curve67a1Model.baseChange L).toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ (curve67a1Model.baseChange L).toAffine.f).degree ≤ 2 := by
    have h1 : (curve67a1Model.baseChange L).toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f (curve67a1Model.baseChange L).toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ (curve67a1Model.baseChange L).toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L,
      p %ₘ (curve67a1Model.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨4 * c0 - 4 * c1 + 29 * c2, -6 * c1 - 8 * c2, 2 * c1 + 3 * c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
    AdjoinRoot.algebraMap_eq, map_ofNat]
  have hβ2 : β67 L ^ 2 = 12 * 𝐓 ^ 2 - 16 * 𝐓 - 103 := by
    simp only [β67]
    linear_combination (4 * 𝐓 - 16) * root_A_curve67a1Model_baseChange_eq L
  rw [hβ2]
  simp only [β67]
  ring

/-- `1`, `β`, `β²` are linearly independent over `L`. -/
theorem coords_eq_zero_baseChange67 (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * β67 L + algebraMap L 𝐀 c2 * β67 L ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have hβ2 : β67 L ^ 2 = 12 * 𝐓 ^ 2 - 16 * 𝐓 - 103 := by
    simp only [β67]
    linear_combination (4 * 𝐓 - 16) * root_A_curve67a1Model_baseChange_eq L
  have hpoly : AdjoinRoot.mk (curve67a1Model.baseChange L).toAffine.f
      (C (4 * c1 + 12 * c2) * X ^ 2 + C (-6 * c1 - 16 * c2) * X +
        C (c0 - 35 * c1 - 103 * c2)) = 0 := by
    rw [← h, hβ2]
    simp only [β67, map_add, map_sub, map_mul, map_pow, map_neg, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq, map_ofNat]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0 - h1 + (29 / 4) * h2
  · linear_combination -(3 / 2) * h1 - 2 * h2
  · linear_combination (1 / 2) * h1 + (3 / 4) * h2

/-- `(β + 2)·s²` in coordinates, over `L`. -/
theorem eta67_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : 4 * s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * β67 L + algebraMap L 𝐀 W * β67 L ^ 2) :
    16 * ((4 * 𝐓 ^ 2 - 6 * 𝐓 - 33) * s ^ 2) =
      algebraMap L 𝐀 (2 * U ^ 2 - 10 * U * W - 5 * V ^ 2 - 30 * V * W - 30 * W ^ 2) +
      algebraMap L 𝐀 (U ^ 2 + 4 * U * V + 6 * U * W + 3 * V ^ 2 + 8 * V * W + 3 * W ^ 2) * β67 L +
      algebraMap L 𝐀 (2 * U * V + 6 * U * W + 3 * V ^ 2 + 12 * V * W + 10 * W ^ 2) * β67 L ^ 2 := by
  have heta : (4 * 𝐓 ^ 2 - 6 * 𝐓 - 33 : 𝐀) = β67 L + 2 := by simp only [β67]; ring
  have h16 : 16 * ((4 * 𝐓 ^ 2 - 6 * 𝐓 - 33) * s ^ 2) = (β67 L + 2) * (4 * s) ^ 2 := by
    rw [heta]; ring
  rw [h16, hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  linear_combination (2 * u * w + v ^ 2 + 6 * v * w + 6 * w ^ 2 +
    (2 * v * w + 3 * w ^ 2) * β67 L + w ^ 2 * β67 L ^ 2) * β67_cube L

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

/-- Over `L`, no `x` has `x − T = η·s²`. -/
theorem eta67_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (4 * 𝐓 ^ 2 - 6 * 𝐓 - 33) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange67 L s
  have hk := eta67_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (2 * U ^ 2 - 10 * U * W - 5 * V ^ 2 - 30 * V * W - 30 * W ^ 2 -
        16 * x - 16) +
      algebraMap L 𝐀
        (U ^ 2 + 4 * U * V + 6 * U * W + 3 * V ^ 2 + 8 * V * W + 3 * W ^ 2 - 24) * β67 L +
      algebraMap L 𝐀
        (2 * U * V + 6 * U * W + 3 * V ^ 2 + 12 * V * W + 10 * W ^ 2 + 8) * β67 L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hk ⊢
    linear_combination -hk - 8 * two_mul_T_eq_β67 L
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_baseChange67 L _ _ _ hz
  have : CharZero L := algebraRat.charZero L
  exact no_point67_of_valuationSubring O ρ (U / 4) (V / 4) (W / 4) 1 one_ne_zero
    (by linear_combination (1 / 16) * h1 + (3 / 16) * h2)
    (by linear_combination (1 / 8) * h2)

/-- Over `L`, `η` is not a square. -/
theorem eta67_mul_sq_ne_one_baseChange (s : 𝐀) : (4 * 𝐓 ^ 2 - 6 * 𝐓 - 33) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange67 L s
  have hk := eta67_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (2 * U ^ 2 - 10 * U * W - 5 * V ^ 2 - 30 * V * W - 30 * W ^ 2 - 16) +
      algebraMap L 𝐀
        (U ^ 2 + 4 * U * V + 6 * U * W + 3 * V ^ 2 + 8 * V * W + 3 * W ^ 2) * β67 L +
      algebraMap L 𝐀
        (2 * U * V + 6 * U * W + 3 * V ^ 2 + 12 * V * W + 10 * W ^ 2) * β67 L ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_baseChange67 L _ _ _ hz
  have : CharZero L := algebraRat.charZero L
  exact no_one67_of_valuationSubring O ρ (U / 4) (V / 4) (W / 4) 1 one_ne_zero
    (by linear_combination (1 / 16) * h1) (by linear_combination (1 / 16) * h2)
    (by linear_combination (1 / 16) * h0)

/-- Over `L`, `f` has no root. -/
theorem eval_f_curve67a1Model_baseChange_ne_zero (x : L) :
    (curve67a1Model.baseChange L).toAffine.f.eval x ≠ 0 := by
  have : CharZero L := algebraRat.charZero L
  rw [f_curve67a1Model_baseChange]
  intro hx
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hx
  have h4 : (4 : L) * algebraMap ℚ L (83 / 4) = 83 := by
    rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul]
    norm_num
  refine cubic268_ne_zero_of_valuationSubring O ρ (by norm_num) (4 * x ^ 2 - 6 * x - 35) ?_
  linear_combination (64 * x ^ 3 - 352 * x ^ 2 - 144 * x + 2120) * hx +
    (16 * x ^ 3 - 88 * x ^ 2 - 36 * x + 530) * h4

open scoped Classical in
/-- **The class of `η = 4T² − 6T − 33` fails the local condition at `L`.** -/
theorem unitEta67_notMem_localCondition :
    ((unitEta67 : curve67a1Model.toAffine.Aˣ) : curve67a1Model.toAffine.M) ∉
      curve67a1Model.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  have hroot : curve67a1Model.toAffine.mapA L (AdjoinRoot.root curve67a1Model.toAffine.f) = 𝐓 := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  have hval : ((Units.map (curve67a1Model.toAffine.mapA L).toMonoidHom unitEta67 : 𝐀ˣ) : 𝐀) =
      4 * 𝐓 ^ 2 - 6 * 𝐓 - 33 := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, val_unitEta67,
      map_sub, map_mul, map_pow, map_ofNat, hroot]
  set uL : 𝐀ˣ := Units.map (curve67a1Model.toAffine.mapA L).toMonoidHom unitEta67 with huL
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (curve67a1Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (curve67a1Model.baseChange L).toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (curve67a1Model.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : (uL : 𝐀) * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact eta67_mul_sq_ne_one_baseChange O ρ _ key
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_curve67a1Model_baseChange_ne_zero O ρ x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : uL =
        (isUnit_mk_sub_X_of_eval_f_ne_zero
          (eval_f_curve67a1Model_baseChange_ne_zero O ρ x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero
            (eval_f_curve67a1Model_baseChange_ne_zero O ρ x)).unit)⁻¹ * uL := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
    refine eta67_mul_sq_ne_point_baseChange O ρ ((z⁻¹ : 𝐀ˣ) : 𝐀) x ?_
    rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

end LocalObstruction

/-! ### The completion of `ℚ` at 2, trivial 2-Selmer group, rank 0, and `Ш(67a1)[2] = 0` -/

/-- The place 2 of `ℚ`. -/
noncomputable def placeTwo67 : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

/-- Reduction modulo 4 on the integers of the completion of `ℚ` at 2: `ℤ₂ → ℤ/4`. -/
noncomputable def reductionModFour67 : placeTwo67.adicCompletionIntegers ℚ →+* ZMod 4 :=
  ((ZMod.ringEquivCongr (by norm_num : 2 ^ 2 = 4)).toRingHom.comp
    (PadicInt.toZModPow (p := ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) 2)).comp
    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm)

/-- The class of `η` is not trivial (it is not even a square in `ℚ₂`). -/
theorem unitEta67_ne_one :
    ((unitEta67 : curve67a1Model.toAffine.Aˣ) : curve67a1Model.toAffine.M) ≠ 1 :=
  fun h ↦ @unitEta67_notMem_localCondition _ _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo67)
    (placeTwo67.adicCompletionIntegers ℚ) reductionModFour67 (h ▸ Subgroup.one_mem _)

private theorem eq_one_or_eq_of_card_le_two67 {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 2)
    {e : G} (he : e ≠ 1) (x : G) : x = 1 ∨ x = e := by
  classical
  by_contra hx
  rw [not_or] at hx
  have : Fintype G := Fintype.ofFinite G
  have hs : ({1, e, x} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [he.symm, Ne.symm hx.1]),
      Finset.card_pair (Ne.symm hx.2)]
  have h3 := Finset.card_le_univ ({1, e, x} : Finset G)
  rw [hs, ← Nat.card_eq_fintype_card] at h3
  omega

open scoped Classical in
/-- **An unramified class of square norm is `1` or `[η]`.** -/
theorem eq_one_or_eq_unitEta67 {m : curve67a1Model.toAffine.M}
    (hmA : m ∈ curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
    (hN : curve67a1Model.toAffine.normM m = 1) :
    m = 1 ∨ m = ((unitEta67 : curve67a1Model.toAffine.Aˣ) : curve67a1Model.toAffine.M) := by
  have hA := card_selmerGroupA_empty_curve67a1Model
  have : Finite (curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := curve67a1Model.toAffine.normM.domRestrict
      (curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  let n : curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve67a1Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change curve67a1Model.toAffine.normM (QuotientGroup.mk (-1 : curve67a1Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
          Set NormClass) := by
      intro x hx
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Subgroup.one_mem _
      · exact ⟨n, rfl⟩
    have h := Set.ncard_le_ncard hsub (Set.finite_coe_iff.mp hfin)
    rw [Set.ncard_coe_finset, hs] at h
    rwa [← Nat.card_coe_set_eq] at h
  have hmul := Subgroup.card_ker_mul_card_range
    (G := curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [hA] at hmul
  have hker : Nat.card φ.ker ≤ 2 := by nlinarith
  let e : φ.ker := ⟨⟨_, unitEta67_mem_selmerGroupA⟩, by
    rw [MonoidHom.mem_ker]
    change curve67a1Model.toAffine.normM (unitEta67 : curve67a1Model.toAffine.M) = 1
    rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨1, by simp [norm_unitEta67]⟩⟩
  have he : e ≠ 1 := fun h ↦ unitEta67_ne_one
    (congrArg (fun x : φ.ker ↦
      ((x : curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve67a1Model.toAffine.M)) h)
  let k : φ.ker := ⟨⟨m, hmA⟩, by
    rw [MonoidHom.mem_ker]
    exact hN⟩
  rcases eq_one_or_eq_of_card_le_two67 hker he k with h | h
  · exact Or.inl (congrArg (fun x : φ.ker ↦
      ((x : curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve67a1Model.toAffine.M)) h)
  · exact Or.inr (congrArg (fun x : φ.ker ↦
      ((x : curve67a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve67a1Model.toAffine.M)) h)

open scoped Classical in
/-- **The 2-Selmer group of the model of `67a1` is trivial.** -/
theorem selmerGroup₂_curve67a1Model_eq_bot {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve67a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hm' := (curve67a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  rcases eq_one_or_eq_unitEta67 (selmerGroup₂_curve67a1Model_le_selmerGroupA_empty Loc hm) hm'.1
    with h | h
  · exact h
  · exact absurd (h ▸ hm'.2.1 placeTwo67)
      (@unitEta67_notMem_localCondition _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo67)
        (placeTwo67.adicCompletionIntegers ℚ) reductionModFour67)

open scoped Classical in
/-- **The image of the descent map of `67a1` is trivial.** -/
theorem range_μ_curve67a1Model_eq_bot [inst : DecidableEq ℚ] :
    (μ (W := curve67a1Model.toAffine)).range = ⊥ := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hSel := curve67a1Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) hm
  rw [selmerGroup₂_curve67a1Model_eq_bot] at hSel
  exact hSel

/-- The points of the model and of `67a1` correspond under `y ↦ y − 1/2`. -/
noncomputable def pointEquiv67 :
    curve67a1Model.toAffine.Point ≃+ E67Q.toAffine.Point := by
  rw [← variableChange67_smul]
  exact Point.addEquivVariableChange E67Q variableChange67

/-- The rank of the model is 0, whichever decidable equality the group law uses. -/
theorem finrank_point_curve67a1Model [inst : DecidableEq ℚ] :
    finrank ℤ curve67a1Model.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve67a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve67a1Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve67a1Model.toAffine.card_range_μ
  rw [@range_μ_curve67a1Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  have h3 := Nat.dvd_one.mp (Dvd.intro _ h.symm)
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  omega

/-- **The rank of `67a1` over `ℚ` is 0.** -/
theorem finrank_point_E67Q : finrank ℤ E67Q.toAffine.Point = 0 := by
  rw [← pointEquiv67.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve67a1Model

/-- `W(ℚ)[2]` is trivial, whichever decidable equality the group law is built from. -/
theorem card_ker_nsmul_two_curve67a1Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve67a1Model.toAffine.Point) 2).ker = 1 := by
  have hfg : AddGroup.FG curve67a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve67a1Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve67a1Model.toAffine.card_range_μ
  rw [@range_μ_curve67a1Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  exact Nat.dvd_one.mp (Dvd.intro_left _ h.symm)

/-- **`Ш(67a1)[2] = 0`**, for the model `y² = x³ + x² − 12x − 83/4`. -/
theorem sha_torsionBy_two_curve67a1Model : AddSubgroup.torsionBy curve67a1Model.sha 2 = ⊥ := by
  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [selmerGroup₂_curve67a1Model_eq_bot, Subgroup.card_bot, finrank_point_curve67a1Model,
    card_ker_nsmul_two_curve67a1Model]
  norm_num

/-- **`Ш(67a1)[2] = 0`**, for the Cremona model `67a1 = [0, 1, 1, −12, −21]`. -/
theorem sha_torsionBy_two_E67Q :
    AddSubgroup.torsionBy E67Q.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange67
    variableChange67_smul 2 sha_torsionBy_two_curve67a1Model

end TauTrack.Level67
