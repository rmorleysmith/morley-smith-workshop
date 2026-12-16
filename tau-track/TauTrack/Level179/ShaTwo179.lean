/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level179.Cubic716
import TauTrack.Level179.Modularity179
import TauTrack.S51.Rank389Exact
import TauTrack.S51.ShaTwo
import TauTrack.S52.ParityObstruction
import TauTrack.S56.ShaTransfer
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The 2-Selmer group of `179a1` is trivial, rank 0, and `Ш(179a1)[2] = 0`

`179a1 : y² + y = x³ − x − 1` (`Δ = −179`). Completing the square `y ↦ y − 1/2` gives
`curve179a1Model : y² = f(x) = x³ − x − 3/4`, and `θ = 2 x` satisfies `θ³ − 4θ − 6 = 0`
(`Cubic716`: class number 1, unit rank 1, `(θ² − θ − 4)` the unique prime above 2).

* `selmerGroup₂_curve179a1Model_le_selmerGroupA_empty`: every 2-Selmer class lies in `A(∅, 2)`.
* `card_selmerGroupA_empty_curve179a1Model`: `#A(∅, 2) = 4`, so `ker(normM | A(∅, 2)) = {1, [η]}`
  where `η = θ² + 5θ − 19` (`η⁻¹ = 40θ² + 101θ + 95`, `N(η) = 1`).
* Over `ℚ₂` (`reductionModEight : ℤ₂ →+* ZMod 8`), `θ³ − 4θ − 6` has no root (`eval_f ≠ 0`) and
  `[η]` fails the local condition modulo 4 (`unitEta179_notMem_localCondition`).
* `selmerGroup₂_curve179a1Model_eq_bot`, `finrank_point_E179Q`, `sha_torsionBy_two_E179Q`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.S51 (placesAboveTwo valuation_two_of_notMem NormClass)
open scoped NumberField

namespace TauTrack.Level179

/-! ### The short model `y² = x³ − x − 3/4` of `179a1` -/

abbrev curve179a1Model : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, -3 / 4⟩

instance : curve179a1Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve179a1Model : curve179a1Model.Δ = -179 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve179a1Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve179a1Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

def variableChange179 : VariableChange ℚ := ⟨1, 0, 0, -1 / 2⟩

theorem variableChange179_smul : variableChange179 • E179Q = curve179a1Model := by
  ext <;> simp [variableChange179, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, E179Q, curve179] <;> norm_num

theorem f_curve179a1Model : curve179a1Model.toAffine.f = X ^ 3 - X - C (3 / 4) := by
  change X ^ 3 + C 0 * X ^ 2 + C (-1) * X + C (-3 / 4) = X ^ 3 - X - C (3 / 4)
  rw [show (-3 / 4 : ℚ) = -(3 / 4) by norm_num, map_zero, zero_mul, add_zero, map_neg, map_one,
    map_neg]
  ring

theorem discr_f_curve179a1Model : curve179a1Model.toAffine.f.discr = -(179 / 16) := by
  rw [f_curve179a1Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_mul, coeff_X_pow, coeff_X, coeff_C]

/-! ### The cubic field: `f` is irreducible and `θ = 2 T` satisfies `X³ − 4X − 6` -/

private theorem irreducible_map_cubic716 :
    Irreducible ((X ^ 3 - 4 * X - 6 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h5 := congrArg (Int.cast : ℤ → ZMod 5) hm
    push_cast [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h5
    generalize (m : ZMod 5) = y at h5
    revert y
    decide

theorem irreducible_cubic716_int : Irreducible (X ^ 3 - 4 * X - 6 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 - 4 * X - 6 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic716

theorem irreducible_cubic716_rat : Irreducible (X ^ 3 - 4 * X - 6 : ℚ[X]) := by
  simpa using irreducible_map_cubic716

theorem eval_f_curve179a1Model_ne_zero (x : ℚ) : curve179a1Model.toAffine.f.eval x ≠ 0 := by
  rw [f_curve179a1Model]
  intro hx
  have hroot : IsRoot (X ^ 3 - 4 * X - 6 : ℚ[X]) (2 * x) := by
    simp only [IsRoot, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hx ⊢
    linear_combination 8 * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic716_rat hroot)
  have h3 : (X ^ 3 - 4 * X - 6 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

theorem irreducible_f_curve179a1Model : Irreducible curve179a1Model.toAffine.f := by
  have hd : curve179a1Model.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_curve179a1Model_ne_zero x hx

noncomputable instance : Unique curve179a1Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve179a1Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve179a1Model p.dvd

theorem coe_factor_curve179a1Model (p : curve179a1Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 - X - C (3 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curve179a1Model

instance (p : curve179a1Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve179a1Model_eq (p : curve179a1Model.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 - AdjoinRoot.root (p : ℚ[X]) - 3 / 4 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 - X - C (3 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve179a1Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_sub, map_pow, aeval_X, aeval_C, map_div₀, map_ofNat] at h
  exact h

theorem exists_generator_curve179a1Model (p : curve179a1Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - 4 * X - 6 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = 2 * AdjoinRoot.root (p : ℚ[X]) := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve179a1Model_eq p
  have hri : _root_.IsIntegral ℤ (2 * r) :=
    ⟨X ^ 3 - 4 * X - 6, by monicity!, by
      rw [← aeval_def]
      simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
      linear_combination 8 * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨2 * r, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = 2 * r := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - 4 * X - 6 : ℤ[X]) = 0 := by
      simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination 8 * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic716_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = (1 / 2 : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) := by
      rw [hθ, Algebra.smul_def]
      simp only [map_div₀, map_one, map_ofNat]
      ring
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _

/-! ### Every Selmer class is unramified, at 2 too -/

theorem valuation_a₂_curve179a1Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve179a1Model.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ 0 ≤ 1
  rw [map_zero]; exact zero_le

theorem valuation_a₄_curve179a1Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve179a1Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ (-1) ≤ 1
  rw [Valuation.map_neg, map_one]

theorem valuation_a₆_curve179a1Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve179a1Model.toAffine.a₆ ≤ 1 := by
  change v.valuation ℚ (-3 / 4) ≤ 1
  rw [div_eq_mul_inv, map_mul, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow,
    valuation_two_of_notMem hv, one_pow, inv_one, mul_one,
    show (-3 : ℚ) = algebraMap (𝓞 ℚ) ℚ (-3 : ℤ) by rw [map_intCast]; norm_num]
  exact v.valuation_le_one _

theorem exp_neg_one_le_valuation_discr_curve179a1Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    WithZero.exp (-1) ≤ v.valuation ℚ curve179a1Model.toAffine.f.discr := by
  have hsq : Squarefree (179 : ℤ) := Int.squarefree_natAbs.mp prime_179.squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curve179a1Model, Valuation.map_neg, div_eq_mul_inv, map_mul, map_inv₀,
    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem hv, one_pow, inv_one,
    mul_one]
  exact_mod_cast h

instance isIntegralClosure_factor_curve179a1Model (p : curve179a1Model.toAffine.f.Factors) :
    IsIntegralClosure (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

noncomputable def factorEquivCurve179a1Model (p : curve179a1Model.toAffine.f.Factors) :
    curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurve179a1Model (p : curve179a1Model.toAffine.f.Factors)
    (b : curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurve179a1Model p b) =
      algebraMap (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

theorem two_dvd_of_mem_primesAbove_curve179a1Model (p : curve179a1Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) _ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve179a1Model p
  let e := factorEquivCurve179a1Model p
  have he := algebraMap_factorEquivCurve179a1Model p
  have h2w : (2 : curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm (θ ^ 2 - θ - 4)} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w; rwa [map_ofNat] at h
    have hspan := Cubic716.eq_span_p2_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm (θ ^ 2 - θ - 4)} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.S51.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ ((θ ^ 2 - θ - 4 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic716.norm_p2 hmin hgen,
      show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]
    exact padicValRat.self (by norm_num)
  · have ha' : e a ∉ Ideal.span {θ ^ 2 - θ - 4} := fun h ↦ ha <| by
      rw [hθw, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (Cubic716.odd_norm_of_notMem_span_p2 hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

theorem isSquare_norm_projFactor_curve179a1Model (u : curve179a1Model.toAffine.Aˣ)
    (hN : curve179a1Model.toAffine.normM (u : curve179a1Model.toAffine.M) = 1)
    (p : curve179a1Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve179a1Model.toAffine.f_ne_zero
      curve179a1Model.toAffine.squarefree_f p (u : curve179a1Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve179a1Model.toAffine.f_ne_zero
    curve179a1Model.toAffine.squarefree_f (u : curve179a1Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  exact hz.symm

open scoped Classical in
theorem selmerGroup₂_curve179a1Model_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve179a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := curve179a1Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)
    (fun v _ ↦ valuation_a₂_curve179a1Model v)
    (fun v _ ↦ valuation_a₄_curve179a1Model v)
    (fun v hv ↦ valuation_a₆_curve179a1Model_of_notMem hv)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_curve179a1Model_of_notMem hv) hm
  have hN := ((curve179a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwo
  · exact two_dvd_of_mem_primesAbove_curve179a1Model p w hw _
      (by simpa using isSquare_norm_projFactor_curve179a1Model u hN p)
  · exact hSp w hw

theorem card_selmerGroupA_empty_curve179a1Model :
    Nat.card (curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve179a1Model (default : curve179a1Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic716.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic716.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ### The unit `η = θ² + 5θ − 19 = 4T² + 10T − 19` with inverse `160T² + 202T + 95` -/

section UnitEta179

local notation "𝐀" => curve179a1Model.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve179a1Model.toAffine.f

theorem root_A_curve179a1Model_eq : 8 * 𝐓 ^ 3 - 8 * 𝐓 - 6 = 0 := by
  have h : aeval 𝐓 (X ^ 3 - X - C (3 / 4) : ℚ[X]) = 0 := by
    rw [← f_curve179a1Model]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_sub, map_pow, aeval_X, aeval_C] at h
  have h8 : (8 : 𝐀) * algebraMap ℚ 𝐀 (3 / 4) = 6 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 8, ← map_mul, show (8 : ℚ) * (3 / 4) = 6 by norm_num, map_ofNat]
  linear_combination 8 * h + h8

noncomputable def unitEta179 : curve179a1Model.toAffine.Aˣ :=
  ⟨4 * 𝐓 ^ 2 + 10 * 𝐓 - 19, 160 * 𝐓 ^ 2 + 202 * 𝐓 + 95,
    by linear_combination (80 * 𝐓 + 301) * root_A_curve179a1Model_eq,
    by linear_combination (80 * 𝐓 + 301) * root_A_curve179a1Model_eq⟩

theorem val_unitEta179 : (unitEta179 : 𝐀) = 4 * 𝐓 ^ 2 + 10 * 𝐓 - 19 := rfl

theorem norm_unitEta179 : Algebra.norm ℚ (unitEta179 : 𝐀) = 1 := by
  have hprod := AdjoinRoot.norm_eq_prod_norm_projFactor curve179a1Model.toAffine.f_ne_zero
    curve179a1Model.toAffine.squarefree_f (unitEta179 : 𝐀)
  rw [Fintype.prod_unique] at hprod
  rw [hprod]
  let p0 : curve179a1Model.toAffine.f.Factors := default
  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_curve179a1Model p0
  have hroot := AdjoinRoot.projFactor_mk curve179a1Model.toAffine.f_ne_zero
    curve179a1Model.toAffine.squarefree_f X p0
  simp only [AdjoinRoot.mk_X] at hroot
  have hval : AdjoinRoot.projFactor curve179a1Model.toAffine.f_ne_zero
      curve179a1Model.toAffine.squarefree_f p0 (unitEta179 : 𝐀) =
      ((((-19 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) + ((5 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ +
        ((1 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ ^ 2 : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) :
          AdjoinRoot (p0 : ℚ[X])) := by
    rw [val_unitEta179]
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_ofNat, hroot, hθ]
    ring
  rw [hval]
  have hnorm := (Algebra.coe_norm_int (((-19 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) +
    ((5 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ +
    ((1 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ ^ 2)).symm.trans
    (congrArg Int.cast (Cubic716.norm_coords hmin hgen (-19) 5 1))
  exact hnorm.trans (by norm_num)

theorem unitEta179_mem_selmerGroupA :
    ((unitEta179 : curve179a1Model.toAffine.Aˣ) : curve179a1Model.toAffine.M) ∈
      curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve179a1Model p
  have heq := Cubic716.generator_eq hmin
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨θ ^ 2 + 5 * θ - 19, 40 * θ ^ 2 + 101 * θ + 95,
      by linear_combination (40 * θ + 301) * heq,
      by linear_combination (40 * θ + 301) * heq⟩
  have hroot := AdjoinRoot.projFactor_mk curve179a1Model.toAffine.f_ne_zero
    curve179a1Model.toAffine.squarefree_f X p
  simp only [AdjoinRoot.mk_X] at hroot
  have hb : Units.map (algebraMap (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurve179a1Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curve179a1Model.toAffine.f_ne_zero
        curve179a1Model.toAffine.squarefree_f p).toRingHom.toMonoidHom unitEta179 := by
    ext
    change algebraMap (curve179a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
        (AdjoinRoot (p : ℚ[X])) ((factorEquivCurve179a1Model p).symm (uO : 𝓞 (AdjoinRoot (p : ℚ[X])))) =
      AdjoinRoot.projFactor curve179a1Model.toAffine.f_ne_zero
        curve179a1Model.toAffine.squarefree_f p (unitEta179 : 𝐀)
    rw [← algebraMap_factorEquivCurve179a1Model, RingEquiv.apply_symm_apply, val_unitEta179]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (θ ^ 2 + 5 * θ - 19) = _
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, hroot, hθ]
    ring
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

end UnitEta179

/-! ### Local 2-adic obstruction for `[η]` (`ZMod 8` for `eval_f ≠ 0`, `ZMod 4` for `η·s²`) -/

section LocalObstruction179

private theorem even_of_point179_mod_four :
    ∀ a b c d : ZMod 4,
      2 * (5 * a ^ 2 - 30 * a * b + 52 * a * c + 26 * b ^ 2 - 60 * b * c + 14 * c ^ 2) + d ^ 2 = 0 →
      a ^ 2 + 10 * a * b - 30 * a * c - 15 * b ^ 2 + 52 * b * c - 30 * c ^ 2 = 0 →
      2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

private theorem even_of_one179_mod_four :
    ∀ a b c d : ZMod 4,
      -19 * a ^ 2 + 12 * a * b + 60 * a * c + 30 * b ^ 2 - 180 * b * c + 156 * c ^ 2 = d ^ 2 →
      5 * a ^ 2 - 30 * a * b + 52 * a * c + 26 * b ^ 2 - 60 * b * c + 14 * c ^ 2 = 0 →
      a ^ 2 + 10 * a * b - 30 * a * c - 15 * b ^ 2 + 52 * b * c - 30 * c ^ 2 = 0 →
      2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

private theorem no_point179_of_valuationSubring {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ4 : O →+* ZMod 4) (U V W D : L) (hD : D ≠ 0)
    (h1 : 2 * (5 * U ^ 2 - 30 * U * V + 52 * U * W + 26 * V ^ 2 - 60 * V * W + 14 * W ^ 2) + D ^ 2 = 0)
    (h2 : U ^ 2 + 10 * U * V - 30 * U * W - 15 * V ^ 2 + 52 * V * W - 30 * W ^ 2 = 0) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : 2 * (5 * a ^ 2 - 30 * a * b + 52 * a * c + 26 * b ^ 2 - 60 * b * c + 14 * c ^ 2) +
      d ^ 2 = 0 := by
    apply Subtype.ext; push_cast
    change 2 * (5 * (U * t) ^ 2 - 30 * (U * t) * (V * t) + 52 * (U * t) * (W * t) +
      26 * (V * t) ^ 2 - 60 * (V * t) * (W * t) + 14 * (W * t) ^ 2) + (D * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : a ^ 2 + 10 * a * b - 30 * a * c - 15 * b ^ 2 + 52 * b * c - 30 * c ^ 2 = 0 := by
    apply Subtype.ext; push_cast
    change (U * t) ^ 2 + 10 * (U * t) * (V * t) - 30 * (U * t) * (W * t) -
      15 * (V * t) ^ 2 + 52 * (V * t) * (W * t) - 30 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h2
  have E1 := congrArg ρ4 e1
  have E2 := congrArg ρ4 e2
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at E1 E2
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_point179_mod_four _ _ _ _ E1 E2
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ4, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ4, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ4, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ4, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

private theorem no_one179_of_valuationSubring {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ4 : O →+* ZMod 4) (U V W D : L) (hD : D ≠ 0)
    (h0 : -19 * U ^ 2 + 12 * U * V + 60 * U * W + 30 * V ^ 2 - 180 * V * W + 156 * W ^ 2 = D ^ 2)
    (h1 : 5 * U ^ 2 - 30 * U * V + 52 * U * W + 26 * V ^ 2 - 60 * V * W + 14 * W ^ 2 = 0)
    (h2 : U ^ 2 + 10 * U * V - 30 * U * W - 15 * V ^ 2 + 52 * V * W - 30 * W ^ 2 = 0) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e0 : -19 * a ^ 2 + 12 * a * b + 60 * a * c + 30 * b ^ 2 - 180 * b * c + 156 * c ^ 2 = d ^ 2 := by
    apply Subtype.ext; push_cast
    change -19 * (U * t) ^ 2 + 12 * (U * t) * (V * t) + 60 * (U * t) * (W * t) +
      30 * (V * t) ^ 2 - 180 * (V * t) * (W * t) + 156 * (W * t) ^ 2 = (D * t) ^ 2
    linear_combination t ^ 2 * h0
  have e1 : 5 * a ^ 2 - 30 * a * b + 52 * a * c + 26 * b ^ 2 - 60 * b * c + 14 * c ^ 2 = 0 := by
    apply Subtype.ext; push_cast
    change 5 * (U * t) ^ 2 - 30 * (U * t) * (V * t) + 52 * (U * t) * (W * t) +
      26 * (V * t) ^ 2 - 60 * (V * t) * (W * t) + 14 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : a ^ 2 + 10 * a * b - 30 * a * c - 15 * b ^ 2 + 52 * b * c - 30 * c ^ 2 = 0 := by
    apply Subtype.ext; push_cast
    change (U * t) ^ 2 + 10 * (U * t) * (V * t) - 30 * (U * t) * (W * t) -
      15 * (V * t) ^ 2 + 52 * (V * t) * (W * t) - 30 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h2
  have E0 := congrArg ρ4 e0
  have E1 := congrArg ρ4 e1
  have E2 := congrArg ρ4 e2
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at E0 E1 E2
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_one179_mod_four _ _ _ _ E0 E1 E2
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ4, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ4, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ4, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ4, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

private theorem cubic716_ne_zero_of_valuationSubring {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ8 : O →+* ZMod 8) (h6 : (6 : L) ≠ 0) (β : L) :
    β ^ 3 - 4 * β - 6 ≠ 0 := by
  intro h
  have key1 : ∀ z : ZMod 8, z ^ 3 - 4 * z - 6 ≠ 0 := by decide
  have key2 : ∀ z : ZMod 8, 1 - 4 * z ^ 2 - 6 * z ^ 3 ≠ 0 := by decide
  rcases O.mem_or_inv_mem β with hβ | hβ
  · let b : O := ⟨β, hβ⟩
    have e : b ^ 3 - 4 * b - 6 = 0 := by apply Subtype.ext; push_cast; exact h
    have E := congrArg ρ8 e
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at E
    exact key1 _ E
  · have hβ0 : β ≠ 0 := by rintro rfl; apply h6; linear_combination -h
    let g : O := ⟨β⁻¹, hβ⟩
    have e : 1 - 4 * g ^ 2 - 6 * g ^ 3 = 0 := by
      apply Subtype.ext; push_cast
      change 1 - 4 * β⁻¹ ^ 2 - 6 * β⁻¹ ^ 3 = 0
      field_simp; linear_combination h
    have E := congrArg ρ8 e
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero, map_one] at E
    exact key2 _ E

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (curve179a1Model.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (curve179a1Model.baseChange L).toAffine.f

theorem f_curve179a1Model_baseChange :
    (curve179a1Model.baseChange L).toAffine.f = X ^ 3 - X - C (algebraMap ℚ L (3 / 4)) := by
  rw [baseChange_f, f_curve179a1Model]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

theorem root_A_curve179a1Model_baseChange_eq : 8 * 𝐓 ^ 3 - 8 * 𝐓 - 6 = 0 := by
  have h : aeval 𝐓 (X ^ 3 - X - C (algebraMap ℚ L (3 / 4)) : L[X]) = 0 := by
    rw [← f_curve179a1Model_baseChange]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_sub, map_pow, aeval_X, aeval_C] at h
  have h8 : (8 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (3 / 4)) = 6 := by
    rw [← map_ofNat (algebraMap L 𝐀) 8, ← map_mul, ← map_ofNat (algebraMap ℚ L) 8, ← map_mul,
      show (8 : ℚ) * (3 / 4) = 6 by norm_num, map_ofNat, map_ofNat]
  linear_combination 8 * h + h8

private noncomputable abbrev θ179 : 𝐀 := 2 * 𝐓

private theorem θ179_cube : θ179 L ^ 3 - 4 * θ179 L - 6 = 0 := by
  simp only [θ179]; linear_combination root_A_curve179a1Model_baseChange_eq L

theorem exists_coords_baseChange179 (s : 𝐀) : ∃ U V W : L,
    s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * θ179 L + algebraMap L 𝐀 W * θ179 L ^ 2 := by
  have : CharZero L := algebraRat.charZero L
  have hmonic := (curve179a1Model.baseChange L).toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (curve179a1Model.baseChange L).toAffine.f
        (p %ₘ (curve179a1Model.baseChange L).toAffine.f) =
      AdjoinRoot.mk (curve179a1Model.baseChange L).toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic
      (AdjoinRoot.mk (curve179a1Model.baseChange L).toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ (curve179a1Model.baseChange L).toAffine.f).degree ≤ 2 := by
    have h1 : (curve179a1Model.baseChange L).toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f (curve179a1Model.baseChange L).toAffine
      rw [h, natDegree_one] at h3; exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    exact_mod_cast degree_le_of_natDegree_le (show _ ≤ 2 by omega)
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L,
      p %ₘ (curve179a1Model.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨c0, c1 / 2, c2 / 4, ?_⟩
  rw [← hs, hq]
  simp only [θ179, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  simp only [← AdjoinRoot.algebraMap_eq]
  have hdiv2 : algebraMap L 𝐀 (c1 / 2) * 2 = algebraMap L 𝐀 c1 := by
    rw [← map_ofNat (algebraMap L 𝐀) 2, ← map_mul, div_mul_cancel₀ _ two_ne_zero]
  have hdiv4 : algebraMap L 𝐀 (c2 / 4) * 4 = algebraMap L 𝐀 c2 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, div_mul_cancel₀ _ (by norm_num)]
  linear_combination -𝐓 * hdiv2 - 𝐓 ^ 2 * hdiv4

theorem coords_eq_zero_baseChange179 (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * θ179 L + algebraMap L 𝐀 c2 * θ179 L ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have hpoly : AdjoinRoot.mk (curve179a1Model.baseChange L).toAffine.f
      (C (4 * c2) * X ^ 2 + C (2 * c1) * X + C c0) = 0 := by
    rw [← h]
    simp only [θ179, map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq, map_ofNat]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have e0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz
  have e1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz
  have e2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at e0 e1 e2
  norm_num at e0 e1 e2
  exact ⟨e0, e1, e2⟩

theorem eta179_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * θ179 L + algebraMap L 𝐀 W * θ179 L ^ 2) :
    (4 * 𝐓 ^ 2 + 10 * 𝐓 - 19) * s ^ 2 =
      algebraMap L 𝐀 (-19 * U ^ 2 + 12 * U * V + 60 * U * W + 30 * V ^ 2 - 180 * V * W + 156 * W ^ 2) +
      algebraMap L 𝐀 (5 * U ^ 2 - 30 * U * V + 52 * U * W + 26 * V ^ 2 - 60 * V * W + 14 * W ^ 2) * θ179 L +
      algebraMap L 𝐀 (U ^ 2 + 10 * U * V - 30 * U * W - 15 * V ^ 2 + 52 * V * W - 30 * W ^ 2) * θ179 L ^ 2 := by
  have heta : (4 * 𝐓 ^ 2 + 10 * 𝐓 - 19 : 𝐀) = θ179 L ^ 2 + 5 * θ179 L - 19 := by simp only [θ179]; ring
  rw [heta, hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  set t := θ179 L
  linear_combination
    ((2 * u * v + 10 * u * w + 5 * v ^ 2 - 30 * v * w + 26 * w ^ 2) +
     (2 * u * w + v ^ 2 + 10 * v * w - 15 * w ^ 2) * t +
     (2 * v * w + 5 * w ^ 2) * t ^ 2 + w ^ 2 * t ^ 3) * θ179_cube L

variable {L} (O : ValuationSubring L) (ρ4 : O →+* ZMod 4) (ρ8 : O →+* ZMod 8)

include ρ4 in
theorem eta179_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (4 * 𝐓 ^ 2 + 10 * 𝐓 - 19) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange179 L s
  have hk := eta179_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have : CharZero L := algebraRat.charZero L
  have h2T : algebraMap L 𝐀 x - 𝐓 = algebraMap L 𝐀 x + algebraMap L 𝐀 (-1 / 2 : L) * θ179 L := by
    simp only [θ179]
    have hdiv : algebraMap L 𝐀 (-1 / 2 : L) * 2 = -1 := by
      rw [← map_ofNat (algebraMap L 𝐀) 2, ← map_mul,
        show (-1 / 2 : L) * 2 = -1 by ring, map_neg, map_one]
    linear_combination -𝐓 * hdiv
  rw [h2T] at hk
  have hhalf : algebraMap L 𝐀 (1 / 2 : L) + algebraMap L 𝐀 (-1 / 2 : L) = 0 := by
    rw [← map_add, show (1 / 2 : L) + (-1 / 2 : L) = 0 by ring, map_zero]
  have hz : algebraMap L 𝐀 (-19 * U ^ 2 + 12 * U * V + 60 * U * W + 30 * V ^ 2 - 180 * V * W + 156 * W ^ 2 - x) +
      algebraMap L 𝐀 (5 * U ^ 2 - 30 * U * V + 52 * U * W + 26 * V ^ 2 - 60 * V * W + 14 * W ^ 2 + 1 / 2) * θ179 L +
      algebraMap L 𝐀 (U ^ 2 + 10 * U * V - 30 * U * W - 15 * V ^ 2 + 52 * V * W - 30 * W ^ 2) * θ179 L ^ 2 = 0 := by
    simp only [map_add, map_sub] at hk ⊢
    linear_combination -hk + θ179 L * hhalf
  obtain ⟨-, h1, h2⟩ := coords_eq_zero_baseChange179 L _ _ _ hz
  exact no_point179_of_valuationSubring O ρ4 U V W 1 one_ne_zero
    (by linear_combination 2 * h1) h2

include ρ4 in
theorem eta179_mul_sq_ne_one_baseChange (s : 𝐀) : (4 * 𝐓 ^ 2 + 10 * 𝐓 - 19) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange179 L s
  have hk := eta179_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (-19 * U ^ 2 + 12 * U * V + 60 * U * W + 30 * V ^ 2 - 180 * V * W + 156 * W ^ 2 - 1) +
      algebraMap L 𝐀 (5 * U ^ 2 - 30 * U * V + 52 * U * W + 26 * V ^ 2 - 60 * V * W + 14 * W ^ 2) * θ179 L +
      algebraMap L 𝐀 (U ^ 2 + 10 * U * V - 30 * U * W - 15 * V ^ 2 + 52 * V * W - 30 * W ^ 2) * θ179 L ^ 2 = 0 := by
    simp only [map_sub, map_one] at hk ⊢; linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero_baseChange179 L _ _ _ hz
  exact no_one179_of_valuationSubring O ρ4 U V W 1 one_ne_zero (by linear_combination h0) h1 h2

include ρ8 in
theorem eval_f_curve179a1Model_baseChange_ne_zero (x : L) :
    (curve179a1Model.baseChange L).toAffine.f.eval x ≠ 0 := by
  have : CharZero L := algebraRat.charZero L
  rw [f_curve179a1Model_baseChange]
  intro hx
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hx
  have h8 : (8 : L) * algebraMap ℚ L (3 / 4) = 6 := by
    rw [← map_ofNat (algebraMap ℚ L) 8, ← map_mul]; norm_num
  refine cubic716_ne_zero_of_valuationSubring O ρ8 (by norm_num) (2 * x) ?_
  linear_combination 8 * hx + h8

include ρ4 ρ8 in
open scoped Classical in
theorem unitEta179_notMem_localCondition :
    ((unitEta179 : curve179a1Model.toAffine.Aˣ) : curve179a1Model.toAffine.M) ∉
      curve179a1Model.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  have hroot : curve179a1Model.toAffine.mapA L (AdjoinRoot.root curve179a1Model.toAffine.f) = 𝐓 := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  have hval : ((Units.map (curve179a1Model.toAffine.mapA L).toMonoidHom unitEta179 : 𝐀ˣ) : 𝐀) =
      4 * 𝐓 ^ 2 + 10 * 𝐓 - 19 := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, val_unitEta179,
      map_add, map_sub, map_mul, map_pow, map_ofNat, hroot]
  set uL : 𝐀ˣ := Units.map (curve179a1Model.toAffine.mapA L).toMonoidHom unitEta179 with huL
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (curve179a1Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (curve179a1Model.baseChange L).toAffine.M) := by
    rw [← μ_apply]; exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (curve179a1Model.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : (uL : 𝐀) * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact eta179_mul_sq_ne_one_baseChange O ρ4 _ key
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_curve179a1Model_baseChange_ne_zero O ρ8 x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : uL =
        (isUnit_mk_sub_X_of_eval_f_ne_zero
          (eval_f_curve179a1Model_baseChange_ne_zero O ρ8 x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero
            (eval_f_curve179a1Model_baseChange_ne_zero O ρ8 x)).unit)⁻¹ * uL := hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
    refine eta179_mul_sq_ne_point_baseChange O ρ4 ((z⁻¹ : 𝐀ˣ) : 𝐀) x ?_
    rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

end LocalObstruction179

/-! ### Completion at 2, trivial 2-Selmer group, rank 0, and `Ш(179a1)[2] = 0` -/

noncomputable def placeTwo179 : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨2, Nat.prime_two⟩

noncomputable def reductionModFour179 : placeTwo179.adicCompletionIntegers ℚ →+* ZMod 4 :=
  ((ZMod.ringEquivCongr (by norm_num : 2 ^ 2 = 4)).toRingHom.comp
    (PadicInt.toZModPow (p := ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) 2)).comp
    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm)

noncomputable def reductionModEight179 : placeTwo179.adicCompletionIntegers ℚ →+* ZMod 8 :=
  ((ZMod.ringEquivCongr (by norm_num : 2 ^ 3 = 8)).toRingHom.comp
    (PadicInt.toZModPow (p := ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) 3)).comp
    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm)

theorem unitEta179_ne_one :
    ((unitEta179 : curve179a1Model.toAffine.Aˣ) : curve179a1Model.toAffine.M) ≠ 1 :=
  fun h ↦ @unitEta179_notMem_localCondition _ _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo179)
    (placeTwo179.adicCompletionIntegers ℚ) reductionModFour179 reductionModEight179
    (h ▸ Subgroup.one_mem _)

private theorem eq_one_or_eq_of_card_le_two179 {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 2)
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
theorem eq_one_or_eq_unitEta179 {m : curve179a1Model.toAffine.M}
    (hmA : m ∈ curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
    (hN : curve179a1Model.toAffine.normM m = 1) :
    m = 1 ∨ m = ((unitEta179 : curve179a1Model.toAffine.Aˣ) : curve179a1Model.toAffine.M) := by
  have hA := card_selmerGroupA_empty_curve179a1Model
  have : Finite (curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := curve179a1Model.toAffine.normM.domRestrict
      (curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  let n : curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve179a1Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change curve179a1Model.toAffine.normM (QuotientGroup.mk (-1 : curve179a1Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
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
    (G := curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [hA] at hmul
  have hker : Nat.card φ.ker ≤ 2 := by nlinarith
  let e : φ.ker := ⟨⟨_, unitEta179_mem_selmerGroupA⟩, by
    rw [MonoidHom.mem_ker]
    change curve179a1Model.toAffine.normM (unitEta179 : curve179a1Model.toAffine.M) = 1
    rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨1, by simp [norm_unitEta179]⟩⟩
  have he : e ≠ 1 := fun h ↦ unitEta179_ne_one
    (congrArg (fun x : φ.ker ↦
      ((x : curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve179a1Model.toAffine.M)) h)
  let k : φ.ker := ⟨⟨m, hmA⟩, by rw [MonoidHom.mem_ker]; exact hN⟩
  rcases eq_one_or_eq_of_card_le_two179 hker he k with h | h
  · exact Or.inl (congrArg (fun x : φ.ker ↦
      ((x : curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve179a1Model.toAffine.M)) h)
  · exact Or.inr (congrArg (fun x : φ.ker ↦
      ((x : curve179a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve179a1Model.toAffine.M)) h)

open scoped Classical in
theorem selmerGroup₂_curve179a1Model_eq_bot {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve179a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hm' := (curve179a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  rcases eq_one_or_eq_unitEta179 (selmerGroup₂_curve179a1Model_le_selmerGroupA_empty Loc hm) hm'.1
    with h | h
  · exact h
  · exact absurd (h ▸ hm'.2.1 placeTwo179)
      (@unitEta179_notMem_localCondition _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo179)
        (placeTwo179.adicCompletionIntegers ℚ) reductionModFour179 reductionModEight179)

open scoped Classical in
theorem range_μ_curve179a1Model_eq_bot [inst : DecidableEq ℚ] :
    (μ (W := curve179a1Model.toAffine)).range = ⊥ := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hSel := curve179a1Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) hm
  rw [selmerGroup₂_curve179a1Model_eq_bot] at hSel
  exact hSel

noncomputable def pointEquiv179 :
    curve179a1Model.toAffine.Point ≃+ E179Q.toAffine.Point := by
  rw [← variableChange179_smul]
  exact Point.addEquivVariableChange E179Q variableChange179

theorem finrank_point_curve179a1Model [inst : DecidableEq ℚ] :
    finrank ℤ curve179a1Model.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve179a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve179a1Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve179a1Model.toAffine.card_range_μ
  rw [@range_μ_curve179a1Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  have h3 := Nat.dvd_one.mp (Dvd.intro _ h.symm)
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  omega

theorem finrank_point_E179Q : finrank ℤ E179Q.toAffine.Point = 0 := by
  rw [← pointEquiv179.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve179a1Model

theorem card_ker_nsmul_two_curve179a1Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve179a1Model.toAffine.Point) 2).ker = 1 := by
  have hfg : AddGroup.FG curve179a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve179a1Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve179a1Model.toAffine.card_range_μ
  rw [@range_μ_curve179a1Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  exact Nat.dvd_one.mp (Dvd.intro_left _ h.symm)

theorem sha_torsionBy_two_curve179a1Model : AddSubgroup.torsionBy curve179a1Model.sha 2 = ⊥ := by
  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [selmerGroup₂_curve179a1Model_eq_bot, Subgroup.card_bot, finrank_point_curve179a1Model,
    card_ker_nsmul_two_curve179a1Model]
  norm_num

/-- **`Ш(179a1)[2] = 0`**. -/
theorem sha_torsionBy_two_E179Q : AddSubgroup.torsionBy E179Q.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange179
    variableChange179_smul 2 sha_torsionBy_two_curve179a1Model

end TauTrack.Level179
