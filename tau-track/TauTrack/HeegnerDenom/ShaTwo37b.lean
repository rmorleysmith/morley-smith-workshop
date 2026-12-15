/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.S51.Rank37
import TauTrack.S51.ShaTwo
import TauTrack.S52.Parity37
import TauTrack.BSDLadder.EichlerShimura37b
import TauTrack.BSDLadder.ShaTwoCremona
import TauTrack.IsogenyBSD.Transfer
import TauTrack.Szpiro.KernelPoint11
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

/-!
# `Ш(37b1)[2] = 0`, `rank 37b1(ℚ) = 0`, and Vélu's 3-isogeny `37b3 → 37b1`

Performs a 2-descent on the 3-isogenous curve `37b3 : y² + y = x³ + x² − 3x + 1` (`Δ = 37`)
via its `IsCharNeTwoNF` model `curve37b3Model : y² = x³ + x² − 3x + 5/4`, whose 2-division
field is the same cubic field `Cubic148` (`θ³ − 4θ + 2 = 0`, `θ = 14 − 14T − 8T²`) as `37a1`:

1. Every 2-Selmer class lies in `A(∅, 2)` of order `8` (`selmerGroup₂_curve37b3Model_le_selmerGroupA_empty`,
   `card_selmerGroupA_empty_curve37b3Model`).
2. On `A(∅, 2)`, the norm class cuts `−1` and the sign at the smallest real root
   `e ∈ [−61/25, −243/100]` cuts `t₁ = θ − 1` (`t₁(e) < 0`), leaving a subgroup `H` of order at
   most `2`.
3. The norm-1 unit `w₁ = −1 + 3θ − 2θ² = −(2θ − 1)(θ − 1)` lies in `H` (`w₁(e) > 0`), yet fails
   the local condition at `2` modulo `4` (`unitW37b3_notMem_localCondition`), giving
   `#Sel₂(37b3/ℚ) ≤ 1`, hence `rank 37b3(ℚ) = 0` and `Ш(37b3)[2] = ⊥`.
4. Constructs Vélu's 3-isogeny `isogeny37b3 : 37b3 → 37b1` with kernel `Φ37b3 = ⟨(1, 0)⟩`,
   degree `3`, and `φ^* ω₂ = 1 • ω₁`, and transfers `rank = 0` and `Ш[2] = ⊥` to `37b1`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauCeti TauCeti.Isogeny
open TauTrack.S51 TauTrack.S52 TauTrack.BSDLadder TauTrack.BSDLadder.EichlerShimura37b
open TauTrack.IsogenyBSD
open scoped NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

/-! ## 1. The curve `37b3 = [0, 1, 1, -3, 1]` and its `y ↦ y − 1/2` model -/

/-- Cremona's minimal Weierstrass model for **`37b3`**: `y² + y = x³ + x² − 3x + 1`. -/
abbrev curve37b3 : WeierstrassCurve ℤ := ⟨0, 1, 1, -3, 1⟩

/-- The rational curve **`37b3`** over `ℚ`. -/
abbrev E37b3Q : WeierstrassCurve ℚ := curve37b3.baseChange ℚ

/-- `37b3` over `ℚ`, as an affine curve. -/
abbrev W37b3 : Affine ℚ := E37b3Q.toAffine

/-- `37b1` over `ℚ`, as an affine curve. -/
abbrev W37b1 : Affine ℚ := E37bQ.toAffine

theorem Δ_curve37b3 : curve37b3.Δ = 37 := by decide

theorem c₄_curve37b3 : curve37b3.c₄ = 160 := by decide

instance isElliptic_E37b3Q : E37b3Q.IsElliptic := by
  rw [isElliptic_iff, E37b3Q, WeierstrassCurve.baseChange, map_Δ, Δ_curve37b3]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The `IsCharNeTwoNF` model `y² = x³ + x² − 3x + 5/4` of `37b3`. -/
abbrev curve37b3Model : WeierstrassCurve ℚ := ⟨0, 1, 0, -3, 5 / 4⟩

instance : curve37b3Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve37b3Model : curve37b3Model.Δ = 37 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve37b3Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve37b3Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `y ↦ y − 1/2` carrying `E37b3Q` to `curve37b3Model`. -/
def variableChange37b3 : VariableChange ℚ := ⟨1, 0, 0, -1 / 2⟩

theorem variableChange37b3_smul : variableChange37b3 • E37b3Q = curve37b3Model := by
  ext <;> simp [variableChange37b3, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, E37b3Q, curve37b3, WeierstrassCurve.baseChange] <;>
    norm_num

theorem f_curve37b3Model : curve37b3Model.toAffine.f = X ^ 3 + X ^ 2 - 3 * X + C (5 / 4) := by
  simp only [Affine.f, map_one, one_mul, map_neg, neg_mul, map_ofNat]
  ring

theorem discr_f_curve37b3Model : curve37b3Model.toAffine.f.discr = 37 / 16 := by
  rw [f_curve37b3Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C, coeff_ofNat_mul]

/-! ## 2. Identification of `ℚ[X]/(f)` with `Cubic148` (`θ³ − 4θ + 2 = 0`) -/

/-- `f = X³ + X² − 3X + 5/4` is irreducible over `ℚ`: any root `x` gives the root
`14 − 14x − 8x²` of `X³ − 4X + 2`. -/
theorem irreducible_f_curve37b3Model : Irreducible curve37b3Model.toAffine.f := by
  rw [f_curve37b3Model]
  have hd : (X ^ 3 + X ^ 2 - 3 * X + C (5 / 4) : ℚ[X]).natDegree = 3 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx ↦ ?_
  have hroot : IsRoot (X ^ 3 - 4 * X + 2 : ℚ[X]) (14 - 14 * x - 8 * x ^ 2) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_ofNat] at hx ⊢
    linear_combination (-512 * x ^ 3 - 2176 * x ^ 2 - 1376 * x + 2152) * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic148_rat hroot)
  have h3 : (X ^ 3 - 4 * X + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

noncomputable instance : Unique curve37b3Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve37b3Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve37b3Model p.dvd

theorem coe_factor_curve37b3Model (p : curve37b3Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + X ^ 2 - 3 * X + C (5 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curve37b3Model

instance (p : curve37b3Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve37b3Model_eq (p : curve37b3Model.toAffine.f.Factors) :
    4 * AdjoinRoot.root (p : ℚ[X]) ^ 3 + 4 * AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      12 * AdjoinRoot.root (p : ℚ[X]) + 5 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 + X ^ 2 - 3 * X + C (5 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve37b3Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at h
  have h5 : (4 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ _ (5 / 4) = 5 := by
    rw [← map_ofNat (algebraMap ℚ (AdjoinRoot (p : ℚ[X]))) 4, ← map_mul]
    norm_num
  linear_combination 4 * h - h5

/-- **The `Cubic148` generator `θ = 14 − 14T − 8T²`** in the field factor of `curve37b3Model`. -/
theorem exists_generator_curve37b3Model (p : curve37b3Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - 4 * X + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) =
        14 - 14 * AdjoinRoot.root (p : ℚ[X]) - 8 * AdjoinRoot.root (p : ℚ[X]) ^ 2 := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve37b3Model_eq p
  have hri : _root_.IsIntegral ℤ (14 - 14 * r - 8 * r ^ 2) := ⟨X ^ 3 - 4 * X + 2, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination (-128 * r ^ 3 - 544 * r ^ 2 - 344 * r + 538) * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨14 - 14 * r - 8 * r ^ 2, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = 14 - 14 * r - 8 * r ^ 2 := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - 4 * X + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination (-128 * r ^ 3 - 544 * r ^ 2 - 344 * r + 538) * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic148_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = algebraMap ℚ _ (-3) + (2⁻¹ : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) +
        (θ : AdjoinRoot (p : ℚ[X])) ^ 2 := by
      rw [hθ, Algebra.smul_def, map_inv₀, map_neg, map_ofNat, map_ofNat]
      field_simp
      linear_combination -(32 * r + 80) * hr
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    have hmem : (θ : AdjoinRoot (p : ℚ[X])) ∈ Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} :=
      Algebra.self_mem_adjoin_singleton ℚ _
    exact add_mem (add_mem (algebraMap_mem _ _) (Subalgebra.smul_mem _ hmem _)) (pow_mem hmem 2)

/-! ## 3. Every 2-Selmer class lies in `A(∅, 2)` and `#A(∅, 2) = 8` -/

theorem valuation_a₄_curve37b3Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (_hv : v ∉ placesAboveTwo) :
    v.valuation ℚ curve37b3Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ (-3 : ℚ) ≤ 1
  rw [show (-3 : ℚ) = algebraMap (𝓞 ℚ) ℚ (-3) by rw [map_neg, map_ofNat]]
  exact v.valuation_le_one (-3)

theorem valuation_a₆_curve37b3Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    v.valuation ℚ curve37b3Model.toAffine.a₆ ≤ 1 := by
  change v.valuation ℚ (5 / 4) ≤ 1
  rw [div_eq_mul_inv, map_mul, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow,
    valuation_two_of_notMem hv, one_pow, inv_one, mul_one,
    show (5 : ℚ) = algebraMap (𝓞 ℚ) ℚ 5 by rw [map_ofNat]]
  exact v.valuation_le_one 5

theorem exp_neg_one_le_valuation_discr_curve37b3Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    WithZero.exp (-1) ≤ v.valuation ℚ curve37b3Model.toAffine.f.discr := by
  have hsq : Squarefree (37 : ℤ) := Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 37).squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curve37b3Model, div_eq_mul_inv, map_mul, map_inv₀, show (16 : ℚ) = 2 ^ 4 by norm_num,
    map_pow, valuation_two_of_notMem hv, one_pow, inv_one, mul_one]
  exact_mod_cast h

instance isIntegralClosure_factor_curve37b3Model (p : curve37b3Model.toAffine.f.Factors) :
    IsIntegralClosure (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

noncomputable def factorEquivCurve37b3Model (p : curve37b3Model.toAffine.f.Factors) :
    curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquiv37b3 (p : curve37b3Model.toAffine.f.Factors)
    (b : curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurve37b3Model p b) =
      algebraMap (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
        (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

theorem two_dvd_of_mem_primesAbove_curve37b3Model (p : curve37b3Model.toAffine.f.Factors)
    (w : HeightOneSpectrum (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) _ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curve37b3Model p
  let e := factorEquivCurve37b3Model p
  have he := algebraMap_factorEquiv37b3 p
  have h2w : (2 : curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
    have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact h
  have hθw : w.asIdeal = Ideal.span {e.symm θ} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic148.eq_span_generator_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm θ} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.S51.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ (θ : AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, TauCeti.NumberField.Cubic148.norm_generator hmin hgen,
      show ((-2 : ℤ) : ℚ) = -(2 : ℚ) by norm_num, padicValRat.neg]
    exact padicValRat.self (by norm_num)
  · have ha' : e a ∉ Ideal.span {θ} := fun h ↦ ha <| by
      rw [hθw, Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (Cubic148.odd_norm_of_notMem_span_generator hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

theorem isSquare_norm_projFactor_curve37b3Model (u : curve37b3Model.toAffine.Aˣ)
    (hN : curve37b3Model.toAffine.normM (u : curve37b3Model.toAffine.M) = 1)
    (p : curve37b3Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve37b3Model.toAffine.f_ne_zero
      curve37b3Model.toAffine.squarefree_f p (u : curve37b3Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve37b3Model.toAffine.f_ne_zero
    curve37b3Model.toAffine.squarefree_f (u : curve37b3Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
theorem selmerGroup₂_curve37b3Model_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve37b3Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := curve37b3Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)
    (fun v _ ↦ by change v.valuation ℚ 1 ≤ 1; rw [map_one])
    (fun v hv ↦ valuation_a₄_curve37b3Model_of_notMem hv)
    (fun v hv ↦ valuation_a₆_curve37b3Model_of_notMem hv)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_curve37b3Model_of_notMem hv) hm
  have hN := ((curve37b3Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwo
  · exact two_dvd_of_mem_primesAbove_curve37b3Model p w hw _
      (by simpa using isSquare_norm_projFactor_curve37b3Model u hN p)
  · exact hSp w hw

theorem card_selmerGroupA_empty_curve37b3Model :
    Nat.card (curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 8 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve37b3Model (default : curve37b3Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 2 :=
    (finrank_units_integralClosure ℚ _).trans (TauCeti.NumberField.Cubic148.units_rank_eq_two hmin hgen)
  have hpid : IsPrincipalIdealRing (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr
      (TauCeti.NumberField.Cubic148.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ## 4. The units `t₁ = θ − 1` and `w₁ = −1 + 3θ − 2θ²` in `A`, their norms and real signs -/

theorem root_A37b3_eq :
    4 * AdjoinRoot.root curve37b3Model.toAffine.f ^ 3 +
      4 * AdjoinRoot.root curve37b3Model.toAffine.f ^ 2 -
      12 * AdjoinRoot.root curve37b3Model.toAffine.f + 5 = 0 := by
  have h : aeval (AdjoinRoot.root curve37b3Model.toAffine.f)
      (X ^ 3 + X ^ 2 - 3 * X + C (5 / 4) : ℚ[X]) = 0 := by
    rw [← f_curve37b3Model]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at h
  have h5 : (4 : curve37b3Model.toAffine.A) * algebraMap ℚ _ (5 / 4) = 5 := by
    rw [← map_ofNat (algebraMap ℚ curve37b3Model.toAffine.A) 4, ← map_mul,
      show (4 : ℚ) * (5 / 4) = 5 by norm_num, map_ofNat]
  linear_combination 4 * h - h5

/-- The `Cubic148` generator `θ = 14 − 14T − 8T²` inside `curve37b3Model.toAffine.A`. -/
def thetaA37b3 : curve37b3Model.toAffine.A :=
  14 - 14 * AdjoinRoot.root curve37b3Model.toAffine.f -
    8 * AdjoinRoot.root curve37b3Model.toAffine.f ^ 2

theorem thetaA37b3_cubic : thetaA37b3 ^ 3 - 4 * thetaA37b3 + 2 = 0 := by
  set T := AdjoinRoot.root curve37b3Model.toAffine.f
  change (14 - 14 * T - 8 * T ^ 2) ^ 3 - 4 * (14 - 14 * T - 8 * T ^ 2) + 2 = 0
  linear_combination (-128 * T ^ 3 - 544 * T ^ 2 - 344 * T + 538) * root_A37b3_eq

/-- `ℚ`-algebra equivalence `AdjoinRoot (X³ − 4X + 2) ≃ₐ[ℚ] curve37b3Model.toAffine.A`. -/
def equivCubic148A37b3 :
    AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X]) ≃ₐ[ℚ] curve37b3Model.toAffine.A := by
  let g : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X]) := AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])
  have hg : g ^ 3 - 4 * g + 2 = 0 := by
    have h := (AdjoinRoot.aeval_eq (X ^ 3 - 4 * X + 2 : ℚ[X])).trans AdjoinRoot.mk_self
    simpa only [g, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] using h
  refine AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) thetaA37b3 (by
      change aeval thetaA37b3 (X ^ 3 - 4 * X + 2 : ℚ[X]) = 0
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
      exact thetaA37b3_cubic))
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) (-3 + (1 / 2 : ℚ) • g + g ^ 2) (by
      change aeval (-3 + (1 / 2 : ℚ) • g + g ^ 2) curve37b3Model.toAffine.f = 0
      rw [f_curve37b3Model]
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat, Algebra.smul_def]
      set i2 := algebraMap ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) (1 / 2)
      set i8 := algebraMap ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) (1 / 8)
      have h2 : (2 : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) * i2 = 1 := by
        rw [show (2 : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) = algebraMap ℚ _ 2 from
          (map_ofNat _ 2).symm, ← map_mul]; norm_num
      have h5 : (8 : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) *
          algebraMap ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) (5 / 4) = 10 := by
        rw [show (8 : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) = algebraMap ℚ _ 8 from
          (map_ofNat _ 8).symm, ← map_mul,
          show (8 : ℚ) * (5 / 4) = 10 by norm_num, map_ofNat]
      have h8 : (8 : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) * i8 = 1 := by
        rw [show (8 : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) = algebraMap ℚ _ 8 from
          (map_ofNat _ 8).symm, ← map_mul]; norm_num
      have hmul8 : 8 * ((-3 + i2 * g + g ^ 2) ^ 3 + (-3 + i2 * g + g ^ 2) ^ 2 -
          3 * (-3 + i2 * g + g ^ 2) + algebraMap ℚ _ (5 / 4)) = 0 := by
        have hstep : 8 * ((-3 + i2 * g + g ^ 2) ^ 3 + (-3 + i2 * g + g ^ 2) ^ 2 -
            3 * (-3 + i2 * g + g ^ 2) + algebraMap ℚ _ (5 / 4)) =
            (-6 + g + 2 * g ^ 2) ^ 3 + 2 * (-6 + g + 2 * g ^ 2) ^ 2 -
              12 * (-6 + g + 2 * g ^ 2) + 10 := by
          linear_combination h5 + (g ^ 3 * (4 * i2 ^ 2 + 2 * i2 + 1) +
            6 * g ^ 2 * (-3 + g ^ 2) * (2 * i2 + 1) +
            12 * g * (-3 + g ^ 2) ^ 2 + 2 * g ^ 2 * (2 * i2 + 1) +
            8 * g * (-3 + g ^ 2) - 12 * g) * h2
        rw [hstep]
        linear_combination (8 * g ^ 3 + 12 * g ^ 2 - 26 * g - 31) * hg
      linear_combination i8 * hmul8 -
        ((-3 + i2 * g + g ^ 2) ^ 3 + (-3 + i2 * g + g ^ 2) ^ 2 -
          3 * (-3 + i2 * g + g ^ 2) + algebraMap ℚ _ (5 / 4)) * h8))
    ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp only [g, AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root, map_add,
      map_pow, map_neg, map_ofNat, map_smul]
    set T := AdjoinRoot.root curve37b3Model.toAffine.f
    have h2 : (2 : curve37b3Model.toAffine.A) * algebraMap ℚ _ (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℚ curve37b3Model.toAffine.A) 2, ← map_mul]; norm_num
    have hhalf : (1 / 2 : ℚ) • (14 - 14 * T - 8 * T ^ 2) = 7 - 7 * T - 4 * T ^ 2 := by
      rw [Algebra.smul_def]
      linear_combination (7 - 7 * T - 4 * T ^ 2) * h2
    change -3 + (1 / 2 : ℚ) • (14 - 14 * T - 8 * T ^ 2) + (14 - 14 * T - 8 * T ^ 2) ^ 2 = T
    rw [hhalf]
    linear_combination (16 * T + 40) * root_A37b3_eq
  · apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root, thetaA37b3,
      map_sub, map_mul, map_pow, map_ofNat, Algebra.smul_def]
    set i2 := algebraMap ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) (1 / 2)
    have h2 : (2 : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) * i2 = 1 := by
      rw [show (2 : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) = algebraMap ℚ _ 2 from
        (map_ofNat _ 2).symm, ← map_mul]; norm_num
    linear_combination (-8 * g - 8) * hg + (-2 * g ^ 2 * (2 * i2 + 1) - 8 * g * (-3 + g ^ 2) -
      7 * g) * h2

theorem equivCubic148A37b3_root :
    equivCubic148A37b3 (AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])) = thetaA37b3 := by
  simp [equivCubic148A37b3]

theorem norm_equivCubic148A37b3 (x : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) :
    Algebra.norm ℚ (equivCubic148A37b3 x) = Algebra.norm ℚ x := by
  have hlm : Algebra.lmul ℚ curve37b3Model.toAffine.A (equivCubic148A37b3 x) =
      (equivCubic148A37b3.toLinearEquiv : _ →ₗ[ℚ] _) ∘ₗ
        Algebra.lmul ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) x ∘ₗ
        (equivCubic148A37b3.toLinearEquiv.symm : _ →ₗ[ℚ] _) := by
    ext y
    simp
  rw [Algebra.norm_apply, hlm, LinearMap.det_conj, ← Algebra.norm_apply]

/-- The unit `t₁ = θ − 1` of `curve37b3Model.toAffine.A`, with inverse `θ² + θ − 3`. -/
def unitT37b3 : curve37b3Model.toAffine.Aˣ where
  val := thetaA37b3 - 1
  inv := thetaA37b3 ^ 2 + thetaA37b3 - 3
  val_inv := by linear_combination thetaA37b3_cubic
  inv_val := by linear_combination thetaA37b3_cubic

/-- The unit `w₁ = −1 + 3θ − 2θ² = −(2θ − 1)(θ − 1)` of `curve37b3Model.toAffine.A`,
with inverse `33 − 5θ − 9θ²`. -/
def unitW37b3 : curve37b3Model.toAffine.Aˣ where
  val := -1 + 3 * thetaA37b3 - 2 * thetaA37b3 ^ 2
  inv := 33 - 5 * thetaA37b3 - 9 * thetaA37b3 ^ 2
  val_inv := by linear_combination (18 * thetaA37b3 - 17) * thetaA37b3_cubic
  inv_val := by linear_combination (18 * thetaA37b3 - 17) * thetaA37b3_cubic

private theorem norm_cubic148_sub_one :
    Algebra.norm ℚ (AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X]) - 1) = 1 := by
  have hmon : (X ^ 3 - 4 * X + 2 : ℚ[X]).Monic := by monicity!
  have hfin : finrank ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) = 3 := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    compute_degree!
  have h : AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X]) - 1 =
      algebraMap ℚ _ (-1) * (AdjoinRoot.of (X ^ 3 - 4 * X + 2 : ℚ[X]) 1 -
        AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])) := by
    rw [← AdjoinRoot.algebraMap_eq]; simp
  rw [h, map_mul, Algebra.norm_algebraMap, hfin, AdjoinRoot.norm_algebraMap_sub_root hmon]
  norm_num

private theorem norm_cubic148_two_sub_one :
    Algebra.norm ℚ (2 * AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X]) - 1) = -1 := by
  have hmon : (X ^ 3 - 4 * X + 2 : ℚ[X]).Monic := by monicity!
  have hfin : finrank ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) = 3 := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    compute_degree!
  have h : 2 * AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X]) - 1 =
      algebraMap ℚ _ (-2) * (AdjoinRoot.of (X ^ 3 - 4 * X + 2 : ℚ[X]) (1 / 2) -
        AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])) := by
    rw [← AdjoinRoot.algebraMap_eq, mul_sub, ← map_mul,
      show (-2 : ℚ) * (1 / 2) = -1 by norm_num]
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [h, map_mul, Algebra.norm_algebraMap, hfin, AdjoinRoot.norm_algebraMap_sub_root hmon]
  norm_num

theorem norm_unitT37b3 : Algebra.norm ℚ (unitT37b3 : curve37b3Model.toAffine.A) = 1 := by
  have h : (unitT37b3 : curve37b3Model.toAffine.A) =
      equivCubic148A37b3 (AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X]) - 1) := by
    simp [unitT37b3, equivCubic148A37b3_root]
  rw [h, norm_equivCubic148A37b3, norm_cubic148_sub_one]

theorem norm_unitW37b3 : Algebra.norm ℚ (unitW37b3 : curve37b3Model.toAffine.A) = 1 := by
  set g := AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])
  have h : (unitW37b3 : curve37b3Model.toAffine.A) =
      equivCubic148A37b3 (-(2 * g - 1) * (g - 1)) := by
    simp only [g, unitW37b3, map_mul, map_neg, map_sub, map_ofNat, map_one, equivCubic148A37b3_root]
    ring
  have hneg : Algebra.norm ℚ (-(2 * g - 1)) = 1 := by
    have h1 : -(2 * g - 1) = algebraMap ℚ _ (-1) * (2 * g - 1) := by simp
    have hmon : (X ^ 3 - 4 * X + 2 : ℚ[X]).Monic := by monicity!
    have hfin : finrank ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) = 3 := by
      rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
      compute_degree!
    rw [h1, map_mul, Algebra.norm_algebraMap, hfin, norm_cubic148_two_sub_one]
    norm_num
  rw [h, norm_equivCubic148A37b3, map_mul, hneg, norm_cubic148_sub_one, mul_one]

private theorem unit_mem_selmerGroupA_of_poly (u : curve37b3Model.toAffine.Aˣ)
    (P Q : ℤ[X])
    (hP : ∀ p : curve37b3Model.toAffine.f.Factors,
      AdjoinRoot.projFactor curve37b3Model.toAffine.f_ne_zero
        curve37b3Model.toAffine.squarefree_f p (u : curve37b3Model.toAffine.A) =
        aeval (14 - 14 * AdjoinRoot.root (p : ℚ[X]) - 8 * AdjoinRoot.root (p : ℚ[X]) ^ 2) P)
    (hPQ : ∀ (R : Type) [CommRing R] (x : R), x ^ 3 - 4 * x + 2 = 0 →
      aeval x P * aeval x Q = 1) :
    ((u : curve37b3Model.toAffine.Aˣ) : curve37b3Model.toAffine.M) ∈
      curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve37b3Model p
  have heq : θ ^ 3 - 4 * θ + 2 = 0 := by
    have h := minpoly.aeval ℤ θ
    rw [hmin] at h
    have h4 : aeval θ (4 : ℤ[X]) = (4 : 𝓞 (AdjoinRoot (p : ℚ[X]))) := map_ofNat _ 4
    have h2 : aeval θ (2 : ℤ[X]) = (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) := map_ofNat _ 2
    simpa only [map_sub, map_add, map_mul, map_pow, aeval_X, h4, h2] using h
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨aeval θ P, aeval θ Q, hPQ _ θ heq, by rw [mul_comm]; exact hPQ _ θ heq⟩
  have hb : Units.map (algebraMap (curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurve37b3Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curve37b3Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curve37b3Model.toAffine.f_ne_zero
        curve37b3Model.toAffine.squarefree_f p).toRingHom.toMonoidHom u := by
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    rw [← algebraMap_factorEquiv37b3, RingEquiv.apply_symm_apply]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (aeval θ P) =
      AdjoinRoot.projFactor curve37b3Model.toAffine.f_ne_zero
        curve37b3Model.toAffine.squarefree_f p (u : curve37b3Model.toAffine.A)
    rw [hP p, ← aeval_algebraMap_apply]
    exact congrArg (fun z ↦ aeval z P) hθ
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

theorem unitT37b3_mem_selmerGroupA :
    ((unitT37b3 : curve37b3Model.toAffine.Aˣ) : curve37b3Model.toAffine.M) ∈
      curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  refine unit_mem_selmerGroupA_of_poly unitT37b3 (X - 1) (X ^ 2 + X - 3) (fun p ↦ ?_)
    (fun R _ x hx ↦ ?_)
  · have hroot := AdjoinRoot.projFactor_mk curve37b3Model.toAffine.f_ne_zero
      curve37b3Model.toAffine.squarefree_f X p
    simp only [AdjoinRoot.mk_X] at hroot
    simp only [unitT37b3, thetaA37b3, map_sub, map_mul, map_pow, map_ofNat, map_one, hroot,
      aeval_X]
  · simp only [map_sub, map_add, map_pow, map_one, map_ofNat, aeval_X]
    linear_combination hx

theorem unitW37b3_mem_selmerGroupA :
    ((unitW37b3 : curve37b3Model.toAffine.Aˣ) : curve37b3Model.toAffine.M) ∈
      curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  refine unit_mem_selmerGroupA_of_poly unitW37b3 (-1 + 3 * X - 2 * X ^ 2)
    (33 - 5 * X - 9 * X ^ 2) (fun p ↦ ?_) (fun R _ x hx ↦ ?_)
  · have hroot := AdjoinRoot.projFactor_mk curve37b3Model.toAffine.f_ne_zero
      curve37b3Model.toAffine.squarefree_f X p
    simp only [AdjoinRoot.mk_X] at hroot
    simp only [unitW37b3, thetaA37b3, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
      map_one, hroot, aeval_X]
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, aeval_X]
    linear_combination (18 * x - 17) * hx

/-! ## 5. Smallest real root `e ∈ [−61/25, −243/100]`: `t₁(e) < 0` and `w₁(e) > 0` -/

theorem f_curve37b3Model_baseChange_real :
    (curve37b3Model.baseChange ℝ).toAffine.f = X ^ 3 + X ^ 2 - 3 * X + C (5 / 4) := by
  rw [Affine.baseChange_f, f_curve37b3Model]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat]
  norm_num

/-- The smallest real root `e` of `x³ + x² − 3x + 5/4` lies in `[−61/25, −243/100]`,
where `1/2 < θ(e) < 1`, so `t₁(e) < 0` and `w₁(e) > 0`. -/
theorem exists_smallest_root_curve37b3Model :
    ∃ e : ℝ, (curve37b3Model.baseChange ℝ).toAffine.f.eval e = 0 ∧
      (∀ x, (curve37b3Model.baseChange ℝ).toAffine.f.eval x = 0 → e ≤ x) ∧
      -61 / 25 ≤ e ∧ e ≤ -243 / 100 := by
  have hP0 := (curve37b3Model.baseChange ℝ).toAffine.monic_f.ne_zero
  have hP := f_curve37b3Model_baseChange_real
  obtain ⟨x₀, hx₀, hx₀P⟩ : ∃ x₀ ∈ Set.Icc (-61 / 25 : ℝ) (-243 / 100),
      (curve37b3Model.baseChange ℝ).toAffine.f.eval x₀ = 0 := by
    have h := intermediate_value_Icc (by norm_num : (-61 / 25 : ℝ) ≤ -243 / 100)
      ((curve37b3Model.baseChange ℝ).toAffine.f.continuous.continuousOn)
    refine h ⟨?_, ?_⟩ <;> simp only [hP, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_C, eval_ofNat] <;> norm_num
  have hmem : x₀ ∈ (curve37b3Model.baseChange ℝ).toAffine.f.roots.toFinset := by
    simpa [Multiset.mem_toFinset, mem_roots hP0] using hx₀P
  set e := (curve37b3Model.baseChange ℝ).toAffine.f.roots.toFinset.min' ⟨x₀, hmem⟩
  have he : (curve37b3Model.baseChange ℝ).toAffine.f.eval e = 0 := by
    have := Finset.min'_mem _ ⟨x₀, hmem⟩
    simpa [Multiset.mem_toFinset, mem_roots hP0] using this
  have hmin : ∀ x, (curve37b3Model.baseChange ℝ).toAffine.f.eval x = 0 → e ≤ x := fun x hx ↦
    Finset.min'_le _ _ (by simpa [Multiset.mem_toFinset, mem_roots hP0] using hx)
  have hle : e ≤ -243 / 100 := le_trans (Finset.min'_le _ _ hmem) hx₀.2
  have hge : -61 / 25 ≤ e := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, e = -61 / 25 - t := ⟨-61 / 25 - e, by ring⟩
    have ht : 0 < t := by linarith
    have hev := he
    rw [hP, ht_eq] at hev
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hev
    have hneg : (-61 / 25 - t) ^ 3 + (-61 / 25 - t) ^ 2 - 3 * (-61 / 25 - t) + 5 / 4 =
        -(t ^ 3 + 158 / 25 * t ^ 2 + 6238 / 625 * t + 199 / 62500) := by ring
    rw [hneg] at hev
    have hpos : 0 < t ^ 3 + 158 / 25 * t ^ 2 + 6238 / 625 * t + 199 / 62500 := by positivity
    linarith
  exact ⟨e, he, hmin, hge, hle⟩

/-! ## 6. Modulo-4 local obstruction at `2` for `w₁ = −1 + 3θ − 2θ²` -/

/-- Modulo 4, a point with class `w₁` forces every coordinate to be even. -/
theorem even_of_point37b3_mod_four : ∀ a b c d : ZMod 4,
    2 * (3 * a ^ 2 - 18 * a * b + 32 * a * c + 16 * b ^ 2 - 84 * b * c + 82 * c ^ 2) + d ^ 2 = 0 →
    (-2 * a ^ 2 + 6 * a * b - 18 * a * c - 9 * b ^ 2 + 32 * b * c - 42 * c ^ 2) + d ^ 2 = 0 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

/-- Modulo 4, "`w₁` is a square" forces every coordinate to be even. -/
theorem even_of_one37b3_mod_four : ∀ a b c d : ZMod 4,
    -a ^ 2 + 8 * a * b - 12 * a * c - 6 * b ^ 2 + 36 * b * c - 32 * c ^ 2 = d ^ 2 →
    3 * a ^ 2 - 18 * a * b + 32 * a * c + 16 * b ^ 2 - 84 * b * c + 82 * c ^ 2 = 0 →
    -2 * a ^ 2 + 6 * a * b - 18 * a * c - 9 * b ^ 2 + 32 * b * c - 42 * c ^ 2 = 0 →
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  decide

section LocalObstruction37b3

variable {L : Type*} [Field L] (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

theorem no_point37b3_of_valuationSubring (U V W D : L) (hD : D ≠ 0)
    (h1 : 2 * (3 * U ^ 2 - 18 * U * V + 32 * U * W + 16 * V ^ 2 - 84 * V * W + 82 * W ^ 2) +
      D ^ 2 = 0)
    (h2 : (-2 * U ^ 2 + 6 * U * V - 18 * U * W - 9 * V ^ 2 + 32 * V * W - 42 * W ^ 2) +
      D ^ 2 = 0) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e1 : 2 * (3 * a ^ 2 - 18 * a * b + 32 * a * c + 16 * b ^ 2 - 84 * b * c + 82 * c ^ 2) +
      d ^ 2 = 0 := by
    apply Subtype.ext; push_cast
    change 2 * (3 * (U * t) ^ 2 - 18 * (U * t) * (V * t) + 32 * (U * t) * (W * t) +
      16 * (V * t) ^ 2 - 84 * (V * t) * (W * t) + 82 * (W * t) ^ 2) + (D * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : (-2 * a ^ 2 + 6 * a * b - 18 * a * c - 9 * b ^ 2 + 32 * b * c - 42 * c ^ 2) +
      d ^ 2 = 0 := by
    apply Subtype.ext; push_cast
    change (-2 * (U * t) ^ 2 + 6 * (U * t) * (V * t) - 18 * (U * t) * (W * t) -
      9 * (V * t) ^ 2 + 32 * (V * t) * (W * t) - 42 * (W * t) ^ 2) + (D * t) ^ 2 = 0
    linear_combination t ^ 2 * h2
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at E1 E2
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_point37b3_mod_four _ _ _ _ E1 E2
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

theorem no_one37b3_of_valuationSubring (U V W D : L) (hD : D ≠ 0)
    (h0 : -U ^ 2 + 8 * U * V - 12 * U * W - 6 * V ^ 2 + 36 * V * W - 32 * W ^ 2 = D ^ 2)
    (h1 : 3 * U ^ 2 - 18 * U * V + 32 * U * W + 16 * V ^ 2 - 84 * V * W + 82 * W ^ 2 = 0)
    (h2 : -2 * U ^ 2 + 6 * U * V - 18 * U * W - 9 * V ^ 2 + 32 * V * W - 42 * W ^ 2 = 0) :
    False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have e0 : -a ^ 2 + 8 * a * b - 12 * a * c - 6 * b ^ 2 + 36 * b * c - 32 * c ^ 2 = d ^ 2 := by
    apply Subtype.ext; push_cast
    change -(U * t) ^ 2 + 8 * (U * t) * (V * t) - 12 * (U * t) * (W * t) -
      6 * (V * t) ^ 2 + 36 * (V * t) * (W * t) - 32 * (W * t) ^ 2 = (D * t) ^ 2
    linear_combination t ^ 2 * h0
  have e1 : 3 * a ^ 2 - 18 * a * b + 32 * a * c + 16 * b ^ 2 - 84 * b * c + 82 * c ^ 2 = 0 := by
    apply Subtype.ext; push_cast
    change 3 * (U * t) ^ 2 - 18 * (U * t) * (V * t) + 32 * (U * t) * (W * t) +
      16 * (V * t) ^ 2 - 84 * (V * t) * (W * t) + 82 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h1
  have e2 : -2 * a ^ 2 + 6 * a * b - 18 * a * c - 9 * b ^ 2 + 32 * b * c - 42 * c ^ 2 = 0 := by
    apply Subtype.ext; push_cast
    change -2 * (U * t) ^ 2 + 6 * (U * t) * (V * t) - 18 * (U * t) * (W * t) -
      9 * (V * t) ^ 2 + 32 * (V * t) * (W * t) - 42 * (W * t) ^ 2 = 0
    linear_combination t ^ 2 * h2
  have E0 := congrArg ρ e0
  have E1 := congrArg ρ e1
  have E2 := congrArg ρ e2
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero] at E0 E1 E2
  obtain ⟨Ha, Hb, Hc, Hd⟩ := even_of_one37b3_mod_four _ _ _ _ E0 E1 E2
  have h21 : (2 : ZMod 4) * 1 ≠ 0 := by decide
  rcases hone with h | h | h | h
  · exact h21 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
  · exact h21 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact Hd)

end LocalObstruction37b3

section Local37b3

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (curve37b3Model.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (curve37b3Model.baseChange L).toAffine.f
set_option quotPrecheck false in
local notation "Θ" => (14 - 14 * 𝐓 - 8 * 𝐓 ^ 2 : 𝐀)

theorem f_curve37b3Model_baseChange :
    (curve37b3Model.baseChange L).toAffine.f =
      X ^ 3 + X ^ 2 - 3 * X + C (algebraMap ℚ L (5 / 4)) := by
  rw [Affine.baseChange_f, f_curve37b3Model]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat]

theorem root_A37b3_baseChange_eq : 4 * 𝐓 ^ 3 + 4 * 𝐓 ^ 2 - 12 * 𝐓 + 5 = 0 := by
  have h : aeval 𝐓 (X ^ 3 + X ^ 2 - 3 * X + C (algebraMap ℚ L (5 / 4)) : L[X]) = 0 := by
    rw [← f_curve37b3Model_baseChange]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at h
  have h5 : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (5 / 4)) = 5 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul,
      show (4 : ℚ) * (5 / 4) = 5 by norm_num, map_ofNat, map_ofNat]
  linear_combination 4 * h - h5

theorem theta_baseChange_cubic : Θ ^ 3 - 4 * Θ + 2 = 0 := by
  linear_combination (-128 * 𝐓 ^ 3 - 544 * 𝐓 ^ 2 - 344 * 𝐓 + 538) * root_A37b3_baseChange_eq L

theorem theta_baseChange_sq : Θ ^ 2 = -4 + 8 * 𝐓 + 4 * 𝐓 ^ 2 := by
  linear_combination (16 * 𝐓 + 40) * root_A37b3_baseChange_eq L

theorem two_mul_T_eq_theta : 2 * 𝐓 = -6 + Θ + 2 * Θ ^ 2 := by
  linear_combination -2 * theta_baseChange_sq L

theorem two_mul_T_sq_eq_theta : (2 * 𝐓) ^ 2 = 28 - 4 * Θ - 7 * Θ ^ 2 := by
  have h1 := two_mul_T_eq_theta L
  have h2 := theta_baseChange_cubic L
  linear_combination (2 * 𝐓 + (-6 + Θ + 2 * Θ ^ 2)) * h1 + (4 * Θ + 4) * h2

theorem exists_theta_coords (s : 𝐀) :
    ∃ U V W : L, 4 * s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * Θ + algebraMap L 𝐀 W * Θ ^ 2 := by
  obtain ⟨u, v, w, hs⟩ := exists_coords_cubic (monic_f _) (natDegree_f _) s
  refine ⟨u - 6 * v + 28 * w, v - 4 * w, 2 * v - 7 * w, ?_⟩
  rw [hs, two_mul_T_sq_eq_theta L, two_mul_T_eq_theta L]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  ring

theorem theta_coords_eq_zero (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * Θ + algebraMap L 𝐀 c2 * Θ ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have h' : algebraMap L 𝐀 (c0 + 14 * c1 - 4 * c2) +
      algebraMap L 𝐀 (-7 * c1 + 4 * c2) * (2 * 𝐓) +
      algebraMap L 𝐀 (-2 * c1 + c2) * (2 * 𝐓) ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
    linear_combination h - algebraMap L 𝐀 c2 * theta_baseChange_sq L
  obtain ⟨e0, e1, e2⟩ := coords_eq_zero_cubic (natDegree_f _) _ _ _ h'
  exact ⟨by linear_combination e0 - 6 * e1 + 28 * e2,
    by linear_combination e1 - 4 * e2,
    by linear_combination 2 * e1 - 7 * e2⟩

theorem w1_mul_sq_coords_baseChange (U V W : L) (s : 𝐀)
    (hs : 4 * s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * Θ + algebraMap L 𝐀 W * Θ ^ 2) :
    16 * ((-1 + 3 * Θ - 2 * Θ ^ 2) * s ^ 2) =
      algebraMap L 𝐀 (-U ^ 2 + 8 * U * V - 12 * U * W - 6 * V ^ 2 + 36 * V * W - 32 * W ^ 2) +
      algebraMap L 𝐀 (3 * U ^ 2 - 18 * U * V + 32 * U * W + 16 * V ^ 2 - 84 * V * W + 82 * W ^ 2) * Θ +
      algebraMap L 𝐀 (-2 * U ^ 2 + 6 * U * V - 18 * U * W - 9 * V ^ 2 + 32 * V * W - 42 * W ^ 2) * Θ ^ 2 := by
  have h16 : 16 * ((-1 + 3 * Θ - 2 * Θ ^ 2) * s ^ 2) = (-1 + 3 * Θ - 2 * Θ ^ 2) * (4 * s) ^ 2 := by
    ring
  rw [h16, hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  linear_combination (-4 * u * v - 4 * u * w * Θ + 6 * u * w - 2 * v ^ 2 * Θ + 3 * v ^ 2 -
    4 * v * w * Θ ^ 2 + 6 * v * w * Θ - 18 * v * w - 2 * w ^ 2 * Θ ^ 3 + 3 * w ^ 2 * Θ ^ 2 -
    9 * w ^ 2 * Θ + 16 * w ^ 2) * theta_baseChange_cubic L

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 4)

include ρ

theorem w1_mul_sq_ne_point_baseChange (s : 𝐀) (x : L) :
    (-1 + 3 * Θ - 2 * Θ ^ 2) * s ^ 2 ≠ algebraMap L 𝐀 x - 𝐓 := by
  intro h
  have : CharZero L := algebraRat.charZero L
  obtain ⟨U, V, W, hs⟩ := exists_theta_coords L s
  have hk := w1_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (-U ^ 2 + 8 * U * V - 12 * U * W - 6 * V ^ 2 + 36 * V * W -
        32 * W ^ 2 - 16 * x - 48) +
      algebraMap L 𝐀 (3 * U ^ 2 - 18 * U * V + 32 * U * W + 16 * V ^ 2 - 84 * V * W +
        82 * W ^ 2 + 8) * Θ +
      algebraMap L 𝐀 (-2 * U ^ 2 + 6 * U * V - 18 * U * W - 9 * V ^ 2 + 32 * V * W -
        42 * W ^ 2 + 16) * Θ ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk - 8 * two_mul_T_eq_theta L
  obtain ⟨-, h1, h2⟩ := theta_coords_eq_zero L _ _ _ hz
  exact no_point37b3_of_valuationSubring O ρ (U / 4) (V / 4) (W / 4) 1 one_ne_zero
    (by linear_combination (1 / 8) * h1) (by linear_combination (1 / 16) * h2)

theorem w1_mul_sq_ne_one_baseChange (s : 𝐀) : (-1 + 3 * Θ - 2 * Θ ^ 2) * s ^ 2 ≠ 1 := by
  intro h
  have : CharZero L := algebraRat.charZero L
  obtain ⟨U, V, W, hs⟩ := exists_theta_coords L s
  have hk := w1_mul_sq_coords_baseChange L U V W s hs
  rw [h] at hk
  have hz : algebraMap L 𝐀 (-U ^ 2 + 8 * U * V - 12 * U * W - 6 * V ^ 2 + 36 * V * W -
        32 * W ^ 2 - 16) +
      algebraMap L 𝐀 (3 * U ^ 2 - 18 * U * V + 32 * U * W + 16 * V ^ 2 - 84 * V * W +
        82 * W ^ 2) * Θ +
      algebraMap L 𝐀 (-2 * U ^ 2 + 6 * U * V - 18 * U * W - 9 * V ^ 2 + 32 * V * W -
        42 * W ^ 2) * Θ ^ 2 = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := theta_coords_eq_zero L _ _ _ hz
  exact no_one37b3_of_valuationSubring O ρ (U / 4) (V / 4) (W / 4) 1 one_ne_zero
    (by linear_combination (1 / 16) * h0) (by linear_combination (1 / 16) * h1)
    (by linear_combination (1 / 16) * h2)

theorem eval_f37b3_baseChange_ne_zero (x : L) :
    (curve37b3Model.baseChange L).toAffine.f.eval x ≠ 0 := by
  have : CharZero L := algebraRat.charZero L
  rw [f_curve37b3Model_baseChange]
  intro hx
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hx
  have h5 : (4 : L) * algebraMap ℚ L (5 / 4) = 5 := by
    rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul]
    norm_num
  have hR : 4 * x ^ 3 + 4 * x ^ 2 - 12 * x + 5 = 0 := by linear_combination 4 * hx - h5
  refine cubic148_ne_zero_of_valuationSubring O ρ two_ne_zero (14 - 14 * x - 8 * x ^ 2) ?_
  linear_combination (-128 * x ^ 3 - 544 * x ^ 2 - 344 * x + 538) * hR

open scoped Classical in
/-- **The class of `w₁ = −1 + 3θ − 2θ²` fails the local condition at `L`.** -/
theorem unitW37b3_notMem_localCondition :
    ((unitW37b3 : curve37b3Model.toAffine.Aˣ) : curve37b3Model.toAffine.M) ∉
      curve37b3Model.toAffine.localCondition L := by
  rw [mem_localCondition_iff, localRes_mk]
  have hroot : curve37b3Model.toAffine.mapA L (AdjoinRoot.root curve37b3Model.toAffine.f) = 𝐓 := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  have hval : ((Units.map (curve37b3Model.toAffine.mapA L).toMonoidHom unitW37b3 : 𝐀ˣ) : 𝐀) =
      -1 + 3 * Θ - 2 * Θ ^ 2 := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, unitW37b3,
      thetaA37b3, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, hroot]
  set uL : 𝐀ˣ := Units.map (curve37b3Model.toAffine.mapA L).toMonoidHom unitW37b3
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (curve37b3Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (curve37b3Model.baseChange L).toAffine.M) := by
    rw [← μ_apply]; exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (curve37b3Model.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : (uL : 𝐀) * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    rw [hval] at key
    exact w1_mul_sq_ne_one_baseChange O ρ _ key
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f37b3_baseChange_ne_zero O ρ x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : uL =
        (isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f37b3_baseChange_ne_zero O ρ x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f37b3_baseChange_ne_zero O ρ x)).unit)⁻¹ * uL :=
        hz
      rw [hz', mul_inv_cancel_left]
    have hv := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
    refine w1_mul_sq_ne_point_baseChange O ρ ((z⁻¹ : 𝐀ˣ) : 𝐀) x ?_
    rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

end Local37b3

/-! ## 7. `#Sel₂(37b3/ℚ) ≤ 1`, `rank 37b3(ℚ) = 0`, and `Ш(37b3)[2] = ⊥` -/

open scoped Classical in
/-- **`#Sel₂(curve37b3Model/ℚ) ≤ 1`** (at `ℝ`). -/
theorem card_selmerGroup₂_curve37b3Model_le_one :
    Nat.card (curve37b3Model.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ)) ≤ 1 := by
  obtain ⟨e, he, hmin, hge, hle⟩ := exists_smallest_root_curve37b3Model
  have hA := card_selmerGroupA_empty_curve37b3Model
  have : Finite (curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  have hrootR : curve37b3Model.toAffine.mapA ℝ (AdjoinRoot.root curve37b3Model.toAffine.f) =
      AdjoinRoot.root (curve37b3Model.baseChange ℝ).toAffine.f := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  -- Bounds on `θ(e) = 14 − 14e − 8e²` for `e ∈ [−61/25, −243/100]`: `1/2 < θ(e) < 1`.
  have hθ_lo : (1 / 2 : ℝ) < 14 - 14 * e - 8 * e ^ 2 := by nlinarith
  have hθ_hi : 14 - 14 * e - 8 * e ^ 2 < 1 := by nlinarith
  let φ := (curve37b3Model.toAffine.normM.prod
      (((curve37b3Model.baseChange ℝ).toAffine.evalM he).comp
        (curve37b3Model.toAffine.localRes ℝ))).domRestrict
      (curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  let n : curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve37b3Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  let t : curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := ⟨_, unitT37b3_mem_selmerGroupA⟩
  have hn1 : (φ n).1 ≠ 1 := by
    change curve37b3Model.toAffine.normM (QuotientGroup.mk (-1 : curve37b3Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have ht1 : (φ t).1 = 1 := by
    change curve37b3Model.toAffine.normM (unitT37b3 : curve37b3Model.toAffine.M) = 1
    rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨1, by simpa using norm_unitT37b3.symm⟩
  have ht2 : (φ t).2 ≠ 1 := by
    change (curve37b3Model.baseChange ℝ).toAffine.evalM he
      (curve37b3Model.toAffine.localRes ℝ (unitT37b3 : curve37b3Model.toAffine.M)) ≠ 1
    rw [localRes_mk, Ne, evalM_mk_eq_one_iff_real]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, unitT37b3,
      thetaA37b3, map_sub, map_mul, map_pow, map_ofNat, map_one, hrootR, evalA_root]
    linarith
  have hrange : 4 ≤ Nat.card
      (MonoidHom.range (G := curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := ClassPair37) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := ClassPair37) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := ClassPair37) φ)
    have h₁ : (1 : _ × _) ≠ φ n := fun h ↦ hn1 (by rw [← h]; rfl)
    have h₂ : (1 : _ × _) ≠ φ t := fun h ↦ ht2 (by rw [← h]; rfl)
    have h₃ : (1 : _ × _) ≠ φ n * φ t := fun h ↦ hn1 (by
      have h' := congrArg Prod.fst h
      rw [Prod.fst_one, Prod.fst_mul, ht1, mul_one] at h'
      exact h'.symm)
    have h₄ : φ n ≠ φ t := fun h ↦ hn1 (by rw [h]; exact ht1)
    have h₅ : φ n ≠ φ n * φ t := fun h ↦ ht2 (by
      have h' := congrArg Prod.snd h
      rw [Prod.snd_mul] at h'
      have h'' : (φ n).2⁻¹ * (φ n).2 = (φ n).2⁻¹ * ((φ n).2 * (φ t).2) := by rw [← h']
      rw [inv_mul_cancel_left, inv_mul_cancel] at h''
      exact h''.symm)
    have h₆ : φ t ≠ φ n * φ t := fun h ↦ hn1 (by
      have h' := congrArg Prod.fst h
      rw [Prod.fst_mul, ht1, mul_one] at h'
      exact h'.symm)
    let s : Finset (_ × _) := {1, φ n, φ t, φ n * φ t}
    have hs : s.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h₁, h₂, h₃]),
        Finset.card_insert_of_notMem (by simp [h₄, h₅]), Finset.card_pair h₆]
    have hsub : (s : Set ClassPair37) ⊆
        (MonoidHom.range (G := curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := ClassPair37) φ :
          Set ClassPair37) := by
      intro x hx
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact ⟨n, rfl⟩
      · exact ⟨t, rfl⟩
      · exact Subgroup.mul_mem _ ⟨n, rfl⟩ ⟨t, rfl⟩
    have h := Set.ncard_le_ncard hsub (Set.finite_coe_iff.mp hfin)
    rw [Set.ncard_coe_finset, hs] at h
    rwa [← Nat.card_coe_set_eq] at h
  have hmul := Subgroup.card_ker_mul_card_range
    (G := curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := ClassPair37) φ
  rw [hA] at hmul
  have hker_le : Nat.card φ.ker ≤ 2 := by nlinarith
  -- Transfer to the ambient subgroup `H = A(∅, 2) ⊓ ker normM ⊓ ker (evalM e)` of `M`.
  let H : Subgroup curve37b3Model.toAffine.M :=
    curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ ⊓
      curve37b3Model.toAffine.normM.ker ⊓
      (((curve37b3Model.baseChange ℝ).toAffine.evalM he).comp
        (curve37b3Model.toAffine.localRes ℝ)).ker
  have hHA : H ≤ curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := le_trans inf_le_left inf_le_left
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHA)
  have hH_le : Nat.card H ≤ 2 := by
    refine le_trans (Nat.card_le_card_of_injective
      (fun m : H ↦ (⟨⟨m.1, hHA m.2⟩, by
        rw [MonoidHom.mem_ker]
        exact Prod.ext (MonoidHom.mem_ker.mp m.2.1.2) (MonoidHom.mem_ker.mp m.2.2)⟩ : φ.ker))
      fun a b h ↦ Subtype.ext (congrArg (fun x : φ.ker ↦
        ((x : curve37b3Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve37b3Model.toAffine.M)) h))
      hker_le
  have hSH : curve37b3Model.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) ≤ H := fun m hm ↦ by
    have hm' := (curve37b3Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) (fun _ : Unit ↦ ℝ)).mp hm
    have hR := (mem_localCondition_real_iff curve37b3Model.toAffine he hmin _).mp (hm'.2.2 ())
    exact ⟨⟨selmerGroup₂_curve37b3Model_le_selmerGroupA_empty _ hm,
      MonoidHom.mem_ker.mpr hm'.1⟩, MonoidHom.mem_ker.mpr hR.2⟩
  have hwH : ((unitW37b3 : curve37b3Model.toAffine.Aˣ) : curve37b3Model.toAffine.M) ∈ H := by
    refine ⟨⟨unitW37b3_mem_selmerGroupA, MonoidHom.mem_ker.mpr ?_⟩, MonoidHom.mem_ker.mpr ?_⟩
    · rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
      exact ⟨1, by simpa using norm_unitW37b3.symm⟩
    · change (curve37b3Model.baseChange ℝ).toAffine.evalM he
        (curve37b3Model.toAffine.localRes ℝ (unitW37b3 : curve37b3Model.toAffine.M)) = 1
      rw [localRes_mk, evalM_mk_eq_one_iff_real]
      simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, unitW37b3,
        thetaA37b3, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_one, hrootR,
        evalA_root]
      have hfac : -1 + 3 * (14 - 14 * e - 8 * e ^ 2) - 2 * (14 - 14 * e - 8 * e ^ 2) ^ 2 =
          (2 * (14 - 14 * e - 8 * e ^ 2) - 1) * (1 - (14 - 14 * e - 8 * e ^ 2)) := by ring
      rw [hfac]
      exact mul_pos (by linarith) (by linarith)
  have hwS : ((unitW37b3 : curve37b3Model.toAffine.Aˣ) : curve37b3Model.toAffine.M) ∉
      curve37b3Model.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) := fun h ↦
    @unitW37b3_notMem_localCondition _ _
      (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo)
      (placeTwo.adicCompletionIntegers ℚ) reductionModFour
      (((curve37b3Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) _).mp h).2.1 placeTwo)
  have hcut := two_mul_card_le_of_notMem hSH hwH hwS
  omega

/-- `curve37b3Model(ℚ)[2] = ⊥`: any 2-torsion point has `y = 0` and gives a rational root of
the irreducible cubic `f`. -/
theorem card_ker_nsmul_two_curve37b3Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve37b3Model.toAffine.Point) 2).ker = 1 := by
  have hbot : (nsmulAddMonoidHom (α := curve37b3Model.toAffine.Point) 2).ker = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · exfalso
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul,
        add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at hP
      have hy0 : y = 0 := by
        have hneg : curve37b3Model.toAffine.negY x y = -y := by
          simp [Affine.negY]
        rw [hneg] at hP
        linarith [hP.2]
      have heq := (Affine.equation_iff x y).mp h.1
      rw [hy0] at heq
      have hroot : IsRoot curve37b3Model.toAffine.f x := by
        rw [IsRoot, f_curve37b3Model]
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
        change 0 ^ 2 + 0 * x * 0 + 0 * 0 = x ^ 3 + 1 * x ^ 2 + (-3) * x + 5 / 4 at heq
        linarith
      have h1 := natDegree_eq_of_degree_eq_some
        (degree_eq_one_of_irreducible_of_root irreducible_f_curve37b3Model hroot)
      have h3 : curve37b3Model.toAffine.f.natDegree = 3 := natDegree_f _
      rw [h3] at h1
      exact absurd h1 (by norm_num)
  rw [hbot, AddSubgroup.card_bot]

/-- **`rank(curve37b3Model(ℚ)) = 0`**. -/
theorem finrank_point_curve37b3Model [inst : DecidableEq ℚ] :
    finrank ℤ curve37b3Model.toAffine.Point = 0 := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve37b3Model.toAffine.pow_rank_le_card_selmerGroup₂ (fun _ : Unit ↦ ℝ)
  rw [@card_ker_nsmul_two_curve37b3Model (fun a b ↦ Classical.propDecidable (a = b)), mul_one] at h
  have hle := h.trans card_selmerGroup₂_curve37b3Model_le_one
  have aux : ∀ r : ℕ, 2 ^ r ≤ 1 → r = 0 := fun r hr ↦ by
    cases r with
    | zero => rfl
    | succ k =>
      have h2 : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
      omega
  exact aux _ hle

/-- **`Ш(curve37b3Model)[2] = ⊥`**. -/
theorem sha_torsionBy_two_curve37b3Model :
    AddSubgroup.torsionBy curve37b3Model.sha 2 = ⊥ := by
  let _ : Algebra (ShaTwo.InfCompletion Rat.infinitePlace) ℝ :=
    (InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace).toAlgebra
  have : IsScalarTower ℚ (ShaTwo.InfCompletion Rat.infinitePlace) ℝ :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  refine ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  refine (ShaTwo.card_selmerGroup₂_le_of_tower _ (isUnit_iff_ne_zero.2 (by norm_num))
    (G := fun _ : Unit ↦ ℝ) (fun _ ↦ Rat.infinitePlace)).trans ?_
  rw [finrank_point_curve37b3Model, card_ker_nsmul_two_curve37b3Model]
  exact card_selmerGroup₂_curve37b3Model_le_one

/-- **`rank(37b3(ℚ)) = 0`**. -/
theorem finrank_point_E37b3Q : Module.finrank ℤ W37b3.Point = 0 := by
  have heq : curve37b3Model.toAffine.Point ≃+ W37b3.Point := by
    rw [← variableChange37b3_smul]
    exact Point.addEquivVariableChange E37b3Q variableChange37b3
  rw [← (heq.toIntLinearEquiv).finrank_eq]
  exact finrank_point_curve37b3Model

/-- **`Ш(37b3)[2] = ⊥`**. -/
theorem sha_torsionBy_two_E37b3Q : AddSubgroup.torsionBy E37b3Q.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange37b3
    variableChange37b3_smul 2 sha_torsionBy_two_curve37b3Model

/-! ## 8. Vélu's 3-isogeny `37b3 → 37b1` and transfer of `rank = 0`, `Ш[2] = ⊥` -/

section Velu37b3

private theorem equation_W37b3_iff (x y : ℚ) :
    (W37b3⁄ℚ).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 + x ^ 2 - 3 * x + 1 := by
  show (curve37b3.map (algebraMap ℤ ℚ)).toAffine.Equation x y ↔ _
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

private theorem nonsingular_W37b3 {x y : ℚ} (h : y ^ 2 + y = x ^ 3 + x ^ 2 - 3 * x + 1) :
    (W37b3⁄ℚ).toAffine.Nonsingular x y :=
  Affine.equation_iff_nonsingular.1 ((equation_W37b3_iff x y).2 h)

private theorem negY_W37b3 (x y : ℚ) : (W37b3⁄ℚ).toAffine.negY x y = -y - 1 := by
  show (curve37b3.map (algebraMap ℤ ℚ)).toAffine.negY x y = _
  simp [Affine.negY]

/-- `P = (1, 0)`, a point of order `3` on `37b3`. -/
def P37b3 : (W37b3⁄ℚ).toAffine.Point := .some 1 0 (nonsingular_W37b3 (by norm_num))

/-- `P' = (1, −1) = −P`. -/
def P37b3' : (W37b3⁄ℚ).toAffine.Point := .some 1 (-1) (nonsingular_W37b3 (by norm_num))

theorem neg_P37b3 : -P37b3 = P37b3' := by
  rw [P37b3, P37b3', Point.neg_some]
  congr 1
  rw [negY_W37b3]; norm_num

theorem P37b3_add_P37b3 : P37b3 + P37b3 = P37b3' := by
  have hy : (0 : ℚ) ≠ (W37b3⁄ℚ).toAffine.negY 1 0 := by rw [negY_W37b3]; norm_num
  rw [P37b3, P37b3', Point.add_self_of_Y_ne hy, Point.some.injEq]
  show (curve37b3.map (algebraMap ℤ ℚ)).toAffine.addX 1 1
      ((curve37b3.map (algebraMap ℤ ℚ)).toAffine.slope 1 1 0 0) = 1 ∧
    (curve37b3.map (algebraMap ℤ ℚ)).toAffine.addY 1 1 0
      ((curve37b3.map (algebraMap ℤ ℚ)).toAffine.slope 1 1 0 0) = -1
  constructor <;> norm_num [Affine.addX, Affine.addY, Affine.negAddY, Affine.slope, Affine.negY]

theorem two_nsmul_P37b3 : 2 • P37b3 = P37b3' := by rw [two_nsmul, P37b3_add_P37b3]

theorem three_nsmul_P37b3 : 3 • P37b3 = 0 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul_P37b3, one_nsmul, ← neg_P37b3,
    neg_add_cancel]

private theorem zsmul_P37b3_eq_emod (k : ℤ) : k • P37b3 = (k % 3) • P37b3 := by
  conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
  rw [add_zsmul, mul_comm, mul_zsmul,
    show ((3 : ℤ) • P37b3) = 0 by exact_mod_cast three_nsmul_P37b3, zsmul_zero, add_zero]

/-- **The kernel `Φ37b3 = ⟨(1, 0)⟩ = {O, (1, 0), (1, −1)}`** of Vélu's 3-isogeny `37b3 → 37b1`. -/
def Φ37b3 : AddSubgroup (W37b3⁄ℚ).toAffine.Point := AddSubgroup.zmultiples P37b3

theorem mem_Φ37b3 {P : (W37b3⁄ℚ).toAffine.Point} :
    P ∈ Φ37b3 ↔ P = 0 ∨ P = P37b3 ∨ P = P37b3' := by
  constructor
  · rintro ⟨k, rfl⟩
    have h0 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
    simp only [zsmul_P37b3_eq_emod k]
    interval_cases (k % 3)
    · simp
    · simp
    · right; right; exact_mod_cast two_nsmul_P37b3
  · rintro (rfl | rfl | rfl)
    · exact zero_mem _
    · exact AddSubgroup.mem_zmultiples P37b3
    · exact ⟨2, by exact_mod_cast two_nsmul_P37b3⟩

theorem coe_Φ37b3 : (Φ37b3 : Set (W37b3⁄ℚ).toAffine.Point) = {0, P37b3, P37b3'} := by
  ext P
  simp only [SetLike.mem_coe, mem_Φ37b3, Set.mem_insert_iff, Set.mem_singleton_iff]

instance : Finite Φ37b3 := Set.finite_coe_iff.2 (coe_Φ37b3 ▸ Set.toFinite _)

attribute [local instance] Fintype.ofFinite

theorem P37b3_ne_zero : P37b3 ≠ 0 := Point.some_ne_zero _
theorem P37b3'_ne_zero : P37b3' ≠ 0 := Point.some_ne_zero _

open Classical in
theorem sum_Φ37b3 {M : Type*} [AddCommMonoid M] (f : (W37b3⁄ℚ).toAffine.Point → M) :
    ∑ Q : Φ37b3, f Q = f 0 + f P37b3 + f P37b3' := by
  rw [← Finset.sum_subtype ({0, P37b3, P37b3'} : Finset _) (fun x ↦ by simp [mem_Φ37b3])]
  rw [Finset.sum_insert (by simp [P37b3_ne_zero.symm, P37b3'_ne_zero.symm]),
    Finset.sum_insert (by simp [P37b3, P37b3']), Finset.sum_singleton]
  simp only [add_assoc]

local notation "𝐱" => W37b3.genericX
local notation "𝐲" => W37b3.genericY
local notation "𝐃" => KaehlerDifferential.D ℚ W37b3.FunctionField

private theorem W37b3_a₁ : W37b3.a₁ = 0 := rfl
private theorem W37b3_a₂ : W37b3.a₂ = 1 := rfl
private theorem W37b3_a₃ : W37b3.a₃ = 1 := rfl
private theorem W37b3_a₄ : W37b3.a₄ = -3 := rfl
private theorem W37b3_a₆ : W37b3.a₆ = 1 := rfl

private theorem W37b3_FF_a₁ : (W37b3.baseChange W37b3.FunctionField).a₁ = 0 := by
  change algebraMap ℚ W37b3.FunctionField W37b3.a₁ = 0; rw [W37b3_a₁, map_zero]
private theorem W37b3_FF_a₂ : (W37b3.baseChange W37b3.FunctionField).a₂ = 1 := by
  change algebraMap ℚ W37b3.FunctionField W37b3.a₂ = 1; rw [W37b3_a₂, map_one]
private theorem W37b3_FF_a₃ : (W37b3.baseChange W37b3.FunctionField).a₃ = 1 := by
  change algebraMap ℚ W37b3.FunctionField W37b3.a₃ = 1; rw [W37b3_a₃, map_one]
private theorem W37b3_FF_a₄ : (W37b3.baseChange W37b3.FunctionField).a₄ = -3 := by
  change algebraMap ℚ W37b3.FunctionField W37b3.a₄ = -3; rw [W37b3_a₄]; simp
private theorem W37b3_FF_a₆ : (W37b3.baseChange W37b3.FunctionField).a₆ = 1 := by
  change algebraMap ℚ W37b3.FunctionField W37b3.a₆ = 1; rw [W37b3_a₆, map_one]

private theorem generic_eq_W37b3 : 𝐲 ^ 2 + 𝐲 = 𝐱 ^ 3 + 𝐱 ^ 2 - 3 * 𝐱 + 1 := by
  have h := W37b3.equation_genericX_genericY
  rw [Affine.equation_iff] at h
  simp only [W37b3_FF_a₁, W37b3_FF_a₂, W37b3_FF_a₃, W37b3_FF_a₄, W37b3_FF_a₆] at h
  linear_combination h

private theorem genericX_W37b3_sub_one_ne_zero : 𝐱 - 1 ≠ 0 := by
  simpa using sub_ne_zero.2 (genericX_ne_algebraMap W37b3 1)

def velD37b3 : W37b3.FunctionField := 𝐱 - 1
def velNX37b3 : W37b3.FunctionField := 𝐱 ^ 3 - 2 * 𝐱 ^ 2 + 5 * 𝐱 - 3
def velNY37b3 : W37b3.FunctionField := 𝐲 * (𝐱 ^ 3 - 3 * 𝐱 ^ 2 - 𝐱 + 1) - 2 * 𝐱 + 1
def veluX37b3 : W37b3.FunctionField := velNX37b3 / velD37b3 ^ 2
def veluY37b3 : W37b3.FunctionField := velNY37b3 / velD37b3 ^ 3

theorem veluX_Φ37b3 : veluX W37b3 Φ37b3 = veluX37b3 := by
  rw [veluX, sum_Φ37b3 (fun Q ↦ translation W37b3 Q 𝐱 -
    algebraMap ℚ W37b3.FunctionField (Point.xCoord Q))]
  rw [P37b3, P37b3', translation_apply_genericX_some, translation_apply_genericX_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W37b3 1),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W37b3 1)]
  have h0 := genericX_W37b3_sub_one_ne_zero
  have hE := generic_eq_W37b3
  simp only [translation_zero, AlgEquiv.one_apply, Point.xCoord_zero, Point.xCoord_some,
    map_zero, map_one, sub_zero, Affine.addX, W37b3_FF_a₁, W37b3_FF_a₂, map_neg]
  rw [veluX37b3, velNX37b3, velD37b3]
  field_simp
  linear_combination 2 * hE

theorem veluY_Φ37b3 : veluY W37b3 Φ37b3 = veluY37b3 := by
  rw [veluY, sum_Φ37b3 (fun Q ↦ translation W37b3 Q 𝐲 -
    algebraMap ℚ W37b3.FunctionField (Point.yCoord Q))]
  rw [P37b3, P37b3', translation_apply_genericY_some, translation_apply_genericY_some,
    Affine.slope_of_X_ne (genericX_ne_algebraMap W37b3 1),
    Affine.slope_of_X_ne (genericX_ne_algebraMap W37b3 1)]
  have h0 := genericX_W37b3_sub_one_ne_zero
  have hE := generic_eq_W37b3
  simp only [translation_zero, AlgEquiv.one_apply, Point.yCoord_zero, Point.yCoord_some,
    map_zero, map_one, map_neg, sub_zero, Affine.addY, Affine.negAddY, Affine.addX,
    Affine.negY, W37b3_FF_a₁, W37b3_FF_a₂, W37b3_FF_a₃]
  rw [veluY37b3, velNY37b3, velD37b3]
  field_simp
  linear_combination (-2 * 𝐲 - 1) * hE

private theorem velu37b3_cleared :
    velNY37b3 ^ 2 + velNY37b3 * velD37b3 ^ 3 =
      velNX37b3 ^ 3 + velNX37b3 ^ 2 * velD37b3 ^ 2 - 23 * velNX37b3 * velD37b3 ^ 4 -
        50 * velD37b3 ^ 6 := by
  rw [velNX37b3, velNY37b3, velD37b3]
  linear_combination (𝐱 ^ 3 - 3 * 𝐱 ^ 2 - 𝐱 + 1) ^ 2 * generic_eq_W37b3

private theorem equation_veluX37b3_veluY37b3 :
    (E37bQ⁄W37b3.FunctionField).toAffine.Equation veluX37b3 veluY37b3 := by
  rw [Affine.equation_iff]
  simp only [E37bQ, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  have h0 : velD37b3 ≠ 0 := genericX_W37b3_sub_one_ne_zero
  have key := velu37b3_cleared
  have e : veluY37b3 ^ 2 + veluY37b3 - (veluX37b3 ^ 3 + veluX37b3 ^ 2 - 23 * veluX37b3 - 50) =
      (velNY37b3 ^ 2 + velNY37b3 * velD37b3 ^ 3 - (velNX37b3 ^ 3 + velNX37b3 ^ 2 * velD37b3 ^ 2 -
        23 * velNX37b3 * velD37b3 ^ 4 - 50 * velD37b3 ^ 6)) / velD37b3 ^ 6 := by
    rw [veluX37b3, veluY37b3]
    field_simp
  rw [key, sub_self, zero_div] at e
  simp
  linear_combination e

/-- **The quotient curve `37b3 / Φ37b3` is `37b1` on the nose.** -/
theorem veluCurve_Φ37b3 : veluCurve W37b3 Φ37b3 = E37bQ := by
  refine (eq_veluCurve_of_equation W37b3 Φ37b3 ?_).symm
  rw [veluX_Φ37b3, veluY_Φ37b3]
  exact equation_veluX37b3_veluY37b3

theorem one_smul_veluCurve_Φ37b3 :
    (1 : VariableChange ℚ) • (veluCurve W37b3 Φ37b3).toAffine = W37b1 := by
  rw [one_smul, veluCurve_Φ37b3]

/-- **Vélu's 3-isogeny `37b3 → 37b1`** with kernel `{O, (1, 0), (1, −1)}`. -/
def isogeny37b3 : Isogeny W37b3 W37b1 :=
  (Isogeny.variableChangeIsogeny 1 one_smul_veluCurve_Φ37b3).comp (veluIsogeny W37b3 Φ37b3)

/-- **`isogeny37b3` has degree `3`.** -/
theorem degree_isogeny37b3 : isogeny37b3.degree = 3 := by
  rw [isogeny37b3, Isogeny.degree_comp, Isogeny.degree_variableChangeIsogeny, degree_veluIsogeny,
    one_mul, Nat.card_eq_fintype_card, Fintype.card, Finset.card_eq_sum_ones,
    sum_Φ37b3 (fun _ ↦ 1)]

private theorem aeval_genericX_W37b3_ne_zero {P : ℚ[X]} (hP : P ≠ 0) : aeval 𝐱 P ≠ 0 := fun h ↦
  transcendental_genericX W37b3 ⟨P, hP, h⟩

private def veluR37b3 : W37b3.FunctionField :=
  (𝐱 ^ 3 - 3 * 𝐱 ^ 2 - 𝐱 + 1) / velD37b3 ^ 3

private theorem D_veluX37b3 : 𝐃 veluX37b3 = veluR37b3 • 𝐃 𝐱 := by
  have hX : veluX37b3 =
      aeval 𝐱 (X ^ 3 - C 2 * X ^ 2 + C 5 * X - C 3 : ℚ[X]) /
        aeval 𝐱 ((X - C 1) ^ 2 : ℚ[X]) := by
    rw [veluX37b3, velNX37b3, velD37b3]
    simp [map_ofNat]
  rw [hX, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval,
    smul_smul, smul_smul, ← sub_smul, smul_smul, veluR37b3, velD37b3]
  congr 1
  have h0 := genericX_W37b3_sub_one_ne_zero
  have hN : aeval 𝐱 (X ^ 3 - C 2 * X ^ 2 + C 5 * X - C 3 : ℚ[X]) =
      𝐱 ^ 3 - 2 * 𝐱 ^ 2 + 5 * 𝐱 - 3 := by simp [map_ofNat]
  have hN' : aeval 𝐱 (derivative (X ^ 3 - C 2 * X ^ 2 + C 5 * X - C 3 : ℚ[X])) =
      3 * 𝐱 ^ 2 - 4 * 𝐱 + 5 := by
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_C, zero_mul, zero_add, sub_zero, mul_one]
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, aeval_X]
    ring
  have hQ : aeval 𝐱 ((X - C 1) ^ 2 : ℚ[X]) = (𝐱 - 1) ^ 2 := by simp
  have hQ' : aeval 𝐱 (derivative ((X - C 1) ^ 2 : ℚ[X])) = 2 * (𝐱 - 1) := by
    simp only [derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    simp only [map_mul, map_sub, map_pow, map_natCast, aeval_X, map_one]
    ring
  rw [hN, hN', hQ, hQ']
  field_simp
  ring

private theorem veluR37b3_ne_zero : veluR37b3 ≠ 0 := by
  have h0 : velD37b3 ≠ 0 := genericX_W37b3_sub_one_ne_zero
  have hA : 𝐱 ^ 3 - 3 * 𝐱 ^ 2 - 𝐱 + 1 ≠ 0 := by
    have h := aeval_genericX_W37b3_ne_zero (P := X ^ 3 - C 3 * X ^ 2 - X + C 1) (fun h ↦ by
      have := congrArg (Polynomial.eval 0) h
      simp at this)
    simpa [map_ofNat] using h
  rw [veluR37b3]
  exact div_ne_zero hA (pow_ne_zero _ h0)

/-- **`φ^* ω₂ = 1 • ω₁`** for Vélu's 3-isogeny `isogeny37b3 : 37b3 → 37b1`. -/
theorem pullbackDifferential_isogeny37b3 :
    isogeny37b3.pullbackDifferential (invariantDifferential W37b1) =
      (1 : ℚ) • invariantDifferential W37b3 := by
  have hvelu : (veluIsogeny W37b3 Φ37b3).pullbackDifferential
      (invariantDifferential (veluCurve W37b3 Φ37b3).toAffine) = invariantDifferential W37b3 := by
    have ha₁ : (veluCurve W37b3 Φ37b3).a₁ = 0 := by rw [veluCurve_Φ37b3]; simp
    have ha₃ : (veluCurve W37b3 Φ37b3).a₃ = 1 := by rw [veluCurve_Φ37b3]; simp
    rw [invariantDifferential_def, invariantDifferential_def, Isogeny.pullbackDifferential_smul,
      Isogeny.pullbackDifferential_D, map_inv₀, invariantDifferentialDenom_def,
      invariantDifferentialDenom_def]
    simp only [map_add, map_mul, map_ofNat, AlgHom.commutes, fieldPullback_veluIsogeny_genericX,
      fieldPullback_veluIsogeny_genericY, veluX_Φ37b3, veluY_Φ37b3]
    rw [ha₁, ha₃, D_veluX37b3, smul_smul]
    have hWa₁ : (W37b3.a₁ : ℚ) = 0 := by simp [W37b3, E37b3Q, WeierstrassCurve.baseChange]
    have hWa₃ : (W37b3.a₃ : ℚ) = 1 := by simp [W37b3, E37b3Q, WeierstrassCurve.baseChange]
    rw [hWa₁, hWa₃]
    congr 1
    simp only [map_zero, map_one, zero_mul, add_zero]
    have h2Y : 2 * veluY37b3 + 1 = (2 * 𝐲 + 1) * veluR37b3 := by
      have h0 := genericX_W37b3_sub_one_ne_zero
      rw [veluY37b3, velNY37b3, veluR37b3, velD37b3]
      field_simp
      ring
    rw [h2Y, mul_inv, mul_assoc, inv_mul_cancel₀ veluR37b3_ne_zero, mul_one]
  rw [one_smul, isogeny37b3, Isogeny.pullbackDifferential_comp, LinearMap.comp_apply,
    Isogeny.pullbackDifferential_variableChangeIsogeny_invariantDifferential]
  simp only [map_smul, hvelu]
  rw [show ((1 : VariableChange ℚ).u : ℚ) = 1 from rfl, one_smul]

/-- The rational kernel generator `(1, 0)` on `W37b3`. -/
def P37b3₀ : W37b3.Point := (Point.equivBaseChangeSelf W37b3).symm P37b3

theorem P37b3₀_ne_zero : P37b3₀ ≠ 0 := fun h ↦ P37b3_ne_zero (by
  rw [← (Point.equivBaseChangeSelf W37b3).apply_symm_apply P37b3, ← P37b3₀, h, map_zero])

open TauTrack.Szpiro.KernelPoint in
theorem pointMap_isogeny37b3_P37b3₀ : (Hom.ofIsogeny isogeny37b3).pointMap P37b3₀ = 0 := by
  rw [isogeny37b3, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]
  have h : (Hom.ofIsogeny (veluIsogeny W37b3 Φ37b3)).pointMap P37b3₀ = 0 :=
    (pointMap_veluIsogeny_eq_zero_iff W37b3 Φ37b3 P37b3₀).2 (by
      rw [P37b3₀, AddEquiv.apply_symm_apply]
      exact AddSubgroup.mem_zmultiples P37b3)
  rw [h, Hom.pointMap_zero]

end Velu37b3

/-- **`rank(37b1(ℚ)) = 0`**, transferred from `37b3` along `isogeny37b3`. -/
theorem finrank_point_E37bQ : Module.finrank ℤ W37b1.Point = 0 :=
  (finrank_point_eq_of_isogeny isogeny37b3).symm.trans finrank_point_E37b3Q

/-- **`Ш(37b1)[2] = ⊥`**, transferred from `37b3` along the degree-3 isogeny `isogeny37b3`. -/
theorem sha_torsionBy_two_E37bQ : AddSubgroup.torsionBy E37bQ.sha 2 = ⊥ :=
  torsionBy_sha_eq_bot_of_hom (Hom.ofIsogeny isogeny37b3)
    (by rw [Hom.degree_ofIsogeny, degree_isogeny37b3]; norm_num)
    sha_torsionBy_two_E37b3Q

end TauTrack.HeegnerDenom
