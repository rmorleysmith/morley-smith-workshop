/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.ShaTwo37b

/-!
# A 2-descent for `37b3 ⊗ χ₋₁₃₉`: `rank ≤ 3`

`curveD : y² = x³ − 139x² − 57963x − 13428095/4` is the quadratic twist by `D = −139` of
`curve37b3Model : y² = x³ + x² − 3x + 5/4` (`HeegnerDenom.ShaTwo37b`): `f_D(x) = D³ f(x/D)`.
Its discriminant is `Δ = 37·139⁶`, its conductor `37·139²`, and it is `3`-isogenous to
`RankThree.Neg139.EQ = 37b1 ⊗ χ₋₁₃₉` (the twist of Vélu's isogeny `37b3 → 37b1`).

The 2-division algebra is again the cubic field `Cubic148` (`θ³ − 4θ + 2 = 0`), now with
`θ = 14 − 14T − 8T²` for `T = −R/139`, `R` the root of `f_D`. The descent:

1. `selmerGroup₂_curveD_le_selmerGroupA_139`: every 2-Selmer class is unramified outside the
   primes above `139`. Outside `{2, 139}` the discriminant `37·139⁶/16` has valuation at most `1`
   (TauCeti's `selmerGroup₂_le_selmerGroupA`); at the one prime `(θ)` above `2` the norm condition
   makes the valuation even (`ParityAtTwo`), exactly as for `37b3`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauCeti TauCeti.Isogeny
open TauTrack.S51 TauTrack.S52 TauTrack.HeegnerDenom
open scoped NumberField

noncomputable section

namespace TauTrack.RankLadder.Rung3.Descent139

/-! ## 1. The model -/

/-- **`37b3 ⊗ χ₋₁₃₉`**: `y² = x³ − 139x² − 57963x − 13428095/4`, the twist by `D = −139` of
`curve37b3Model`, `a₂ = D`, `a₄ = −3D²`, `a₆ = 5D³/4`. -/
abbrev curveD : WeierstrassCurve ℚ := ⟨0, -139, 0, -57963, -13428095 / 4⟩

instance : curveD.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curveD : curveD.Δ = 37 * 139 ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curveD.IsElliptic := by
  rw [isElliptic_iff, Δ_curveD]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem f_curveD :
    curveD.toAffine.f = X ^ 3 - 139 * X ^ 2 - 57963 * X + C (-13428095 / 4) := by
  simp only [Affine.f, map_neg, neg_mul, map_ofNat]
  ring

theorem discr_f_curveD : curveD.toAffine.f.discr = 37 * 139 ^ 6 / 16 := by
  rw [f_curveD, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C, coeff_ofNat_mul]

/-! ## 2. The 2-division field is `Cubic148` -/

/-- The polynomial identity behind the field: `g(14 − 14T − 8T²)` is a multiple of
`4T³ + 4T² − 12T + 5`, for `g = X³ − 4X + 2`. -/
theorem cubic148_of_root {R : Type*} [CommRing R] {T : R}
    (hT : 4 * T ^ 3 + 4 * T ^ 2 - 12 * T + 5 = 0) :
    (14 - 14 * T - 8 * T ^ 2) ^ 3 - 4 * (14 - 14 * T - 8 * T ^ 2) + 2 = 0 := by
  linear_combination (-128 * T ^ 3 - 544 * T ^ 2 - 344 * T + 538) * hT

/-- From a root `R` of `4 f_D` to the root `T = cR` of `4 f`, where `139 c = −1`. -/
theorem root_T_of_root {R : Type*} [CommRing R] {r c : R}
    (hr : 4 * r ^ 3 - 556 * r ^ 2 - 231852 * r - 13428095 = 0) (hc : 139 * c + 1 = 0) :
    4 * (c * r) ^ 3 + 4 * (c * r) ^ 2 - 12 * (c * r) + 5 = 0 := by
  linear_combination c ^ 3 * hr +
    (4 * c ^ 2 * r ^ 2 + 12 * c * r * (139 * c - 1) + 5 * (1 - 139 * c + 19321 * c ^ 2)) * hc

/-- `f_D` is irreducible over `ℚ`: a root `x` gives the root `θ(−x/139)` of `X³ − 4X + 2`. -/
theorem irreducible_f_curveD : Irreducible curveD.toAffine.f := by
  rw [f_curveD]
  have hd : (X ^ 3 - 139 * X ^ 2 - 57963 * X + C (-13428095 / 4) : ℚ[X]).natDegree = 3 := by
    compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx ↦ ?_
  have hr : 4 * x ^ 3 - 556 * x ^ 2 - 231852 * x - 13428095 = 0 := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_ofNat] at hx
    linear_combination 4 * hx
  have hT := root_T_of_root hr (c := -1 / 139) (by norm_num)
  have hroot : IsRoot (X ^ 3 - 4 * X + 2 : ℚ[X])
      (14 - 14 * (-1 / 139 * x) - 8 * (-1 / 139 * x) ^ 2) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat]
    exact cubic148_of_root hT
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic148_rat hroot)
  have h3 : (X ^ 3 - 4 * X + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

noncomputable instance : Unique curveD.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curveD, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curveD p.dvd

theorem coe_factor_curveD (p : curveD.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 - 139 * X ^ 2 - 57963 * X + C (-13428095 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_curveD

instance (p : curveD.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

/-- The root `R` of `f_D` in any `ℚ`-algebra quotient of `ℚ[X]` by `f_D`. -/
theorem root_eq_of_aeval {A : Type*} [CommRing A] [Algebra ℚ A] {r : A}
    (h : aeval r (X ^ 3 - 139 * X ^ 2 - 57963 * X + C (-13428095 / 4) : ℚ[X]) = 0) :
    4 * r ^ 3 - 556 * r ^ 2 - 231852 * r - 13428095 = 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at h
  have h5 : (4 : A) * algebraMap ℚ A (-13428095 / 4) = -13428095 := by
    rw [← map_ofNat (algebraMap ℚ A) 4, ← map_mul,
      show (4 : ℚ) * (-13428095 / 4) = -13428095 by norm_num, map_neg, map_ofNat]
  linear_combination 4 * h - h5

/-- `139 c + 1 = 0` for `c = −1/139`. -/
theorem hc139 (A : Type*) [CommRing A] [Algebra ℚ A] :
    139 * algebraMap ℚ A (-1 / 139) + 1 = 0 := by
  rw [← map_ofNat (algebraMap ℚ A) 139, ← map_mul, ← map_one (algebraMap ℚ A), ← map_add]
  norm_num

theorem root_factor_curveD_eq (p : curveD.toAffine.f.Factors) :
    4 * AdjoinRoot.root (p : ℚ[X]) ^ 3 - 556 * AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      231852 * AdjoinRoot.root (p : ℚ[X]) - 13428095 = 0 := by
  refine root_eq_of_aeval ?_
  rw [← coe_factor_curveD p]
  exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self

/-- **The `Cubic148` generator `θ = 14 − 14T − 8T²`, `T = −R/139`**, in the field factor of
`curveD`. -/
theorem exists_generator_curveD (p : curveD.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - 4 * X + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) =
        14 - 14 * (algebraMap ℚ _ (-1 / 139) * AdjoinRoot.root (p : ℚ[X])) -
          8 * (algebraMap ℚ _ (-1 / 139) * AdjoinRoot.root (p : ℚ[X])) ^ 2 := by
  set r := AdjoinRoot.root (p : ℚ[X])
  set c := algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-1 / 139)
  have hc : 139 * c + 1 = 0 := hc139 (AdjoinRoot (p : ℚ[X]))
  set T := c * r with hTdef
  have hT : 4 * T ^ 3 + 4 * T ^ 2 - 12 * T + 5 = 0 := root_T_of_root (root_factor_curveD_eq p) hc
  have hri : _root_.IsIntegral ℤ (14 - 14 * T - 8 * T ^ 2) := ⟨X ^ 3 - 4 * X + 2, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    exact cubic148_of_root hT⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨14 - 14 * T - 8 * T ^ 2, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = 14 - 14 * T - 8 * T ^ 2 := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - 4 * X + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      exact cubic148_of_root hT
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic148_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hTθ : T = algebraMap ℚ _ (-3) + (2⁻¹ : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) +
        (θ : AdjoinRoot (p : ℚ[X])) ^ 2 := by
      rw [hθ, Algebra.smul_def, map_inv₀, map_neg, map_ofNat, map_ofNat]
      field_simp
      linear_combination -(32 * T + 80) * hT
    have hrT : r = (-139 : ℚ) • T := by
      rw [Algebra.smul_def, hTdef, map_neg, map_ofNat]
      linear_combination r * hc
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrT, hTθ]
    have hmem : (θ : AdjoinRoot (p : ℚ[X])) ∈ Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} :=
      Algebra.self_mem_adjoin_singleton ℚ _
    exact Subalgebra.smul_mem _
      (add_mem (add_mem (algebraMap_mem _ _) (Subalgebra.smul_mem _ hmem _)) (pow_mem hmem 2)) _

/-! ## 3. Every 2-Selmer class is unramified outside `139` -/

/-- The places `v` of `ℚ` at which `139` is not a unit: the one place `139`. -/
def placesAbove139 : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | (139 : 𝓞 ℚ) ∈ v.asIdeal}

theorem valuation_139_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ placesAbove139) :
    v.valuation ℚ 139 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 139, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact hv

theorem valuation_intCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  rw [show (n : ℚ) = algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ) by simp]
  exact v.valuation_le_one _

theorem valuation_a₂_curveD (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curveD.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ ((-139 : ℤ) : ℚ) ≤ 1
  exact valuation_intCast_le_one v _

theorem valuation_a₄_curveD (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curveD.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ ((-57963 : ℤ) : ℚ) ≤ 1
  exact valuation_intCast_le_one v _

theorem valuation_a₆_curveD_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    v.valuation ℚ curveD.toAffine.a₆ ≤ 1 := by
  change v.valuation ℚ (-13428095 / 4) ≤ 1
  rw [div_eq_mul_inv, map_mul, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow,
    valuation_two_of_notMem hv, one_pow, inv_one, mul_one,
    show (-13428095 : ℚ) = ((-13428095 : ℤ) : ℚ) by norm_num]
  exact valuation_intCast_le_one v _

theorem exp_neg_one_le_valuation_discr_curveD_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv2 : v ∉ placesAboveTwo) (hv139 : v ∉ placesAbove139) :
    WithZero.exp (-1) ≤ v.valuation ℚ curveD.toAffine.f.discr := by
  have hsq : Squarefree (37 : ℤ) := Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 37).squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curveD, div_eq_mul_inv, map_mul, map_inv₀, show (16 : ℚ) = 2 ^ 4 by norm_num,
    map_pow, valuation_two_of_notMem hv2, one_pow, inv_one, mul_one, map_mul, map_pow,
    valuation_139_of_notMem hv139, one_pow, mul_one]
  exact_mod_cast h

instance isIntegralClosure_factor_curveD (p : curveD.toAffine.f.Factors) :
    IsIntegralClosure (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The ring of integers of the factor, as TauCeti's integral closure and as `𝓞`. -/
noncomputable def factorEquivCurveD (p : curveD.toAffine.f.Factors) :
    curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurveD (p : curveD.toAffine.f.Factors)
    (b : curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurveD p b) =
      algebraMap (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
        (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- **The parity at `2`**: at the one prime `(θ)` above `2`, a class whose norm is a square has
even valuation (`ParityAtTwo`, as for `37a1` and `37b3`). -/
theorem two_dvd_of_mem_primesAbove_curveD (p : curveD.toAffine.f.Factors)
    (w : HeightOneSpectrum (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) _ placesAboveTwo)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curveD p
  let e := factorEquivCurveD p
  have he := algebraMap_factorEquivCurveD p
  have h2w : (2 : curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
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

theorem isSquare_norm_projFactor_curveD (u : curveD.toAffine.Aˣ)
    (hN : curveD.toAffine.normM (u : curveD.toAffine.M) = 1)
    (p : curveD.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curveD.toAffine.f_ne_zero
      curveD.toAffine.squarefree_f p (u : curveD.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curveD.toAffine.f_ne_zero
    curveD.toAffine.squarefree_f (u : curveD.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
/-- **Every 2-Selmer class of `curveD` is unramified outside the primes above `139`.** -/
theorem selmerGroup₂_curveD_le_selmerGroupA_139 {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curveD.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      curveD.toAffine.selmerGroupA (𝓞 ℚ) placesAbove139 := by
  intro m hm
  have hS := curveD.toAffine.selmerGroup₂_le_selmerGroupA Loc
    (S := placesAboveTwo ∪ placesAbove139)
    (fun v _ ↦ valuation_a₂_curveD v)
    (fun v _ ↦ valuation_a₄_curveD v)
    (fun v hv ↦ valuation_a₆_curveD_of_notMem fun h ↦ hv (Or.inl h))
    (fun v hv ↦ exp_neg_one_le_valuation_discr_curveD_of_notMem (fun h ↦ hv (Or.inl h))
      fun h ↦ hv (Or.inr h)) hm
  have hN := ((curveD.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w hw
  by_cases hw2 : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwo
  · exact two_dvd_of_mem_primesAbove_curveD p w hw2 _
      (by simpa using isSquare_norm_projFactor_curveD u hN p)
  · exact hSp w fun h ↦ h.elim hw2 hw

end TauTrack.RankLadder.Rung3.Descent139
