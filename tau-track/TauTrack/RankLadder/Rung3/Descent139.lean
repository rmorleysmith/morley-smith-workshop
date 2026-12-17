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
2. `card_selmerGroupA_139_le`: `#A(S, 2) ≤ 64` for `S` the primes above `139`: the unramified
   part has order `8` (unit rank `2`, class number `1`, `card_selmerGroupFactor_empty_curveD`),
   and there are at most `3` primes above `139` (`finite_and_card_primesAbove139_le`).
3. Three independent cuts of index `2`:
   - the real place: `f_D` has a smallest real root `e ≤ −110` (`exists_smallest_root_curveD`;
     `f_D(−111) < 0 < f_D(−110)`), at which `θ(e) < 1`, and `−1` is negative there;
   - the norm: `a = 1 − θ` (`N a = −1`), `b = 11 − 7θ` (`N b = −139`) and `ab` (`N(ab) = 139`) are
     units of `A` in `A(S, 2)` (`unitA_mem_selmerGroupA`, `unitB_mem_selmerGroupA`), positive at
     `e`, with norms that are not squares in `ℚ` (`normM_mk_ne_one`).
   So `#Sel₂ ≤ 64/2/4 = 8` (`card_selmerGroup₂_curveD_le_eight`, `four_mul_card_le_of_notMem`).
4. `finrank_point_curveD_le_three`: **`rank (37b3 ⊗ χ₋₁₃₉)(ℚ) ≤ 3`**, from
   `2^rank · #E[2](ℚ) ≤ #Sel₂` with `E[2](ℚ) = 0` (`card_ker_nsmul_two_curveD`, `f_D` irreducible).

The count `#Sel₂ = 8` for the norm and real conditions on this model was computed first with PARI
(`nfinit`, `bnfinit`, `bnfsunit` over `θ³ − 4θ + 2`); the kernel checks here do not use it.
Classical links: the descent via the cubic algebra `ℚ[x]/(f)`, J. Cassels, *Lectures on Elliptic
Curves* (1991); E. Schaefer and M. Stoll, *How to do a p-descent on an elliptic curve*, Trans.
AMS 356 (2004); J. Cremona, *Algorithms for Modular Elliptic Curves* (1997), ch. 3.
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

/-! ## 4. `#A(139, 2) ≤ 64` -/

/-- **The `S`-Selmer group is at most `2^{#S}` times the unramified one**: the valuations at the
primes of `S` give a homomorphism to `S → ZMod 2` whose kernel is `K⟮∅, 2⟯`
(`IsDedekindDomain.selmerGroup.valuation_ker_eq`). -/
theorem card_selmerGroup_le {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Set (HeightOneSpectrum R)) [Finite S] :
    Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := 2)) ≤
      Nat.card (selmerGroup (R := R) (K := K) (S := ∅) (n := 2)) * 2 ^ Nat.card S := by
  have hker := Subgroup.card_ker_mul_card_range
    (selmerGroup.valuation (R := R) (K := K) (S := S) (n := 2))
  rw [selmerGroup.valuation_ker_eq] at hker
  have h1 : Nat.card ((selmerGroup (R := R) (K := K) (S := ∅) (n := 2)).subgroupOf
      (selmerGroup (R := R) (K := K) (S := S) (n := 2))) =
      Nat.card (selmerGroup (R := R) (K := K) (S := ∅) (n := 2)) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (selmerGroup.monotone (Set.empty_subset S))).toEquiv
  have h2 : Nat.card (selmerGroup.valuation (R := R) (K := K) (S := S) (n := 2)).range ≤
      2 ^ Nat.card S := by
    calc _ ≤ Nat.card (S → Multiplicative (ZMod 2)) := Subgroup.card_le_card_group _
      _ = 2 ^ Nat.card S := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2))]
        rfl
  rw [← hker, h1]
  exact Nat.mul_le_mul_left _ h2

theorem finrank_factor_curveD (p : curveD.toAffine.f.Factors) :
    finrank ℚ (AdjoinRoot (p : ℚ[X])) = 3 := by
  rw [(AdjoinRoot.powerBasis p.monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    coe_factor_curveD]
  compute_degree!

/-- **At most three primes above `139`** in the field factor (TauCeti's
`card_primesOverFinset_le_finrank`, through `factorEquivCurveD`). -/
theorem finite_and_card_primesAbove139_le (p : curveD.toAffine.f.Factors) :
    Finite (HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAbove139) ∧
    Nat.card (HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAbove139) ≤ 3 := by
  have : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  let e := factorEquivCurveD p
  let F : HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAbove139 →
      IsDedekindDomain.primesOverFinset (Ideal.span {((139 : ℕ) : ℤ)})
        (𝓞 (AdjoinRoot (p : ℚ[X]))) := fun w ↦
    ⟨w.1.asIdeal.map e, by
      rw [TauCeti.NumberField.mem_primesOverFinset_span_natCast_iff]
      refine ⟨Ideal.map_isPrime_of_equiv e, ?_⟩
      have h139 : (139 : curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.1.asIdeal := by
        have h : (139 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w.1).asIdeal := w.2
        rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
        exact h
      have h := Ideal.mem_map_of_mem e h139
      rw [map_ofNat] at h
      exact_mod_cast h⟩
  have hF : Function.Injective F := by
    intro w₁ w₂ h
    have h' : w₁.1.asIdeal.map e = w₂.1.asIdeal.map e := congrArg Subtype.val h
    have h'' : w₁.1.asIdeal = w₂.1.asIdeal :=
      calc w₁.1.asIdeal = (w₁.1.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = (w₂.1.asIdeal.map e).map e.symm := by rw [h']
        _ = w₂.1.asIdeal := Ideal.map_of_equiv e
    exact Subtype.ext (HeightOneSpectrum.ext h'')
  refine ⟨Finite.of_injective F hF, ?_⟩
  calc Nat.card _ ≤ Nat.card (IsDedekindDomain.primesOverFinset (Ideal.span {((139 : ℕ) : ℤ)})
        (𝓞 (AdjoinRoot (p : ℚ[X])))) := Nat.card_le_card_of_injective F hF
    _ = (IsDedekindDomain.primesOverFinset (Ideal.span {((139 : ℕ) : ℤ)})
        (𝓞 (AdjoinRoot (p : ℚ[X])))).card := Nat.card_eq_finsetCard _
    _ ≤ finrank ℚ (AdjoinRoot (p : ℚ[X])) := TauCeti.NumberField.card_primesOverFinset_le_finrank
    _ = 3 := finrank_factor_curveD p

theorem card_selmerGroupFactor_empty_curveD (p : curveD.toAffine.f.Factors) :
    Nat.card (curveD.toAffine.selmerGroupFactor (𝓞 ℚ) ∅ p) = 8 := by
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_curveD p
  have hu : finrank ℤ (Additive (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)ˣ) = 2 :=
    (finrank_units_integralClosure ℚ _).trans
      (TauCeti.NumberField.Cubic148.units_rank_eq_two hmin hgen)
  have hpid : IsPrincipalIdealRing (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr
      (TauCeti.NumberField.Cubic148.classNumber_eq_one hmin hgen)
  have hc : Nat.card (ClassGroup (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) →*
        ClassGroup (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) →*
        ClassGroup (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) →*
        ClassGroup (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-- **`#A(139, 2) ≤ 64`**: `#A(∅, 2) = 2^{2+1} = 8` (unit rank 2, class number 1), times at most
`2³` for the three primes above `139`. -/
theorem card_selmerGroupA_139_le :
    Nat.card (curveD.toAffine.selmerGroupA (𝓞 ℚ) placesAbove139) ≤ 64 := by
  rw [card_selmerGroupA, Fintype.prod_unique]
  obtain ⟨hfin, hcard⟩ := finite_and_card_primesAbove139_le default
  have h0 := card_selmerGroupFactor_empty_curveD default
  simp only [selmerGroupFactor, selmerGroupAbove_def] at h0 ⊢
  rw [HeightOneSpectrum.primesAbove_empty] at h0
  calc _ ≤ _ * 2 ^ Nat.card (HeightOneSpectrum.primesAbove (𝓞 ℚ)
        (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) placesAbove139) :=
        card_selmerGroup_le _
    _ ≤ 8 * 2 ^ 3 := by
        rw [h0]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hcard)
    _ = 64 := by norm_num

theorem finite_placesAbove139 : placesAbove139.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {(139 : 𝓞 ℚ)}) ?_).subset fun v hv ↦ ?_
  · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    norm_num
  · change v.asIdeal ∣ _
    rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
    exact hv

/-! ## 5. The classes `−1`, `1 − θ` and `11 − 7θ` -/

theorem root_A_eq :
    4 * AdjoinRoot.root curveD.toAffine.f ^ 3 - 556 * AdjoinRoot.root curveD.toAffine.f ^ 2 -
      231852 * AdjoinRoot.root curveD.toAffine.f - 13428095 = 0 :=
  root_eq_of_aeval (by rw [← f_curveD]; exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self)

/-- `c = −1/139` in `A`. -/
abbrev cA : curveD.toAffine.A := algebraMap ℚ _ (-1 / 139)

/-- `T = −R/139` in `A`, a root of `4T³ + 4T² − 12T + 5`. -/
def TA : curveD.toAffine.A := cA * AdjoinRoot.root curveD.toAffine.f

theorem TA_root : 4 * TA ^ 3 + 4 * TA ^ 2 - 12 * TA + 5 = 0 :=
  root_T_of_root root_A_eq (hc139 _)

/-- The `Cubic148` generator `θ = 14 − 14T − 8T²` in `A`. -/
def thetaA : curveD.toAffine.A := 14 - 14 * TA - 8 * TA ^ 2

theorem thetaA_cubic : thetaA ^ 3 - 4 * thetaA + 2 = 0 := cubic148_of_root TA_root

theorem TA_eq_theta : -3 + (1 / 2 : ℚ) • thetaA + thetaA ^ 2 = TA := by
  have h2 : (2 : curveD.toAffine.A) * algebraMap ℚ _ (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ curveD.toAffine.A) 2, ← map_mul]; norm_num
  have hhalf : (1 / 2 : ℚ) • thetaA = 7 - 7 * TA - 4 * TA ^ 2 := by
    rw [Algebra.smul_def, thetaA]
    linear_combination (7 - 7 * TA - 4 * TA ^ 2) * h2
  rw [hhalf, thetaA]
  linear_combination (16 * TA + 40) * TA_root

theorem finrank_A : finrank ℚ curveD.toAffine.A = 3 := by
  rw [(AdjoinRoot.powerBasis curveD.toAffine.monic_f.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, natDegree_f]

theorem finrank_cubic148 : finrank ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) = 3 := by
  have hmon : (X ^ 3 - 4 * X + 2 : ℚ[X]).Monic := by monicity!
  rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  compute_degree!

/-- The `ℚ`-algebra map `Cubic148 → A`, `θ ↦ thetaA`. -/
def homCubic148A : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X]) →ₐ[ℚ] curveD.toAffine.A :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _) thetaA (by
    change aeval thetaA (X ^ 3 - 4 * X + 2 : ℚ[X]) = 0
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    exact thetaA_cubic)

theorem homCubic148A_root :
    homCubic148A (AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])) = thetaA := by
  simp [homCubic148A]

theorem surjective_homCubic148A : Function.Surjective homCubic148A := by
  set g := AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])
  have hR : AdjoinRoot.root curveD.toAffine.f ∈ homCubic148A.range := by
    refine ⟨(-139 : ℚ) • (-3 + (1 / 2 : ℚ) • g + g ^ 2), ?_⟩
    change homCubic148A _ = _
    rw [map_smul, map_add, map_add, map_neg, map_smul, map_pow, map_ofNat, homCubic148A_root,
      TA_eq_theta, TA, Algebra.smul_def, ← mul_assoc, ← map_mul]
    norm_num
  have htop : homCubic148A.range = ⊤ := by
    rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff]
    exact hR
  intro y
  have hy : y ∈ homCubic148A.range := htop ▸ Algebra.mem_top
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hx⟩

/-- `ℚ`-algebra equivalence `AdjoinRoot (X³ − 4X + 2) ≃ₐ[ℚ] curveD.toAffine.A`. -/
def equivCubic148A : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X]) ≃ₐ[ℚ] curveD.toAffine.A :=
  haveI : FiniteDimensional ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) :=
    (AdjoinRoot.powerBasis (by monicity! : (X ^ 3 - 4 * X + 2 : ℚ[X]).Monic).ne_zero).finite
  haveI : FiniteDimensional ℚ curveD.toAffine.A :=
    (AdjoinRoot.powerBasis curveD.toAffine.monic_f.ne_zero).finite
  AlgEquiv.ofBijective homCubic148A
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (finrank_cubic148.trans finrank_A.symm) (f := homCubic148A.toLinearMap)).mpr
        surjective_homCubic148A,
      surjective_homCubic148A⟩

theorem equivCubic148A_apply (x : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) :
    equivCubic148A x = homCubic148A x := rfl

theorem norm_equivCubic148A (x : AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) :
    Algebra.norm ℚ (equivCubic148A x) = Algebra.norm ℚ x := by
  have hlm : Algebra.lmul ℚ curveD.toAffine.A (equivCubic148A x) =
      (equivCubic148A.toLinearEquiv : _ →ₗ[ℚ] _) ∘ₗ
        Algebra.lmul ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) x ∘ₗ
        (equivCubic148A.toLinearEquiv.symm : _ →ₗ[ℚ] _) := by
    ext y
    simp
  rw [Algebra.norm_apply, hlm, LinearMap.det_conj, ← Algebra.norm_apply]

/-- `N(c − θ) = g(c)` in `Cubic148`, `g = X³ − 4X + 2`. -/
theorem norm_cubic148_C_sub (c : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) c -
      AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])) = c ^ 3 - 4 * c + 2 := by
  have hmon : (X ^ 3 - 4 * X + 2 : ℚ[X]).Monic := by monicity!
  rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.norm_algebraMap_sub_root hmon]
  simp

/-- `N(1 − θ) = −1`. -/
theorem norm_one_sub_theta :
    Algebra.norm ℚ (1 - thetaA) = -1 := by
  have h : 1 - thetaA = equivCubic148A (algebraMap ℚ _ 1 -
      AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])) := by
    rw [map_sub, AlgEquiv.commutes, map_one, equivCubic148A_apply, homCubic148A_root]
  rw [h, norm_equivCubic148A, norm_cubic148_C_sub]
  norm_num

/-- `N(11 − 7θ) = −139`. -/
theorem norm_eleven_sub_seven_theta :
    Algebra.norm ℚ (11 - 7 * thetaA) = -139 := by
  have h2 : algebraMap ℚ (AdjoinRoot (X ^ 3 - 4 * X + 2 : ℚ[X])) 11 -
      algebraMap ℚ _ 7 * AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X]) = algebraMap ℚ _ 7 *
      (algebraMap ℚ _ (11 / 7) - AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X])) := by
    rw [mul_sub, ← map_mul]
    norm_num
  have h : 11 - 7 * thetaA = equivCubic148A (algebraMap ℚ _ 7 *
      (algebraMap ℚ _ (11 / 7) - AdjoinRoot.root (X ^ 3 - 4 * X + 2 : ℚ[X]))) := by
    rw [← h2, map_sub, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, equivCubic148A_apply,
      homCubic148A_root, map_ofNat, map_ofNat]
  rw [h, norm_equivCubic148A, map_mul, Algebra.norm_algebraMap, finrank_cubic148,
    norm_cubic148_C_sub]
  norm_num

/-- The unit `t₁ = θ − 1` of `A`, with inverse `θ² + θ − 3`. -/
def unitT : curveD.toAffine.Aˣ where
  val := thetaA - 1
  inv := thetaA ^ 2 + thetaA - 3
  val_inv := by linear_combination thetaA_cubic
  inv_val := by linear_combination thetaA_cubic

/-- The unit `1 − θ` of `A`, with inverse `−(θ² + θ − 3)`. -/
def unitA : curveD.toAffine.Aˣ where
  val := 1 - thetaA
  inv := -(thetaA ^ 2 + thetaA - 3)
  val_inv := by linear_combination thetaA_cubic
  inv_val := by linear_combination thetaA_cubic

/-- `11 − 7θ`, invertible in `A` with inverse `−(49θ² + 77θ − 75)/139`. -/
def unitB : curveD.toAffine.Aˣ where
  val := 11 - 7 * thetaA
  inv := cA * (49 * thetaA ^ 2 + 77 * thetaA - 75)
  val_inv := by linear_combination (-343 * cA) * thetaA_cubic - hc139 curveD.toAffine.A
  inv_val := by linear_combination (-343 * cA) * thetaA_cubic - hc139 curveD.toAffine.A

theorem projFactor_root (p : curveD.toAffine.f.Factors) :
    AdjoinRoot.projFactor curveD.toAffine.f_ne_zero curveD.toAffine.squarefree_f p
      (AdjoinRoot.root curveD.toAffine.f) = AdjoinRoot.root (p : ℚ[X]) := by
  have hroot := AdjoinRoot.projFactor_mk curveD.toAffine.f_ne_zero
    curveD.toAffine.squarefree_f X p
  simpa only [AdjoinRoot.mk_X] using hroot

theorem projFactor_thetaA (p : curveD.toAffine.f.Factors) :
    AdjoinRoot.projFactor curveD.toAffine.f_ne_zero curveD.toAffine.squarefree_f p thetaA =
      14 - 14 * (algebraMap ℚ _ (-1 / 139) * AdjoinRoot.root (p : ℚ[X])) -
        8 * (algebraMap ℚ _ (-1 / 139) * AdjoinRoot.root (p : ℚ[X])) ^ 2 := by
  simp only [thetaA, TA, cA, map_sub, map_mul, map_pow, map_ofNat, AlgHom.commutes,
    projFactor_root]
  rfl

/-- A unit of `A` that is a polynomial in `θ` with integral inverse lies in `A(S, 2)`, for any `S`. -/
theorem unit_mem_selmerGroupA_of_poly (S : Set (HeightOneSpectrum (𝓞 ℚ)))
    (u : curveD.toAffine.Aˣ) (P Q : ℤ[X])
    (hP : (u : curveD.toAffine.A) = aeval thetaA P)
    (hPQ : ∀ (R : Type) [CommRing R] (x : R), x ^ 3 - 4 * x + 2 = 0 →
      aeval x P * aeval x Q = 1) :
    ((u : curveD.toAffine.Aˣ) : curveD.toAffine.M) ∈ curveD.toAffine.selmerGroupA (𝓞 ℚ) S := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curveD p
  have heq : θ ^ 3 - 4 * θ + 2 = 0 := by
    have h := minpoly.aeval ℤ θ
    rw [hmin] at h
    have h4 : aeval θ (4 : ℤ[X]) = (4 : 𝓞 (AdjoinRoot (p : ℚ[X]))) := map_ofNat _ 4
    have h2 : aeval θ (2 : ℤ[X]) = (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) := map_ofNat _ 2
    simpa only [map_sub, map_add, map_mul, map_pow, aeval_X, h4, h2] using h
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨aeval θ P, aeval θ Q, hPQ _ θ heq, by rw [mul_comm]; exact hPQ _ θ heq⟩
  have hb : Units.map (algebraMap (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurveD p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curveD.toAffine.f_ne_zero
        curveD.toAffine.squarefree_f p).toRingHom.toMonoidHom u := by
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    rw [← algebraMap_factorEquivCurveD, RingEquiv.apply_symm_apply]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (aeval θ P) =
      AdjoinRoot.projFactor curveD.toAffine.f_ne_zero
        curveD.toAffine.squarefree_f p (u : curveD.toAffine.A)
    have hcomm : AdjoinRoot.projFactor curveD.toAffine.f_ne_zero curveD.toAffine.squarefree_f p
        (aeval thetaA P) = aeval (AdjoinRoot.projFactor curveD.toAffine.f_ne_zero
          curveD.toAffine.squarefree_f p thetaA) P :=
      (Polynomial.aeval_algHom_apply ((AdjoinRoot.projFactor curveD.toAffine.f_ne_zero
        curveD.toAffine.squarefree_f p).toRingHom.toIntAlgHom) thetaA P).symm
    rw [hP, hcomm, projFactor_thetaA, ← hθ, ← aeval_algebraMap_apply]
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

theorem unitA_mem_selmerGroupA (S : Set (HeightOneSpectrum (𝓞 ℚ))) :
    ((unitA : curveD.toAffine.Aˣ) : curveD.toAffine.M) ∈ curveD.toAffine.selmerGroupA (𝓞 ℚ) S :=
  unit_mem_selmerGroupA_of_poly S unitA (1 - X) (-(X ^ 2 + X - 3))
    (by simp [unitA]) (fun R _ x hx ↦ by
      simp only [map_sub, map_add, map_neg, map_pow, map_one, map_ofNat, aeval_X]
      linear_combination hx)

/-- **`11 − 7θ` lies in `A(139, 2)`**: `(11 − 7θ)(49θ² + 77θ − 75) = −139`, so `11 − 7θ` lies in
no prime outside `139`. -/
theorem unitB_mem_selmerGroupA :
    ((unitB : curveD.toAffine.Aˣ) : curveD.toAffine.M) ∈
      curveD.toAffine.selmerGroupA (𝓞 ℚ) placesAbove139 := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w hw
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curveD p
  have heq : θ ^ 3 - 4 * θ + 2 = 0 := by
    have h := minpoly.aeval ℤ θ
    rw [hmin] at h
    have h4 : aeval θ (4 : ℤ[X]) = (4 : 𝓞 (AdjoinRoot (p : ℚ[X]))) := map_ofNat _ 4
    have h2 : aeval θ (2 : ℤ[X]) = (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) := map_ofNat _ 2
    simpa only [map_sub, map_add, map_mul, map_pow, aeval_X, h4, h2] using h
  let e := factorEquivCurveD p
  have hβq : (11 - 7 * θ) * (49 * θ ^ 2 + 77 * θ - 75) = -139 := by
    linear_combination (-343) * heq
  have hβw : e.symm (11 - 7 * θ) ∉ w.asIdeal := by
    intro h
    apply hw
    change (139 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat]
    have h139 : (139 : curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) =
        -(e.symm (11 - 7 * θ) * e.symm (49 * θ ^ 2 + 77 * θ - 75)) := by
      rw [← map_mul, hβq, map_neg, map_ofNat, neg_neg]
    rw [h139]
    exact w.asIdeal.neg_mem (w.asIdeal.mul_mem_right _ h)
  have hb : ((Units.map (AdjoinRoot.projFactor curveD.toAffine.f_ne_zero
      curveD.toAffine.squarefree_f p).toRingHom.toMonoidHom unitB : (AdjoinRoot (p : ℚ[X]))ˣ) :
        AdjoinRoot (p : ℚ[X])) =
      algebraMap (curveD.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X]))
        (e.symm (11 - 7 * θ)) := by
    rw [← algebraMap_factorEquivCurveD, RingEquiv.apply_symm_apply]
    simp only [Units.coe_map, unitB]
    change AdjoinRoot.projFactor curveD.toAffine.f_ne_zero curveD.toAffine.squarefree_f p
      (11 - 7 * thetaA) = _
    rw [map_sub, map_mul, map_ofNat, map_ofNat, projFactor_thetaA, ← hθ]
    simp only [map_sub, map_mul, map_ofNat]
  have hv : w.valuationOfNeZero (Units.map (AdjoinRoot.projFactor curveD.toAffine.f_ne_zero
      curveD.toAffine.squarefree_f p).toRingHom.toMonoidHom unitB) = 1 := by
    rw [HeightOneSpectrum.valuationOfNeZero_eq_one_iff, hb,
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hβw
  rw [hv, toAdd_one]
  exact dvd_zero 2

/-! ## 6. The smallest real root `e ≤ −110` and the signs -/

theorem f_curveD_baseChange_real :
    (curveD.baseChange ℝ).toAffine.f = X ^ 3 - 139 * X ^ 2 - 57963 * X + C (-13428095 / 4) := by
  rw [Affine.baseChange_f, f_curveD]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat]
  norm_num

/-- The smallest real root `e` of `f_D` satisfies `e ≤ −110` (`f_D(−111) < 0 < f_D(−110)`). -/
theorem exists_smallest_root_curveD :
    ∃ e : ℝ, (curveD.baseChange ℝ).toAffine.f.eval e = 0 ∧
      (∀ x, (curveD.baseChange ℝ).toAffine.f.eval x = 0 → e ≤ x) ∧ e ≤ -110 := by
  have hP0 := (curveD.baseChange ℝ).toAffine.monic_f.ne_zero
  have hP := f_curveD_baseChange_real
  obtain ⟨x₀, hx₀, hx₀P⟩ : ∃ x₀ ∈ Set.Icc (-111 : ℝ) (-110),
      (curveD.baseChange ℝ).toAffine.f.eval x₀ = 0 := by
    have h := intermediate_value_Icc (by norm_num : (-111 : ℝ) ≤ -110)
      ((curveD.baseChange ℝ).toAffine.f.continuous.continuousOn)
    refine h ⟨?_, ?_⟩ <;> simp only [hP, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_C, eval_ofNat] <;> norm_num
  have hmem : x₀ ∈ (curveD.baseChange ℝ).toAffine.f.roots.toFinset := by
    simpa [Multiset.mem_toFinset, mem_roots hP0] using hx₀P
  set e := (curveD.baseChange ℝ).toAffine.f.roots.toFinset.min' ⟨x₀, hmem⟩
  have he : (curveD.baseChange ℝ).toAffine.f.eval e = 0 := by
    have := Finset.min'_mem _ ⟨x₀, hmem⟩
    simpa [Multiset.mem_toFinset, mem_roots hP0] using this
  have hmin : ∀ x, (curveD.baseChange ℝ).toAffine.f.eval x = 0 → e ≤ x := fun x hx ↦
    Finset.min'_le _ _ (by simpa [Multiset.mem_toFinset, mem_roots hP0] using hx)
  exact ⟨e, he, hmin, le_trans (Finset.min'_le _ _ hmem) hx₀.2⟩

theorem evalA_mapA_algebraMap {e : ℝ} (he : (curveD.baseChange ℝ).toAffine.f.eval e = 0)
    (q : ℚ) :
    (curveD.baseChange ℝ).toAffine.evalA he (curveD.toAffine.mapA ℝ (algebraMap ℚ _ q)) = q := by
  rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, mapA_mk, Polynomial.map_C, AdjoinRoot.mk_C,
    evalA_of, eq_ratCast]

theorem evalA_mapA_thetaA {e : ℝ} (he : (curveD.baseChange ℝ).toAffine.f.eval e = 0) :
    (curveD.baseChange ℝ).toAffine.evalA he (curveD.toAffine.mapA ℝ thetaA) =
      14 - 14 * (-1 / 139 * e) - 8 * (-1 / 139 * e) ^ 2 := by
  have hrootR : curveD.toAffine.mapA ℝ (AdjoinRoot.root curveD.toAffine.f) =
      AdjoinRoot.root (curveD.baseChange ℝ).toAffine.f := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  simp only [thetaA, TA, cA, map_sub, map_mul, map_pow, map_ofNat, hrootR, evalA_root,
    evalA_mapA_algebraMap]
  push_cast
  ring

/-! ## 7. `#Sel₂(curveD/ℚ) ≤ 8` and `rank ≤ 3` -/

/-- **Two cuts**: in a group of exponent `2`, a subgroup `H ≤ N` missing `a`, `b` and `ab` has
index at least `4` in `N`. -/
theorem four_mul_card_le_of_notMem {G : Type*} [Group G] (hcomm : ∀ x y : G, x * y = y * x)
    (hG : ∀ x : G, x ^ 2 = 1) {H N : Subgroup G} [Finite N] (hHN : H ≤ N) {a b c : G} (ha : a ∈ N) (hb : b ∈ N)
    (haH : a ∉ H) (hbH : b ∉ H) (hc : a * b = c) (hcH : c ∉ H) : 4 * Nat.card H ≤ Nat.card N := by
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  let H' := H ⊔ Subgroup.zpowers a
  have hH'N : H' ≤ N := sup_le hHN (Subgroup.zpowers_le.mpr ha)
  have : Finite H' := Finite.of_injective _ (Subgroup.inclusion_injective hH'N)
  have h1 : 2 * Nat.card H ≤ Nat.card H' := two_mul_card_le_of_notMem (le_sup_left : H ≤ H')
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers a)) haH
  have hbH' : b ∉ H' := by
    intro hb'
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup.mp hb'
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have ha2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, ← sq]; exact hG a
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, zpow_mul, ha2, one_zpow, mul_one] at hyz
      exact hbH (hyz ▸ hy)
    · rw [zpow_add, zpow_mul, ha2, one_zpow, one_mul, zpow_one] at hyz
      apply hcH
      have : a * b = y * a ^ 2 := by rw [← hyz, sq]; exact mul_left_comm a y a
      rw [← hc, this, hG a, mul_one]
      exact hy
  have h2 := two_mul_card_le_of_notMem hH'N hb hbH'
  omega

theorem sq_eq_one_M (m : curveD.toAffine.M) : m ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨u, rfl⟩

theorem not_isSquare_rat_of (q : ℚ) (hq : q = -1 ∨ q = -139 ∨ q = 139) : ¬ IsSquare q := by
  rintro ⟨z, hz⟩
  rcases hq with rfl | rfl | rfl
  · nlinarith [sq_nonneg z]
  · nlinarith [sq_nonneg z]
  · have : Fact (Nat.Prime 139) := ⟨by norm_num⟩
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
    have h1 : padicValRat 139 (z * z) = padicValRat 139 z + padicValRat 139 z :=
      padicValRat.mul hz0 hz0
    rw [← hz] at h1
    have h2 : padicValRat 139 (139 : ℚ) = 1 := by
      exact_mod_cast padicValRat.self (p := 139) (by norm_num)
    omega

theorem normM_mk_ne_one (u : curveD.toAffine.Aˣ)
    (hu : Algebra.norm ℚ (u : curveD.toAffine.A) = -1 ∨
      Algebra.norm ℚ (u : curveD.toAffine.A) = -139 ∨
      Algebra.norm ℚ (u : curveD.toAffine.A) = 139) :
    curveD.toAffine.normM (u : curveD.toAffine.M) ≠ 1 := by
  rw [normM_mk, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  rintro ⟨z, hz⟩
  have hz' : (z : ℚ) ^ 2 = Algebra.norm ℚ (u : curveD.toAffine.A) := by simpa using hz
  exact not_isSquare_rat_of _ hu ⟨z, by rw [← hz', sq]⟩

open scoped Classical in
/-- **`#Sel₂(curveD/ℚ) ≤ 8`** (local conditions at the finite places and at `ℝ`).

`A(139, 2)` has order at most `64`; the sign at the smallest real root `e` cuts `−1`; the norm
class cuts `1 − θ` (norm `−1`), `11 − 7θ` (norm `−139`) and their product (norm `139`), all three
positive at `e`. -/
theorem card_selmerGroup₂_curveD_le_eight :
    Nat.card (curveD.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ)) ≤ 8 := by
  obtain ⟨e, he, hmin, hle⟩ := exists_smallest_root_curveD
  have hθ := evalA_mapA_thetaA he
  have hθ1 : 14 - 14 * (-1 / 139 * e) - 8 * (-1 / 139 * e) ^ 2 < 1 := by nlinarith
  let A1 := curveD.toAffine.selmerGroupA (𝓞 ℚ) placesAbove139
  have : Finite A1 := curveD.toAffine.finite_selmerGroupA (𝓞 ℚ) finite_placesAbove139
  let real := ((curveD.baseChange ℝ).toAffine.evalM he).comp (curveD.toAffine.localRes ℝ)
  let G1 : Subgroup curveD.toAffine.M := A1 ⊓ real.ker
  let H : Subgroup curveD.toAffine.M := G1 ⊓ curveD.toAffine.normM.ker
  have hG1A : G1 ≤ A1 := inf_le_left
  have : Finite G1 := Finite.of_injective _ (Subgroup.inclusion_injective hG1A)
  have hHG : H ≤ G1 := inf_le_left
  have : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHG)
  have hreal : ∀ u : curveD.toAffine.Aˣ, real (u : curveD.toAffine.M) = 1 ↔
      0 < (curveD.baseChange ℝ).toAffine.evalA he (curveD.toAffine.mapA ℝ u) := fun u ↦ by
    simp only [real, MonoidHom.comp_apply]
    rw [localRes_mk, evalM_mk_eq_one_iff_real]
    rfl
  have hn : ((-1 : curveD.toAffine.Aˣ) : curveD.toAffine.M) ∉ G1 := fun h ↦ by
    have h' := (hreal (-1)).mp (MonoidHom.mem_ker.mp h.2)
    simp only [Units.val_neg, Units.val_one, map_neg, map_one] at h'
    norm_num at h'
  have hG1 := two_mul_card_le_of_notMem hG1A
    (curveD.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) placesAbove139) hn
  have hGa : ((unitA : curveD.toAffine.Aˣ) : curveD.toAffine.M) ∈ G1 :=
    ⟨unitA_mem_selmerGroupA _, MonoidHom.mem_ker.mpr ((hreal _).mpr (by
      simp only [unitA, map_sub, map_one, hθ]
      linarith))⟩
  have hGb : ((unitB : curveD.toAffine.Aˣ) : curveD.toAffine.M) ∈ G1 :=
    ⟨unitB_mem_selmerGroupA, MonoidHom.mem_ker.mpr ((hreal _).mpr (by
      simp only [unitB, map_sub, map_mul, map_ofNat, hθ]
      linarith))⟩
  have hHa : ((unitA : curveD.toAffine.Aˣ) : curveD.toAffine.M) ∉ H := fun h ↦
    normM_mk_ne_one unitA (Or.inl norm_one_sub_theta) (MonoidHom.mem_ker.mp h.2)
  have hHb : ((unitB : curveD.toAffine.Aˣ) : curveD.toAffine.M) ∉ H := fun h ↦
    normM_mk_ne_one unitB (Or.inr (Or.inl norm_eleven_sub_seven_theta))
      (MonoidHom.mem_ker.mp h.2)
  have hHab : (((unitA * unitB : curveD.toAffine.Aˣ)) : curveD.toAffine.M) ∉ H := by
    exact fun h ↦ normM_mk_ne_one (unitA * unitB) (Or.inr (Or.inr (by
      rw [Units.val_mul, map_mul]
      change Algebra.norm ℚ (1 - thetaA) * Algebra.norm ℚ (11 - 7 * thetaA) = 139
      rw [norm_one_sub_theta, norm_eleven_sub_seven_theta]
      norm_num))) (MonoidHom.mem_ker.mp h.2)
  have hH := four_mul_card_le_of_notMem (fun x y ↦ mul_comm x y) sq_eq_one_M hHG hGa hGb hHa hHb
    (QuotientGroup.mk_mul _ unitA unitB).symm hHab
  have hSH : curveD.toAffine.selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) ≤ H := fun m hm ↦ by
    have hm' := (curveD.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) (fun _ : Unit ↦ ℝ)).mp hm
    have hR := (mem_localCondition_real_iff curveD.toAffine he hmin _).mp (hm'.2.2 ())
    exact ⟨⟨selmerGroup₂_curveD_le_selmerGroupA_139 _ hm, MonoidHom.mem_ker.mpr hR.2⟩,
      MonoidHom.mem_ker.mpr hm'.1⟩
  have hA : Nat.card A1 ≤ 64 := card_selmerGroupA_139_le
  have hle8 : Nat.card H ≤ 8 := by omega
  exact (Subgroup.card_le_of_le hSH).trans hle8

/-- `curveD(ℚ)[2] = 0`: a 2-torsion point gives a rational root of the irreducible `f_D`. -/
theorem card_ker_nsmul_two_curveD [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curveD.toAffine.Point) 2).ker = 1 := by
  have hbot : (nsmulAddMonoidHom (α := curveD.toAffine.Point) 2).ker = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
    rcases P with _ | ⟨x, y, h⟩
    · rfl
    · exfalso
      rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul,
        add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq] at hP
      have hy0 : y = 0 := by
        have hneg : curveD.toAffine.negY x y = -y := by
          simp [Affine.negY]
        rw [hneg] at hP
        linarith [hP.2]
      have heq := (Affine.equation_iff x y).mp h.1
      rw [hy0] at heq
      have hroot : IsRoot curveD.toAffine.f x := by
        rw [IsRoot, f_curveD]
        simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
        change 0 ^ 2 + 0 * x * 0 + 0 * 0 =
          x ^ 3 + (-139) * x ^ 2 + (-57963) * x + (-13428095 / 4) at heq
        linarith
      have h1 := natDegree_eq_of_degree_eq_some
        (degree_eq_one_of_irreducible_of_root irreducible_f_curveD hroot)
      have h3 : curveD.toAffine.f.natDegree = 3 := natDegree_f _
      rw [h3] at h1
      exact absurd h1 (by norm_num)
  rw [hbot, AddSubgroup.card_bot]

/-- **`rank curveD(ℚ) ≤ 3`**: `rank (37b3 ⊗ χ₋₁₃₉)(ℚ) ≤ 3`, by the 2-descent over `Cubic148`. -/
theorem finrank_point_curveD_le_three [inst : DecidableEq ℚ] :
    finrank ℤ curveD.toAffine.Point ≤ 3 := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curveD.toAffine.pow_rank_le_card_selmerGroup₂ (fun _ : Unit ↦ ℝ)
  rw [@card_ker_nsmul_two_curveD (fun a b ↦ Classical.propDecidable (a = b)), mul_one] at h
  have hle := h.trans card_selmerGroup₂_curveD_le_eight
  have aux : ∀ r : ℕ, 2 ^ r ≤ 8 → r ≤ 3 := fun r hr ↦ by
    by_contra h4
    have h16 : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h16
    omega
  exact aux _ hle

end TauTrack.RankLadder.Rung3.Descent139
