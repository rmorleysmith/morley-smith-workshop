/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.ShaTwo19
import TauTrack.Level109.Cubic436
import TauTrack.Level109.ShaTwo109
import TauTrack.RankTwoTwist.P109m67.Curve

/-!
# The 2-descent for `E = 109a1 ⊗ χ₋₆₇`: the model and its cubic field

The change of variables `X = 4x − 68`, `Y = 8y + 4x + 4` carries
`E : y² + xy + y = x³ − x² − 36754x + 2725454` to the characteristic-`≠ 2` normal form
`W : Y² = f(X) = X³ + 201X² − 574592X + 134741824` (`varW_smul`, `pointEquivW`). Since
`f(X) = d³ f₀(X/d)`, `d = −67`, with `f₀ = X³ − 3X² − 128X − 448` the short cubic of `109a1`, the
étale algebra `A = ℚ[T]⧸(f)` is the cubic field `K` of discriminant `−436` of
`Level109.Cubic436`: `θ = (3T² + 1675T − 1077360)/35912` is an integer of minimal polynomial
`X³ + X − 4` generating it, with `T = −201θ² − 268θ − 201` (`exists_generator_modelW`).

* `selmerGroup₂_modelW_le_selmerGroupA`: every 2-Selmer class is unramified outside
  `{2, 67, 109}` (TauCeti; `disc f = −2⁸ · 67⁶ · 109`).
* The prime 2 is not totally ramified: `(2) = 𝔭₁² 𝔭₂` with `𝔭₁ = (θ − 1)`,
  `𝔭₂ = (2θ² + 3θ + 6)` (`Cubic436`). For a unit of square norm, `v_{𝔭₁} + v_{𝔭₂}` is even
  (`two_dvd_add_of_isSquare`), and the element `π = (θ − 1)(2θ² + 3θ + 6) = θ² + θ + 2` of norm 4
  (`piK`) has valuation 1 at both and 0 elsewhere: the two-prime parity of
  `Level109.ShaTwo109`.

The descent follows Cassels' and Cremona's treatment of 2-descent by the cubic algebra
`ℚ[T]⧸(f)`, in the form of `TwistFamily.ShaTwo19`, `Level109.ShaTwo109` and
`RankTwoTwist/P19m83`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD TauTrack.Level109
open TauTrack.TwistFamily.ShaTwo19 (additive_eq_of_two_primes)
open TauCeti.NumberField (IntegralPrimitiveElement)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P109m67.Descent

/-! ### 1. The model `Y² = X³ + 201X² − 574592X + 134741824` -/

/-- The model `W : Y² = f(X) = X³ + 201X² − 574592X + 134741824` of `E`. -/
abbrev modelW : WeierstrassCurve ℚ := ⟨0, 201, 0, -574592, 134741824⟩

instance : modelW.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_modelW : modelW.Δ = -(2 ^ 12 * 67 ^ 6 * 109) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : modelW.IsElliptic := by
  rw [isElliptic_iff, Δ_modelW]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `x = X/4 + 17`, `y = Y/8 − X/8 − 9` from `E` to `W`. -/
noncomputable def varW : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 17, -1 / 2, -9⟩

theorem varW_smul : varW • EQ = modelW := by
  ext <;> simp [varW, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

/-- The points of `W` and of `E` correspond under `x = X/4 + 17`, `y = Y/8 − X/8 − 9`. -/
noncomputable def pointEquivW : modelW.toAffine.Point ≃+ EQ.toAffine.Point := by
  rw [← varW_smul]
  exact Point.addEquivVariableChange EQ varW

theorem f_modelW :
    modelW.toAffine.f = X ^ 3 + C 201 * X ^ 2 + C (-574592) * X + C 134741824 := rfl

theorem eval_f_modelW (x : ℚ) :
    modelW.toAffine.f.eval x = x ^ 3 + 201 * x ^ 2 - 574592 * x + 134741824 := by
  rw [f_modelW]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- `disc f = −2⁸ · 67⁶ · 109`. -/
theorem discr_f_modelW : modelW.toAffine.f.discr = -(2 ^ 8 * 67 ^ 6 * 109) := by
  rw [f_modelW, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-- `f` has no rational root: `(3x² + 1675x − 1077360)/35912` would be a root of
`X³ + X − 4`. -/
theorem eval_f_modelW_ne_zero (x : ℚ) : modelW.toAffine.f.eval x ≠ 0 := by
  rw [eval_f_modelW]
  intro hx
  have hroot : IsRoot (X ^ 3 + X - 4 : ℚ[X])
      ((3 * x ^ 2 + 1675 * x - 1077360) / 35912) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat]
    linear_combination (27 / 46314691670528 * x ^ 3 + 297 / 345632027392 * x ^ 2 +
      819 / 10317373952 * x - 1931 / 9624416) * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic436_rat hroot)
  have h3 : (X ^ 3 + X - 4 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- `f` is irreducible over `ℚ`. -/
theorem irreducible_f_modelW : Irreducible modelW.toAffine.f := by
  have hd : modelW.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_modelW_ne_zero x hx

noncomputable instance : Unique modelW.toAffine.f.Factors where
  default := ⟨_, irreducible_f_modelW, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_modelW p.dvd

theorem coe_factor_modelW (p : modelW.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + C 201 * X ^ 2 + C (-574592) * X + C 134741824 := by
  rw [Subsingleton.elim p default]
  rfl

instance (p : modelW.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_modelW_eq (p : modelW.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 + 201 * AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      574592 * AdjoinRoot.root (p : ℚ[X]) + 134741824 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X]))
      (X ^ 3 + C 201 * X ^ 2 + C (-574592) * X + C 134741824 : ℚ[X]) = 0 := by
    rw [← coe_factor_modelW p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat] at h
  linear_combination h

/-- **The generator `θ = (3T² + 1675T − 1077360)/35912` of the field factor**, an integer of
minimal polynomial `X³ + X − 4` that generates the field (`T = −201θ² − 268θ − 201`). -/
theorem exists_generator_modelW (p : modelW.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 + X - 4 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = (3 * AdjoinRoot.root (p : ℚ[X]) ^ 2 +
        1675 * AdjoinRoot.root (p : ℚ[X]) - 1077360) / 35912 := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_modelW_eq p
  have hri : _root_.IsIntegral ℤ ((3 * r ^ 2 + 1675 * r - 1077360) / 35912) :=
    ⟨X ^ 3 + X - 4, by monicity!, by
      rw [← aeval_def]
      simp only [map_add, map_sub, map_pow, aeval_X, map_ofNat]
      linear_combination (27 / 46314691670528 * r ^ 3 + 297 / 345632027392 * r ^ 2 +
        819 / 10317373952 * r - 1931 / 9624416) * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨(3 * r ^ 2 + 1675 * r - 1077360) / 35912, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = (3 * r ^ 2 + 1675 * r - 1077360) / 35912 := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 + X - 4 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination (27 / 46314691670528 * r ^ 3 + 297 / 345632027392 * r ^ 2 +
        819 / 10317373952 * r - 1931 / 9624416) * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic436_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = aeval (θ : AdjoinRoot (p : ℚ[X])) (-201 * X ^ 2 - 268 * X - 201 : ℚ[X]) := by
      simp only [map_sub, map_mul, map_pow, aeval_X, map_neg, map_ofNat, hθ]
      linear_combination (27 / 19248832 * r + 369 / 287296) * hr
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Polynomial.aeval_mem_adjoin_singleton ℚ _

/-- The generator `θ` of the field factor, chosen once. -/
noncomputable def thetaW (p : modelW.toAffine.f.Factors) : 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (exists_generator_modelW p).choose

theorem minpoly_thetaW (p : modelW.toAffine.f.Factors) :
    minpoly ℤ (thetaW p) = X ^ 3 + X - 4 :=
  (exists_generator_modelW p).choose_spec.1

theorem adjoin_thetaW (p : modelW.toAffine.f.Factors) :
    Algebra.adjoin ℚ {(thetaW p : AdjoinRoot (p : ℚ[X]))} = ⊤ :=
  (exists_generator_modelW p).choose_spec.2.1

theorem coe_thetaW (p : modelW.toAffine.f.Factors) :
    (thetaW p : AdjoinRoot (p : ℚ[X])) = (3 * AdjoinRoot.root (p : ℚ[X]) ^ 2 +
      1675 * AdjoinRoot.root (p : ℚ[X]) - 1077360) / 35912 :=
  (exists_generator_modelW p).choose_spec.2.2

/-! ### 2. The factor ring and the places `2`, `67`, `109` -/

/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_modelW (p : modelW.toAffine.f.Factors) :
    IsIntegralClosure (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivW (p : modelW.toAffine.f.Factors) :
    modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivW (p : modelW.toAffine.f.Factors)
    (b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (factorEquivW p b) =
      algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- The places `2`, `67` and `109` of `ℚ`. -/
def placesW : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (2 : 𝓞 ℚ) ∈ v.asIdeal ∨ (109 : 𝓞 ℚ) ∈ v.asIdeal ∨ (67 : 𝓞 ℚ) ∈ v.asIdeal}

theorem valuation_natCast_of_notMem_placesW {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ placesW)
    (n : ℕ) [n.AtLeastTwo] (hn : n = 2 ∨ n = 109 ∨ n = 67) :
    v.valuation ℚ (OfNat.ofNat n) = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) n, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro h
  apply hv
  rcases hn with rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Every 2-Selmer class of `W` is unramified outside `{2, 67, 109}`. -/
theorem selmerGroup₂_modelW_le_selmerGroupA {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      modelW.toAffine.selmerGroupA (𝓞 ℚ) placesW := by
  refine modelW.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesW) ?_ ?_ ?_ ?_
  · intro v _
    change v.valuation ℚ 201 ≤ 1
    rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 201, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 201
  · intro v _
    change v.valuation ℚ (-574592) ≤ 1
    rw [Valuation.map_neg, ← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 574592, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 574592
  · intro v _
    change v.valuation ℚ 134741824 ≤ 1
    rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 134741824, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 134741824
  · intro v hv
    rw [discr_f_modelW, Valuation.map_neg, map_mul, map_mul, map_pow, map_pow,
      valuation_natCast_of_notMem_placesW hv 2 (by norm_num),
      valuation_natCast_of_notMem_placesW hv 67 (by norm_num),
      valuation_natCast_of_notMem_placesW hv 109 (by norm_num)]
    simp

/-! ### 3. The two primes above 2 and the element `π` -/

section TwoAdic

variable (p : modelW.toAffine.f.Factors)

theorem mem_span_symm_iff (π : 𝓞 (AdjoinRoot (p : ℚ[X])))
    (b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    b ∈ Ideal.span {(factorEquivW p).symm π} ↔ factorEquivW p b ∈ Ideal.span {π} := by
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨factorEquivW p c, by rw [hc, map_mul, RingEquiv.apply_symm_apply]⟩
  · rintro ⟨c, hc⟩
    exact ⟨(factorEquivW p).symm c, by
      rw [← (factorEquivW p).symm_apply_apply b, hc, map_mul]⟩

theorem map_span_symm (π : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
    (Ideal.span {π}).map (factorEquivW p).symm = Ideal.span {(factorEquivW p).symm π} := by
  rw [Ideal.map_span, Set.image_singleton]

/-- The prime of the factor ring generated by (the preimage of) a generator of a maximal
ideal of `𝓞 K`. -/
noncomputable def primeOfMax (π : 𝓞 (AdjoinRoot (p : ℚ[X])))
    (hπ : (Ideal.span {π} : Ideal (𝓞 (AdjoinRoot (p : ℚ[X])))).IsMaximal) (h0 : π ≠ 0) :
    HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) where
  asIdeal := Ideal.span {(factorEquivW p).symm π}
  isPrime := by
    rw [← map_span_symm]
    have := hπ.isPrime
    exact Ideal.map_isPrime_of_equiv _
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    exact h0 (by simpa using congrArg (factorEquivW p) h)

theorem p1_ne_zero : thetaW p - 1 ≠ 0 := fun h ↦ by
  have hN := Cubic436.norm_p1 (minpoly_thetaW p) (adjoin_thetaW p)
  rw [h, Algebra.norm_zero] at hN
  exact absurd hN (by norm_num)

theorem p2_ne_zero : 2 * thetaW p ^ 2 + 3 * thetaW p + 6 ≠ 0 := fun h ↦ by
  have hN := Cubic436.norm_p2 (minpoly_thetaW p) (adjoin_thetaW p)
  rw [h, Algebra.norm_zero] at hN
  exact absurd hN (by norm_num)

/-- The prime `𝔭₁ = (θ − 1)` above 2, ramified: `(2) = 𝔭₁² 𝔭₂`. -/
noncomputable def p₁ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeOfMax p (thetaW p - 1) (Cubic436.isMaximal_span_p1 (minpoly_thetaW p) (adjoin_thetaW p))
    (p1_ne_zero p)

/-- The prime `𝔭₂ = (2θ² + 3θ + 6)` above 2. -/
noncomputable def p₂ : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :=
  primeOfMax p (2 * thetaW p ^ 2 + 3 * thetaW p + 6)
    (Cubic436.isMaximal_span_p2 (minpoly_thetaW p) (adjoin_thetaW p)) (p2_ne_zero p)

/-- **The primes above 2** are `𝔭₁` and `𝔭₂`. -/
theorem eq_p₁_or_p₂_of_two_mem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h2w : (2 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal) :
    w = p₁ p ∨ w = p₂ p := by
  let e := factorEquivW p
  have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
    have h := Ideal.mem_map_of_mem e h2w
    rwa [map_ofNat] at h
  have hback : ∀ π : 𝓞 (AdjoinRoot (p : ℚ[X])), w.asIdeal.map e = Ideal.span {π} →
      w.asIdeal = Ideal.span {e.symm π} := fun π h ↦ by
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm π} := by rw [h, map_span_symm]
  rcases Cubic436.eq_span_p1_or_p2_of_two_mem (minpoly_thetaW p) (adjoin_thetaW p) hP h2 with
    h | h
  · exact Or.inl (HeightOneSpectrum.ext (hback _ h))
  · exact Or.inr (HeightOneSpectrum.ext (hback _ h))

theorem p2_notMem_p₁ :
    (factorEquivW p).symm (2 * thetaW p ^ 2 + 3 * thetaW p + 6) ∉ (p₁ p).asIdeal := by
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  change _ ∉ Ideal.span {(factorEquivW p).symm (thetaW p - 1)}
  rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
  intro hmem
  exact Cubic436.span_p1_ne_span_p2 hmin hgen ((Cubic436.isMaximal_span_p2 hmin hgen).eq_of_le
    (Cubic436.isMaximal_span_p1 hmin hgen).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hmem)).symm

theorem p1_notMem_p₂ : (factorEquivW p).symm (thetaW p - 1) ∉ (p₂ p).asIdeal := by
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  change _ ∉ Ideal.span {(factorEquivW p).symm (2 * thetaW p ^ 2 + 3 * thetaW p + 6)}
  rw [mem_span_symm_iff, RingEquiv.apply_symm_apply]
  intro hmem
  exact Cubic436.span_p1_ne_span_p2 hmin hgen ((Cubic436.isMaximal_span_p1 hmin hgen).eq_of_le
    (Cubic436.isMaximal_span_p2 hmin hgen).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hmem))

/-- **The parity at the primes above 2.** For a unit of square norm, `v_{𝔭₁} + v_{𝔭₂}` is even:
both primes have norm 2, so the 2-adic valuation of the norm is `v_{𝔭₁} + v_{𝔭₂}`
(`ShaTwo19.additive_eq_of_two_primes`). -/
theorem two_dvd_add_of_isSquare (u : (AdjoinRoot (p : ℚ[X]))ˣ)
    (hN : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd ((p₁ p).valuationOfNeZero u) +
      Multiplicative.toAdd ((p₂ p).valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  let e := factorEquivW p
  have he : ∀ b : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p,
      algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b =
        ((e b : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) :=
    fun b ↦ (algebraMap_factorEquivW p b).symm
  have hval2 : padicValRat 2 (2 : ℚ) = 1 := by
    have h := padicValRat.self (p := 2) (by norm_num)
    simpa using h
  have hNorm := additive_eq_of_two_primes (L := AdjoinRoot (p : ℚ[X])) (p₁ p) (p₂ p) rfl rfl
    (p2_notMem_p₁ p) (p1_notMem_p₂ p)
    (ν := fun x ↦ padicValRat 2 (Algebra.norm ℚ x)) (c₁ := 1) (c₂ := 1)
    (fun x y hx hy ↦ by
      simp only [map_mul]
      exact padicValRat.mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy))
    (by
      rw [he, RingEquiv.apply_symm_apply, ← Algebra.coe_norm_int, Cubic436.norm_p1 hmin hgen]
      push_cast
      exact hval2)
    (by
      rw [he, RingEquiv.apply_symm_apply, ← Algebra.coe_norm_int, Cubic436.norm_p2 hmin hgen]
      push_cast
      exact hval2)
    (fun a ha₁ ha₂ ↦ by
      rw [he, ← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
      refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
      exact (Int.not_even_iff_odd.mpr (Cubic436.odd_norm_of_notMem_primesAboveTwo hmin hgen
        (fun h' ↦ ha₁ ((mem_span_symm_iff p _ a).mpr h'))
        (fun h' ↦ ha₂ ((mem_span_symm_iff p _ a).mpr h'))))
        (even_iff_two_dvd.mpr (by exact_mod_cast h)))
    u
  have hNsq : Even (padicValRat 2 (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) := by
    obtain ⟨q, hq⟩ := hN
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact (Algebra.norm_ne_zero_iff.mpr u.ne_zero) (by rw [hq, mul_zero])
    rw [hq, padicValRat.mul hq0 hq0]
    exact ⟨_, rfl⟩
  rw [hNorm] at hNsq
  obtain ⟨a, ha⟩ := hNsq
  exact ⟨-a, by linarith⟩

/-- `π = (θ − 1)(2θ² + 3θ + 6) = θ² + θ + 2`, of norm 4, as a unit of the field factor. -/
noncomputable def piK : (AdjoinRoot (p : ℚ[X]))ˣ :=
  Units.mk0 (((thetaW p - 1) * (2 * thetaW p ^ 2 + 3 * thetaW p + 6) :
    𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X]))
    (RingOfIntegers.coe_ne_zero_iff.mpr (mul_ne_zero (p1_ne_zero p) (p2_ne_zero p)))

theorem coe_piK : (piK p : AdjoinRoot (p : ℚ[X])) =
    (thetaW p : AdjoinRoot (p : ℚ[X])) ^ 2 + (thetaW p : AdjoinRoot (p : ℚ[X])) + 2 := by
  have h := congrArg (fun x : 𝓞 (AdjoinRoot (p : ℚ[X])) ↦ (x : AdjoinRoot (p : ℚ[X])))
    (Cubic436.generator_eq (minpoly_thetaW p))
  simp only [map_add, map_sub, map_pow, map_ofNat, map_zero] at h
  change ((thetaW p : AdjoinRoot (p : ℚ[X])) - 1) *
    (2 * (thetaW p : AdjoinRoot (p : ℚ[X])) ^ 2 + 3 * (thetaW p : AdjoinRoot (p : ℚ[X])) + 6) = _
  linear_combination 2 * h

/-- `N(π) = N(θ − 1) N(2θ² + 3θ + 6) = 4`. -/
theorem norm_piK : Algebra.norm ℚ (piK p : AdjoinRoot (p : ℚ[X])) = 4 := by
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  change Algebra.norm ℚ (((thetaW p - 1 : 𝓞 (AdjoinRoot (p : ℚ[X]))) : AdjoinRoot (p : ℚ[X])) *
    ((2 * thetaW p ^ 2 + 3 * thetaW p + 6 : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 4
  rw [map_mul, ← Algebra.coe_norm_int, ← Algebra.coe_norm_int, Cubic436.norm_p1 hmin hgen,
    Cubic436.norm_p2 hmin hgen]
  norm_num

theorem piK_eq_algebraMap : (piK p : AdjoinRoot (p : ℚ[X])) =
    algebraMap (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X]))
      ((factorEquivW p).symm (thetaW p - 1) *
        (factorEquivW p).symm (2 * thetaW p ^ 2 + 3 * thetaW p + 6)) := by
  rw [← algebraMap_factorEquivW, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  rfl

/-- `v_{𝔭₁}(π) = 1` (as an additive valuation, `−1` in `valuationOfNeZero`). -/
theorem valuation_piK_p₁ : Multiplicative.toAdd ((p₁ p).valuationOfNeZero (piK p)) = -1 := by
  have h0 : (factorEquivW p).symm (thetaW p - 1) ≠ 0 := by
    rw [Ne, RingEquiv.map_eq_zero_iff]
    exact p1_ne_zero p
  have hv : (p₁ p).valuation (AdjoinRoot (p : ℚ[X])) (piK p : AdjoinRoot (p : ℚ[X])) =
      WithZero.exp (-1 : ℤ) := by
    rw [piK_eq_algebraMap, map_mul, map_mul, (p₁ p).valuation_of_algebraMap,
      (p₁ p).intValuation_singleton h0 rfl,
      ((p₁ p).valuation_eq_one_iff_notMem (K := AdjoinRoot (p : ℚ[X]))).mpr (p2_notMem_p₁ p),
      mul_one]
  have hm : (((p₁ p).valuationOfNeZero (piK p) : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) =
      WithZero.exp (Multiplicative.toAdd ((p₁ p).valuationOfNeZero (piK p))) := rfl
  rw [← (p₁ p).valuationOfNeZero_eq (piK p), hm, WithZero.exp_inj] at hv
  exact hv

/-- `v_{𝔭₂}(π) = 1`. -/
theorem valuation_piK_p₂ : Multiplicative.toAdd ((p₂ p).valuationOfNeZero (piK p)) = -1 := by
  have h0 : (factorEquivW p).symm (2 * thetaW p ^ 2 + 3 * thetaW p + 6) ≠ 0 := by
    rw [Ne, RingEquiv.map_eq_zero_iff]
    exact p2_ne_zero p
  have hv : (p₂ p).valuation (AdjoinRoot (p : ℚ[X])) (piK p : AdjoinRoot (p : ℚ[X])) =
      WithZero.exp (-1 : ℤ) := by
    rw [piK_eq_algebraMap, map_mul, map_mul,
      ((p₂ p).valuation_eq_one_iff_notMem (K := AdjoinRoot (p : ℚ[X]))).mpr (p1_notMem_p₂ p),
      one_mul, (p₂ p).valuation_of_algebraMap, (p₂ p).intValuation_singleton h0 rfl]
  have hm : (((p₂ p).valuationOfNeZero (piK p) : Multiplicative ℤ) :
      WithZero (Multiplicative ℤ)) =
      WithZero.exp (Multiplicative.toAdd ((p₂ p).valuationOfNeZero (piK p))) := rfl
  rw [← (p₂ p).valuationOfNeZero_eq (piK p), hm, WithZero.exp_inj] at hv
  exact hv

/-- `π` is a unit at every prime not above 2: `(θ − 1) π = 2`. -/
theorem valuation_piK_of_two_notMem
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : (2 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∉ w.asIdeal) :
    Multiplicative.toAdd (w.valuationOfNeZero (piK p)) = 0 := by
  have hmin := minpoly_thetaW p
  have hnot : (factorEquivW p).symm (thetaW p - 1) *
      (factorEquivW p).symm (2 * thetaW p ^ 2 + 3 * thetaW p + 6) ∉ w.asIdeal := by
    intro hmem
    apply hw
    have h2eq : (2 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) =
        (factorEquivW p).symm (thetaW p - 1) * ((factorEquivW p).symm (thetaW p - 1) *
          (factorEquivW p).symm (2 * thetaW p ^ 2 + 3 * thetaW p + 6)) := by
      apply (factorEquivW p).injective
      simp only [map_ofNat, map_mul, RingEquiv.apply_symm_apply]
      linear_combination -(2 * thetaW p - 1) * Cubic436.generator_eq hmin
    rw [h2eq]
    exact w.asIdeal.mul_mem_left _ hmem
  have hv : w.valuation (AdjoinRoot (p : ℚ[X])) (piK p : AdjoinRoot (p : ℚ[X])) =
      WithZero.exp (0 : ℤ) := by
    rw [piK_eq_algebraMap, (w.valuation_eq_one_iff_notMem (K := AdjoinRoot (p : ℚ[X]))).mpr hnot]
    rfl
  have hm : ((w.valuationOfNeZero (piK p) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero (piK p))) := rfl
  rw [← w.valuationOfNeZero_eq (piK p), hm, WithZero.exp_inj] at hv
  exact hv

end TwoAdic

/-- The norm condition, componentwise, in the single field factor. -/
theorem isSquare_norm_projFactor_modelW (u : modelW.toAffine.Aˣ)
    (hN : modelW.toAffine.normM (u : modelW.toAffine.M) = 1)
    (p : modelW.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor modelW.toAffine.f_ne_zero
      modelW.toAffine.squarefree_f p (u : modelW.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor modelW.toAffine.f_ne_zero
    modelW.toAffine.squarefree_f (u : modelW.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

end TauTrack.RankTwoTwist.P109m67.Descent
