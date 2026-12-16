/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.ShaTwo19
import TauTrack.RankTwoTwist.P19m83.Curve

/-!
# The 2-descent for `E = 19a1 ⊗ χ₋₈₃`: the model and its cubic field

The change of variables `X = 4x + 112`, `Y = 8y + 4` carries
`E : y² + y = x³ + x² − 64297x + 6654710` to the characteristic-`≠ 2` normal form
`W : Y² = f(X) = X³ − 332X² − 992016X + 539766928` (`varW_smul`, `pointEquivW`). Since
`f(X) = 166³ g(X/166)` with `g = X³ − 2X² − 36X + 118` the cubic of `ShaTwo19.modelM19` (the twist
of `19a1` by `−8`), `W` is the twist of `modelM19` by `166`, and its étale algebra
`A = ℚ[T]⧸(f)` is again the cubic field `K` of discriminant `−76` of `GenusOneBSD.Cubic76`:
`θ = (2T² + 747T − 1653360)/261782` is an integer of minimal polynomial `X³ + 2X² + 4X + 2`
generating it, with `T = −664θ² − 830θ − 1328` (`exists_generator_modelW`).

* `selmerGroup₂_modelW_le_selmerGroupA`: every 2-Selmer class is unramified outside
  `{2, 19, 83}` (TauCeti; `disc f = −2⁸ · 19³ · 83⁶`).
* `two_dvd_of_two_mem_W`: at the prime `(θ)` above 2 (`(2) = (θ)³`), square norm alone forces
  even valuation; the argument is that of `ShaTwo19.two_dvd_of_two_mem`.

The descent follows Cassels' and Cremona's treatment of 2-descent by the cubic algebra
`ℚ[T]⧸(f)`, in the form of `TwistFamily.ShaTwo19` and `S51.Rank389Exact`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.GenusOneBSD
open TauCeti.NumberField (IntegralPrimitiveElement)
open scoped NumberField

namespace TauTrack.RankTwoTwist.P19m83.Descent

/-! ### 1. The model `Y² = X³ − 332X² − 992016X + 539766928` -/

/-- The model `W : Y² = f(X) = X³ − 332X² − 992016X + 539766928` of `E`. -/
abbrev modelW : WeierstrassCurve ℚ := ⟨0, -332, 0, -992016, 539766928⟩

instance : modelW.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_modelW : modelW.Δ = -(2 ^ 12 * 19 ^ 3 * 83 ^ 6) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : modelW.IsElliptic := by
  rw [isElliptic_iff, Δ_modelW]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `x = X/4 − 28`, `y = Y/8 − 1/2` from `E` to `W`. -/
noncomputable def varW : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), -28, 0, -1 / 2⟩

theorem varW_smul : varW • EQ = modelW := by
  ext <;> simp [varW, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

/-- The points of `W` and of `E` correspond under `x = X/4 − 28`, `y = Y/8 − 1/2`. -/
noncomputable def pointEquivW : modelW.toAffine.Point ≃+ EQ.toAffine.Point := by
  rw [← varW_smul]
  exact Point.addEquivVariableChange EQ varW

theorem f_modelW :
    modelW.toAffine.f = X ^ 3 + C (-332) * X ^ 2 + C (-992016) * X + C 539766928 := rfl

theorem eval_f_modelW (x : ℚ) :
    modelW.toAffine.f.eval x = x ^ 3 - 332 * x ^ 2 - 992016 * x + 539766928 := by
  rw [f_modelW]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- `disc f = −2⁸ · 19³ · 83⁶`. -/
theorem discr_f_modelW : modelW.toAffine.f.discr = -(2 ^ 8 * 19 ^ 3 * 83 ^ 6) := by
  rw [f_modelW, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-- `f` has no rational root: `(2x² + 207x − 126960)/20102` would be a root of
`X³ + 2X² + 4X + 2`. -/
theorem eval_f_modelW_ne_zero (x : ℚ) : modelW.toAffine.f.eval x ≠ 0 := by
  rw [eval_f_modelW]
  intro hx
  have hroot : IsRoot (X ^ 3 + 2 * X ^ 2 + 4 * X + 2 : ℚ[X])
      ((2 * x ^ 2 + 747 * x - 1653360) / 261782) := by
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat]
    linear_combination (1 / 2242484020937971 * x ^ 3 + 35 / 54035759540674 * x ^ 2 -
      189 / 1302066494956 * x - 11359 / 31375096264) * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic76_rat hroot)
  have h3 : (X ^ 3 + 2 * X ^ 2 + 4 * X + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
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
    (p : ℚ[X]) = X ^ 3 + C (-332) * X ^ 2 + C (-992016) * X + C 539766928 := by
  rw [Subsingleton.elim p default]
  rfl

instance (p : modelW.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_modelW_eq (p : modelW.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 - 332 * AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      992016 * AdjoinRoot.root (p : ℚ[X]) + 539766928 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X]))
      (X ^ 3 + C (-332) * X ^ 2 + C (-992016) * X + C 539766928 : ℚ[X]) = 0 := by
    rw [← coe_factor_modelW p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat] at h
  linear_combination h

/-- **The generator `θ = (2T² + 747T − 1653360)/261782` of the field factor**, an integer of
minimal polynomial `X³ + 2X² + 4X + 2` that generates the field (`T = −664θ² − 830θ − 1328`). -/
theorem exists_generator_modelW (p : modelW.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 + 2 * X ^ 2 + 4 * X + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = (2 * AdjoinRoot.root (p : ℚ[X]) ^ 2 +
        747 * AdjoinRoot.root (p : ℚ[X]) - 1653360) / 261782 := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_modelW_eq p
  have hri : _root_.IsIntegral ℤ ((2 * r ^ 2 + 747 * r - 1653360) / 261782) :=
    ⟨X ^ 3 + 2 * X ^ 2 + 4 * X + 2, by monicity!, by
      rw [← aeval_def]
      simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]
      linear_combination (1 / 2242484020937971 * r ^ 3 + 35 / 54035759540674 * r ^ 2 -
        189 / 1302066494956 * r - 11359 / 31375096264) * hr⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨(2 * r ^ 2 + 747 * r - 1653360) / 261782, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = (2 * r ^ 2 + 747 * r - 1653360) / 261782 := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 + 2 * X ^ 2 + 4 * X + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      linear_combination (1 / 2242484020937971 * r ^ 3 + 35 / 54035759540674 * r ^ 2 -
        189 / 1302066494956 * r - 11359 / 31375096264) * hr
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic76_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = aeval (θ : AdjoinRoot (p : ℚ[X])) (-664 * X ^ 2 - 830 * X - 1328 : ℚ[X]) := by
      simp only [map_sub, map_mul, map_pow, aeval_X, map_neg, map_ofNat, hθ]
      linear_combination (8 / 206415107 * r + 104 / 2486929) * hr
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Polynomial.aeval_mem_adjoin_singleton ℚ _

/-- The generator `θ` of the field factor, chosen once. -/
noncomputable def thetaW (p : modelW.toAffine.f.Factors) : 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (exists_generator_modelW p).choose

theorem minpoly_thetaW (p : modelW.toAffine.f.Factors) :
    minpoly ℤ (thetaW p) = X ^ 3 + 2 * X ^ 2 + 4 * X + 2 :=
  (exists_generator_modelW p).choose_spec.1

theorem adjoin_thetaW (p : modelW.toAffine.f.Factors) :
    Algebra.adjoin ℚ {(thetaW p : AdjoinRoot (p : ℚ[X]))} = ⊤ :=
  (exists_generator_modelW p).choose_spec.2.1

theorem coe_thetaW (p : modelW.toAffine.f.Factors) :
    (thetaW p : AdjoinRoot (p : ℚ[X])) = (2 * AdjoinRoot.root (p : ℚ[X]) ^ 2 +
      747 * AdjoinRoot.root (p : ℚ[X]) - 1653360) / 261782 :=
  (exists_generator_modelW p).choose_spec.2.2

/-! ### 2. The factor ring and the places `2`, `19`, `83` -/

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

/-- The places `2`, `19` and `83` of `ℚ`. -/
def placesW : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (2 : 𝓞 ℚ) ∈ v.asIdeal ∨ (19 : 𝓞 ℚ) ∈ v.asIdeal ∨ (83 : 𝓞 ℚ) ∈ v.asIdeal}

theorem valuation_natCast_of_notMem_placesW {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ placesW)
    (n : ℕ) [n.AtLeastTwo] (hn : n = 2 ∨ n = 19 ∨ n = 83) :
    v.valuation ℚ (OfNat.ofNat n) = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) n, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro h
  apply hv
  rcases hn with rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Every 2-Selmer class of `W` is unramified outside `{2, 19, 83}`. -/
theorem selmerGroup₂_modelW_le_selmerGroupA {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    modelW.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤
      modelW.toAffine.selmerGroupA (𝓞 ℚ) placesW := by
  refine modelW.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesW) ?_ ?_ ?_ ?_
  · intro v _
    change v.valuation ℚ (-332) ≤ 1
    rw [Valuation.map_neg, ← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 332, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 332
  · intro v _
    change v.valuation ℚ (-992016) ≤ 1
    rw [Valuation.map_neg, ← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 992016, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 992016
  · intro v _
    change v.valuation ℚ 539766928 ≤ 1
    rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 539766928, v.valuation_of_algebraMap]
    exact v.intValuation_le_one 539766928
  · intro v hv
    rw [discr_f_modelW, Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, map_pow,
      valuation_natCast_of_notMem_placesW hv 2 (by norm_num),
      valuation_natCast_of_notMem_placesW hv 19 (by norm_num),
      valuation_natCast_of_notMem_placesW hv 83 (by norm_num)]
    simp

/-- **The parity at the prime above 2**, for a class of square norm (`(θ)` is the only prime above
2, of norm 2); the argument of `ShaTwo19.two_dvd_of_two_mem`. -/
theorem two_dvd_of_two_mem_W (p : modelW.toAffine.f.Factors)
    (w : HeightOneSpectrum (modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h2w : (2 : modelW.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmin := minpoly_thetaW p
  have hgen := adjoin_thetaW p
  set θ := thetaW p
  let e := factorEquivW p
  have he := algebraMap_factorEquivW p
  have hθw : w.asIdeal = Ideal.span {e.symm θ} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic76.eq_span_generator_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm θ} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.S51.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ (θ : AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic76.norm_generator hmin hgen,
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
    exact (Int.not_even_iff_odd.mpr (Cubic76.odd_norm_of_notMem_span_generator hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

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

end TauTrack.RankTwoTwist.P19m83.Descent
