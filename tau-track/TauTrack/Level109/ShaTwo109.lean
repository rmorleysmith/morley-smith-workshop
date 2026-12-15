/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level109.Cubic436
import TauTrack.Level109.Modularity109
import TauTrack.S51.Rank389Exact
import TauTrack.S51.ShaTwo
import TauTrack.S52.ParityObstruction
import TauTrack.S56.ShaTransfer
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The 2-Selmer group of `109a1` is trivial, rank 0, and `Ш(109a1)[2] = 0`

`109a1 : y² + xy = x³ − x² − 8x − 7` (`Δ = −109`). Completing the square `y ↦ y − x/2` gives
`curve109a1Model : y² = f(x) = x³ − (3/4) x² − 8 x − 7`, with `discr f = −109 / 16`.
The element `t = 6 T² − (25/2) T − 30` satisfies `t³ + t − 4 = 0` (`Cubic436`: class number 1,
unit rank 1, `(2) = 𝔭₁² 𝔭₂` with `𝔭₁ = (t − 1)` and `𝔭₂ = (2t² + 3t + 6)` of norm 2) and
`4 T = 3 t² + 4 t + 3`.

* Two-prime parity at 2: for any `m = [u] ∈ Sel₂`, `v₂(N u) = −(v_{𝔭₁}(u) + v_{𝔭₂}(u))` is even,
  so either `m ∈ A(∅, 2)` or `m · [π] ∈ A(∅, 2)` where `π = t² + t + 2 = (t − 1)(2t² + 3t + 6)`
  (`N(π) = 4`).
* Since `#A(∅, 2) = 4` and `normM (−1) ≠ 1`, `ker(normM | A(∅, 2)) = {1, [η]}` where
  `η = t² − 5t + 5` (`N(η) = 1`), so `Sel₂ ⊆ {1, [η], [π], [π·η]}`.
* Local 2-adic obstruction modulo 8 (`reductionModEight : ℤ₂ →+* ZMod 8`) kills all three
  nontrivial classes `[η]`, `[π]`, `[π·η]` simultaneously on `O`, `x − T`, and the 2-torsion
  root `x − T + fCofactor x` in `ℚ₂` (where `4x ≡ 3 (mod 8)`).
* `selmerGroup₂_curve109a1Model_eq_bot`, `finrank_point_E109Q`, `sha_torsionBy_two_E109Q`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.S51 (placesAboveTwo valuation_two_of_notMem NormClass)
open scoped NumberField

namespace TauTrack.Level109

/-! ### The short model `y² = x³ − (3/4) x² − 8 x − 7` of `109a1` -/

/-- Short model `y² = x³ − (3/4) x² − 8 x − 7` of `109a1`. -/
abbrev curve109a1Model : WeierstrassCurve ℚ := ⟨0, -3 / 4, 0, -8, -7⟩

instance : curve109a1Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve109a1Model : curve109a1Model.Δ = -109 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve109a1Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve109a1Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `y ↦ y − x/2` (`u = 1, r = 0, s = −1/2, t = 0`). -/
def variableChange109 : VariableChange ℚ := ⟨1, 0, -1 / 2, 0⟩

theorem variableChange109_smul : variableChange109 • E109Q = curve109a1Model := by
  ext <;> simp [variableChange109, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, E109Q, curve109a1] <;> norm_num

theorem f_curve109a1Model :
    curve109a1Model.toAffine.f = X ^ 3 + C (-3 / 4) * X ^ 2 + C (-8) * X + C (-7) := by
  simp only [Affine.f, map_neg, map_ofNat]

theorem discr_f_curve109a1Model : curve109a1Model.toAffine.f.discr = -(109 / 16) := by
  rw [f_curve109a1Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-! ### Irreducibility of `X³ + X − 4` and `f`, and the integral generator `θ` -/

private theorem irreducible_map_cubic436 :
    Irreducible ((X ^ 3 + X - 4 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h5 := congrArg (Int.cast : ℤ → ZMod 5) hm
    push_cast [eval_add, eval_sub, eval_pow, eval_X, eval_ofNat] at h5
    generalize (m : ZMod 5) = y at h5
    revert y
    decide

theorem irreducible_cubic436_int : Irreducible (X ^ 3 + X - 4 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 + X - 4 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic436

theorem irreducible_cubic436_rat : Irreducible (X ^ 3 + X - 4 : ℚ[X]) := by
  simpa using irreducible_map_cubic436

theorem eval_f_curve109a1Model_ne_zero (x : ℚ) : curve109a1Model.toAffine.f.eval x ≠ 0 := by
  rw [f_curve109a1Model]
  intro hx
  have hx' : x ^ 3 - (3 / 4) * x ^ 2 - 8 * x - 7 = 0 := by
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
    linarith
  have hroot : IsRoot (X ^ 3 + X - 4 : ℚ[X]) (6 * x ^ 2 - (25 / 2) * x - 30) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_ofNat]
    linear_combination (216 * x ^ 3 - 1188 * x ^ 2 + (819 / 2) * x + 3862) * hx'
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic436_rat hroot)
  have h3 : (X ^ 3 + X - 4 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

theorem irreducible_f_curve109a1Model : Irreducible curve109a1Model.toAffine.f := by
  have hd : curve109a1Model.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_curve109a1Model_ne_zero x hx

noncomputable instance : Unique curve109a1Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve109a1Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve109a1Model p.dvd

theorem coe_factor_curve109a1Model (p : curve109a1Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + C (-3 / 4) * X ^ 2 + C (-8) * X + C (-7) := by
  rw [Subsingleton.elim p default]
  exact f_curve109a1Model

instance (p : curve109a1Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve109a1Model_eq (p : curve109a1Model.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 - (3 / 4 : ℚ) • AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      8 * AdjoinRoot.root (p : ℚ[X]) - 7 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X]))
      (X ^ 3 + C (-3 / 4) * X ^ 2 + C (-8) * X + C (-7) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve109a1Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def] at h ⊢
  have h1 : algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-3 / 4) =
      -algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (3 / 4) := by rw [← map_neg]; congr 1; ring
  have h2 : algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-8) = -8 := by simp
  have h3 : algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-7) = -7 := by simp
  rw [h1, h2, h3] at h
  linear_combination h

/-- **The integral generator `θ = 6 r² − (25/2) r − 30`** of `AdjoinRoot p`, with minimal
polynomial `X³ + X − 4` and inverse relation `4 r = 3 θ² + 4 θ + 3`. -/
theorem exists_generator_curve109a1Model (p : curve109a1Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 + X - 4 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) =
        6 * AdjoinRoot.root (p : ℚ[X]) ^ 2 -
          algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (25 / 2) * AdjoinRoot.root (p : ℚ[X]) - 30 := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr : 4 * r ^ 3 - 3 * r ^ 2 - 32 * r - 28 = 0 := by
    have h := root_factor_curve109a1Model_eq p
    rw [Algebra.smul_def] at h
    have h4 : (4 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (3 / 4) = 3 := by
      rw [← map_ofNat (algebraMap ℚ _) 4, ← map_mul]; norm_num
    linear_combination 4 * h + r ^ 2 * h4
  have h25 : (2 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (25 / 2) = 25 := by
    rw [← map_ofNat (algebraMap ℚ _) 2, ← map_mul]; norm_num
  set tVal : AdjoinRoot (p : ℚ[X]) :=
    6 * r ^ 2 - algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (25 / 2) * r - 30
  have htEq : tVal ^ 3 + tVal - 4 = 0 := by
    have h8 : 8 * (tVal ^ 3 + tVal - 4) = 0 := by
      have h2t : 2 * tVal = 12 * r ^ 2 - 25 * r - 60 := by
        dsimp only [tVal]
        linear_combination -r * h25
      have hcube : 8 * (tVal ^ 3 + tVal - 4) = (2 * tVal) ^ 3 + 4 * (2 * tVal) - 32 := by ring
      rw [hcube, h2t]
      linear_combination (432 * r ^ 3 - 2376 * r ^ 2 + 819 * r + 7724) * hr
    have h80 : (8 : AdjoinRoot (p : ℚ[X])) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h8).resolve_left h80
  have hri : _root_.IsIntegral ℤ tVal := ⟨X ^ 3 + X - 4, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_sub, map_pow, aeval_X, map_ofNat]
    exact htEq⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨tVal, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = tVal := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 + X - 4 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_pow, aeval_X, map_ofNat, hθ]
      exact htEq
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic436_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : 4 * r = 3 * tVal ^ 2 + 4 * tVal + 3 := by
      have h4eq : 4 * (3 * tVal ^ 2 + 4 * tVal + 3 - 4 * r) = 0 := by
        have h2t : 2 * tVal = 12 * r ^ 2 - 25 * r - 60 := by
          dsimp only [tVal]
          linear_combination -r * h25
        have hsq : 4 * (3 * tVal ^ 2 + 4 * tVal + 3 - 4 * r) =
            3 * (2 * tVal) ^ 2 + 8 * (2 * tVal) + 12 - 16 * r := by ring
        rw [hsq, h2t]
        linear_combination (108 * r - 369) * hr
      have h40 : (4 : AdjoinRoot (p : ℚ[X])) ≠ 0 := by norm_num
      have := (mul_eq_zero.mp h4eq).resolve_left h40
      linear_combination -this
    have hr_in : r = (3 / 4 : ℚ) • tVal ^ 2 + tVal + algebraMap ℚ _ (3 / 4) := by
      have h4 : (4 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (3 / 4) = 3 := by
        rw [← map_ofNat (algebraMap ℚ _) 4, ← map_mul]; norm_num
      have h40 : (4 : AdjoinRoot (p : ℚ[X])) ≠ 0 := by norm_num
      apply mul_left_cancel₀ h40
      rw [hrθ, Algebra.smul_def]
      linear_combination -(tVal ^ 2 + 1) * h4
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, hr_in]
    have hmem : tVal ∈ Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} :=
      Algebra.self_mem_adjoin_singleton ℚ _
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _
      (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hmem 2) _) hmem) (Subalgebra.algebraMap_mem _ _)

/-! ### Valuations outside 2 and factor-ring equivalence -/

theorem valuation_a₂_curve109a1Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve109a1Model.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ (-3 / 4) ≤ 1
  rw [div_eq_mul_inv, map_mul, Valuation.map_neg, map_inv₀,
    show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow, valuation_two_of_notMem hv, one_pow, inv_one,
    mul_one]
  have h3 : (3 : ℚ) = algebraMap (𝓞 ℚ) ℚ (3 : 𝓞 ℚ) := (map_ofNat _ 3).symm
  rw [h3]
  exact v.valuation_le_one (3 : 𝓞 ℚ)

theorem valuation_a₄_curve109a1Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve109a1Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ (-8) ≤ 1
  rw [Valuation.map_neg]
  have h8 : (8 : ℚ) = algebraMap (𝓞 ℚ) ℚ (8 : 𝓞 ℚ) := (map_ofNat _ 8).symm
  rw [h8]
  exact v.valuation_le_one (8 : 𝓞 ℚ)

theorem valuation_a₆_curve109a1Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve109a1Model.toAffine.a₆ ≤ 1 := by
  change v.valuation ℚ (-7) ≤ 1
  rw [Valuation.map_neg]
  have h7 : (7 : ℚ) = algebraMap (𝓞 ℚ) ℚ (7 : 𝓞 ℚ) := (map_ofNat _ 7).symm
  rw [h7]
  exact v.valuation_le_one (7 : 𝓞 ℚ)

theorem exp_neg_one_le_valuation_discr_curve109a1Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    WithZero.exp (-1) ≤ v.valuation ℚ curve109a1Model.toAffine.f.discr := by
  have hsq : Squarefree (109 : ℤ) :=
    Int.squarefree_natAbs.mp prime_109.squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curve109a1Model, Valuation.map_neg, div_eq_mul_inv, map_mul, map_inv₀,
    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem hv, one_pow, inv_one,
    mul_one]
  exact_mod_cast h

instance isIntegralClosure_factor_curve109a1Model (p : curve109a1Model.toAffine.f.Factors) :
    IsIntegralClosure (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

noncomputable def factorEquivCurve109a1Model (p : curve109a1Model.toAffine.f.Factors) :
    curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurve109a1Model (p : curve109a1Model.toAffine.f.Factors)
    (b : curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurve109a1Model p b) =
      algebraMap (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
        (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-! ### Two-prime parity at 2 in a Dedekind domain -/

section TwoPrimeParity

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra ℚ L] [FiniteDimensional ℚ L]

private theorem exists_pow_mul₂ (w₁ w₂ : HeightOneSpectrum B) {θ₁ θ₂ : B}
    (hθ₁ : w₁.asIdeal = Ideal.span {θ₁}) (hθ₂ : w₂.asIdeal = Ideal.span {θ₂})
    (h12 : θ₁ ∉ w₂.asIdeal) (h21 : θ₂ ∉ w₁.asIdeal)
    (hN₁ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₁)) = 1)
    (hN₂ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₂)) = 1)
    (hunit : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal →
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    {x : B} (hx : x ≠ 0) :
    ∃ k₁ k₂ : ℕ,
      w₁.valuation L (algebraMap B L x) = WithZero.exp (-(k₁ : ℤ)) ∧
      w₂.valuation L (algebraMap B L x) = WithZero.exp (-(k₂ : ℤ)) ∧
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L x)) = k₁ + k₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hθ₁0 : θ₁ ≠ 0 := by rintro rfl; exact w₁.ne_bot (by rw [hθ₁, Ideal.span_singleton_eq_bot])
  have hθ₂0 : θ₂ ≠ 0 := by rintro rfl; exact w₂.ne_bot (by rw [hθ₂, Ideal.span_singleton_eq_bot])
  have hθ₁u : ¬IsUnit θ₁ := fun hu ↦
    w₁.isPrime.ne_top (by rw [hθ₁, Ideal.span_singleton_eq_top]; exact hu)
  have hθ₂u : ¬IsUnit θ₂ := fun hu ↦
    w₂.isPrime.ne_top (by rw [hθ₂, Ideal.span_singleton_eq_top]; exact hu)
  obtain ⟨a₁, hx1, hna₁⟩ := (FiniteMultiplicity.of_not_isUnit hθ₁u hx).exists_eq_pow_mul_and_not_dvd
  set k₁ := multiplicity θ₁ x
  have ha₁1 : a₁ ∉ w₁.asIdeal := by rwa [hθ₁, Ideal.mem_span_singleton]
  have ha₁0 : a₁ ≠ 0 := fun h ↦ ha₁1 (h ▸ w₁.asIdeal.zero_mem)
  obtain ⟨a, ha12, hna₂⟩ := (FiniteMultiplicity.of_not_isUnit hθ₂u ha₁0).exists_eq_pow_mul_and_not_dvd
  set k₂ := multiplicity θ₂ a₁
  have ha2 : a ∉ w₂.asIdeal := by rwa [hθ₂, Ideal.mem_span_singleton]
  have ha1 : a ∉ w₁.asIdeal := fun h ↦ ha₁1 (by rw [ha12]; exact w₁.asIdeal.mul_mem_left _ h)
  have ha0 : a ≠ 0 := fun h ↦ ha1 (h ▸ w₁.asIdeal.zero_mem)
  have hxa : x = θ₁ ^ k₁ * (θ₂ ^ k₂ * a) := by rw [hx1, ha12]
  have hinj := IsFractionRing.injective B L
  have hθ₁L : algebraMap B L θ₁ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hθ₁0
  have hθ₂L : algebraMap B L θ₂ ≠ 0 := (map_ne_zero_iff _ hinj).mpr hθ₂0
  have haL : algebraMap B L a ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha0
  refine ⟨k₁, k₂, ?_, ?_, ?_⟩
  · rw [hxa, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow,
      w₁.valuation_of_algebraMap, w₁.intValuation_singleton hθ₁0 hθ₁,
      (w₁.valuation_eq_one_iff_notMem (K := L)).mpr h21, one_pow,
      (w₁.valuation_eq_one_iff_notMem (K := L)).mpr ha1, one_mul, mul_one, ← WithZero.exp_nsmul]
    simp
  · rw [hxa, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow,
      (w₂.valuation_eq_one_iff_notMem (K := L)).mpr h12, one_pow, one_mul,
      w₂.valuation_of_algebraMap, w₂.intValuation_singleton hθ₂0 hθ₂,
      (w₂.valuation_eq_one_iff_notMem (K := L)).mpr ha2, mul_one, ← WithZero.exp_nsmul]
    simp
  · have hN₁0 : Algebra.norm ℚ (algebraMap B L θ₁) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hθ₁L
    have hN₂0 : Algebra.norm ℚ (algebraMap B L θ₂) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hθ₂L
    have hNa : Algebra.norm ℚ (algebraMap B L a) ≠ 0 := Algebra.norm_ne_zero_iff.mpr haL
    rw [hxa, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow,
      padicValRat.mul (pow_ne_zero _ hN₁0) (mul_ne_zero (pow_ne_zero _ hN₂0) hNa),
      padicValRat.mul (pow_ne_zero _ hN₂0) hNa,
      padicValRat.pow _, padicValRat.pow _, hN₁, hN₂, hunit a ha1 ha2]
    simp

private theorem two_dvd_sum_valuationOfNeZero_of_isSquare (w₁ w₂ : HeightOneSpectrum B)
    {θ₁ θ₂ : B} (hθ₁ : w₁.asIdeal = Ideal.span {θ₁}) (hθ₂ : w₂.asIdeal = Ideal.span {θ₂})
    (h12 : θ₁ ∉ w₂.asIdeal) (h21 : θ₂ ∉ w₁.asIdeal)
    (hN₁ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₁)) = 1)
    (hN₂ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₂)) = 1)
    (hunit : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal →
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    (u : Lˣ) (hu : IsSquare (Algebra.norm ℚ (u : L))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w₁.valuationOfNeZero u) +
      Multiplicative.toAdd (w₂.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := B) (u : L)
  have hinj := IsFractionRing.injective B L
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyL : algebraMap B L y ≠ 0 := (map_ne_zero_iff _ hinj).mpr hy0
  have hxL : algebraMap B L x ≠ 0 := fun h ↦ by rw [h, zero_div] at hxy; exact u.ne_zero hxy.symm
  have hx0 : x ≠ 0 := fun h ↦ hxL (by rw [h, map_zero])
  have hmul : (u : L) * algebraMap B L y = algebraMap B L x := by rw [← hxy, div_mul_cancel₀ _ hyL]
  obtain ⟨i₁, i₂, hvi₁, hvi₂, hni⟩ := exists_pow_mul₂ w₁ w₂ hθ₁ hθ₂ h12 h21 hN₁ hN₂ hunit hx0
  obtain ⟨j₁, j₂, hvj₁, hvj₂, hnj⟩ := exists_pow_mul₂ w₁ w₂ hθ₁ hθ₂ h12 h21 hN₁ hN₂ hunit hy0
  have hNu : Algebra.norm ℚ (u : L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr u.ne_zero
  have hNy : Algebra.norm ℚ (algebraMap B L y) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hyL
  have hn : padicValRat 2 (Algebra.norm ℚ (u : L)) + (j₁ + j₂) = i₁ + i₂ := by
    rw [← hni, ← hnj, ← padicValRat.mul hNu hNy, ← map_mul, hmul]
  have hv₁ : Multiplicative.toAdd (w₁.valuationOfNeZero u) - (j₁ : ℤ) = -(i₁ : ℤ) := by
    have hv : w₁.valuation L (u : L) * WithZero.exp (-(j₁ : ℤ)) = WithZero.exp (-(i₁ : ℤ)) := by
      rw [← hvi₁, ← hvj₁, ← map_mul, hmul]
    have hm : ((w₁.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd (w₁.valuationOfNeZero u)) := rfl
    rw [← w₁.valuationOfNeZero_eq u, hm, ← WithZero.exp_add, WithZero.exp_inj] at hv
    linarith
  have hv₂ : Multiplicative.toAdd (w₂.valuationOfNeZero u) - (j₂ : ℤ) = -(i₂ : ℤ) := by
    have hv : w₂.valuation L (u : L) * WithZero.exp (-(j₂ : ℤ)) = WithZero.exp (-(i₂ : ℤ)) := by
      rw [← hvi₂, ← hvj₂, ← map_mul, hmul]
    have hm : ((w₂.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd (w₂.valuationOfNeZero u)) := rfl
    rw [← w₂.valuationOfNeZero_eq u, hm, ← WithZero.exp_add, WithZero.exp_inj] at hv
    linarith
  obtain ⟨r, hr⟩ := hu
  have hr0 : r ≠ 0 := fun h ↦ hNu (by rw [hr, h, mul_zero])
  have h2sq : padicValRat 2 (Algebra.norm ℚ (u : L)) = 2 * padicValRat 2 r := by
    rw [hr, padicValRat.mul hr0 hr0]; ring
  exact ⟨-padicValRat 2 r, by linarith⟩

end TwoPrimeParity

/-! ### The elements `tA`, `η = tA² − 5 tA + 5`, `π = tA² + tA + 2` in `W.A` -/

section UnitsInA

local notation "𝐀" => curve109a1Model.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve109a1Model.toAffine.f

theorem root_A_curve109a1Model_eq : 4 * 𝐓 ^ 3 - 3 * 𝐓 ^ 2 - 32 * 𝐓 - 28 = 0 := by
  have h : aeval 𝐓 (X ^ 3 + C (-3 / 4) * X ^ 2 + C (-8) * X + C (-7) : ℚ[X]) = 0 := by
    rw [← f_curve109a1Model]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
  have h1 : (4 : 𝐀) * algebraMap ℚ 𝐀 (-3 / 4) = -3 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul, show (4 : ℚ) * (-3 / 4) = -3 by norm_num,
      map_neg, map_ofNat]
  have h2 : algebraMap ℚ 𝐀 (-8) = -8 := by simp only [map_neg, map_ofNat]
  have h3 : algebraMap ℚ 𝐀 (-7) = -7 := by simp only [map_neg, map_ofNat]
  rw [h2, h3] at h
  linear_combination 4 * h - 𝐓 ^ 2 * h1

/-- The integral generator `tA = 6 T² − (25/2) T − 30 ∈ W.A`. -/
noncomputable def tA109 : 𝐀 := 6 * 𝐓 ^ 2 - algebraMap ℚ 𝐀 (25 / 2) * 𝐓 - 30

theorem tA109_cube : tA109 ^ 3 + tA109 - 4 = 0 := by
  have h25 : (2 : 𝐀) * algebraMap ℚ 𝐀 (25 / 2) = 25 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul]
    rw [show (2 : ℚ) * (25 / 2) = 25 by norm_num, map_ofNat]
  have h2t : 2 * tA109 = 12 * 𝐓 ^ 2 - 25 * 𝐓 - 60 := by
    dsimp only [tA109]; linear_combination -𝐓 * h25
  have h8 : 8 * (tA109 ^ 3 + tA109 - 4) = 0 := by
    have hc : 8 * (tA109 ^ 3 + tA109 - 4) = (2 * tA109) ^ 3 + 4 * (2 * tA109) - 32 := by ring
    rw [hc, h2t]
    linear_combination (432 * 𝐓 ^ 3 - 2376 * 𝐓 ^ 2 + 819 * 𝐓 + 7724) * root_A_curve109a1Model_eq
  have h8inv : algebraMap ℚ 𝐀 (1 / 8) * 8 = 1 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 8, ← map_mul]; norm_num
  calc tA109 ^ 3 + tA109 - 4 = algebraMap ℚ 𝐀 (1 / 8) * (8 * (tA109 ^ 3 + tA109 - 4)) := by
        rw [← mul_assoc, h8inv, one_mul]
    _ = 0 := by rw [h8, mul_zero]

/-- The fundamental unit `η = tA² − 5 tA + 5 ∈ W.Aˣ` (norm 1, inverse `21 tA² + 29 tA + 61`). -/
noncomputable def unitEta109 : curve109a1Model.toAffine.Aˣ where
  val := tA109 ^ 2 - 5 * tA109 + 5
  inv := 21 * tA109 ^ 2 + 29 * tA109 + 61
  val_inv := by linear_combination (21 * tA109 - 76) * tA109_cube
  inv_val := by linear_combination (21 * tA109 - 76) * tA109_cube

theorem val_unitEta109 : (unitEta109 : 𝐀) = tA109 ^ 2 - 5 * tA109 + 5 := rfl

/-- The 2-element `π = tA² + tA + 2 = (tA − 1)(2 tA² + 3 tA + 6) ∈ W.Aˣ` (norm 4, inverse `(tA − 1)/2`). -/
noncomputable def unitPi109 : curve109a1Model.toAffine.Aˣ where
  val := tA109 ^ 2 + tA109 + 2
  inv := algebraMap ℚ 𝐀 (1 / 2) * (tA109 - 1)
  val_inv := by
    have h2 : algebraMap ℚ 𝐀 (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul]; norm_num
    linear_combination algebraMap ℚ 𝐀 (1 / 2) * tA109_cube + h2
  inv_val := by
    have h2 : algebraMap ℚ 𝐀 (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul]; norm_num
    linear_combination algebraMap ℚ 𝐀 (1 / 2) * tA109_cube + h2

theorem val_unitPi109 : (unitPi109 : 𝐀) = tA109 ^ 2 + tA109 + 2 := rfl

/-- `π · η = tA² + 3 tA − 6 ∈ W.Aˣ`. -/
theorem val_unitPiEta109 :
    ((unitPi109 * unitEta109 : curve109a1Model.toAffine.Aˣ) : 𝐀) = tA109 ^ 2 + 3 * tA109 - 6 := by
  rw [Units.val_mul, val_unitPi109, val_unitEta109]
  linear_combination (tA109 - 4) * tA109_cube

theorem projFactor_tA109 (p : curve109a1Model.toAffine.f.Factors) :
    AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
      curve109a1Model.toAffine.squarefree_f p tA109 =
      6 * AdjoinRoot.root (p : ℚ[X]) ^ 2 -
        algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (25 / 2) * AdjoinRoot.root (p : ℚ[X]) - 30 := by
  have hroot := AdjoinRoot.projFactor_mk curve109a1Model.toAffine.f_ne_zero
    curve109a1Model.toAffine.squarefree_f X p
  simp only [AdjoinRoot.mk_X] at hroot
  simp only [tA109, map_sub, map_mul, map_pow, map_ofNat, AlgHom.commutes, hroot]
  rfl

theorem norm_unitEta109 : Algebra.norm ℚ (unitEta109 : 𝐀) = 1 := by
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve109a1Model.toAffine.f_ne_zero
    curve109a1Model.toAffine.squarefree_f (unitEta109 : 𝐀)
  rw [Fintype.prod_unique] at h
  rw [h]
  let p0 : curve109a1Model.toAffine.f.Factors := default
  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_curve109a1Model p0
  set ηO : 𝓞 (AdjoinRoot (p0 : ℚ[X])) :=
    ((5 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) +
      ((-5 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ +
      ((1 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ ^ 2
  have hp : AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
      curve109a1Model.toAffine.squarefree_f p0 (unitEta109 : 𝐀) = (ηO : AdjoinRoot (p0 : ℚ[X])) := by
    rw [val_unitEta109, map_add, map_sub, map_mul, map_pow, map_ofNat, projFactor_tA109, ← hθ]
    change _ = algebraMap (𝓞 (AdjoinRoot (p0 : ℚ[X]))) (AdjoinRoot (p0 : ℚ[X])) ηO
    simp only [ηO, map_add, map_mul, map_pow, map_intCast]
    push_cast; ring
  rw [hp]
  trans ((Algebra.norm ℤ ηO : ℤ) : ℚ)
  · exact (Algebra.coe_norm_int ηO).symm
  · rw [Cubic436.norm_coords hmin hgen]; norm_num

theorem norm_unitPi109 : Algebra.norm ℚ (unitPi109 : 𝐀) = 4 := by
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve109a1Model.toAffine.f_ne_zero
    curve109a1Model.toAffine.squarefree_f (unitPi109 : 𝐀)
  rw [Fintype.prod_unique] at h
  rw [h]
  let p0 : curve109a1Model.toAffine.f.Factors := default
  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_curve109a1Model p0
  set πO : 𝓞 (AdjoinRoot (p0 : ℚ[X])) :=
    ((2 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) +
      ((1 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ +
      ((1 : ℤ) : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ ^ 2
  have hp : AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
      curve109a1Model.toAffine.squarefree_f p0 (unitPi109 : 𝐀) = (πO : AdjoinRoot (p0 : ℚ[X])) := by
    rw [val_unitPi109, map_add, map_add, map_pow, map_ofNat, projFactor_tA109, ← hθ]
    change _ = algebraMap (𝓞 (AdjoinRoot (p0 : ℚ[X]))) (AdjoinRoot (p0 : ℚ[X])) πO
    simp only [πO, map_add, map_mul, map_pow, map_intCast]
    push_cast; ring
  rw [hp]
  trans ((Algebra.norm ℤ πO : ℤ) : ℚ)
  · exact (Algebra.coe_norm_int πO).symm
  · rw [Cubic436.norm_coords hmin hgen]; norm_num

theorem normM_unitEta109 :
    curve109a1Model.toAffine.normM (unitEta109 : curve109a1Model.toAffine.M) = 1 := by
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  exact ⟨1, by simp [norm_unitEta109]⟩

theorem normM_unitPi109 :
    curve109a1Model.toAffine.normM (unitPi109 : curve109a1Model.toAffine.M) = 1 := by
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  exact ⟨Units.mk0 (2 : ℚ) two_ne_zero, by simp [norm_unitPi109]; norm_num⟩

/-- `[η] ∈ A(∅, 2)`. -/
theorem unitEta109_mem_selmerGroupA :
    ((unitEta109 : curve109a1Model.toAffine.Aˣ) : curve109a1Model.toAffine.M) ∈
      curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve109a1Model p
  have heq := Cubic436.generator_eq hmin
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨θ ^ 2 - 5 * θ + 5, 21 * θ ^ 2 + 29 * θ + 61,
      by linear_combination (21 * θ - 76) * heq,
      by linear_combination (21 * θ - 76) * heq⟩
  have hb : Units.map (algebraMap (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurve109a1Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
        curve109a1Model.toAffine.squarefree_f p).toRingHom.toMonoidHom unitEta109 := by
    ext
    change algebraMap (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
        (AdjoinRoot (p : ℚ[X])) ((factorEquivCurve109a1Model p).symm (uO : 𝓞 (AdjoinRoot (p : ℚ[X])))) =
      AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
        curve109a1Model.toAffine.squarefree_f p (unitEta109 : 𝐀)
    rw [← algebraMap_factorEquivCurve109a1Model, RingEquiv.apply_symm_apply, val_unitEta109]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (θ ^ 2 - 5 * θ + 5) = _
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, projFactor_tA109, ← hθ]
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

end UnitsInA

/-! ### Reduction from `Sel₂` to `A(∅, 2) ∪ [π] · A(∅, 2)` -/

theorem isSquare_norm_projFactor_curve109a1Model (u : curve109a1Model.toAffine.Aˣ)
    (hN : curve109a1Model.toAffine.normM (u : curve109a1Model.toAffine.M) = 1)
    (p : curve109a1Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
      curve109a1Model.toAffine.squarefree_f p (u : curve109a1Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve109a1Model.toAffine.f_ne_zero
    curve109a1Model.toAffine.squarefree_f (u : curve109a1Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
/-- **Every 2-Selmer class `m` lies in `A(∅, 2)` or `m · [π] ∈ A(∅, 2)`.** -/
theorem mem_selmerGroupA_empty_or_mul_pi {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)]
    {m : curve109a1Model.toAffine.M} (hm : m ∈ curve109a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) :
    m ∈ curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ ∨
      m * (unitPi109 : curve109a1Model.toAffine.M) ∈
        curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS := curve109a1Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)
    (fun v hv ↦ valuation_a₂_curve109a1Model_of_notMem hv)
    (fun v _ ↦ valuation_a₄_curve109a1Model v)
    (fun v _ ↦ valuation_a₆_curve109a1Model v)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_curve109a1Model_of_notMem hv) hm
  have hN := ((curve109a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  let p0 : curve109a1Model.toAffine.f.Factors := default
  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_curve109a1Model p0
  let e := factorEquivCurve109a1Model p0
  have he := algebraMap_factorEquivCurve109a1Model p0
  let B := curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p0
  let L := AdjoinRoot (p0 : ℚ[X])
  let θ₁ : B := e.symm (θ - 1)
  let θ₂ : B := e.symm (2 * θ ^ 2 + 3 * θ + 6)
  have hmax₁ : (Ideal.span {θ₁} : Ideal B).IsMaximal := by
    have : (Ideal.span {θ - 1} : Ideal (𝓞 L)).IsMaximal := Cubic436.isMaximal_span_p1 hmin hgen
    have hmap : ((Ideal.span {θ - 1} : Ideal (𝓞 L)).map e.symm).IsMaximal :=
      Ideal.map_isMaximal_of_equiv e.symm
    simpa [Ideal.map_span, Set.image_singleton, θ₁] using hmap
  have hmax₂ : (Ideal.span {θ₂} : Ideal B).IsMaximal := by
    have : (Ideal.span {2 * θ ^ 2 + 3 * θ + 6} : Ideal (𝓞 L)).IsMaximal :=
      Cubic436.isMaximal_span_p2 hmin hgen
    have hmap : ((Ideal.span {2 * θ ^ 2 + 3 * θ + 6} : Ideal (𝓞 L)).map e.symm).IsMaximal :=
      Ideal.map_isMaximal_of_equiv e.symm
    simpa [Ideal.map_span, Set.image_singleton, θ₂] using hmap
  have hne₁ : (Ideal.span {θ₁} : Ideal B) ≠ ⊥ := by
    intro hbot
    have h0 : θ - 1 = 0 := by
      have : θ₁ = 0 := Ideal.span_singleton_eq_bot.mp hbot
      exact e.symm.injective (by simpa [θ₁] using this)
    have hN1 := Cubic436.absNorm_span_p1 hmin hgen
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hN1; simp at hN1
  have hne₂ : (Ideal.span {θ₂} : Ideal B) ≠ ⊥ := by
    intro hbot
    have h0 : 2 * θ ^ 2 + 3 * θ + 6 = 0 := by
      have : θ₂ = 0 := Ideal.span_singleton_eq_bot.mp hbot
      exact e.symm.injective (by simpa [θ₂] using this)
    have hN2 := Cubic436.absNorm_span_p2 hmin hgen
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hN2; simp at hN2
  let w₁ : HeightOneSpectrum B := ⟨Ideal.span {θ₁}, hmax₁.isPrime, hne₁⟩
  let w₂ : HeightOneSpectrum B := ⟨Ideal.span {θ₂}, hmax₂.isPrime, hne₂⟩
  have h12 : θ₁ ∉ w₂.asIdeal := by
    intro hmem
    have hle : w₁.asIdeal ≤ w₂.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have heq : w₁.asIdeal = w₂.asIdeal := hmax₁.eq_of_le hmax₂.isPrime.ne_top hle
    have hmap := congrArg (Ideal.map e) heq
    simp only [w₁, w₂, Ideal.map_span, Set.image_singleton, θ₁, θ₂, RingEquiv.apply_symm_apply] at hmap
    exact Cubic436.span_p1_ne_span_p2 hmin hgen hmap
  have h21 : θ₂ ∉ w₁.asIdeal := by
    intro hmem
    have hle : w₂.asIdeal ≤ w₁.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr hmem
    have heq : w₂.asIdeal = w₁.asIdeal := hmax₂.eq_of_le hmax₁.isPrime.ne_top hle
    have hmap := congrArg (Ideal.map e) heq
    simp only [w₁, w₂, Ideal.map_span, Set.image_singleton, θ₁, θ₂, RingEquiv.apply_symm_apply] at hmap
    exact Cubic436.span_p1_ne_span_p2 hmin hgen hmap.symm
  have hN₁ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₁)) = 1 := by
    have he1 : algebraMap B L θ₁ = ((θ - 1 : 𝓞 L) : L) := by
      rw [← he]; change algebraMap (𝓞 L) L (e (e.symm (θ - 1))) = _
      rw [RingEquiv.apply_symm_apply]
    rw [he1, ← Algebra.coe_norm_int, Cubic436.norm_p1 hmin hgen]
    simpa using padicValRat.self (p := 2) (by norm_num)
  have hN₂ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₂)) = 1 := by
    have he2 : algebraMap B L θ₂ = ((2 * θ ^ 2 + 3 * θ + 6 : 𝓞 L) : L) := by
      rw [← he]; change algebraMap (𝓞 L) L (e (e.symm (2 * θ ^ 2 + 3 * θ + 6))) = _
      rw [RingEquiv.apply_symm_apply]
    rw [he2, ← Algebra.coe_norm_int, Cubic436.norm_p2 hmin hgen]
    simpa using padicValRat.self (p := 2) (by norm_num)
  have hunit : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal →
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0 := by
    intro a ha1 ha2
    have ha1' : e a ∉ Ideal.span {θ - 1} := fun h ↦ ha1 <| by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact Ideal.mem_span_singleton.mpr ⟨e.symm c, by
        rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    have ha2' : e a ∉ Ideal.span {2 * θ ^ 2 + 3 * θ + 6} := fun h ↦ ha2 <| by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact Ideal.mem_span_singleton.mpr ⟨e.symm c, by
        rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 L) : L)) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (Cubic436.odd_norm_of_notMem_primesAboveTwo hmin hgen ha1' ha2'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))
  -- Every prime above 2 in `B` is `w₁` or `w₂`
  have hw_above2 : ∀ w : HeightOneSpectrum B,
      w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo → w = w₁ ∨ w = w₂ := by
    intro w hw
    have h2w : (2 : B) ∈ w.asIdeal := by
      have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw
      rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
      exact h
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 L) ∈ w.asIdeal.map e := by simpa [map_ofNat] using Ideal.mem_map_of_mem e h2w
    rcases Cubic436.eq_span_p1_or_p2_of_two_mem hmin hgen hP h2 with hspan | hspan
    · left; ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {θ₁} := by rw [hspan, Ideal.map_span, Set.image_singleton]
    · right; ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {θ₂} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  let uL : Lˣ := Units.map (AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
    curve109a1Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom u
  have hsum : (2 : ℤ) ∣ Multiplicative.toAdd (w₁.valuationOfNeZero uL) +
      Multiplicative.toAdd (w₂.valuationOfNeZero uL) :=
    two_dvd_sum_valuationOfNeZero_of_isSquare w₁ w₂ rfl rfl h12 h21 hN₁ hN₂ hunit uL
      (by simpa [uL] using isSquare_norm_projFactor_curve109a1Model u hN p0)
  rw [mem_selmerGroupA_iff] at hS
  have hSp0 := hS p0
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp0
  by_cases hpar : (2 : ℤ) ∣ Multiplicative.toAdd (w₁.valuationOfNeZero uL)
  · left
    rw [mem_selmerGroupA_iff]
    intro p
    obtain rfl : p = p0 := Subsingleton.elim _ _
    rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
    intro w _
    by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo
    · rcases hw_above2 w hw with rfl | rfl
      · exact hpar
      · obtain ⟨k1, hk1⟩ := hpar
        obtain ⟨ks, hks⟩ := hsum
        exact ⟨ks - k1, by linarith⟩
    · exact hSp0 w hw
  · right
    have hprod_mk : ((u : curve109a1Model.toAffine.M) * (unitPi109 : curve109a1Model.toAffine.M)) =
        ((u * unitPi109 : curve109a1Model.toAffine.Aˣ) : curve109a1Model.toAffine.M) := rfl
    rw [hprod_mk, mem_selmerGroupA_iff]
    intro p
    obtain rfl : p = p0 := Subsingleton.elim _ _
    rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
    intro w _
    let piL : Lˣ := Units.map (AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
      curve109a1Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom unitPi109
    have hpi_val : (piL : L) = algebraMap B L (θ₁ * θ₂) := by
      change AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
          curve109a1Model.toAffine.squarefree_f p0 (unitPi109 : curve109a1Model.toAffine.A) =
        algebraMap B L (θ₁ * θ₂)
      rw [← he, map_mul]
      have he1 : factorEquivCurve109a1Model p0 θ₁ = θ - 1 := RingEquiv.apply_symm_apply e _
      have he2 : factorEquivCurve109a1Model p0 θ₂ = 2 * θ ^ 2 + 3 * θ + 6 :=
        RingEquiv.apply_symm_apply e _
      have heq := Cubic436.generator_eq hmin
      have hfac : (θ - 1) * (2 * θ ^ 2 + 3 * θ + 6) = θ ^ 2 + θ + 2 := by
        linear_combination 2 * heq
      rw [he1, he2, hfac, val_unitPi109]
      simp only [map_add, map_pow, map_ofNat, projFactor_tA109, ← hθ]
    have hmul_val : Multiplicative.toAdd (w.valuationOfNeZero (uL * piL)) =
        Multiplicative.toAdd (w.valuationOfNeZero uL) +
          Multiplicative.toAdd (w.valuationOfNeZero piL) := by
      rw [map_mul, toAdd_mul]
    have hmap_mul : Units.map (AdjoinRoot.projFactor curve109a1Model.toAffine.f_ne_zero
        curve109a1Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom (u * unitPi109) =
        uL * piL := by simp [uL, piL]
    rw [hmap_mul, hmul_val]
    have hθ₁0 : θ₁ ≠ 0 := by
      intro h0; exact hne₁ (by rw [h0, Ideal.span_singleton_eq_bot])
    have hθ₂0 : θ₂ ≠ 0 := by
      intro h0; exact hne₂ (by rw [h0, Ideal.span_singleton_eq_bot])
    have hval_pi_w1 : Multiplicative.toAdd (w₁.valuationOfNeZero piL) = -1 := by
      have hv : w₁.valuation L (piL : L) = WithZero.exp (-1 : ℤ) := by
        rw [hpi_val, map_mul, map_mul, w₁.valuation_of_algebraMap,
          w₁.intValuation_singleton hθ₁0 rfl,
          (w₁.valuation_eq_one_iff_notMem (K := L)).mpr h21, mul_one]
      have hm : ((w₁.valuationOfNeZero piL : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
          WithZero.exp (Multiplicative.toAdd (w₁.valuationOfNeZero piL)) := rfl
      rw [← w₁.valuationOfNeZero_eq piL, hm, WithZero.exp_inj] at hv
      exact hv
    have hval_pi_w2 : Multiplicative.toAdd (w₂.valuationOfNeZero piL) = -1 := by
      have hv : w₂.valuation L (piL : L) = WithZero.exp (-1 : ℤ) := by
        rw [hpi_val, map_mul, map_mul,
          (w₂.valuation_eq_one_iff_notMem (K := L)).mpr h12, one_mul,
          w₂.valuation_of_algebraMap, w₂.intValuation_singleton hθ₂0 rfl]
      have hm : ((w₂.valuationOfNeZero piL : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
          WithZero.exp (Multiplicative.toAdd (w₂.valuationOfNeZero piL)) := rfl
      rw [← w₂.valuationOfNeZero_eq piL, hm, WithZero.exp_inj] at hv
      exact hv
    by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo
    · rcases hw_above2 w hw with rfl | rfl
      · rw [hval_pi_w1]
        omega
      · rw [hval_pi_w2]
        obtain ⟨ks, hks⟩ := hsum
        omega
    · have hnotw : θ₁ * θ₂ ∉ w.asIdeal := by
        intro hmem
        have h2mem : (2 : B) ∈ w.asIdeal := by
          have h2eq : (2 : B) = θ₁ * (θ₁ * θ₂) := by
            apply e.injective
            simp only [map_ofNat, map_mul, θ₁, θ₂, RingEquiv.apply_symm_apply]
            linear_combination -(2 * θ - 1) * Cubic436.generator_eq hmin
          rw [h2eq]
          exact w.asIdeal.mul_mem_left _ hmem
        have hw2 : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo := by
          change (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal
          rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat]
          exact h2mem
        exact hw hw2
      have hval_pi_w : Multiplicative.toAdd (w.valuationOfNeZero piL) = 0 := by
        have hv : w.valuation L (piL : L) = WithZero.exp (0 : ℤ) := by
          rw [hpi_val, (w.valuation_eq_one_iff_notMem (K := L)).mpr hnotw]; rfl
        have hm : ((w.valuationOfNeZero piL : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
            WithZero.exp (Multiplicative.toAdd (w.valuationOfNeZero piL)) := rfl
        rw [← w.valuationOfNeZero_eq piL, hm, WithZero.exp_inj] at hv
        exact hv
      rw [hval_pi_w, add_zero]
      exact hSp0 w hw

/-! ### `#A(∅, 2) = 4` -/

theorem card_selmerGroupA_empty_curve109a1Model :
    Nat.card (curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve109a1Model (default : curve109a1Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic436.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic436.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve109a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ### Local 2-adic obstruction modulo 8 for `[η]`, `[π]`, and `[π·η]` -/

section LocalObstruction

/-- General `ZMod 8` obstruction for a triple of quadratic forms `(q0, q1, q2)`:
if no `(a, b, c) ∈ (ZMod 8)³` satisfies `q1 = 4, q2 = 5` and no non-all-even `(a, b, c)`
satisfies `q1 = 0 ∧ (q2 = 0 ∨ q2 = 4)`, then `q1 = r1 * d², q2 = r2 * d²` with `r1 ≡ 4, r2 ≡ 5`
has no solution in `O` with one of `(a, b, c, d)` equal to `1`. -/
private theorem zmod8_sq_cases (d : ZMod 8) :
    d ^ 2 = 1 ∨ (4 * d = 0 ∧ (d ^ 2 = 0 ∨ d ^ 2 = 4)) := by
  revert d; decide

private theorem even_of_point_eta_mod8 :
    (∀ a b c : ZMod 8,
      -5 * a ^ 2 + 8 * a * b + 18 * a * c + 9 * b ^ 2 - 48 * b * c + 7 * c ^ 2 = 4 →
      a ^ 2 - 10 * a * b + 8 * a * c + 4 * b ^ 2 + 18 * b * c - 24 * c ^ 2 = 5 → False) ∧
    (∀ a b c : ZMod 8,
      -5 * a ^ 2 + 8 * a * b + 18 * a * c + 9 * b ^ 2 - 48 * b * c + 7 * c ^ 2 = 0 →
      (a ^ 2 - 10 * a * b + 8 * a * c + 4 * b ^ 2 + 18 * b * c - 24 * c ^ 2 = 0 ∨
       a ^ 2 - 10 * a * b + 8 * a * c + 4 * b ^ 2 + 18 * b * c - 24 * c ^ 2 = 4) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  decide

private theorem even_of_one_eta_mod8 :
    (∀ a b c : ZMod 8,
      5 * a ^ 2 + 8 * a * b - 40 * a * c - 20 * b ^ 2 + 32 * b * c + 36 * c ^ 2 = 1 →
      -5 * a ^ 2 + 8 * a * b + 18 * a * c + 9 * b ^ 2 - 48 * b * c + 7 * c ^ 2 = 0 →
      a ^ 2 - 10 * a * b + 8 * a * c + 4 * b ^ 2 + 18 * b * c - 24 * c ^ 2 = 0 → False) ∧
    (∀ a b c : ZMod 8,
      (5 * a ^ 2 + 8 * a * b - 40 * a * c - 20 * b ^ 2 + 32 * b * c + 36 * c ^ 2 = 0 ∨
       5 * a ^ 2 + 8 * a * b - 40 * a * c - 20 * b ^ 2 + 32 * b * c + 36 * c ^ 2 = 4) →
      -5 * a ^ 2 + 8 * a * b + 18 * a * c + 9 * b ^ 2 - 48 * b * c + 7 * c ^ 2 = 0 →
      a ^ 2 - 10 * a * b + 8 * a * c + 4 * b ^ 2 + 18 * b * c - 24 * c ^ 2 = 0 →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem even_of_point_pi_mod8 :
    (∀ a b c : ZMod 8,
      a ^ 2 + 2 * a * b + 6 * a * c + 3 * b ^ 2 + 6 * b * c + c ^ 2 = 4 →
      a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 + 6 * b * c + 3 * c ^ 2 = 5 → False) ∧
    (∀ a b c : ZMod 8,
      a ^ 2 + 2 * a * b + 6 * a * c + 3 * b ^ 2 + 6 * b * c + c ^ 2 = 0 →
      (a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 + 6 * b * c + 3 * c ^ 2 = 0 ∨
       a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 + 6 * b * c + 3 * c ^ 2 = 4) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem even_of_one_pi_mod8 :
    (∀ a b c : ZMod 8,
      2 * a ^ 2 + 8 * a * b + 8 * a * c + 4 * b ^ 2 + 8 * b * c + 12 * c ^ 2 = 1 →
      a ^ 2 + 2 * a * b + 6 * a * c + 3 * b ^ 2 + 6 * b * c + c ^ 2 = 0 →
      a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 + 6 * b * c + 3 * c ^ 2 = 0 → False) ∧
    (∀ a b c : ZMod 8,
      (2 * a ^ 2 + 8 * a * b + 8 * a * c + 4 * b ^ 2 + 8 * b * c + 12 * c ^ 2 = 0 ∨
       2 * a ^ 2 + 8 * a * b + 8 * a * c + 4 * b ^ 2 + 8 * b * c + 12 * c ^ 2 = 4) →
      a ^ 2 + 2 * a * b + 6 * a * c + 3 * b ^ 2 + 6 * b * c + c ^ 2 = 0 →
      a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 + 6 * b * c + 3 * c ^ 2 = 0 →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem even_of_point_piEta_mod8 :
    (∀ a b c : ZMod 8,
      3 * a ^ 2 - 14 * a * b + 2 * a * c + b ^ 2 + 38 * b * c - 29 * c ^ 2 = 4 →
      a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 2 * b * c + 19 * c ^ 2 = 5 → False) ∧
    (∀ a b c : ZMod 8,
      3 * a ^ 2 - 14 * a * b + 2 * a * c + b ^ 2 + 38 * b * c - 29 * c ^ 2 = 0 →
      (a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 2 * b * c + 19 * c ^ 2 = 0 ∨
       a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 2 * b * c + 19 * c ^ 2 = 4) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem even_of_one_piEta_mod8 :
    (∀ a b c : ZMod 8,
      -6 * a ^ 2 + 8 * a * b + 24 * a * c + 12 * b ^ 2 - 56 * b * c + 4 * c ^ 2 = 1 →
      3 * a ^ 2 - 14 * a * b + 2 * a * c + b ^ 2 + 38 * b * c - 29 * c ^ 2 = 0 →
      a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 2 * b * c + 19 * c ^ 2 = 0 → False) ∧
    (∀ a b c : ZMod 8,
      (-6 * a ^ 2 + 8 * a * b + 24 * a * c + 12 * b ^ 2 - 56 * b * c + 4 * c ^ 2 = 0 ∨
       -6 * a ^ 2 + 8 * a * b + 24 * a * c + 12 * b ^ 2 - 56 * b * c + 4 * c ^ 2 = 4) →
      3 * a ^ 2 - 14 * a * b + 2 * a * c + b ^ 2 + 38 * b * c - 29 * c ^ 2 = 0 →
      a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 2 * b * c + 19 * c ^ 2 = 0 →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

/-- Helper: given quadratic forms `f0, f1, f2` whose `ZMod 8` images avoid `(r1, r2) = (4, 5)`
(point/torsion case) and `(1, 0, 0)` (one case), conclude `False` over any valuation ring
reducing mod 8. -/
private theorem no_point_of_mod8 {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 8)
    (f1 f2 : L → L → L → L) (g1 g2 : ZMod 8 → ZMod 8 → ZMod 8 → ZMod 8)
    (h1_hom : ∀ (a b c : O) (r : O), f1 (a : L) (b : L) (c : L) = (r : L) →
      g1 (ρ a) (ρ b) (ρ c) = ρ r)
    (h2_hom : ∀ (a b c : O) (r : O), f2 (a : L) (b : L) (c : L) = (r : L) →
      g2 (ρ a) (ρ b) (ρ c) = ρ r)
    (h1_scale : ∀ (U V W t : L), f1 (U * t) (V * t) (W * t) = t ^ 2 * f1 U V W)
    (h2_scale : ∀ (U V W t : L), f2 (U * t) (V * t) (W * t) = t ^ 2 * f2 U V W)
    (hodd : ∀ a b c : ZMod 8, g1 a b c = 4 → g2 a b c = 5 → False)
    (heven : ∀ a b c : ZMod 8, g1 a b c = 0 → (g2 a b c = 0 ∨ g2 a b c = 4) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0)
    (r1 r2 : O) (hr1 : ρ r1 = 4) (hr2 : ρ r2 = 5)
    (U V W D : L) (hD : D ≠ 0)
    (e1 : f1 U V W = (r1 : L) * D ^ 2) (e2 : f2 U V W = (r2 : L) * D ^ 2) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have E1 : g1 (ρ a) (ρ b) (ρ c) = 4 * (ρ d) ^ 2 := by
    have h := h1_hom a b c (r1 * d ^ 2) (by
      show f1 (U * t) (V * t) (W * t) = (r1 : L) * (D * t) ^ 2
      rw [h1_scale, e1]; ring)
    simpa [map_mul, map_pow, hr1] using h
  have E2 : g2 (ρ a) (ρ b) (ρ c) = 5 * (ρ d) ^ 2 := by
    have h := h2_hom a b c (r2 * d ^ 2) (by
      show f2 (U * t) (V * t) (W * t) = (r2 : L) * (D * t) ^ 2
      rw [h2_scale, e2]; ring)
    simpa [map_mul, map_pow, hr2] using h
  rcases zmod8_sq_cases (ρ d) with hd1 | ⟨hd4, hd04⟩
  · rw [hd1, mul_one] at E1 E2
    exact hodd _ _ _ E1 E2
  · have E1' : g1 (ρ a) (ρ b) (ρ c) = 0 := by
      rcases hd04 with h0 | h4
      · rw [h0] at E1; simpa using E1
      · rw [h4] at E1; exact E1.trans (by decide)
    have E2' : g2 (ρ a) (ρ b) (ρ c) = 0 ∨ g2 (ρ a) (ρ b) (ρ c) = 4 := by
      rcases hd04 with h0 | h4
      · left; rw [h0] at E2; simpa using E2
      · right; rw [h4] at E2; exact E2.trans (by decide)
    obtain ⟨Ha, Hb, Hc⟩ := heven _ _ _ E1' E2'
    have h41 : (4 : ZMod 8) * 1 ≠ 0 := by decide
    rcases hone with h | h | h | h
    · exact h41 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
    · exact h41 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
    · exact h41 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
    · exact h41 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact hd4)

private theorem no_one_of_mod8 {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 8)
    (f0 f1 f2 : L → L → L → L) (g0 g1 g2 : ZMod 8 → ZMod 8 → ZMod 8 → ZMod 8)
    (h0_hom : ∀ (a b c : O) (r : O), f0 (a : L) (b : L) (c : L) = (r : L) →
      g0 (ρ a) (ρ b) (ρ c) = ρ r)
    (h1_hom : ∀ (a b c : O) (r : O), f1 (a : L) (b : L) (c : L) = (r : L) →
      g1 (ρ a) (ρ b) (ρ c) = ρ r)
    (h2_hom : ∀ (a b c : O) (r : O), f2 (a : L) (b : L) (c : L) = (r : L) →
      g2 (ρ a) (ρ b) (ρ c) = ρ r)
    (h0_scale : ∀ (U V W t : L), f0 (U * t) (V * t) (W * t) = t ^ 2 * f0 U V W)
    (h1_scale : ∀ (U V W t : L), f1 (U * t) (V * t) (W * t) = t ^ 2 * f1 U V W)
    (h2_scale : ∀ (U V W t : L), f2 (U * t) (V * t) (W * t) = t ^ 2 * f2 U V W)
    (hodd : ∀ a b c : ZMod 8, g0 a b c = 1 → g1 a b c = 0 → g2 a b c = 0 → False)
    (heven : ∀ a b c : ZMod 8, (g0 a b c = 0 ∨ g0 a b c = 4) → g1 a b c = 0 → g2 a b c = 0 →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0)
    (U V W D : L) (hD : D ≠ 0)
    (e0 : f0 U V W = D ^ 2) (e1 : f1 U V W = 0) (e2 : f2 U V W = 0) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have E0 : g0 (ρ a) (ρ b) (ρ c) = (ρ d) ^ 2 := by
    have h := h0_hom a b c (d ^ 2) (by
      show f0 (U * t) (V * t) (W * t) = (D * t) ^ 2
      rw [h0_scale, e0]; ring)
    simpa [map_pow] using h
  have E1 : g1 (ρ a) (ρ b) (ρ c) = 0 := by
    have h := h1_hom a b c 0 (by show f1 (U * t) (V * t) (W * t) = 0; rw [h1_scale, e1, mul_zero])
    simpa [map_zero] using h
  have E2 : g2 (ρ a) (ρ b) (ρ c) = 0 := by
    have h := h2_hom a b c 0 (by show f2 (U * t) (V * t) (W * t) = 0; rw [h2_scale, e2, mul_zero])
    simpa [map_zero] using h
  rcases zmod8_sq_cases (ρ d) with hd1 | ⟨hd4, hd04⟩
  · rw [hd1] at E0; exact hodd _ _ _ E0 E1 E2
  · have E0' : g0 (ρ a) (ρ b) (ρ c) = 0 ∨ g0 (ρ a) (ρ b) (ρ c) = 4 := by
      rcases hd04 with h0 | h4
      · left; rw [h0] at E0; exact E0
      · right; rw [h4] at E0; exact E0
    obtain ⟨Ha, Hb, Hc⟩ := heven _ _ _ E0' E1 E2
    have h41 : (4 : ZMod 8) * 1 ≠ 0 := by decide
    rcases hone with h | h | h | h
    · exact h41 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
    · exact h41 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
    · exact h41 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
    · exact h41 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact hd4)

variable (L : Type*) [Field L] [Algebra ℚ L]

set_option quotPrecheck false in
local notation "𝐀" => (curve109a1Model.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (curve109a1Model.baseChange L).toAffine.f

theorem f_curve109a1Model_baseChange :
    (curve109a1Model.baseChange L).toAffine.f =
      X ^ 3 + C (algebraMap ℚ L (-3 / 4)) * X ^ 2 +
        C (algebraMap ℚ L (-8)) * X + C (algebraMap ℚ L (-7)) := by
  rw [baseChange_f, f_curve109a1Model]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]

theorem root_A_curve109a1Model_baseChange_eq : 4 * 𝐓 ^ 3 - 3 * 𝐓 ^ 2 - 32 * 𝐓 - 28 = 0 := by
  have h : aeval 𝐓 (X ^ 3 + C (algebraMap ℚ L (-3 / 4)) * X ^ 2 +
      C (algebraMap ℚ L (-8)) * X + C (algebraMap ℚ L (-7)) : L[X]) = 0 := by
    rw [← f_curve109a1Model_baseChange]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
  have h1 : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (-3 / 4)) = -3 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul,
      show (4 : ℚ) * (-3 / 4) = -3 by norm_num, map_neg, map_ofNat, map_neg, map_ofNat]
  have h2 : algebraMap L 𝐀 (algebraMap ℚ L (-8)) = -8 := by simp only [map_neg, map_ofNat]
  have h3 : algebraMap L 𝐀 (algebraMap ℚ L (-7)) = -7 := by simp only [map_neg, map_ofNat]
  rw [h2, h3] at h
  linear_combination 4 * h - 𝐓 ^ 2 * h1

/-- The generator `tL = 6 T² − (25/2) T − 30` in the base-changed étale algebra `𝐀`. -/
noncomputable def tL109 : 𝐀 :=
  6 * 𝐓 ^ 2 - algebraMap L 𝐀 (algebraMap ℚ L (25 / 2)) * 𝐓 - 30

theorem mapA_tA109 : curve109a1Model.toAffine.mapA L tA109 = tL109 L := by
  have hroot : curve109a1Model.toAffine.mapA L (AdjoinRoot.root curve109a1Model.toAffine.f) = 𝐓 := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  simp only [tA109, tL109, map_sub, map_mul, map_pow, map_ofNat, hroot]
  have hc : curve109a1Model.toAffine.mapA L (algebraMap ℚ curve109a1Model.toAffine.A (25 / 2)) =
      algebraMap L 𝐀 (algebraMap ℚ L (25 / 2)) := by
    change curve109a1Model.toAffine.mapA L (AdjoinRoot.mk _ (C (25 / 2))) = _
    rw [mapA_mk, Polynomial.map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  rw [hc]

theorem tL109_cube : (tL109 L) ^ 3 + tL109 L - 4 = 0 := by
  have h := congrArg (curve109a1Model.toAffine.mapA L) tA109_cube
  simp only [map_sub, map_add, map_pow, map_ofNat, map_zero, mapA_tA109] at h
  exact h

theorem four_T_eq_tL109 : 4 * 𝐓 = 3 * (tL109 L) ^ 2 + 4 * tL109 L + 3 := by
  have h25 : (2 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (25 / 2)) = 25 := by
    rw [← map_ofNat (algebraMap L 𝐀) 2, ← map_mul, ← map_ofNat (algebraMap ℚ L) 2, ← map_mul,
      show (2 : ℚ) * (25 / 2) = 25 by norm_num, map_ofNat, map_ofNat]
  have h2t : 2 * tL109 L = 12 * 𝐓 ^ 2 - 25 * 𝐓 - 60 := by
    dsimp only [tL109]; linear_combination -𝐓 * h25
  have h4eq : 4 * (3 * (tL109 L) ^ 2 + 4 * tL109 L + 3 - 4 * 𝐓) = 0 := by
    have hsq : 4 * (3 * (tL109 L) ^ 2 + 4 * tL109 L + 3 - 4 * 𝐓) =
        3 * (2 * tL109 L) ^ 2 + 8 * (2 * tL109 L) + 12 - 16 * 𝐓 := by ring
    rw [hsq, h2t]
    linear_combination (108 * 𝐓 - 369) * root_A_curve109a1Model_baseChange_eq L
  have h4inv : algebraMap L 𝐀 (algebraMap ℚ L (1 / 4)) * 4 = 1 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul]
    norm_num
  have hz : 3 * (tL109 L) ^ 2 + 4 * tL109 L + 3 - 4 * 𝐓 = 0 := by
    calc _ = algebraMap L 𝐀 (algebraMap ℚ L (1 / 4)) *
            (4 * (3 * (tL109 L) ^ 2 + 4 * tL109 L + 3 - 4 * 𝐓)) := by
          rw [← mul_assoc, h4inv, one_mul]
      _ = 0 := by rw [h4eq, mul_zero]
  linear_combination -hz

theorem sixteen_T_sq_eq_tL109 :
    16 * 𝐓 ^ 2 = 105 + 36 * tL109 L + 25 * (tL109 L) ^ 2 := by
  have h := four_T_eq_tL109 L
  have hsq : 16 * 𝐓 ^ 2 = (4 * 𝐓) ^ 2 := by ring
  rw [hsq, h]
  linear_combination (9 * tL109 L + 24) * tL109_cube L

/-- Coordinates over `L`: every `s ∈ 𝐀` equals `U + V · tL + W · tL²`. -/
theorem exists_coords_baseChange109 (s : 𝐀) : ∃ U V W : L,
    s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL109 L + algebraMap L 𝐀 W * (tL109 L) ^ 2 := by
  have : CharZero L := algebraRat.charZero L
  have hmonic := (curve109a1Model.baseChange L).toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (curve109a1Model.baseChange L).toAffine.f
        (p %ₘ (curve109a1Model.baseChange L).toAffine.f) =
      AdjoinRoot.mk (curve109a1Model.baseChange L).toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic
      (AdjoinRoot.mk (curve109a1Model.baseChange L).toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ (curve109a1Model.baseChange L).toAffine.f).degree ≤ 2 := by
    have h1 : (curve109a1Model.baseChange L).toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f (curve109a1Model.baseChange L).toAffine
      rw [h, natDegree_one] at h3; exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    exact_mod_cast degree_le_of_natDegree_le (show _ ≤ 2 by omega)
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L,
      p %ₘ (curve109a1Model.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨c0 + (3 / 4 : L) * c1 + (105 / 16 : L) * c2,
    c1 + (9 / 4 : L) * c2, (3 / 4 : L) * c1 + (25 / 16 : L) * c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  have h16inv : algebraMap L 𝐀 (1 / 16 : L) * 16 = 1 := by
    rw [← map_ofNat (algebraMap L 𝐀) 16, ← map_mul]; norm_num
  have h4inv : algebraMap L 𝐀 (1 / 4 : L) * 4 = 1 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul]; norm_num
  have hT : 𝐓 = algebraMap L 𝐀 (3 / 4 : L) + tL109 L + algebraMap L 𝐀 (3 / 4 : L) * (tL109 L) ^ 2 := by
    have heq := four_T_eq_tL109 L
    calc 𝐓 = algebraMap L 𝐀 (1 / 4 : L) * (4 * 𝐓) := by rw [← mul_assoc, h4inv, one_mul]
      _ = algebraMap L 𝐀 (1 / 4 : L) * (3 * (tL109 L) ^ 2 + 4 * tL109 L + 3) := by rw [heq]
      _ = _ := by
        have h34 : algebraMap L 𝐀 (3 / 4 : L) = 3 * algebraMap L 𝐀 (1 / 4 : L) := by
          rw [← map_ofNat (algebraMap L 𝐀) 3, ← map_mul]; congr 1; ring
        rw [h34]
        linear_combination tL109 L * h4inv
  have hT2 : 𝐓 ^ 2 = algebraMap L 𝐀 (105 / 16 : L) + algebraMap L 𝐀 (9 / 4 : L) * tL109 L +
      algebraMap L 𝐀 (25 / 16 : L) * (tL109 L) ^ 2 := by
    have heq := sixteen_T_sq_eq_tL109 L
    calc 𝐓 ^ 2 = algebraMap L 𝐀 (1 / 16 : L) * (16 * 𝐓 ^ 2) := by rw [← mul_assoc, h16inv, one_mul]
      _ = algebraMap L 𝐀 (1 / 16 : L) * (105 + 36 * tL109 L + 25 * (tL109 L) ^ 2) := by rw [heq]
      _ = _ := by
        have h105 : algebraMap L 𝐀 (105 / 16 : L) = 105 * algebraMap L 𝐀 (1 / 16 : L) := by
          rw [← map_ofNat (algebraMap L 𝐀) 105, ← map_mul]; congr 1; ring
        have h94 : algebraMap L 𝐀 (9 / 4 : L) = 36 * algebraMap L 𝐀 (1 / 16 : L) := by
          rw [← map_ofNat (algebraMap L 𝐀) 36, ← map_mul]; congr 1; ring
        have h25 : algebraMap L 𝐀 (25 / 16 : L) = 25 * algebraMap L 𝐀 (1 / 16 : L) := by
          rw [← map_ofNat (algebraMap L 𝐀) 25, ← map_mul]; congr 1; ring
        rw [h105, h94, h25]; ring
  rw [hT2, hT]
  simp only [AdjoinRoot.algebraMap_eq]
  ring

/-- `1`, `tL`, `tL²` are linearly independent over `L`. -/
theorem coords_eq_zero_baseChange109 (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * tL109 L +
      algebraMap L 𝐀 c2 * (tL109 L) ^ 2 = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  -- Express `tL` and `tL²` in terms of `1, T, T²`:
  -- `tL = 6 T² - (25/2) T - 30`, `3 tL² = 4 T - 4 tL - 3 = -24 T² + 54 T + 117`,
  -- so `tL² = -8 T² + 18 T + 39`.
  have h25 : algebraMap L 𝐀 (25 / 2 : L) = algebraMap L 𝐀 (algebraMap ℚ L (25 / 2)) := by
    congr 1; simp
  have htL : tL109 L = algebraMap L 𝐀 (-30 : L) + algebraMap L 𝐀 (-25 / 2 : L) * 𝐓 +
      algebraMap L 𝐀 (6 : L) * 𝐓 ^ 2 := by
    rw [tL109, ← h25, show (-25 / 2 : L) = -(25 / 2 : L) by ring]
    simp only [map_neg, map_ofNat]
    ring
  have htL2 : (tL109 L) ^ 2 = algebraMap L 𝐀 (39 : L) + algebraMap L 𝐀 (18 : L) * 𝐓 +
      algebraMap L 𝐀 (-8 : L) * 𝐓 ^ 2 := by
    have h3 : 3 * (tL109 L) ^ 2 = 4 * 𝐓 - 4 * tL109 L - 3 := by
      linear_combination -(four_T_eq_tL109 L)
    have h3inv : algebraMap L 𝐀 (1 / 3 : L) * 3 = 1 := by
      rw [← map_ofNat (algebraMap L 𝐀) 3, ← map_mul]; norm_num
    have h4mul : (4 : 𝐀) * algebraMap L 𝐀 (-25 / 2 : L) = -50 := by
      rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, show (4 : L) * (-25 / 2) = -50 by ring,
        map_neg, map_ofNat]
    have h3eq : 3 * ((tL109 L) ^ 2 - (algebraMap L 𝐀 (39 : L) + algebraMap L 𝐀 (18 : L) * 𝐓 +
        algebraMap L 𝐀 (-8 : L) * 𝐓 ^ 2)) = 0 := by
      rw [mul_sub, h3, htL]
      simp only [map_neg, map_ofNat]
      linear_combination -𝐓 * h4mul
    have hz : (tL109 L) ^ 2 - (algebraMap L 𝐀 (39 : L) + algebraMap L 𝐀 (18 : L) * 𝐓 +
        algebraMap L 𝐀 (-8 : L) * 𝐓 ^ 2) = 0 := by
      calc _ = algebraMap L 𝐀 (1 / 3 : L) * (3 * _) := by rw [← mul_assoc, h3inv, one_mul]
        _ = 0 := by rw [h3eq, mul_zero]
    linear_combination hz
  have hpoly : AdjoinRoot.mk (curve109a1Model.baseChange L).toAffine.f
      (C (6 * c1 - 8 * c2) * X ^ 2 + C (-25 / 2 * c1 + 18 * c2) * X +
        C (c0 - 30 * c1 + 39 * c2)) = 0 := by
    rw [← h, htL2, htL]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, AdjoinRoot.mk_C,
      AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have e0 := congrArg (fun q : L[X] ↦ q.coeff 0) hz
  have e1 := congrArg (fun q : L[X] ↦ q.coeff 1) hz
  have e2 := congrArg (fun q : L[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at e0 e1 e2
  norm_num at e0 e1 e2
  have hc2 : c2 = 0 := by linear_combination (1 / 16) * (25 * e2 + 12 * e1)
  have hc1 : c1 = 0 := by linear_combination (1 / 6) * (e2 + 8 * hc2)
  have hc0 : c0 = 0 := by linear_combination e0 + 30 * hc1 - 39 * hc2
  exact ⟨hc0, hc1, hc2⟩

/-! #### Expansion of `α · s²` in coordinates `{1, tL, tL²}` for `α ∈ {η, π, π·η}` -/

private theorem eta_mul_sq_coords (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL109 L + algebraMap L 𝐀 W * (tL109 L) ^ 2) :
    ((tL109 L) ^ 2 - 5 * tL109 L + 5) * s ^ 2 =
      algebraMap L 𝐀 (5 * U ^ 2 + 8 * U * V - 40 * U * W - 20 * V ^ 2 + 32 * V * W + 36 * W ^ 2) +
      algebraMap L 𝐀 (-5 * U ^ 2 + 8 * U * V + 18 * U * W + 9 * V ^ 2 - 48 * V * W + 7 * W ^ 2) *
        tL109 L +
      algebraMap L 𝐀 (U ^ 2 - 10 * U * V + 8 * U * W + 4 * V ^ 2 + 18 * V * W - 24 * W ^ 2) *
        (tL109 L) ^ 2 := by
  rw [hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  set t := tL109 L
  linear_combination
    ((2 * u * v - 10 * u * w - 5 * v ^ 2 + 8 * v * w + 9 * w ^ 2) +
     (2 * u * w + v ^ 2 - 10 * v * w + 4 * w ^ 2) * t +
     (2 * v * w - 5 * w ^ 2) * t ^ 2 + w ^ 2 * t ^ 3) * tL109_cube L

private theorem pi_mul_sq_coords (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL109 L + algebraMap L 𝐀 W * (tL109 L) ^ 2) :
    ((tL109 L) ^ 2 + tL109 L + 2) * s ^ 2 =
      algebraMap L 𝐀 (2 * U ^ 2 + 8 * U * V + 8 * U * W + 4 * V ^ 2 + 8 * V * W + 12 * W ^ 2) +
      algebraMap L 𝐀 (U ^ 2 + 2 * U * V + 6 * U * W + 3 * V ^ 2 + 6 * V * W + W ^ 2) * tL109 L +
      algebraMap L 𝐀 (U ^ 2 + 2 * U * V + 2 * U * W + V ^ 2 + 6 * V * W + 3 * W ^ 2) *
        (tL109 L) ^ 2 := by
  rw [hs]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  set t := tL109 L
  linear_combination
    ((2 * u * v + 2 * u * w + v ^ 2 + 2 * v * w + 3 * w ^ 2) +
     (2 * u * w + v ^ 2 + 2 * v * w + w ^ 2) * t +
     (2 * v * w + w ^ 2) * t ^ 2 + w ^ 2 * t ^ 3) * tL109_cube L

private theorem piEta_mul_sq_coords (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL109 L + algebraMap L 𝐀 W * (tL109 L) ^ 2) :
    ((tL109 L) ^ 2 + 3 * tL109 L - 6) * s ^ 2 =
      algebraMap L 𝐀 (-6 * U ^ 2 + 8 * U * V + 24 * U * W + 12 * V ^ 2 - 56 * V * W + 4 * W ^ 2) +
      algebraMap L 𝐀 (3 * U ^ 2 - 14 * U * V + 2 * U * W + V ^ 2 + 38 * V * W - 29 * W ^ 2) *
        tL109 L +
      algebraMap L 𝐀 (U ^ 2 + 6 * U * V - 14 * U * W - 7 * V ^ 2 + 2 * V * W + 19 * W ^ 2) *
        (tL109 L) ^ 2 := by
  rw [hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  set t := tL109 L
  linear_combination
    ((2 * u * v + 6 * u * w + 3 * v ^ 2 - 14 * v * w + w ^ 2) +
     (2 * u * w + v ^ 2 + 6 * v * w - 7 * w ^ 2) * t +
     (2 * v * w + 3 * w ^ 2) * t ^ 2 + w ^ 2 * t ^ 3) * tL109_cube L

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 8)

/-- Any root `x ∈ L` of `f(x) = x³ − (3/4) x² − 8 x − 7 = 0` has `4 x ∈ O` and `ρ(4 x) = 3`
in `ZMod 8`, provided `O` satisfies `4 · ρ a = 0 → a / 2 ∈ O` (true for `ℤ₂`). -/
private theorem four_mul_root_mem_and_mod8
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O)
    {x : L} (hx : (curve109a1Model.baseChange L).toAffine.f.eval x = 0) :
    ∃ x0 : O, (x0 : L) = 4 * x ∧ ρ x0 = 3 := by
  have : CharZero L := algebraRat.charZero L
  rw [f_curve109a1Model_baseChange] at hx
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  have h1 : (4 : L) * algebraMap ℚ L (-3 / 4) = -3 := by
    rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul]; norm_num
  have h2 : algebraMap ℚ L (-8) = -8 := by simp
  have h3 : algebraMap ℚ L (-7) = -7 := by simp
  rw [h2, h3] at hx
  have hX0 : (4 * x) ^ 3 - 3 * (4 * x) ^ 2 - 128 * (4 * x) - 448 = 0 := by
    linear_combination 64 * hx - 16 * x ^ 2 * h1
  -- `4 * x ∈ O`: if `(4 * x)⁻¹ ∈ O` then `4 * x = 3 + 128 (4x)⁻¹ + 448 (4x)⁻² ∈ O`.
  have hmem : 4 * x ∈ O := by
    rcases O.mem_or_inv_mem (4 * x) with hm | hinv
    · exact hm
    · have hne : 4 * x ≠ 0 := by
        intro h0; rw [h0] at hX0; norm_num at hX0
      have hsqne : (4 * x) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have hxne : x ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
      have heq : 4 * x = 3 + 128 * (4 * x)⁻¹ + 448 * ((4 * x)⁻¹) ^ 2 := by
        field_simp [hxne]
        linear_combination hX0
      rw [heq]
      exact add_mem (add_mem (by norm_cast; exact natCast_mem O 3)
        (mul_mem (by norm_cast; exact natCast_mem O 128) hinv))
        (mul_mem (by norm_cast; exact natCast_mem O 448) (pow_mem hinv 2))
  let x0 : O := ⟨4 * x, hmem⟩
  have hx0_eq : x0 ^ 3 - 3 * x0 ^ 2 - 128 * x0 - 448 = 0 := by
    apply Subtype.ext; push_cast; exact hX0
  have hmod : (ρ x0) ^ 3 - 3 * (ρ x0) ^ 2 = 0 := by
    have h := congrArg ρ hx0_eq
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
    have h128 : (128 : ZMod 8) = 0 := by decide
    have h448 : (448 : ZMod 8) = 0 := by decide
    rw [h128, h448, zero_mul, sub_zero, sub_zero] at h
    exact h
  have hcases : ρ x0 = 3 ∨ 4 * ρ x0 = 0 := by
    generalize ρ x0 = z at hmod ⊢; revert z hmod; decide
  rcases hcases with h3 | heven1
  · exact ⟨x0, rfl, h3⟩
  · exfalso
    let m : O := ⟨(x0 : L) / 2, hdiv2 x0 heven1⟩
    have hm_eq : 2 * m ^ 3 - 3 * m ^ 2 - 64 * m - 112 = 0 := by
      apply Subtype.ext; push_cast
      show 2 * ((4 * x) / 2) ^ 3 - 3 * ((4 * x) / 2) ^ 2 - 64 * ((4 * x) / 2) - 112 = 0
      linear_combination (1 / 4) * hX0
    have hm_mod : 2 * (ρ m) ^ 3 - 3 * (ρ m) ^ 2 = 0 := by
      have h := congrArg ρ hm_eq
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
      have h64 : (64 : ZMod 8) = 0 := by decide
      have h112 : (112 : ZMod 8) = 0 := by decide
      rw [h64, h112, zero_mul, sub_zero, sub_zero] at h
      exact h
    have heven2 : 4 * ρ m = 0 := by generalize ρ m = z at hm_mod ⊢; revert z hm_mod; decide
    let n : O := ⟨(m : L) / 2, hdiv2 m heven2⟩
    have hn_eq : 4 * n ^ 3 - 3 * n ^ 2 - 32 * n - 28 = 0 := by
      apply Subtype.ext; push_cast
      show 4 * (((4 * x) / 2) / 2) ^ 3 - 3 * (((4 * x) / 2) / 2) ^ 2 -
        32 * (((4 * x) / 2) / 2) - 28 = 0
      linear_combination (1 / 16) * hX0
    have hn_mod : 4 * (ρ n) ^ 3 - 3 * (ρ n) ^ 2 - 4 = 0 := by
      have h := congrArg ρ hn_eq
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
      have h32 : (32 : ZMod 8) = 0 := by decide
      have h28 : (28 : ZMod 8) = 4 := by decide
      rw [h32, h28, zero_mul, sub_zero] at h
      exact h
    have heven3 : 4 * ρ n = 0 := by generalize ρ n = z at hn_mod ⊢; revert z hn_mod; decide
    let r : O := ⟨(n : L) / 2, hdiv2 n heven3⟩
    have hr_eq : 8 * r ^ 3 - 3 * r ^ 2 - 16 * r - 7 = 0 := by
      apply Subtype.ext; push_cast
      show 8 * ((((4 * x) / 2) / 2) / 2) ^ 3 - 3 * ((((4 * x) / 2) / 2) / 2) ^ 2 -
        16 * ((((4 * x) / 2) / 2) / 2) - 7 = 0
      linear_combination (1 / 64) * hX0
    have hr_mod : -3 * (ρ r) ^ 2 - 7 = 0 := by
      have h := congrArg ρ hr_eq
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
      have h8 : (8 : ZMod 8) = 0 := by decide
      have h16 : (16 : ZMod 8) = 0 := by decide
      rw [h8, h16] at h
      linear_combination h
    generalize ρ r = z at hr_mod; revert z hr_mod; decide

/-- Generic `notMem_localCondition` from `ZMod 8` obstructions on a class `u ∈ W.Aˣ` whose
base-changed value `αL` satisfies `αL · s² = f0 + f1 tL + f2 tL²`. -/
private theorem notMem_localCondition_of_mod8
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O)
    (u : curve109a1Model.toAffine.Aˣ) (αL : 𝐀)
    (hval : ((Units.map (curve109a1Model.toAffine.mapA L).toMonoidHom u : 𝐀ˣ) : 𝐀) = αL)
    (f0 f1 f2 : L → L → L → L) (g0 g1 g2 : ZMod 8 → ZMod 8 → ZMod 8 → ZMod 8)
    (hcoords : ∀ (U V W : L) (s : 𝐀),
      s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL109 L + algebraMap L 𝐀 W * (tL109 L) ^ 2 →
      αL * s ^ 2 = algebraMap L 𝐀 (f0 U V W) + algebraMap L 𝐀 (f1 U V W) * tL109 L +
        algebraMap L 𝐀 (f2 U V W) * (tL109 L) ^ 2)
    (h0_hom : ∀ (a b c : O) (r : O), f0 (a : L) (b : L) (c : L) = (r : L) →
      g0 (ρ a) (ρ b) (ρ c) = ρ r)
    (h1_hom : ∀ (a b c : O) (r : O), f1 (a : L) (b : L) (c : L) = (r : L) →
      g1 (ρ a) (ρ b) (ρ c) = ρ r)
    (h2_hom : ∀ (a b c : O) (r : O), f2 (a : L) (b : L) (c : L) = (r : L) →
      g2 (ρ a) (ρ b) (ρ c) = ρ r)
    (h0_scale : ∀ (U V W t : L), f0 (U * t) (V * t) (W * t) = t ^ 2 * f0 U V W)
    (h1_scale : ∀ (U V W t : L), f1 (U * t) (V * t) (W * t) = t ^ 2 * f1 U V W)
    (h2_scale : ∀ (U V W t : L), f2 (U * t) (V * t) (W * t) = t ^ 2 * f2 U V W)
    (hpt_odd : ∀ a b c : ZMod 8, g1 a b c = 4 → g2 a b c = 5 → False)
    (hpt_even : ∀ a b c : ZMod 8, g1 a b c = 0 → (g2 a b c = 0 ∨ g2 a b c = 4) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0)
    (h1_odd : ∀ a b c : ZMod 8, g0 a b c = 1 → g1 a b c = 0 → g2 a b c = 0 → False)
    (h1_even : ∀ a b c : ZMod 8, (g0 a b c = 0 ∨ g0 a b c = 4) → g1 a b c = 0 → g2 a b c = 0 →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) :
    ((u : curve109a1Model.toAffine.Aˣ) : curve109a1Model.toAffine.M) ∉
      curve109a1Model.toAffine.localCondition L := by
  classical
  have : CharZero L := algebraRat.charZero L
  rw [mem_localCondition_iff, localRes_mk]
  set uL : 𝐀ˣ := Units.map (curve109a1Model.toAffine.mapA L).toMonoidHom u with huL
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (curve109a1Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (curve109a1Model.baseChange L).toAffine.M) := by
    rw [← μ_apply]; exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · -- Branch `P = 0`: `αL * s² = 1`
    rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (curve109a1Model.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : αL * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [← hval, mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange109 L (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀))
    have hk := hcoords U V W _ hs
    rw [key] at hk
    have hz0 : algebraMap L 𝐀 (f0 U V W - 1) + algebraMap L 𝐀 (f1 U V W) * tL109 L +
        algebraMap L 𝐀 (f2 U V W) * (tL109 L) ^ 2 = 0 := by
      simp only [map_sub, map_one]; linear_combination -hk
    obtain ⟨e0, e1, e2⟩ := coords_eq_zero_baseChange109 L _ _ _ hz0
    exact no_one_of_mod8 O ρ f0 f1 f2 g0 g1 g2 h0_hom h1_hom h2_hom h0_scale h1_scale h2_scale
      h1_odd h1_even U V W 1 one_ne_zero (by linear_combination e0) e1 e2
  · rw [hPt, μ₀_some] at hP'
    by_cases hx : (curve109a1Model.baseChange L).toAffine.f.eval x = 0
    · -- Branch `f(x) = 0`: `16 * (x - T + fCofactor x) = αL * (4 s)²`
      rw [μX_of_eval_f_eq_zero hx] at hP'
      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
      have hu' : uL = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit * z ^ 2 := by
        have hz' : z ^ 2 =
            ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit)⁻¹ * uL := hz
        rw [hz', mul_inv_cancel_left]
      have hv := congrArg Units.val hu'
      rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_add, map_sub,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
      have key : αL * (4 * ((z⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 =
          16 * (algebraMap L 𝐀 x - 𝐓 +
            AdjoinRoot.mk (curve109a1Model.baseChange L).toAffine.f
              ((curve109a1Model.baseChange L).toAffine.fCofactor x)) := by
        have h1 : αL * ((z⁻¹ : 𝐀ˣ) : 𝐀) ^ 2 = algebraMap L 𝐀 x - 𝐓 +
            AdjoinRoot.mk (curve109a1Model.baseChange L).toAffine.f
              ((curve109a1Model.baseChange L).toAffine.fCofactor x) := by
          rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]
        linear_combination 16 * h1
      obtain ⟨x0, hx0, hx0_mod⟩ := four_mul_root_mem_and_mod8 O ρ hdiv2 hx
      have ha₂ : (curve109a1Model.baseChange L).toAffine.a₂ = algebraMap ℚ L (-3 / 4) := by
        simp [WeierstrassCurve.baseChange, curve109a1Model]
      have ha₄ : (curve109a1Model.baseChange L).toAffine.a₄ = algebraMap ℚ L (-8) := by
        simp [WeierstrassCurve.baseChange, curve109a1Model]
      have h4a2 : (4 : L) * algebraMap ℚ L (-3 / 4) = -3 := by
        rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul]; norm_num
      have hcof : 16 * (algebraMap L 𝐀 x - 𝐓 +
            AdjoinRoot.mk (curve109a1Model.baseChange L).toAffine.f
              ((curve109a1Model.baseChange L).toAffine.fCofactor x)) =
          algebraMap L 𝐀 ((x0 : L) ^ 2 + 4 * (x0 : L) - 44) +
          algebraMap L 𝐀 (4 * (x0 : L) + 8) * tL109 L +
          algebraMap L 𝐀 (3 * (x0 : L) + 4) * (tL109 L) ^ 2 := by
        have h4x : algebraMap L 𝐀 (x0 : L) = 4 * algebraMap L 𝐀 x := by
          rw [hx0, map_mul, map_ofNat]
        have h4a2A : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (-3 / 4)) = -3 := by
          rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, h4a2, map_neg, map_ofNat]
        rw [fCofactor, ha₂, ha₄]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X]
        rw [← AdjoinRoot.algebraMap_eq]
        rw [h4x]
        linear_combination (4 * algebraMap L 𝐀 x + 4 * 𝐓) * h4a2A +
          (4 * algebraMap L 𝐀 x - 7) * four_T_eq_tL109 L + sixteen_T_sq_eq_tL109 L
      obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange109 L (4 * ((z⁻¹ : 𝐀ˣ) : 𝐀))
      have hk := hcoords U V W _ hs
      rw [key, hcof] at hk
      have hz0 : algebraMap L 𝐀 (f0 U V W - ((x0 : L) ^ 2 + 4 * (x0 : L) - 44)) +
          algebraMap L 𝐀 (f1 U V W - (4 * (x0 : L) + 8)) * tL109 L +
          algebraMap L 𝐀 (f2 U V W - (3 * (x0 : L) + 4)) * (tL109 L) ^ 2 = 0 := by
        simp only [map_add, map_sub] at hk ⊢; linear_combination -hk
      obtain ⟨-, e1, e2⟩ := coords_eq_zero_baseChange109 L _ _ _ hz0
      refine no_point_of_mod8 O ρ f1 f2 g1 g2 h1_hom h2_hom h1_scale h2_scale hpt_odd hpt_even
        (4 * x0 + 8) (3 * x0 + 4) ?_ ?_ U V W 1 one_ne_zero ?_ ?_
      · simp only [map_add, map_mul, map_ofNat, hx0_mod]; decide
      · simp only [map_add, map_mul, map_ofNat, hx0_mod]; decide
      · change f1 U V W = (4 * (x0 : L) + 8) * 1 ^ 2; linear_combination e1
      · change f2 U V W = (3 * (x0 : L) + 4) * 1 ^ 2; linear_combination e2
    · -- Branch `f(x) ≠ 0`: `4 * (x - T) = αL * (2 s)²`
      rw [μX_of_eval_f_ne_zero hx] at hP'
      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
      have hu' : uL = (isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit * z ^ 2 := by
        have hz' : z ^ 2 = ((isUnit_mk_sub_X_of_eval_f_ne_zero hx).unit)⁻¹ * uL := hz
        rw [hz', mul_inv_cancel_left]
      have hv := congrArg Units.val hu'
      rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_sub,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
      have key : αL * (2 * ((z⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 4 * (algebraMap L 𝐀 x - 𝐓) := by
        have h1 : αL * ((z⁻¹ : 𝐀ˣ) : 𝐀) ^ 2 = algebraMap L 𝐀 x - 𝐓 := by
          rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]
        linear_combination 4 * h1
      obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange109 L (2 * ((z⁻¹ : 𝐀ˣ) : 𝐀))
      have hk := hcoords U V W _ hs
      rw [key] at hk
      have h4xT : 4 * (algebraMap L 𝐀 x - 𝐓) =
          algebraMap L 𝐀 (4 * x - 3) + algebraMap L 𝐀 (-4 : L) * tL109 L +
            algebraMap L 𝐀 (-3 : L) * (tL109 L) ^ 2 := by
        simp only [map_sub, map_mul, map_neg, map_ofNat]
        linear_combination -(four_T_eq_tL109 L)
      rw [h4xT] at hk
      have hz0 : algebraMap L 𝐀 (f0 U V W - (4 * x - 3)) +
          algebraMap L 𝐀 (f1 U V W - (-4)) * tL109 L +
          algebraMap L 𝐀 (f2 U V W - (-3)) * (tL109 L) ^ 2 = 0 := by
        simp only [map_sub] at hk ⊢; linear_combination -hk
      obtain ⟨-, e1, e2⟩ := coords_eq_zero_baseChange109 L _ _ _ hz0
      refine no_point_of_mod8 O ρ f1 f2 g1 g2 h1_hom h2_hom h1_scale h2_scale hpt_odd hpt_even
        (-4) (-3) (by simp only [map_neg, map_ofNat]; decide)
        (by simp only [map_neg, map_ofNat]; decide) U V W 1 one_ne_zero ?_ ?_
      · change f1 U V W = (-4 : L) * 1 ^ 2; linear_combination e1
      · change f2 U V W = (-3 : L) * 1 ^ 2; linear_combination e2

theorem unitEta109_notMem_localCondition
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O) :
    ((unitEta109 : curve109a1Model.toAffine.Aˣ) : curve109a1Model.toAffine.M) ∉
      curve109a1Model.toAffine.localCondition L := by
  refine notMem_localCondition_of_mod8 O ρ hdiv2 unitEta109 ((tL109 L) ^ 2 - 5 * tL109 L + 5) ?_
    (fun U V W ↦ 5 * U ^ 2 + 8 * U * V - 40 * U * W - 20 * V ^ 2 + 32 * V * W + 36 * W ^ 2)
    (fun U V W ↦ -5 * U ^ 2 + 8 * U * V + 18 * U * W + 9 * V ^ 2 - 48 * V * W + 7 * W ^ 2)
    (fun U V W ↦ U ^ 2 - 10 * U * V + 8 * U * W + 4 * V ^ 2 + 18 * V * W - 24 * W ^ 2)
    (fun a b c ↦ 5 * a ^ 2 + 8 * a * b - 40 * a * c - 20 * b ^ 2 + 32 * b * c + 36 * c ^ 2)
    (fun a b c ↦ -5 * a ^ 2 + 8 * a * b + 18 * a * c + 9 * b ^ 2 - 48 * b * c + 7 * c ^ 2)
    (fun a b c ↦ a ^ 2 - 10 * a * b + 8 * a * c + 4 * b ^ 2 + 18 * b * c - 24 * c ^ 2)
    (eta_mul_sq_coords L) ?_ ?_ ?_ (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) even_of_point_eta_mod8.1 even_of_point_eta_mod8.2
    even_of_one_eta_mod8.1 even_of_one_eta_mod8.2
  · simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, val_unitEta109,
      map_add, map_sub, map_mul, map_pow, map_ofNat, mapA_tA109]
  · intro a b c r hr
    have hO : 5 * a ^ 2 + 8 * a * b - 40 * a * c - 20 * b ^ 2 + 32 * b * c + 36 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : -5 * a ^ 2 + 8 * a * b + 18 * a * c + 9 * b ^ 2 - 48 * b * c + 7 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : a ^ 2 - 10 * a * b + 8 * a * c + 4 * b ^ 2 + 18 * b * c - 24 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO

theorem unitPi109_notMem_localCondition
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O) :
    ((unitPi109 : curve109a1Model.toAffine.Aˣ) : curve109a1Model.toAffine.M) ∉
      curve109a1Model.toAffine.localCondition L := by
  refine notMem_localCondition_of_mod8 O ρ hdiv2 unitPi109 ((tL109 L) ^ 2 + tL109 L + 2) ?_
    (fun U V W ↦ 2 * U ^ 2 + 8 * U * V + 8 * U * W + 4 * V ^ 2 + 8 * V * W + 12 * W ^ 2)
    (fun U V W ↦ U ^ 2 + 2 * U * V + 6 * U * W + 3 * V ^ 2 + 6 * V * W + W ^ 2)
    (fun U V W ↦ U ^ 2 + 2 * U * V + 2 * U * W + V ^ 2 + 6 * V * W + 3 * W ^ 2)
    (fun a b c ↦ 2 * a ^ 2 + 8 * a * b + 8 * a * c + 4 * b ^ 2 + 8 * b * c + 12 * c ^ 2)
    (fun a b c ↦ a ^ 2 + 2 * a * b + 6 * a * c + 3 * b ^ 2 + 6 * b * c + c ^ 2)
    (fun a b c ↦ a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 + 6 * b * c + 3 * c ^ 2)
    (pi_mul_sq_coords L) ?_ ?_ ?_ (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) even_of_point_pi_mod8.1 even_of_point_pi_mod8.2
    even_of_one_pi_mod8.1 even_of_one_pi_mod8.2
  · simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, val_unitPi109,
      map_add, map_pow, map_ofNat, mapA_tA109]
  · intro a b c r hr
    have hO : 2 * a ^ 2 + 8 * a * b + 8 * a * c + 4 * b ^ 2 + 8 * b * c + 12 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_mul, map_pow, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : a ^ 2 + 2 * a * b + 6 * a * c + 3 * b ^ 2 + 6 * b * c + c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_mul, map_pow, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 + 6 * b * c + 3 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_mul, map_pow, map_ofNat] using congrArg ρ hO

theorem unitPiEta109_notMem_localCondition
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O) :
    (((unitPi109 * unitEta109 : curve109a1Model.toAffine.Aˣ) : curve109a1Model.toAffine.M)) ∉
      curve109a1Model.toAffine.localCondition L := by
  refine notMem_localCondition_of_mod8 O ρ hdiv2 (unitPi109 * unitEta109)
    ((tL109 L) ^ 2 + 3 * tL109 L - 6) ?_
    (fun U V W ↦ -6 * U ^ 2 + 8 * U * V + 24 * U * W + 12 * V ^ 2 - 56 * V * W + 4 * W ^ 2)
    (fun U V W ↦ 3 * U ^ 2 - 14 * U * V + 2 * U * W + V ^ 2 + 38 * V * W - 29 * W ^ 2)
    (fun U V W ↦ U ^ 2 + 6 * U * V - 14 * U * W - 7 * V ^ 2 + 2 * V * W + 19 * W ^ 2)
    (fun a b c ↦ -6 * a ^ 2 + 8 * a * b + 24 * a * c + 12 * b ^ 2 - 56 * b * c + 4 * c ^ 2)
    (fun a b c ↦ 3 * a ^ 2 - 14 * a * b + 2 * a * c + b ^ 2 + 38 * b * c - 29 * c ^ 2)
    (fun a b c ↦ a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 2 * b * c + 19 * c ^ 2)
    (piEta_mul_sq_coords L) ?_ ?_ ?_ (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) even_of_point_piEta_mod8.1 even_of_point_piEta_mod8.2
    even_of_one_piEta_mod8.1 even_of_one_piEta_mod8.2
  · change curve109a1Model.toAffine.mapA L ((unitPi109 * unitEta109 : curve109a1Model.toAffine.Aˣ) :
        curve109a1Model.toAffine.A) = _
    rw [val_unitPiEta109]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, mapA_tA109]
  · intro a b c r hr
    have hO : -6 * a ^ 2 + 8 * a * b + 24 * a * c + 12 * b ^ 2 - 56 * b * c + 4 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : 3 * a ^ 2 - 14 * a * b + 2 * a * c + b ^ 2 + 38 * b * c - 29 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 2 * b * c + 19 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO

end LocalObstruction

/-! ### Completion at 2 (`ZMod 8`), trivial 2-Selmer group, rank 0, and `Ш(109a1)[2] = 0` -/

/-- The place 2 of `ℚ`. -/
noncomputable abbrev placeTwo109 : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)

/-- Reduction modulo 8 on `ℤ₂ = placeTwo109.adicCompletionIntegers ℚ`. -/
noncomputable def reductionModEight109 : placeTwo109.adicCompletionIntegers ℚ →+* ZMod 8 :=
  ((ZMod.ringEquivCongr (by norm_num : 2 ^ 3 = 8)).toRingHom.comp
    (PadicInt.toZModPow (p := ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) 3)).comp
    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm)

private theorem zmod8_cast_eq_zero_of_four_mul :
    ∀ z : ZMod (2 ^ 3), (4 : ZMod (2 ^ 3)) * z = 0 → (ZMod.cast z : ZMod (2 ^ 1)) = 0 := by
  decide

theorem div_two_mem_of_four_mul_modEight (a : placeTwo109.adicCompletionIntegers ℚ)
    (h : 4 * reductionModEight109 a = 0) :
    (a : placeTwo109.adicCompletion ℚ) / 2 ∈ placeTwo109.adicCompletionIntegers ℚ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let e := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p2
  let x : ℤ_[p2] := e.symm a
  have h1 : PadicInt.toZModPow 1 x = 0 := by
    rw [← PadicInt.cast_toZModPow 1 3 (by decide) x]
    have hx8 : (4 : ZMod (2 ^ 3)) * PadicInt.toZModPow 3 x = 0 := by
      have hc := congrArg (ZMod.ringEquivCongr (by norm_num : 2 ^ 3 = 8)).symm h
      simp only [reductionModEight109, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, map_mul, map_ofNat, map_zero, RingEquiv.symm_apply_apply] at hc
      exact hc
    exact zmod8_cast_eq_zero_of_four_mul (PadicInt.toZModPow 3 x) hx8
  have hmem : x ∈ Ideal.span {(2 : ℤ_[p2]) ^ 1} :=
    (SetLike.ext_iff.mp (PadicInt.ker_toZModPow 1) x).mp h1
  rw [pow_one, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  have ha : a = e (2 * b) := by
    have hcongr := congrArg e hb
    simpa [x] using hcongr
  have haL : (a : placeTwo109.adicCompletion ℚ) / 2 = (e b : placeTwo109.adicCompletion ℚ) := by
    have h2 : (2 : placeTwo109.adicCompletion ℚ) ≠ 0 := by norm_num
    rw [div_eq_iff h2]
    have hmul : e (2 * b) = 2 * e b := by rw [map_mul, map_ofNat]
    have hval := congrArg Subtype.val (ha.trans hmul)
    change (a : placeTwo109.adicCompletion ℚ) = 2 * (e b : placeTwo109.adicCompletion ℚ) at hval
    linear_combination hval
  rw [haL]
  exact (e b).2

theorem unitEta109_ne_one :
    ((unitEta109 : curve109a1Model.toAffine.Aˣ) : curve109a1Model.toAffine.M) ≠ 1 :=
  fun h ↦ @unitEta109_notMem_localCondition _ _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo109)
    (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 div_two_mem_of_four_mul_modEight
    (h ▸ Subgroup.one_mem _)

private theorem eq_one_or_eq_of_card_le_two109 {G : Type*} [Group G] [Finite G]
    (h : Nat.card G ≤ 2) {e : G} (he : e ≠ 1) (x : G) : x = 1 ∨ x = e := by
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
theorem eq_one_or_eq_unitEta109 {m : curve109a1Model.toAffine.M}
    (hmA : m ∈ curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
    (hN : curve109a1Model.toAffine.normM m = 1) :
    m = 1 ∨ m = ((unitEta109 : curve109a1Model.toAffine.Aˣ) : curve109a1Model.toAffine.M) := by
  have hA := card_selmerGroupA_empty_curve109a1Model
  have : Finite (curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := curve109a1Model.toAffine.normM.domRestrict
      (curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  let n : curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve109a1Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change curve109a1Model.toAffine.normM (QuotientGroup.mk (-1 : curve109a1Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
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
    (G := curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [hA] at hmul
  have hker : Nat.card φ.ker ≤ 2 := by nlinarith
  let e : φ.ker := ⟨⟨_, unitEta109_mem_selmerGroupA⟩, by
    rw [MonoidHom.mem_ker]; exact normM_unitEta109⟩
  have he : e ≠ 1 := fun h ↦ unitEta109_ne_one
    (congrArg (fun x : φ.ker ↦
      ((x : curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve109a1Model.toAffine.M)) h)
  let k : φ.ker := ⟨⟨m, hmA⟩, by rw [MonoidHom.mem_ker]; exact hN⟩
  rcases eq_one_or_eq_of_card_le_two109 hker he k with h | h
  · exact Or.inl (congrArg (fun x : φ.ker ↦
      ((x : curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve109a1Model.toAffine.M)) h)
  · exact Or.inr (congrArg (fun x : φ.ker ↦
      ((x : curve109a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve109a1Model.toAffine.M)) h)

open scoped Classical in
/-- **The 2-Selmer group of `curve109a1Model` is trivial.** -/
theorem selmerGroup₂_curve109a1Model_eq_bot {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve109a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hm' := (curve109a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  have hloc2 := hm'.2.1 placeTwo109
  rcases mem_selmerGroupA_empty_or_mul_pi Loc hm with hmA | hmPiA
  · rcases eq_one_or_eq_unitEta109 hmA hm'.1 with h | h
    · exact h
    · exact absurd (h ▸ hloc2) (@unitEta109_notMem_localCondition _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo109)
        (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 div_two_mem_of_four_mul_modEight)
  · set pM : curve109a1Model.toAffine.M := QuotientGroup.mk unitPi109
    set eM : curve109a1Model.toAffine.M := QuotientGroup.mk unitEta109
    have hNpi : curve109a1Model.toAffine.normM (m * pM) = 1 := by
      rw [map_mul, hm'.1, normM_unitPi109, one_mul]
    have hsqPi : pM * pM = 1 := M.mul_self pM
    rcases eq_one_or_eq_unitEta109 hmPiA hNpi with h | h
    · have hm_eq : m = ((unitPi109 : curve109a1Model.toAffine.Aˣ) : curve109a1Model.toAffine.M) := by
        calc m = m * 1 := (mul_one m).symm
          _ = m * (pM * pM) := by rw [hsqPi]
          _ = (m * pM) * pM := (mul_assoc m pM pM).symm
          _ = 1 * pM := by rw [h]
          _ = pM := one_mul pM
      exact absurd (hm_eq ▸ hloc2) (@unitPi109_notMem_localCondition _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo109)
        (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 div_two_mem_of_four_mul_modEight)
    · have hm_eq : m = ((unitPi109 * unitEta109 : curve109a1Model.toAffine.Aˣ) :
          curve109a1Model.toAffine.M) := by
        calc m = m * 1 := (mul_one m).symm
          _ = m * (pM * pM) := by rw [hsqPi]
          _ = (m * pM) * pM := (mul_assoc m pM pM).symm
          _ = eM * pM := by rw [h]
          _ = pM * eM := mul_comm eM pM
          _ = _ := rfl
      exact absurd (hm_eq ▸ hloc2) (@unitPiEta109_notMem_localCondition _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo109)
        (placeTwo109.adicCompletionIntegers ℚ) reductionModEight109 div_two_mem_of_four_mul_modEight)

open scoped Classical in
theorem range_μ_curve109a1Model_eq_bot [inst : DecidableEq ℚ] :
    (μ (W := curve109a1Model.toAffine)).range = ⊥ := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hSel := curve109a1Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) hm
  rw [selmerGroup₂_curve109a1Model_eq_bot] at hSel
  exact hSel

noncomputable def pointEquiv109 :
    curve109a1Model.toAffine.Point ≃+ E109Q.toAffine.Point := by
  rw [← variableChange109_smul]
  exact Point.addEquivVariableChange E109Q variableChange109

theorem finrank_point_curve109a1Model [inst : DecidableEq ℚ] :
    finrank ℤ curve109a1Model.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve109a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve109a1Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve109a1Model.toAffine.card_range_μ
  rw [@range_μ_curve109a1Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  have h3 := Nat.dvd_one.mp (Dvd.intro _ h.symm)
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  omega

/-- **The rank of `109a1` over `ℚ` is 0.** -/
theorem finrank_point_E109Q : finrank ℤ E109Q.toAffine.Point = 0 := by
  rw [← pointEquiv109.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve109a1Model

theorem card_ker_nsmul_two_curve109a1Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve109a1Model.toAffine.Point) 2).ker = 1 := by
  have hfg : AddGroup.FG curve109a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve109a1Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve109a1Model.toAffine.card_range_μ
  rw [@range_μ_curve109a1Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  exact Nat.dvd_one.mp (Dvd.intro_left _ h.symm)

theorem sha_torsionBy_two_curve109a1Model : AddSubgroup.torsionBy curve109a1Model.sha 2 = ⊥ := by
  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [selmerGroup₂_curve109a1Model_eq_bot, Subgroup.card_bot, finrank_point_curve109a1Model,
    card_ker_nsmul_two_curve109a1Model]
  norm_num

/-- **`Ш(109a1)[2] = 0`**. -/
theorem sha_torsionBy_two_E109Q : AddSubgroup.torsionBy E109Q.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange109
    variableChange109_smul 2 sha_torsionBy_two_curve109a1Model

end TauTrack.Level109
