/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level139.Cubic139
import TauTrack.Level139.Modularity139
import TauTrack.S51.Rank389Exact
import TauTrack.S51.ShaTwo
import TauTrack.S52.ParityObstruction
import TauTrack.S56.ShaTransfer
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The 2-Selmer group of `139a1` is trivial, rank 0, and `Ш(139a1)[2] = 0`

`139a1 : y² + xy = x³ + x² − 3x − 4` (`Δ = −139`). Completing the square `y ↦ y − x/2` gives
`curve139a1Model : y² = f(x) = x³ + (5/4) x² − 3 x − 4`, with `discr f = −139 / 16`.
The element `t = T² + (5/4) T − 2` satisfies `t³ − 8 t − 9 = 0` (`Cubic139`: class number 1,
unit rank 1, `(2) = 𝔭₁ · 𝔭₂` with `𝔭₁ = (t + 1)` of norm 2 and `𝔭₂ = (t² − t − 7)` of norm 4)
and `4 T = t² + t − 7`.

* Two-prime parity at 2: `v₂(N u) = −(v_{𝔭₁}(u) + 2 v_{𝔭₂}(u))` is even, so `v_{𝔭₁}(u)` is
  automatically even, and either `m ∈ A(∅, 2)` or `m · [π₂] ∈ A(∅, 2)` where `π₂ = t² − t − 7`
  (`N(π₂) = 4 = 2²`).
* Since `#A(∅, 2) = 4` and `normM (−1) ≠ 1`, `ker(normM | A(∅, 2)) = {1, [η]}` where
  `η = t² − 2t − 4` (`η⁻¹ = t + 2`, `N(η) = 1`), so `Sel₂ ⊆ {1, [η], [π₂], [π₂·η]}`.
* Local 2-adic obstruction modulo 8 kills all three nontrivial classes simultaneously on `O`,
  `x − T`, and the 2-torsion root `x − T + fCofactor x` in `ℚ₂` (all with `(t, t²)` residues
  `(7, 7) mod 8`).
* `selmerGroup₂_curve139a1Model_eq_bot`, `finrank_point_E139Q`, `sha_torsionBy_two_E139Q`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.S51 (placesAboveTwo valuation_two_of_notMem NormClass)
open scoped NumberField

namespace TauTrack.Level139

/-! ### The short model `y² = x³ + (5/4) x² − 3 x − 4` of `139a1` -/

abbrev curve139a1Model : WeierstrassCurve ℚ := ⟨0, 5 / 4, 0, -3, -4⟩

instance : curve139a1Model.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_curve139a1Model : curve139a1Model.Δ = -139 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : curve139a1Model.IsElliptic := by
  rw [isElliptic_iff, Δ_curve139a1Model]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

def variableChange139 : VariableChange ℚ := ⟨1, 0, -1 / 2, 0⟩

theorem variableChange139_smul : variableChange139 • E139Q = curve139a1Model := by
  ext <;> simp [variableChange139, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, E139Q, curve139] <;> norm_num

theorem f_curve139a1Model :
    curve139a1Model.toAffine.f = X ^ 3 + C (5 / 4) * X ^ 2 + C (-3) * X + C (-4) := by
  simp only [Affine.f, map_neg, map_ofNat]

theorem discr_f_curve139a1Model : curve139a1Model.toAffine.f.discr = -(139 / 16) := by
  rw [f_curve139a1Model, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

/-! ### Irreducibility of `X³ − 8X − 9` and `f`, and the integral generator `θ` -/

private theorem irreducible_map_cubic139 :
    Irreducible ((X ^ 3 - 8 * X - 9 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h5 := congrArg (Int.cast : ℤ → ZMod 5) hm
    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h5
    generalize (m : ZMod 5) = y at h5
    revert y
    decide

theorem irreducible_cubic139_int : Irreducible (X ^ 3 - 8 * X - 9 : ℤ[X]) :=
  ((by monicity! : (X ^ 3 - 8 * X - 9 : ℤ[X]).Monic).irreducible_iff_irreducible_map_fraction_map
    (K := ℚ)).mpr irreducible_map_cubic139

theorem irreducible_cubic139_rat : Irreducible (X ^ 3 - 8 * X - 9 : ℚ[X]) := by
  simpa using irreducible_map_cubic139

theorem eval_f_curve139a1Model_ne_zero (x : ℚ) : curve139a1Model.toAffine.f.eval x ≠ 0 := by
  rw [f_curve139a1Model]
  intro hx
  have hx' : 4 * x ^ 3 + 5 * x ^ 2 - 12 * x - 16 = 0 := by
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
    linarith
  have hroot : IsRoot (X ^ 3 - 8 * X - 9 : ℚ[X]) (x ^ 2 + (5 / 4) * x - 2) := by
    simp only [IsRoot, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
    linear_combination ((16 * x ^ 3 + 40 * x ^ 2 - 23 * x + 4) / 64) * hx'
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic139_rat hroot)
  have h3 : (X ^ 3 - 8 * X - 9 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

theorem irreducible_f_curve139a1Model : Irreducible curve139a1Model.toAffine.f := by
  have hd : curve139a1Model.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_curve139a1Model_ne_zero x hx

noncomputable instance : Unique curve139a1Model.toAffine.f.Factors where
  default := ⟨_, irreducible_f_curve139a1Model, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_curve139a1Model p.dvd

theorem coe_factor_curve139a1Model (p : curve139a1Model.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + C (5 / 4) * X ^ 2 + C (-3) * X + C (-4) := by
  rw [Subsingleton.elim p default]
  exact f_curve139a1Model

instance (p : curve139a1Model.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_curve139a1Model_eq (p : curve139a1Model.toAffine.f.Factors) :
    4 * AdjoinRoot.root (p : ℚ[X]) ^ 3 + 5 * AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      12 * AdjoinRoot.root (p : ℚ[X]) - 16 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X]))
      (X ^ 3 + C (5 / 4) * X ^ 2 + C (-3) * X + C (-4) : ℚ[X]) = 0 := by
    rw [← coe_factor_curve139a1Model p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
  have h5 : (4 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (5 / 4) = 5 := by
    rw [← map_ofNat (algebraMap ℚ _) 4, ← map_mul]; norm_num
  have h3 : algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-3) = -3 := by simp
  have h4 : algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-4) = -4 := by simp
  rw [h3, h4] at h
  linear_combination 4 * h - AdjoinRoot.root (p : ℚ[X]) ^ 2 * h5

theorem exists_generator_curve139a1Model (p : curve139a1Model.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - 8 * X - 9 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) =
        AdjoinRoot.root (p : ℚ[X]) ^ 2 +
          algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (5 / 4) * AdjoinRoot.root (p : ℚ[X]) - 2 := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_curve139a1Model_eq p
  have h5 : (4 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (5 / 4) = 5 := by
    rw [← map_ofNat (algebraMap ℚ _) 4, ← map_mul]; norm_num
  set tVal : AdjoinRoot (p : ℚ[X]) :=
    r ^ 2 + algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (5 / 4) * r - 2
  have h4t : 4 * tVal = 4 * r ^ 2 + 5 * r - 8 := by
    dsimp only [tVal]; linear_combination r * h5
  have htEq : tVal ^ 3 - 8 * tVal - 9 = 0 := by
    have h64 : 64 * (tVal ^ 3 - 8 * tVal - 9) = 0 := by
      have hcube : 64 * (tVal ^ 3 - 8 * tVal - 9) = (4 * tVal) ^ 3 - 128 * (4 * tVal) - 576 := by ring
      rw [hcube, h4t]
      linear_combination (16 * r ^ 3 + 40 * r ^ 2 - 23 * r + 4) * hr
    exact (mul_eq_zero.mp h64).resolve_left (by norm_num)
  have hri : _root_.IsIntegral ℤ tVal := ⟨X ^ 3 - 8 * X - 9, by monicity!, by
    rw [← aeval_def]
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    exact htEq⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨tVal, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = tVal := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - 8 * X - 9 : ℤ[X]) = 0 := by
      simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      exact htEq
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic139_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : 4 * r = tVal ^ 2 + tVal - 7 := by
      have h16eq : 16 * (tVal ^ 2 + tVal - 7 - 4 * r) = 0 := by
        have hsq : 16 * (tVal ^ 2 + tVal - 7 - 4 * r) = (4 * tVal) ^ 2 + 4 * (4 * tVal) - 112 - 64 * r := by ring
        rw [hsq, h4t]
        linear_combination (4 * r + 5) * hr
      have := (mul_eq_zero.mp h16eq).resolve_left (by norm_num : (16 : AdjoinRoot (p : ℚ[X])) ≠ 0)
      linear_combination -this
    have hr_in : r = (1 / 4 : ℚ) • (tVal ^ 2 + tVal - algebraMap ℚ _ 7) := by
      have h4 : (4 : AdjoinRoot (p : ℚ[X])) * algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (1 / 4) = 1 := by
        rw [← map_ofNat (algebraMap ℚ _) 4, ← map_mul]; norm_num
      apply mul_left_cancel₀ (by norm_num : (4 : AdjoinRoot (p : ℚ[X])) ≠ 0)
      rw [hrθ, Algebra.smul_def]
      simp only [map_ofNat]
      linear_combination -(tVal ^ 2 + tVal - 7) * h4
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe, hr_in]
    have hmem : tVal ∈ Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} :=
      Algebra.self_mem_adjoin_singleton ℚ _
    exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
      (Subalgebra.add_mem _ (Subalgebra.pow_mem _ hmem 2) hmem) (Subalgebra.algebraMap_mem _ _)) _

/-! ### Valuations outside 2 and factor-ring equivalence -/

theorem valuation_a₂_curve139a1Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) : v.valuation ℚ curve139a1Model.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ (5 / 4) ≤ 1
  rw [div_eq_mul_inv, map_mul, map_inv₀, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow,
    valuation_two_of_notMem hv, one_pow, inv_one, mul_one]
  have h5 : (5 : ℚ) = algebraMap (𝓞 ℚ) ℚ (5 : 𝓞 ℚ) := (map_ofNat _ 5).symm
  rw [h5]
  exact v.valuation_le_one (5 : 𝓞 ℚ)

theorem valuation_a₄_curve139a1Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve139a1Model.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ (-3) ≤ 1
  rw [Valuation.map_neg]
  have h3 : (3 : ℚ) = algebraMap (𝓞 ℚ) ℚ (3 : 𝓞 ℚ) := (map_ofNat _ 3).symm
  rw [h3]
  exact v.valuation_le_one (3 : 𝓞 ℚ)

theorem valuation_a₆_curve139a1Model (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ curve139a1Model.toAffine.a₆ ≤ 1 := by
  change v.valuation ℚ (-4) ≤ 1
  rw [Valuation.map_neg]
  have h4 : (4 : ℚ) = algebraMap (𝓞 ℚ) ℚ (4 : 𝓞 ℚ) := (map_ofNat _ 4).symm
  rw [h4]
  exact v.valuation_le_one (4 : 𝓞 ℚ)

theorem exp_neg_one_le_valuation_discr_curve139a1Model_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwo) :
    WithZero.exp (-1) ≤ v.valuation ℚ curve139a1Model.toAffine.f.discr := by
  have hsq : Squarefree (139 : ℤ) := Int.squarefree_natAbs.mp prime_139.squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_curve139a1Model, Valuation.map_neg, div_eq_mul_inv, map_mul, map_inv₀,
    show (16 : ℚ) = 2 ^ 4 by norm_num, map_pow, valuation_two_of_notMem hv, one_pow, inv_one,
    mul_one]
  exact_mod_cast h

instance isIntegralClosure_factor_curve139a1Model (p : curve139a1Model.toAffine.f.Factors) :
    IsIntegralClosure (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

noncomputable def factorEquivCurve139a1Model (p : curve139a1Model.toAffine.f.Factors) :
    curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivCurve139a1Model (p : curve139a1Model.toAffine.f.Factors)
    (b : curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X]))
        (factorEquivCurve139a1Model p b) =
      algebraMap (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
        (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-! ### Two-prime parity at 2 when `N(𝔭₁) = 2`, `N(𝔭₂) = 4`: `v_{𝔭₁}(u)` is always even -/

section TwoPrimeParity139

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra ℚ L] [FiniteDimensional ℚ L]

private theorem exists_pow_mul₂_139 (w₁ w₂ : HeightOneSpectrum B) {θ₁ θ₂ : B}
    (hθ₁ : w₁.asIdeal = Ideal.span {θ₁}) (hθ₂ : w₂.asIdeal = Ideal.span {θ₂})
    (h12 : θ₁ ∉ w₂.asIdeal) (h21 : θ₂ ∉ w₁.asIdeal)
    (hN₁ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₁)) = 1)
    (hN₂ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₂)) = 2)
    (hunit : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal →
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    {x : B} (hx : x ≠ 0) :
    ∃ k₁ k₂ : ℕ,
      w₁.valuation L (algebraMap B L x) = WithZero.exp (-(k₁ : ℤ)) ∧
      w₂.valuation L (algebraMap B L x) = WithZero.exp (-(k₂ : ℤ)) ∧
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L x)) = k₁ + 2 * k₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hθ₁0 : θ₁ ≠ 0 := by rintro rfl; exact w₁.ne_bot (by rw [hθ₁, Ideal.span_singleton_eq_bot])
  have hθ₂0 : θ₂ ≠ 0 := by rintro rfl; exact w₂.ne_bot (by rw [hθ₂, Ideal.span_singleton_eq_bot])
  have hθ₁u : ¬IsUnit θ₁ := fun hu ↦
    w₁.isPrime.ne_top (by rw [hθ₁, Ideal.span_singleton_eq_top]; exact hu)
  have hθ₂u : ¬IsUnit θ₂ := fun hu ↦
    w₂.isPrime.ne_top (by rw [hθ₂, Ideal.span_singleton_eq_top]; exact hu)
  obtain ⟨a₁, hx1, _⟩ := (FiniteMultiplicity.of_not_isUnit hθ₁u hx).exists_eq_pow_mul_and_not_dvd
  set k₁ := multiplicity θ₁ x
  have ha₁1 : a₁ ∉ w₁.asIdeal := by rwa [hθ₁, Ideal.mem_span_singleton]
  have ha₁0 : a₁ ≠ 0 := fun h ↦ ha₁1 (h ▸ w₁.asIdeal.zero_mem)
  obtain ⟨a, ha12, _⟩ := (FiniteMultiplicity.of_not_isUnit hθ₂u ha₁0).exists_eq_pow_mul_and_not_dvd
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
    ring

private theorem two_dvd_w1_valuationOfNeZero_of_isSquare (w₁ w₂ : HeightOneSpectrum B)
    {θ₁ θ₂ : B} (hθ₁ : w₁.asIdeal = Ideal.span {θ₁}) (hθ₂ : w₂.asIdeal = Ideal.span {θ₂})
    (h12 : θ₁ ∉ w₂.asIdeal) (h21 : θ₂ ∉ w₁.asIdeal)
    (hN₁ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₁)) = 1)
    (hN₂ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₂)) = 2)
    (hunit : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal →
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0)
    (u : Lˣ) (hu : IsSquare (Algebra.norm ℚ (u : L))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w₁.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := B) (u : L)
  have hinj := IsFractionRing.injective B L
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyL : algebraMap B L y ≠ 0 := (map_ne_zero_iff _ hinj).mpr hy0
  have hxL : algebraMap B L x ≠ 0 := fun h ↦ by rw [h, zero_div] at hxy; exact u.ne_zero hxy.symm
  have hx0 : x ≠ 0 := fun h ↦ hxL (by rw [h, map_zero])
  have hmul : (u : L) * algebraMap B L y = algebraMap B L x := by rw [← hxy, div_mul_cancel₀ _ hyL]
  obtain ⟨i₁, i₂, hvi₁, _, hni⟩ := exists_pow_mul₂_139 w₁ w₂ hθ₁ hθ₂ h12 h21 hN₁ hN₂ hunit hx0
  obtain ⟨j₁, j₂, hvj₁, _, hnj⟩ := exists_pow_mul₂_139 w₁ w₂ hθ₁ hθ₂ h12 h21 hN₁ hN₂ hunit hy0
  have hNu : Algebra.norm ℚ (u : L) ≠ 0 := Algebra.norm_ne_zero_iff.mpr u.ne_zero
  have hNy : Algebra.norm ℚ (algebraMap B L y) ≠ 0 := Algebra.norm_ne_zero_iff.mpr hyL
  have hn : padicValRat 2 (Algebra.norm ℚ (u : L)) + (j₁ + 2 * j₂) = i₁ + 2 * i₂ := by
    rw [← hni, ← hnj, ← padicValRat.mul hNu hNy, ← map_mul, hmul]
  have hv₁ : Multiplicative.toAdd (w₁.valuationOfNeZero u) - (j₁ : ℤ) = -(i₁ : ℤ) := by
    have hv : w₁.valuation L (u : L) * WithZero.exp (-(j₁ : ℤ)) = WithZero.exp (-(i₁ : ℤ)) := by
      rw [← hvi₁, ← hvj₁, ← map_mul, hmul]
    have hm : ((w₁.valuationOfNeZero u : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        WithZero.exp (Multiplicative.toAdd (w₁.valuationOfNeZero u)) := rfl
    rw [← w₁.valuationOfNeZero_eq u, hm, ← WithZero.exp_add, WithZero.exp_inj] at hv
    linarith
  obtain ⟨r, hr⟩ := hu
  have hr0 : r ≠ 0 := fun h ↦ hNu (by rw [hr, h, mul_zero])
  have hpad : padicValRat 2 (Algebra.norm ℚ (u : L)) = 2 * padicValRat 2 r := by
    rw [hr, padicValRat.mul hr0 hr0, two_mul]
  rw [hpad] at hn
  exact ⟨-(padicValRat 2 r) + (i₂ : ℤ) - (j₂ : ℤ), by linarith⟩

end TwoPrimeParity139

/-! ### Explicit units `η = t² − 2t − 4` and `π₂ = t² − t − 7` in `A` -/

section UnitsInA139

local notation "𝐀" => curve139a1Model.toAffine.A
local notation "𝐓" => AdjoinRoot.root curve139a1Model.toAffine.f

theorem root_A_curve139a1Model_eq : 4 * 𝐓 ^ 3 + 5 * 𝐓 ^ 2 - 12 * 𝐓 - 16 = 0 := by
  have h : aeval 𝐓 (X ^ 3 + C (5 / 4) * X ^ 2 + C (-3) * X + C (-4) : ℚ[X]) = 0 := by
    rw [← f_curve139a1Model]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
  have h5 : (4 : 𝐀) * algebraMap ℚ 𝐀 (5 / 4) = 5 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul, show (4 : ℚ) * (5 / 4) = 5 by norm_num, map_ofNat]
  have h3 : algebraMap ℚ 𝐀 (-3) = -3 := by rw [map_neg, map_ofNat]
  have h4 : algebraMap ℚ 𝐀 (-4) = -4 := by rw [map_neg, map_ofNat]
  rw [h3, h4] at h
  linear_combination 4 * h - 𝐓 ^ 2 * h5

noncomputable def tA139 : 𝐀 := 𝐓 ^ 2 + algebraMap ℚ 𝐀 (5 / 4) * 𝐓 - 2

theorem tA139_cube : tA139 ^ 3 - 8 * tA139 - 9 = 0 := by
  have h5 : (4 : 𝐀) * algebraMap ℚ 𝐀 (5 / 4) = 5 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 4, ← map_mul, show (4 : ℚ) * (5 / 4) = 5 by norm_num, map_ofNat]
  have h4t : 4 * tA139 = 4 * 𝐓 ^ 2 + 5 * 𝐓 - 8 := by
    dsimp only [tA139]; linear_combination 𝐓 * h5
  have h64 : 64 * (tA139 ^ 3 - 8 * tA139 - 9) = 0 := by
    have hcube : 64 * (tA139 ^ 3 - 8 * tA139 - 9) = (4 * tA139) ^ 3 - 128 * (4 * tA139) - 576 := by ring
    rw [hcube, h4t]
    linear_combination (16 * 𝐓 ^ 3 + 40 * 𝐓 ^ 2 - 23 * 𝐓 + 4) * root_A_curve139a1Model_eq
  have h64inv : algebraMap ℚ 𝐀 (1 / 64) * 64 = 1 := by
    rw [← map_ofNat (algebraMap ℚ 𝐀) 64, ← map_mul, show (1 / 64 : ℚ) * 64 = 1 by norm_num, map_one]
  calc tA139 ^ 3 - 8 * tA139 - 9 = algebraMap ℚ 𝐀 (1 / 64) * (64 * (tA139 ^ 3 - 8 * tA139 - 9)) := by
        rw [← mul_assoc, h64inv, one_mul]
    _ = 0 := by rw [h64, mul_zero]

theorem projFactor_tA139 (p : curve139a1Model.toAffine.f.Factors) :
    AdjoinRoot.projFactor curve139a1Model.toAffine.f_ne_zero
      curve139a1Model.toAffine.squarefree_f p tA139 =
      AdjoinRoot.root (p : ℚ[X]) ^ 2 +
        algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (5 / 4) * AdjoinRoot.root (p : ℚ[X]) - 2 := by
  have hroot := AdjoinRoot.projFactor_mk curve139a1Model.toAffine.f_ne_zero
    curve139a1Model.toAffine.squarefree_f X p
  simp only [AdjoinRoot.mk_X] at hroot
  simp only [tA139, map_sub, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes, hroot]
  rfl

/-- The unit `η = t² − 2t − 4` with inverse `t + 2` and norm `+1`. -/
noncomputable def unitEta139 : curve139a1Model.toAffine.Aˣ :=
  ⟨tA139 ^ 2 - 2 * tA139 - 4, tA139 + 2,
    by linear_combination tA139_cube,
    by linear_combination tA139_cube⟩

/-- The norm-4 generator `π₂ = t² − t − 7` with inverse `(1/2)(t + 1)` and norm `+4`. -/
noncomputable def unitPi139 : curve139a1Model.toAffine.Aˣ :=
  ⟨tA139 ^ 2 - tA139 - 7, algebraMap ℚ 𝐀 (1 / 2) * (tA139 + 1),
    by
      have h2 : algebraMap ℚ 𝐀 (1 / 2) * 2 = 1 := by
        rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one]
      linear_combination algebraMap ℚ 𝐀 (1 / 2) * tA139_cube + h2,
    by
      have h2 : algebraMap ℚ 𝐀 (1 / 2) * 2 = 1 := by
        rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, map_one]
      linear_combination algebraMap ℚ 𝐀 (1 / 2) * tA139_cube + h2⟩

theorem val_unitEta139 : (unitEta139 : 𝐀) = tA139 ^ 2 - 2 * tA139 - 4 := rfl
theorem val_unitPi139 : (unitPi139 : 𝐀) = tA139 ^ 2 - tA139 - 7 := rfl

theorem val_unitPiEta139 :
    ((unitPi139 * unitEta139 : curve139a1Model.toAffine.Aˣ) : 𝐀) = -tA139 ^ 2 + 3 * tA139 + 1 := by
  change (tA139 ^ 2 - tA139 - 7) * (tA139 ^ 2 - 2 * tA139 - 4) = _
  linear_combination (tA139 - 3) * tA139_cube

private theorem norm_in_A_139 (u : curve139a1Model.toAffine.Aˣ) (c0 c1 c2 : ℤ)
    (hu : (u : 𝐀) = (c0 : 𝐀) + (c1 : 𝐀) * tA139 + (c2 : 𝐀) * tA139 ^ 2) :
    Algebra.norm ℚ (u : 𝐀) =
      ((c0 ^ 3 + 16 * c0 ^ 2 * c2 - 8 * c0 * c1 ^ 2 - 27 * c0 * c1 * c2 + 64 * c0 * c2 ^ 2 +
        9 * c1 ^ 3 - 72 * c1 * c2 ^ 2 + 81 * c2 ^ 3 : ℤ) : ℚ) := by
  have hprod := AdjoinRoot.norm_eq_prod_norm_projFactor curve139a1Model.toAffine.f_ne_zero
    curve139a1Model.toAffine.squarefree_f (u : 𝐀)
  rw [Fintype.prod_unique] at hprod
  rw [hprod]
  let p0 : curve139a1Model.toAffine.f.Factors := default
  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_curve139a1Model p0
  have hval : AdjoinRoot.projFactor curve139a1Model.toAffine.f_ne_zero
      curve139a1Model.toAffine.squarefree_f p0 (u : 𝐀) =
      (((c0 : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) + (c1 : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ +
        (c2 : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ ^ 2 : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) :
          AdjoinRoot (p0 : ℚ[X])) := by
    rw [hu]
    simp only [map_add, map_mul, map_pow, map_intCast, projFactor_tA139, ← hθ]
  rw [hval]
  exact (Algebra.coe_norm_int ((c0 : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) +
    (c1 : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ +
    (c2 : 𝓞 (AdjoinRoot (p0 : ℚ[X]))) * θ ^ 2)).symm.trans
    (congrArg Int.cast (Cubic139.norm_coords hmin hgen c0 c1 c2))

theorem norm_unitEta139 : Algebra.norm ℚ (unitEta139 : 𝐀) = 1 := by
  have h := norm_in_A_139 unitEta139 (-4) (-2) 1 (by rw [val_unitEta139]; push_cast; ring)
  norm_num at h; exact h

theorem norm_unitPi139 : Algebra.norm ℚ (unitPi139 : 𝐀) = 4 := by
  have h := norm_in_A_139 unitPi139 (-7) (-1) 1 (by rw [val_unitPi139]; push_cast; ring)
  norm_num at h; exact h

theorem normM_unitEta139 :
    curve139a1Model.toAffine.normM (unitEta139 : curve139a1Model.toAffine.M) = 1 := by
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  exact ⟨1, by simp [norm_unitEta139]⟩

theorem normM_unitPi139 :
    curve139a1Model.toAffine.normM (unitPi139 : curve139a1Model.toAffine.M) = 1 := by
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
  exact ⟨Units.mk0 (2 : ℚ) two_ne_zero, by simp [norm_unitPi139]; norm_num⟩

theorem unitEta139_mem_selmerGroupA :
    ((unitEta139 : curve139a1Model.toAffine.Aˣ) : curve139a1Model.toAffine.M) ∈
      curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_curve139a1Model p
  have heq := Cubic139.generator_eq hmin
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨θ ^ 2 - 2 * θ - 4, θ + 2, by linear_combination heq, by linear_combination heq⟩
  have hb : Units.map (algebraMap (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquivCurve139a1Model p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor curve139a1Model.toAffine.f_ne_zero
        curve139a1Model.toAffine.squarefree_f p).toRingHom.toMonoidHom unitEta139 := by
    ext
    change algebraMap (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
        (AdjoinRoot (p : ℚ[X])) ((factorEquivCurve139a1Model p).symm (uO : 𝓞 (AdjoinRoot (p : ℚ[X])))) =
      AdjoinRoot.projFactor curve139a1Model.toAffine.f_ne_zero
        curve139a1Model.toAffine.squarefree_f p (unitEta139 : 𝐀)
    rw [← algebraMap_factorEquivCurve139a1Model, RingEquiv.apply_symm_apply, val_unitEta139]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (θ ^ 2 - 2 * θ - 4) = _
    simp only [map_sub, map_mul, map_pow, map_ofNat, projFactor_tA139, ← hθ]
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

end UnitsInA139

/-! ### Reduction from `Sel₂` to `A(∅, 2) ∪ [π₂] · A(∅, 2)` -/

theorem isSquare_norm_projFactor_curve139a1Model (u : curve139a1Model.toAffine.Aˣ)
    (hN : curve139a1Model.toAffine.normM (u : curve139a1Model.toAffine.M) = 1)
    (p : curve139a1Model.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor curve139a1Model.toAffine.f_ne_zero
      curve139a1Model.toAffine.squarefree_f p (u : curve139a1Model.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor curve139a1Model.toAffine.f_ne_zero
    curve139a1Model.toAffine.squarefree_f (u : curve139a1Model.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
theorem mem_selmerGroupA_empty_or_mul_pi {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)]
    {m : curve139a1Model.toAffine.M} (hm : m ∈ curve139a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc) :
    m ∈ curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ ∨
      m * (unitPi139 : curve139a1Model.toAffine.M) ∈
        curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS := curve139a1Model.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwo)
    (fun v hv ↦ valuation_a₂_curve139a1Model_of_notMem hv)
    (fun v _ ↦ valuation_a₄_curve139a1Model v)
    (fun v _ ↦ valuation_a₆_curve139a1Model v)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_curve139a1Model_of_notMem hv) hm
  have hN := ((curve139a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  let p0 : curve139a1Model.toAffine.f.Factors := default
  obtain ⟨θ, hmin, hgen, hθ⟩ := exists_generator_curve139a1Model p0
  let e := factorEquivCurve139a1Model p0
  have he := algebraMap_factorEquivCurve139a1Model p0
  let B := curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) p0
  let L := AdjoinRoot (p0 : ℚ[X])
  let θ₁ : B := e.symm (θ + 1)
  let θ₂ : B := e.symm (θ ^ 2 - θ - 7)
  have hmax₁ : (Ideal.span {θ₁} : Ideal B).IsMaximal := by
    have : (Ideal.span {θ + 1} : Ideal (𝓞 L)).IsMaximal := Cubic139.isMaximal_span_p1 hmin hgen
    have hmap : ((Ideal.span {θ + 1} : Ideal (𝓞 L)).map e.symm).IsMaximal :=
      Ideal.map_isMaximal_of_equiv e.symm
    simpa [Ideal.map_span, Set.image_singleton, θ₁] using hmap
  have hmax₂ : (Ideal.span {θ₂} : Ideal B).IsMaximal := by
    have : (Ideal.span {θ ^ 2 - θ - 7} : Ideal (𝓞 L)).IsMaximal :=
      Cubic139.isMaximal_span_p2 hmin hgen
    have hmap : ((Ideal.span {θ ^ 2 - θ - 7} : Ideal (𝓞 L)).map e.symm).IsMaximal :=
      Ideal.map_isMaximal_of_equiv e.symm
    simpa [Ideal.map_span, Set.image_singleton, θ₂] using hmap
  have hne₁ : (Ideal.span {θ₁} : Ideal B) ≠ ⊥ := by
    intro hbot
    have h0 : θ + 1 = 0 := e.symm.injective (by simpa [θ₁] using Ideal.span_singleton_eq_bot.mp hbot)
    have hN1 := Cubic139.absNorm_span_p1 hmin hgen
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hN1; simp at hN1
  have hne₂ : (Ideal.span {θ₂} : Ideal B) ≠ ⊥ := by
    intro hbot
    have h0 : θ ^ 2 - θ - 7 = 0 := e.symm.injective (by simpa [θ₂] using Ideal.span_singleton_eq_bot.mp hbot)
    have hN2 := Cubic139.absNorm_span_p2 hmin hgen
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hN2; simp at hN2
  let w₁ : HeightOneSpectrum B := ⟨Ideal.span {θ₁}, hmax₁.isPrime, hne₁⟩
  let w₂ : HeightOneSpectrum B := ⟨Ideal.span {θ₂}, hmax₂.isPrime, hne₂⟩
  have h12 : θ₁ ∉ w₂.asIdeal := by
    intro hmem
    have heq : w₁.asIdeal = w₂.asIdeal := hmax₁.eq_of_le hmax₂.isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    have hmap := congrArg (Ideal.map e) heq
    simp only [w₁, w₂, Ideal.map_span, Set.image_singleton, θ₁, θ₂, RingEquiv.apply_symm_apply] at hmap
    exact Cubic139.span_p1_ne_span_p2 hmin hgen hmap
  have h21 : θ₂ ∉ w₁.asIdeal := by
    intro hmem
    have heq : w₂.asIdeal = w₁.asIdeal := hmax₂.eq_of_le hmax₁.isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    have hmap := congrArg (Ideal.map e) heq
    simp only [w₁, w₂, Ideal.map_span, Set.image_singleton, θ₁, θ₂, RingEquiv.apply_symm_apply] at hmap
    exact Cubic139.span_p1_ne_span_p2 hmin hgen hmap.symm
  have hN₁ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₁)) = 1 := by
    have he1 : algebraMap B L θ₁ = ((θ + 1 : 𝓞 L) : L) := by
      rw [← he]; change algebraMap (𝓞 L) L (e (e.symm (θ + 1))) = _
      rw [RingEquiv.apply_symm_apply]
    rw [he1, ← Algebra.coe_norm_int, Cubic139.norm_p1 hmin hgen]
    simpa using padicValRat.self (p := 2) (by norm_num)
  have hN₂ : padicValRat 2 (Algebra.norm ℚ (algebraMap B L θ₂)) = 2 := by
    have he2 : algebraMap B L θ₂ = ((θ ^ 2 - θ - 7 : 𝓞 L) : L) := by
      rw [← he]; change algebraMap (𝓞 L) L (e (e.symm (θ ^ 2 - θ - 7))) = _
      rw [RingEquiv.apply_symm_apply]
    rw [he2, ← Algebra.coe_norm_int, Cubic139.norm_p2 hmin hgen,
      show ((4 : ℤ) : ℚ) = ((2 : ℕ) : ℚ) ^ 2 by norm_num,
      padicValRat.pow ((2 : ℕ) : ℚ),
      padicValRat.self (p := 2) (by norm_num)]
    norm_num
  have hunit : ∀ a : B, a ∉ w₁.asIdeal → a ∉ w₂.asIdeal →
      padicValRat 2 (Algebra.norm ℚ (algebraMap B L a)) = 0 := by
    intro a ha1 ha2
    have ha1' : e a ∉ Ideal.span {θ + 1} := fun h ↦ ha1 <| by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact Ideal.mem_span_singleton.mpr ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    have ha2' : e a ∉ Ideal.span {θ ^ 2 - θ - 7} := fun h ↦ ha2 <| by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact Ideal.mem_span_singleton.mpr ⟨e.symm c, by rw [← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 2 (Algebra.norm ℚ ((e a : 𝓞 L) : L)) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact (Int.not_even_iff_odd.mpr (Cubic139.odd_norm_of_notMem_primesAboveTwo hmin hgen ha1' ha2'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))
  have hw_above2 : ∀ w : HeightOneSpectrum B,
      w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo → w = w₁ ∨ w = w₂ := by
    intro w hw
    have h2w : (2 : B) ∈ w.asIdeal := by
      have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw
      rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
      exact h
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 L) ∈ w.asIdeal.map e := by simpa [map_ofNat] using Ideal.mem_map_of_mem e h2w
    rcases Cubic139.eq_span_p1_or_p2_of_two_mem hmin hgen hP h2 with hspan | hspan
    · left; ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {θ₁} := by rw [hspan, Ideal.map_span, Set.image_singleton]
    · right; ext1
      calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
        _ = Ideal.span {θ₂} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  let uL : Lˣ := Units.map (AdjoinRoot.projFactor curve139a1Model.toAffine.f_ne_zero
    curve139a1Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom u
  have hw1_even : (2 : ℤ) ∣ Multiplicative.toAdd (w₁.valuationOfNeZero uL) :=
    two_dvd_w1_valuationOfNeZero_of_isSquare w₁ w₂ rfl rfl h12 h21 hN₁ hN₂ hunit uL
      (by simpa [uL] using isSquare_norm_projFactor_curve139a1Model u hN p0)
  rw [mem_selmerGroupA_iff] at hS
  have hSp0 := hS p0
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp0
  by_cases hpar2 : (2 : ℤ) ∣ Multiplicative.toAdd (w₂.valuationOfNeZero uL)
  · left
    rw [mem_selmerGroupA_iff]
    intro p
    obtain rfl : p = p0 := Subsingleton.elim _ _
    rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
    intro w _
    by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo
    · rcases hw_above2 w hw with rfl | rfl
      · exact hw1_even
      · exact hpar2
    · exact hSp0 w hw
  · right
    have hprod_mk : ((u : curve139a1Model.toAffine.M) * (unitPi139 : curve139a1Model.toAffine.M)) =
        ((u * unitPi139 : curve139a1Model.toAffine.Aˣ) : curve139a1Model.toAffine.M) := rfl
    rw [hprod_mk, mem_selmerGroupA_iff]
    intro p
    obtain rfl : p = p0 := Subsingleton.elim _ _
    rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
    intro w _
    let piL : Lˣ := Units.map (AdjoinRoot.projFactor curve139a1Model.toAffine.f_ne_zero
      curve139a1Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom unitPi139
    have hpi_val : (piL : L) = algebraMap B L θ₂ := by
      change AdjoinRoot.projFactor curve139a1Model.toAffine.f_ne_zero
          curve139a1Model.toAffine.squarefree_f p0 (unitPi139 : curve139a1Model.toAffine.A) =
        algebraMap B L θ₂
      rw [← he]
      have he2 : factorEquivCurve139a1Model p0 θ₂ = θ ^ 2 - θ - 7 := RingEquiv.apply_symm_apply e _
      rw [he2, val_unitPi139]
      simp only [map_sub, map_pow, map_ofNat, projFactor_tA139, ← hθ]
    have hmul_val : Multiplicative.toAdd (w.valuationOfNeZero (uL * piL)) =
        Multiplicative.toAdd (w.valuationOfNeZero uL) +
          Multiplicative.toAdd (w.valuationOfNeZero piL) := by
      rw [map_mul, toAdd_mul]
    have hmap_mul : Units.map (AdjoinRoot.projFactor curve139a1Model.toAffine.f_ne_zero
        curve139a1Model.toAffine.squarefree_f p0).toRingHom.toMonoidHom (u * unitPi139) =
        uL * piL := by simp [uL, piL]
    rw [hmap_mul, hmul_val]
    have hθ₂0 : θ₂ ≠ 0 := fun h0 ↦ hne₂ (by rw [h0, Ideal.span_singleton_eq_bot])
    have hval_pi_w1 : Multiplicative.toAdd (w₁.valuationOfNeZero piL) = 0 := by
      have hv : w₁.valuation L (piL : L) = WithZero.exp (0 : ℤ) := by
        rw [hpi_val, (w₁.valuation_eq_one_iff_notMem (K := L)).mpr h21]; rfl
      have hm : ((w₁.valuationOfNeZero piL : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
          WithZero.exp (Multiplicative.toAdd (w₁.valuationOfNeZero piL)) := rfl
      rw [← w₁.valuationOfNeZero_eq piL, hm, WithZero.exp_inj] at hv
      exact hv
    have hval_pi_w2 : Multiplicative.toAdd (w₂.valuationOfNeZero piL) = -1 := by
      have hv : w₂.valuation L (piL : L) = WithZero.exp (-1 : ℤ) := by
        rw [hpi_val, w₂.valuation_of_algebraMap, w₂.intValuation_singleton hθ₂0 rfl]
      have hm : ((w₂.valuationOfNeZero piL : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
          WithZero.exp (Multiplicative.toAdd (w₂.valuationOfNeZero piL)) := rfl
      rw [← w₂.valuationOfNeZero_eq piL, hm, WithZero.exp_inj] at hv
      exact hv
    by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) B placesAboveTwo
    · rcases hw_above2 w hw with rfl | rfl
      · rw [hval_pi_w1, add_zero]; exact hw1_even
      · rw [hval_pi_w2]; omega
    · have hnotw : θ₂ ∉ w.asIdeal := by
        intro hmem
        have h2mem : (2 : B) ∈ w.asIdeal := by
          have h2eq : (2 : B) = θ₁ * θ₂ := by
            apply e.injective
            simp only [map_ofNat, map_mul, θ₁, θ₂, RingEquiv.apply_symm_apply]
            linear_combination -(Cubic139.generator_eq hmin)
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

theorem card_selmerGroupA_empty_curve139a1Model :
    Nat.card (curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  obtain ⟨θ, hmin, hgen, -⟩ :=
    exists_generator_curve139a1Model (default : curve139a1Model.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic139.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic139.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (curve139a1Model.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ### Local 2-adic obstruction modulo 8 for `[η]`, `[π₂]`, and `[π₂·η]` -/

section LocalObstruction139

private theorem zmod8_sq_cases (d : ZMod 8) :
    d ^ 2 = 1 ∨ (4 * d = 0 ∧ (d ^ 2 = 0 ∨ d ^ 2 = 4)) := by
  revert d; decide

private theorem even_of_point_eta_mod8 :
    (∀ a b c : ZMod 8,
      -2 * a ^ 2 + 8 * a * b - 14 * a * c - 7 * b ^ 2 + 28 * b * c - 20 * c ^ 2 = 7 →
      a ^ 2 - 4 * a * b + 8 * a * c + 4 * b ^ 2 - 14 * b * c + 14 * c ^ 2 = 7 → False) ∧
    (∀ a b c : ZMod 8,
      ((-2 * a ^ 2 + 8 * a * b - 14 * a * c - 7 * b ^ 2 + 28 * b * c - 20 * c ^ 2 = 0 ∧
        a ^ 2 - 4 * a * b + 8 * a * c + 4 * b ^ 2 - 14 * b * c + 14 * c ^ 2 = 0) ∨
       (-2 * a ^ 2 + 8 * a * b - 14 * a * c - 7 * b ^ 2 + 28 * b * c - 20 * c ^ 2 = 4 ∧
        a ^ 2 - 4 * a * b + 8 * a * c + 4 * b ^ 2 - 14 * b * c + 14 * c ^ 2 = 4)) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem even_of_one_eta_mod8 :
    (∀ a b c : ZMod 8,
      -4 * a ^ 2 + 18 * a * b - 36 * a * c - 18 * b ^ 2 + 72 * b * c - 63 * c ^ 2 = 1 →
      -2 * a ^ 2 + 8 * a * b - 14 * a * c - 7 * b ^ 2 + 28 * b * c - 20 * c ^ 2 = 0 →
      a ^ 2 - 4 * a * b + 8 * a * c + 4 * b ^ 2 - 14 * b * c + 14 * c ^ 2 = 0 → False) ∧
    (∀ a b c : ZMod 8,
      (-4 * a ^ 2 + 18 * a * b - 36 * a * c - 18 * b ^ 2 + 72 * b * c - 63 * c ^ 2 = 0 ∨
       -4 * a ^ 2 + 18 * a * b - 36 * a * c - 18 * b ^ 2 + 72 * b * c - 63 * c ^ 2 = 4) →
      -2 * a ^ 2 + 8 * a * b - 14 * a * c - 7 * b ^ 2 + 28 * b * c - 20 * c ^ 2 = 0 →
      a ^ 2 - 4 * a * b + 8 * a * c + 4 * b ^ 2 - 14 * b * c + 14 * c ^ 2 = 0 →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem even_of_point_pi_mod8 :
    (∀ a b c : ZMod 8,
      -a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 - 2 * b * c + 17 * c ^ 2 = 7 →
      a ^ 2 - 2 * a * b + 2 * a * c + b ^ 2 + 2 * b * c - c ^ 2 = 7 → False) ∧
    (∀ a b c : ZMod 8,
      ((-a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 - 2 * b * c + 17 * c ^ 2 = 0 ∧
        a ^ 2 - 2 * a * b + 2 * a * c + b ^ 2 + 2 * b * c - c ^ 2 = 0) ∨
       (-a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 - 2 * b * c + 17 * c ^ 2 = 4 ∧
        a ^ 2 - 2 * a * b + 2 * a * c + b ^ 2 + 2 * b * c - c ^ 2 = 4)) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem even_of_one_pi_mod8 :
    (∀ a b c : ZMod 8,
      -7 * a ^ 2 + 18 * a * b - 18 * a * c - 9 * b ^ 2 + 18 * b * c + 9 * c ^ 2 = 1 →
      -a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 - 2 * b * c + 17 * c ^ 2 = 0 →
      a ^ 2 - 2 * a * b + 2 * a * c + b ^ 2 + 2 * b * c - c ^ 2 = 0 → False) ∧
    (∀ a b c : ZMod 8,
      (-7 * a ^ 2 + 18 * a * b - 18 * a * c - 9 * b ^ 2 + 18 * b * c + 9 * c ^ 2 = 0 ∨
       -7 * a ^ 2 + 18 * a * b - 18 * a * c - 9 * b ^ 2 + 18 * b * c + 9 * c ^ 2 = 4) →
      -a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 - 2 * b * c + 17 * c ^ 2 = 0 →
      a ^ 2 - 2 * a * b + 2 * a * c + b ^ 2 + 2 * b * c - c ^ 2 = 0 →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem even_of_point_piEta_mod8 :
    (∀ a b c : ZMod 8,
      3 * a ^ 2 - 14 * a * b + 30 * a * c + 15 * b ^ 2 - 58 * b * c + 57 * c ^ 2 = 7 →
      -a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 30 * b * c - 29 * c ^ 2 = 7 → False) ∧
    (∀ a b c : ZMod 8,
      ((3 * a ^ 2 - 14 * a * b + 30 * a * c + 15 * b ^ 2 - 58 * b * c + 57 * c ^ 2 = 0 ∧
        -a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 30 * b * c - 29 * c ^ 2 = 0) ∨
       (3 * a ^ 2 - 14 * a * b + 30 * a * c + 15 * b ^ 2 - 58 * b * c + 57 * c ^ 2 = 4 ∧
        -a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 30 * b * c - 29 * c ^ 2 = 4)) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem even_of_one_piEta_mod8 :
    (∀ a b c : ZMod 8,
      a ^ 2 - 18 * a * b + 54 * a * c + 27 * b ^ 2 - 126 * b * c + 135 * c ^ 2 = 1 →
      3 * a ^ 2 - 14 * a * b + 30 * a * c + 15 * b ^ 2 - 58 * b * c + 57 * c ^ 2 = 0 →
      -a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 30 * b * c - 29 * c ^ 2 = 0 → False) ∧
    (∀ a b c : ZMod 8,
      (a ^ 2 - 18 * a * b + 54 * a * c + 27 * b ^ 2 - 126 * b * c + 135 * c ^ 2 = 0 ∨
       a ^ 2 - 18 * a * b + 54 * a * c + 27 * b ^ 2 - 126 * b * c + 135 * c ^ 2 = 4) →
      3 * a ^ 2 - 14 * a * b + 30 * a * c + 15 * b ^ 2 - 58 * b * c + 57 * c ^ 2 = 0 →
      -a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 30 * b * c - 29 * c ^ 2 = 0 →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) := by
  constructor <;> decide

private theorem no_point_of_mod8_139 {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 8)
    (f1 f2 : L → L → L → L) (g1 g2 : ZMod 8 → ZMod 8 → ZMod 8 → ZMod 8)
    (h1_hom : ∀ (a b c : O) (r : O), f1 (a : L) (b : L) (c : L) = (r : L) → g1 (ρ a) (ρ b) (ρ c) = ρ r)
    (h2_hom : ∀ (a b c : O) (r : O), f2 (a : L) (b : L) (c : L) = (r : L) → g2 (ρ a) (ρ b) (ρ c) = ρ r)
    (h1_scale : ∀ (U V W t : L), f1 (U * t) (V * t) (W * t) = t ^ 2 * f1 U V W)
    (h2_scale : ∀ (U V W t : L), f2 (U * t) (V * t) (W * t) = t ^ 2 * f2 U V W)
    (hodd : ∀ a b c : ZMod 8, g1 a b c = 7 → g2 a b c = 7 → False)
    (heven : ∀ a b c : ZMod 8, ((g1 a b c = 0 ∧ g2 a b c = 0) ∨ (g1 a b c = 4 ∧ g2 a b c = 4)) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0)
    (r1 r2 : O) (hr1 : ρ r1 = 7) (hr2 : ρ r2 = 7)
    (U V W D : L) (hD : D ≠ 0)
    (e1 : f1 U V W = (r1 : L) * D ^ 2) (e2 : f2 U V W = (r2 : L) * D ^ 2) : False := by
  obtain ⟨t, ha, hb, hc, hd, hone⟩ := TauTrack.S52.exists_scaling O U V W D hD
  let a : O := ⟨U * t, ha⟩
  let b : O := ⟨V * t, hb⟩
  let c : O := ⟨W * t, hc⟩
  let d : O := ⟨D * t, hd⟩
  have E1 : g1 (ρ a) (ρ b) (ρ c) = 7 * (ρ d) ^ 2 := by
    have h := h1_hom a b c (r1 * d ^ 2) (by
      show f1 (U * t) (V * t) (W * t) = (r1 : L) * (D * t) ^ 2
      rw [h1_scale, e1]; ring)
    simpa [map_mul, map_pow, hr1] using h
  have E2 : g2 (ρ a) (ρ b) (ρ c) = 7 * (ρ d) ^ 2 := by
    have h := h2_hom a b c (r2 * d ^ 2) (by
      show f2 (U * t) (V * t) (W * t) = (r2 : L) * (D * t) ^ 2
      rw [h2_scale, e2]; ring)
    simpa [map_mul, map_pow, hr2] using h
  rcases zmod8_sq_cases (ρ d) with hd1 | ⟨hd4, hd04⟩
  · rw [hd1, mul_one] at E1 E2
    exact hodd _ _ _ E1 E2
  · have E12 : (g1 (ρ a) (ρ b) (ρ c) = 0 ∧ g2 (ρ a) (ρ b) (ρ c) = 0) ∨
        (g1 (ρ a) (ρ b) (ρ c) = 4 ∧ g2 (ρ a) (ρ b) (ρ c) = 4) := by
      rcases hd04 with h0 | h4
      · left; rw [h0] at E1 E2; exact ⟨by simpa using E1, by simpa using E2⟩
      · right; rw [h4] at E1 E2; exact ⟨E1.trans (by decide), E2.trans (by decide)⟩
    obtain ⟨Ha, Hb, Hc⟩ := heven _ _ _ E12
    have h41 : (4 : ZMod 8) * 1 ≠ 0 := by decide
    rcases hone with h | h | h | h
    · exact h41 (by rw [← map_one ρ, show (1 : O) = a from Subtype.ext h.symm]; exact Ha)
    · exact h41 (by rw [← map_one ρ, show (1 : O) = b from Subtype.ext h.symm]; exact Hb)
    · exact h41 (by rw [← map_one ρ, show (1 : O) = c from Subtype.ext h.symm]; exact Hc)
    · exact h41 (by rw [← map_one ρ, show (1 : O) = d from Subtype.ext h.symm]; exact hd4)

private theorem no_one_of_mod8_139 {L : Type*} [Field L] (O : ValuationSubring L)
    (ρ : O →+* ZMod 8)
    (f0 f1 f2 : L → L → L → L) (g0 g1 g2 : ZMod 8 → ZMod 8 → ZMod 8 → ZMod 8)
    (h0_hom : ∀ (a b c : O) (r : O), f0 (a : L) (b : L) (c : L) = (r : L) → g0 (ρ a) (ρ b) (ρ c) = ρ r)
    (h1_hom : ∀ (a b c : O) (r : O), f1 (a : L) (b : L) (c : L) = (r : L) → g1 (ρ a) (ρ b) (ρ c) = ρ r)
    (h2_hom : ∀ (a b c : O) (r : O), f2 (a : L) (b : L) (c : L) = (r : L) → g2 (ρ a) (ρ b) (ρ c) = ρ r)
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
local notation "𝐀" => (curve139a1Model.baseChange L).toAffine.A
set_option quotPrecheck false in
local notation "𝐓" => AdjoinRoot.root (curve139a1Model.baseChange L).toAffine.f

theorem f_curve139a1Model_baseChange :
    (curve139a1Model.baseChange L).toAffine.f =
      X ^ 3 + C (algebraMap ℚ L (5 / 4)) * X ^ 2 +
        C (algebraMap ℚ L (-3)) * X + C (algebraMap ℚ L (-4)) := by
  rw [baseChange_f, f_curve139a1Model]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]

theorem root_A_curve139a1Model_baseChange_eq : 4 * 𝐓 ^ 3 + 5 * 𝐓 ^ 2 - 12 * 𝐓 - 16 = 0 := by
  have h : aeval 𝐓 (X ^ 3 + C (algebraMap ℚ L (5 / 4)) * X ^ 2 +
      C (algebraMap ℚ L (-3)) * X + C (algebraMap ℚ L (-4)) : L[X]) = 0 := by
    rw [← f_curve139a1Model_baseChange]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
  have h1 : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (5 / 4)) = 5 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul,
      show (4 : ℚ) * (5 / 4) = 5 by norm_num, map_ofNat, map_ofNat]
  have h2 : algebraMap L 𝐀 (algebraMap ℚ L (-3)) = -3 := by simp only [map_neg, map_ofNat]
  have h3 : algebraMap L 𝐀 (algebraMap ℚ L (-4)) = -4 := by simp only [map_neg, map_ofNat]
  rw [h2, h3] at h
  linear_combination 4 * h - 𝐓 ^ 2 * h1

noncomputable def tL139 : 𝐀 :=
  𝐓 ^ 2 + algebraMap L 𝐀 (algebraMap ℚ L (5 / 4)) * 𝐓 - 2

theorem mapA_tA139 : curve139a1Model.toAffine.mapA L tA139 = tL139 L := by
  have hroot : curve139a1Model.toAffine.mapA L (AdjoinRoot.root curve139a1Model.toAffine.f) = 𝐓 := by
    rw [← AdjoinRoot.mk_X, mapA_mk, Polynomial.map_X, AdjoinRoot.mk_X]
  simp only [tA139, tL139, map_sub, map_add, map_mul, map_pow, map_ofNat, hroot]
  have hc : curve139a1Model.toAffine.mapA L (algebraMap ℚ curve139a1Model.toAffine.A (5 / 4)) =
      algebraMap L 𝐀 (algebraMap ℚ L (5 / 4)) := by
    change curve139a1Model.toAffine.mapA L (AdjoinRoot.mk _ (C (5 / 4))) = _
    rw [mapA_mk, Polynomial.map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  rw [hc]

theorem tL139_cube : (tL139 L) ^ 3 - 8 * tL139 L - 9 = 0 := by
  have h := congrArg (curve139a1Model.toAffine.mapA L) tA139_cube
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero, mapA_tA139] at h
  exact h

theorem four_T_eq_tL139 : 4 * 𝐓 = (tL139 L) ^ 2 + tL139 L - 7 := by
  have h5 : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (5 / 4)) = 5 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, ← map_ofNat (algebraMap ℚ L) 4, ← map_mul,
      show (4 : ℚ) * (5 / 4) = 5 by norm_num, map_ofNat, map_ofNat]
  have h4t : 4 * tL139 L = 4 * 𝐓 ^ 2 + 5 * 𝐓 - 8 := by
    dsimp only [tL139]; linear_combination 𝐓 * h5
  have h16eq : 16 * ((tL139 L) ^ 2 + tL139 L - 7 - 4 * 𝐓) = 0 := by
    have hsq : 16 * ((tL139 L) ^ 2 + tL139 L - 7 - 4 * 𝐓) =
        (4 * tL139 L) ^ 2 + 4 * (4 * tL139 L) - 112 - 64 * 𝐓 := by ring
    rw [hsq, h4t]
    linear_combination (4 * 𝐓 + 5) * root_A_curve139a1Model_baseChange_eq L
  have h16inv : algebraMap L 𝐀 (algebraMap ℚ L (1 / 16)) * 16 = 1 := by
    rw [← map_ofNat (algebraMap L 𝐀) 16, ← map_mul, ← map_ofNat (algebraMap ℚ L) 16, ← map_mul]
    norm_num
  have hz : (tL139 L) ^ 2 + tL139 L - 7 - 4 * 𝐓 = 0 := by
    calc _ = algebraMap L 𝐀 (algebraMap ℚ L (1 / 16)) * (16 * _) := by rw [← mul_assoc, h16inv, one_mul]
      _ = 0 := by rw [h16eq, mul_zero]
  linear_combination -hz

theorem sixteen_T_sq_eq_tL139 :
    16 * 𝐓 ^ 2 = 67 + 11 * tL139 L - 5 * (tL139 L) ^ 2 := by
  have h := four_T_eq_tL139 L
  have hsq : 16 * 𝐓 ^ 2 = (4 * 𝐓) ^ 2 := by ring
  rw [hsq, h]
  linear_combination (tL139 L + 2) * tL139_cube L

theorem exists_coords_baseChange139 (s : 𝐀) : ∃ U V W : L,
    s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL139 L + algebraMap L 𝐀 W * (tL139 L) ^ 2 := by
  have : CharZero L := algebraRat.charZero L
  have hmonic := (curve139a1Model.baseChange L).toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk (curve139a1Model.baseChange L).toAffine.f
        (p %ₘ (curve139a1Model.baseChange L).toAffine.f) =
      AdjoinRoot.mk (curve139a1Model.baseChange L).toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic
      (AdjoinRoot.mk (curve139a1Model.baseChange L).toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ (curve139a1Model.baseChange L).toAffine.f).degree ≤ 2 := by
    have h1 : (curve139a1Model.baseChange L).toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f (curve139a1Model.baseChange L).toAffine
      rw [h, natDegree_one] at h3; exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    exact_mod_cast degree_le_of_natDegree_le (show _ ≤ 2 by omega)
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : L,
      p %ₘ (curve139a1Model.baseChange L).toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨c0 - (7 / 4 : L) * c1 + (67 / 16 : L) * c2,
    (1 / 4 : L) * c1 + (11 / 16 : L) * c2, (1 / 4 : L) * c1 - (5 / 16 : L) * c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  have h16inv : algebraMap L 𝐀 (1 / 16 : L) * 16 = 1 := by
    rw [← map_ofNat (algebraMap L 𝐀) 16, ← map_mul]; norm_num
  have h4inv : algebraMap L 𝐀 (1 / 4 : L) * 4 = 1 := by
    rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul]; norm_num
  have hT : 𝐓 = algebraMap L 𝐀 (-7 / 4 : L) + algebraMap L 𝐀 (1 / 4 : L) * tL139 L +
      algebraMap L 𝐀 (1 / 4 : L) * (tL139 L) ^ 2 := by
    have heq := four_T_eq_tL139 L
    calc 𝐓 = algebraMap L 𝐀 (1 / 4 : L) * (4 * 𝐓) := by rw [← mul_assoc, h4inv, one_mul]
      _ = algebraMap L 𝐀 (1 / 4 : L) * ((tL139 L) ^ 2 + tL139 L - 7) := by rw [heq]
      _ = _ := by
        have h74 : algebraMap L 𝐀 (-7 / 4 : L) = -7 * algebraMap L 𝐀 (1 / 4 : L) := by
          rw [← map_ofNat (algebraMap L 𝐀) 7, ← map_neg, ← map_mul]; congr 1; ring
        rw [h74]; ring
  have hT2 : 𝐓 ^ 2 = algebraMap L 𝐀 (67 / 16 : L) + algebraMap L 𝐀 (11 / 16 : L) * tL139 L +
      algebraMap L 𝐀 (-5 / 16 : L) * (tL139 L) ^ 2 := by
    have heq := sixteen_T_sq_eq_tL139 L
    calc 𝐓 ^ 2 = algebraMap L 𝐀 (1 / 16 : L) * (16 * 𝐓 ^ 2) := by rw [← mul_assoc, h16inv, one_mul]
      _ = algebraMap L 𝐀 (1 / 16 : L) * (67 + 11 * tL139 L - 5 * (tL139 L) ^ 2) := by rw [heq]
      _ = _ := by
        have h67 : algebraMap L 𝐀 (67 / 16 : L) = 67 * algebraMap L 𝐀 (1 / 16 : L) := by
          rw [← map_ofNat (algebraMap L 𝐀) 67, ← map_mul]; congr 1; ring
        have h11 : algebraMap L 𝐀 (11 / 16 : L) = 11 * algebraMap L 𝐀 (1 / 16 : L) := by
          rw [← map_ofNat (algebraMap L 𝐀) 11, ← map_mul]; congr 1; ring
        have h5 : algebraMap L 𝐀 (-5 / 16 : L) = -5 * algebraMap L 𝐀 (1 / 16 : L) := by
          rw [← map_ofNat (algebraMap L 𝐀) 5, ← map_neg, ← map_mul]; congr 1; ring
        rw [h67, h11, h5]; ring
  rw [hT2, hT]
  have hneg7 : algebraMap L 𝐀 (-7 / 4 : L) = -algebraMap L 𝐀 (7 / 4 : L) := by rw [← map_neg]; congr 1; ring
  have hneg5 : algebraMap L 𝐀 (-5 / 16 : L) = -algebraMap L 𝐀 (5 / 16 : L) := by rw [← map_neg]; congr 1; ring
  rw [hneg7, hneg5]
  simp only [AdjoinRoot.algebraMap_eq]
  ring

theorem coords_eq_zero_baseChange139 (c0 c1 c2 : L)
    (h : algebraMap L 𝐀 c0 + algebraMap L 𝐀 c1 * tL139 L +
      algebraMap L 𝐀 c2 * (tL139 L) ^ 2 = 0) : c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have : CharZero L := algebraRat.charZero L
  have h54 : algebraMap L 𝐀 (5 / 4 : L) = algebraMap L 𝐀 (algebraMap ℚ L (5 / 4)) := by
    congr 1; simp
  have htL : tL139 L = algebraMap L 𝐀 (-2 : L) + algebraMap L 𝐀 (5 / 4 : L) * 𝐓 + 𝐓 ^ 2 := by
    rw [tL139, ← h54]; simp only [map_neg, map_ofNat]; ring
  have htL2 : (tL139 L) ^ 2 = algebraMap L 𝐀 (9 : L) + algebraMap L 𝐀 (11 / 4 : L) * 𝐓 - 𝐓 ^ 2 := by
    have h4 : (tL139 L) ^ 2 = 4 * 𝐓 - tL139 L + 7 := by
      linear_combination -(four_T_eq_tL139 L)
    have h11 : algebraMap L 𝐀 (11 / 4 : L) = 4 - algebraMap L 𝐀 (5 / 4 : L) := by
      rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_sub]; congr 1; ring
    rw [h4, htL, h11]
    simp only [map_neg, map_ofNat]
    ring
  have hpoly : AdjoinRoot.mk (curve139a1Model.baseChange L).toAffine.f
      (C (c1 - c2) * X ^ 2 + C ((5 / 4 : L) * c1 + (11 / 4 : L) * c2) * X +
        C (c0 - 2 * c1 + 9 * c2)) = 0 := by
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
  have hc2 : c2 = 0 := by linear_combination (1 / 4) * (e1 - (5 / 4) * e2)
  have hc1 : c1 = 0 := by linear_combination e2 + hc2
  have hc0 : c0 = 0 := by linear_combination e0 + 2 * hc1 - 9 * hc2
  exact ⟨hc0, hc1, hc2⟩

private theorem eta_mul_sq_coords_139 (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL139 L + algebraMap L 𝐀 W * (tL139 L) ^ 2) :
    ((tL139 L) ^ 2 - 2 * tL139 L - 4) * s ^ 2 =
      algebraMap L 𝐀 (-4 * U ^ 2 + 18 * U * V - 36 * U * W - 18 * V ^ 2 + 72 * V * W - 63 * W ^ 2) +
      algebraMap L 𝐀 (-2 * U ^ 2 + 8 * U * V - 14 * U * W - 7 * V ^ 2 + 28 * V * W - 20 * W ^ 2) * tL139 L +
      algebraMap L 𝐀 (U ^ 2 - 4 * U * V + 8 * U * W + 4 * V ^ 2 - 14 * V * W + 14 * W ^ 2) * (tL139 L) ^ 2 := by
  rw [hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  set t := tL139 L
  linear_combination
    ((2 * u * v - 4 * u * w - 2 * v ^ 2 + 8 * v * w - 7 * w ^ 2) +
     (2 * u * w + v ^ 2 - 4 * v * w + 4 * w ^ 2) * t +
     (2 * v * w - 2 * w ^ 2) * t ^ 2 + w ^ 2 * t ^ 3) * tL139_cube L

private theorem pi_mul_sq_coords_139 (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL139 L + algebraMap L 𝐀 W * (tL139 L) ^ 2) :
    ((tL139 L) ^ 2 - tL139 L - 7) * s ^ 2 =
      algebraMap L 𝐀 (-7 * U ^ 2 + 18 * U * V - 18 * U * W - 9 * V ^ 2 + 18 * V * W + 9 * W ^ 2) +
      algebraMap L 𝐀 (-U ^ 2 + 2 * U * V + 2 * U * W + V ^ 2 - 2 * V * W + 17 * W ^ 2) * tL139 L +
      algebraMap L 𝐀 (U ^ 2 - 2 * U * V + 2 * U * W + V ^ 2 + 2 * V * W - W ^ 2) * (tL139 L) ^ 2 := by
  rw [hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  set t := tL139 L
  linear_combination
    ((2 * u * v - 2 * u * w - v ^ 2 + 2 * v * w + w ^ 2) +
     (2 * u * w + v ^ 2 - 2 * v * w + w ^ 2) * t +
     (2 * v * w - w ^ 2) * t ^ 2 + w ^ 2 * t ^ 3) * tL139_cube L

private theorem piEta_mul_sq_coords_139 (U V W : L) (s : 𝐀)
    (hs : s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL139 L + algebraMap L 𝐀 W * (tL139 L) ^ 2) :
    (-(tL139 L) ^ 2 + 3 * tL139 L + 1) * s ^ 2 =
      algebraMap L 𝐀 (U ^ 2 - 18 * U * V + 54 * U * W + 27 * V ^ 2 - 126 * V * W + 135 * W ^ 2) +
      algebraMap L 𝐀 (3 * U ^ 2 - 14 * U * V + 30 * U * W + 15 * V ^ 2 - 58 * V * W + 57 * W ^ 2) * tL139 L +
      algebraMap L 𝐀 (-U ^ 2 + 6 * U * V - 14 * U * W - 7 * V ^ 2 + 30 * V * W - 29 * W ^ 2) * (tL139 L) ^ 2 := by
  rw [hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap L 𝐀 U = u
  generalize algebraMap L 𝐀 V = v
  generalize algebraMap L 𝐀 W = w
  set t := tL139 L
  linear_combination
    ((-2 * u * v + 6 * u * w + 3 * v ^ 2 - 14 * v * w + 15 * w ^ 2) +
     (-2 * u * w - v ^ 2 + 6 * v * w - 7 * w ^ 2) * t +
     (-2 * v * w + 3 * w ^ 2) * t ^ 2 - w ^ 2 * t ^ 3) * tL139_cube L

variable {L} (O : ValuationSubring L) (ρ : O →+* ZMod 8)

include ρ

/-- Every root `x ∈ L` of `f(x) = 0` has `4 * x ∈ O` and `ρ (4 * x) = 3 (mod 8)`. -/
private theorem four_mul_root_mem_and_mod8_139
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O)
    {x : L} (hx : (curve139a1Model.baseChange L).toAffine.f.eval x = 0) :
    ∃ x0 : O, (x0 : L) = 4 * x ∧ ρ x0 = 3 := by
  have : CharZero L := algebraRat.charZero L
  rw [f_curve139a1Model_baseChange] at hx
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
  have h1 : (4 : L) * algebraMap ℚ L (5 / 4) = 5 := by
    rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul]; norm_num
  have h2 : algebraMap ℚ L (-3) = -3 := by simp
  have h3 : algebraMap ℚ L (-4) = -4 := by simp
  rw [h2, h3] at hx
  have hX0 : (4 * x) ^ 3 + 5 * (4 * x) ^ 2 - 48 * (4 * x) - 256 = 0 := by
    linear_combination 64 * hx - 16 * x ^ 2 * h1
  have hmem : 4 * x ∈ O := by
    rcases O.mem_or_inv_mem (4 * x) with hm | hinv
    · exact hm
    · have hne : 4 * x ≠ 0 := by intro h0; rw [h0] at hX0; norm_num at hX0
      have hxne : x ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero])
      have heq : 4 * x = -5 + 48 * (4 * x)⁻¹ + 256 * ((4 * x)⁻¹) ^ 2 := by
        field_simp [hxne]; linear_combination hX0
      rw [heq]
      exact add_mem (add_mem (neg_mem (by norm_cast; exact natCast_mem O 5))
        (mul_mem (by norm_cast; exact natCast_mem O 48) hinv))
        (mul_mem (by norm_cast; exact natCast_mem O 256) (pow_mem hinv 2))
  let x0 : O := ⟨4 * x, hmem⟩
  have hx0_eq : x0 ^ 3 + 5 * x0 ^ 2 - 48 * x0 - 256 = 0 := by
    apply Subtype.ext; push_cast; exact hX0
  have hmod : (ρ x0) ^ 3 + 5 * (ρ x0) ^ 2 = 0 := by
    have h := congrArg ρ hx0_eq
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
    have h48 : (48 : ZMod 8) = 0 := by decide
    have h256 : (256 : ZMod 8) = 0 := by decide
    rw [h48, h256, zero_mul, sub_zero, sub_zero] at h
    exact h
  have hcases : ρ x0 = 3 ∨ 4 * ρ x0 = 0 := by
    generalize ρ x0 = z at hmod ⊢; revert z hmod; decide
  rcases hcases with h3 | heven1
  · exact ⟨x0, rfl, h3⟩
  · exfalso
    let m : O := ⟨(x0 : L) / 2, hdiv2 x0 heven1⟩
    have hm_eq : 2 * m ^ 3 + 5 * m ^ 2 - 24 * m - 64 = 0 := by
      apply Subtype.ext; push_cast
      show 2 * ((4 * x) / 2) ^ 3 + 5 * ((4 * x) / 2) ^ 2 - 24 * ((4 * x) / 2) - 64 = 0
      linear_combination (1 / 4) * hX0
    have hm_mod : 2 * (ρ m) ^ 3 + 5 * (ρ m) ^ 2 = 0 := by
      have h := congrArg ρ hm_eq
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
      have h24 : (24 : ZMod 8) = 0 := by decide
      have h64 : (64 : ZMod 8) = 0 := by decide
      rw [h24, h64, zero_mul, sub_zero, sub_zero] at h
      exact h
    have heven2 : 4 * ρ m = 0 := by generalize ρ m = z at hm_mod ⊢; revert z hm_mod; decide
    let n : O := ⟨(m : L) / 2, hdiv2 m heven2⟩
    have hn_eq : 4 * n ^ 3 + 5 * n ^ 2 - 12 * n - 16 = 0 := by
      apply Subtype.ext; push_cast
      show 4 * (((4 * x) / 2) / 2) ^ 3 + 5 * (((4 * x) / 2) / 2) ^ 2 -
        12 * (((4 * x) / 2) / 2) - 16 = 0
      linear_combination (1 / 16) * hX0
    have hn_mod : 4 * (ρ n) ^ 3 + 5 * (ρ n) ^ 2 - 4 * (ρ n) = 0 := by
      have h := congrArg ρ hn_eq
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
      have h12 : (12 : ZMod 8) = 4 := by decide
      have h16 : (16 : ZMod 8) = 0 := by decide
      rw [h12, h16, sub_zero] at h
      exact h
    have heven3 : 4 * ρ n = 0 := by generalize ρ n = z at hn_mod ⊢; revert z hn_mod; decide
    let r : O := ⟨(n : L) / 2, hdiv2 n heven3⟩
    have hr_eq : 8 * r ^ 3 + 5 * r ^ 2 - 6 * r - 4 = 0 := by
      apply Subtype.ext; push_cast
      show 8 * ((((4 * x) / 2) / 2) / 2) ^ 3 + 5 * ((((4 * x) / 2) / 2) / 2) ^ 2 -
        6 * ((((4 * x) / 2) / 2) / 2) - 4 = 0
      linear_combination (1 / 64) * hX0
    have hr_mod : 5 * (ρ r) ^ 2 - 6 * (ρ r) - 4 = 0 := by
      have h := congrArg ρ hr_eq
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h
      have h8 : (8 : ZMod 8) = 0 := by decide
      rw [h8] at h; linear_combination h
    generalize ρ r = z at hr_mod; revert z hr_mod; decide

private theorem notMem_localCondition_of_mod8_139
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O)
    (u : curve139a1Model.toAffine.Aˣ) (αL : 𝐀)
    (hval : ((Units.map (curve139a1Model.toAffine.mapA L).toMonoidHom u : 𝐀ˣ) : 𝐀) = αL)
    (f0 f1 f2 : L → L → L → L) (g0 g1 g2 : ZMod 8 → ZMod 8 → ZMod 8 → ZMod 8)
    (hcoords : ∀ (U V W : L) (s : 𝐀),
      s = algebraMap L 𝐀 U + algebraMap L 𝐀 V * tL139 L + algebraMap L 𝐀 W * (tL139 L) ^ 2 →
      αL * s ^ 2 = algebraMap L 𝐀 (f0 U V W) + algebraMap L 𝐀 (f1 U V W) * tL139 L +
        algebraMap L 𝐀 (f2 U V W) * (tL139 L) ^ 2)
    (h0_hom : ∀ (a b c : O) (r : O), f0 (a : L) (b : L) (c : L) = (r : L) → g0 (ρ a) (ρ b) (ρ c) = ρ r)
    (h1_hom : ∀ (a b c : O) (r : O), f1 (a : L) (b : L) (c : L) = (r : L) → g1 (ρ a) (ρ b) (ρ c) = ρ r)
    (h2_hom : ∀ (a b c : O) (r : O), f2 (a : L) (b : L) (c : L) = (r : L) → g2 (ρ a) (ρ b) (ρ c) = ρ r)
    (h0_scale : ∀ (U V W t : L), f0 (U * t) (V * t) (W * t) = t ^ 2 * f0 U V W)
    (h1_scale : ∀ (U V W t : L), f1 (U * t) (V * t) (W * t) = t ^ 2 * f1 U V W)
    (h2_scale : ∀ (U V W t : L), f2 (U * t) (V * t) (W * t) = t ^ 2 * f2 U V W)
    (hpt_odd : ∀ a b c : ZMod 8, g1 a b c = 7 → g2 a b c = 7 → False)
    (hpt_even : ∀ a b c : ZMod 8, ((g1 a b c = 0 ∧ g2 a b c = 0) ∨ (g1 a b c = 4 ∧ g2 a b c = 4)) →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0)
    (h1_odd : ∀ a b c : ZMod 8, g0 a b c = 1 → g1 a b c = 0 → g2 a b c = 0 → False)
    (h1_even : ∀ a b c : ZMod 8, (g0 a b c = 0 ∨ g0 a b c = 4) → g1 a b c = 0 → g2 a b c = 0 →
      4 * a = 0 ∧ 4 * b = 0 ∧ 4 * c = 0) :
    ((u : curve139a1Model.toAffine.Aˣ) : curve139a1Model.toAffine.M) ∉
      curve139a1Model.toAffine.localCondition L := by
  classical
  have : CharZero L := algebraRat.charZero L
  rw [mem_localCondition_iff, localRes_mk]
  set uL : 𝐀ˣ := Units.map (curve139a1Model.toAffine.mapA L).toMonoidHom u with huL
  have hinv : (uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) = 1 := Units.mul_inv _
  rintro ⟨P, hP⟩
  have hP' : (curve139a1Model.baseChange L).toAffine.μ₀ (Multiplicative.toAdd P) =
      ((uL : 𝐀ˣ) : (curve139a1Model.baseChange L).toAffine.M) := by
    rw [← μ_apply]; exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    have h1 : ((uL : 𝐀ˣ) : (curve139a1Model.baseChange L).toAffine.M) = 1 := hP'.symm
    rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h1
    obtain ⟨z, hz⟩ := h1
    have key : αL * (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 = 1 := by
      rw [← hval, mul_pow, hz]
      linear_combination ((uL : 𝐀) * ((uL⁻¹ : 𝐀ˣ) : 𝐀) + 1) * hinv
    obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange139 L (z * ((uL⁻¹ : 𝐀ˣ) : 𝐀))
    have hk := hcoords U V W _ hs
    rw [key] at hk
    have hz0 : algebraMap L 𝐀 (f0 U V W - 1) + algebraMap L 𝐀 (f1 U V W) * tL139 L +
        algebraMap L 𝐀 (f2 U V W) * (tL139 L) ^ 2 = 0 := by
      simp only [map_sub, map_one]; linear_combination -hk
    obtain ⟨e0, e1, e2⟩ := coords_eq_zero_baseChange139 L _ _ _ hz0
    exact no_one_of_mod8_139 O ρ f0 f1 f2 g0 g1 g2 h0_hom h1_hom h2_hom h0_scale h1_scale h2_scale
      h1_odd h1_even U V W 1 one_ne_zero (by linear_combination e0) e1 e2
  · rw [hPt, μ₀_some] at hP'
    by_cases hx : (curve139a1Model.baseChange L).toAffine.f.eval x = 0
    · rw [μX_of_eval_f_eq_zero hx] at hP'
      obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
      have hu' : uL = (isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit * z ^ 2 := by
        have hz' : z ^ 2 = ((isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hx).unit)⁻¹ * uL := hz
        rw [hz', mul_inv_cancel_left]
      have hv := congrArg Units.val hu'
      rw [Units.val_mul, IsUnit.unit_spec, hval, Units.val_pow_eq_pow_val, map_add, map_sub,
        AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hv
      have key : αL * (4 * ((z⁻¹ : 𝐀ˣ) : 𝐀)) ^ 2 =
          16 * (algebraMap L 𝐀 x - 𝐓 +
            AdjoinRoot.mk (curve139a1Model.baseChange L).toAffine.f
              ((curve139a1Model.baseChange L).toAffine.fCofactor x)) := by
        have h1 : αL * ((z⁻¹ : 𝐀ˣ) : 𝐀) ^ 2 = algebraMap L 𝐀 x - 𝐓 +
            AdjoinRoot.mk (curve139a1Model.baseChange L).toAffine.f
              ((curve139a1Model.baseChange L).toAffine.fCofactor x) := by
          rw [hv, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]
        linear_combination 16 * h1
      obtain ⟨x0, hx0, hx0_mod⟩ := four_mul_root_mem_and_mod8_139 O ρ hdiv2 hx
      have ha₂ : (curve139a1Model.baseChange L).toAffine.a₂ = algebraMap ℚ L (5 / 4) := by
        simp [WeierstrassCurve.baseChange, curve139a1Model]
      have ha₄ : (curve139a1Model.baseChange L).toAffine.a₄ = algebraMap ℚ L (-3) := by
        simp [WeierstrassCurve.baseChange, curve139a1Model]
      have h4a2 : (4 : L) * algebraMap ℚ L (5 / 4) = 5 := by
        rw [← map_ofNat (algebraMap ℚ L) 4, ← map_mul]; norm_num
      have hcof : 16 * (algebraMap L 𝐀 x - 𝐓 +
            AdjoinRoot.mk (curve139a1Model.baseChange L).toAffine.f
              ((curve139a1Model.baseChange L).toAffine.fCofactor x)) =
          algebraMap L 𝐀 ((x0 : L) ^ 2 + 2 * (x0 : L) + 12) +
          algebraMap L 𝐀 ((x0 : L) + 12) * tL139 L +
          algebraMap L 𝐀 ((x0 : L) - 4) * (tL139 L) ^ 2 := by
        have h4x : algebraMap L 𝐀 (x0 : L) = 4 * algebraMap L 𝐀 x := by
          rw [hx0, map_mul, map_ofNat]
        have h4a2A : (4 : 𝐀) * algebraMap L 𝐀 (algebraMap ℚ L (5 / 4)) = 5 := by
          rw [← map_ofNat (algebraMap L 𝐀) 4, ← map_mul, h4a2, map_ofNat]
        rw [fCofactor, ha₂, ha₄]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X]
        rw [← AdjoinRoot.algebraMap_eq, h4x]
        linear_combination (4 * algebraMap L 𝐀 x + 4 * 𝐓) * h4a2A +
          (4 * algebraMap L 𝐀 x + 1) * four_T_eq_tL139 L + sixteen_T_sq_eq_tL139 L
      obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange139 L (4 * ((z⁻¹ : 𝐀ˣ) : 𝐀))
      have hk := hcoords U V W _ hs
      rw [key, hcof] at hk
      have hz0 : algebraMap L 𝐀 (f0 U V W - ((x0 : L) ^ 2 + 2 * (x0 : L) + 12)) +
          algebraMap L 𝐀 (f1 U V W - ((x0 : L) + 12)) * tL139 L +
          algebraMap L 𝐀 (f2 U V W - ((x0 : L) - 4)) * (tL139 L) ^ 2 = 0 := by
        simp only [map_add, map_sub] at hk ⊢; linear_combination -hk
      obtain ⟨-, e1, e2⟩ := coords_eq_zero_baseChange139 L _ _ _ hz0
      refine no_point_of_mod8_139 O ρ f1 f2 g1 g2 h1_hom h2_hom h1_scale h2_scale hpt_odd hpt_even
        (x0 + 12) (x0 - 4) ?_ ?_ U V W 1 one_ne_zero ?_ ?_
      · simp only [map_add, map_ofNat, hx0_mod]; decide
      · simp only [map_sub, map_ofNat, hx0_mod]; decide
      · change f1 U V W = ((x0 : L) + 12) * 1 ^ 2; linear_combination e1
      · change f2 U V W = ((x0 : L) - 4) * 1 ^ 2; linear_combination e2
    · rw [μX_of_eval_f_ne_zero hx] at hP'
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
      obtain ⟨U, V, W, hs⟩ := exists_coords_baseChange139 L (2 * ((z⁻¹ : 𝐀ˣ) : 𝐀))
      have hk := hcoords U V W _ hs
      rw [key] at hk
      have h4xT : 4 * (algebraMap L 𝐀 x - 𝐓) =
          algebraMap L 𝐀 (4 * x + 7) + algebraMap L 𝐀 (-1 : L) * tL139 L +
            algebraMap L 𝐀 (-1 : L) * (tL139 L) ^ 2 := by
        simp only [map_add, map_mul, map_neg, map_one, map_ofNat]
        linear_combination -(four_T_eq_tL139 L)
      rw [h4xT] at hk
      have hz0 : algebraMap L 𝐀 (f0 U V W - (4 * x + 7)) +
          algebraMap L 𝐀 (f1 U V W - (-1)) * tL139 L +
          algebraMap L 𝐀 (f2 U V W - (-1)) * (tL139 L) ^ 2 = 0 := by
        simp only [map_sub] at hk ⊢; linear_combination -hk
      obtain ⟨-, e1, e2⟩ := coords_eq_zero_baseChange139 L _ _ _ hz0
      refine no_point_of_mod8_139 O ρ f1 f2 g1 g2 h1_hom h2_hom h1_scale h2_scale hpt_odd hpt_even
        (-1) (-1) (by simp only [map_neg, map_one]; decide)
        (by simp only [map_neg, map_one]; decide) U V W 1 one_ne_zero ?_ ?_
      · change f1 U V W = (-1 : L) * 1 ^ 2; linear_combination e1
      · change f2 U V W = (-1 : L) * 1 ^ 2; linear_combination e2

theorem unitEta139_notMem_localCondition
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O) :
    ((unitEta139 : curve139a1Model.toAffine.Aˣ) : curve139a1Model.toAffine.M) ∉
      curve139a1Model.toAffine.localCondition L := by
  refine notMem_localCondition_of_mod8_139 O ρ hdiv2 unitEta139 ((tL139 L) ^ 2 - 2 * tL139 L - 4) ?_
    (fun U V W ↦ -4 * U ^ 2 + 18 * U * V - 36 * U * W - 18 * V ^ 2 + 72 * V * W - 63 * W ^ 2)
    (fun U V W ↦ -2 * U ^ 2 + 8 * U * V - 14 * U * W - 7 * V ^ 2 + 28 * V * W - 20 * W ^ 2)
    (fun U V W ↦ U ^ 2 - 4 * U * V + 8 * U * W + 4 * V ^ 2 - 14 * V * W + 14 * W ^ 2)
    (fun a b c ↦ -4 * a ^ 2 + 18 * a * b - 36 * a * c - 18 * b ^ 2 + 72 * b * c - 63 * c ^ 2)
    (fun a b c ↦ -2 * a ^ 2 + 8 * a * b - 14 * a * c - 7 * b ^ 2 + 28 * b * c - 20 * c ^ 2)
    (fun a b c ↦ a ^ 2 - 4 * a * b + 8 * a * c + 4 * b ^ 2 - 14 * b * c + 14 * c ^ 2)
    (eta_mul_sq_coords_139 L) ?_ ?_ ?_ (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) even_of_point_eta_mod8.1 even_of_point_eta_mod8.2
    even_of_one_eta_mod8.1 even_of_one_eta_mod8.2
  · simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, val_unitEta139,
      map_sub, map_mul, map_pow, map_ofNat, mapA_tA139]
  · intro a b c r hr
    have hO : -4 * a ^ 2 + 18 * a * b - 36 * a * c - 18 * b ^ 2 + 72 * b * c - 63 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : -2 * a ^ 2 + 8 * a * b - 14 * a * c - 7 * b ^ 2 + 28 * b * c - 20 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : a ^ 2 - 4 * a * b + 8 * a * c + 4 * b ^ 2 - 14 * b * c + 14 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO

theorem unitPi139_notMem_localCondition
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O) :
    ((unitPi139 : curve139a1Model.toAffine.Aˣ) : curve139a1Model.toAffine.M) ∉
      curve139a1Model.toAffine.localCondition L := by
  refine notMem_localCondition_of_mod8_139 O ρ hdiv2 unitPi139 ((tL139 L) ^ 2 - tL139 L - 7) ?_
    (fun U V W ↦ -7 * U ^ 2 + 18 * U * V - 18 * U * W - 9 * V ^ 2 + 18 * V * W + 9 * W ^ 2)
    (fun U V W ↦ -U ^ 2 + 2 * U * V + 2 * U * W + V ^ 2 - 2 * V * W + 17 * W ^ 2)
    (fun U V W ↦ U ^ 2 - 2 * U * V + 2 * U * W + V ^ 2 + 2 * V * W - W ^ 2)
    (fun a b c ↦ -7 * a ^ 2 + 18 * a * b - 18 * a * c - 9 * b ^ 2 + 18 * b * c + 9 * c ^ 2)
    (fun a b c ↦ -a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 - 2 * b * c + 17 * c ^ 2)
    (fun a b c ↦ a ^ 2 - 2 * a * b + 2 * a * c + b ^ 2 + 2 * b * c - c ^ 2)
    (pi_mul_sq_coords_139 L) ?_ ?_ ?_ (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) even_of_point_pi_mod8.1 even_of_point_pi_mod8.2
    even_of_one_pi_mod8.1 even_of_one_pi_mod8.2
  · simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, val_unitPi139,
      map_sub, map_pow, map_ofNat, mapA_tA139]
  · intro a b c r hr
    have hO : -7 * a ^ 2 + 18 * a * b - 18 * a * c - 9 * b ^ 2 + 18 * b * c + 9 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : -a ^ 2 + 2 * a * b + 2 * a * c + b ^ 2 - 2 * b * c + 17 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : a ^ 2 - 2 * a * b + 2 * a * c + b ^ 2 + 2 * b * c - c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO

theorem unitPiEta139_notMem_localCondition
    (hdiv2 : ∀ a : O, 4 * ρ a = 0 → (a : L) / 2 ∈ O) :
    (((unitPi139 * unitEta139 : curve139a1Model.toAffine.Aˣ) : curve139a1Model.toAffine.M)) ∉
      curve139a1Model.toAffine.localCondition L := by
  refine notMem_localCondition_of_mod8_139 O ρ hdiv2 (unitPi139 * unitEta139)
    (-(tL139 L) ^ 2 + 3 * tL139 L + 1) ?_
    (fun U V W ↦ U ^ 2 - 18 * U * V + 54 * U * W + 27 * V ^ 2 - 126 * V * W + 135 * W ^ 2)
    (fun U V W ↦ 3 * U ^ 2 - 14 * U * V + 30 * U * W + 15 * V ^ 2 - 58 * V * W + 57 * W ^ 2)
    (fun U V W ↦ -U ^ 2 + 6 * U * V - 14 * U * W - 7 * V ^ 2 + 30 * V * W - 29 * W ^ 2)
    (fun a b c ↦ a ^ 2 - 18 * a * b + 54 * a * c + 27 * b ^ 2 - 126 * b * c + 135 * c ^ 2)
    (fun a b c ↦ 3 * a ^ 2 - 14 * a * b + 30 * a * c + 15 * b ^ 2 - 58 * b * c + 57 * c ^ 2)
    (fun a b c ↦ -a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 30 * b * c - 29 * c ^ 2)
    (piEta_mul_sq_coords_139 L) ?_ ?_ ?_ (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring)
    (fun _ _ _ _ ↦ by ring) even_of_point_piEta_mod8.1 even_of_point_piEta_mod8.2
    even_of_one_piEta_mod8.1 even_of_one_piEta_mod8.2
  · change curve139a1Model.toAffine.mapA L ((unitPi139 * unitEta139 : curve139a1Model.toAffine.Aˣ) :
        curve139a1Model.toAffine.A) = _
    rw [val_unitPiEta139]
    simp only [map_add, map_neg, map_mul, map_pow, map_one, map_ofNat, mapA_tA139]
  · intro a b c r hr
    have hO : a ^ 2 - 18 * a * b + 54 * a * c + 27 * b ^ 2 - 126 * b * c + 135 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : 3 * a ^ 2 - 14 * a * b + 30 * a * c + 15 * b ^ 2 - 58 * b * c + 57 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO
  · intro a b c r hr
    have hO : -a ^ 2 + 6 * a * b - 14 * a * c - 7 * b ^ 2 + 30 * b * c - 29 * c ^ 2 = r :=
      Subtype.ext (by push_cast; exact hr)
    simpa [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] using congrArg ρ hO

end LocalObstruction139

/-! ### Completion at 2 (`ZMod 8`), trivial 2-Selmer group, rank 0, and `Ш(139a1)[2] = 0` -/

noncomputable abbrev placeTwo139 : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)

noncomputable def reductionModEight139 : placeTwo139.adicCompletionIntegers ℚ →+* ZMod 8 :=
  ((ZMod.ringEquivCongr (by norm_num : 2 ^ 3 = 8)).toRingHom.comp
    (PadicInt.toZModPow (p := ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ)) 3)).comp
    (RingHomClass.toRingHom (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨2, Nat.prime_two⟩).symm)

private theorem zmod8_cast_eq_zero_of_four_mul_139 :
    ∀ z : ZMod (2 ^ 3), (4 : ZMod (2 ^ 3)) * z = 0 → (ZMod.cast z : ZMod (2 ^ 1)) = 0 := by
  decide

theorem div_two_mem_of_four_mul_modEight_139 (a : placeTwo139.adicCompletionIntegers ℚ)
    (h : 4 * reductionModEight139 a = 0) :
    (a : placeTwo139.adicCompletion ℚ) / 2 ∈ placeTwo139.adicCompletionIntegers ℚ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let e := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) p2
  let x : ℤ_[p2] := e.symm a
  have h1 : PadicInt.toZModPow 1 x = 0 := by
    rw [← PadicInt.cast_toZModPow 1 3 (by decide) x]
    have hx8 : (4 : ZMod (2 ^ 3)) * PadicInt.toZModPow 3 x = 0 := by
      have hc := congrArg (ZMod.ringEquivCongr (by norm_num : 2 ^ 3 = 8)).symm h
      simp only [reductionModEight139, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, map_mul, map_ofNat, map_zero, RingEquiv.symm_apply_apply] at hc
      exact hc
    exact zmod8_cast_eq_zero_of_four_mul_139 (PadicInt.toZModPow 3 x) hx8
  have hmem : x ∈ Ideal.span {(2 : ℤ_[p2]) ^ 1} :=
    (SetLike.ext_iff.mp (PadicInt.ker_toZModPow 1) x).mp h1
  rw [pow_one, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  have ha : a = e (2 * b) := by simpa [x] using congrArg e hb
  have haL : (a : placeTwo139.adicCompletion ℚ) / 2 = (e b : placeTwo139.adicCompletion ℚ) := by
    have h2 : (2 : placeTwo139.adicCompletion ℚ) ≠ 0 := by norm_num
    rw [div_eq_iff h2]
    have hmul : e (2 * b) = 2 * e b := by rw [map_mul, map_ofNat]
    have hval := congrArg Subtype.val (ha.trans hmul)
    change (a : placeTwo139.adicCompletion ℚ) = 2 * (e b : placeTwo139.adicCompletion ℚ) at hval
    linear_combination hval
  rw [haL]
  exact (e b).2

theorem unitEta139_ne_one :
    ((unitEta139 : curve139a1Model.toAffine.Aˣ) : curve139a1Model.toAffine.M) ≠ 1 :=
  fun h ↦ @unitEta139_notMem_localCondition _ _
    (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo139)
    (placeTwo139.adicCompletionIntegers ℚ) reductionModEight139 div_two_mem_of_four_mul_modEight_139
    (h ▸ Subgroup.one_mem _)

private theorem eq_one_or_eq_of_card_le_two139 {G : Type*} [Group G] [Finite G]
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
theorem eq_one_or_eq_unitEta139 {m : curve139a1Model.toAffine.M}
    (hmA : m ∈ curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
    (hN : curve139a1Model.toAffine.normM m = 1) :
    m = 1 ∨ m = ((unitEta139 : curve139a1Model.toAffine.Aˣ) : curve139a1Model.toAffine.M) := by
  have hA := card_selmerGroupA_empty_curve139a1Model
  have : Finite (curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := curve139a1Model.toAffine.normM.domRestrict
      (curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  let n : curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, curve139a1Model.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change curve139a1Model.toAffine.normM (QuotientGroup.mk (-1 : curve139a1Model.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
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
    (G := curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [hA] at hmul
  have hker : Nat.card φ.ker ≤ 2 := by nlinarith
  let e : φ.ker := ⟨⟨_, unitEta139_mem_selmerGroupA⟩, by rw [MonoidHom.mem_ker]; exact normM_unitEta139⟩
  have he : e ≠ 1 := fun h ↦ unitEta139_ne_one
    (congrArg (fun x : φ.ker ↦
      ((x : curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve139a1Model.toAffine.M)) h)
  let k : φ.ker := ⟨⟨m, hmA⟩, by rw [MonoidHom.mem_ker]; exact hN⟩
  rcases eq_one_or_eq_of_card_le_two139 hker he k with h | h
  · exact Or.inl (congrArg (fun x : φ.ker ↦
      ((x : curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve139a1Model.toAffine.M)) h)
  · exact Or.inr (congrArg (fun x : φ.ker ↦
      ((x : curve139a1Model.toAffine.selmerGroupA (𝓞 ℚ) ∅) : curve139a1Model.toAffine.M)) h)

open scoped Classical in
theorem selmerGroup₂_curve139a1Model_eq_bot {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    curve139a1Model.toAffine.selmerGroup₂ (𝓞 ℚ) Loc = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hm' := (curve139a1Model.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm
  have hloc2 := hm'.2.1 placeTwo139
  rcases mem_selmerGroupA_empty_or_mul_pi Loc hm with hmA | hmPiA
  · rcases eq_one_or_eq_unitEta139 hmA hm'.1 with h | h
    · exact h
    · exact absurd (h ▸ hloc2) (@unitEta139_notMem_localCondition _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo139)
        (placeTwo139.adicCompletionIntegers ℚ) reductionModEight139 div_two_mem_of_four_mul_modEight_139)
  · set pM : curve139a1Model.toAffine.M := QuotientGroup.mk unitPi139
    set eM : curve139a1Model.toAffine.M := QuotientGroup.mk unitEta139
    have hNpi : curve139a1Model.toAffine.normM (m * pM) = 1 := by
      rw [map_mul, hm'.1, normM_unitPi139, one_mul]
    have hsqPi : pM * pM = 1 := M.mul_self pM
    rcases eq_one_or_eq_unitEta139 hmPiA hNpi with h | h
    · have hm_eq : m = ((unitPi139 : curve139a1Model.toAffine.Aˣ) : curve139a1Model.toAffine.M) := by
        calc m = m * 1 := (mul_one m).symm
          _ = m * (pM * pM) := by rw [hsqPi]
          _ = (m * pM) * pM := (mul_assoc m pM pM).symm
          _ = 1 * pM := by rw [h]
          _ = pM := one_mul pM
      exact absurd (hm_eq ▸ hloc2) (@unitPi139_notMem_localCondition _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo139)
        (placeTwo139.adicCompletionIntegers ℚ) reductionModEight139 div_two_mem_of_four_mul_modEight_139)
    · have hm_eq : m = ((unitPi139 * unitEta139 : curve139a1Model.toAffine.Aˣ) :
          curve139a1Model.toAffine.M) := by
        calc m = m * 1 := (mul_one m).symm
          _ = m * (pM * pM) := by rw [hsqPi]
          _ = (m * pM) * pM := (mul_assoc m pM pM).symm
          _ = eM * pM := by rw [h]
          _ = pM * eM := mul_comm eM pM
          _ = _ := rfl
      exact absurd (hm_eq ▸ hloc2) (@unitPiEta139_notMem_localCondition _ _
        (HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ placeTwo139)
        (placeTwo139.adicCompletionIntegers ℚ) reductionModEight139 div_two_mem_of_four_mul_modEight_139)

open scoped Classical in
theorem range_μ_curve139a1Model_eq_bot [inst : DecidableEq ℚ] :
    (μ (W := curve139a1Model.toAffine)).range = ⊥ := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hSel := curve139a1Model.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) hm
  rw [selmerGroup₂_curve139a1Model_eq_bot] at hSel
  exact hSel

noncomputable def pointEquiv139 :
    curve139a1Model.toAffine.Point ≃+ E139Q.toAffine.Point := by
  rw [← variableChange139_smul]
  exact Point.addEquivVariableChange E139Q variableChange139

theorem finrank_point_curve139a1Model [inst : DecidableEq ℚ] :
    finrank ℤ curve139a1Model.toAffine.Point = 0 := by
  have hfg : AddGroup.FG curve139a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve139a1Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve139a1Model.toAffine.card_range_μ
  rw [@range_μ_curve139a1Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  have h3 := Nat.dvd_one.mp (Dvd.intro _ h.symm)
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  omega

theorem finrank_point_E139Q : finrank ℤ E139Q.toAffine.Point = 0 := by
  rw [← pointEquiv139.toIntLinearEquiv.finrank_eq]
  exact finrank_point_curve139a1Model

theorem card_ker_nsmul_two_curve139a1Model [inst : DecidableEq ℚ] :
    Nat.card (nsmulAddMonoidHom (α := curve139a1Model.toAffine.Point) 2).ker = 1 := by
  have hfg : AddGroup.FG curve139a1Model.toAffine.Point :=
    fg_point_of_numberField (W := curve139a1Model.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := curve139a1Model.toAffine.card_range_μ
  rw [@range_μ_curve139a1Model_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  exact Nat.dvd_one.mp (Dvd.intro_left _ h.symm)

theorem sha_torsionBy_two_curve139a1Model : AddSubgroup.torsionBy curve139a1Model.sha 2 = ⊥ := by
  refine TauTrack.S51.ShaTwo.sha_torsionBy_two_eq_bot _ (isUnit_iff_ne_zero.2 (by norm_num)) ?_
  rw [selmerGroup₂_curve139a1Model_eq_bot, Subgroup.card_bot, finrank_point_curve139a1Model,
    card_ker_nsmul_two_curve139a1Model]
  norm_num

/-- **`Ш(139a1)[2] = 0`**. -/
theorem sha_torsionBy_two_E139Q : AddSubgroup.torsionBy E139Q.sha 2 = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange variableChange139
    variableChange139_smul 2 sha_torsionBy_two_curve139a1Model

end TauTrack.Level139
