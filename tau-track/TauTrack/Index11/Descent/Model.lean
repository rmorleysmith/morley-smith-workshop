import TauTrack.S52.Rank11
import TauTrack.S48.HeegnerInfiniteOrder

/-!
# The 2-descent for `E^{(−7)}`: the model, the cubic field, and `im μ ≤ A(S, 2) ∩ ker N`

`E^{(−7)} : y² = f(x) = x³ + 28x² − 7840x + 433552` is S48's `twistModel (−7)`, the twist of 11a1 by
`−7`, with `disc f = −2⁸·7⁶·11⁵`. The root `T` of `f` is `98β − 56β²` for a root `β` of
`X³ − 2X² + 2`, so the étale algebra of the descent is the cubic field of discriminant `−44` of S52
(`Cubic44`), as for 11a3. Conversely `β = −T²/5929 − T/1694 + 192/121`.

* `W7`, `baseChange_twistModel_neg7`: the model over `ℚ`.
* `irreducible_f_W7`: `f` has no root modulo 3.
* `exists_generator_W7`: the generator `θ = q(T)` of the field factor, with minimal polynomial
  `X³ − 2X² + 2`, the hypothesis of `Cubic44`.
* `S154`: the places of `ℚ` dividing `154 = 2·7·11`.
* `range_μ_W7_le`: **the image of the descent map lies in `A(S154, 2) ∩ ker N`.**
* `betaA`, `betaA_eq`, `T_eq_betaA`: `β = q(T)` in the algebra `A = ℚ[X]⧸(f)`, a root of the cubic,
  with `T = 98β − 56β²`.

S79 stage K3, lane A (`docs/CS-K3-INDEX-11.md` §6).
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open scoped NumberField

namespace TauTrack.Index11.Descent

/-! ### The model -/

/-- `E^{(−7)} : y² = x³ + 28x² − 7840x + 433552` over `ℚ`. -/
abbrev W7 : WeierstrassCurve ℚ := ⟨0, 28, 0, -7840, 433552⟩

instance : W7.IsCharNeTwoNF := ⟨rfl, rfl⟩

/-- `W7` is S48's `twistModel (−7)` over `ℚ`. -/
theorem baseChange_twistModel_neg7 : (S48.twistModel (-7)).baseChange ℚ = W7 := by
  ext <;> simp [S48.twistModel]

instance : W7.IsElliptic :=
  baseChange_twistModel_neg7 ▸ S48.isElliptic_twistModel (by norm_num)

theorem f_W7 : W7.toAffine.f = X ^ 3 + C 28 * X ^ 2 + C (-7840) * X + C 433552 := rfl

theorem discr_f_W7 : W7.toAffine.f.discr = -(2 ^ 8 * 7 ^ 6 * 11 ^ 5) := by
  rw [f_W7, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]

private theorem irreducible_map_f7 :
    Irreducible ((X ^ 3 + 28 * X ^ 2 - 7840 * X + 433552 : ℤ[X]).map (algebraMap ℤ ℚ)) :=
  Monic.irreducible_map_of_natDegree_eq_three (by monicity!) (by compute_degree!) fun m hm => by
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) hm
    push_cast [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at h3
    generalize (m : ZMod 3) = y at h3
    revert y
    decide

theorem f_W7_eq_map :
    W7.toAffine.f = (X ^ 3 + 28 * X ^ 2 - 7840 * X + 433552 : ℤ[X]).map (algebraMap ℤ ℚ) := by
  rw [f_W7]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, map_neg, C_ofNat]
  ring

/-- `f` is irreducible over `ℚ`: it has no root modulo 3. -/
theorem irreducible_f_W7 : Irreducible W7.toAffine.f := by
  rw [f_W7_eq_map]
  exact irreducible_map_f7

/-- `f` has no rational root. -/
theorem eval_f_W7_ne_zero (x : ℚ) : W7.toAffine.f.eval x ≠ 0 := fun hx ↦ by
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_f_W7 hx)
  rw [natDegree_f] at h1
  exact absurd h1 (by norm_num)

/-- The étale algebra of the descent is a field: its only factor is `f`. -/
noncomputable instance : Unique W7.toAffine.f.Factors where
  default := ⟨_, irreducible_f_W7, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_W7 p.dvd

theorem coe_factor_W7 (p : W7.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + C 28 * X ^ 2 + C (-7840) * X + C 433552 := by
  rw [Subsingleton.elim p default]
  rfl

instance (p : W7.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_W7_eq (p : W7.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 + 28 * AdjoinRoot.root (p : ℚ[X]) ^ 2 -
      7840 * AdjoinRoot.root (p : ℚ[X]) + 433552 = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X]))
      (X ^ 3 + C 28 * X ^ 2 + C (-7840) * X + C 433552 : ℚ[X]) = 0 := by
    rw [← coe_factor_W7 p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat] at h
  linear_combination h

/-- `q(t) = −t²/5929 − t/1694 + 192/121`, so that `β = q(T)`. -/
def qPoly {R : Type*} [Field R] [CharZero R] (t : R) : R :=
  -t ^ 2 / 5929 - t / 1694 + 192 / 121

/-- `q(T)³ − 2q(T)² + 2 = 0` and `98q(T) − 56q(T)² = T` whenever `f(T) = 0`. -/
theorem qPoly_spec {R : Type*} [Field R] [CharZero R] {t : R}
    (ht : t ^ 3 + 28 * t ^ 2 - 7840 * t + 433552 = 0) :
    qPoly t ^ 3 - 2 * qPoly t ^ 2 + 2 = 0 ∧ 98 * qPoly t - 56 * qPoly t ^ 2 = t := by
  unfold qPoly
  constructor
  · linear_combination (-t ^ 3 / 208422380089 + 5 * t ^ 2 / 59549251454 + 653 * t / 17014071844 +
      1537 / 694451912) * ht
  · linear_combination (24 / 717409 - 8 * t / 5021863) * ht

/-- **The generator `θ = q(T)` of the field factor**: an integer of minimal polynomial
`X³ − 2X² + 2` that generates the field, the hypotheses of `Cubic44`. -/
theorem exists_generator_W7 (p : W7.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - 2 * X ^ 2 + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) = qPoly (AdjoinRoot.root (p : ℚ[X])) := by
  obtain ⟨hq, hrq⟩ := qPoly_spec (root_factor_W7_eq p)
  set r := AdjoinRoot.root (p : ℚ[X])
  have hri : _root_.IsIntegral ℤ (qPoly r) := ⟨X ^ 3 - 2 * X ^ 2 + 2, by monicity!, by
    rw [← aeval_def]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    exact hq⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨qPoly r, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) = qPoly r := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - 2 * X ^ 2 + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      exact hq
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        S52.irreducible_cubic44_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      ← hrq, ← hθ]
    have hmem := Algebra.self_mem_adjoin_singleton ℚ (θ : AdjoinRoot (p : ℚ[X]))
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ 98) hmem)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ 56) (Subalgebra.pow_mem _ hmem 2))

/-! ### `im μ ≤ A(S, 2) ∩ ker N` for `S` the places dividing 154 -/

/-- The places of `ℚ` dividing `154 = 2·7·11`. -/
def S154 : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | (154 : 𝓞 ℚ) ∈ v.asIdeal}

theorem valuation_natCast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ) n, v.valuation_of_algebraMap]
  exact v.intValuation_le_one _

/-- A divisor of 154 is a unit at every place outside `S154`. -/
theorem valuation_natCast_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ S154) {n : ℕ}
    (hn : n ∣ 154) : v.valuation ℚ (n : ℚ) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ) n, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  obtain ⟨k, hk⟩ := hn
  intro h
  apply hv
  have h' := v.asIdeal.mul_mem_right (k : 𝓞 ℚ) h
  rw [← Nat.cast_mul, ← hk] at h'
  exact h'

theorem valuation_a₂_W7 (v : HeightOneSpectrum (𝓞 ℚ)) : v.valuation ℚ W7.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ ((28 : ℕ) : ℚ) ≤ 1
  exact valuation_natCast_le_one v 28

theorem valuation_a₄_W7 (v : HeightOneSpectrum (𝓞 ℚ)) : v.valuation ℚ W7.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ (-((7840 : ℕ) : ℚ)) ≤ 1
  rw [Valuation.map_neg]
  exact valuation_natCast_le_one v 7840

theorem valuation_a₆_W7 (v : HeightOneSpectrum (𝓞 ℚ)) : v.valuation ℚ W7.toAffine.a₆ ≤ 1 := by
  change v.valuation ℚ ((433552 : ℕ) : ℚ) ≤ 1
  exact valuation_natCast_le_one v 433552

theorem valuation_discr_f_W7 {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ S154) :
    v.valuation ℚ W7.toAffine.f.discr = 1 := by
  rw [discr_f_W7, Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, map_pow,
    show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, show (7 : ℚ) = ((7 : ℕ) : ℚ) by norm_num,
    show (11 : ℚ) = ((11 : ℕ) : ℚ) by norm_num, valuation_natCast_of_notMem hv (by norm_num),
    valuation_natCast_of_notMem hv (by norm_num), valuation_natCast_of_notMem hv (by norm_num)]
  simp

open scoped Classical in
/-- **The image of the descent map lies in `A(S154, 2) ∩ ker N`**: TauCeti's step 6 with the places
dividing 154, and the norm condition. -/
theorem range_μ_W7_le :
    (μ (W := W7.toAffine)).range ≤
      W7.toAffine.selmerGroupA (𝓞 ℚ) S154 ⊓ (normM (W := W7.toAffine)).ker :=
  le_inf (W7.toAffine.range_μ_le_selmerGroupA (𝓞 ℚ) (fun v _ ↦ valuation_a₂_W7 v)
    (fun v _ ↦ valuation_a₄_W7 v) (fun v _ ↦ valuation_a₆_W7 v)
    (fun _ hv ↦ valuation_discr_f_W7 hv)) range_μ_le_ker_normM

/-! ### The factor ring is `𝓞 K` -/

/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_W7 (p : W7.toAffine.f.Factors) :
    IsIntegralClosure (W7.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (W7.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquivW7 (p : W7.toAffine.f.Factors) :
    W7.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (W7.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquivW7 (p : W7.toAffine.f.Factors)
    (b : W7.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (factorEquivW7 p b) =
      algebraMap (W7.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-! ### `β = q(T)` in the algebra `A` -/

local notation "𝐀" => W7.toAffine.A
local notation "𝐓" => AdjoinRoot.root W7.toAffine.f

theorem root_A_W7_eq : 𝐓 ^ 3 + 28 * 𝐓 ^ 2 - 7840 * 𝐓 + 433552 = 0 := by
  have h : aeval 𝐓 W7.toAffine.f = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  rw [f_W7] at h
  simp only [map_add, map_mul, map_pow, aeval_X, map_neg, map_ofNat] at h
  linear_combination h

/-- `1/11858` in `A`, with `11858 = 2·7²·11²`. -/
noncomputable def cA : 𝐀 := algebraMap ℚ 𝐀 (1 / 11858)

theorem cA_mul : cA * 11858 = 1 := by
  rw [cA, ← map_ofNat (algebraMap ℚ 𝐀), ← map_mul]
  norm_num

/-- `β = q(T) = (−2T² − 7T + 18816)/11858` in `A`. -/
noncomputable def betaA : 𝐀 := cA * (-2 * 𝐓 ^ 2 - 7 * 𝐓 + 18816)

/-- `β³ − 2β² + 2 = 0` in `A`. -/
theorem betaA_eq : betaA ^ 3 - 2 * betaA ^ 2 + 2 = 0 := by
  unfold betaA
  linear_combination cA ^ 3 * (-8 * 𝐓 ^ 3 + 140 * 𝐓 ^ 2 + 63994 * 𝐓 + 3690337) * root_A_W7_eq +
    (2 * cA ^ 2 * (-2 * 𝐓 ^ 2 - 7 * 𝐓 + 18816) ^ 2 -
      2 * ((11858 * cA) ^ 2 + 11858 * cA + 1)) * cA_mul

/-- `T = 98β − 56β²` in `A`. -/
theorem T_eq_betaA : 𝐓 = 98 * betaA - 56 * betaA ^ 2 := by
  unfold betaA
  linear_combination (-(cA ^ 2 * (4704 - 224 * 𝐓))) * root_A_W7_eq -
    (-98 * cA * (-2 * 𝐓 ^ 2 - 7 * 𝐓 + 18816) + 𝐓 * (11858 * cA + 1)) * cA_mul

end TauTrack.Index11.Descent
