import TauTrack.S52.Rank11
import TauTrack.Corners.Twists.InertThree
import TauTrack.Corners.Twists.Twist99

/-!
# The twist `11a3 ⊗ χ₋₃` has rank 0: the descent image is trivial

`E₉₉ : y² − 3y = x³ + 3x² − 9` (`Twist99.curve99`). Completing the square, `y ↦ y + 3/2`, gives
`W : y² = f(x) = x³ + 3x² − 27/4`, of discriminant `−3⁶ · 11`; `θ = −2T/3` satisfies
`θ³ − 2θ² + 2 = 0`, so the étale algebra of the 2-descent is again the cubic field of
discriminant `−44` (`S52.Cubic44`), as for 11a3 itself (`S52.Rank11`): the twist by `χ₋₃` changes
the curve but not its 2-division field.

* `selmerGroup₂_model99_le_selmerGroupA_empty`: **every Selmer class is unramified**. Outside
  `{2, 3}` this is TauCeti's bound (the discriminant of `f` has `11` to the first power); at the
  prime `(θ)` above 2 and at the inert prime `(3)` (`InertThree`) the valuation is even because the
  norm is a square (`v₂(N θ) = 1`, `v₃(N 3) = 3`).
* `card_selmerGroupA_empty_model99`: `#A(∅, 2) = 4`.
* `unitEta`: `η = 1 − θ`, of norm 1; the classes of square norm in `A(∅, 2)` are `1` and `[η]`.
* `eta_mul_sq_ne_point`: **`x − T ≠ η·s²` for every rational `x`**. With `T = −3θ/2` and
  `4s = U + Vθ + Wθ²` this is the system `i = 0`, `ii = −6` (after scaling), which has no rational
  solution by descent at 2 (`no_rat_point_six`; the system of 11a3 has `ii = 2`, and the two agree
  modulo 4).
* `range_μ_model99_eq_bot`: **`E(ℚ) = 2E(ℚ)`**, and `finrank_point_E99`: **`rank E₉₉(ℚ) = 0`**.

Cassels' and Cremona's 2-descent by the cubic algebra, assembled as in `S52.Rank11`.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain Module
open TauTrack.S51 (NormClass)
open scoped NumberField

namespace TauTrack.Corners.Twists.Descent99

open TauTrack.S52 TauTrack.Corners.Twists.Twist99

/-! ### The parity obstruction with `ii = −6` -/

private theorem exists_eq_two_mul {a : ℤ} (h : (2 : ZMod 4) * (a : ZMod 4) = 0) :
    ∃ a' : ℤ, a = 2 * a' := by
  have h4 : ((2 * a : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) 4).mp h4
  exact ⟨k, by omega⟩

/-- **The descent for a point of the twist.** In integers, `i = 0` and `ii = −6d²` force `d = 0`:
modulo 4 the system is that of 11a3 (`S52.even_of_point_mod_four`). -/
theorem int_point_descent_six : ∀ (n : ℕ) (a b c d : ℤ), d.natAbs = n →
    b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 = 0 →
    a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = -6 * d ^ 2 → d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c d hn h1 h2
    by_contra hd
    have e1 := congrArg (Int.cast : ℤ → ZMod 4) h1
    have e2 := congrArg (Int.cast : ℤ → ZMod 4) h2
    push_cast at e1 e2
    have h4 : (4 : ZMod 4) = 0 := by decide
    have e2' : (a : ZMod 4) ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 = 2 * (d : ZMod 4) ^ 2 := by
      linear_combination e2 + (-2 * (d : ZMod 4) ^ 2) * h4
    obtain ⟨ha, hb, hc, hd'⟩ := even_of_point_mod_four _ _ _ _ e1 e2'
    obtain ⟨a', rfl⟩ := exists_eq_two_mul ha
    obtain ⟨b', rfl⟩ := exists_eq_two_mul hb
    obtain ⟨c', rfl⟩ := exists_eq_two_mul hc
    obtain ⟨d', rfl⟩ := exists_eq_two_mul hd'
    have hd0 : d' ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
    have hlt : d'.natAbs < n := by
      have h2 : (2 : ℤ).natAbs = 2 := rfl
      rw [← hn, Int.natAbs_mul, h2]
      have := Int.natAbs_pos.mpr hd0
      omega
    refine hd0 (ih _ hlt a' b' c' d' rfl ?_ ?_)
    · linarith
    · linarith

/-- **No rational point of the twist has class `η`**: `i = 0`, `ii = −6` has no rational
solution. -/
theorem no_rat_point_six (U V W : ℚ)
    (h1 : V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2 = 0)
    (h2 : U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2 = -6) : False := by
  obtain ⟨a, b, c, d, hd, ha, hb, hc⟩ := exists_common_denominator U V W
  refine hd (int_point_descent_six _ a b c d rfl ?_ ?_)
  · have : ((b ^ 2 + 2 * a * b + 2 * a * c + 4 * b * c + 2 * c ^ 2 : ℤ) : ℚ) = ((0 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h1
    exact_mod_cast this
  · have : ((a ^ 2 - 2 * a * b - 4 * b * c - 2 * c ^ 2 : ℤ) : ℚ) = ((-6 * d ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [ha, hb, hc]
      linear_combination (d : ℚ) ^ 2 * h2
    exact_mod_cast this

/-! ### The model `y² = x³ + 3x² − 27/4` -/

/-- The model `y² = x³ + 3x² − 27/4` of `E₉₉`. -/
abbrev model99 : WeierstrassCurve ℚ := ⟨0, 3, 0, 0, -27 / 4⟩

instance : model99.IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem Δ_model99 : model99.Δ = -8019 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : model99.IsElliptic := by
  rw [isElliptic_iff, Δ_model99]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The change of variables `y ↦ y + 3/2` (`u = 1`, `r = s = 0`, `t = 3/2`) from `E₉₉`. -/
def variableChange99 : VariableChange ℚ := ⟨1, 0, 0, 3 / 2⟩

theorem variableChange99_smul : variableChange99 • E99 = model99 := by
  ext <;> simp [variableChange99, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆] <;> norm_num

theorem f_model99 : model99.toAffine.f = X ^ 3 + C 3 * X ^ 2 + C (-27 / 4) := by
  change X ^ 3 + C 3 * X ^ 2 + C 0 * X + C (-27 / 4) = _
  rw [map_zero, zero_mul, add_zero]

theorem discr_f_model99 : model99.toAffine.f.discr = -(8019 / 16) := by
  rw [f_model99, discr_of_degree_eq_three (by compute_degree <;> norm_num)]
  norm_num [coeff_add, coeff_X_pow, coeff_C, coeff_C_mul_X_pow]

/-! ### The cubic field: `θ = −2T/3` is a root of `X³ − 2X² + 2` -/

/-- `f` has no rational root: a root `x` would give the root `−2x/3` of `X³ − 2X² + 2`. -/
theorem eval_f_model99_ne_zero (x : ℚ) : model99.toAffine.f.eval x ≠ 0 := by
  rw [f_model99]
  intro hx
  have hroot : IsRoot (X ^ 3 - 2 * X ^ 2 + 2 : ℚ[X]) (-2 / 3 * x) := by
    simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C,
      eval_ofNat] at hx ⊢
    linear_combination (-8 / 27) * hx
  have h1 := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root irreducible_cubic44_rat hroot)
  have h3 : (X ^ 3 - 2 * X ^ 2 + 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  rw [h3] at h1
  exact absurd h1 (by norm_num)

/-- `f = X³ + 3X² − 27/4` is irreducible over `ℚ`. -/
theorem irreducible_f_model99 : Irreducible model99.toAffine.f := by
  have hd : model99.toAffine.f.natDegree = 3 := natDegree_f _
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  exact eval_f_model99_ne_zero x hx

/-- The étale algebra of the descent is a field: its only factor is `f`. -/
noncomputable instance : Unique model99.toAffine.f.Factors where
  default := ⟨_, irreducible_f_model99, monic_f _, dvd_rfl⟩
  uniq p := Subtype.ext <| eq_of_monic_of_associated p.monic (monic_f _) <|
    p.irreducible.associated_of_dvd irreducible_f_model99 p.dvd

theorem coe_factor_model99 (p : model99.toAffine.f.Factors) :
    (p : ℚ[X]) = X ^ 3 + C 3 * X ^ 2 + C (-27 / 4) := by
  rw [Subsingleton.elim p default]
  exact f_model99

instance (p : model99.toAffine.f.Factors) : NumberField (AdjoinRoot (p : ℚ[X])) :=
  .of_module_finite ℚ _

theorem root_factor_model99_eq (p : model99.toAffine.f.Factors) :
    AdjoinRoot.root (p : ℚ[X]) ^ 3 + 3 * AdjoinRoot.root (p : ℚ[X]) ^ 2 +
      algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-27 / 4) = 0 := by
  have h : aeval (AdjoinRoot.root (p : ℚ[X])) (X ^ 3 + C 3 * X ^ 2 + C (-27 / 4) : ℚ[X]) = 0 := by
    rw [← coe_factor_model99 p]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
  rwa [map_ofNat] at h

/-- `(−2/3)³ = −8/27`, `(−2/3)² = 4/9` and `(−8/27)·(−27/4) = 2` under `algebraMap ℚ`. -/
theorem algebraMap_identities {R : Type*} [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (-2 / 3) ^ 3 = algebraMap ℚ R (-8 / 27) ∧
      algebraMap ℚ R (-2 / 3) ^ 2 = algebraMap ℚ R (4 / 9) ∧
      algebraMap ℚ R (-8 / 27) * 3 = -2 * algebraMap ℚ R (4 / 9) ∧
      algebraMap ℚ R (-8 / 27) * algebraMap ℚ R (-27 / 4) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_pow]; norm_num
  · rw [← map_pow]; norm_num
  · rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_neg,
      ← map_mul]
    norm_num
  · rw [← map_mul, ← map_ofNat (algebraMap ℚ R) 2]
    norm_num

/-- **`θ = (−2/3)·T` is a root of `X³ − 2X² + 2`**, in any `ℚ`-algebra where
`T³ + 3T² − 27/4 = 0`. -/
theorem theta_rel {R : Type*} [CommRing R] [Algebra ℚ R] {T : R}
    (hT : T ^ 3 + 3 * T ^ 2 + algebraMap ℚ R (-27 / 4) = 0) :
    (algebraMap ℚ R (-2 / 3) * T) ^ 3 - 2 * (algebraMap ℚ R (-2 / 3) * T) ^ 2 + 2 = 0 := by
  obtain ⟨e1, e2, e3, e4⟩ := algebraMap_identities (R := R)
  linear_combination algebraMap ℚ R (-8 / 27) * hT + T ^ 3 * e1 - 2 * T ^ 2 * e2 - T ^ 2 * e3 - e4

/-- **The generator `θ = −2T/3` of the field factor**, an integer of minimal polynomial
`X³ − 2X² + 2` that generates the field: the hypotheses of `Cubic44`. -/
theorem exists_generator_model99 (p : model99.toAffine.f.Factors) :
    ∃ θ : 𝓞 (AdjoinRoot (p : ℚ[X])), minpoly ℤ θ = X ^ 3 - 2 * X ^ 2 + 2 ∧
      Algebra.adjoin ℚ {(θ : AdjoinRoot (p : ℚ[X]))} = ⊤ ∧
      (θ : AdjoinRoot (p : ℚ[X])) =
        algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-2 / 3) * AdjoinRoot.root (p : ℚ[X]) := by
  set r := AdjoinRoot.root (p : ℚ[X])
  have hr := root_factor_model99_eq p
  have hrel := theta_rel hr
  have hri : _root_.IsIntegral ℤ (algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-2 / 3) * r) :=
    ⟨X ^ 3 - 2 * X ^ 2 + 2, by monicity!, by
      rw [← aeval_def]
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
      exact hrel⟩
  let θ : 𝓞 (AdjoinRoot (p : ℚ[X])) := ⟨_, hri⟩
  have hθ : (θ : AdjoinRoot (p : ℚ[X])) =
      algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-2 / 3) * r := rfl
  refine ⟨θ, ?_, ?_, hθ⟩
  · have hroot : aeval (θ : AdjoinRoot (p : ℚ[X])) (X ^ 3 - 2 * X ^ 2 + 2 : ℤ[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, hθ]
      exact hrel
    rw [← RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic (RingOfIntegers.isIntegral_coe θ))
      (by monicity!) ((minpoly.irreducible (RingOfIntegers.isIntegral_coe θ)).associated_of_dvd
        irreducible_cubic44_int
        (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral_coe θ) hroot))
  · have hrθ : r = (-3 / 2 : ℚ) • (θ : AdjoinRoot (p : ℚ[X])) := by
      rw [hθ, Algebra.smul_def, ← mul_assoc, ← map_mul]
      norm_num
    have hgen : Algebra.adjoin ℚ {r} = ⊤ := AdjoinRoot.adjoinRoot_eq_top
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, SetLike.mem_coe, hrθ]
    exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ _) _

/-! ### Every Selmer class is unramified, at 2 and 3 too -/

/-- The places above 2 and 3. -/
def placesAboveTwoThree : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (2 : 𝓞 ℚ) ∈ v.asIdeal ∨ (3 : 𝓞 ℚ) ∈ v.asIdeal}

theorem valuation_two_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ placesAboveTwoThree) :
    v.valuation ℚ 2 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 2, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact fun h ↦ hv (Or.inl h)

theorem valuation_three_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ placesAboveTwoThree) :
    v.valuation ℚ 3 = 1 := by
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 3, v.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  exact fun h ↦ hv (Or.inr h)

theorem valuation_a₂_model99 (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ model99.toAffine.a₂ ≤ 1 := by
  change v.valuation ℚ 3 ≤ 1
  rw [← map_ofNat (algebraMap (𝓞 ℚ) ℚ) 3]
  exact v.valuation_le_one _

theorem valuation_a₄_model99 (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ model99.toAffine.a₄ ≤ 1 := by
  change v.valuation ℚ 0 ≤ 1
  rw [map_zero]
  exact zero_le

theorem valuation_a₆_model99_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwoThree) : v.valuation ℚ model99.toAffine.a₆ = 1 := by
  change v.valuation ℚ (-27 / 4) = 1
  rw [neg_div, Valuation.map_neg, div_eq_mul_inv, map_mul, map_inv₀,
    show (27 : ℚ) = 3 ^ 3 by norm_num, show (4 : ℚ) = 2 ^ 2 by norm_num, map_pow, map_pow,
    valuation_three_of_notMem hv, valuation_two_of_notMem hv]
  simp

theorem exp_neg_one_le_valuation_discr_model99_of_notMem {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ placesAboveTwoThree) :
    WithZero.exp (-1) ≤ v.valuation ℚ model99.toAffine.f.discr := by
  have hsq : Squarefree (11 : ℤ) :=
    Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 11).squarefree
  have h := Rat.HeightOneSpectrum.exp_neg_one_le_valuation_intCast v hsq
  rw [discr_f_model99, Valuation.map_neg, div_eq_mul_inv, map_mul, map_inv₀,
    show (8019 : ℚ) = 11 * 3 ^ 6 by norm_num, show (16 : ℚ) = 2 ^ 4 by norm_num, map_mul, map_pow,
    map_pow, valuation_two_of_notMem hv, valuation_three_of_notMem hv, one_pow, one_pow, inv_one,
    mul_one, mul_one]
  exact_mod_cast h

/-- TauCeti's factor ring is also the integral closure of `ℤ` in the field factor. -/
instance isIntegralClosure_factor_model99 (p : model99.toAffine.f.Factors) :
    IsIntegralClosure (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ℤ
      (AdjoinRoot (p : ℚ[X])) := by
  have : IsIntegralClosure (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (𝓞 ℚ)
      (AdjoinRoot (p : ℚ[X])) := integralClosure.isIntegralClosure _ _
  exact TauCeti.IsIntegralClosure.tower_bot (A := 𝓞 ℚ)

/-- The factor ring is `𝓞 K`. -/
noncomputable def factorEquiv99 (p : model99.toAffine.f.Factors) :
    model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p ≃+* 𝓞 (AdjoinRoot (p : ℚ[X])) :=
  (IsIntegralClosure.equiv ℤ (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
    (AdjoinRoot (p : ℚ[X])) (𝓞 (AdjoinRoot (p : ℚ[X])))).toRingEquiv

theorem algebraMap_factorEquiv99 (p : model99.toAffine.f.Factors)
    (b : model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) :
    algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (factorEquiv99 p b) =
      algebraMap (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) (AdjoinRoot (p : ℚ[X])) b :=
  IsIntegralClosure.algebraMap_equiv ℤ _ (AdjoinRoot (p : ℚ[X])) _ b

/-- A prime of the factor ring above 2 or 3 contains 2 or 3. -/
theorem two_or_three_mem (p : model99.toAffine.f.Factors)
    (w : HeightOneSpectrum (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ) _ placesAboveTwoThree) :
    (2 : model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal ∨
      (3 : model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal := by
  have h : (2 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal ∨
      (3 : 𝓞 ℚ) ∈ (HeightOneSpectrum.under (𝓞 ℚ) w).asIdeal := hw
  rcases h with h | h
  · rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact Or.inl h
  · rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_ofNat] at h
    exact Or.inr h

/-- **The parity at 2**, for the prime `(θ)` above 2. -/
theorem two_dvd_of_two_mem (p : model99.toAffine.f.Factors)
    (w : HeightOneSpectrum (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h2w : (2 : model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_model99 p
  let e := factorEquiv99 p
  have he := algebraMap_factorEquiv99 p
  have hθw : w.asIdeal = Ideal.span {e.symm θ} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h2 : (2 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h2w
      rwa [map_ofNat] at h
    have hspan := Cubic44.eq_span_generator_of_two_mem hmin hgen hP h2
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {e.symm θ} := by rw [hspan, Ideal.map_span, Set.image_singleton]
  refine TauTrack.S51.two_dvd_toAdd_valuationOfNeZero_of_isSquare w hθw ?_ (fun a ha ↦ ?_) u hu
  · rw [← he, RingEquiv.apply_symm_apply]
    change padicValRat 2 (Algebra.norm ℚ (θ : AdjoinRoot (p : ℚ[X]))) = 1
    rw [← Algebra.coe_norm_int, Cubic44.norm_generator hmin hgen,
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
    exact (Int.not_even_iff_odd.mpr (Cubic44.odd_norm_of_notMem_span_generator hmin hgen ha'))
      (even_iff_two_dvd.mpr (by exact_mod_cast h))

/-- **The parity at 3**, for the inert prime `(3)`: `v₃(N 3) = 3` is odd. -/
theorem two_dvd_of_three_mem (p : model99.toAffine.f.Factors)
    (w : HeightOneSpectrum (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p))
    (h3w : (3 : model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) ∈ w.asIdeal)
    (u : (AdjoinRoot (p : ℚ[X]))ˣ) (hu : IsSquare (Algebra.norm ℚ (u : AdjoinRoot (p : ℚ[X])))) :
    (2 : ℤ) ∣ Multiplicative.toAdd (w.valuationOfNeZero u) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_model99 p
  let e := factorEquiv99 p
  have he := algebraMap_factorEquiv99 p
  have h3w' : w.asIdeal = Ideal.span {(3 : model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)} := by
    have hP : (w.asIdeal.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have h3 : (3 : 𝓞 (AdjoinRoot (p : ℚ[X]))) ∈ w.asIdeal.map e := by
      have h := Ideal.mem_map_of_mem e h3w
      rwa [map_ofNat] at h
    have hne : w.asIdeal.map e ≠ ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr w.ne_bot
    have hM : (w.asIdeal.map e).IsMaximal := hP.isMaximal hne
    have hspan := InertThree.eq_span_three_of_three_mem hmin hgen hM h3
    calc w.asIdeal = (w.asIdeal.map e).map e.symm := (Ideal.map_of_equiv e).symm
      _ = Ideal.span {(3 : model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)} := by
        rw [hspan, Ideal.map_span, Set.image_singleton, map_ofNat]
  refine InertThree.two_dvd_toAdd_valuationOfNeZero_of_isSquare_of_odd (p := 3) (k := 3) w
    (by decide) h3w' ?_ (fun a ha ↦ ?_) u hu
  · rw [map_ofNat, ← map_ofNat (algebraMap ℚ (AdjoinRoot (p : ℚ[X]))) 3, Algebra.norm_algebraMap,
      Cubic44.finrank_eq_three hmin hgen, padicValRat.pow]
    have h3 : padicValRat 3 (3 : ℚ) = 1 := by
      have := padicValRat.self (p := 3) (by norm_num)
      exact_mod_cast this
    rw [h3]
    norm_num
  · have ha' : e a ∉ Ideal.span {(3 : 𝓞 (AdjoinRoot (p : ℚ[X])))} := fun h ↦ ha <| by
      rw [h3w', Ideal.mem_span_singleton]
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
      exact ⟨e.symm c, by rw [← map_ofNat e.symm 3, ← map_mul, ← hc, RingEquiv.symm_apply_apply]⟩
    rw [← he]
    change padicValRat 3 (Algebra.norm ℚ ((e a : 𝓞 (AdjoinRoot (p : ℚ[X]))) :
      AdjoinRoot (p : ℚ[X]))) = 0
    rw [← Algebra.coe_norm_int, padicValRat.of_int, Nat.cast_eq_zero]
    refine padicValInt.eq_zero_of_not_dvd fun h ↦ ?_
    exact InertThree.not_three_dvd_norm_of_notMem hmin hgen ha' (by exact_mod_cast h)

/-- The norm condition, componentwise, in the single field factor. -/
theorem isSquare_norm_projFactor_model99 (u : model99.toAffine.Aˣ)
    (hN : model99.toAffine.normM (u : model99.toAffine.M) = 1)
    (p : model99.toAffine.f.Factors) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.projFactor model99.toAffine.f_ne_zero
      model99.toAffine.squarefree_f p (u : model99.toAffine.A))) := by
  obtain rfl : p = default := Subsingleton.elim _ _
  rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at hN
  obtain ⟨z, hz⟩ := hN
  have h := AdjoinRoot.norm_eq_prod_norm_projFactor model99.toAffine.f_ne_zero
    model99.toAffine.squarefree_f (u : model99.toAffine.A)
  rw [Fintype.prod_unique] at h
  refine ⟨z, h.symm.trans ?_⟩
  rw [← sq]
  simpa using hz.symm

open scoped Classical in
/-- **Every 2-Selmer class of the model lies in `A(∅, 2)`**. -/
theorem selmerGroup₂_model99_le_selmerGroupA_empty {ι : Type*} (Loc : ι → Type*)
    [(i : ι) → Field (Loc i)] [(i : ι) → Algebra ℚ (Loc i)] :
    model99.toAffine.selmerGroup₂ (𝓞 ℚ) Loc ≤ model99.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  intro m hm
  have hS := model99.toAffine.selmerGroup₂_le_selmerGroupA Loc (S := placesAboveTwoThree)
    (fun v _ ↦ valuation_a₂_model99 v)
    (fun v _ ↦ valuation_a₄_model99 v)
    (fun v hv ↦ (valuation_a₆_model99_of_notMem hv).le)
    (fun v hv ↦ exp_neg_one_le_valuation_discr_model99_of_notMem hv) hm
  have hN := ((model99.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) Loc).mp hm).1
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective m
  rw [mem_selmerGroupA_iff] at hS ⊢
  intro p
  have hSp := hS p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff] at hSp ⊢
  intro w _
  by_cases hw : w ∈ HeightOneSpectrum.primesAbove (𝓞 ℚ)
      (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) placesAboveTwoThree
  · have hsq : IsSquare (Algebra.norm ℚ ((Units.map (AdjoinRoot.projFactor
        model99.toAffine.f_ne_zero model99.toAffine.squarefree_f p).toRingHom.toMonoidHom u :
          (AdjoinRoot (p : ℚ[X]))ˣ) : AdjoinRoot (p : ℚ[X]))) := by
      simpa using isSquare_norm_projFactor_model99 u hN p
    rcases two_or_three_mem p w hw with h2 | h3
    · exact two_dvd_of_two_mem p w h2 _ hsq
    · exact two_dvd_of_three_mem p w h3 _ hsq
  · exact hSp w hw

/-! ### `#A(∅, 2) = 4` -/

/-- **`#A(∅, 2) = 4`**: the field factor has unit rank 1 and class number 1 (`Cubic44`). -/
theorem card_selmerGroupA_empty_model99 :
    Nat.card (model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) = 4 := by
  obtain ⟨θ, hmin, hgen, -⟩ := exists_generator_model99 (default : model99.toAffine.f.Factors)
  have hu :
      finrank ℤ (Additive (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)ˣ) = 1 :=
    (finrank_units_integralClosure ℚ _).trans (Cubic44.units_rank_eq_one hmin hgen)
  have hpid : IsPrincipalIdealRing (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) :=
    (isPrincipalIdealRing_integralClosure_iff ℚ _).mpr (Cubic44.classNumber_eq_one hmin hgen)
  have hc :
      Nat.card (ClassGroup (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)) = 1 := by
    rw [Nat.card_eq_fintype_card, card_classGroup_eq_one]
  have hk : Nat.card (powMonoidHom 2 :
      ClassGroup (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker = 1 := by
    have h1 := (Subgroup.card_le_card_group (powMonoidHom 2 :
      ClassGroup (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker).trans hc.le
    have h2 : 0 < Nat.card (powMonoidHom 2 :
      ClassGroup (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) default) →*
        ClassGroup (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) default)).ker :=
      Nat.card_pos
    omega
  rw [card_selmerGroupA, Fintype.prod_unique, card_selmerGroupFactor_empty, hu, hk]
  norm_num

/-! ### The unit `η = 1 − θ` -/

local notation "𝐀" => model99.toAffine.A
local notation "𝐓" => AdjoinRoot.root model99.toAffine.f

theorem root_A_model99_eq : 𝐓 ^ 3 + 3 * 𝐓 ^ 2 + algebraMap ℚ 𝐀 (-27 / 4) = 0 := by
  have h : aeval 𝐓 (X ^ 3 + C 3 * X ^ 2 + C (-27 / 4) : ℚ[X]) = 0 := by
    rw [← f_model99]
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h
  rwa [map_ofNat] at h

/-- `θ = −2T/3` in `A`. -/
noncomputable def thetaA : 𝐀 := algebraMap ℚ 𝐀 (-2 / 3) * 𝐓

theorem thetaA_rel : thetaA ^ 3 - 2 * thetaA ^ 2 + 2 = 0 := theta_rel root_A_model99_eq

/-- `T = −3θ/2`. -/
theorem T_eq_thetaA : 𝐓 = algebraMap ℚ 𝐀 (-3 / 2) * thetaA := by
  rw [thetaA, ← mul_assoc, ← map_mul]
  norm_num

theorem two_mul_algebraMap : 2 * algebraMap ℚ 𝐀 (-3 / 2) = -3 := by
  rw [← map_ofNat (algebraMap ℚ 𝐀) 2, ← map_mul, ← map_ofNat (algebraMap ℚ 𝐀) 3, ← map_neg]
  norm_num

/-- The unit `η = 1 − θ` of `W.A`, with inverse `θ² − θ − 1`: in the field factor it is the unit
`1 − θ` of `𝓞 K`. -/
noncomputable def unitEta : model99.toAffine.Aˣ where
  val := 1 - thetaA
  inv := thetaA ^ 2 - thetaA - 1
  val_inv := by linear_combination (-1) * thetaA_rel
  inv_val := by linear_combination (-1) * thetaA_rel

theorem val_unitEta : (unitEta : 𝐀) = 1 - thetaA := rfl

/-- `N(1 − θ) = (−2/3)³ · f(−3/2) = 1`. -/
theorem norm_unitEta : Algebra.norm ℚ (unitEta : 𝐀) = 1 := by
  have h : (unitEta : 𝐀) = algebraMap ℚ 𝐀 (-2 / 3) *
      (AdjoinRoot.of model99.toAffine.f (-3 / 2) - 𝐓) := by
    rw [val_unitEta, thetaA, ← AdjoinRoot.algebraMap_eq, mul_sub, ← map_mul]
    norm_num
  have hfin : finrank ℚ 𝐀 = 3 := by
    rw [(AdjoinRoot.powerBasis model99.toAffine.f_ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      natDegree_f]
  rw [h, map_mul, Algebra.norm_algebraMap, hfin,
    AdjoinRoot.norm_algebraMap_sub_root model99.toAffine.monic_f, f_model99]
  norm_num

/-- `η` is a unit of the ring of integers, so its class is unramified everywhere. -/
theorem unitEta_mem_selmerGroupA :
    ((unitEta : model99.toAffine.Aˣ) : model99.toAffine.M) ∈
      model99.toAffine.selmerGroupA (𝓞 ℚ) ∅ := by
  rw [mem_selmerGroupA_iff]
  intro p
  rw [AdjoinRoot.modPowEquivPiFactors_mk, mem_selmerGroupFactor_unit_iff]
  intro w _
  obtain ⟨θ, hmin, -, hθ⟩ := exists_generator_model99 p
  have heq := Cubic44.generator_eq hmin
  let uO : (𝓞 (AdjoinRoot (p : ℚ[X])))ˣ :=
    ⟨1 - θ, θ ^ 2 - θ - 1, by linear_combination (-1) * heq, by linear_combination (-1) * heq⟩
  have hb : Units.map (algebraMap (model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) : _ →* AdjoinRoot (p : ℚ[X]))
      (Units.map ((factorEquiv99 p).symm : 𝓞 (AdjoinRoot (p : ℚ[X])) →*
        model99.toAffine.ringOfIntegersFactor (𝓞 ℚ) p) uO) =
      Units.map (AdjoinRoot.projFactor model99.toAffine.f_ne_zero
        model99.toAffine.squarefree_f p).toRingHom.toMonoidHom unitEta := by
    ext
    have hroot := AdjoinRoot.projFactor_mk model99.toAffine.f_ne_zero
      model99.toAffine.squarefree_f X p
    simp only [AdjoinRoot.mk_X] at hroot
    have hproj : AdjoinRoot.projFactor model99.toAffine.f_ne_zero
        model99.toAffine.squarefree_f p (1 - thetaA) =
        1 - algebraMap ℚ (AdjoinRoot (p : ℚ[X])) (-2 / 3) * AdjoinRoot.root (p : ℚ[X]) := by
      rw [thetaA, map_sub, map_mul, AlgHom.commutes, map_one, hroot]
      rfl
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    rw [← algebraMap_factorEquiv99, RingEquiv.apply_symm_apply, val_unitEta]
    change algebraMap (𝓞 (AdjoinRoot (p : ℚ[X]))) (AdjoinRoot (p : ℚ[X])) (1 - θ) = _
    rw [map_sub, map_one]
    change 1 - (θ : AdjoinRoot (p : ℚ[X])) = _
    rw [hθ]
    exact hproj.symm
  rw [← hb, HeightOneSpectrum.valuation_of_unit_eq, toAdd_one]
  exact dvd_zero 2

/-! ### Coordinates in `A`, and the parity obstruction -/

/-- Every element of `A`, times 4, is `U + Vθ + Wθ²` with rational `U`, `V`, `W`. -/
theorem exists_coords (s : 𝐀) : ∃ U V W : ℚ,
    4 * s = algebraMap ℚ 𝐀 U + algebraMap ℚ 𝐀 V * thetaA + algebraMap ℚ 𝐀 W * thetaA ^ 2 := by
  have hmonic := model99.toAffine.monic_f
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hs : AdjoinRoot.mk model99.toAffine.f (p %ₘ model99.toAffine.f) =
      AdjoinRoot.mk model99.toAffine.f p := by
    have h := AdjoinRoot.mk_leftInverse hmonic (AdjoinRoot.mk model99.toAffine.f p)
    rwa [AdjoinRoot.modByMonicHom_mk] at h
  have hdeg : (p %ₘ model99.toAffine.f).degree ≤ 2 := by
    have h1 : model99.toAffine.f ≠ 1 := fun h ↦ by
      have h3 := natDegree_f model99.toAffine
      rw [h, natDegree_one] at h3
      exact absurd h3 (by norm_num)
    have h := natDegree_modByMonic_lt p hmonic h1
    rw [natDegree_f] at h
    have h2 : (p %ₘ model99.toAffine.f).natDegree ≤ 2 := by omega
    exact_mod_cast degree_le_of_natDegree_le h2
  obtain ⟨c0, c1, c2, hq⟩ : ∃ c0 c1 c2 : ℚ,
      p %ₘ model99.toAffine.f = C c2 * X ^ 2 + C c1 * X + C c0 :=
    ⟨_, _, _, eq_quadratic_of_degree_le_two hdeg⟩
  refine ⟨4 * c0, -6 * c1, 9 * c2, ?_⟩
  rw [← hs, hq]
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq,
    map_ofNat, map_neg]
  rw [← AdjoinRoot.algebraMap_eq, T_eq_thetaA]
  have h := two_mul_algebraMap
  linear_combination (2 * algebraMap ℚ 𝐀 c1 * thetaA +
    (2 * algebraMap ℚ 𝐀 (-3 / 2) - 3) * algebraMap ℚ 𝐀 c2 * thetaA ^ 2) * h

/-- `1`, `θ`, `θ²` are linearly independent over `ℚ` in `A`. -/
theorem coords_eq_zero (c0 c1 c2 : ℚ)
    (h : algebraMap ℚ 𝐀 c0 + algebraMap ℚ 𝐀 c1 * thetaA + algebraMap ℚ 𝐀 c2 * thetaA ^ 2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hpoly : AdjoinRoot.mk model99.toAffine.f
      (C (4 / 9 * c2) * X ^ 2 + C (-2 / 3 * c1) * X + C c0) = 0 := by
    rw [← h, thetaA]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      AdjoinRoot.algebraMap_eq]
    rw [show AdjoinRoot.of model99.toAffine.f (4 / 9) =
      AdjoinRoot.of model99.toAffine.f (-2 / 3) ^ 2 by rw [← map_pow]; norm_num]
    ring
  rw [AdjoinRoot.mk_eq_zero] at hpoly
  have hz := Polynomial.eq_zero_of_dvd_of_natDegree_lt hpoly
    (by rw [natDegree_f]; exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num))
  have h0 := congrArg (fun q : ℚ[X] ↦ q.coeff 0) hz
  have h1 := congrArg (fun q : ℚ[X] ↦ q.coeff 1) hz
  have h2 := congrArg (fun q : ℚ[X] ↦ q.coeff 2) hz
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- **`(1 − θ)·s²` in coordinates.** With `4s = U + Vθ + Wθ²`,
`16·(1 − θ)·s² = iii − ii·θ − i·θ²` (the forms of `S52.ParityObstruction`). -/
theorem eta_mul_sq_coords (U V W : ℚ) (s : 𝐀)
    (hs : 4 * s = algebraMap ℚ 𝐀 U + algebraMap ℚ 𝐀 V * thetaA + algebraMap ℚ 𝐀 W * thetaA ^ 2) :
    16 * ((1 - thetaA) * s ^ 2) =
      algebraMap ℚ 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W) +
      algebraMap ℚ 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2)) * thetaA +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * thetaA ^ 2 := by
  have h16 : 16 * ((1 - thetaA) * s ^ 2) = (1 - thetaA) * (4 * s) ^ 2 := by ring
  rw [h16, hs]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  generalize algebraMap ℚ 𝐀 U = u
  generalize algebraMap ℚ 𝐀 V = v
  generalize algebraMap ℚ 𝐀 W = w
  linear_combination ((-2 * w ^ 2 - 2 * v * w - v ^ 2 - 2 * u * w) +
    (-w ^ 2 - 2 * v * w) * thetaA + (-w ^ 2) * thetaA ^ 2) * thetaA_rel

/-- **No rational `x` has `x − T = η·s²`.** -/
theorem eta_mul_sq_ne_point (s : 𝐀) (x : ℚ) : (1 - thetaA) * s ^ 2 ≠ algebraMap ℚ 𝐀 x - 𝐓 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords s
  have hk := eta_mul_sq_coords U V W s hs
  rw [h, T_eq_thetaA] at hk
  have h32 := two_mul_algebraMap
  have hz : algebraMap ℚ 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W - 16 * x) +
      algebraMap ℚ 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2) - 24) * thetaA +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * thetaA ^ 2 =
        0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk - 8 * thetaA * h32
  obtain ⟨-, h1, h2⟩ := coords_eq_zero _ _ _ hz
  exact no_rat_point_six (U / 2) (V / 2) (W / 2) (by linear_combination (-1 / 4) * h2)
    (by linear_combination (-1 / 4) * h1)

/-- **`η` is not a square: `1 ≠ η·s²`.** -/
theorem eta_mul_sq_ne_one (s : 𝐀) : (1 - thetaA) * s ^ 2 ≠ 1 := by
  intro h
  obtain ⟨U, V, W, hs⟩ := exists_coords s
  have hk := eta_mul_sq_coords U V W s hs
  rw [h] at hk
  have hz : algebraMap ℚ 𝐀 (U ^ 2 + 2 * V ^ 2 + 4 * W ^ 2 + 4 * U * W + 4 * V * W - 16) +
      algebraMap ℚ 𝐀 (-(U ^ 2 - 2 * U * V - 4 * V * W - 2 * W ^ 2)) * thetaA +
      algebraMap ℚ 𝐀 (-(V ^ 2 + 2 * U * V + 2 * U * W + 4 * V * W + 2 * W ^ 2)) * thetaA ^ 2 =
        0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hk ⊢
    linear_combination -hk
  obtain ⟨h0, h1, h2⟩ := coords_eq_zero _ _ _ hz
  exact no_rat_one (U / 4) (V / 4) (W / 4) (by linear_combination (-1 / 16) * h2)
    (by linear_combination (-1 / 16) * h1) (by linear_combination (1 / 16) * h0)

/-! ### The descent image is trivial -/

/-- The class of `η` is not trivial. -/
theorem unitEta_ne_one : ((unitEta : model99.toAffine.Aˣ) : model99.toAffine.M) ≠ 1 := by
  intro h
  rw [TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow] at h
  obtain ⟨z, hz⟩ := h
  have hu : (unitEta : 𝐀) * ((unitEta⁻¹ : model99.toAffine.Aˣ) : 𝐀) = 1 := Units.mul_inv _
  have key : (unitEta : 𝐀) * (z * ((unitEta⁻¹ : model99.toAffine.Aˣ) : 𝐀)) ^ 2 = 1 := by
    rw [mul_pow, hz]
    linear_combination ((unitEta : 𝐀) * ((unitEta⁻¹ : model99.toAffine.Aˣ) : 𝐀) + 1) * hu
  exact eta_mul_sq_ne_one _ key

open scoped Classical in
/-- **The class of `η` is not the class of a rational point.** -/
theorem unitEta_notMem_range_μ [DecidableEq ℚ] :
    ((unitEta : model99.toAffine.Aˣ) : model99.toAffine.M) ∉
      (μ (W := model99.toAffine)).range := by
  rintro ⟨P, hP⟩
  have hP' : model99.toAffine.μ₀ (Multiplicative.toAdd P) =
      ((unitEta : model99.toAffine.Aˣ) : model99.toAffine.M) := by
    rw [← μ_apply]
    exact hP
  rcases hPt : Multiplicative.toAdd P with _ | ⟨x, y, hxy⟩
  · rw [hPt] at hP'
    exact unitEta_ne_one hP'.symm
  · rw [hPt, μ₀_some, μX_of_eval_f_ne_zero (eval_f_model99_ne_zero x)] at hP'
    obtain ⟨z, hz⟩ := QuotientGroup.eq.mp hP'
    have hu : (unitEta : model99.toAffine.Aˣ) =
        (isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_model99_ne_zero x)).unit * z ^ 2 := by
      have hz' : z ^ 2 =
          ((isUnit_mk_sub_X_of_eval_f_ne_zero (eval_f_model99_ne_zero x)).unit)⁻¹ *
            unitEta := hz
      rw [hz', mul_inv_cancel_left]
    have hval := congrArg Units.val hu
    rw [Units.val_mul, IsUnit.unit_spec, val_unitEta, Units.val_pow_eq_pow_val, map_sub,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X] at hval
    refine eta_mul_sq_ne_point ((z⁻¹ : model99.toAffine.Aˣ) : 𝐀) x ?_
    rw [hval, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one, AdjoinRoot.algebraMap_eq]

open scoped Classical in
/-- **An unramified class of square norm is `1` or `[η]`.** -/
theorem eq_one_or_eq_unitEta {m : model99.toAffine.M}
    (hmA : m ∈ model99.toAffine.selmerGroupA (𝓞 ℚ) ∅)
    (hN : model99.toAffine.normM m = 1) :
    m = 1 ∨ m = ((unitEta : model99.toAffine.Aˣ) : model99.toAffine.M) := by
  have hA := card_selmerGroupA_empty_model99
  have : Finite (model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) :=
    Nat.finite_of_card_ne_zero (by rw [hA]; norm_num)
  let φ := model99.toAffine.normM.domRestrict (model99.toAffine.selmerGroupA (𝓞 ℚ) ∅)
  let n : model99.toAffine.selmerGroupA (𝓞 ℚ) ∅ :=
    ⟨_, model99.toAffine.neg_one_mem_selmerGroupA (𝓞 ℚ) ∅⟩
  have hn1 : φ n ≠ 1 := by
    change model99.toAffine.normM (QuotientGroup.mk (-1 : model99.toAffine.Aˣ)) ≠ 1
    rw [normM_neg_one, Ne, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    rintro ⟨z, hz⟩
    have hz' : z ^ 2 = -1 := by simpa using hz
    nlinarith [sq_nonneg z]
  have hrange : 2 ≤ Nat.card
      (MonoidHom.range (G := model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) := by
    have hfin : Finite
        (MonoidHom.range (G := model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ) :=
      Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective
        (G := model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ)
    let s : Finset NormClass := {1, φ n}
    have hs : s.card = 2 := Finset.card_pair (Ne.symm hn1)
    have hsub : (s : Set NormClass) ⊆
        (MonoidHom.range (G := model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) (N := NormClass) φ :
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
    (G := model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) (G' := NormClass) φ
  rw [hA] at hmul
  have hker : Nat.card φ.ker ≤ 2 := by nlinarith
  let e : φ.ker := ⟨⟨_, unitEta_mem_selmerGroupA⟩, by
    rw [MonoidHom.mem_ker]
    change model99.toAffine.normM (unitEta : model99.toAffine.M) = 1
    rw [normM_mk, TauCeti.powMonoidHom_range_mk_eq_one_iff_exists_pow]
    exact ⟨1, by simp [norm_unitEta]⟩⟩
  have he : e ≠ 1 := fun h ↦ unitEta_ne_one
    (congrArg (fun x : φ.ker ↦
      ((x : model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) : model99.toAffine.M)) h)
  let k : φ.ker := ⟨⟨m, hmA⟩, by
    rw [MonoidHom.mem_ker]
    exact hN⟩
  rcases eq_one_or_eq_of_card_le_two hker he k with h | h
  · exact Or.inl (congrArg (fun x : φ.ker ↦
      ((x : model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) : model99.toAffine.M)) h)
  · exact Or.inr (congrArg (fun x : φ.ker ↦
      ((x : model99.toAffine.selmerGroupA (𝓞 ℚ) ∅) : model99.toAffine.M)) h)

open scoped Classical in
/-- **The image of the descent map of `E₉₉` is trivial**: every rational point is twice a rational
point. -/
theorem range_μ_model99_eq_bot [inst : DecidableEq ℚ] :
    (μ (W := model99.toAffine)).range = ⊥ := by
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  refine (Subgroup.eq_bot_iff_forall _).mpr fun m hm ↦ ?_
  have hSel := model99.toAffine.range_μ_le_selmerGroup₂ (𝓞 ℚ) (fun _ : Unit ↦ ℝ) hm
  rcases eq_one_or_eq_unitEta (selmerGroup₂_model99_le_selmerGroupA_empty _ hSel)
    ((model99.toAffine.mem_selmerGroup₂_iff (𝓞 ℚ) _).mp hSel).1 with h | h
  · exact h
  · exact absurd (h ▸ hm) (@unitEta_notMem_range_μ fun a b ↦ Classical.propDecidable (a = b))

/-! ### The rank -/

/-- The points of the model and of `E₉₉` correspond under `y ↦ y + 3/2`. -/
noncomputable def pointEquiv99 : model99.toAffine.Point ≃+ E99.toAffine.Point := by
  rw [← variableChange99_smul]
  exact Point.addEquivVariableChange E99 variableChange99

/-- The rank of the model is 0, whichever decidable equality the group law uses. -/
theorem finrank_point_model99 [inst : DecidableEq ℚ] :
    finrank ℤ model99.toAffine.Point = 0 := by
  have hfg : AddGroup.FG model99.toAffine.Point :=
    fg_point_of_numberField (W := model99.toAffine)
  obtain rfl : inst = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h := model99.toAffine.card_range_μ
  rw [@range_μ_model99_eq_bot fun a b ↦ Classical.propDecidable (a = b),
    Subgroup.card_bot] at h
  have h3 := Nat.dvd_one.mp (Dvd.intro _ h.symm)
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  omega

/-- **`rank E₉₉(ℚ) = 0`** for `E₉₉ = 11a3 ⊗ χ₋₃ : y² − 3y = x³ + 3x² − 9`. -/
theorem finrank_point_E99 : finrank ℤ E99.toAffine.Point = 0 := by
  rw [← pointEquiv99.toIntLinearEquiv.finrank_eq]
  exact finrank_point_model99

end TauTrack.Corners.Twists.Descent99
