import TauTrack.Linkups.Velu11a2
import TauTrack.Linkups.Isogeny11
import TauTrack.S48.Tamagawa11
import TauTrack.Szpiro.Tamagawa11
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant

/-!
# The arithmetic invariants of Cremona's 11a2

**Labels.** Cremona's labels throughout: `E₂ = 11a2 : y² + y = x³ − x² − 7820x − 263580` is
TauCeti's `curve11a1` (LMFDB 11.a1), of discriminant `−11`; `E₁ = 11a1 = X₀(11)` is TauCeti's
`curve11a2`. Declarations about `E₂` carry `cremona11a2` in their names.

**Theorem.**

* `torsion_cremona11a2_eq_bot`: `E₂(ℚ)_tors = 0`. Nagell–Lutz (TauCeti): a torsion point of order
  other than 2 is integral with `(2y + 1)² ∣ 4Δ = −44`, so `y ∈ {0, −1}` and
  `x³ − x² − 7820x − 263580 = 0`, which has no root modulo 11; a point of order 2 has `y = −1/2`
  and `u = 4x ∈ ℤ` with `u³ − 4u² − 125120u − 16869104 = 0`, which has no root modulo 3.
* `finrank_point_cremona11a2`: rank 0, from rank 0 for 11a1 along Vélu's `φ : E₁ → E₂`
  (TauCeti `finrank_pointModTorsion_eq`); hence `E₂(ℚ) = 0` (`card_point_cremona11a2`).
* `tamagawaProduct_cremona11a2`: `∏ c_p = 1`: good reduction away from 11, and type `I₁` at 11
  (Tate's algorithm after the change of variables `(1, 5, 0, 5)`, which moves the node `(5, 5)`
  of the reduction mod 11 to the origin).
* `isGlobalMinimal_cremona11a2`: `Δ = −11` and `c₄ = 375376` are coprime.
* `weakBSD_cremona11a2`: weak BSD for `E₂` in the vocabulary of `formal-conjectures`, from weak BSD
  for 11a1 along `φ` (`Isogeny11.weakBSD_iff_of_isogeny`).
-/

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti TauCeti.Isogeny
open TauCeti.WorkedExamples (curve11a1 curve11a2 curve11a3)
open scoped WithZero

namespace TauTrack.Linkups.Curve11a2

open TauTrack.S52 TauTrack.Linkups.Velu11a2

/-! ## Torsion -/

theorem equation_cremona11a2_iff (x y : ℚ) :
    (curve11a1.baseChange ℚ).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 - x ^ 2 - 7820 * x - 263580 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero,
    map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- No root of `x³ − x² − 7820x − 263580` modulo 11. -/
theorem cubic_ne_zero (x : ℤ) : x ^ 3 - x ^ 2 - 7820 * x - 263580 ≠ 0 := by
  intro h
  have h' : ((x ^ 3 - x ^ 2 - 7820 * x - 263580 : ℤ) : ZMod 11) = 0 := by rw [h]; rfl
  push_cast at h'
  generalize (x : ZMod 11) = t at h'
  revert t h'
  decide

/-- No root of `u³ − 4u² − 125120u − 16869104` modulo 3. -/
theorem cubic_two_ne_zero (u : ℤ) : u ^ 3 - 4 * u ^ 2 - 125120 * u - 16869104 ≠ 0 := by
  intro h
  have h' : ((u ^ 3 - 4 * u ^ 2 - 125120 * u - 16869104 : ℤ) : ZMod 3) = 0 := by rw [h]; rfl
  push_cast at h'
  generalize (u : ZMod 3) = t at h'
  revert t h'
  decide

/-- **Nagell–Lutz for 11a2**: there is no rational affine torsion point. -/
theorem not_isOfFinAddOrder {x y : ℚ} (h : (curve11a1.baseChange ℚ).toAffine.Nonsingular x y) :
    ¬ IsOfFinAddOrder (Affine.Point.some x y h) := by
  intro htor
  have heq := (equation_cremona11a2_iff x y).1 h.1
  rcases isInteger_or_order_two_of_torsion_rat h htor with
    ⟨⟨x₀, rfl⟩, ⟨y₀, rfl⟩⟩ | ⟨h2, ⟨u, hu⟩, -⟩
  · -- integral coordinates: `(2y₀ + 1)² ∣ −44`, so `y₀ ∈ {0, −1}`
    have hd := evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ_rat h htor rfl rfl
    rw [WeierstrassCurve.ψ₂, Affine.evalEval_polynomialY, TauCeti.WorkedExamples.Δ_curve11a1]
      at hd
    simp only [algebraMap_int_eq, eq_intCast] at heq hd
    have heq' : y₀ ^ 2 + y₀ = x₀ ^ 3 - x₀ ^ 2 - 7820 * x₀ - 263580 := by exact_mod_cast heq
    have hd' : 2 * y₀ + 1 = 0 ∨ (2 * y₀ + 1) ^ 2 ∣ 4 * -11 := by simpa using hd
    rcases hd' with hd' | hd'
    · omega
    have hle : (2 * y₀ + 1) ^ 2 ≤ 44 := Int.le_of_dvd (by norm_num) (dvd_neg.2 hd')
    have hy₁ : -4 ≤ y₀ := by nlinarith
    have hy₂ : y₀ ≤ 3 := by nlinarith
    have hy : y₀ = 0 ∨ y₀ = -1 := by
      interval_cases y₀ <;> first | omega | norm_num at hd'
    refine cubic_ne_zero x₀ ?_
    rcases hy with rfl | rfl <;> linear_combination -heq'
  · -- order two: `y = −1/2` and `u = 4x` is an integral root of the cubic
    have h0 : Affine.Point.some x y h + Affine.Point.some x y h = 0 := by
      rw [← two_nsmul, ← h2, addOrderOf_nsmul_eq_zero]
    rw [add_eq_zero_iff_eq_neg, Affine.Point.neg_some, Affine.Point.some.injEq] at h0
    have hneg : (curve11a1.baseChange ℚ).toAffine.negY x y = -y - 1 := by
      simp [Affine.negY, WeierstrassCurve.baseChange]
    rw [hneg] at h0
    simp only [algebraMap_int_eq, eq_intCast] at hu
    obtain rfl : y = -1 / 2 := by linarith [h0.2]
    obtain rfl : x = u / 4 := by linarith
    refine cubic_two_ne_zero u ?_
    exact_mod_cast (by push_cast; linear_combination -64 * heq :
      ((u ^ 3 - 4 * u ^ 2 - 125120 * u - 16869104 : ℤ) : ℚ) = 0)

/-- **`E₂(ℚ)_tors = 0`** for Cremona's 11a2. -/
theorem torsion_cremona11a2_eq_bot :
    AddCommGroup.torsion (curve11a1.baseChange ℚ).toAffine.Point = ⊥ := by
  rw [eq_bot_iff]
  rintro (_ | ⟨x, y, h⟩) hR
  · exact zero_mem _
  · exact absurd hR (not_isOfFinAddOrder h)

theorem card_torsion_cremona11a2 :
    Nat.card (AddCommGroup.torsion (curve11a1.baseChange ℚ).toAffine.Point) = 1 := by
  rw [torsion_cremona11a2_eq_bot, AddSubgroup.card_bot]

/-! ## Rank and rational points -/

/-- **The rank of 11a2 over `ℚ` is 0**: it is isogenous to 11a1, whose rank is 0. -/
theorem finrank_point_cremona11a2 :
    Module.finrank ℤ (curve11a1.baseChange ℚ).toAffine.Point = 0 := by
  have hfg2 : AddGroup.FG W2.Point := Affine.fg_point_of_numberField (W := W2)
  have : Module.Finite ℤ W2.Point := Module.Finite.iff_addGroup_fg.mpr hfg2
  have h := Isogeny.Hom.finrank_pointModTorsion_eq (Isogeny.Hom.ofIsogeny_ne_zero phi11a2)
  have h1 : Module.finrank ℤ (Affine.PointModTorsion W1) = 0 := by
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ W1.Point)
    have h0 : Module.finrank ℤ W1.Point = 0 := finrank_point_curve11a2
    change Module.finrank ℤ (W1.Point ⧸ Submodule.torsion ℤ W1.Point) = 0
    omega
  rw [h1] at h
  have hq := Submodule.finrank_quotient_add_finrank (Submodule.torsion ℤ W2.Point)
  have ht : Module.finrank ℤ (Submodule.torsion ℤ W2.Point) = 0 :=
    Module.finrank_eq_zero_iff_isTorsion.mpr (Submodule.torsion_isTorsion (R := ℤ) (M := W2.Point))
  have h2 : Module.finrank ℤ (W2.Point ⧸ Submodule.torsion ℤ W2.Point) = 0 := h.symm
  change Module.finrank ℤ W2.Point = 0
  omega

/-- **`E₂(ℚ) = 0`**: rank 0 and trivial torsion. -/
theorem card_point_cremona11a2 : Nat.card (curve11a1.baseChange ℚ).toAffine.Point = 1 := by
  have hfg : AddGroup.FG W2.Point := Affine.fg_point_of_numberField (W := W2)
  have : Module.Finite ℤ W2.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  have htors : Module.IsTorsion ℤ W2.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp finrank_point_cremona11a2
  have htop : AddCommGroup.torsion W2.Point = ⊤ := by
    rw [eq_top_iff]
    intro R _
    exact (isAddTorsion_iff_isTorsion_int.mpr htors) R
  rw [← card_torsion_cremona11a2, htop, AddSubgroup.card_top]

theorem eq_zero_of_point_cremona11a2 (R : W2.Point) : R = 0 := by
  have : Subsingleton W2.Point := (Nat.card_eq_one_iff_unique.mp card_point_cremona11a2).1
  exact Subsingleton.elim R 0

/-! ## The Tamagawa product -/

section Tamagawa

open TauTrack.S48 (primeEleven exists_integer_adicCompletion eq_primeEleven_of_mem
  irreducible_eleven_integer)

/-- The algebra structure `ℚ → ℚ_v` of the completion (as in `S48.Tamagawa11`). -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion
    (v : HeightOneSpectrum ℤ) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

/-- The residue rings of `ℤ` are finite. -/
local instance finiteQuotientInt (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- **`c_v(11a2) = 1` for `v ∤ 11`**: good reduction, `Δ = −11`. -/
theorem tamagawaNumberAt_cremona11a2_of_notMem (v : HeightOneSpectrum ℤ)
    (hv : (11 : ℤ) ∉ v.asIdeal) : (curve11a1.baseChange ℚ).tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ]
      ((curve11a1.baseChange ℚ).baseChange (v.adicCompletion ℚ)) :=
    isIntegral_of_exists_lift _ (by simp)
      (by simpa using exists_integer_adicCompletion v (-1))
      (by simp) (by simpa using exists_integer_adicCompletion v (-7820))
      (by simpa using exists_integer_adicCompletion v (-263580))
  have hΔ' : v.valuation ℚ (curve11a1.baseChange ℚ).Δ = 1 := by
    have h1 : (curve11a1.baseChange ℚ).Δ = algebraMap ℤ ℚ (-11) := by
      rw [WeierstrassCurve.baseChange, map_Δ, TauCeti.WorkedExamples.Δ_curve11a1]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    rw [neg_mem_iff] at h
    exact hv h
  have hE : (integralModel 𝒪[v.adicCompletion ℚ]
      ((curve11a1.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic := by
    rw [isElliptic_iff]
    exact (isUnit_integer_adicCompletion_iff_valuation_eq_one ℤ v
      (by rw [integralModel_Δ_eq, WeierstrassCurve.baseChange, map_Δ])).mpr hΔ'
  have : ((curve11a1.baseChange ℚ).baseChange (v.adicCompletion ℚ)).HasGoodReduction
      𝒪[v.adicCompletion ℚ] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 ((isElliptic_iff _).1 hE)
  exact (curve11a1.baseChange ℚ).tamagawaNumberAt_eq_one_of_hasGoodReduction v

/-- **Tate's algorithm stops at `I₁` over the integers of `ℚ₁₁`**, after the change of variables
`(1, 5, 0, 5)`. -/
theorem isTateTerminal_cremona11a2_integer :
    (((⟨1, 5, 0, 5⟩ : VariableChange ℤ) • curve11a1).map
      (Int.castRingHom 𝒪[primeEleven.adicCompletion ℚ])).IsTateTerminal 11 (.I 1) := by
  have hirr := irreducible_eleven_integer
  have hdvd := (by norm_num : Nat.Prime 11).pow_dvd_intCast_iff
    (R := 𝒪[primeEleven.adicCompletion ℚ]) (.of_ne_zero (by exact_mod_cast hirr.ne_zero))
    (by exact_mod_cast hirr.not_isUnit)
  have h := (isTateTerminal_map_iff (W := (⟨1, 5, 0, 5⟩ : VariableChange ℤ) • curve11a1)
    (ϖ := (11 : ℤ)) (Int.castRingHom 𝒪[primeEleven.adicCompletion ℚ]) (s := .I 1)
    (fun n x => by simpa using hdvd n x)).2
    (by
      simp only [isTateTerminal_I_add_one, variableChange_def, Δ, b₂, b₄, b₆, b₈]
      norm_num)
  simpa using h

/-- **`c₁₁(11a2) = 1`.** -/
theorem tamagawaNumberAt_cremona11a2_primeEleven :
    (curve11a1.baseChange ℚ).tamagawaNumberAt primeEleven = 1 := by
  classical
  let Kv := primeEleven.adicCompletion ℚ
  let O := 𝒪[primeEleven.adicCompletion ℚ]
  let C₀ : VariableChange ℤ := ⟨1, 5, 0, 5⟩
  let W₀ : WeierstrassCurve O := (C₀ • curve11a1).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(11 : O)} :=
    irreducible_eleven_integer.maximalIdeal_eq
  have hW : W₀.baseChange Kv =
      (C₀.map (algebraMap ℤ Kv)) • ((curve11a1.baseChange ℚ).baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, e1, e2,
      WeierstrassCurve.map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C₀.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (primeEleven.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[primeEleven.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField
      (valuation (primeEleven.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[primeEleven.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW]
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal 11 (.I 1) := by
    rw [hint]
    exact isTateTerminal_cremona11a2_integer
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv)
    (valuation (primeEleven.adicCompletion ℚ)) hϖ (s := .I 1) hterm]
  change (integralModel O (W₀.baseChange Kv)).tateLocalIndex 11 (.I 1) = 1
  rw [hint]
  exact tateLocalIndex_I_one

/-- **The Tamagawa product of 11a2 is 1.** -/
theorem tamagawaProduct_cremona11a2 :
    (curve11a1.baseChange ℚ).tamagawaProduct (R := ℤ) = 1 := by
  rw [tamagawaProduct_eq_prod _ {primeEleven} fun v hv =>
    tamagawaNumberAt_cremona11a2_of_notMem v fun h =>
      hv (Finset.mem_singleton.2 (eq_primeEleven_of_mem v h)), Finset.prod_singleton,
    tamagawaNumberAt_cremona11a2_primeEleven]

end Tamagawa

/-- **11a2 is globally minimal**: `Δ = −11` and `c₄ = 375376` are coprime. -/
theorem isGlobalMinimal_cremona11a2 :
    WeierstrassCurve.IsGlobalMinimal ℤ (curve11a1.baseChange ℚ) := by
  refine WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve11a1 ?_
  rw [TauCeti.WorkedExamples.Δ_curve11a1, TauCeti.WorkedExamples.c₄_curve11a1,
    Int.isCoprime_iff_gcd_eq_one]
  norm_num

/-! ## The places 5 and 11 of `𝓞 ℚ` (for the local Kummer ratios) -/

section Places

open TauTrack.Szpiro.Places TauTrack.Szpiro.Tamagawa

/-- **`c₅(11a2) = 1`**: good reduction at 5. -/
theorem tamagawaNumberAt_cremona11a2_placeFive :
    (curve11a1.baseChange ℚ).tamagawaNumberAt placeFive = 1 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex placeFive (by norm_num) irreducible_natCast_five
    curve11a1 1 (s := .I 0) (by
      rw [one_smul, isTateTerminal_I_zero, TauCeti.WorkedExamples.Δ_curve11a1]; norm_num)]
  exact tateLocalIndex_I_zero

instance isMinimal_cremona11a2_placeFive :
    IsMinimal (Localization.AtPrime placeFive.asIdeal) (curve11a1.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeFive curve11a1 (by
    rw [TauCeti.WorkedExamples.Δ_curve11a1]; change ¬ (5 : ℤ) ^ 12 ∣ -11; decide)

instance isMinimal_cremona11a2_placeEleven :
    IsMinimal (Localization.AtPrime placeEleven.asIdeal) (curve11a1.baseChange ℚ) :=
  isMinimal_place_of_not_dvd primeEleven curve11a1 (by
    rw [TauCeti.WorkedExamples.Δ_curve11a1]; change ¬ (11 : ℤ) ^ 12 ∣ -11; decide)

end Places

/-! ## Weak BSD -/

open TauTrack.BSDBridge.FormalConjectures in
/-- **Weak BSD for 11a2** (`y² + y = x³ − x² − 7820x − 263580`, TauCeti's `curve11a1`), in the
vocabulary of `formal-conjectures`, from weak BSD for 11a1 along Vélu's `φ`. -/
theorem weakBSD_cremona11a2 : WeakBSD (curve11a1.baseChange ℚ).toAffine :=
  (Isogeny11.weakBSD_iff_of_isogeny phi11a2).1 TauTrack.BSDBridge.weakBSD_curve11a1

end TauTrack.Linkups.Curve11a2
