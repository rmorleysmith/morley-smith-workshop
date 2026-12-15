/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Bridge37b.CentralValue
import TauTrack.BSDLadder.BSD37LeadingCoeff
import TauTrack.BSDBridge.StrongBSDTamagawa

/-!
# The finite data of 37b1 for strong BSD at prime level

For `E = 37b1 : y² + y = x³ + x² − 23x − 50` (`E37bQ`), the hypotheses of
`BSDBridge.strongBSD_of_prime_level_heegner_tamagawa` other than the Heegner points and
`Ш[2] = Ш[3] = 0`:

* `|Δ| = 37³`, `IsCoprime c₄ Δ` (`c₄ = 1120`);
* the node `(8, 18)` modulo `37` with tangent slope `5` (`5² = 3·8 + 1`): split multiplicative
  reduction;
* `tamagawaProduct_E37bQ`: **`∏ c_v = c₃₇ = 3`** (good reduction away from `37`; Tate's algorithm
  stops at `I₃` after moving the node to the origin, with tangent root `5`);
* `card_torsion_E37bQ`: **`#E(ℚ)_tors = 3`** (`(8, 18)` has order three, and
  `#E(𝔽₃) = 3`);
* `a₂ = 0 ≢ 3 (mod p)` for `p ∤ 6`;
* `L(E, 1) = Ω/3` with an entire continuation (`CentralValue.lean`).

`strongBSD_curve37b1_of_heegner` assembles them: given `Ш[2] = Ш[3] = 0` and a Heegner system of
sign `−1` over an imaginary quadratic field with `y_K ∉ pE(K)` for `p ∤ 6`, 37b1 satisfies
`rank E(ℚ) = 0`, `Ш = 0`, `BirchSwinnertonDyer` and `FormalConjectures.StrongBSD`.
-/

open WeierstrassCurve IsDedekindDomain ValuativeRel TauCeti NumberField
open scoped WithZero NumberField

noncomputable section

namespace TauTrack.Bridge37b

open TauTrack.BSDLadder.EichlerShimura37b TauTrack.BSDLadder.BSD37 TauTrack.BSDBridge
open TauTrack.S48 (exists_integer_adicCompletion)

/-- The algebra structure `ℚ → ℚ_v` of the completion. -/
local instance (priority := 2000) algebraRatAdicCompletion37b (v : HeightOneSpectrum ℤ) :
    Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ v

/-! ### The Tamagawa product -/

/-- **`c_v = 1` for `v ∌ 37`**: good reduction away from `37`. -/
theorem tamagawaNumberAt_curve37b1_of_notMem (v : HeightOneSpectrum ℤ)
    (hv : (37 : ℤ) ∉ v.asIdeal) : E37bQ.tamagawaNumberAt v = 1 := by
  have hI : IsIntegral 𝒪[v.adicCompletion ℚ] (E37bQ.baseChange (v.adicCompletion ℚ)) :=
    isIntegral_of_exists_lift _ (by simp) (by simp) (by simp)
      (by simpa using exists_integer_adicCompletion v (-23))
      (by simpa using exists_integer_adicCompletion v (-50))
  have hΔ' : v.valuation ℚ E37bQ.Δ = 1 := by
    have h1 : E37bQ.Δ = algebraMap ℤ ℚ (37 ^ 3) := by
      rw [E37bQ, WeierstrassCurve.baseChange, map_Δ, Δ_curve37b1]
    rw [h1, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    exact fun h ↦ hv (v.isPrime.mem_of_pow_mem 3 h)
  have hE : (integralModel 𝒪[v.adicCompletion ℚ]
      (E37bQ.baseChange (v.adicCompletion ℚ))).IsElliptic := by
    rw [isElliptic_iff]
    exact (isUnit_integer_adicCompletion_iff_valuation_eq_one ℤ v
      (by rw [integralModel_Δ_eq, WeierstrassCurve.baseChange, map_Δ])).mpr hΔ'
  have : (E37bQ.baseChange (v.adicCompletion ℚ)).HasGoodReduction 𝒪[v.adicCompletion ℚ] :=
    (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 ((isElliptic_iff _).1 hE)
  exact E37bQ.tamagawaNumberAt_eq_one_of_hasGoodReduction v

/-- The change of variables `(1, 8, 0, 18)` moving the node `(8, 18)` modulo `37` to the origin. -/
def C37b : VariableChange ℤ := ⟨1, 8, 0, 18⟩

/-- **Tate's algorithm stops at `I₃`**: `37 ∣ a₃, a₄, a₆`, `37 ∤ b₂`, `v₃₇(Δ) = 3`. -/
theorem isTateTerminal_curve37b1 : (C37b • curve37b1).IsTateTerminal (37 : ℤ) (.I 3) := by
  simp only [C37b, isTateTerminal_I_add_one, variableChange_def, curve37b1, Δ, b₂, b₄, b₆, b₈]
  norm_num

/-- **The tangent quadratic `T² − 25` has the root `5` modulo `37`.** -/
theorem hasTateTangentRoot_curve37b1 : (C37b • curve37b1).HasTateTangentRoot (37 : ℤ) := by
  rw [hasTateTangentRoot_def]
  refine ⟨5, ?_⟩
  simp only [C37b, variableChange_def, curve37b1]
  norm_num

theorem isTateTerminal_curve37b1_integer :
    ((C37b • curve37b1).map
      (Int.castRingHom 𝒪[primeThirtySeven.adicCompletion ℚ])).IsTateTerminal 37 (.I 3) := by
  have hirr := irreducible_thirtySeven_integer
  have hdvd := (by norm_num : Nat.Prime 37).pow_dvd_intCast_iff
    (R := 𝒪[primeThirtySeven.adicCompletion ℚ]) (.of_ne_zero (by exact_mod_cast hirr.ne_zero))
    (by exact_mod_cast hirr.not_isUnit)
  have h := (isTateTerminal_map_iff (W := C37b • curve37b1)
    (ϖ := (37 : ℤ)) (Int.castRingHom 𝒪[primeThirtySeven.adicCompletion ℚ]) (s := .I 3)
    (fun n x => by simpa using hdvd n x)).2 isTateTerminal_curve37b1
  simpa using h

local instance finiteQuotientInt37b (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

/-- **`c₃₇ = 3`**: split multiplicative reduction of type `I₃`. -/
theorem tamagawaNumberAt_curve37b1_primeThirtySeven :
    E37bQ.tamagawaNumberAt primeThirtySeven = 3 := by
  classical
  let Kv := primeThirtySeven.adicCompletion ℚ
  let O := 𝒪[primeThirtySeven.adicCompletion ℚ]
  let W₀ : WeierstrassCurve O := (C37b • curve37b1).map (Int.castRingHom O)
  have hϖ : IsLocalRing.maximalIdeal O = Ideal.span {(37 : O)} :=
    irreducible_thirtySeven_integer.maximalIdeal_eq
  have hW : W₀.baseChange Kv = (C37b.map (algebraMap ℤ Kv)) • (E37bQ.baseChange Kv) := by
    have e1 : (algebraMap O Kv).comp (Int.castRingHom O) = algebraMap ℤ Kv := RingHom.ext_int _ _
    have e2 : (algebraMap ℚ Kv).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kv := RingHom.ext_int _ _
    simp only [W₀, E37bQ, WeierstrassCurve.baseChange, map_map, e1, e2, map_variableChange]
  rw [tamagawaNumberAt_def, ← tamagawaNumber_smul _ _ (C37b.map (algebraMap ℤ Kv)), ← hW]
  have : IsIntegral O (W₀.baseChange Kv) := ⟨W₀, rfl⟩
  have hint : integralModel O (W₀.baseChange Kv) = W₀ := integralModel_eq_of_baseChange_eq rfl
  have : HenselianLocalRing (valuation (primeThirtySeven.adicCompletion ℚ)).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[primeThirtySeven.adicCompletion ℚ])
  have : Finite (IsLocalRing.ResidueField
      (valuation (primeThirtySeven.adicCompletion ℚ)).valuationSubring) :=
    inferInstanceAs (Finite 𝓀[primeThirtySeven.adicCompletion ℚ])
  have : (W₀.baseChange Kv).IsElliptic := by
    rw [hW]
    infer_instance
  have hterm : (integralModel O (W₀.baseChange Kv)).IsTateTerminal 37 (.I 3) := by
    rw [hint]
    exact isTateTerminal_curve37b1_integer
  rw [tamagawaNumber_eq_tateLocalIndex (W₀.baseChange Kv)
    (valuation (primeThirtySeven.adicCompletion ℚ)) hϖ (s := .I 3) hterm]
  change (integralModel O (W₀.baseChange Kv)).tateLocalIndex (37 : O) (.I (2 + 1)) = 2 + 1
  rw [hint]
  have hroot : W₀.HasTateTangentRoot (37 : O) := by
    have h := GenusOneBSD.hasTateTangentRoot_map_of_int (Int.castRingHom O) (N := 37)
      hasTateTangentRoot_curve37b1
    simpa using h
  exact tateLocalIndex_I_add_one_of_hasTateTangentRoot hroot 2

/-- **`∏_v c_v(37b1) = 3`.** -/
theorem tamagawaProduct_E37bQ : E37bQ.tamagawaProduct (R := ℤ) = 3 := by
  rw [tamagawaProduct_eq_prod _ {primeThirtySeven} fun v hv =>
    tamagawaNumberAt_curve37b1_of_notMem v fun h =>
      hv (Finset.mem_singleton.2 (eq_primeThirtySeven_of_mem v h)), Finset.prod_singleton,
    tamagawaNumberAt_curve37b1_primeThirtySeven]

/-! ### The rational torsion -/

theorem card_point_curve37b1_zmod_three :
    Nat.card (curve37b1.map (Int.castRingHom (ZMod 3))).toAffine.Point = 3 := by
  have hcount : Nat.card (curve37b1.map (Int.castRingHom (ZMod 3))).toAffine.Point =
      Fintype.card {xy : ZMod 3 × ZMod 3 //
        xy.2 ^ 2 + xy.2 = xy.1 ^ 3 + xy.1 ^ 2 - 23 * xy.1 - 50} + 1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : (curve37b1.map (Int.castRingHom (ZMod 3))).IsElliptic := by
      rw [isElliptic_iff]
      decide
    rw [← pointCount_eq_card_point, pointCount_def,
      Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 3 × ZMod 3 ↦
        curve37b1_equation_iff 3 xy.1 xy.2),
      Nat.card_eq_fintype_card]
  rw [hcount]
  clear hcount
  decide

/-- **`#37b1(ℚ)_tors = 3`.** -/
theorem card_torsion_E37bQ : Nat.card (AddCommGroup.torsion E37bQ.toAffine.Point) = 3 := by
  have hdvd : Nat.card (AddCommGroup.torsion E37bQ.toAffine.Point) ∣ 3 := by
    rw [← card_point_curve37b1_zmod_three]
    exact GenusOneBSD.card_torsion_dvd_card_zmod curve37b1 (q := 3) Nat.prime_three
      (by norm_num) (by rw [Δ_curve37b1]; norm_num)
  have hmem : P8 ∈ AddCommGroup.torsion E37bQ.toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr (addOrderOf_pos_iff.mp (by rw [addOrderOf_P8]; norm_num))
  have h3dvd : 3 ∣ Nat.card (AddCommGroup.torsion E37bQ.toAffine.Point) := by
    have h := addOrderOf_dvd_natCard (⟨P8, hmem⟩ : AddCommGroup.torsion E37bQ.toAffine.Point)
    rwa [← AddSubgroup.addOrderOf_coe, addOrderOf_P8] at h
  exact Nat.dvd_antisymm hdvd h3dvd

/-! ### Assembly -/

attribute [local instance] isElliptic_E37bQ in
/-- **Strong BSD for 37b1 from Heegner points and `Ш[2] = Ш[3] = 0`.** With the finite data
above (`|Δ| = 37³`, the split node `(8, 18)` with slope `5`, `∏ c_v = #E(ℚ)_tors = 3`,
`a₂ = 0`) and `L(E, 1) = Ω/3` (`continuation_E37bQ_one_eq_period_div_three`), a Heegner system of
sign `−1` over an imaginary quadratic field `K` (`discr K ∉ {−4, −3}`) with `y_K ∉ pE(K)` for
`p ∤ 6`, and `Ш[2] = Ш[3] = 0`, give `rank E(ℚ) = 0`, `Ш = 0`, `BirchSwinnertonDyer` and
`FormalConjectures.StrongBSD` for 37b1. -/
theorem strongBSD_curve37b1_of_heegner
    (hsha2 : AddSubgroup.torsionBy E37bQ.sha 2 = ⊥)
    (hsha3 : AddSubgroup.torsionBy E37bQ.sha 3 = ⊥)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → Kolyvagin.HasGoodReductionAt E37bQ v}
    {yK : (E37bQ.baseChange K).toAffine.Point}
    (pts : ∀ (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ) [Fact p.Prime],
      Kolyvagin.RingClassHeegnerPoints hK hdiscr σ₀ E37bQ p B₁ hgood (-1) yK)
    (h5 : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * 3 →
      ∀ Q : (E37bQ.baseChange K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ E37bQ.toAffine.Point = 0 ∧ E37bQ.sha = ⊥ ∧
      E37bQ.BirchSwinnertonDyer ∧ FormalConjectures.StrongBSD E37bQ.toAffine := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  exact BSDBridge.strongBSD_of_prime_level_heegner_tamagawa curve37b1 (N := 37) (m := 3)
    (by norm_num) (by norm_num)
    (by rw [Δ_curve37b1]; norm_num) isCoprime_c₄_Δ_curve37b1
    (fun {p} hp hndvd ↦ by
      have hp3 : p ≠ 3 := fun h ↦ hndvd (h ▸ by norm_num)
      have ha2 : (curve37b1.baseChange (ZMod 2)).frobeniusTrace = 0 :=
        frobeniusTrace_curve37b1_two
      rw [ha2]
      intro h
      have h3 : (3 : ZMod p) = 0 := by simpa using h.symm
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
        ((ZMod.natCast_eq_zero_iff 3 p).mp h3)))
    8 18 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaProduct_E37bQ card_torsion_E37bQ
    (by obtain ⟨F, hF, -⟩ := exists_isContinuationOn_univ_E37bQ'; exact ⟨F, hF⟩)
    (fun F U hF h₁ ↦ by
      rw [continuation_E37bQ_one_eq_period_div_three hF h₁]
      norm_num)
    (fun {p} hp hdvd ↦ by
      have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
      have : p = 2 ∨ p = 3 := by
        have h2 := hp.two_le
        have h4 : p ≠ 4 := fun h ↦ by subst h; norm_num at hp
        have h5 : p ≠ 5 := fun h ↦ by subst h; norm_num at hdvd
        have h6 : p ≠ 6 := fun h ↦ by subst h; norm_num at hp
        omega
      rcases this with rfl | rfl
      · exact hsha2
      · exact hsha3)
    hK hdiscr hB₁ pts h5

end TauTrack.Bridge37b
