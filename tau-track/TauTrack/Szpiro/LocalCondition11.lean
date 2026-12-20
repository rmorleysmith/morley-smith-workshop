module

public import TauTrack.Szpiro.Tamagawa11
public import TauTrack.S56.Sha27ThreeLocalPlace

/-!
# The local conditions of `φ : 11a3 → 11a1` and `φ̂` at 5 and 11

**Theorem** (Schaefer's formula at `ℚ₁₁` and `ℚ₅`). Let `φ : E₃ = 11a3 → E₁ = 11a1` be Vélu's
5-isogeny and `H¹_φ(ℚ_v) ⊆ H¹(ℚ_v, E₃[φ])`, `H¹_φ̂(ℚ_v) ⊆ H¹(ℚ_v, E₁[φ̂])` the images of the local
Kummer maps. Then

* at 11: `[E₁(ℚ₁₁) : φE₃(ℚ₁₁)] = 5·#E₃(ℚ₁₁)[φ] ≤ 25`, and **`H¹_φ̂(ℚ₁₁) = 0`**
  (`localKummerCondition_dual_phi11_placeEleven_eq_bot`);
* at 5: `[E₁(ℚ₅) : φE₃(ℚ₅)] = #E₃(ℚ₅)[φ] ≤ 5`;
* at both places the index `[H¹(ℚ_v, E₁[φ̂]) : H¹_φ̂(ℚ_v)]` equals `#H¹_φ(ℚ_v) =`
  `[E₁(ℚ_v) : φE₃(ℚ_v)]` (`index_localKummerCondition_dual_phi11`), so it is at most `25` at 11 and
  at most `5` at 5.

## The argument

The Kummer ratios `5` at 11 and `1` at 5 (`Tamagawa11.lean`) give the indices of `φE₃(ℚ_v)`.
At 11, which is prime to `deg φ = 5`, TauCeti's local product formula
`[E₁ : φE₃]·[E₃ : φ̂E₁] = #E₃[φ]·#E₁[φ̂]` (after Cassels) and `#E₁(ℚ₁₁)[φ̂] ≤ 5` force
`[E₃(ℚ₁₁) : φ̂E₁(ℚ₁₁)] = 1`. Local Tate duality in TauCeti's form
`#H¹_φ̂ · #H¹_φ = #H¹(ℚ_v, E₁[φ̂])` (`natCard_localKummerCondition_mul_dual_eq_natCard_H1`,
Milne I.2) turns the index of `H¹_φ̂` into `#H¹_φ`.

## Classical links

* These are the local inputs of Schaefer's formula for the Selmer group of an isogeny
  (Schaefer 1996, Lemma 3.8; Schaefer–Stoll 2004, §4), here obtained from Cassels' Kummer-ratio
  formula and the Tamagawa numbers `c₁₁(11a1) = 5`, `c₁₁(11a3) = 1`.
* `H¹_φ̂(ℚ₁₁) = 0` says that every point of `E₃(ℚ₁₁)` is `φ̂` of a point of `E₁(ℚ₁₁)`: the
  component group `ℤ/5` of 11a1 at 11 absorbs the whole Kummer image on the side of `φ`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain TauCeti TauCeti.ContCohomology
open scoped NumberField

namespace TauTrack.Szpiro.LocalCondition

open TauTrack.S52 TauTrack.BSDLadder.Velu11 TauTrack.Szpiro.Places TauTrack.Szpiro.Tamagawa
open TauCeti.Isogeny
open TauCeti.WorkedExamples (curve11a2 curve11a3)

attribute [-instance] DivisionRing.toRatAlgebra

/-! ### Kernels of an isogeny of invertible degree -/

section Kernel

variable {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic]
  [W₂.IsElliptic] (ψ : Isogeny W₁.toAffine W₂.toAffine) (hψ : (ψ.degree : K) ≠ 0)
include hψ

/-- The points of `E₁(K)` killed by `ψ` form a finite group. -/
theorem finite_ker_of_degree_ne_zero : Finite (Hom.ofIsogeny ψ).pointMapHom.ker := by
  have := (ψ.isSeparable_dual_and_self_iff.2 hψ).2
  have hc := Isogeny.natCard_kerCoeff_eq_degree ψ
  have : Finite (Hom.ofIsogeny ψ).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact fun h ↦ hψ (by rw [h, Nat.cast_zero]))
  exact Finite.of_equiv _ (Hom.ofIsogeny ψ).kerPointMapEquivInvariants.symm.toEquiv

/-- **At most `deg ψ` points of `E₁(K)` die under `ψ`**: they are the Galois invariants of the
geometric kernel, which has `deg ψ` points. -/
theorem natCard_ker_le_degree : Nat.card (Hom.ofIsogeny ψ).pointMapHom.ker ≤ ψ.degree := by
  have := (ψ.isSeparable_dual_and_self_iff.2 hψ).2
  have hc := Isogeny.natCard_kerCoeff_eq_degree ψ
  rw [Nat.card_congr (Hom.ofIsogeny ψ).kerPointMapEquivInvariants.toEquiv, ← hc]
  have : Finite (Hom.ofIsogeny ψ).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact fun h ↦ hψ (by rw [h, Nat.cast_zero]))
  exact Finite.card_subtype_le _

theorem natCard_ker_pos : 0 < Nat.card (Hom.ofIsogeny ψ).pointMapHom.ker := by
  have := finite_ker_of_degree_ne_zero ψ hψ
  exact Nat.card_pos

end Kernel

/-! ### `φ` and `φ̂` over a field `L ⊇ ℚ` -/

section BaseChange

variable (L : Type*) [Field L] [Algebra ℚ L]

theorem charZero_of_algebraRat : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℚ L).injective

theorem degree_baseChange_phi11 : (phi11.baseChange L).degree = 5 :=
  (Isogeny.degree_map phi11 _).trans degree_phi11

theorem degree_baseChange_dual_phi11 : (phi11.dual.baseChange L).degree = 5 :=
  (Isogeny.degree_map phi11.dual _).trans ((Isogeny.degree_dual phi11).trans degree_phi11)

theorem dual_baseChange_phi11 : phi11.dual.baseChange L = (phi11.baseChange L).dual :=
  Isogeny.dual_map _ _

theorem degree_baseChange_phi11_ne_zero : ((phi11.baseChange L).degree : L) ≠ 0 := by
  have := charZero_of_algebraRat L
  rw [degree_baseChange_phi11]
  norm_num

theorem degree_baseChange_dual_phi11_ne_zero : ((phi11.dual.baseChange L).degree : L) ≠ 0 := by
  have := charZero_of_algebraRat L
  rw [degree_baseChange_dual_phi11]
  norm_num

variable [DecidableEq L]

theorem natCard_ker_phi11_le :
    Nat.card (Hom.ofIsogeny (phi11.baseChange L)).pointMapHom.ker ≤ 5 :=
  (degree_baseChange_phi11 L) ▸ natCard_ker_le_degree _ (degree_baseChange_phi11_ne_zero L)

theorem natCard_ker_dual_phi11_le :
    Nat.card (Hom.ofIsogeny (phi11.dual.baseChange L)).pointMapHom.ker ≤ 5 :=
  (degree_baseChange_dual_phi11 L) ▸
    natCard_ker_le_degree _ (degree_baseChange_dual_phi11_ne_zero L)

end BaseChange

/-! ### At a finite place -/

section Place

variable (v : HeightOneSpectrum (𝓞 ℚ)) [DecidableEq (v.adicCompletion ℚ)]

/-- **`[E₁(ℚ_v) : φE₃(ℚ_v)] = r · #E₃(ℚ_v)[φ]`** where `r` is the local Kummer ratio. -/
theorem index_range_phi11_eq {r : ℕ} (hr : phi11.finiteKummerRatio v = r) :
    (Hom.ofIsogeny (phi11.baseChange (v.adicCompletion ℚ))).pointMapHom.range.index =
      r * Nat.card (Hom.ofIsogeny (phi11.baseChange (v.adicCompletion ℚ))).pointMapHom.ker := by
  have h := Isogeny.kummerRatio_mul_card_ker (phi11.map (algebraMap ℚ (v.adicCompletion ℚ)))
  rw [← Isogeny.finiteKummerRatio_def phi11 v, hr] at h
  exact_mod_cast h.symm

/-- **`#H¹_φ(ℚ_v) = [E₁(ℚ_v) : φE₃(ℚ_v)]`.** -/
theorem natCard_localKummerCondition_phi11 :
    Nat.card (phi11.baseChange (v.adicCompletion ℚ)).localKummerCondition =
      (Hom.ofIsogeny (phi11.baseChange (v.adicCompletion ℚ))).pointMapHom.range.index := by
  have := ((phi11.baseChange (v.adicCompletion ℚ)).isSeparable_dual_and_self_iff.2
    (degree_baseChange_phi11_ne_zero _)).2
  rw [← Isogeny.range_kummerMap, natCard_range_kummerMap]

/-- **`#H¹_φ̂(ℚ_v) = [E₃(ℚ_v) : φ̂E₁(ℚ_v)]`.** -/
theorem natCard_localKummerCondition_dual_phi11 :
    Nat.card (phi11.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition =
      (Hom.ofIsogeny (phi11.dual.baseChange (v.adicCompletion ℚ))).pointMapHom.range.index := by
  have := ((phi11.dual.baseChange (v.adicCompletion ℚ)).isSeparable_dual_and_self_iff.2
    (degree_baseChange_dual_phi11_ne_zero _)).2
  rw [← Isogeny.range_kummerMap, natCard_range_kummerMap]

/-- **`[H¹(ℚ_v, E₁[φ̂]) : H¹_φ̂(ℚ_v)] = #H¹_φ(ℚ_v)`**, by local Tate duality. -/
theorem index_localKummerCondition_dual_phi11 :
    (phi11.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition.index =
      Nat.card (phi11.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
  have h := natCard_localKummerCondition_mul_dual_eq_natCard_H1
    (Rat.HeightOneSpectrum.natGenerator v) (phi11.dual.baseChange (v.adicCompletion ℚ))
  have hdd : (phi11.dual.baseChange (v.adicCompletion ℚ)).dual =
      phi11.baseChange (v.adicCompletion ℚ) := by
    rw [dual_baseChange_phi11, Isogeny.dual_dual]
  rw [hdd] at h
  have h2 := (phi11.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition.card_mul_index
  have hpos : 0 < Nat.card (phi11.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
    rw [natCard_localKummerCondition_dual_phi11]
    have := (Hom.ofIsogeny (phi11.dual.baseChange (v.adicCompletion ℚ))
      ).finiteIndex_range_pointMapHom_of_degree_ne_zero v (by
        rw [Hom.degree_ofIsogeny, degree_baseChange_dual_phi11]
        exact degree_phi11 ▸ degree_phi11_ne_zero)
    exact Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  rw [← h] at h2
  exact Nat.eq_of_mul_eq_mul_left hpos h2

end Place

/-! ### At 11 -/

section Eleven

variable [DecidableEq (placeEleven.adicCompletion ℚ)]

theorem index_range_phi11_placeEleven :
    (Hom.ofIsogeny (phi11.baseChange (placeEleven.adicCompletion ℚ))).pointMapHom.range.index =
      5 * Nat.card
        (Hom.ofIsogeny (phi11.baseChange (placeEleven.adicCompletion ℚ))).pointMapHom.ker :=
  index_range_phi11_eq placeEleven (by rw [finiteKummerRatio_phi11_placeEleven]; norm_num)

/-- **`[E₃(ℚ₁₁) : φ̂E₁(ℚ₁₁)] = 1`**, from the local product formula at a place prime to 5. -/
theorem index_range_dual_phi11_placeEleven :
    (Hom.ofIsogeny
      (phi11.dual.baseChange (placeEleven.adicCompletion ℚ))).pointMapHom.range.index = 1 := by
  have hdual : Hom.ofIsogeny (phi11.dual.baseChange (placeEleven.adicCompletion ℚ)) =
      (Hom.ofIsogeny (phi11.baseChange (placeEleven.adicCompletion ℚ))).dual := by
    rw [Hom.dual_ofIsogeny, dual_baseChange_phi11]
  have hdeg : ((Hom.ofIsogeny (phi11.baseChange (placeEleven.adicCompletion ℚ))).degree : 𝓞 ℚ) ∉
      placeEleven.asIdeal := by
    rw [Hom.degree_ofIsogeny, degree_baseChange_phi11, eleven_mem_placeEleven_iff]
    norm_num
  have h := Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual placeEleven hdeg
  rw [← hdual, index_range_phi11_placeEleven] at h
  have hk := natCard_ker_pos _ (degree_baseChange_phi11_ne_zero (placeEleven.adicCompletion ℚ))
  have hk' := natCard_ker_pos _
    (degree_baseChange_dual_phi11_ne_zero (placeEleven.adicCompletion ℚ))
  have hle := natCard_ker_dual_phi11_le (placeEleven.adicCompletion ℚ)
  generalize (Hom.ofIsogeny
    (phi11.dual.baseChange (placeEleven.adicCompletion ℚ))).pointMapHom.range.index = x at h ⊢
  generalize Nat.card (Hom.ofIsogeny
    (phi11.baseChange (placeEleven.adicCompletion ℚ))).pointMapHom.ker = k at h hk
  generalize Nat.card (Hom.ofIsogeny
    (phi11.dual.baseChange (placeEleven.adicCompletion ℚ))).pointMapHom.ker = k' at h hk' hle
  have h5 : k * (5 * x) = k * k' := by rw [← h]; ring
  have h5' : 5 * x = k' := Nat.eq_of_mul_eq_mul_left hk h5
  omega

/-- **`H¹_φ̂(ℚ₁₁) = 0`**: the local condition of `φ̂` at 11 is trivial. -/
theorem natCard_localKummerCondition_dual_phi11_placeEleven :
    Nat.card (phi11.dual.baseChange (placeEleven.adicCompletion ℚ)).localKummerCondition = 1 := by
  rw [natCard_localKummerCondition_dual_phi11, index_range_dual_phi11_placeEleven]

theorem localKummerCondition_dual_phi11_placeEleven_eq_bot :
    (phi11.dual.baseChange (placeEleven.adicCompletion ℚ)).localKummerCondition = ⊥ :=
  AddSubgroup.eq_bot_of_card_eq _ natCard_localKummerCondition_dual_phi11_placeEleven

/-- **`[H¹(ℚ₁₁, E₁[φ̂]) : H¹_φ̂(ℚ₁₁)] ≤ 25`.** -/
theorem index_localKummerCondition_dual_phi11_placeEleven_le :
    (phi11.dual.baseChange (placeEleven.adicCompletion ℚ)).localKummerCondition.index ≤ 25 := by
  rw [index_localKummerCondition_dual_phi11, natCard_localKummerCondition_phi11,
    index_range_phi11_placeEleven]
  have := natCard_ker_phi11_le (placeEleven.adicCompletion ℚ)
  omega

end Eleven

/-! ### At 5 -/

section Five

variable [DecidableEq (placeFive.adicCompletion ℚ)]

theorem index_range_phi11_placeFive :
    (Hom.ofIsogeny (phi11.baseChange (placeFive.adicCompletion ℚ))).pointMapHom.range.index =
      Nat.card (Hom.ofIsogeny (phi11.baseChange (placeFive.adicCompletion ℚ))).pointMapHom.ker := by
  rw [index_range_phi11_eq placeFive (r := 1) (by rw [finiteKummerRatio_phi11_placeFive]; norm_num),
    one_mul]

/-- **`[H¹(ℚ₅, E₁[φ̂]) : H¹_φ̂(ℚ₅)] ≤ 5`.** -/
theorem index_localKummerCondition_dual_phi11_placeFive_le :
    (phi11.dual.baseChange (placeFive.adicCompletion ℚ)).localKummerCondition.index ≤ 5 := by
  rw [index_localKummerCondition_dual_phi11, natCard_localKummerCondition_phi11,
    index_range_phi11_placeFive]
  exact natCard_ker_phi11_le _

end Five

end TauTrack.Szpiro.LocalCondition
