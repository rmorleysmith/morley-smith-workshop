import TauTrack.IsogenyBSD.Class17a
import TauTrack.IsogenyBSD.Class19a
import TauTrack.Linkups.BSD11a2

/-!
# Strong BSD for Cremona's ten elliptic curves of conductors 11, 17, and 19

This module combines the three isogeny classes of `X₀(11)`, `X₀(17)`, and `X₀(19)` into a single
ten-curve conjunction `strongBSD_conductor_11_17_19` in the vocabulary of `formal-conjectures`,
and also recovers Cremona's `11a2` and `11a3` directly as instances of the general theorems in
`Transfer.lean` (Target 1) and `OddPrimeIsogenyDescent.lean` (Target 3).

**Scope disclaimer.** `strongBSD_conductor_11_17_19` is an explicit conjunction of ten `StrongBSD`
instances (the ten curves listed under conductors 11, 17, and 19 in Cremona's tables). It does not
assert completeness of Cremona's tables for these conductors.

## Main results

* `card_selmerGroup_dual_phi11a2_le_via_general`, `strongBSD_cremona11a2_via_general`:
  recovery of `#Sel_{φ̂}(11a2) ≤ 5` and `StrongBSD(11a2)` from Target 3 (Direction B, `p = 5, N = 11`)
  and Target 1 (`strongBSD_target_of_isogeny_of_dual_selmer_le`).
* `selmerGroup_dual_phi11_eq_bot_and_card_selmerGroup_le_via_general`,
  `strongBSD_curve11a3_via_general`:
  recovery of `Sel_{φ̂}(11a1) = ⊥`, `#Sel_φ(11a3) ≤ 5`, and `StrongBSD(11a3)` from Target 3
  (Direction A, `p = 5, N = 11`) and Target 1 (`strongBSD_source_of_isogeny_of_selmer_le`).
* `strongBSD_conductor_11_17_19`: unconditional `FormalConjectures.StrongBSD` for Cremona's ten
  curves `11a1`, `11a2`, `11a3`, `17a1`, `17a2`, `17a3`, `17a4`, `19a1`, `19a2`, and `19a3`.
-/

open WeierstrassCurve TauCeti TauCeti.Isogeny TauCeti.GlobalNumberFields
open TauCeti.WorkedExamples (curve11a1 curve11a2 curve11a3)
open TauTrack.BSDBridge TauTrack.GenusOneBSD

namespace TauTrack.IsogenyBSD

/-! ### 1. Recovery of Cremona `11a2` and `11a3` from Targets 1 and 3 -/

section Level11Recovery

open TauTrack.Linkups.Velu11a2 (phi11a2 degree_phi11a2 pullbackDifferential_phi11a2_eq_one_smul
  P₀ P₀_ne_zero pointMap_phi11a2_P₀)
open TauTrack.Linkups.Curve11a2 (card_point_cremona11a2 card_torsion_cremona11a2
  tamagawaProduct_cremona11a2 isGlobalMinimal_cremona11a2)
open TauTrack.Linkups.BSD11a2 (realKummerRatio_phi11a2)
open TauTrack.Linkups.BSD11a3 (realKummerRatio_phi11 tamagawaProduct_curve11a3
  isGlobalMinimal_curve11a3)
open TauTrack.BSDLadder.Velu11 (phi11 degree_phi11)
open TauTrack.Szpiro.KernelPoint (A₀ A₀_ne_zero pointMap_phi11_A₀)
open TauTrack.Szpiro.Places (placeEleven)
open TauTrack.Szpiro.Tamagawa (tamagawaNumberAt_eq_tateLocalIndex irreducible_natCast_eleven
  tamagawaNumberAt_E11Q_placeEleven tamagawaNumberAt_E3_placeEleven
  pullbackDifferential_phi11_eq_one_smul)

private theorem Δ_curve11a1_val : curve11a1.Δ = -11 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- **`c₁₁(11a2) = 1`** at `placeEleven : HeightOneSpectrum (𝓞 ℚ)` (Tate type `I₁`). -/
private theorem tamagawaNumberAt_cremona11a2_placeEleven :
    (curve11a1.baseChange ℚ).tamagawaNumberAt placeEleven = 1 := by
  rw [tamagawaNumberAt_eq_tateLocalIndex placeEleven (by norm_num) irreducible_natCast_eleven
    curve11a1 ⟨1, 5, 0, 5⟩ (s := .I 1) (by
      simp only [isTateTerminal_I_add_one, variableChange_def, Δ, b₂, b₄, b₆, b₈]
      norm_num)]
  exact tateLocalIndex_I_one

/-- **`#Sel_{φ̂}(11a2) ≤ 5`**, recovered as an instance of Target 3 (Direction B, `p = 5, N = 11`). -/
theorem card_selmerGroup_dual_phi11a2_le_via_general
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    Nat.card (phi11a2.dual.selmerGroup τ) ≤ 5 :=
  card_selmerGroup_dual_le_of_odd_prime_isogeny (p := 5) (N := 11) (k₁ := 5) (k₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    curve11a2 curve11a1 (by norm_num) (by norm_num)
    (by rw [TauCeti.WorkedExamples.Δ_curve11a2]; norm_num)
    (by rw [Δ_curve11a1_val]; norm_num)
    phi11a2 degree_phi11a2 pullbackDifferential_phi11a2_eq_one_smul
    P₀ P₀_ne_zero pointMap_phi11a2_P₀
    tamagawaNumberAt_E11Q_placeEleven tamagawaNumberAt_cremona11a2_placeEleven τ
    (selmerGroup_eq_bot_of_sha_eq_bot_of_card_point_eq_one phi11a2 τ
      TauTrack.Index11.sha_curve11a2_eq_bot card_point_cremona11a2)

/-- **Unconditional `StrongBSD` for Cremona `11a2`**, recovered directly from Targets 1 and 3. -/
theorem strongBSD_cremona11a2_via_general :
    FormalConjectures.StrongBSD (curve11a1.baseChange ℚ).toAffine := by
  classical
  have hidx_dual : (Hom.ofIsogeny phi11a2.dual).pointMapHom.range.index = 5 := by
    have hbot : (Hom.ofIsogeny phi11a2.dual).pointMapHom.range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨Q, rfl⟩
      rw [TauTrack.Linkups.Curve11a2.eq_zero_of_point_cremona11a2 Q, map_zero]
      exact zero_mem _
    rw [hbot, AddSubgroup.index_bot]
    exact TauTrack.S52.card_point_curve11a2
  exact (strongBSD_target_of_isogeny_of_dual_selmer_le phi11a2
    TauTrack.Szpiro.isGlobalMinimal_E11Q isGlobalMinimal_cremona11a2
    TauTrack.S52.finrank_point_curve11a2 TauTrack.Index11.sha_curve11a2_eq_bot
    TauTrack.Index11.birchSwinnertonDyer_curve11a2
    TauTrack.BSDLadder.Level11BSDConsolidation.exists_isContinuationOn_univ_curve11a2
    TauTrack.Szpiro.ShaFive.τ₀
    (by rw [hidx_dual]; exact card_selmerGroup_dual_phi11a2_le_via_general _)
    pullbackDifferential_phi11a2_eq_one_smul (by
      rw [realKummerRatio_phi11a2, TauTrack.S48.tamagawaProduct_curve11a2_eq_five,
        tamagawaProduct_cremona11a2, TauTrack.S48.card_torsion_curve11a2, card_torsion_cremona11a2]
      norm_num)).2.2.2

/-- **`Sel_{φ̂}(11a1) = ⊥` and `#Sel_φ(11a3) ≤ 5`**, recovered as an instance of Target 3
(Direction A, `p = 5, N = 11`). -/
theorem selmerGroup_dual_phi11_eq_bot_and_card_selmerGroup_le_via_general
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    phi11.dual.selmerGroup τ = ⊥ ∧ Nat.card (phi11.selmerGroup τ) ≤ 5 :=
  selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny
    (p := 5) (N := 11) (k₁ := 1) (k₂ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    curve11a3 curve11a2 (by norm_num) (by norm_num)
    (by rw [TauCeti.WorkedExamples.Δ_curve11a3]; norm_num)
    (by rw [TauCeti.WorkedExamples.Δ_curve11a2]; norm_num)
    phi11 degree_phi11 pullbackDifferential_phi11_eq_one_smul
    A₀ A₀_ne_zero pointMap_phi11_A₀
    tamagawaNumberAt_E3_placeEleven tamagawaNumberAt_E11Q_placeEleven τ

/-- **Unconditional `StrongBSD` for Cremona `11a3`**, recovered directly from Targets 1 and 3. -/
theorem strongBSD_curve11a3_via_general :
    FormalConjectures.StrongBSD (curve11a3.baseChange ℚ).toAffine := by
  classical
  have hidx : (Hom.ofIsogeny phi11).pointMapHom.range.index = 5 := by
    rw [TauTrack.Szpiro.SelmerDual.range_pointMapHom_phi11_eq_bot, AddSubgroup.index_bot]
    exact TauTrack.S52.card_point_curve11a2
  exact (strongBSD_of_isogeny_of_selmer_le phi11
    isGlobalMinimal_curve11a3 TauTrack.Szpiro.isGlobalMinimal_E11Q
    TauTrack.S52.finrank_point_curve11a2 TauTrack.Index11.sha_curve11a2_eq_bot
    TauTrack.Index11.birchSwinnertonDyer_curve11a2
    TauTrack.BSDLadder.Level11BSDConsolidation.exists_isContinuationOn_univ_curve11a2
    TauTrack.Szpiro.ShaFive.τ₀
    (by rw [hidx]; exact (selmerGroup_dual_phi11_eq_bot_and_card_selmerGroup_le_via_general _).2)
    pullbackDifferential_phi11_eq_one_smul (by
      rw [realKummerRatio_phi11, TauTrack.S48.tamagawaProduct_curve11a2_eq_five,
        tamagawaProduct_curve11a3, TauTrack.S48.card_torsion_curve11a2,
        TauCeti.WorkedExamples.card_torsion_curve11a3]
      norm_num)).2.2.2

end Level11Recovery

/-! ### 2. The ten curves of conductors 11, 17, and 19 (Target 5) -/

/-- **Unconditional Strong BSD for all ten Cremona elliptic curves of conductors 11, 17, and 19**,
in the vocabulary of `formal-conjectures`:
* Conductor 11: `11a1` (`X₀(11)`), `11a2`, `11a3` (`X₁(11)`);
* Conductor 17: `17a1` (`X₀(17)`), `17a2`, `17a3`, `17a4`;
* Conductor 19: `19a1` (`X₀(19)`), `19a2`, `19a3`.

Note: this is an explicit conjunction of ten instances and does not assert that Cremona's tables
list every elliptic curve over `ℚ` of conductors 11, 17, and 19. -/
theorem strongBSD_conductor_11_17_19 :
    (FormalConjectures.StrongBSD (curve11a2.baseChange ℚ).toAffine ∧
      FormalConjectures.StrongBSD (curve11a1.baseChange ℚ).toAffine ∧
      FormalConjectures.StrongBSD (curve11a3.baseChange ℚ).toAffine) ∧
    (FormalConjectures.StrongBSD TauTrack.BSDLadder.Level17.E17Q.toAffine ∧
      FormalConjectures.StrongBSD E17a2.toAffine ∧
      FormalConjectures.StrongBSD E17a3.toAffine ∧
      FormalConjectures.StrongBSD E17a4.toAffine) ∧
    (FormalConjectures.StrongBSD TauTrack.BSDLadder.Level19.E19Q.toAffine ∧
      FormalConjectures.StrongBSD E19a2.toAffine ∧
      FormalConjectures.StrongBSD (curve19a3.baseChange ℚ).toAffine) :=
  ⟨⟨TauTrack.BSDBridge.strongBSD_curve11a1, strongBSD_cremona11a2_via_general,
      strongBSD_curve11a3_via_general⟩,
    strongBSD_isogenyClass_X₀_17,
    strongBSD_isogenyClass_X₀_19⟩

end TauTrack.IsogenyBSD
