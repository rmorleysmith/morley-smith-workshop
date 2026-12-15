/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.ShaTwo37b
import TauTrack.Bridge37b.StrongBSD
import TauTrack.IsogenyBSD.OddPrimeIsogenyDescent
import TauTrack.Szpiro.ShaFive11

/-!
# Vanishing of `Ш(37b1)[3]`

Applies the general odd prime-degree isogeny descent
`IsogenyBSD.selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny` (STRUCTURES 1.293)
to Vélu's 3-isogeny `isogeny37b3 : 37b3 → 37b1` (`p = 3`, `N = 37`, `3¹² ≡ 10 ≢ 1 (mod 37)`,
`c₃₇(37b3) = 1`, `c₃₇(37b1) = 3`):

* `selmerGroup_37b3_bounds`: `Sel_φ̂(37b1) = ⊥` and `#Sel_φ(37b3) ≤ 3`.
* `card_point_E37bQ`: `#37b1(ℚ) = 3` (from `finrank_point_E37bQ = 0` and `card_torsion_E37bQ = 3`).
* `card_selmerGroup_three_E37bQ`: `#Sel₃(37b1) = 3 · #Ш(37b1)[3]`.
* **`sha_torsionBy_three_E37bQ`**: **`AddSubgroup.torsionBy E37bQ.sha 3 = ⊥`**.
-/

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open TauCeti TauCeti.Isogeny TauCeti.GlobalNumberFields
open TauTrack.BSDLadder.EichlerShimura37b TauTrack.Bridge37b
open TauTrack.IsogenyBSD TauTrack.Szpiro.Places TauTrack.Szpiro.ShaFive
open scoped NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

private theorem isTateTerminal_curve37b3 :
    ((⟨1, 28, 0, 18⟩ : VariableChange ℤ) • curve37b3).IsTateTerminal (37 : ℤ) (.I 1) := by
  simp only [isTateTerminal_I_add_one, variableChange_def, curve37b3, Δ, b₂, b₄, b₆, b₈]
  norm_num

/-- **`c₃₇(37b3) = 1`**: type `I₁` at `37` via the shift `(1, 28, 0, 18)`. -/
theorem tamagawaNumberAt_37_E37b3Q :
    E37b3Q.tamagawaNumberAt (place ⟨37, by norm_num⟩) = 1 :=
  tamagawaNumberAt_of_I1_abs curve37b3 (N := 37) (by norm_num)
    (by rw [Δ_curve37b3]; norm_num) ⟨1, 28, 0, 18⟩ isTateTerminal_curve37b3

/-- **`c₃₇(37b1) = 3`**: split multiplicative reduction of type `I₃` at `place 37`. -/
theorem tamagawaNumberAt_37_E37bQ :
    E37bQ.tamagawaNumberAt (place ⟨37, by norm_num⟩) = 3 :=
  tamagawaNumberAt_of_split_Ik_abs curve37b1 (N := 37) (k := 3) (by norm_num) (by norm_num)
    (by rw [Δ_curve37b1]; norm_num) C37b isTateTerminal_curve37b1 hasTateTangentRoot_curve37b1

/-- **`Sel_φ̂(37b1) = ⊥` and `#Sel_φ(37b3) ≤ 3`** for Vélu's 3-isogeny `isogeny37b3 : 37b3 → 37b1`,
via `IsogenyBSD.selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny` with
`p = 3`, `N = 37`, and `3¹² ≡ 10 ≢ 1 (mod 37)`. -/
theorem selmerGroup_37b3_bounds
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    isogeny37b3.dual.selmerGroup τ = ⊥ ∧ Nat.card (isogeny37b3.selmerGroup τ) ≤ 3 :=
  selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny
    Nat.prime_three (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide : (3 : ZMod 37) ^ ((37 - 1) / 3) ≠ 1)
    curve37b3 curve37b1 (k₁ := 1) (k₂ := 3) (by norm_num) (by norm_num)
    (by rw [Δ_curve37b3]; norm_num) (by rw [Δ_curve37b1]; norm_num)
    isogeny37b3 degree_isogeny37b3 pullbackDifferential_isogeny37b3
    P37b3₀ P37b3₀_ne_zero pointMap_isogeny37b3_P37b3₀
    tamagawaNumberAt_37_E37b3Q tamagawaNumberAt_37_E37bQ τ

/-- **`#Sel₃(37b1) ≤ 3`**. -/
theorem card_selmerGroup_three_E37bQ_le :
    Nat.card (E37bQ.selmerGroup τ₀ 3) ≤ 3 := by
  have key : ∀ ψ : Isogeny W37b3 W37b1, ψ = isogeny37b3 →
      Nat.card (ψ.selmerGroup τ₀) = Nat.card (isogeny37b3.selmerGroup τ₀) := by
    rintro _ rfl; rfl
  have : Finite (isogeny37b3.dual.selmerGroup τ₀) := isogeny37b3.dual.finite_selmerGroup_place τ₀
  have : Finite (isogeny37b3.dual.dual.selmerGroup τ₀) :=
    isogeny37b3.dual.dual.finite_selmerGroup_place τ₀
  have h := card_selmerGroup_degree_le isogeny37b3.dual τ₀
  rw [Isogeny.degree_dual, degree_isogeny37b3, key _ (Isogeny.dual_dual isogeny37b3)] at h
  obtain ⟨hbot, hle⟩ := selmerGroup_37b3_bounds τ₀
  rw [hbot, AddSubgroup.card_bot, one_mul] at h
  exact h.trans hle

/-- **`#37b1(ℚ) = 3`**: rank 0 (`finrank_point_E37bQ`) and torsion order 3 (`card_torsion_E37bQ`). -/
theorem card_point_E37bQ : Nat.card W37b1.Point = 3 := by
  rw [card_point_eq_card_torsion_of_finrank_eq_zero E37bQ finrank_point_E37bQ]
  exact card_torsion_E37bQ

/-- **`#Sel₃(37b1) = 3 · #Ш(37b1)[3]`**. -/
theorem card_selmerGroup_three_E37bQ :
    Nat.card (E37bQ.selmerGroup τ₀ 3) =
      3 * Nat.card (AddSubgroup.torsionBy E37bQ.sha 3) := by
  classical
  have hm : IsUnit ((3 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  rw [card_selmerGroup_eq_card_mul_card_torsionBy E37bQ τ₀ hm]
  congr 1
  have : Finite W37b1.Point :=
    Nat.finite_of_card_ne_zero (by rw [card_point_E37bQ]; norm_num)
  have hrange : (nsmulAddMonoidHom (α := W37b1.Point) 3).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨P, rfl⟩
    have h3 : Nat.card W37b1.Point • P = 0 := card_nsmul_eq_zero'
    rw [card_point_E37bQ] at h3
    exact h3
  rw [← AddSubgroup.index, hrange, AddSubgroup.index_bot]
  exact card_point_E37bQ

/-- **`Ш(37b1)[3] = ⊥`**, proved unconditionally via Vélu's 3-isogeny descent `37b3 → 37b1`. -/
theorem sha_torsionBy_three_E37bQ : AddSubgroup.torsionBy E37bQ.sha 3 = ⊥ := by
  have h3 := card_selmerGroup_three_E37bQ
  have hle := card_selmerGroup_three_E37bQ_le
  have : Finite (AddSubgroup.torsionBy E37bQ.sha 3) := E37bQ.finite_torsionBy_sha 3
  have hpos : 0 < Nat.card (AddSubgroup.torsionBy E37bQ.sha 3) := Nat.card_pos
  rw [← AddSubgroup.card_eq_one]
  omega

end TauTrack.HeegnerDenom
