/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GenusOneBSD.ShaThree19Selmer
public import TauTrack.Szpiro.ShaFive11
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Comparison
import all Mathlib.Algebra.Group.Units.Defs
import all Mathlib.Algebra.Module.Torsion.Basic
import all Mathlib.SetTheory.Cardinal.Finite
import Aesop.Search.Queue
import TauCeti.Algebra.Group.Even
import TauCeti.Algebra.Ring.Divisibility
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.LinearAlgebra.Unimodular
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic

/-!
# Vanishing of `Ш(19a1)[3]`

This module combines the local and global 3-isogeny Selmer computations for Vélu's 3-isogeny
`φ : 19a3 → 19a1` (`isogeny19`) with TauCeti's Greenberg–Wiles comparison inequality
(`relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le`) and descent exact sequences
(`Szpiro.ShaFive`) to prove **`Ш(19a1)[3] = 0`**:

* `ShaThree19.natCard_selmerGroup_isogeny19_le`: `#Sel_φ(19a3) ≤ 3`, from
  `9 · #Sel_φ ≤ 3 · 9 = 27`.
* `ShaThree19.card_selmerGroup_mul_le`: `#Sel_φ̂(19a1) · #Sel_φ(19a3) ≤ 3`.
* `card_point_E19Q`: `#19a1(ℚ) = 3` (from `finrank_point_E19Q = 0` and `card_torsion_E19Q = 3`).
* `card_selmerGroup_three_E19Q`: `#Sel₃(19a1) = 3 · #Ш(19a1)[3]`.
* **`sha_torsionBy_three_E19Q`**: **`AddSubgroup.torsionBy Level19.E19Q.sha 3 = ⊥`**.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open TauCeti TauCeti.ContCohomology TauCeti.Isogeny TauCeti.GlobalNumberFields
open TauTrack.BSDLadder TauTrack.Szpiro.Places TauTrack.Szpiro.LocalCondition
open TauTrack.Szpiro.ShaFive
open scoped NumberField

namespace TauTrack.GenusOneBSD

namespace ShaThree19

attribute [-instance] DivisionRing.toRatAlgebra

variable (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`#Sel_φ(19a3) ≤ 3`** for Vélu's `φ : 19a3 → 19a1`. -/
theorem natCard_selmerGroup_isogeny19_le : Nat.card (isogeny19.selmerGroup τ) ≤ 3 := by
  classical
  have h := relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le isogeny19.dual τ
    ({Sum.inl placeThree, Sum.inl placeNineteen} : Finset (Place ℚ))
  have hS : (({Sum.inl placeThree, Sum.inl placeNineteen} : Finset (Place ℚ)) :
      Set (Place ℚ)) = Sum.inl '' S319 := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  have hne : (Sum.inl placeThree : Place ℚ) ≠ Sum.inl placeNineteen :=
    fun h ↦ placeThree_ne_placeNineteen (Sum.inl_injective h)
  rw [Finset.prod_pair hne, hS] at h
  rw [Isogeny.dual_dual, selmerGroup_dual_isogeny19_eq_bot, AddSubgroup.relIndex_bot_left] at h
  have hs : ((isogeny19.selmerStructure τ).strictAt (Sum.inl '' S319)).selmerGroup = ⊥ :=
    strictSelmer_eq_bot τ
  rw [hs, AddSubgroup.relIndex_bot_left] at h
  have h9 : Nat.card (relaxedSelmerDual τ) = 9 := natCard_relaxedSelmerDual τ
  rw [h9] at h
  have h3 : (isogeny19.dual.baseChange (Place.Completion
      (Sum.inl placeThree : Place ℚ))).localKummerCondition.index ≤ 3 :=
    index_localKummerCondition_dual_isogeny19_placeThree_le
  have h19 : (isogeny19.dual.baseChange (Place.Completion
      (Sum.inl placeNineteen : Place ℚ))).localKummerCondition.index ≤ 9 :=
    index_localKummerCondition_dual_isogeny19_placeNineteen_le
  have hle : 9 * Nat.card (isogeny19.selmerGroup τ) ≤ 9 * 3 :=
    calc 9 * Nat.card (isogeny19.selmerGroup τ) ≤ _ := h
      _ ≤ 3 * 9 := Nat.mul_le_mul h3 h19
      _ = 9 * 3 := by norm_num
  omega

/-- **`#Sel_φ̂(19a1) · #Sel_φ(19a3) ≤ 3`.** -/
theorem card_selmerGroup_mul_le :
    Nat.card (isogeny19.dual.selmerGroup τ) * Nat.card (isogeny19.selmerGroup τ) ≤ 3 := by
  have h1 : Nat.card (isogeny19.dual.selmerGroup τ) = 1 := by
    rw [selmerGroup_dual_isogeny19_eq_bot]
    exact AddSubgroup.card_bot
  rw [h1, one_mul]
  exact natCard_selmerGroup_isogeny19_le τ

theorem degree_isogeny19_dual : isogeny19.dual.degree = 3 := by
  rw [Isogeny.degree_dual, degree_isogeny19]

/-- **`#Sel₃(19a1) ≤ #Sel_φ̂(19a1) · #Sel_φ(19a3)`** for Vélu's `φ : 19a3 → 19a1`. -/
theorem card_selmerGroup_three_E19Q_le :
    Nat.card (Level19.E19Q.selmerGroup τ₀ 3) ≤
      Nat.card (isogeny19.dual.selmerGroup τ₀) * Nat.card (isogeny19.selmerGroup τ₀) := by
  have key : ∀ ψ : Isogeny W19a3 W19a1, ψ = isogeny19 →
      Nat.card (ψ.selmerGroup τ₀) = Nat.card (isogeny19.selmerGroup τ₀) := by
    rintro _ rfl
    rfl
  have : Finite (isogeny19.dual.selmerGroup τ₀) := isogeny19.dual.finite_selmerGroup_place τ₀
  have : Finite (isogeny19.dual.dual.selmerGroup τ₀) :=
    isogeny19.dual.dual.finite_selmerGroup_place τ₀
  have h := card_selmerGroup_degree_le isogeny19.dual τ₀
  rw [degree_isogeny19_dual, key _ (Isogeny.dual_dual isogeny19)] at h
  exact h

end ShaThree19

/-! ### Headline theorems for `19a1` in `namespace TauTrack.GenusOneBSD` -/

/-- **`#19a1(ℚ) = 3`**: rank 0 (`finrank_point_E19Q`) and torsion order 3 (`card_torsion_E19Q`). -/
theorem card_point_E19Q : Nat.card Level19.E19Q.toAffine.Point = 3 := by
  have hfg : AddGroup.FG Level19.E19Q.toAffine.Point :=
    fg_point_of_numberField (W := Level19.E19Q.toAffine)
  have : Module.Finite ℤ Level19.E19Q.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  have htor : Module.IsTorsion ℤ Level19.E19Q.toAffine.Point :=
    Module.finrank_eq_zero_iff_isTorsion.mp finrank_point_E19Q
  have htop : AddCommGroup.torsion Level19.E19Q.toAffine.Point = ⊤ := by
    rw [eq_top_iff]
    intro P _
    obtain ⟨⟨n, hn⟩, hnp⟩ := @htor P
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have hnat : n.natAbs • P = 0 := by
      rcases Int.natAbs_eq n with h | h
      · have h' : (n.natAbs : ℤ) • P = 0 := by rwa [← h]
        rwa [natCast_zsmul] at h'
      · have h' : (-(n.natAbs : ℤ)) • P = 0 := by rwa [← h]
        rw [neg_zsmul, natCast_zsmul, neg_eq_zero] at h'
        exact h'
    exact (AddCommGroup.mem_torsion _).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n.natAbs, Int.natAbs_pos.mpr hn0, hnat⟩)
  rw [← Nat.card_congr AddSubgroup.topEquiv.toEquiv, ← htop]
  exact card_torsion_E19Q

/-- **`#Sel₃(19a1) = 3 · #Ш(19a1)[3]`**: `19a1(ℚ) ≅ ℤ/3`, so `E(ℚ)/3E(ℚ)` has order 3. -/
theorem card_selmerGroup_three_E19Q :
    Nat.card (Level19.E19Q.selmerGroup τ₀ 3) =
      3 * Nat.card (AddSubgroup.torsionBy Level19.E19Q.sha 3) := by
  classical
  have hm : IsUnit ((3 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  rw [card_selmerGroup_eq_card_mul_card_torsionBy Level19.E19Q τ₀ hm]
  congr 1
  have : Finite Level19.E19Q.toAffine.Point :=
    Nat.finite_of_card_ne_zero (by rw [card_point_E19Q]; norm_num)
  have hrange : (nsmulAddMonoidHom (α := Level19.E19Q.toAffine.Point) 3).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨P, rfl⟩
    have h3 : Nat.card Level19.E19Q.toAffine.Point • P = 0 := card_nsmul_eq_zero'
    rw [card_point_E19Q] at h3
    exact h3
  rw [← AddSubgroup.index, hrange, AddSubgroup.index_bot]
  exact card_point_E19Q

/-- **`Ш(19a1)[3] = 0`**: proved unconditionally via Vélu's 3-isogeny descent `19a3 → 19a1`. -/
theorem sha_torsionBy_three_E19Q : AddSubgroup.torsionBy Level19.E19Q.sha 3 = ⊥ := by
  have h3 := card_selmerGroup_three_E19Q
  have hle := ShaThree19.card_selmerGroup_three_E19Q_le.trans (ShaThree19.card_selmerGroup_mul_le τ₀)
  have : Finite (AddSubgroup.torsionBy Level19.E19Q.sha 3) := Level19.E19Q.finite_torsionBy_sha 3
  have hpos : 0 < Nat.card (AddSubgroup.torsionBy Level19.E19Q.sha 3) := Nat.card_pos
  rw [← AddSubgroup.card_eq_one]
  omega

end TauTrack.GenusOneBSD
