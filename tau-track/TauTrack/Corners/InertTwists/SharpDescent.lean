/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.CongruentDescent.ShaDescent
public import TauTrack.IsogenyBSD.Transfer
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import all TauTrack.S69.DualOrbits

/-!
# Sharp descent with both rational kernels

For a rational 2-isogeny the two point kernels have size two. Apply Tau Ceti's
kernel/cokernel formula to the composite [2] and cancel the rational 2-torsion.
The result uses 4 even when the source has only two rational 2-torsion points.
The Kummer bounds and exact descent argument follow CongruentDescent/ShaDescent.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain Module
open TauCeti TauCeti.Isogeny TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.IsogenyBSD TauTrack.CongruentDescent

namespace TauTrack.Corners.InertTwists

/-- The order of the two Kummer images together measures the rank exactly. -/
theorem index_pair {E F : WeierstrassCurve ℚ} [E.IsElliptic] [F.IsElliptic]
    (φ : Isogeny E.toAffine F.toAffine) (hφ : φ.degree = 2) :
    (Hom.ofIsogeny φ.dual).pointMapHom.range.index *
      (Hom.ofIsogeny φ).pointMapHom.range.index = 2 ^ finrank ℤ E.toAffine.Point * 4 := by
  have := Affine.fg_point_of_numberField (W := E.toAffine)
  have hc := (Hom.ofIsogeny φ).index_range_nsmul_mul_card_ker_mul_card_ker_dual
  have hφ' : φ.dual.degree = 2 := by rw [Isogeny.degree_dual, hφ]
  have hu : IsUnit ((2 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  rw [Hom.dual_ofIsogeny, Hom.degree_ofIsogeny, hφ, AddSubgroup.index_range_nsmul_of_fg,
    natCard_ker_eq_two_of_degree_eq_two hu φ hφ,
    natCard_ker_eq_two_of_degree_eq_two hu φ.dual hφ'] at hc
  have hp : 0 < Nat.card (nsmulAddMonoidHom (α := E.toAffine.Point) 2).ker := by
    have h0 : (Hom.ofIsogeny φ).dual.comp (Hom.ofIsogeny φ) ≠ 0 := by
      rw [Hom.dual_comp_self, ← Hom.one_def, nsmul_one]
      exact Nat.cast_ne_zero.mpr (by rw [Hom.degree_ofIsogeny, hφ]; decide)
    have hf := ((Hom.ofIsogeny φ).dual.comp (Hom.ofIsogeny φ)).finite_ker_pointMapHom h0
    rw [Hom.comp_pointMapHom, Hom.dual_pointMapHom_comp_pointMapHom, Hom.degree_ofIsogeny, hφ] at hf
    exact Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [← hc]
  ring

/-- The two arithmetic conclusions on a single curve. -/
def CleanTwo (W : WeierstrassCurve ℚ) [W.IsElliptic] : Prop :=
  finrank ℤ W.toAffine.Point = 0 ∧ AddSubgroup.torsionBy W.sha 2 = ⊥

theorem sharp_descent (a b : ℤ) (hb : b ≠ 0)
    (hd : a ^ 2 - 4 * b ≠ 0) (hnsq : ¬ IsSquare (b : ℚ)) (S₁ S₂ : Finset ℤ)
    (hS₁ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b →
      (∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S₁)
    (hS₂ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ a ^ 2 - 4 * b →
      (∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + ((-2 * a : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            (((a ^ 2 - 4 * b : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S₂)
    (hcard : S₁.card * S₂.card ≤ 4) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    CleanTwo (twoTorsionCurveQ a b) ∧ CleanTwo (twoIsogenyTarget a b) := by
  let τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion :=
    fun _ ↦ IsSepClosed.lift
  have := isElliptic_twoTorsionCurveQ hb hd
  have := isElliptic_twoIsogenyTarget hb hd
  set φ := twoIsogeny a b hb hd
  have hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hb
  have hdegφ : φ.degree = 2 := degree_twoIsogeny a b hb hd
  have hdegφ' : φ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdegφ]
  have _ : Algebra.IsSeparable φ.dual.fieldPullback.fieldRange
      (twoIsogenyTarget a b).toAffine.FunctionField :=
    (φ.dual.isSeparable_dual_and_self_iff.mpr (by rw [hdegφ']; norm_num)).2
  have _ : Algebra.IsSeparable φ.dual.dual.fieldPullback.fieldRange
      (twoTorsionCurveQ a b).toAffine.FunctionField :=
    (φ.dual.dual.isSeparable_dual_and_self_iff.mpr (by
      rw [Isogeny.degree_dual, hdegφ']; norm_num)).2
  obtain ⟨h₁pos, h₁le⟩ := natCard_range_kummerMap_dual_le hb hd hdegφ
    (pointMap_twoIsogeny_T0 a b hb hd) S₁ hS₁
  obtain ⟨h₂pos, h₂le⟩ := natCard_range_kummerMap_dual_le (a := -2 * a) (b := a ^ 2 - 4 * b)
    (W := twoTorsionCurveQ a b) hd hd' hdegφ'
    (pointMap_dual_twoIsogeny_T0 a b hb hd hnsq) S₂ hS₂
  have hi₁ : (Hom.ofIsogeny φ.dual).pointMapHom.range.index =
      Nat.card φ.dual.kummerMap.range := (Isogeny.natCard_range_kummerMap φ.dual).symm
  have hi₂ : (Hom.ofIsogeny φ.dual.dual).pointMapHom.range.index =
      Nat.card φ.dual.dual.kummerMap.range := (Isogeny.natCard_range_kummerMap φ.dual.dual).symm
  have hk : Nat.card φ.dual.kummerMap.range * Nat.card φ.dual.dual.kummerMap.range =
      2 ^ finrank ℤ (twoTorsionCurveQ a b).toAffine.Point * 4 := by
    rw [← hi₁, ← hi₂, Isogeny.dual_dual]
    exact index_pair φ hdegφ
  have hr : finrank ℤ (twoTorsionCurveQ a b).toAffine.Point = 0 := by
    have hl := (Nat.mul_le_mul h₁le h₂le).trans hcard
    rw [hk] at hl
    by_contra hn
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.one_le_iff_ne_zero.mpr hn)
    omega
  have hprod : S₁.card * S₂.card ≤
      Nat.card φ.dual.kummerMap.range * Nat.card φ.dual.dual.kummerMap.range := by
    rw [hk, hr, pow_zero, one_mul]
    exact hcard
  have e₁ : S₁.card ≤ Nat.card φ.dual.kummerMap.range :=
    Nat.le_of_mul_le_mul_right (hprod.trans (Nat.mul_le_mul_left _ h₂le))
      (h₂pos.trans_le h₂le)
  have e₂ : S₂.card ≤ Nat.card φ.dual.dual.kummerMap.range :=
    Nat.le_of_mul_le_mul_left (hprod.trans (Nat.mul_le_mul_right _ h₁le))
      (h₁pos.trans_le h₁le)
  have hbot₁ := shafarevichTateGroupKer_dual_eq_bot hb hd hdegφ (pointMap_twoIsogeny_T0 a b hb hd) τ
    S₁ hS₁ (by rw [hi₁]; exact e₁)
  have hbot₂ := shafarevichTateGroupKer_dual_eq_bot (a := -2 * a) (b := a ^ 2 - 4 * b)
    (W := twoTorsionCurveQ a b) hd hd' hdegφ' (pointMap_dual_twoIsogeny_T0 a b hb hd hnsq) τ
    S₂ hS₂ (by rw [hi₂]; exact e₂)
  refine ⟨⟨hr, ?_⟩, ⟨(finrank_point_eq_of_isogeny φ).symm.trans hr, ?_⟩⟩
  · rw [Isogeny.dual_dual] at hbot₂
    rw [AddSubgroup.eq_bot_iff_forall]
    intro c hc
    let c' : (twoTorsionCurveQ a b).shafarevichTateGroup τ :=
      ⟨c.1, ((twoTorsionCurveQ a b).sha_eq_shafarevichTateGroup τ) ▸ c.2⟩
    have key := eq_zero_of_two_nsmul_of_shafarevichTateGroupKer φ hdegφ τ hbot₂ hbot₁ c'
      (Subtype.ext (congrArg Subtype.val hc))
    exact Subtype.ext (congrArg Subtype.val key)
  · rw [AddSubgroup.eq_bot_iff_forall]
    intro c hc
    let c' : (twoIsogenyTarget a b).shafarevichTateGroup τ :=
      ⟨c.1, ((twoIsogenyTarget a b).sha_eq_shafarevichTateGroup τ) ▸ c.2⟩
    have key := eq_zero_of_two_nsmul_of_shafarevichTateGroupKer φ.dual hdegφ' τ hbot₁ hbot₂ c'
      (Subtype.ext (congrArg Subtype.val hc))
    exact Subtype.ext (congrArg Subtype.val key)

end TauTrack.Corners.InertTwists
