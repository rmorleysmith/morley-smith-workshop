/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.QuaternaryEleven

/-!
# A level-eleven test for genus characters

Take −15 = (−3)·5. Compare the two reduced classes used in
`BochererBridge.bochererSum37a_neg15_genus`. The same signed functional
gives ten times the cusp coefficient in Gross’s genus-one diagonal sum and
annihilates every linear combination of the three level-eleven lattices
whose genus-one boundary vanishes.
-/

open Complex Filter Topology Matrix ModularForm
open UpperHalfPlane hiding I
open scoped Real BigOperators Classical
open TauTrack.Siegel TauTrack.GrossZagier.YoshidaGenusTwo
open TauTrack.GrossZagier TauTrack.GrossZagier.BochererBridge

noncomputable section

namespace TauTrack.Corners.InertTwists

def reweightEleven (w : Fin 3 → ℚ) : QuaternarySum (Fin 3) :=
  {levelElevenSum with weight := w}

/-- The constant term and first shell already determine the weights up to scale. -/
theorem reweightEleven_rigid (w : Fin 3 → ℚ)
    (hc : ∀ T : Matrix (Fin 1) (Fin 1) ℤ, (reweightEleven w).coeff T = 0) :
    ∀ i, w i = (4 * w 0) * levelElevenSum.weight i := by
  have h : (w 0 : ℂ) • gram1.thetaForm + (w 1 : ℂ) • gram2.thetaForm +
      (w 2 : ℂ) • gram12.thetaForm = 0 := by
    ext τ
    have ht := (reweightEleven w).vanish_iff.mpr hc (DegreeOne.toSiegel τ)
    rw [DegreeOne.toSiegel_val, QuaternarySum.theta, Fin.sum_univ_three] at ht
    change (w 0 : ℂ) * siegelTheta quatLattice11_1 (DegreeOne.m1 (τ : ℂ)) +
      (w 1 : ℂ) * siegelTheta quatLattice11_2 (DegreeOne.m1 (τ : ℂ)) +
      (w 2 : ℂ) * siegelTheta quatLattice11_12 (DegreeOne.m1 (τ : ℂ)) = 0 at ht
    rw [siegelTheta_quatLattice11_1_m1, siegelTheta_quatLattice11_2_m1,
      siegelTheta_quatLattice11_12_m1] at ht
    simpa using ht
  have h₀ := congrArg (TauTrack.GrossZagier.coeff11 0) h
  have h₁ := congrArg (TauTrack.GrossZagier.coeff11 1) h
  simp only [map_add, map_smul, coeff11_thetaForm, smul_eq_mul, map_zero] at h₀ h₁
  rw [shells_gram1 0 (by decide), shells_gram2 0 (by decide), shells_gram12 0 (by decide)] at h₀
  rw [shells_gram1 1 (by decide), shells_gram2 1 (by decide), shells_gram12 1 (by decide)] at h₁
  norm_num [shells1, shells2, shells12, List.getD] at h₀ h₁
  intro i
  apply (Rat.cast_injective (α := ℂ))
  fin_cases i <;> norm_num [levelElevenSum]
  · ring
  · linear_combination h₁ / 6
  · linear_combination h₀ - h₁ / 6

theorem reweightEleven_pair (w : Fin 3 → ℚ) (T : Matrix (Fin 2) (Fin 2) ℤ) :
    (reweightEleven w).coeff T =
      w 0 * quatRep2 gram1.G T + w 1 * quatRep2 gram2.G T + w 2 * quatRep2 gram12.G T := by
  rw [QuaternarySum.coeff, Fin.sum_univ_three]
  simp only [repNumber_evenQuaternaryLattice, quatRep2_eq_card_subtype]
  rfl

set_option maxHeartbeats 1200000 in
theorem reweightEleven_neg15 (w : Fin 3 → ℚ) :
    (reweightEleven w).coeff !![2, 1; 1, 8] = 16 * w 0 + 36 * w 1 ∧
    (reweightEleven w).coeff !![4, 1; 1, 4] = 24 * w 2 := by
  rw [reweightEleven_pair, reweightEleven_pair]
  constructor
  · have h1 : quatRep2 gram1.G !![2, 1; 1, 8] = 16 := by
      rw [quatRep2_eq_boxCount gram1.symm (by decide) gram1.mul gram1.pos !![2, 1; 1, 8]
        1 1 0 0 2 2 1 1
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      decide +kernel
    have h2 : quatRep2 gram2.G !![2, 1; 1, 8] = 36 := by
      rw [quatRep2_eq_boxCount gram2.symm (by decide) gram2.mul gram2.pos !![2, 1; 1, 8]
        1 1 0 0 2 2 1 1
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      decide +kernel
    have h12 : quatRep2 gram12.G !![2, 1; 1, 8] = 0 :=
      quatRep2_eq_zero_of_shell_empty shell_two_gram12_empty rfl
    norm_num [h1, h2, h12]
    ring
  · have h1 : quatRep2 gram1.G !![4, 1; 1, 4] = 0 := by
      rw [quatRep2_eq_boxCount gram1.symm (by decide) gram1.mul gram1.pos !![4, 1; 1, 4]
        1 1 0 0 1 1 0 0
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      decide
    have h2 : quatRep2 gram2.G !![4, 1; 1, 4] = 0 := by
      rw [quatRep2_eq_boxCount gram2.symm (by decide) gram2.mul gram2.pos !![4, 1; 1, 4]
        1 1 0 0 1 1 0 0
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      decide
    have h12 : quatRep2 gram12.G !![4, 1; 1, 4] = 24 := by
      rw [quatRep2_eq_boxCount gram12.symm (by decide) gram12.mul gram12.pos !![4, 1; 1, 4]
        1 1 1 1 1 1 1 1
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      decide +kernel
    norm_num [h1, h2, h12]
    ring

theorem levelEleven_neg15 :
    levelElevenSum.coeff !![2, 1; 1, 8] = -2 ∧
    levelElevenSum.coeff !![4, 1; 1, 4] = -2 := by
  have h := reweightEleven_neg15 levelElevenSum.weight
  change levelElevenSum.coeff _ = _ ∧ levelElevenSum.coeff _ = _ at h
  rw [h.1, h.2]
  norm_num [levelElevenSum]

/-- On the tensor of two weight vectors the signed period has rank one. -/
theorem reweightEleven_genus_product (x y u v : ℚ) :
    let S := reweightEleven ![x*u, y*v, x*v+y*u]
    S.coeff !![2, 1; 1, 8] / 2 - S.coeff !![4, 1; 1, 4] / 2 =
      2 * (2*x - 3*y) * (2*u - 3*v) := by
  dsimp only
  rw [(reweightEleven_neg15 _).1, (reweightEleven_neg15 _).2]
  simp
  ring

theorem reweightEleven_genus_diagonal :
    let S := reweightEleven ![1, 1, -2]
    S.coeff !![2, 1; 1, 8] / 2 - S.coeff !![4, 1; 1, 4] / 2 = 50 := by
  have h := reweightEleven_genus_product 1 (-1) 1 (-1)
  norm_num at h
  exact h


theorem reweightEleven_coeff (w : Fin 3 → ℚ)
    (hc : ∀ T : Matrix (Fin 1) (Fin 1) ℤ, (reweightEleven w).coeff T = 0)
    {n : Type} [Fintype n] [DecidableEq n] (T : Matrix n n ℤ) :
    (reweightEleven w).coeff T = 4 * w 0 * levelElevenSum.coeff T := by
  rw [QuaternarySum.coeff, QuaternarySum.coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← reweightEleven_rigid w hc i]
  rfl

theorem reweightEleven_genus_neg15 (w : Fin 3 → ℚ)
    (hc : ∀ T : Matrix (Fin 1) (Fin 1) ℤ, (reweightEleven w).coeff T = 0) :
    (reweightEleven w).coeff !![2, 1; 1, 8] / 2 -
      (reweightEleven w).coeff !![4, 1; 1, 4] / 2 = 0 := by
  rw [reweightEleven_coeff w hc, reweightEleven_coeff w hc, levelEleven_neg15.1,
    levelEleven_neg15.2, sub_self]

/-- The diagonal signed period reads off precisely ten times the cusp
coefficient of Gross's genus-one theta series in the same coordinates. -/
theorem grossTheta11_eq_genus_neg15 (x y : ℚ) :
    let S := reweightEleven ![x*x, y*y, x*y+y*x]
    let P := S.coeff !![2, 1; 1, 8] / 2 - S.coeff !![4, 1; 1, 4] / 2
    grossTheta11 x y = ((6 / 5 * (x+y)^2 : ℚ) : ℂ) • eis11 +
      ((P / 10 : ℚ) : ℂ) • form11 := by
  have hp := reweightEleven_genus_product x y x y
  dsimp only at hp ⊢
  rw [hp, grossTheta11_eq]
  congr 3
  ring

end TauTrack.Corners.InertTwists
