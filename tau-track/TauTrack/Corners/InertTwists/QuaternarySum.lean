/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GrossZagier.AllGeneraUnification

/-!
# Rational combinations of quaternary lattices in every genus

Generalize the level-specific calculations of GrossZagier.YoshidaGenusTwo.
A nonzero Fourier coefficient detects a nonzero lift. The pinch limit then
propagates nonvanishing upwards one genus at a time. In genus one we can
prove vanishing directly by cancellation of representation numbers.
-/

@[expose] public section

open Complex Filter Topology Matrix ModularForm
open UpperHalfPlane hiding I
open scoped Real BigOperators Classical
open TauTrack.Siegel TauTrack.GrossZagier.YoshidaGenusTwo

noncomputable section

namespace TauTrack.Corners.InertTwists

structure QuaternarySum (ι : Type) where
  gram : ι → Matrix (Fin 4) (Fin 4) ℤ
  [positive : ∀ i, PosDefEvenQuaternary (gram i)]
  weight : ι → ℚ

attribute [instance] QuaternarySum.positive

namespace QuaternarySum

variable {ι : Type} [Fintype ι] (S : QuaternarySum ι)
    {n : Type} [Fintype n] [DecidableEq n]

def theta (Z : Matrix n n ℂ) : ℂ :=
  ∑ i, (S.weight i : ℂ) * siegelTheta (evenQuaternaryLattice (S.gram i)) Z

def coeff (T : Matrix n n ℤ) : ℚ :=
  ∑ i, S.weight i * (repNumber (evenQuaternaryLattice (S.gram i)) (T.map (Int.cast : ℤ → ℝ)) : ℚ)

theorem expansion {Z : Matrix n n ℂ} (hZ : (Z.map Complex.im).PosDef) :
    HasSum (fun T : Matrix n n ℤ ↦ (S.coeff T : ℂ) * cexp (π * I * fpair T Z))
      (S.theta Z) := by
  have h (i : ι) := hasSum_siegelTheta_evenQuaternaryLattice (S.gram i) hZ
  simp_rw [← repNumber_evenQuaternaryLattice] at h
  refine (hasSum_sum (s := Finset.univ) fun i _ ↦ (h i).mul_left (S.weight i : ℂ)).congr_fun
    fun T ↦ ?_
  simp [coeff, Finset.sum_mul, mul_assoc]

theorem lower (Z : SiegelUpperHalfSpace n) :
    Tendsto (fun t : ℝ ↦ S.theta (pinch Z t).1) atTop (𝓝 (S.theta Z.1)) := by
  exact tendsto_finsetSum _ fun i _ ↦
    (tendsto_siegelTheta_pinch (evenQuaternaryLattice (S.gram i)) Z).const_mul (S.weight i : ℂ)

theorem reindex {m : Type} [Fintype m] [DecidableEq m] (e : m ≃ n) (Z : Matrix n n ℂ) :
    S.theta (Z.submatrix e e) = S.theta Z := by
  simp only [theta, siegelTheta_submatrix_equiv]

theorem vanish_iff :
    (∀ Z : SiegelUpperHalfSpace n, S.theta Z.1 = 0) ↔ ∀ T : Matrix n n ℤ, S.coeff T = 0 := by
  constructor
  · intro h T
    have hb : ∀ M : Matrix n n ℤ, ¬ M.IsSymm → (S.coeff M : ℂ) = 0 := by
      intro M hm
      simp [coeff, repNumber_eq_zero_of_not_isSymm hm]
    have hs := summable_norm_iff.mpr (S.expansion (isSiegel_basePoint (n := n)).2).summable
    have hh := eq_zero_of_hasSum_fpair_zero hb hs (fun x ↦ by
      have hw := isSiegel_add_cx (isSiegel_basePoint (n := n)) (symOf_isSymm x)
      have hsum := S.expansion hw.2
      rwa [h ⟨_, hw⟩] at hsum) T
    exact_mod_cast hh
  · intro h Z
    have ht := S.expansion Z.2.2
    simp only [h, Rat.cast_zero, zero_mul] at ht
    exact ht.unique hasSum_zero

theorem survives (Z : SiegelUpperHalfSpace n) (hz : S.theta Z.1 ≠ 0) :
    ∃ Y : SiegelUpperHalfSpace (n ⊕ Fin 1), S.theta Y.1 ≠ 0 := by
  by_contra! h
  have hl := S.lower Z
  simp only [h] at hl
  exact hz (tendsto_nhds_unique hl tendsto_const_nhds)

theorem all_higher {r : ℕ} {T : Matrix (Fin r) (Fin r) ℤ} (ht : S.coeff T ≠ 0)
    (g : ℕ) (hg : r ≤ g) : ∃ Z : SiegelUpperHalfSpace (Fin g), S.theta Z.1 ≠ 0 := by
  induction g, hg using Nat.le_induction with
  | base =>
    by_contra! h
    exact ht ((S.vanish_iff.mp h) T)
  | succ g _ ih =>
    obtain ⟨Z,hz⟩ := ih
    obtain ⟨Y,hy⟩ := S.survives Z hz
    let e := (finSumFinEquiv (m := g) (n := 1)).symm
    exact ⟨⟨_, isSiegel_submatrix_equiv e Y.2⟩, by rw [S.reindex e]; exact hy⟩

end QuaternarySum

end TauTrack.Corners.InertTwists
