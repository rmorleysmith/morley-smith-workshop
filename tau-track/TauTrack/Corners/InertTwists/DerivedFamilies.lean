/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedRow
import TauTrack.Corners.InertTwists.Precision
import TauTrack.Corners.Embeddings.LevelsTrace

/-!
# Degree and eigenvalue inputs at every auxiliary prime for all four models
-/

open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived

open GrossIntegral TauTrack.Corners.Trace
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

theorem degree_prime {N l : ℕ} (hl : l.Prime) (hn : ¬ N ∣ l) :
    (sigmaN N l : ℚ) = ((l+1 : ℕ) : ℚ) := by
  have he := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hl
  simp [Finset.sum_range_succ] at he
  simp [sigmaN,hn,he,add_comm]

open TauTrack.TernarySplit.Q17 TauTrack.MassFormula.Level17 in
theorem eigen17 {l : ℕ} (hl : l.Prime) (hn : ¬ 17 ∣ l) :
    Eigen classList17 psi17_0 l (E17Q.LFunction l) := by
  have eq : brandtMatrix classList17 l = brandt17 l := by
    ext i j
    simp only [brandtMatrix,brandt17,classList17,qglueAll17_L]
  have hv : (fun j => (weighted classList17 psi17_0 j : ℚ)) = phi17_0 := by
    funext j; rw [weighted,Int.cast_mul,Int.cast_natCast]; rfl
  constructor
  · intro i; rw [eq,brandt17_row_sum hl.ne_zero,degree_prime hl hn]
  · rw [eq,hv,brandt17_mulVec_LFunction17_0]

open TauTrack.TernarySplit.Q73 TauTrack.MassFormula.Level73 in
theorem eigen73 {l : ℕ} (hl : l.Prime) (hn : ¬ 73 ∣ l) :
    Eigen classList73 psi73_0 l (E73Q.LFunction l) := by
  have eq : brandtMatrix classList73 l = brandt73 l := by
    ext i j
    simp only [brandtMatrix,brandt73,classList73,qglueAll73_L]
  have hv : (fun j => (weighted classList73 psi73_0 j : ℚ)) = phi73_0 := by
    funext j; rw [weighted,Int.cast_mul,Int.cast_natCast]; rfl
  constructor
  · intro i; rw [eq,brandt73_row_sum hl.ne_zero,degree_prime hl hn]
  · rw [eq,hv,brandt73_mulVec_LFunction73_0]

open TauTrack.TernarySplit.Q89 TauTrack.MassFormula.Level89 in
theorem eigen89 {l : ℕ} (hl : l.Prime) (hn : ¬ 89 ∣ l) :
    Eigen classList89 psi89_0 l (E89Q.LFunction l) := by
  have eq : brandtMatrix classList89 l = brandt89 l := by
    ext i j
    simp only [brandtMatrix,brandt89,classList89,qglueAll89_L]
  have hv : (fun j => (weighted classList89 psi89_0 j : ℚ)) = phi89_0 := by
    funext j; rw [weighted,Int.cast_mul,Int.cast_natCast]; rfl
  constructor
  · intro i; rw [eq,brandt89_row_sum hl.ne_zero,degree_prime hl hn]
  · have ha : lam89_0 l = (E89Q.LFunction l : ℤ) := by
      have hh := (TauTrack.GrossPrime.Q89.coeff89_rat l).symm.trans (modularity_E89Q l).symm
      exact_mod_cast hh
    rw [eq,hv,brandt89_mulVec_phi89_0,ha]

open TauTrack.TernarySplit.Q113 TauTrack.MassFormula.Level113 in
theorem eigen113 {l : ℕ} (hl : l.Prime) (hn : ¬ 113 ∣ l) :
    Eigen classList113 psi113_0 l (E113Q.LFunction l) := by
  have eq : brandtMatrix classList113 l = brandt113 l := by
    ext i j
    simp only [brandtMatrix,brandt113,classList113,qglueAll113_L]
  have hv : (fun j => (weighted classList113 psi113_0 j : ℚ)) = phi113_0 := by
    funext j; rw [weighted,Int.cast_mul,Int.cast_natCast]; rfl
  constructor
  · intro i; rw [eq,brandt113_row_sum hl.ne_zero,degree_prime hl hn]
  · have ha : lam113_0 l = (E113Q.LFunction l : ℤ) := by
      have hh := (TauTrack.GrossPrime.Q113.coeff113_rat l).symm.trans (modularity_E113Q l).symm
      exact_mod_cast hh
    rw [eq,hv,brandt113_mulVec_phi113_0,ha]

end TauTrack.Corners.InertTwists.Derived
