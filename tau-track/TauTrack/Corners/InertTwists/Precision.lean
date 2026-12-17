/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Trace.Torsion
import TauTrack.Corners.Trace.Equilibria
import TauTrack.Level89.Modularity89
import TauTrack.Level113.Modularity113
import TauTrack.GrossPrime.Q89Gross
import TauTrack.GrossPrime.Q113Gross

/-!
# Three ways to measure the Eisenstein congruence

The integral row identity transfers a constant residue on the Brandt vector to
every Hecke coefficient. One coefficient whose defect equals the torsion
order bounds the precision from above. Equivalently, every integral redistribution
of fixed mass changes the pairing by a multiple of that order.

The arithmetic inputs are the base-curve torsion computations and the integral
eigenlines in the workshop. See Mazur (1977) and Gross (1987).
-/

open Matrix WeierstrassCurve TauTrack.Corners.Trace
open TauTrack.TernarySplit TauTrack.TernarySplit.ThetaBrandt

namespace TauTrack.Corners.InertTwists

variable {ι : Type} [Fintype ι]

/-- Testing all degree-zero vectors is equivalent to testing differences of two vertices. -/
theorem degree_zero_iff (v : ι → ℤ) (i₀ : ι) (t : ℤ) :
    (∀ x : ι → ℤ, ∑ i, x i = 0 → t ∣ ∑ i, x i * v i) ↔
      ∃ c, ∀ i, t ∣ v i - c := by
  classical
  constructor
  · intro h
    refine ⟨v i₀, fun j ↦ ?_⟩
    have hx := h (fun i ↦ (if j = i then 1 else 0) - (if i₀ = i then 1 else 0))
      (by simp [Finset.sum_sub_distrib])
    simpa [sub_mul, Finset.sum_sub_distrib, ite_mul] using hx
  · rintro ⟨c, hc⟩ x hx
    have hd : t ∣ ∑ i, x i * (v i - c) := Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hc i) _
    simpa [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx] using hd

/-- The row sum and the eigenvalue agree modulo the primitive constant residue. -/
theorem row_transfer (r v : ι → ℤ) (i : ι) {T a σ : ℤ}
    (hc : IsCoprime T (v i)) (hv : ∀ j, T ∣ v j - v i) (hs : ∑ j, r j = σ)
    (he : ∑ j, r j * v j = a * v i) : T ∣ σ - a := by
  have hd : T ∣ ∑ j, r j * (v j - v i) :=
    Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hv j) _
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, he, hs, ← sub_mul] at hd
  exact dvd_sub_comm.mp (hc.dvd_of_dvd_mul_right hd)

/-- T is the greatest modulus on the vector, on degree-zero pairings, and on the full
positive-index coefficient sequence. The modulus is the rational torsion of W. -/
def Precision (W : WeierstrassCurve ℚ) (N : ℕ) (v : ι → ℤ) : Prop :=
  ∀ t : ℤ, let T := (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℤ)
           ((∃ c, ∀ i, t ∣ v i - c) ↔ t ∣ T) ∧
           ((∀ x : ι → ℤ, ∑ i, x i = 0 → t ∣ ∑ i, x i * v i) ↔ t ∣ T) ∧
           ((∀ m : ℕ, m ≠ 0 → t ∣ sigmaN N m - W.LFunction m) ↔ t ∣ T)

/-- Only the lower bound on the vector congruence is needed. A primitive pair
of coordinates and one sharp coefficient force both upper bounds. -/
theorem precision_of_row {W : WeierstrassCurve ℚ} {N : ℕ} {v : ι → ℤ}
    (i k : ι) (B : ℕ → Matrix ι ι ℤ) (ℓ : ℕ) (hl : ℓ ≠ 0)
    (hc : IsCoprime (v i) (v k))
    (hv : ∀ j, (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℤ) ∣ v j - v i)
    (hs : ∀ m : ℕ, m ≠ 0 → ∑ j, B m i j = sigmaN N m)
    (he : ∀ m : ℕ, m ≠ 0 → (B m).map (Int.cast : ℤ → ℚ) *ᵥ (fun j ↦ (v j : ℚ)) =
      ((W.LFunction m : ℤ) : ℚ) • (fun j ↦ (v j : ℚ)))
    (hw : sigmaN N ℓ - W.LFunction ℓ = (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℤ)) :
    Precision W N v := by
  intro t
  have transfer : (∃ c, ∀ j, t ∣ v j - c) →
      ∀ m : ℕ, m ≠ 0 → t ∣ sigmaN N m - W.LFunction m := by
    rintro ⟨c,h⟩ m hm
    have hd (j : ι) : t ∣ v j - v i := by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub (h j) (h i)
    have ht : IsCoprime t (v i) := by
      obtain ⟨x,y,hxy⟩ := hc
      obtain ⟨z,hz⟩ := hd k
      exact ⟨y*z, x+y, by linear_combination hxy - y * hz⟩
    apply row_transfer (B m i) v i ht hd (hs m hm)
    have hrow := congrFun (he m hm) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hrow
    exact_mod_cast hrow
  have sharp : (∀ m : ℕ, m ≠ 0 → t ∣ sigmaN N m - W.LFunction m) →
      t ∣ (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℤ) := by
    intro h
    rw [← hw]
    exact h ℓ hl
  have lift : t ∣ (Nat.card (AddCommGroup.torsion W.toAffine.Point) : ℤ) →
      ∃ c, ∀ j, t ∣ v j - c := fun h ↦ ⟨v i, fun j ↦ h.trans (hv j)⟩
  exact ⟨⟨sharp ∘ transfer, lift⟩, (degree_zero_iff v i t).trans ⟨sharp ∘ transfer, lift⟩,
    ⟨sharp, transfer ∘ lift⟩⟩

section At11
open TauTrack.TernarySplit.Q11 TauTrack.S48

theorem precision11 : Precision E11Q 11 psiE11 := by
  apply precision_of_row 0 1 brandtTheta11.B 2 (by decide)
  · exact ⟨-1, -1, by decide⟩
  · rw [show Nat.card (AddCommGroup.torsion E11Q.toAffine.Point) = 5 from card_torsion11]
    decide +kernel
  · intro m _
    rw [brandtTheta11.row_sum, brandtTheta11_deg]
  · intro m hm
    rw [brandtTheta11_B hm, show (fun j ↦ (psiE11 j : ℚ)) = phi11_0 from
      funext fun j ↦ (phi11_0_eq j).symm, brandt11_mulVec_phi11_0, lam11_0_LFunction]
  · have he := (lam11_0_LFunction 2).symm.trans (lam11_0_eq 2 (by decide))
    have ha : E11Q.LFunction 2 = lamList11_0.getD 2 0 := by exact_mod_cast he
    rw [ha, show Nat.card (AddCommGroup.torsion E11Q.toAffine.Point) = 5 from card_torsion11]
    decide +kernel

end At11

section At17
open TauTrack.TernarySplit.Q17 TauTrack.BSDLadder.Level17

theorem precision17 : Precision E17Q 17 psiE17 := by
  apply precision_of_row 0 1 brandtTheta17.B 2 (by decide)
  · exact ⟨0, -1, by decide⟩
  · rw [show Nat.card (AddCommGroup.torsion E17Q.toAffine.Point) = 4 from card_torsion17]
    decide +kernel
  · intro m _
    rw [brandtTheta17.row_sum, brandtTheta17_deg]
  · intro m hm
    rw [brandtTheta17_B hm, show (fun j ↦ (psiE17 j : ℚ)) = phi17_0 from
      funext fun j ↦ (phi17_0_eq j).symm, brandt17_mulVec_phi17_0, lam17_0_LFunction]
  · have he := (lam17_0_LFunction 2).symm.trans (lam17_0_eq 2 (by decide))
    have ha : E17Q.LFunction 2 = lamList17_0.getD 2 0 := by exact_mod_cast he
    rw [ha, show Nat.card (AddCommGroup.torsion E17Q.toAffine.Point) = 4 from card_torsion17]
    decide +kernel

end At17

section At19
open TauTrack.TernarySplit.Q19 TauTrack.BSDLadder.Level19

theorem precision19 : Precision E19Q 19 psiE19 := by
  apply precision_of_row 0 1 brandtTheta19.B 2 (by decide)
  · exact ⟨0, -1, by decide⟩
  · rw [show Nat.card (AddCommGroup.torsion E19Q.toAffine.Point) = 3 from card_torsion19]
    decide +kernel
  · intro m _
    rw [brandtTheta19.row_sum, brandtTheta19_deg]
  · intro m hm
    rw [brandtTheta19_B hm, show (fun j ↦ (psiE19 j : ℚ)) = phi19_0 from
      funext fun j ↦ (phi19_0_eq j).symm, brandt19_mulVec_phi19_0, lam19_0_LFunction]
  · have he := (lam19_0_LFunction 2).symm.trans (lam19_0_eq 2 (by decide))
    have ha : E19Q.LFunction 2 = lamList19_0.getD 2 0 := by exact_mod_cast he
    rw [ha, show Nat.card (AddCommGroup.torsion E19Q.toAffine.Point) = 3 from card_torsion19]
    decide +kernel

end At19

section At73
open TauTrack.TernarySplit.Q73 TauTrack.Level73

theorem precision73 : Precision E73Q 73 psiE73 := by
  apply precision_of_row 0 1 brandtTheta73.B 2 (by decide)
  · exact ⟨0, -1, by decide⟩
  · rw [show Nat.card (AddCommGroup.torsion E73Q.toAffine.Point) = 2 from card_torsion73]
    decide +kernel
  · intro m _
    rw [brandtTheta73.row_sum, brandtTheta73_deg]
  · intro m hm
    rw [brandtTheta73_B hm, show (fun j ↦ (psiE73 j : ℚ)) = phi73_0 from
      funext fun j ↦ (phi73_0_eq j).symm, brandt73_mulVec_phi73_0, lam73_0_LFunction]
  · have he := (lam73_0_LFunction 2).symm.trans (lam73_0_eq 2 (by decide))
    have ha : E73Q.LFunction 2 = lamList73_0.getD 2 0 := by exact_mod_cast he
    rw [ha, show Nat.card (AddCommGroup.torsion E73Q.toAffine.Point) = 2 from card_torsion73]
    decide +kernel

end At73

section At89
open TauTrack.TernarySplit.Q89 TauTrack.Level89

private theorem torsion89_base :
    Nat.card (AddCommGroup.torsion E89Q.toAffine.Point) = 2 :=
  TauTrack.NeumannSetzer.card_torsion_nsE1 (k := 1) (N := 89) (by decide) (by decide)

private theorem lambda89 (m : ℕ) : lam89_0 m = (E89Q.LFunction m : ℤ) := by
  have h := (TauTrack.GrossPrime.Q89.coeff89_rat m).symm.trans (modularity_E89Q m).symm
  exact_mod_cast h

theorem precision89 : Precision E89Q 89 psiE89 := by
  apply precision_of_row 0 1 brandtTheta89.B 2 (by decide)
  · exact ⟨0, 1, by decide⟩
  · rw [show Nat.card (AddCommGroup.torsion E89Q.toAffine.Point) = 2 from torsion89_base]
    decide +kernel
  · intro m _
    rw [brandtTheta89.row_sum, brandtTheta89_deg]
  · intro m hm
    rw [brandtTheta89_B hm, show (fun j ↦ (psiE89 j : ℚ)) = phi89_0 from
      funext fun j ↦ (phi89_0_eq j).symm, brandt89_mulVec_phi89_0, lambda89]
  · have he := (lambda89 2).symm.trans (lam89_0_eq 2 (by decide))
    have ha : E89Q.LFunction 2 = lamList89_0.getD 2 0 := by exact_mod_cast he
    rw [ha, show Nat.card (AddCommGroup.torsion E89Q.toAffine.Point) = 2 from torsion89_base]
    decide +kernel

end At89

section At113
open TauTrack.TernarySplit.Q113 TauTrack.Level113

private theorem torsion113_base :
    Nat.card (AddCommGroup.torsion E113Q.toAffine.Point) = 2 :=
  TauTrack.NeumannSetzer.card_torsion_nsE1 (k := -2) (N := 113) (by decide) (by decide)

private theorem lambda113 (m : ℕ) : lam113_0 m = (E113Q.LFunction m : ℤ) := by
  have h := (TauTrack.GrossPrime.Q113.coeff113_rat m).symm.trans (modularity_E113Q m).symm
  exact_mod_cast h

theorem precision113 : Precision E113Q 113 psiE113 := by
  apply precision_of_row 0 1 brandtTheta113.B 3 (by decide)
  · exact ⟨0, -1, by decide⟩
  · rw [show Nat.card (AddCommGroup.torsion E113Q.toAffine.Point) = 2 from torsion113_base]
    decide +kernel
  · intro m _
    rw [brandtTheta113.row_sum, brandtTheta113_deg]
  · intro m hm
    rw [brandtTheta113_B hm, show (fun j ↦ (psiE113 j : ℚ)) = phi113_0 from
      funext fun j ↦ (phi113_0_eq j).symm, brandt113_mulVec_phi113_0, lambda113]
  · have he := (lambda113 3).symm.trans (lam113_0_eq 3 (by decide))
    have ha : E113Q.LFunction 3 = lamList113_0.getD 3 0 := by exact_mod_cast he
    rw [ha, show Nat.card (AddCommGroup.torsion E113Q.toAffine.Point) = 2 from torsion113_base]
    decide +kernel

end At113

end TauTrack.Corners.InertTwists
