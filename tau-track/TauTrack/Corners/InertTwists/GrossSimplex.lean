/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.GrossIntegralFamilies

/-!
# Three bins in the Gross simplex

Project each CM class to the value of the primitive integral Brandt
function. In these four families the values are 3 on the hexagonal
corner (when present), and ±1 on the other corners. The indicator sums
below count one orientation. Compare docs/CONVEX-HULLS.md §§1–2.
-/

open NumberField TauCeti TauCeti.Multiquadratic
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.GrossZagier.QuadFieldConj
open TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.GrossIntegral

variable {N h : ℕ} [NeZero h] {a b : ℚ} (C : ClassList N a b h)
    (ψ : Fin h → ℤ) {q : ℕ} [hq : Fact q.Prime]
    (h4 : q % 4 = 3) (hi : ¬ IsSquare (N : ZMod q))

def CornerValues : Prop := ∀ i, (C.w i = 3 ∧ weighted C ψ i = 3) ∨
    (C.w i = 1 ∧ (weighted C ψ i = 1 ∨ weighted C ψ i = -1))

open TauTrack.TernarySplit.Q17 TauTrack.MassFormula.Level17 in
theorem corners17 : CornerValues classList17 psi17_0 := by
  intro i; fin_cases i <;> decide +kernel

open TauTrack.TernarySplit.Q73 TauTrack.MassFormula.Level73 in
theorem corners73 : CornerValues classList73 psi73_0 := by
  intro i; fin_cases i <;> decide +kernel

open TauTrack.TernarySplit.Q89 TauTrack.MassFormula.Level89 in
theorem corners89 : CornerValues classList89 psi89_0 := by
  intro i; fin_cases i <;> decide +kernel

open TauTrack.TernarySplit.Q113 TauTrack.MassFormula.Level113 in
theorem corners113 : CornerValues classList113 psi113_0 := by
  intro i; fin_cases i <;> decide +kernel

def bin (v : ℤ) := classSum C h4 hi (fun i => if weighted C ψ i = v then 1 else 0)

theorem simplex (hc : CornerValues C ψ) :
    let x := bin C ψ h4 hi 3
    let y := bin C ψ h4 hi 1
    let z := bin C ψ h4 hi (-1)
    x + y + z = classSum C h4 hi (fun _ => 1) ∧
    3*x + y - z = unitIndex q * normalized C ψ h4 hi := by
  dsimp only
  rw [normalized_eq,← period_eq C ψ h4 hi]
  unfold bin period classSum
  dsimp only
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  let mask (v : ℤ) (i : Fin h) : ℤ := if weighted C ψ i = v then 1 else 0
  have total (i : Fin h) : mask 3 i + mask 1 i + mask (-1) i = 1 := by
    rcases hc i with ⟨_,he⟩ | ⟨_,he|he⟩ <;> simp [mask,he]
  have proj (i : Fin h) : 3 * mask 3 i + mask 1 i - mask (-1) i = weighted C ψ i := by
    rcases hc i with ⟨_,he⟩ | ⟨_,he|he⟩ <;> simp [mask,he]
  exact ⟨Finset.sum_congr rfl fun _ _ => total _,Finset.sum_congr rfl fun _ _ => proj _⟩

/-- The projection at 3 sees precisely the discrepancy of the two
ordinary bins. At discriminant −3 the same test must be made modulo 9. -/
theorem three_balance (hc : CornerValues C ψ) :
    3 ∣ normalized C ψ h4 hi ↔
    3 * unitIndex q ∣ 3 * bin C ψ h4 hi 3 + bin C ψ h4 hi 1 - bin C ψ h4 hi (-1) := by
  rw [(simplex C ψ h4 hi hc).2, mul_comm (3 : ℤ),
    mul_dvd_mul_iff_left (show unitIndex q ≠ 0 by unfold unitIndex; split <;> decide)]

theorem ordinary_balance (hc : CornerValues C ψ) (h3 : q ≠ 3) :
    3 ∣ normalized C ψ h4 hi ↔ 3 ∣ bin C ψ h4 hi 1 - bin C ψ h4 hi (-1) := by
  rw [three_balance C ψ h4 hi hc,unitIndex,ite_eq_right h3]
  omega

end TauTrack.Corners.InertTwists.GrossIntegral
