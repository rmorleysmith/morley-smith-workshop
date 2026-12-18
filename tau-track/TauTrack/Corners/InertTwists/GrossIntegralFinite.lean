/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.GrossIntegralFamilies
import TauTrack.KolyvaginDeep.ModuleOrder

/-!
# Finite Brandt certificates at every odd coefficient prime

Clear the quaternionic weights over the integers before reducing.
For T₂ − a₂ the four lists below use an integral left multiplier to
give 4 times a projection away from the eigenline. At 73 replace row 2
(indexing from zero) by the corresponding row of T₃ − a₃ to avoid
a factor of 5. Each matrix identity and each exact division are checked
by the kernel. No rational lift for a finite eigenfunction is needed.
-/

open Matrix TauTrack.KolyvaginDeep

namespace TauTrack.Corners.InertTwists.GrossIntegral

variable {p k h : ℕ} [hp : Fact p.Prime]

/-- The integer Brandt equation after dividing out the column factors. -/
def divideColumns (M : Matrix (Fin h) (Fin h) ℤ) (w : Fin h → ℕ) :
    Matrix (Fin h) (Fin h) ℤ := fun i j => M i j / (2 * (w j : ℤ))

def Killed (M : Matrix (Fin h) (Fin h) ℤ) (w : Fin h → ℕ) (f : Fin h → ZMod (p^k)) : Prop :=
  ∀ i, ∑ j, (divideColumns M w i j : ZMod (p^k)) * f j = 0

theorem finite_line (h2 : p ≠ 2) {M : Matrix (Fin h) (Fin h) ℤ} {w : Fin h → ℕ}
    {f : Fin h → ZMod (p^k)} (F : Fin h → ℤ) (i₀ : Fin h)
    (C : Matrix (Fin h) (Fin h) ℤ)
    (cert : ∀ i j, ∑ r, C i r * divideColumns M w r j =
      (if i = j then 4 else 0) - (if i₀ = j then 4 * F i * F i₀ else 0))
    (he : Killed M w f) (hv : ∃ i, IsUnit (f i)) :
    ∃ u : ZMod (p^k), IsUnit u ∧ ∀ i, f i = u * (F i : ZMod (p^k)) := by
  unfold Killed at he
  let R := ZMod (p^k)
  let u : R := (F i₀ : R) * f i₀
  have hu : IsUnit (4 : ZMod (p^k)) := by
    convert (isUnit_two_zmod_pow h2 k).pow 2 using 1
    norm_num
  have hline (i) : f i = u * (F i : ZMod (p^k)) := by
    have ec (j) := congrArg (Int.cast : ℤ → ZMod (p^k)) (cert i j)
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_sub,apply_ite (Int.cast : ℤ → ZMod (p^k)),
      Int.cast_ofNat,Int.cast_zero] at ec
    have hz : (∑ r, (C i r : ZMod (p^k)) *
        ∑ j, (divideColumns M w r j : ZMod (p^k)) * f j) = 0 := by
      simp only [he,mul_zero,Finset.sum_const_zero]
    simp_rw [Finset.mul_sum, ← mul_assoc] at hz
    rw [Finset.sum_comm] at hz
    simp_rw [← Finset.sum_mul, ec, sub_mul, ite_mul, zero_mul] at hz
    rw [Finset.sum_sub_distrib] at hz
    simp at hz
    apply hu.mul_right_inj.mp
    dsimp only [u,R]
    linear_combination hz
  obtain ⟨i,hi⟩ := hv
  rw [hline] at hi
  exact ⟨u,isUnit_of_mul_isUnit_left hi,hline⟩

open TauTrack.MassFormula

set_option maxHeartbeats 1600000
section At17

open TauTrack.TernarySplit.Q17 TauTrack.MassFormula.Level17

private def multiplier17 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![4, 0;
     0, 0]

theorem exact_columns17 : ∀ i j : Fin 2,
    divideColumns (kerN17_0 0) w17 i j * (2 * (w17 j : ℤ)) = (kerN17_0 0) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem finite_line17 (h2 : p ≠ 2) {f : Fin 2 → ZMod (p^k)}
    (he : Killed (kerN17_0 0) w17 f) (hv : ∃ i, IsUnit (f i)) :
    ∃ u : ZMod (p^k), IsUnit u ∧
      ∀ i, f i = u * (weighted classList17 psi17_0 i : ZMod (p^k)) := by
  exact finite_line h2 _ 1 multiplier17 (by decide +kernel) he hv

end At17

section At73

open TauTrack.TernarySplit.Q73 TauTrack.MassFormula.Level73

/-- The extra T₃ equation uses a₃ = 0 by trace73_0_3. -/
def mixed73 : Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => if i = 2 then ((shAll73 i j).getD 3 0 : ℤ) else kerN73_0 0 i j

private def multiplier73 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![4, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     16, 0, -16, -20, 24, 12;
     4, 0, -4, -8, 8, 4;
     -8, 0, 8, 12, -12, -4;
     -12, 0, 12, 16, -16, -8]

theorem exact_columns73 : ∀ i j : Fin 6,
    divideColumns mixed73 w73 i j * (2 * (w73 j : ℤ)) = mixed73 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem finite_line73 (h2 : p ≠ 2) {f : Fin 6 → ZMod (p^k)}
    (he : Killed mixed73 w73 f) (hv : ∃ i, IsUnit (f i)) :
    ∃ u : ZMod (p^k), IsUnit u ∧
      ∀ i, f i = u * (weighted classList73 psi73_0 i : ZMod (p^k)) := by
  exact finite_line h2 _ 1 multiplier73 (by decide +kernel) he hv

end At73

section At89

open TauTrack.TernarySplit.Q89 TauTrack.MassFormula.Level89

private def multiplier89 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-4, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 3, 2, -2, -2, 2;
     0, 0, 3, 1, 2, -2, -2, 2;
     0, 0, 2, 2, 0, 0, 0, 0;
     0, 0, -2, -2, 0, 4, 4, -4;
     0, 0, -2, -2, 0, 4, 2, -2;
     0, 0, 2, 2, 0, -4, -2, 6]

theorem exact_columns89 : ∀ i j : Fin 8,
    divideColumns (kerN89_0 0) w89 i j * (2 * (w89 j : ℤ)) = (kerN89_0 0) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem finite_line89 (h2 : p ≠ 2) {f : Fin 8 → ZMod (p^k)}
    (he : Killed (kerN89_0 0) w89 f) (hv : ∃ i, IsUnit (f i)) :
    ∃ u : ZMod (p^k), IsUnit u ∧
      ∀ i, f i = u * (weighted classList89 psi89_0 i : ZMod (p^k)) := by
  exact finite_line h2 _ 1 multiplier89 (by decide +kernel) he hv

end At89

section At113

open TauTrack.TernarySplit.Q113 TauTrack.MassFormula.Level113

private def multiplier113 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![4, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, -4, 2, 2, 2, 2, -4, 0;
     0, 0, -4, 0, 2, 2, 2, 2, 0, -4;
     0, 0, 2, 2, -1, -1, -1, 1, 0, 0;
     0, 0, 2, 2, -1, -1, -1, -3, 4, 0;
     0, 0, 2, 2, -1, -1, -1, -3, 0, 4;
     0, 0, 2, 2, 1, -3, -3, -5, 4, 4;
     0, 0, -4, 0, 0, 4, 0, 4, 0, -4;
     0, 0, 0, -4, 0, 0, 4, 4, -4, 0]

theorem exact_columns113 : ∀ i j : Fin 10,
    divideColumns (kerN113_0 0) w113 i j * (2 * (w113 j : ℤ)) = (kerN113_0 0) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem finite_line113 (h2 : p ≠ 2) {f : Fin 10 → ZMod (p^k)}
    (he : Killed (kerN113_0 0) w113 f) (hv : ∃ i, IsUnit (f i)) :
    ∃ u : ZMod (p^k), IsUnit u ∧
      ∀ i, f i = u * (weighted classList113 psi113_0 i : ZMod (p^k)) := by
  exact finite_line h2 _ 1 multiplier113 (by decide +kernel) he hv

end At113


open NumberField TauCeti TauTrack.Corners.Embeddings TauTrack.GrossPrime
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory
open scoped NumberField Classical

section Period

variable {N q : ℕ} [NeZero h] {a b : ℚ} (C : ClassList N a b h)
    (ψ : Fin h → ℤ) [hq : Fact q.Prime] (h4 : q % 4 = 3) (hin : ¬ IsSquare (N : ZMod q))

/-- The positive class sum of a finite eigenfunction. -/
noncomputable def finitePeriod (f : Fin h → ZMod (p^k)) : ZMod (p^k) :=
  let hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  letI : Fact (¬ IsSquare ((-(q : ℤ)) : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  let hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  let eX := clK_equiv_EmbClassPos C hn hf
    (jacobiSym_eq_neg_one_of_chiD C hf (chi_inert h4 hin hf))
  ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(q : ℤ)) : ℚ) 0)), f (eX A).1.1

omit hp in
/-- Feed a finite line certificate into the actual orbit sum. -/
theorem finite_period_eq {f : Fin h → ZMod (p^k)}
    (hl : ∃ u : ZMod (p^k), IsUnit u ∧ ∀ i, f i = u * (weighted C ψ i : ZMod (p^k))) :
    ∃ u : ZMod (p^k), IsUnit u ∧ finitePeriod C h4 hin f =
      u * (unitIndex q : ZMod (p^k)) * ((amplitude C ψ (-(q : ℤ)) / 2 : ℤ) : ZMod (p^k)) := by
  obtain ⟨u,hu,he⟩ := hl
  refine ⟨u,hu,?_⟩
  rw [mul_assoc,← Int.cast_mul,← period_eq C ψ h4 hin]
  unfold finitePeriod period classSum
  dsimp only
  rw [Int.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => he _

omit hp in
theorem finite_root {f : Fin h → ZMod (p^k)} (h3 : q ≠ 3)
    (hl : ∃ u : ZMod (p^k), IsUnit u ∧ ∀ i, f i = u * (weighted C ψ i : ZMod (p^k))) :
    ∃ u : ZMod (p^k), IsUnit u ∧ finitePeriod C h4 hin f =
      u • ((amplitude C ψ (-(q : ℤ)) / 2 : ℤ) : ZMod (p^k)) := by
  obtain ⟨u,hu,he⟩ := finite_period_eq C ψ h4 hin hl
  rw [unitIndex,ite_eq_right h3,Int.cast_one,mul_one] at he
  exact ⟨u,hu,he⟩

/-- At q=p=3 division loses exactly one digit. The extra digit of the
uncorrected sum suffices to descend the normalized congruence. -/
theorem three_digits (x y : ℤ) (r : ℕ) :
    (((3*x : ℤ) : ZMod (3^(r+1))) = ((3*y : ℤ) : ZMod (3^(r+1)))) ↔
      (x : ZMod (3^r)) = (y : ZMod (3^r)) := by
  rw [← sub_eq_zero,← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← sub_eq_zero (a := (x : ZMod (3^r))),← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← mul_sub,pow_succ',Nat.cast_mul,Nat.cast_ofNat,mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)]

end Period
end TauTrack.Corners.InertTwists.GrossIntegral
