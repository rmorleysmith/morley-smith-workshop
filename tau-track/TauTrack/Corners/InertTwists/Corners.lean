import TauTrack.Corners.InertTwists.TateSquare

/-!
# The corner formula with the embedding count discharged

For inert fundamental discriminants use Eichler's count with u = #O_Dˣ/2.
If all embeddings land at one vertex c, the amplitude is 2 ψ(c) w(c) h(D) / u.
The condition on support is separate from the total count.
-/

open TauCeti WeierstrassCurve
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.MassFormula TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.Siegel.LatticeCholesky
open TauTrack.Corners.ShaAmplitude
open TauTrack.Corners.ShaAmplitude.Level11 (unitIndex)

namespace TauTrack.Corners.InertTwists

variable {p h : ℕ} [NeZero h] {a b : ℚ} (C : ClassList p a b h)
  {D : ℤ} [NeZero D.natAbs]

/-- Eichler's count in the normalization used by `ShaAmplitude.corner_amplitude`. -/
theorem eichler_relation (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (p : ZMod D.natAbs) = -1) [Fact (¬ IsSquare (D : ℚ))]
    {S : Fin h → Matrix (Fin 3) (Fin 3) ℤ} (hs : ∀ i, S i = (C.glue i i).S₁) :
    ∑ i, ((ternSet (S i) (-D)).ncard : ℚ) * unitIndex D / (2 * C.w i) =
      NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  obtain ⟨n, hcard, hc⟩ := exists_oriented_counts C hn hf hχ
  have hu : Nat.card (QuadraticOrder.toSubalgebra D hf.emod_four_eq_zero_or_one)ˣ =
      2 * unitIndex D := by
    rw [QuadraticOrder.card_units_of_neg _ _ hn, unitIndex]
    split_ifs <;> decide
  rw [← hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hc i
  rw [hu] at hi
  have hi' := congrArg (Nat.cast : ℕ → ℚ) hi
  push_cast at hi'
  have hw : (C.w i : ℚ) ≠ 0 := by exact_mod_cast (C.w_pos i).ne'
  rw [hs, div_eq_iff (by positivity)]
  linear_combination hi' / 2

/-- Tate's comparison on a single occupied vertex. -/
def CornerComparison (W : WeierstrassCurve ℚ) [W.IsElliptic] (F : ℤ) (hD u : ℕ) : Prop :=
  (W.BirchSwinnertonDyer ∧ Finite W.sha) ↔
    Module.finrank ℤ W.toAffine.Point = 0 ∧
      ∃ _ : Finite W.sha, shaQuotient W = ((F : ℝ) * hD / u) ^ 2

/-- A single support condition and nonzero coordinate suffice once the level has its
squared-amplitude equivalence. No independent class number or unit certificate is needed. -/
theorem comparison_of_support (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (p : ZMod D.natAbs) = -1) [Fact (¬ IsSquare (D : ℚ))]
    {S : Fin h → Matrix (Fin 3) (Fin 3) ℤ} (hs : ∀ i, S i = (C.glue i i).S₁)
    (ψ : Fin h → ℤ) (c : Fin h) (hψ : ψ c ≠ 0)
    (hsupp : ∀ i, i ≠ c → (ternSet (S i) (-D)).ncard = 0)
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (ht : let A := ∑ i, ψ i * ((ternSet (S i) (-D)).ncard : ℤ)
          A ≠ 0 → TateSquare W A) :
    CornerComparison W (ψ c * C.w c) (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0))
      (unitIndex D) := by
  let A := ∑ i, ψ i * ((ternSet (S i) (-D)).ncard : ℤ)
  let H := NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)
  have he := corner_amplitude ψ C.w (fun i ↦ (ternSet (S i) (-D)).ncard) (unitIndex D)
    H c (C.w_pos c).ne' hsupp (eichler_relation C hn hf hχ hs)
  have hR : (A : ℝ) * unitIndex D = 2 * ψ c * C.w c * H := by exact_mod_cast he
  have hu : unitIndex D ≠ 0 := by unfold unitIndex; split_ifs <;> decide
  have hw := (C.w_pos c).ne'
  have hh : H ≠ 0 := NumberField.classNumber_ne_zero _
  have hA : A ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero, zero_mul] at hR
    exact (show (2 : ℝ) * ψ c * C.w c * H ≠ 0 by positivity) hR.symm
  have hval : ((↑(ψ c * (C.w c : ℤ)) : ℝ) * H / unitIndex D) ^ 2 = (A : ℝ) ^ 2 / 4 := by
    have hhalf : (↑(ψ c * (C.w c : ℤ)) : ℝ) * H / unitIndex D = (A : ℝ) / 2 := by
      rw [div_eq_iff (by positivity)]
      push_cast
      linear_combination -hR / 2
    rw [hhalf]
    ring
  unfold CornerComparison
  dsimp only [H] at hval
  simp_rw [hval]
  exact ht hA

section At17

open TauTrack.BSDLadder.Level17 TauTrack.TernarySplit.Q17 TauTrack.GrossPrime.Q17
open TauTrack.MassFormula.Level17

theorem corner17 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (17 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (c : Fin 2) (hsupp : ∀ i, i ≠ c → emb17 D i = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    CornerComparison (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (psi17_0 c * w17 c)
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) (unitIndex D) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  refine comparison_of_support classList17 hn hf hχ (S := S17) (fun i ↦ (glueAll17_spec i i).2.1.symm)
    psi17_0 c (by fin_cases c <;> decide) hsupp _ ?_
  exact tateSquare17 hn hf ho hχ ht

end At17

section At19

open TauTrack.BSDLadder.Level19 TauTrack.TernarySplit.Q19 TauTrack.GrossPrime.Q19
open TauTrack.MassFormula.Level19

theorem corner19 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (19 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (c : Fin 2) (hsupp : ∀ i, i ≠ c → emb19 D i = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    CornerComparison (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (psi19_0 c * w19 c)
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) (unitIndex D) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  refine comparison_of_support classList19 hn hf hχ (S := S19) (fun i ↦ (glueAll19_spec i i).2.1.symm)
    psi19_0 c (by fin_cases c <;> decide) hsupp _ ?_
  exact tateSquare19 hn hf ho hχ ht

end At19

section At67

open TauTrack.Level67 TauTrack.TernarySplit.Q67 TauTrack.GrossPrime.Q67
open TauTrack.MassFormula.Level67

theorem corner67 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (67 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (c : Fin 6) (hψ : psi67_0 c ≠ 0) (hsupp : ∀ i, i ≠ c → emb67 D i = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    CornerComparison (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (psi67_0 c * w67 c)
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) (unitIndex D) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  refine comparison_of_support classList67 hn hf hχ (S := S67) (fun i ↦ (glueAll67_spec i i).2.1.symm)
    psi67_0 c hψ hsupp _ ?_
  exact tateSquare67 hn hf ho hχ ht

end At67

section At73

open TauTrack.Level73 TauTrack.TernarySplit.Q73 TauTrack.GrossPrime.Q73
open TauTrack.MassFormula.Level73

theorem corner73 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (73 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (c : Fin 6) (hsupp : ∀ i, i ≠ c → emb73 D i = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    CornerComparison (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (psi73_0 c * w73 c)
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) (unitIndex D) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  refine comparison_of_support classList73 hn hf hχ (S := S73) (fun i ↦ (glueAll73_spec i i).2.1.symm)
    psi73_0 c (by fin_cases c <;> decide) hsupp _ ?_
  exact tateSquare73 hn hf ho hχ ht

end At73

section At89

open TauTrack.Level89 TauTrack.TernarySplit.Q89 TauTrack.GrossPrime.Q89
open TauTrack.MassFormula.Level89

theorem corner89 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (89 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (c : Fin 8) (hsupp : ∀ i, i ≠ c → emb89 D i = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    CornerComparison (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (psi89_0 c * w89 c)
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) (unitIndex D) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  refine comparison_of_support classList89 hn hf hχ (S := S89) (fun i ↦ (glueAll89_spec i i).2.1.symm)
    psi89_0 c (by fin_cases c <;> decide) hsupp _ ?_
  exact tateSquare89 hn hf ho hχ ht

end At89

section At109

open TauTrack.Level109 TauTrack.TernarySplit.Q109 TauTrack.GrossPrime.Q109
open TauTrack.MassFormula.Level109

theorem corner109 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (109 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (c : Fin 9) (hψ : psi109_0 c ≠ 0) (hsupp : ∀ i, i ≠ c → emb109 D i = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    CornerComparison (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (psi109_0 c * w109 c)
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) (unitIndex D) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  refine comparison_of_support classList109 hn hf hχ (S := S109) (fun i ↦ (glueAll109_spec i i).2.1.symm)
    psi109_0 c hψ hsupp _ ?_
  exact tateSquare109 hn hf ho hχ ht

end At109

section At113

open TauTrack.Level113 TauTrack.TernarySplit.Q113 TauTrack.GrossPrime.Q113
open TauTrack.MassFormula.Level113

theorem corner113 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) (ho : D % 4 = 1)
    (hχ : chiD hf (113 : ZMod D.natAbs) = -1) {t n : ℤ} (ht : t ^ 2 - 4 * n = D)
    [(E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (c : Fin 10) (hsupp : ∀ i, i ≠ c → emb113 D i = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    CornerComparison (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (psi113_0 c * w113 c)
      (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) (unitIndex D) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  refine comparison_of_support classList113 hn hf hχ (S := S113) (fun i ↦ (glueAll113_spec i i).2.1.symm)
    psi113_0 c (by fin_cases c <;> decide) hsupp _ ?_
  exact tateSquare113 hn hf ho hχ ht

end At113

end TauTrack.Corners.InertTwists
