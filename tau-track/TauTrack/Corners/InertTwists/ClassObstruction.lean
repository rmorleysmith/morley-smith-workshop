module

public import TauTrack.Corners.Embeddings.LevelsGrossSmall
public import TauTrack.GrossPrime.PrimeD
public import TauTrack.Corners.Embeddings.LevelsGrossMed
public import TauTrack.Corners.Embeddings.LevelsGrossLarge

/-!
# A class number obstruction to central vanishing

For inert fundamental D the two orientations give the same number of optimal embedding
orbits at each order. Counting one orientation gives integral multiplicities of total h(D).
At 11, 17 and 19 a zero of the twist forces the raw counts to be equal. Orbit–stabilizer
then fixes the ratio of the two multiplicities, so their total is divisible by 5, 4 or 3.

At 73, 89 and 113 every weighted coordinate is odd, giving the obstruction modulo two.

Classical ingredients are Eichler's embedding count, Gross (1987), Propositions 6.4 and
11.2, and Gauss's genus theory. The unit factor is retained on both sides, including
at D = −3 and −4. No rank or BSD hypothesis is used.
-/

@[expose] public section

open NumberField TauCeti TauCeti.Multiquadratic
open scoped NumberField
open TauTrack.MassFormula TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossPrime

namespace TauTrack.Corners.InertTwists

variable {D : ℤ} [NeZero D.natAbs]

/-- Gauss's genus count for a single prime discriminant rules out a class of order two. -/
theorem odd_classNumber_of_primeDiscriminant (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hp : IsPrimeDiscriminant D) [Fact (¬ IsSquare (D : ℚ))] :
    Odd (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) := by
  classical
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have h := card_clK_two_torsion hn hf
  rw [primeDiscrsOf_eq_singleton hf hp, Finset.card_singleton, Nat.sub_self, pow_zero] at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have huniq (x : ClassGroup (𝓞 K)) (hx : x * x = 1) : x = a := by
    apply Finset.mem_singleton.mp
    rw [← ha]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  change Odd (Fintype.card (ClassGroup (𝓞 K)))
  by_contra ho
  rw [Nat.odd_iff] at ho
  have hd : 2 ∣ Fintype.card (ClassGroup (𝓞 K)) := by omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 hd
  have hs : x * x = 1 := by rw [← pow_two, ← hx, pow_orderOf_eq_one]
  rw [(huniq x hs).trans (huniq 1 (one_mul 1)).symm, orderOf_one] at hx
  contradiction

/-- Count one of the two orientations at the inert prime. The entries sum to the class
number and recover the raw ternary counts after restoring the stabilizers. -/
theorem exists_oriented_counts {p h : ℕ} [NeZero h] {a b : ℚ} (C : ClassList p a b h)
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (p : ZMod D.natAbs) = -1) [Fact (¬ IsSquare (D : ℚ))] :
    ∃ n : Fin h → ℕ, (∑ i, n i) = NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) ∧
      ∀ i, (ternSet (C.glue i i).S₁ (-D)).ncard *
        Nat.card (QuadraticOrder.toSubalgebra D hf.emod_four_eq_zero_or_one)ˣ =
        4 * C.w i * n i := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hn
  have hj := jacobiSym_eq_neg_one_of_chiD C hf hχ
  let hd := hf.emod_four_eq_zero_or_one
  have heven : ∀ i, ∃ n : ℕ, orbitCount C hd i = 2 * n :=
    fun i ↦ ⟨_, (two_mul_card_EmbClassPos_ord C hn hf hj i).symm⟩
  choose n hcount using heven
  refine ⟨n, ?_, fun i ↦ ?_⟩
  · have he := eichler_E2 C hn hd (hf.2.2 p (hp_prime C) ((hp_prime C).odd_of_ne_two (hp_ne_two C)))
    simp_rw [hcount] at he
    rw [← Finset.mul_sum, hj, Nat.card_congr (picEquivClassGroup hn hf).toEquiv,
      Nat.card_eq_fintype_card] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  · rw [← classList_natCard_optEmb_eq_ncard_ternSet C i hn hf,
      natCard_optEmb_mul_units_eq C hd i hn, hcount]
    ring

/-- Eisenstein congruence for the raw amplitude. If Fᵢ = wᵢ ψᵢ ≡ c mod q, then
U(D) t_D ≡ 4 c h(D) mod 4q. Here U(D) is the full number of quadratic units.
For D < −4 one can cancel 2 to obtain the usual congruence modulo 2q. -/
theorem amplitude_congruence {p h : ℕ} [NeZero h] {a b : ℚ} (C : ClassList p a b h)
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (p : ZMod D.natAbs) = -1) [Fact (¬ IsSquare (D : ℚ))]
    (ψ : Fin h → ℤ) {q c : ℤ} (hψ : ∀ i, q ∣ (C.w i : ℤ) * ψ i - c) :
    4 * q ∣ (Nat.card (QuadraticOrder.toSubalgebra D hf.emod_four_eq_zero_or_one)ˣ : ℤ) *
        (∑ i, ψ i * ((ternSet (C.glue i i).S₁ (-D)).ncard : ℤ)) -
      4 * c * (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℤ) := by
  obtain ⟨n, hncard, he⟩ := exists_oriented_counts C hn hf hχ
  rw [← hncard, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  obtain ⟨k, hk⟩ := hψ i
  refine ⟨k * n i, ?_⟩
  have hi := congrArg (Nat.cast : ℕ → ℤ) (he i)
  push_cast at hi
  linear_combination ψ i * hi + 4 * (n i : ℤ) * hk

/-- Vanishing forces q to divide the class number when the common residue is a unit. -/
theorem dvd_classNumber_of_zero_amplitude {p h : ℕ} [NeZero h] {a b : ℚ} (C : ClassList p a b h)
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (p : ZMod D.natAbs) = -1) [Fact (¬ IsSquare (D : ℚ))]
    (ψ : Fin h → ℤ) {q c : ℤ} (hψ : ∀ i, q ∣ (C.w i : ℤ) * ψ i - c)
    (hc : IsCoprime q c)
    (hz : ∑ i, ψ i * ((ternSet (C.glue i i).S₁ (-D)).ncard : ℤ) = 0) :
    q ∣ (NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) : ℤ) := by
  have he := amplitude_congruence C hn hf hχ ψ hψ
  rw [hz, mul_zero, zero_sub, dvd_neg, mul_assoc, mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)] at he
  exact hc.dvd_of_dvd_mul_left he

section Level11

open TauTrack.TernarySplit.Q11 TauTrack.GrossPrime.Q11 TauTrack.MassFormula.Level11

/-- At 11 the orbit multiplicities at equilibrium are in the ratio 3 to 2. -/
theorem dvd_classNumber_of_vanishing_11 (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (11 : ZMod D.natAbs) = -1)
    (hz : ModularForm.L two_pos (twistChiD 11 hf TauTrack.eta11Form) 1 = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    5 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  have hsum := not_ne_iff.mp (mt (twist_L_ne_zero_iff_11 hn hf hχ).mpr (not_ne_iff.mpr hz))
  have hc : IsCoprime (5 : ℤ) 2 := ⟨1, -2, by norm_num⟩
  have hd := dvd_classNumber_of_zero_amplitude classList11 hn hf hχ psi11_0
    (fun i ↦ by fin_cases i <;> decide) hc
  have hs (i : Fin 2) : (classList11.glue i i).S₁ = S11 i := (glueAll11_spec i i).2.1
  apply Int.natCast_dvd_natCast.mp
  apply hd
  simp_rw [hs]
  unfold emb11 at hsum
  exact_mod_cast hsum

end Level11

section Level17

open TauTrack.TernarySplit.Q17 TauTrack.GrossPrime.Q17 TauTrack.MassFormula.Level17
open TauTrack.BSDLadder.Level17

/-- At 17 the orbit multiplicities at equilibrium are in the ratio 1 to 3. -/
theorem dvd_classNumber_of_vanishing_17 (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (17 : ZMod D.natAbs) = -1)
    (hz : ModularForm.L two_pos (twistChiD 17 hf cusp17) 1 = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    4 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  have hsum := not_ne_iff.mp (mt (twist_L_ne_zero_iff_17 hn hf hχ).mpr (not_ne_iff.mpr hz))
  have hc : IsCoprime (4 : ℤ) 3 := ⟨1, -1, by norm_num⟩
  have hd := dvd_classNumber_of_zero_amplitude classList17 hn hf hχ psi17_0
    (fun i ↦ by fin_cases i <;> decide) hc
  have hs (i : Fin 2) : (classList17.glue i i).S₁ = S17 i := (glueAll17_spec i i).2.1
  apply Int.natCast_dvd_natCast.mp
  apply hd
  simp_rw [hs]
  unfold emb17 at hsum
  exact_mod_cast hsum

end Level17

section Level19

open TauTrack.TernarySplit.Q19 TauTrack.GrossPrime.Q19 TauTrack.MassFormula.Level19
open TauTrack.BSDLadder.Level19

/-- At 19 the orbit multiplicities at equilibrium are in the ratio 1 to 2. -/
theorem dvd_classNumber_of_vanishing_19 (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (19 : ZMod D.natAbs) = -1)
    (hz : ModularForm.L two_pos (twistChiD 19 hf cusp19) 1 = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    3 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  have hsum := not_ne_iff.mp (mt (twist_L_ne_zero_iff_19 hn hf hχ).mpr (not_ne_iff.mpr hz))
  have hc : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hd := dvd_classNumber_of_zero_amplitude classList19 hn hf hχ psi19_0
    (fun i ↦ by fin_cases i <;> decide) hc
  have hs (i : Fin 2) : (classList19.glue i i).S₁ = S19 i := (glueAll19_spec i i).2.1
  apply Int.natCast_dvd_natCast.mp
  apply hd
  simp_rw [hs]
  unfold emb19 at hsum
  exact_mod_cast hsum

end Level19

open TauTrack.BSDLadder.Level17

/-- A prime discriminant has odd class number, so an inert twist at 17 cannot vanish.
This includes the prime discriminants with extra units. -/
theorem twist17_ne_zero_of_primeDiscriminant (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (17 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 17 hf cusp17) 1 ≠ 0 := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  intro hz
  have h := dvd_classNumber_of_vanishing_17 hn hf hχ hz
  obtain ⟨k, hk⟩ := odd_classNumber_of_primeDiscriminant hn hf hp
  omega

/-- Analytic rank zero throughout the inert prime-discriminant family at 17. -/
theorem ord_twist17_of_primeDiscriminant (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (17 : ZMod D.natAbs) = -1) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 17 hf cusp17)) 1 = 0 :=
  ((CuspForm.differentiable_L two_pos _).analyticAt 1).analyticOrderAt_eq_zero.mpr
    (twist17_ne_zero_of_primeDiscriminant hn hf hp hχ)

section Level73

open TauTrack.TernarySplit.Q73 TauTrack.GrossPrime.Q73 TauTrack.MassFormula.Level73
open TauTrack.Level73

/-- The weighted eigenvector is constant modulo two at 73. -/
theorem dvd_classNumber_of_vanishing_73 (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (73 : ZMod D.natAbs) = -1)
    (hz : ModularForm.L two_pos (twistChiD 73 hf cusp73) 1 = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    2 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  have hsum := not_ne_iff.mp (mt (twist_L_ne_zero_iff_73 hn hf hχ).mpr (not_ne_iff.mpr hz))
  have hc : IsCoprime (2 : ℤ) 1 := ⟨0, 1, by norm_num⟩
  have hd := dvd_classNumber_of_zero_amplitude classList73 hn hf hχ psi73_0
    (fun i ↦ by fin_cases i <;> decide) hc
  have hs (i : Fin 6) : (classList73.glue i i).S₁ = S73 i := (glueAll73_spec i i).2.1
  apply Int.natCast_dvd_natCast.mp
  apply hd
  simp_rw [hs]
  unfold emb73 at hsum
  exact_mod_cast hsum

end Level73

open TauTrack.Level73

/-- A prime discriminant has odd class number, so an inert twist at 73 cannot vanish.
This includes the prime discriminants with extra units. -/
theorem twist73_ne_zero_of_primeDiscriminant (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (73 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 73 hf cusp73) 1 ≠ 0 := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  intro hz
  have h := dvd_classNumber_of_vanishing_73 hn hf hχ hz
  obtain ⟨k, hk⟩ := odd_classNumber_of_primeDiscriminant hn hf hp
  omega

/-- Analytic rank zero throughout the inert prime-discriminant family at 73. -/
theorem ord_twist73_of_primeDiscriminant (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (73 : ZMod D.natAbs) = -1) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 73 hf cusp73)) 1 = 0 :=
  ((CuspForm.differentiable_L two_pos _).analyticAt 1).analyticOrderAt_eq_zero.mpr
    (twist73_ne_zero_of_primeDiscriminant hn hf hp hχ)

section Level89

open TauTrack.TernarySplit.Q89 TauTrack.GrossPrime.Q89 TauTrack.MassFormula.Level89
open TauTrack.Level89

/-- The weighted eigenvector is constant modulo two at 89. -/
theorem dvd_classNumber_of_vanishing_89 (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (89 : ZMod D.natAbs) = -1)
    (hz : ModularForm.L two_pos (twistChiD 89 hf cusp89) 1 = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    2 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  have hsum := not_ne_iff.mp (mt (twist_L_ne_zero_iff_89 hn hf hχ).mpr (not_ne_iff.mpr hz))
  have hc : IsCoprime (2 : ℤ) 1 := ⟨0, 1, by norm_num⟩
  have hd := dvd_classNumber_of_zero_amplitude classList89 hn hf hχ psi89_0
    (fun i ↦ by fin_cases i <;> decide) hc
  have hs (i : Fin 8) : (classList89.glue i i).S₁ = S89 i := (glueAll89_spec i i).2.1
  apply Int.natCast_dvd_natCast.mp
  apply hd
  simp_rw [hs]
  unfold emb89 at hsum
  exact_mod_cast hsum

end Level89

open TauTrack.Level89

/-- A prime discriminant has odd class number, so an inert twist at 89 cannot vanish.
This includes the prime discriminants with extra units. -/
theorem twist89_ne_zero_of_primeDiscriminant (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (89 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 89 hf cusp89) 1 ≠ 0 := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  intro hz
  have h := dvd_classNumber_of_vanishing_89 hn hf hχ hz
  obtain ⟨k, hk⟩ := odd_classNumber_of_primeDiscriminant hn hf hp
  omega

/-- Analytic rank zero throughout the inert prime-discriminant family at 89. -/
theorem ord_twist89_of_primeDiscriminant (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (89 : ZMod D.natAbs) = -1) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 89 hf cusp89)) 1 = 0 :=
  ((CuspForm.differentiable_L two_pos _).analyticAt 1).analyticOrderAt_eq_zero.mpr
    (twist89_ne_zero_of_primeDiscriminant hn hf hp hχ)

section Level113

open TauTrack.TernarySplit.Q113 TauTrack.GrossPrime.Q113 TauTrack.MassFormula.Level113
open TauTrack.Level113

/-- The weighted eigenvector is constant modulo two at 113. -/
theorem dvd_classNumber_of_vanishing_113 (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hχ : chiD hf (113 : ZMod D.natAbs) = -1)
    (hz : ModularForm.L two_pos (twistChiD 113 hf cusp113) 1 = 0) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
    2 ∣ NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0) := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  have hsum := not_ne_iff.mp (mt (twist_L_ne_zero_iff_113 hn hf hχ).mpr (not_ne_iff.mpr hz))
  have hc : IsCoprime (2 : ℤ) 1 := ⟨0, 1, by norm_num⟩
  have hd := dvd_classNumber_of_zero_amplitude classList113 hn hf hχ psi113_0
    (fun i ↦ by fin_cases i <;> decide) hc
  have hs (i : Fin 10) : (classList113.glue i i).S₁ = S113 i := (glueAll113_spec i i).2.1
  apply Int.natCast_dvd_natCast.mp
  apply hd
  simp_rw [hs]
  unfold emb113 at hsum
  exact_mod_cast hsum

end Level113

open TauTrack.Level113

/-- A prime discriminant has odd class number, so an inert twist at 113 cannot vanish.
This includes the prime discriminants with extra units. -/
theorem twist113_ne_zero_of_primeDiscriminant (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (113 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 113 hf cusp113) 1 ≠ 0 := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  intro hz
  have h := dvd_classNumber_of_vanishing_113 hn hf hχ hz
  obtain ⟨k, hk⟩ := odd_classNumber_of_primeDiscriminant hn hf hp
  omega

/-- Analytic rank zero throughout the inert prime-discriminant family at 113. -/
theorem ord_twist113_of_primeDiscriminant (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hp : IsPrimeDiscriminant D) (hχ : chiD hf (113 : ZMod D.natAbs) = -1) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD 113 hf cusp113)) 1 = 0 :=
  ((CuspForm.differentiable_L two_pos _).analyticAt 1).analyticOrderAt_eq_zero.mpr
    (twist113_ne_zero_of_primeDiscriminant hn hf hp hχ)

end TauTrack.Corners.InertTwists
