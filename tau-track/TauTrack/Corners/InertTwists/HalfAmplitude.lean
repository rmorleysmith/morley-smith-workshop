/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrimeTwistBSD

/-!
# Exact 2-adic valuation of the Gross amplitude

The stabilizer has order twice an odd integer even at D = −3. Combining
the integral orbit congruence with the odd class number therefore determines
the raw amplitude modulo four.
-/

@[expose] public section

open TauCeti TauCeti.Multiquadratic
open TauTrack.MassFormula TauTrack.Corners.Embeddings TauTrack.Corners.ShaAmplitude
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossPrime

namespace TauTrack.Corners.InertTwists

variable {q : ℕ} [hq : Fact q.Prime]

theorem amplitude_mod_four {p h : ℕ} [NeZero h] {a b : ℚ} (C : ClassList p a b h)
    (h4 : q % 4 = 3) (hi : ¬ IsSquare (p : ZMod q))
    (ψ : Fin h → ℤ) (hv : ∀ i, (2 : ℤ) ∣ (C.w i : ℤ) * ψ i - 1) :
    (∑ i, ψ i * ((ternSet (C.glue i i).S₁ (-(-(q : ℤ)))).ncard : ℤ)) % 4 = 2 := by
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  let : Fact (¬ IsSquare ((-(q : ℤ)) : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  have hp := isPrimeDiscriminant_neg_prime hq.out h4 rfl
  have hf := hp.isFundamentalDiscr
  have hc := amplitude_congruence C hn hf (chi_inert h4 hi hf) ψ hv
  obtain ⟨k,hk⟩ := odd_classNumber_of_primeDiscriminant hn hf hp
  have hne : -(q : ℤ) ≠ -4 := by omega
  rw [QuadraticOrder.card_units_of_neg _ _ hn] at hc
  simp only [neg_neg]
  split_ifs at hc <;> norm_num at hc <;> omega

section At17

open TauTrack.TernarySplit.Q17 TauTrack.GrossPrime.Q17 TauTrack.MassFormula.Level17
open TauTrack.Corners.ShaAmplitude.Level17

theorem amp17_mod_four (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q)) :
    amp17 (-(q : ℤ)) % 4 = 2 := by
  have hc := amplitude_mod_four classList17 h4 (by simpa using hi) psi17_0
    (fun i ↦ by fin_cases i <;> decide)
  have hs (i : Fin 2) : (classList17.glue i i).S₁ = S17 i := (glueAll17_spec i i).2.1
  simp_rw [hs] at hc
  exact hc

end At17

section At73

open TauTrack.TernarySplit.Q73 TauTrack.GrossPrime.Q73 TauTrack.MassFormula.Level73
open TauTrack.Corners.ShaAmplitude.Level73

theorem amp73_mod_four (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q)) :
    amp73 (-(q : ℤ)) % 4 = 2 := by
  have hc := amplitude_mod_four classList73 h4 (by simpa using hi) psi73_0
    (fun i ↦ by fin_cases i <;> decide)
  have hs (i : Fin 6) : (classList73.glue i i).S₁ = S73 i := (glueAll73_spec i i).2.1
  simp_rw [hs] at hc
  exact hc

end At73

section At89

open TauTrack.TernarySplit.Q89 TauTrack.GrossPrime.Q89 TauTrack.MassFormula.Level89
open TauTrack.Corners.ShaAmplitude.Level89

theorem amp89_mod_four (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q)) :
    amp89 (-(q : ℤ)) % 4 = 2 := by
  have hc := amplitude_mod_four classList89 h4 (by simpa using hi) psi89_0
    (fun i ↦ by fin_cases i <;> decide)
  have hs (i : Fin 8) : (classList89.glue i i).S₁ = S89 i := (glueAll89_spec i i).2.1
  simp_rw [hs] at hc
  exact hc

end At89

section At113

open TauTrack.TernarySplit.Q113 TauTrack.GrossPrime.Q113 TauTrack.MassFormula.Level113
open TauTrack.Corners.ShaAmplitude.Level113

theorem amp113_mod_four (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q)) :
    amp113 (-(q : ℤ)) % 4 = 2 := by
  have hc := amplitude_mod_four classList113 h4 (by simpa using hi) psi113_0
    (fun i ↦ by fin_cases i <;> decide)
  have hs (i : Fin 10) : (classList113.glue i i).S₁ = S113 i := (glueAll113_spec i i).2.1
  simp_rw [hs] at hc
  exact hc

end At113

end TauTrack.Corners.InertTwists
