/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.Level353.X0353
import TauTrack.NeumannSetzer.Family

/-!
# Modularity of `353a1` (`[1, 4, 0, 4, 17]`) via `PrimeLevelModularityInput`
-/

open UpperHalfPlane hiding I
open WeierstrassCurve ModularForm PowerSeries TauCeti TauCeti.ModularForm HeckeRing.GL2
open TauTrack.PrimeLevel TauTrack.BSDLadder.PrimeLevel TauTrack.Manin.LevelN
open TauTrack.NeumannSetzer

namespace TauTrack.Level353

private theorem fact_prime_mod_353 : Fact (Nat.Prime 353) := ⟨prime_353⟩
attribute [local instance] fact_prime_mod_353

abbrev curve353 : WeierstrassCurve ℤ := nsCurve1 (4)
noncomputable abbrev E353Q : WeierstrassCurve ℚ := nsE1 (4)
theorem hN_ns_353 : (353 : ℤ) = (4 * (4 : ℤ) + 1) ^ 2 + 64 := by norm_num
theorem Δ_curve353 : curve353.Δ = -124609 := by rw [Δ_nsCurve1 hN_ns_353]; norm_num
instance isElliptic_E353Q : E353Q.IsElliptic := isElliptic_nsE1 (4)

theorem frobeniusTrace_curve353_level : (curve353.map (Int.castRingHom (ZMod 353))).frobeniusTrace = 1 :=
  trace_level_of_split_node curve353 84 311 55 297
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem fact_p_353_2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
attribute [local instance] fact_p_353_2
theorem frobeniusTrace_curve353_2 : (curve353.map (Int.castRingHom (ZMod 2))).frobeniusTrace = -1 :=
  frobeniusTrace_eq_of_card curve353 2 (-1) (by decide +kernel)

private theorem fact_p_353_3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
attribute [local instance] fact_p_353_3
theorem frobeniusTrace_curve353_3 : (curve353.map (Int.castRingHom (ZMod 3))).frobeniusTrace = 2 :=
  frobeniusTrace_eq_of_legendre curve353 3 (by norm_num) 2 (by
    change legendreTraceZMod (17) (8) (68) 3 = 2; decide +kernel)

private theorem fact_p_353_5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
attribute [local instance] fact_p_353_5
theorem frobeniusTrace_curve353_5 : (curve353.map (Int.castRingHom (ZMod 5))).frobeniusTrace = 2 :=
  frobeniusTrace_eq_of_legendre curve353 5 (by norm_num) 2 (by
    change legendreTraceZMod (17) (8) (68) 5 = 2; decide +kernel)

private theorem fact_p_353_11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
attribute [local instance] fact_p_353_11
theorem frobeniusTrace_curve353_11 : (curve353.map (Int.castRingHom (ZMod 11))).frobeniusTrace = 4 :=
  frobeniusTrace_eq_of_legendre curve353 11 (by norm_num) 4 (by
    change legendreTraceZMod (17) (8) (68) 11 = 4; decide +kernel)

private theorem fact_p_353_59 : Fact (Nat.Prime 59) := ⟨by norm_num⟩
attribute [local instance] fact_p_353_59
theorem frobeniusTrace_curve353_59 : (curve353.map (Int.castRingHom (ZMod 59))).frobeniusTrace = -2 :=
  frobeniusTrace_eq_of_legendre curve353 59 (by norm_num) (-2) (by
    change legendreTraceZMod (17) (8) (68) 59 = -2; decide +kernel)

private theorem prime_dvd_lead_353 {p : ℕ} (hp : p.Prime) (_hN : p ≠ 353) (hd : (p : ℤ) ∣ 14018400) :
    p ∈ ({2, 3, 5, 11, 59} : Finset ℕ) := by
  have hnat : p ∣ 14018400 := Int.natCast_dvd_natCast.mp hd
  rw [show (14018400 : ℕ) = 2 ^ 5 * (3 ^ 3 * (5 ^ 2 * (11 * (59)))) by norm_num] at hnat
  have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 ∨ p = 59 := by
    have h0 : p ∣ 2 ^ 5 * (3 ^ 3 * (5 ^ 2 * (11 * (59)))) := hnat
    rcases hp.dvd_mul.mp h0 with hL | h1
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow hL))
    right
    rcases hp.dvd_mul.mp h1 with hL | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow hL))
    right
    rcases hp.dvd_mul.mp h2 with hL | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow hL))
    right
    rcases hp.dvd_mul.mp h3 with hL | h4
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)).mp hL)
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 59)).mp h4)
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · simp
  · simp

noncomputable section

def modInput353 : PrimeLevelModularityInput 353 curve353 where
  cut := cut353
  disc_exp := 2
  disc_exp_pos := by norm_num
  disc_exp_lt := by norm_num
  Δ_natAbs := by rw [Δ_curve353]; norm_num
  φ := phiInt353
  F := F353Z
  G := A353Z
  lead_c := 14018400
  coeff_φ_eq := coeff_phiInt353_eq
  coeff_F_0 := coeff_F353_zero
  coeff_F_1 := coeff_F353_one
  coeff_F_2 := coeff_F353_two
  coeff_G_0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_A353_zero
  rel := by
    refine brandt353.rel_of_scaled_rel (W := curve353) two_mul_d_dvd_R353 phiS353Z_eq_mk_R ?_
    have hb2 : curve353.b₂ = 17 := by norm_num [WeierstrassCurve.b₂]
    have hb4 : 2 * curve353.b₄ = 16 := by norm_num [WeierstrassCurve.b₄]
    have hb6 : curve353.b₆ = 68 := by norm_num [WeierstrassCurve.b₆]
    rw [hb2, hb4, hb6]
    exact rel_scaled_353
  trace_level := frobeniusTrace_curve353_level
  coeff_level := coeff_cusp353_level
  trace_bad := by
    intro p hp hbad hN
    have hmem : p ∈ ({2, 3, 5, 11, 59} : Finset ℕ) := by
      rcases hbad with rfl | hd
      · simp
      · exact prime_dvd_lead_353 hp.out hN hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rw [frobeniusTrace_curve353_2, cut353_f, qExpansion_cusp353_coeff_eq 2 (by norm_num)]
      have ha : an353.getD 2 0 = -1 := by decide
      rw [ha]
    · rw [frobeniusTrace_curve353_3, cut353_f, qExpansion_cusp353_coeff_eq 3 (by norm_num)]
      have ha : an353.getD 3 0 = 2 := by decide
      rw [ha]
    · rw [frobeniusTrace_curve353_5, cut353_f, qExpansion_cusp353_coeff_eq 5 (by norm_num)]
      have ha : an353.getD 5 0 = 2 := by decide
      rw [ha]
    · rw [frobeniusTrace_curve353_11, cut353_f, qExpansion_cusp353_coeff_eq 11 (by norm_num)]
      have ha : an353.getD 11 0 = 4 := by decide
      rw [ha]
    · rw [frobeniusTrace_curve353_59, cut353_f, qExpansion_cusp353_coeff_eq 59 (by norm_num)]
      have ha : an353.getD 59 0 = -2 := by decide
      rw [ha]

theorem modularity_E353Q (n : ℕ) : (E353Q.LFunction n : ℂ) = (qExpansion 1 cusp353).coeff n :=
  modInput353.modularity n

theorem traces353 (p : ℕ) [Fact p.Prime] :
    ((curve353.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = (qExpansion 1 cusp353).coeff p :=
  modInput353.traces p

theorem heckeT_cusp353_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := 353) 2 ℓ (res cusp353) =
      ((qExpansion 1 cusp353).coeff ℓ) • res cusp353 := by
  simpa only [cut353_f] using cut353.heckeT_prime hℓ

theorem frickeEigen_cusp353 : TauTrack.EichlerFricke.FrickeEigen cusp353 (-1) :=
  modInput353.frickeEigen_neg

end

end TauTrack.Level353
