/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MetaplecticTwists
public import TauTrack.Corners.ShaAmplitude.TwistDatum

/-!
# Rank-zero Siegel–metaplectic data for the four families

Extend ShaAmplitude.Level11.twistDatum11. The same Γ₁ to Γ₀ comparison
works for any analytic twist certificate with a period-times-square value.
The four constructors use the all-discriminant embedding counts for Gross
(1987), Proposition 6.4. Their only additional input is the actual rank-zero
tower at the twisted level. Apply FamilyData.matches_iff_selmer to the result.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.GrossPrime TauTrack.GrossZagier TauTrack.GrossZagier.SiegelMetaplecticBSD
open TauTrack.Corners.ShaAmplitude TauTrack.Corners.Embeddings TauTrack.Corners.Twists
open TauTrack.S75.TwistFricke (chiD)

noncomputable section

namespace TauTrack.Corners.InertTwists

def squareDatum (C : AnalyticRankZeroTwist) [C.E.IsElliptic]
    {A : ℤ} (ha : A ≠ 0)
    (hL : ModularForm.L two_pos C.F 1 =
      (C.E.minimalRealPeriod : ℂ) * (((A : ℝ) ^ 2 / 4 : ℝ) : ℂ))
    (w : RankZeroSiegelMetaplecticBSD (C.N * C.D.natAbs ^ 2) (twistChiD0 C.hD C.f)) :
    SiegelMetaplecticBSDDatum C.E where
  N := C.N * C.D.natAbs ^ 2
  neZero_N := inferInstance
  f := twistChiD0 C.hD C.f
  modularity m := by
    rw [qExpansion_twistChiD0]
    exact C.coeff_F m
  r_aut := 0
  Q_aut := C.E.minimalRealPeriod * ((A : ℝ) ^ 2 / 4)
  Q_aut_pos := by
    have hp := C.E.minimalRealPeriod_pos
    have hn : (A : ℝ) ≠ 0 := by exact_mod_cast ha
    positivity
  analyticOrderAt_eq := by
    rw [Level11.L_twistChiD0_eq C, Nat.cast_zero,
      ((CuspForm.differentiable_L two_pos _).analyticAt 1).analyticOrderAt_eq_zero]
    exact C.hL
  leadingCoeff_eq := by
    rw [Level11.L_twistChiD0_eq C, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, hL, Complex.ofReal_mul]
  towerWitness := w

variable {q : ℕ} [hq : Fact q.Prime] {t n : ℤ}

section At17

open TauTrack.BSDLadder.Level17 TauTrack.Corners.ShaAmplitude.Level17

def primeDatum17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ))
    (w : RankZeroSiegelMetaplecticBSD (17 * (-(q : ℤ)).natAbs ^ 2)
      (twistChiD0 (isPrimeDiscriminant_neg_prime (D := -(q : ℤ)) hq.out h4 rfl).isFundamentalDiscr cusp17)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    SiegelMetaplecticBSDDatum (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have ht' : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast ht
  have := twist_elliptic E17Q ht'
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (17 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 17) h4 (by simpa using hi) hf
  have hP := grossProp64_17_all hn hf hχ
  have ha := (odd_twist17 h4 hi ht).nonzero
  refine @squareDatum (analytic17 hn hf ho hχ hP ht ha) this _ ha ?_ w
  have hC := isGlobalMinimal_twist17 (t := t) (n := n)
    (fun p hp ↦ ht ▸ not_sq_dvd_of_isFundamentalDiscr hf ho p hp)
  let G := inputs17 hn hf hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast ht) hC
  have hv : G.kappa * G.t ^ 2 * G.lambda = (amp17 (-(q : ℤ)) : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs17 hn hf hχ hP ht hC
  rw [← hv]
  push_cast
  exact G.L_twist_eq

end At17

section At73

open TauTrack.Level73 TauTrack.Corners.ShaAmplitude.Level73

def primeDatum73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ))
    (w : RankZeroSiegelMetaplecticBSD (73 * (-(q : ℤ)).natAbs ^ 2)
      (twistChiD0 (isPrimeDiscriminant_neg_prime (D := -(q : ℤ)) hq.out h4 rfl).isFundamentalDiscr cusp73)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    SiegelMetaplecticBSDDatum (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have ht' : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast ht
  have := twist_elliptic E73Q ht'
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (73 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 73) h4 (by simpa using hi) hf
  have hP := grossProp64_73_all hn hf hχ
  have ha := (odd_twist73 h4 hi ht).nonzero
  refine @squareDatum (analytic73 hn hf ho hχ hP ht ha) this _ ha ?_ w
  have hC := isGlobalMinimal_twist73 (t := t) (n := n)
    (fun p hp ↦ ht ▸ not_sq_dvd_of_isFundamentalDiscr hf ho p hp)
  let G := inputs73 hn hf hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast ht) hC
  have hv : G.kappa * G.t ^ 2 * G.lambda = (amp73 (-(q : ℤ)) : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs73 hn hf hχ hP ht hC
  rw [← hv]
  push_cast
  exact G.L_twist_eq

end At73

section At89

open TauTrack.Level89 TauTrack.Corners.ShaAmplitude.Level89

def primeDatum89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ))
    (w : RankZeroSiegelMetaplecticBSD (89 * (-(q : ℤ)).natAbs ^ 2)
      (twistChiD0 (isPrimeDiscriminant_neg_prime (D := -(q : ℤ)) hq.out h4 rfl).isFundamentalDiscr cusp89)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    SiegelMetaplecticBSDDatum (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have ht' : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast ht
  have := twist_elliptic E89Q ht'
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (89 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 89) h4 (by simpa using hi) hf
  have hP := grossProp64_89_all hn hf hχ
  have ha := (odd_twist89 h4 hi ht).nonzero
  refine @squareDatum (analytic89 hn hf ho hχ hP ht ha) this _ ha ?_ w
  have hC := isGlobalMinimal_twist89 (t := t) (n := n)
    (fun p hp ↦ ht ▸ not_sq_dvd_of_isFundamentalDiscr hf ho p hp)
  let G := inputs89 hn hf hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast ht) hC
  have hv : G.kappa * G.t ^ 2 * G.lambda = (amp89 (-(q : ℤ)) : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs89 hn hf hχ hP ht hC
  rw [← hv]
  push_cast
  exact G.L_twist_eq

end At89

section At113

open TauTrack.Level113 TauTrack.Corners.ShaAmplitude.Level113

def primeDatum113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ))
    (w : RankZeroSiegelMetaplecticBSD (113 * (-(q : ℤ)).natAbs ^ 2)
      (twistChiD0 (isPrimeDiscriminant_neg_prime (D := -(q : ℤ)) hq.out h4 rfl).isFundamentalDiscr cusp113)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    SiegelMetaplecticBSDDatum (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have ht' : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast ht
  have := twist_elliptic E113Q ht'
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (113 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 113) h4 (by simpa using hi) hf
  have hP := grossProp64_113_all hn hf hχ
  have ha := (odd_twist113 h4 hi ht).nonzero
  refine @squareDatum (analytic113 hn hf ho hχ hP ht ha) this _ ha ?_ w
  have hC := isGlobalMinimal_twist113 (t := t) (n := n)
    (fun p hp ↦ ht ▸ not_sq_dvd_of_isFundamentalDiscr hf ho p hp)
  let G := inputs113 hn hf hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast ht) hC
  have hv : G.kappa * G.t ^ 2 * G.lambda = (amp113 (-(q : ℤ)) : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs113 hn hf hχ hP ht hC
  rw [← hv]
  push_cast
  exact G.L_twist_eq

end At113

end TauTrack.Corners.InertTwists
