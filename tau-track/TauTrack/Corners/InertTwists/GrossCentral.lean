/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FamilyDatum
public import TauTrack.Corners.InertTwists.GlobalInput

/-!
# The Gross square for intrinsic central values

Use the same Gross Proposition 6.4 and minimal-model inputs as FamilyDatum.
The L-series identity holds independently of any Siegel tower witness.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.GrossPrime TauTrack.GrossZagier TauTrack.GrossZagier.SiegelMetaplecticBSD
open TauTrack.Corners.ShaAmplitude TauTrack.Corners.Embeddings TauTrack.Corners.Twists
open TauTrack.S75.TwistFricke (chiD)

noncomputable section

namespace TauTrack.Corners.InertTwists

def centralRatio (W : WeierstrassCurve ℚ) [W.IsElliptic] (F : ℂ → ℂ) : ℝ :=
  (F 1).re / W.minimalRealPeriod

structure GrossCentral (q : ℕ) (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) : Prop
    extends LocalFamily q W A where
  entire : ∃ F, LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ
  value : ∀ {F : ℂ → ℂ}, LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ →
    centralRatio W F = ((A / 2 : ℤ) : ℝ)^2

theorem central_of_L (C : AnalyticRankZeroTwist) [C.E.IsElliptic]
    {q : ℕ} {A : ℤ} (h : LocalFamily q C.E A)
    (hL : ModularForm.L two_pos C.F 1 =
      (C.E.minimalRealPeriod : ℂ) * (((A : ℝ) ^ 2 / 4 : ℝ) : ℂ)) :
    GrossCentral q C.E A := by
  refine ⟨h, C.exists_isContinuationOn_univ, ?_⟩
  intro F hF
  have ht : (A : ℝ) = 2 * ((A / 2 : ℤ) : ℝ) := by
    exact_mod_cast (show A = 2 * (A / 2) by have := h.mod_four; omega)
  rw [centralRatio, C.continuation_eq_L hF (Set.mem_univ 1), hL,
    ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_iff C.E.minimalRealPeriod_pos.ne', ht]
  ring

variable {q : ℕ} [hq : Fact q.Prime] {t n : ℤ}

section At17

open TauTrack.BSDLadder.Level17 TauTrack.Corners.ShaAmplitude.Level17

theorem grossCentral17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    GrossCentral q (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ))) := by
  have ht' : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast ht
  have := twist_elliptic E17Q ht'
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (17 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 17) h4 (by simpa using hi) hf
  have hP := grossProp64_17_all hn hf hχ
  have ha := (odd_twist17 h4 hi ht).nonzero
  refine @central_of_L (analytic17 hn hf ho hχ hP ht ha) this q _ (local_twist17 h4 hi ht) ?_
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

theorem grossCentral73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    GrossCentral q (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ))) := by
  have ht' : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast ht
  have := twist_elliptic E73Q ht'
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (73 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 73) h4 (by simpa using hi) hf
  have hP := grossProp64_73_all hn hf hχ
  have ha := (odd_twist73 h4 hi ht).nonzero
  refine @central_of_L (analytic73 hn hf ho hχ hP ht ha) this q _ (local_twist73 h4 hi ht) ?_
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

theorem grossCentral89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    GrossCentral q (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ))) := by
  have ht' : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast ht
  have := twist_elliptic E89Q ht'
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (89 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 89) h4 (by simpa using hi) hf
  have hP := grossProp64_89_all hn hf hχ
  have ha := (odd_twist89 h4 hi ht).nonzero
  refine @central_of_L (analytic89 hn hf ho hχ hP ht ha) this q _ (local_twist89 h4 hi ht) ?_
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

theorem grossCentral113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    GrossCentral q (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ))) := by
  have ht' : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast ht
  have := twist_elliptic E113Q ht'
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (113 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 113) h4 (by simpa using hi) hf
  have hP := grossProp64_113_all hn hf hχ
  have ha := (odd_twist113 h4 hi ht).nonzero
  refine @central_of_L (analytic113 hn hf ho hχ hP ht ha) this q _ (local_twist113 h4 hi ht) ?_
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
