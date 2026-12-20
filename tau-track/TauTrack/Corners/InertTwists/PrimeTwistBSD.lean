/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TateSquare
public import TauTrack.Corners.InertTwists.TwistModels
public import TauTrack.BSDBridge.Main
import all Mathlib.Algebra.Module.Torsion.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauTrack.BSDBridge.Statements
import all TauTrack.BSDLadder.Curve17a1
import all TauTrack.Corners.InertTwists.SharpDescent
import all TauTrack.Corners.InertTwists.TateSquare
import all TauTrack.Corners.ShaAmplitude.Package
import all TauTrack.Corners.ShaAmplitude.Package113
import all TauTrack.Corners.Twists.RankZero
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Level113.Newform113
import all TauTrack.Level73.Newform73
import all TauTrack.Level89.Newform89
import all TauTrack.Szpiro.SelmerDual11

/-!
# Weak BSD and the remaining strong BSD equality for four prime-twist families

The input at level p is q prime, q ≡ 3 (mod 4), and p a nonsquare modulo q.
The same residue condition is inertness on the analytic side and a local
descent obstruction on the arithmetic side. There is no discriminant cutoff.
The strong BSD equivalence uses Nat.card, which is zero for an infinite group.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.GrossPrime TauTrack.S75.TwistFricke TauTrack.BSDBridge
open TauTrack.Corners.ShaAmplitude TauTrack.Corners.Embeddings TauTrack.Corners.Twists

namespace TauTrack.Corners.InertTwists

/-- Both rank statements, the 2-primary constraint and the exact remaining test. -/
structure PrimeTwistBSD (W : WeierstrassCurve ℚ) [W.IsElliptic] (A : ℤ) : Prop where
  weak : FormalConjectures.WeakBSD W.toAffine
  rank : Module.finrank ℤ W.toAffine.Point = 0
  sha_two : AddSubgroup.torsionBy W.sha 2 = ⊥
  odd_of_finite : Finite W.sha → Odd (Nat.card W.sha)
  nonzero : A ≠ 0
  strong_iff : FormalConjectures.StrongBSD W.toAffine ↔ shaQuotient W = (A : ℝ)^2 / 4

theorem assemble (C : AnalyticRankZeroTwist) [C.E.IsElliptic] {A : ℤ}
    (hr : CleanTwo C.E) (ha : A ≠ 0) (ht : TateSquare C.E A) : PrimeTwistBSD C.E A := by
  refine ⟨weakBSD_of_analyticRankZeroTwist C hr.1, hr.1, hr.2, ?_, ha, ?_⟩
  · intro hf
    let := Fintype.ofFinite C.E.sha
    rw [Nat.card_eq_fintype_card]
    refine Nat.not_even_iff_odd.mp fun he ↦ ?_
    obtain ⟨r, h⟩ := exists_prime_addOrderOf_dvd_card 2 (even_iff_two_dvd.mp he)
    have hm : r ∈ AddSubgroup.torsionBy C.E.sha 2 := by
      change (2 : ℕ) • r = 0
      rw [← h, addOrderOf_nsmul_eq_zero]
    rw [hr.2, AddSubgroup.mem_bot] at hm
    rw [hm, addOrderOf_zero] at h
    contradiction
  · unfold TateSquare at ht
    rw [strongBSD_iff_birchSwinnertonDyer_and_finite_sha C.E C.exists_isContinuationOn_univ, ht]
    constructor
    · rintro ⟨_, _, h⟩
      exact h
    · intro h
      have hn : Nat.card C.E.sha ≠ 0 := by
        intro hz
        have hne : (A : ℝ) ≠ 0 := by exact_mod_cast ha
        simp [shaQuotient, hz] at h
        exact (div_ne_zero (pow_ne_zero 2 hne) (by norm_num : (4 : ℝ) ≠ 0)) h.symm
      exact ⟨hr.1, Nat.finite_of_card_ne_zero hn, h⟩

variable {q : ℕ} [hq : Fact q.Prime] {t n : ℤ}

theorem chi_inert {p : ℕ} (h4 : q % 4 = 3) (hi : ¬ IsSquare (p : ZMod q))
    (hf : Int.IsFundamentalDiscr (-(q : ℤ))) :
    chiD hf (p : ZMod (-(q : ℤ)).natAbs) = -1 := by
  rw [chiD_natCast_of_neg_prime hq.out h4 rfl hf p,
    ← legendreSym_eq_eulerChi (by omega), (legendreSym.eq_neg_one_iff' q).mpr hi]
  norm_num

section At17

open TauTrack.BSDLadder.Level17 TauTrack.Corners.ShaAmplitude.Level17

/-- Weak BSD for the twist at level 17 by −q, in any integral trace and norm presentation. -/
theorem prime_twist17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    PrimeTwistBSD (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp17 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E17Q ht
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hp := isPrimeDiscriminant_neg_prime hq.out h4 rfl
  have hf := hp.isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (17 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 17) h4 (by simpa using hi) hf
  have hL := twist17_ne_zero_of_primeDiscriminant hn hf hp hχ
  have ha : amp17 (-(q : ℤ)) ≠ 0 := by
    unfold amp17
    exact_mod_cast (twist_L_ne_zero_iff_17 hn hf hχ).mp hL
  have hr : CleanTwo (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) :=
    twist17_clean h4 hi ht
  exact assemble {
    N := 17
    f := cusp17
    D := -(q : ℤ)
    hD := hf
    hL := hL
    E := E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    hcoeff := hcoeff_twist17 hf ho (not_dvd_of_chiD_17 hf hχ) h
  } hr ha (tateSquare17_prime hn hf ho hp hχ h)

end At17

section At73

open TauTrack.Level73 TauTrack.Corners.ShaAmplitude.Level73

/-- Weak BSD for the twist at level 73 by −q, in any integral trace and norm presentation. -/
theorem prime_twist73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    PrimeTwistBSD (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp73 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E73Q ht
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hp := isPrimeDiscriminant_neg_prime hq.out h4 rfl
  have hf := hp.isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (73 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 73) h4 (by simpa using hi) hf
  have hL := twist73_ne_zero_of_primeDiscriminant hn hf hp hχ
  have ha : amp73 (-(q : ℤ)) ≠ 0 := by
    unfold amp73
    exact_mod_cast (twist_L_ne_zero_iff_73 hn hf hχ).mp hL
  have hr : CleanTwo (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) :=
    (ns_twist_clean (k := -1) (p := 73) (by decide) (by decide) h4 (by simpa using hi) ht).1
  exact assemble {
    N := 73
    f := cusp73
    D := -(q : ℤ)
    hD := hf
    hL := hL
    E := E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    hcoeff := hcoeff_twist73 hf ho (not_dvd_of_chiD_73 hf hχ) h
  } hr ha (tateSquare73_prime hn hf ho hp hχ h)

end At73

section At89

open TauTrack.Level89 TauTrack.Corners.ShaAmplitude.Level89

/-- Weak BSD for the twist at level 89 by −q, in any integral trace and norm presentation. -/
theorem prime_twist89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    PrimeTwistBSD (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp89 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E89Q ht
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hp := isPrimeDiscriminant_neg_prime hq.out h4 rfl
  have hf := hp.isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (89 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 89) h4 (by simpa using hi) hf
  have hL := twist89_ne_zero_of_primeDiscriminant hn hf hp hχ
  have ha : amp89 (-(q : ℤ)) ≠ 0 := by
    unfold amp89
    exact_mod_cast (twist_L_ne_zero_iff_89 hn hf hχ).mp hL
  have hr : CleanTwo (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) :=
    (ns_twist_clean (k := 1) (p := 89) (by decide) (by decide) h4 (by simpa using hi) ht).1
  exact assemble {
    N := 89
    f := cusp89
    D := -(q : ℤ)
    hD := hf
    hL := hL
    E := E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    hcoeff := hcoeff_twist89 hf ho (not_dvd_of_chiD_89 hf hχ) h
  } hr ha (tateSquare89_prime hn hf ho hp hχ h)

end At89

section At113

open TauTrack.Level113 TauTrack.Corners.ShaAmplitude.Level113

/-- Weak BSD for the twist at level 113 by −q, in any integral trace and norm presentation. -/
theorem prime_twist113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (h : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast h)
    PrimeTwistBSD (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) (amp113 (-(q : ℤ))) := by
  have ht : (t : ℚ)^2 - 4*n = -(q : ℚ) := by exact_mod_cast h
  have := twist_elliptic E113Q ht
  have hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  have hp := isPrimeDiscriminant_neg_prime hq.out h4 rfl
  have hf := hp.isFundamentalDiscr
  have ho : -(q : ℤ) % 4 = 1 := by omega
  have hχ : chiD hf (113 : ZMod (-(q : ℤ)).natAbs) = -1 := by
    simpa using chi_inert (p := 113) h4 (by simpa using hi) hf
  have hL := twist113_ne_zero_of_primeDiscriminant hn hf hp hχ
  have ha : amp113 (-(q : ℤ)) ≠ 0 := by
    unfold amp113
    exact_mod_cast (twist_L_ne_zero_iff_113 hn hf hχ).mp hL
  have hr : CleanTwo (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) :=
    (ns_twist_clean (k := -2) (p := 113) (by decide) (by decide) h4 (by simpa using hi) ht).1
  exact assemble {
    N := 113
    f := cusp113
    D := -(q : ℤ)
    hD := hf
    hL := hL
    E := E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)
    hcoeff := hcoeff_twist113 hf ho (not_dvd_of_chiD_113 hf hχ) h
  } hr ha (tateSquare113_prime hn hf ho hp hχ h)

end At113

end TauTrack.Corners.InertTwists
