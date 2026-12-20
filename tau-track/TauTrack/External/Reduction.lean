/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.External.BaseCurves
public import TauTrack.Corners.InertTwists.PrimeTwistBSD

/-!
# Reduction after twisting by −q

For an integral presentation t² − 4n = −q the new discriminant is q⁶Δ
and the new c₄ is q²c₄. Thus q is additive even for q = 3. At N the
minimal discriminant valuation stays fixed, but the trace changes from
1 to −1. The same character formula at good primes preserves ordinarity.
-/

@[expose] public section

open WeierstrassCurve
open TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113

namespace TauTrack.External

open TauCeti.Multiquadratic TauTrack.GrossPrime TauTrack.Corners.ShaAmplitude
open TauTrack.Corners.InertTwists TauTrack.S75.TwistFricke

/-- Reduction data for W, including the trace identity at every prime.
The trace at a singular cubic counts all its points, including the node or cusp. -/
structure TwistFacts (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    (N q : ℕ) [Fact N.Prime] [Fact q.Prime] (e : ℕ) (h4 : q % 4 = 3) : Prop where
  distinct : N ≠ q
  baseGood : ∀ (p : ℕ) [Fact p.Prime], GoodAt E p ↔ p ≠ N
  minimal : IsGlobalMinimal ℤ W
  good : ∀ (p : ℕ) [Fact p.Prime], p ≠ N → p ≠ q → GoodAt W p
  multiplicative : MultiplicativeAt W N
  nonsplit : ¬ SplitMultiplicativeAt W N
  valuation : minimalDiscVal W N = e
  valuation_eq : minimalDiscVal W N = minimalDiscVal E N
  additive : AdditiveAt W q
  twistValuation : minimalDiscVal W q = 6
  trace : ∀ (p : ℕ) [Fact p.Prime],
    ap W p = chiZ (isPrimeDiscriminant_neg_prime (Fact.out : q.Prime) h4 rfl).isFundamentalDiscr p
      * ap E p

variable {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic]
  {N q e : ℕ} [hN : Fact N.Prime] [hq : Fact q.Prime] {h4 : q % 4 = 3}

private theorem not_dvd_prime {p r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime] (h : p ≠ r) :
    ¬ (p : ℤ) ∣ (r : ℤ) :=
  fun hd => h ((Nat.prime_dvd_prime_iff_eq hp.out hr.out).mp (Int.natCast_dvd_natCast.mp hd))

namespace TwistFacts

variable (H : TwistFacts E W N q e h4) {p : ℕ} [hp : Fact p.Prime]
include H

theorem good_iff : GoodAt W p ↔ p ≠ N ∧ p ≠ q := by
  refine ⟨fun hg => ⟨?_,?_⟩, fun h => H.good p h.1 h.2⟩
  · rintro rfl
    exact ((multiplicativeAt_iff W p).mp H.multiplicative).1 hg
  · rintro rfl
    exact HasAdditiveReduction.not_hasGoodReduction (localRing p) H.additive hg

theorem additive_iff : AdditiveAt W p ↔ p = q := by
  constructor
  · intro ha
    by_contra h
    by_cases he : p = N
    · subst p
      exact ((multiplicativeAt_iff W N).mp H.multiplicative).2 ha
    exact HasAdditiveReduction.not_hasGoodReduction (localRing p) ha (H.good p he h)
  · rintro rfl
    exact H.additive

private theorem dvd_ap_iff (hpq : p ≠ q) : (p : ℤ) ∣ ap W p ↔ (p : ℤ) ∣ ap E p := by
  let hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have hχ := chiZ_sq hf hp.out (by rw [dvd_neg]; exact not_dvd_prime hpq)
  rw [H.trace]
  refine ⟨fun hd => ?_, fun hd => dvd_mul_of_dvd_right hd _⟩
  have h := dvd_mul_of_dvd_right hd (chiZ hf p)
  rwa [← mul_assoc, ← sq, hχ, one_mul] at h

/-- The character is a unit away from q, including at p = 2. -/
theorem ordinary_iff (hpq : p ≠ q) : OrdinaryAt W p ↔ OrdinaryAt E p := by
  rw [OrdinaryAt, OrdinaryAt, H.good_iff, H.baseGood, H.dvd_ap_iff hpq, and_iff_left hpq]

theorem supersingular_iff (hpq : p ≠ q) : SupersingularAt W p ↔ SupersingularAt E p := by
  rw [SupersingularAt, SupersingularAt, H.good_iff, H.baseGood, H.dvd_ap_iff hpq, and_iff_left hpq]

end TwistFacts

variable {t n : ℤ}

/-- The only input specific to characteristic two is the pair of trace
computations for the two possible norms modulo two. -/
private theorem of_twist (V : WeierstrassCurve ℤ) [(V.baseChange ℚ).IsElliptic]
    {a : ℤ} (B : BaseFacts (V.baseChange ℚ) N e a)
    (he : 0 < e) (he6 : e < 6) (hΔ : V.Δ = -((N : ℤ) ^ e))
    (h0 : ((V.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (V.map (Int.castRingHom (ZMod 2))).frobeniusTrace)
    (h1 : ((V.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(V.map (Int.castRingHom (ZMod 2))).frobeniusTrace)
    (h4 : q % 4 = 3) (hi : ¬ IsSquare (N : ZMod q)) (ht : t ^ 2 - 4*n = -(q : ℤ))
    (hW : (V.quadraticTwistOf t n).baseChange ℚ = W) :
    TwistFacts (V.baseChange ℚ) W N q e h4 := by
  have hne : N ≠ q := by
    rintro rfl
    exact hi (by simp)
  have hnq := not_dvd_prime hne
  have hqn := not_dvd_prime hne.symm
  have hNp := Nat.prime_iff_prime_int.mp hN.out
  have hqp := Nat.prime_iff_prime_int.mp hq.out
  have hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have hs : ∀ l : ℤ, Prime l → ¬ l^2 ∣ t^2 - 4*n := by
    rw [ht]
    exact not_sq_dvd_of_isFundamentalDiscr hf (by omega)
  have hm : IsGlobalMinimal ℤ W := by
    have : ((V.quadraticTwistOf t n).baseChange ℚ).IsElliptic := hW.symm ▸ ‹W.IsElliptic›
    exact hW ▸ isGlobalMinimal_quadraticTwistOf V hs
      (not_pow_six_dvd_of_eq_pow hN.out he6 (.inr hΔ))
  have hΔW : (V.quadraticTwistOf t n).Δ = (q : ℤ)^6 * -((N : ℤ)^e) := by
    rw [Δ_quadraticTwistOf, ht, hΔ, Even.neg_pow (by decide : Even 6)]
  have hv : minimalDiscVal W N = e := by
    refine minimalDiscVal_of_factor hW (hm.isMinimal (place N)) (d := -((q : ℤ)^6)) ?_ ?_
    · rw [hΔW]; ring
    · rw [dvd_neg]
      exact fun h => hnq (hNp.dvd_of_dvd_pow h)
  have htr (p : ℕ) [Fact p.Prime] :
      ap W p = chiZ hf p * ap (V.baseChange ℚ) p := by
    rw [ap_of_minimal hW (hm.isMinimal (place p)),
      ap_of_minimal (V := V) rfl (B.minimal.isMinimal (place p))]
    by_cases hp : p = 2
    · subst p
      have ht1 : t % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one t with h | h
        · obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero h
          rw [hz, mul_pow] at ht
          omega
        · exact h
      exact frobeniusTrace_two_twist V hf ht ht1 h0 h1
    exact frobeniusTrace_twist_odd V hf ht hp
  have hlevel : ap W N = -1 := by
    have hχ : chiZ hf N = -1 := by
      have h := chi_inert h4 hi hf
      rw [chiD, fundamentalDiscriminantCharCast_apply] at h
      exact_mod_cast h
    rw [htr, hχ, B.levelTrace, mul_one]
  refine ⟨hne,fun _ _ => B.good_iff,hm,?_,?_,?_,hv,hv.trans B.valuation.symm,?_,?_,htr⟩
  · intro p hp hpN hpq
    apply goodAt_of_model hW (hm.isMinimal (place p))
    rw [hΔW]
    have hpp := Nat.prime_iff_prime_int.mp hp.out
    refine hpp.not_dvd_mul (fun hd => not_dvd_prime hpq (hpp.dvd_of_dvd_pow hd)) ?_
    rw [dvd_neg]
    exact fun hd => not_dvd_prime hpN (hpp.dvd_of_dvd_pow hd)
  · rw [multiplicativeAt_iff, ← minimalDiscVal_eq_zero_iff, hv]
    exact ⟨he.ne', fun ha => by have := ap_of_additive W N ha; omega⟩
  · intro h
    have := ap_of_split W N h
    omega
  · rw [AdditiveAt, hm.hasAdditiveReduction_minimal_iff hW (place q)]
    change (V.quadraticTwistOf t n).Δ ∈ Ideal.span {(q : ℤ)} ∧
      (V.quadraticTwistOf t n).c₄ ∈ Ideal.span {(q : ℤ)}
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, hΔW, c₄_quadraticTwistOf, ht, neg_sq]
    exact ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 6 ≠ 0)) _,
      dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _⟩
  · apply minimalDiscVal_of_factor hW (hm.isMinimal (place q)) hΔW
    rw [dvd_neg]
    exact fun h => hqn (hqp.dvd_of_dvd_pow h)

open TauTrack.Corners.ShaAmplitude.Level17 in
theorem reduction17 (h4 : q % 4 = 3) (hi : ¬ IsSquare (17 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    TwistFacts E17Q (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) 17 q 4 h4 := by
  have := twist_elliptic E17Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact of_twist curve17a1 base17 (by decide) (by decide) (by rw [Δ_curve17a1]; norm_num)
    frobeniusTrace_two_twist17_zero frobeniusTrace_two_twist17_one h4 (by simpa using hi)
    ht (baseChange_twist17 t n)

open TauTrack.Corners.ShaAmplitude.Level73 in
theorem reduction73 (h4 : q % 4 = 3) (hi : ¬ IsSquare (73 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    TwistFacts E73Q (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) 73 q 2 h4 := by
  have := twist_elliptic E73Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact of_twist curve73a1 base73 (by decide) (by decide) (by rw [Δ_curve73a1]; norm_num)
    frobeniusTrace_two_twist73_zero frobeniusTrace_two_twist73_one h4 (by simpa using hi)
    ht (baseChange_twist73 t n)

open TauTrack.Corners.ShaAmplitude.Level89 in
theorem reduction89 (h4 : q % 4 = 3) (hi : ¬ IsSquare (89 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    TwistFacts E89Q (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) 89 q 2 h4 := by
  have := twist_elliptic E89Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact of_twist curve89 base89 (by decide) (by decide) (by rw [Δ_curve89]; norm_num)
    frobeniusTrace_two_twist89_zero frobeniusTrace_two_twist89_one h4 (by simpa using hi)
    ht (baseChange_twist89 t n)

open TauTrack.Corners.ShaAmplitude.Level113 in
theorem reduction113 (h4 : q % 4 = 3) (hi : ¬ IsSquare (113 : ZMod q))
    (ht : t^2 - 4*n = -(q : ℤ)) :
    letI := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
    TwistFacts E113Q (E113Q.quadraticTwistOf (t : ℚ) (n : ℚ)) 113 q 2 h4 := by
  have := twist_elliptic E113Q (q := q) (t := t) (n := n) (by exact_mod_cast ht)
  exact of_twist curve113 base113 (by decide) (by decide) (by rw [Δ_curve113]; norm_num)
    frobeniusTrace_two_twist113_zero frobeniusTrace_two_twist113_one h4 (by simpa using hi)
    ht (baseChange_twist113 t n)

end TauTrack.External
