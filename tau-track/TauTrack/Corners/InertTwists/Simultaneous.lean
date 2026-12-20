/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.PrimeTwistBSD
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# A common infinite subfamily

The same negative prime discriminant can be used at all four levels.
The residue 159 is 3 modulo 4 and a nonsquare modulo 17, 73, 89 and 113.
Dirichlet's theorem and quadratic reciprocity give unboundedly many such primes.
The Rankin–Selberg coefficient rK(p) is the local test for inertness.
-/

@[expose] public section

open WeierstrassCurve TauTrack.BSDLadder.Level17 TauTrack.Level73 TauTrack.Level89 TauTrack.Level113
open TauTrack.Corners.ShaAmplitude.Level17 TauTrack.Corners.ShaAmplitude.Level73
open TauTrack.Corners.ShaAmplitude.Level89 TauTrack.Corners.ShaAmplitude.Level113
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.S75.TwistFricke

namespace TauTrack.Corners.InertTwists

/-- The ideal count at a prime detects the inert side of the dichotomy. -/
theorem rK_zero_at_prime_iff {D : ℤ} [NeZero D.natAbs] (hf : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) :
    rK hf p = 0 ↔ chiD hf (p : ZMod D.natAbs) = -1 := by
  rw [rK, Nat.Prime.divisors hp, Finset.sum_pair hp.ne_one.symm, Nat.cast_one, map_one]
  exact add_eq_zero_iff_neg_eq.trans eq_comm

/-- At an inert prime the ideal-count sequence is invariant under multiplying
the index by p², even when the original index was already divisible by p. -/
theorem rK_scale {D : ℤ} [NeZero D.natAbs] (hf : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) (hi : chiD hf (p : ZMod D.natAbs) = -1) (m : ℕ) :
    rK hf (p^2 * m) = rK hf m := by
  have step (e : ℕ) : rK hf (p^(e+2)) = rK hf (p^e) := by
    rw [rK, rK, Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp,
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.cast_pow, map_pow, hi]
    rw [pow_succ (-1 : ℂ) (e+1)]
    ring
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨e,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hn
  rw [← mul_assoc, ← pow_add, add_comm 2 e, rK_mul hf (hc.pow_left _),
    rK_mul hf (hc.pow_left _), step]

/-- The standard presentation t = 1 and n = (q + 1)/4 uses the same field everywhere. -/
def FourAt (q : ℕ) : Prop :=
  ∃ hq : Fact q.Prime,
  let n := ((q : ℤ) + 1) / 4
  ∃ h : (1 : ℤ)^2 - 4*n = -(q : ℤ),
    letI := hq
    letI := twist_elliptic E17Q (q := q) (t := 1) (n := n) (by exact_mod_cast h)
    letI := twist_elliptic E73Q (q := q) (t := 1) (n := n) (by exact_mod_cast h)
    letI := twist_elliptic E89Q (q := q) (t := 1) (n := n) (by exact_mod_cast h)
    letI := twist_elliptic E113Q (q := q) (t := 1) (n := n) (by exact_mod_cast h)
    PrimeTwistBSD (E17Q.quadraticTwistOf 1 n) (amp17 (-(q : ℤ))) ∧
    PrimeTwistBSD (E73Q.quadraticTwistOf 1 n) (amp73 (-(q : ℤ))) ∧
    PrimeTwistBSD (E89Q.quadraticTwistOf 1 n) (amp89 (-(q : ℤ))) ∧
    PrimeTwistBSD (E113Q.quadraticTwistOf 1 n) (amp113 (-(q : ℤ)))

private theorem inert_of_residue {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 3) (hr : q ≡ 159 [MOD p])
    (hn : ∀ x : ZMod p, (159 : ZMod p) ≠ x * x) : ¬ IsSquare (p : ZMod q) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← legendreSym.eq_neg_one_iff', legendreSym.quadratic_reciprocity_one_mod_four hp4
    (by omega), legendreSym.eq_neg_one_iff', (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr]
  rintro ⟨x,hx⟩
  exact hn x (by simpa using hx)

/-- One progression suffices for all four curves. -/
theorem four_of_progression {q : ℕ} (hq : q.Prime) (hr : q ≡ 159 [MOD 49922948]) :
    FourAt q := by
  have h4 : q % 4 = 3 := Nat.ModEq.of_dvd (by decide : 4 ∣ 49922948) hr
  let n := ((q : ℤ) + 1) / 4
  have h : (1 : ℤ)^2 - 4*n = -(q : ℤ) := by unfold n; norm_num; omega
  let hq' : Fact q.Prime := ⟨hq⟩
  refine ⟨hq', h, ?_⟩
  have h17 := inert_of_residue (p := 17) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h73 := inert_of_residue (p := 73) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h89 := inert_of_residue (p := 89) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  have h113 := inert_of_residue (p := 113) (by decide) (by decide) h4
    (Nat.ModEq.of_dvd (by decide) hr) (by decide +kernel)
  exact ⟨prime_twist17 h4 (by simpa using h17) h, prime_twist73 h4 (by simpa using h73) h,
    prime_twist89 h4 (by simpa using h89) h, prime_twist113 h4 (by simpa using h113) h⟩

/-- Unboundedly many common prime twists with weak BSD, rank zero and Ш[2] trivial. -/
theorem simultaneous_prime_twists (X : ℕ) :
    ∃ q > X, q.Prime ∧ q % 4 = 3 ∧ FourAt q := by
  obtain ⟨q,hX,hp,hr⟩ := Nat.forall_exists_prime_gt_and_modEq X
    (by decide : 49922948 ≠ 0) (by decide : Nat.Coprime 159 49922948)
  exact ⟨q,hX,hp,Nat.ModEq.of_dvd (by decide : 4 ∣ 49922948) hr,four_of_progression hp hr⟩

end TauTrack.Corners.InertTwists
