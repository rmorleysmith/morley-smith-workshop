/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MixedQuartic
public import TauTrack.Corners.InertTwists.SharpDescent

/-!
# Prime twists of the two short models

Take u ≡ 1 mod 4, q ≡ 3 mod 4 prime, D = −q. The discriminant factor
P = u² + 64 may be prime (the Neumann–Setzer case) or the square of a
prime (u = −15, P = 17²). Inertness kills the extra two classes on opposite
sides of the isogeny in the two cases. Both products of bounds are four.
-/

@[expose] public section

open TauTrack.IsogenyBSD TauTrack.CongruentDescent

namespace TauTrack.Corners.InertTwists

variable {q p : ℕ} [hq : Fact q.Prime] {u : ℤ}

/-- A nonsquare discriminant modulo q rules out every representative divisible by q. -/
theorem unramified_rep {B C d : ℤ} (hΔ : ¬ IsSquare ((B : ZMod q) ^ 2 - 4 * C))
    (hs : Squarefree d) (hd : d ∣ (q : ℤ) ^ 2 * C) (hl : QuarticSoluble (q * B) (q ^ 2 * C : ℤ) d) :
    ¬ (q : ℤ) ∣ d := by
  rintro ⟨A, rfl⟩
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  obtain ⟨r, hr⟩ := hd
  have h : (q : ℤ) * C = A * r := by apply mul_left_cancel₀ hqz; linear_combination hr
  have hA : (A : ZMod q) ≠ 0 := by
    intro ha
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A q).mp ha
    exact (Nat.prime_iff_prime_int.mp hq.out).not_isUnit (hs q ⟨c, by rw [hc]; ring⟩)
  have hprime := Nat.prime_iff_prime_int.mp hq.out
  have hrq : (q : ℤ) ∣ r := (hprime.dvd_or_dvd (show (q : ℤ) ∣ A * r from ⟨C,h.symm⟩)).resolve_left
    (fun h ↦ hA ((ZMod.intCast_zmod_eq_zero_iff_dvd A q).mpr h))
  obtain ⟨c, rfl⟩ := hrq
  have hc : C = A * c := by apply mul_left_cancel₀ hqz; linear_combination h
  subst C
  apply exclude_ramified (A := A) (B := B) (C := c) hA _ hl
  push_cast at hΔ
  rwa [mul_assoc (4 : ZMod q)]

private theorem first_candidates (h4 : q % 4 = 3) (hu : u % 4 = 1)
    {d : ℤ} (hs : Squarefree d) (hd : d ∣ (q : ℤ) ^ 2 * (-16))
    (hl : QuarticSoluble (q * -u) (q ^ 2 * (-16) : ℤ) d) :
    d = 1 ∨ d = -1 ∨ d = q ∨ d = -(q : ℤ) := by
  have hd' : d ∣ ((2 * q : ℕ) : ℤ) :=
    (hs.dvd_pow_iff_dvd (by decide : 4 ≠ 0)).mp
      (hd.trans ⟨-(q : ℤ)^2, by push_cast; ring⟩)
  have hodd : Odd d := by
    by_contra hn
    obtain ⟨e, he⟩ := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hn)
    have heo : Odd e := by
      by_contra hen
      obtain ⟨f, hf⟩ := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hen)
      exact (by decide : ¬ IsUnit (2 : ℤ)) (hs 2 ⟨f, by rw [he,hf]; ring⟩)
    have hqo : Odd (q : ℤ) := by rw [Int.odd_iff]; omega
    have hmod : (q * -u : ℤ) % 4 = 1 := by rw [Int.mul_emod, show (-u) % 4 = 3 by omega]; omega
    exact not_exists_quartic_padic2_of_v2_one_and_a_mod_four
      (b₀ := -(q : ℤ)^2) (by ring) (hqo.pow.neg) hmod he heo (hl (Sum.inl TauTrack.IsogenyBSD.placeTwo))
  rw [Int.odd_iff] at hodd
  rcases nat_dvd_two_mul_prime hq.out (natAbs_dvd_of_dvd hd') with h|h|h|h <;> omega

private theorem dual_candidates (h4 : q % 4 = 3) (hp : p.Prime)
    (he : u ^ 2 + 64 = p ∨ u ^ 2 + 64 = (p : ℤ) ^ 2)
    {d : ℤ} (hs : Squarefree d) (hd : d ∣ (q : ℤ) ^ 2 * (u ^ 2 + 64))
    (hl : QuarticSoluble (q * (2*u)) (q ^ 2 * (u^2 + 64) : ℤ) d) :
    d = 1 ∨ d = p := by
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq.out.pos
  have hpos : 0 ≤ d := by
    by_contra! hn
    have hdisc : ((q : ℤ) * (2*u)) ^ 2 - 4 * (q ^ 2 * (u^2 + 64)) < 0 := by
      nlinarith [sq_pos_of_pos hqz]
    exact not_exists_quartic_real_of_neg_of_disc_neg hn hdisc
      (exists_quartic_real_of_infinitePlace (hl (Sum.inr Rat.infinitePlace)))
  have hΔ : ¬ IsSquare (((2*u : ℤ) : ZMod q) ^ 2 - 4 * ((u^2+64 : ℤ) : ZMod q)) := by
    have hn := not_isSquare_mul_sq (not_isSquare_neg_one_of_mod_four h4)
      (pow_ne_zero 4 (two_ne_zero_zmod (p := q) (by omega)))
    push_cast
    convert hn using 2
    ring
  have hn := unramified_rep hΔ hs hd hl
  have hd' : d ∣ ((p * q : ℕ) : ℤ) :=
    (hs.dvd_pow_iff_dvd two_ne_zero).mp (hd.trans (by
      rcases he with h|h <;> rw [h]
      · exact ⟨p, by push_cast; ring⟩
      · exact ⟨1, by push_cast; ring⟩))
  rcases nat_dvd_prime_mul_prime hp hq.out (natAbs_dvd_of_dvd hd') with h|h|h|h
  · omega
  · omega
  · exact (hn ⟨1, by omega⟩).elim
  · exact (hn ⟨p, by rw [mul_comm, ← Nat.cast_mul]; omega⟩).elim

abbrev lhsA (u : ℤ) (q : ℕ) : ℤ := q * -u
abbrev lhsB (q : ℕ) : ℤ := (q : ℤ) ^ 2 * (-16)

theorem lhsB_ne (q : ℕ) [h : Fact q.Prime] : lhsB q ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.out.ne_zero)) (by decide)

theorem disc_ne (u : ℤ) (q : ℕ) [h : Fact q.Prime] : lhsA u q ^ 2 - 4 * lhsB q ≠ 0 := by
  have hp : (0 : ℤ) < q := by exact_mod_cast h.out.pos
  unfold lhsA lhsB
  nlinarith [sq_nonneg ((q : ℤ) * -u), sq_pos_of_pos hp]

/-- For prime P the two candidate sets have sizes at most 2 and 2.
For P = p² the bounds are 4 and 1. Both curves have rank zero and trivial Ш[2]. -/
theorem prime_twist_pair (h4 : q % 4 = 3) (hu : u % 4 = 1) (hp : p.Prime)
    (hi : ¬ IsSquare (p : ZMod q)) (he : u ^ 2 + 64 = p ∨ u ^ 2 + 64 = (p : ℤ) ^ 2) :
    letI := isElliptic_twoTorsionCurveQ (lhsB_ne q) (disc_ne u q)
    letI := isElliptic_twoIsogenyTarget (lhsB_ne q) (disc_ne u q)
    CleanTwo (twoTorsionCurveQ (lhsA u q) (lhsB q)) ∧
    CleanTwo (twoIsogenyTarget (lhsA u q) (lhsB q)) := by
  have hqz : (0 : ℚ) < q := by exact_mod_cast hq.out.pos
  have hn : ¬ IsSquare (lhsB q : ℚ) := by
    rintro ⟨x, hx⟩
    unfold lhsB at hx
    push_cast at hx
    nlinarith [sq_pos_of_pos hqz, sq_nonneg x]
  have hdisc : lhsA u q ^ 2 - 4 * lhsB q = (q : ℤ) ^ 2 * (u^2 + 64) := by
    unfold lhsA lhsB; ring
  have hdual : -2 * lhsA u q = (q : ℤ) * (2*u) := by unfold lhsA; ring
  rcases he with he|he
  · apply sharp_descent _ _ (lhsB_ne q) (disc_ne u q) hn {1,-1} {1,(p : ℤ)}
    · intro d hs _ hd hl
      have hΔ : ¬ IsSquare (((-u : ℤ) : ZMod q) ^ 2 - 4 * ((-16 : ℤ) : ZMod q)) := by
        rw [show (((-u : ℤ) : ZMod q) ^ 2 - 4 * ((-16 : ℤ) : ZMod q)) =
          ((u ^ 2 + 64 : ℤ) : ZMod q) by push_cast; ring, he]
        simpa using hi
      have hnd := unramified_rep hΔ hs hd hl
      rcases first_candidates h4 hu hs hd hl with h|h|h|h
      · simp [h]
      · simp [h]
      · exact (hnd (by rw [h])).elim
      · exact (hnd (by rw [h]; simp)).elim
    · intro d hs _ hd hl
      rw [hdisc] at hd
      rw [hdisc, hdual] at hl
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        dual_candidates h4 hp (Or.inl he) hs hd hl
    · have hne : (1 : ℤ) ≠ p := by have := hp.two_le; omega
      simp [Finset.card_pair hne]
  · apply sharp_descent _ _ (lhsB_ne q) (disc_ne u q) hn {1,-1,(q : ℤ),-(q : ℤ)} {1}
    · intro d hs _ hd hl
      simpa only [Finset.mem_insert, Finset.mem_singleton] using first_candidates h4 hu hs hd hl
    · intro d hs _ hd hl
      rw [hdisc] at hd
      rw [hdisc, hdual] at hl
      rcases dual_candidates h4 hp (Or.inr he) hs hd hl with rfl|rfl
      · simp
      rw [he, sq (p : ℤ)] at hl
      have hi' : ¬ IsSquare ((p : ℤ) : ZMod q) := by simpa using hi
      exact (exclude_unit hi' hi' hl).elim
    · rw [Finset.card_singleton, mul_one]
      have h1 := Finset.card_insert_le (1 : ℤ) ({-1,(q : ℤ),-(q : ℤ)} : Finset ℤ)
      have h2 := Finset.card_insert_le (-1 : ℤ) ({(q : ℤ),-(q : ℤ)} : Finset ℤ)
      have h3 := Finset.card_insert_le (q : ℤ) ({-(q : ℤ)} : Finset ℤ)
      rw [Finset.card_singleton] at h3
      omega

end TauTrack.Corners.InertTwists
