/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.RankFamilies

/-!
# Rank zero for `n = pq`, `p ≡ q ≡ 3 (mod 8)`, and `n = 2pq`, `p ≡ q ≡ 5 (mod 8)`

**F3** (`finrank_point_congruentCurve_eq_zero_of_primes_three_mod_eight`): on `E_{pq}` the classes
`±p, ±q` are obstructed at `2` (`N² = pM⁴ - pq²e⁴` forces `v₂(N²) = 3` or a non-square unit
modulo `16`); on `E_{0,4p²q²}` every `d ≠ 1` is obstructed at `p` or `q` (`(-1/p) = (2/p) = -1`).

**F4** (`finrank_point_congruentCurve_eq_zero_of_primes_five_mod_eight`): `(2/p) = (-2/p) = -1`,
`(-1/p) = 1`, and by quadratic reciprocity `(p/q) = (q/p)`. The classes `±2, ±pq` (resp.
`2, pq`) are obstructed at `p` whatever `(p/q)`; the classes `±p, ±q, ±2p, ±2q` (resp.
`p, q, 2p, 2q`) are obstructed at `p` or at `q` according as `(p/q) = 1` or `-1`; `d = 4pq/2` on the
second curve is obstructed at `2`.
-/

open Module TauTrack.GrossZagier.TunnellCongruentNumber

namespace TauTrack.CongruentDescent

/-- `x = u s` with `u` a non-square and `s` a non-zero square: `x` is a non-square. -/
theorem not_isSquare_of_eq_mul {p : ℕ} [Fact p.Prime] {x u s : ZMod p} (hu : ¬ IsSquare u)
    (hs : IsSquare s) (hs0 : s ≠ 0) (hx : x = u * s) : ¬ IsSquare x := by
  rw [hx, mul_comm]; exact not_isSquare_mul_of_isSquare hs hs0 hu

theorem isSquare_sq' {R : Type*} [Monoid R] (t : R) : IsSquare (t ^ 2) := ⟨t, sq t⟩

/-! ### F3: `n = pq`, `p ≡ q ≡ 3 (mod 8)` -/

/-- **F3, rank zero**: `E_{pq}` has rank `0` for distinct primes `p ≡ q ≡ 3 (mod 8)`. -/
theorem finrank_point_congruentCurve_eq_zero_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    finrank ℤ (congruentCurve (p * q)).toAffine.Point = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have h2p : ¬ IsSquare (2 : ZMod p) := not_isSquare_two_of_mod_eight (Or.inl hp8)
  have hm1p : ¬ IsSquare (-1 : ZMod p) := not_isSquare_neg_one_of_mod_four (by omega)
  have hm1q : ¬ IsSquare (-1 : ZMod q) := not_isSquare_neg_one_of_mod_four (by omega)
  have h2p0 := two_ne_zero_zmod hp2
  have h2q0 := two_ne_zero_zmod hq2
  have hqp0 : (q : ZMod p) ≠ 0 := natCast_ne_zero_zmod_of_prime hq hpq
  have hpq0 : (p : ZMod q) ≠ 0 := natCast_ne_zero_zmod_of_prime hp hpq.symm
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hp16 := zmod16_of_mod_eight_eq_three hp8
  have hq16 := zmod16_of_mod_eight_eq_three hq8
  -- `-(A₀C₀) = -(2t)²` with `t ≠ 0`: the ramified criterion at a prime `≡ 3 (mod 4)`
  have hram_p : ∀ x : ZMod p, x = -1 * (2 * (q : ZMod p)) ^ 2 → ¬ IsSquare x := fun x hx ↦
    not_isSquare_of_eq_mul hm1p (isSquare_sq' _) (pow_ne_zero 2 (mul_ne_zero h2p0 hqp0)) hx
  have hram_q : ∀ x : ZMod q, x = -1 * (2 * (p : ZMod q)) ^ 2 → ¬ IsSquare x := fun x hx ↦
    not_isSquare_of_eq_mul hm1q (isSquare_sq' _) (pow_ne_zero 2 (mul_ne_zero h2q0 hpq0)) hx
  refine finrank_congruentCurve_eq_zero_of_local (Nat.mul_pos hp.pos hq.pos) ?_ ?_
  · intro d _ hd hloc
    rcases nat_dvd_prime_mul_prime hp hq (natAbs_dvd_of_dvd hd) with h | h | h | h <;>
      rcases Int.natAbs_eq d with hs | hs <;> rw [h] at hs <;> push_cast at hs <;> subst hs
    · simp
    · simp
    · -- `d = p`: at `2`
      refine absurd hloc (not_quarticSoluble_two (C := -(p * q ^ 2)) (by push_cast; ring) hp0
        ?_ ?_ ?_) <;> push_cast <;>
        rcases hp16 with h | h <;> rcases hq16 with h' | h' <;> simp only [h, h'] <;> decide
    · -- `d = -p`: at `2`
      refine absurd hloc (not_quarticSoluble_two (C := p * q ^ 2) (by push_cast; ring)
        (neg_ne_zero.mpr hp0) ?_ ?_ ?_) <;> push_cast <;>
        rcases hp16 with h | h <;> rcases hq16 with h' | h' <;> simp only [h, h'] <;> decide
    · -- `d = q`: at `2`
      refine absurd hloc (not_quarticSoluble_two (C := -(q * p ^ 2)) (by push_cast; ring) hq0
        ?_ ?_ ?_) <;> push_cast <;>
        rcases hp16 with h | h <;> rcases hq16 with h' | h' <;> simp only [h, h'] <;> decide
    · -- `d = -q`: at `2`
      refine absurd hloc (not_quarticSoluble_two (C := q * p ^ 2) (by push_cast; ring)
        (neg_ne_zero.mpr hq0) ?_ ?_ ?_) <;> push_cast <;>
        rcases hp16 with h | h <;> rcases hq16 with h' | h' <;> simp only [h, h'] <;> decide
    · push_cast; simp
    · push_cast; simp
  · intro d hsq hpos hdvd hloc
    have hd' : d ∣ ((2 * p * q : ℕ) : ℤ) := by
      rw [show ((2 * p * q : ℕ) : ℤ) = 2 * ((p * q : ℕ) : ℤ) by push_cast; ring]; exact hdvd
    have hdabs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos.le
    rcases nat_dvd_two_mul_prime_mul_prime hp hq (natAbs_dvd_of_dvd hd') with
      h | h | h | h | h | h | h | h <;> rw [h] at hdabs <;> push_cast at hdabs <;> subst hdabs
    · rfl
    · -- `d = 2`: unit at `p`
      exact absurd hloc (not_quarticSoluble_unit p (C₀ := 2 * q ^ 2) (by push_cast; ring)
        (by norm_num) (by exact_mod_cast h2p)
        (not_isSquare_of_eq_mul h2p (isSquare_sq' (q : ZMod p)) (pow_ne_zero 2 hqp0)
          (by push_cast; ring)))
    · -- `d = p`: ramified at `p`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 1) (C₀ := 4 * q ^ 2) (by ring)
        (by push_cast; ring) hp0 ?_)
      exact quartic_trivial_of_not_isSquare_neg_mul (hram_p _ (by push_cast; ring))
    · -- `d = q`: ramified at `q`
      refine absurd hloc (not_quarticSoluble_ramified q (A₀ := 1) (C₀ := 4 * p ^ 2) (by ring)
        (by push_cast; ring) hq0 ?_)
      exact quartic_trivial_of_not_isSquare_neg_mul (hram_q _ (by push_cast; ring))
    · -- `d = 2p`: ramified at `p`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 2) (C₀ := 2 * q ^ 2) (by ring)
        (by push_cast; ring) (mul_ne_zero two_ne_zero hp0) ?_)
      exact quartic_trivial_of_not_isSquare_neg_mul (hram_p _ (by push_cast; ring))
    · -- `d = 2q`: ramified at `q`
      refine absurd hloc (not_quarticSoluble_ramified q (A₀ := 2) (C₀ := 2 * p ^ 2) (by ring)
        (by push_cast; ring) (mul_ne_zero two_ne_zero hq0) ?_)
      exact quartic_trivial_of_not_isSquare_neg_mul (hram_q _ (by push_cast; ring))
    · -- `d = pq`: ramified at `p`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := q) (C₀ := 4 * q) (by ring)
        (by push_cast; ring) (mul_ne_zero hp0 hq0) ?_)
      exact quartic_trivial_of_not_isSquare_neg_mul (hram_p _ (by push_cast; ring))
    · -- `d = 2pq`: ramified at `p`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 2 * q) (C₀ := 2 * q) (by ring)
        (by push_cast; ring) (mul_ne_zero (mul_ne_zero two_ne_zero hp0) hq0) ?_)
      exact quartic_trivial_of_not_isSquare_neg_mul (hram_p _ (by push_cast; ring))

/-- **F3**: `pq` is not a congruent number for distinct primes `p ≡ q ≡ 3 (mod 8)`. -/
theorem not_isCongruentNumber_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) : ¬ IsCongruentNumber (p * q) := by
  rw [isCongruentNumber_iff_finrank_ne_zero (Nat.mul_pos hp.pos hq.pos), not_not]
  exact finrank_point_congruentCurve_eq_zero_of_primes_three_mod_eight hp hq hp8 hq8 hpq

end TauTrack.CongruentDescent
