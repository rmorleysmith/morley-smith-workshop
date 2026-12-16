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

/-- **F3, local conditions**: the descent conditions of `CongruentLocal` hold for `E_{pq}`,
`p ≡ q ≡ 3 (mod 8)` distinct primes. -/
theorem congruentLocal_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) : CongruentLocal (p * q) := by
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
  refine ⟨?_, ?_⟩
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

/-- **F3, rank zero**: `E_{pq}` has rank `0` for distinct primes `p ≡ q ≡ 3 (mod 8)`. -/
theorem finrank_point_congruentCurve_eq_zero_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) :
    finrank ℤ (congruentCurve (p * q)).toAffine.Point = 0 :=
  finrank_congruentCurve_eq_zero_of_local (Nat.mul_pos hp.pos hq.pos)
    (congruentLocal_of_primes_three_mod_eight hp hq hp8 hq8 hpq).1
    (congruentLocal_of_primes_three_mod_eight hp hq hp8 hq8 hpq).2

/-- **F3**: `pq` is not a congruent number for distinct primes `p ≡ q ≡ 3 (mod 8)`. -/
theorem not_isCongruentNumber_of_primes_three_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q) : ¬ IsCongruentNumber (p * q) := by
  rw [isCongruentNumber_iff_finrank_ne_zero (Nat.mul_pos hp.pos hq.pos), not_not]
  exact finrank_point_congruentCurve_eq_zero_of_primes_three_mod_eight hp hq hp8 hq8 hpq

/-! ### F4: `n = 2pq`, `p ≡ q ≡ 5 (mod 8)` -/

/-- **F4, local conditions**: the descent conditions of `CongruentLocal` hold for `E_{2pq}`,
`p ≡ q ≡ 5 (mod 8)` distinct primes. -/
theorem congruentLocal_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) : CongruentLocal (2 * p * q) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have h2p : ¬ IsSquare (2 : ZMod p) := not_isSquare_two_of_mod_eight (Or.inr hp8)
  have h2q : ¬ IsSquare (2 : ZMod q) := not_isSquare_two_of_mod_eight (Or.inr hq8)
  have hm2p : ¬ IsSquare (-2 : ZMod p) := not_isSquare_neg_two_of_mod_eight hp8
  have hm2q : ¬ IsSquare (-2 : ZMod q) := not_isSquare_neg_two_of_mod_eight hq8
  have hm1p : IsSquare (-1 : ZMod p) := isSquare_neg_one_of_mod_four (by omega)
  have hm1q : IsSquare (-1 : ZMod q) := isSquare_neg_one_of_mod_four (by omega)
  have h2p0 := two_ne_zero_zmod hp2
  have h2q0 := two_ne_zero_zmod hq2
  have hqp0 : (q : ZMod p) ≠ 0 := natCast_ne_zero_zmod_of_prime hq hpq
  have hpq0 : (p : ZMod q) ≠ 0 := natCast_ne_zero_zmod_of_prime hp hpq.symm
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hrec : IsSquare (q : ZMod p) ↔ IsSquare (p : ZMod q) :=
    ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) hq2
  have hp16 := zmod16_of_mod_eight_eq_five hp8
  have hq16 := zmod16_of_mod_eight_eq_five hq8
  have h4p : (2 : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 h2p0
  have h4q : (2 : ZMod q) ^ 2 ≠ 0 := pow_ne_zero 2 h2q0
  have h4p' : (4 : ZMod p) ≠ 0 := by
    have := mul_ne_zero h2p0 h2p0; rwa [show (2 : ZMod p) * 2 = 4 by norm_num] at this
  have h4q' : (4 : ZMod q) ≠ 0 := by
    have := mul_ne_zero h2q0 h2q0; rwa [show (2 : ZMod q) * 2 = 4 by norm_num] at this
  refine ⟨?_, ?_⟩
  · intro d _ hd hloc
    rcases nat_dvd_two_mul_prime_mul_prime hp hq (natAbs_dvd_of_dvd hd) with
      h | h | h | h | h | h | h | h <;>
      rcases Int.natAbs_eq d with hs | hs <;> rw [h] at hs <;> push_cast at hs <;> subst hs
    · simp
    · simp
    · -- `d = 2`: unit at `p`
      exact absurd hloc (not_quarticSoluble_unit p (C₀ := -2 * q ^ 2) (by push_cast; ring)
        (by norm_num) (by exact_mod_cast h2p)
        (not_isSquare_of_eq_mul hm2p (isSquare_sq' (q : ZMod p)) (pow_ne_zero 2 hqp0)
          (by push_cast; ring)))
    · -- `d = -2`: unit at `p`
      exact absurd hloc (not_quarticSoluble_unit p (C₀ := 2 * q ^ 2) (by push_cast; ring)
        (by norm_num) (by exact_mod_cast hm2p)
        (not_isSquare_of_eq_mul h2p (isSquare_sq' (q : ZMod p)) (pow_ne_zero 2 hqp0)
          (by push_cast; ring)))
    · -- `d = p`
      by_cases hA : IsSquare (q : ZMod p)
      · refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 1) (C₀ := -4 * q ^ 2) (by ring)
          (by push_cast; ring) hp0 ?_)
        exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * q) (by push_cast; exact one_ne_zero)
          (by push_cast; ring) (not_isSquare_of_eq_mul h2p hA hqp0 (by push_cast; ring))
          (not_isSquare_of_eq_mul hm2p hA hqp0 (by push_cast; ring))
      · have hB : ¬ IsSquare (p : ZMod q) := fun h ↦ hA (hrec.mpr h)
        exact absurd hloc (not_quarticSoluble_unit q (C₀ := -4 * p) (by push_cast; ring) hp0
          (by exact_mod_cast hB)
          (not_isSquare_of_eq_mul (not_isSquare_neg_of_isSquare_neg_one hm1q hB)
            (isSquare_sq' (2 : ZMod q)) h4q (by push_cast; ring)))
    · -- `d = -p`
      by_cases hA : IsSquare (q : ZMod p)
      · refine absurd hloc (not_quarticSoluble_ramified p (A₀ := -1) (C₀ := 4 * q ^ 2) (by ring)
          (by push_cast; ring) (neg_ne_zero.mpr hp0) ?_)
        exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * q)
          (by push_cast; exact neg_ne_zero.mpr one_ne_zero)
          (by push_cast; ring) (not_isSquare_of_eq_mul hm2p hA hqp0 (by push_cast; ring))
          (not_isSquare_of_eq_mul h2p hA hqp0 (by push_cast; ring))
      · have hB : ¬ IsSquare (p : ZMod q) := fun h ↦ hA (hrec.mpr h)
        exact absurd hloc (not_quarticSoluble_unit q (C₀ := 4 * p) (by push_cast; ring)
          (neg_ne_zero.mpr hp0)
          (by push_cast; exact not_isSquare_neg_of_isSquare_neg_one hm1q hB)
          (not_isSquare_of_eq_mul hB (isSquare_sq' (2 : ZMod q)) h4q (by push_cast; ring)))
    · -- `d = q`
      by_cases hA : IsSquare (p : ZMod q)
      · refine absurd hloc (not_quarticSoluble_ramified q (A₀ := 1) (C₀ := -4 * p ^ 2) (by ring)
          (by push_cast; ring) hq0 ?_)
        exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * p) (by push_cast; exact one_ne_zero)
          (by push_cast; ring) (not_isSquare_of_eq_mul h2q hA hpq0 (by push_cast; ring))
          (not_isSquare_of_eq_mul hm2q hA hpq0 (by push_cast; ring))
      · have hB : ¬ IsSquare (q : ZMod p) := fun h ↦ hA (hrec.mp h)
        exact absurd hloc (not_quarticSoluble_unit p (C₀ := -4 * q) (by push_cast; ring) hq0
          (by exact_mod_cast hB)
          (not_isSquare_of_eq_mul (not_isSquare_neg_of_isSquare_neg_one hm1p hB)
            (isSquare_sq' (2 : ZMod p)) h4p (by push_cast; ring)))
    · -- `d = -q`
      by_cases hA : IsSquare (p : ZMod q)
      · refine absurd hloc (not_quarticSoluble_ramified q (A₀ := -1) (C₀ := 4 * p ^ 2) (by ring)
          (by push_cast; ring) (neg_ne_zero.mpr hq0) ?_)
        exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * p)
          (by push_cast; exact neg_ne_zero.mpr one_ne_zero)
          (by push_cast; ring) (not_isSquare_of_eq_mul hm2q hA hpq0 (by push_cast; ring))
          (not_isSquare_of_eq_mul h2q hA hpq0 (by push_cast; ring))
      · have hB : ¬ IsSquare (q : ZMod p) := fun h ↦ hA (hrec.mp h)
        exact absurd hloc (not_quarticSoluble_unit p (C₀ := 4 * q) (by push_cast; ring)
          (neg_ne_zero.mpr hq0)
          (by push_cast; exact not_isSquare_neg_of_isSquare_neg_one hm1p hB)
          (not_isSquare_of_eq_mul hB (isSquare_sq' (2 : ZMod p)) h4p (by push_cast; ring)))
    · -- `d = 2p`
      by_cases hA : IsSquare (p : ZMod q)
      · exact absurd hloc (not_quarticSoluble_unit q (C₀ := -2 * p) (by push_cast; ring)
          (mul_ne_zero two_ne_zero hp0) (not_isSquare_of_eq_mul h2q hA hpq0 (by push_cast; ring))
          (not_isSquare_of_eq_mul hm2q hA hpq0 (by push_cast; ring)))
      · have hB : ¬ IsSquare (q : ZMod p) := fun h ↦ hA (hrec.mp h)
        refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 2) (C₀ := -2 * q ^ 2) (by ring)
          (by push_cast; ring) (mul_ne_zero two_ne_zero hp0) ?_)
        exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * q) (by push_cast; exact h2p0)
          (by push_cast; ring)
          (not_isSquare_of_eq_mul hB (isSquare_sq' (2 : ZMod p)) h4p (by push_cast; ring))
          (not_isSquare_of_eq_mul (not_isSquare_neg_of_isSquare_neg_one hm1p hB)
            (isSquare_sq' (2 : ZMod p)) h4p (by push_cast; ring))
    · -- `d = -2p`
      by_cases hA : IsSquare (p : ZMod q)
      · exact absurd hloc (not_quarticSoluble_unit q (C₀ := 2 * p) (by push_cast; ring)
          (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hp0))
          (not_isSquare_of_eq_mul hm2q hA hpq0 (by push_cast; ring))
          (not_isSquare_of_eq_mul h2q hA hpq0 (by push_cast; ring)))
      · have hB : ¬ IsSquare (q : ZMod p) := fun h ↦ hA (hrec.mp h)
        refine absurd hloc (not_quarticSoluble_ramified p (A₀ := -2) (C₀ := 2 * q ^ 2) (by ring)
          (by push_cast; ring) (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hp0)) ?_)
        exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * q)
          (by push_cast; exact neg_ne_zero.mpr h2p0) (by push_cast; ring)
          (not_isSquare_of_eq_mul (not_isSquare_neg_of_isSquare_neg_one hm1p hB)
            (isSquare_sq' (2 : ZMod p)) h4p (by push_cast; ring))
          (not_isSquare_of_eq_mul hB (isSquare_sq' (2 : ZMod p)) h4p (by push_cast; ring))
    · -- `d = 2q`
      by_cases hA : IsSquare (q : ZMod p)
      · exact absurd hloc (not_quarticSoluble_unit p (C₀ := -2 * q) (by push_cast; ring)
          (mul_ne_zero two_ne_zero hq0) (not_isSquare_of_eq_mul h2p hA hqp0 (by push_cast; ring))
          (not_isSquare_of_eq_mul hm2p hA hqp0 (by push_cast; ring)))
      · have hB : ¬ IsSquare (p : ZMod q) := fun h ↦ hA (hrec.mpr h)
        refine absurd hloc (not_quarticSoluble_ramified q (A₀ := 2) (C₀ := -2 * p ^ 2) (by ring)
          (by push_cast; ring) (mul_ne_zero two_ne_zero hq0) ?_)
        exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * p) (by push_cast; exact h2q0)
          (by push_cast; ring)
          (not_isSquare_of_eq_mul hB (isSquare_sq' (2 : ZMod q)) h4q (by push_cast; ring))
          (not_isSquare_of_eq_mul (not_isSquare_neg_of_isSquare_neg_one hm1q hB)
            (isSquare_sq' (2 : ZMod q)) h4q (by push_cast; ring))
    · -- `d = -2q`
      by_cases hA : IsSquare (q : ZMod p)
      · exact absurd hloc (not_quarticSoluble_unit p (C₀ := 2 * q) (by push_cast; ring)
          (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hq0))
          (not_isSquare_of_eq_mul hm2p hA hqp0 (by push_cast; ring))
          (not_isSquare_of_eq_mul h2p hA hqp0 (by push_cast; ring)))
      · have hB : ¬ IsSquare (p : ZMod q) := fun h ↦ hA (hrec.mpr h)
        refine absurd hloc (not_quarticSoluble_ramified q (A₀ := -2) (C₀ := 2 * p ^ 2) (by ring)
          (by push_cast; ring) (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hq0)) ?_)
        exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * p)
          (by push_cast; exact neg_ne_zero.mpr h2q0) (by push_cast; ring)
          (not_isSquare_of_eq_mul (not_isSquare_neg_of_isSquare_neg_one hm1q hB)
            (isSquare_sq' (2 : ZMod q)) h4q (by push_cast; ring))
          (not_isSquare_of_eq_mul hB (isSquare_sq' (2 : ZMod q)) h4q (by push_cast; ring))
    · -- `d = pq`: ramified at `p`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := q) (C₀ := -4 * q) (by ring)
        (by push_cast; ring) (mul_ne_zero hp0 hq0) ?_)
      exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * q) (by push_cast; exact hqp0)
        (by push_cast; ring)
        (not_isSquare_of_eq_mul h2p (isSquare_sq' (q : ZMod p)) (pow_ne_zero 2 hqp0)
          (by push_cast; ring))
        (not_isSquare_of_eq_mul hm2p (isSquare_sq' (q : ZMod p)) (pow_ne_zero 2 hqp0)
          (by push_cast; ring))
    · -- `d = -pq`: ramified at `p`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := -q) (C₀ := 4 * q) (by ring)
        (by push_cast; ring) (neg_ne_zero.mpr (mul_ne_zero hp0 hq0)) ?_)
      exact quartic_trivial_of_mul_eq_neg_sq (c := 2 * q)
        (by push_cast; exact neg_ne_zero.mpr hqp0) (by push_cast; ring)
        (not_isSquare_of_eq_mul hm2p (isSquare_sq' (q : ZMod p)) (pow_ne_zero 2 hqp0)
          (by push_cast; ring))
        (not_isSquare_of_eq_mul h2p (isSquare_sq' (q : ZMod p)) (pow_ne_zero 2 hqp0)
          (by push_cast; ring))
    · push_cast; simp
    · push_cast; simp
  · intro d hsq hpos hdvd hloc
    have hd' : d ∣ ((2 * p * q : ℕ) : ℤ) := (hsq.dvd_pow_iff_dvd two_ne_zero).mp
      (dvd_trans hdvd ⟨p * q, by push_cast; ring⟩)
    have hdabs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos.le
    rcases nat_dvd_two_mul_prime_mul_prime hp hq (natAbs_dvd_of_dvd hd') with
      h | h | h | h | h | h | h | h <;> rw [h] at hdabs <;> push_cast at hdabs <;> subst hdabs
    · rfl
    · -- `d = 2`: unit at `p`
      exact absurd hloc (not_quarticSoluble_unit p (C₀ := 8 * q ^ 2) (by push_cast; ring)
        (by norm_num) (by exact_mod_cast h2p)
        (not_isSquare_of_eq_mul h2p (isSquare_sq' (2 * (q : ZMod p)))
          (pow_ne_zero 2 (mul_ne_zero h2p0 hqp0)) (by push_cast; ring)))
    · -- `d = p`
      by_cases hA : IsSquare (q : ZMod p)
      · refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 1) (C₀ := 16 * q ^ 2) (by ring)
          (by push_cast; ring) hp0 ?_)
        have h2q' : ¬ IsSquare (2 * (q : ZMod p)) := not_isSquare_of_eq_mul h2p hA hqp0 rfl
        exact quartic_trivial_of_mul_eq_sq (c := 4 * q) (by push_cast; exact one_ne_zero)
          (by push_cast; ring)
          (not_isSquare_of_eq_mul h2q' (isSquare_sq' (2 : ZMod p)) h4p (by push_cast; ring))
      · have hB : ¬ IsSquare (p : ZMod q) := fun h ↦ hA (hrec.mpr h)
        exact absurd hloc (not_quarticSoluble_unit q (C₀ := 16 * p) (by push_cast; ring) hp0
          (by exact_mod_cast hB)
          (not_isSquare_of_eq_mul hB (isSquare_sq' (4 : ZMod q))
            (pow_ne_zero 2 h4q') (by push_cast; ring)))
    · -- `d = q`
      by_cases hA : IsSquare (p : ZMod q)
      · refine absurd hloc (not_quarticSoluble_ramified q (A₀ := 1) (C₀ := 16 * p ^ 2) (by ring)
          (by push_cast; ring) hq0 ?_)
        have h2p' : ¬ IsSquare (2 * (p : ZMod q)) := not_isSquare_of_eq_mul h2q hA hpq0 rfl
        exact quartic_trivial_of_mul_eq_sq (c := 4 * p) (by push_cast; exact one_ne_zero)
          (by push_cast; ring)
          (not_isSquare_of_eq_mul h2p' (isSquare_sq' (2 : ZMod q)) h4q (by push_cast; ring))
      · have hB : ¬ IsSquare (q : ZMod p) := fun h ↦ hA (hrec.mp h)
        exact absurd hloc (not_quarticSoluble_unit p (C₀ := 16 * q) (by push_cast; ring) hq0
          (by exact_mod_cast hB)
          (not_isSquare_of_eq_mul hB (isSquare_sq' (4 : ZMod p))
            (pow_ne_zero 2 h4p') (by push_cast; ring)))
    · -- `d = 2p`
      by_cases hA : IsSquare (p : ZMod q)
      · have h2p' : ¬ IsSquare (2 * (p : ZMod q)) := not_isSquare_of_eq_mul h2q hA hpq0 rfl
        exact absurd hloc (not_quarticSoluble_unit q (C₀ := 8 * p) (by push_cast; ring)
          (mul_ne_zero two_ne_zero hp0) (by push_cast; exact h2p')
          (not_isSquare_of_eq_mul h2p' (isSquare_sq' (2 : ZMod q)) h4q (by push_cast; ring)))
      · have hB : ¬ IsSquare (q : ZMod p) := fun h ↦ hA (hrec.mp h)
        refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 2) (C₀ := 8 * q ^ 2) (by ring)
          (by push_cast; ring) (mul_ne_zero two_ne_zero hp0) ?_)
        exact quartic_trivial_of_mul_eq_sq (c := 4 * q) (by push_cast; exact h2p0)
          (by push_cast; ring)
          (not_isSquare_of_eq_mul hB (isSquare_sq' (4 : ZMod p))
            (pow_ne_zero 2 h4p') (by push_cast; ring))
    · -- `d = 2q`
      by_cases hA : IsSquare (q : ZMod p)
      · have h2q' : ¬ IsSquare (2 * (q : ZMod p)) := not_isSquare_of_eq_mul h2p hA hqp0 rfl
        exact absurd hloc (not_quarticSoluble_unit p (C₀ := 8 * q) (by push_cast; ring)
          (mul_ne_zero two_ne_zero hq0) (by push_cast; exact h2q')
          (not_isSquare_of_eq_mul h2q' (isSquare_sq' (2 : ZMod p)) h4p (by push_cast; ring)))
      · have hB : ¬ IsSquare (p : ZMod q) := fun h ↦ hA (hrec.mpr h)
        refine absurd hloc (not_quarticSoluble_ramified q (A₀ := 2) (C₀ := 8 * p ^ 2) (by ring)
          (by push_cast; ring) (mul_ne_zero two_ne_zero hq0) ?_)
        exact quartic_trivial_of_mul_eq_sq (c := 4 * p) (by push_cast; exact h2q0)
          (by push_cast; ring)
          (not_isSquare_of_eq_mul hB (isSquare_sq' (4 : ZMod q))
            (pow_ne_zero 2 h4q') (by push_cast; ring))
    · -- `d = pq`: ramified at `p`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := q) (C₀ := 16 * q) (by ring)
        (by push_cast; ring) (mul_ne_zero hp0 hq0) ?_)
      exact quartic_trivial_of_mul_eq_sq (c := 4 * q) (by push_cast; exact hqp0)
        (by push_cast; ring)
        (not_isSquare_of_eq_mul h2p (isSquare_sq' (2 * (q : ZMod p)))
          (pow_ne_zero 2 (mul_ne_zero h2p0 hqp0)) (by push_cast; ring))
    · -- `d = 2pq`: at `2`
      refine absurd hloc (not_quarticSoluble_two (C := 8 * p * q) (by push_cast; ring)
        (mul_ne_zero (mul_ne_zero two_ne_zero hp0) hq0) ?_ ?_ ?_) <;> push_cast <;>
        rcases hp16 with h | h <;> rcases hq16 with h' | h' <;> simp only [h, h'] <;> decide

/-- **F4, rank zero**: `E_{2pq}` has rank `0` for distinct primes `p ≡ q ≡ 5 (mod 8)`. -/
theorem finrank_point_congruentCurve_eq_zero_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) :
    finrank ℤ (congruentCurve (2 * p * q)).toAffine.Point = 0 :=
  finrank_congruentCurve_eq_zero_of_local (by have := hp.pos; have := hq.pos; positivity)
    (congruentLocal_of_primes_five_mod_eight hp hq hp8 hq8 hpq).1
    (congruentLocal_of_primes_five_mod_eight hp hq hp8 hq8 hpq).2

/-- **F4**: `2pq` is not a congruent number for distinct primes `p ≡ q ≡ 5 (mod 8)`. -/
theorem not_isCongruentNumber_of_primes_five_mod_eight {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) (hpq : p ≠ q) : ¬ IsCongruentNumber (2 * p * q) := by
  rw [isCongruentNumber_iff_finrank_ne_zero (by have := hp.pos; have := hq.pos; positivity),
    not_not]
  exact finrank_point_congruentCurve_eq_zero_of_primes_five_mod_eight hp hq hp8 hq8 hpq

end TauTrack.CongruentDescent
