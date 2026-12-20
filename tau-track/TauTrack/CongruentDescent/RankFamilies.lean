/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.CongruentDescent.CongruentRank
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Rank zero for four families of congruent-number curves

For `p, q` primes (Genocchi 1855, recalled), `E_n : y² = x³ - n²x` has rank `0`, so `n` is not a
congruent number, for

* **F1** `n = p`, `p ≡ 3 (mod 8)`;
* **F2** `n = 2p`, `p ≡ 5 (mod 8)`;
* **F3** `n = pq`, `p ≡ q ≡ 3 (mod 8)`, `p ≠ q`;
* **F4** `n = 2pq`, `p ≡ q ≡ 5 (mod 8)`, `p ≠ q`.

Each proof feeds `finrank_congruentCurve_eq_zero_of_local` with a local obstruction for every
squarefree divisor other than those coming from torsion: on `E_n` (quartics
`N² = dM⁴ - (n²/d)e⁴`, `d ∣ n`) and on `E_{0,4n²}` (quartics `N² = dM⁴ + (4n²/d)e⁴`, `0 < d ∣ 2n`).
The obstructions used, with `ℓ` an odd prime dividing `n`:

* `ℓ ∤ d` (`not_quarticSoluble_unit`): `d` and `b/(dℓ²)` both non-squares modulo `ℓ`;
* `ℓ ∣ d` (`not_quarticSoluble_ramified`): the reduced form `A₀x⁴ + C₀y⁴` anisotropic modulo `ℓ`;
* at `2` (`not_quarticSoluble_two`): residues modulo `16`, only for `d = ±p, ±q` in F3 and for
  `d = 2n` on the second curve in F2 and F4.

The residue symbols come from Mathlib: `(2/p)`, `(-2/p)`, `(-1/p)` and quadratic reciprocity.
-/

@[expose] public section

open Module TauTrack.GrossZagier.TunnellCongruentNumber

namespace TauTrack.CongruentDescent

/-! ### Residues -/

section Residues

variable {p : ℕ} [hp : Fact p.Prime]

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')

theorem natCast_ne_zero_zmod_of_prime {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) : (q : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp h)

theorem not_isSquare_two_of_mod_eight (h8 : p % 8 = 3 ∨ p % 8 = 5) : ¬ IsSquare (2 : ZMod p) :=
  fun h ↦ by have := (ZMod.exists_sq_eq_two_iff (by omega)).mp h; omega

theorem not_isSquare_neg_one_of_mod_four (h4 : p % 4 = 3) : ¬ IsSquare (-1 : ZMod p) :=
  fun h ↦ ZMod.exists_sq_eq_neg_one_iff.mp h h4

theorem not_isSquare_neg_two_of_mod_eight (h8 : p % 8 = 5) : ¬ IsSquare (-2 : ZMod p) :=
  fun h ↦ by have := (ZMod.exists_sq_eq_neg_two_iff (by omega)).mp h; omega

theorem isSquare_neg_one_of_mod_four (h4 : p % 4 = 1) : IsSquare (-1 : ZMod p) :=
  ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)

/-- A non-square times a non-zero square is a non-square (cast form). -/
theorem not_isSquare_mul_sq' {x k : ZMod p} (hx : ¬ IsSquare x) (hk : k ≠ 0) :
    ¬ IsSquare (k ^ 2 * x) := by
  rw [mul_comm]; exact not_isSquare_mul_sq hx hk

/-- If `-1` is a square, `x` is a square iff `-x` is. -/
theorem not_isSquare_neg_of_isSquare_neg_one {x : ZMod p} (h : IsSquare (-1 : ZMod p))
    (hx : ¬ IsSquare x) : ¬ IsSquare (-x) := by
  rintro ⟨r, hr⟩
  obtain ⟨i, hi⟩ := h
  exact hx ⟨i * r, by linear_combination -hr + r * r * hi⟩

/-- A non-zero square times a non-square is a non-square. -/
theorem not_isSquare_mul_of_isSquare {x y : ZMod p} (hx : IsSquare x) (hx0 : x ≠ 0)
    (hy : ¬ IsSquare y) : ¬ IsSquare (x * y) := by
  rintro ⟨r, hr⟩
  obtain ⟨s, rfl⟩ := hx
  have hs : s ≠ 0 := by rintro rfl; exact hx0 (by ring)
  exact hy ⟨r / s, by field_simp; linear_combination hr⟩

end Residues

theorem zmod16_of_mod_eight_eq_three {p : ℕ} (h : p % 8 = 3) :
    (p : ZMod 16) = 3 ∨ (p : ZMod 16) = 11 := by
  rw [← ZMod.natCast_mod p 16]
  rcases (by omega : p % 16 = 3 ∨ p % 16 = 11) with h' | h' <;> rw [h'] <;> simp

theorem zmod16_of_mod_eight_eq_five {p : ℕ} (h : p % 8 = 5) :
    (p : ZMod 16) = 5 ∨ (p : ZMod 16) = 13 := by
  rw [← ZMod.natCast_mod p 16]
  rcases (by omega : p % 16 = 5 ∨ p % 16 = 13) with h' | h' <;> rw [h'] <;> simp

/-! ### Divisors -/

theorem nat_dvd_mul_prime {a m p : ℕ} (hp : p.Prime) (h : a ∣ m * p) :
    ∃ b, b ∣ m ∧ (a = b ∨ a = b * p) := by
  obtain ⟨b, c, hb, hc, rfl⟩ := Nat.dvd_mul.mp h
  rcases hp.eq_one_or_self_of_dvd _ hc with rfl | rfl
  · exact ⟨b, hb, Or.inl (mul_one b)⟩
  · exact ⟨b, hb, Or.inr rfl⟩

theorem nat_dvd_two_mul_prime {p a : ℕ} (hp : p.Prime) (h : a ∣ 2 * p) :
    a = 1 ∨ a = 2 ∨ a = p ∨ a = 2 * p := by
  obtain ⟨b, hb, hab⟩ := nat_dvd_mul_prime hp h
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ hb with rfl | rfl <;> omega

theorem nat_dvd_prime_mul_prime {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (h : a ∣ p * q) :
    a = 1 ∨ a = p ∨ a = q ∨ a = p * q := by
  obtain ⟨b, hb, hab⟩ := nat_dvd_mul_prime hq h
  rcases hp.eq_one_or_self_of_dvd _ hb with rfl | rfl <;> omega

theorem nat_dvd_two_mul_prime_mul_prime {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : a ∣ 2 * p * q) : a = 1 ∨ a = 2 ∨ a = p ∨ a = q ∨ a = 2 * p ∨ a = 2 * q ∨ a = p * q ∨
      a = 2 * p * q := by
  obtain ⟨b, hb, hab⟩ := nat_dvd_mul_prime hq h
  rcases nat_dvd_two_mul_prime hp hb with rfl | rfl | rfl | rfl <;> omega

/-- `d ∣ m` in `ℤ` gives `|d| ∣ m` in `ℕ`. -/
theorem natAbs_dvd_of_dvd {d : ℤ} {m : ℕ} (h : d ∣ (m : ℤ)) : d.natAbs ∣ m := by
  have := Int.natAbs_dvd_natAbs.mpr h
  simpa using this

/-! ### F1: `n = p`, `p ≡ 3 (mod 8)` -/

/-- **F1, local conditions**: the descent conditions of `CongruentLocal` hold for `E_p`,
`p ≡ 3 (mod 8)` prime. -/
theorem congruentLocal_of_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    CongruentLocal p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h2 : ¬ IsSquare (2 : ZMod p) := not_isSquare_two_of_mod_eight (Or.inl h8)
  have hm1 : ¬ IsSquare (-1 : ZMod p) := not_isSquare_neg_one_of_mod_four (by omega)
  have h2ne := two_ne_zero_zmod hp2
  have hm4 : ¬ IsSquare (-4 : ZMod p) := by
    have := not_isSquare_mul_sq hm1 h2ne
    rwa [show (-1 : ZMod p) * 2 ^ 2 = -4 by ring] at this
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨fun d _ hd _ ↦ int_dvd_prime hp hd, ?_⟩
  intro d _ hpos hdvd hloc
  obtain ⟨d₁, d₂, h₁, h₂, hd⟩ := int_dvd_mul_of_pos (m := 2) (k := p) (by exact_mod_cast hdvd)
  rcases hd with hd | hd
  swap
  · exfalso; have : (0 : ℤ) ≤ d₁ * d₂ := by positivity
    omega
  rcases Nat.prime_two.eq_one_or_self_of_dvd _ h₁ with e₁ | e₁ <;>
    rcases hp.eq_one_or_self_of_dvd _ h₂ with e₂ | e₂ <;> rw [e₁, e₂] at hd <;> norm_num at hd <;>
    subst hd
  · rfl
  · -- `d = p`: ramified at `p`, `x⁴ + 4y⁴` anisotropic
    exfalso
    refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 1) (C₀ := 4) (by ring) (by ring) hp0 ?_)
    push_cast
    exact quartic_trivial_of_not_isSquare_neg_mul (by rwa [show -((1 : ZMod p) * 4) = -4 by ring])
  · -- `d = 2`: unit at `p`
    exfalso
    exact absurd hloc (not_quarticSoluble_unit p (C₀ := 2) (by ring) (by norm_num)
      (by exact_mod_cast h2) (by exact_mod_cast h2))
  · -- `d = 2p`: ramified at `p`, `2x⁴ + 2y⁴` anisotropic
    exfalso
    refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 2) (C₀ := 2) (by ring) (by ring)
      (mul_ne_zero two_ne_zero hp0) ?_)
    push_cast
    exact quartic_trivial_of_not_isSquare_neg_mul (by rwa [show -((2 : ZMod p) * 2) = -4 by ring])

/-- **F1, rank zero**: `E_p` has rank `0` for a prime `p ≡ 3 (mod 8)`. -/
theorem finrank_point_congruentCurve_eq_zero_of_prime_three_mod_eight {p : ℕ} (hp : p.Prime)
    (h8 : p % 8 = 3) : finrank ℤ (congruentCurve p).toAffine.Point = 0 :=
  finrank_congruentCurve_eq_zero_of_local hp.pos (congruentLocal_of_prime_three_mod_eight hp h8).1
    (congruentLocal_of_prime_three_mod_eight hp h8).2

/-- **F1**: a prime `p ≡ 3 (mod 8)` is not a congruent number. -/
theorem not_isCongruentNumber_of_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    ¬ IsCongruentNumber p := by
  rw [isCongruentNumber_iff_finrank_ne_zero hp.pos, not_not]
  exact finrank_point_congruentCurve_eq_zero_of_prime_three_mod_eight hp h8

/-! ### F2: `n = 2p`, `p ≡ 5 (mod 8)` -/

/-- **F2, local conditions**: the descent conditions of `CongruentLocal` hold for `E_{2p}`,
`p ≡ 5 (mod 8)` prime. -/
theorem congruentLocal_of_prime_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) :
    CongruentLocal (2 * p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have h2 : ¬ IsSquare (2 : ZMod p) := not_isSquare_two_of_mod_eight (Or.inr h8)
  have hm2 : ¬ IsSquare (-2 : ZMod p) := not_isSquare_neg_two_of_mod_eight h8
  have h2ne := two_ne_zero_zmod hp2
  have h8' : ¬ IsSquare (8 : ZMod p) := by
    have := not_isSquare_mul_sq h2 h2ne
    rwa [show (2 : ZMod p) * 2 ^ 2 = 8 by norm_num] at this
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_, ?_⟩
  · intro d _ hd hloc
    rcases nat_dvd_two_mul_prime hp (natAbs_dvd_of_dvd hd) with h | h | h | h <;>
      rcases Int.natAbs_eq d with hs | hs <;> rw [h] at hs <;> push_cast at hs <;> subst hs
    · simp
    · simp
    · -- `d = 2`: unit at `p`
      exact absurd hloc (not_quarticSoluble_unit p (C₀ := -2) (by push_cast; ring) (by norm_num)
        (by exact_mod_cast h2) (by exact_mod_cast hm2))
    · -- `d = -2`: unit at `p`
      exact absurd hloc (not_quarticSoluble_unit p (C₀ := 2) (by push_cast; ring) (by norm_num)
        (by exact_mod_cast hm2) (by exact_mod_cast h2))
    · -- `d = p`: ramified at `p`, `x⁴ - 4y⁴`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 1) (C₀ := -4) (by ring)
        (by push_cast; ring) hp0 ?_)
      exact quartic_trivial_of_mul_eq_neg_sq (c := 2) (by push_cast; exact one_ne_zero)
        (by push_cast; ring) (by push_cast; simpa using h2) (by push_cast; simpa using hm2)
    · -- `d = -p`: ramified at `p`, `-x⁴ + 4y⁴`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := -1) (C₀ := 4) (by ring)
        (by push_cast; ring) (neg_ne_zero.mpr hp0) ?_)
      exact quartic_trivial_of_mul_eq_neg_sq (c := 2) (by push_cast; exact neg_ne_zero.mpr one_ne_zero)
        (by push_cast; ring) (by push_cast; simpa using hm2) (by push_cast; simpa using h2)
    · push_cast; simp
    · push_cast; simp
  · intro d hsq hpos hdvd hloc
    have hd' : d ∣ 2 * (p : ℤ) := (hsq.dvd_pow_iff_dvd two_ne_zero).mp
      (dvd_trans hdvd ⟨p, by push_cast; ring⟩)
    have hdabs : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos.le
    rcases nat_dvd_two_mul_prime hp (natAbs_dvd_of_dvd (by exact_mod_cast hd')) with
      h | h | h | h <;> rw [h] at hdabs <;> push_cast at hdabs <;> subst hdabs
    · rfl
    · -- `d = 2`: unit at `p`
      exact absurd hloc (not_quarticSoluble_unit p (C₀ := 8) (by push_cast; ring) (by norm_num)
        (by exact_mod_cast h2) (by exact_mod_cast h8'))
    · -- `d = p`: ramified at `p`, `x⁴ + 16y⁴`
      refine absurd hloc (not_quarticSoluble_ramified p (A₀ := 1) (C₀ := 16) (by ring)
        (by push_cast; ring) hp0 ?_)
      exact fun x y h ↦ quartic_trivial_one_sixteen h2 x y (by push_cast at h; linear_combination h)
    · -- `d = 2p`: at `2`
      refine absurd hloc (not_quarticSoluble_two (C := 8 * p) (by push_cast; ring)
        (mul_ne_zero two_ne_zero hp0) ?_ ?_ ?_) <;> push_cast <;>
        rcases zmod16_of_mod_eight_eq_five h8 with h | h <;> rw [h] <;> decide

/-- **F2, rank zero**: `E_{2p}` has rank `0` for a prime `p ≡ 5 (mod 8)`. -/
theorem finrank_point_congruentCurve_eq_zero_of_prime_five_mod_eight {p : ℕ} (hp : p.Prime)
    (h8 : p % 8 = 5) : finrank ℤ (congruentCurve (2 * p)).toAffine.Point = 0 :=
  finrank_congruentCurve_eq_zero_of_local (by have := hp.pos; omega)
    (congruentLocal_of_prime_five_mod_eight hp h8).1
    (congruentLocal_of_prime_five_mod_eight hp h8).2

/-- **F2**: `2p` is not a congruent number for a prime `p ≡ 5 (mod 8)`. -/
theorem not_isCongruentNumber_two_mul_of_prime_five_mod_eight {p : ℕ} (hp : p.Prime)
    (h8 : p % 8 = 5) : ¬ IsCongruentNumber (2 * p) := by
  rw [isCongruentNumber_iff_finrank_ne_zero (by have := hp.pos; omega), not_not]
  exact finrank_point_congruentCurve_eq_zero_of_prime_five_mod_eight hp h8

end TauTrack.CongruentDescent
