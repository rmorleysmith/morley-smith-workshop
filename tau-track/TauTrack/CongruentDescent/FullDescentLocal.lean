/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.MonskyMatrix
import TauCeti.NumberTheory.Padics.Squares
import TauCeti.NumberTheory.Padics.DyadicUnits
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Local conditions of the full 2-descent on `E_n : y² = x³ - n²x`

The full 2-descent on `E_n = E : y² = x(x - n)(x + n)` sends a point `P` to the triple of square
classes `(x, x - n, x + n)`, with the values `3e² - n²` at the 2-torsion points `(e, 0)`
(Tau Ceti's `twoDescentUnit`; Silverman, *The Arithmetic of Elliptic Curves*, X.1.4, recalled).
This module states which triples of integers `(a₀, a₁, a₂)` can be the square classes of a point
of `E_n` over a completion of `ℚ`, and refutes the others. Only refutations are proved: no
statement of local solubility is used.

* `SqEq a b`: `a = b s²` with `s ≠ 0`.
* `IsDescentTriple n u₀ u₁ u₂`: `(u₀, u₁, u₂)` is the descent triple of a point of `E_n(K)`: the
  four 2-torsion values `(1, 1, 1)`, `(-n², -n, n)`, `(n, 2n², 2n)`, `(-n, -2n, 2n²)`, or
  `(x, x - n, x + n)` for a point with `y ≠ 0`.
* `LocalTriple K n a₀ a₁ a₂`: some descent triple over `K` has the square classes of `a₀, a₁, a₂`.
* `lam p N ∈ 𝔽₂ × 𝔽₂`, for an odd prime `p`: the parity of `v_p(N)` and the additive Legendre
  symbol of the `p`-free part of `N`. It is additive (`lam_mul`) and vanishes on squares of `ℚ_p`
  (`lam_eq_zero_of_isSquare`), so it reads square classes of `ℚ_pˣ` on integers.

The local statements:

* `pos_of_localTriple_real`: at `∞`, `a₂ > 0` (`x + n ≥ 0` on `E_n(ℝ)`).
* `even_padicValInt_of_localTriple`: at an odd prime `p ∤ n`, every `v_p(a_i)` is even.
* `padicValInt_two_add_of_localTriple`: at `2`, for odd `n`, `v₂(a₁) ≡ v₂(a₂) (mod 2)`.
* `emod_four_of_localTriple`: at `2`, for `n = 2m`, `m` odd, if `a₀` and `a₂` are odd then
  `a₀ ≡ 1 (mod 4)`.
* `lam_of_localTriple`: at an odd prime `p ∥ n`, the invariants `lam p a_i` are those of a
  2-torsion triple: the local image at `p` is the image of `E_n(ℚ)[2]`.

The computations are the classical ones of the full 2-descent (Monsky, appendix to Heath-Brown,
Invent. Math. 118 (1994), recalled). Squares of `p`-adic units are detected by Hensel's lemma
through Tau Ceti's `PadicInt.isSquare_iff_isSquare_toZMod`.
-/

open Padic

namespace TauTrack.CongruentDescent

/-! ### Square classes -/

section SqEq

variable {K : Type*} [Field K]

/-- `a` and `b` have the same square class: `a = b s²` with `s ≠ 0`. -/
def SqEq (a b : K) : Prop := ∃ s : K, s ≠ 0 ∧ a = b * s ^ 2

theorem SqEq.refl (a : K) : SqEq a a := ⟨1, one_ne_zero, by ring⟩

theorem SqEq.trans {a b c : K} (h₁ : SqEq a b) (h₂ : SqEq b c) : SqEq a c := by
  obtain ⟨s, hs, rfl⟩ := h₁
  obtain ⟨t, ht, rfl⟩ := h₂
  exact ⟨t * s, mul_ne_zero ht hs, by ring⟩

theorem SqEq.symm {a b : K} (hb : b ≠ 0) (h : SqEq a b) : SqEq b a := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by field_simp⟩

theorem SqEq.mul_sq {a b c : K} (h : SqEq a b) (hc : c ≠ 0) : SqEq a (b * c ^ 2) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s / c, div_ne_zero hs hc, by field_simp⟩

theorem SqEq.of_eq_mul_sq {a b s : K} (hs : s ≠ 0) (h : a = b * s ^ 2) : SqEq a b := ⟨s, hs, h⟩

theorem SqEq.map {L : Type*} [Field L] (f : K →+* L) {a b : K} (h : SqEq a b) :
    SqEq (f a) (f b) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨f s, (map_ne_zero f).mpr hs, by simp⟩

theorem SqEq.ne_zero {a b : K} (h : SqEq a b) (hb : b ≠ 0) : a ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hb (pow_ne_zero 2 hs)

theorem isSquare_mul_of_sqEq {a b : K} (h : SqEq a b) : IsSquare (a * b) := by
  obtain ⟨s, -, rfl⟩ := h
  exact ⟨b * s, by ring⟩

end SqEq

/-! ### Descent triples -/

section Triples

variable {K : Type*} [Field K]

/-- **The descent triple of a point of `E_n(K)`**: `(x, x - n, x + n)` for a point `(x, y)` with
`y ≠ 0`, and at the four 2-torsion points the values of Tau Ceti's `twoDescentUnit`:
`O ↦ (1, 1, 1)`, `(0, 0) ↦ (-n², -n, n)`, `(n, 0) ↦ (n, 2n², 2n)`, `(-n, 0) ↦ (-n, -2n, 2n²)`. -/
def IsDescentTriple (n : ℤ) (u₀ u₁ u₂ : K) : Prop :=
  (u₀ = 1 ∧ u₁ = 1 ∧ u₂ = 1) ∨
    (u₀ = -(n : K) ^ 2 ∧ u₁ = -(n : K) ∧ u₂ = (n : K)) ∨
    (u₀ = (n : K) ∧ u₁ = 2 * (n : K) ^ 2 ∧ u₂ = 2 * (n : K)) ∨
    (u₀ = -(n : K) ∧ u₁ = -2 * (n : K) ∧ u₂ = 2 * (n : K) ^ 2) ∨
    ∃ x y : K, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : K) ^ 2 * x ∧ u₀ = x ∧ u₁ = x - n ∧ u₂ = x + n

/-- **Local solubility of the triple `(a₀, a₁, a₂)` over `K`**: the integers `a₀, a₁, a₂` have the
square classes of the descent triple `(x, x - n, x + n)` of some point of `E_n(K)`. -/
def LocalTriple (K : Type*) [Field K] (n a₀ a₁ a₂ : ℤ) : Prop :=
  ∃ u₀ u₁ u₂ : K, IsDescentTriple n u₀ u₁ u₂ ∧
    SqEq (a₀ : K) u₀ ∧ SqEq (a₁ : K) u₁ ∧ SqEq (a₂ : K) u₂

theorem IsDescentTriple.map {L : Type*} [Field L] (f : K →+* L) {n : ℤ} {u₀ u₁ u₂ : K}
    (h : IsDescentTriple n u₀ u₁ u₂) : IsDescentTriple n (f u₀) (f u₁) (f u₂) := by
  have h2 : f 2 = 2 := map_ofNat f 2
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨x, y, hy, hxy, h₀, h₁, h₂⟩
  · exact Or.inl ⟨map_one f, map_one f, map_one f⟩
  · exact Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by simp, by simp [h2], by simp [h2]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, by simp [h2], by simp [h2]⟩)))
  · subst u₀ u₁ u₂
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨f x, f y, (map_ne_zero f).mpr hy, ?_, rfl, ?_, ?_⟩)))
    · have := congrArg f hxy
      simpa using this
    · simp
    · simp

/-- Local solubility transports along any homomorphism of fields. -/
theorem LocalTriple.map {L : Type*} [Field L] (f : K →+* L) {n a₀ a₁ a₂ : ℤ}
    (h : LocalTriple K n a₀ a₁ a₂) : LocalTriple L n a₀ a₁ a₂ := by
  obtain ⟨u₀, u₁, u₂, hu, h₀, h₁, h₂⟩ := h
  refine ⟨f u₀, f u₁, f u₂, hu.map f, ?_, ?_, ?_⟩
  · simpa using h₀.map f
  · simpa using h₁.map f
  · simpa using h₂.map f

end Triples

/-! ### The invariant `lam` of a nonzero integer at an odd prime -/

section Lam

/-- `v_p(p^k) = k`. -/
theorem padicValInt_prime_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    padicValInt p ((p : ℤ) ^ k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, padicValInt.mul (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
      (by exact_mod_cast hp.out.ne_zero), ih, padicValInt.self hp.out.one_lt]

/-- **The invariant of `N` in `ℚ_pˣ/(ℚ_pˣ)²`**: the parity of `v_p(N)` and the additive Legendre
symbol of the `p`-free part `N / p^{v_p(N)}`. -/
noncomputable def lam (p : ℕ) (N : ℤ) : ZMod 2 × ZMod 2 :=
  ((padicValInt p N : ZMod 2), legAdd (N / (p : ℤ) ^ padicValInt p N) p)

/-- `lam` from any factorisation `N = p^k N'` with `p ∤ N'`. -/
theorem lam_eq {p : ℕ} [hp : Fact p.Prime] {N N' : ℤ} {k : ℕ} (h : N = (p : ℤ) ^ k * N')
    (hN' : ¬ (p : ℤ) ∣ N') : lam p N = ((k : ZMod 2), legAdd N' p) := by
  subst h
  have hN'0 : N' ≠ 0 := by rintro rfl; exact hN' (dvd_zero _)
  have hpk : (p : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hv : padicValInt p ((p : ℤ) ^ k * N') = k := by
    rw [padicValInt.mul hpk hN'0, padicValInt_prime_pow, padicValInt.eq_zero_of_not_dvd hN',
      add_zero]
  unfold lam
  rw [hv, Int.mul_ediv_cancel_left _ hpk]

/-- `p` divides `N` exactly `v_p(N)` times. -/
theorem exists_eq_pow_mul_not_dvd {p : ℕ} [hp : Fact p.Prime] {N : ℤ} (hN : N ≠ 0) :
    ∃ (k : ℕ) (N' : ℤ), N = (p : ℤ) ^ k * N' ∧ ¬ (p : ℤ) ∣ N' := by
  refine ⟨padicValInt p N, N / (p : ℤ) ^ padicValInt p N,
    (Int.mul_ediv_cancel' (padicValInt_dvd N)).symm, fun hdvd ↦ ?_⟩
  have h1 : (p : ℤ) ^ (padicValInt p N + 1) ∣ N := by
    have := mul_dvd_mul_left ((p : ℤ) ^ padicValInt p N) hdvd
    rwa [Int.mul_ediv_cancel' (padicValInt_dvd N), ← pow_succ] at this
  rcases (padicValInt_dvd_iff _ _).mp h1 with h | h
  · exact hN h
  · omega

theorem not_dvd_mul_of_prime {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : ¬ (p : ℤ) ∣ a * b := by
  intro h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h with h | h
  · exact ha h
  · exact hb h

theorem jacobiSym_eq_one_or_neg_one_of_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ}
    (ha : ¬ (p : ℤ) ∣ a) : jacobiSym a p = 1 ∨ jacobiSym a p = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h ↦ ha ?_)
  exact Int.natAbs_dvd_natAbs.mp (by simpa using h)

/-- **`[ab/p] = [a/p] + [b/p]`** for `p ∤ a, b`. -/
theorem legAdd_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb : ¬ (p : ℤ) ∣ b) : legAdd (a * b) p = legAdd a p + legAdd b p := by
  unfold legAdd
  rw [jacobiSym.mul_left]
  rcases jacobiSym_eq_one_or_neg_one_of_not_dvd hp ha with h₁ | h₁ <;>
    rcases jacobiSym_eq_one_or_neg_one_of_not_dvd hp hb with h₂ | h₂ <;>
    simp only [h₁, h₂] <;> decide

/-- **`lam` is additive** on nonzero integers. -/
theorem lam_mul {p : ℕ} [hp : Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    lam p (a * b) = lam p a + lam p b := by
  obtain ⟨k, a', rfl, ha'⟩ := exists_eq_pow_mul_not_dvd (p := p) ha
  obtain ⟨l, b', rfl, hb'⟩ := exists_eq_pow_mul_not_dvd (p := p) hb
  rw [lam_eq rfl ha', lam_eq rfl hb',
    lam_eq (k := k + l) (N' := a' * b') (by ring) (not_dvd_mul_of_prime hp.out ha' hb'),
    legAdd_mul hp.out ha' hb']
  simp

theorem lam_of_not_dvd {p : ℕ} [Fact p.Prime] {N : ℤ} (hN : ¬ (p : ℤ) ∣ N) :
    lam p N = (0, legAdd N p) := by
  rw [lam_eq (k := 0) (by ring) hN]
  simp

theorem lam_self {p : ℕ} [hp : Fact p.Prime] : lam p p = (1, 0) := by
  rw [lam_eq (k := 1) (N' := 1) (by ring) (by
    rw [Int.natCast_dvd_ofNat]; exact hp.out.one_lt.ne' ∘ Nat.dvd_one.mp)]
  simp [legAdd]

theorem lam_one {p : ℕ} [Fact p.Prime] : lam p 1 = 0 := by
  rw [lam_of_not_dvd (by
    rw [Int.natCast_dvd_ofNat]; exact (Fact.out : p.Prime).one_lt.ne' ∘ Nat.dvd_one.mp)]
  simp [legAdd]

theorem lam_sq {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : a ≠ 0) : lam p (a ^ 2) = 0 := by
  rw [sq, lam_mul ha ha]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;>
    exact CharTwo.add_self_eq_zero _

/-- **`lam` vanishes on the integers that are squares in `ℚ_p`**, `p` odd. -/
theorem lam_eq_zero_of_isSquare {p : ℕ} [hp : Fact p.Prime] {N : ℤ} (hN : N ≠ 0)
    (h : IsSquare (N : ℚ_[p])) : lam p N = 0 := by
  obtain ⟨k, N', rfl, hN'⟩ := exists_eq_pow_mul_not_dvd (p := p) hN
  obtain ⟨r, hr⟩ := h
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hN'0 : N' ≠ 0 := by rintro rfl; exact hN' (dvd_zero _)
  have hN'Q : (N' : ℚ_[p]) ≠ 0 := by exact_mod_cast hN'0
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp only [mul_zero, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hr
    exact mul_ne_zero (pow_ne_zero _ hp0) hN'Q hr
  have hvN' : (N' : ℚ_[p]).valuation = 0 := by
    rw [Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hN']; rfl
  -- valuations: `k = 2 v(r)`
  have hval := congrArg Padic.valuation hr
  rw [Padic.valuation_mul hr0 hr0] at hval
  push_cast at hval
  rw [Padic.valuation_mul (pow_ne_zero _ hp0) hN'Q, Padic.valuation_pow, Padic.valuation_p,
    hvN'] at hval
  obtain ⟨j, hj⟩ : Even k := ⟨r.valuation.toNat, by omega⟩
  -- the `p`-free part is the square of a unit
  set w := r / (p : ℚ_[p]) ^ j with hw
  have hw0 : w ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ hp0)
  have hr' : (p : ℚ_[p]) ^ k * N' = r ^ 2 := by rw [sq, ← hr]; push_cast; ring
  have hwN : (N' : ℚ_[p]) = w * w := by
    rw [hw]
    field_simp
    rw [← hr', hj]
    ring
  have hwv : w.valuation = 0 := by
    have h1 := congrArg Padic.valuation hwN
    rw [hvN', Padic.valuation_mul hw0 hw0] at h1
    omega
  have hwn : ‖w‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hw0, hwv, neg_zero, zpow_zero]
  let W : ℤ_[p] := ⟨w, hwn.le⟩
  have hWN : ((N' : ℤ_[p]) : ℚ_[p]) = ((W * W : ℤ_[p]) : ℚ_[p]) := by
    rw [PadicInt.coe_mul]; push_cast; exact hwN
  have hsq : IsSquare (N' : ZMod p) := by
    refine ⟨PadicInt.toZMod W, ?_⟩
    have := congrArg PadicInt.toZMod (PadicInt.ext hWN)
    simpa using this
  have hN'p : ((N' : ℤ) : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hN'
  have hleg : jacobiSym N' p = 1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_one_iff p hN'p).mpr hsq
  rw [lam_eq (k := k) rfl hN', hj]
  ext
  · push_cast; exact CharTwo.add_self_eq_zero _
  · simp [legAdd, hleg]

/-- **Integers with the same square class in `ℚ_p` have the same `lam`.** -/
theorem lam_eq_of_sqEq {p : ℕ} [Fact p.Prime] {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : SqEq (a : ℚ_[p]) (b : ℚ_[p])) : lam p a = lam p b := by
  have h0 := lam_eq_zero_of_isSquare (mul_ne_zero ha hb) (by
    simpa using isSquare_mul_of_sqEq h)
  rw [lam_mul ha hb] at h0
  have : lam p a = -lam p b := eq_neg_of_add_eq_zero_left h0
  rw [this]
  ext <;> simp [ZMod.neg_eq_self_mod_two]

end Lam

end TauTrack.CongruentDescent
