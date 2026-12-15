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

/-- `v_p(p^k N') = k` for `p ∤ N'`. -/
theorem padicValInt_eq_of_eq {p : ℕ} [hp : Fact p.Prime] {N N' : ℤ} {k : ℕ}
    (h : N = (p : ℤ) ^ k * N') (hN' : ¬ (p : ℤ) ∣ N') : padicValInt p N = k := by
  subst h
  have hN'0 : N' ≠ 0 := by rintro rfl; exact hN' (dvd_zero _)
  have hpk : (p : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  rw [padicValInt.mul hpk hN'0, padicValInt_prime_pow, padicValInt.eq_zero_of_not_dvd hN',
    add_zero]

/-- `lam` from any factorisation `N = p^k N'` with `p ∤ N'`. -/
theorem lam_eq {p : ℕ} [hp : Fact p.Prime] {N N' : ℤ} {k : ℕ} (h : N = (p : ℤ) ^ k * N')
    (hN' : ¬ (p : ℤ) ∣ N') : lam p N = ((k : ZMod 2), legAdd N' p) := by
  have hv := padicValInt_eq_of_eq h hN'
  have hpk : (p : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  subst h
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

/-! ### Valuations on `ℚ_p` -/

section Valuation

variable {p : ℕ} [hp : Fact p.Prime]

theorem padic_valuation_neg (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : (-1 : ℚ_[p]) = ((-1 : ℤ) : ℚ_[p]) := by push_cast; ring
    rw [neg_eq_neg_one_mul, Padic.valuation_mul (by norm_num) hx, h1, Padic.valuation_intCast]
    simp [padicValInt]

theorem valuation_eq_of_norm_eq {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) (h : ‖x‖ = ‖y‖) :
    x.valuation = y.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy] at h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact neg_inj.mp (zpow_right_injective₀ (by positivity : (0 : ℝ) < p) hp1.ne' h)

theorem norm_lt_norm_iff_valuation_lt {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ < ‖y‖ ↔ y.valuation < x.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
    zpow_lt_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt), neg_lt_neg_iff]

/-- `v(x + y) = v(x)` when `v(x) < v(y)`. -/
theorem valuation_add_of_lt {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.valuation < y.valuation) : x + y ≠ 0 ∧ (x + y).valuation = x.valuation := by
  have hn : ‖y‖ < ‖x‖ := (norm_lt_norm_iff_valuation_lt hy hx).mpr h
  have hxy : ‖x + y‖ = ‖x‖ := by
    rw [Padic.add_eq_max_of_ne hn.ne', max_eq_left hn.le]
  have h0 : x + y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hxy
    exact hx (norm_eq_zero.mp hxy.symm)
  exact ⟨h0, valuation_eq_of_norm_eq h0 hx hxy⟩

theorem valuation_intCast_of_eq {N N' : ℤ} {k : ℕ} (h : N = (p : ℤ) ^ k * N')
    (hN' : ¬ (p : ℤ) ∣ N') : (N : ℚ_[p]).valuation = k := by
  rw [Padic.valuation_intCast, padicValInt_eq_of_eq h hN']

theorem valuation_intCast_of_not_dvd {N : ℤ} (hN : ¬ (p : ℤ) ∣ N) :
    (N : ℚ_[p]).valuation = 0 := by
  rw [Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hN]
  rfl

theorem SqEq.valuation {a b : ℚ_[p]} (hb : b ≠ 0) (h : SqEq a b) :
    ∃ m : ℤ, a.valuation = b.valuation + 2 * m := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s.valuation, by rw [Padic.valuation_mul hb (pow_ne_zero 2 hs), Padic.valuation_pow]; ring⟩

theorem not_dvd_two_of_ne_two (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have h' : p ∣ 2 := by exact_mod_cast h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h')

end Valuation

/-! ### Facts on descent triples -/

section TripleFacts

variable {K : Type*} [Field K]

theorem IsDescentTriple.ne_zero [CharZero K] {n : ℤ} (hn : n ≠ 0) {u₀ u₁ u₂ : K}
    (h : IsDescentTriple n u₀ u₁ u₂) : u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 := by
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨x, y, hy, hxy, h₀, h₁, h₂⟩
  · exact ⟨one_ne_zero, one_ne_zero, one_ne_zero⟩
  · exact ⟨by simpa using hnK, by simpa using hnK, hnK⟩
  · exact ⟨hnK, by simp [hnK], by simp [hnK]⟩
  · exact ⟨by simpa using hnK, by simp [hnK], by simp [hnK]⟩
  · subst u₀ u₁ u₂
    have hyx : y ^ 2 = x * (x - n) * (x + n) := by rw [hxy]; ring
    have hprod : x * (x - n) * (x + n) ≠ 0 := hyx ▸ pow_ne_zero 2 hy
    simp only [ne_eq, mul_eq_zero, not_or] at hprod
    exact ⟨hprod.1.1, hprod.1.2, hprod.2⟩

theorem IsDescentTriple.isSquare_mul {n : ℤ} {u₀ u₁ u₂ : K} (h : IsDescentTriple n u₀ u₁ u₂) :
    IsSquare (u₀ * u₁ * u₂) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨x, y, hy, hxy, h₀, h₁, h₂⟩
  · exact ⟨1, by ring⟩
  · exact ⟨(n : K) ^ 2, by ring⟩
  · exact ⟨2 * (n : K) ^ 2, by ring⟩
  · exact ⟨2 * (n : K) ^ 2, by ring⟩
  · subst u₀ u₁ u₂
    exact ⟨y, by rw [← sq, hxy]; ring⟩

/-- If `u v w` is a nonzero square, `v ~ A` and `w ~ B`, then `u ~ A B`. -/
theorem sqEq_of_isSquare_mul {u v w A B : K} (hsq : IsSquare (u * v * w)) (hu : u ≠ 0)
    (hv : v ≠ 0) (hw : w ≠ 0) (hA : SqEq v A) (hB : SqEq w B) : SqEq u (A * B) := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨s, hs, rfl⟩ := hA
  obtain ⟨t, ht, rfl⟩ := hB
  have hA : A ≠ 0 := left_ne_zero_of_mul hv
  have hB : B ≠ 0 := left_ne_zero_of_mul hw
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact mul_ne_zero (mul_ne_zero hu hv) hw hr
  refine ⟨r / (A * B * s * t), div_ne_zero hr0 (by simp [hA, hB, hs, ht]), ?_⟩
  field_simp
  linear_combination hr

end TripleFacts

/-! ### The real place -/

/-- **At `∞`**: `x + n > 0` on `E_n(ℝ)`, so the third coordinate of a locally soluble triple is
positive. -/
theorem pos_of_localTriple_real {n a₀ a₁ a₂ : ℤ} (hn : 0 < n) (h : LocalTriple ℝ n a₀ a₁ a₂) :
    0 < a₂ := by
  obtain ⟨u₀, u₁, u₂, hu, -, -, s, hs, hs'⟩ := h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hu₂ : 0 < u₂ := by
    rcases hu with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ |
      ⟨x, y, hy, hxy, -, -, rfl⟩
    · exact one_pos
    · exact hnR
    · positivity
    · positivity
    · by_contra hle
      push Not at hle
      have h1 : 0 < x * (x - n) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have h2 : x * (x - n) * (x + n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le hle
      have h3 : 0 < y ^ 2 := by positivity
      nlinarith
  have : (0 : ℝ) < a₂ := by rw [hs']; positivity
  exact_mod_cast this

/-! ### Odd primes not dividing `n` -/

section Unramified

variable {p : ℕ} [hp : Fact p.Prime]

/-- **At an odd prime `p ∤ n`** every coordinate of a descent triple has even valuation. -/
theorem even_valuation_of_isDescentTriple (hp2 : p ≠ 2) {n : ℤ} (hpn : ¬ (p : ℤ) ∣ n)
    {u₀ u₁ u₂ : ℚ_[p]} (h : IsDescentTriple n u₀ u₁ u₂) :
    Even u₀.valuation ∧ Even u₁.valuation ∧ Even u₂.valuation := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hpn (dvd_zero _)
  have hnQ : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn0
  have h2 : ¬ (p : ℤ) ∣ 2 := not_dvd_two_of_ne_two hp2
  have hnd : ∀ a b : ℤ, ¬ (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ b → ¬ (p : ℤ) ∣ a * b :=
    fun a b ↦ not_dvd_mul_of_prime hp.out
  have hneg : ∀ a : ℤ, ¬ (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ -a := fun a ha h ↦ ha (dvd_neg.mp h)
  have hvn : (n : ℚ_[p]).valuation = 0 := valuation_intCast_of_not_dvd hpn
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨x, y, hy, hxy, h₀, h₁, h₂⟩
  · simp [Padic.valuation_one]
  · have e0 : -(n : ℚ_[p]) ^ 2 = ((-(n * n) : ℤ) : ℚ_[p]) := by push_cast; ring
    have e1 : -(n : ℚ_[p]) = ((-n : ℤ) : ℚ_[p]) := by push_cast; ring
    rw [e0, e1, valuation_intCast_of_not_dvd (hneg _ (hnd _ _ hpn hpn)),
      valuation_intCast_of_not_dvd (hneg _ hpn), hvn]
    exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · have e1 : 2 * (n : ℚ_[p]) ^ 2 = ((2 * (n * n) : ℤ) : ℚ_[p]) := by push_cast; ring
    have e2 : 2 * (n : ℚ_[p]) = ((2 * n : ℤ) : ℚ_[p]) := by push_cast; ring
    rw [e1, e2, valuation_intCast_of_not_dvd (hnd _ _ h2 (hnd _ _ hpn hpn)),
      valuation_intCast_of_not_dvd (hnd _ _ h2 hpn), hvn]
    exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · have e0 : -(n : ℚ_[p]) = ((-n : ℤ) : ℚ_[p]) := by push_cast; ring
    have e1 : -2 * (n : ℚ_[p]) = ((-(2 * n)) : ℤ) := by push_cast; ring
    have e2 : 2 * (n : ℚ_[p]) ^ 2 = ((2 * (n * n) : ℤ) : ℚ_[p]) := by push_cast; ring
    rw [e0, e1, e2, valuation_intCast_of_not_dvd (hneg _ hpn),
      valuation_intCast_of_not_dvd (hneg _ (hnd _ _ h2 hpn)),
      valuation_intCast_of_not_dvd (hnd _ _ h2 (hnd _ _ hpn hpn))]
    exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · subst u₀ u₁ u₂
    have hyx : y ^ 2 = x * (x - n) * (x + n) := by rw [hxy]; ring
    have hprod : x * (x - n) * (x + n) ≠ 0 := hyx ▸ pow_ne_zero 2 hy
    have hx0 : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
    have hx1 : x - n ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
    have hx2 : x + n ≠ 0 := right_ne_zero_of_mul hprod
    have hsum : 2 * y.valuation = x.valuation + (x - n).valuation + (x + n).valuation := by
      have := congrArg Padic.valuation hyx
      rw [Padic.valuation_pow, Padic.valuation_mul (mul_ne_zero hx0 hx1) hx2,
        Padic.valuation_mul hx0 hx1] at this
      push_cast at this
      linarith
    simp only [Int.even_iff]
    rcases lt_or_ge x.valuation 0 with hlt | hge
    · have e1 := (valuation_add_of_lt hx0 (neg_ne_zero.mpr hnQ)
        (by rw [padic_valuation_neg, hvn]; exact hlt)).2
      have e2 := (valuation_add_of_lt hx0 hnQ (by rw [hvn]; exact hlt)).2
      rw [← sub_eq_add_neg] at e1
      rw [e1, e2] at hsum ⊢
      omega
    · have m01 : min x.valuation (x - (n : ℚ_[p])).valuation ≤ 0 := by
        have h' : x + -(x - (n : ℚ_[p])) = n := by ring
        have := Padic.le_valuation_add (x := x) (y := -(x - (n : ℚ_[p]))) (by rw [h']; exact hnQ)
        rwa [h', padic_valuation_neg, hvn] at this
      have m02 : min (x + (n : ℚ_[p])).valuation x.valuation ≤ 0 := by
        have h' : x + (n : ℚ_[p]) + -x = n := by ring
        have := Padic.le_valuation_add (x := x + (n : ℚ_[p])) (y := -x) (by rw [h']; exact hnQ)
        rwa [h', padic_valuation_neg, hvn] at this
      have m12 : min (x + (n : ℚ_[p])).valuation (x - (n : ℚ_[p])).valuation ≤ 0 := by
        have h' : x + (n : ℚ_[p]) + -(x - (n : ℚ_[p])) = ((2 * n : ℤ) : ℚ_[p]) := by
          push_cast; ring
        have h2n : ((2 * n : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hn0
        have := Padic.le_valuation_add (x := x + (n : ℚ_[p])) (y := -(x - (n : ℚ_[p])))
          (by rw [h']; exact h2n)
        rwa [h', padic_valuation_neg, valuation_intCast_of_not_dvd (hnd _ _ h2 hpn)] at this
      have g1 : 0 ≤ (x - (n : ℚ_[p])).valuation := by
        have := Padic.le_valuation_add (x := x) (y := -(n : ℚ_[p]))
          (by rw [← sub_eq_add_neg]; exact hx1)
        rw [padic_valuation_neg, hvn, ← sub_eq_add_neg] at this
        exact le_trans (le_min hge le_rfl) this
      have g2 : 0 ≤ (x + (n : ℚ_[p])).valuation := by
        have := Padic.le_valuation_add (x := x) (y := (n : ℚ_[p])) hx2
        rw [hvn] at this
        exact le_trans (le_min hge le_rfl) this
      simp only [min_le_iff] at m01 m02 m12
      omega

/-- **At an odd prime `p ∤ n`** the integers of a locally soluble triple have even valuations. -/
theorem even_padicValInt_of_localTriple (hp2 : p ≠ 2) {n a₀ a₁ a₂ : ℤ} (hpn : ¬ (p : ℤ) ∣ n)
    (h : LocalTriple ℚ_[p] n a₀ a₁ a₂) :
    Even (padicValInt p a₀) ∧ Even (padicValInt p a₁) ∧ Even (padicValInt p a₂) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hpn (dvd_zero _)
  obtain ⟨u₀, u₁, u₂, hu, h₀, h₁, h₂⟩ := h
  obtain ⟨n₀, n₁, n₂⟩ := hu.ne_zero hn0
  obtain ⟨e₀, e₁, e₂⟩ := even_valuation_of_isDescentTriple hp2 hpn hu
  obtain ⟨m₀, hm₀⟩ := h₀.valuation n₀
  obtain ⟨m₁, hm₁⟩ := h₁.valuation n₁
  obtain ⟨m₂, hm₂⟩ := h₂.valuation n₂
  rw [Padic.valuation_intCast] at hm₀ hm₁ hm₂
  simp only [Int.even_iff, Nat.even_iff] at *
  omega

end Unramified

/-! ### Odd primes dividing `n` once -/

section Ramified

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Hensel at an odd prime**: an element of `ℚ_p` within distance `< 1` of `1` is a square. -/
theorem isSquare_of_norm_sub_one_lt (hp2 : p ≠ 2) {z : ℚ_[p]} (hz : ‖z - 1‖ < 1) :
    IsSquare z := by
  have hz1 : ‖z‖ = 1 := by
    have h1 : ‖(1 : ℚ_[p])‖ = 1 := norm_one
    have : z = (z - 1) + 1 := by ring
    rw [this, Padic.add_eq_max_of_ne (by rw [h1]; exact hz.ne), h1, max_eq_right hz.le]
  let Z : ℤ_[p] := ⟨z, hz1.le⟩
  have hZ : IsUnit Z := PadicInt.isUnit_iff.mpr hz1
  have hker : Z - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact hz
  have hres : PadicInt.toZMod Z = 1 := by
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hker
    exact hker
  obtain ⟨r, hr⟩ := (PadicInt.isSquare_iff_isSquare_toZMod hp2 hZ).mpr ⟨1, by rw [hres, mul_one]⟩
  exact ⟨r, by simpa [Z] using congrArg (fun w : ℤ_[p] ↦ (w : ℚ_[p])) hr⟩

/-- Elements of `ℚ_p`, `p` odd, closer to each other than to `0` have the same square class. -/
theorem sqEq_of_norm_sub_lt (hp2 : p ≠ 2) {a b : ℚ_[p]} (hb : b ≠ 0) (h : ‖a - b‖ < ‖b‖) :
    SqEq a b := by
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hz : ‖a / b - 1‖ < 1 := by
    rw [show a / b - 1 = (a - b) / b by field_simp, norm_div, div_lt_one hbn]
    exact h
  obtain ⟨r, hr⟩ := isSquare_of_norm_sub_one_lt hp2 hz
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    rw [hr, zero_sub, norm_neg, norm_one] at hz
    exact lt_irrefl _ hz
  refine ⟨r, hr0, ?_⟩
  rw [sq, ← hr]
  field_simp

/-- **The square classes of `E_n(K)[2]`** in the coordinates `(x, x - n, x + n)`: `(1, 1, 1)`,
`(-1, -n, n)`, `(n, 2, 2n)`, `(-n, -2n, 2)`. -/
def TorsionClass {K : Type*} [Field K] (n : ℤ) (a₀ a₁ a₂ : K) : Prop :=
  (SqEq a₀ 1 ∧ SqEq a₁ 1 ∧ SqEq a₂ 1) ∨
    (SqEq a₀ (-1) ∧ SqEq a₁ (-(n : K)) ∧ SqEq a₂ (n : K)) ∨
    (SqEq a₀ (n : K) ∧ SqEq a₁ 2 ∧ SqEq a₂ (2 * (n : K))) ∨
    (SqEq a₀ (-(n : K)) ∧ SqEq a₁ (-2 * (n : K)) ∧ SqEq a₂ 2)

/-- **At an odd prime `p ∥ n`** the descent triple of every point of `E_n(ℚ_p)` has the square
classes of a 2-torsion point. -/
theorem torsionClass_of_isDescentTriple (hp2 : p ≠ 2) {n : ℤ} (hn : padicValInt p n = 1)
    {u₀ u₁ u₂ : ℚ_[p]} (h : IsDescentTriple n u₀ u₁ u₂) : TorsionClass n u₀ u₁ u₂ := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hnQ : (n : ℚ_[p]) ≠ 0 := by exact_mod_cast hn0
  have h2Q : (2 : ℚ_[p]) ≠ 0 := two_ne_zero
  have hnorm2 : ‖(2 : ℚ_[p])‖ = 1 := by
    have : ((2 : ℤ) : ℚ_[p]) = 2 := by norm_num
    rw [← this, Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    simp only [Int.natAbs_natCast]
    exact (Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2)
  have hnorm2n : ‖2 * (n : ℚ_[p])‖ = ‖(n : ℚ_[p])‖ := by rw [norm_mul, hnorm2, one_mul]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨x, y, hy, hxy, h₀, h₁, h₂⟩
  · exact Or.inl ⟨SqEq.refl _, SqEq.refl _, SqEq.refl _⟩
  · exact Or.inr (Or.inl ⟨⟨n, hnQ, by ring⟩, SqEq.refl _, SqEq.refl _⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨SqEq.refl _, ⟨n, hnQ, by ring⟩, SqEq.refl _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨SqEq.refl _, SqEq.refl _, ⟨n, hnQ, by ring⟩⟩))
  subst u₀ u₁ u₂
  have hyx : y ^ 2 = x * (x - n) * (x + n) := by rw [hxy]; ring
  have hprod : x * (x - n) * (x + n) ≠ 0 := hyx ▸ pow_ne_zero 2 hy
  have hx0 : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have hx1 : x - n ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have hx2 : x + n ≠ 0 := right_ne_zero_of_mul hprod
  have hsq : IsSquare (x * (x - n) * (x + n)) := ⟨y, by rw [← hyx, sq]⟩
  have hsq₁ : IsSquare ((x - n) * x * (x + n)) := by
    obtain ⟨r, hr⟩ := hsq; exact ⟨r, by rw [← hr]; ring⟩
  have hsq₂ : IsSquare ((x + n) * x * (x - n)) := by
    obtain ⟨r, hr⟩ := hsq; exact ⟨r, by rw [← hr]; ring⟩
  have hnn : ‖-(n : ℚ_[p])‖ = ‖(n : ℚ_[p])‖ := norm_neg _
  rcases lt_trichotomy ‖(n : ℚ_[p])‖ ‖x‖ with hlt | heq | hgt
  · -- `v(x) < v(n)`: everything is a square
    have e1 : SqEq (x - n) x := sqEq_of_norm_sub_lt hp2 hx0 (by
      rw [show x - n - x = -(n : ℚ_[p]) by ring, hnn]; exact hlt)
    have e2 : SqEq (x + n) x := sqEq_of_norm_sub_lt hp2 hx0 (by
      rw [show x + n - x = (n : ℚ_[p]) by ring]; exact hlt)
    have e0 : SqEq x 1 :=
      (sqEq_of_isSquare_mul hsq hx0 hx1 hx2 e1 e2).trans ⟨x, hx0, by ring⟩
    exact Or.inl ⟨e0, e1.trans e0, e2.trans e0⟩
  · -- `v(x) = v(n)`: `x ≡ ±n` to higher order
    by_cases h₁ : ‖x - n‖ < ‖(n : ℚ_[p])‖
    · have e0 : SqEq x n := sqEq_of_norm_sub_lt hp2 hnQ h₁
      have e2 : SqEq (x + n) (2 * n) := sqEq_of_norm_sub_lt hp2 (mul_ne_zero h2Q hnQ) (by
        rw [show x + n - 2 * (n : ℚ_[p]) = x - n by ring, hnorm2n]; exact h₁)
      have e1 : SqEq (x - n) 2 :=
        (sqEq_of_isSquare_mul hsq₁ hx1 hx0 hx2 e0 e2).trans ⟨n, hnQ, by ring⟩
      exact Or.inr (Or.inr (Or.inl ⟨e0, e1, e2⟩))
    by_cases h₂ : ‖x + n‖ < ‖(n : ℚ_[p])‖
    · have e0 : SqEq x (-n) := sqEq_of_norm_sub_lt hp2 (neg_ne_zero.mpr hnQ) (by
        rw [show x - -(n : ℚ_[p]) = x + n by ring, hnn]; exact h₂)
      have e1 : SqEq (x - n) (-2 * n) := sqEq_of_norm_sub_lt hp2
        (mul_ne_zero (neg_ne_zero.mpr h2Q) hnQ) (by
          rw [show x - n - -2 * (n : ℚ_[p]) = x + n by ring, neg_mul, norm_neg, hnorm2n]
          exact h₂)
      have e2 : SqEq (x + n) 2 :=
        (sqEq_of_isSquare_mul hsq₂ hx2 hx0 hx1 e0 e1).trans ⟨n, hnQ, by ring⟩
      exact Or.inr (Or.inr (Or.inr ⟨e0, e1, e2⟩))
    -- otherwise `v(x) = v(x - n) = v(x + n) = 1`, and `2 v(y) = 3`
    exfalso
    push Not at h₁ h₂
    have hle₁ : ‖x - n‖ ≤ ‖(n : ℚ_[p])‖ := by
      have := Padic.nonarchimedean x (-(n : ℚ_[p]))
      rw [← sub_eq_add_neg, hnn, ← heq, max_self] at this
      exact this
    have hle₂ : ‖x + n‖ ≤ ‖(n : ℚ_[p])‖ := by
      have := Padic.nonarchimedean x (n : ℚ_[p])
      rw [← heq, max_self] at this
      exact this
    have v0 := valuation_eq_of_norm_eq hx0 hnQ heq.symm
    have v1 := valuation_eq_of_norm_eq hx1 hnQ (le_antisymm hle₁ h₁)
    have v2 := valuation_eq_of_norm_eq hx2 hnQ (le_antisymm hle₂ h₂)
    have hvn : (n : ℚ_[p]).valuation = 1 := by rw [Padic.valuation_intCast, hn]; rfl
    have := congrArg Padic.valuation hyx
    rw [Padic.valuation_pow, Padic.valuation_mul (mul_ne_zero hx0 hx1) hx2,
      Padic.valuation_mul hx0 hx1, v0, v1, v2, hvn] at this
    push_cast at this
    omega
  · -- `v(x) > v(n)`: the class of `(0, 0)`
    have e1 : SqEq (x - n) (-n) := sqEq_of_norm_sub_lt hp2 (neg_ne_zero.mpr hnQ) (by
      rw [show x - n - -(n : ℚ_[p]) = x by ring, hnn]; exact hgt)
    have e2 : SqEq (x + n) n := sqEq_of_norm_sub_lt hp2 hnQ (by
      rw [show x + n - (n : ℚ_[p]) = x by ring]; exact hgt)
    have e0 : SqEq x (-1) :=
      (sqEq_of_isSquare_mul hsq hx0 hx1 hx2 e1 e2).trans ⟨n, hnQ, by ring⟩
    exact Or.inr (Or.inl ⟨e0, e1, e2⟩)

theorem TorsionClass.of_sqEq {K : Type*} [Field K] {n : ℤ} {a₀ a₁ a₂ u₀ u₁ u₂ : K}
    (h : TorsionClass n u₀ u₁ u₂) (h₀ : SqEq a₀ u₀) (h₁ : SqEq a₁ u₁) (h₂ : SqEq a₂ u₂) :
    TorsionClass n a₀ a₁ a₂ := by
  rcases h with ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩
  · exact Or.inl ⟨h₀.trans e₀, h₁.trans e₁, h₂.trans e₂⟩
  · exact Or.inr (Or.inl ⟨h₀.trans e₀, h₁.trans e₁, h₂.trans e₂⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h₀.trans e₀, h₁.trans e₁, h₂.trans e₂⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h₀.trans e₀, h₁.trans e₁, h₂.trans e₂⟩))

/-- **At an odd prime `p ∥ n`** the invariants `lam p` of a locally soluble triple are those of a
2-torsion triple `(1, 1, 1)`, `(-1, -n, n)`, `(n, 2, 2n)` or `(-n, -2n, 2)`. -/
theorem lam_of_localTriple (hp2 : p ≠ 2) {n a₀ a₁ a₂ : ℤ} (hn : padicValInt p n = 1)
    (h : LocalTriple ℚ_[p] n a₀ a₁ a₂) :
    (lam p a₀ = 0 ∧ lam p a₁ = 0 ∧ lam p a₂ = 0) ∨
      (lam p a₀ = lam p (-1) ∧ lam p a₁ = lam p (-n) ∧ lam p a₂ = lam p n) ∨
      (lam p a₀ = lam p n ∧ lam p a₁ = lam p 2 ∧ lam p a₂ = lam p (2 * n)) ∨
      (lam p a₀ = lam p (-n) ∧ lam p a₁ = lam p (-2 * n) ∧ lam p a₂ = lam p 2) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨u₀, u₁, u₂, hu, h₀, h₁, h₂⟩ := h
  obtain ⟨n₀, n₁, n₂⟩ := hu.ne_zero hn0
  have ha₀ : a₀ ≠ 0 := by have := h₀.ne_zero n₀; exact_mod_cast this
  have ha₁ : a₁ ≠ 0 := by have := h₁.ne_zero n₁; exact_mod_cast this
  have ha₂ : a₂ ≠ 0 := by have := h₂.ne_zero n₂; exact_mod_cast this
  have key : ∀ (a b : ℤ), a ≠ 0 → b ≠ 0 → SqEq (a : ℚ_[p]) (b : ℚ_[p]) → lam p a = lam p b :=
    fun a b ha hb hab ↦ lam_eq_of_sqEq ha hb hab
  have h2n : (2 : ℤ) * n ≠ 0 := mul_ne_zero two_ne_zero hn0
  rcases (torsionClass_of_isDescentTriple hp2 hn hu).of_sqEq h₀ h₁ h₂ with
    ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩ | ⟨e₀, e₁, e₂⟩
  · rw [← lam_one (p := p)]
    exact Or.inl ⟨key _ _ ha₀ one_ne_zero (by simpa using e₀),
      key _ _ ha₁ one_ne_zero (by simpa using e₁), key _ _ ha₂ one_ne_zero (by simpa using e₂)⟩
  · refine Or.inr (Or.inl ⟨key _ _ ha₀ (by norm_num) (by simpa using e₀),
      key _ _ ha₁ (neg_ne_zero.mpr hn0) (by simpa using e₁), key _ _ ha₂ hn0 e₂⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨key _ _ ha₀ hn0 e₀, key _ _ ha₁ two_ne_zero (by simpa using e₁),
      key _ _ ha₂ h2n (by simpa using e₂)⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨key _ _ ha₀ (neg_ne_zero.mpr hn0) (by simpa using e₀),
      key _ _ ha₁ (by simpa using h2n) (by simpa using e₁),
      key _ _ ha₂ two_ne_zero (by simpa using e₂)⟩))

end Ramified

/-! ### The prime `2` -/

section Dyadic

theorem not_two_dvd_of_odd {c : ℤ} (hc : Odd c) : ¬ ((2 : ℕ) : ℤ) ∣ c := fun hd ↦
  (Int.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr (by exact_mod_cast hd))

/-- **At `2`, for odd `n`**: the valuations of `x - n` and `x + n` have the same parity. -/
theorem even_valuation_add_of_isDescentTriple_two {n : ℤ} (hn : Odd n) {u₀ u₁ u₂ : ℚ_[2]}
    (h : IsDescentTriple n u₀ u₁ u₂) : Even (u₁.valuation + u₂.valuation) := by
  have hn2 := not_two_dvd_of_odd hn
  have hn0 : n ≠ 0 := by rintro rfl; exact hn2 (dvd_zero _)
  have hnQ : (n : ℚ_[2]) ≠ 0 := by exact_mod_cast hn0
  have hvn : (n : ℚ_[2]).valuation = 0 := valuation_intCast_of_not_dvd hn2
  have hnn : ¬ ((2 : ℕ) : ℤ) ∣ n * n := not_dvd_mul_of_prime Nat.prime_two hn2 hn2
  simp only [Int.even_iff]
  rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
    ⟨x, y, hy, hxy, h₀, h₁, h₂⟩
  · simp [Padic.valuation_one]
  · rw [padic_valuation_neg, hvn]; rfl
  · have e1 : 2 * (n : ℚ_[2]) ^ 2 = ((((2 : ℕ) : ℤ) ^ 1 * (n * n) : ℤ) : ℚ_[2]) := by
      push_cast; ring
    have e2 : 2 * (n : ℚ_[2]) = ((((2 : ℕ) : ℤ) ^ 1 * n : ℤ) : ℚ_[2]) := by push_cast; ring
    rw [e1, e2, valuation_intCast_of_eq rfl hnn, valuation_intCast_of_eq rfl hn2]
    rfl
  · have e1 : -2 * (n : ℚ_[2]) = ((((2 : ℕ) : ℤ) ^ 1 * (-n) : ℤ) : ℚ_[2]) := by push_cast; ring
    have e2 : 2 * (n : ℚ_[2]) ^ 2 = ((((2 : ℕ) : ℤ) ^ 1 * (n * n) : ℤ) : ℚ_[2]) := by
      push_cast; ring
    rw [e1, e2, valuation_intCast_of_eq rfl (fun h ↦ hn2 (dvd_neg.mp h)),
      valuation_intCast_of_eq rfl hnn]
    rfl
  · subst u₀ u₁ u₂
    have hyx : y ^ 2 = x * (x - n) * (x + n) := by rw [hxy]; ring
    have hprod : x * (x - n) * (x + n) ≠ 0 := hyx ▸ pow_ne_zero 2 hy
    have hx0 : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod)
    have hx1 : x - n ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
    have hx2 : x + n ≠ 0 := right_ne_zero_of_mul hprod
    have hsum : 2 * y.valuation = x.valuation + (x - n).valuation + (x + n).valuation := by
      have := congrArg Padic.valuation hyx
      rw [Padic.valuation_pow, Padic.valuation_mul (mul_ne_zero hx0 hx1) hx2,
        Padic.valuation_mul hx0 hx1] at this
      push_cast at this
      linarith
    rcases lt_trichotomy x.valuation 0 with hlt | heq | hgt
    · have e1 := (valuation_add_of_lt hx0 (neg_ne_zero.mpr hnQ)
        (by rw [padic_valuation_neg, hvn]; exact hlt)).2
      have e2 := (valuation_add_of_lt hx0 hnQ (by rw [hvn]; exact hlt)).2
      rw [← sub_eq_add_neg] at e1
      rw [e1, e2]
      omega
    · omega
    · have e1 := (valuation_add_of_lt (neg_ne_zero.mpr hnQ) hx0
        (by rw [padic_valuation_neg, hvn]; exact hgt)).2
      have e2 := (valuation_add_of_lt hnQ hx0 (by rw [hvn]; exact hgt)).2
      rw [show -(n : ℚ_[2]) + x = x - n by ring, padic_valuation_neg, hvn] at e1
      rw [show (n : ℚ_[2]) + x = x + n by ring, hvn] at e2
      rw [e1, e2]
      rfl

/-- **At `2`, for odd `n`**: `v₂(a₁) ≡ v₂(a₂) (mod 2)` for a locally soluble triple. -/
theorem even_padicValInt_add_of_localTriple_two {n a₀ a₁ a₂ : ℤ} (hn : Odd n)
    (h : LocalTriple ℚ_[2] n a₀ a₁ a₂) : Even (padicValInt 2 a₁ + padicValInt 2 a₂) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact not_two_dvd_of_odd hn (dvd_zero _)
  obtain ⟨u₀, u₁, u₂, hu, -, h₁, h₂⟩ := h
  obtain ⟨-, n₁, n₂⟩ := hu.ne_zero hn0
  have e := even_valuation_add_of_isDescentTriple_two hn hu
  obtain ⟨m₁, hm₁⟩ := h₁.valuation n₁
  obtain ⟨m₂, hm₂⟩ := h₂.valuation n₂
  rw [Padic.valuation_intCast] at hm₁ hm₂
  simp only [Int.even_iff, Nat.even_iff] at *
  omega

/-- **At `2`, for `n = 2m` with `m` odd**: if the first and third integers of a locally soluble
triple are odd, the first is `1` modulo `4`. -/
theorem emod_four_of_localTriple_two {n m a₀ a₁ a₂ : ℤ} (hnm : n = 2 * m) (hm : Odd m)
    (h : LocalTriple ℚ_[2] n a₀ a₁ a₂) (ha₀ : Odd a₀) (ha₂ : Odd a₂) : a₀ % 4 = 1 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj⟩ := hm
    omega
  have hnQ : (n : ℚ_[2]) ≠ 0 := by exact_mod_cast hn0
  have hvn : (n : ℚ_[2]).valuation = 1 := by
    have := valuation_intCast_of_eq (p := 2) (N := n) (k := 1) (N' := m) (by rw [hnm]; push_cast; ring)
      (not_two_dvd_of_odd hm)
    simpa using this
  have hva₀ : (a₀ : ℚ_[2]).valuation = 0 := valuation_intCast_of_not_dvd (not_two_dvd_of_odd ha₀)
  have hva₂ : (a₂ : ℚ_[2]).valuation = 0 := valuation_intCast_of_not_dvd (not_two_dvd_of_odd ha₂)
  have hA : (a₀ : ZMod (2 ^ 3)) * (a₀ : ZMod (2 ^ 3)) = 1 := by
    obtain ⟨j, hj⟩ := ha₀
    rw [hj]
    push_cast
    generalize (j : ZMod (2 ^ 3)) = J
    revert J
    decide
  have hN : (n : ZMod (2 ^ 3)) * (n : ZMod (2 ^ 3)) = 4 := by
    obtain ⟨j, hj⟩ := hm
    rw [hnm, hj]
    push_cast
    generalize (j : ZMod (2 ^ 3)) = J
    revert J
    decide
  suffices hres : (a₀ : ZMod (2 ^ 3)) = 1 ∨ (a₀ : ZMod (2 ^ 3)) = 5 by
    rcases hres with hr | hr
    · have : ((a₀ - 1 : ℤ) : ZMod (2 ^ 3)) = 0 := by push_cast; rw [hr, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      push_cast at this
      omega
    · have : ((a₀ - 5 : ℤ) : ZMod (2 ^ 3)) = 0 := by push_cast; rw [hr, sub_self]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      push_cast at this
      omega
  -- the residue computation for `Y² = a₀³ - n² a₀ s⁴` with `s` integral
  have integral : ∀ s : ℚ_[2], 0 ≤ s.valuation → ∀ Y : ℚ_[2],
      Y ^ 2 = (a₀ : ℚ_[2]) ^ 3 - (n : ℚ_[2]) ^ 2 * a₀ * s ^ 4 →
      (a₀ : ZMod (2 ^ 3)) = 1 ∨ (a₀ : ZMod (2 ^ 3)) = 5 := by
    intro s hs Y hY
    have hs1 : ‖s‖ ≤ 1 := (Padic.norm_le_one_iff_val_nonneg s).mpr hs
    let S : ℤ_[2] := ⟨s, hs1⟩
    let R : ℤ_[2] := (a₀ : ℤ_[2]) ^ 3 - (n : ℤ_[2]) ^ 2 * a₀ * S ^ 4
    have hR : (R : ℚ_[2]) = Y ^ 2 := by
      rw [hY]
      simp only [R, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_intCast]
      rfl
    have hY1 : ‖Y‖ ≤ 1 := by
      have : ‖Y‖ ^ 2 ≤ 1 := by rw [← norm_pow, ← hR]; exact PadicInt.norm_le_one R
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
    let Yz : ℤ_[2] := ⟨Y, hY1⟩
    have hYR : Yz * Yz = R := PadicInt.ext (by rw [PadicInt.coe_mul, hR, sq])
    have h8 := congrArg (PadicInt.toZModPow 3) hYR
    simp only [map_mul, map_sub, map_pow, map_intCast, R] at h8
    have key : ∀ A Y S : ZMod (2 ^ 3), A * A = 1 → Y * Y = A ^ 3 - 4 * A * S ^ 4 →
        A = 1 ∨ A = 5 := by decide
    exact key _ _ (PadicInt.toZModPow 3 S) hA (by
      rw [h8]
      linear_combination (-(a₀ : ZMod (2 ^ 3)) * (PadicInt.toZModPow 3 S) ^ 4) * hN)
  obtain ⟨u₀, u₁, u₂, hu, h₀, -, h₂⟩ := h
  obtain ⟨n₀, -, n₂⟩ := hu.ne_zero hn0
  obtain ⟨m₂, hm₂⟩ := h₂.valuation n₂
  rw [hva₂] at hm₂
  rcases hu with ⟨rfl, -, -⟩ | ⟨-, -, rfl⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ |
    ⟨x, y, hy, hxy, h₀', -, h₂'⟩
  · obtain ⟨s, hs, hs'⟩ := h₀
    exact integral 0 (by simp) (s ^ 3) (by rw [hs']; ring)
  · rw [hvn] at hm₂
    omega
  · obtain ⟨m₀, hm₀⟩ := h₀.valuation n₀
    rw [hva₀, hvn] at hm₀
    omega
  · obtain ⟨m₀, hm₀⟩ := h₀.valuation n₀
    rw [hva₀, padic_valuation_neg, hvn] at hm₀
    omega
  · subst u₀ u₂
    obtain ⟨s, hs, hs'⟩ := h₀
    have hx0 : x ≠ 0 := n₀
    have hvx : x.valuation + 2 * s.valuation = 0 := by
      have := congrArg Padic.valuation hs'
      rw [hva₀, Padic.valuation_mul hx0 (pow_ne_zero 2 hs), Padic.valuation_pow] at this
      push_cast at this
      linarith
    rcases le_or_gt 0 s.valuation with hs0 | hs0
    · exact integral s hs0 (y * s ^ 3) (by rw [hs']; linear_combination s ^ 6 * hxy)
    · exfalso
      have e := (valuation_add_of_lt hnQ hx0 (by rw [hvn]; omega)).2
      rw [add_comm, hvn] at e
      rw [e] at hm₂
      omega

end Dyadic

end TauTrack.CongruentDescent
