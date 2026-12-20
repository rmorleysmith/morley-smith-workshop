module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CharacterSum
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree

/-!
# The trace of Frobenius modulo `p` is the Hasse invariant

**Theorem** (Hasse 1934; Deuring 1941). For a Weierstrass curve `W` over `𝔽_p`, `p` odd,
`a_p(W) ≡ [x^{p−1}] Ψ₂Sq(x)^{(p−1)/2} (mod p)`, where `Ψ₂Sq = (2y + a₁x + a₃)² = 4x³ + b₂x² +
2b₄x + b₆` (`frobeniusTrace_eq_coeff`).

## The argument

* `a_p = −∑_x χ(Ψ₂Sq(x))` with `χ` the quadratic character (TauCeti's
  `frobeniusTrace_eq_neg_sum_quadraticChar`).
* Euler's criterion: `χ(t) = t^{(p−1)/2}` in `𝔽_p`.
* `∑_{x ∈ 𝔽_q} x^k` is `−1` for `k = q − 1`, and `0` for `0 ≤ k < 2(q − 1)`, `k ≠ q − 1`
  (`sum_pow_card_sub_one`, `sum_pow_of_lt`); so the sum of a polynomial of degree `< 2(q − 1)`
  over `𝔽_q` is `−` its coefficient of `x^{q−1}` (`sum_eval_eq_neg_coeff`). Here the degree is
  `3(p − 1)/2`.

## Classical links

* The coefficient `[x^{p−1}] Ψ₂Sq^{(p−1)/2}` is the Hasse invariant of `W`, the matrix of the
  Cartier operator on `H⁰(W, Ω¹)` and of Frobenius on `H¹(W, 𝒪)` (Hasse–Witt 1936); `W` is
  supersingular exactly when it vanishes (Silverman, *AEC* V.4.1).
* For Legendre's form it is Deuring's polynomial `H_p(λ)`.

## References

* H. Hasse, E. Witt, *Zyklische unverzweigte Erweiterungskörper vom Primzahlgrade p über einem
  algebraischen Funktionenkörper der Charakteristik p*, Monatsh. Math. Phys. 43 (1936).
* M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*, Abh. Math. Sem.
  Hamburg 14 (1941).
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., §V.4.
-/

@[expose] public section

open Polynomial Finset

namespace TauTrack.Szpiro.Hasse

variable {K : Type*} [Field K] [Fintype K]

theorem sum_pow_card_sub_one : ∑ x : K, x ^ (Fintype.card K - 1) = -1 := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have h : ∀ x : K, x ^ (Fintype.card K - 1) = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · rw [hx, zero_pow (by omega)]
    · exact FiniteField.pow_card_sub_one_eq_one x hx
  rw [Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, nsmul_one, Finset.filter_ne' univ 0, card_erase_of_mem (mem_univ _),
    card_univ, Nat.cast_sub hq.le, FiniteField.cast_card_eq_zero]
  simp

theorem sum_pow_of_lt {k : ℕ} (h1 : Fintype.card K - 1 < k) (h2 : k < 2 * (Fintype.card K - 1)) :
    ∑ x : K, x ^ k = 0 := by
  have h : ∀ x : K, x ^ k = x ^ (k - (Fintype.card K - 1)) := by
    intro x
    by_cases hx : x = 0
    · rw [hx, zero_pow (by omega), zero_pow (by omega)]
    · conv_lhs => rw [← Nat.sub_add_cancel h1.le, pow_add,
        FiniteField.pow_card_sub_one_eq_one x hx, mul_one]
  rw [Finset.sum_congr rfl fun x _ ↦ h x]
  exact FiniteField.sum_pow_lt_card_sub_one (K := K) (i := k - (Fintype.card K - 1)) (by omega)

/-- **The sum of a polynomial of degree `< 2(q − 1)` over `𝔽_q`** is `−` its coefficient of
`x^{q−1}`. -/
theorem sum_eval_eq_neg_coeff (P : K[X]) (hP : P.natDegree < 2 * (Fintype.card K - 1)) :
    ∑ x : K, P.eval x = -P.coeff (Fintype.card K - 1) := by
  simp_rw [eval_eq_sum_range' hP]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single (Fintype.card K - 1)]
  · rw [sum_pow_card_sub_one]
    ring
  · intro k hk hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [FiniteField.sum_pow_lt_card_sub_one (K := K) (i := k) h, mul_zero]
    · rw [sum_pow_of_lt h (mem_range.mp hk), mul_zero]
  · intro h
    exfalso
    have hq : 1 < Fintype.card K := Fintype.one_lt_card
    exact h (mem_range.mpr (by omega))

/-- **The trace of Frobenius modulo `p` is the Hasse invariant**: for a Weierstrass curve over
`𝔽_p`, `p` odd, `a_p ≡ [x^{p−1}] Ψ₂Sq(x)^{(p−1)/2} (mod p)`, with
`Ψ₂Sq = 4x³ + b₂x² + 2b₄x + b₆ = (2y + a₁x + a₃)²`. -/
theorem frobeniusTrace_eq_coeff (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (W : WeierstrassCurve (ZMod p)) :
    ((W.frobeniusTrace : ℤ) : ZMod p) = (W.Ψ₂Sq ^ (p / 2)).coeff (p - 1) := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  rw [W.frobeniusTrace_eq_neg_sum_quadraticChar hchar]
  push_cast
  simp_rw [quadraticChar_eq_pow_of_char_ne_two' hchar, ZMod.card, ← Polynomial.eval_pow]
  have hdeg : (W.Ψ₂Sq ^ (p / 2)).natDegree < 2 * (Fintype.card (ZMod p) - 1) := by
    rw [ZMod.card]
    calc (W.Ψ₂Sq ^ (p / 2)).natDegree ≤ p / 2 * W.Ψ₂Sq.natDegree := natDegree_pow_le
      _ ≤ p / 2 * 3 := Nat.mul_le_mul_left _ W.natDegree_Ψ₂Sq_le
      _ < 2 * (p - 1) := by omega
  rw [sum_eval_eq_neg_coeff _ hdeg, ZMod.card, neg_neg]

end TauTrack.Szpiro.Hasse
