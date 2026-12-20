module

public import TauTrack.Szpiro.HasseInvariant
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Cartier's identity for a formal point

**Theorem** (Cartier 1957; Manin 1961). Let `W` be a Weierstrass curve over `𝔽_p`, `p` odd, and
let `x = A/q²`, `2y + a₁x + a₃ = B/q³` be a point of `W` over `𝔽_p((q))`, with `A, B ∈ 𝔽_p⟦q⟧`,
`A(0) ≠ 0`, whose invariant differential is `dx/(2y + a₁x + a₃) = h(q) dq` with `h(0) = 1`. Then
`a_p(W) ≡ [q^{p−1}] h (mod p)` (`frobeniusTrace_eq_coeff_pred`).

## The argument

Write `n = (p − 1)/2`, `θ = q d/dq` (`theta`), and `c_k` for the coefficients of `Ψ₂Sq(x)^n`.

* In `q`-coordinates the hypotheses read `B² = q⁶Ψ₂Sq(A/q²)` and `θA − 2A = hB`. Hence
  `h·B^p = B^{p−1}(θA − 2A) = ∑_{k + l = 3n} c_k A^k q^{2l}(θA − 2A)` (Mathlib's
  `Polynomial.homogenize`).
* Over `𝔽_p`, `B^p = B(q^p)`, so the coefficient of `q^{p−1}` on the left is `h_{p−1}·B(0)`
  (`coeff_pred_mul_pow`).
* On the right, `(k + 1)·A^k q^{2l}(θA − 2A) = θV + V` with `V = A^{k+1}q^{2l}`, because
  `2k + 2l + 3 = 3p`; and `θV + V` has no `q^{p−1}` term (`coeff_pred_theta_add`). Only `k = p − 1`
  survives, with `−2A(0)^p c_{p−1}` (`coeff_pred_term`).
* With `B(0) = −2A(0)`, `h_{p−1} = c_{p−1}` (`coeff_pred_mul_eq`), the Hasse invariant, which is
  `a_p(W)` modulo `p` (`Hasse.frobeniusTrace_eq_coeff`).

## Classical links

* The Cartier operator `C(q^m dq) = q^{(m+1)/p − 1} dq` (`p ∣ m + 1`), `0` otherwise, kills exact
  differentials and satisfies `C(g^p ω) = g C(ω)`; on the invariant differential of `W` it is
  multiplication by the Hasse invariant (Cartier 1957; Manin's Hasse–Witt matrix, 1961). The
  identity here is its `q⁰` coefficient: `C(h dq) = (∑_m h_{pm+p−1} q^m) dq = H·h dq`.
* Comparing all coefficients gives `a(mp) ≡ H·a(m) (mod p)`, the congruences of Atkin and
  Swinnerton-Dyer (1971) and of Honda's formal groups (1968).

## References

* P. Cartier, *Une nouvelle opération sur les formes différentielles*, C. R. Acad. Sci. Paris 244
  (1957).
* Yu. I. Manin, *The Hasse–Witt matrix of an algebraic curve*, Izv. Akad. Nauk SSSR 25 (1961).
* T. Honda, *Formal groups and zeta-functions*, Osaka J. Math. 5 (1968).
* N. M. Katz, *Crystalline cohomology, Dieudonné modules, and Jacobi sums*, Tata Inst. (1981).
-/

@[expose] public section

open PowerSeries Finset

namespace TauTrack.Szpiro.Cartier

section Theta

variable {R : Type*} [CommRing R]

/-- `θ = q d/dq` on `R⟦q⟧`. -/
noncomputable def theta (f : R⟦X⟧) : R⟦X⟧ := X * d⁄dX f

theorem coeff_theta (f : R⟦X⟧) (n : ℕ) : coeff n (theta f) = n * coeff n f := by
  rcases n with _ | n
  · simp [theta]
  · rw [theta, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem constantCoeff_theta (f : R⟦X⟧) : constantCoeff (theta f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_theta]
  simp

theorem theta_add (f g : R⟦X⟧) : theta (f + g) = theta f + theta g := by
  simp only [theta, map_add, mul_add]

theorem theta_sub (f g : R⟦X⟧) : theta (f - g) = theta f - theta g := by
  simp only [theta, map_sub, mul_sub]

theorem theta_mul (f g : R⟦X⟧) : theta (f * g) = theta f * g + f * theta g := by
  simp only [theta, Derivation.leibniz, smul_eq_mul]
  ring

theorem theta_pow (f : R⟦X⟧) (n : ℕ) : theta (f ^ n) = n * f ^ (n - 1) * theta f := by
  simp only [theta, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  ring

theorem theta_X_pow (s : ℕ) : theta (X ^ s : R⟦X⟧) = (s : R⟦X⟧) * X ^ s := by
  ext n
  rw [coeff_theta, coeff_X_pow, ← map_natCast (C (R := R)), coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [h]
  · simp

theorem theta_C_mul (c : R) (f : R⟦X⟧) : theta (C c * f) = C c * theta f := by
  rw [theta_mul]
  simp [theta]

theorem theta_one : theta (1 : R⟦X⟧) = 0 := by
  simp [theta]

theorem map_theta {S : Type*} [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    map φ (theta f) = theta (map φ f) := by
  ext n
  simp [coeff_theta, coeff_map]

end Theta

section Homogenize

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem homogenize_pow {P : Polynomial R} {d : ℕ} (hP : P.natDegree ≤ d) (n : ℕ) :
    (P ^ n).homogenize (d * n) = P.homogenize d ^ n := by
  induction n with
  | zero => simp [Polynomial.homogenize_one]
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one, Polynomial.homogenize_mul _ _
      (Polynomial.natDegree_pow_le.trans (by nlinarith)) hP, ih, pow_succ]

/-- `H(a, b) = ∑_{k + l = n} c_k a^k b^l` for the homogenisation of `∑ c_k x^k`. -/
theorem aeval_homogenize (P : Polynomial R) (n : ℕ) (a b : S) :
    MvPolynomial.aeval ![a, b] (P.homogenize n) =
      ∑ kl ∈ antidiagonal n, algebraMap R S (P.coeff kl.1) * a ^ kl.1 * b ^ kl.2 := by
  simp only [Polynomial.homogenize, map_sum, MvPolynomial.aeval_monomial]
  refine sum_congr rfl fun kl _ ↦ ?_
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [mul_assoc]

end Homogenize

section CharP

variable {p : ℕ} [Fact p.Prime]

theorem natCast_self_powerSeries : (p : (ZMod p)⟦X⟧) = 0 := by
  rw [← map_natCast (C (R := ZMod p)), ZMod.natCast_self, map_zero]

/-- The coefficient of `q^{p−1}` of `θV + V` vanishes: `C(dV) = 0` for the Cartier operator. -/
theorem coeff_pred_theta_add (V : (ZMod p)⟦X⟧) : coeff (p - 1) (theta V + V) = 0 := by
  have h : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    rw [show ((p - 1 : ℕ) : ZMod p) + 1 = ((p - 1 + 1 : ℕ) : ZMod p) by push_cast; ring,
      Nat.sub_add_cancel (Fact.out : p.Prime).one_le, ZMod.natCast_self]
  rw [map_add, coeff_theta]
  linear_combination (coeff (p - 1) V) * h

/-- `coeff_{p−1}(h·B^p) = coeff_{p−1}(h)·B(0)`, since `B^p = B(q^p)` over `𝔽_p`. -/
theorem coeff_pred_mul_pow (h B : (ZMod p)⟦X⟧) :
    coeff (p - 1) (h * B ^ p) = coeff (p - 1) h * constantCoeff B := by
  have hp := (Fact.out : p.Prime)
  have hB : ∀ j, coeff j (B ^ p) = if p ∣ j then coeff (j / p) B else 0 := by
    intro j
    have e := FiniteField.PowerSeries.expand_card B
    simp only [ZMod.card] at e
    rw [← e, coeff_expand]
  rw [coeff_mul, sum_eq_single (p - 1, 0)]
  · rw [hB, ite_eq_left (dvd_zero p), Nat.zero_div, coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i, j⟩ hij hne
    rw [mem_antidiagonal] at hij
    have hj : j ≠ 0 := fun h0 ↦ hne (by subst h0; simp_all)
    rw [hB, ite_eq_right, mul_zero]
    exact fun hd ↦ hj (Nat.eq_zero_of_dvd_of_lt hd (by omega))
  · intro h0
    exact absurd (mem_antidiagonal.mpr (by simp)) h0

/-- **One term of `B^{p−1}·dx`.** For `k + l = 3(p − 1)/2`, the coefficient of `q^{p−1}` of
`A^k q^{2l} (θA − 2A)` is `−2A(0)^p` when `l = (p − 1)/2` and `0` otherwise. -/
theorem coeff_pred_term (hp2 : p ≠ 2) (A : (ZMod p)⟦X⟧) {k l : ℕ} (hkl : k + l = 3 * (p / 2)) :
    coeff (p - 1) (A ^ k * (X ^ 2) ^ l * (theta A - 2 * A)) =
      if l = p / 2 then -2 * constantCoeff A ^ p else 0 := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp1 := hp.one_le
  split_ifs with hl
  · have hk : k = p - 1 := by omega
    subst hk hl
    rw [← pow_mul, show 2 * (p / 2) = p - 1 by omega, mul_comm (A ^ (p - 1)), mul_assoc,
      coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      map_mul,
      map_pow, map_sub, constantCoeff_theta, map_mul]
    have : constantCoeff A ^ p = constantCoeff A ^ (p - 1) * constantCoeff A := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    rw [this]
    simp only [map_ofNat]
    ring
  · set V := A ^ (k + 1) * X ^ (2 * l)
    have h3 : ((2 * k + 2 * l + 3 : ℕ) : (ZMod p)⟦X⟧) = 0 := by
      rw [show 2 * k + 2 * l + 3 = 3 * p by omega, Nat.cast_mul, natCast_self_powerSeries,
        mul_zero]
    have key : C ((k + 1 : ℕ) : ZMod p) * (A ^ k * (X ^ 2) ^ l * (theta A - 2 * A)) =
        theta V + V := by
      rw [map_natCast, theta_mul, theta_pow, theta_X_pow, ← pow_mul]
      push_cast at h3 ⊢
      linear_combination (-(A ^ (k + 1) * X ^ (2 * l))) * h3
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      rintro ⟨c, hc⟩
      have hlt : k + 1 < 2 * p := by omega
      rcases c with _ | _ | c
      · omega
      · omega
      · nlinarith [Nat.zero_le (p * c)]
    have h0 := congrArg (coeff (p - 1)) key
    rw [coeff_pred_theta_add, coeff_C_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hne

/-- **Cartier's identity for a formal point.** Let `P` have degree `≤ 3` and let `A, B, h ∈ 𝔽_p⟦q⟧`
satisfy `B² = q⁶P(A/q²)` and `θA − 2A = hB`; that is, `x = A/q²` and `w = B/q³` satisfy
`w² = P(x)` and `θx/w = h`. Then
`coeff_{p−1}(h)·B(0) = [x^{p−1}]P^{(p−1)/2}·(−2A(0)^p)`. -/
theorem coeff_pred_mul_eq (hp2 : p ≠ 2) {P : Polynomial (ZMod p)} (hP : P.natDegree ≤ 3)
    {A B h : (ZMod p)⟦X⟧} (hB : B ^ 2 = MvPolynomial.aeval ![A, X ^ 2] (P.homogenize 3))
    (hθ : theta A - 2 * A = h * B) :
    coeff (p - 1) h * constantCoeff B =
      (P ^ (p / 2)).coeff (p - 1) * (-2 * constantCoeff A ^ p) := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h1 : B ^ (2 * (p / 2)) = MvPolynomial.aeval ![A, X ^ 2] ((P ^ (p / 2)).homogenize
      (3 * (p / 2))) := by
    rw [pow_mul, hB, homogenize_pow hP, map_pow]
  have h2 : B ^ (2 * (p / 2)) * (theta A - 2 * A) = h * B ^ p := by
    have e : 2 * (p / 2) + 1 = p := by omega
    calc B ^ (2 * (p / 2)) * (theta A - 2 * A) = h * B ^ (2 * (p / 2) + 1) := by rw [hθ]; ring
      _ = h * B ^ p := by rw [e]
  rw [← coeff_pred_mul_pow, ← h2, h1, aeval_homogenize, sum_mul, map_sum,
    sum_eq_single (p - 1, p / 2)]
  · rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc,
      mul_assoc,
      coeff_C_mul, ← mul_assoc, coeff_pred_term hp2 A (by omega), ite_eq_left rfl]
  · rintro ⟨k, l⟩ hkl hne
    rw [mem_antidiagonal] at hkl
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc,
      mul_assoc,
      coeff_C_mul, ← mul_assoc, coeff_pred_term hp2 A hkl, ite_eq_right, mul_zero]
    rintro rfl
    exact hne (by simp only [Prod.mk.injEq, and_true]; omega)
  · intro hmem
    exact absurd (mem_antidiagonal.mpr (by simp only; omega)) hmem

theorem aeval_homogenize_Ψ₂Sq {R : Type*} [CommRing R] (W : WeierstrassCurve R) (a b : R⟦X⟧) :
    MvPolynomial.aeval ![a, b] (W.Ψ₂Sq.homogenize 3) =
      4 * a ^ 3 + C W.b₂ * a ^ 2 * b + C (2 * W.b₄) * a * b ^ 2 + C W.b₆ * b ^ 3 := by
  rw [aeval_homogenize, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ, WeierstrassCurve.Ψ₂Sq, Polynomial.coeff_X, Polynomial.coeff_C,
    Polynomial.coeff_X_pow, map_ofNat]
  ring

/-- **The trace of Frobenius from a formal parametrization** (Cartier). Let `W` be a Weierstrass
curve over `𝔽_p`, `p` odd, and let `A, B, h ∈ 𝔽_p⟦q⟧` with `A(0) ≠ 0`, `h(0) = 1`,
`B² = 4A³ + b₂A²q² + 2b₄Aq⁴ + b₆q⁶` and `θA − 2A = hB`: the point
`x = A/q²`, `2y + a₁x + a₃ = B/q³` of `W` over `𝔽_p((q))` with invariant differential
`dx/(2y + a₁x + a₃) = h dq`. Then `a_p(W) ≡ coeff_{p−1}(h) (mod p)`. -/
theorem frobeniusTrace_eq_coeff_pred (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p))
    {A B h : (ZMod p)⟦X⟧}
    (hB : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 + C W.b₆ * X ^ 6)
    (hθ : theta A - 2 * A = h * B) (hA : constantCoeff A ≠ 0) (hh : constantCoeff h = 1) :
    ((W.frobeniusTrace : ℤ) : ZMod p) = coeff (p - 1) h := by
  have hp := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hB' : B ^ 2 = MvPolynomial.aeval ![A, X ^ 2] (W.Ψ₂Sq.homogenize 3) := by
    rw [aeval_homogenize_Ψ₂Sq, hB]
    ring
  have key := coeff_pred_mul_eq hp2 W.natDegree_Ψ₂Sq_le hB' hθ
  have hB0 : constantCoeff B = -2 * constantCoeff A := by
    have := congrArg constantCoeff hθ
    rw [map_sub, constantCoeff_theta, map_mul, map_mul, hh, map_ofNat] at this
    linear_combination -this
  have h2 : (2 : ZMod p) ≠ 0 := by
    refine Ring.two_ne_zero ?_
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  rw [ZMod.pow_card, hB0] at key
  rw [Hasse.frobeniusTrace_eq_coeff p hp2 W, show p - 1 = p - 1 from rfl]
  have hne : -2 * constantCoeff A ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h2) hA
  exact (mul_right_cancel₀ hne (key.trans (by ring))).symm

end CharP

end TauTrack.Szpiro.Cartier
