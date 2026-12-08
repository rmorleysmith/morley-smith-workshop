import TauTrack.S73.LegendreThreeSquares
import TauTrack.S73.ThetaCube

/-!
# Corollaries of Gauss's three-squares formula (S73 route B, after B0)

* **`legendre`**: Legendre's three-square theorem, `r₃(n) ≠ 0 ↔ n ≠ 4ᵃ(8b + 7)`.
  - The excluded `n` come from `r3_eight_mul_add_seven` and `r3_four_mul`.
  - Every other `n` is `4ᵃm` with `m ≡ 1, 2, 3, 5, 6 (mod 8)` or `m = 0`, and
    `r3_ne_zero_of_mod_eight` (B0) applies to `m`.
* **`eureka`**: Gauss's *Eureka* theorem (diary, 10 July 1796): every `n` is a sum of three
  triangular numbers.
  - `8n + 3` is a sum of three squares, and all three are odd (`odd_of_mod_eight_three`).
  - `(2a + 1)² = 8·a(a + 1)/2 + 1`.
* **`class_number_relation`**: the class-number relation from Jacobi's four-square theorem.
  - `θ · θ³ = θ⁴` is `ThetaCube.phi_mul_r3`.
  - With `gauss` it reads, for `n ≥ 1`,
    `∑_{i + j = n} r₁(i)(H(4j) − 2H(j)) = (2/3)(σ(n) − 4σ(n/4))`.
  - Here `r₁(i) = coeff i φ` is `1` at `0`, `2` at a positive square and `0` otherwise
    (S56 `coeff_phi`), and the `σ(n/4)` term is present only when `4 ∣ n`.

Classical: Legendre (1798) and Gauss (1801, art. 291–292); Gauss's diary entry
"ΕΥΡΗΚΑ num = Δ + Δ + Δ". Relations between Hurwitz class numbers and divisor sums of this kind
go back to Kronecker (1860) and Hurwitz (1885) `[memory]`. No novelty is claimed.
-/

open PowerSeries Finset

namespace TauTrack.S73.GaussCorollaries

open TauTrack.S54 TauTrack.S73.LatticeShells TauTrack.S73.GaussSquareClass
  TauTrack.S73.LegendreThreeSquares

/-! ## Legendre's theorem -/

theorem r3_four_pow_mul (a m : ℕ) : r3 (4 ^ a * m) = r3 m := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, r3_four_mul, ih]

/-- The excluded integers `4ᵃ(8b + 7)` are not sums of three squares. -/
theorem r3_exceptional (a b : ℕ) : r3 (4 ^ a * (8 * b + 7)) = 0 := by
  rw [r3_four_pow_mul, r3_eight_mul_add_seven]

/-- Every `n` outside `{4ᵃ(8b + 7)}` is a sum of three squares. -/
theorem r3_ne_zero_of_not_exceptional :
    ∀ n : ℕ, (¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) → r3 n ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [r3_zero]
      exact one_ne_zero
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      rw [r3_four_mul]
      exact ih m (by omega) fun ⟨a, b, hab⟩ => hn ⟨a + 1, b, by rw [hab]; ring⟩
    · have h7 : n % 8 ≠ 7 := fun h7 => hn ⟨0, n / 8, by rw [pow_zero, one_mul]; omega⟩
      exact r3_ne_zero_of_mod_eight (by omega)

/-- **Legendre's three-square theorem** (1798): `n` is a sum of three squares if and only if it
is not of the form `4ᵃ(8b + 7)`. -/
theorem legendre (n : ℕ) : r3 n ≠ 0 ↔ ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7) := by
  refine ⟨?_, r3_ne_zero_of_not_exceptional n⟩
  rintro h ⟨a, b, rfl⟩
  exact h (r3_exceptional a b)

/-! ## Gauss's Eureka theorem -/

/-- If `x² + y² + z² ≡ 3 (mod 8)` then `x`, `y`, `z` are odd. -/
theorem odd_of_mod_eight_three {x y z : ℕ} (h : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 3) :
    x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  have key : ∀ a b c : Fin 8, ((a : ℕ) ^ 2 + (b : ℕ) ^ 2 + (c : ℕ) ^ 2) % 8 = 3 →
      (a : ℕ) % 2 = 1 ∧ (b : ℕ) % 2 = 1 ∧ (c : ℕ) % 2 = 1 := by
    decide +kernel
  have hmod : x ^ 2 + y ^ 2 + z ^ 2 ≡ (x % 8) ^ 2 + (y % 8) ^ 2 + (z % 8) ^ 2 [MOD 8] :=
    (((Nat.mod_modEq x 8).symm.pow 2).add ((Nat.mod_modEq y 8).symm.pow 2)).add
      ((Nat.mod_modEq z 8).symm.pow 2)
  have h' : ((x % 8) ^ 2 + (y % 8) ^ 2 + (z % 8) ^ 2) % 8 = 3 := by
    rw [Nat.ModEq] at hmod
    omega
  have := key ⟨x % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 8, Nat.mod_lt _ (by norm_num)⟩
    ⟨z % 8, Nat.mod_lt _ (by norm_num)⟩ h'
  simp only at this
  omega

/-- `a(a + 1)` is even, as `2·(a(a + 1)/2)`. -/
theorem odd_sq_eq (a : ℕ) : (2 * a + 1) ^ 2 = 8 * (a * (a + 1) / 2) + 1 := by
  obtain ⟨A, hA⟩ := Nat.even_mul_succ_self a
  have e : (2 * a + 1) ^ 2 = 4 * (a * (a + 1)) + 1 := by ring
  rw [e, hA]
  omega

/-- **Gauss's Eureka theorem** (1796): every natural number is a sum of three triangular
numbers `a(a + 1)/2`. -/
theorem eureka (n : ℕ) :
    ∃ a b c : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + c * (c + 1) / 2 := by
  have h3 : r3 (8 * n + 3) ≠ 0 := r3_ne_zero_of_mod_eight (by omega)
  obtain ⟨k, hk⟩ := Finset.card_ne_zero.mp h3
  rw [mem_shell_iff, normSq, Fin.sum_univ_three] at hk
  obtain ⟨hx, hy, hz⟩ := odd_of_mod_eight_three (x := (k 0).natAbs) (y := (k 1).natAbs)
    (z := (k 2).natAbs) (by rw [hk]; omega)
  obtain ⟨a, ha⟩ : ∃ a, (k 0).natAbs = 2 * a + 1 := ⟨(k 0).natAbs / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, (k 1).natAbs = 2 * b + 1 := ⟨(k 1).natAbs / 2, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, (k 2).natAbs = 2 * c + 1 := ⟨(k 2).natAbs / 2, by omega⟩
  rw [ha, hb, hc, odd_sq_eq, odd_sq_eq, odd_sq_eq] at hk
  exact ⟨a, b, c, by omega⟩

/-! ## A class-number relation from `θ · θ³ = θ⁴` -/

/-- **Jacobi's four-square theorem through `r₃`**, coefficientwise:
`∑_{i + j = n} r₁(i) r₃(j) = [n = 0] + 8σ(n) − 32σ(n/4)`. -/
theorem sum_r3 (n : ℕ) :
    ∑ ij ∈ antidiagonal n, coeff ij.1 Lattice.phi * (r3 ij.2 : ℤ) =
      (if n = 0 then 1 else 0) + 8 * ∑ d ∈ n.divisors, (d : ℤ) -
        32 * (if 4 ∣ n then ∑ d ∈ (n / 4).divisors, (d : ℤ) else 0) := by
  have h := congrArg (coeff n) ThetaCube.phi_mul_r3
  rw [coeff_mul] at h
  simp only [coeff_mk] at h
  rw [h, map_sub, map_add, coeff_one, coeff_C_mul, coeff_C_mul, coeff_expand,
    S56.coeff_sigmaS]
  split_ifs <;> simp [S56.coeff_sigmaS]

/-- **A class-number relation**: for `n ≥ 1`,
`∑_{i + j = n} r₁(i)(H(4j) − 2H(j)) = (2/3)(σ(n) − 4σ(n/4))`, where `r₁(i) = coeff i φ` and the
`σ(n/4)` term is present only when `4 ∣ n`. It is Jacobi's four-square theorem
(`θ · θ³ = θ⁴`) with Gauss's formula substituted for `r₃`. -/
theorem class_number_relation {n : ℕ} (hn : n ≠ 0) :
    ∑ ij ∈ antidiagonal n, ((coeff ij.1 Lattice.phi : ℤ) : ℚ) *
        (TauCeti.hurwitzClassNumber (4 * ij.2) - 2 * TauCeti.hurwitzClassNumber ij.2) =
      2 / 3 * (∑ d ∈ n.divisors, (d : ℚ) -
        if 4 ∣ n then 4 * ∑ d ∈ (n / 4).divisors, (d : ℚ) else 0) := by
  have h := congrArg (fun z : ℤ => (z : ℚ)) (sum_r3 n)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_add,
    hn, ↓reduceIte] at h
  have h12 : ∑ ij ∈ antidiagonal n, ((coeff ij.1 Lattice.phi : ℤ) : ℚ) * (r3 ij.2 : ℚ) =
      12 * ∑ ij ∈ antidiagonal n, ((coeff ij.1 Lattice.phi : ℤ) : ℚ) *
        (TauCeti.hurwitzClassNumber (4 * ij.2) - 2 * TauCeti.hurwitzClassNumber ij.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [gauss']
    ring
  split_ifs at h ⊢ with h4
  · push_cast at h
    linear_combination (1 / 12 : ℚ) * (h12.symm.trans h)
  · push_cast at h
    linear_combination (1 / 12 : ℚ) * (h12.symm.trans h)

end TauTrack.S73.GaussCorollaries
