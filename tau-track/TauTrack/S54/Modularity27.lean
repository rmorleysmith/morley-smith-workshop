import TauTrack.S54.Gauss27
import TauTrack.S54.Level27Series

/-!
# The closing edge at level 27: `a_p(y² + y = x³) = c_p(η(3z)²η(9z)²)`

`eta27Series = q·P(q³)²·P(q⁹)²` with `P(x) = ∏(1 − xⁿ)`, the `q`-expansion of the eta quotient
`η(3z)²η(9z)²` of weight 2 and level 27.

* `two_mul_eta27Series`: `2·η(3z)²η(9z)² = 2·θ_a − θ_b`, with

  `θ_a = Σ_{(n,t) ∈ ℤ²} (3n + 1) q^{(3n+1)² + 27t²}`,
  `θ_b = Σ_{(n,w) ∈ ℤ²} (6n + 1) q^{((6n+1)² + 27(2w+1)²)/4}`:

  two theta series with a linear weight, of the binary forms `x² + 27y²` and `(x² + 27y²)/4` of
  discriminant `−108`, the norm forms of the order `ℤ[3ω]` and of its odd coset in `ℤ[ω]`. From
  `pent_sq_mul_pent_three_sq` (`Level27Series.lean`) with `x = q³`.
* `two_mul_coeff_eta27Series`: so
  **`2c(N) = 2Σ_{(3n+1)² + 27t² = N} (3n + 1) − Σ_{(6n+1)² + 27(2w+1)² = 4N} (6n + 1)`**.
* `coeff_eta27Series_prime`: for a prime `p` with `4p = a² + 27d²` and `a ≡ 2 (mod 3)`, `c(p) = a`.
  By `gauss27_unique` every point on either fibre is `±(a, d)` up to the factor `2`; which of the
  two fibres is inhabited is decided by the parity of `a`, and both give `a`.
* `coeff_eta27Series_of_mod_three`: `c(N) = 0` unless `N ≡ 1 (mod 3)`.
* `frobeniusTrace_curve27_eq_coeff`: **for every prime `p`, the trace of Frobenius of
  `y² + y = x³` over `𝔽_p` is the `p`-th coefficient of `η(3z)²η(9z)²`.** The trace side is
  `gauss27` (`Gauss27.lean`, cubic Jacobi sums) and `frobeniusTrace_curve27_of_not_dvd`.

S54 strand C, stage 4 at level 27 (CS-C4-27 in `docs/S54-PROGRESS.md`).
-/

open PowerSeries Finset

namespace TauTrack.S54

/-- The integer power series `q∏(1 − q^{3n})²(1 − q^{9n})²`, the `q`-expansion of `η(3z)²η(9z)²`. -/
noncomputable def eta27Series : ℤ⟦X⟧ :=
  X * (expand 3 (by norm_num) (pentagonalSeries ℤ)) ^ 2 *
    (expand 9 (by norm_num) (pentagonalSeries ℤ)) ^ 2

namespace Lattice

/-- `θ_a = Σ (3n + 1) X^{(3n+1)² + 27t²}`. -/
noncomputable def theta27a : ℤ⟦X⟧ :=
  ser (fun v : ℤ × ℤ ↦ (3 * v.1 + 1) ^ 2 + 27 * v.2 ^ 2) (fun v ↦ 3 * v.1 + 1)

/-- `θ_b = Σ (6n + 1) X^{9n² + 3n + 27w(w+1) + 7}`; four times the exponent is
`(6n + 1)² + 27(2w + 1)²`. -/
noncomputable def theta27b : ℤ⟦X⟧ :=
  ser (fun v : ℤ × ℤ ↦ 9 * v.1 ^ 2 + 3 * v.1 + 27 * v.2 * (v.2 + 1) + 7) (fun v ↦ 6 * v.1 + 1)

theorem X_mul_expand_A1 :
    X ^ 1 * expand 3 (by norm_num) (A1 * expand 9 (by norm_num) phi) = theta27a := by
  have h9 : ∀ v, 0 ≤ ((9 : ℕ) : ℤ) * sq v := fun v ↦ mul_nonneg (by norm_num) (sq_nonneg' v)
  rw [A1, phi, expand_ser 9 (by norm_num) _ _ sq_nonneg',
    ser_mul _ _ _ _ a1e_nonneg h9 finFib_a1e (finFib_mul 9 (by norm_num) finFib_sq),
    expand_ser 3 (by norm_num) _ _ (fun v ↦ add_nonneg (a1e_nonneg _) (h9 _)),
    X_pow_mul_ser 1 _ _
      (fun v ↦ mul_nonneg (by norm_num) (add_nonneg (a1e_nonneg _) (h9 _))), theta27a]
  exact (ser_congr_exp _ fun v ↦ by unfold a1e sq; push_cast; ring).trans
    (ser_congr fun v ↦ by ring)

theorem X_mul_expand_A2 :
    X ^ 7 * expand 3 (by norm_num) (A2 * expand 9 (by norm_num) psi) = theta27b := by
  have h9 : ∀ v, 0 ≤ ((9 : ℕ) : ℤ) * ob v := fun v ↦ mul_nonneg (by norm_num) (ob_nonneg v)
  rw [A2, psi, expand_ser 9 (by norm_num) _ _ ob_nonneg,
    ser_mul _ _ _ _ a2e_nonneg h9 finFib_a2e (finFib_mul 9 (by norm_num) finFib_ob),
    expand_ser 3 (by norm_num) _ _ (fun v ↦ add_nonneg (a2e_nonneg _) (h9 _)),
    X_pow_mul_ser 7 _ _
      (fun v ↦ mul_nonneg (by norm_num) (add_nonneg (a2e_nonneg _) (h9 _))), theta27b]
  exact (ser_congr_exp _ fun v ↦ by unfold a2e ob; push_cast; ring).trans
    (ser_congr fun v ↦ by ring)

local notation "P" => pentagonalSeries ℤ

/-- **`2·η(3z)²η(9z)² = 2·θ_a − θ_b`.** -/
theorem two_mul_eta27Series : C 2 * eta27Series = C 2 * theta27a - theta27b := by
  have e9 : expand 3 (by norm_num) (expand 3 (by norm_num) P) = expand 9 (by norm_num) P :=
    (expand_mul 3 (by norm_num) 3 (by norm_num) P).symm
  calc C 2 * eta27Series
      = X * expand 3 (by norm_num) (C 2 * (P ^ 2 * (expand 3 (by norm_num) P) ^ 2)) := by
        rw [eta27Series, map_mul, map_mul, map_pow, map_pow, expand_C, e9]; ring
    _ = X * expand 3 (by norm_num) (C 2 * (A1 * expand 9 (by norm_num) phi) -
          X ^ 2 * (A2 * expand 9 (by norm_num) psi)) := by rw [pent_sq_mul_pent_three_sq]
    _ = C 2 * (X ^ 1 * expand 3 (by norm_num) (A1 * expand 9 (by norm_num) phi)) -
          X ^ 7 * expand 3 (by norm_num) (A2 * expand 9 (by norm_num) psi) := by
        rw [map_sub, map_mul, map_mul (expand 3 _) (X ^ 2), expand_C, map_pow, expand_X]; ring
    _ = _ := by rw [X_mul_expand_A1, X_mul_expand_A2]

end Lattice

open TauTrack.S54.Lattice

/-- **The coefficients of `η(3z)²η(9z)²`**:
`2c(N) = 2Σ_{(3n+1)² + 27t² = N} (3n + 1) − Σ_{(6n+1)² + 27(2w+1)² = 4N} (6n + 1)`. -/
theorem two_mul_coeff_eta27Series (N : ℕ) :
    2 * coeff N eta27Series =
      2 * ∑ᶠ v ∈ {v : ℤ × ℤ | (3 * v.1 + 1) ^ 2 + 27 * v.2 ^ 2 = N}, (3 * v.1 + 1) -
        ∑ᶠ v ∈ {v : ℤ × ℤ | (6 * v.1 + 1) ^ 2 + 27 * (2 * v.2 + 1) ^ 2 = 4 * N},
          (6 * v.1 + 1) := by
  have h := congrArg (coeff N) two_mul_eta27Series
  rw [coeff_C_mul, map_sub, coeff_C_mul, theta27a, theta27b, coeff_ser, coeff_ser] at h
  rw [h]
  congr 1
  refine finsum_mem_congr ?_ fun _ _ ↦ rfl
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro hv <;> linarith

/-- `c(N) = 0` unless `N ≡ 1 (mod 3)`. -/
theorem coeff_eta27Series_of_mod_three {N : ℕ} (hN : N % 3 ≠ 1) : coeff N eta27Series = 0 := by
  have h := two_mul_coeff_eta27Series N
  have h1 : {v : ℤ × ℤ | (3 * v.1 + 1) ^ 2 + 27 * v.2 ^ 2 = N} = ∅ := by
    ext ⟨n, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hv
    have : (N : ℤ) = 3 * (3 * n ^ 2 + 2 * n + 9 * t ^ 2) + 1 := by linarith
    omega
  have h2 : {v : ℤ × ℤ | (6 * v.1 + 1) ^ 2 + 27 * (2 * v.2 + 1) ^ 2 = 4 * N} = ∅ := by
    ext ⟨n, w⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hv
    have : 4 * (N : ℤ) = 3 * (12 * n ^ 2 + 4 * n + 9 * (2 * w + 1) ^ 2) + 1 := by linarith
    omega
  rw [h1, h2, finsum_mem_empty, finsum_mem_empty] at h
  omega

/-- The two fibre sums at a prime `p` with `4p = a² + 27d²`, `a ≡ 2 (mod 3)`. -/
theorem fibre_prime {p : ℕ} (hp : p.Prime) {a d : ℤ} (h : 4 * (p : ℤ) = a ^ 2 + 27 * d ^ 2)
    (ha : (3 : ℤ) ∣ a - 2) :
    2 * ∑ᶠ v ∈ {v : ℤ × ℤ | (3 * v.1 + 1) ^ 2 + 27 * v.2 ^ 2 = p}, (3 * v.1 + 1) -
      ∑ᶠ v ∈ {v : ℤ × ℤ | (6 * v.1 + 1) ^ 2 + 27 * (2 * v.2 + 1) ^ 2 = 4 * p},
        (6 * v.1 + 1) = 2 * a := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have u1 : ∀ n t : ℤ, (3 * n + 1) ^ 2 + 27 * t ^ 2 = p → 2 * (3 * n + 1) = a := fun n t hv ↦
    gauss27_unique hp (d := 2 * t) (by linarith) h ⟨2 * n, by ring⟩ ha
  have u2 : ∀ n w : ℤ, (6 * n + 1) ^ 2 + 27 * (2 * w + 1) ^ 2 = 4 * p → -(6 * n + 1) = a :=
    fun n w hv ↦ gauss27_unique hp (d := 2 * w + 1) (by linarith) h ⟨-2 * n - 1, by ring⟩ ha
  rcases Int.even_or_odd' a with ⟨a₀, rfl | rfl⟩
  · -- `a` even: the points are on the first fibre
    have hd : ∃ d₀, d = 2 * d₀ := by
      rcases Int.even_or_odd' d with ⟨e, rfl | rfl⟩
      · exact ⟨e, rfl⟩
      · exfalso
        have : (4 : ℤ) ∣ 27 := ⟨p - a₀ ^ 2 - 27 * e ^ 2 - 27 * e, by linarith⟩
        norm_num at this
    obtain ⟨d₀, rfl⟩ := hd
    have hp0 : (p : ℤ) = a₀ ^ 2 + 27 * d₀ ^ 2 := by linarith
    obtain ⟨n₀, rfl⟩ : ∃ n₀, a₀ = 3 * n₀ + 1 := ⟨(a₀ - 1) / 3, by omega⟩
    have hd0 : d₀ ≠ 0 := by
      rintro rfl
      exact hpz.not_isSquare ⟨3 * n₀ + 1, by rw [hp0]; ring⟩
    have hG1 : {v : ℤ × ℤ | (3 * v.1 + 1) ^ 2 + 27 * v.2 ^ 2 = p} = {(n₀, d₀), (n₀, -d₀)} := by
      ext ⟨n, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro hv
        have hn : n = n₀ := by have := u1 n t hv; omega
        rw [hn] at hv
        have ht : t ^ 2 = d₀ ^ 2 := by linarith
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ ht with ht | ht
        · exact Or.inl ⟨hn, ht⟩
        · exact Or.inr ⟨hn, ht⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> linarith
    have hG2 : {v : ℤ × ℤ | (6 * v.1 + 1) ^ 2 + 27 * (2 * v.2 + 1) ^ 2 = 4 * p} = ∅ := by
      ext ⟨n, w⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hv
      have := u2 n w hv
      omega
    rw [hG1, hG2, finsum_mem_empty,
      finsum_mem_pair (by intro h; rw [Prod.mk.injEq] at h; omega)]
    ring
  · -- `a` odd: the points are on the second fibre
    have hd : ∃ w₁, d = 2 * w₁ + 1 := by
      rcases Int.even_or_odd' d with ⟨e, rfl | rfl⟩
      · exfalso
        have : (4 : ℤ) ∣ 1 := ⟨p - a₀ ^ 2 - a₀ - 27 * e ^ 2, by linarith⟩
        norm_num at this
      · exact ⟨e, rfl⟩
    obtain ⟨w₁, rfl⟩ := hd
    obtain ⟨n₁, hn₁⟩ : ∃ n₁, 2 * a₀ + 1 = -(6 * n₁ + 1) :=
      ⟨(-(2 * a₀ + 1) - 1) / 6, by omega⟩
    have hsq : (2 * a₀ + 1) ^ 2 = (6 * n₁ + 1) ^ 2 := by rw [hn₁]; ring
    have hG1 : {v : ℤ × ℤ | (3 * v.1 + 1) ^ 2 + 27 * v.2 ^ 2 = p} = ∅ := by
      ext ⟨n, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hv
      have := u1 n t hv
      omega
    have hG2 : {v : ℤ × ℤ | (6 * v.1 + 1) ^ 2 + 27 * (2 * v.2 + 1) ^ 2 = 4 * p} =
        {(n₁, w₁), (n₁, -w₁ - 1)} := by
      ext ⟨n, w⟩
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro hv
        have hn : n = n₁ := by have := u2 n w hv; omega
        rw [hn] at hv
        have hw : (2 * w + 1) ^ 2 = (2 * w₁ + 1) ^ 2 := by linarith
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ hw with hw | hw
        · exact Or.inl ⟨hn, by omega⟩
        · exact Or.inr ⟨hn, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> linarith
    rw [hG1, hG2, finsum_mem_empty,
      finsum_mem_pair (by intro h; rw [Prod.mk.injEq] at h; omega)]
    linarith

/-- **`c(p) = a`** for a prime `p` with `4p = a² + 27d²` and `a ≡ 2 (mod 3)`. -/
theorem coeff_eta27Series_prime {p : ℕ} (hp : p.Prime) {a d : ℤ}
    (h : 4 * (p : ℤ) = a ^ 2 + 27 * d ^ 2) (ha : (3 : ℤ) ∣ a - 2) :
    coeff p eta27Series = a := by
  have h1 := two_mul_coeff_eta27Series p
  rw [fibre_prime hp h ha] at h1
  omega

/-- **The closing edge at level 27.** For every prime `p`, the trace of Frobenius of
`y² + y = x³` over `𝔽_p` is the `p`-th coefficient of `η(3z)²η(9z)²`. -/
theorem frobeniusTrace_curve27_eq_coeff (p : ℕ) [hp : Fact p.Prime] :
    (curve27 (ZMod p)).frobeniusTrace = coeff p eta27Series := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  by_cases h : 3 ∣ p - 1
  · obtain ⟨d, hd, ha⟩ := gauss27 (F := ZMod p) (by rw [hcard]; exact h)
    rw [hcard] at hd
    exact (coeff_eta27Series_prime hp.out hd ha).symm
  · rw [frobeniusTrace_curve27_of_not_dvd (by rw [hcard]; exact h),
      coeff_eta27Series_of_mod_three]
    have := hp.out.two_le
    omega

end TauTrack.S54
