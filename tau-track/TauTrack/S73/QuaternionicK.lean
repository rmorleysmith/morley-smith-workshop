import TauTrack.S73.ProjectiveK
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# `K(ℍPⁿ)` inside `K(ℂP^{2n+1})`, for every `n`

S73 (`docs/S73-PLAN.md` §8.12), proposal (A⁗) of §8.11. `ProjectiveK` did `n = 2`.

* **`L⁻¹` in `K(ℂPᵐ)`** (`v`): `L⁻¹ = ∑_{j ≤ m} (−x)ʲ`, a line by twisting (`isLine_v`).
* **`y = L + L⁻¹ − 2 = x² L⁻¹`** in `K(ℂP^{2n+1})` (`y`, `y_eq_mul`), so `y^{n+1} = 0`
  (`y_pow_succ`). `λ_t(y) = 1 + y t/(1 + t)²` (`totalSeries_y`), so
  `λ^{i+1} y = (−1)ⁱ (i + 1) y` (`lambda_succ_y`) and `ψ² y − y² = 4 y` (`adams_two_y`).
* **Chebyshev.** `cheb k ∈ ℤ[Y]` with `aᵏ + bᵏ = 2 + cheb k (a + b − 2)` whenever `a b = 1`
  (`pow_add_pow_eq_cheb`). It is `k² Y + gen 2 k · Y² + Y³(…)` (`cheb_eq`). So
  `ψᵏ y = cheb k (y)` (`adams_y`), and `ψᵏ yʲ = k^{2j} yʲ + y^{j+1}(polynomial in y)`
  (`adams_y_pow_triangular`): the Adams eigenvalue `k^{2j}` on the `4j`-cell of `ℍPⁿ`. All
  coefficients are explicit: `Y^{j+1}` has coefficient `C(k+j+1, 2j+2) + C(k+j, 2j+2)`
  (`coeff_cheb`), and `cheb (k+1)` is monic of degree `k + 1` (`coeff_cheb_self`). It is
  Mathlib's Vieta–Lucas polynomial `Chebyshev.C` shifted by `2` (`cheb_eq_chebyshevC`).
* **`ℤ[y]/(y^{n+1})` embeds** (`ofAdjH`, `ofAdjH_injective`). The proof is a socle argument:
  multiplying by a power of `x` sends `x^{2i}(c + x w)` to `c · x^{2n+1}`, and `x^{2n+1}` is a
  basis vector of `K(ℂP^{2n+1})` (`linearIndependent_y`).
* **Conjugation** `L ↦ L⁻¹` (`conj`) is an involutive λ-ring endomorphism (`conjHom`,
  `conj_conj`): it permutes the lines. Its fixed subring is a λ-subring
  (`isLambdaSubring_fixedConj`), and it is exactly `ℤ[y]` (`fixedConj_eq_range`): the
  conjugation-invariant classes are the polynomials in `y`. The proof is a descending induction on
  the `x`-adic order. Odd orders cannot occur, since conjugation sends `xᵃ` to `(−1)ᵃ xᵃ` to
  leading order, and even orders are removed by subtracting `c yᵇ`.
* **`K(ℍPⁿ)` as a λ-ring** (`lamH`, `equivH`). So `ℤ[y]/(y^{n+1})` carries the restriction of
  TauCeti's structure, and every `λⁱ(yʲ)` is a polynomial in `y`.

Classical: Adams, *Vector fields on spheres* (1962), and Atiyah, *K-theory* (1967), for
`K(ℍPⁿ) = ℤ[y]/(y^{n+1})` and `ψᵏ` on it. Topologically `y` is the pullback of the quaternionic
line bundle minus `2` along `ℂP^{2n+1} → ℍPⁿ`, which is `L ⊕ L̄ − 2` `[memory]`; the map itself is
not formalised. The Chebyshev form of `Lᵏ + L⁻ᵏ` is the character of `Symᵏ⁻¹`-type
representations of `SU(2)` restricted to the torus.
-/

namespace TauTrack.S73.QuaternionicK

open TauCeti PreLambdaStructure PowerSeries MonoidAlgebra
open TauTrack.S73.HopfEInvariant
open TauTrack.S73.ComplexProjectiveK (IsLineGenerating RL L)
open TauTrack.S73.ProjectiveK (KP lam u x u_eq x_pow_succ mk_of isLineGenerating_KP u_mem
  isLine_u_pow isLine_one adams_u adamsRingHom adamsRingHom_apply idealP basisP coord_x_pow g
  g_monic gen_two_rec one_add_pow_eq)

noncomputable section

/-! ## `L⁻¹` in `K(ℂPᵐ)` -/

variable {m : ℕ}

/-- **`L⁻¹ = ∑_{j ≤ m} (−x)ʲ`** in `K(ℂPᵐ)`. -/
def v (m : ℕ) : KP m := ∑ j ∈ Finset.range (m + 1), (-x m) ^ j

theorem u_mul_v : u m * v m = 1 := by
  have h := mul_neg_geom_sum (-x m) (m + 1)
  have h0 : (-x m) ^ (m + 1) = (-1) ^ (m + 1) * x m ^ (m + 1) := neg_pow (x m) (m + 1)
  rw [sub_neg_eq_add, ← u_eq, h0, x_pow_succ, mul_zero, sub_zero] at h
  exact h

theorem v_eq : v m = 1 - x m * v m := by
  have h := u_mul_v (m := m)
  rw [u_eq] at h
  linear_combination h

theorem v_sub_one : v m - 1 = -(x m * v m) := by
  linear_combination (v_eq (m := m))

theorem x_pow_eq_zero {N : ℕ} (hN : m + 1 ≤ N) : x m ^ N = 0 :=
  pow_eq_zero_of_le hN x_pow_succ

/-- `xᵐ` spans the socle: `xᵐ L⁻¹ = xᵐ`. -/
theorem x_pow_mul_v : x m ^ m * v m = x m ^ m := by
  rw [v_eq]
  linear_combination (-(v m)) * x_pow_succ (n := m)

theorem x_pow_mul_v_pow (j : ℕ) : x m ^ m * v m ^ j = x m ^ m := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, ih, x_pow_mul_v]

theorem exists_v_pow (b : ℕ) : ∃ s, v m ^ b = 1 + x m * s := by
  have hv : v m = 1 + x m * -(v m) := by linear_combination (v_eq (m := m))
  obtain ⟨w, hw⟩ := one_add_pow_eq (x m * -(v m)) b
  refine ⟨(b : KP m) * -(v m) + x m * v m ^ 2 * w, ?_⟩
  calc v m ^ b = (1 + x m * -(v m)) ^ b := by rw [← hv]
    _ = _ := by rw [hw]; ring

/-- **`c · xᵐ = 0` forces `c = 0`**: `xᵐ` is a basis vector. -/
theorem eq_zero_of_zsmul_x_pow {c : ℤ} (h : c • x m ^ m = 0) : c = 0 := by
  have h' := congrArg ((basisP m).coord ⟨m, by omega⟩) h
  rw [map_zsmul, coord_x_pow _ (by omega), map_zero] at h'
  simpa using h'

/-- **`L⁻¹` is a line**, by twisting. -/
theorem isLine_v : (lam m).IsLine (v m) :=
  (isLineGenerating_KP m).isLine_inv isLine_one u_mem u_mul_v

theorem isLine_v_pow (a : ℕ) : (lam m).IsLine (v m ^ a) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using isLine_one (n := m)
  · exact (isLineGenerating_KP m).isLine_inv isLine_one
      ((isLineGenerating_KP m).pow_mem u_mem ha.ne') (by rw [← mul_pow, u_mul_v, one_pow])

theorem adams_v {k : ℕ} (hk : k ≠ 0) : (lam m).adams k (v m) = v m ^ k :=
  isLine_v.adams_eq_pow hk

/-! ## `y = L + L⁻¹ − 2` in `K(ℂP^{2n+1})` -/

variable {n : ℕ}

/-- **`y = L + L⁻¹ − 2`** in `K(ℂP^{2n+1})`, the class pulled back from `ℍPⁿ`. -/
def y (n : ℕ) : KP (2 * n + 1) := u _ + v _ - 2

theorem y_eq_mul : y n = x _ ^ 2 * v _ := by
  have h := u_mul_v (m := 2 * n + 1)
  rw [u_eq] at h
  rw [y, u_eq]
  linear_combination (1 - x (2 * n + 1)) * h

theorem y_pow (j : ℕ) : y n ^ j = x _ ^ (2 * j) * v _ ^ j := by
  rw [y_eq_mul, mul_pow, ← pow_mul]

/-- **`y^{n+1} = 0`.** -/
theorem y_pow_succ : y n ^ (n + 1) = 0 := by
  rw [y_pow, x_pow_eq_zero (by omega), zero_mul]

/-- `λ_t(−2) = (1 + t)⁻² = ∑ (−1)ⁱ (i + 1) tⁱ`. -/
theorem totalSeries_neg_two :
    (lam m).totalSeries (-2) = PowerSeries.mk fun i => (-1) ^ i * ((i : KP m) + 1) := by
  rw [show (-2 : KP m) = -1 + -1 by norm_num, totalSeries_add, isLine_one.totalSeries_neg]
  ext i
  rw [PowerSeries.coeff_mul, coeff_mk]
  simp only [coeff_mk]
  rw [Finset.sum_congr rfl (g := fun _ => (-1 : KP m) ^ i) fun p hp => by
    rw [← pow_add, Finset.mem_antidiagonal.1 hp]]
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

/-- **`λ_t(y) = 1 + y t/(1 + t)²`.** -/
theorem totalSeries_y : (lam (2 * n + 1)).totalSeries (y n) =
    1 + C (y n) * X * (lam (2 * n + 1)).totalSeries (-2) := by
  set T := (lam (2 * n + 1)).totalSeries (-2)
  have hu : (lam (2 * n + 1)).IsLine (u _) := by simpa using isLine_u_pow (n := 2 * n + 1) 1
  have hT2 : (lam (2 * n + 1)).totalSeries 2 = (1 + X) ^ 2 := by
    rw [show (2 : KP (2 * n + 1)) = 1 + 1 by norm_num, totalSeries_add,
      isLine_one.totalSeries_eq, map_one, one_mul, ← pow_two]
  have h2 : (1 + X) ^ 2 * T = 1 := by
    rw [← hT2]
    exact (mul_comm _ _).trans ((lam _).totalSeries_neg_mul 2)
  have hC1 : (C (u (2 * n + 1)) : (KP (2 * n + 1))⟦X⟧) * C (v _) = 1 := by
    rw [← map_mul, u_mul_v, map_one]
  have hCy : (C (y n) : (KP (2 * n + 1))⟦X⟧) = C (u _) + C (v _) - 2 := by
    rw [y, map_sub, map_add, map_ofNat]
  rw [y, sub_eq_add_neg, totalSeries_add, totalSeries_add, hu.totalSeries_eq,
    isLine_v.totalSeries_eq, ← sub_eq_add_neg, ← y]
  linear_combination (X ^ 2 * T) * hC1 + h2 - (X * T) * hCy

/-- **`λ^{i+1} y = (−1)ⁱ (i + 1) y`.** -/
theorem lambda_succ_y (i : ℕ) :
    (lam (2 * n + 1)).lambda (i + 1) (y n) = (-1) ^ i * ((i : KP (2 * n + 1)) + 1) * y n := by
  rw [← coeff_totalSeries, totalSeries_y, map_add, coeff_one, mul_assoc, coeff_C_mul,
    coeff_succ_X_mul, totalSeries_neg_two, coeff_mk]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add]
  ring

/-- **`ψ² y − y² = 4 y`**, from TauCeti's `adams_two` and `λ² y = −2 y`. -/
theorem adams_two_y : (lam (2 * n + 1)).adams 2 (y n) - y n ^ 2 = 4 * y n := by
  have h2 : (lam (2 * n + 1)).lambda 2 (y n) = (-1) ^ 1 * (((1 : ℕ) : KP _) + 1) * y n :=
    lambda_succ_y 1
  rw [adams_two, h2]
  push_cast
  ring

/-! ## Chebyshev: `ψᵏ y` -/

/-- `cheb k ∈ ℤ[Y]`: `aᵏ + bᵏ − 2 = cheb k (a + b − 2)` whenever `a b = 1`. -/
def cheb : ℕ → Polynomial ℤ
  | 0 => 0
  | 1 => Polynomial.X
  | k + 2 => (Polynomial.X + 2) * cheb (k + 1) - cheb k + 2 * Polynomial.X

/-- **The Chebyshev recursion** `a^{k+2} + b^{k+2} = (a + b)(a^{k+1} + b^{k+1}) − (aᵏ + bᵏ)`. -/
theorem pow_add_pow_eq_cheb {A : Type*} [CommRing A] {a b : A} (hab : a * b = 1) (k : ℕ) :
    a ^ k + b ^ k = 2 + Polynomial.aeval (a + b - 2) (cheb k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [cheb, map_zero]
    norm_num
  | one =>
    rw [cheb, Polynomial.aeval_X]
    ring
  | more k ih0 ih1 =>
    have hrec : a ^ (k + 2) + b ^ (k + 2) =
        (a + b) * (a ^ (k + 1) + b ^ (k + 1)) - (a ^ k + b ^ k) := by
      linear_combination (-(a ^ k + b ^ k)) * hab
    rw [hrec, ih0, ih1]
    simp only [cheb, map_add, map_sub, map_mul, Polynomial.aeval_X, map_ofNat]
    ring

/-- **`cheb k = k² Y + gen 2 k · Y² + Y³ Q`**, with `gen 2 k = k²(k² − 1)/12`. -/
theorem cheb_eq (k : ℕ) : ∃ Q : Polynomial ℤ, cheb k = Polynomial.C ((k : ℤ) ^ 2) * Polynomial.X +
    Polynomial.C (gen 2 k) * Polynomial.X ^ 2 + Polynomial.X ^ 3 * Q := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨0, by simp [cheb, gen]⟩
  | one => exact ⟨0, by simp [cheb, gen]⟩
  | more k ih0 ih1 =>
    obtain ⟨Q0, h0⟩ := ih0
    obtain ⟨Q1, h1⟩ := ih1
    refine ⟨Polynomial.C (gen 2 (k + 1)) + (Polynomial.X + 2) * Q1 - Q0, ?_⟩
    simp only [cheb]
    rw [h0, h1, gen_two_rec]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_natCast, map_one]
    push_cast
    ring

/-- `cheb kʲ = k^{2j} Yʲ + Y^{j+1} Q`. -/
theorem cheb_pow (k j : ℕ) : ∃ Q : Polynomial ℤ, cheb k ^ j =
    Polynomial.C ((k : ℤ) ^ (2 * j)) * Polynomial.X ^ j + Polynomial.X ^ (j + 1) * Q := by
  obtain ⟨Q, hQ⟩ := cheb_eq k
  have hf : cheb k = Polynomial.X * (Polynomial.C ((k : ℤ) ^ 2) +
      Polynomial.X * (Polynomial.C (gen 2 k) + Polynomial.X * Q)) := by
    rw [hQ]
    ring
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (Polynomial.C ((k : ℤ) ^ 2) +
    Polynomial.X * (Polynomial.C (gen 2 k) + Polynomial.X * Q)) (Polynomial.C ((k : ℤ) ^ 2)) j
  refine ⟨(Polynomial.C (gen 2 k) + Polynomial.X * Q) * c, ?_⟩
  rw [hf, mul_pow, ← sub_add_cancel ((Polynomial.C ((k : ℤ) ^ 2) +
    Polynomial.X * (Polynomial.C (gen 2 k) + Polynomial.X * Q)) ^ j)
    (Polynomial.C ((k : ℤ) ^ 2) ^ j), hc]
  simp only [map_pow]
  ring

/-- Pascal twice: `C(N+2, r+2) = C(N, r) + 2 C(N+1, r+2) − C(N, r+2)`. -/
theorem choose_two_step (N r : ℕ) : ((N + 2).choose (r + 2) : ℤ) =
    N.choose r + 2 * (N + 1).choose (r + 2) - N.choose (r + 2) := by
  have h1 : ((N + 1 + 1).choose (r + 1 + 1) : ℤ) =
      (N + 1).choose (r + 1) + (N + 1).choose (r + 1 + 1) := by
    exact_mod_cast Nat.choose_succ_succ (N + 1) (r + 1)
  have h2 : ((N + 1).choose (r + 1) : ℤ) = N.choose r + N.choose (r + 1) := by
    exact_mod_cast Nat.choose_succ_succ N r
  have h3 : ((N + 1).choose (r + 1 + 1) : ℤ) = N.choose (r + 1) + N.choose (r + 1 + 1) := by
    exact_mod_cast Nat.choose_succ_succ N (r + 1)
  simp only [show N + 1 + 1 = N + 2 from rfl, show r + 1 + 1 = r + 2 from rfl] at h1 h3
  linear_combination h1 + h2 - h3

theorem coeff_zero_cheb (k : ℕ) : (cheb k).coeff 0 = 0 := by
  obtain ⟨Q, hQ⟩ := cheb_eq k
  rw [hQ]
  simp

/-- **The Adams matrix of `ℍPⁿ`**: the coefficient of `Y^{j+1}` in `cheb k` is
`C(k + j + 1, 2j + 2) + C(k + j, 2j + 2)`. -/
theorem coeff_cheb (k j : ℕ) : (cheb k).coeff (j + 1) =
    ((k + j + 1).choose (2 * j + 2) + (k + j).choose (2 * j + 2) : ℕ) := by
  induction k using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp [cheb]
  | one =>
    rcases j with _ | i
    · simp [cheb]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp [cheb, Polynomial.coeff_X]
  | more k ih0 ih1 =>
    simp only [cheb, Polynomial.coeff_add, Polynomial.coeff_sub, add_mul,
      Polynomial.coeff_X_mul]
    rcases j with _ | i
    · simp only [Polynomial.coeff_ofNat_mul, coeff_zero_cheb, ih0, ih1, zero_add,
        Polynomial.coeff_X_one]
      have h1 := choose_two_step (k + 1) 0
      have h2 := choose_two_step k 0
      simp only [Nat.choose_zero_right, Nat.cast_one] at h1 h2
      push_cast
      ring_nf at h1 h2 ⊢
      linarith
    · simp only [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, ih0, ih1,
        show 1 ≠ i + 1 + 1 by omega, ite_false]
      have h1 := choose_two_step (k + i + 2) (2 * i + 2)
      have h2 := choose_two_step (k + i + 1) (2 * i + 2)
      push_cast
      ring_nf at h1 h2 ⊢
      linarith

/-- The diagonal: `cheb (k + 1)` has leading coefficient `1` in degree `k + 1`. -/
theorem coeff_cheb_self (k : ℕ) : (cheb (k + 1)).coeff (k + 1) = 1 := by
  rw [coeff_cheb, Nat.choose_eq_zero_of_lt (n := k + 1 + k) (by omega),
    show k + 1 + k + 1 = 2 * k + 2 by omega, Nat.choose_self]
  rfl

/-- **`cheb` is Mathlib's Vieta–Lucas `Chebyshev.C`, shifted**: `cheb k = C_k(Y + 2) − 2`, that is
`C_k(L + L⁻¹) = Lᵏ + L⁻ᵏ`. Mathlib's `C_mul`, `C_{kl} = C_k ∘ C_l`, is `ψᵏψˡ = ψᵏˡ` on `y + 2`. -/
theorem cheb_eq_chebyshevC (k : ℕ) :
    cheb k = (Polynomial.Chebyshev.C ℤ k).comp (Polynomial.X + 2) - 2 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb, Polynomial.Chebyshev.C_zero]
  | one => simp [cheb, Polynomial.Chebyshev.C_one]
  | more k ih0 ih1 =>
    have h : Polynomial.Chebyshev.C ℤ ((k + 2 : ℕ) : ℤ) = Polynomial.X *
        Polynomial.Chebyshev.C ℤ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.C ℤ (k : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.C_add_two ℤ k
    simp only [cheb]
    rw [h, ih0, ih1]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp]
    ring

theorem adams_y_eq {k : ℕ} (hk : k ≠ 0) :
    (lam (2 * n + 1)).adams k (y n) = u _ ^ k + v _ ^ k - 2 := by
  rw [← adamsRingHom_apply hk, y, map_sub, map_add, map_ofNat, adamsRingHom_apply,
    adamsRingHom_apply, adams_u hk, adams_v hk]

/-- **`ψᵏ y = cheb k (y)`.** -/
theorem adams_y {k : ℕ} (hk : k ≠ 0) :
    (lam (2 * n + 1)).adams k (y n) = Polynomial.aeval (y n) (cheb k) := by
  rw [adams_y_eq hk, pow_add_pow_eq_cheb u_mul_v k, add_sub_cancel_left]
  rfl

/-- **`ψᵏ y = k² y + gen 2 k · y² + y³(…)`** for every `n`. -/
theorem adams_y_eq_gen {k : ℕ} (hk : k ≠ 0) : ∃ Q : Polynomial ℤ,
    (lam (2 * n + 1)).adams k (y n) = (k : KP _) ^ 2 * y n + (gen 2 k : KP _) * y n ^ 2 +
      y n ^ 3 * Polynomial.aeval (y n) Q := by
  obtain ⟨Q, hQ⟩ := cheb_eq k
  refine ⟨Q, ?_⟩
  rw [adams_y hk, hQ]
  simp

/-- **`ψᵏ` is triangular on `1, y, …, yⁿ`**: `ψᵏ yʲ = k^{2j} yʲ + y^{j+1} Q(y)`. The diagonal
entry `k^{2j}` is the Adams eigenvalue on the `4j`-cell of `ℍPⁿ`. -/
theorem adams_y_pow_triangular {k : ℕ} (hk : k ≠ 0) (j : ℕ) : ∃ Q : Polynomial ℤ,
    (lam (2 * n + 1)).adams k (y n ^ j) =
      (k : KP _) ^ (2 * j) * y n ^ j + y n ^ (j + 1) * Polynomial.aeval (y n) Q := by
  obtain ⟨Q, hQ⟩ := cheb_pow k j
  refine ⟨Q, ?_⟩
  rw [← adamsRingHom_apply hk, map_pow, adamsRingHom_apply, adams_y hk, ← map_pow, hQ]
  simp

/-! ## `ℤ[y]/(y^{n+1})` embeds -/

/-- `ℤ[Y]/(Y^{n+1}) → K(ℂP^{2n+1})`, `Y ↦ y`. -/
def ofAdjH (n : ℕ) : AdjoinRoot (g n) →+* KP (2 * n + 1) :=
  AdjoinRoot.lift (Int.castRingHom _) (y n) (by simp [y_pow_succ])

theorem ofAdjH_root : ofAdjH n (AdjoinRoot.root (g n)) = y n :=
  AdjoinRoot.lift_root _

theorem y_mem_range : y n ∈ (ofAdjH n).range :=
  ⟨_, ofAdjH_root⟩

/-- **`1, y, …, yⁿ` are linearly independent**, by the socle: multiplying by
`x^{2(n−i)+1}` kills `y^{i'}` for `i' > i` and sends `yⁱ` to `x^{2n+1}`. -/
theorem linearIndependent_y (n : ℕ) :
    LinearIndependent ℤ (fun i : Fin (n + 1) => y n ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ k : ℕ, ∀ i : Fin (n + 1), (i : ℕ) = k → c i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik
      have hi := i.isLt
      have hmul := congrArg (· * x (2 * n + 1) ^ (2 * (n - k) + 1)) hc
      simp only [zero_mul, Finset.sum_mul] at hmul
      rw [Finset.sum_eq_single i] at hmul
      · rw [smul_mul_assoc, y_pow, mul_right_comm, ← pow_add,
          show 2 * (i : ℕ) + (2 * (n - k) + 1) = 2 * n + 1 by omega, x_pow_mul_v_pow] at hmul
        exact eq_zero_of_zsmul_x_pow hmul
      · intro b _ hb
        have hb' : (b : ℕ) ≠ k := fun h => hb (Fin.ext (h.trans hik.symm))
        have hbn := b.isLt
        rcases lt_or_gt_of_ne hb' with hlt | hgt
        · rw [ih b hlt b rfl, zero_smul, zero_mul]
        · rw [smul_mul_assoc, y_pow, mul_right_comm, ← pow_add, x_pow_eq_zero (by omega),
            zero_mul, smul_zero]
      · intro h
        exact absurd (Finset.mem_univ i) h
  exact fun i => key i i rfl

/-- The power basis of `ℤ[Y]/(Y^{n+1})`, indexed by `Fin (n + 1)`. -/
def basisAdj (n : ℕ) : Module.Basis (Fin (n + 1)) ℤ (AdjoinRoot (g n)) :=
  (AdjoinRoot.powerBasis' (g_monic n)).basis.reindex
    (finCongr (Polynomial.natDegree_X_pow (n + 1)))

theorem basisAdj_apply (i : Fin (n + 1)) :
    basisAdj n i = AdjoinRoot.root (g n) ^ (i : ℕ) := by
  rw [basisAdj, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

/-- **`ℤ[y]/(y^{n+1}) → K(ℂP^{2n+1})` is injective.** -/
theorem ofAdjH_injective (n : ℕ) : Function.Injective (ofAdjH n) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [← (basisAdj n).sum_repr w, map_sum] at hw
  simp only [map_zsmul, basisAdj_apply, map_pow, ofAdjH_root] at hw
  have h := Fintype.linearIndependent_iff.1 (linearIndependent_y n) _ hw
  rw [← (basisAdj n).sum_repr w]
  simp [h]

/-! ## Conjugation `L ↦ L⁻¹` -/

/-- `L ↦ L⁻¹` on `ℤ[L]`, into `K(ℂPᵐ)`. -/
def conjAux (m : ℕ) : RL →ₐ[ℤ] KP m :=
  MonoidAlgebra.lift ℤ (KP m) (Multiplicative ℕ) (powersHom _ (v m))

theorem conjAux_L : conjAux m L = v m := by
  rw [conjAux, L, MonoidAlgebra.lift_of]
  simp

/-- **Complex conjugation** on `K(ℂPᵐ)`: `L ↦ L⁻¹`. -/
def conj (m : ℕ) : KP m →+* KP m :=
  Ideal.Quotient.lift (idealP m) (conjAux m).toRingHom fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have h0 : (-(x m * v m)) ^ (m + 1) = (-1) ^ (m + 1) * (x m ^ (m + 1) * v m ^ (m + 1)) := by
      rw [← mul_pow]
      exact neg_pow (x m * v m) (m + 1)
    simp [map_mul, map_pow, map_sub, conjAux_L, v_sub_one, h0, x_pow_succ]

theorem conj_u : conj m (u m) = v m := by
  rw [u, conj, Ideal.Quotient.lift_mk]
  exact conjAux_L

theorem conj_v : conj m (v m) = u m := by
  have h : conj m (u m) * conj m (v m) = 1 := by rw [← map_mul, u_mul_v, map_one]
  rw [conj_u] at h
  calc conj m (v m) = (u m * v m) * conj m (v m) := by rw [u_mul_v, one_mul]
    _ = u m := by rw [mul_assoc, h, mul_one]

theorem conj_x : conj m (x m) = -(x m * v m) := by
  have h : conj m (x m) = conj m (u m) - 1 := by rw [x, map_sub, map_one]
  rw [h, conj_u, v_sub_one]

/-- **Conjugation is an involution.** -/
theorem conj_conj (z : KP m) : conj m (conj m z) = z := by
  induction (isLineGenerating_KP m).mem_closure z using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hw
    rw [mk_of, map_pow, map_pow, conj_u, conj_v]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | neg a _ ha => rw [map_neg, map_neg, ha]

theorem conj_y : conj _ (y n) = y n := by
  rw [y, map_sub, map_add, conj_u, conj_v, map_ofNat]
  ring

/-- **Conjugation is a λ-ring endomorphism**: it sends the line `Lᵃ` to the line `L⁻ᵃ`. -/
def conjHom (m : ℕ) : PreLambdaHom (lam m) (lam m) :=
  PreLambdaHom.ofClosure (conj m) (isLineGenerating_KP m).closure_eq fun z hz => by
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hz
    have hc : conj m (u m ^ Multiplicative.toAdd a) = v m ^ Multiplicative.toAdd a := by
      rw [map_pow, conj_u]
    rw [mk_of, (isLine_u_pow _).totalSeries_eq, hc, (isLine_v_pow _).totalSeries_eq]
    simp [conj_u]

@[simp]
theorem conjHom_apply (z : KP m) : conjHom m z = conj m z := rfl

/-- The conjugation-invariant classes. -/
def fixedConj (m : ℕ) : Subring (KP m) := (conj m).eqLocus (RingHom.id _)

theorem mem_fixedConj {z : KP m} : z ∈ fixedConj m ↔ conj m z = z := Iff.rfl

/-- **The conjugation-invariant classes form a λ-subring.** -/
theorem isLambdaSubring_fixedConj : (lam m).IsLambdaSubring (fixedConj m) := by
  intro i z hz
  rw [mem_fixedConj] at hz ⊢
  rw [← conjHom_apply, PreLambdaHom.map_lambda, conjHom_apply, hz]

theorem conj_ofAdjH (w : AdjoinRoot (g n)) : conj _ (ofAdjH n w) = ofAdjH n w := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
  rw [ofAdjH, AdjoinRoot.lift_mk, Polynomial.hom_eval₂, conj_y]
  congr 1
  exact RingHom.ext_int _ _

/-- Every class is `c + x w` with `c ∈ ℤ`. -/
theorem exists_int_add_x_mul (z : KP m) : ∃ (c : ℤ) (w : KP m), z = c + x m * w := by
  induction (isLineGenerating_KP m).mem_closure z using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hz
    obtain ⟨w, hw⟩ := one_add_pow_eq (x m) (Multiplicative.toAdd a)
    refine ⟨1, ((Multiplicative.toAdd a : ℕ) : KP m) + x m * w, ?_⟩
    rw [mk_of, u_eq, hw]
    push_cast
    ring
  | zero => exact ⟨0, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, w, rfl⟩ := ha
    obtain ⟨c', w', rfl⟩ := hb
    exact ⟨c + c', w + w', by push_cast; ring⟩
  | neg a _ ha =>
    obtain ⟨c, w, rfl⟩ := ha
    exact ⟨-c, -w, by push_cast; ring⟩

/-- **Odd `x`-adic order is impossible for an invariant class**: if `x^{2b+1}(c + x w)` is
conjugation-invariant then `c = 0`, since conjugation sends it to `−x^{2b+1}(c + x(…))`. -/
theorem int_eq_zero_of_conj {b : ℕ} (hb : 2 * b + 1 ≤ 2 * n + 1) {c : ℤ} {w : KP (2 * n + 1)}
    (hz : conj _ (x _ ^ (2 * b + 1) * ((c : KP _) + x _ * w)) =
      x _ ^ (2 * b + 1) * ((c : KP _) + x _ * w)) : c = 0 := by
  obtain ⟨e, he⟩ : ∃ e, 2 * b + 1 + e = 2 * n + 1 := ⟨2 * n - 2 * b, by omega⟩
  have hx : x (2 * n + 1) ^ (2 * b + 1) * x _ ^ e = x _ ^ (2 * n + 1) := by rw [← pow_add, he]
  have hv := x_pow_mul_v_pow (m := 2 * n + 1) (2 * b + 1)
  have hmul := congrArg (· * x (2 * n + 1) ^ e) hz
  have hneg : (-(x (2 * n + 1) * v (2 * n + 1))) ^ (2 * b + 1) =
      -(x (2 * n + 1) ^ (2 * b + 1) * v (2 * n + 1) ^ (2 * b + 1)) := by
    rw [← mul_pow]
    exact Odd.neg_pow ⟨b, rfl⟩ (x (2 * n + 1) * v (2 * n + 1))
  rw [map_mul, map_pow, map_add, map_intCast, map_mul, conj_x, hneg] at hmul
  set X := x (2 * n + 1)
  set V := v (2 * n + 1)
  set cw := conj (2 * n + 1) w
  have h2 : (2 * c) • X ^ (2 * n + 1) = 0 := by
    rw [zsmul_eq_mul]
    push_cast
    linear_combination (-1 : KP _) * hmul - (c : KP _) * hv -
      (w - V ^ (2 * b + 2) * cw) * x_pow_succ (n := 2 * n + 1) -
      (((V ^ (2 * b + 1) * c + c) + X * (w - V ^ (2 * b + 2) * cw))) * hx
  have := eq_zero_of_zsmul_x_pow h2
  omega

/-- **The invariant classes are exactly `ℤ[y]`**: a descending induction on the `x`-adic order. -/
theorem mem_range_of_conj {z : KP (2 * n + 1)} (hz : conj _ z = z) : z ∈ (ofAdjH n).range := by
  have key : ∀ d a, a + d = 2 * n + 2 → ∀ z w : KP (2 * n + 1), conj _ z = z →
      z = x _ ^ a * w → z ∈ (ofAdjH n).range := by
    intro d
    induction d with
    | zero =>
      intro a ha z w _ hzw
      rw [hzw, x_pow_eq_zero (by omega), zero_mul]
      exact zero_mem _
    | succ d ih =>
      intro a ha z w hz hzw
      obtain ⟨c, w', rfl⟩ := exists_int_add_x_mul w
      rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · obtain ⟨s, hs⟩ := exists_v_pow (m := 2 * n + 1) b
        have hmem : z - c * y n ^ b ∈ (ofAdjH n).range := by
          refine ih (b + b + 1) (by omega) _ (w' - c * s) ?_ ?_
          · rw [map_sub, map_mul, map_pow, conj_y, map_intCast, hz]
          · rw [hzw, y_pow, hs]
            ring
        have hy : (c : KP _) * y n ^ b ∈ (ofAdjH n).range :=
          Subring.mul_mem _ (intCast_mem _ c) (Subring.pow_mem _ y_mem_range b)
        simpa using Subring.add_mem _ hmem hy
      · have hc : c = 0 := int_eq_zero_of_conj (by omega) (hzw ▸ hz)
        subst hc
        refine ih (2 * b + 1 + 1) (by omega) z w' hz ?_
        rw [hzw]
        push_cast
        ring
  exact key (2 * n + 2) 0 (by omega) z z hz (by simp)

/-- **`K(ℍPⁿ)`**: the conjugation-invariant classes of `K(ℂP^{2n+1})` are exactly `ℤ[y]`. -/
theorem fixedConj_eq_range : fixedConj (2 * n + 1) = (ofAdjH n).range := by
  ext z
  refine ⟨mem_range_of_conj, ?_⟩
  rintro ⟨w, rfl⟩
  exact conj_ofAdjH w

/-- **`ℤ[y]` is a λ-subring of `K(ℂP^{2n+1})`.** -/
theorem isLambdaSubring_range : (lam (2 * n + 1)).IsLambdaSubring (ofAdjH n).range :=
  fixedConj_eq_range (n := n) ▸ isLambdaSubring_fixedConj

/-- **Every `λⁱ(yʲ)` is a polynomial in `y`.** -/
theorem lambda_y_pow_mem (i j : ℕ) :
    (lam (2 * n + 1)).lambda i (y n ^ j) ∈ (ofAdjH n).range :=
  isLambdaSubring_range i _ (Subring.pow_mem _ y_mem_range j)

/-- **`K(ℍPⁿ)` as a λ-ring**: TauCeti's structure restricted to `ℤ[y] ⊂ K(ℂP^{2n+1})`. -/
def lamH (n : ℕ) : PreLambdaStructure (ofAdjH n).range :=
  (lam (2 * n + 1)).restrict _ isLambdaSubring_range

/-- **`K(ℍPⁿ) ≅ ℤ[Y]/(Y^{n+1})`** as rings, `Y ↦ y`. -/
def equivH (n : ℕ) : AdjoinRoot (g n) ≃+* (ofAdjH n).range :=
  RingEquiv.ofBijective (ofAdjH n).rangeRestrict
    ⟨fun _ _ h => ofAdjH_injective n (congrArg Subtype.val h),
      (ofAdjH n).rangeRestrict_surjective⟩

end

end TauTrack.S73.QuaternionicK
