import TauTrack.TernarySplit.General

/-!
# Pizer's maximal orders: the ternary split with the prime as a variable

For a prime `p`, Pizer (1980, Prop. 5.2) gives an explicit maximal order `O` of the quaternion
algebra ramified at `p` and `∞`. For each congruence class this file writes `O`, Gross's lattice
`S(O) = {2x − tr x : x ∈ O}` and the gluing `Λ²O → S(O) ⊕ S(O)` with `p` a variable, and proves
that the data is a `QuatGlue` (`TernarySplit/General.lean`), hence a `TernaryGlue p`:

* `p = 4k + 3`: `B = (−1, −p)`, `O = ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` (`glue3`);
* `p = 8k + 5`: `B = (−2, −p)`, `O = ℤ⟨1, (1 + j + k)/2, (i + 2j + k)/4, j⟩` (`glue5`).

Each identity is a polynomial identity in `k`, proved by `ring`; nothing is a finite check. The
orders are closed under multiplication (`b3_mul_mem`, `b5_mul_mem`) and the trace form has
determinant `p²`, so they are maximal (an order of reduced discriminant `p` in the algebra
ramified at `p`, `∞`).

Consequences (`orbitalSum_eq_three_mod_four`, `orbitalSum_eq_five_mod_eight`): for every such
prime `p` and every `m > 0`, the genus-2 orbital sum of the norm form of `O` is
`∑_{h² ∣ m} h·ε_p(m/h²)·R_{S(O)}(m/h²)²`.

Classical links (recalled): Pizer's orders; Gross's ternary lattices; Eichler's mass formula is
not used. The orders agree with the corpus's `scripts/numerics/quaternion_dual.py`.
-/

open Quaternion Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit.Pizer

open TauTrack.TernarySplit.General
open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.PrimeLevelDuality

/-! ## `p = 4k + 3` -/

section Three

variable (k : ℕ)

/-- The quaternion algebra `(−1, −p)`, `p = 4k + 3`. -/
abbrev B3 := ℍ[ℚ, -1, 0, -(4 * (k : ℚ) + 3)]

/-- Pizer's basis `1, i, (1 + j)/2, (i + k)/2`. -/
def b3 : Fin 4 → B3 k := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1 / 2, 0, 1 / 2, 0⟩, ⟨0, 1 / 2, 0, 1 / 2⟩]

/-- The basis `2i, j, i + k` of Gross's lattice `S(O)` (`τₘ = bₘ₊₁ − b̄ₘ₊₁`). -/
def τ3 : Fin 3 → B3 k := ![⟨0, 2, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 1⟩]

theorem τ3_eq (m : Fin 3) : τ3 k m = b3 k m.succ - star (b3 k m.succ) := by
  fin_cases m <;> ext <;> simp [τ3, b3] <;> norm_num

/-- **`O` is an order**: `bᵢ bⱼ` is an integer combination of the `bₗ`. -/
theorem b3_mul_mem (i j : Fin 4) :
    ∃ x : Fin 4 → ℤ, b3 k i * b3 k j = ∑ l, (x l : ℚ) • b3 k l := by
  fin_cases i <;> fin_cases j
  · exact ⟨![1, 0, 0, 0], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![0, 1, 0, 0], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![0, 0, 1, 0], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![0, 0, 0, 1], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![0, 1, 0, 0], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![-1, 0, 0, 0], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![0, 0, 0, 1], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![0, 0, -1, 0], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![0, 0, 1, 0], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![0, 1, 0, -1], by ext <;> simp [b3, Fin.sum_univ_four]; ring⟩
  · exact ⟨![-(k + 1), 0, 1, 0], by ext <;> simp [b3, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![0, k + 1, 0, 0], by ext <;> simp [b3, Fin.sum_univ_four]; ring⟩
  · exact ⟨![0, 0, 0, 1], by ext <;> simp [b3, Fin.sum_univ_four]⟩
  · exact ⟨![-1, 0, 1, 0], by ext <;> simp [b3, Fin.sum_univ_four]; ring⟩
  · exact ⟨![0, -(k + 1), 0, 1], by ext <;> simp [b3, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![-(k + 1), 0, 0, 0], by ext <;> simp [b3, Fin.sum_univ_four]; ring⟩

/-- The trace form `tr (bᵢ b̄ⱼ)` of `O`. -/
def G3 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 2 * k + 2, 0; 0, 1, 0, 2 * k + 2]

/-- `p·G⁻¹`. -/
def A3 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2 * k + 2, 0, -1, 0; 0, 2 * k + 2, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]

/-- **The norm form of `O`**, an even quaternary lattice of level `p = 4k + 3`. -/
def L3 : EvenQuatGram (4 * k + 3) where
  G := G3 k
  A := A3 k
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp [G3]⟩
    · exact ⟨1, by simp [G3]⟩
    · exact ⟨k + 1, by simp [G3]; ring⟩
    · exact ⟨k + 1, by simp [G3]; ring⟩
  evenA := fun i ↦ by
    fin_cases i
    · exact ⟨k + 1, by simp [A3]; ring⟩
    · exact ⟨k + 1, by simp [A3]; ring⟩
    · exact ⟨1, by simp [A3]⟩
    · exact ⟨1, by simp [A3]⟩
  mul := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G3, A3, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  det := by
    rw [det_fin_four_eq]
    simp [G3]
    ring
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx
      (d0 := 2) (d1 := 2) (d2 := 2 * k + 3 / 2) (d3 := 2 * k + 3 / 2)
      (by norm_num) (by norm_num) (by positivity) (by positivity)
      0 (1 / 2) 0 0 (1 / 2) 0) ?_
    simp [G3, Fin.sum_univ_four]
    ring

/-- Gross's ternary form `4a² + 4ae + (p + 1)e² + p b²` of `O`. -/
def S3 : Matrix (Fin 3) (Fin 3) ℤ := !![4, 0, 2; 0, 4 * k + 3, 0; 2, 0, 4 * k + 4]

/-- The gluing `x ∧ y ↦ (x ȳ − y x̄, x̄ y − ȳ x)` in the bases `τ3`. -/
def ι3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, 1, 0, -(k + 1);
     0, -1, 0, 0, 1, 0;
     0, 0, -1, -1, 0, 0;
     1, 0, 0, 0, 0, -(k + 1);
     0, 1, 0, 0, 1, 0;
     0, 0, 1, -1, 0, 1]

/-- `S3 ≡ (2a + e)² mod p`. -/
def mu3 : Fin 6 → ℤ := ![2, 0, 1, 2, 0, 1]

theorem norm_S3 (y₀ y₁ y₂ : ℤ) :
    (tf (S3 k) y₀ y₁ y₂ : ℚ) = qnrd ((y₀ : ℚ) • τ3 k 0 + (y₁ : ℚ) • τ3 k 1 + (y₂ : ℚ) • τ3 k 2) := by
  simp [LatticeCholesky.tf, S3, qnrd, τ3]
  ring

theorem bound_S3 (a b e : ℤ) : a ^ 2 + b ^ 2 + e ^ 2 ≤ ((1 : ℕ) : ℤ) * tf (S3 k) a b e := by
  simp only [LatticeCholesky.tf, S3]
  simp
  nlinarith [sq_nonneg (a + e), sq_nonneg b, sq_nonneg e, sq_nonneg a,
    mul_nonneg (Int.natCast_nonneg k) (sq_nonneg b), mul_nonneg (Int.natCast_nonneg k) (sq_nonneg e)]

/-- **Pizer's order at `p = 4k + 3` is a quaternion gluing.** -/
def glue3 (hp : (4 * k + 3).Prime) : QuatGlue (4 * k + 3) (-1) (-(4 * (k : ℚ) + 3)) where
  b := b3 k
  n := 1
  τ₁ := τ3 k
  τ₂ := τ3 k
  L := L3 k
  S₁ := S3 k
  S₂ := S3 k
  ι := ι3 k
  c := 1
  mu := mu3
  d₁ := 1
  d₂ := 1
  hq := hp
  hq2 := by omega
  hn := one_ne_zero
  gram := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [L3, G3, b3, qpolar] <;> ring
  symm₁ := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  symm₂ := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  norm₁ := norm_S3 k
  norm₂ := norm_S3 k
  det₁ := by
    rw [Matrix.det_fin_three]
    simp [S3]
    ring
  det₂ := by
    rw [Matrix.det_fin_three]
    simp [S3]
    ring
  left := fun l ↦ by
    fin_cases l <;> ext <;> simp [uL, b3, τ3, ι3, pI, pJ] <;> ring
  right := fun l ↦ by
    fin_cases l <;> ext <;> simp [uR, b3, τ3, ι3, pI, pJ] <;> ring
  hc := by
    intro h
    have := Int.le_of_dvd one_pos h
    omega
  sq₁ := fun v ↦ ⟨v 1 ^ 2 + v 2 ^ 2, by simp [N₁, LatticeCholesky.tf, S3, muL, mu3]; ring⟩
  sq₂ := fun v ↦ ⟨v 4 ^ 2 + v 5 ^ 2, by simp [N₂, LatticeCholesky.tf, S3, muR, mu3]; ring⟩
  odd := ⟨1, by simp [diagLam, S3]; omega⟩
  mu_ne := ⟨0, by
    simp only [mu3, Matrix.cons_val_zero]
    intro h
    have := Int.le_of_dvd two_pos h
    omega⟩
  bound₁ := bound_S3 k
  bound₂ := bound_S3 k

/-- **The ternary split at `p = 4k + 3`**: the orbital sums of the norm form of Pizer's order
are `∑_{h² ∣ m} h·ε_p(m/h²)·R_{S(O)}(m/h²)²`. -/
theorem orbitalSum_L3 (hp : (4 * k + 3).Prime) {m : ℕ} (hm : 0 < m) :
    orbitalSum (L3 k).G (-(m : ℤ)) =
      ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
        (h : ℚ) * (eps (4 * k + 3) (m / h ^ 2) * R (S3 k) (m / h ^ 2) * R (S3 k) (m / h ^ 2)) := by
  have : NeZero (4 * k + 3) := ⟨by omega⟩
  exact (glue3 k hp).orbitalSum_eq hm

end Three

/-! ## `p = 8k + 5` -/

section Five

variable (k : ℕ)

/-- The quaternion algebra `(−2, −p)`, `p = 8k + 5`. -/
abbrev B5 := ℍ[ℚ, -2, 0, -(8 * (k : ℚ) + 5)]

/-- Pizer's basis `1, (1 + j + k)/2, (i + 2j + k)/4, j`. -/
def b5 : Fin 4 → B5 k :=
  ![⟨1, 0, 0, 0⟩, ⟨1 / 2, 0, 1 / 2, 1 / 2⟩, ⟨0, 1 / 4, 1 / 2, 1 / 4⟩, ⟨0, 0, 1, 0⟩]

/-- The basis `j + k, (i + 2j + k)/2, 2j` of Gross's lattice `S(O)` (`τₘ = bₘ₊₁ − b̄ₘ₊₁`). -/
def τ5 : Fin 3 → B5 k := ![⟨0, 0, 1, 1⟩, ⟨0, 1 / 2, 1, 1 / 2⟩, ⟨0, 0, 2, 0⟩]

theorem τ5_eq (m : Fin 3) : τ5 k m = b5 k m.succ - star (b5 k m.succ) := by
  fin_cases m <;> ext <;> simp [τ5, b5] <;> norm_num

/-- **`O` is an order**: `bᵢ bⱼ` is an integer combination of the `bₗ`. -/
theorem b5_mul_mem (i j : Fin 4) :
    ∃ x : Fin 4 → ℤ, b5 k i * b5 k j = ∑ l, (x l : ℚ) • b5 k l := by
  fin_cases i <;> fin_cases j
  · exact ⟨![1, 0, 0, 0], by ext <;> simp [b5, Fin.sum_univ_four]⟩
  · exact ⟨![0, 1, 0, 0], by ext <;> simp [b5, Fin.sum_univ_four]⟩
  · exact ⟨![0, 0, 1, 0], by ext <;> simp [b5, Fin.sum_univ_four]⟩
  · exact ⟨![0, 0, 0, 1], by ext <;> simp [b5, Fin.sum_univ_four]⟩
  · exact ⟨![0, 1, 0, 0], by ext <;> simp [b5, Fin.sum_univ_four]⟩
  · exact ⟨![-(6 * k + 4), 1, 0, 0], by ext <;> simp [b5, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![-(5 * k + 3), 2 * k + 1, -(4 * k + 2), k + 1],
      by ext <;> simp [b5, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![-(8 * k + 5), 8 * k + 5, -(16 * k + 10), 4 * k + 3],
      by ext <;> simp [b5, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![0, 0, 1, 0], by ext <;> simp [b5, Fin.sum_univ_four]⟩
  · exact ⟨![-(3 * k + 2), -(2 * k + 1), 4 * k + 3, -(k + 1)],
      by ext <;> simp [b5, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![-(3 * k + 2), 0, 0, 0], by ext <;> simp [b5, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![-(6 * k + 4), 4 * k + 3, -(8 * k + 5), 2 * k + 1],
      by ext <;> simp [b5, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![0, 0, 0, 1], by ext <;> simp [b5, Fin.sum_univ_four]⟩
  · exact ⟨![0, -(8 * k + 5), 16 * k + 10, -(4 * k + 2)],
      by ext <;> simp [b5, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![-(2 * k + 1), -(4 * k + 3), 8 * k + 5, -(2 * k + 1)],
      by ext <;> simp [b5, Fin.sum_univ_four] <;> ring⟩
  · exact ⟨![-(8 * k + 5), 0, 0, 0], by ext <;> simp [b5, Fin.sum_univ_four]⟩

/-- The trace form `tr (bᵢ b̄ⱼ)` of `O`. -/
def G5 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 1, 0, 0;
     1, 12 * k + 8, 8 * k + 5, 8 * k + 5;
     0, 8 * k + 5, 6 * k + 4, 8 * k + 5;
     0, 8 * k + 5, 8 * k + 5, 16 * k + 10]

/-- `p·G⁻¹`. -/
def A5 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![6 * k + 4, -(4 * k + 3), 8 * k + 5, -(2 * k + 1);
     -(4 * k + 3), 8 * k + 6, -(16 * k + 10), 4 * k + 2;
     8 * k + 5, -(16 * k + 10), 32 * k + 20, -(8 * k + 5);
     -(2 * k + 1), 4 * k + 2, -(8 * k + 5), 2 * k + 2]

/-- **The norm form of `O`**, an even quaternary lattice of level `p = 8k + 5`. -/
def L5 : EvenQuatGram (8 * k + 5) where
  G := G5 k
  A := A5 k
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp [G5]⟩
    · exact ⟨6 * k + 4, by simp [G5]; ring⟩
    · exact ⟨3 * k + 2, by simp [G5]; ring⟩
    · exact ⟨8 * k + 5, by simp [G5]; ring⟩
  evenA := fun i ↦ by
    fin_cases i
    · exact ⟨3 * k + 2, by simp [A5]; ring⟩
    · exact ⟨4 * k + 3, by simp [A5]; ring⟩
    · exact ⟨16 * k + 10, by simp [A5]; ring⟩
    · exact ⟨k + 1, by simp [A5]; ring⟩
  mul := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G5, A5, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  det := by
    rw [det_fin_four_eq]
    simp [G5]
    ring
  pos := fun x hx ↦ by
    -- `xᵀGx = 2·nrd(∑ xᵢ bᵢ)` with `nrd = t² + 2u² + p v² + 2p w²`
    have hk : (0 : ℚ) ≤ k := by positivity
    by_contra hle
    push Not at hle
    have e : ∑ i, x i * ∑ j, ((G5 k i j : ℤ) : ℚ) * x j =
        2 * ((x 0 + x 1 / 2) ^ 2 + 2 * (x 2 / 4) ^ 2 +
          (8 * k + 5) * (x 1 / 2 + x 2 / 2 + x 3) ^ 2 + 2 * (8 * k + 5) * (x 1 / 2 + x 2 / 4) ^ 2) := by
      simp [G5, Fin.sum_univ_four]
      ring
    rw [e] at hle
    have hp : (0 : ℚ) < 8 * k + 5 := by positivity
    have s0 := sq_nonneg (x 0 + x 1 / 2)
    have s1 := sq_nonneg (x 2 / 4)
    have s2 := mul_nonneg hp.le (sq_nonneg (x 1 / 2 + x 2 / 2 + x 3))
    have s3 := mul_nonneg hp.le (sq_nonneg (x 1 / 2 + x 2 / 4))
    have z0 : (x 0 + x 1 / 2) ^ 2 = 0 := by linarith
    have z1 : (x 2 / 4) ^ 2 = 0 := by linarith
    have z2 : (8 * k + 5) * (x 1 / 2 + x 2 / 2 + x 3) ^ 2 = 0 := by linarith
    have z3 : (8 * k + 5) * (x 1 / 2 + x 2 / 4) ^ 2 = 0 := by linarith
    have y2 : x 2 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z1
      linarith
    have y1 : x 1 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp z3).resolve_left hp.ne')
      linarith
    have y0 : x 0 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z0
      linarith
    have y3 : x 3 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp z2).resolve_left hp.ne')
      linarith
    apply hx
    funext i
    fin_cases i <;> simp [y0, y1, y2, y3]

/-- Gross's ternary form of `O` in the basis `τ5`. -/
def S5 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![24 * k + 15, 16 * k + 10, 16 * k + 10;
     16 * k + 10, 12 * k + 8, 16 * k + 10;
     16 * k + 10, 16 * k + 10, 32 * k + 20]

/-- The gluing `x ∧ y ↦ (x ȳ − y x̄, x̄ y − ȳ x)` in the bases `τ5`. -/
def ι5 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, 0, 0, -(2 * k + 1), -(8 * k + 5), -(4 * k + 3);
     0, -1, 0, 4 * k + 2, 16 * k + 10, 8 * k + 5;
     0, 0, -1, -(k + 1), -(4 * k + 3), -(2 * k + 1);
     1, 0, 0, -(2 * k + 1), -(8 * k + 5), -(4 * k + 3);
     0, 1, 0, 4 * k + 3, 16 * k + 10, 8 * k + 5;
     0, 0, 1, -(k + 1), -(4 * k + 2), -(2 * k + 1)]

/-- `S5 ≡ ((3p + 1)/2)·b² mod p`. -/
def mu5 : Fin 6 → ℤ := ![0, 1, 0, 0, 1, 0]

theorem norm_S5 (y₀ y₁ y₂ : ℤ) :
    (tf (S5 k) y₀ y₁ y₂ : ℚ) = qnrd ((y₀ : ℚ) • τ5 k 0 + (y₁ : ℚ) • τ5 k 1 + (y₂ : ℚ) • τ5 k 2) := by
  simp [LatticeCholesky.tf, S5, qnrd, τ5]
  ring

theorem tf_S5 (a b e : ℤ) : 2 * tf (S5 k) a b e =
    b ^ 2 + 2 * (8 * k + 5) * (a + b + 2 * e) ^ 2 + (8 * k + 5) * (2 * a + b) ^ 2 := by
  simp [LatticeCholesky.tf, S5]
  ring

theorem bound_S5 (a b e : ℤ) : a ^ 2 + b ^ 2 + e ^ 2 ≤ ((8 : ℕ) : ℤ) * tf (S5 k) a b e := by
  have h := tf_S5 k a b e
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hX := sq_nonneg (a + b + 2 * e)
  have hY := sq_nonneg (2 * a + b)
  have hXk := mul_nonneg hk hX
  have hYk := mul_nonneg hk hY
  push_cast
  nlinarith [sq_nonneg (2 * a + b - b), sq_nonneg (a + b + 2 * e - a - b), sq_nonneg (a - b),
    sq_nonneg (a + b), sq_nonneg (b + 2 * e), sq_nonneg (a + 2 * e), sq_nonneg b,
    sq_nonneg (a + b + e), sq_nonneg (2 * e - a)]

/-- **Pizer's order at `p = 8k + 5` is a quaternion gluing.** -/
def glue5 (hp : (8 * k + 5).Prime) : QuatGlue (8 * k + 5) (-2) (-(8 * (k : ℚ) + 5)) where
  b := b5 k
  n := 1
  τ₁ := τ5 k
  τ₂ := τ5 k
  L := L5 k
  S₁ := S5 k
  S₂ := S5 k
  ι := ι5 k
  c := 12 * k + 8
  mu := mu5
  d₁ := 8
  d₂ := 8
  hq := hp
  hq2 := by omega
  hn := one_ne_zero
  gram := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [L5, G5, b5, qpolar] <;> ring
  symm₁ := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  symm₂ := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  norm₁ := norm_S5 k
  norm₂ := norm_S5 k
  det₁ := by
    rw [Matrix.det_fin_three]
    simp [S5]
    ring
  det₂ := by
    rw [Matrix.det_fin_three]
    simp [S5]
    ring
  left := fun l ↦ by
    fin_cases l <;> ext <;> simp [uL, b5, τ5, ι5, pI, pJ] <;> ring
  right := fun l ↦ by
    fin_cases l <;> ext <;> simp [uR, b5, τ5, ι5, pI, pJ] <;> ring
  hc := by
    intro h
    have h1 : ((8 * k + 5 : ℕ) : ℤ) ∣ 1 := by
      have h2 := (dvd_refl ((8 * k + 5 : ℕ) : ℤ)).mul_left 3
      have := (h.mul_left 2).sub h2
      convert this using 1
      push_cast
      ring
    have := Int.le_of_dvd one_pos h1
    omega
  sq₁ := fun v ↦ ⟨3 * v 0 ^ 2 + 4 * v 0 * v 1 + 4 * v 0 * v 2 + 4 * v 1 * v 2 + 4 * v 2 ^ 2,
    by simp [N₁, LatticeCholesky.tf, S5, muL, mu5]; ring⟩
  sq₂ := fun v ↦ ⟨3 * v 3 ^ 2 + 4 * v 3 * v 4 + 4 * v 3 * v 5 + 4 * v 4 * v 5 + 4 * v 5 ^ 2,
    by simp [N₂, LatticeCholesky.tf, S5, muR, mu5]; ring⟩
  odd := ⟨0, by simp [diagLam, S5]; omega⟩
  mu_ne := ⟨1, by
    simp only [mu5, Matrix.cons_val_one, Matrix.cons_val_zero]
    intro h
    have := Int.le_of_dvd one_pos h
    omega⟩
  bound₁ := bound_S5 k
  bound₂ := bound_S5 k

/-- **The ternary split at `p = 8k + 5`.** -/
theorem orbitalSum_L5 (hp : (8 * k + 5).Prime) {m : ℕ} (hm : 0 < m) :
    orbitalSum (L5 k).G (-(m : ℤ)) =
      ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
        (h : ℚ) * (eps (8 * k + 5) (m / h ^ 2) * R (S5 k) (m / h ^ 2) * R (S5 k) (m / h ^ 2)) := by
  have : NeZero (8 * k + 5) := ⟨by omega⟩
  exact (glue5 k hp).orbitalSum_eq hm

end Five

end TauTrack.TernarySplit.Pizer
