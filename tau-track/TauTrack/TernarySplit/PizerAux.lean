module

public import TauTrack.TernarySplit.Pizer
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Pizer's maximal orders with an auxiliary prime, and the ternary split at every odd prime

For `p ≡ 1 mod 8` Pizer (1980) takes a prime `ℓ ≡ 3 mod 4` with `(p/ℓ) = −1`, an
integer `c` with `ℓ ∣ c²p + 1`, and the order

  `O = ℤ⟨(1 + j)/2, (i + k)/2, (j + c k)/ℓ, k⟩` in `B = (−p, −ℓ)` (`bA_mul_mem`: closed under
  multiplication).

Here `ℓ = 4s + 3` and `c² p + 1 = ℓ t`, and everything is written with `p, s, c, t` as variables:
the identities hold modulo the single relation `c² p + 1 = ℓ t` (`glueAux`). The order is a
`QuatGlue p` for **every odd prime `p`** for which such `s, c, t` exist; primality of `ℓ` is never
used. Gross's lattice has the basis `i + k, j, (2k − 2cp j)/ℓ`.

The auxiliary data exist for every `p ≡ 1 mod 4` (`exists_aux`): Dirichlet's theorem (Mathlib's
`Nat.forall_exists_prime_gt_and_modEq`) gives a prime `ℓ ≡ 3 mod 4` that is a non-residue
mod `p`; by quadratic reciprocity `p` is a non-residue mod `ℓ`, so is `−1`, hence `−p` is a
square mod `ℓ` and `c² p ≡ −1` is solvable.

With `Pizer.glue3` (`p ≡ 3 mod 4`) this gives **`exists_ternaryGlue`: for every odd prime `p`
there is a `TernaryGlue p` whose quaternary lattice is the norm form of a maximal order and whose
two ternary lattices are its Gross lattice**, and the orbital sums
`S_O(−m) = ∑_{h² ∣ m} h·ε_p(m/h²)·R_{S(O)}(m/h²)²` (`exists_orbitalSum_eq`).

Classical links (recalled): Pizer's orders; Dirichlet's theorem on primes in progressions and
quadratic reciprocity (both from Mathlib).
-/

@[expose] public section

open Quaternion Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit.Pizer

open TauTrack.TernarySplit.General
open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.PrimeLevelDuality

section Aux

variable (p s : ℕ) (c t : ℤ)

/-- The quaternion algebra `(−p, −ℓ)`, `ℓ = 4s + 3`. -/
abbrev BA := ℍ[ℚ, -(p : ℚ), 0, -(4 * (s : ℚ) + 3)]

/-- Pizer's basis `(1 + j)/2, (i + k)/2, (j + c k)/ℓ, k`. -/
def bA : Fin 4 → BA p s :=
  ![⟨1 / 2, 0, 1 / 2, 0⟩, ⟨0, 1 / 2, 0, 1 / 2⟩,
    ⟨0, 0, 1 / (4 * s + 3), c / (4 * s + 3)⟩, ⟨0, 0, 0, 1⟩]

/-- A basis `i + k, j, (2k − 2cp j)/ℓ` of Gross's lattice. -/
def τA : Fin 3 → BA p s :=
  ![⟨0, 1, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -2 * c * p / (4 * s + 3), 2 / (4 * s + 3)⟩]

/-- The trace form `tr (bᵢ b̄ⱼ)` (modulo `c² p + 1 = ℓ t`). -/
def GA : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2 * s + 2, 0, 1, 0;
     0, 2 * p * s + 2 * p, c * p, 4 * p * s + 3 * p;
     1, c * p, 2 * t, 2 * c * p;
     0, 4 * p * s + 3 * p, 2 * c * p, 8 * p * s + 6 * p]

/-- `p·G⁻¹`. -/
def AA : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2 * p, 0, -(4 * p * s + 3 * p), c * p;
     0, 2, 0, -1;
     -(4 * p * s + 3 * p), 0, 8 * p * s ^ 2 + 14 * p * s + 6 * p, -(2 * c * p * s + 2 * c * p);
     c * p, -1, -(2 * c * p * s + 2 * c * p), 2 * s * t + 2 * t]

/-- Gross's ternary form in the basis `τA`. -/
def SA : Matrix (Fin 3) (Fin 3) ℤ :=
  !![4 * p * s + 4 * p, 0, 2 * p;
     0, 4 * s + 3, -(2 * c * p);
     2 * p, -(2 * c * p), 4 * p * t]

/-- The gluing `x ∧ y ↦ (x ȳ − y x̄, x̄ y − ȳ x)` in the bases `τA`. -/
def ιA : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-(2 * s + 2), -c, -(4 * s + 3), 1, 0, -2;
     2 * c * p * s + 2 * c * p, 4 * s * t + 2 * t - 1, 4 * c * p * s + 2 * c * p, -(c * p), p,
       2 * c * p;
     4 * s ^ 2 + 7 * s + 3, 2 * c * s + c, 8 * s ^ 2 + 10 * s + 3, -(2 * s + 2), 0, 4 * s + 3;
     -(2 * s + 1), -c, -(4 * s + 3), 1, 0, -2;
     2 * c * p * s + 2 * c * p, 4 * s * t + 4 * t - 1, 4 * c * p * s + 4 * c * p, -(c * p), p,
       2 * c * p;
     4 * s ^ 2 + 7 * s + 3, 2 * c * s + 2 * c, 8 * s ^ 2 + 14 * s + 6, -(2 * s + 2), 0, 4 * s + 3]

/-- `SA ≡ ℓ·b² mod p`. -/
def muA : Fin 6 → ℤ := ![0, 1, 0, 0, 1, 0]

variable {p s c t}

theorem ht_of_rel (hrel : c ^ 2 * p + 1 = (4 * s + 3) * t) :
    (t : ℚ) = ((c : ℚ) ^ 2 * p + 1) / (4 * s + 3) := by
  have h : ((c ^ 2 * p + 1 : ℤ) : ℚ) = (((4 * s + 3) * t : ℤ) : ℚ) := by rw [hrel]
  push_cast at h
  rw [h]
  field_simp

theorem ell_ne_zero : (4 * (s : ℚ) + 3) ≠ 0 := by positivity

/-- **`O` is an order** (modulo `c² p + 1 = ℓ t`): `bᵢ bⱼ` is an integer combination of the `bₗ`. -/
theorem bA_mul_mem (hrel : c ^ 2 * p + 1 = (4 * s + 3) * t) (i j : Fin 4) :
    ∃ x : Fin 4 → ℤ, bA p s c i * bA p s c j = ∑ l, (x l : ℚ) • bA p s c l := by
  have ht := ht_of_rel hrel
  have hℓ := ell_ne_zero (s := s)
  fin_cases i <;> fin_cases j
  · exact ⟨![-2 * (s : ℤ) - 1, 0, 4 * (s : ℤ) ^ 2 + 7 * (s : ℤ) + 3, -c * (s : ℤ) - c],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> first | ring1 | (field_simp; ring1)⟩
  · exact ⟨![0, 2 * (s : ℤ) + 2, 0, -(s : ℤ) - 1],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> ring1⟩
  · exact ⟨![-1, c, 2 * (s : ℤ) + 2, -c],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> (field_simp; ring1)⟩
  · exact ⟨![0, 4 * (s : ℤ) + 3, 0, -2 * (s : ℤ) - 1],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> ring1⟩
  · exact ⟨![0, -2 * (s : ℤ) - 1, 0, (s : ℤ) + 1],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> ring1⟩
  · exact ⟨![-2 * (p : ℤ) * (s : ℤ) - 2 * (p : ℤ), 0, 4 * (p : ℤ) * (s : ℤ) ^ 2 + 7 * (p : ℤ) * (s : ℤ) + 3 * (p : ℤ), -c * (p : ℤ) * (s : ℤ) - c * (p : ℤ)],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> first | ring1 | (field_simp; ring1)⟩
  · exact ⟨![-c * (p : ℤ), -1, 2 * c * (p : ℤ) * (s : ℤ) + c * (p : ℤ), -2 * (s : ℤ) * t - t + 1],
      by ext <;> simp [bA, Fin.sum_univ_four, ht] <;> (field_simp; ring1)⟩
  · exact ⟨![-4 * (p : ℤ) * (s : ℤ) - 3 * (p : ℤ), 0, 8 * (p : ℤ) * (s : ℤ) ^ 2 + 10 * (p : ℤ) * (s : ℤ) + 3 * (p : ℤ), -2 * c * (p : ℤ) * (s : ℤ) - c * (p : ℤ)],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> first | ring1 | (field_simp; ring1)⟩
  · exact ⟨![-1, -c, 2 * (s : ℤ) + 2, 0],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> (field_simp; ring1)⟩
  · exact ⟨![-c * (p : ℤ), 1, 2 * c * (p : ℤ) * (s : ℤ) + 2 * c * (p : ℤ), -2 * (s : ℤ) * t - 2 * t],
      by ext <;> simp [bA, Fin.sum_univ_four, ht] <;> (field_simp; ring1)⟩
  · exact ⟨![-2 * t, 0, 4 * (s : ℤ) * t + 3 * t, -c * t],
      by ext <;> simp [bA, Fin.sum_univ_four, ht] <;> first | ring1 | (field_simp; ring1)⟩
  · exact ⟨![-2 * c * (p : ℤ), 2, 4 * c * (p : ℤ) * (s : ℤ) + 3 * c * (p : ℤ), -4 * (s : ℤ) * t - 3 * t],
      by ext <;> simp [bA, Fin.sum_univ_four, ht] <;> (field_simp; ring1)⟩
  · exact ⟨![0, -4 * (s : ℤ) - 3, 0, 2 * (s : ℤ) + 2],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> ring1⟩
  · exact ⟨![-4 * (p : ℤ) * (s : ℤ) - 3 * (p : ℤ), 0, 8 * (p : ℤ) * (s : ℤ) ^ 2 + 14 * (p : ℤ) * (s : ℤ) + 6 * (p : ℤ), -2 * c * (p : ℤ) * (s : ℤ) - 2 * c * (p : ℤ)],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> first | ring1 | (field_simp; ring1)⟩
  · exact ⟨![-2 * c * (p : ℤ), -2, 4 * c * (p : ℤ) * (s : ℤ) + 3 * c * (p : ℤ), -4 * (s : ℤ) * t - 3 * t + 2],
      by ext <;> simp [bA, Fin.sum_univ_four, ht] <;> (field_simp; ring1)⟩
  · exact ⟨![-8 * (p : ℤ) * (s : ℤ) - 6 * (p : ℤ), 0, 16 * (p : ℤ) * (s : ℤ) ^ 2 + 24 * (p : ℤ) * (s : ℤ) + 9 * (p : ℤ), -4 * c * (p : ℤ) * (s : ℤ) - 3 * c * (p : ℤ)],
      by ext <;> simp [bA, Fin.sum_univ_four] <;> first | ring1 | (field_simp; ring1)⟩

/-- **The norm form of `O`**, an even quaternary lattice of level `p`. -/
def LA (hp : 0 < p) (hrel : c ^ 2 * p + 1 = (4 * s + 3) * t) : EvenQuatGram p where
  G := GA p s c t
  A := AA p s c t
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := fun i ↦ by
    fin_cases i
    · exact ⟨s + 1, by simp [GA]; ring⟩
    · exact ⟨p * s + p, by simp [GA]; ring⟩
    · exact ⟨t, by simp [GA]; ring⟩
    · exact ⟨4 * p * s + 3 * p, by simp [GA]; ring⟩
  evenA := fun i ↦ by
    fin_cases i
    · exact ⟨p, by simp [AA]; ring⟩
    · exact ⟨1, by simp [AA]⟩
    · exact ⟨4 * p * s ^ 2 + 7 * p * s + 3 * p, by simp [AA]; ring⟩
    · exact ⟨s * t + t, by simp [AA]; ring⟩
  mul := by
    have ht := ht_of_rel hrel
    have hℓ := ell_ne_zero (s := s)
    ext i j
    apply Int.cast_injective (α := ℚ)
    fin_cases i <;> fin_cases j <;> simp [GA, AA, Matrix.mul_apply, Fin.sum_univ_four, ht] <;>
      first | ring1 | (field_simp; ring1)
  det := by
    have ht := ht_of_rel hrel
    have hℓ := ell_ne_zero (s := s)
    rw [det_fin_four_eq]
    apply Int.cast_injective (α := ℚ)
    simp [GA, ht]
    field_simp
    ring
  pos := fun x hx ↦ by
    have ht := ht_of_rel hrel
    have hℓ : (0 : ℚ) < 4 * s + 3 := by positivity
    have hp' : (0 : ℚ) < p := by exact_mod_cast hp
    have e : ∑ i, x i * ∑ j, ((GA p s c t i j : ℤ) : ℚ) * x j =
        2 * ((x 0 / 2) ^ 2 + p * (x 1 / 2) ^ 2 + (4 * s + 3) * (x 0 / 2 + x 2 / (4 * s + 3)) ^ 2 +
          p * (4 * s + 3) * (x 1 / 2 + c * x 2 / (4 * s + 3) + x 3) ^ 2) := by
      simp [GA, Fin.sum_univ_four]
      rw [ht]
      field_simp
      ring
    rw [e]
    by_contra hle
    push Not at hle
    have s0 := sq_nonneg (x 0 / 2)
    have s1 := mul_nonneg hp'.le (sq_nonneg (x 1 / 2))
    have s2 := mul_nonneg hℓ.le (sq_nonneg (x 0 / 2 + x 2 / (4 * s + 3)))
    have s3 := mul_nonneg (mul_pos hp' hℓ).le (sq_nonneg (x 1 / 2 + c * x 2 / (4 * s + 3) + x 3))
    have z0 : (x 0 / 2) ^ 2 = 0 := by linarith
    have z1 : p * (x 1 / 2) ^ 2 = 0 := by linarith
    have z2 : (4 * s + 3) * (x 0 / 2 + x 2 / (4 * s + 3)) ^ 2 = 0 := by linarith
    have z3 : p * (4 * s + 3) * (x 1 / 2 + c * x 2 / (4 * s + 3) + x 3) ^ 2 = 0 := by linarith
    have y0 : x 0 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z0
      linarith
    have y1 : x 1 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp z1).resolve_left hp'.ne')
      linarith
    have y2 : x 2 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp z2).resolve_left hℓ.ne')
      rw [y0] at this
      field_simp at this
      linarith
    have y3 : x 3 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp z3).resolve_left (mul_pos hp' hℓ).ne')
      rw [y1, y2] at this
      simpa using this
    apply hx
    funext i
    fin_cases i <;> simp [y0, y1, y2, y3]

theorem norm_SA (hrel : c ^ 2 * p + 1 = (4 * s + 3) * t) (y₀ y₁ y₂ : ℤ) :
    (tf (SA p s c t) y₀ y₁ y₂ : ℚ) =
      qnrd ((y₀ : ℚ) • τA p s c 0 + (y₁ : ℚ) • τA p s c 1 + (y₂ : ℚ) • τA p s c 2) := by
  have ht := ht_of_rel hrel
  have hℓ := ell_ne_zero (s := s)
  simp [LatticeCholesky.tf, SA, qnrd, τA, ht]
  field_simp
  ring

/-- **Pizer's order with the auxiliary `ℓ = 4s + 3` is a quaternion gluing at `p`.** -/
def glueAux (hp : p.Prime) (hp2 : p ≠ 2) (hrel : c ^ 2 * p + 1 = (4 * s + 3) * t) :
    QuatGlue p (-(p : ℚ)) (-(4 * (s : ℚ) + 3)) where
  b := bA p s c
  n := 1
  τ₁ := τA p s c
  τ₂ := τA p s c
  L := LA hp.pos hrel
  S₁ := SA p s c t
  S₂ := SA p s c t
  ι := ιA p s c t
  c := 4 * s + 3
  mu := muA
  hq := hp
  hq2 := hp2
  hc₁ := neg_neg_of_pos (by exact_mod_cast hp.pos)
  hc₃ := neg_neg_of_pos (by positivity)
  hn := one_ne_zero
  gram := fun i j ↦ by
    have ht := ht_of_rel hrel
    have hℓ := ell_ne_zero (s := s)
    fin_cases i <;> fin_cases j <;> simp [LA, GA, bA, qpolar, ht] <;>
      first | ring1 | (field_simp; ring1)
  symm₁ := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  symm₂ := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  norm₁ := norm_SA hrel
  norm₂ := norm_SA hrel
  det₁ := by
    have ht := ht_of_rel hrel
    have hℓ := ell_ne_zero (s := s)
    rw [Matrix.det_fin_three]
    apply Int.cast_injective (α := ℚ)
    simp [SA, ht]
    field_simp
    ring
  det₂ := by
    have ht := ht_of_rel hrel
    have hℓ := ell_ne_zero (s := s)
    rw [Matrix.det_fin_three]
    apply Int.cast_injective (α := ℚ)
    simp [SA, ht]
    field_simp
    ring
  left := fun l ↦ by
    have ht := ht_of_rel hrel
    have hℓ := ell_ne_zero (s := s)
    fin_cases l <;> ext <;> simp [uL, bA, τA, ιA, pI, pJ, ht] <;>
      first | ring1 | (field_simp; ring1)
  right := fun l ↦ by
    have ht := ht_of_rel hrel
    have hℓ := ell_ne_zero (s := s)
    fin_cases l <;> ext <;> simp [uR, bA, τA, ιA, pI, pJ, ht] <;>
      first | ring1 | (field_simp; ring1)
  hc := by
    intro h
    have h1 : (p : ℤ) ∣ c ^ 2 * p + 1 := by
      rw [hrel]
      exact h.mul_right t
    have h2 : (p : ℤ) ∣ 1 := (Int.dvd_add_right (dvd_mul_left _ _)).mp h1
    have := Int.eq_one_of_dvd_one (by positivity) h2
    have := hp.one_lt
    omega
  sq₁ := fun v ↦ ⟨4 * (s + 1) * v 0 ^ 2 + 4 * v 0 * v 2 - 4 * c * v 1 * v 2 + 4 * t * v 2 ^ 2,
    by simp [N₁, LatticeCholesky.tf, SA, muL, muA]; ring⟩
  sq₂ := fun v ↦ ⟨4 * (s + 1) * v 3 ^ 2 + 4 * v 3 * v 5 - 4 * c * v 4 * v 5 + 4 * t * v 5 ^ 2,
    by simp [N₂, LatticeCholesky.tf, SA, muR, muA]; ring⟩
  odd := ⟨1, by simp [diagLam, SA]; omega⟩

end Aux

/-! ## The auxiliary prime exists (Dirichlet, quadratic reciprocity) -/

/-- **For every prime `p ≡ 1 mod 4` there are `s, c, t` with `c² p + 1 = (4s + 3) t`**: take a
prime `ℓ ≡ 3 mod 4` that is a non-residue mod `p` (Dirichlet), so that `−p` is a square
mod `ℓ` (quadratic reciprocity). -/
theorem exists_aux {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ (s : ℕ) (c t : ℤ), c ^ 2 * p + 1 = (4 * s + 3) * t := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  -- a non-residue `n` mod `p`, and `a ≡ 3 mod 4`, `a ≡ n mod p`
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, by simp⟩
  have hcop : Nat.Coprime 4 p := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (Nat.coprime_two_left.mpr hodd).pow_left 2
  obtain ⟨a, ha4, hap⟩ := Nat.chineseRemainder hcop 3 n.val
  have han : (a : ZMod p) = n := by
    rw [(ZMod.natCast_eq_natCast_iff a n.val p).mpr hap, ZMod.natCast_zmod_val]
  have hacop : a.Coprime (4 * p) := by
    apply Nat.Coprime.mul_right
    · rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right, Nat.odd_iff]
      have : a % 4 = 3 := ha4
      omega
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      apply hn0
      rw [← han]
      exact (ZMod.natCast_eq_zero_iff a p).mpr h
  -- Dirichlet: a prime `ℓ > p` with `ℓ ≡ a mod 4p`
  obtain ⟨ℓ, hℓp, hℓ, hℓa⟩ :=
    Nat.forall_exists_prime_gt_and_modEq p (Nat.mul_ne_zero (by norm_num) hp.ne_zero) hacop
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ4 : ℓ % 4 = 3 := by
    have h := hℓa.of_mul_right p
    have : a % 4 = 3 := ha4
    unfold Nat.ModEq at h
    omega
  have hℓn : (ℓ : ZMod p) = n := by
    rw [(ZMod.natCast_eq_natCast_iff ℓ a p).mpr (hℓa.of_mul_left 4), han]
  -- quadratic reciprocity: `p` and `−1` are non-residues mod `ℓ`, so `−p` is a residue
  have hpℓ : ¬ IsSquare (p : ZMod ℓ) := fun h ↦
    hn (hℓn ▸ (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by omega)).mpr h)
  have hm1 : ¬ IsSquare (-1 : ZMod ℓ) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hp0 : (p : ZMod ℓ) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd hp.pos h
    omega
  have hL : legendreSym ℓ (-(p : ℤ)) = 1 := by
    rw [show (-(p : ℤ)) = -1 * p by ring, legendreSym.mul,
      (legendreSym.eq_neg_one_iff ℓ).mpr (by push_cast; exact hm1),
      (legendreSym.eq_neg_one_iff' ℓ).mpr hpℓ]
    norm_num
  obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff ℓ (by push_cast; exact neg_ne_zero.mpr hp0)).mp hL
  push_cast at hx
  -- `c = x / p` solves `c² p ≡ −1 mod ℓ`
  have key : (x * (p : ZMod ℓ)⁻¹) ^ 2 * p + 1 = 0 := by
    have h1 : (p : ZMod ℓ) * (p : ZMod ℓ)⁻¹ = 1 := mul_inv_cancel₀ hp0
    linear_combination (-((p : ZMod ℓ)⁻¹ ^ 2 * p)) * hx - ((p : ZMod ℓ) * (p : ZMod ℓ)⁻¹ + 1) * h1
  set c : ℤ := ((x * (p : ZMod ℓ)⁻¹).val : ℤ) with hc
  have hc0 : ((c ^ 2 * p + 1 : ℤ) : ZMod ℓ) = 0 := by
    rw [hc]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact key
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hc0
  refine ⟨ℓ / 4, c, t, ?_⟩
  rw [ht]
  congr 1
  omega

/-! ## Every odd prime -/

/-- **For every odd prime `p` Pizer's maximal order is a quaternion gluing**, with the same
Gross lattice on both sides: `glue3` for `p ≡ 3 mod 4`, `glueAux` for `p ≡ 1 mod 4`. -/
theorem exists_quatGlue {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ (c₁ c₃ : ℚ) (Q : QuatGlue p c₁ c₃), Q.S₁ = Q.S₂ := by
  have h2 : ¬ 2 ∣ p := fun h ↦ hp2 ((hp.eq_one_or_self_of_dvd 2 h).resolve_left (by norm_num)).symm
  rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
  · obtain ⟨s, c, t, hrel⟩ := exists_aux hp h
    exact ⟨_, _, glueAux hp hp2 hrel, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    exact ⟨_, _, glue3 k hp, rfl⟩

/-- **The ternary split at every odd prime.** -/
theorem exists_ternaryGlue {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Nonempty (TernaryGlue p) := by
  obtain ⟨_, _, Q, -⟩ := exists_quatGlue hp hp2
  exact ⟨Q.toTernaryGlue⟩

/-- **Orbital sums of a maximal order at every odd prime**: there are an even positive quaternary
lattice `L` of level `p` (the norm form of a maximal order of the quaternion algebra ramified at
`p` and `∞`) and a positive ternary lattice `S` of determinant `4p²` (its Gross lattice) with
`S_L(−m) = ∑_{h² ∣ m} h · ε_p(m/h²) · R_S(m/h²)²` for all `m ≥ 1`. -/
theorem exists_orbitalSum_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ (L : EvenQuatGram p) (S : Matrix (Fin 3) (Fin 3) ℤ), S.det = 4 * (p : ℤ) ^ 2 ∧
      ∀ m : ℕ, 0 < m → orbitalSum L.G (-(m : ℤ)) =
        ∑ h ∈ (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m),
          (h : ℚ) * (eps p (m / h ^ 2) * R S (m / h ^ 2) ^ 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨_, _, Q, hS⟩ := exists_quatGlue hp hp2
  refine ⟨Q.L, Q.S₁, Q.det₁, fun m hm ↦ ?_⟩
  rw [Q.orbitalSum_eq hm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← hS]
  ring

end TauTrack.TernarySplit.Pizer
