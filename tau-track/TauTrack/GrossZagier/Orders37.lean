module

public import TauTrack.GrossZagier.Embeddings

/-!
# The two maximal orders of the quaternion algebra `(−2, −37)`, and their `D`-embeddings

`B = (−2, −37)` over `ℚ`, Mathlib's `ℍ[ℚ, −2, 0, −37]`: `i² = −2`, `j² = −37`, `k = ij = −ji`.
It is ramified exactly at 37 and at infinity. Its maximal orders fall into two conjugacy classes
(the type number at 37 is 2), and the three left ideal classes of a maximal order have right
orders `R₁`, `R₂`, `R₃ ≅ R₂`.

* `basisR1 = (1, i, (2 − i + k)/4, (1 − i + j)/2)` and
  `basisR2 = (1, (4 + 3i − 2j − k)/8, (−7i − 2j + k)/8, (2 − 3i − k)/4)`, with `ofCoord b x`
  the element with integer coordinates `x` (`GrossZagier/Embeddings`).
* `R1`, `R2 : Subring B37`: **both lattices are rings** (`ofCoord_mul_R1`, `ofCoord_mul_R2`, by
  their structure constants).
* `two_mul_nrd_R1`: **`2·nrd` on `R₁` is the quadratic form of `gramA`**, and
  `two_mul_nrd_R2`: **on `R₂` it is that of `gramC`** (the S52 lattices). Their determinant
  `37²` says that the reduced discriminant is 37, so both orders are maximal (`[memory]`, Vignéras
  III.5); `gramA` has vectors with `Q = 4` and `gramC` has none, so they are not conjugate.
* `two_mul_re_R1`, `two_mul_re_R2`: the reduced trace in coordinates.
* The reduced norm of `(−2, −37)` is `nrd q = t² + 2x² + 37y² + 74z²` (`Embeddings.nrd`); the
  `D`-embeddings into either order are `embSet basisR1 D`, `embSet basisR2 D`, characterized by
  `root_iff` (`GrossZagier/Embeddings`).

The orders are found by `[script]` (`g0/orders37b.py`: Pizer's order for `p ≡ 5 mod 8` and the right
order of a left ideal of norm 2, matched to the Gram matrices of S52). Optimal embeddings and their
role are Eichler's and Gross's (*Heights and special values of L-series*, 1987, §§ 1–3,
`[memory]`). No novelty is claimed.

S79 stage G0 (`docs/S79-HEEGNER-PLAN.md`, `GrossZagier/Sheet`).
-/

@[expose] public section

open Quaternion

namespace TauTrack.GrossZagier

open TauTrack.S52

/-- The quaternion algebra `(−2, −37)` over `ℚ`. -/
abbrev B37 := ℍ[ℚ, -2, 0, -37]

/-! ## The order `R₁` -/

/-- The basis `1, i, (2 − i + k)/4, (1 − i + j)/2` of `R₁`. -/
def basisR1 : Fin 4 → B37 :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1 / 2, -1 / 4, 0, 1 / 4⟩, ⟨1 / 2, -1 / 2, 1 / 2, 0⟩]

theorem ofCoord_R1 (x : Fin 4 → ℤ) :
    ofCoord basisR1 x = ⟨x 0 + x 2 / 2 + x 3 / 2, x 1 - x 2 / 4 - x 3 / 2, x 3 / 2, x 2 / 4⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR1] <;> ring

/-- The structure constants of `R₁`. -/
def mulR1 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 2 * x 1 * y 1 + x 1 * y 2 - 5 * x 2 * y 2 + 2 * x 3 * y 1 - x 3 * y 2 -
      10 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 1 * y 3 + x 2 * y 1 - 5 * x 2 * y 3 + 5 * x 3 * y 2,
    x 0 * y 2 + 2 * x 1 * y 3 + x 2 * y 0 + x 2 * y 2 - 2 * x 3 * y 1 + x 3 * y 2,
    x 0 * y 3 - x 1 * y 2 + x 2 * y 1 + x 3 * y 0 + x 3 * y 2 + x 3 * y 3]

theorem ofCoord_mul_R1 (x y : Fin 4 → ℤ) :
    ofCoord basisR1 x * ofCoord basisR1 y = ofCoord basisR1 (mulR1 x y) := by
  rw [ofCoord_R1, ofCoord_R1, ofCoord_R1]
  ext <;> simp [mulR1] <;> ring

theorem ofCoord_one_R1 : ofCoord basisR1 ![1, 0, 0, 0] = 1 := by
  rw [ofCoord_R1]
  ext <;> simp

/-- **`R₁` is a subring of `(−2, −37)`.** -/
def R1 : Subring B37 where
  carrier := Set.range (ofCoord basisR1)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulR1 x y, (ofCoord_mul_R1 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], ofCoord_one_R1⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, ofCoord_neg _ x⟩

/-- **`2·nrd` on `R₁` is the quadratic form of `gramA`.** -/
theorem two_mul_nrd_R1 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR1 x) = qf gramA.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R1]
  simp [nrd, qf, gramA]
  ring

/-- The reduced trace on `R₁`: `tr = 2·re = 2x₀ + x₂ + x₃`, the first row of `gramA`. -/
theorem two_mul_re_R1 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisR1 x).re = ((2 * x 0 + x 2 + x 3 : ℤ) : ℚ) := by
  rw [ofCoord_R1]
  push_cast
  ring

/-! ## The order `R₂` -/

/-- The basis `1, (4 + 3i − 2j − k)/8, (−7i − 2j + k)/8, (2 − 3i − k)/4` of `R₂`. -/
def basisR2 : Fin 4 → B37 :=
  ![⟨1, 0, 0, 0⟩, ⟨1 / 2, 3 / 8, -1 / 4, -1 / 8⟩, ⟨0, -7 / 8, -1 / 4, 1 / 8⟩,
    ⟨1 / 2, -3 / 4, 0, -1 / 4⟩]

theorem ofCoord_R2 (x : Fin 4 → ℤ) :
    ofCoord basisR2 x = ⟨x 0 + x 1 / 2 + x 3 / 2, 3 * x 1 / 8 - 7 * x 2 / 8 - 3 * x 3 / 4,
      -(x 1 / 4) - x 2 / 4, -(x 1 / 8) + x 2 / 8 - x 3 / 4⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR2] <;> ring

/-- The structure constants of `R₂`. -/
def mulR2 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 4 * x 1 * y 1 - x 1 * y 2 - 2 * x 1 * y 3 - 5 * x 2 * y 2 - 2 * x 3 * y 1 +
      2 * x 3 * y 2 - 6 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 1 * y 1 - x 1 * y 2 + x 1 * y 3 + x 2 * y 1 + 3 * x 2 * y 3 -
      3 * x 3 * y 2,
    x 0 * y 2 + x 1 * y 2 - 2 * x 1 * y 3 + x 2 * y 0 + 2 * x 3 * y 1 + x 3 * y 2,
    x 0 * y 3 + 2 * x 1 * y 2 - 2 * x 2 * y 1 - x 2 * y 3 + x 3 * y 0 + x 3 * y 1 + x 3 * y 2 +
      x 3 * y 3]

theorem ofCoord_mul_R2 (x y : Fin 4 → ℤ) :
    ofCoord basisR2 x * ofCoord basisR2 y = ofCoord basisR2 (mulR2 x y) := by
  rw [ofCoord_R2, ofCoord_R2, ofCoord_R2]
  ext <;> simp [mulR2] <;> ring

theorem ofCoord_one_R2 : ofCoord basisR2 ![1, 0, 0, 0] = 1 := by
  rw [ofCoord_R2]
  ext <;> simp

/-- **`R₂` is a subring of `(−2, −37)`.** -/
def R2 : Subring B37 where
  carrier := Set.range (ofCoord basisR2)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulR2 x y, (ofCoord_mul_R2 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], ofCoord_one_R2⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, ofCoord_neg _ x⟩

/-- **`2·nrd` on `R₂` is the quadratic form of `gramC`.** -/
theorem two_mul_nrd_R2 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR2 x) = qf gramC.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R2]
  simp [nrd, qf, gramC]
  ring

/-- The reduced trace on `R₂`: `tr = 2x₀ + x₁ + x₃`, the first row of `gramC`. -/
theorem two_mul_re_R2 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisR2 x).re = ((2 * x 0 + x 1 + x 3 : ℤ) : ℚ) := by
  rw [ofCoord_R2]
  push_cast
  ring

/-! ## Atkin–Lehner Involution `j₃₇`, Conjugate Order `R₃`, and Connecting Bimodules `I₁₂, I₁₃, I₂₃` -/

namespace Orders37

/-- The ramified uniformizer `j₃₇ ∈ R₁` with `j₃₇² = -37` and `nrd j₃₇ = 37`. -/
def j37 : B37 := ⟨0, 0, 1, 0⟩

theorem j37_mem_R1 : j37 ∈ R1 :=
  ⟨![-1, 1, 0, 2], by rw [ofCoord_R1]; ext <;> simp [j37]⟩

/-- The inner `ℚ`-algebra involution `q ↦ j₃₇ q j₃₇⁻¹ = ⟨re, -imI, imJ, -imK⟩` of `B₃₇`
stabilizing `R₁` and swapping `R₂ ↔ R₃` and `I₁₂ ↔ I₁₃`. -/
def j37Conj : B37 ≃ₐ[ℚ] B37 where
  toFun q := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
  invFun q := ⟨q.re, -q.imI, q.imJ, -q.imK⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' a b := by ext <;> simp <;> ring
  map_add' a b := by ext <;> simp <;> ring
  commutes' r := by ext <;> simp

@[simp] theorem j37Conj_re (q : B37) : (j37Conj q).re = q.re := rfl
@[simp] theorem j37Conj_imI (q : B37) : (j37Conj q).imI = -q.imI := rfl
@[simp] theorem j37Conj_imJ (q : B37) : (j37Conj q).imJ = q.imJ := rfl
@[simp] theorem j37Conj_imK (q : B37) : (j37Conj q).imK = -q.imK := rfl

@[simp]
theorem j37Conj_invol (q : B37) : j37Conj (j37Conj q) = q :=
  j37Conj.left_inv q

theorem j37Conj_symm : j37Conj.symm = j37Conj := rfl

theorem j37Conj_eq_conj (q : B37) :
    j37Conj q = j37 * q * ((1 / 37 : ℚ) • star j37) := by
  ext <;> simp [j37Conj, j37] <;> ring

@[simp]
theorem nrd_j37Conj (q : B37) : nrd (j37Conj q) = nrd q := by
  simp [nrd, j37Conj]

theorem j37Conj_star (q : B37) : j37Conj (star q) = star (j37Conj q) := by
  ext <;> simp [j37Conj]

theorem j37Conj_mem_R1 {q : B37} (hq : q ∈ R1) : j37Conj q ∈ R1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 2, -x 1 + x 3, -x 2, x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_R1]
  ext <;> simp [j37Conj] <;> ring

/-- `ℤ`-basis of the conjugate third maximal order `R₃ = j₃₇ R₂ j₃₇⁻¹ ⊂ B₃₇`. -/
def basisR3 : Fin 4 → B37 := fun k ↦ j37Conj (basisR2 k)

theorem ofCoord_R3 (x : Fin 4 → ℤ) :
    ofCoord basisR3 x = j37Conj (ofCoord basisR2 x) := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR3, basisR2, j37Conj] <;> ring

theorem ofCoord_mul_R3 (x y : Fin 4 → ℤ) :
    ofCoord basisR3 x * ofCoord basisR3 y = ofCoord basisR3 (mulR2 x y) := by
  rw [ofCoord_R3, ofCoord_R3, ofCoord_R3, ← map_mul, ofCoord_mul_R2]

/-- **The third maximal order `R₃ = j₃₇ R₂ j₃₇⁻¹` of `B₃₇ = (-2, -37)`.** -/
def R3 : Subring B37 where
  carrier := Set.range (ofCoord basisR3)
  mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨mulR2 x y, (ofCoord_mul_R3 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], by rw [ofCoord_R3, ofCoord_one_R2, map_one]⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

theorem two_mul_nrd_R3 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR3 x) = qf gramC.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R3, nrd_j37Conj, two_mul_nrd_R2]

theorem two_mul_re_R3 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisR3 x).re = ((2 * x 0 + x 1 + x 3 : ℤ) : ℚ) := by
  rw [ofCoord_R3, j37Conj_re, two_mul_re_R2]

theorem j37Conj_mem_R3_iff {q : B37} : j37Conj q ∈ R3 ↔ q ∈ R2 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [ofCoord_R3] at hx
    exact j37Conj.injective hx
  · rintro ⟨x, rfl⟩
    exact ⟨x, ofCoord_R3 x⟩

theorem j37Conj_mem_R2_iff {q : B37} : j37Conj q ∈ R2 ↔ q ∈ R3 := by
  rw [← j37Conj_mem_R3_iff, j37Conj_invol]

/-- `ℤ`-basis of the connecting left-`R₁`, right-`R₂` ideal `I₁₂ ⊆ R₁` of reduced norm `2`. -/
def basisI12_37 : Fin 4 → B37 :=
  ![⟨-2, 0, 0, 0⟩, ⟨-1 / 2, 3 / 4, 0, 1 / 4⟩, ⟨1 / 2, 5 / 4, 0, -1 / 4⟩, ⟨1 / 2, 3 / 2, -1 / 2, 0⟩]

theorem ofCoord_I12_37 (x : Fin 4 → ℤ) :
    ofCoord basisI12_37 x =
      ⟨-2 * x 0 - x 1 / 2 + x 2 / 2 + x 3 / 2,
       3 * x 1 / 4 + 5 * x 2 / 4 + 3 * x 3 / 2,
       -(x 3 / 2),
       x 1 / 4 - x 2 / 4⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI12_37] <;> ring

/-- **The connecting `(R₁, R₂)`-ideal `I₁₂ ⊆ R₁` of reduced norm `2` in `B₃₇`.** -/
def I12_37 : AddSubgroup B37 where
  carrier := Set.range (ofCoord basisI12_37)
  zero_mem' := ⟨0, ofCoord_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

/-- Short alias `Orders37.I12` for `I12_37`. -/
abbrev I12 : AddSubgroup B37 := I12_37

theorem nrd_I12_37 (x : Fin 4 → ℤ) :
    nrd (ofCoord basisI12_37 x) = qf gramB.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I12_37]
  simp [nrd, qf, gramB]
  ring

/-- `ℤ`-basis of the conjugate connecting left-`R₁`, right-`R₃` ideal `I₁₃ = j₃₇ I₁₂ j₃₇⁻¹ ⊆ R₁`
of reduced norm `2`. -/
def basisI13_37 : Fin 4 → B37 := fun k ↦ j37Conj (basisI12_37 k)

theorem ofCoord_I13_37 (x : Fin 4 → ℤ) :
    ofCoord basisI13_37 x = j37Conj (ofCoord basisI12_37 x) := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI13_37, basisI12_37, j37Conj] <;> ring

/-- **The connecting `(R₁, R₃)`-ideal `I₁₃ = j₃₇ I₁₂ j₃₇⁻¹ ⊆ R₁` of reduced norm `2` in `B₃₇`.** -/
def I13_37 : AddSubgroup B37 where
  carrier := Set.range (ofCoord basisI13_37)
  zero_mem' := ⟨0, ofCoord_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

/-- Short alias `Orders37.I13` for `I13_37`. -/
abbrev I13 : AddSubgroup B37 := I13_37

theorem nrd_I13_37 (x : Fin 4 → ℤ) :
    nrd (ofCoord basisI13_37 x) = qf gramB.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I13_37, nrd_j37Conj, nrd_I12_37]

theorem j37Conj_mem_I13_37_iff {q : B37} : j37Conj q ∈ I13_37 ↔ q ∈ I12_37 := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [ofCoord_I13_37] at hx
    exact j37Conj.injective hx
  · rintro ⟨x, rfl⟩
    exact ⟨x, ofCoord_I13_37 x⟩

theorem j37Conj_mem_I12_37_iff {q : B37} : j37Conj q ∈ I12_37 ↔ q ∈ I13_37 := by
  rw [← j37Conj_mem_I13_37_iff, j37Conj_invol]

/-- `ℤ`-basis of the connecting `(R₂, R₃)`-bimodule `I₂₃ = I₁₂⁻¹ I₁₃` of reduced norm `1`. -/
def basisI23_37 : Fin 4 → B37 :=
  ![⟨-3 / 4, 3 / 8, 0, 1 / 8⟩, ⟨-1 / 4, 5 / 8, 0, -1 / 8⟩,
    ⟨-5 / 4, -3 / 8, 0, -1 / 8⟩, ⟨1 / 2, 1 / 2, 1 / 2, 0⟩]

theorem ofCoord_I23_37 (x : Fin 4 → ℤ) :
    ofCoord basisI23_37 x =
      ⟨-3 * x 0 / 4 - x 1 / 4 - 5 * x 2 / 4 + x 3 / 2,
       3 * x 0 / 8 + 5 * x 1 / 8 - 3 * x 2 / 8 + x 3 / 2,
       x 3 / 2,
       x 0 / 8 - x 1 / 8 - x 2 / 8⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI23_37] <;> ring

/-- **The connecting `(R₂, R₃)`-bimodule `I₂₃ = I₁₂⁻¹ I₁₃ = {y ∈ B₃₇ | I₁₂ · y ⊆ I₁₃}`.** -/
def I23_37 : AddSubgroup B37 where
  carrier := Set.range (ofCoord basisI23_37)
  zero_mem' := ⟨0, ofCoord_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

/-- Short alias `Orders37.I23` for `I23_37`. -/
abbrev I23 : AddSubgroup B37 := I23_37

theorem two_mul_nrd_I23_37 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisI23_37 x) = qf gramD.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I23_37]
  simp [nrd, qf, gramD]
  ring

theorem ofCoord_R1_37_injective : Function.Injective (ofCoord basisR1) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_R1] at h0 h1 h2 h3
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e2, (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e2, (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_R2_37_injective : Function.Injective (ofCoord basisR2) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_R2] at h0 h1 h2 h3
  have e1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_R3_37_injective : Function.Injective (ofCoord basisR3) := by
  intro x y h
  rw [ofCoord_R3, ofCoord_R3] at h
  exact ofCoord_R2_37_injective (j37Conj.injective h)

theorem ofCoord_I12_37_injective : Function.Injective (ofCoord basisI12_37) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_I12_37] at h0 h1 h2 h3
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by linarith [(Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2,
        (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_I13_37_injective : Function.Injective (ofCoord basisI13_37) := by
  intro x y h
  rw [ofCoord_I13_37, ofCoord_I13_37] at h
  exact ofCoord_I12_37_injective (j37Conj.injective h)

theorem ofCoord_I23_37_injective : Function.Injective (ofCoord basisI23_37) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_I23_37] at h0 h1 h2 h3
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e2, (Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem I12_37_le_R1 : I12_37 ≤ R1.toAddSubgroup := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![-2 * x 0 - x 1 + x 2 + x 3, x 1 + x 2 + x 3, x 1 - x 2, -x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_I12_37]
  ext <;> simp <;> ring

theorem I13_37_le_R1 : I13_37 ≤ R1.toAddSubgroup := by
  intro q hq
  have h1 : j37Conj q ∈ I12_37 := j37Conj_mem_I12_37_iff.mpr hq
  have h2 : j37Conj (j37Conj q) ∈ R1 := j37Conj_mem_R1 (I12_37_le_R1 h1)
  simpa [j37Conj_invol] using h2

theorem R1_mul_mem_I12_37 {r x : B37} (hr : r ∈ R1) (hx : x ∈ I12_37) : r * x ∈ I12_37 := by
  obtain ⟨u, rfl⟩ := hr
  obtain ⟨v, rfl⟩ := hx
  refine ⟨![
    u 0 * v 0 + u 1 * v 1 + u 1 * v 2 + 2 * u 1 * v 3 + u 2 * v 0 + 2 * u 2 * v 1 -
      3 * u 2 * v 2 - u 2 * v 3 + u 3 * v 0 - 5 * u 3 * v 3,
    u 0 * v 1 - u 1 * v 0 - u 1 * v 1 + u 1 * v 2 - u 1 * v 3 - u 2 * v 0 + u 2 * v 1 +
      u 2 * v 2 + 4 * u 2 * v 3 - u 3 * v 0 + 2 * u 3 * v 1 - 4 * u 3 * v 2 - u 3 * v 3,
    u 0 * v 2 - u 1 * v 0 - u 1 * v 1 + u 1 * v 2 + u 1 * v 3 + u 2 * v 0 + u 2 * v 1 +
      u 2 * v 2 + 3 * u 2 * v 3 - u 3 * v 0 + 3 * u 3 * v 1 - u 3 * v 2 + u 3 * v 3,
    u 0 * v 3 + u 1 * v 1 - u 1 * v 2 - u 2 * v 1 - u 2 * v 2 - u 2 * v 3 + 2 * u 3 * v 0], ?_⟩
  rw [ofCoord_R1, ofCoord_I12_37, ofCoord_I12_37]
  ext <;> simp <;> ring

theorem R1_mul_mem_I13_37 {r x : B37} (hr : r ∈ R1) (hx : x ∈ I13_37) : r * x ∈ I13_37 := by
  have h1 : j37Conj r * j37Conj x ∈ I12_37 :=
    R1_mul_mem_I12_37 (j37Conj_mem_R1 hr) (j37Conj_mem_I12_37_iff.mpr hx)
  rw [← map_mul] at h1
  exact j37Conj_mem_I12_37_iff.mp h1

theorem I12_37_mul_R2 {x r : B37} (hx : x ∈ I12_37) (hr : r ∈ R2) : x * r ∈ I12_37 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hr
  refine ⟨![
    u 0 * v 0 - u 1 * v 1 + u 1 * v 2 - 3 * u 1 * v 3 + 2 * u 2 * v 1 - 2 * u 2 * v 2 +
      u 2 * v 3 + 3 * u 3 * v 1 + 2 * u 3 * v 2 - u 3 * v 3,
    u 0 * v 1 + u 0 * v 2 + 2 * u 0 * v 3 + u 1 * v 0 + 2 * u 1 * v 1 + u 1 * v 3 -
      2 * u 2 * v 1 - 2 * u 2 * v 2 + u 2 * v 3 + u 3 * v 1 - 4 * u 3 * v 2 + 2 * u 3 * v 3,
    2 * u 0 * v 2 + 2 * u 1 * v 1 + u 1 * v 2 + u 2 * v 0 - u 2 * v 2 + 2 * u 2 * v 3 +
      2 * u 3 * v 1 - u 3 * v 2 + 4 * u 3 * v 3,
    -u 0 * v 1 - u 0 * v 2 - u 1 * v 1 + u 1 * v 2 - 2 * u 2 * v 3 + u 3 * v 0 + u 3 * v 2 -
      u 3 * v 3], ?_⟩
  rw [ofCoord_I12_37, ofCoord_R2, ofCoord_I12_37]
  ext <;> simp <;> ring

theorem I13_37_mul_R3 {x r : B37} (hx : x ∈ I13_37) (hr : r ∈ R3) : x * r ∈ I13_37 := by
  have h1 : j37Conj x * j37Conj r ∈ I12_37 :=
    I12_37_mul_R2 (j37Conj_mem_I12_37_iff.mpr hx) (j37Conj_mem_R2_iff.mpr hr)
  rw [← map_mul] at h1
  exact j37Conj_mem_I12_37_iff.mp h1

theorem I12_37_mul_I23_37 {x y : B37} (hx : x ∈ I12_37) (hy : y ∈ I23_37) : x * y ∈ I13_37 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨![
    -u 0 * v 0 - u 0 * v 2 + u 0 * v 3 + u 1 * v 0 - u 1 * v 1 - 2 * u 1 * v 2 + u 1 * v 3 +
      2 * u 2 * v 1 + u 2 * v 2 + u 2 * v 3 + u 3 * v 0 + u 3 * v 1 - u 3 * v 2 - 3 * u 3 * v 3,
    u 0 * v 0 - u 0 * v 2 - u 0 * v 3 + u 1 * v 0 + u 1 * v 1 + u 1 * v 2 + u 1 * v 3 -
      u 2 * v 0 + u 2 * v 2 - 4 * u 2 * v 3 + u 3 * v 0 - u 3 * v 1 + 2 * u 3 * v 2 -
      3 * u 3 * v 3,
    u 0 * v 1 - u 0 * v 3 + u 1 * v 1 + 3 * u 1 * v 3 + 2 * u 2 * v 2 - 2 * u 2 * v 3 +
      2 * u 3 * v 0 + u 3 * v 2 + u 3 * v 3,
    2 * u 0 * v 3 - u 1 * v 1 + u 2 * v 0 - u 2 * v 2 - u 3 * v 1 - 2 * u 3 * v 2], ?_⟩
  rw [ofCoord_I12_37, ofCoord_I23_37, ofCoord_I13_37, ofCoord_I12_37]
  ext <;> simp [j37Conj] <;> ring

private theorem bI12_37_identity (y : B37) :
    y = (1 / 2 : ℚ) • (star (basisI12_37 1) * (basisI12_37 1 * y)) -
        (1 / 2 : ℚ) • (star (basisI12_37 0) * (basisI12_37 0 * y)) := by
  ext <;> simp [basisI12_37] <;> ring

/-- **`R₂` is the exact right order of `I₁₂ ⊂ B₃₇`.** -/
theorem mul_mem_I12_37_iff_mem_R2 (y : B37) :
    (∀ a ∈ I12_37, a * y ∈ I12_37) ↔ y ∈ R2 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ I12_37_mul_R2 ha hy⟩
  obtain ⟨u, hu⟩ := h (basisI12_37 0) ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  obtain ⟨v, hv⟩ := h (basisI12_37 1) ⟨![0, 1, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  have hu' : (1 / 2 : ℚ) • (star (basisI12_37 0) * (basisI12_37 0 * y)) ∈ R2 := by
    rw [← hu, ofCoord_I12_37]
    refine ⟨![2 * u 0, -u 2 - 2 * u 3, u 2, u 1 + u 3], ?_⟩
    rw [ofCoord_R2]
    ext <;> simp [basisI12_37] <;> ring
  have hv' : (1 / 2 : ℚ) • (star (basisI12_37 1) * (basisI12_37 1 * y)) ∈ R2 := by
    rw [← hv, ofCoord_I12_37]
    refine ⟨![v 0 + 3 * v 1 - 2 * v 2 + v 3, v 2 - v 3, v 2 + 2 * v 3, -v 0 + v 3], ?_⟩
    rw [ofCoord_R2]
    ext <;> simp [basisI12_37] <;> ring
  rw [bI12_37_identity y]
  exact R2.sub_mem hv' hu'

/-- **`R₃` is the exact right order of `I₁₃ ⊂ B₃₇`.** -/
theorem mul_mem_I13_37_iff_mem_R3 (y : B37) :
    (∀ a ∈ I13_37, a * y ∈ I13_37) ↔ y ∈ R3 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ I13_37_mul_R3 ha hy⟩
  rw [← j37Conj_mem_R2_iff, ← mul_mem_I12_37_iff_mem_R2]
  intro a ha
  have hprod : j37Conj a * y ∈ I13_37 := h _ (j37Conj_mem_I13_37_iff.mpr ha)
  have hconj : j37Conj (j37Conj a * y) ∈ I12_37 := j37Conj_mem_I12_37_iff.mpr hprod
  simpa [map_mul, j37Conj_invol] using hconj

/-- **`I₂₃` is the exact transporter `I₁₂⁻¹ I₁₃ = {y ∈ B₃₇ | I₁₂ · y ⊆ I₁₃}`.** -/
theorem I12_37_mul_mem_I13_37_iff_mem_I23_37 (y : B37) :
    (∀ a ∈ I12_37, a * y ∈ I13_37) ↔ y ∈ I23_37 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ I12_37_mul_I23_37 ha hy⟩
  obtain ⟨u, hu⟩ := h (basisI12_37 0) ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  obtain ⟨v, hv⟩ := h (basisI12_37 1) ⟨![0, 1, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  have hu' : (1 / 2 : ℚ) • (star (basisI12_37 0) * (basisI12_37 0 * y)) ∈ I23_37 := by
    rw [← hu, ofCoord_I13_37, ofCoord_I12_37]
    refine ⟨![-u 0 + u 1 + u 3, 2 * u 2 + u 3, -u 0 - u 1, u 3], ?_⟩
    rw [ofCoord_I23_37]
    ext <;> simp [basisI12_37, j37Conj] <;> ring
  have hv' : (1 / 2 : ℚ) • (star (basisI12_37 1) * (basisI12_37 1 * y)) ∈ I23_37 := by
    rw [← hv, ofCoord_I13_37, ofCoord_I12_37]
    refine ⟨![v 0 + 2 * v 1 - v 2, -3 * v 3, -v 0 + v 1 + 2 * v 3, v 2 + v 3], ?_⟩
    rw [ofCoord_I23_37]
    ext <;> simp [basisI12_37, j37Conj] <;> ring
  rw [bI12_37_identity y]
  exact I23_37.sub_mem hv' hu'

/-- `I₂₃` is a left `R₂`-module (`R₂ · I₂₃ ⊆ I₂₃`). -/
theorem R2_mul_mem_I23_37 {r y : B37} (hr : r ∈ R2) (hy : y ∈ I23_37) : r * y ∈ I23_37 := by
  rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]
  intro a ha
  rw [← mul_assoc]
  exact I12_37_mul_I23_37 (I12_37_mul_R2 ha hr) hy

/-- `I₂₃` is a right `R₃`-module (`I₂₃ · R₃ ⊆ I₂₃`). -/
theorem I23_37_mul_R3 {y r : B37} (hy : y ∈ I23_37) (hr : r ∈ R3) : y * r ∈ I23_37 := by
  rw [← I12_37_mul_mem_I13_37_iff_mem_I23_37]
  intro a ha
  rw [← mul_assoc]
  exact I13_37_mul_R3 (I12_37_mul_I23_37 ha hy) hr

theorem star_mem_R1_37 {q : B37} (hq : q ∈ R1) : star q ∈ R1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 2 + x 3, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_R1]
  ext <;> simp <;> ring

theorem star_mem_R2_37 {q : B37} (hq : q ∈ R2) : star q ∈ R2 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 1 + x 3, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R2, ofCoord_R2]
  ext <;> simp <;> ring

theorem star_mem_R3_37 {q : B37} (hq : q ∈ R3) : star q ∈ R3 := by
  rw [← j37Conj_mem_R2_iff, j37Conj_star]
  exact star_mem_R2_37 (j37Conj_mem_R2_iff.mpr hq)

/-- The indexed family of maximal orders `(R₁, R₂, R₃)` of `B₃₇`. -/
def O37 : Fin 3 → Subring B37 := ![R1, R2, R3]

/-- The indexed bases `(basisR1, basisR2, basisR3)` of `(R₁, R₂, R₃)`. -/
def basisO37 : Fin 3 → Fin 4 → B37 := ![basisR1, basisR2, basisR3]

/-- Conjugate `(R₂, R₁)`-ideal `I₂₁ = star(I₁₂)` of reduced norm `2`. -/
def I21_37 : AddSubgroup B37 where
  carrier := star '' (I12_37 : Set B37)
  zero_mem' := ⟨0, I12_37.zero_mem, star_zero B37⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I12_37.add_mem hx hy, star_add x y⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, I12_37.neg_mem hx, star_neg x⟩

/-- Conjugate `(R₃, R₁)`-ideal `I₃₁ = star(I₁₃)` of reduced norm `2`. -/
def I31_37 : AddSubgroup B37 where
  carrier := star '' (I13_37 : Set B37)
  zero_mem' := ⟨0, I13_37.zero_mem, star_zero B37⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I13_37.add_mem hx hy, star_add x y⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, I13_37.neg_mem hx, star_neg x⟩

/-- Conjugate `(R₃, R₂)`-bimodule `I₃₂ = star(I₂₃)` of reduced norm `1`. -/
def I32_37 : AddSubgroup B37 where
  carrier := star '' (I23_37 : Set B37)
  zero_mem' := ⟨0, I23_37.zero_mem, star_zero B37⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I23_37.add_mem hx hy, star_add x y⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, I23_37.neg_mem hx, star_neg x⟩

/-- The full `3 × 3` matrix of genuine `(O₃₇ i, O₃₇ j)`-bimodules `Iᵢ⁻¹ Iⱼ` in `B₃₇`. -/
def bimod37 : Fin 3 → Fin 3 → AddSubgroup B37
  | 0, 0 => R1.toAddSubgroup
  | 0, 1 => I12_37
  | 0, 2 => I13_37
  | 1, 0 => I21_37
  | 1, 1 => R2.toAddSubgroup
  | 1, 2 => I23_37
  | 2, 0 => I31_37
  | 2, 1 => I32_37
  | 2, 2 => R3.toAddSubgroup

/-- The reduced norm `N(bimod37 i j) ∈ {1, 2}` of each representative bimodule. -/
def bimodNorm37 : Fin 3 → Fin 3 → ℕ
  | 0, 1 | 0, 2 | 1, 0 | 2, 0 => 2
  | _, _ => 1

/-- Every `bimod37 i j` is a genuine left `(O37 i)`-module and right `(O37 j)`-module. -/
theorem bimod37_mul_mem (i j : Fin 3) {r₁ x r₂ : B37}
    (hr₁ : r₁ ∈ O37 i) (hx : x ∈ bimod37 i j) (hr₂ : r₂ ∈ O37 j) :
    r₁ * x * r₂ ∈ bimod37 i j := by
  fin_cases i <;> fin_cases j <;> dsimp [O37, bimod37] at hr₁ hx hr₂ ⊢
  · exact R1.mul_mem (R1.mul_mem hr₁ hx) hr₂
  · exact I12_37_mul_R2 (R1_mul_mem_I12_37 hr₁ hx) hr₂
  · exact I13_37_mul_R3 (R1_mul_mem_I13_37 hr₁ hx) hr₂
  · obtain ⟨y, hy, rfl⟩ := (show x ∈ star '' (I12_37 : Set B37) from hx)
    refine ⟨star r₂ * y * star r₁,
      I12_37_mul_R2 (R1_mul_mem_I12_37 (star_mem_R1_37 hr₂) hy) (star_mem_R2_37 hr₁), ?_⟩
    simp [star_mul, mul_assoc]
  · exact R2.mul_mem (R2.mul_mem hr₁ hx) hr₂
  · exact I23_37_mul_R3 (R2_mul_mem_I23_37 hr₁ hx) hr₂
  · obtain ⟨y, hy, rfl⟩ := (show x ∈ star '' (I13_37 : Set B37) from hx)
    refine ⟨star r₂ * y * star r₁,
      I13_37_mul_R3 (R1_mul_mem_I13_37 (star_mem_R1_37 hr₂) hy) (star_mem_R3_37 hr₁), ?_⟩
    simp [star_mul, mul_assoc]
  · obtain ⟨y, hy, rfl⟩ := (show x ∈ star '' (I23_37 : Set B37) from hx)
    refine ⟨star r₂ * y * star r₁,
      I23_37_mul_R3 (R2_mul_mem_I23_37 (star_mem_R2_37 hr₂) hy) (star_mem_R3_37 hr₁), ?_⟩
    simp [star_mul, mul_assoc]
  · exact R3.mul_mem (R3.mul_mem hr₁ hx) hr₂

end Orders37

end TauTrack.GrossZagier
