module

public import TauTrack.GrossZagier.Embeddings
public import TauTrack.GrossZagier.Brandt11

/-!
# The two maximal orders of the quaternion algebra `(−1, −11)`

`B = (−1, −11)` over `ℚ`, Mathlib's `ℍ[ℚ, −1, 0, −11]`: `i² = −1`, `j² = −11`, `k = ij`, with
reduced norm `nrd q = t² + x² + 11y² + 11z²`. It is ramified exactly at 11 and at infinity. A
maximal order has two left ideal classes, with right orders `O₁ ∋ i` and `O₂ ∋ ω`, `ω³ = 1`.

* `basisO1 = (1, i, (1 + j)/2, (i + k)/2)` and
  `basisO2 = (1, (−2 − i + k)/4, (−1 − 2i + j)/2, (3i + 2j + k)/4)`.
* `O1`, `O2 : Subring B11`: **both lattices are rings** (`ofCoord_mul_O1`, `ofCoord_mul_O2`, by
  their structure constants).
* `two_mul_nrd_O1`, `two_mul_nrd_O2`: **`2·nrd` on `Oᵢ` is the quadratic form of `gram1`,
  `gram2`** (`GrossZagier/Brandt11`). Their determinant `11²` says that the reduced discriminant is
  11, so both orders are maximal (`[memory]`, Vignéras III.5); `gram1` has 4 vectors with
  `Q = 2` (the units `±1, ±i`) and `gram2` has 6 (`±1, ±ω, ±ω²`), so they are not conjugate.
* `two_mul_re_O1`, `two_mul_re_O2`: the reduced trace in coordinates, `2x₀ + x₂` and
  `2x₀ − x₁ − x₂`, the first rows of `gram1` and `gram2`.

The `D`-embeddings into `Oᵢ` are `embSet basisO1 D`, `embSet basisO2 D` (`GrossZagier/Embeddings`),
counted in `GrossPoints11`. The orders are found by `[script]` (`g0/orders11.py`: the order
`ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` and the right order of a left ideal of norm 2; `g0/mulgen11.py`
for the structure constants). Maximal orders of `B_{p,∞}` are Ibukiyama's and Pizer's
(`[memory]`). No novelty is claimed.

S79 stage G0 (`docs/S79-HEEGNER-PLAN.md`, `GrossZagier/Sheet`).
-/

@[expose] public section

open Quaternion

namespace TauTrack.GrossZagier

open TauTrack.S52

/-- The quaternion algebra `(−1, −11)` over `ℚ`. -/
abbrev B11 := ℍ[ℚ, -1, 0, -11]

/-! ## The order `O₁` -/

/-- The basis `1, i, (1 + j)/2, (i + k)/2` of `O₁`. -/
def basisO1 : Fin 4 → B11 :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1 / 2, 0, 1 / 2, 0⟩, ⟨0, 1 / 2, 0, 1 / 2⟩]

theorem ofCoord_O1 (x : Fin 4 → ℤ) :
    ofCoord basisO1 x = ⟨x 0 + x 2 / 2, x 1 + x 3 / 2, x 2 / 2, x 3 / 2⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisO1] <;> ring

/-- The structure constants of `O₁`. -/
def mulO1 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - 3 * x 2 * y 2 - x 3 * y 1 - 3 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 + x 2 * y 1 + 3 * x 2 * y 3 - 3 * x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 2 * y 2 + x 3 * y 1,
    x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 + x 3 * y 2]

theorem ofCoord_mul_O1 (x y : Fin 4 → ℤ) :
    ofCoord basisO1 x * ofCoord basisO1 y = ofCoord basisO1 (mulO1 x y) := by
  rw [ofCoord_O1, ofCoord_O1, ofCoord_O1]
  ext <;> simp [mulO1] <;> ring

theorem ofCoord_one_O1 : ofCoord basisO1 ![1, 0, 0, 0] = 1 := by
  rw [ofCoord_O1]
  ext <;> simp

/-- **`O₁` is a subring of `(−1, −11)`.** -/
def O1 : Subring B11 where
  carrier := Set.range (ofCoord basisO1)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulO1 x y, (ofCoord_mul_O1 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], ofCoord_one_O1⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, ofCoord_neg _ x⟩

/-- **`2·nrd` on `O₁` is the quadratic form of `gram1`.** -/
theorem two_mul_nrd_O1 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisO1 x) = qf gram1.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_O1]
  simp [nrd, qf, gram1]
  ring

/-- The reduced trace on `O₁`: `tr = 2·re = 2x₀ + x₂`. -/
theorem two_mul_re_O1 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisO1 x).re = ((2 * x 0 + x 2 : ℤ) : ℚ) := by
  rw [ofCoord_O1]
  push_cast
  ring

/-! ## The order `O₂` -/

/-- The basis `1, (−2 − i + k)/4, (−1 − 2i + j)/2, (3i + 2j + k)/4` of `O₂`. -/
def basisO2 : Fin 4 → B11 :=
  ![⟨1, 0, 0, 0⟩, ⟨-1 / 2, -1 / 4, 0, 1 / 4⟩, ⟨-1 / 2, -1, 1 / 2, 0⟩, ⟨0, 3 / 4, 1 / 2, 1 / 4⟩]

theorem ofCoord_O2 (x : Fin 4 → ℤ) :
    ofCoord basisO2 x = ⟨x 0 - x 1 / 2 - x 2 / 2, -(x 1 / 4) - x 2 + 3 * x 3 / 4,
      x 2 / 2 + x 3 / 2, x 1 / 4 + x 3 / 4⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisO2] <;> ring

/-- The structure constants of `O₂`. -/
def mulO2 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - x 2 * y 1 - 4 * x 2 * y 2 - 4 * x 2 * y 3 - x 3 * y 1 -
      4 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 1 - x 2 * y 1 - 4 * x 2 * y 3 + 4 * x 3 * y 2,
    x 0 * y 2 + x 1 * y 3 + x 2 * y 0 - x 2 * y 1 - x 2 * y 2 - x 3 * y 1,
    x 0 * y 3 - x 1 * y 2 - x 1 * y 3 + x 2 * y 1 + x 3 * y 0 - x 3 * y 2]

theorem ofCoord_mul_O2 (x y : Fin 4 → ℤ) :
    ofCoord basisO2 x * ofCoord basisO2 y = ofCoord basisO2 (mulO2 x y) := by
  rw [ofCoord_O2, ofCoord_O2, ofCoord_O2]
  ext <;> simp [mulO2] <;> ring

theorem ofCoord_one_O2 : ofCoord basisO2 ![1, 0, 0, 0] = 1 := by
  rw [ofCoord_O2]
  ext <;> simp

/-- **`O₂` is a subring of `(−1, −11)`.** -/
def O2 : Subring B11 where
  carrier := Set.range (ofCoord basisO2)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulO2 x y, (ofCoord_mul_O2 x y).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], ofCoord_one_O2⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add _ x y⟩
  zero_mem' := ⟨0, ofCoord_zero _⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, ofCoord_neg _ x⟩

/-- **`2·nrd` on `O₂` is the quadratic form of `gram2`.** -/
theorem two_mul_nrd_O2 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisO2 x) = qf gram2.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_O2]
  simp [nrd, qf, gram2]
  ring

/-- The reduced trace on `O₂`: `tr = 2x₀ − x₁ − x₂`. -/
theorem two_mul_re_O2 (x : Fin 4 → ℤ) :
    2 * (ofCoord basisO2 x).re = ((2 * x 0 - x 1 - x 2 : ℤ) : ℚ) := by
  rw [ofCoord_O2]
  push_cast
  ring

/-- **`ω = (−2 − i + k)/4 ∈ O₂` is a primitive cube root of unity**: `ω² + ω + 1 = 0` (trace
`−1`, norm `1`). -/
theorem cube_root_of_unity_O2 :
    ofCoord basisO2 ![0, 1, 0, 0] * ofCoord basisO2 ![0, 1, 0, 0] +
      ofCoord basisO2 ![0, 1, 0, 0] + 1 = 0 := by
  rw [ofCoord_O2]
  ext <;> simp <;> norm_num

/-! ## Canonical Connecting `(O₁, O₂)`-Ideal `I₁₂` & Coordinate Injectivity -/

namespace Orders11

theorem ofCoord_O1_injective : Function.Injective (ofCoord basisO1) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_O1] at h0 h1 h2 h3
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

theorem ofCoord_O2_injective : Function.Injective (ofCoord basisO2) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_O2] at h0 h1 h2 h3
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by linarith [(Int.cast_inj (α := ℚ)).mpr e3]
    exact_mod_cast this
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

/-- `ℤ`-basis of the connecting left-`O₁`, right-`O₂` ideal `I₁₂ ⊆ O₁` of reduced norm `2` in `B₁₁`. -/
def basisI12_11 : Fin 4 → B11 :=
  ![⟨2, 0, 0, 0⟩, ⟨1 / 2, 1, -1 / 2, 0⟩, ⟨1, 1 / 2, 0, -1 / 2⟩, ⟨0, 2, 0, 0⟩]

theorem ofCoord_I12_11 (x : Fin 4 → ℤ) :
    ofCoord basisI12_11 x =
      ⟨2 * x 0 + x 1 / 2 + x 2, x 1 + x 2 / 2 + 2 * x 3, -(x 1 / 2), -(x 2 / 2)⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI12_11] <;> ring

theorem ofCoord_I12_11_injective : Function.Injective (ofCoord basisI12_11) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_I12_11] at h0 h1 h2 h3
  have e1 : x 1 = y 1 := by exact_mod_cast (by linarith : (x 1 : ℚ) = y 1)
  have e2 : x 2 = y 2 := by exact_mod_cast (by linarith : (x 2 : ℚ) = y 2)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  have e3 : x 3 = y 3 := by
    have : (x 3 : ℚ) = y 3 := by
      linarith [(Int.cast_inj (α := ℚ)).mpr e1, (Int.cast_inj (α := ℚ)).mpr e2]
    exact_mod_cast this
  funext i; fin_cases i <;> assumption

/-- **The connecting `(O₁, O₂)`-ideal `I₁₂ ⊆ O₁` of reduced norm `2` in `B₁₁`.** -/
def I12_11 : AddSubgroup B11 where
  carrier := Set.range (ofCoord basisI12_11)
  zero_mem' := ⟨0, ofCoord_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add _ x y⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg _ x⟩

theorem I12_11_le_O1 : I12_11 ≤ O1.toAddSubgroup := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![2 * x 0 + x 1 + x 2, x 1 + x 2 + 2 * x 3, -x 1, -x 2], ?_⟩
  rw [ofCoord_O1, ofCoord_I12_11]
  ext <;> simp <;> ring

theorem O1_mul_mem_I12_11 {r x : B11} (hr : r ∈ O1) (hx : x ∈ I12_11) : r * x ∈ I12_11 := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hx
  refine ⟨![
    a 0 * b 0 - a 1 * b 1 - a 1 * b 3 + a 2 * b 0 + a 2 * b 1 - a 2 * b 3 + a 3 * b 0 +
      2 * a 3 * b 2,
    a 0 * b 1 - a 1 * b 2 - 2 * a 2 * b 0 - a 2 * b 2 - a 3 * b 1 - a 3 * b 2 - 2 * a 3 * b 3,
    a 0 * b 2 + a 1 * b 1 + a 2 * b 1 + a 2 * b 2 + 2 * a 2 * b 3 - 2 * a 3 * b 0 - a 3 * b 2,
    a 0 * b 3 + a 1 * b 0 + a 1 * b 2 + a 2 * b 0 - a 2 * b 2 + a 3 * b 0 + 2 * a 3 * b 1 +
      a 3 * b 2 + a 3 * b 3], ?_⟩
  rw [ofCoord_O1, ofCoord_I12_11, ofCoord_I12_11]
  ext <;> simp <;> ring

theorem I12_11_mul_mem_O2 {x r : B11} (hx : x ∈ I12_11) (hr : r ∈ O2) : x * r ∈ I12_11 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hr
  refine ⟨![
    a 0 * b 0 + a 0 * b 3 + 2 * a 1 * b 2 + 2 * a 1 * b 3 + a 2 * b 1 + a 2 * b 2 + a 2 * b 3 +
      2 * a 3 * b 2,
    -2 * a 0 * b 2 - 2 * a 0 * b 3 + a 1 * b 0 - a 1 * b 2 - 2 * a 2 * b 2 + a 3 * b 1 +
      a 3 * b 3,
    -a 0 * b 1 - a 0 * b 3 - 2 * a 1 * b 3 + a 2 * b 0 - a 2 * b 1 - a 2 * b 2 - a 2 * b 3 -
      2 * a 3 * b 2 - 2 * a 3 * b 3,
    2 * a 0 * b 3 - a 1 * b 1 + 2 * a 2 * b 2 + 2 * a 2 * b 3 + a 3 * b 0 - a 3 * b 1], ?_⟩
  rw [ofCoord_I12_11, ofCoord_O2, ofCoord_I12_11]
  ext <;> simp <;> ring

private theorem bI12_11_identity_right (y : B11) :
    y = (1 / 2 : ℚ) • (star (ofCoord basisI12_11 ![1, -1, 0, 0]) *
          (ofCoord basisI12_11 ![1, -1, 0, 0] * y)) -
        (1 / 2 : ℚ) • (star (basisI12_11 0) * (basisI12_11 0 * y)) := by
  rw [ofCoord_I12_11]
  ext <;> simp [basisI12_11] <;> ring

private theorem bI12_11_identity_left (y : B11) :
    y = (1 / 2 : ℚ) • ((y * ofCoord basisI12_11 ![1, -1, 0, 0]) *
          star (ofCoord basisI12_11 ![1, -1, 0, 0])) -
        (1 / 2 : ℚ) • ((y * basisI12_11 0) * star (basisI12_11 0)) := by
  rw [ofCoord_I12_11]
  ext <;> simp [basisI12_11] <;> ring

/-- **`O₂` is the exact right order of `I₁₂ ⊂ B₁₁`.** -/
theorem mul_mem_I12_11_iff_mem_O2 (y : B11) :
    (∀ a ∈ I12_11, a * y ∈ I12_11) ↔ y ∈ O2 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ I12_11_mul_mem_O2 ha hy⟩
  have h0 : basisI12_11 0 * y ∈ I12_11 :=
    h _ ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  have h1 : ofCoord basisI12_11 ![1, -1, 0, 0] * y ∈ I12_11 := h _ ⟨![1, -1, 0, 0], rfl⟩
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  have hu' : (1 / 2 : ℚ) • (star (basisI12_11 0) * (basisI12_11 0 * y)) ∈ O2 := by
    rw [← hu, ofCoord_I12_11]
    refine ⟨![2 * u 0 - u 3, -2 * u 2 - u 3, -u 1 - u 3, u 3], ?_⟩
    rw [ofCoord_O2]
    ext <;> simp [basisI12_11] <;> ring
  have hv' : (1 / 2 : ℚ) •
      (star (ofCoord basisI12_11 ![1, -1, 0, 0]) * (ofCoord basisI12_11 ![1, -1, 0, 0] * y)) ∈
      O2 := by
    rw [← hv, ofCoord_I12_11, ofCoord_I12_11]
    refine ⟨![v 0 - 2 * v 1 - v 2 - v 3, -2 * v 2 + v 3, -v 0 - v 1 - v 2 - v 3, v 2 + v 3], ?_⟩
    rw [ofCoord_O2]
    ext <;> simp <;> ring
  rw [bI12_11_identity_right y]
  exact O2.sub_mem hv' hu'

/-- **`O₁` is the exact left order of `I₁₂ ⊂ B₁₁`.** -/
theorem left_mul_mem_I12_11_iff_mem_O1 (y : B11) :
    (∀ a ∈ I12_11, y * a ∈ I12_11) ↔ y ∈ O1 := by
  refine ⟨fun h ↦ ?_, fun hy a ha ↦ O1_mul_mem_I12_11 hy ha⟩
  have h0 : y * basisI12_11 0 ∈ I12_11 :=
    h _ ⟨![1, 0, 0, 0], by simp [ofCoord, Fin.sum_univ_four]⟩
  have h1 : y * ofCoord basisI12_11 ![1, -1, 0, 0] ∈ I12_11 := h _ ⟨![1, -1, 0, 0], rfl⟩
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := h1
  have hu' : (1 / 2 : ℚ) • ((y * basisI12_11 0) * star (basisI12_11 0)) ∈ O1 := by
    rw [← hu, ofCoord_I12_11]
    refine ⟨![2 * u 0 + u 1 + u 2, u 1 + u 2 + 2 * u 3, -u 1, -u 2], ?_⟩
    rw [ofCoord_O1]
    ext <;> simp [basisI12_11] <;> ring
  have hv' : (1 / 2 : ℚ) •
      ((y * ofCoord basisI12_11 ![1, -1, 0, 0]) * star (ofCoord basisI12_11 ![1, -1, 0, 0])) ∈
      O1 := by
    rw [← hv, ofCoord_I12_11, ofCoord_I12_11]
    refine ⟨![2 * v 0 - v 1 + v 2 - v 3, v 0 + v 1 + 2 * v 3, -v 0 - v 1 - v 2, -v 2 - v 3], ?_⟩
    rw [ofCoord_O1]
    ext <;> simp <;> ring
  rw [bI12_11_identity_left y]
  exact O1.sub_mem hv' hu'

/-- **`nrd` on `I₁₂ ⊂ B₁₁` is the quadratic form of `gram12`.** -/
theorem nrd_I12_11 (x : Fin 4 → ℤ) :
    nrd (ofCoord basisI12_11 x) = qf gram12.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I12_11]
  simp [nrd, qf, gram12]
  ring

theorem star_mem_O1 {q : B11} (hq : q ∈ O1) : star q ∈ O1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 + x 2, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_O1, ofCoord_O1]
  ext <;> simp <;> ring

theorem star_mem_O2 {q : B11} (hq : q ∈ O2) : star q ∈ O2 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1 - x 2, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_O2, ofCoord_O2]
  ext <;> simp <;> ring

end Orders11

end TauTrack.GrossZagier
