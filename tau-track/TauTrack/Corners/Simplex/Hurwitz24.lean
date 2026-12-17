/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauCeti.NumberTheory.Quaternion.Order.Hurwitz
import TauCeti.NumberTheory.Quaternion.Order.Units
import Mathlib.InformationTheory.Hamming

/-!
# The units of the Hurwitz order are the vertices of the 24-cell

At `p = 2` the definite quaternion algebra has one class of maximal orders, the Hurwitz order
`O_H = TauCeti.QuaternionAlgebra.hurwitzOrder ⊂ ℍ[ℚ,-1,-1]`, and its units are the elements of
reduced norm `1`. In the coordinates `(a, b, c, d)` of `a + b i + c j + d k` these are the `24`
points `±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2`: the vertices of the regular 24-cell `{3, 4, 3}`.

* `hurwitzUnits`: the units `x ∈ O_H`, `nrd x = 1`; `mem_hurwitzUnits_iff`: they are the points
  `half t = t/2` for the `t ∈ unitsZ`, the integer vectors of one parity with `|t|² = 4`.
* `ncard_hurwitzUnits`: **there are 24 of them**; `natCard_normOne_hurwitzOrder`: the norm-one
  group `normOne hurwitzOrder` of TauCeti has `24` elements.
* `ncard_neighbours`: **every unit has exactly 8 units at distance 1** (`nrd (u − v) = 1`).
* `neighbours_one`, `normForm_cubeVertex_sub`: **the vertex figure is a cube**: the neighbours of
  `1` are the 8 points `(1 ± i ± j ± k)/2` (`cubeVertex s`, `s ∈ {±1}³`), and
  `nrd (cubeVertex s − cubeVertex s')` is the Hamming distance of the sign vectors: the squared
  distances of the vertices of a cube of edge 1.

The units also form the binary tetrahedral group (`Corners.Integers.hurwitzUnitsEquivSL3`, in the
corpus's coordinates of the Hurwitz order); this file reads the same 24 points as a polytope.

Classical links (recalled): A. Hurwitz (1896); H. S. M. Coxeter, *Regular Polytopes* (1948), §8.2 (the
24-cell and its octahedral cells); J. H. Conway and D. A. Smith, *On Quaternions and Octonions*
(2003), ch. 3; J. Voight, *Quaternion Algebras* (2021), §11.2. No novelty is claimed.
-/

open QuaternionAlgebra

open scoped Quaternion

namespace TauTrack.Corners.Simplex.Hurwitz

open TauCeti.QuaternionAlgebra TauCeti.IntegralOrder

/-- The quaternion `t/2`, `t ∈ ℤ⁴`. -/
def half (t : ℤ × ℤ × ℤ × ℤ) : ℍ[ℚ,-1,-1] :=
  ⟨(t.1 : ℚ) / 2, (t.2.1 : ℚ) / 2, (t.2.2.1 : ℚ) / 2, (t.2.2.2 : ℚ) / 2⟩

theorem half_injective : Function.Injective half := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [half, QuaternionAlgebra.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : a = a' := by exact_mod_cast (div_left_inj₀ (two_ne_zero (α := ℚ))).mp h1
  have e2 : b = b' := by exact_mod_cast (div_left_inj₀ (two_ne_zero (α := ℚ))).mp h2
  have e3 : c = c' := by exact_mod_cast (div_left_inj₀ (two_ne_zero (α := ℚ))).mp h3
  have e4 : d = d' := by exact_mod_cast (div_left_inj₀ (two_ne_zero (α := ℚ))).mp h4
  rw [e1, e2, e3, e4]

/-- `|t|² = a² + b² + c² + d²`. -/
def sq4 (t : ℤ × ℤ × ℤ × ℤ) : ℤ := t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2

/-- The coordinates of `t` have one parity. -/
def OneParity (t : ℤ × ℤ × ℤ × ℤ) : Prop :=
  (t.2.1 - t.1) % 2 = 0 ∧ (t.2.2.1 - t.1) % 2 = 0 ∧ (t.2.2.2 - t.1) % 2 = 0

instance (t : ℤ × ℤ × ℤ × ℤ) : Decidable (OneParity t) := by
  unfold OneParity
  infer_instance

/-- The box `[-2, 2]⁴`. -/
def box2 : Finset (ℤ × ℤ × ℤ × ℤ) :=
  Finset.Icc (-2) 2 ×ˢ Finset.Icc (-2) 2 ×ˢ Finset.Icc (-2) 2 ×ˢ Finset.Icc (-2) 2

/-- **The doubled coordinates of the units**: one parity and `|t|² = 4`. -/
def unitsZ : Finset (ℤ × ℤ × ℤ × ℤ) := box2.filter fun t ↦ OneParity t ∧ sq4 t = 4

theorem card_unitsZ : unitsZ.card = 24 := by decide

/-- The reduced norm of `t/2` is `|t|²/4`. -/
theorem normForm_half (t : ℤ × ℤ × ℤ × ℤ) :
    normForm (-1 : ℚ) 0 (-1) (half t) = (sq4 t : ℚ) / 4 := by
  rw [normForm_apply_coordinates]
  simp only [half, sq4]
  push_cast
  ring

theorem half_sub (t s : ℤ × ℤ × ℤ × ℤ) :
    half t - half s = half (t.1 - s.1, t.2.1 - s.2.1, t.2.2.1 - s.2.2.1, t.2.2.2 - s.2.2.2) := by
  ext <;> simp [half] <;> ring

/-- **The units of the Hurwitz order**: `x ∈ O_H` with `nrd x = 1`. -/
def hurwitzUnits : Set ℍ[ℚ,-1,-1] := {x | x ∈ hurwitzOrder ∧ normForm (-1 : ℚ) 0 (-1) x = 1}

theorem abs_le_two_of_sq4 {t : ℤ × ℤ × ℤ × ℤ} (h : sq4 t = 4) :
    t ∈ box2 := by
  simp only [sq4] at h
  simp only [box2, Finset.mem_product, Finset.mem_Icc]
  have h1 := sq_nonneg t.1
  have h2 := sq_nonneg t.2.1
  have h3 := sq_nonneg t.2.2.1
  have h4 := sq_nonneg t.2.2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- **The units are the points `t/2`, `t ∈ unitsZ`.** -/
theorem mem_hurwitzUnits_iff {x : ℍ[ℚ,-1,-1]} :
    x ∈ hurwitzUnits ↔ ∃ t ∈ unitsZ, half t = x := by
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨a, b, c, d, rfl⟩ := mem_hurwitzOrder_iff_exists.mp hx
    set t : ℤ × ℤ × ℤ × ℤ := (a, a + 2 * b, a + 2 * c, a + 2 * d) with ht
    have hxt : (⟨(a : ℚ) / 2, a / 2 + b, a / 2 + c, a / 2 + d⟩ : ℍ[ℚ,-1,-1]) = half t := by
      ext <;> simp [half, ht] <;> ring
    rw [hxt, normForm_half] at hn
    have h4 : sq4 t = 4 := by
      have : (sq4 t : ℚ) = 4 := by linarith
      exact_mod_cast this
    refine ⟨t, ?_, hxt.symm⟩
    rw [unitsZ, Finset.mem_filter]
    refine ⟨abs_le_two_of_sq4 h4, ?_, h4⟩
    simp only [OneParity, ht]
    omega
  · rintro ⟨t, ht, rfl⟩
    rw [unitsZ, Finset.mem_filter] at ht
    obtain ⟨-, ⟨p1, p2, p3⟩, h4⟩ := ht
    refine ⟨?_, ?_⟩
    · obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero p1
      obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero p2
      obtain ⟨k3, hk3⟩ := Int.dvd_of_emod_eq_zero p3
      refine mem_hurwitzOrder_iff_exists.mpr ⟨t.1, k1, k2, k3, ?_⟩
      have e1 : (t.2.1 : ℚ) = t.1 + 2 * k1 := by exact_mod_cast (by linarith : t.2.1 = t.1 + 2 * k1)
      have e2 : (t.2.2.1 : ℚ) = t.1 + 2 * k2 := by
        exact_mod_cast (by linarith : t.2.2.1 = t.1 + 2 * k2)
      have e3 : (t.2.2.2 : ℚ) = t.1 + 2 * k3 := by
        exact_mod_cast (by linarith : t.2.2.2 = t.1 + 2 * k3)
      ext <;> simp [half, e1, e2, e3] <;> ring
    · rw [normForm_half, h4]
      norm_num

theorem hurwitzUnits_eq_image : hurwitzUnits = half '' (unitsZ : Set (ℤ × ℤ × ℤ × ℤ)) := by
  ext x
  rw [mem_hurwitzUnits_iff]
  simp [Set.mem_image]

/-- **The Hurwitz order has 24 units.** -/
theorem ncard_hurwitzUnits : hurwitzUnits.ncard = 24 := by
  rw [hurwitzUnits_eq_image, Set.ncard_image_of_injective _ half_injective, Set.ncard_coe_finset,
    card_unitsZ]

/-- The squared distance `|t − s|²` in doubled coordinates. -/
def dist4 (t s : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  sq4 (t.1 - s.1, t.2.1 - s.2.1, t.2.2.1 - s.2.2.1, t.2.2.2 - s.2.2.2)

theorem normForm_half_sub (t s : ℤ × ℤ × ℤ × ℤ) :
    normForm (-1 : ℚ) 0 (-1) (half t - half s) = (dist4 t s : ℚ) / 4 := by
  rw [half_sub, normForm_half, dist4]

/-- Every unit has 8 units at distance 1, in doubled coordinates. -/
theorem card_neighboursZ : ∀ t ∈ unitsZ, (unitsZ.filter fun s ↦ dist4 t s = 4).card = 8 := by
  decide

/-- **Every unit of the Hurwitz order has exactly 8 units at distance 1**: `nrd (u − v) = 1`. -/
theorem ncard_neighbours {u : ℍ[ℚ,-1,-1]} (hu : u ∈ hurwitzUnits) :
    {v | v ∈ hurwitzUnits ∧ normForm (-1 : ℚ) 0 (-1) (u - v) = 1}.ncard = 8 := by
  obtain ⟨t, ht, rfl⟩ := mem_hurwitzUnits_iff.mp hu
  have hset : {v | v ∈ hurwitzUnits ∧ normForm (-1 : ℚ) 0 (-1) (half t - v) = 1} =
      half '' ((unitsZ.filter fun s ↦ dist4 t s = 4 : Finset _) : Set (ℤ × ℤ × ℤ × ℤ)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter]
    constructor
    · rintro ⟨hv, hn⟩
      obtain ⟨s, hs, rfl⟩ := mem_hurwitzUnits_iff.mp hv
      refine ⟨s, ⟨hs, ?_⟩, rfl⟩
      rw [normForm_half_sub] at hn
      have : (dist4 t s : ℚ) = 4 := by linarith
      exact_mod_cast this
    · rintro ⟨s, ⟨hs, hd⟩, rfl⟩
      refine ⟨mem_hurwitzUnits_iff.mpr ⟨s, hs, rfl⟩, ?_⟩
      rw [normForm_half_sub, hd]
      norm_num
  rw [hset, Set.ncard_image_of_injective _ half_injective, Set.ncard_coe_finset,
    card_neighboursZ t ht]

/-! ### The vertex figure is a cube -/

/-- `±1` from a sign bit. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The vertex `(1 + s₀ i + s₁ j + s₂ k)/2` of the cube around `1`. -/
def cubeVertex (s : Fin 3 → Bool) : ℍ[ℚ,-1,-1] := half (1, sgn (s 0), sgn (s 1), sgn (s 2))

/-- **The neighbours of `1` are the 8 vertices `(1 ± i ± j ± k)/2`.** -/
theorem neighbours_one :
    {v | v ∈ hurwitzUnits ∧ normForm (-1 : ℚ) 0 (-1) (1 - v) = 1} = Set.range cubeVertex := by
  have h1 : (1 : ℍ[ℚ,-1,-1]) = half (2, 0, 0, 0) := by ext <;> simp [half]
  have hZ : (unitsZ.filter fun s ↦ dist4 (2, 0, 0, 0) s = 4) =
      Finset.univ.image fun s : Fin 3 → Bool ↦ ((1 : ℤ), sgn (s 0), sgn (s 1), sgn (s 2)) := by
    decide
  ext v
  rw [h1]
  simp only [Set.mem_ofPred_eq, Set.mem_range, cubeVertex]
  constructor
  · rintro ⟨hv, hn⟩
    obtain ⟨s, hs, rfl⟩ := mem_hurwitzUnits_iff.mp hv
    rw [normForm_half_sub] at hn
    have hd : dist4 (2, 0, 0, 0) s = 4 := by
      have : (dist4 (2, 0, 0, 0) s : ℚ) = 4 := by linarith
      exact_mod_cast this
    have hmem : s ∈ unitsZ.filter fun s ↦ dist4 (2, 0, 0, 0) s = 4 :=
      Finset.mem_filter.mpr ⟨hs, hd⟩
    rw [hZ, Finset.mem_image] at hmem
    obtain ⟨b, -, hb⟩ := hmem
    exact ⟨b, by rw [hb]⟩
  · rintro ⟨b, rfl⟩
    have hmem : ((1 : ℤ), sgn (b 0), sgn (b 1), sgn (b 2)) ∈
        unitsZ.filter fun s ↦ dist4 (2, 0, 0, 0) s = 4 := by
      rw [hZ, Finset.mem_image]
      exact ⟨b, Finset.mem_univ _, rfl⟩
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hmem
    refine ⟨mem_hurwitzUnits_iff.mpr ⟨_, hs, rfl⟩, ?_⟩
    rw [normForm_half_sub, hd]
    norm_num

theorem dist4_cube (s s' : Fin 3 → Bool) :
    dist4 (1, sgn (s 0), sgn (s 1), sgn (s 2)) (1, sgn (s' 0), sgn (s' 1), sgn (s' 2)) =
      4 * hammingDist s s' := by
  revert s s'
  decide

/-- **The vertex figure of the 24-cell is a cube**: `nrd` of the difference of two neighbours of
`1` is the Hamming distance of their sign vectors. -/
theorem normForm_cubeVertex_sub (s s' : Fin 3 → Bool) :
    normForm (-1 : ℚ) 0 (-1) (cubeVertex s - cubeVertex s') = hammingDist s s' := by
  rw [cubeVertex, cubeVertex, normForm_half_sub, dist4_cube]
  push_cast
  ring

/-! ### The norm-one group of TauCeti -/

theorem isUnit_of_mem_hurwitzUnits {x : ℍ[ℚ,-1,-1]} (hx : x ∈ hurwitzUnits) : IsUnit x := by
  have h1 : x * star x = 1 := by rw [self_mul_star, hx.2]; simp
  have h2 : star x * x = 1 := by rw [star_mul_self, hx.2]; simp
  exact ⟨⟨x, star x, h1, h2⟩, rfl⟩

/-- **The norm-one group of the Hurwitz order has 24 elements.** -/
theorem natCard_normOne_hurwitzOrder : Nat.card (normOne (hurwitzOrder : Subalgebra ℤ ℍ[ℚ,-1,-1])) = 24 := by
  have himg : (Units.val '' (normOne (hurwitzOrder : Subalgebra ℤ ℍ[ℚ,-1,-1]) : Set ℍ[ℚ,-1,-1]ˣ)) =
      hurwitzUnits := by
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact isOrder_hurwitzOrder.mem_normOne_iff.mp hγ
    · intro hx
      obtain ⟨γ, rfl⟩ := isUnit_of_mem_hurwitzUnits hx
      exact ⟨γ, isOrder_hurwitzOrder.mem_normOne_iff.mpr hx, rfl⟩
  rw [← ncard_hurwitzUnits, ← himg, Set.ncard_image_of_injective _ Units.val_injective]
  exact Nat.card_coe_set_eq (normOne (hurwitzOrder : Subalgebra ℤ ℍ[ℚ,-1,-1]) : Set ℍ[ℚ,-1,-1]ˣ)

end TauTrack.Corners.Simplex.Hurwitz
