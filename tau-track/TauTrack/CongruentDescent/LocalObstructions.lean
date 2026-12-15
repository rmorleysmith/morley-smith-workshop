/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.IsogenyBSD.TwoIsogenyDescent
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Local obstructions for the quartics `N² = A M⁴ + C e⁴`

The homogeneous spaces of a 2-isogeny descent on `y² = x(x² + b)` are the quartics
`N² = d M⁴ + (b/d) e⁴`. This module gives the local criteria used to show that such a quartic has no
nontrivial point in a completion of `ℚ`, all stated over Mathlib's `ℚ_[p]`, together with the
transport from the completions `v.Completion` of `TauCeti.GlobalNumberFields.Place ℚ` used by the
Selmer conditions (`quartic_padic_of_place`, through Mathlib's `padicEquiv`).

* `exists_primitive_of_quartic`: a nontrivial `ℚ_p`-solution rescales to a `ℤ_p`-solution with
  `M` or `e` a unit.
* `not_exists_quartic_padic_of_not_isSquare` (**unit criterion**): `A` and `C/p²` both
  non-squares modulo `p`, `p² ∣ C`.
* `not_exists_quartic_padic_of_dvd` (**ramified criterion**): `A = pA₀`, `C = pC₀` and
  `A₀x⁴ + C₀y⁴ = 0` has only the trivial solution modulo `p`; then `N²` would have odd valuation.
* `not_exists_quartic_padic_two_of_mod32` (**2-adic criterion**): no solution modulo `32` with
  `M` or `e` odd, read through the squares `{0, 1, 4, 9, 16, 17, 25}` and fourth powers
  `{0, 1, 16, 17}` modulo `32`.
* `not_forall_quartic_of_padic`, `not_forall_quartic_of_real`: a local obstruction at one place
  refutes local solubility at every place.

These are the standard local computations of a 2-descent (Silverman, *The Arithmetic of Elliptic
Curves*, X.4, Example 4.10, recalled).
-/

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields TauTrack.Szpiro.Places TauTrack.IsogenyBSD
open Rat.HeightOneSpectrum

namespace TauTrack.CongruentDescent

/-! ### `ℤ_[p]` modulo `p` -/

section PadicInt

variable {p : ℕ} [Fact p.Prime]

theorem toZMod_eq_zero_iff_dvd (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ (p : ℤ_[p]) ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem isUnit_iff_toZMod_ne_zero (z : ℤ_[p]) : IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [ne_eq, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]

theorem natCast_ne_zero_padicInt : (p : ℤ_[p]) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

/-- **Primitive solutions**: a nontrivial `ℚ_p`-solution of `N² = A M⁴ + C e⁴` rescales to a
`ℤ_p`-solution with `M` or `e` a unit. -/
theorem exists_primitive_of_quartic {A C : ℤ} {M e N : ℚ_[p]} (hne : M ≠ 0 ∨ e ≠ 0)
    (h : N ^ 2 = (A : ℚ_[p]) * M ^ 4 + (C : ℚ_[p]) * e ^ 4) :
    ∃ M' e' N' : ℤ_[p], (IsUnit M' ∨ IsUnit e') ∧
      N' ^ 2 = (A : ℤ_[p]) * M' ^ 4 + (C : ℤ_[p]) * e' ^ 4 := by
  -- one-sided normalisation: divide by the coordinate of largest norm
  have key : ∀ {A C : ℤ} {M e N : ℚ_[p]}, M ≠ 0 → ‖e‖ ≤ ‖M‖ →
      N ^ 2 = (A : ℚ_[p]) * M ^ 4 + (C : ℚ_[p]) * e ^ 4 →
      ∃ e' N' : ℤ_[p], N' ^ 2 = (A : ℤ_[p]) + (C : ℤ_[p]) * e' ^ 4 := by
    intro A C M e N hM hle h
    have he' : ‖e / M‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ hle (norm_nonneg _)
    have hN' : (N / M ^ 2) ^ 2 = (A : ℚ_[p]) + (C : ℚ_[p]) * (e / M) ^ 4 := by
      field_simp
      linear_combination h
    have hN'norm : ‖N / M ^ 2‖ ≤ 1 := by
      have h2 : ‖(N / M ^ 2) ^ 2‖ ≤ 1 := by
        rw [hN']
        refine (Padic.nonarchimedean _ _).trans (max_le (Padic.norm_int_le_one A) ?_)
        rw [norm_mul, norm_pow]
        calc ‖(C : ℚ_[p])‖ * ‖e / M‖ ^ 4 ≤ 1 * 1 :=
              mul_le_mul (Padic.norm_int_le_one C) (pow_le_one₀ (norm_nonneg _) he')
                (by positivity) zero_le_one
          _ = 1 := one_mul 1
      rw [norm_pow] at h2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
    refine ⟨⟨e / M, he'⟩, ⟨N / M ^ 2, hN'norm⟩, ?_⟩
    apply Subtype.ext
    push_cast
    exact hN'
  rcases le_total ‖e‖ ‖M‖ with hle | hle
  · have hM : M ≠ 0 := by
      rintro rfl
      rw [norm_zero, norm_le_zero_iff] at hle
      exact hne.elim (· rfl) (· hle)
    obtain ⟨e', N', h'⟩ := key hM hle h
    exact ⟨1, e', N', Or.inl isUnit_one, by rw [h']; ring⟩
  · have he : e ≠ 0 := by
      rintro rfl
      rw [norm_zero, norm_le_zero_iff] at hle
      exact hne.elim (· hle) (· rfl)
    obtain ⟨M', N', h'⟩ := key (A := C) (C := A) he hle (by rw [h]; ring)
    exact ⟨M', 1, N', Or.inr isUnit_one, by rw [h']; ring⟩

/-- **The unit criterion**: if `A` and `C₀` are non-squares modulo `p` and `C = p² C₀`, then
`N² = A M⁴ + C e⁴` has no nontrivial solution in `ℚ_p`. -/
theorem not_exists_quartic_padic_of_not_isSquare {A C C₀ : ℤ} (hC : C = (p : ℤ) ^ 2 * C₀)
    (hA : ¬ IsSquare (A : ZMod p)) (hC₀ : ¬ IsSquare (C₀ : ZMod p)) :
    ¬ ∃ M e N : ℚ_[p], (M ≠ 0 ∨ e ≠ 0) ∧ N ^ 2 = (A : ℚ_[p]) * M ^ 4 + (C : ℚ_[p]) * e ^ 4 := by
  rintro ⟨M, e, N, hne, h⟩
  obtain ⟨M, e, N, hunit, h⟩ := exists_primitive_of_quartic hne h
  subst hC
  push_cast at h
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have h1 := congrArg PadicInt.toZMod h
  simp only [map_pow, map_add, map_mul, map_intCast, hp0] at h1
  by_cases hM : PadicInt.toZMod M = 0
  · obtain ⟨M₁, rfl⟩ := (toZMod_eq_zero_iff_dvd M).mp hM
    have heu : IsUnit e := hunit.resolve_left fun hu ↦
      (isUnit_iff_toZMod_ne_zero _).mp hu hM
    have hN0 : PadicInt.toZMod N = 0 := by
      simp only [map_mul, hp0, zero_mul, zero_pow (by norm_num : 4 ≠ 0), mul_zero, zero_add,
        zero_pow (by norm_num : 2 ≠ 0)] at h1
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    obtain ⟨N₁, rfl⟩ := (toZMod_eq_zero_iff_dvd N).mp hN0
    have hp : (p : ℤ_[p]) ^ 2 ≠ 0 := pow_ne_zero 2 natCast_ne_zero_padicInt
    have h2 : N₁ ^ 2 = (p : ℤ_[p]) ^ 2 * (A : ℤ_[p]) * M₁ ^ 4 + (C₀ : ℤ_[p]) * e ^ 4 := by
      apply mul_left_cancel₀ hp
      linear_combination h
    have h3 := congrArg PadicInt.toZMod h2
    simp only [map_pow, map_add, map_mul, map_intCast, hp0] at h3
    have he0 : PadicInt.toZMod e ≠ 0 := (isUnit_iff_toZMod_ne_zero e).mp heu
    apply hC₀
    refine ⟨PadicInt.toZMod N₁ / PadicInt.toZMod e ^ 2, ?_⟩
    field_simp
    linear_combination -h3
  · apply hA
    refine ⟨PadicInt.toZMod N / PadicInt.toZMod M ^ 2, ?_⟩
    field_simp
    linear_combination -h1

/-- **The ramified criterion**: if `A = p A₀`, `C = p C₀` and `A₀ x⁴ + C₀ y⁴ = 0` has only the
trivial solution modulo `p`, then `N² = A M⁴ + C e⁴` has no nontrivial solution in `ℚ_p` (the
valuation of `N²` would be odd). -/
theorem not_exists_quartic_padic_of_dvd {A C A₀ C₀ : ℤ} (hA : A = p * A₀) (hC : C = p * C₀)
    (h : ∀ x y : ZMod p, (A₀ : ZMod p) * x ^ 4 + (C₀ : ZMod p) * y ^ 4 = 0 → x = 0 ∧ y = 0) :
    ¬ ∃ M e N : ℚ_[p], (M ≠ 0 ∨ e ≠ 0) ∧ N ^ 2 = (A : ℚ_[p]) * M ^ 4 + (C : ℚ_[p]) * e ^ 4 := by
  rintro ⟨M, e, N, hne, h'⟩
  obtain ⟨M, e, N, hunit, h'⟩ := exists_primitive_of_quartic hne h'
  subst hA hC
  push_cast at h'
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have h1 := congrArg PadicInt.toZMod h'
  simp only [map_pow, map_add, map_mul, map_intCast, hp0, zero_mul, add_zero] at h1
  obtain ⟨N₁, rfl⟩ := (toZMod_eq_zero_iff_dvd N).mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)
  have h2 : (p : ℤ_[p]) * N₁ ^ 2 = (A₀ : ℤ_[p]) * M ^ 4 + (C₀ : ℤ_[p]) * e ^ 4 := by
    apply mul_left_cancel₀ natCast_ne_zero_padicInt
    linear_combination h'
  have h3 := congrArg PadicInt.toZMod h2
  simp only [map_pow, map_add, map_mul, map_intCast, hp0, zero_mul] at h3
  obtain ⟨hM, he⟩ := h _ _ h3.symm
  rcases hunit with hu | hu
  · exact (isUnit_iff_toZMod_ne_zero M).mp hu hM
  · exact (isUnit_iff_toZMod_ne_zero e).mp hu he

end PadicInt

/-! ### The 2-adic criterion modulo `32` -/

section TwoAdic

/-- The squares modulo `32`. -/
def sqMod32 : List (ZMod 32) := [0, 1, 4, 9, 16, 17, 25]

/-- The fourth powers modulo `32`. -/
def fourthMod32 : List (ZMod 32) := [0, 1, 16, 17]

theorem sq_mem_sqMod32 (x : ZMod 32) : x ^ 2 ∈ sqMod32 := by
  revert x; decide

theorem pow_four_mem_fourthMod32 (x : ZMod 32) : x ^ 4 ∈ fourthMod32 := by
  revert x; decide

theorem pow_four_eq_of_isUnit_zmod32 {x : ZMod 32} (hx : IsUnit x) : x ^ 4 = 1 ∨ x ^ 4 = 17 := by
  have hmem := pow_four_mem_fourthMod32 x
  obtain ⟨y, hy⟩ := (hx.pow 4).exists_right_inv
  simp only [fourthMod32, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h
  · rw [h, zero_mul] at hy; exact absurd hy (by decide)
  · exact Or.inl h
  · rw [h] at hy
    exact absurd hy (by revert y; decide)
  · exact Or.inr h

/-- **The 2-adic criterion**: if `s ≠ A m + C f` in `ZMod 32` for every square `s`, and fourth
powers `m, f` not both even, then `N² = A M⁴ + C e⁴` has no nontrivial solution in `ℚ₂`. -/
theorem not_exists_quartic_padic_two_of_mod32 {A C : ℤ}
    (h : ∀ s ∈ sqMod32, ∀ m ∈ fourthMod32, ∀ f ∈ fourthMod32,
      (m = 1 ∨ m = 17 ∨ f = 1 ∨ f = 17) → s ≠ (A : ZMod 32) * m + (C : ZMod 32) * f) :
    ¬ ∃ M e N : ℚ_[2], (M ≠ 0 ∨ e ≠ 0) ∧ N ^ 2 = (A : ℚ_[2]) * M ^ 4 + (C : ℚ_[2]) * e ^ 4 := by
  rintro ⟨M, e, N, hne, h'⟩
  obtain ⟨M, e, N, hunit, h'⟩ := exists_primitive_of_quartic hne h'
  let π : ℤ_[2] →+* ZMod 32 := PadicInt.toZModPow 5
  have h1 := congrArg π h'
  simp only [map_pow, map_add, map_mul, map_intCast] at h1
  have hunit' : ∀ z : ℤ_[2], IsUnit z → (π z) ^ 4 = 1 ∨ (π z) ^ 4 = 17 := fun z hz ↦
    pow_four_eq_of_isUnit_zmod32 (hz.map π)
  refine h _ (sq_mem_sqMod32 (π N)) _ (pow_four_mem_fourthMod32 (π M)) _
    (pow_four_mem_fourthMod32 (π e)) ?_ h1
  rcases hunit with hu | hu
  · rcases hunit' M hu with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hunit' e hu with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

end TwoAdic

/-! ### From the places of `ℚ` to `ℚ_[p]` and `ℝ` -/

section Transport

/-- The place `place p` of `𝓞 ℚ` corresponds to the prime `p`. -/
theorem primesEquiv_place' (p : Nat.Primes) : primesEquiv (place p) = p :=
  Equiv.apply_symm_apply _ _

/-- **Transport to `ℚ_[p]`**: a nontrivial solution of `N² = d M⁴ + a₀ M² e² + (b/d) e⁴` with
`a₀ = 0` and `b = d c` in the completion at a finite place `v` gives one of `N² = d M⁴ + c e⁴` in
`ℚ_[p]`, `p = primesEquiv v`. -/
theorem quartic_padic_of_place (v : HeightOneSpectrum (𝓞 ℚ)) {a₀ b d c : ℤ} (ha₀ : a₀ = 0)
    (hbdc : b = d * c) (hd0 : d ≠ 0)
    (h : ∃ M e N : v.adicCompletion ℚ, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : v.adicCompletion ℚ) * M ^ 4 + (a₀ : v.adicCompletion ℚ) * M ^ 2 * e ^ 2 +
        ((b : v.adicCompletion ℚ) / (d : v.adicCompletion ℚ)) * e ^ 4) :
    haveI : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
    ∃ M e N : ℚ_[(primesEquiv v : ℕ)], (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : ℚ_[(primesEquiv v : ℕ)]) * M ^ 4 + (c : ℚ_[(primesEquiv v : ℕ)]) * e ^ 4 := by
  have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
  obtain ⟨M, e, N, hne, hq⟩ := h
  subst ha₀ hbdc
  have hdK : (d : v.adicCompletion ℚ) ≠ 0 := by exact_mod_cast hd0
  have hq' : N ^ 2 = (d : v.adicCompletion ℚ) * M ^ 4 + (c : v.adicCompletion ℚ) * e ^ 4 := by
    rw [hq]; push_cast; field_simp; ring
  let σ := adicCompletion.padicEquiv v
  refine ⟨σ M, σ e, σ N, ?_, ?_⟩
  · exact hne.imp (fun h ↦ (map_ne_zero σ).mpr h) (fun h ↦ (map_ne_zero σ).mpr h)
  · have := congrArg σ hq'
    simpa [map_pow, map_add, map_mul, map_intCast] using this

/-- **A `p`-adic obstruction refutes local solubility everywhere.** -/
theorem not_forall_quartic_of_padic (p : ℕ) [hp : Fact p.Prime] {a₀ b d c : ℤ} (ha₀ : a₀ = 0)
    (hbdc : b = d * c) (hd0 : d ≠ 0)
    (hno : ¬ ∃ M e N : ℚ_[p], (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : ℚ_[p]) * M ^ 4 + (c : ℚ_[p]) * e ^ 4) :
    ¬ ∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : v.Completion) * M ^ 4 + (a₀ : v.Completion) * M ^ 2 * e ^ 2 +
        ((b : v.Completion) / (d : v.Completion)) * e ^ 4 := by
  intro hall
  have h := quartic_padic_of_place (place ⟨p, hp.out⟩) ha₀ hbdc hd0 (hall (Sum.inl _))
  have hpe : primesEquiv (place ⟨p, hp.out⟩) = ⟨p, hp.out⟩ := primesEquiv_place' _
  revert h
  generalize primesEquiv (place ⟨p, hp.out⟩) = P at hpe
  subst hpe
  exact hno

/-- **A real obstruction refutes local solubility everywhere**: `d < 0`, `a₀ ≤ 0 < b`. -/
theorem not_forall_quartic_of_real {a₀ b d : ℤ} (hd : d < 0) (hb : 0 < b) (ha₀ : a₀ ≤ 0) :
    ¬ ∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : v.Completion) * M ^ 4 + (a₀ : v.Completion) * M ^ 2 * e ^ 2 +
        ((b : v.Completion) / (d : v.Completion)) * e ^ 4 := fun hall ↦
  not_exists_quartic_real_of_neg_of_a_le_zero hd hb ha₀
    (exists_quartic_real_of_infinitePlace (hall (Sum.inr Rat.infinitePlace)))

end Transport

end TauTrack.CongruentDescent
