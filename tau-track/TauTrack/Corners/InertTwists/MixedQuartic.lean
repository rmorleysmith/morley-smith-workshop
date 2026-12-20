/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.CongruentDescent.RankFamilies

/-!
# The twisting prime in a 2-isogeny descent

Extend the normalization and place transport in CongruentDescent/LocalObstructions
to the middle term. For d divisible by q, removing one factor of q leaves a binary
quadratic in the two squared coordinates. Its discriminant decides the obstruction.
See Silverman, The Arithmetic of Elliptic Curves, X.4.
-/

@[expose] public section

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields TauTrack.Szpiro.Places TauTrack.IsogenyBSD
open Rat.HeightOneSpectrum TauTrack.CongruentDescent

namespace TauTrack.Corners.InertTwists

variable {p : ℕ} [Fact p.Prime]

theorem primitive_mixed {A B C : ℤ} {M e N : ℚ_[p]} (hne : M ≠ 0 ∨ e ≠ 0)
    (h : N ^ 2 = (A : ℚ_[p]) * M ^ 4 + (B : ℚ_[p]) * M ^ 2 * e ^ 2 + (C : ℚ_[p]) * e ^ 4) :
    ∃ M' e' N' : ℤ_[p], (IsUnit M' ∨ IsUnit e') ∧
      N' ^ 2 = (A : ℤ_[p]) * M' ^ 4 + (B : ℤ_[p]) * M' ^ 2 * e' ^ 2 + (C : ℤ_[p]) * e' ^ 4 := by
  -- one-sided normalisation: divide by the coordinate of largest norm
  have key : ∀ {A B C : ℤ} {M e N : ℚ_[p]}, M ≠ 0 → ‖e‖ ≤ ‖M‖ →
      N ^ 2 = (A : ℚ_[p]) * M ^ 4 + (B : ℚ_[p]) * M ^ 2 * e ^ 2 + (C : ℚ_[p]) * e ^ 4 →
      ∃ e' N' : ℤ_[p], N' ^ 2 = (A : ℤ_[p]) + (B : ℤ_[p]) * e' ^ 2 + (C : ℤ_[p]) * e' ^ 4 := by
    intro A B C M e N hM hle h
    have he' : ‖e / M‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ hle (norm_nonneg _)
    have hN' : (N / M ^ 2) ^ 2 = (A : ℚ_[p]) + (B : ℚ_[p]) * (e / M) ^ 2 + (C : ℚ_[p]) * (e / M) ^ 4 := by
      field_simp
      linear_combination h
    have hN'norm : ‖N / M ^ 2‖ ≤ 1 := by
      have h2 : ‖(N / M ^ 2) ^ 2‖ ≤ 1 := by
        rw [hN']
        refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
        · refine (Padic.nonarchimedean _ _).trans (max_le (Padic.norm_int_le_one A) ?_)
          rw [norm_mul, norm_pow]
          exact (mul_le_mul (Padic.norm_int_le_one B) (pow_le_one₀ (norm_nonneg _) he')
            (by positivity) zero_le_one).trans (by simp)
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
    obtain ⟨M', N', h'⟩ := key (A := C) (B := B) (C := A) he hle (by rw [h]; ring)
    exact ⟨M', 1, N', Or.inr isUnit_one, by rw [h']; ring⟩

theorem mixed_of_place (v : HeightOneSpectrum (𝓞 ℚ)) {a₀ b d c : ℤ}
    (hbdc : b = d * c) (hd0 : d ≠ 0)
    (h : ∃ M e N : v.adicCompletion ℚ, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : v.adicCompletion ℚ) * M ^ 4 + (a₀ : v.adicCompletion ℚ) * M ^ 2 * e ^ 2 +
        ((b : v.adicCompletion ℚ) / (d : v.adicCompletion ℚ)) * e ^ 4) :
    haveI : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
    ∃ M e N : ℚ_[(primesEquiv v : ℕ)], (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : ℚ_[(primesEquiv v : ℕ)]) * M ^ 4 + (a₀ : ℚ_[(primesEquiv v : ℕ)]) * M ^ 2 * e ^ 2 + (c : ℚ_[(primesEquiv v : ℕ)]) * e ^ 4 := by
  have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
  obtain ⟨M, e, N, hne, hq⟩ := h
  subst hbdc
  have hdK : (d : v.adicCompletion ℚ) ≠ 0 := by exact_mod_cast hd0
  have hq' : N ^ 2 = (d : v.adicCompletion ℚ) * M ^ 4 + (a₀ : v.adicCompletion ℚ) * M ^ 2 * e ^ 2 + (c : v.adicCompletion ℚ) * e ^ 4 := by
    rw [hq]; push_cast; field_simp
  let σ := adicCompletion.padicEquiv v
  refine ⟨σ M, σ e, σ N, ?_, ?_⟩
  · exact hne.imp (fun h ↦ (map_ne_zero σ).mpr h) (fun h ↦ (map_ne_zero σ).mpr h)
  · have := congrArg σ hq'
    simpa [map_pow, map_add, map_mul, map_intCast] using this

/-- **A `p`-adic obstruction refutes local solubility everywhere.** -/
theorem mixed_obstruction (p : ℕ) [hp : Fact p.Prime] {a₀ b d c : ℤ}
    (hbdc : b = d * c) (hd0 : d ≠ 0)
    (hno : ¬ ∃ M e N : ℚ_[p], (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : ℚ_[p]) * M ^ 4 + (a₀ : ℚ_[p]) * M ^ 2 * e ^ 2 + (c : ℚ_[p]) * e ^ 4) :
    ¬ ∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : v.Completion) * M ^ 4 + (a₀ : v.Completion) * M ^ 2 * e ^ 2 +
        ((b : v.Completion) / (d : v.Completion)) * e ^ 4 := by
  intro hall
  have h := mixed_of_place (place ⟨p, hp.out⟩) hbdc hd0 (hall (Sum.inl _))
  have hpe : primesEquiv (place ⟨p, hp.out⟩) = ⟨p, hp.out⟩ := primesEquiv_place' _
  revert h
  generalize primesEquiv (place ⟨p, hp.out⟩) = P at hpe
  subst hpe
  exact hno

/-- **A real obstruction refutes local solubility everywhere**: `d < 0`, `a₀ ≤ 0 < b`. -/

theorem exclude_ramified {A B C : ℤ} (ha : (A : ZMod p) ≠ 0)
    (hΔ : ¬ IsSquare ((B : ZMod p) ^ 2 - 4 * A * C)) :
    ¬ QuarticSoluble (p * B) (p ^ 2 * (A * C) : ℤ) (p * A) := by
  have hA : A ≠ 0 := by intro h; simp [h] at ha
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mixed_obstruction p (c := p * C) (by ring) (mul_ne_zero hpz hA)
  rintro ⟨x,y,z,hne,h⟩
  obtain ⟨x,y,z,hu,h⟩ := primitive_mixed hne h
  push_cast at h
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have h1 := congrArg PadicInt.toZMod h
  simp only [map_pow, map_add, map_mul, map_intCast, hp0, zero_mul, add_zero] at h1
  obtain ⟨w, rfl⟩ := (toZMod_eq_zero_iff_dvd z).mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)
  have h2 : (p : ℤ_[p]) * w ^ 2 = (A : ℤ_[p]) * x ^ 4 +
      (B : ℤ_[p]) * x ^ 2 * y ^ 2 + (C : ℤ_[p]) * y ^ 4 := by
    apply mul_left_cancel₀ natCast_ne_zero_padicInt
    linear_combination h
  have h3 := congrArg PadicInt.toZMod h2
  simp only [map_pow, map_add, map_mul, map_intCast, hp0, zero_mul] at h3
  have hy : PadicInt.toZMod y ≠ 0 := by
    intro hy
    have hx := (isUnit_iff_toZMod_ne_zero x).mp
      (hu.resolve_right fun h ↦ (isUnit_iff_toZMod_ne_zero y).mp h hy)
    simp [hy, ha, hx] at h3
  apply hΔ
  refine ⟨(2 * A * PadicInt.toZMod x ^ 2 + B * PadicInt.toZMod y ^ 2) /
    PadicInt.toZMod y ^ 2, ?_⟩
  field_simp
  linear_combination 4 * (A : ZMod p) * h3

/-- A nonsquare endpoint in each primitive chart excludes the unramified class. -/
theorem exclude_unit {A B C : ℤ} (ha : ¬ IsSquare (A : ZMod p))
    (hc : ¬ IsSquare (C : ZMod p)) :
    ¬ QuarticSoluble (p * B) (p ^ 2 * (A * C) : ℤ) A := by
  have hA0 : A ≠ 0 := by intro h; simp [h] at ha
  apply mixed_obstruction p (c := p ^ 2 * C) (by ring) hA0
  rintro ⟨M, e, N, hne, h⟩
  obtain ⟨M, e, N, hunit, h⟩ := primitive_mixed hne h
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
    have h2 : N₁ ^ 2 = (p : ℤ_[p]) ^ 2 * (A : ℤ_[p]) * M₁ ^ 4 + (p : ℤ_[p]) * B * M₁ ^ 2 * e ^ 2 + (C : ℤ_[p]) * e ^ 4 := by
      apply mul_left_cancel₀ hp
      linear_combination h
    have h3 := congrArg PadicInt.toZMod h2
    simp only [map_pow, map_add, map_mul, map_intCast, hp0] at h3
    have he0 : PadicInt.toZMod e ≠ 0 := (isUnit_iff_toZMod_ne_zero e).mp heu
    apply hc
    refine ⟨PadicInt.toZMod N₁ / PadicInt.toZMod e ^ 2, ?_⟩
    field_simp
    linear_combination -h3
  · apply ha
    refine ⟨PadicInt.toZMod N / PadicInt.toZMod M ^ 2, ?_⟩
    field_simp
    linear_combination -h1

end TauTrack.Corners.InertTwists
