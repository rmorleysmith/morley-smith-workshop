import TauTrack.Index11.IntegralPoints

/-!
# Integral points of bounded height on the twist `E^{(−19)}` of 11a1

* `intCast_mem_of_nonsingular_neg19`: an integral point `(X, y)` of
  `E^{(−19)} : y² = x³ + 76x² − 57760x + 8669776` (`twistModel (-19)`) with `|X| ≤ 466712` has
  `X = −171`.

The sieve of `IntegralPoints.lean`, in blocks of `20000` integers; below `-330` the cubic is
negative. The bound `466712 = 4 · 116678` is that of `AllPrimesFields.lean`; the list was found by
`scripts/numerics/height_bound_11a1_fields.py`.
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Index11

open TauTrack.S48

theorem sieve_neg19_0 : sieve 76 (-57760) 8669776 [-171] (-330) 20000 = true := by
  decide +kernel

theorem sieve_neg19_1 : sieve 76 (-57760) 8669776 [-171] 19670 20000 = true := by
  decide +kernel

theorem sieve_neg19_2 : sieve 76 (-57760) 8669776 [-171] 39670 20000 = true := by
  decide +kernel

theorem sieve_neg19_3 : sieve 76 (-57760) 8669776 [-171] 59670 20000 = true := by
  decide +kernel

theorem sieve_neg19_4 : sieve 76 (-57760) 8669776 [-171] 79670 20000 = true := by
  decide +kernel

theorem sieve_neg19_5 : sieve 76 (-57760) 8669776 [-171] 99670 20000 = true := by
  decide +kernel

theorem sieve_neg19_6 : sieve 76 (-57760) 8669776 [-171] 119670 20000 = true := by
  decide +kernel

theorem sieve_neg19_7 : sieve 76 (-57760) 8669776 [-171] 139670 20000 = true := by
  decide +kernel

theorem sieve_neg19_8 : sieve 76 (-57760) 8669776 [-171] 159670 20000 = true := by
  decide +kernel

theorem sieve_neg19_9 : sieve 76 (-57760) 8669776 [-171] 179670 20000 = true := by
  decide +kernel

theorem sieve_neg19_10 : sieve 76 (-57760) 8669776 [-171] 199670 20000 = true := by
  decide +kernel

theorem sieve_neg19_11 : sieve 76 (-57760) 8669776 [-171] 219670 20000 = true := by
  decide +kernel

theorem sieve_neg19_12 : sieve 76 (-57760) 8669776 [-171] 239670 20000 = true := by
  decide +kernel

theorem sieve_neg19_13 : sieve 76 (-57760) 8669776 [-171] 259670 20000 = true := by
  decide +kernel

theorem sieve_neg19_14 : sieve 76 (-57760) 8669776 [-171] 279670 20000 = true := by
  decide +kernel

theorem sieve_neg19_15 : sieve 76 (-57760) 8669776 [-171] 299670 20000 = true := by
  decide +kernel

theorem sieve_neg19_16 : sieve 76 (-57760) 8669776 [-171] 319670 20000 = true := by
  decide +kernel

theorem sieve_neg19_17 : sieve 76 (-57760) 8669776 [-171] 339670 20000 = true := by
  decide +kernel

theorem sieve_neg19_18 : sieve 76 (-57760) 8669776 [-171] 359670 20000 = true := by
  decide +kernel

theorem sieve_neg19_19 : sieve 76 (-57760) 8669776 [-171] 379670 20000 = true := by
  decide +kernel

theorem sieve_neg19_20 : sieve 76 (-57760) 8669776 [-171] 399670 20000 = true := by
  decide +kernel

theorem sieve_neg19_21 : sieve 76 (-57760) 8669776 [-171] 419670 20000 = true := by
  decide +kernel

theorem sieve_neg19_22 : sieve 76 (-57760) 8669776 [-171] 439670 20000 = true := by
  decide +kernel

theorem sieve_neg19_23 : sieve 76 (-57760) 8669776 [-171] 459670 7043 = true := by
  decide +kernel

/-- Below `-330` the cubic of `E^{(−19)}` is negative. -/
theorem cubic_neg19_neg {x : ℤ} (hx : x < -330) : cubic 76 (-57760) 8669776 x < 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = -331 - t := ⟨-331 - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have : cubic 76 (-57760) 8669776 (-331 - t) = -(t ^ 3 + 917 * t ^ 2 + 220611 * t + 149719) := by
    rw [cubic]; ring
  rw [this]
  linarith

/-- **The integers `x` with `|x| ≤ 466712` at which the cubic of `E^{(−19)}` is a square.** -/
theorem mem_of_isSquare_cubic_neg19 {x : ℤ} (hB : |x| ≤ 466712)
    (hsq : IsSquare (cubic 76 (-57760) 8669776 x)) : x ∈ ([-171] : List ℤ) := by
  have hhi : x ≤ 466712 := (le_abs_self x).trans hB
  have hlo : -330 ≤ x := by
    by_contra h
    exact absurd hsq.nonneg (not_le.mpr (cubic_neg19_neg (not_le.mp h)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieve 76 (-57760) 8669776 [-171] lo n = true → lo ≤ x →
      x < lo + n → x ∈ ([-171] : List ℤ) := fun hb h1 h2 ↦ sieve_sound hb x h1 h2 hsq
  rcases lt_or_ge x 19670 with h0 | h0
  · exact H sieve_neg19_0 (by omega) (by omega)
  rcases lt_or_ge x 39670 with h1 | h1
  · exact H sieve_neg19_1 (by omega) (by omega)
  rcases lt_or_ge x 59670 with h2 | h2
  · exact H sieve_neg19_2 (by omega) (by omega)
  rcases lt_or_ge x 79670 with h3 | h3
  · exact H sieve_neg19_3 (by omega) (by omega)
  rcases lt_or_ge x 99670 with h4 | h4
  · exact H sieve_neg19_4 (by omega) (by omega)
  rcases lt_or_ge x 119670 with h5 | h5
  · exact H sieve_neg19_5 (by omega) (by omega)
  rcases lt_or_ge x 139670 with h6 | h6
  · exact H sieve_neg19_6 (by omega) (by omega)
  rcases lt_or_ge x 159670 with h7 | h7
  · exact H sieve_neg19_7 (by omega) (by omega)
  rcases lt_or_ge x 179670 with h8 | h8
  · exact H sieve_neg19_8 (by omega) (by omega)
  rcases lt_or_ge x 199670 with h9 | h9
  · exact H sieve_neg19_9 (by omega) (by omega)
  rcases lt_or_ge x 219670 with h10 | h10
  · exact H sieve_neg19_10 (by omega) (by omega)
  rcases lt_or_ge x 239670 with h11 | h11
  · exact H sieve_neg19_11 (by omega) (by omega)
  rcases lt_or_ge x 259670 with h12 | h12
  · exact H sieve_neg19_12 (by omega) (by omega)
  rcases lt_or_ge x 279670 with h13 | h13
  · exact H sieve_neg19_13 (by omega) (by omega)
  rcases lt_or_ge x 299670 with h14 | h14
  · exact H sieve_neg19_14 (by omega) (by omega)
  rcases lt_or_ge x 319670 with h15 | h15
  · exact H sieve_neg19_15 (by omega) (by omega)
  rcases lt_or_ge x 339670 with h16 | h16
  · exact H sieve_neg19_16 (by omega) (by omega)
  rcases lt_or_ge x 359670 with h17 | h17
  · exact H sieve_neg19_17 (by omega) (by omega)
  rcases lt_or_ge x 379670 with h18 | h18
  · exact H sieve_neg19_18 (by omega) (by omega)
  rcases lt_or_ge x 399670 with h19 | h19
  · exact H sieve_neg19_19 (by omega) (by omega)
  rcases lt_or_ge x 419670 with h20 | h20
  · exact H sieve_neg19_20 (by omega) (by omega)
  rcases lt_or_ge x 439670 with h21 | h21
  · exact H sieve_neg19_21 (by omega) (by omega)
  rcases lt_or_ge x 459670 with h22 | h22
  · exact H sieve_neg19_22 (by omega) (by omega)
  exact H sieve_neg19_23 (by omega) (by omega)

/-- **Integral points of `E^{(−19)}` with `|X| ≤ 466712`**: `X = −171`. -/
theorem intCast_mem_of_nonsingular_neg19 {X : ℤ} {y : ℚ}
    (h : ((twistModel (-19)).baseChange ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 466712) :
    X = -171 := by
  have hmem : X ∈ ([-171] : List ℤ) := by
    refine mem_of_isSquare_cubic_neg19 hB (Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩)
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, twistModel, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic]
    push_cast at heq ⊢
    linear_combination -heq
  simpa using hmem

end TauTrack.Index11
