import TauTrack.Index11.IntegralPoints

/-!
# Integral points with odd `x` of bounded height on `twistModel (-43)`

* `mem_of_isSquare_cubic_neg43_of_odd`: the cubic `x³ + 172x² − 295840x + 100496848` of
  `twistModel (-43)` is a square at no odd integer `x` with `|x| ≤ 1247424`.

`sieveOdd` is the sieve of `IntegralPoints.lean` on the odd integers of an interval, in blocks of
`20000` odd integers; below `-747` the cubic is negative. The bound `1247424` is that of
`AllPrimesNeg43.lean`; the list was found by `scripts/numerics/height_bound_11a1_fields.py`.
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Index11

open TauTrack.S48

/-! ### The sieve on odd integers -/

/-- The sieve on `lo, lo + 2, …, lo + 2(n − 1)`: every such `x` outside `exc` has `cubic x` a
non-residue modulo one of the moduli. -/
def sieveOdd (a₂ a₄ a₆ : ℤ) (exc : List ℤ) : ℤ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 =>
    (nonSq (cubic a₂ a₄ a₆ lo) || exc.contains lo) && sieveOdd a₂ a₄ a₆ exc (lo + 2) n

theorem sieveOdd_sound {a₂ a₄ a₆ : ℤ} {exc : List ℤ} : ∀ {lo : ℤ} {n : ℕ},
    sieveOdd a₂ a₄ a₆ exc lo n = true → ∀ k : ℕ, k < n →
      IsSquare (cubic a₂ a₄ a₆ (lo + 2 * k)) → lo + 2 * k ∈ exc
  | lo, 0, _, k, h2, _ => by omega
  | lo, n + 1, h, k, h2, hsq => by
    rw [sieveOdd, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, mul_zero, add_zero] at hsq ⊢
      rcases h.1 with h0 | h0
      · exact absurd hsq (not_isSquare_of_nonSq h0)
      · simpa using h0
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e : lo + 2 * ((j + 1 : ℕ) : ℤ) = lo + 2 + 2 * (j : ℤ) := by push_cast; ring
      rw [e] at hsq ⊢
      exact sieveOdd_sound h.2 j (by omega) hsq

/-- The sieve on the odd integers `x` with `lo ≤ x < lo + 2n`, for odd `lo`. -/
theorem sieveOdd_sound' {a₂ a₄ a₆ : ℤ} {exc : List ℤ} {lo : ℤ} {n : ℕ}
    (h : sieveOdd a₂ a₄ a₆ exc lo n = true) (hlo : lo % 2 = 1) {x : ℤ} (hx : x % 2 = 1)
    (h1 : lo ≤ x) (h2 : x < lo + 2 * n) (hsq : IsSquare (cubic a₂ a₄ a₆ x)) : x ∈ exc := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = lo + 2 * k := ⟨((x - lo) / 2).toNat, by omega⟩
  exact sieveOdd_sound h k (by omega) hsq

/-! ### `twistModel (-43)` -/

theorem sieveOdd_neg43_0 : sieveOdd 172 (-295840) 100496848 [] (-747) 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_1 : sieveOdd 172 (-295840) 100496848 [] 39253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_2 : sieveOdd 172 (-295840) 100496848 [] 79253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_3 : sieveOdd 172 (-295840) 100496848 [] 119253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_4 : sieveOdd 172 (-295840) 100496848 [] 159253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_5 : sieveOdd 172 (-295840) 100496848 [] 199253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_6 : sieveOdd 172 (-295840) 100496848 [] 239253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_7 : sieveOdd 172 (-295840) 100496848 [] 279253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_8 : sieveOdd 172 (-295840) 100496848 [] 319253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_9 : sieveOdd 172 (-295840) 100496848 [] 359253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_10 : sieveOdd 172 (-295840) 100496848 [] 399253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_11 : sieveOdd 172 (-295840) 100496848 [] 439253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_12 : sieveOdd 172 (-295840) 100496848 [] 479253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_13 : sieveOdd 172 (-295840) 100496848 [] 519253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_14 : sieveOdd 172 (-295840) 100496848 [] 559253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_15 : sieveOdd 172 (-295840) 100496848 [] 599253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_16 : sieveOdd 172 (-295840) 100496848 [] 639253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_17 : sieveOdd 172 (-295840) 100496848 [] 679253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_18 : sieveOdd 172 (-295840) 100496848 [] 719253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_19 : sieveOdd 172 (-295840) 100496848 [] 759253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_20 : sieveOdd 172 (-295840) 100496848 [] 799253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_21 : sieveOdd 172 (-295840) 100496848 [] 839253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_22 : sieveOdd 172 (-295840) 100496848 [] 879253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_23 : sieveOdd 172 (-295840) 100496848 [] 919253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_24 : sieveOdd 172 (-295840) 100496848 [] 959253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_25 : sieveOdd 172 (-295840) 100496848 [] 999253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_26 : sieveOdd 172 (-295840) 100496848 [] 1039253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_27 : sieveOdd 172 (-295840) 100496848 [] 1079253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_28 : sieveOdd 172 (-295840) 100496848 [] 1119253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_29 : sieveOdd 172 (-295840) 100496848 [] 1159253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_30 : sieveOdd 172 (-295840) 100496848 [] 1199253 20000 = true := by
  decide +kernel

theorem sieveOdd_neg43_31 : sieveOdd 172 (-295840) 100496848 [] 1239253 4086 = true := by
  decide +kernel

/-- Below `-747` the cubic of `twistModel (-43)` is negative. -/
theorem cubic_neg43_neg {x : ℤ} (hx : x < -747) : cubic 172 (-295840) 100496848 x < 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = -748 - t := ⟨-748 - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have : cubic 172 (-295840) 100496848 (-748 - t) = -(t ^ 3 + 2072 * t ^ 2 + 1125360 * t +
      489136) := by
    rw [cubic]; ring
  rw [this]
  linarith

/-- **The odd integers `x` with `|x| ≤ 1247424` at which the cubic of `twistModel (-43)` is a
square.** -/
theorem mem_of_isSquare_cubic_neg43_of_odd {x : ℤ} (hodd : x % 2 = 1) (hB : |x| ≤ 1247424)
    (hsq : IsSquare (cubic 172 (-295840) 100496848 x)) : x ∈ ([] : List ℤ) := by
  have hhi : x ≤ 1247424 := (le_abs_self x).trans hB
  have hlo : -747 ≤ x := by
    by_contra h
    exact absurd hsq.nonneg (not_le.mpr (cubic_neg43_neg (not_le.mp h)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieveOdd 172 (-295840) 100496848 [] lo n = true → lo % 2 =
      1 → lo ≤ x →
      x < lo + 2 * n → x ∈ ([] : List ℤ) :=
    fun hb h0 h1 h2 ↦ sieveOdd_sound' hb h0 hodd h1 h2 hsq
  rcases lt_or_ge x 39253 with h0 | h0
  · exact H sieveOdd_neg43_0 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 79253 with h1 | h1
  · exact H sieveOdd_neg43_1 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 119253 with h2 | h2
  · exact H sieveOdd_neg43_2 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 159253 with h3 | h3
  · exact H sieveOdd_neg43_3 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 199253 with h4 | h4
  · exact H sieveOdd_neg43_4 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 239253 with h5 | h5
  · exact H sieveOdd_neg43_5 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 279253 with h6 | h6
  · exact H sieveOdd_neg43_6 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 319253 with h7 | h7
  · exact H sieveOdd_neg43_7 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 359253 with h8 | h8
  · exact H sieveOdd_neg43_8 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 399253 with h9 | h9
  · exact H sieveOdd_neg43_9 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 439253 with h10 | h10
  · exact H sieveOdd_neg43_10 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 479253 with h11 | h11
  · exact H sieveOdd_neg43_11 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 519253 with h12 | h12
  · exact H sieveOdd_neg43_12 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 559253 with h13 | h13
  · exact H sieveOdd_neg43_13 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 599253 with h14 | h14
  · exact H sieveOdd_neg43_14 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 639253 with h15 | h15
  · exact H sieveOdd_neg43_15 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 679253 with h16 | h16
  · exact H sieveOdd_neg43_16 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 719253 with h17 | h17
  · exact H sieveOdd_neg43_17 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 759253 with h18 | h18
  · exact H sieveOdd_neg43_18 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 799253 with h19 | h19
  · exact H sieveOdd_neg43_19 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 839253 with h20 | h20
  · exact H sieveOdd_neg43_20 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 879253 with h21 | h21
  · exact H sieveOdd_neg43_21 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 919253 with h22 | h22
  · exact H sieveOdd_neg43_22 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 959253 with h23 | h23
  · exact H sieveOdd_neg43_23 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 999253 with h24 | h24
  · exact H sieveOdd_neg43_24 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1039253 with h25 | h25
  · exact H sieveOdd_neg43_25 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1079253 with h26 | h26
  · exact H sieveOdd_neg43_26 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1119253 with h27 | h27
  · exact H sieveOdd_neg43_27 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1159253 with h28 | h28
  · exact H sieveOdd_neg43_28 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1199253 with h29 | h29
  · exact H sieveOdd_neg43_29 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1239253 with h30 | h30
  · exact H sieveOdd_neg43_30 (by norm_num) (by omega) (by omega)
  exact H sieveOdd_neg43_31 (by norm_num) (by omega) (by omega)

end TauTrack.Index11
