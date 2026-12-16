import TauTrack.Index11.IntegralPointsNeg43

/-!
# Integral points with odd `x` of bounded height on `twistModel (-172)`

* `mem_of_isSquare_cubic_neg172_of_odd`: the cubic `x³ + 688x² − 4733440x + 6431798272` of
  `twistModel (-172)` is a square at an odd integer `x` with `|x| ≤ 1247424` only for `x = −2967`.

`sieveOdd` is the sieve of `IntegralPoints.lean` on the odd integers of an interval, in blocks of
`20000` odd integers; below `-2990` the cubic is negative. The bound `1247424` is that of
`AllPrimesNeg43.lean`; the list was found by `scripts/numerics/height_bound_11a1_fields.py`.
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Index11

open TauTrack.S48

theorem sieveOdd_neg172_0 : sieveOdd 688 (-4733440) 6431798272 [-2967] (-2991) 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_1 : sieveOdd 688 (-4733440) 6431798272 [-2967] 37009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_2 : sieveOdd 688 (-4733440) 6431798272 [-2967] 77009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_3 : sieveOdd 688 (-4733440) 6431798272 [-2967] 117009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_4 : sieveOdd 688 (-4733440) 6431798272 [-2967] 157009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_5 : sieveOdd 688 (-4733440) 6431798272 [-2967] 197009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_6 : sieveOdd 688 (-4733440) 6431798272 [-2967] 237009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_7 : sieveOdd 688 (-4733440) 6431798272 [-2967] 277009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_8 : sieveOdd 688 (-4733440) 6431798272 [-2967] 317009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_9 : sieveOdd 688 (-4733440) 6431798272 [-2967] 357009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_10 : sieveOdd 688 (-4733440) 6431798272 [-2967] 397009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_11 : sieveOdd 688 (-4733440) 6431798272 [-2967] 437009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_12 : sieveOdd 688 (-4733440) 6431798272 [-2967] 477009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_13 : sieveOdd 688 (-4733440) 6431798272 [-2967] 517009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_14 : sieveOdd 688 (-4733440) 6431798272 [-2967] 557009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_15 : sieveOdd 688 (-4733440) 6431798272 [-2967] 597009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_16 : sieveOdd 688 (-4733440) 6431798272 [-2967] 637009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_17 : sieveOdd 688 (-4733440) 6431798272 [-2967] 677009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_18 : sieveOdd 688 (-4733440) 6431798272 [-2967] 717009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_19 : sieveOdd 688 (-4733440) 6431798272 [-2967] 757009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_20 : sieveOdd 688 (-4733440) 6431798272 [-2967] 797009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_21 : sieveOdd 688 (-4733440) 6431798272 [-2967] 837009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_22 : sieveOdd 688 (-4733440) 6431798272 [-2967] 877009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_23 : sieveOdd 688 (-4733440) 6431798272 [-2967] 917009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_24 : sieveOdd 688 (-4733440) 6431798272 [-2967] 957009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_25 : sieveOdd 688 (-4733440) 6431798272 [-2967] 997009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_26 : sieveOdd 688 (-4733440) 6431798272 [-2967] 1037009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_27 : sieveOdd 688 (-4733440) 6431798272 [-2967] 1077009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_28 : sieveOdd 688 (-4733440) 6431798272 [-2967] 1117009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_29 : sieveOdd 688 (-4733440) 6431798272 [-2967] 1157009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_30 : sieveOdd 688 (-4733440) 6431798272 [-2967] 1197009 20000 = true := by
  decide +kernel

theorem sieveOdd_neg172_31 : sieveOdd 688 (-4733440) 6431798272 [-2967] 1237009 5208 = true := by
  decide +kernel

/-- Below `-2990` the cubic of `twistModel (-172)` is negative. -/
theorem cubic_neg172_neg {x : ℤ} (hx : x < -2990) : cubic 688 (-4733440) 6431798272 x < 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = -2991 - t := ⟨-2991 - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have : cubic 688 (-4733440) 6431798272 (-2991 - t) = -(t ^ 3 + 8285 * t ^ 2 + 17989187 * t +
      13307231) := by
    rw [cubic]; ring
  rw [this]
  linarith

/-- **The odd integers `x` with `|x| ≤ 1247424` at which the cubic of `twistModel (-172)` is a
square.** -/
theorem mem_of_isSquare_cubic_neg172_of_odd {x : ℤ} (hodd : x % 2 = 1) (hB : |x| ≤ 1247424)
    (hsq : IsSquare (cubic 688 (-4733440) 6431798272 x)) : x ∈ ([-2967] : List ℤ) := by
  have hhi : x ≤ 1247424 := (le_abs_self x).trans hB
  have hlo : -2990 ≤ x := by
    by_contra h
    exact absurd hsq.nonneg (not_le.mpr (cubic_neg172_neg (not_le.mp h)))
  have H : ∀ {lo : ℤ} {n : ℕ}, sieveOdd 688 (-4733440) 6431798272 [-2967] lo n = true → lo % 2 =
      1 → lo ≤ x →
      x < lo + 2 * n → x ∈ ([-2967] : List ℤ) :=
    fun hb h0 h1 h2 ↦ sieveOdd_sound' hb h0 hodd h1 h2 hsq
  rcases lt_or_ge x 37009 with h0 | h0
  · exact H sieveOdd_neg172_0 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 77009 with h1 | h1
  · exact H sieveOdd_neg172_1 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 117009 with h2 | h2
  · exact H sieveOdd_neg172_2 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 157009 with h3 | h3
  · exact H sieveOdd_neg172_3 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 197009 with h4 | h4
  · exact H sieveOdd_neg172_4 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 237009 with h5 | h5
  · exact H sieveOdd_neg172_5 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 277009 with h6 | h6
  · exact H sieveOdd_neg172_6 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 317009 with h7 | h7
  · exact H sieveOdd_neg172_7 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 357009 with h8 | h8
  · exact H sieveOdd_neg172_8 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 397009 with h9 | h9
  · exact H sieveOdd_neg172_9 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 437009 with h10 | h10
  · exact H sieveOdd_neg172_10 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 477009 with h11 | h11
  · exact H sieveOdd_neg172_11 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 517009 with h12 | h12
  · exact H sieveOdd_neg172_12 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 557009 with h13 | h13
  · exact H sieveOdd_neg172_13 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 597009 with h14 | h14
  · exact H sieveOdd_neg172_14 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 637009 with h15 | h15
  · exact H sieveOdd_neg172_15 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 677009 with h16 | h16
  · exact H sieveOdd_neg172_16 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 717009 with h17 | h17
  · exact H sieveOdd_neg172_17 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 757009 with h18 | h18
  · exact H sieveOdd_neg172_18 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 797009 with h19 | h19
  · exact H sieveOdd_neg172_19 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 837009 with h20 | h20
  · exact H sieveOdd_neg172_20 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 877009 with h21 | h21
  · exact H sieveOdd_neg172_21 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 917009 with h22 | h22
  · exact H sieveOdd_neg172_22 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 957009 with h23 | h23
  · exact H sieveOdd_neg172_23 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 997009 with h24 | h24
  · exact H sieveOdd_neg172_24 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1037009 with h25 | h25
  · exact H sieveOdd_neg172_25 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1077009 with h26 | h26
  · exact H sieveOdd_neg172_26 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1117009 with h27 | h27
  · exact H sieveOdd_neg172_27 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1157009 with h28 | h28
  · exact H sieveOdd_neg172_28 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1197009 with h29 | h29
  · exact H sieveOdd_neg172_29 (by norm_num) (by omega) (by omega)
  rcases lt_or_ge x 1237009 with h30 | h30
  · exact H sieveOdd_neg172_30 (by norm_num) (by omega) (by omega)
  exact H sieveOdd_neg172_31 (by norm_num) (by omega) (by omega)

end TauTrack.Index11
