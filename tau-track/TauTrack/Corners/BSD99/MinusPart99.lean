module

public import TauTrack.Index11.HeightBoundTwists
public import TauTrack.Index11.IntegralDescent
public import TauTrack.Index11.IntegralPoints
public import TauTrack.S51.RankLower
public import TauTrack.Kolyvagin.Main
public import TauTrack.LargeImage.GaloisImage

/-!
# The twist of `E₉₉` by `ℚ(√−2)`: the point `(−1, 7)` is divisible by no `n ≥ 3`

`E₉₉^{(−8)} : y² = x³ − 12x + 38` (`curveT`, conductor `6336`) is the quadratic twist of
`E₉₉ : y² − 3y = x³ + 3x² − 9` by `ℚ(√−2)`. Its point `T = (−1, 7)` is the minus part of the
Heegner point of `E₉₉` over `ℚ(√−2)` (`HeegnerPoint99.lean`).

* `torsion_curveT_eq_bot`: **`E^{(−8)}(ℚ)` is torsion-free** (`#E(𝔽₅) = 5`, `#E(𝔽₇) = 6`).
* `dupBounds_curveT`: the duplication bounds with `ε = 42768 = 2⁴·3⁵·11`, `n = 3`, `K = 473`.
* `pow_le_of_nsmul_eq_of_integral`: if `n • R = T` with `n ≥ 3` and `T`, `R` integral, then
  `max(|x(R)|, 1)²⁷ ≤ max(|x(T)|, 1)³ · K · (n₀ε)⁹`, from `h(R) ≤ ĥ(R) + log(n₀ε)/3`,
  `ĥ(R) = ĥ(T)/n² ≤ ĥ(T)/9` and `ĥ(T) ≤ h(T) + log(K)/3`.
* `eq_neg_one_of_nonsingular`: the only integral point with `|x| ≤ 63` has `x = −1` (a kernel sieve
  with `IntegralPoints.lean`'s moduli; below `x = −4` the cubic is negative).
* **`nsmul_ne_pointT`: `n • R ≠ (−1, 7)` for every `n ≥ 3` and `R ∈ E^{(−8)}(ℚ)`**. A divisor `R`
  is integral (`IntegralDescent.lean`), so `|x(R)| ≤ 63` (`63²⁷ ≤ 473 · 128304⁹ < 64²⁷`), so
  `R = ±T`, and `(n ∓ 1)T = 0` contradicts torsion-freeness.

The constants and the forms are produced by `scripts/numerics/corners/bsd99/bsd99_heegner.py`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Corners.BSD99

open TauTrack.Index11

/-- **`E₉₉^{(−8)} : y² = x³ − 12x + 38`**, the twist of `E₉₉` by `ℚ(√−2)`. -/
def curveT : WeierstrassCurve ℤ := ⟨0, 0, 0, -12, 38⟩

theorem Δ_curveT : curveT.Δ = -513216 := by
  norm_num [curveT, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance isElliptic_curveT : (curveT.baseChange ℚ).IsElliptic :=
  TauTrack.LargeImage.isElliptic_Q curveT (by rw [Δ_curveT]; norm_num)

/-! ### Torsion -/

theorem card_curveT_zmod_five :
    Nat.card (curveT.map (Int.castRingHom (ZMod 5))).toAffine.Point = 5 := by
  rw [@TauTrack.Kolyvagin.card_point_zmod_nonsingular 5 ⟨by norm_num⟩]
  decide +kernel

theorem card_curveT_zmod_seven :
    Nat.card (curveT.map (Int.castRingHom (ZMod 7))).toAffine.Point = 6 := by
  rw [@TauTrack.Kolyvagin.card_point_zmod_nonsingular 7 ⟨by norm_num⟩]
  decide +kernel

/-- **`E^{(−8)}(ℚ)` is torsion-free**: `5·5 = 25` and `7·6 = 42` are coprime. -/
theorem torsion_curveT_eq_bot :
    AddCommGroup.torsion (curveT.baseChange ℚ).toAffine.Point = ⊥ := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact S51.torsion_eq_bot_of_coprime curveT (p := 5) (q := 7)
    (by rw [Δ_curveT]; norm_num) (by rw [Δ_curveT]; norm_num)
    card_curveT_zmod_five card_curveT_zmod_seven (by norm_num)

/-! ### The point `T = (−1, 7)` -/

theorem nonsingular_pointT :
    (curveT.baseChange ℚ).toAffine.Nonsingular ((-1 : ℤ) : ℚ) 7 := by
  rw [nonsingular_iff, equation_iff]
  simp only [WeierstrassCurve.baseChange, curveT, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  norm_num

/-- The rational point `T = (−1, 7)` of `E^{(−8)}`. -/
def pointT : (curveT.baseChange ℚ).toAffine.Point :=
  .some _ _ nonsingular_pointT

/-! ### The duplication bounds -/

theorem dupNum_curveT (a b : ℤ) : dupNum curveT a b =
    a ^ 4 + 24 * a ^ 2 * b ^ 2 - 304 * a * b ^ 3 + 144 * b ^ 4 := by
  simp only [dupNum, curveT, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_curveT (a b : ℤ) : dupDen curveT a b =
    4 * a ^ 3 * b - 48 * a * b ^ 3 + 152 * b ^ 4 := by
  simp only [dupDen, curveT, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **The duplication bounds for `E^{(−8)}`**: `ε = 2⁴·3⁵·11`, `n = 3`, `K = 473`. -/
theorem dupBounds_curveT : DupBounds curveT 42768 3 473 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨42768 * a ^ 3 - 7296 * a ^ 2 * b - 425344 * a * b ^ 2 + 1493248 * b ^ 3,
        1824 * a ^ 3 - 150272 * a ^ 2 * b + 2942720 * a * b ^ 2 - 1414656 * b ^ 3, ?_⟩
      ⟨4 * a ^ 2 * b - 64 * b ^ 3, -a ^ 3 - 20 * a * b ^ 2 + 342 * b ^ 3, ?_⟩
    · rw [dupNum_curveT, dupDen_curveT]; push_cast; ring
    · rw [dupNum_curveT, dupDen_curveT]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_curveT, dupDen_curveT]
    push_cast
    rcases le_total a 0 with ha | ha
    · -- `a ≤ 0`: the form `3F − a⁴ − b⁴` in `s = −a ≥ 0`, `b`
      obtain ⟨s, rfl⟩ : ∃ s, a = -s := ⟨-a, by ring⟩
      have hs : 0 ≤ s := by linarith
      have key : 0 ≤ 431 * b ^ 4 + 912 * b ^ 3 * s + 72 * b ^ 2 * s ^ 2 + 2 * s ^ 4 := by
        positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
        (by norm_num))
      linarith
    · rcases le_total a (6 * b) with hab | hab
      · -- `0 ≤ a ≤ 6b`: the form `6⁴(3G − a⁴ − b⁴)` in `s = a`, `t = 6b − a`
        obtain ⟨t, ht⟩ : ∃ t, 6 * b = a + t := ⟨6 * b - a, by ring⟩
        have ht0 : 0 ≤ t := by linarith
        have key : 0 ≤ 887 * a ^ 4 + 1820 * a ^ 3 * t + 138 * a ^ 2 * t ^ 2 +
            956 * a * t ^ 3 + 455 * t ^ 4 := by positivity
        have hid : 6 ^ 4 * (3 * (4 * a ^ 3 * b - 48 * a * b ^ 3 + 152 * b ^ 4) - a ^ 4 - b ^ 4) =
            887 * a ^ 4 + 1820 * a ^ 3 * t + 138 * a ^ 2 * t ^ 2 + 956 * a * t ^ 3 +
              455 * t ^ 4 := by
          obtain rfl : t = 6 * b - a := by linarith
          ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _))
          (by norm_num))
        linarith
      · -- `a ≥ 6b`: the form `3F − a⁴ − b⁴` in `s = a − 6b ≥ 0`, `b`
        obtain ⟨s, rfl⟩ : ∃ s, a = s + 6 * b := ⟨a - 6 * b, by ring⟩
        have hs : 0 ≤ s := by linarith
        have key : 0 ≤ 143 * b ^ 4 + 1680 * b ^ 3 * s + 504 * b ^ 2 * s ^ 2 +
            48 * b * s ^ 3 + 2 * s ^ 4 := by positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
  max_le a b := by
    rw [dupNum_curveT, dupDen_curveT]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ### The height bound for a divisor of an integral point -/

/-- **The height bound for a divisor of an integral point.** Let `n • R = T` with `n ≥ 3`,
`R = (X, y)` and `T = (X_T, Y_T)` with `X`, `X_T` integral. Then
`max(|X|, 1)²⁷ ≤ max(|X_T|, 1)³ · K · (n₀ε)⁹`. -/
theorem pow_le_of_nsmul_eq_of_integral {W : WeierstrassCurve ℤ} {ε n₀ K : ℕ}
    (hW : DupBounds W ε n₀ K) [(W.baseChange ℚ).IsElliptic]
    {T R : (W.baseChange ℚ).toAffine.Point} {X₁ X : ℤ} {Y₁ y : ℚ}
    (h₁ : (W.baseChange ℚ).toAffine.Nonsingular (X₁ : ℚ) Y₁)
    (hT : T = Point.some (X₁ : ℚ) Y₁ h₁)
    (h : (W.baseChange ℚ).toAffine.Nonsingular (X : ℚ) y) (hRX : R = Point.some (X : ℚ) y h)
    {n : ℕ} (hn : 3 ≤ n) (hR : n • R = T) :
    (max X.natAbs 1) ^ 27 ≤ (max X₁.natAbs 1) ^ 3 * K * (n₀ * ε) ^ 9 := by
  have hlo := hW.naiveHeight_sub_le_canonicalHeight R
  have hup := hW.canonicalHeight_le_naiveHeight_add T
  have h1 : T.canonicalHeight = (n : ℝ) ^ 2 * R.canonicalHeight := by
    rw [← hR, Point.canonicalHeight_nsmul]
  have h0 : 0 ≤ R.canonicalHeight := Point.canonicalHeight_nonneg R
  have hn' : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hhR : R.naiveHeight = Real.log ((max X.natAbs 1 : ℕ) : ℝ) := by
    rw [naiveHeight_eq_log_ptHeight, hRX, ptHeight, ratHeight_intCast]
  have hhT : T.naiveHeight = Real.log ((max X₁.natAbs 1 : ℕ) : ℝ) := by
    rw [naiveHeight_eq_log_ptHeight, hT, ptHeight, ratHeight_intCast]
  rw [hhR] at hlo
  rw [hhT, h1] at hup
  set m : ℕ := max X.natAbs 1
  set M : ℕ := max X₁.natAbs 1
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_right _ _) : 0 < m)
  have hM : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_right _ _) : 0 < M)
  have hK : (0 : ℝ) < K := by exact_mod_cast hW.K_pos
  have hne : (0 : ℝ) < (n₀ : ℝ) * ε := by exact_mod_cast Nat.mul_pos hW.n_pos hW.ε_pos
  have key : 27 * Real.log m ≤ 3 * Real.log M + Real.log K + 9 * Real.log (n₀ * ε) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') h0]
  have hlog : Real.log ((m : ℝ) ^ 27) ≤ Real.log ((M : ℝ) ^ 3 * K * ((n₀ : ℝ) * ε) ^ 9) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hK.ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast this

/-! ### Integral points of small height -/

theorem sieve_curveT : sieve 0 (-12) 38 [-1] (-4) 68 = true := by
  decide +kernel

/-- Below `−4` the cubic of `E^{(−8)}` is negative. -/
theorem cubic_curveT_neg {x : ℤ} (hx : x < -4) : cubic 0 (-12) 38 x < 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, x = -5 - t := ⟨-5 - x, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 : 0 ≤ t ^ 2 := by positivity
  have h3 : 0 ≤ t ^ 3 := by positivity
  have : cubic 0 (-12) 38 (-5 - t) = -(t ^ 3 + 15 * t ^ 2 + 63 * t + 27) := by
    rw [cubic]; ring
  rw [this]
  linarith

/-- **Integral points of `E^{(−8)}` with `|X| ≤ 63`**: `X = −1`. -/
theorem eq_neg_one_of_nonsingular {X : ℤ} {y : ℚ}
    (h : (curveT.baseChange ℚ).toAffine.Nonsingular (X : ℚ) y) (hB : |X| ≤ 63) : X = -1 := by
  have hsq : IsSquare (cubic 0 (-12) 38 X) := by
    refine Rat.isSquare_intCast_iff.mp ⟨y, ?_⟩
    have heq := (equation_iff _ _).mp h.1
    simp only [WeierstrassCurve.baseChange, curveT, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      algebraMap_int_eq, eq_intCast] at heq
    rw [cubic]
    push_cast at heq ⊢
    linear_combination -heq
  have hhi : X ≤ 63 := (le_abs_self X).trans hB
  have hlo : -4 ≤ X := by
    by_contra hlt
    exact absurd hsq.nonneg (not_le.mpr (cubic_curveT_neg (not_le.mp hlt)))
  simpa using sieve_sound sieve_curveT X hlo (by push_cast; omega) hsq

/-! ### `T` is divisible by no `n ≥ 3` -/

/-- Two affine points with the same `x`-coordinate are equal or opposite. -/
theorem eq_or_eq_neg_of_x_eq {F : Type*} [Field F] [DecidableEq F] {E : Affine F}
    {x y y' : F} (h : E.Nonsingular x y) (h' : E.Nonsingular x y') :
    Point.some x y h = Point.some x y' h' ∨ Point.some x y h = -Point.some x y' h' :=
  Point.eq_or_eq_neg_of_xRep_eq_xRep rfl

/-- **`n • R ≠ (−1, 7)` for every `n ≥ 3` and every `R ∈ E^{(−8)}(ℚ)`.** -/
theorem nsmul_ne_pointT {n : ℕ} (hn : 3 ≤ n) (R : (curveT.baseChange ℚ).toAffine.Point) :
    n • R ≠ pointT := by
  intro hR
  obtain ⟨X, y, h, rfl⟩ :=
    exists_intCast_eq_of_nsmul_eq_some curveT R nonsingular_pointT hR
  have hB : |X| ≤ 63 := by
    by_contra hlt
    have h0 : (63 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 64 ≤ X.natAbs := by omega
    have hpow := pow_le_of_nsmul_eq_of_integral dupBounds_curveT nonsingular_pointT rfl h rfl hn hR
    have h3 := le_trans (Nat.pow_le_pow_left (le_trans h1 (le_max_left _ 1)) 27) hpow
    norm_num at h3
  have hX := eq_neg_one_of_nonsingular h hB
  subst hX
  have hT0 : pointT ≠ 0 := Point.some_ne_zero _
  refine false_of_nsmul_eq_of_eq_or torsion_curveT_eq_bot hT0 hn hR ?_
  rcases eq_or_eq_neg_of_x_eq h nonsingular_pointT with e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)

end TauTrack.Corners.BSD99
