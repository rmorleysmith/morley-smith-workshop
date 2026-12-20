module

public import TauTrack.Index11.HeightBound
public import TauTrack.S48.HeegnerInfiniteOrder

/-!
# Explicit height bounds on the twists `E^{(−7)}`, `E^{(−8)}` of 11a1

For `W = twistModel D`, `D = −7, −8` (`y² = x³ − 4Dx² − 160D²x − 1264D³`), the three inputs of
`DupBounds` (`HeightBound.lean`) are established with explicit constants.

| `D` | `ε` | `n` | `K` |
|---|---|---|---|
| `−7` | `2¹⁰·7⁶·11⁵ = 19402228837376` | `32` | `16391873` |
| `−8` | `2²⁸·11⁵ = 43231798624256` | `36` | `27217921` |

* *Common divisor.* Two Bézout identities `A·F + B·G = ε a⁷`, `A′·F + B′·G = ε b⁷` with cubic
  cofactors in `ℤ[a, b]`, checked by `ring`.
* *Lower bound* `a⁴ + b⁴ ≤ n·max(|F|, |G|)` for `b > 0`. Three ranges: `a ≤ 0` and `a ≥ c·b` use
  `F`, and `0 ≤ a ≤ c·b` uses `G` (`c = 118`, resp. `134`). In each range `n·F − a⁴ − b⁴`, resp.
  `c⁴(n·G − a⁴ − b⁴)`, is a form with nonnegative coefficients in the two nonnegative variables of
  the range.
* *Upper bound* `max(|F|, |G|) ≤ K·max(|a|, |b|)⁴`: `K` is the sum of the absolute values of the
  coefficients of `F`.

Consequently (`naiveHeight_sub_le_canonicalHeight_neg7`, `canonicalHeight_le_naiveHeight_add_neg7`
and the same for `−8`), for every `P ∈ E^{(D)}(ℚ)`,

`h(P) − log(nε)/3 ≤ ĥ(P) ≤ h(P) + log(K)/3`,

with `log(nε) ≈ 34.06` and `log K ≈ 16.61` for `D = −7`, and `≈ 34.98`, `≈ 17.12` for `D = −8`.

The cofactors and the forms are produced by `scripts/numerics/height_bound_11a1_twists.py`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Index11

open TauTrack.S48

/-- Each monomial `aⁱbʲ` is bounded by `max(|a|, |b|)^(i+j)`. -/
theorem abs_pow_mul_pow_le (a b : ℤ) (i j : ℕ) : |a ^ i * b ^ j| ≤ max |a| |b| ^ (i + j) := by
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) i)
    (pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) j) (by positivity) (by positivity)

/-! ### `D = −7` -/

theorem dupNum_twistModel_neg7 (a b : ℤ) : dupNum (twistModel (-7)) a b =
    a ^ 4 + 15680 * a ^ 2 * b ^ 2 - 3468416 * a * b ^ 3 + 12907776 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_twistModel_neg7 (a b : ℤ) : dupDen (twistModel (-7)) a b =
    4 * a ^ 3 * b + 112 * a ^ 2 * b ^ 2 - 31360 * a * b ^ 3 + 1734208 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **The duplication bounds for `E^{(−7)}`**: `ε = 2¹⁰·7⁶·11⁵`, `n = 32`, `K = 16391873`. -/
theorem dupBounds_twistModel_neg7 :
    DupBounds (twistModel (-7)) 19402228837376 32 16391873 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨19402228837376 * a ^ 3 + 291784579072000 * a ^ 2 * b - 120788588095995904 * a * b ^ 2 +
          7296897264417374208 * b ^ 3,
        -72946144768000 * a ^ 3 - 43817097965010944 * a ^ 2 * b +
          14510711335776681984 * a * b ^ 2 - 54311083436422987776 * b ^ 3, ?_⟩
      ⟨12 * a ^ 2 * b + 224 * a * b ^ 2 - 128576 * b ^ 3,
        -3 * a ^ 3 + 28 * a ^ 2 * b - 39200 * a * b ^ 2 + 12144944 * b ^ 3, ?_⟩
    · rw [dupNum_twistModel_neg7, dupDen_twistModel_neg7]; push_cast; ring
    · rw [dupNum_twistModel_neg7, dupDen_twistModel_neg7]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_twistModel_neg7, dupDen_twistModel_neg7]
    push_cast
    rcases le_total a 0 with ha | ha
    · -- `a ≤ 0`: the form `32F − a⁴ − b⁴` in `s = −a ≥ 0`, `b`
      obtain ⟨s, rfl⟩ : ∃ s, a = -s := ⟨-a, by ring⟩
      have hs : 0 ≤ s := by linarith
      have key : 0 ≤ 413048831 * b ^ 4 + 110989312 * b ^ 3 * s + 501760 * b ^ 2 * s ^ 2 +
          31 * s ^ 4 := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
        (by norm_num))
      linarith
    · rcases le_total a (118 * b) with hab | hab
      · -- `0 ≤ a ≤ 118b`: the form `118⁴(32G − a⁴ − b⁴)` in `s = a`, `t = 118b − a`
        obtain ⟨t, ht⟩ : ∃ t, 118 * b = a + t := ⟨118 * b - a, by ring⟩
        have ht0 : 0 ≤ t := by linarith
        have key : 0 ≤ 3413231 * a ^ 4 + 176847868 * a ^ 3 * t + 27625466 * a ^ 2 * t ^ 2 +
            103563260 * a * t ^ 3 + 55494655 * t ^ 4 := by positivity
        have hid : 118 ^ 4 * (32 * (4 * a ^ 3 * b + 112 * a ^ 2 * b ^ 2 - 31360 * a * b ^ 3 +
            1734208 * b ^ 4) - a ^ 4 - b ^ 4) = 3413231 * a ^ 4 + 176847868 * a ^ 3 * t +
            27625466 * a ^ 2 * t ^ 2 + 103563260 * a * t ^ 3 + 55494655 * t ^ 4 := by
          obtain rfl : t = 118 * b - a := by linarith
          ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _))
          (by norm_num))
        linarith
      · -- `a ≥ 118b`: the form `32F − a⁴ − b⁴` in `s = a − 118b ≥ 0`, `b`
        obtain ⟨s, rfl⟩ : ∃ s, a = s + 118 * b := ⟨a - 118 * b, by ring⟩
        have hs : 0 ≤ s := by linarith
        have key : 0 ≤ 313027311 * b ^ 4 + 211162016 * b ^ 3 * s + 3091624 * b ^ 2 * s ^ 2 +
            14632 * b * s ^ 3 + 31 * s ^ 4 := by positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
  max_le a b := by
    rw [dupNum_twistModel_neg7, dupDen_twistModel_neg7]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ### `D = −8` -/

theorem dupNum_twistModel_neg8 (a b : ℤ) : dupNum (twistModel (-8)) a b =
    a ^ 4 + 20480 * a ^ 2 * b ^ 2 - 5177344 * a * b ^ 3 + 22020096 * b ^ 4 := by
  simp only [dupNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem dupDen_twistModel_neg8 (a b : ℤ) : dupDen (twistModel (-8)) a b =
    4 * a ^ 3 * b + 128 * a ^ 2 * b ^ 2 - 40960 * a * b ^ 3 + 2588672 * b ^ 4 := by
  simp only [dupDen, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **The duplication bounds for `E^{(−8)}`**: `ε = 2²⁸·11⁵`, `n = 36`, `K = 27217921`. -/
theorem dupBounds_twistModel_neg8 :
    DupBounds (twistModel (-8)) 43231798624256 36 27217921 where
  ε_pos := by norm_num
  gcd_dvd a b hab := by
    refine gcd_dvd_of_identities hab
      ⟨43231798624256 * a ^ 3 + 743029342208000 * a ^ 2 * b - 351529260562776064 * a * b ^ 2 +
          24269775246597292032 * b ^ 3,
        -185757335552000 * a ^ 3 - 127520259077832704 * a ^ 2 * b +
          48263212434808897536 * a * b ^ 2 - 206446695768523800576 * b ^ 3, ?_⟩
      ⟨12 * a ^ 2 * b + 256 * a * b ^ 2 - 167936 * b ^ 3,
        -3 * a ^ 3 + 32 * a ^ 2 * b - 51200 * a * b ^ 2 + 18128896 * b ^ 3, ?_⟩
    · rw [dupNum_twistModel_neg8, dupDen_twistModel_neg8]; push_cast; ring
    · rw [dupNum_twistModel_neg8, dupDen_twistModel_neg8]; push_cast; ring
  le_max a b hb := by
    rw [dupNum_twistModel_neg8, dupDen_twistModel_neg8]
    push_cast
    rcases le_total a 0 with ha | ha
    · -- `a ≤ 0`: the form `36F − a⁴ − b⁴` in `s = −a ≥ 0`, `b`
      obtain ⟨s, rfl⟩ : ∃ s, a = -s := ⟨-a, by ring⟩
      have hs : 0 ≤ s := by linarith
      have key : 0 ≤ 792723455 * b ^ 4 + 186384384 * b ^ 3 * s + 737280 * b ^ 2 * s ^ 2 +
          35 * s ^ 4 := by positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
        (by norm_num))
      linarith
    · rcases le_total a (134 * b) with hab | hab
      · -- `0 ≤ a ≤ 134b`: the form `134⁴(36G − a⁴ − b⁴)` in `s = a`, `t = 134b − a`
        obtain ⟨t, ht⟩ : ∃ t, 134 * b = a + t := ⟨134 * b - a, by ring⟩
        have ht0 : 0 ≤ t := by linarith
        have key : 0 ≤ 2403439 * a ^ 4 + 291957116 * a ^ 3 * t + 49121274 * a ^ 2 * t ^ 2 +
            175177724 * a * t ^ 3 + 93192191 * t ^ 4 := by positivity
        have hid : 134 ^ 4 * (36 * (4 * a ^ 3 * b + 128 * a ^ 2 * b ^ 2 - 40960 * a * b ^ 3 +
            2588672 * b ^ 4) - a ^ 4 - b ^ 4) = 2403439 * a ^ 4 + 291957116 * a ^ 3 * t +
            49121274 * a ^ 2 * t ^ 2 + 175177724 * a * t ^ 3 + 93192191 * t ^ 4 := by
          obtain rfl : t = 134 * b - a := by linarith
          ring
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_abs_self _))
          (by norm_num))
        linarith
      · -- `a ≥ 134b`: the form `36F − a⁴ − b⁴` in `s = a − 134b ≥ 0`, `b`
        obtain ⟨s, rfl⟩ : ∃ s, a = s + 134 * b := ⟨a - 134 * b, by ring⟩
        have hs : 0 ≤ s := by linarith
        have key : 0 ≤ 340443439 * b ^ 4 + 348061216 * b ^ 3 * s + 4508040 * b ^ 2 * s ^ 2 +
            18760 * b * s ^ 3 + 35 * s ^ 4 := by positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (le_abs_self _))
          (by norm_num))
        linarith
  max_le a b := by
    rw [dupNum_twistModel_neg8, dupDen_twistModel_neg8]
    push_cast
    have h40 := abs_le.mp (abs_pow_mul_pow_le a b 4 0)
    have h31 := abs_le.mp (abs_pow_mul_pow_le a b 3 1)
    have h22 := abs_le.mp (abs_pow_mul_pow_le a b 2 2)
    have h13 := abs_le.mp (abs_pow_mul_pow_le a b 1 3)
    have h04 := abs_le.mp (abs_pow_mul_pow_le a b 0 4)
    simp only [pow_zero, mul_one, one_mul, pow_one, Nat.reduceAdd] at h40 h31 h22 h13 h04
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith

/-! ### The canonical height -/

instance isElliptic_twistModel_neg7 : ((twistModel (-7)).baseChange ℚ).IsElliptic :=
  isElliptic_twistModel (by norm_num)

instance isElliptic_twistModel_neg8 : ((twistModel (-8)).baseChange ℚ).IsElliptic :=
  isElliptic_twistModel (by norm_num)

/-- `h(P) − log(32 · 2¹⁰·7⁶·11⁵)/3 ≤ ĥ(P)` on `E^{(−7)}(ℚ)`. -/
theorem naiveHeight_sub_le_canonicalHeight_neg7
    (P : ((twistModel (-7)).baseChange ℚ).toAffine.Point) :
    P.naiveHeight - Real.log ((32 : ℕ) * (19402228837376 : ℕ)) / 3 ≤ P.canonicalHeight :=
  dupBounds_twistModel_neg7.naiveHeight_sub_le_canonicalHeight P

/-- `ĥ(P) ≤ h(P) + log(16391873)/3` on `E^{(−7)}(ℚ)`. -/
theorem canonicalHeight_le_naiveHeight_add_neg7
    (P : ((twistModel (-7)).baseChange ℚ).toAffine.Point) :
    P.canonicalHeight ≤ P.naiveHeight + Real.log (16391873 : ℕ) / 3 :=
  dupBounds_twistModel_neg7.canonicalHeight_le_naiveHeight_add P

/-- `h(P) − log(36 · 2²⁸·11⁵)/3 ≤ ĥ(P)` on `E^{(−8)}(ℚ)`. -/
theorem naiveHeight_sub_le_canonicalHeight_neg8
    (P : ((twistModel (-8)).baseChange ℚ).toAffine.Point) :
    P.naiveHeight - Real.log ((36 : ℕ) * (43231798624256 : ℕ)) / 3 ≤ P.canonicalHeight :=
  dupBounds_twistModel_neg8.naiveHeight_sub_le_canonicalHeight P

/-- `ĥ(P) ≤ h(P) + log(27217921)/3` on `E^{(−8)}(ℚ)`. -/
theorem canonicalHeight_le_naiveHeight_add_neg8
    (P : ((twistModel (-8)).baseChange ℚ).toAffine.Point) :
    P.canonicalHeight ≤ P.naiveHeight + Real.log (27217921 : ℕ) / 3 :=
  dupBounds_twistModel_neg8.canonicalHeight_le_naiveHeight_add P

end TauTrack.Index11
