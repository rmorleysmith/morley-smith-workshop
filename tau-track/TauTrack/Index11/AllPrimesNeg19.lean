import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPointsNeg19
import TauTrack.Index11.MinusPartFields

/-!
# The minus part of the Heegner point of 11a1 over `ℚ(√−19)` is divisible by no `n ≥ 3`

On `E^{(−19)} : y² = x³ + 76x² − 57760x + 8669776` (`twistModel (-19)`), the minus part of the
Heegner point of 11a1 over `ℚ(√−19)` is `T = twistPointNeg19 = (1065/4, 33517/8) = 2G`,
`G = twistGenNeg19 = (−171, −3971)`.

* `nsmul_ne_twistGenNeg19`: **`n • R ≠ G` for every `n ≥ 2` and `R ∈ E^{(−19)}(ℚ)`**.
* `nsmul_ne_twistPointNeg19`: **`n • R ≠ T` for every `n ≥ 3`**;
  `prime_nsmul_ne_twistPointNeg19`: in particular for every odd prime.

The proof, for `n • R = G` with `n ≥ 2`:

1. `G` is integral, so `R = (X, y)` with `X` an integer (`IntegralDescent.lean`).
2. On the minimal model `M : y² + y = x³ + 19x² − 3610x + 135465` (`U = 4x`), `R` has
   `x`-coordinate `X/4` and `2G` has `x`-coordinate `1065/16`. From
   `h(R) ≤ ĥ(R) + log(n₀ε)/3` and `ĥ(R) = ĥ(2G)/(4n²) ≤ (h(2G) + log(K)/3)/16` with the constants
   of `HeightBoundFields.lean`, `H(X/4)⁴⁸ ≤ 1065³·K·(n₀ε)¹⁶`, so `H(X/4) ≤ 116678` and
   `|X| ≤ 466712`.
3. The only integral point in this range has `X = −171` (`IntegralPointsNeg19.lean`), so `R = ±G`.
4. `E^{(−19)}(ℚ)` is torsion-free and `G ≠ 0`, so `(n ∓ 1)G = 0` is impossible.

Then `n • R = 2G` with `n ≥ 3` gives a divisor of `G` (`nsmul_ne_two_nsmul_of`).
-/

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauTrack.Index11

open TauTrack.S48

/-- **`G = (−171, −3971)` is not divisible by any `n ≥ 2` in `E^{(−19)}(ℚ)`.** -/
theorem nsmul_ne_twistGenNeg19 {n : ℕ} (hn : 2 ≤ n)
    (R : ((twistModel (-19)).baseChange ℚ).toAffine.Point) : n • R ≠ twistGenNeg19 := by
  intro hR
  -- `R` is integral
  obtain ⟨X, y, h, rfl⟩ :=
    exists_intCast_eq_of_nsmul_eq_some (twistModel (-19)) R nonsingular_twistGen_neg19' hR
  -- the minimal model
  obtain ⟨y', h', hP⟩ := xCoord_of_minimalEquivNeg19_eq_some
    (P := minimalEquivNeg19.symm (Point.some (X : ℚ) y h)) (AddEquiv.apply_symm_apply _ _)
  obtain ⟨y₂, h₂, h2G⟩ := xCoord_of_minimalEquivNeg19_eq_some
    (P := 2 • minimalEquivNeg19.symm twistGenNeg19)
    (h := nonsingular_twistPoint_neg19')
    (by rw [map_nsmul, AddEquiv.apply_symm_apply, two_nsmul_twistGenNeg19]; rfl)
  have hRm : n • minimalEquivNeg19.symm (Point.some (X : ℚ) y h) =
      minimalEquivNeg19.symm twistGenNeg19 := by rw [← map_nsmul, hR]
  -- the height bound
  have hpow := dupBounds_minimalTwist_neg19.ptHeight_pow_le_of_nsmul_eq (N := 2) two_pos hn hRm
  rw [h2G, hP] at hpow
  simp only [ptHeight] at hpow
  have hH : ratHeight ((1065 / 4 : ℚ) / 4) = 1065 := by
    have h1 := ratHeight_intCast_div 1065 16 (by norm_num)
    have hg : Int.gcd 1065 16 = 1 := by decide
    rw [hg, mul_one] at h1
    rw [show ((1065 / 4 : ℚ) / 4) = ((1065 : ℤ) : ℚ) / ((16 : ℤ) : ℚ) by norm_num, h1]
    rfl
  rw [hH] at hpow
  have hB : |X| ≤ 466712 := by
    by_contra hlt
    have h0 : (466712 : ℤ) < (X.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact not_le.mp hlt
    have h1 : 466713 ≤ X.natAbs := by omega
    have h2 := natAbs_le_ratHeight_mul_gcd X 4 (by norm_num)
    have h3 : Int.gcd X 4 ≤ 4 := Nat.le_of_dvd (by norm_num) (Int.gcd_dvd_natAbs_right X 4)
    have h4 : 116679 ≤ ratHeight ((X : ℚ) / ((4 : ℤ) : ℚ)) := by nlinarith
    have h5 := le_trans (Nat.pow_le_pow_left h4 (12 * 2 ^ 2)) (by simpa using hpow)
    norm_num at h5
  -- the integral point
  obtain rfl : X = -171 := intCast_mem_of_nonsingular_neg19 h hB
  refine false_of_nsmul_eq_of_eq_or_neg torsion_twistModel_neg19_eq_bot
    (Point.some_ne_zero _) hn hR ?_
  exact Point.eq_or_eq_neg_of_xRep_eq_xRep (P := .some _ _ h)
    (Q := .some _ _ nonsingular_twistGen_neg19') rfl

/-- **`T = (1065/4, 33517/8)` is not divisible by any `n ≥ 3` in `E^{(−19)}(ℚ)`.** -/
theorem nsmul_ne_twistPointNeg19 {n : ℕ} (hn : 3 ≤ n)
    (R : ((twistModel (-19)).baseChange ℚ).toAffine.Point) : n • R ≠ twistPointNeg19 := by
  rw [← two_nsmul_twistGenNeg19]
  exact nsmul_ne_two_nsmul_of torsion_twistModel_neg19_eq_bot
    (fun _ hk R ↦ nsmul_ne_twistGenNeg19 hk R) hn R

/-- **`(1065/4, 33517/8) ∉ p E^{(−19)}(ℚ)` for every odd prime `p`.** -/
theorem prime_nsmul_ne_twistPointNeg19 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (R : ((twistModel (-19)).baseChange ℚ).toAffine.Point) : p • R ≠ twistPointNeg19 :=
  nsmul_ne_twistPointNeg19 (lt_of_le_of_ne hp.two_le (Ne.symm hp2)) R

end TauTrack.Index11
