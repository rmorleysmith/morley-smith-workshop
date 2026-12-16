/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Index11.HeightBound
import TauTrack.Index11.HeightBoundFields
import TauTrack.Index11.IntegralDescent
import TauTrack.Index11.IntegralPoints
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Tight saturation machinery for prime-level quadratic twists

Three general improvements over `Index11.DupBounds` and `HeegnerDenom.ScaledIntegralDescent`
that reduce height bounds across the `300 < N < 700` sweep (including `Kneg19` twists and
composite-denominator generators such as `353a1` `q = 764`, `503a1` `q = 4`, `659a1` `q = 75`)
by 2–3 orders of magnitude:

1. **`ScaledDupBounds W S ε n₀ K`**: replaces the unscaled height `max(|a|, |b|)` by the
   `S`-scaled height `scaledRatHeight S (a / b) = max(|a|, S |b|)` (`S > 0`). Since
   `ptHeight P ≤ scaledPtHeight S P ≤ S · ptHeight P`, the limit of `log(scaledPtHeight S (2ⁿP))/4ⁿ`
   still equals `P.canonicalHeight`. For `n • R = T` (`n ≥ 3`),
   `scaledPtHeight S R ^ 108 ≤ scaledPtHeight S (2 • T) ^ 3 · K · (n₀ · ε) ^ 36`,
   which bounds BOTH `|X_R| ≤ B` and `S · d_R² ≤ B` simultaneously (eliminating large divisors
   of composite denominators automatically).
2. **Local `gcd(dupNum, dupDen)` cap (`liftRoots`, `not_pow_dvd_gcd_of_liftRoots_nil`,
   `dvd_of_dvd_mul_pow_of_not_dvd`)**: sharpens the global resultant divisibility
   `gcd(F(a, b), G(a, b)) ∣ 16 |Δ|` prime by prime using projective Hensel lifting
   (cutting e.g. `19⁶` to `19²` on `Kneg19` twists in `< 60` kernel steps).
3. **General composite-denominator descent (`exists_divisor_sq_of_nsmul_eq`)**: works for ANY
   integral Weierstrass curve `W` (short or general) and ANY positive denominator `q : ℕ`
   (prime or composite), paired with the uniform completed-square sieve `cubicB` / `sieveB`.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open TauTrack.Index11 TauTrack.S48

namespace TauTrack.PrimeLevel

/-! ## 1. `S`-scaled multiplicative naive height and `ScaledDupBounds` -/

/-- The `S`-scaled multiplicative height of a rational number: `max(|num|, S · den)`. -/
def scaledRatHeight (S : ℕ) (q : ℚ) : ℕ := max q.num.natAbs (S * q.den)

theorem scaledRatHeight_pos {S : ℕ} (hS : 0 < S) (q : ℚ) : 0 < scaledRatHeight S q :=
  lt_of_lt_of_le (Nat.mul_pos hS q.den_pos) (le_max_right _ _)

/-- `H_S(u / v) · gcd(u, v) = max(|u|, S · |v|)` for integers `u` and `v ≠ 0`. -/
theorem scaledRatHeight_intCast_div (S : ℕ) (u v : ℤ) (hv : v ≠ 0) :
    scaledRatHeight S ((u : ℚ) / v) * Int.gcd u v = max u.natAbs (S * v.natAbs) := by
  rw [scaledRatHeight, ← Rat.divInt_eq_div, Rat.num_divInt, Rat.den_divInt, Int.gcd_comm v u]
  simp only [hv, ↓reduceIte]
  have h1 : (v.sign * u / (Int.gcd u v : ℤ)).natAbs = u.natAbs / Int.gcd u v := by
    rw [Int.natAbs_ediv_of_dvd, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hv, one_mul]
    · simp
    · exact Dvd.dvd.mul_left (Int.gcd_dvd_left u v) _
  rw [h1, max_mul_of_nonneg _ _ (Nat.zero_le _),
    Nat.div_mul_cancel (Int.gcd_dvd_natAbs_left u v), mul_assoc,
    Nat.div_mul_cancel (Int.gcd_dvd_natAbs_right u v)]

/-- The `S`-scaled multiplicative height of a rational point on an integral Weierstrass model. -/
def scaledPtHeight {W : WeierstrassCurve ℤ} (S : ℕ) : (W.baseChange ℚ).toAffine.Point → ℕ
  | .zero => 1
  | .some x _ _ => scaledRatHeight S x

theorem scaledPtHeight_pos {W : WeierstrassCurve ℤ} {S : ℕ} (hS : 0 < S)
    (P : (W.baseChange ℚ).toAffine.Point) : 0 < scaledPtHeight S P := by
  cases P
  · exact Nat.one_pos
  · exact scaledRatHeight_pos hS _

theorem ptHeight_le_scaledPtHeight {W : WeierstrassCurve ℤ} {S : ℕ} (hS : 0 < S)
    (P : (W.baseChange ℚ).toAffine.Point) : ptHeight P ≤ scaledPtHeight S P := by
  cases P with
  | zero => exact le_rfl
  | some x y h =>
    simp only [ptHeight, scaledPtHeight, ratHeight, scaledRatHeight]
    exact max_le_max le_rfl (Nat.le_mul_of_pos_left x.den hS)

theorem scaledPtHeight_le_mul_ptHeight {W : WeierstrassCurve ℤ} {S : ℕ} (hS : 0 < S)
    (P : (W.baseChange ℚ).toAffine.Point) : scaledPtHeight S P ≤ S * ptHeight P := by
  cases P with
  | zero => simpa [ptHeight, scaledPtHeight] using Nat.succ_le_of_lt hS
  | some x y h =>
    simp only [ptHeight, scaledPtHeight, ratHeight, scaledRatHeight]
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
    exact max_le_max (Nat.le_mul_of_pos_left x.num.natAbs hS) le_rfl

/-- **`H_S(2P) · gcd(F(a, b), G(a, b)) = max(|F(a, b)|, S · |G(a, b)|)`** for `x(P) = a / b`
in lowest terms (including 2-torsion points, where `G = 0`). -/
theorem scaledPtHeight_two_nsmul_some {W : WeierstrassCurve ℤ} (S : ℕ) {x y : ℚ}
    (h : (W.baseChange ℚ).toAffine.Nonsingular x y) :
    scaledPtHeight S (2 • Point.some x y h) * Int.gcd (dupNum W x.num x.den) (dupDen W x.num x.den) =
      max (dupNum W x.num x.den).natAbs (S * (dupDen W x.num x.den).natAbs) := by
  have hb : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hx' : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have heq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    algebraMap_int_eq, eq_intCast] at heq
  have hu : ((dupNum W x.num x.den : ℤ) : ℚ) = x.den ^ 4 *
      (x ^ 4 - (W.baseChange ℚ).b₄ * x ^ 2 - 2 * (W.baseChange ℚ).b₆ * x - (W.baseChange ℚ).b₈) := by
    simp only [dupNum, WeierstrassCurve.baseChange, map_b₄, map_b₆, map_b₈, algebraMap_int_eq,
      eq_intCast]
    push_cast; rw [hx']; ring
  have hv' : ((dupDen W x.num x.den : ℤ) : ℚ) = x.den ^ 4 *
      (4 * x ^ 3 + (W.baseChange ℚ).b₂ * x ^ 2 + 2 * (W.baseChange ℚ).b₄ * x +
        (W.baseChange ℚ).b₆) := by
    simp only [dupDen, WeierstrassCurve.baseChange, map_b₂, map_b₄, map_b₆, algebraMap_int_eq,
      eq_intCast]
    push_cast; rw [hx']; ring
  have hψ : ((dupDen W x.num x.den : ℤ) : ℚ) =
      x.den ^ 4 * (y - (W.baseChange ℚ).toAffine.negY x y) ^ 2 := by
    rw [hv']
    simp only [negY, WeierstrassCurve.baseChange, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, algebraMap_int_eq, eq_intCast]
    linear_combination (-4 * (x.den : ℚ) ^ 4) * heq
  rw [two_nsmul]
  by_cases hy : y = (W.baseChange ℚ).toAffine.negY x y
  · have hv : dupDen W x.num x.den = 0 := by
      have : ((dupDen W x.num x.den : ℤ) : ℚ) = 0 := by rw [hψ, ← hy]; ring
      exact_mod_cast this
    rw [Point.add_self_of_Y_eq hy, hv]
    simp [scaledPtHeight]
  · have hv : dupDen W x.num x.den ≠ 0 := by
      intro h0
      have : ((dupDen W x.num x.den : ℤ) : ℚ) = 0 := by rw [h0]; rfl
      rw [hψ] at this
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hb (pow_eq_zero_iff (by norm_num) |>.mp h1)
      · exact hy (sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h1))
    have hrep := Point.xRep_add_self_of_Y_ne h hy
    rw [Point.add_self_of_Y_ne hy, Point.xRep_some] at hrep
    have hx2 := congrFun hrep 0
    simp only [Matrix.cons_val_zero] at hx2
    rw [Point.add_self_of_Y_ne hy, scaledPtHeight, hx2, ← scaledRatHeight_intCast_div S _ _ hv,
      hu, hv', mul_div_mul_left _ _ (pow_ne_zero 4 hb)]

/-- **Explicit `S`-scaled duplication bounds** for an integral Weierstrass equation `W`:
`gcd(F(a, b), G(a, b)) ∣ ε`, `a⁴ + (S b)⁴ ≤ n₀ · max(|F|, S |G|)`, and
`max(|F|, S |G|) ≤ K · max(|a|, S |b|)⁴`. -/
structure ScaledDupBounds (W : WeierstrassCurve ℤ) (S ε n₀ K : ℕ) : Prop where
  S_pos : 0 < S
  ε_pos : 0 < ε
  gcd_dvd : ∀ a b : ℤ, IsCoprime a b → Int.gcd (dupNum W a b) (dupDen W a b) ∣ ε
  le_max : ∀ a b : ℤ, 0 < b →
    a ^ 4 + ((S : ℤ) * b) ^ 4 ≤ (n₀ : ℤ) * max |dupNum W a b| ((S : ℤ) * |dupDen W a b|)
  max_le : ∀ a b : ℤ,
    max |dupNum W a b| ((S : ℤ) * |dupDen W a b|) ≤ (K : ℤ) * max |a| ((S : ℤ) * |b|) ^ 4

namespace ScaledDupBounds

variable {W : WeierstrassCurve ℤ} {S ε n₀ K : ℕ} (hW : ScaledDupBounds W S ε n₀ K)
include hW

theorem n₀_pos : 0 < n₀ := by
  rcases Nat.eq_zero_or_pos n₀ with rfl | h
  · have h1 := hW.le_max 0 1 one_pos
    have hS : (1 : ℤ) ≤ S := by exact_mod_cast hW.S_pos
    have : (0 : ℤ) < ((S : ℤ) * 1) ^ 4 := by positivity
    norm_num at h1
    linarith
  · exact h

theorem K_pos : 0 < K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · have := hW.max_le 1 0
    simp [dupNum, dupDen] at this
  · exact h

/-- `H_S(P)⁴ ≤ n₀ ε · H_S(2P)` for every rational point `P`. -/
theorem scaledPtHeight_pow_four_le (P : (W.baseChange ℚ).toAffine.Point) :
    scaledPtHeight S P ^ 4 ≤ n₀ * ε * scaledPtHeight S (2 • P) := by
  rcases P with _ | ⟨x, y, h⟩
  · have h0 : (2 : ℕ) • (Point.zero : (W.baseChange ℚ).toAffine.Point) = Point.zero :=
      nsmul_zero 2
    rw [h0]
    simpa [scaledPtHeight] using Nat.succ_le_of_lt (Nat.mul_pos hW.n₀_pos hW.ε_pos)
  · have key := scaledPtHeight_two_nsmul_some S h
    set u := dupNum W x.num x.den
    set v := dupDen W x.num x.den
    have hg := hW.gcd_dvd x.num x.den (Rat.isCoprime_num_den x)
    have hgle : Int.gcd u v ≤ ε := Nat.le_of_dvd hW.ε_pos hg
    have harch := hW.le_max x.num x.den (by exact_mod_cast x.den_pos)
    have hmax : ((max u.natAbs (S * v.natAbs) : ℕ) : ℤ) = max |u| ((S : ℤ) * |v|) := by
      rw [Nat.cast_max, Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs]
    have hH : ((scaledPtHeight S (Point.some x y h) ^ 4 : ℕ) : ℤ) ≤
        x.num ^ 4 + ((S : ℤ) * (x.den : ℤ)) ^ 4 := by
      simp only [scaledPtHeight, scaledRatHeight]
      rw [Nat.cast_pow, Nat.cast_max, Nat.cast_mul, Int.natCast_natAbs]
      rcases max_cases |x.num| ((S : ℤ) * (x.den : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · have : |x.num| ^ 4 = x.num ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
        rw [this]
        exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    have : ((scaledPtHeight S (Point.some x y h) ^ 4 : ℕ) : ℤ) ≤
        ((n₀ * ε * scaledPtHeight S (2 • Point.some x y h) : ℕ) : ℤ) := by
      calc ((scaledPtHeight S (Point.some x y h) ^ 4 : ℕ) : ℤ)
          ≤ x.num ^ 4 + ((S : ℤ) * (x.den : ℤ)) ^ 4 := hH
        _ ≤ n₀ * max |u| ((S : ℤ) * |v|) := harch
        _ = ((n₀ * (scaledPtHeight S (2 • Point.some x y h) * Int.gcd u v) : ℕ) : ℤ) := by
            rw [key, Nat.cast_mul, hmax]
        _ ≤ ((n₀ * ε * scaledPtHeight S (2 • Point.some x y h) : ℕ) : ℤ) := by
            apply Int.ofNat_le.mpr
            calc n₀ * (scaledPtHeight S (2 • Point.some x y h) * Int.gcd u v)
                ≤ n₀ * (scaledPtHeight S (2 • Point.some x y h) * ε) := by gcongr
              _ = n₀ * ε * scaledPtHeight S (2 • Point.some x y h) := by ring
    exact_mod_cast this

/-- `H_S(2P) ≤ K · H_S(P)⁴` for every rational point `P`. -/
theorem scaledPtHeight_two_nsmul_le (P : (W.baseChange ℚ).toAffine.Point) :
    scaledPtHeight S (2 • P) ≤ K * scaledPtHeight S P ^ 4 := by
  rcases P with _ | ⟨x, y, h⟩
  · have h0 : (2 : ℕ) • (Point.zero : (W.baseChange ℚ).toAffine.Point) = Point.zero :=
      nsmul_zero 2
    rw [h0]
    simpa [scaledPtHeight] using Nat.succ_le_of_lt hW.K_pos
  · have key := scaledPtHeight_two_nsmul_some S h
    set u := dupNum W x.num x.den
    set v := dupDen W x.num x.den
    have hg := hW.gcd_dvd x.num x.den (Rat.isCoprime_num_den x)
    have hgpos : 0 < Int.gcd u v := Nat.pos_of_dvd_of_pos hg hW.ε_pos
    have hup := hW.max_le x.num x.den
    have hmax : ((max u.natAbs (S * v.natAbs) : ℕ) : ℤ) = max |u| ((S : ℤ) * |v|) := by
      rw [Nat.cast_max, Nat.cast_mul, Int.natCast_natAbs, Int.natCast_natAbs]
    have hH : ((scaledPtHeight S (Point.some x y h) : ℕ) : ℤ) =
        max |x.num| ((S : ℤ) * |(x.den : ℤ)|) := by
      simp only [scaledPtHeight, scaledRatHeight]
      rw [Nat.cast_max, Nat.cast_mul, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg _)]
    have : ((scaledPtHeight S (2 • Point.some x y h) : ℕ) : ℤ) ≤
        ((K * scaledPtHeight S (Point.some x y h) ^ 4 : ℕ) : ℤ) := by
      calc ((scaledPtHeight S (2 • Point.some x y h) : ℕ) : ℤ)
          ≤ ((scaledPtHeight S (2 • Point.some x y h) * Int.gcd u v : ℕ) : ℤ) :=
            Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ hgpos)
        _ = max |u| ((S : ℤ) * |v|) := by rw [key, hmax]
        _ ≤ K * max |x.num| ((S : ℤ) * |(x.den : ℤ)|) ^ 4 := hup
        _ = ((K * scaledPtHeight S (Point.some x y h) ^ 4 : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_pow, hH]
    exact_mod_cast this

theorem four_mul_log_le (P : (W.baseChange ℚ).toAffine.Point) :
    4 * Real.log (scaledPtHeight S P) ≤
      Real.log (scaledPtHeight S (2 • P)) + Real.log (n₀ * ε) := by
  have h1 : (0 : ℝ) < scaledPtHeight S P := by exact_mod_cast scaledPtHeight_pos hW.S_pos P
  have h2 : (0 : ℝ) < scaledPtHeight S (2 • P) := by
    exact_mod_cast scaledPtHeight_pos hW.S_pos ((2 : ℕ) • P)
  have h3 : (0 : ℝ) < (n₀ : ℝ) * ε := by exact_mod_cast Nat.mul_pos hW.n₀_pos hW.ε_pos
  have h' : (scaledPtHeight S P : ℝ) ^ 4 ≤ n₀ * ε * scaledPtHeight S (2 • P) := by
    exact_mod_cast hW.scaledPtHeight_pow_four_le P
  have := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_mul h3.ne' h2.ne'] at this
  push_cast at this
  linarith

theorem log_two_nsmul_le (P : (W.baseChange ℚ).toAffine.Point) :
    Real.log (scaledPtHeight S (2 • P)) ≤
      4 * Real.log (scaledPtHeight S P) + Real.log K := by
  have h1 : (0 : ℝ) < scaledPtHeight S P := by exact_mod_cast scaledPtHeight_pos hW.S_pos P
  have h2 : (0 : ℝ) < scaledPtHeight S (2 • P) := by
    exact_mod_cast scaledPtHeight_pos hW.S_pos ((2 : ℕ) • P)
  have h3 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hW.K_pos
  have h' : (scaledPtHeight S (2 • P) : ℝ) ≤ K * scaledPtHeight S P ^ 4 := by
    exact_mod_cast hW.scaledPtHeight_two_nsmul_le P
  have := Real.log_le_log h2 h'
  rw [Real.log_mul h3.ne' (by positivity), Real.log_pow] at this
  push_cast at this
  linarith

omit hW in
private theorem tendsto_log_scaledPtHeight_div_four_pow [(W.baseChange ℚ).IsElliptic]
    (hS : 0 < S) (P : (W.baseChange ℚ).toAffine.Point) :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (scaledPtHeight S ((2 ^ m) • P)) / 4 ^ m)
      Filter.atTop (nhds P.canonicalHeight) := by
  have hlo : ∀ m : ℕ, ((2 ^ m) • P).naiveHeight / 4 ^ m ≤
      Real.log (scaledPtHeight S ((2 ^ m) • P)) / 4 ^ m := fun m ↦ by
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [naiveHeight_eq_log_ptHeight]
    exact Real.log_le_log (by exact_mod_cast ptHeight_pos _)
      (by exact_mod_cast ptHeight_le_scaledPtHeight hS _)
  have hhi : ∀ m : ℕ, Real.log (scaledPtHeight S ((2 ^ m) • P)) / 4 ^ m ≤
      ((2 ^ m) • P).naiveHeight / 4 ^ m + Real.log S / 4 ^ m := fun m ↦ by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [naiveHeight_eq_log_ptHeight]
    have h1 : (0 : ℝ) < ptHeight ((2 ^ m) • P) := by exact_mod_cast ptHeight_pos _
    have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
    have hle : (scaledPtHeight S ((2 ^ m) • P) : ℝ) ≤ S * ptHeight ((2 ^ m) • P) := by
      exact_mod_cast scaledPtHeight_le_mul_ptHeight hS _
    have := Real.log_le_log (by exact_mod_cast scaledPtHeight_pos hS _) hle
    rw [Real.log_mul hS0.ne' h1.ne'] at this
    linarith
  have hzero : Filter.Tendsto (fun m : ℕ ↦ Real.log S / (4 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ ((1 / 4 : ℝ)) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [div_eq_mul_inv, inv_pow, one_div] using hpow.const_mul (Real.log S)
  have ht_hi : Filter.Tendsto
      (fun m : ℕ ↦ ((2 ^ m) • P).naiveHeight / 4 ^ m + Real.log S / 4 ^ m)
      Filter.atTop (nhds P.canonicalHeight) := by
    simpa [add_zero] using P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow.add hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow ht_hi hlo hhi

theorem log_sub_le_canonicalHeight [(W.baseChange ℚ).IsElliptic]
    (P : (W.baseChange ℚ).toAffine.Point) :
    Real.log (scaledPtHeight S P) - Real.log (n₀ * ε) / 3 ≤ P.canonicalHeight := by
  set C : ℝ := Real.log (n₀ * ε)
  have hC0 : 0 ≤ C := by
    apply Real.log_nonneg
    have : 1 ≤ n₀ * ε := Nat.mul_pos hW.n₀_pos hW.ε_pos
    exact_mod_cast this
  have key : ∀ m : ℕ, Real.log (scaledPtHeight S P) - C / 3 * (1 - (1 / 4) ^ m) ≤
      Real.log (scaledPtHeight S ((2 ^ m) • P)) * (1 / 4) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hW.four_mul_log_le ((2 ^ m) • P)
      have ht : (0 : ℝ) < (1 / 4) ^ m := by positivity
      have h2 : (2 ^ (m + 1)) • P = 2 • ((2 ^ m) • P) := by rw [smul_smul, pow_succ']
      rw [h2, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h ht.le]
  refine ge_of_tendsto' (tendsto_log_scaledPtHeight_div_four_pow hW.S_pos P) fun m ↦ ?_
  have ht : (0 : ℝ) ≤ (1 / 4) ^ m := by positivity
  calc Real.log (scaledPtHeight S P) - C / 3
      ≤ Real.log (scaledPtHeight S P) - C / 3 * (1 - (1 / 4) ^ m) := by nlinarith
    _ ≤ Real.log (scaledPtHeight S ((2 ^ m) • P)) * (1 / 4) ^ m := key m
    _ = Real.log (scaledPtHeight S ((2 ^ m) • P)) / 4 ^ m := by
        rw [one_div, inv_pow, div_eq_mul_inv]

theorem canonicalHeight_le_log_add [(W.baseChange ℚ).IsElliptic]
    (P : (W.baseChange ℚ).toAffine.Point) :
    P.canonicalHeight ≤ Real.log (scaledPtHeight S P) + Real.log K / 3 := by
  set C : ℝ := Real.log K
  have hC0 : 0 ≤ C := by
    apply Real.log_nonneg
    exact_mod_cast hW.K_pos
  have key : ∀ m : ℕ, Real.log (scaledPtHeight S ((2 ^ m) • P)) * (1 / 4) ^ m ≤
      Real.log (scaledPtHeight S P) + C / 3 * (1 - (1 / 4) ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hW.log_two_nsmul_le ((2 ^ m) • P)
      have ht : (0 : ℝ) < (1 / 4) ^ m := by positivity
      have h2 : (2 ^ (m + 1)) • P = 2 • ((2 ^ m) • P) := by rw [smul_smul, pow_succ']
      rw [h2, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h ht.le]
  refine le_of_tendsto' (tendsto_log_scaledPtHeight_div_four_pow hW.S_pos P) fun m ↦ ?_
  have ht : (0 : ℝ) ≤ (1 / 4) ^ m := by positivity
  calc Real.log (scaledPtHeight S ((2 ^ m) • P)) / 4 ^ m
      = Real.log (scaledPtHeight S ((2 ^ m) • P)) * (1 / 4) ^ m := by
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ Real.log (scaledPtHeight S P) + C / 3 * (1 - (1 / 4) ^ m) := key m
    _ ≤ Real.log (scaledPtHeight S P) + C / 3 := by nlinarith

/-- **General `S`-scaled height bound for any divisor `R` of `T`**: if `n • R = T` with `n ≥ 3`,
then `H_S(R)¹⁰⁸ ≤ H_S(2T)³ · K · (n₀ ε)³⁶` (with no integrality assumption on `R` or `2T`). -/
theorem pow_le_of_nsmul_eq [(W.baseChange ℚ).IsElliptic]
    {T R : (W.baseChange ℚ).toAffine.Point} {n : ℕ} (hn : 3 ≤ n) (hR : n • R = T) :
    scaledPtHeight S R ^ 108 ≤ scaledPtHeight S (2 • T) ^ 3 * K * (n₀ * ε) ^ 36 := by
  have hlo := hW.log_sub_le_canonicalHeight R
  have hup := hW.canonicalHeight_le_log_add (2 • T)
  have h1 : T.canonicalHeight = (n : ℝ) ^ 2 * R.canonicalHeight := by
    rw [← hR, Point.canonicalHeight_nsmul]
  have h2 : (2 • T).canonicalHeight = 4 * T.canonicalHeight := Point.canonicalHeight_two_nsmul T
  have h0 : 0 ≤ R.canonicalHeight := Point.canonicalHeight_nonneg R
  have hn' : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [h2, h1] at hup
  set m : ℕ := scaledPtHeight S R
  set M : ℕ := scaledPtHeight S (2 • T)
  have hm : (0 : ℝ) < m := by exact_mod_cast scaledPtHeight_pos hW.S_pos R
  have hM : (0 : ℝ) < M := by exact_mod_cast scaledPtHeight_pos hW.S_pos ((2 : ℕ) • T)
  have hK : (0 : ℝ) < K := by exact_mod_cast hW.K_pos
  have hne : (0 : ℝ) < (n₀ : ℝ) * ε := by exact_mod_cast Nat.mul_pos hW.n₀_pos hW.ε_pos
  have key : 108 * Real.log m ≤ 3 * Real.log M + Real.log K + 36 * Real.log (n₀ * ε) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') h0]
  have hlog : Real.log ((m : ℝ) ^ 108) ≤ Real.log ((M : ℝ) ^ 3 * K * ((n₀ : ℝ) * ε) ^ 36) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hK.ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast this

/-- Convenience wrapper yielding `scaledPtHeight S R ≤ B` from a single numeric inequality. -/
theorem le_of_nsmul_eq [(W.baseChange ℚ).IsElliptic]
    {T R : (W.baseChange ℚ).toAffine.Point} {n B : ℕ} (hn : 3 ≤ n) (hR : n • R = T)
    (hB : scaledPtHeight S (2 • T) ^ 3 * K * (n₀ * ε) ^ 36 < (B + 1) ^ 108) :
    scaledPtHeight S R ≤ B := by
  have hlt : scaledPtHeight S R ^ 108 < (B + 1) ^ 108 :=
    lt_of_le_of_lt (hW.pow_le_of_nsmul_eq hn hR) hB
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.succ_le_of_lt hgt) 108) hlt

end ScaledDupBounds

/-! ## 2. Projective Hensel local `gcd(dupNum, dupDen)` cap -/

/-- `dupNum W x 1` evaluated at `x : ℕ`, for computable local checks. -/
def dupNum1 (b₄ b₆ b₈ : ℤ) (x : ℕ) : ℤ :=
  (x : ℤ) ^ 4 - b₄ * (x : ℤ) ^ 2 - 2 * b₆ * (x : ℤ) - b₈

/-- `dupDen W x 1` evaluated at `x : ℕ`, for computable local checks. -/
def dupDen1 (b₂ b₄ b₆ : ℤ) (x : ℕ) : ℤ :=
  4 * (x : ℤ) ^ 3 + b₂ * (x : ℤ) ^ 2 + 2 * b₄ * (x : ℤ) + b₆

/-- Projective Hensel lifting of common roots of `(dupNum W x 1, dupDen W x 1)` modulo `p ^ k`. -/
def liftRoots (b₂ b₄ b₆ b₈ : ℤ) (p : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 =>
    let prev := liftRoots b₂ b₄ b₆ b₈ p k
    let pk := p ^ k
    let pk1 : ℤ := (p ^ (k + 1) : ℕ)
    prev.flatMap fun r ↦
      (List.range p).filterMap fun t ↦
        let x := r + t * pk
        if dupNum1 b₄ b₆ b₈ x % pk1 == 0 && dupDen1 b₂ b₄ b₆ x % pk1 == 0 then some x else none

private theorem dupNum_one_mod {W : WeierstrassCurve ℤ} {x y m : ℤ} (h : x ≡ y [ZMOD m]) :
    dupNum W x 1 ≡ dupNum W y 1 [ZMOD m] := by
  simp only [dupNum, mul_one, one_pow]
  exact (((h.pow 4).sub ((Int.ModEq.refl W.b₄).mul (h.pow 2))).sub
    ((Int.ModEq.refl (2 * W.b₆)).mul h)).sub (Int.ModEq.refl W.b₈)

private theorem dupDen_one_mod {W : WeierstrassCurve ℤ} {x y m : ℤ} (h : x ≡ y [ZMOD m]) :
    dupDen W x 1 ≡ dupDen W y 1 [ZMOD m] := by
  simp only [dupDen, one_mul, mul_one, one_pow]
  exact ((((Int.ModEq.refl 4).mul (h.pow 3)).add ((Int.ModEq.refl W.b₂).mul (h.pow 2))).add
    ((Int.ModEq.refl (2 * W.b₄)).mul h)).add (Int.ModEq.refl W.b₆)

private theorem dupNum1_eq (W : WeierstrassCurve ℤ) (x : ℕ) :
    dupNum1 W.b₄ W.b₆ W.b₈ x = dupNum W (x : ℤ) 1 := by
  simp only [dupNum1, dupNum, mul_one, one_pow]

private theorem dupDen1_eq (W : WeierstrassCurve ℤ) (x : ℕ) :
    dupDen1 W.b₂ W.b₄ W.b₆ x = dupDen W (x : ℤ) 1 := by
  simp only [dupDen1, dupDen, one_mul, mul_one, one_pow]

private theorem mem_liftRoots_of_dvd (W : WeierstrassCurve ℤ) {p : ℕ} (hp : 0 < p) :
    ∀ (k : ℕ) (x : ℤ),
      ((p ^ k : ℕ) : ℤ) ∣ dupNum W x 1 →
      ((p ^ k : ℕ) : ℤ) ∣ dupDen W x 1 →
      (x % ((p ^ k : ℕ) : ℤ)).toNat ∈ liftRoots W.b₂ W.b₄ W.b₆ W.b₈ p k
  | 0, x, _, _ => by simp [liftRoots]
  | k + 1, x, hF, hG => by
    have hpk_pos : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos hp k
    have hpk1_pos : (0 : ℤ) < (p ^ (k + 1) : ℕ) := by exact_mod_cast pow_pos hp (k + 1)
    have hdvd_pk : ((p ^ k : ℕ) : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast pow_dvd_pow p (Nat.le_succ k)
    have hih := mem_liftRoots_of_dvd W hp k x (hdvd_pk.trans hF) (hdvd_pk.trans hG)
    set r : ℕ := (x % ((p ^ k : ℕ) : ℤ)).toNat
    set x' : ℕ := (x % ((p ^ (k + 1) : ℕ) : ℤ)).toNat
    have hx'_nonneg : 0 ≤ x % ((p ^ (k + 1) : ℕ) : ℤ) := Int.emod_nonneg x hpk1_pos.ne'
    have hx'_coe : (x' : ℤ) = x % ((p ^ (k + 1) : ℕ) : ℤ) := Int.toNat_of_nonneg hx'_nonneg
    have hx'_lt : x' < p ^ (k + 1) := by
      have hlt := Int.emod_lt_of_pos x hpk1_pos
      omega
    have hr_nonneg : 0 ≤ x % ((p ^ k : ℕ) : ℤ) := Int.emod_nonneg x hpk_pos.ne'
    have hr_coe : (r : ℤ) = x % ((p ^ k : ℕ) : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hx'_mod_pk : x' % p ^ k = r := by
      apply Int.ofNat.inj
      simp only [Int.ofNat_eq_natCast]
      rw [Int.natCast_mod, hx'_coe, hr_coe]
      exact Int.emod_emod_of_dvd x hdvd_pk
    set t : ℕ := x' / p ^ k
    have ht_lt : t < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp k)]
      simpa [pow_succ'] using hx'_lt
    have hx'_eq : r + t * p ^ k = x' := by
      rw [← hx'_mod_pk, mul_comm, Nat.mod_add_div]
    have hmod_x' : (x' : ℤ) ≡ x [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
      rw [hx'_coe]
      exact Int.mod_modEq x _
    have hFx' : dupNum1 W.b₄ W.b₆ W.b₈ x' % ((p ^ (k + 1) : ℕ) : ℤ) = 0 := by
      rw [dupNum1_eq]
      exact Int.emod_eq_zero_of_dvd
        (((Int.modEq_zero_iff_dvd.mp ((dupNum_one_mod hmod_x').trans
          (Int.modEq_zero_iff_dvd.mpr hF)))))
    have hGx' : dupDen1 W.b₂ W.b₄ W.b₆ x' % ((p ^ (k + 1) : ℕ) : ℤ) = 0 := by
      rw [dupDen1_eq]
      exact Int.emod_eq_zero_of_dvd
        (((Int.modEq_zero_iff_dvd.mp ((dupDen_one_mod hmod_x').trans
          (Int.modEq_zero_iff_dvd.mpr hG)))))
    rw [liftRoots, List.mem_flatMap]
    refine ⟨r, hih, List.mem_filterMap.mpr ⟨t, List.mem_range.mpr ht_lt, ?_⟩⟩
    simp only [hx'_eq, hFx', hGx', beq_self_eq_true, Bool.and_self, ↓reduceIte]

/-- **Local `gcd` cap from empty Hensel root list**: if `liftRoots W.b₂ W.b₄ W.b₆ W.b₈ p k = []`
for a prime `p` and `k ≥ 1`, then `p ^ k ∤ gcd(dupNum W a b, dupDen W a b)` for ALL coprime
`(a, b)`. Note that `p ∣ b` is ruled out unconditionally since `dupNum W a b ≡ a⁴ ≢ 0 (mod p)`. -/
theorem not_pow_dvd_gcd_of_liftRoots_nil (W : WeierstrassCurve ℤ) {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k)
    (hchk : liftRoots W.b₂ W.b₄ W.b₆ W.b₈ p k = [])
    {a b : ℤ} (hab : IsCoprime a b) :
    ¬ (p ^ k ∣ Int.gcd (dupNum W a b) (dupDen W a b)) := by
  intro hd
  have hF : ((p ^ k : ℕ) : ℤ) ∣ dupNum W a b :=
    (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_left _ _)
  have hG : ((p ^ k : ℕ) : ℤ) ∣ dupDen W a b :=
    (Int.natCast_dvd_natCast.mpr hd).trans (Int.gcd_dvd_right _ _)
  by_cases hpb : (p : ℤ) ∣ b
  · -- `p ∣ b` implies `p ∣ dupNum W a b` ⇒ `p ∣ a⁴` ⇒ `p ∣ a`, contradicting `IsCoprime a b`.
    have hp_pk : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self p hk.ne'
    have hpF : (p : ℤ) ∣ dupNum W a b := hp_pk.trans hF
    have hpa4 : (p : ℤ) ∣ a ^ 4 := by
      obtain ⟨c, hc⟩ := hpb
      have : a ^ 4 = dupNum W a b + (W.b₄ * a ^ 2 * b + 2 * W.b₆ * a * b ^ 2 + W.b₈ * b ^ 3) * b := by
        simp only [dupNum]; ring
      rw [this]
      exact dvd_add hpF (dvd_mul_of_dvd_right ⟨c, hc⟩ _)
    have hpa : (p : ℤ) ∣ a := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpa4
    obtain ⟨s, t, hst⟩ := hab
    have hp1 : (p : ℤ) ∣ 1 := hst ▸ dvd_add (hpa.mul_left s) (hpb.mul_left t)
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one hp1)
  · -- `¬ p ∣ b`, so `b` is coprime to `p ^ k`: choose `u` with `u * b ≡ 1 (mod p ^ k)`.
    have hcop_bp : IsCoprime b (p : ℤ) :=
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hpb).symm
    have hcop_bpk : IsCoprime b ((p ^ k : ℕ) : ℤ) := by
      simpa [Int.cast_pow] using hcop_bp.pow_right (n := k)
    obtain ⟨u, v, huv⟩ := hcop_bpk
    set x : ℤ := u * a
    have hub : u * b ≡ 1 [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨v, by linear_combination -huv⟩
    have hF_hom : u ^ 4 * dupNum W a b = dupNum W x (u * b) := by
      simp only [dupNum, x]; ring
    have hG_hom : u ^ 4 * dupDen W a b = dupDen W x (u * b) := by
      simp only [dupDen, x]; ring
    have hF_mod : dupNum W x (u * b) ≡ dupNum W x 1 [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      simp only [dupNum]
      exact ((((Int.ModEq.refl (x ^ 4)).sub ((Int.ModEq.refl (W.b₄ * x ^ 2)).mul (hub.pow 2))).sub
        ((Int.ModEq.refl (2 * W.b₆ * x)).mul (hub.pow 3))).sub
        ((Int.ModEq.refl W.b₈).mul (hub.pow 4)))
    have hG_mod : dupDen W x (u * b) ≡ dupDen W x 1 [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      simp only [dupDen]
      exact hub.mul ((((Int.ModEq.refl (4 * x ^ 3)).add ((Int.ModEq.refl (W.b₂ * x ^ 2)).mul hub)).add
        ((Int.ModEq.refl (2 * W.b₄ * x)).mul (hub.pow 2))).add
        ((Int.ModEq.refl W.b₆).mul (hub.pow 3)))
    have hFx : ((p ^ k : ℕ) : ℤ) ∣ dupNum W x 1 :=
      Int.modEq_zero_iff_dvd.mp <|
        hF_mod.symm.trans (Int.modEq_zero_iff_dvd.mpr (hF_hom ▸ hF.mul_left (u ^ 4)))
    have hGx : ((p ^ k : ℕ) : ℤ) ∣ dupDen W x 1 :=
      Int.modEq_zero_iff_dvd.mp <|
        hG_mod.symm.trans (Int.modEq_zero_iff_dvd.mpr (hG_hom ▸ hG.mul_left (u ^ 4)))
    have hmem := mem_liftRoots_of_dvd W hp.pos k x hFx hGx
    rw [hchk] at hmem
    exact List.not_mem_nil hmem

/-- **One-step prime-power peeling**: if `g ∣ ε · p ^ e`, `p ^ k ∣ ε`, and `¬ p ^ (k + 1) ∣ g`,
then `g ∣ ε`. Apply once per prime whose exponent in `16 |Δ|` exceeds the local cap. -/
theorem dvd_of_dvd_mul_pow_of_not_dvd {g ε p e k : ℕ} (hp : p.Prime)
    (hε : ε ≠ 0) (hk : p ^ k ∣ ε) (h : g ∣ ε * p ^ e) (hnot : ¬ p ^ (k + 1) ∣ g) :
    g ∣ ε := by
  have hpe_ne : ε * p ^ e ≠ 0 := mul_ne_zero hε (pow_ne_zero e hp.ne_zero)
  have hg_ne : g ≠ 0 := fun h0 ↦ hpe_ne (zero_dvd_iff.mp (h0 ▸ h))
  rw [← Nat.factorization_le_iff_dvd hg_ne hε]
  intro q
  rcases eq_or_ne q p with rfl | hqp
  · have hg_le : g.factorization q ≤ k := by
      by_contra hgt
      push Not at hgt
      exact hnot ((hp.pow_dvd_iff_le_factorization hg_ne).mpr hgt)
    have hk_le : k ≤ ε.factorization q := (hp.pow_dvd_iff_le_factorization hε).mp hk
    exact hg_le.trans hk_le
  · have hle := (Nat.factorization_le_iff_dvd hg_ne hpe_ne).mpr h q
    rw [Nat.factorization_mul hε (pow_ne_zero e hp.ne_zero), Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_apply, ite_eq_right (fun h ↦ absurd h.symm hqp),
      add_zero] at hle
    exact hle

/-! ## 3. General composite-denominator descent & completed-square sieve -/

/-- The `q`-scaled integral model `⟨q a₁, q² a₂, q³ a₃, q⁴ a₄, q⁶ a₆⟩` of any integral curve `W`. -/
abbrev scaledModel (W : WeierstrassCurve ℤ) (q : ℕ) : WeierstrassCurve ℤ :=
  ⟨(q : ℤ) * W.a₁, (q : ℤ) ^ 2 * W.a₂, (q : ℤ) ^ 3 * W.a₃,
    (q : ℤ) ^ 4 * W.a₄, (q : ℤ) ^ 6 * W.a₆⟩

private theorem scaledModel_Δ (W : WeierstrassCurve ℤ) (q : ℕ) :
    (scaledModel W q).Δ = (q : ℤ) ^ 12 * W.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private theorem isElliptic_scaledModel {W : WeierstrassCurve ℤ} {q : ℕ} (hq : q ≠ 0)
    (hE : (W.baseChange ℚ).IsElliptic) : ((scaledModel W q).baseChange ℚ).IsElliptic := by
  have hΔ0 : (W.Δ : ℚ) ≠ 0 := by
    have hu : IsUnit ((W.baseChange ℚ).Δ) := (isElliptic_iff _).mp hE
    rw [WeierstrassCurve.baseChange, map_Δ, isUnit_iff_ne_zero] at hu
    simpa using hu
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, scaledModel_Δ]
  push_cast
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 12 (Nat.cast_ne_zero.mpr hq)) hΔ0)

private def scaleVarChange (q : ℕ) (hq : q ≠ 0) : VariableChange ℚ :=
  ⟨Units.mk0 ((q : ℚ)⁻¹) (inv_ne_zero (Nat.cast_ne_zero.mpr hq)), 0, 0, 0⟩

private theorem scaleVarChange_smul (W : WeierstrassCurve ℤ) {q : ℕ} (hq : q ≠ 0) :
    scaleVarChange q hq • (W.baseChange ℚ) = (scaledModel W q).baseChange ℚ := by
  ext <;>
    simp only [scaleVarChange, scaledModel, WeierstrassCurve.baseChange, variableChange_a₁,
      variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆, map_a₁, map_a₂,
      map_a₃, map_a₄, map_a₆, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, map_mul,
      map_pow, algebraMap_int_eq, eq_intCast, Int.cast_natCast] <;>
    ring

/-- **On any integral Weierstrass model `W`, the `x`-denominator of every rational point is a
square**: `x.den = d²` for some `d > 0`. -/
theorem exists_den_eq_sq_of_nonsingular (W : WeierstrassCurve ℤ) {x y : ℚ}
    (h : (W.baseChange ℚ).toAffine.Nonsingular x y) :
    ∃ d : ℕ, 0 < d ∧ x.den = d ^ 2 := by
  have heq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    algebraMap_int_eq, eq_intCast] at heq
  set a : ℤ := x.num
  set b : ℕ := x.den
  set c : ℤ := y.num
  set e : ℕ := y.den
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have he0 : (e : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hx : x = (a : ℚ) / b := (Rat.num_div_den x).symm
  have hy : y = (c : ℚ) / e := (Rat.num_div_den y).symm
  -- Clear denominators by multiplying by `b^3 * e^2`:
  have hZ : (b : ℤ) ^ 3 * c ^ 2 + W.a₁ * a * (b : ℤ) ^ 2 * c * (e : ℤ) +
      W.a₃ * (b : ℤ) ^ 3 * c * (e : ℤ) =
      (e : ℤ) ^ 2 * (a ^ 3 + W.a₂ * a ^ 2 * (b : ℤ) + W.a₄ * a * (b : ℤ) ^ 2 +
        W.a₆ * (b : ℤ) ^ 3) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hx, hy] at heq
    have hmul := congrArg (· * ((b : ℚ) ^ 3 * (e : ℚ) ^ 2)) heq
    field_simp [hb0, he0] at hmul
    linear_combination hmul
  -- Show `2 ∣ b.factorization p` for every prime `p`.
  have heven : ∀ p : ℕ, Even (b.factorization p) := by
    intro p
    by_cases hp : p.Prime
    · by_cases hpb : p ∣ b
      · have hcop_ab : Nat.Coprime a.natAbs b := x.reduced
        have hpa : ¬ (p : ℤ) ∣ a := by
          intro hpa
          have h1 : p ∣ a.natAbs := Int.natCast_dvd.mp hpa
          exact hp.not_dvd_one (hcop_ab ▸ Nat.dvd_gcd h1 hpb)
        set R : ℤ := a ^ 3 + W.a₂ * a ^ 2 * (b : ℤ) + W.a₄ * a * (b : ℤ) ^ 2 + W.a₆ * (b : ℤ) ^ 3
        have hpR : ¬ (p : ℤ) ∣ R := by
          intro hR
          have hpbZ : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hpb
          have hpa3 : (p : ℤ) ∣ a ^ 3 := by
            have : a ^ 3 = R - (W.a₂ * a ^ 2 + W.a₄ * a * (b : ℤ) + W.a₆ * (b : ℤ) ^ 2) * (b : ℤ) := by
              simp only [R]; ring
            rw [this]
            exact dvd_sub hR (dvd_mul_of_dvd_right hpbZ _)
          exact hpa ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpa3)
        -- `p ∣ LHS` implies `p ∣ e^2 * R`, hence `p ∣ e`, hence `p ∤ c`.
        have hp_lhs : (p : ℤ) ∣ (b : ℤ) ^ 3 * c ^ 2 + W.a₁ * a * (b : ℤ) ^ 2 * c * (e : ℤ) +
            W.a₃ * (b : ℤ) ^ 3 * c * (e : ℤ) := by
          have hpbZ : (p : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr hpb
          have h1 : (p : ℤ) ∣ (b : ℤ) ^ 3 := dvd_pow hpbZ (by norm_num)
          have h2 : (p : ℤ) ∣ (b : ℤ) ^ 2 := dvd_pow hpbZ (by norm_num)
          exact dvd_add (dvd_add (h1.mul_right _) ((h2.mul_left _).mul_right _ |>.mul_right _))
            ((h1.mul_left _).mul_right _ |>.mul_right _)
        have hpeZ : (p : ℤ) ∣ (e : ℤ) := by
          rw [hZ] at hp_lhs
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_lhs with h1 | h2
          · exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h1
          · exact absurd h2 hpR
        have hpe : p ∣ e := Int.natCast_dvd_natCast.mp hpeZ
        have hpc : ¬ (p : ℤ) ∣ c := by
          intro hpc
          exact hp.not_dvd_one (y.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hpc) hpe)
        set vb : ℕ := b.factorization p
        set ve : ℕ := e.factorization p
        have hvb_pos : 0 < vb := Nat.pos_of_ne_zero (by
          rw [Finsupp.mem_support_iff.symm, Nat.support_factorization]
          exact Nat.mem_primeFactors.mpr ⟨hp, hpb, x.den_nz⟩)
        have hvb_dvd : ((p ^ vb : ℕ) : ℤ) ∣ (b : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd b p)
        have hve_dvd : ((p ^ ve : ℕ) : ℤ) ∣ (e : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd e p)
        -- Helper: `p ^ (2 * ve + 1) ∤ e^2 * R`
        have hnot_rhs : ¬ ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣ (e : ℤ) ^ 2 * R := by
          intro hd
          have h1 : p ^ (2 * ve + 1) ∣ e ^ 2 * R.natAbs := by
            have := Int.natCast_dvd.mp hd
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          have hRne : R.natAbs ≠ 0 := fun h0 ↦ hpR (by
            have : R = 0 := Int.natAbs_eq_zero.mp h0
            rw [this]; exact dvd_zero _)
          have hle := (hp.pow_dvd_iff_le_factorization
            (mul_ne_zero (pow_ne_zero 2 y.den_nz) hRne)).mp h1
          rw [Nat.factorization_mul (pow_ne_zero 2 y.den_nz) hRne, Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
          have hRf : R.natAbs.factorization p = 0 := by
            apply Nat.factorization_eq_zero_of_not_dvd
            intro h2; exact hpR (Int.natCast_dvd.mpr h2)
          change 2 * ve + 1 ≤ 2 * ve + R.natAbs.factorization p at hle
          omega
        -- Step 1: `vb < ve` (if `ve ≤ vb`, then `p^(2*ve+1) ∣ LHS = RHS`).
        have hvb_lt_ve : vb < ve := by
          by_contra hle
          push Not at hle
          have h1 : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 := by
            have : p ^ (2 * ve + 1) ∣ p ^ (3 * vb) := pow_dvd_pow p (by omega)
            have h3 : ((p ^ (3 * vb) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 := by
              rw [mul_comm, pow_mul, Nat.cast_pow]
              exact pow_dvd_pow_of_dvd hvb_dvd 3
            exact (Int.natCast_dvd_natCast.mpr this).trans h3
          have h2 : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 * (e : ℤ) := by
            have : p ^ (2 * ve + 1) ∣ p ^ (2 * vb + ve) := pow_dvd_pow p (by omega)
            have h2b : ((p ^ (2 * vb) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 := by
              rw [mul_comm, pow_mul, Nat.cast_pow]
              exact pow_dvd_pow_of_dvd hvb_dvd 2
            have hmul : ((p ^ (2 * vb + ve) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 * (e : ℤ) := by
              rw [pow_add, Nat.cast_mul]
              exact mul_dvd_mul h2b hve_dvd
            exact (Int.natCast_dvd_natCast.mpr this).trans hmul
          have hlhs : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣
              (b : ℤ) ^ 3 * c ^ 2 + W.a₁ * a * (b : ℤ) ^ 2 * c * (e : ℤ) +
                W.a₃ * (b : ℤ) ^ 3 * c * (e : ℤ) := by
            have ht2 : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣ W.a₁ * a * (b : ℤ) ^ 2 * c * (e : ℤ) := by
              have : W.a₁ * a * (b : ℤ) ^ 2 * c * (e : ℤ) = (W.a₁ * a * c) * ((b : ℤ) ^ 2 * (e : ℤ)) := by ring
              rw [this]; exact h2.mul_left _
            have ht3 : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣ W.a₃ * (b : ℤ) ^ 3 * c * (e : ℤ) := by
              have : W.a₃ * (b : ℤ) ^ 3 * c * (e : ℤ) = (W.a₃ * c * (e : ℤ)) * (b : ℤ) ^ 3 := by ring
              rw [this]; exact h1.mul_left _
            exact dvd_add (dvd_add (h1.mul_right _) ht2) ht3
          rw [hZ] at hlhs
          exact hnot_rhs hlhs
        -- Step 2: `3 * vb = 2 * ve`!
        -- First `3 * vb ≤ 2 * ve` (else `p^(2*ve+1) ∣ LHS = RHS`).
        have hle1 : 3 * vb ≤ 2 * ve := by
          by_contra hgt
          push Not at hgt
          have h1 : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 := by
            have : p ^ (2 * ve + 1) ∣ p ^ (3 * vb) := pow_dvd_pow p (by omega)
            have h3 : ((p ^ (3 * vb) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 := by
              rw [mul_comm, pow_mul, Nat.cast_pow]
              exact pow_dvd_pow_of_dvd hvb_dvd 3
            exact (Int.natCast_dvd_natCast.mpr this).trans h3
          have h2 : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 * (e : ℤ) := by
            have : p ^ (2 * ve + 1) ∣ p ^ (2 * vb + ve) := pow_dvd_pow p (by omega)
            have h2b : ((p ^ (2 * vb) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 := by
              rw [mul_comm, pow_mul, Nat.cast_pow]
              exact pow_dvd_pow_of_dvd hvb_dvd 2
            have hmul : ((p ^ (2 * vb + ve) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 * (e : ℤ) := by
              rw [pow_add, Nat.cast_mul]
              exact mul_dvd_mul h2b hve_dvd
            exact (Int.natCast_dvd_natCast.mpr this).trans hmul
          have hlhs : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣
              (b : ℤ) ^ 3 * c ^ 2 + W.a₁ * a * (b : ℤ) ^ 2 * c * (e : ℤ) +
                W.a₃ * (b : ℤ) ^ 3 * c * (e : ℤ) := by
            have ht2 : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣ W.a₁ * a * (b : ℤ) ^ 2 * c * (e : ℤ) := by
              have : W.a₁ * a * (b : ℤ) ^ 2 * c * (e : ℤ) = (W.a₁ * a * c) * ((b : ℤ) ^ 2 * (e : ℤ)) := by ring
              rw [this]; exact h2.mul_left _
            have ht3 : ((p ^ (2 * ve + 1) : ℕ) : ℤ) ∣ W.a₃ * (b : ℤ) ^ 3 * c * (e : ℤ) := by
              have : W.a₃ * (b : ℤ) ^ 3 * c * (e : ℤ) = (W.a₃ * c * (e : ℤ)) * (b : ℤ) ^ 3 := by ring
              rw [this]; exact h1.mul_left _
            exact dvd_add (dvd_add (h1.mul_right _) ht2) ht3
          rw [hZ] at hlhs
          exact hnot_rhs hlhs
        -- Second `2 * ve ≤ 3 * vb` (else `p^(3*vb+1)` divides RHS and terms 2, 3, hence `b^3 * c^2`).
        have hle2 : 2 * ve ≤ 3 * vb := by
          by_contra hgt
          push Not at hgt
          have h2 : ((p ^ (3 * vb + 1) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 * (e : ℤ) := by
            have : p ^ (3 * vb + 1) ∣ p ^ (2 * vb + ve) := pow_dvd_pow p (by omega)
            have h2b : ((p ^ (2 * vb) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 := by
              rw [mul_comm, pow_mul, Nat.cast_pow]
              exact pow_dvd_pow_of_dvd hvb_dvd 2
            have hmul : ((p ^ (2 * vb + ve) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 * (e : ℤ) := by
              rw [pow_add, Nat.cast_mul]
              exact mul_dvd_mul h2b hve_dvd
            exact (Int.natCast_dvd_natCast.mpr this).trans hmul
          have h3 : ((p ^ (3 * vb + 1) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 * (e : ℤ) := by
            have : p ^ (3 * vb + 1) ∣ p ^ (3 * vb + ve) := pow_dvd_pow p (by omega)
            have h3b : ((p ^ (3 * vb) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 := by
              rw [mul_comm, pow_mul, Nat.cast_pow]
              exact pow_dvd_pow_of_dvd hvb_dvd 3
            have hmul : ((p ^ (3 * vb + ve) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 * (e : ℤ) := by
              rw [pow_add, Nat.cast_mul]
              exact mul_dvd_mul h3b hve_dvd
            exact (Int.natCast_dvd_natCast.mpr this).trans hmul
          have hrhs : ((p ^ (3 * vb + 1) : ℕ) : ℤ) ∣ (e : ℤ) ^ 2 * R := by
            have : p ^ (3 * vb + 1) ∣ p ^ (2 * ve) := pow_dvd_pow p (by omega)
            have h2e : ((p ^ (2 * ve) : ℕ) : ℤ) ∣ (e : ℤ) ^ 2 := by
              rw [mul_comm, pow_mul, Nat.cast_pow]
              exact pow_dvd_pow_of_dvd hve_dvd 2
            exact ((Int.natCast_dvd_natCast.mpr this).trans h2e).mul_right R
          have hb3c2 : ((p ^ (3 * vb + 1) : ℕ) : ℤ) ∣ (b : ℤ) ^ 3 * c ^ 2 := by
            have heq' : (b : ℤ) ^ 3 * c ^ 2 = (e : ℤ) ^ 2 * R -
                (W.a₁ * a * c) * ((b : ℤ) ^ 2 * (e : ℤ)) -
                (W.a₃ * c) * ((b : ℤ) ^ 3 * (e : ℤ)) := by
              linear_combination hZ
            rw [heq']
            exact dvd_sub (dvd_sub hrhs (h2.mul_left _)) (h3.mul_left _)
          have h1 : p ^ (3 * vb + 1) ∣ b ^ 3 * c.natAbs ^ 2 := by
            have := Int.natCast_dvd.mp hb3c2
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          have hcne : c.natAbs ≠ 0 := fun h0 ↦ hpc (by
            have : c = 0 := Int.natAbs_eq_zero.mp h0
            rw [this]; exact dvd_zero _)
          have hle := (hp.pow_dvd_iff_le_factorization
            (mul_ne_zero (pow_ne_zero 3 x.den_nz) (pow_ne_zero 2 hcne))).mp h1
          rw [Nat.factorization_mul (pow_ne_zero 3 x.den_nz) (pow_ne_zero 2 hcne),
            Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
            Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hle
          have hcf : c.natAbs.factorization p = 0 := by
            apply Nat.factorization_eq_zero_of_not_dvd
            intro h2; exact hpc (Int.natCast_dvd.mpr h2)
          change 3 * vb + 1 ≤ 3 * vb + 2 * c.natAbs.factorization p at hle
          omega
        exact ⟨vb / 2, by omega⟩
      · rw [Nat.factorization_eq_zero_of_not_dvd hpb]; exact ⟨0, rfl⟩
    · rw [Nat.factorization_eq_zero_of_not_prime b hp]; exact ⟨0, rfl⟩
  -- Reconstruct `d = ∏ p^(vb/2)` with `b = d^2`.
  let d : ℕ := b.factorization.prod fun p k ↦ p ^ (k / 2)
  have hd_sq : d ^ 2 = b := by
    have h1 : d ^ 2 = b.factorization.prod fun p k ↦ p ^ (2 * (k / 2)) := by
      simp only [d, Finsupp.prod, ← Finset.prod_pow, ← pow_mul, mul_comm 2]
    have h2 : (b.factorization.prod fun p k ↦ p ^ (2 * (k / 2))) =
        b.factorization.prod fun p k ↦ p ^ k := by
      refine Finsupp.prod_congr fun p _ ↦ ?_
      obtain ⟨m, hm⟩ := heven p
      congr 1; omega
    rw [h1, h2]
    exact Nat.prod_factorization_pow_eq_self x.den_nz
  refine ⟨d, ?_, hd_sq.symm⟩
  by_contra h0
  push Not at h0
  have hd0 : d = 0 := Nat.eq_zero_of_le_zero h0
  rw [hd0] at hd_sq
  have hb_zero : x.den = 0 := by simpa [b] using hd_sq.symm
  exact x.den_nz hb_zero

/-- The completed-square cubic `4 x³ + b₂ x² + 2 b₄ x + b₆` in Horner form. -/
def cubicB (b₂ b₄ b₆ x : ℤ) : ℤ := ((4 * x + b₂) * x + 2 * b₄) * x + b₆

/-- Quadratic-residue sieve for `cubicB b₂ b₄ b₆` on `lo ≤ x < lo + n`. -/
def sieveB (b₂ b₄ b₆ : ℤ) (exc : List ℤ) : ℤ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => (nonSq (cubicB b₂ b₄ b₆ lo) || exc.contains lo) && sieveB b₂ b₄ b₆ exc (lo + 1) n

theorem sieveB_sound {b₂ b₄ b₆ : ℤ} {exc : List ℤ} : ∀ {lo : ℤ} {n : ℕ},
    sieveB b₂ b₄ b₆ exc lo n = true → ∀ x : ℤ, lo ≤ x → x < lo + n →
      IsSquare (cubicB b₂ b₄ b₆ x) → x ∈ exc
  | _, 0, _, _, h1, h2, _ => by simp at h2; omega
  | lo, n + 1, h, x, h1, h2, hsq => by
    rw [sieveB, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rcases h.1 with h0 | h0
      · exact absurd hsq (not_isSquare_of_nonSq h0)
      · simpa using h0
    · exact sieveB_sound h.2 x (by omega) (by push_cast at h2; omega) hsq

private theorem some_eq_of_coords' {F : Type*} [Field F] {E : WeierstrassCurve F}
    {x₁ y₁ x₂ y₂ : F} {h₁ : E.toAffine.Nonsingular x₁ y₁} {h₂ : E.toAffine.Nonsingular x₂ y₂}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    (Affine.Point.some x₁ y₁ h₁ : E.toAffine.Point) = Affine.Point.some x₂ y₂ h₂ := by
  subst hx hy; rfl

private theorem isSquare_cubicB_of_nonsingular (W : WeierstrassCurve ℤ) {d : ℕ} (hd : 0 < d)
    {X : ℤ} {y : ℚ}
    (h : (W.baseChange ℚ).toAffine.Nonsingular ((X : ℚ) / (d : ℚ) ^ 2) y) :
    IsSquare (cubicB ((d : ℤ) ^ 2 * W.b₂) ((d : ℤ) ^ 4 * W.b₄)
      ((d : ℤ) ^ 6 * W.b₆) X) := by
  have heq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    algebraMap_int_eq, eq_intCast] at heq
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine Rat.isSquare_intCast_iff.mp
    ⟨(d : ℚ) ^ 3 * (2 * y + (W.a₁ : ℚ) * ((X : ℚ) / (d : ℚ) ^ 2) + (W.a₃ : ℚ)), ?_⟩
  simp only [cubicB, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  push_cast
  have hmul := congrArg (· * (4 * (d : ℚ) ^ 6)) heq
  field_simp [hdQ] at hmul ⊢
  linear_combination -4 * hmul

private theorem scaled_coords_of_nsmul_eq'
    (W M : WeierstrassCurve ℤ) [(M.baseChange ℚ).IsElliptic]
    (C : VariableChange ℚ) (hC : C • (W.baseChange ℚ) = M.baseChange ℚ)
    {n : ℕ} {u : ℤ} {xP yP : ℚ}
    (hP : (W.baseChange ℚ).toAffine.Nonsingular xP yP)
    (hx_rel : (C.u : ℚ) ^ 2 * (u : ℚ) + C.r = xP)
    (R : (W.baseChange ℚ).toAffine.Point)
    (hR : n • R = .some xP yP hP) :
    ∃ (X' : ℤ) (yR : ℚ)
      (hR_ns : (W.baseChange ℚ).toAffine.Nonsingular ((C.u : ℚ) ^ 2 * (X' : ℚ) + C.r) yR),
      R = .some ((C.u : ℚ) ^ 2 * (X' : ℚ) + C.r) yR hR_ns := by
  have hP_map : modelEquiv C hC ((modelEquiv C hC).symm (.some xP yP hP)) = .some xP yP hP :=
    (modelEquiv C hC).apply_symm_apply _
  obtain ⟨xP', yP', hP', hP'_eq, hxP', -⟩ := exists_of_modelEquiv_eq_some C hC hP_map
  have hP'_x : xP' = (u : ℚ) := by
    have hcu : (C.u : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Units.ne_zero C.u)
    apply mul_left_cancel₀ hcu
    linarith
  have hP'_ns : (M.baseChange ℚ).toAffine.Nonsingular (u : ℚ) yP' := by
    rwa [hP'_x] at hP'
  have hn' : n • (modelEquiv C hC).symm R = .some (u : ℚ) yP' hP'_ns := by
    rw [← map_nsmul, hR, hP'_eq]
    exact some_eq_of_coords' hP'_x rfl
  obtain ⟨X', Y', h', hR'_eq⟩ :=
    exists_intCast_eq_of_nsmul_eq_some M ((modelEquiv C hC).symm R) hP'_ns hn'
  obtain ⟨hR_ns, hR_map⟩ := exists_modelEquiv_some C hC h'
  have h1 : R = modelEquiv C hC ((modelEquiv C hC).symm R) :=
    ((modelEquiv C hC).apply_symm_apply R).symm
  rw [hR'_eq, hR_map] at h1
  exact ⟨X', _, hR_ns, h1⟩

/-- **General composite-denominator descent along `n • R = P`**: on ANY integral Weierstrass
curve `W` and ANY positive `q : ℕ`, if `n • R = (u / q², y_P)` and `scaledPtHeight S R ≤ B`,
then there exist `d ∣ q` (`0 < d`, `S · d² ≤ B`) and `X : ℤ` (`IsCoprime X d`, `|X| ≤ B`)
with `R = (X / d², y)` and `IsSquare (cubicB (d² b₂) (d⁴ b₄) (d⁶ b₆) X)`. -/
theorem exists_divisor_sq_of_nsmul_eq
    (W : WeierstrassCurve ℤ) [hE : (W.baseChange ℚ).IsElliptic]
    {q : ℕ} (hq : q ≠ 0) {n : ℕ} {u : ℤ} {yP : ℚ}
    (hP : (W.baseChange ℚ).toAffine.Nonsingular ((u : ℚ) / ((q : ℚ) ^ 2)) yP)
    (R : (W.baseChange ℚ).toAffine.Point)
    (hR : n • R = .some ((u : ℚ) / ((q : ℚ) ^ 2)) yP hP)
    {S B : ℕ} (hH : scaledPtHeight S R ≤ B) :
    ∃ d : ℕ, d ∣ q ∧ 0 < d ∧ S * d ^ 2 ≤ B ∧
      ∃ (X : ℤ) (y : ℚ)
        (h : (W.baseChange ℚ).toAffine.Nonsingular ((X : ℚ) / ((d : ℚ) ^ 2)) y),
        R = .some ((X : ℚ) / ((d : ℚ) ^ 2)) y h ∧
          IsCoprime X (d : ℤ) ∧
          X.natAbs ≤ B ∧
          IsSquare (cubicB ((d : ℤ) ^ 2 * W.b₂) ((d : ℤ) ^ 4 * W.b₄)
            ((d : ℤ) ^ 6 * W.b₆) X) := by
  have : ((scaledModel W q).baseChange ℚ).IsElliptic := isElliptic_scaledModel hq hE
  have hx_rel : ((scaleVarChange q hq).u : ℚ) ^ 2 * (u : ℚ) + (scaleVarChange q hq).r =
      (u : ℚ) / ((q : ℚ) ^ 2) := by
    simp only [scaleVarChange, Units.val_mk0, add_zero, inv_pow, div_eq_inv_mul]
  obtain ⟨X', yR, hR_ns, hR_val⟩ :=
    scaled_coords_of_nsmul_eq' W (scaledModel W q) (scaleVarChange q hq)
      (scaleVarChange_smul W hq) hP hx_rel R hR
  set xR : ℚ := ((scaleVarChange q hq).u : ℚ) ^ 2 * (X' : ℚ) + (scaleVarChange q hq).r
  have hxR_eq : xR = (X' : ℚ) / (q : ℚ) ^ 2 := by
    simp only [xR, scaleVarChange, Units.val_mk0, add_zero, inv_pow, div_eq_inv_mul]
  obtain ⟨d, hd_pos, hd_sq⟩ := exists_den_eq_sq_of_nonsingular W hR_ns
  have hd2_dvd : d ^ 2 ∣ q ^ 2 := by
    have hden_dvd : xR.den ∣ ((q : ℤ) ^ 2).natAbs := by
      rw [hxR_eq, show (q : ℚ) ^ 2 = (((q : ℤ) ^ 2 : ℤ) : ℚ) by push_cast; rfl, ← Rat.divInt_eq_div]
      exact Int.natCast_dvd.mp (Rat.den_dvd X' ((q : ℤ) ^ 2))
    rw [hd_sq] at hden_dvd
    simpa [Int.natAbs_pow] using hden_dvd
  have hd_dvd : d ∣ q := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hd2_dvd
  have hH_val : max xR.num.natAbs (S * d ^ 2) ≤ B := by
    rw [hR_val, scaledPtHeight, scaledRatHeight, hd_sq] at hH
    exact hH
  have hSd2 : S * d ^ 2 ≤ B := (le_max_right _ _).trans hH_val
  have hXle : xR.num.natAbs ≤ B := (le_max_left _ _).trans hH_val
  have hxR_div : xR = (xR.num : ℚ) / (d : ℚ) ^ 2 := by
    have h1 := (Rat.num_div_den xR).symm
    rw [hd_sq, Nat.cast_pow] at h1
    exact h1
  have hR_ns' : (W.baseChange ℚ).toAffine.Nonsingular ((xR.num : ℚ) / (d : ℚ) ^ 2) yR := by
    rwa [← hxR_div]
  have hR_some : R = .some ((xR.num : ℚ) / (d : ℚ) ^ 2) yR hR_ns' :=
    hR_val.trans (some_eq_of_coords' hxR_div rfl)
  have hcop_X_d : IsCoprime xR.num (d : ℤ) := by
    have hred : Nat.Coprime xR.num.natAbs (d ^ 2) := hd_sq ▸ xR.reduced
    have hred1 : Nat.Coprime xR.num.natAbs d :=
      (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) _ _).mp hred
    exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hred1)
  exact ⟨d, hd_dvd, hd_pos, hSd2, xR.num, yR, hR_ns', hR_some, hcop_X_d, hXle,
    isSquare_cubicB_of_nonsingular W hd_pos hR_ns'⟩

end TauTrack.PrimeLevel
