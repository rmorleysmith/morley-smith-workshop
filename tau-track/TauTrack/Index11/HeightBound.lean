module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Tactic

/-!
# Explicit bounds between the naive and the canonical height on `E(ℚ)`

For an integral Weierstrass equation `W` the duplication map on `x`-coordinates is
`x ↦ φ(x) / ψ₂²(x)`, with `φ = x⁴ − b₄x² − 2b₆x − b₈` and `ψ₂² = 4x³ + b₂x² + 2b₄x + b₆`
(Mathlib's `Point.xRep_add_self_of_Y_ne`). Homogenise: `F = dupNum W`, `G = dupDen W`, so that
`x(2P) = F(a, b) / G(a, b)` for `x(P) = a / b`.

* `ptHeight_two_nsmul_some`: `H(2P) · gcd(F(a, b), G(a, b)) = max(|F(a, b)|, |G(a, b)|)` for
  `x(P) = a / b` in lowest terms, where `H` is the multiplicative naive height
  (`naiveHeight_eq_log_ptHeight`: TauCeti's naive height is `log H`). A point of order two is
  included: there `G(a, b) = 0`.
* `DupBounds W ε n K`: the three explicit inputs. `gcd(F(a, b), G(a, b)) ∣ ε` at coprime `(a, b)`,
  `a⁴ + b⁴ ≤ n · max(|F|, |G|)`, and `max(|F|, |G|) ≤ K · max(|a|, |b|)⁴`.
* `DupBounds.four_mul_naiveHeight_le`, `DupBounds.naiveHeight_two_nsmul_le`:
  `4h(P) − log(nε) ≤ h(2P) ≤ 4h(P) + log K` for all `P ∈ E(ℚ)`.
* `naiveHeight_sub_le_canonicalHeight`, `canonicalHeight_le_naiveHeight_add` (any field with
  admissible absolute values): duplication bounds `4h(P) − C₁ ≤ h(2P) ≤ 4h(P) + C₂` give
  `h(P) − C₁/3 ≤ ĥ(P) ≤ h(P) + C₂/3`, by the telescoping series for `ĥ(P) = lim h(2ⁿP)/4ⁿ`.
* `DupBounds.naiveHeight_sub_le_canonicalHeight`, `DupBounds.canonicalHeight_le_naiveHeight_add`:
  hence `h(P) − log(nε)/3 ≤ ĥ(P) ≤ h(P) + log(K)/3` on `E(ℚ)`.
* `DupBounds.pow_le_of_nsmul_eq`: if `n • R = T` with `n ≥ 3`, `R = (X, y)` and `2T = (X₂, Y₂)`
  with `X`, `X₂` integral, then `max(|X|, 1)¹⁰⁸ ≤ max(|X₂|, 1)³ · K · (nε)³⁶`.
* `exists_two_nsmul_some_of_Y_ne`, `xCoord_two_nsmul_some`: the `x`-coordinate of `2P`, over any
  field.
* `false_of_nsmul_eq_of_eq_or`: in a torsion-free group, `n • R = T ≠ 0` with `n ≥ 3` excludes
  `R = ±T` and `2R = ±T`.
* `gcd_dvd_of_identities`: the divisibility `gcd(u, v) ∣ ε` from two Bézout identities
  `A·u + B·v = ε a⁷`, `A′·u + B′·v = ε b⁷` at coprime `(a, b)`.

The canonical height is TauCeti's `Point.canonicalHeight` (the limit of `h(2ⁿP)/4ⁿ` for the naive
height of the `x`-coordinate).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine Height

namespace TauTrack.Index11

/-! ### The multiplicative height of a rational number -/

/-- The multiplicative height of a rational number, as a natural number. -/
def ratHeight (q : ℚ) : ℕ := max q.num.natAbs q.den

theorem ratHeight_pos (q : ℚ) : 0 < ratHeight q :=
  lt_of_lt_of_le q.den_pos (le_max_right _ _)

/-- `H(u / v) · gcd(u, v) = max(|u|, |v|)` for integers `u` and `v ≠ 0`. -/
theorem ratHeight_intCast_div (u v : ℤ) (hv : v ≠ 0) :
    ratHeight ((u : ℚ) / v) * Int.gcd u v = max u.natAbs v.natAbs := by
  rw [ratHeight, ← Rat.divInt_eq_div, Rat.num_divInt, Rat.den_divInt, Int.gcd_comm v u]
  simp only [hv, ↓reduceIte]
  have h1 : (v.sign * u / (Int.gcd u v : ℤ)).natAbs = u.natAbs / Int.gcd u v := by
    rw [Int.natAbs_ediv_of_dvd, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hv, one_mul]
    · simp
    · exact Dvd.dvd.mul_left (Int.gcd_dvd_left u v) _
  rw [h1, max_mul_of_nonneg _ _ (Nat.zero_le _),
    Nat.div_mul_cancel (Int.gcd_dvd_natAbs_left u v),
    Nat.div_mul_cancel (Int.gcd_dvd_natAbs_right u v)]

/-- **A common divisor from two Bézout identities**: if `A·u + B·v = ε a⁷` and
`A′·u + B′·v = ε b⁷` with `a`, `b` coprime, then `gcd(u, v) ∣ ε`. -/
theorem gcd_dvd_of_identities {u v a b : ℤ} {ε : ℕ} (hab : IsCoprime a b)
    (hX : ∃ A B : ℤ, A * u + B * v = ε * a ^ 7) (hZ : ∃ A B : ℤ, A * u + B * v = ε * b ^ 7) :
    Int.gcd u v ∣ ε := by
  obtain ⟨A, B, hA⟩ := hX
  obtain ⟨A', B', hA'⟩ := hZ
  obtain ⟨s, t, hst⟩ := (hab.pow (m := 7) (n := 7))
  have hu : (Int.gcd u v : ℤ) ∣ u := Int.gcd_dvd_left u v
  have hv : (Int.gcd u v : ℤ) ∣ v := Int.gcd_dvd_right u v
  have h1 : (Int.gcd u v : ℤ) ∣ ε * a ^ 7 := hA ▸ dvd_add (hu.mul_left A) (hv.mul_left B)
  have h2 : (Int.gcd u v : ℤ) ∣ ε * b ^ 7 := hA' ▸ dvd_add (hu.mul_left A') (hv.mul_left B')
  have h3 : (ε : ℤ) = s * (ε * a ^ 7) + t * (ε * b ^ 7) := by linear_combination (ε : ℤ) * hst.symm
  exact Int.natCast_dvd_natCast.mp (h3 ▸ dvd_add (h1.mul_left s) (h2.mul_left t))

/-! ### The duplication forms and the height of `2P` -/

variable (W : WeierstrassCurve ℤ)

/-- The numerator of the duplication map on `x = a / b`, homogenised. -/
def dupNum (a b : ℤ) : ℤ := a ^ 4 - W.b₄ * a ^ 2 * b ^ 2 - 2 * W.b₆ * a * b ^ 3 - W.b₈ * b ^ 4

/-- The denominator of the duplication map on `x = a / b`, homogenised. -/
def dupDen (a b : ℤ) : ℤ := b * (4 * a ^ 3 + W.b₂ * a ^ 2 * b + 2 * W.b₄ * a * b ^ 2 + W.b₆ * b ^ 3)

variable {W}

/-- The multiplicative naive height of a rational point, as a natural number. -/
def ptHeight : (W.baseChange ℚ).toAffine.Point → ℕ
  | .zero => 1
  | .some x _ _ => ratHeight x

theorem ptHeight_pos (P : (W.baseChange ℚ).toAffine.Point) : 0 < ptHeight P := by
  cases P
  · exact Nat.one_pos
  · exact ratHeight_pos _

theorem naiveHeight_eq_log_ptHeight (P : (W.baseChange ℚ).toAffine.Point) :
    P.naiveHeight = Real.log (ptHeight P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, Point.naiveHeight_zero]
    simp [ptHeight]
  · rw [Point.naiveHeight_eq_logHeight₁, Point.xRep_some, Rat.logHeight₁_eq_log_max]
    rfl

/-- **The height of the double of a rational point.** With `x(P) = a / b` in lowest terms,
`H(2P) · gcd(F(a, b), G(a, b)) = max(|F(a, b)|, |G(a, b)|)` for the homogenised duplication forms
`F = dupNum`, `G = dupDen`. For a point of order two `G(a, b) = 0` and the identity reads
`gcd(F, 0) = |F|`. -/
theorem ptHeight_two_nsmul_some {x y : ℚ} (h : (W.baseChange ℚ).toAffine.Nonsingular x y) :
    ptHeight (2 • Point.some x y h) * Int.gcd (dupNum W x.num x.den) (dupDen W x.num x.den) =
      max (dupNum W x.num x.den).natAbs (dupDen W x.num x.den).natAbs := by
  have hb : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hx' : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have heq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    algebraMap_int_eq, eq_intCast] at heq
  -- the two forms at `(a, b)` are `b⁴` times the duplication polynomials at `x`
  have hu : ((dupNum W x.num x.den : ℤ) : ℚ) = x.den ^ 4 *
      (x ^ 4 - (W.baseChange ℚ).b₄ * x ^ 2 - 2 * (W.baseChange ℚ).b₆ * x - (W.baseChange ℚ).b₈) := by
    simp only [dupNum, WeierstrassCurve.baseChange, map_b₄, map_b₆, map_b₈, algebraMap_int_eq,
      eq_intCast]
    push_cast
    rw [hx']
    ring
  have hv' : ((dupDen W x.num x.den : ℤ) : ℚ) = x.den ^ 4 *
      (4 * x ^ 3 + (W.baseChange ℚ).b₂ * x ^ 2 + 2 * (W.baseChange ℚ).b₄ * x +
        (W.baseChange ℚ).b₆) := by
    simp only [dupDen, WeierstrassCurve.baseChange, map_b₂, map_b₄, map_b₆, algebraMap_int_eq,
      eq_intCast]
    push_cast
    rw [hx']
    ring
  -- the denominator is `ψ₂²`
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
    simp [ptHeight]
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
    rw [Point.add_self_of_Y_ne hy, ptHeight, hx2, ← ratHeight_intCast_div _ _ hv, hu, hv',
      mul_div_mul_left _ _ (pow_ne_zero 4 hb)]

/-- **Explicit bounds for the duplication forms** `F = dupNum W`, `G = dupDen W` of an integral
Weierstrass equation: the common divisor of `F(a, b)` and `G(a, b)` at coprime `(a, b)` divides
`ε`, and `(a⁴ + b⁴) / n ≤ max(|F|, |G|) ≤ K · max(|a|, |b|)⁴`. -/
structure DupBounds (W : WeierstrassCurve ℤ) (ε n K : ℕ) : Prop where
  ε_pos : 0 < ε
  gcd_dvd : ∀ a b : ℤ, IsCoprime a b → Int.gcd (dupNum W a b) (dupDen W a b) ∣ ε
  le_max : ∀ a b : ℤ, 0 < b → a ^ 4 + b ^ 4 ≤ n * max |dupNum W a b| |dupDen W a b|
  max_le : ∀ a b : ℤ, max |dupNum W a b| |dupDen W a b| ≤ K * max |a| |b| ^ 4

namespace DupBounds

variable {ε n K : ℕ} (hW : DupBounds W ε n K)
include hW

theorem n_pos : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · have := hW.le_max 0 1 one_pos
    norm_num at this
  · exact h

theorem K_pos : 0 < K := by
  rcases Nat.eq_zero_or_pos K with rfl | h
  · have := hW.max_le 1 0
    simp [dupNum, dupDen] at this
  · exact h

/-- `H(P)⁴ ≤ n ε · H(2P)` for every rational point `P`. -/
theorem ptHeight_pow_four_le (P : (W.baseChange ℚ).toAffine.Point) :
    ptHeight P ^ 4 ≤ n * ε * ptHeight (2 • P) := by
  rcases P with _ | ⟨x, y, h⟩
  · have h0 : (2 : ℕ) • (Point.zero : (W.baseChange ℚ).toAffine.Point) = Point.zero :=
      nsmul_zero 2
    rw [h0]
    simpa [ptHeight] using Nat.succ_le_of_lt (Nat.mul_pos hW.n_pos hW.ε_pos)
  · have key := ptHeight_two_nsmul_some h
    set u := dupNum W x.num x.den
    set v := dupDen W x.num x.den
    have hg := hW.gcd_dvd x.num x.den (Rat.isCoprime_num_den x)
    have hgle : Int.gcd u v ≤ ε := Nat.le_of_dvd hW.ε_pos hg
    have harch := hW.le_max x.num x.den (by exact_mod_cast x.den_pos)
    have hmax : ((max u.natAbs v.natAbs : ℕ) : ℤ) = max |u| |v| := by
      rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]
    have hH : ((ptHeight (Point.some x y h) ^ 4 : ℕ) : ℤ) ≤ x.num ^ 4 + (x.den : ℤ) ^ 4 := by
      simp only [ptHeight, ratHeight]
      rw [Nat.cast_pow, Nat.cast_max, Int.natCast_natAbs]
      rcases max_cases |x.num| (x.den : ℤ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      · have : |x.num| ^ 4 = x.num ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
        rw [this]
        exact le_add_of_nonneg_right (by positivity)
      · have : 0 ≤ x.num ^ 4 := by positivity
        linarith
    have : ((ptHeight (Point.some x y h) ^ 4 : ℕ) : ℤ) ≤
        ((n * ε * ptHeight (2 • Point.some x y h) : ℕ) : ℤ) := by
      calc ((ptHeight (Point.some x y h) ^ 4 : ℕ) : ℤ) ≤ x.num ^ 4 + (x.den : ℤ) ^ 4 := hH
        _ ≤ n * max |u| |v| := harch
        _ = ((n * (ptHeight (2 • Point.some x y h) * Int.gcd u v) : ℕ) : ℤ) := by
            rw [key, Nat.cast_mul, hmax]
        _ ≤ ((n * ε * ptHeight (2 • Point.some x y h) : ℕ) : ℤ) := by
            apply Int.ofNat_le.mpr
            calc n * (ptHeight (2 • Point.some x y h) * Int.gcd u v)
                ≤ n * (ptHeight (2 • Point.some x y h) * ε) := by gcongr
              _ = n * ε * ptHeight (2 • Point.some x y h) := by ring
    exact_mod_cast this

/-- `H(2P) ≤ K · H(P)⁴` for every rational point `P`. -/
theorem ptHeight_two_nsmul_le (P : (W.baseChange ℚ).toAffine.Point) :
    ptHeight (2 • P) ≤ K * ptHeight P ^ 4 := by
  rcases P with _ | ⟨x, y, h⟩
  · have h0 : (2 : ℕ) • (Point.zero : (W.baseChange ℚ).toAffine.Point) = Point.zero :=
      nsmul_zero 2
    rw [h0]
    simpa [ptHeight] using Nat.succ_le_of_lt hW.K_pos
  · have key := ptHeight_two_nsmul_some h
    set u := dupNum W x.num x.den
    set v := dupDen W x.num x.den
    have hg := hW.gcd_dvd x.num x.den (Rat.isCoprime_num_den x)
    have hgpos : 0 < Int.gcd u v := Nat.pos_of_dvd_of_pos hg hW.ε_pos
    have hup := hW.max_le x.num x.den
    have hmax : ((max u.natAbs v.natAbs : ℕ) : ℤ) = max |u| |v| := by
      rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]
    have hH : ((ptHeight (Point.some x y h) : ℕ) : ℤ) = max |x.num| |(x.den : ℤ)| := by
      simp only [ptHeight, ratHeight]
      rw [Nat.cast_max, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg _)]
    have : ((ptHeight (2 • Point.some x y h) : ℕ) : ℤ) ≤
        ((K * ptHeight (Point.some x y h) ^ 4 : ℕ) : ℤ) := by
      calc ((ptHeight (2 • Point.some x y h) : ℕ) : ℤ)
          ≤ ((ptHeight (2 • Point.some x y h) * Int.gcd u v : ℕ) : ℤ) :=
            Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ hgpos)
        _ = max |u| |v| := by rw [key, hmax]
        _ ≤ K * max |x.num| |(x.den : ℤ)| ^ 4 := hup
        _ = ((K * ptHeight (Point.some x y h) ^ 4 : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_pow, hH]
    exact_mod_cast this

/-- **The lower duplication bound**: `4 h(P) ≤ h(2P) + log (n ε)`. -/
theorem four_mul_naiveHeight_le (P : (W.baseChange ℚ).toAffine.Point) :
    4 * P.naiveHeight ≤ (2 • P).naiveHeight + Real.log (n * ε) := by
  rw [naiveHeight_eq_log_ptHeight, naiveHeight_eq_log_ptHeight]
  have h1 : (0 : ℝ) < ptHeight P := by exact_mod_cast ptHeight_pos P
  have h2 : (0 : ℝ) < ptHeight (2 • P) := by exact_mod_cast ptHeight_pos ((2 : ℕ) • P)
  have h3 : (0 : ℝ) < (n : ℝ) * ε := by exact_mod_cast Nat.mul_pos hW.n_pos hW.ε_pos
  have h := hW.ptHeight_pow_four_le P
  have h' : (ptHeight P : ℝ) ^ 4 ≤ n * ε * ptHeight (2 • P) := by exact_mod_cast h
  have := Real.log_le_log (by positivity) h'
  rw [Real.log_pow, Real.log_mul h3.ne' h2.ne'] at this
  push_cast at this
  linarith

/-- **The upper duplication bound**: `h(2P) ≤ 4 h(P) + log K`. -/
theorem naiveHeight_two_nsmul_le (P : (W.baseChange ℚ).toAffine.Point) :
    (2 • P).naiveHeight ≤ 4 * P.naiveHeight + Real.log K := by
  rw [naiveHeight_eq_log_ptHeight, naiveHeight_eq_log_ptHeight]
  have h1 : (0 : ℝ) < ptHeight P := by exact_mod_cast ptHeight_pos P
  have h2 : (0 : ℝ) < ptHeight (2 • P) := by exact_mod_cast ptHeight_pos ((2 : ℕ) • P)
  have h3 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hW.K_pos
  have h := hW.ptHeight_two_nsmul_le P
  have h' : (ptHeight (2 • P) : ℝ) ≤ K * ptHeight P ^ 4 := by exact_mod_cast h
  have := Real.log_le_log h2 h'
  rw [Real.log_mul h3.ne' (by positivity), Real.log_pow] at this
  push_cast at this
  linarith

end DupBounds

/-! ### From duplication bounds to the canonical height -/

section Canonical

variable {F : Type*} [Field F] [AdmissibleAbsValues F] [DecidableEq F] {E : Affine F}
  [E.toAffine.IsElliptic]

omit [AdmissibleAbsValues F] [E.toAffine.IsElliptic] in
private theorem two_pow_succ_nsmul (P : E.Point) (n : ℕ) :
    (2 ^ (n + 1)) • P = 2 • ((2 ^ n) • P) := by
  rw [smul_smul, pow_succ']

/-- **A lower duplication bound gives a lower bound for the canonical height**: if
`4 h(P) ≤ h(2P) + C` for all `P`, then `h(P) − C / 3 ≤ ĥ(P)`. -/
theorem naiveHeight_sub_le_canonicalHeight {C : ℝ}
    (hC : ∀ P : E.Point, 4 * P.naiveHeight ≤ (2 • P).naiveHeight + C) (P : E.Point) :
    P.naiveHeight - C / 3 ≤ P.canonicalHeight := by
  have hC0 : 0 ≤ C := by simpa [Point.naiveHeight_zero] using hC 0
  have key : ∀ n : ℕ, P.naiveHeight - C / 3 * (1 - (1 / 4) ^ n) ≤
      ((2 ^ n) • P).naiveHeight * (1 / 4) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hC ((2 ^ n) • P)
      have ht : (0 : ℝ) < (1 / 4) ^ n := by positivity
      rw [two_pow_succ_nsmul, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h ht.le]
  refine ge_of_tendsto' P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow fun n ↦ ?_
  have ht : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  calc P.naiveHeight - C / 3 ≤ P.naiveHeight - C / 3 * (1 - (1 / 4) ^ n) := by nlinarith
    _ ≤ ((2 ^ n) • P).naiveHeight * (1 / 4) ^ n := key n
    _ = ((2 ^ n) • P).naiveHeight / 4 ^ n := by rw [one_div, inv_pow, div_eq_mul_inv]

/-- **An upper duplication bound gives an upper bound for the canonical height**: if
`h(2P) ≤ 4 h(P) + C` for all `P`, then `ĥ(P) ≤ h(P) + C / 3`. -/
theorem canonicalHeight_le_naiveHeight_add {C : ℝ}
    (hC : ∀ P : E.Point, (2 • P).naiveHeight ≤ 4 * P.naiveHeight + C) (P : E.Point) :
    P.canonicalHeight ≤ P.naiveHeight + C / 3 := by
  have hC0 : 0 ≤ C := by simpa [Point.naiveHeight_zero] using hC 0
  have key : ∀ n : ℕ, ((2 ^ n) • P).naiveHeight * (1 / 4) ^ n ≤
      P.naiveHeight + C / 3 * (1 - (1 / 4) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hC ((2 ^ n) • P)
      have ht : (0 : ℝ) < (1 / 4) ^ n := by positivity
      rw [two_pow_succ_nsmul, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h ht.le]
  refine le_of_tendsto' P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow fun n ↦ ?_
  have ht : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  calc ((2 ^ n) • P).naiveHeight / 4 ^ n = ((2 ^ n) • P).naiveHeight * (1 / 4) ^ n := by
        rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ P.naiveHeight + C / 3 * (1 - (1 / 4) ^ n) := key n
    _ ≤ P.naiveHeight + C / 3 := by nlinarith

end Canonical

/-- **`h(P) − log(nε)/3 ≤ ĥ(P)`** on `E(ℚ)`, from the duplication bounds. -/
theorem DupBounds.naiveHeight_sub_le_canonicalHeight {W : WeierstrassCurve ℤ} {ε n K : ℕ}
    (hW : DupBounds W ε n K) [(W.baseChange ℚ).IsElliptic]
    (P : (W.baseChange ℚ).toAffine.Point) :
    P.naiveHeight - Real.log (n * ε) / 3 ≤ P.canonicalHeight :=
  Index11.naiveHeight_sub_le_canonicalHeight hW.four_mul_naiveHeight_le P

/-- **`ĥ(P) ≤ h(P) + log(K)/3`** on `E(ℚ)`, from the duplication bounds. -/
theorem DupBounds.canonicalHeight_le_naiveHeight_add {W : WeierstrassCurve ℤ} {ε n K : ℕ}
    (hW : DupBounds W ε n K) [(W.baseChange ℚ).IsElliptic]
    (P : (W.baseChange ℚ).toAffine.Point) :
    P.canonicalHeight ≤ P.naiveHeight + Real.log K / 3 :=
  Index11.canonicalHeight_le_naiveHeight_add hW.naiveHeight_two_nsmul_le P

/-! ### The `x`-coordinate of `2P` -/

section Double

variable {F : Type*} [Field F] [DecidableEq F] {E : Affine F}

/-- The double of an affine point that is not of order two is affine, with `x`-coordinate
`φ(x) / ψ₂²(x)`. -/
theorem exists_two_nsmul_some_of_Y_ne {x y : F} (h : E.Nonsingular x y) (hy : y ≠ E.negY x y) :
    ∃ (y' : F) (h' : E.Nonsingular ((x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈) /
        (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆)) y'),
      2 • Point.some x y h = Point.some _ y' h' := by
  have hrep := Point.xRep_add_self_of_Y_ne h hy
  rw [Point.add_self_of_Y_ne hy, Point.xRep_some] at hrep
  have hx := congrFun hrep 0
  simp only [Matrix.cons_val_zero] at hx
  have aux : ∀ (x₁ x₂ y' : F) (_ : x₁ = x₂) (h₁ : E.Nonsingular x₁ y'),
      ∃ h₂ : E.Nonsingular x₂ y', Point.some x₁ y' h₁ = Point.some x₂ y' h₂ := by
    rintro _ _ _ rfl h₁
    exact ⟨h₁, rfl⟩
  rw [two_nsmul, Point.add_self_of_Y_ne hy]
  obtain ⟨h₂, e⟩ := aux _ _ _ hx (nonsingular_add h h fun hxy ↦ hy hxy.right)
  exact ⟨_, h₂, e⟩

/-- The same with the `x`-coordinate of the double named. -/
theorem exists_two_nsmul_some_of_eq {x y x' : F} (h : E.Nonsingular x y) (hy : y ≠ E.negY x y)
    (hx : (x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈) /
      (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆) = x') :
    ∃ (y' : F) (h' : E.Nonsingular x' y'), 2 • Point.some x y h = Point.some x' y' h' := by
  subst hx
  exact exists_two_nsmul_some_of_Y_ne h hy

/-- If `2P = (x', y')` for `P = (x, y)`, then `x' = φ(x) / ψ₂²(x)`. -/
theorem xCoord_two_nsmul_some {x y x' y' : F} (h : E.Nonsingular x y) (h' : E.Nonsingular x' y')
    (h2 : 2 • Point.some x y h = Point.some x' y' h') :
    x' = (x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈) /
      (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆) := by
  by_cases hy : y = E.negY x y
  · rw [two_nsmul, Point.add_self_of_Y_eq hy] at h2
    exact absurd h2.symm (Point.some_ne_zero _)
  · obtain ⟨y'', h'', e⟩ := exists_two_nsmul_some_of_Y_ne h hy
    rw [e] at h2
    exact ((Point.some.injEq ..).mp h2).1.symm

end Double

theorem ratHeight_intCast (X : ℤ) : ratHeight (X : ℚ) = max X.natAbs 1 := by
  simp [ratHeight]

/-- **The height bound for a divisor of a point.** Let `n • R = T` with `n ≥ 3`, `R = (X, y)` with
`X` integral, and `2T = (X₂, Y₂)` with `X₂` integral. Then
`max(|X|, 1)¹⁰⁸ ≤ max(|X₂|, 1)³ · K · (n₀ε)³⁶`: from
`h(R) ≤ ĥ(R) + log(n₀ε)/3`, `ĥ(R) = ĥ(2T)/(4n²) ≤ ĥ(2T)/36` and `ĥ(2T) ≤ h(2T) + log(K)/3`. -/
theorem DupBounds.pow_le_of_nsmul_eq {W : WeierstrassCurve ℤ} {ε n₀ K : ℕ}
    (hW : DupBounds W ε n₀ K) [(W.baseChange ℚ).IsElliptic]
    {T R : (W.baseChange ℚ).toAffine.Point} {X₂ X : ℤ} {Y₂ y : ℚ}
    (h₂ : (W.baseChange ℚ).toAffine.Nonsingular (X₂ : ℚ) Y₂)
    (h2T : 2 • T = Point.some (X₂ : ℚ) Y₂ h₂)
    (h : (W.baseChange ℚ).toAffine.Nonsingular (X : ℚ) y) (hRX : R = Point.some (X : ℚ) y h)
    {n : ℕ} (hn : 3 ≤ n) (hR : n • R = T) :
    (max X.natAbs 1) ^ 108 ≤ (max X₂.natAbs 1) ^ 3 * K * (n₀ * ε) ^ 36 := by
  have hlo := hW.naiveHeight_sub_le_canonicalHeight R
  have hup := hW.canonicalHeight_le_naiveHeight_add (2 • T)
  have h1 : T.canonicalHeight = (n : ℝ) ^ 2 * R.canonicalHeight := by
    rw [← hR, Point.canonicalHeight_nsmul]
  have h2 : (2 • T).canonicalHeight = 4 * T.canonicalHeight := Point.canonicalHeight_two_nsmul T
  have h0 : 0 ≤ R.canonicalHeight := Point.canonicalHeight_nonneg R
  have hn' : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hhR : R.naiveHeight = Real.log ((max X.natAbs 1 : ℕ) : ℝ) := by
    rw [naiveHeight_eq_log_ptHeight, hRX, ptHeight, ratHeight_intCast]
  have hhT : (2 • T).naiveHeight = Real.log ((max X₂.natAbs 1 : ℕ) : ℝ) := by
    rw [naiveHeight_eq_log_ptHeight, h2T, ptHeight, ratHeight_intCast]
  rw [hhR] at hlo
  rw [hhT, h2, h1] at hup
  set m : ℕ := max X.natAbs 1
  set M : ℕ := max X₂.natAbs 1
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_right _ _) : 0 < m)
  have hM : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_right _ _) : 0 < M)
  have hK : (0 : ℝ) < K := by exact_mod_cast hW.K_pos
  have hne : (0 : ℝ) < (n₀ : ℝ) * ε := by exact_mod_cast Nat.mul_pos hW.n_pos hW.ε_pos
  have key : 108 * Real.log m ≤ 3 * Real.log M + Real.log K + 36 * Real.log (n₀ * ε) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') h0]
  have hlog : Real.log ((m : ℝ) ^ 108) ≤ Real.log ((M : ℝ) ^ 3 * K * ((n₀ : ℝ) * ε) ^ 36) := by
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hK.ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have := (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  exact_mod_cast this

/-! ### A divisibility obstruction in a torsion-free group -/

/-- In a torsion-free abelian group, if `n • R = T ≠ 0` with `n ≥ 3`, then neither `R` nor `2R` is
`±T`. -/
theorem false_of_nsmul_eq_of_eq_or {A : Type*} [AddCommGroup A]
    (htors : AddCommGroup.torsion A = ⊥) {T R : A} (hT : T ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (hR : n • R = T) (h : R = T ∨ R = -T ∨ 2 • R = T ∨ 2 • R = -T) : False := by
  have hfin : ∀ k : ℤ, k ≠ 0 → k • T = 0 → False := fun k hk h0 ↦ by
    have hmem : T ∈ AddCommGroup.torsion A :=
      (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨k, hk, h0⟩)
    rw [htors, AddSubgroup.mem_bot] at hmem
    exact hT hmem
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hR' : (n : ℤ) • R = T := by rw [natCast_zsmul, hR]
  rcases h with h | h | h | h
  · rw [h] at hR'
    exact hfin ((n : ℤ) - 1) (by omega) (by rw [sub_smul, one_smul, hR', sub_self])
  · rw [h, smul_neg] at hR'
    exact hfin ((n : ℤ) + 1) (by omega)
      (by rw [add_smul, one_smul, neg_eq_iff_eq_neg.mp hR', neg_add_cancel])
  · have h' : (2 : ℤ) • R = T := by rw [two_zsmul, ← two_nsmul, h]
    have e : (n : ℤ) • T = (2 : ℤ) • T := by
      nth_rewrite 1 [← h']
      rw [smul_comm, hR']
    exact hfin ((n : ℤ) - 2) (by omega) (by rw [sub_smul, e, sub_self])
  · have h' : (2 : ℤ) • R = -T := by rw [two_zsmul, ← two_nsmul, h]
    have e : (2 : ℤ) • T = -((n : ℤ) • T) := by
      nth_rewrite 1 [← hR']
      rw [smul_comm, h', smul_neg]
    exact hfin ((n : ℤ) + 2) (by omega) (by rw [add_smul, e, add_neg_cancel])

end TauTrack.Index11
