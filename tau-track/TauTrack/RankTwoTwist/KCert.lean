/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.TwistFamily.DerivSeries

/-!
# Two-sided bounds for `K(y) = ∫₁^∞ log² t · e^{−yt} dt`, and a certificate for `Σ aₘ K(m x) > 0`

`K` is the kernel of the second-derivative series `Λ_N″(1) = 2 Σ aₘ K(m x)`, `x = 2π/√N`
(`SecondDeriv.lean`). At level `10051` the argument `x ≈ 0.0627` is small and the three chords of
`BSDLadder/Rank389Integrals.lean` (on `[2, 16]`) fall far short; this file extends that file as
`TwistFamily/JBounds.lean` extends it for `J`:

* `le_K_chordsTwoPow`: **`K(y)` is at least the sum of the chord pieces on `[2ʲ, 2ʲ⁺¹]`,
  `j < J`**, for every `J`; `chordPiece_two_pow`: each piece is
  `log² 2 · (q^{2ʲ} A_j(u) − q^{2ʲ⁺¹} B_j(u))`, `u = 1/y`, `q = e^{−y}`, with polynomials `A_j`, `B_j`
  with rational coefficients.
* `le_K_of_bounds`: the chord bound from rational enclosures `u ≤ 1/y ≤ u'`, `q ≤ e^{−y} ≤ q'`,
  `ℓ ≤ log 2`.
* `K_mul_le_tanU`: **the tangent bound at `a = 2ᵏ`**, `K(m y) ≤ q'^m T_k(ℓ', u'/m)`, from
  `log t ≤ log a − 1 + t/a` and enclosures `1/y ≤ u'`, `e^{−y} ≤ q'`, `log 2 ≤ ℓ'`.
* `tailK_ge`, `seriesK_pos_of_certificate`: **a rational certificate for `Σ aₘ K(m x) > 0`** when
  `|aₘ| ≤ C m²`: exact `aₘ` for `m ≤ M`, a lower bound for `K(x)`, upper bounds for `K(m x)` at the
  `m ≤ M` with `aₘ < 0`, and the tail `m > M` from `K(y) ≤ 2e^{−y}/y³`, which gives
  `|aₘ| K(m x) ≤ 2C e^{−m x}/(m x³)`.

The comparison of `log` with its tangents and chords is classical; the closed forms are integration
by parts. The series is that of J. Buhler, B. Gross, D. Zagier (Math. Comp. 44 (1985)) and
J. Cremona (*Algorithms for modular elliptic curves*, §2.13), recalled.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology
open TauTrack.BSDLadder.Rank389 (K sqQ chordPiece chordPiece_le integrableOn_K K_nonneg K_le_crude
  K_le_tangent log_sq_mul_exp_nonneg intervalIntegrable_log_sq_mul_exp)
open TauTrack.TwistFamily.DerivSeries (c_zero_of_bound C_nonneg_of_bound)

noncomputable section

namespace TauTrack.RankTwoTwist

/-! ### Dyadic chords -/

/-- **`K(y)` is at least the sum of the chord pieces on `[2ʲ, 2ʲ⁺¹]`, `j < J`.** -/
theorem le_K_chordsTwoPow {y : ℝ} (hy : 0 < y) (J : ℕ) :
    ∑ j ∈ Finset.range J, chordPiece y (2 ^ j) ≤ K y := by
  have hint : ∀ J : ℕ, ∑ j ∈ Finset.range J, chordPiece y (2 ^ j) ≤
      ∫ t in (1 : ℝ)..2 ^ J, log t ^ 2 * exp (-y * t) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have hJ : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
      have i1 := intervalIntegrable_log_sq_mul_exp y (a := 1) (b := 2 ^ J) one_pos
        (by positivity)
      have i2 := intervalIntegrable_log_sq_mul_exp y (a := 2 ^ J) (b := 2 * 2 ^ J)
        (by positivity) (by positivity)
      rw [Finset.sum_range_succ, pow_succ, mul_comm _ (2 : ℝ),
        ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      exact add_le_add ih (chordPiece_le hy hJ)
  refine (hint J).trans ?_
  rw [intervalIntegral.integral_of_le (one_le_pow₀ one_le_two), K]
  refine setIntegral_mono_set (integrableOn_K hy)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ ↦
      log_sq_mul_exp_nonneg y t)) (Eventually.of_forall fun t ht ↦ ?_)
  exact (show (1 : ℝ) < t from ht.1 : t ∈ Ioi (1 : ℝ))

/-- The chord piece on `[2ʲ, 2ʲ⁺¹]` in powers of `q = e^{−y}` and `u = 1/y`. -/
theorem chordPiece_two_pow {y : ℝ} (hy : 0 < y) (j : ℕ) :
    chordPiece y (2 ^ j) = log 2 ^ 2 *
      (exp (-y) ^ (2 ^ j) * (j ^ 2 * y⁻¹ + 2 * j * y⁻¹ ^ 2 / 2 ^ j + 2 * y⁻¹ ^ 3 / 4 ^ j) -
        exp (-y) ^ (2 ^ (j + 1)) *
          ((j + 1) ^ 2 * y⁻¹ + 2 * (j + 1) * y⁻¹ ^ 2 / 2 ^ j + 2 * y⁻¹ ^ 3 / 4 ^ j)) := by
  have he (n : ℕ) : exp (-y * (n : ℝ)) = exp (-y) ^ n := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h1 : exp (-y * (2 : ℝ) ^ j) = exp (-y) ^ (2 ^ j) := by
    rw [← he]
    push_cast
    rfl
  have h2 : exp (-y * (2 * (2 : ℝ) ^ j)) = exp (-y) ^ (2 ^ (j + 1)) := by
    rw [← he]
    push_cast
    ring_nf
  have h4 : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [chordPiece, h1, h2, sqQ, sqQ, Real.log_pow, h4]
  field_simp
  ring

/-- `A_j(u) = j² u + 2j u²/2ʲ + 2u³/4ʲ`. -/
def chordA (j : ℕ) (u : ℚ) : ℚ := j ^ 2 * u + 2 * j * u ^ 2 / 2 ^ j + 2 * u ^ 3 / 4 ^ j

/-- `B_j(u) = (j + 1)² u + 2(j + 1) u²/2ʲ + 2u³/4ʲ`. -/
def chordB (j : ℕ) (u : ℚ) : ℚ :=
  (j + 1) ^ 2 * u + 2 * (j + 1) * u ^ 2 / 2 ^ j + 2 * u ^ 3 / 4 ^ j

/-- The lower end of the chord piece on `[2ʲ, 2ʲ⁺¹]` (without the factor `log² 2`) from enclosures
`u ≤ 1/y ≤ u'`, `q ≤ e^{−y} ≤ q'`. -/
def chordLowK (u u' q q' : ℚ) (j : ℕ) : ℚ :=
  q ^ (2 ^ j) * chordA j u - q' ^ (2 ^ (j + 1)) * chordB j u'

theorem chordLowK_le {y : ℝ} (hy : 0 < y) {u u' q q' : ℚ} (hu0 : 0 ≤ u) (hu : (u : ℝ) ≤ y⁻¹)
    (hu' : y⁻¹ ≤ u') (hq0 : 0 ≤ q) (hq : (q : ℝ) ≤ exp (-y)) (hq' : exp (-y) ≤ q') (j : ℕ) :
    (chordLowK u u' q q' j : ℝ) ≤
      exp (-y) ^ (2 ^ j) * (j ^ 2 * y⁻¹ + 2 * j * y⁻¹ ^ 2 / 2 ^ j + 2 * y⁻¹ ^ 3 / 4 ^ j) -
        exp (-y) ^ (2 ^ (j + 1)) *
          ((j + 1) ^ 2 * y⁻¹ + 2 * (j + 1) * y⁻¹ ^ 2 / 2 ^ j + 2 * y⁻¹ ^ 3 / 4 ^ j) := by
  have hu0' : (0 : ℝ) ≤ u := by exact_mod_cast hu0
  have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have hq'0 : (0 : ℝ) ≤ q' := (exp_pos _).le.trans hq'
  have hy0 : (0 : ℝ) ≤ y⁻¹ := (inv_pos.2 hy).le
  rw [chordLowK, chordA, chordB]
  push_cast
  gcongr

/-- **The chord lower bound in exact arithmetic**: with `u ≤ 1/y ≤ u'`, `q ≤ e^{−y} ≤ q'`,
`0 ≤ ℓ ≤ log 2` and `Σ_{j<J} chordLowK ≥ 0`, `K(y) ≥ ℓ² Σ_{j<J} chordLowK j`. -/
theorem le_K_of_bounds {y : ℝ} (hy : 0 < y) (J : ℕ) {u u' q q' ℓ : ℚ} (hu0 : 0 ≤ u)
    (hu : (u : ℝ) ≤ y⁻¹) (hu' : y⁻¹ ≤ u') (hq0 : 0 ≤ q) (hq : (q : ℝ) ≤ exp (-y))
    (hq' : exp (-y) ≤ q') (hℓ0 : 0 ≤ ℓ) (hℓ : (ℓ : ℝ) ≤ log 2)
    (hpos : 0 ≤ ∑ j ∈ Finset.range J, chordLowK u u' q q' j) :
    ((ℓ ^ 2 * ∑ j ∈ Finset.range J, chordLowK u u' q q' j : ℚ) : ℝ) ≤ K y := by
  refine le_trans ?_ (le_K_chordsTwoPow hy J)
  simp_rw [chordPiece_two_pow hy]
  rw [← Finset.mul_sum]
  have hS : (0 : ℝ) ≤ ∑ j ∈ Finset.range J, (chordLowK u u' q q' j : ℝ) := by exact_mod_cast hpos
  have hℓ0' : (0 : ℝ) ≤ ℓ := by exact_mod_cast hℓ0
  push_cast
  calc (ℓ : ℝ) ^ 2 * ∑ j ∈ Finset.range J, (chordLowK u u' q q' j : ℝ)
      ≤ log 2 ^ 2 * ∑ j ∈ Finset.range J, (chordLowK u u' q q' j : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hℓ0' hℓ 2) hS
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ chordLowK_le hy hu0 hu hu' hq0 hq hq' j) (sq_nonneg _)

/-! ### Tangents at `2ᵏ` -/

/-- `A_k ≥ log 2ᵏ − 1 + 2⁻ᵏ` from `log 2 ≤ ℓ'`. -/
def tanA (k : ℕ) (ℓ' : ℚ) : ℚ := k * ℓ' - 1 + 1 / 2 ^ k

/-- The tangent upper bound `q'^m (A_k² w + 2 A_k w²/2ᵏ + 2w³/4ᵏ)`, `w = u'/m`, for `K(m y)`. -/
def tanU (k : ℕ) (ℓ' u' q' : ℚ) (m : ℕ) : ℚ :=
  q' ^ m * (tanA k ℓ' ^ 2 * (u' / m) + 2 * tanA k ℓ' * (u' / m) ^ 2 / 2 ^ k +
    2 * (u' / m) ^ 3 / 4 ^ k)

/-- **The tangent bound at `a = 2ᵏ` in exact arithmetic**: for `m ≥ 1`, with `1/y ≤ u'`,
`e^{−y} ≤ q'` and `log 2 ≤ ℓ'`, `K(m y) ≤ tanU k ℓ' u' q' m`. -/
theorem K_mul_le_tanU {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {ℓ' u' q' : ℚ}
    (hu' : y⁻¹ ≤ u') (hq' : exp (-y) ≤ q') (hℓ' : log 2 ≤ ℓ') :
    K (m * y) ≤ tanU k ℓ' u' q' m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmy : 0 < (m : ℝ) * y := mul_pos hm0 hy
  have ha : (0 : ℝ) < 2 ^ k := by positivity
  refine (K_le_tangent hmy ha).trans ?_
  have hlog : log ((2 : ℝ) ^ k) = k * log 2 := Real.log_pow 2 k
  have hB : 0 ≤ log ((2 : ℝ) ^ k) - 1 + ((2 : ℝ) ^ k)⁻¹ := by
    have := Real.one_sub_inv_le_log_of_pos ha
    linarith
  have hA : log ((2 : ℝ) ^ k) - 1 + ((2 : ℝ) ^ k)⁻¹ ≤ (tanA k ℓ' : ℝ) := by
    rw [hlog, tanA]
    push_cast
    have : (k : ℝ) * log 2 ≤ k * ℓ' := mul_le_mul_of_nonneg_left hℓ' (Nat.cast_nonneg k)
    rw [one_div]
    linarith
  have he : exp (-(m * y)) = exp (-y) ^ m := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have hw : ((m : ℝ) * y)⁻¹ ≤ (u' : ℝ) / m := by
    rw [mul_inv, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right hu' (inv_nonneg.2 hm0.le)
  have hw0 : (0 : ℝ) ≤ ((m : ℝ) * y)⁻¹ := (inv_pos.2 hmy).le
  have hq'0 : (0 : ℝ) ≤ q' := (exp_pos _).le.trans hq'
  have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hsq : sqQ (log (2 ^ k) - 1) ((2 : ℝ) ^ k)⁻¹ (m * y) 1 =
      (log ((2 : ℝ) ^ k) - 1 + ((2 : ℝ) ^ k)⁻¹) ^ 2 * ((m : ℝ) * y)⁻¹ +
        2 * (log ((2 : ℝ) ^ k) - 1 + ((2 : ℝ) ^ k)⁻¹) * ((m : ℝ) * y)⁻¹ ^ 2 / 2 ^ k +
          2 * ((m : ℝ) * y)⁻¹ ^ 3 / 4 ^ k := by
    rw [sqQ, h4]
    field_simp
  have hA0 : (0 : ℝ) ≤ tanA k ℓ' := hB.trans hA
  rw [hsq, he, tanU]
  push_cast
  gcongr

/-! ### The series `Σ aₘ K(m x)` -/

variable {x : ℝ} {c : ℕ → ℝ} {C : ℝ}

/-- `|aₘ| K(m x) ≤ (2C/x³) (e^{−x})^m / m` for `m ≥ 1`, from `K(y) ≤ 2e^{−y}/y³`. -/
theorem abs_c_mul_K_le_div (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) {m : ℕ}
    (hm : 1 ≤ m) : |c m| * K (m * x) ≤ 2 * C / x ^ 3 * exp (-x) ^ m / m := by
  have hC := C_nonneg_of_bound hb
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hK := K_le_crude (mul_pos hm0 hx)
  have he : exp (-(m * x)) = exp (-x) ^ m := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  calc |c m| * K (m * x) ≤ C * (m : ℝ) ^ 2 * (2 * exp (-(m * x)) / (m * x) ^ 3) :=
        mul_le_mul (hb m) hK (K_nonneg _) (by positivity)
    _ = 2 * C / x ^ 3 * exp (-x) ^ m / m := by
        rw [he]
        field_simp

/-- `|aₘ| K(m x) ≤ (2C/x³) (e^{−x})^m` for every `m`. -/
theorem abs_c_mul_K_le (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (m : ℕ) :
    |c m| * K (m * x) ≤ 2 * C / x ^ 3 * exp (-x) ^ m := by
  have hC := C_nonneg_of_bound hb
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [c_zero_of_bound hb, abs_zero, zero_mul]
    positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact (abs_c_mul_K_le_div hx hb hm).trans (div_le_self (by positivity) hm1)

theorem summable_geomK (hx : 0 < x) :
    Summable fun m : ℕ ↦ 2 * C / x ^ 3 * exp (-x) ^ m :=
  (summable_geometric_of_lt_one (exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left _

/-- The terms `aₘ K(m x)` are absolutely summable. -/
theorem summable_c_mul_K (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) :
    Summable fun m : ℕ ↦ c m * K (m * x) :=
  (summable_geomK hx).of_norm_bounded fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K_nonneg _)]
    exact abs_c_mul_K_le hx hb m

/-- **The tail `m > M` is at least `−(2C/x³) e^{−(M+1)x}/((M + 1)(1 − e^{−x}))`.** -/
theorem tailK_ge (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (M : ℕ) :
    -(2 * C / x ^ 3 * exp (-x) ^ (M + 1) / ((M + 1) * (1 - exp (-x)))) ≤
      ∑' i : ℕ, c (i + (M + 1)) * K (((i + (M + 1) : ℕ) : ℝ) * x) := by
  have hC := C_nonneg_of_bound hb
  have hq0 : 0 ≤ exp (-x) := (exp_pos _).le
  have hq1 : exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hM0 : (0 : ℝ) < M + 1 := by positivity
  set g : ℕ → ℝ := fun i ↦ 2 * C / x ^ 3 / (M + 1) * exp (-x) ^ (M + 1) * exp (-x) ^ i
  have hg : Summable g :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hs : Summable fun i : ℕ ↦ c (i + (M + 1)) * K (((i + (M + 1) : ℕ) : ℝ) * x) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ c m * K (m * x)) (M + 1)).2 (summable_c_mul_K hx hb)
  have hle : ∀ i : ℕ, -g i ≤ c (i + (M + 1)) * K (((i + (M + 1) : ℕ) : ℝ) * x) := fun i ↦ by
    have h1 := abs_c_mul_K_le_div hx hb (m := i + (M + 1)) (by omega)
    have h2 := neg_abs_le (c (i + (M + 1)) * K (((i + (M + 1) : ℕ) : ℝ) * x))
    rw [abs_mul, abs_of_nonneg (K_nonneg _)] at h2
    have h3 : 2 * C / x ^ 3 * exp (-x) ^ (i + (M + 1)) / ((i + (M + 1) : ℕ) : ℝ) ≤ g i := by
      simp only [g]
      rw [pow_add, div_eq_mul_inv, div_eq_mul_inv (2 * C / x ^ 3)]
      have hiM : ((M : ℝ) + 1)⁻¹ ≥ ((i + (M + 1) : ℕ) : ℝ)⁻¹ := by
        apply inv_anti₀ hM0
        push_cast
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hP : 0 ≤ 2 * C / x ^ 3 * (exp (-x) ^ i * exp (-x) ^ (M + 1)) := by positivity
      calc 2 * C / x ^ 3 * (exp (-x) ^ i * exp (-x) ^ (M + 1)) * ((i + (M + 1) : ℕ) : ℝ)⁻¹
          ≤ 2 * C / x ^ 3 * (exp (-x) ^ i * exp (-x) ^ (M + 1)) * ((M : ℝ) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hiM hP
        _ = _ := by ring
    linarith
  have hsum : ∑' i : ℕ, g i = 2 * C / x ^ 3 * exp (-x) ^ (M + 1) / ((M + 1) * (1 - exp (-x))) := by
    simp only [g]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have : (1 : ℝ) - exp (-x) ≠ 0 := by linarith
    field_simp
  calc -(2 * C / x ^ 3 * exp (-x) ^ (M + 1) / ((M + 1) * (1 - exp (-x))))
      = ∑' i : ℕ, -g i := by rw [tsum_neg, hsum]
    _ ≤ _ := hg.neg.tsum_le_tsum hle hs

/-- **A rational certificate for `Σ aₘ K(m x) > 0`.** The coefficients `aₘ`, `m ≤ M`, are the
entries of `v`; `ℓ ≤ K(x)`; for `2 ≤ m ≤ M` with `aₘ < 0`, `K(m x) ≤ U m`; `1/x ≤ u'`,
`e^{−x} ≤ q' < 1`, `C ≤ C'`; and
`2C' u'³ q'^{M+1}/((M + 1)(1 − q')) − Σ_{2≤m≤M} min(aₘ, 0) U m < ℓ`. -/
theorem seriesK_pos_of_certificate (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (M : ℕ) (hM : 1 ≤ M) (v : List ℤ) (hv : ∀ m, m ≤ M → c m = v.getD m 0)
    (hv1 : v.getD 1 0 = 1)
    (ℓ : ℚ) (hℓ : (ℓ : ℝ) ≤ K x) (U : ℕ → ℚ)
    (hU : ∀ m, 2 ≤ m → m ≤ M → v.getD m 0 < 0 → K (m * x) ≤ U m)
    (u' q' C' : ℚ) (hu' : x⁻¹ ≤ u') (hq' : exp (-x) ≤ q') (hq1 : q' < 1) (hC : C ≤ C')
    (hcert : 2 * C' * u' ^ 3 * q' ^ (M + 1) / ((M + 1) * (1 - q')) -
      ∑ m ∈ Finset.Ico 2 (M + 1), (min (v.getD m 0 : ℚ) 0) * U m < ℓ) :
    0 < ∑' m : ℕ, c m * K (m * x) := by
  have hC0 := C_nonneg_of_bound hb
  rw [← (summable_c_mul_K hx hb).sum_add_tsum_nat_add (M + 1)]
  have htail := tailK_ge hx hb M
  -- the finite part
  have hfin : (ℓ : ℝ) + ∑ m ∈ Finset.Ico 2 (M + 1), ((min (v.getD m 0 : ℚ) 0 : ℚ) : ℝ) *
      (U m : ℝ) ≤ ∑ m ∈ Finset.range (M + 1), c m * K (m * x) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ M + 1)]
    have h01 : ∑ m ∈ Finset.Ico 0 2, c m * K (m * x) = K x := by
      rw [← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_range_one,
        c_zero_of_bound hb, hv 1 hM, hv1]
      simp
    rw [h01]
    refine add_le_add hℓ (Finset.sum_le_sum fun m hm ↦ ?_)
    rw [Finset.mem_Ico] at hm
    rw [hv m (by omega)]
    rcases lt_or_ge (v.getD m 0) 0 with hneg | hnn
    · rw [min_eq_left (by exact_mod_cast hneg.le)]
      push_cast
      exact mul_le_mul_of_nonpos_left (hU m hm.1 (by omega) hneg) (by exact_mod_cast hneg.le)
    · rw [min_eq_right (by exact_mod_cast hnn)]
      push_cast
      rw [zero_mul]
      exact mul_nonneg (by exact_mod_cast hnn) (K_nonneg _)
  -- the tail bound in rational terms
  have hq0 : 0 ≤ exp (-x) := (exp_pos _).le
  have hq1' : exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq'1 : (q' : ℝ) < 1 := by exact_mod_cast hq1
  have hxinv : 0 < x⁻¹ := inv_pos.2 hx
  have hM0 : (0 : ℝ) < M + 1 := by positivity
  have htail' : 2 * C / x ^ 3 * exp (-x) ^ (M + 1) / ((M + 1) * (1 - exp (-x))) ≤
      2 * (C' : ℝ) * u' ^ 3 * q' ^ (M + 1) / ((M + 1) * (1 - q')) := by
    have e : 2 * C / x ^ 3 = 2 * C * x⁻¹ ^ 3 := by rw [inv_pow, div_eq_mul_inv]
    rw [e]
    have hC'0 : (0 : ℝ) ≤ C' := hC0.trans hC
    have hxu : x⁻¹ ^ 3 ≤ (u' : ℝ) ^ 3 := pow_le_pow_left₀ hxinv.le hu' 3
    have hqq : exp (-x) ^ (M + 1) ≤ (q' : ℝ) ^ (M + 1) := pow_le_pow_left₀ hq0 hq' _
    have hu'0 : (0 : ℝ) ≤ u' := hxinv.le.trans hu'
    have hq'0 : (0 : ℝ) ≤ q' := hq0.trans hq'
    have hnum : 2 * C * x⁻¹ ^ 3 * exp (-x) ^ (M + 1) ≤ 2 * (C' : ℝ) * u' ^ 3 * q' ^ (M + 1) :=
      mul_le_mul (mul_le_mul (by linarith) hxu (pow_nonneg hxinv.le 3)
        (mul_nonneg two_pos.le hC'0)) hqq (pow_nonneg hq0 _)
        (mul_nonneg (mul_nonneg two_pos.le hC'0) (pow_nonneg hu'0 3))
    exact div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC'0) (pow_nonneg hu'0 3))
      (pow_nonneg hq'0 _)) hnum (mul_pos hM0 (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hM0.le)
  have hcert' : 2 * (C' : ℝ) * u' ^ 3 * q' ^ (M + 1) / ((M + 1) * (1 - q')) -
      ∑ m ∈ Finset.Ico 2 (M + 1), ((min (v.getD m 0 : ℚ) 0 : ℚ) : ℝ) * (U m : ℝ) <
        (ℓ : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hcert
    push_cast at this ⊢
    exact this
  linarith

end TauTrack.RankTwoTwist
