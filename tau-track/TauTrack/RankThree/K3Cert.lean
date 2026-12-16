/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankThree.K3

/-!
# Two-sided bounds for `K₃(y) = ∫₁^∞ log³ t · e^{−yt} dt`, and a certificate for `Σ aₘ K₃(m x) > 0`

`K₃` is the kernel of the third-derivative series `Λ_N‴(1) = 2 Σ aₘ K₃(m x)`, `x = 2π/√N`
(`ThirdDeriv.lean`). This file is `RankTwoTwist/KCert.lean` one power of `log` higher.

* `le_K3_chordsTwoPow`: **`K₃(y)` is at least the sum of the chord pieces on `[2ʲ, 2ʲ⁺¹]`,
  `j < J`**, from `log t ≥ log 2 · (j − 1 + t/2ʲ) ≥ 0` there; `cubeChordPiece_two_pow`: each piece
  is `log³ 2 · (q^{2ʲ} A_j(u) − q^{2ʲ⁺¹} B_j(u))`, `u = 1/y`, `q = e^{−y}`, with
  `A_j(u) = j³u + 3j²u²/2ʲ + 6ju³/4ʲ + 6u⁴/8ʲ` and `B_j` the same with `j + 1` in place of `j`.
* `le_K3_of_bounds`: the chord bound from rational enclosures `u ≤ 1/y ≤ u'`, `q ≤ e^{−y} ≤ q'`,
  `ℓ ≤ log 2`.
* `K3_mul_le_tanU3`: **the tangent bound at `a = 2ᵏ`**, `K₃(m y) ≤ q'^m T_k(ℓ', u'/m)`, from
  `log t ≤ log a − 1 + t/a` and enclosures `1/y ≤ u'`, `e^{−y} ≤ q'`, `log 2 ≤ ℓ'`.
* `seriesK3_pos_of_certificate`: **a rational certificate for `Σ aₘ K₃(m x) > 0`** when
  `|aₘ| ≤ C m²`: exact `aₘ` for `m ≤ M`, lower bounds `Lₘ ≤ K₃(m x)` where `aₘ > 0`, upper bounds
  `K₃(m x) ≤ Uₘ` where `aₘ < 0`, and the tail `m > M` from `K₃(y) ≤ 6e^{−y}/y⁴`.

The comparison of `log` with its tangents and chords is classical (concavity); the closed forms are
integration by parts.
-/

open Real MeasureTheory Set Filter Topology
open TauTrack.BSDLadder.Rank389 (log_ge_chord)
open TauTrack.TwistFamily.DerivSeries (c_zero_of_bound C_nonneg_of_bound)
open TauTrack.RankTwoTwist (tanA)

noncomputable section

namespace TauTrack.RankThree

/-! ### Dyadic chords -/

/-- One chord piece: `∫_c^{2c} (log c − log 2 + (log 2/c) t)³ e^{−yt} dt` in closed form. -/
def cubeChordPiece (y c : ℝ) : ℝ :=
  exp (-y * c) * cubQ (log c - log 2) (log 2 / c) y c -
    exp (-y * (2 * c)) * cubQ (log c - log 2) (log 2 / c) y (2 * c)

/-- **The chord piece is at most `∫_c^{2c} log³ t · e^{−yt} dt`** for `c ≥ 1`. -/
theorem cubeChordPiece_le {y c : ℝ} (hy : 0 < y) (hc : 1 ≤ c) :
    cubeChordPiece y c ≤ ∫ t in c..(2 * c), log t ^ 3 * exp (-y * t) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  rw [cubeChordPiece, ← integral_cub_mul_exp_interval _ _ hy]
  refine intervalIntegral.integral_mono_on (by linarith)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (log c - log 2 + log 2 / c * t) ^ 3 * exp (-y * t)).intervalIntegrable c (2 * c))
    (intervalIntegrable_log_cube_mul_exp y hc0 (by linarith)) fun t ht ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hch := log_ge_chord hc0 ht.1 ht.2
  have e : log c - log 2 + log 2 / c * t = log c + (t / c - 1) * log 2 := by
    field_simp
    ring
  have hnn : 0 ≤ log c - log 2 + log 2 / c * t := by
    have h1 : 0 ≤ log c := log_nonneg hc
    have h2 : 0 ≤ (t / c - 1) * log 2 :=
      mul_nonneg (by rw [sub_nonneg, le_div_iff₀ hc0]; linarith [ht.1]) (log_nonneg one_le_two)
    linarith
  exact pow_le_pow_left₀ hnn (by linarith) 3

/-- **`K₃(y)` is at least the sum of the chord pieces on `[2ʲ, 2ʲ⁺¹]`, `j < J`.** -/
theorem le_K3_chordsTwoPow {y : ℝ} (hy : 0 < y) (J : ℕ) :
    ∑ j ∈ Finset.range J, cubeChordPiece y (2 ^ j) ≤ K3 y := by
  have hint : ∀ J : ℕ, ∑ j ∈ Finset.range J, cubeChordPiece y (2 ^ j) ≤
      ∫ t in (1 : ℝ)..2 ^ J, log t ^ 3 * exp (-y * t) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have hJ : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
      have i1 := intervalIntegrable_log_cube_mul_exp y (a := 1) (b := 2 ^ J) one_pos
        (by positivity)
      have i2 := intervalIntegrable_log_cube_mul_exp y (a := 2 ^ J) (b := 2 * 2 ^ J)
        (by positivity) (by positivity)
      rw [Finset.sum_range_succ, pow_succ, mul_comm _ (2 : ℝ),
        ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
      exact add_le_add ih (cubeChordPiece_le hy hJ)
  refine (hint J).trans ?_
  rw [intervalIntegral.integral_of_le (one_le_pow₀ one_le_two), K3]
  refine setIntegral_mono_set (integrableOn_K3 hy)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦
      log_cube_mul_exp_nonneg y ht.out.le)) (Eventually.of_forall fun t ht ↦ ?_)
  exact (show (1 : ℝ) < t from ht.1 : t ∈ Ioi (1 : ℝ))

/-- The chord piece on `[2ʲ, 2ʲ⁺¹]` in powers of `q = e^{−y}` and `u = 1/y`. -/
theorem cubeChordPiece_two_pow {y : ℝ} (hy : 0 < y) (j : ℕ) :
    cubeChordPiece y (2 ^ j) = log 2 ^ 3 *
      (exp (-y) ^ (2 ^ j) * (j ^ 3 * y⁻¹ + 3 * j ^ 2 * y⁻¹ ^ 2 / 2 ^ j +
          6 * j * y⁻¹ ^ 3 / 4 ^ j + 6 * y⁻¹ ^ 4 / 8 ^ j) -
        exp (-y) ^ (2 ^ (j + 1)) * ((j + 1) ^ 3 * y⁻¹ + 3 * (j + 1) ^ 2 * y⁻¹ ^ 2 / 2 ^ j +
          6 * (j + 1) * y⁻¹ ^ 3 / 4 ^ j + 6 * y⁻¹ ^ 4 / 8 ^ j)) := by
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
  have h8 : (8 : ℝ) ^ j = (2 ^ j) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [cubeChordPiece, h1, h2, cubQ, cubQ, Real.log_pow, h4, h8]
  field_simp
  ring

/-- `A_j(u) = j³u + 3j²u²/2ʲ + 6ju³/4ʲ + 6u⁴/8ʲ`. -/
def cubeChordA (j : ℕ) (u : ℚ) : ℚ :=
  j ^ 3 * u + 3 * j ^ 2 * u ^ 2 / 2 ^ j + 6 * j * u ^ 3 / 4 ^ j + 6 * u ^ 4 / 8 ^ j

/-- `B_j(u) = (j + 1)³u + 3(j + 1)²u²/2ʲ + 6(j + 1)u³/4ʲ + 6u⁴/8ʲ`. -/
def cubeChordB (j : ℕ) (u : ℚ) : ℚ :=
  (j + 1) ^ 3 * u + 3 * (j + 1) ^ 2 * u ^ 2 / 2 ^ j + 6 * (j + 1) * u ^ 3 / 4 ^ j +
    6 * u ^ 4 / 8 ^ j

/-- The lower end of the chord piece on `[2ʲ, 2ʲ⁺¹]` (without the factor `log³ 2`) from enclosures
`u ≤ 1/y ≤ u'`, `q ≤ e^{−y} ≤ q'`. -/
def chordLowK3 (u u' q q' : ℚ) (j : ℕ) : ℚ :=
  q ^ (2 ^ j) * cubeChordA j u - q' ^ (2 ^ (j + 1)) * cubeChordB j u'

theorem chordLowK3_le {y : ℝ} (hy : 0 < y) {u u' q q' : ℚ} (hu0 : 0 ≤ u) (hu : (u : ℝ) ≤ y⁻¹)
    (hu' : y⁻¹ ≤ u') (hq0 : 0 ≤ q) (hq : (q : ℝ) ≤ exp (-y)) (hq' : exp (-y) ≤ q') (j : ℕ) :
    (chordLowK3 u u' q q' j : ℝ) ≤
      exp (-y) ^ (2 ^ j) * (j ^ 3 * y⁻¹ + 3 * j ^ 2 * y⁻¹ ^ 2 / 2 ^ j +
          6 * j * y⁻¹ ^ 3 / 4 ^ j + 6 * y⁻¹ ^ 4 / 8 ^ j) -
        exp (-y) ^ (2 ^ (j + 1)) * ((j + 1) ^ 3 * y⁻¹ + 3 * (j + 1) ^ 2 * y⁻¹ ^ 2 / 2 ^ j +
          6 * (j + 1) * y⁻¹ ^ 3 / 4 ^ j + 6 * y⁻¹ ^ 4 / 8 ^ j) := by
  have hu0' : (0 : ℝ) ≤ u := by exact_mod_cast hu0
  have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have hq'0 : (0 : ℝ) ≤ q' := (exp_pos _).le.trans hq'
  have hy0 : (0 : ℝ) ≤ y⁻¹ := (inv_pos.2 hy).le
  rw [chordLowK3, cubeChordA, cubeChordB]
  push_cast
  gcongr

/-- **The chord lower bound in exact arithmetic**: with `u ≤ 1/y ≤ u'`, `q ≤ e^{−y} ≤ q'`,
`0 ≤ ℓ ≤ log 2` and `Σ_{j<J} chordLowK3 ≥ 0`, `K₃(y) ≥ ℓ³ Σ_{j<J} chordLowK3 j`. -/
theorem le_K3_of_bounds {y : ℝ} (hy : 0 < y) (J : ℕ) {u u' q q' ℓ : ℚ} (hu0 : 0 ≤ u)
    (hu : (u : ℝ) ≤ y⁻¹) (hu' : y⁻¹ ≤ u') (hq0 : 0 ≤ q) (hq : (q : ℝ) ≤ exp (-y))
    (hq' : exp (-y) ≤ q') (hℓ0 : 0 ≤ ℓ) (hℓ : (ℓ : ℝ) ≤ log 2)
    (hpos : 0 ≤ ∑ j ∈ Finset.range J, chordLowK3 u u' q q' j) :
    ((ℓ ^ 3 * ∑ j ∈ Finset.range J, chordLowK3 u u' q q' j : ℚ) : ℝ) ≤ K3 y := by
  refine le_trans ?_ (le_K3_chordsTwoPow hy J)
  simp_rw [cubeChordPiece_two_pow hy]
  rw [← Finset.mul_sum]
  have hS : (0 : ℝ) ≤ ∑ j ∈ Finset.range J, (chordLowK3 u u' q q' j : ℝ) := by
    exact_mod_cast hpos
  have hℓ0' : (0 : ℝ) ≤ ℓ := by exact_mod_cast hℓ0
  push_cast
  calc (ℓ : ℝ) ^ 3 * ∑ j ∈ Finset.range J, (chordLowK3 u u' q q' j : ℝ)
      ≤ log 2 ^ 3 * ∑ j ∈ Finset.range J, (chordLowK3 u u' q q' j : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hℓ0' hℓ 3) hS
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ chordLowK3_le hy hu0 hu hu' hq0 hq hq' j)
        (pow_nonneg (log_nonneg one_le_two) 3)

/-! ### Tangents at `2ᵏ` -/

/-- The tangent upper bound
`q'^m (A_k³ w + 3A_k² w²/2ᵏ + 6A_k w³/4ᵏ + 6w⁴/8ᵏ)`, `w = u'/m`, for `K₃(m y)`. -/
def tanU3 (k : ℕ) (ℓ' u' q' : ℚ) (m : ℕ) : ℚ :=
  q' ^ m * (tanA k ℓ' ^ 3 * (u' / m) + 3 * tanA k ℓ' ^ 2 * (u' / m) ^ 2 / 2 ^ k +
    6 * tanA k ℓ' * (u' / m) ^ 3 / 4 ^ k + 6 * (u' / m) ^ 4 / 8 ^ k)

/-- **The tangent bound at `a = 2ᵏ` in exact arithmetic**: for `m ≥ 1`, with `1/y ≤ u'`,
`e^{−y} ≤ q'` and `log 2 ≤ ℓ'`, `K₃(m y) ≤ tanU3 k ℓ' u' q' m`. -/
theorem K3_mul_le_tanU3 {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {ℓ' u' q' : ℚ}
    (hu' : y⁻¹ ≤ u') (hq' : exp (-y) ≤ q') (hℓ' : log 2 ≤ ℓ') :
    K3 (m * y) ≤ tanU3 k ℓ' u' q' m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmy : 0 < (m : ℝ) * y := mul_pos hm0 hy
  have ha : (0 : ℝ) < 2 ^ k := by positivity
  refine (K3_le_tangent hmy ha).trans ?_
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
  have h8 : (8 : ℝ) ^ k = (2 ^ k) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hcub : cubQ (log (2 ^ k) - 1) ((2 : ℝ) ^ k)⁻¹ (m * y) 1 =
      (log ((2 : ℝ) ^ k) - 1 + ((2 : ℝ) ^ k)⁻¹) ^ 3 * ((m : ℝ) * y)⁻¹ +
        3 * (log ((2 : ℝ) ^ k) - 1 + ((2 : ℝ) ^ k)⁻¹) ^ 2 * ((m : ℝ) * y)⁻¹ ^ 2 / 2 ^ k +
          6 * (log ((2 : ℝ) ^ k) - 1 + ((2 : ℝ) ^ k)⁻¹) * ((m : ℝ) * y)⁻¹ ^ 3 / 4 ^ k +
            6 * ((m : ℝ) * y)⁻¹ ^ 4 / 8 ^ k := by
    rw [cubQ, h4, h8]
    field_simp
  have hA0 : (0 : ℝ) ≤ tanA k ℓ' := hB.trans hA
  rw [hcub, he, tanU3]
  push_cast
  gcongr

/-! ### The certificate -/

variable {x : ℝ} {c : ℕ → ℝ} {C : ℝ}

/-- **A rational certificate for `Σ aₘ K₃(m x) > 0`.** The coefficients `aₘ`, `m ≤ M`, are the
entries of `v`; `Lb m ≤ K₃(m x)` where `aₘ > 0` and `K₃(m x) ≤ Ub m` where `aₘ < 0`; `1/x ≤ u'`,
`e^{−x} ≤ q' < 1`, `C ≤ C'`; and
`6C' u'⁴ q'^{M+1}/((M + 1)²(1 − q')) < Σ_{m≤M} (max(aₘ, 0) Lb m + min(aₘ, 0) Ub m)`. -/
theorem seriesK3_pos_of_certificate (hx : 0 < x) (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (M : ℕ) (v : List ℤ) (hv : ∀ m, m ≤ M → c m = v.getD m 0) (Lb Ub : ℕ → ℚ)
    (hLb : ∀ m, m ≤ M → 0 < v.getD m 0 → (Lb m : ℝ) ≤ K3 (m * x))
    (hUb : ∀ m, m ≤ M → v.getD m 0 < 0 → K3 (m * x) ≤ Ub m)
    (u' q' C' : ℚ) (hu' : x⁻¹ ≤ u') (hq' : exp (-x) ≤ q') (hq1 : q' < 1) (hC : C ≤ C')
    (hcert : 6 * C' * u' ^ 4 * q' ^ (M + 1) / ((M + 1) ^ 2 * (1 - q')) <
      ∑ m ∈ Finset.range (M + 1),
        (max (v.getD m 0 : ℚ) 0 * Lb m + min (v.getD m 0 : ℚ) 0 * Ub m)) :
    0 < ∑' m : ℕ, c m * K3 (m * x) := by
  have hC0 := C_nonneg_of_bound hb
  rw [← (summable_c_mul_K3 hx hb).sum_add_tsum_nat_add (M + 1)]
  have htail := tailK3_ge hx hb M
  have hfin : ∑ m ∈ Finset.range (M + 1),
      (((max (v.getD m 0 : ℚ) 0 * Lb m + min (v.getD m 0 : ℚ) 0 * Ub m : ℚ)) : ℝ) ≤
      ∑ m ∈ Finset.range (M + 1), c m * K3 (m * x) := by
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hmM : m ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [hv m hmM]
    rcases lt_trichotomy (v.getD m 0) 0 with hneg | hzero | hpos
    · rw [max_eq_right (by exact_mod_cast hneg.le), min_eq_left (by exact_mod_cast hneg.le)]
      push_cast
      rw [zero_mul, zero_add]
      exact mul_le_mul_of_nonpos_left (hUb m hmM hneg) (by exact_mod_cast hneg.le)
    · rw [hzero]
      simp
    · rw [max_eq_left (by exact_mod_cast hpos.le), min_eq_right (by exact_mod_cast hpos.le)]
      push_cast
      rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hLb m hmM hpos) (by exact_mod_cast hpos.le)
  have hq0 : 0 ≤ exp (-x) := (exp_pos _).le
  have hq'1 : (q' : ℝ) < 1 := by exact_mod_cast hq1
  have hxinv : 0 < x⁻¹ := inv_pos.2 hx
  have hM0 : (0 : ℝ) < ((M : ℝ) + 1) ^ 2 := by positivity
  have htail' : 6 * C / x ^ 4 * exp (-x) ^ (M + 1) / (((M : ℝ) + 1) ^ 2 * (1 - exp (-x))) ≤
      6 * (C' : ℝ) * u' ^ 4 * q' ^ (M + 1) / (((M : ℝ) + 1) ^ 2 * (1 - q')) := by
    have e : 6 * C / x ^ 4 = 6 * C * x⁻¹ ^ 4 := by rw [inv_pow, div_eq_mul_inv]
    rw [e]
    have hC'0 : (0 : ℝ) ≤ C' := hC0.trans hC
    have hxu : x⁻¹ ^ 4 ≤ (u' : ℝ) ^ 4 := pow_le_pow_left₀ hxinv.le hu' 4
    have hqq : exp (-x) ^ (M + 1) ≤ (q' : ℝ) ^ (M + 1) := pow_le_pow_left₀ hq0 hq' _
    have hu'0 : (0 : ℝ) ≤ u' := hxinv.le.trans hu'
    have hq'0 : (0 : ℝ) ≤ q' := hq0.trans hq'
    have hnum : 6 * C * x⁻¹ ^ 4 * exp (-x) ^ (M + 1) ≤ 6 * (C' : ℝ) * u' ^ 4 * q' ^ (M + 1) :=
      mul_le_mul (mul_le_mul (by linarith) hxu (pow_nonneg hxinv.le 4)
        (by positivity)) hqq (pow_nonneg hq0 _) (by positivity)
    exact div_le_div₀ (by positivity) hnum (mul_pos hM0 (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hM0.le)
  have hcert' : 6 * (C' : ℝ) * u' ^ 4 * q' ^ (M + 1) / (((M : ℝ) + 1) ^ 2 * (1 - q')) <
      ∑ m ∈ Finset.range (M + 1),
        (((max (v.getD m 0 : ℚ) 0 * Lb m + min (v.getD m 0 : ℚ) 0 * Ub m : ℚ)) : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 hcert
    push_cast at this ⊢
    exact this
  linarith

end TauTrack.RankThree
