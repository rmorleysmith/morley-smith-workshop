/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Petersson1719

/-!
# Certificates for the lattice index: central values from above, `Ω⁻` from below

`Lattice17` reduces the Petersson identity at a level with a period bridge `B : PeriodBridge N W`,
`Δ(W) < 0`, to one inequality `√|D₀| · L(f ⊗ χ_{D₀}, 1) < 2Ω⁻(W)` at a discriminant where the
integer index `√|D₀| L(f ⊗ χ_{D₀}, 1)/Ω⁻` is `1`. This file turns both sides of that inequality
into rational certificates checked by the kernel.

**The central value from above, with signs** (`L_one_le_signed`). For `F` of root number `+1` with
real coefficients `|aₘ| ≤ m²`, `L(F, 1) = 2 Σ aₘ e^{−m x}/m`, `x = 2π/√N`, so
`L(F, 1) ≤ 2 Σ_{m ≤ M} aₘ e^{−m x}/m + (4/x) r^{M+1}/(1 − r)`, `r = e^{−x/2}`. With an enclosure
`q_l ≤ e^{−x} ≤ q_h`, the finite sum is at most `upperSum a M q_l q_h`, a rational number
(`sum_le_upperSum`: `q_h` on positive terms, `q_l` on negative ones).

**`Ω⁻` from below by pieces** (`realPeriod_ge_of_cert`). For `Ψ₂Sq(x) = 4x³ + βx² + γx + δ`
with rational coefficients, a partition `a₀ < b₁ < … < b_n` and rationals `sᵢ` with
`0 < Ψ₂Sq ≤ sᵢ²` on `(b_{i−1}, bᵢ)` (`cubicLo`, `cubicHi`: Taylor's expansion at the midpoint),
and a tail `0 < Ψ₂Sq(x) ≤ C (x − s)³` beyond `b_n` (checked on the coefficients of
`Ψ₂Sq(b_n + y)`), the real period is at least `2 Σ (bᵢ − b_{i−1})/sᵢ + 4/t`, `t² ≥ C(b_n − s)`.
Every condition is a Boolean computation over `ℚ` (`piecesOK`, `tailOK`).

**Assembly** (`petersson_of_lt`): with Gross's formula at `D₀`, `L(f, 1) = q Ω(W)` and the
inequality, `8π² ⟨f, f⟩ = (4q/c) Ω(W) Ω⁻(W)` where `c = t_{D₀}²/P` is Gross's constant at `D₀`.

The series is that of J. Cremona, *Algorithms for modular elliptic curves*, §2.13; the identity is
D. Zagier's (Canad. Math. Bull. 28 (1985)). No novelty is claimed.
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti MeasureTheory Set Filter
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD peterssonInnerCosetsMF)
open TauTrack.RankLadder (Kk Kk_nonneg HasRootNumber)
open TauTrack.TwistFamily.DerivSeries (xN xN_pos c_zero_of_bound)
open scoped Real ENNReal

namespace TauTrack.Corners.ShaAmplitude

/-! ### 1. The central value with signs -/

section Signed

variable {c : ℕ → ℝ}

/-- **`L(F, 1)` from above, keeping the signs of the coefficients.** -/
theorem L_one_le_signed {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : CuspForm Γ 2} {N : ℕ}
    [NeZero N] (h : HasRootNumber F N 1) (h1 : (1 : ℝ) ∈ Γ.strictPeriods)
    (hc : ∀ m, (UpperHalfPlane.qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ 1 * (m : ℝ) ^ 2) (M : ℕ) :
    ∃ ℓ : ℝ, ModularForm.L two_pos F 1 = ℓ ∧
      ℓ ≤ 2 * ∑ m ∈ Finset.range (M + 1), c m * Real.exp (-xN N) ^ m / m +
        4 / xN N * Real.exp (-xN N / 2) ^ (M + 1) / (1 - Real.exp (-xN N / 2)) := by
  have h' : HasRootNumber F N ((-1) ^ (0 : ℕ)) := by rwa [pow_zero]
  have hL := TauTrack.RankLadder.iteratedDeriv_L_eq_series h' h1 hc hb (by simp)
  rw [iteratedDeriv_zero] at hL
  refine ⟨_, hL, ?_⟩
  have hx : 0 < xN N := xN_pos N
  set x := xN N
  rw [← (TauTrack.RankLadder.summable_c_mul_Kk hx hb 0).sum_add_tsum_nat_add (M + 1)]
  have htail := tail_Kk_zero_le hx hb M
  have hfin : ∀ m ∈ Finset.range (M + 1),
      x * (c m * Kk 0 (m * x)) = c m * Real.exp (-x) ^ m / m := fun m _ ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [c_zero_of_bound hb]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [Kk_zero_eq (mul_pos hm0 hx)]
    have hq : Real.exp (-(m * x)) = Real.exp (-x) ^ m := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [hq]
    field_simp
  have hsum := Finset.sum_congr rfl hfin
  rw [← Finset.mul_sum] at hsum
  have htail' := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 2 * x)
  have e : 2 * x * (2 / x ^ 2 * Real.exp (-x / 2) ^ (M + 1) / (1 - Real.exp (-x / 2))) =
      4 / x * Real.exp (-x / 2) ^ (M + 1) / (1 - Real.exp (-x / 2)) := by
    field_simp
    ring
  rw [e] at htail'
  nlinarith

end Signed

/-- **The rational upper sum**: `Σ_{m ≤ M} aₘ q^m/m` with `q = q_h` on positive terms and `q = q_l`
on negative ones. -/
def upperSum (a : ℕ → ℤ) (M : ℕ) (ql qh : ℚ) : ℚ :=
  ∑ m ∈ Finset.range (M + 1), (if 0 ≤ a m then (a m : ℚ) * qh ^ m else (a m : ℚ) * ql ^ m) / m

theorem sum_le_upperSum (a : ℕ → ℤ) (M : ℕ) {ql qh : ℚ} {e : ℝ} (hql : 0 ≤ ql)
    (hl : (ql : ℝ) ≤ e) (hh : e ≤ qh) :
    ∑ m ∈ Finset.range (M + 1), ((a m : ℤ) : ℝ) * e ^ m / m ≤ ((upperSum a M ql qh : ℚ) : ℝ) := by
  rw [upperSum, Rat.cast_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hql' : (0 : ℝ) ≤ ql := by exact_mod_cast hql
  by_cases ha : 0 ≤ a m
  · rw [if_pos ha]
    push_cast
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hql'.trans hl) hh m)
      (by exact_mod_cast ha)
  · rw [if_neg ha]
    push_cast
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have ha' : ((a m : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (not_le.1 ha).le
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hql' hl m) ha'

/-! ### 2. Cubic bounds on an interval -/

/-- `4x³ + βx² + γx + δ`. -/
def cubicEval (β γ δ x : ℚ) : ℚ := 4 * x ^ 3 + β * x ^ 2 + γ * x + δ

/-- Upper bound of the cubic on `[a, b]` from Taylor's expansion at the midpoint. -/
def cubicHi (β γ δ a b : ℚ) : ℚ :=
  cubicEval β γ δ ((a + b) / 2) + |12 * ((a + b) / 2) ^ 2 + 2 * β * ((a + b) / 2) + γ| * ((b - a) / 2)
    + max (12 * ((a + b) / 2) + β) 0 * ((b - a) / 2) ^ 2 + 4 * ((b - a) / 2) ^ 3

/-- Lower bound of the cubic on `[a, b]`. -/
def cubicLo (β γ δ a b : ℚ) : ℚ :=
  cubicEval β γ δ ((a + b) / 2) - |12 * ((a + b) / 2) ^ 2 + 2 * β * ((a + b) / 2) + γ| * ((b - a) / 2)
    + min (12 * ((a + b) / 2) + β) 0 * ((b - a) / 2) ^ 2 - 4 * ((b - a) / 2) ^ 3

theorem cubic_bounds (β γ δ a b : ℚ) {x : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b) :
    ((cubicLo β γ δ a b : ℚ) : ℝ) ≤ 4 * x ^ 3 + β * x ^ 2 + γ * x + δ ∧
      4 * x ^ 3 + β * x ^ 2 + γ * x + δ ≤ ((cubicHi β γ δ a b : ℚ) : ℝ) := by
  simp only [cubicLo, cubicHi, cubicEval]
  push_cast
  set c : ℝ := ((a : ℝ) + b) / 2
  set w : ℝ := ((b : ℝ) - a) / 2
  set t : ℝ := x - c
  have hw : |t| ≤ w := by
    rw [abs_le]; constructor <;> simp only [t, c, w] <;> linarith
  have hw0 : 0 ≤ w := (abs_nonneg t).trans hw
  have hx : x = c + t := by ring
  have hexp : 4 * x ^ 3 + β * x ^ 2 + γ * x + δ =
      (4 * c ^ 3 + β * c ^ 2 + γ * c + δ) + (12 * c ^ 2 + 2 * β * c + γ) * t +
        (12 * c + β) * t ^ 2 + 4 * t ^ 3 := by
    rw [hx]; ring
  rw [hexp]
  set p1 : ℝ := 12 * c ^ 2 + 2 * β * c + γ
  set p2 : ℝ := 12 * c + β
  have h1 : |p1 * t| ≤ |p1| * w := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have ht2 : t ^ 2 ≤ w ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have ht3 : |t ^ 3| ≤ w ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw 3
  have ht20 : 0 ≤ t ^ 2 := sq_nonneg t
  have hmax : p2 * t ^ 2 ≤ max p2 0 * w ^ 2 := by
    rcases le_total p2 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; exact mul_le_mul_of_nonneg_left ht2 h
  have hmin : min p2 0 * w ^ 2 ≤ p2 * t ^ 2 := by
    rcases le_total p2 0 with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have a1 := abs_le.1 h1
  have a3 := abs_le.1 ht3
  constructor <;> nlinarith

/-! ### 3. The real period from below by a list of pieces -/

/-- The pieces `(bᵢ, sᵢ)` after the start `a` are valid for the cubic. -/
def piecesOK (β γ δ : ℚ) : ℚ → List (ℚ × ℚ) → Bool
  | _, [] => true
  | a, (b, s) :: rest =>
      decide (a < b) && decide (0 < s) && decide (0 < cubicLo β γ δ a b) &&
        decide (cubicHi β γ δ a b ≤ s ^ 2) && piecesOK β γ δ b rest

/-- `Σ (bᵢ − b_{i−1})/sᵢ`. -/
def piecesSum : ℚ → List (ℚ × ℚ) → ℚ
  | _, [] => 0
  | a, (b, s) :: rest => (b - a) / s + piecesSum b rest

/-- The last breakpoint. -/
def piecesEnd : ℚ → List (ℚ × ℚ) → ℚ
  | a, [] => a
  | _, (b, _) :: rest => piecesEnd b rest

/-- The tail beyond `b`: `0 < Ψ₂Sq(x) ≤ C(x − s)³` for `x > b`, from the coefficients of
`Ψ₂Sq(b + y)`, and `C (b − s) ≤ t²`. -/
def tailOK (β γ δ b s C t : ℚ) : Bool :=
  decide (s < b) && decide (4 ≤ C) && decide (0 ≤ 12 * b + β) &&
    decide (0 ≤ 12 * b ^ 2 + 2 * β * b + γ) && decide (0 < cubicEval β γ δ b) &&
    decide (12 * b + β ≤ 3 * C * (b - s)) &&
    decide (12 * b ^ 2 + 2 * β * b + γ ≤ 3 * C * (b - s) ^ 2) &&
    decide (cubicEval β γ δ b ≤ C * (b - s) ^ 3) && decide (0 < t) && decide (C * (b - s) ≤ t ^ 2)

section Pieces

variable (W : WeierstrassCurve ℝ) [W.IsElliptic] (β γ δ : ℚ)
  (hΨ : ∀ x : ℝ, W.Ψ₂Sq.eval x = 4 * x ^ 3 + β * x ^ 2 + γ * x + δ)
include hΨ

theorem lintegral_Ioi_ge_pieces : ∀ (L : List (ℚ × ℚ)) (a : ℚ), piecesOK β γ δ a L = true →
    ENNReal.ofReal (piecesSum a L) + ∫⁻ x in Ioi ((piecesEnd a L : ℚ) : ℝ),
        ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ ≤
      ∫⁻ x in Ioi (a : ℝ), ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹
  | [], a, _ => by simp [piecesSum, piecesEnd]
  | (b, s) :: rest, a, h => by
    simp only [piecesOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hab, hs⟩, hlo⟩, hhi⟩, hrest⟩ := h
    have ih := lintegral_Ioi_ge_pieces rest b hrest
    simp only [piecesSum, piecesEnd]
    set f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hpiece : ENNReal.ofReal ((b - a) / s : ℚ) ≤ ∫⁻ x in Ioo (a : ℝ) b, f x := by
      have hconst : ∫⁻ _ in Ioo (a : ℝ) b, ENNReal.ofReal (s : ℝ)⁻¹ =
          ENNReal.ofReal ((b - a) / s : ℚ) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (inv_nonneg.2 hs'.le)]
        congr 1
        push_cast
        ring
      rw [← hconst]
      refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun x hx ↦ ?_)
      rw [Set.mem_Ioo] at hx
      obtain ⟨hl, hu⟩ := cubic_bounds β γ δ a b hx.1.le hx.2.le
      have hlo' : (0 : ℝ) < cubicLo β γ δ a b := by exact_mod_cast hlo
      have hhi' : ((cubicHi β γ δ a b : ℚ) : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hhi
      have hpos : 0 < W.Ψ₂Sq.eval x := by rw [hΨ]; linarith
      have hle : Real.sqrt (W.Ψ₂Sq.eval x) ≤ s := by
        rw [Real.sqrt_le_left hs'.le, hΨ]
        linarith
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.sqrt_pos.2 hpos) hle)
    have hdisj : Disjoint (Ioo (a : ℝ) b) (Ioi (b : ℝ)) :=
      Set.disjoint_left.2 fun x hx hy ↦ by
        rw [Set.mem_Ioo] at hx; rw [Set.mem_Ioi] at hy; linarith [hx.2]
    have hsub : Ioo (a : ℝ) b ∪ Ioi (b : ℝ) ⊆ Ioi (a : ℝ) := by
      intro x hx
      rcases hx with hx | hx
      · exact hx.1
      · exact hab'.trans hx
    have hsumnn : (0 : ℚ) ≤ (b - a) / s := div_nonneg (by linarith) hs.le
    calc ENNReal.ofReal (((b - a) / s + piecesSum b rest : ℚ) : ℝ) +
          ∫⁻ x in Ioi ((piecesEnd b rest : ℚ) : ℝ), f x
        ≤ ENNReal.ofReal ((b - a) / s : ℚ) + (ENNReal.ofReal (piecesSum b rest) +
            ∫⁻ x in Ioi ((piecesEnd b rest : ℚ) : ℝ), f x) := by
          rw [← add_assoc]
          gcongr
          rw [Rat.cast_add]
          exact ENNReal.ofReal_add_le
      _ ≤ (∫⁻ x in Ioo (a : ℝ) b, f x) + ∫⁻ x in Ioi (b : ℝ), f x := add_le_add hpiece ih
      _ = ∫⁻ x in Ioo (a : ℝ) b ∪ Ioi (b : ℝ), f x := (lintegral_union measurableSet_Ioi hdisj).symm
      _ ≤ ∫⁻ x in Ioi (a : ℝ), f x := lintegral_mono_set hsub

theorem lintegral_Ioi_ge_tail {b s C t : ℚ} (h : tailOK β γ δ b s C t = true) :
    ENNReal.ofReal ((2 / t : ℚ) : ℝ) ≤
      ∫⁻ x in Ioi (b : ℝ), ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ := by
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsb, hC4⟩, hq2⟩, hq1⟩, hq0⟩, h2⟩, h1⟩, h0⟩, ht⟩, htC⟩ := h
  have hsb' : (s : ℝ) < b := by exact_mod_cast hsb
  have hC : (0 : ℝ) < C := by have : (4 : ℚ) ≤ C := hC4; exact_mod_cast (by linarith : (0 : ℚ) < C)
  calc ENNReal.ofReal ((2 / t : ℚ) : ℝ)
      ≤ ENNReal.ofReal (2 / Real.sqrt (C * (b - s))) := by
        apply ENNReal.ofReal_le_ofReal
        have ht' : (0 : ℝ) < t := by exact_mod_cast ht
        have hCd : (0 : ℝ) < C * (b - s) := mul_pos hC (by linarith)
        have hsq : Real.sqrt (C * (b - s)) ≤ t := by
          rw [Real.sqrt_le_left ht'.le]
          exact_mod_cast htC
        push_cast
        exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hCd) hsq
    _ = ∫⁻ x in Ioi (b : ℝ), ENNReal.ofReal (Real.sqrt (C * (x - s) ^ 3))⁻¹ :=
        (lintegral_Ioi_inv_sqrt_cube_sub hsb' hC).symm
    _ ≤ ∫⁻ x in Ioi (b : ℝ), ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx ↦ ?_)
        rw [Set.mem_Ioi] at hx
        set y : ℝ := x - b
        have hy : 0 < y := by simp only [y]; linarith
        have hxy : x = b + y := by ring
        have e1 : W.Ψ₂Sq.eval x = 4 * y ^ 3 + (12 * b + β) * y ^ 2 +
            (12 * b ^ 2 + 2 * β * b + γ) * y + (4 * b ^ 3 + β * b ^ 2 + γ * b + δ) := by
          rw [hΨ, hxy]; ring
        have e2 : (C : ℝ) * (x - s) ^ 3 = C * y ^ 3 + 3 * C * (b - s) * y ^ 2 +
            3 * C * (b - s) ^ 2 * y + C * (b - s) ^ 3 := by
          rw [hxy]; ring
        have q2 : (0 : ℝ) ≤ 12 * b + β := by exact_mod_cast hq2
        have q1 : (0 : ℝ) ≤ 12 * b ^ 2 + 2 * β * b + γ := by exact_mod_cast hq1
        have q0 : (0 : ℝ) < 4 * b ^ 3 + β * b ^ 2 + γ * b + δ := by
          have := hq0; simp only [cubicEval] at this; exact_mod_cast this
        have c2 : (12 * b + β : ℝ) ≤ 3 * C * (b - s) := by exact_mod_cast h2
        have c1 : (12 * b ^ 2 + 2 * β * b + γ : ℝ) ≤ 3 * C * (b - s) ^ 2 := by exact_mod_cast h1
        have c0 : (4 * b ^ 3 + β * b ^ 2 + γ * b + δ : ℝ) ≤ C * (b - s) ^ 3 := by
          have := h0; simp only [cubicEval] at this; exact_mod_cast this
        have c4 : (4 : ℝ) ≤ C := by exact_mod_cast hC4
        have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
        have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy.le 3
        have hpos : 0 < W.Ψ₂Sq.eval x := by
          rw [e1]; nlinarith [mul_nonneg q2 hy2, mul_nonneg q1 hy.le]
        have hle : W.Ψ₂Sq.eval x ≤ C * (x - s) ^ 3 := by
          rw [e1, e2]
          nlinarith [mul_le_mul_of_nonneg_right c2 hy2, mul_le_mul_of_nonneg_right c1 hy.le,
            mul_le_mul_of_nonneg_right c4 hy3]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.sqrt_pos.2 hpos) (Real.sqrt_le_sqrt hle))

/-- **The real period from below by a certificate.** -/
theorem realPeriod_ge_of_cert (a : ℚ) (L : List (ℚ × ℚ)) (s C t : ℚ)
    (hok : piecesOK β γ δ a L = true) (htail : tailOK β γ δ (piecesEnd a L) s C t = true) :
    ((2 * piecesSum a L + 4 / t : ℚ) : ℝ) ≤ W.realPeriod := by
  have h1 := lintegral_Ioi_ge_pieces W β γ δ hΨ L a hok
  have h2 := lintegral_Ioi_ge_tail W β γ δ hΨ htail
  have hpnn : (0 : ℚ) ≤ piecesSum a L := by
    clear h1 h2 htail
    induction L generalizing a with
    | nil => simp [piecesSum]
    | cons p rest ih =>
      obtain ⟨b, s'⟩ := p
      simp only [piecesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [piecesSum]
      have := ih b hok.2
      have : (0 : ℚ) ≤ (b - a) / s' := div_nonneg (by linarith [hok.1.1.1.1]) hok.1.1.1.2.le
      linarith
  have htnn : (0 : ℚ) ≤ 2 / t := by
    simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at htail
    exact div_nonneg (by norm_num) htail.1.2.le
  have hle : ENNReal.ofReal ((piecesSum a L + 2 / t : ℚ) : ℝ) ≤ W.realPeriodLIntegral := by
    rw [W.realPeriodLIntegral_eq_lintegral, Rat.cast_add,
      ENNReal.ofReal_add (by exact_mod_cast hpnn) (by exact_mod_cast htnn)]
    calc ENNReal.ofReal (piecesSum a L : ℝ) + ENNReal.ofReal ((2 / t : ℚ) : ℝ)
        ≤ ENNReal.ofReal (piecesSum a L : ℝ) + ∫⁻ x in Ioi ((piecesEnd a L : ℚ) : ℝ),
            ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ := by gcongr
      _ ≤ ∫⁻ x in Ioi (a : ℝ), ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ := h1
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹ := setLIntegral_le_lintegral _ _
  have hreal := ENNReal.toReal_mono W.realPeriodLIntegral_lt_top.ne hle
  rw [ENNReal.toReal_ofReal (by exact_mod_cast add_nonneg hpnn htnn)] at hreal
  rw [W.realPeriod_def]
  push_cast at hreal ⊢
  have e4 : (4 : ℝ) / t = 2 * (2 / t) := by ring
  rw [e4]
  linarith

end Pieces

/-! ### 4. `Ψ₂Sq` of the twist by `−1` -/

/-- `Ψ₂Sq` of the twist by `−1`: `4x³ − b₂x² + 2b₄x − b₆`. -/
theorem Ψ₂Sq_negOne_eval (W : WeierstrassCurve ℚ) (x : ℝ) :
    ((W.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).Ψ₂Sq.eval x =
      4 * x ^ 3 + ((-W.b₂ : ℚ) : ℝ) * x ^ 2 + ((2 * W.b₄ : ℚ) : ℝ) * x + ((-W.b₆ : ℚ) : ℝ) := by
  simp only [WeierstrassCurve.Ψ₂Sq, b₂_quadraticTwistOf, b₄_quadraticTwistOf, b₆_quadraticTwistOf,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, eq_ratCast]
  push_cast
  ring


/-! ### 6. Exponentials, `x = 2π/√N`, and the central value from a table -/

/-- Taylor's polynomial of `exp` of degree `7`. -/
def expTaylor (y : ℚ) : ℚ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040

/-- Lagrange's remainder bound of `Real.exp_bound` at `n = 8`: `|y|⁸ · 9/(8! · 8)`. -/
def expErr (y : ℚ) : ℚ := |y| ^ 8 * (9 / 322560)

def expHi (y : ℚ) : ℚ := expTaylor y + expErr y

def expLo (y : ℚ) : ℚ := expTaylor y - expErr y

theorem exp_mem_expLo_expHi {y : ℚ} (hy : |y| ≤ 1) :
    ((expLo y : ℚ) : ℝ) ≤ Real.exp y ∧ Real.exp y ≤ ((expHi y : ℚ) : ℝ) := by
  have hy' : |(y : ℝ)| ≤ 1 := by exact_mod_cast hy
  have h := Real.exp_bound hy' (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
    at h
  norm_num at h
  have h2 := abs_le.1 h
  simp only [expLo, expHi, expTaylor, expErr]
  push_cast
  constructor <;> nlinarith [h2.1, h2.2]

/-- `x_l ≤ 2π/√N` from `x_l² N ≤ 4 · 3.141592²`. -/
theorem le_xN_of {N : ℕ} [NeZero N] {xl : ℚ} (h0 : 0 ≤ xl)
    (h : xl ^ 2 * N ≤ 4 * (3141592 / 1000000) ^ 2) : (xl : ℝ) ≤ xN N := by
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  rw [xN, le_div_iff₀ hN]
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  have hsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hpi := Real.pi_gt_d6
  have hxl : (0 : ℝ) ≤ xl := by exact_mod_cast h0
  by_contra hc
  push Not at hc
  have h1 : (2 * π) ^ 2 < ((xl : ℝ) * Real.sqrt N) ^ 2 :=
    pow_lt_pow_left₀ hc (by positivity) (by norm_num)
  have e : ((xl : ℝ) * Real.sqrt N) ^ 2 = (xl : ℝ) ^ 2 * N := by rw [mul_pow, hsq]
  rw [e] at h1
  nlinarith

/-- `2π/√N ≤ x_h` from `4 · 3.141593² ≤ x_h² N`. -/
theorem xN_le_of {N : ℕ} [NeZero N] {xh : ℚ} (h0 : 0 ≤ xh)
    (h : 4 * (3141593 / 1000000) ^ 2 ≤ xh ^ 2 * N) : xN N ≤ xh := by
  have hN : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  rw [xN, div_le_iff₀ hN]
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  have hsq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hpi := Real.pi_lt_d6
  have hpi0 := Real.pi_pos
  have hxh : (0 : ℝ) ≤ xh := by exact_mod_cast h0
  by_contra hc
  push Not at hc
  have h1 : ((xh : ℝ) * Real.sqrt N) ^ 2 < (2 * π) ^ 2 :=
    pow_lt_pow_left₀ hc (by positivity) (by norm_num)
  have e : ((xh : ℝ) * Real.sqrt N) ^ 2 = (xh : ℝ) ^ 2 * N := by rw [mul_pow, hsq]
  rw [e] at h1
  nlinarith

/-- **`L(F, 1)` from above by a rational certificate**: the coefficients agree with a table `a`
up to `M`, `x = 2π/√N ∈ [x_l, x_h]`, `e^{−x} ∈ [q_l, q_h]`, `e^{−x/2} ≤ r_h < 1`, `1/x ≤ u`. -/
theorem L_le_of_cert {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {F : CuspForm Γ 2} {N : ℕ}
    [NeZero N] (h : HasRootNumber F N 1) (h1 : (1 : ℝ) ∈ Γ.strictPeriods) {c : ℕ → ℝ}
    (hc : ∀ m, (UpperHalfPlane.qExpansion 1 F).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ 1 * (m : ℝ) ^ 2) (a : ℕ → ℤ) (M : ℕ) (ha : ∀ m ≤ M, c m = a m)
    {xl xh ql qh rh u : ℚ} (hxl0 : 0 < xl) (hxl : xl ^ 2 * N ≤ 4 * (3141592 / 1000000) ^ 2)
    (hxh : 4 * (3141593 / 1000000) ^ 2 ≤ xh ^ 2 * N) (hxlh : xl ≤ xh) (hxh1 : xh ≤ 1)
    (hqh : expHi (-xl) ≤ qh) (hql : ql ≤ expLo (-xh)) (hql0 : 0 ≤ ql)
    (hrh : expHi (-(xl / 2)) ≤ rh) (hrh1 : rh < 1) (hu : 1 ≤ u * xl) :
    ∃ ℓ : ℝ, ModularForm.L two_pos F 1 = ℓ ∧
      ℓ ≤ ((2 * upperSum a M ql qh + 4 * u * rh ^ (M + 1) / (1 - rh) : ℚ) : ℝ) := by
  obtain ⟨ℓ, hℓ, hle⟩ := L_one_le_signed h h1 hc hb M
  refine ⟨ℓ, hℓ, ?_⟩
  have hx0 : (0 : ℝ) < xN N := xN_pos N
  have hxl' : (xl : ℝ) ≤ xN N := le_xN_of hxl0.le hxl
  have hxh' : xN N ≤ xh := xN_le_of (hxl0.le.trans hxlh) hxh
  have hxl1 : |(-xl : ℚ)| ≤ 1 := by rw [abs_neg, abs_of_pos hxl0]; exact hxlh.trans hxh1
  have hxh1' : |(-xh : ℚ)| ≤ 1 := by rw [abs_neg, abs_of_pos (hxl0.trans_le hxlh)]; exact hxh1
  have hxl2 : |(-(xl / 2) : ℚ)| ≤ 1 := by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith
  -- `e^{−x} ∈ [q_l, q_h]`
  have hqh' : Real.exp (-xN N) ≤ qh := by
    have e1 := (exp_mem_expLo_expHi hxl1).2
    have e2 : Real.exp (-xN N) ≤ Real.exp ((-xl : ℚ) : ℝ) := by
      rw [Real.exp_le_exp]; push_cast; linarith
    have e3 : ((expHi (-xl) : ℚ) : ℝ) ≤ qh := by exact_mod_cast hqh
    linarith
  have hql' : (ql : ℝ) ≤ Real.exp (-xN N) := by
    have e1 := (exp_mem_expLo_expHi hxh1').1
    have e2 : Real.exp ((-xh : ℚ) : ℝ) ≤ Real.exp (-xN N) := by
      rw [Real.exp_le_exp]; push_cast; linarith
    have e3 : (ql : ℝ) ≤ ((expLo (-xh) : ℚ) : ℝ) := by exact_mod_cast hql
    linarith
  have hrh' : Real.exp (-xN N / 2) ≤ rh := by
    have e1 := (exp_mem_expLo_expHi hxl2).2
    have e2 : Real.exp (-xN N / 2) ≤ Real.exp ((-(xl / 2) : ℚ) : ℝ) := by
      rw [Real.exp_le_exp]; push_cast; linarith
    have e3 : ((expHi (-(xl / 2)) : ℚ) : ℝ) ≤ rh := by exact_mod_cast hrh
    linarith
  have hu1 : (1 : ℝ) ≤ u * xl := by exact_mod_cast hu
  have hxl0' : (0 : ℝ) < xl := by exact_mod_cast hxl0
  have hu0 : (0 : ℝ) < u := by
    by_contra hc
    push Not at hc
    nlinarith
  have hu' : 4 / xN N ≤ 4 * (u : ℝ) := by
    rw [div_le_iff₀ hx0]
    nlinarith [mul_le_mul_of_nonneg_left hxl' hu0.le]
  -- the finite sum
  have hsum : ∑ m ∈ Finset.range (M + 1), c m * Real.exp (-xN N) ^ m / m ≤
      ((upperSum a M ql qh : ℚ) : ℝ) := by
    rw [Finset.sum_congr rfl fun m hm ↦ by
      rw [ha m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]]
    exact sum_le_upperSum a M hql0 hql' hqh'
  -- the tail
  have hr0 : 0 < Real.exp (-xN N / 2) := Real.exp_pos _
  have hrh1' : (rh : ℝ) < 1 := by exact_mod_cast hrh1
  have htail : 4 / xN N * Real.exp (-xN N / 2) ^ (M + 1) / (1 - Real.exp (-xN N / 2)) ≤
      4 * (u : ℝ) * (rh : ℝ) ^ (M + 1) / (1 - rh) := by
    have hp : Real.exp (-xN N / 2) ^ (M + 1) ≤ (rh : ℝ) ^ (M + 1) :=
      pow_le_pow_left₀ hr0.le hrh' _
    have hd : 0 < 1 - (rh : ℝ) := by linarith
    have hd' : 1 - (rh : ℝ) ≤ 1 - Real.exp (-xN N / 2) := by linarith
    have h4 : 0 ≤ 4 / xN N := by positivity
    calc 4 / xN N * Real.exp (-xN N / 2) ^ (M + 1) / (1 - Real.exp (-xN N / 2))
        ≤ 4 / xN N * Real.exp (-xN N / 2) ^ (M + 1) / (1 - rh) :=
          div_le_div_of_nonneg_left (by positivity) hd hd'
      _ ≤ 4 * (u : ℝ) * (rh : ℝ) ^ (M + 1) / (1 - rh) := by
          have : (0 : ℝ) ≤ 4 * u := by positivity
          gcongr
  push_cast
  linarith

/-- **`Ω⁻` from below by a certificate**, for `Ψ₂Sq` of the twist by `−1` equal to
`4x³ + βx² + γx + δ`, i.e. `β = −b₂`, `γ = 2b₄`, `δ = −b₆`. -/
theorem negOnePeriod_ge_of_cert (W : WeierstrassCurve ℚ) [W.IsElliptic] {β γ δ : ℚ}
    (hβ : -W.b₂ = β) (hγ : 2 * W.b₄ = γ) (hδ : -W.b₆ = δ)
    (a : ℚ) (L : List (ℚ × ℚ)) (s C t : ℚ)
    (hok : piecesOK β γ δ a L = true) (htail : tailOK β γ δ (piecesEnd a L) s C t = true) :
    ((2 * piecesSum a L + 4 / t : ℚ) : ℝ) ≤ negOnePeriod (W.baseChange ℝ) := by
  have : ((W.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).IsElliptic :=
    (W.baseChange ℝ).isElliptic_quadraticTwistOf 0 (1 / 4) (by norm_num)
  have hΨ : ∀ x : ℝ, ((W.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).Ψ₂Sq.eval x =
      4 * x ^ 3 + β * x ^ 2 + γ * x + δ := fun x ↦ by
    rw [Ψ₂Sq_negOne_eval, hβ, hγ, hδ]
  exact realPeriod_ge_of_cert _ β γ δ hΨ a L s C t hok htail

/-! ### 5. Assembly -/

section Assembly

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- **`√|D₀| · L(f ⊗ χ_{D₀}, 1) < 2Ω⁻` from the certificates.** -/
theorem lt_two_mul_of_certs {ℓ S T Ωm : ℝ} {sq Sq Tq Ωq : ℚ} {r : ℝ} (hr : 0 ≤ r) (hrq : r ≤ sq)
    (hℓ : ℓ ≤ 2 * S + T) (hS : S ≤ Sq) (hT : T ≤ Tq) (hΩ : (Ωq : ℝ) ≤ Ωm) (hΩq : 0 < Ωq)
    (hcheck : sq * (2 * Sq + Tq) < 2 * Ωq) : r * ℓ < 2 * Ωm := by
  have hc : (sq : ℝ) * (2 * Sq + Tq) < 2 * Ωq := by exact_mod_cast hcheck
  have hΩq' : (0 : ℝ) < Ωq := by exact_mod_cast hΩq
  rcases le_or_gt ℓ 0 with h | h
  · nlinarith
  · have h1 : ℓ ≤ 2 * Sq + Tq := by linarith
    have hsq0 : (0 : ℝ) ≤ sq := hr.trans hrq
    calc r * ℓ ≤ sq * ℓ := mul_le_mul_of_nonneg_right hrq h.le
      _ ≤ sq * (2 * Sq + Tq) := mul_le_mul_of_nonneg_left h1 hsq0
      _ < 2 * Ωq := hc
      _ ≤ 2 * Ωm := by linarith

/-- **`r ℓ < 2Ω⁻` from the certificates**, in the form used at each level. -/
theorem lt_two_mul_of_le {ℓ Ωm r : ℝ} {sq B Ωq : ℚ} (hr : 0 ≤ r) (hrq : r ≤ sq)
    (hℓ : ℓ ≤ B) (hΩ : (Ωq : ℝ) ≤ Ωm) (hΩq : 0 < Ωq) (hcheck : sq * B < 2 * Ωq) :
    r * ℓ < 2 * Ωm := by
  have hc : (sq : ℝ) * B < 2 * Ωq := by exact_mod_cast hcheck
  have hΩq' : (0 : ℝ) < Ωq := by exact_mod_cast hΩq
  rcases le_or_gt ℓ 0 with h | h
  · nlinarith
  · have hsq0 : (0 : ℝ) ≤ sq := hr.trans hrq
    calc r * ℓ ≤ sq * ℓ := mul_le_mul_of_nonneg_right hrq h.le
      _ ≤ sq * B := mul_le_mul_of_nonneg_left hℓ hsq0
      _ < 2 * Ωq := hc
      _ ≤ 2 * Ωm := by linarith

/-- **The Petersson identity from one twisted central value**: for a period bridge `B` with
`Δ(W) < 0`, a discriminant `D₀` prime to `N` where Gross's formula reads
`√|D₀| L(f, 1) L(f ⊗ χ_{D₀}, 1) = 2π² ⟨f, f⟩ c` (`c > 0`), `L(f, 1) = q Ω(W)` (`q > 0`) and
`√|D₀| L(f ⊗ χ_{D₀}, 1) < 2Ω⁻(W)`: `√|D₀| L(f ⊗ χ_{D₀}, 1) = Ω⁻(W)` and
`8π² ⟨f, f⟩ = (4q/c) Ω(W) Ω⁻(W)`. -/
theorem petersson_of_lt (B : PeriodBridge N W) (hΔ : W.Δ < 0) {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (hcop : Nat.Coprime D.natAbs N)
    {q c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hLf : ModularForm.L two_pos B.f 1 = ((q * W.minimalRealPeriod : ℝ) : ℂ))
    (hG : (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos B.f 1 *
        ModularForm.L two_pos (twistChiD N hD B.f) 1 =
      2 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF B.f (CuspForm.toModularFormₗ B.f) * (c : ℂ))
    (hpos : 0 < (peterssonInnerCosetsMF B.f (CuspForm.toModularFormₗ B.f)).re)
    (hpim : (peterssonInnerCosetsMF B.f (CuspForm.toModularFormₗ B.f)).im = 0)
    (hlt : ∀ ℓ : ℝ, ModularForm.L two_pos (twistChiD N hD B.f) 1 = ℓ →
      Real.sqrt (D.natAbs : ℝ) * ℓ < 2 * negOnePeriod (W.baseChange ℝ)) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD N hD B.f) 1 =
        (negOnePeriod (W.baseChange ℝ) : ℂ) ∧
      8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF B.f (CuspForm.toModularFormₗ B.f) =
        ((4 * q / c * W.minimalRealPeriod * negOnePeriod (W.baseChange ℝ) : ℝ) : ℂ) := by
  set pet := peterssonInnerCosetsMF B.f (CuspForm.toModularFormₗ B.f)
  have hpet : pet = (pet.re : ℂ) := Complex.ext (by simp) (by simp [hpim])
  have hΩ := W.minimalRealPeriod_pos
  have hs : (0 : ℝ) < Real.sqrt (D.natAbs : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hDneg.ne)
  -- the twisted value is a positive real
  set x : ℝ := 2 * π ^ 2 * pet.re * c / (Real.sqrt (D.natAbs : ℝ) * (q * W.minimalRealPeriod))
  have hx : 0 < x := by positivity
  have hxL : ModularForm.L two_pos (twistChiD N hD B.f) 1 = x := by
    have hden : ((Real.sqrt (D.natAbs : ℝ) * (q * W.minimalRealPeriod) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt (D.natAbs : ℝ) * (q * W.minimalRealPeriod)).ne'
    rw [hLf, hpet] at hG
    simp only [x]
    push_cast at hG hden ⊢
    rw [eq_div_iff hden]
    linear_combination hG
  have hreal : (ModularForm.L two_pos (twistChiD N hD B.f) 1).im = 0 := by rw [hxL]; simp
  obtain ⟨k, hk⟩ := exists_int_sqrt_mul_L_twist_eq B hΔ hD hDneg hcop hreal
  rw [hxL] at hk
  have h1 := eq_of_int_mul (x := Real.sqrt (D.natAbs : ℝ) * x) (by push_cast; exact hk)
    (negOnePeriod_spec W hΔ).1 (by positivity) (hlt x hxL)
  have hfirst : (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD N hD B.f) 1 =
      (negOnePeriod (W.baseChange ℝ) : ℂ) := by
    rw [hxL, ← h1]; push_cast; ring
  refine ⟨hfirst, ?_⟩
  rw [hLf] at hG
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hG' := hG
  rw [mul_right_comm, hfirst] at hG'
  push_cast at hG' ⊢
  field_simp
  linear_combination (-4 : ℂ) * hG'

end Assembly

end TauTrack.Corners.ShaAmplitude
