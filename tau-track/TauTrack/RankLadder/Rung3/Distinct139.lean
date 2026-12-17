/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import TauTrack.RankLadder.Rung3.Trace139
import TauTrack.RankLadder.Rung3.Rel139
import TauTrack.RankLadder.Rung3.Table37a
import TauTrack.RankLadder.Rung3.Discs139

/-!
# The three `x`-coordinates of the `−139` Heegner points are distinct

`Trace139` puts the images of the three Heegner points `τ₀, τ₁, τ₂` of discriminant `−139` on
37b1 on one line, so that their `x`-coordinates `xᵢ` are roots of one cubic `F` over
`K = ℚ(√−139)` (`Fw_xH`), and proves the Heegner trace zero when the `xᵢ` are distinct. This file
proves them distinct, with no hypothesis, by certified numerical enclosures.

**The separating quantity.** By `Rel139`, `xᵢ` is also a root of the quadratic
`aᵢ x² + bᵢ x + cᵢ`, whose coefficients are polynomials in `f_a(τᵢ)`, `f_b(τᵢ)` (`rel_A_d`).
Reducing `aᵢ² F` modulo the quadratic gives a linear relation

  `l₁ᵢ xᵢ + l₀ᵢ = 0`,  `l₁ = f₃(b² − ac) − f₂ab + f₁a²`, `l₀ = f₃bc − f₂ac + f₀a²`  (`l_rel`),

with `fⱼ` the coefficients of `F`. If `xᵢ = xₖ` then `Δᵢₖ = l₀ᵢ l₁ₖ − l₀ₖ l₁ᵢ = 0`
(`xH_ne_of_delta`). `Δᵢₖ` is a polynomial in `f_a(τᵢ), f_b(τᵢ), f_a(τₖ), f_b(τₖ), √−139`.

**The enclosures.** `q(τ) = e^{2πiτ}` is enclosed by the Taylor polynomial of degree 40 with
`π` and `√139` enclosed by rationals (`mem_q0`, …); `f_a(τ) = Σ aₙ(37a1) qⁿ` and
`f_b(τ) = Σ aₙ(37b1) qⁿ` by the exact coefficients for `n ≤ 140` (`Table37a`, the corpus table
`Neg139.tbl37b`, and the modularity of 37a1 and 37b1 in the corpus) and the tail bound `|aₙ| ≤ n²` (`mem_a0`, …); `|q(τ₁)| = |q(τ₂)|
≈ 0.8186`, and the tail after `140` terms is below `7·10⁻⁸`. Disc arithmetic (`Ball`) then
encloses each `Δᵢₖ` in a disc that misses `0`, checked by the kernel:

  `|Δ₀₁| ≈ 9.1·10⁷` (radius `5·10⁴`), `|Δ₀₂| ≈ 6.0·10⁹` (radius `5·10⁴`),
  `|Δ₁₂| ≈ 3.0·10¹³` (radius `1.3·10¹¹`).

## Main results

* `xH_pairwise_ne`: **`x₀, x₁, x₂` are pairwise distinct.**
* `heegnerTrace_eq_zero`: **the Heegner trace of discriminant `−139` on 37b1 is `0`.**
* `kolyvaginRankOne139`: `Kolyvagin139.KolyvaginRankOne139` holds (its hypothesis is false).
* `ord_139_eq_three`, `weakBSD_EQ`: **`ord_{s=1} L(E, s) = rank E(ℚ) = 3` for
  `E = 37b1 ⊗ χ₋₁₃₉`, given `GrossZagier bridge37b`** (the Gross–Zagier formula for 37b1, a
  classical theorem), which is the only remaining hypothesis.

Witness: `scripts/numerics/rank_ladder/gen_distinct139.py` (writes `Table37a` and `Discs139`, and
runs the same disc arithmetic in exact integers).
-/

open UpperHalfPlane hiding I
open Complex Real

noncomputable section

namespace TauTrack.RankLadder.Rung3.Distinct139

open TauTrack.RankLadder.Rung3.Ball TauTrack.RankLadder.Rung3.Discs139
  TauTrack.RankLadder.Rung3.Trace139 TauTrack.RankLadder.Rung3.Rel139
  TauTrack.RankLadder.Rung3.Table37a TauTrack.RankLadder.Rung3.Kolyvagin139
open TauTrack.RankThree TauTrack.RankThree.Neg139 TauTrack.HeegnerDenom TauTrack.Bridge37b
  TauTrack.S52
open TauTrack.BSDLadder.EichlerShimura37b (E37bQ curve37b1 modularity_37b1)

/-! ## The inputs `π`, `i`, `√−139` -/

/-- A disc for `i`, exactly. -/
def BI : GB := ⟨0, S, 0⟩

theorem mem_I : BI.Mem I := by
  have h : BI.center = I := by
    apply Complex.ext <;> simp [BI, GB.center, S_real_pos.ne']
  rw [GB.Mem, h, sub_self, norm_zero]
  simp [BI]

theorem mem_pi : Bpi.Mem (π : ℂ) := by
  refine GB.mem_ofReal rfl ?_ ?_
  · have h : ((Bpi.re : ℝ) - Bpi.rad) / S ≤ 3.14159265358979323846 := by
      simp only [Bpi, S, K]; norm_num
    exact h.trans pi_gt_d20.le
  · have h : (3.14159265358979323847 : ℝ) ≤ ((Bpi.re : ℝ) + Bpi.rad) / S := by
      simp only [Bpi, S, K]; norm_num
    exact pi_lt_d20.le.trans h

theorem mem_sqrt : Bsqrt.Mem ((√139 : ℝ) : ℂ) := by
  refine GB.mem_ofReal rfl ?_ ?_
  · have h0 : 0 ≤ ((Bsqrt.re : ℝ) - Bsqrt.rad) / S := by
      simp only [Bsqrt, S, K]; norm_num
    have h1 : (((Bsqrt.re : ℝ) - Bsqrt.rad) / S) ^ 2 ≤ 139 := by
      simp only [Bsqrt, S, K]; norm_num
    calc ((Bsqrt.re : ℝ) - Bsqrt.rad) / S = √((((Bsqrt.re : ℝ) - Bsqrt.rad) / S) ^ 2) :=
          (Real.sqrt_sq h0).symm
      _ ≤ √139 := Real.sqrt_le_sqrt h1
  · have h0 : 0 ≤ ((Bsqrt.re : ℝ) + Bsqrt.rad) / S := by
      simp only [Bsqrt, S, K]; norm_num
    have h1 : (139 : ℝ) ≤ (((Bsqrt.re : ℝ) + Bsqrt.rad) / S) ^ 2 := by
      simp only [Bsqrt, S, K]; norm_num
    calc √139 ≤ √((((Bsqrt.re : ℝ) + Bsqrt.rad) / S) ^ 2) := Real.sqrt_le_sqrt h1
      _ = ((Bsqrt.re : ℝ) + Bsqrt.rad) / S := Real.sqrt_sq h0

/-- A disc for `√−139 = √139 · i`. -/
def Bw : GB := GB.mul Bsqrt BI

theorem mem_w : Bw.Mem w139 := GB.mem_mul mem_sqrt mem_I

theorem inputs : List.Forall₂ GB.Mem [Bpi, BI, Bw] [(π : ℂ), I, w139] :=
  .cons mem_pi (.cons mem_I (.cons mem_w .nil))

/-! ## `q = e^{2πiτ}` at the Heegner points -/

/-- `2πi (a + √−139)/d` in the variables `π, i, √−139`. -/
def xP (a : ℤ) (d : ℕ) : Pexp :=
  .div (.mul (.mul (.mul (.int 2) (.var 0)) (.var 1)) (.add (.int a) (.var 2))) d

theorem qParam_eq (τ : ℍ) {a : ℤ} {d : ℕ} (hτ : (τ : ℂ) = (a + w139) / d) :
    Function.Periodic.qParam 1 (τ : ℂ) = Complex.exp ((xP a d).eval [(π : ℂ), I, w139]) := by
  rw [Function.Periodic.qParam, hτ]
  simp only [xP, Pexp.eval, List.getD_cons_zero, List.getD_cons_succ]
  congr 1
  push_cast
  ring

theorem mem_q0 : Bq0.Mem (Function.Periodic.qParam 1 (τH 0 : ℂ)) := by
  have h := mem_exp (Pexp.mem_ball inputs (xP (-3) 74)) (M := 40) (by decide +kernel)
  rw [qParam_eq (τH 0) (a := -3) (d := 74) (by rw [coe_τH0]; push_cast; ring)]
  exact GB.mem_of_le h (by decide +kernel)

theorem mem_q1 : Bq1.Mem (Function.Periodic.qParam 1 (τH 1 : ℂ)) := by
  have h := mem_exp (Pexp.mem_ball inputs (xP 71 370)) (M := 40) (by decide +kernel)
  rw [qParam_eq (τH 1) (a := 71) (d := 370) (by rw [coe_τH1]; push_cast; ring)]
  exact GB.mem_of_le h (by decide +kernel)

theorem mem_q2 : Bq2.Mem (Function.Periodic.qParam 1 (τH 2 : ℂ)) := by
  have h := mem_exp (Pexp.mem_ball inputs (xP (-151) 370)) (M := 40) (by decide +kernel)
  rw [qParam_eq (τH 2) (a := -151) (d := 370) (by rw [coe_τH2]; push_cast; ring)]
  exact GB.mem_of_le h (by decide +kernel)

/-! ## `f_a` and `f_b` at the Heegner points -/

theorem coeff_a (n : ℕ) :
    (qExpansion 1 cusp37a).coeff n = (TauTrack.S51.E37Q.LFunction n : ℂ) := by
  rw [TauTrack.BSDLadder.EichlerShimura37.modularity_E37Q, TauTrack.BSDLadder.Newform37.coe_newform37]

theorem coeff_b (n : ℕ) :
    (qExpansion 1 cusp37b).coeff n = (E37bQ.LFunction n : ℂ) :=
  (modularity_37b1 n).symm

private theorem norm_intCast_le {z : ℤ} {n : ℕ} (h : |(z : ℝ)| ≤ 1 * (n : ℝ) ^ 2) :
    ‖(z : ℂ)‖ ≤ (n : ℝ) ^ 2 := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  linarith

theorem norm_coeff_a_le (n : ℕ) : ‖(qExpansion 1 cusp37a).coeff n‖ ≤ (n : ℝ) ^ 2 := by
  rw [coeff_a]
  exact norm_intCast_le (TauTrack.TwistFamily.abs_LFunction_le_sq _ n)

theorem norm_coeff_b_le (n : ℕ) : ‖(qExpansion 1 cusp37b).coeff n‖ ≤ (n : ℝ) ^ 2 := by
  rw [coeff_b]
  exact norm_intCast_le (TauTrack.TwistFamily.abs_LFunction_le_sq _ n)

theorem coeff_a_tbl {n : ℕ} (hn : n < tbl37a.length) :
    (qExpansion 1 cusp37a).coeff n = (tbl37a.getD n 0 : ℂ) := by
  rw [length_tbl37a] at hn
  rw [coeff_a, show TauTrack.S51.E37Q = TauCeti.WorkedExamples.curve37a1.baseChange ℚ from rfl,
    LFunction_E37aQ_eq (by omega)]

/-- The first `141` coefficients of 37b1, from the corpus table `Neg139.tbl37b` (`n ≤ 900`). -/
def tbl37b' : List ℤ := Neg139.tbl37b.take 141

theorem length_tbl37b' : tbl37b'.length = 141 := by decide +kernel

theorem coeff_b_tbl {n : ℕ} (hn : n < tbl37b'.length) :
    (qExpansion 1 cusp37b).coeff n = (tbl37b'.getD n 0 : ℂ) := by
  rw [length_tbl37b'] at hn
  have ht : tbl37b'.getD n 0 = Neg139.tbl37b.getD n 0 := by
    simp only [tbl37b', List.getD_eq_getElem?_getD, List.getElem?_take, hn, ite_true]
  rw [coeff_b, show E37bQ = curve37b1.baseChange ℚ from rfl,
    Neg139.LFunction_E37bQ_eq (by omega), ht]

theorem hasSum_a (τ : ℍ) :
    HasSum (fun n ↦ (qExpansion 1 cusp37a).coeff n *
      Function.Periodic.qParam 1 (τ : ℂ) ^ n) (cusp37a τ) :=
  ModularForm.hasSum_qExpansion cusp37a one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 37) τ

theorem hasSum_b (τ : ℍ) :
    HasSum (fun n ↦ (qExpansion 1 cusp37b).coeff n *
      Function.Periodic.qParam 1 (τ : ℂ) ^ n) (cusp37b τ) :=
  ModularForm.hasSum_qExpansion cusp37b one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 37) τ

theorem mem_a0 : Ba0.Mem (cusp37a (τH 0)) :=
  GB.mem_of_le (mem_series (tbl := tbl37a) mem_q0 (hasSum_a _) norm_coeff_a_le (fun _ hn ↦ coeff_a_tbl hn)
    (by decide +kernel)) (by decide +kernel)

theorem mem_a1 : Ba1.Mem (cusp37a (τH 1)) :=
  GB.mem_of_le (mem_series (tbl := tbl37a) mem_q1 (hasSum_a _) norm_coeff_a_le (fun _ hn ↦ coeff_a_tbl hn)
    (by decide +kernel)) (by decide +kernel)

theorem mem_a2 : Ba2.Mem (cusp37a (τH 2)) :=
  GB.mem_of_le (mem_series (tbl := tbl37a) mem_q2 (hasSum_a _) norm_coeff_a_le (fun _ hn ↦ coeff_a_tbl hn)
    (by decide +kernel)) (by decide +kernel)

theorem mem_b0 : Bb0.Mem (cusp37b (τH 0)) :=
  GB.mem_of_le (mem_series (tbl := tbl37b') mem_q0 (hasSum_b _) norm_coeff_b_le (fun _ hn ↦ coeff_b_tbl hn)
    (by decide +kernel)) (by decide +kernel)

theorem mem_b1 : Bb1.Mem (cusp37b (τH 1)) :=
  GB.mem_of_le (mem_series (tbl := tbl37b') mem_q1 (hasSum_b _) norm_coeff_b_le (fun _ hn ↦ coeff_b_tbl hn)
    (by decide +kernel)) (by decide +kernel)

theorem mem_b2 : Bb2.Mem (cusp37b (τH 2)) :=
  GB.mem_of_le (mem_series (tbl := tbl37b') mem_q2 (hasSum_b _) norm_coeff_b_le (fun _ hn ↦ coeff_b_tbl hn)
    (by decide +kernel)) (by decide +kernel)

/-! ## The separating polynomial -/

/-- The coefficients of `F = f₃X³ + f₂X² + f₁X + f₀` (`Trace139.Fw`). -/
def f3C (w : ℂ) : ℂ := (5 + w) ^ 2

def f2C (w : ℂ) : ℂ := (5 + w) ^ 2 - 4 * (2 - w) ^ 2

def f1C (w : ℂ) : ℂ := -23 * (5 + w) ^ 2 - 24 * (2 - w) ^ 2 - 2 * ((5 + w) * (2 - w))

def f0C (w : ℂ) : ℂ := -50 * (5 + w) ^ 2 - 36 * (2 - w) ^ 2 - 6 * ((5 + w) * (2 - w))

theorem Fw_eq (w X : ℂ) (hw : w = w139) : Fw X = f3C w * X ^ 3 + f2C w * X ^ 2 + f1C w * X + f0C w := by
  subst hw
  simp only [Fw, f3C, f2C, f1C, f0C]
  ring

/-- `l₁ = f₃(b² − ac) − f₂ab + f₁a²`. -/
def l1C (fa fb w : ℂ) : ℂ :=
  f3C w * (bQ fa fb ^ 2 - aQ fa fb * cQ fa fb) - f2C w * (aQ fa fb * bQ fa fb) +
    f1C w * aQ fa fb ^ 2

/-- `l₀ = f₃bc − f₂ac + f₀a²`. -/
def l0C (fa fb w : ℂ) : ℂ :=
  f3C w * (bQ fa fb * cQ fa fb) - f2C w * (aQ fa fb * cQ fa fb) + f0C w * aQ fa fb ^ 2

/-- **`a²F ≡ l₁ x + l₀` modulo `a x² + b x + c`.** -/
theorem l_rel {fa fb w x : ℂ} (hQ : aQ fa fb * x ^ 2 + bQ fa fb * x + cQ fa fb = 0)
    (hF : f3C w * x ^ 3 + f2C w * x ^ 2 + f1C w * x + f0C w = 0) :
    l1C fa fb w * x + l0C fa fb w = 0 := by
  unfold l1C l0C
  generalize aQ fa fb = a at *
  generalize bQ fa fb = b at *
  generalize cQ fa fb = c at *
  generalize f3C w = f3 at *
  generalize f2C w = f2 at *
  generalize f1C w = f1 at *
  generalize f0C w = f0 at *
  linear_combination a ^ 2 * hF - (a * f3 * x + a * f2 - b * f3) * hQ

/-- `xᵢ` is a root of `aᵢ x² + bᵢ x + cᵢ`. -/
theorem quad_xH (i : Fin 3) :
    aQ (cusp37a (τH i)) (cusp37b (τH i)) * xH i ^ 2 + bQ (cusp37a (τH i)) (cusp37b (τH i)) * xH i +
      cQ (cusp37a (τH i)) (cusp37b (τH i)) = 0 := by
  have hd := d37b_τ_ne i
  have h := rel_A_d (τH i)
  rw [xH]
  field_simp
  linear_combination h

theorem lin_xH (i : Fin 3) :
    l1C (cusp37a (τH i)) (cusp37b (τH i)) w139 * xH i + l0C (cusp37a (τH i)) (cusp37b (τH i)) w139 = 0 :=
  l_rel (quad_xH i) (by rw [← Fw_eq w139 _ rfl]; exact Fw_xH i)

/-- `Δᵢₖ = l₀ᵢ l₁ₖ − l₀ₖ l₁ᵢ`. -/
def deltaC (i k : Fin 3) : ℂ :=
  l0C (cusp37a (τH i)) (cusp37b (τH i)) w139 * l1C (cusp37a (τH k)) (cusp37b (τH k)) w139 -
    l0C (cusp37a (τH k)) (cusp37b (τH k)) w139 * l1C (cusp37a (τH i)) (cusp37b (τH i)) w139

theorem xH_ne_of_delta {i k : Fin 3} (hΔ : deltaC i k ≠ 0) : xH i ≠ xH k := by
  intro h
  have hi := lin_xH i
  have hk := lin_xH k
  rw [← h] at hk
  apply hΔ
  unfold deltaC
  linear_combination l1C (cusp37a (τH k)) (cusp37b (τH k)) w139 * hi -
    l1C (cusp37a (τH i)) (cusp37b (τH i)) w139 * hk

/-! ## `Δ` as a polynomial expression -/

/-- `e²`. -/
def sqP (e : Pexp) : Pexp := .mul e e

def aP (fa fb : Pexp) : Pexp := sqP (.sub (sqP fa) (sqP fb))

def bP (fa fb : Pexp) : Pexp :=
  .mul (.int 8) (.mul (.sub (sqP fa) (.mul (.int 2) (sqP fb))) (.add (sqP fa) (sqP fb)))

def cP (fa fb : Pexp) : Pexp :=
  .add (.add (.mul (.int 20) (sqP (sqP fa))) (.mul (.int 44) (.mul (sqP fa) (sqP fb))))
    (.mul (.int 64) (sqP (sqP fb)))

def f3P (w : Pexp) : Pexp := sqP (.add (.int 5) w)

def f2P (w : Pexp) : Pexp := .sub (f3P w) (.mul (.int 4) (sqP (.sub (.int 2) w)))

def f1P (w : Pexp) : Pexp :=
  .sub (.sub (.mul (.int (-23)) (f3P w)) (.mul (.int 24) (sqP (.sub (.int 2) w))))
    (.mul (.int 2) (.mul (.add (.int 5) w) (.sub (.int 2) w)))

def f0P (w : Pexp) : Pexp :=
  .sub (.sub (.mul (.int (-50)) (f3P w)) (.mul (.int 36) (sqP (.sub (.int 2) w))))
    (.mul (.int 6) (.mul (.add (.int 5) w) (.sub (.int 2) w)))

def l1P (a b c f3 f2 f1 : Pexp) : Pexp :=
  .add (.sub (.mul f3 (.sub (sqP b) (.mul a c))) (.mul f2 (.mul a b))) (.mul f1 (sqP a))

def l0P (a b c f3 f2 f0 : Pexp) : Pexp :=
  .add (.sub (.mul f3 (.mul b c)) (.mul f2 (.mul a c))) (.mul f0 (sqP a))

def L1P (fa fb w : Pexp) : Pexp := l1P (aP fa fb) (bP fa fb) (cP fa fb) (f3P w) (f2P w) (f1P w)

def L0P (fa fb w : Pexp) : Pexp := l0P (aP fa fb) (bP fa fb) (cP fa fb) (f3P w) (f2P w) (f0P w)

/-- `Δ` in the variables `f_a(τᵢ), f_b(τᵢ), f_a(τₖ), f_b(τₖ), √−139`. -/
def deltaP : Pexp :=
  .sub (.mul (L0P (.var 0) (.var 1) (.var 4)) (L1P (.var 2) (.var 3) (.var 4)))
    (.mul (L0P (.var 2) (.var 3) (.var 4)) (L1P (.var 0) (.var 1) (.var 4)))

section Eval

variable (v : List ℂ) (e₁ e₂ e₃ : Pexp)

theorem eval_sqP : (sqP e₁).eval v = e₁.eval v ^ 2 := by simp [sqP, Pexp.eval, sq]

theorem eval_aP : (aP e₁ e₂).eval v = aQ (e₁.eval v) (e₂.eval v) := by
  simp only [aP, eval_sqP, Pexp.eval, aQ]

theorem eval_bP : (bP e₁ e₂).eval v = bQ (e₁.eval v) (e₂.eval v) := by
  simp only [bP, eval_sqP, Pexp.eval, bQ]; push_cast; ring

theorem eval_cP : (cP e₁ e₂).eval v = cQ (e₁.eval v) (e₂.eval v) := by
  simp only [cP, eval_sqP, Pexp.eval, cQ]; push_cast; ring

theorem eval_f3P : (f3P e₁).eval v = f3C (e₁.eval v) := by
  simp only [f3P, eval_sqP, Pexp.eval, f3C]; push_cast; ring

theorem eval_f2P : (f2P e₁).eval v = f2C (e₁.eval v) := by
  simp only [f2P, eval_f3P, eval_sqP, Pexp.eval, f2C, f3C]; push_cast; ring

theorem eval_f1P : (f1P e₁).eval v = f1C (e₁.eval v) := by
  simp only [f1P, eval_f3P, eval_sqP, Pexp.eval, f1C, f3C]; push_cast; ring

theorem eval_f0P : (f0P e₁).eval v = f0C (e₁.eval v) := by
  simp only [f0P, eval_f3P, eval_sqP, Pexp.eval, f0C, f3C]; push_cast; ring

theorem eval_L1P : (L1P e₁ e₂ e₃).eval v = l1C (e₁.eval v) (e₂.eval v) (e₃.eval v) := by
  simp only [L1P, l1P, Pexp.eval, eval_sqP, eval_aP, eval_bP, eval_cP, eval_f3P, eval_f2P,
    eval_f1P, l1C]

theorem eval_L0P : (L0P e₁ e₂ e₃).eval v = l0C (e₁.eval v) (e₂.eval v) (e₃.eval v) := by
  simp only [L0P, l0P, Pexp.eval, eval_sqP, eval_aP, eval_bP, eval_cP, eval_f3P, eval_f2P,
    eval_f0P, l0C]

end Eval

theorem eval_deltaP (i k : Fin 3) :
    deltaP.eval [cusp37a (τH i), cusp37b (τH i), cusp37a (τH k), cusp37b (τH k), w139] =
      deltaC i k := by
  simp only [deltaP, Pexp.eval, eval_L0P, eval_L1P, List.getD_cons_zero, List.getD_cons_succ,
    deltaC]

theorem delta_ne_zero {i k : Fin 3} {Ai Bi Ak Bk : GB} (hai : Ai.Mem (cusp37a (τH i)))
    (hbi : Bi.Mem (cusp37b (τH i))) (hak : Ak.Mem (cusp37a (τH k)))
    (hbk : Bk.Mem (cusp37b (τH k))) (h0 : (deltaP.ball [Ai, Bi, Ak, Bk, Bw]).excludesZero = true) :
    deltaC i k ≠ 0 := by
  have h := Pexp.mem_ball (.cons hai (.cons hbi (.cons hak (.cons hbk (.cons mem_w .nil))))) deltaP
  rw [eval_deltaP] at h
  exact GB.ne_zero_of_mem h h0

/-! ## The main results -/

/-- **The three `x`-coordinates are pairwise distinct.** -/
theorem xH_pairwise_ne : xH 0 ≠ xH 1 ∧ xH 0 ≠ xH 2 ∧ xH 1 ≠ xH 2 :=
  ⟨xH_ne_of_delta (delta_ne_zero mem_a0 mem_b0 mem_a1 mem_b1 (by decide +kernel)),
    xH_ne_of_delta (delta_ne_zero mem_a0 mem_b0 mem_a2 mem_b2 (by decide +kernel)),
    xH_ne_of_delta (delta_ne_zero mem_a1 mem_b1 mem_a2 mem_b2 (by decide +kernel))⟩

/-- **The Heegner trace of discriminant `−139` on 37b1 is `0`.** -/
theorem heegnerTrace_eq_zero : heegnerTrace bridge37b heegnerQ = 0 :=
  heegnerTrace_eq_zero_of_ne xH_pairwise_ne.1 xH_pairwise_ne.2.1 xH_pairwise_ne.2.2

/-- The trace has finite order. -/
theorem htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace bridge37b heegnerQ = 0 :=
  ⟨1, one_pos, by rw [one_smul, heegnerTrace_eq_zero]⟩

/-- **`Kolyvagin139.KolyvaginRankOne139` holds**: its hypothesis (the trace has infinite order)
is false. -/
theorem kolyvaginRankOne139 : KolyvaginRankOne139 := fun h ↦ absurd htors h

/-- **`ord_{s=1} L(f_b ⊗ χ₋₁₃₉, s) = 3`**, given `GrossZagier bridge37b`. -/
theorem ord_139_eq_three (hGZ : GrossZagier bridge37b) :
    analyticOrderAt (ModularForm.L two_pos (TauTrack.GrossZagier.RankinSelbergOne.twistChiD 37
      fund_m139 TauTrack.S52.cusp37b)) 1 = 3 :=
  ord_139_eq_three_of_kolyvagin kolyvaginRankOne139 hGZ

/-- **Weak BSD for `E = 37b1 ⊗ χ₋₁₃₉`**, `ord_{s=1} L(E, s) = rank E(ℚ) = 3`, given
`GrossZagier bridge37b`. -/
theorem weakBSD_EQ (hGZ : GrossZagier bridge37b) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  weakBSD_EQ_of_kolyvagin kolyvaginRankOne139 hGZ

end TauTrack.RankLadder.Rung3.Distinct139
