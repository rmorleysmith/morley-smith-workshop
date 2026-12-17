/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rung1.Level11
import TauTrack.RankLadder.Rule
import TauTrack.RankTwoTwist.P11m47.WeakBSD
import TauTrack.TwistFamily.JBounds
import TauTrack.S56.ShaTransfer

/-!
# Rung `1` at level `11`: weak BSD for `11a1 ⊗ χ₋19`

`E = 11a1 ⊗ χ₋19 : y² + y = x³ + x² − 3730x + 157593` (`curveE`, a minimal model), of discriminant
`−11⁵ · 19⁶` and conductor `3971 = 11 · 19²`, is TauCeti's integral twist of `curve11a2` by
`(t, n) = (1, 5)` after the change of variables `(1, -6, 0, 10)` (`varT_smul`), and the descent model
`E^{(−19)} = S48.twistModel (−19)` after `(2, -24, 0, 4)` (`varW_smul`).

* `LFunction_EQ`: **`aₙ(E) = (n/19) aₙ(11a1)`** (`RankTwoTwist.Rule.LFunction_twist`).
* `finrank_point_EQ`, `sha_EQ_eq_bot`: **`rank E(ℚ) = 1`** and **`Ш(E/ℚ)[p] = 0` for every prime
  `p ≠ 2, 5, 11`**, from `Rung1.Level11.twistModel_neg19_rank_and_sha` (Kolyvagin's theorem over
  `ℚ(√−19)` with the Heegner system `heegnerBase_Kneg19`).
* `series_pos`: **`Σ aₘ(E) J(m x) > 0`** for `x = 2π/√3971`, by
  `TwistFamily.DerivSeries.series_pos_of_certificate`: `J(x) ≥ ℓ` from five chords of `log`
  (`TwistFamily.le_J_of_bounds`), `J(m x) ≤ Uₘ` at the `m ≤ 60` with `aₘ < 0` from the tangent of
  `log` at `2^{k(m)}` (`TwistFamily.J_mul_le_of_bounds`), and the tail `m > 60` from `|aₘ| ≤ m²`.
  The certificate inequality is checked in exact rational arithmetic by the kernel.
* `rungCert`, `ord_EQ`: **`ord_{s=1} L(f₁₁ ⊗ χ₋19, s) = 1`**, the rung-`1` certificate
  (`RankLadder.RungCertificate`, parity `1`, `j = 0`): `11` splits in `ℚ(√−19)`, so
  `χ₋19(−11) = −1` and the root number is `−1`.
* `weakBSD_EQ`: **weak BSD for `E`**, `ord_{s=1} L(E, s) = rank E(ℚ) = 1`, with no hypothesis.

Numerically `L′(E, 1) = 7.5139…`. Generator and exact check:
`scripts/numerics/rank_ladder/gen_twist11_rung1.py`.
-/

open WeierstrassCurve TauCeti TauCeti.Multiquadratic Real
open TauCeti.WorkedExamples (curve11a2 Δ_curve11a2)

namespace TauTrack.RankLadder.Rung1.Twist11m19

open TauTrack.RankTwoTwist TauTrack.RankTwoTwist.Rule
open TauTrack.TwistFamily (le_J_of_bounds J_mul_le_of_bounds chordLow)
open TauTrack.TwistFamily.DerivSeries (xN xN_pos series_pos_of_certificate)
open TauTrack.BSDLadder.Rank37 (J)

instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-! ### The curve -/

/-- The curve `11a1 ⊗ χ₋19` (minimal model). -/
abbrev curveE : WeierstrassCurve ℤ := ⟨0, 1, 1, -3730, 157593⟩

/-- The curve over `ℚ`. -/
abbrev EQ : WeierstrassCurve ℚ := curveE.baseChange ℚ

theorem Δ_curveE : curveE.Δ = -7576786180931 := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curveE_eq : curveE.Δ = -(11 ^ 5 * 19 ^ 6) := by
  rw [Δ_curveE]
  norm_num

theorem c₄_curveE : curveE.c₄ = 179056 := by
  simp [c₄, b₂, b₄]

/-- `E` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurveE {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curveE.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curveE, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-7576786180931 : ℚ) (by norm_num)).map _

/-- The change of variables `(u, r, s, t) = (1, -6, 0, 10)`. -/
def varT : VariableChange ℤ := ⟨1, -6, 0, 10⟩

/-- **`E` is the twist of `curve11a2` by `χ₋19`.** -/
theorem varT_smul : varT • curve11a2.quadraticTwistOf 1 5 = curveE := by
  ext <;> simp [varT, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

/-- The change of variables `(u, r, s, t) = (2, -24, 0, 4)` from the descent model. -/
def varW : VariableChange ℚ := ⟨Units.mk0 2 two_ne_zero, -24, 0, 4⟩

/-- **`E` is `S48.twistModel (−19)`** after `X = 4x − 24`, `Y = 8y + 4`. -/
theorem varW_smul : varW • ((S48.twistModel (-19))⁄ℚ) = EQ := by
  ext <;> simp [varW, S48.twistModel, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

private instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2. -/
theorem frobeniusTrace_two :
    (curveE.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 19 2 *
        (curve11a2.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [Tables.trace11_two, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E) = (n/19) aₙ(curve11a2)`** for every `n`. -/
theorem LFunction_EQ (m : ℕ) :
    EQ.LFunction m = TauTrack.GrossPrime.eulerChi 19 m * (curve11a2.baseChange ℚ).LFunction m :=
  LFunction_twist (N := 11) (by norm_num) (by norm_num) (by norm_num) varT (t := 1) (n := 5)
    (by norm_num) varT_smul
    (forall_not_dvd_of_eq_one (a := 5) (by norm_num) (Or.inr (by rw [Δ_curve11a2]; norm_num)))
    (forall_not_dvd_of_eq_two (a := 5) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curveE_eq]; norm_num)))
    (by rw [Δ_curve11a2]; norm_num) (by rw [Δ_curve11a2]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    (by rw [Δ_curveE]; norm_num) (by rw [c₄_curveE]; norm_num) (by rw [Δ_curveE]; norm_num)
    frobeniusTrace_two m

/-- `aₙ(E)`, `n ≤ 60`: the table of `curve11a2` twisted by `(·/19)`. -/
def vE : List ℤ := (Table.twistList 19 0 Tables.tbl11).take 61

/-- **`aₙ(E) = vE[n]` for `n ≤ 60`.** -/
theorem LFunction_EQ_eq_vE {m : ℕ} (hm : m ≤ 60) : EQ.LFunction m = vE.getD m 0 := by
  have hm' : m < 61 := by omega
  rw [LFunction_EQ, Tables.LFunction_E11Q_eq (hm.trans (by norm_num)), vE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hm', ↓reduceIte]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, Table.getD_twistList, zero_add]

/-- The coefficients `aₘ(E)`, `m ≤ 60`. -/
def vL : List ℤ := [0, 1, 2, 1, 2, 1, 2, -2, 0, -2, 2, 1, 2, -4, -4, 1, -4, -2, -4, 0, 2, -2, 2, -1, 0, -4, -8, -5, -4, 0, 2, -7, -8, 1, -4, -2, -4, -3, 0, -4, 0, 8, -4, -6, 2, -2, -2, 8, -4, -3, -8, -2, -8, 6, -10, 1, 0, 0, 0, -5, 2]

theorem vL_eq : vL = vE := by
  decide +kernel

/-! ### Rank and `Ш` -/

/-- **`rank E(ℚ) = 1`.** -/
theorem finrank_point_EQ : Module.finrank ℤ EQ.toAffine.Point = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [← (Rung1.Level11.twistModel_neg19_rank_and_sha (p := 7) (by norm_num) (by norm_num)
    (by norm_num)).1]
  unfold Module.finrank
  rw [← varW_smul, TauTrack.Zeta12.rts_rank_point_smul]

/-- **`Ш(E/ℚ)[p] = 0` for every prime `p ≠ 2, 5, 11`.** -/
theorem sha_EQ_eq_bot {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11) :
    AddSubgroup.torsionBy EQ.sha p = ⊥ :=
  TauTrack.S56.ShaTransfer.torsionBy_sha_eq_bot_of_variableChange varW⁻¹
    (by rw [← varW_smul, inv_smul_smul]) p
    (Rung1.Level11.twistModel_neg19_rank_and_sha hp2 hp5 hp11).2.1

/-! ### Enclosures of `x = 2π/√3971`, `1/x`, `e^{−x}` -/

/-- `x = 2π/√3971`, the argument of the series at level `3971 = 11 · 19²`. -/
noncomputable abbrev xE : ℝ := xN (11 * (-19 : ℤ).natAbs ^ 2)

theorem xE_eq : xE = 2 * π / Real.sqrt 3971 := by
  rw [xE, xN]
  norm_num

theorem sqrt_gt : (63015871 / 1000000 : ℝ) < Real.sqrt 3971 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_lt : Real.sqrt 3971 < 630158711 / 10000000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem xE_pos : 0 < xE := xN_pos _

theorem xE_gt : (2492699 / 25000000 : ℝ) < xE := by
  rw [xE_eq, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_gt_d6, sqrt_lt]

theorem xE_lt : xE < 99707993 / 1000000000 := by
  rw [xE_eq, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  nlinarith [Real.pi_lt_d6, sqrt_gt]

/-- Lower end of `1/x`. -/
def uL : ℚ := 62683 / 6250
/-- Upper end of `1/x`. -/
def uH : ℚ := 1002929 / 100000
/-- Lower end of `e^{−x}`. -/
def qL : ℚ := 9051 / 10000
/-- Upper end of `e^{−x}`. -/
def qH : ℚ := 90511 / 100000

theorem inv_xE_ge : (uL : ℝ) ≤ xE⁻¹ := by
  rw [le_inv_comm₀ (by norm_num [uL]) xE_pos]
  have := xE_lt
  norm_num [uL] at this ⊢
  linarith

theorem inv_xE_le : xE⁻¹ ≤ uH := by
  rw [inv_le_comm₀ xE_pos (by norm_num [uH])]
  have := xE_gt
  norm_num [uH] at this ⊢
  linarith

theorem exp_neg_xE_ge : (qL : ℝ) ≤ Real.exp (-xE) := by
  have h := Real.exp_bound (x := -(99707993 / 1000000000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-(99707993 / 1000000000 : ℝ)) ≤ Real.exp (-xE) :=
    Real.exp_le_exp.2 (by have := xE_lt; linarith)
  have h4 : ((qL : ℚ) : ℝ) = 9051 / 10000 := by norm_num [qL]
  rw [h4]
  linarith

theorem exp_neg_xE_le : Real.exp (-xE) ≤ qH := by
  have h := Real.exp_bound (x := -(2492699 / 25000000 : ℝ)) (by rw [abs_neg]; norm_num) (n := 8)
    (by norm_num)
  have h2 := (abs_le.1 h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have h3 : Real.exp (-xE) ≤ Real.exp (-(2492699 / 25000000 : ℝ)) :=
    Real.exp_le_exp.2 (by have := xE_gt; linarith)
  have h4 : ((qH : ℚ) : ℝ) = 90511 / 100000 := by norm_num [qH]
  rw [h4]
  linarith

/-! ### Bounds for `J` and the certificate -/

/-- A lower bound for `log 2`. -/
def l2 : ℚ := 693147 / 1000000

theorem l2_le : (l2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9
  norm_num [l2] at this ⊢
  linarith

/-- The chord lower bound for `J(x)`, in exact arithmetic. -/
def ell : ℚ := l2 * ∑ k ∈ Finset.range 5, chordLow uL uH qL qH k

theorem chordLow_nonneg : 0 ≤ ∑ k ∈ Finset.range 5, chordLow uL uH qL qH k := by
  decide +kernel

/-- **`J(x) ≥ ℓ`** (`ℓ = 16.4245…`, `J(x) = 18.3092…`). -/
theorem J_xE_ge : (ell : ℝ) ≤ J xE :=
  le_J_of_bounds xE_pos (by norm_num [uL]) inv_xE_ge inv_xE_le (by norm_num [qL])
    exp_neg_xE_ge exp_neg_xE_le l2_le chordLow_nonneg

/-- `Aⱼ ≥ log 2ʲ − 1 + 2⁻ʲ`. -/
def Aj (j : ℕ) : ℚ := j * (693148 / 1000000) - 1 + 1 / 2 ^ j

theorem Aj_ge (j : ℕ) :
    Real.log (((2 : ℚ) ^ j : ℚ) : ℝ) - 1 + (((2 : ℚ) ^ j : ℚ) : ℝ)⁻¹ ≤ ((Aj j : ℚ) : ℝ) := by
  have hl : Real.log (((2 : ℚ) ^ j : ℚ) : ℝ) = j * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  have h2 := Real.log_two_lt_d9
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hle : (j : ℝ) * Real.log 2 ≤ j * (693148 / 1000000) :=
    mul_le_mul_of_nonneg_left (by norm_num at h2 ⊢; linarith) hj
  rw [hl, Aj]
  push_cast
  rw [one_div]
  linarith

/-- The tangent point `2^{k(m)}` for `J(m x)`. -/
def kexp (m : ℕ) : ℕ := if m ≤ 0 then 2 else if m ≤ 25 then 1 else 0

/-- `Uₘ ≥ J(m x)`, the tangent bound at `2^{k(m)}`. -/
def Uf (m : ℕ) : ℚ := qH ^ m * (Aj (kexp m) * uH / (m : ℚ) + uH ^ 2 / ((2 : ℚ) ^ kexp m * (m : ℚ) ^ 2))

/-- The bounds `Uₘ`, `m ≤ 60`. -/
def UL : List ℚ := (List.range 61).map Uf

theorem UL_getD {m : ℕ} (hm : m ≤ 60) : UL.getD m 0 = Uf m := by
  rw [UL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem J_mul_xE_le (m : ℕ) (h2 : 2 ≤ m) (hm : m ≤ 60) (_ : vL.getD m 0 < 0) :
    J (m * xE) ≤ UL.getD m 0 := by
  rw [UL_getD hm]
  exact J_mul_le_of_bounds xE_pos (by omega) inv_xE_le exp_neg_xE_le (by positivity) (Aj_ge _)

/-- **The certificate**: the tail `m > 60` and the negative terms against `J(x) ≥ ℓ`. -/
theorem cert : 1 * uH ^ 2 * qH ^ (60 + 1) / (1 - qH) -
    ∑ m ∈ Finset.Ico 2 (60 + 1), (min (vL.getD m 0 : ℚ) 0) * UL.getD m 0 < ell := by
  decide +kernel

/-- **`Σ aₘ(E) J(m x) > 0`**, `x = 2π/√3971`. -/
theorem series_pos : 0 < ∑' m : ℕ, (EQ.LFunction m : ℝ) * J (m * xE) :=
  series_pos_of_certificate xE_pos (TauTrack.TwistFamily.abs_LFunction_le_sq EQ) 60 (by norm_num)
    vL (fun m hm ↦ by rw [vL_eq]; exact_mod_cast LFunction_EQ_eq_vE hm) (by decide) ell J_xE_ge UL
    J_mul_xE_le uH qH 1 inv_xE_le exp_neg_xE_le (by norm_num [qH]) (by norm_num) cert

/-! ### The rung-`1` certificate and weak BSD -/

/-- `−19` is a fundamental discriminant. -/
theorem fund_m19 : Int.IsFundamentalDiscr (-19) :=
  isFundamentalDiscr_neg (q := 19) (by norm_num)

/-- **The rung-`1` certificate for `11a1 ⊗ χ₋19`**: parity `1`, `j = 0`. -/
noncomputable def rungCert : TauTrack.RankLadder.RungCertificate where
  N := 11
  f := TauTrack.eta11Form
  hf := TauTrack.RankLadder.hasRootNumber_one_iff.2 TauTrack.RankTwoTwist.P11m47.grossCert.hf
  D := -19
  hD := fund_m19
  hcop := by decide
  E := EQ
  hcoeff := hcoeff_of_twist (q := 19) (by norm_num) (by norm_num) fund_m19
    TauTrack.RankTwoTwist.P11m47.modularity11 LFunction_EQ
  parity := 1
  hparity := le_rfl
  hχ := by
    rw [chi_neg_natCast (q := 19) (by norm_num) (by norm_num) fund_m19 11 8 (by norm_num)]
    decide
  j := 0
  hvan := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  hseries := by
    rw [show 1 + 2 * 0 = 1 from rfl, TauTrack.RankLadder.Kk_one]
    exact series_pos
  hrank := finrank_point_EQ

/-- **`ord_{s=1} L(f₁₁ ⊗ χ₋19, s) = 1`.** -/
theorem ord_EQ : analyticOrderAt (ModularForm.L two_pos
    (TauTrack.GrossZagier.RankinSelbergOne.twistChiD 11 fund_m19 TauTrack.eta11Form)) 1 = 1 :=
  rungCert.ord_eq

/-- **Weak BSD for `E = 11a1 ⊗ χ₋19`**: `ord_{s=1} L(E, s) = rank E(ℚ) = 1`, with no hypothesis. -/
theorem weakBSD_EQ : TauTrack.BSDBridge.FormalConjectures.WeakBSD EQ.toAffine :=
  TauTrack.RankLadder.weakBSD_of_rungCertificate rungCert

end TauTrack.RankLadder.Rung1.Twist11m19
