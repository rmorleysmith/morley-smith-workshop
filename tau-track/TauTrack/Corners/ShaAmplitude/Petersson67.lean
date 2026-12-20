/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Certify
public import TauTrack.GrossPrime.Q67GrossSmall
public import TauTrack.Level67.Bridge67

/-!
# The Petersson identity at `67a1`, unconditionally

The lattice argument of `Lattice17`, in the form `Certify.petersson_of_lt`, at `E = 67a1`
(`Δ < 0`) and `D₀ = -4`:

* Gross's formula at `D₀` (`gross_formula_67_neg_four`, a kernel check) reads
  `√4 · L(f, 1) · L(f ⊗ χ_{-4}, 1) = 2π² ⟨f, f⟩ · 2²/5`;
* `L(f, 1) = 1 · Ω(E)` (`L_cusp67_one`);
* `√4 · L(f ⊗ χ_{-4}, 1) < 2Ω⁻(E)` (`hlt67`): the series of `f ⊗ χ_{-4}` at
  `x = 2π/√1072`, 120 terms with signs, against `Ω⁻(E)` from below by 48 pieces of
  `Ψ₂Sq = 4x³ − 4x² − 48x + 83` (the twist by `−1`) and a cubic tail.

Hence `√4 · L(f ⊗ χ_{-4}, 1) = Ω⁻(E)` and (`petersson67`)

  **`8π² ⟨f, f⟩ = 5 · Ω(E) · Ω⁻(E)`**, `deg φ = 5`.

The rational certificate was produced and checked in exact arithmetic by
`scripts/numerics/corners/sha_amplitude/certify_levels.py`; the Lean checks are `decide +kernel`
on rational numbers. The series is that of J. Cremona, *Algorithms for modular elliptic curves*,
§2.13; the formula is B. Gross, *Heights and the special values of L-series* (1987). No novelty is
claimed.
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD peterssonInnerCosetsMF
  qExpansion_twistChiD_coeff)
open TauTrack.RankLadder (HasRootNumber hasRootNumber_one_iff twistChiD_hasRootNumber)
open TauTrack.GrossPrime (eulerChi chiD_natCast_of_neg_prime ne_zero_of_heckeSeq)
open TauTrack.CentralValue32 (chi4Int chiD_neg_four_natCast)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude.Level67

open TauTrack.Level67

theorem Δ_E67Q_neg : E67Q.Δ < 0 := by
  rw [Δ_E67Q]
  norm_num

/-- **`L(f, 1) = Ω`.** -/
theorem L_cusp67_one : ModularForm.L two_pos cusp67 1 = ((1 * E67Q.minimalRealPeriod : ℝ) : ℂ) := by
  have hord : addOrderOf fricke67.T₀ = 1 := by rw [fricke67_T₀, addOrderOf_zero]
  have h := fricke67.L_one_eq_minimalRealPeriod_div_of_lt isGlobalMinimal_E67Q Δ_E67Q_neg L67_re_pos
    hord (r := 2) (fun k hk _ ↦ by omega)
    (by
      have h1 : (ModularForm.L two_pos bridge67.f 1).re < 2 * E67Q.minimalRealPeriod :=
        L67_re_lt_two_minimalRealPeriod
      push_cast
      linarith)
  rw [show ModularForm.L two_pos cusp67 1 = ModularForm.L two_pos bridge67.f 1 from rfl, h]
  congr 1
  push_cast
  ring

/-- `f` has root number `+1` (`FrickeEigen f (−1)`). -/
theorem hasRootNumber_f67 : HasRootNumber cusp67 67 1 :=
  hasRootNumber_one_iff.2 fun z ↦ (frickeEigen_cusp67 z).trans (by push_cast; ring)

/-- The discriminant `D₀ = -4`. -/
theorem fundD0 : Int.IsFundamentalDiscr (-4 : ℤ) := TauTrack.CentralValue32.isFundamentalDiscr_neg_four

/-- `χ₋₄(n)`. -/
theorem chiZ_D0 (n : ℕ) : chiZ fundD0 n = chi4Int n := by
  have h := chiD_neg_four_natCast n
  rw [chiD, fundamentalDiscriminantCharCast_apply] at h
  exact_mod_cast h

theorem chiD_D0_natCast (n : ℕ) : chiD fundD0 ((n : ℕ) : ZMod (-4 : ℤ).natAbs) = (chi4Int n : ℂ) :=
  chiD_neg_four_natCast n

/-- `f ⊗ χ_{-4}` has root number `χ_{-4}(−67) = +1`. -/
theorem hasRootNumber_twist67 :
    HasRootNumber (twistChiD 67 fundD0 cusp67) (67 * (-4 : ℤ).natAbs ^ 2) 1 := by
  have h := twistChiD_hasRootNumber fundD0 hasRootNumber_f67
    (by norm_num : Nat.Coprime 67 (-4 : ℤ).natAbs)
  have hm : (-((67 : ℕ) : ZMod (-4 : ℤ).natAbs)) = ((1 : ℕ) : ZMod (-4 : ℤ).natAbs) := by
    decide
  have hc : chiD fundD0 (((1 : ℕ) : ZMod (-4 : ℤ).natAbs)) = 1 := by
    rw [chiD_D0_natCast, show chi4Int 1 = 1 by decide, Int.cast_one]
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hc
  rw [hm, hc] at h
  simpa using h

/-- The coefficients `χ_{-4}(m) aₘ(E)` of `f ⊗ χ_{-4}`. -/
noncomputable def c67 (m : ℕ) : ℝ := ((chiZ fundD0 m * E67Q.LFunction m : ℤ) : ℝ)

theorem coeff_twist67 (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (twistChiD 67 fundD0 cusp67)).coeff m = (c67 m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, ← modularity_E67Q, c67, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

theorem abs_c67_le (m : ℕ) : |c67 m| ≤ 1 * (m : ℝ) ^ 2 := by
  rw [c67, Int.cast_mul, abs_mul]
  have h1 := abs_chiZ_le fundD0 m
  have h2 := TauTrack.TwistFamily.abs_LFunction_le_sq E67Q m
  calc _ ≤ 1 * (1 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The table `χ_{-4}(m) aₘ` from the corpus table of `f`. -/
def a67 (m : ℕ) : ℤ := chi4Int m * an67.getD m 0

theorem c67_eq (m : ℕ) (hm : m ≤ 120) : c67 m = a67 m := by
  have ha : E67Q.LFunction m = an67.getD m 0 := by
    have h := (modularity_E67Q m).trans (qExpansion_cusp67_coeff_eq m (by omega))
    exact_mod_cast h
  rw [c67, chiZ_D0, ha]
  rfl

/-- The pieces `(bᵢ, sᵢ)` for `Ω⁻` from below. -/
def pieces67 : List (ℚ × ℚ) := [
  (-37219637/10000000, 117/5000),
  (-18609807/5000000, 149/5000),
  (-37219567/10000000, 199/5000),
  (-18609737/5000000, 34/625),
  (-37219289/10000000, 151/2000),
  (-18609459/5000000, 529/5000),
  (-290767/78125, 1489/10000),
  (-37216693/10000000, 2101/10000),
  (-18606863/5000000, 2967/10000),
  (-2325487/625000, 4193/10000),
  (-1487837/400000, 5927/10000),
  (-3717219/1000000, 4189/5000),
  (-37124719/10000000, 5919/5000),
  (-18514889/5000000, 16717/10000),
  (-4604987/1250000, 23571/10000),
  (-9115033/2500000, 33137/10000),
  (-35700603/10000000, 11577/2500),
  (-17090773/5000000, 63917/10000),
  (-31143431/10000000, 10743/1250),
  (-12533601/5000000, 54467/5000),
  (-2582949/2000000, 2363/200),
  (-47643/625000, 116621/10000),
  (1139017/1000000, 94037/10000),
  (3607071/2500000, 53923/10000),
  (17466399/10000000, 8357/2000),
  (1186591/625000, 28769/10000),
  (10252257/5000000, 10987/5000),
  (21264043/10000000, 14983/10000),
  (22023571/10000000, 11427/10000),
  (2800417/1250000, 7839/10000),
  (227831/100000, 3023/5000),
  (1447679/625000, 267/625),
  (11676373/5000000, 323/1250),
  (5885657/2500000, 1859/10000),
  (2990299/1250000, 129/625),
  (12056137/5000000, 2841/10000),
  (6075539/2500000, 3699/10000),
  (77131/31250, 551/1000),
  (5012337/2000000, 7377/10000),
  (12910607/5000000, 1399/1250),
  (13290371/5000000, 7537/5000),
  (28099799/10000000, 4599/2000),
  (3702357/1250000, 1944/625),
  (3265697/1000000, 23927/5000),
  (7139017/2000000, 13057/2000),
  (20885657/5000000, 102099/10000),
  (23923771/5000000, 70697/5000),
  (6, 226937/10000)]

/-- **`Ω⁻(67a1)` from below.** -/
theorem negOnePeriod_E67Q_ge :
    ((2 * piecesSum (-1860983 / 500000 : ℚ) pieces67 + 4 / (47611 / 10000 : ℚ) : ℚ) : ℝ) ≤
      negOnePeriod (E67Q.baseChange ℝ) :=
  negOnePeriod_ge_of_cert E67Q (β := -4) (γ := -48) (δ := 83)
    (by norm_num [WeierstrassCurve.b₂]) (by norm_num [WeierstrassCurve.b₄])
    (by norm_num [WeierstrassCurve.b₆]) _ _ (833 / 2500 : ℚ) (4 : ℚ) _ (by decide +kernel) (by decide +kernel)

/-- **`√4 · L(f ⊗ χ_{-4}, 1) < 2Ω⁻(67a1)`.** -/
theorem hlt67 (ℓ : ℝ) (hℓ : ModularForm.L two_pos (twistChiD 67 fundD0 cusp67) 1 = ℓ) :
    Real.sqrt ((-4 : ℤ).natAbs : ℝ) * ℓ < 2 * negOnePeriod (E67Q.baseChange ℝ) := by
  obtain ⟨ℓ', hℓ', hle⟩ := L_le_of_cert hasRootNumber_twist67
    (one_mem_strictPeriods_Gamma1_map _) coeff_twist67 abs_c67_le a67 120 c67_eq
    (xl := (95951637 / 500000000 : ℚ)) (xh := (23987917 / 125000000 : ℚ)) (ql := (825386649 / 1000000000 : ℚ))
    (qh := (825386701 / 1000000000 : ℚ)) (rh := (454253977 / 500000000 : ℚ)) (u := (5211 / 1000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num [expLo, expTaylor, expErr]) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num) (by norm_num)
  have e : ℓ = ℓ' := by exact_mod_cast hℓ.symm.trans hℓ'
  subst e
  refine lt_two_mul_of_le (sq := (2 : ℚ)) (Real.sqrt_nonneg _) ?_ hle negOnePeriod_E67Q_ge
    (by decide +kernel) (by decide +kernel)
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- Gross's formula at `D₀ = -4` with `c = 2²/5` as a real number. -/
theorem gross67_D0 :
    (Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp67 1 *
        ModularForm.L two_pos (twistChiD 67 fundD0 cusp67) 1 =
      2 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp67 (CuspForm.toModularFormₗ cusp67) *
        ((4 / 5 : ℝ) : ℂ) := by
  rw [show ((4 / 5 : ℝ) : ℂ) = (((((2 : ℚ) ^ 2 / 5 : ℚ)) : ℚ) : ℂ) by push_cast; norm_num]
  exact TauTrack.GrossPrime.Q67.gross_formula_67_neg_four

/-- **`√4 · L(f ⊗ χ_{-4}, 1) = Ω⁻` and `8π² ⟨f, f⟩ = (4q/c) Ω Ω⁻`.** -/
theorem petersson67_and :
    (Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 67 fundD0 bridge67.f) 1 =
        (negOnePeriod (E67Q.baseChange ℝ) : ℂ) ∧
      8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF bridge67.f (CuspForm.toModularFormₗ bridge67.f) =
        ((4 * (1) / (4 / 5) * E67Q.minimalRealPeriod * negOnePeriod (E67Q.baseChange ℝ) : ℝ) : ℂ) := by
  obtain ⟨-, hpre, hpim⟩ := TauTrack.GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos
    (ne_zero_of_heckeSeq TauTrack.GrossPrime.Q67.isWeightTwoHeckeSeq67)
  exact petersson_of_lt bridge67 Δ_E67Q_neg fundD0 (by norm_num) (by norm_num) (q := 1)
    (c := 4 / 5) (by norm_num) (by norm_num) L_cusp67_one gross67_D0 hpre hpim hlt67

/-- **`√4 · L(f ⊗ χ_{-4}, 1) = Ω⁻(67a1)`**, with no hypothesis. -/
theorem sqrt_mul_L_twist67_D0 :
    (Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 67 fundD0 cusp67) 1 =
      (negOnePeriod (E67Q.baseChange ℝ) : ℂ) :=
  petersson67_and.1

/-- **The Petersson identity at `67a1`**, with no hypothesis:
`8π² ⟨f, f⟩ = 5 · Ω(67a1) · Ω⁻(67a1)`. -/
theorem petersson67 :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp67 (CuspForm.toModularFormₗ cusp67) =
      ((5 * E67Q.minimalRealPeriod * negOnePeriod (E67Q.baseChange ℝ) : ℝ) : ℂ) := by
  rw [show cusp67 = bridge67.f from rfl, petersson67_and.2]
  congr 1
  norm_num

end TauTrack.Corners.ShaAmplitude.Level67
