/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Certify
public import TauTrack.GrossPrime.Q73GrossPrimeD
public import TauTrack.Level73.Bridge73

/-!
# The Petersson identity at `73a1`, unconditionally

The lattice argument of `Lattice17`, in the form `Certify.petersson_of_lt`, at `E = 73a1`
(`Δ < 0`) and `D₀ = -7`:

* Gross's formula at `D₀` (`gross_formula_73_m7`, a kernel check) reads
  `√7 · L(f, 1) · L(f ⊗ χ_{-7}, 1) = 2π² ⟨f, f⟩ · 2²/6`;
* `L(f, 1) = 1 / 2 · Ω(E)` (`L_cusp73_one`);
* `√7 · L(f ⊗ χ_{-7}, 1) < 2Ω⁻(E)` (`hlt73`): the series of `f ⊗ χ_{-7}` at
  `x = 2π/√3577`, 222 terms with signs, against `Ω⁻(E)` from below by 23 pieces of
  `Ψ₂Sq = 4x³ + 3x² + 16x + 12` (the twist by `−1`) and a cubic tail.

Hence `√7 · L(f ⊗ χ_{-7}, 1) = Ω⁻(E)` and (`petersson73`)

  **`8π² ⟨f, f⟩ = 3 · Ω(E) · Ω⁻(E)`**, `deg φ = 3`.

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

namespace TauTrack.Corners.ShaAmplitude.Level73

open TauTrack.Level73

theorem Δ_E73Q_neg : E73Q.Δ < 0 := by
  rw [Δ_E73Q]
  norm_num

/-- **`L(f, 1) = Ω/2`** (`Level73.L_cusp73_one_eq_period_div_two`). -/
theorem L_cusp73_one : ModularForm.L two_pos cusp73 1 = ((1 / 2 * E73Q.minimalRealPeriod : ℝ) : ℂ) := by
  rw [show ModularForm.L two_pos cusp73 1 = L73 from rfl, L_cusp73_one_eq_period_div_two]
  congr 1
  ring

/-- `f` has root number `+1` (`FrickeEigen f (−1)`). -/
theorem hasRootNumber_f73 : HasRootNumber cusp73 73 1 :=
  hasRootNumber_one_iff.2 fun z ↦ (frickeEigen_cusp73 z).trans (by push_cast; ring)

/-- The discriminant `D₀ = -7`. -/
theorem fundD0 : Int.IsFundamentalDiscr (-7 : ℤ) := TauTrack.GrossPrime.Q73.fund_m7

/-- `χ_{-7}(n)` by Euler's criterion. -/
theorem chiZ_D0 (n : ℕ) : chiZ fundD0 n = eulerChi 7 n := by
  have h := chiD_natCast_of_neg_prime (q := 7) (by norm_num) (by norm_num) (D := -(7 : ℤ))
    (by norm_num) fundD0 n
  rw [chiD, fundamentalDiscriminantCharCast_apply] at h
  exact_mod_cast h

theorem chiD_D0_natCast (n : ℕ) : chiD fundD0 ((n : ℕ) : ZMod (-7 : ℤ).natAbs) = (eulerChi 7 n : ℂ) :=
  chiD_natCast_of_neg_prime (q := 7) (by norm_num) (by norm_num) (D := -(7 : ℤ)) (by norm_num) fundD0 n

/-- `f ⊗ χ_{-7}` has root number `χ_{-7}(−73) = +1`. -/
theorem hasRootNumber_twist73 :
    HasRootNumber (twistChiD 73 fundD0 cusp73) (73 * (-7 : ℤ).natAbs ^ 2) 1 := by
  have h := twistChiD_hasRootNumber fundD0 hasRootNumber_f73
    (by norm_num : Nat.Coprime 73 (-7 : ℤ).natAbs)
  have hm : (-((73 : ℕ) : ZMod (-7 : ℤ).natAbs)) = ((4 : ℕ) : ZMod (-7 : ℤ).natAbs) := by
    decide
  have hc : chiD fundD0 (((4 : ℕ) : ZMod (-7 : ℤ).natAbs)) = 1 := by
    rw [chiD_D0_natCast, show eulerChi 7 4 = 1 by decide, Int.cast_one]
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hc
  rw [hm, hc] at h
  simpa using h

/-- The coefficients `χ_{-7}(m) aₘ(E)` of `f ⊗ χ_{-7}`. -/
noncomputable def c73 (m : ℕ) : ℝ := ((chiZ fundD0 m * E73Q.LFunction m : ℤ) : ℝ)

theorem coeff_twist73 (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (twistChiD 73 fundD0 cusp73)).coeff m = (c73 m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, ← modularity_E73Q, c73, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

theorem abs_c73_le (m : ℕ) : |c73 m| ≤ 1 * (m : ℝ) ^ 2 := by
  rw [c73, Int.cast_mul, abs_mul]
  have h1 := abs_chiZ_le fundD0 m
  have h2 := TauTrack.TwistFamily.abs_LFunction_le_sq E73Q m
  calc _ ≤ 1 * (1 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The table `χ_{-7}(m) aₘ` from the corpus table of `f`. -/
def a73 (m : ℕ) : ℤ := eulerChi 7 m * an73.getD m 0

theorem c73_eq (m : ℕ) (hm : m ≤ 222) : c73 m = a73 m := by
  have ha : E73Q.LFunction m = an73.getD m 0 := by
    have h := (modularity_E73Q m).trans (qExpansion_cusp73_coeff_eq m (by omega))
    exact_mod_cast h
  rw [c73, chiZ_D0, ha]
  rfl

/-- The pieces `(bᵢ, sᵢ)` for `Ω⁻` from below. -/
def pieces73 : List (ℚ × ℚ) := [
  (-1499987/2000000, 109/10000),
  (-749989/1000000, 71/5000),
  (-7499799/10000000, 12/625),
  (-3749809/5000000, 53/2000),
  (-1499851/2000000, 369/10000),
  (-749853/1000000, 259/5000),
  (-7497081/10000000, 73/1000),
  (-3747091/5000000, 1031/10000),
  (-7488383/10000000, 91/625),
  (-3738393/5000000, 1029/5000),
  (-7453593/10000000, 2909/10000),
  (-3703603/5000000, 411/1000),
  (-7314433/10000000, 5803/10000),
  (-3564443/5000000, 1023/1250),
  (-6757793/10000000, 11511/10000),
  (-3007803/5000000, 8057/5000),
  (-4531231/10000000, 5597/2500),
  (-781241/5000000, 1547/500),
  (875003/2000000, 2231/500),
  (161133/156250, 12013/2000),
  (1625001/1000000, 79427/10000),
  (5625001/2000000, 130277/10000),
  (4, 24367/1250)]

/-- **`Ω⁻(73a1)` from below.** -/
theorem negOnePeriod_E73Q_ge :
    ((2 * piecesSum (-374999 / 500000 : ℚ) pieces73 + 4 / (42723 / 10000 : ℚ) : ℚ) : ℝ) ≤
      negOnePeriod (E73Q.baseChange ℝ) :=
  negOnePeriod_ge_of_cert E73Q (β := 3) (γ := 16) (δ := 12)
    (by norm_num [WeierstrassCurve.b₂]) (by norm_num [WeierstrassCurve.b₄])
    (by norm_num [WeierstrassCurve.b₆]) _ _ (-5631 / 10000 : ℚ) (4 : ℚ) _ (by decide +kernel) (by decide +kernel)

/-- **`√7 · L(f ⊗ χ_{-7}, 1) < 2Ω⁻(73a1)`.** -/
theorem hlt73 (ℓ : ℝ) (hℓ : ModularForm.L two_pos (twistChiD 73 fundD0 cusp73) 1 = ℓ) :
    Real.sqrt ((-7 : ℤ).natAbs : ℝ) * ℓ < 2 * negOnePeriod (E73Q.baseChange ℝ) := by
  obtain ⟨ℓ', hℓ', hle⟩ := L_le_of_cert hasRootNumber_twist73
    (one_mem_strictPeriods_Gamma1_map _) coeff_twist73 abs_c73_le a73 222 c73_eq
    (xl := (52527933 / 500000000 : ℚ)) (xh := (1050559 / 10000000 : ℚ)) (ql := (180054839 / 200000000 : ℚ))
    (qh := (900274227 / 1000000000 : ℚ)) (rh := (474413909 / 500000000 : ℚ)) (u := (23797 / 2500 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num [expLo, expTaylor, expErr]) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num) (by norm_num)
  have e : ℓ = ℓ' := by exact_mod_cast hℓ.symm.trans hℓ'
  subst e
  refine lt_two_mul_of_le (sq := (13229 / 5000 : ℚ)) (Real.sqrt_nonneg _) ?_ hle negOnePeriod_E73Q_ge
    (by decide +kernel) (by decide +kernel)
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- Gross's formula at `D₀ = -7` with `c = 2²/6` as a real number. -/
theorem gross73_D0 :
    (Real.sqrt ((-7 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp73 1 *
        ModularForm.L two_pos (twistChiD 73 fundD0 cusp73) 1 =
      2 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp73 (CuspForm.toModularFormₗ cusp73) *
        ((2 / 3 : ℝ) : ℂ) := by
  rw [show ((2 / 3 : ℝ) : ℂ) = (((((2 : ℚ) ^ 2 / 6 : ℚ)) : ℚ) : ℂ) by push_cast; norm_num]
  exact TauTrack.GrossPrime.Q73.gross_formula_73_m7

/-- **`√7 · L(f ⊗ χ_{-7}, 1) = Ω⁻` and `8π² ⟨f, f⟩ = (4q/c) Ω Ω⁻`.** -/
theorem petersson73_and :
    (Real.sqrt ((-7 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 73 fundD0 bridge73.f) 1 =
        (negOnePeriod (E73Q.baseChange ℝ) : ℂ) ∧
      8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF bridge73.f (CuspForm.toModularFormₗ bridge73.f) =
        ((4 * (1 / 2) / (2 / 3) * E73Q.minimalRealPeriod * negOnePeriod (E73Q.baseChange ℝ) : ℝ) : ℂ) := by
  obtain ⟨-, hpre, hpim⟩ := TauTrack.GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos
    (ne_zero_of_heckeSeq TauTrack.GrossPrime.Q73.isWeightTwoHeckeSeq73)
  exact petersson_of_lt bridge73 Δ_E73Q_neg fundD0 (by norm_num) (by norm_num) (q := 1 / 2)
    (c := 2 / 3) (by norm_num) (by norm_num) L_cusp73_one gross73_D0 hpre hpim hlt73

/-- **`√7 · L(f ⊗ χ_{-7}, 1) = Ω⁻(73a1)`**, with no hypothesis. -/
theorem sqrt_mul_L_twist73_D0 :
    (Real.sqrt ((-7 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 73 fundD0 cusp73) 1 =
      (negOnePeriod (E73Q.baseChange ℝ) : ℂ) :=
  petersson73_and.1

/-- **The Petersson identity at `73a1`**, with no hypothesis:
`8π² ⟨f, f⟩ = 3 · Ω(73a1) · Ω⁻(73a1)`. -/
theorem petersson73 :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp73 (CuspForm.toModularFormₗ cusp73) =
      ((3 * E73Q.minimalRealPeriod * negOnePeriod (E73Q.baseChange ℝ) : ℝ) : ℂ) := by
  rw [show cusp73 = bridge73.f from rfl, petersson73_and.2]
  congr 1
  norm_num

end TauTrack.Corners.ShaAmplitude.Level73
