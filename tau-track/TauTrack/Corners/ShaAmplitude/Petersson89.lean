/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Certify
public import TauTrack.GrossPrime.Q89GrossSmall
public import TauTrack.Level89.Bridge89

/-!
# The Petersson identity at `89b1`, unconditionally

The lattice argument of `Lattice17`, in the form `Certify.petersson_of_lt`, at `E = 89b1`
(`Δ < 0`) and `D₀ = -3`:

* Gross's formula at `D₀` (`gross_formula_89_neg_three`, a kernel check) reads
  `√3 · L(f, 1) · L(f ⊗ χ_{-3}, 1) = 2π² ⟨f, f⟩ · 2²/10`;
* `L(f, 1) = 1 / 2 · Ω(E)` (`L_cusp89_one`);
* `√3 · L(f ⊗ χ_{-3}, 1) < 2Ω⁻(E)` (`hlt89`): the series of `f ⊗ χ_{-3}` at
  `x = 2π/√801`, 100 terms with signs, against `Ω⁻(E)` from below by 21 pieces of
  `Ψ₂Sq = 4x³ − 5x² + 16x − 20` (the twist by `−1`) and a cubic tail.

Hence `√3 · L(f ⊗ χ_{-3}, 1) = Ω⁻(E)` and (`petersson89`)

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

namespace TauTrack.Corners.ShaAmplitude.Level89

open TauTrack.Level89

theorem Δ_E89Q_neg : E89Q.Δ < 0 := by
  change (curve89.map (algebraMap ℤ ℚ)).Δ < 0
  rw [map_Δ, Δ_curve89]
  norm_num

/-- `T₀` has order `2`. -/
theorem addOrderOf_T₀89 : addOrderOf fricke89.T₀ = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_eq_prime ?_ fricke89_T₀_ne_zero
  show 2 • (Affine.Point.some (-5 / 4 : ℚ) (5 / 8) nonsingular_T0_89 : E89Q.toAffine.Point) = 0
  rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
  change (5 / 8 : ℚ) = -(5 / 8) - E89Q.a₁ * (-5 / 4) - E89Q.a₃
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
  norm_num

/-- **`L(f, 1) = Ω/2`.** -/
theorem L_cusp89_one : ModularForm.L two_pos cusp89 1 = ((1 / 2 * E89Q.minimalRealPeriod : ℝ) : ℂ) := by
  have h := fricke89.L_one_eq_minimalRealPeriod_div_of_lt isGlobalMinimal_E89Q Δ_E89Q_neg L89_re_pos
    (m := 2) (r := 3) addOrderOf_T₀89
    (fun k hk hcop ↦ by
      have hne2 : k ≠ 2 := by rintro rfl; rw [Nat.coprime_self] at hcop; omega
      omega)
    (by
      have h1 : (ModularForm.L two_pos bridge89.f 1).re < E89Q.minimalRealPeriod :=
        L89_re_lt_minimalRealPeriod
      push_cast
      linarith [E89Q.minimalRealPeriod_pos])
  rw [show ModularForm.L two_pos cusp89 1 = ModularForm.L two_pos bridge89.f 1 from rfl, h]
  congr 1
  push_cast
  ring

/-- `f` has root number `+1` (`FrickeEigen f (−1)`). -/
theorem hasRootNumber_f89 : HasRootNumber cusp89 89 1 :=
  hasRootNumber_one_iff.2 fun z ↦ (frickeEigen_cusp89 z).trans (by push_cast; ring)

/-- The discriminant `D₀ = -3`. -/
theorem fundD0 : Int.IsFundamentalDiscr (-3 : ℤ) := TauTrack.GrossPrime.isFundamentalDiscr_neg_three

/-- `χ_{-3}(n)` by Euler's criterion. -/
theorem chiZ_D0 (n : ℕ) : chiZ fundD0 n = eulerChi 3 n := by
  have h := chiD_natCast_of_neg_prime (q := 3) (by norm_num) (by norm_num) (D := -(3 : ℤ))
    (by norm_num) fundD0 n
  rw [chiD, fundamentalDiscriminantCharCast_apply] at h
  exact_mod_cast h

theorem chiD_D0_natCast (n : ℕ) : chiD fundD0 ((n : ℕ) : ZMod (-3 : ℤ).natAbs) = (eulerChi 3 n : ℂ) :=
  chiD_natCast_of_neg_prime (q := 3) (by norm_num) (by norm_num) (D := -(3 : ℤ)) (by norm_num) fundD0 n

/-- `f ⊗ χ_{-3}` has root number `χ_{-3}(−89) = +1`. -/
theorem hasRootNumber_twist89 :
    HasRootNumber (twistChiD 89 fundD0 cusp89) (89 * (-3 : ℤ).natAbs ^ 2) 1 := by
  have h := twistChiD_hasRootNumber fundD0 hasRootNumber_f89
    (by norm_num : Nat.Coprime 89 (-3 : ℤ).natAbs)
  have hm : (-((89 : ℕ) : ZMod (-3 : ℤ).natAbs)) = ((1 : ℕ) : ZMod (-3 : ℤ).natAbs) := by
    decide
  have hc : chiD fundD0 (((1 : ℕ) : ZMod (-3 : ℤ).natAbs)) = 1 := by
    rw [chiD_D0_natCast, show eulerChi 3 1 = 1 by decide, Int.cast_one]
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hc
  rw [hm, hc] at h
  simpa using h

/-- The coefficients `χ_{-3}(m) aₘ(E)` of `f ⊗ χ_{-3}`. -/
noncomputable def c89 (m : ℕ) : ℝ := ((chiZ fundD0 m * E89Q.LFunction m : ℤ) : ℝ)

theorem coeff_twist89 (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (twistChiD 89 fundD0 cusp89)).coeff m = (c89 m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, ← modularity_E89Q, c89, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

theorem abs_c89_le (m : ℕ) : |c89 m| ≤ 1 * (m : ℝ) ^ 2 := by
  rw [c89, Int.cast_mul, abs_mul]
  have h1 := abs_chiZ_le fundD0 m
  have h2 := TauTrack.TwistFamily.abs_LFunction_le_sq E89Q m
  calc _ ≤ 1 * (1 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The table `χ_{-3}(m) aₘ` from the corpus table of `f`. -/
def a89 (m : ℕ) : ℤ := eulerChi 3 m * an89.getD m 0

theorem c89_eq (m : ℕ) (hm : m ≤ 100) : c89 m = a89 m := by
  have ha : E89Q.LFunction m = an89.getD m 0 := by
    have h := (modularity_E89Q m).trans (qExpansion_cusp89_coeff_eq m (by omega))
    exact_mod_cast h
  rw [c89, chiZ_D0, ha]
  rfl

/-- The pieces `(bᵢ, sᵢ)` for `Ω⁻` from below. -/
def pieces89 : List (ℚ × ℚ) := [
  (12500027/10000000, 39/5000),
  (3125011/2500000, 99/10000),
  (12500077/10000000, 131/10000),
  (781259/625000, 179/10000),
  (12500277/10000000, 249/10000),
  (195321/156250, 87/2500),
  (6250539/5000000, 49/1000),
  (6251073/5000000, 173/2500),
  (6252141/5000000, 977/10000),
  (2501711/2000000, 69/500),
  (125171/100000, 122/625),
  (1253419/1000000, 2761/10000),
  (1256837/1000000, 3907/10000),
  (12636729/10000000, 5533/10000),
  (1596681/1250000, 7849/10000),
  (2609377/2000000, 11169/10000),
  (84961/62500, 3999/2500),
  (14687509/10000000, 5803/2500),
  (131836/78125, 17309/5000),
  (4250001/2000000, 27297/5000),
  (3, 47697/5000)]

/-- **`Ω⁻(89b1)` from below.** -/
theorem negOnePeriod_E89Q_ge :
    ((2 * piecesSum (1250001 / 1000000 : ℚ) pieces89 + 4 / (8417 / 2500 : ℚ) : ℚ) : ℝ) ≤
      negOnePeriod (E89Q.baseChange ℝ) :=
  negOnePeriod_ge_of_cert E89Q (β := -5) (γ := 16) (δ := -20)
    (by norm_num [WeierstrassCurve.b₂]) (by norm_num [WeierstrassCurve.b₄])
    (by norm_num [WeierstrassCurve.b₆]) _ _ (1663 / 10000 : ℚ) (4 : ℚ) _ (by decide +kernel) (by decide +kernel)

/-- **`√3 · L(f ⊗ χ_{-3}, 1) < 2Ω⁻(89b1)`.** -/
theorem hlt89 (ℓ : ℝ) (hℓ : ModularForm.L two_pos (twistChiD 89 fundD0 cusp89) 1 = ℓ) :
    Real.sqrt ((-3 : ℤ).natAbs : ℝ) * ℓ < 2 * negOnePeriod (E89Q.baseChange ℝ) := by
  obtain ⟨ℓ', hℓ', hle⟩ := L_le_of_cert hasRootNumber_twist89
    (one_mem_strictPeriods_Gamma1_map _) coeff_twist89 abs_c89_le a89 100 c89_eq
    (xl := (22200539 / 100000000 : ℚ)) (xh := (111002731 / 500000000 : ℚ)) (ql := (800910989 / 1000000000 : ℚ))
    (qh := (100113881 / 125000000 : ℚ)) (rh := (447468169 / 500000000 : ℚ)) (u := (11261 / 2500 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num [expLo, expTaylor, expErr]) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num) (by norm_num)
  have e : ℓ = ℓ' := by exact_mod_cast hℓ.symm.trans hℓ'
  subst e
  refine lt_two_mul_of_le (sq := (17321 / 10000 : ℚ)) (Real.sqrt_nonneg _) ?_ hle negOnePeriod_E89Q_ge
    (by decide +kernel) (by decide +kernel)
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- Gross's formula at `D₀ = -3` with `c = 2²/10` as a real number. -/
theorem gross89_D0 :
    (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp89 1 *
        ModularForm.L two_pos (twistChiD 89 fundD0 cusp89) 1 =
      2 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp89 (CuspForm.toModularFormₗ cusp89) *
        ((2 / 5 : ℝ) : ℂ) := by
  rw [show ((2 / 5 : ℝ) : ℂ) = (((((2 : ℚ) ^ 2 / 10 : ℚ)) : ℚ) : ℂ) by push_cast; norm_num]
  exact TauTrack.GrossPrime.Q89.gross_formula_89_neg_three

/-- **`√3 · L(f ⊗ χ_{-3}, 1) = Ω⁻` and `8π² ⟨f, f⟩ = (4q/c) Ω Ω⁻`.** -/
theorem petersson89_and :
    (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 89 fundD0 bridge89.f) 1 =
        (negOnePeriod (E89Q.baseChange ℝ) : ℂ) ∧
      8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF bridge89.f (CuspForm.toModularFormₗ bridge89.f) =
        ((4 * (1 / 2) / (2 / 5) * E89Q.minimalRealPeriod * negOnePeriod (E89Q.baseChange ℝ) : ℝ) : ℂ) := by
  obtain ⟨-, hpre, hpim⟩ := TauTrack.GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos
    (ne_zero_of_heckeSeq TauTrack.GrossPrime.Q89.isWeightTwoHeckeSeq89)
  exact petersson_of_lt bridge89 Δ_E89Q_neg fundD0 (by norm_num) (by norm_num) (q := 1 / 2)
    (c := 2 / 5) (by norm_num) (by norm_num) L_cusp89_one gross89_D0 hpre hpim hlt89

/-- **`√3 · L(f ⊗ χ_{-3}, 1) = Ω⁻(89b1)`**, with no hypothesis. -/
theorem sqrt_mul_L_twist89_D0 :
    (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 89 fundD0 cusp89) 1 =
      (negOnePeriod (E89Q.baseChange ℝ) : ℂ) :=
  petersson89_and.1

/-- **The Petersson identity at `89b1`**, with no hypothesis:
`8π² ⟨f, f⟩ = 5 · Ω(89b1) · Ω⁻(89b1)`. -/
theorem petersson89 :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp89 (CuspForm.toModularFormₗ cusp89) =
      ((5 * E89Q.minimalRealPeriod * negOnePeriod (E89Q.baseChange ℝ) : ℝ) : ℂ) := by
  rw [show cusp89 = bridge89.f from rfl, petersson89_and.2]
  congr 1
  norm_num

end TauTrack.Corners.ShaAmplitude.Level89
