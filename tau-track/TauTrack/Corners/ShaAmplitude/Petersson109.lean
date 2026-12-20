/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Certify
public import TauTrack.GrossPrime.Q109GrossPrimeD
public import TauTrack.Level109.Bridge109

/-!
# The Petersson identity at `109a1`, unconditionally

The lattice argument of `Lattice17`, in the form `Certify.petersson_of_lt`, at `E = 109a1`
(`Δ < 0`) and `D₀ = -11`:

* Gross's formula at `D₀` (`gross_formula_109_m11`, a kernel check) reads
  `√11 · L(f, 1) · L(f ⊗ χ_{-11}, 1) = 2π² ⟨f, f⟩ · -2²/4`;
* `L(f, 1) = 1 · Ω(E)` (`L_cusp109_one`);
* `√11 · L(f ⊗ χ_{-11}, 1) < 2Ω⁻(E)` (`hlt109`): the series of `f ⊗ χ_{-11}` at
  `x = 2π/√13189`, 348 terms with signs, against `Ω⁻(E)` from below by 44 pieces of
  `Ψ₂Sq = 4x³ + 3x² − 32x + 28` (the twist by `−1`) and a cubic tail.

Hence `√11 · L(f ⊗ χ_{-11}, 1) = Ω⁻(E)` and (`petersson109`)

  **`8π² ⟨f, f⟩ = 4 · Ω(E) · Ω⁻(E)`**, `deg φ = 4`.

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

namespace TauTrack.Corners.ShaAmplitude.Level109

open TauTrack.Level109

theorem Δ_E109Q_neg : E109Q.Δ < 0 := by
  rw [Δ_E109Q]
  norm_num

/-- **`L(f, 1) = Ω`.** -/
theorem L_cusp109_one : ModularForm.L two_pos cusp109 1 = ((1 * E109Q.minimalRealPeriod : ℝ) : ℂ) := by
  have hord : addOrderOf fricke109.T₀ = 1 := by rw [fricke109_T₀, addOrderOf_zero]
  have h := fricke109.L_one_eq_minimalRealPeriod_div_of_lt isGlobalMinimal_E109Q Δ_E109Q_neg L109_re_pos
    hord (r := 2) (fun k hk _ ↦ by omega)
    (by
      have h1 : (ModularForm.L two_pos bridge109.f 1).re < 2 * E109Q.minimalRealPeriod :=
        L109_re_lt_two_minimalRealPeriod
      push_cast
      linarith)
  rw [show ModularForm.L two_pos cusp109 1 = ModularForm.L two_pos bridge109.f 1 from rfl, h]
  congr 1
  push_cast
  ring

/-- `f` has root number `+1` (`FrickeEigen f (−1)`). -/
theorem hasRootNumber_f109 : HasRootNumber cusp109 109 1 :=
  hasRootNumber_one_iff.2 fun z ↦ (frickeEigen_cusp109 z).trans (by push_cast; ring)

/-- The discriminant `D₀ = -11`. -/
theorem fundD0 : Int.IsFundamentalDiscr (-11 : ℤ) := TauTrack.GrossPrime.Q109.fund_m11

/-- `χ_{-11}(n)` by Euler's criterion. -/
theorem chiZ_D0 (n : ℕ) : chiZ fundD0 n = eulerChi 11 n := by
  have h := chiD_natCast_of_neg_prime (q := 11) (by norm_num) (by norm_num) (D := -(11 : ℤ))
    (by norm_num) fundD0 n
  rw [chiD, fundamentalDiscriminantCharCast_apply] at h
  exact_mod_cast h

theorem chiD_D0_natCast (n : ℕ) : chiD fundD0 ((n : ℕ) : ZMod (-11 : ℤ).natAbs) = (eulerChi 11 n : ℂ) :=
  chiD_natCast_of_neg_prime (q := 11) (by norm_num) (by norm_num) (D := -(11 : ℤ)) (by norm_num) fundD0 n

/-- `f ⊗ χ_{-11}` has root number `χ_{-11}(−109) = +1`. -/
theorem hasRootNumber_twist109 :
    HasRootNumber (twistChiD 109 fundD0 cusp109) (109 * (-11 : ℤ).natAbs ^ 2) 1 := by
  have h := twistChiD_hasRootNumber fundD0 hasRootNumber_f109
    (by norm_num : Nat.Coprime 109 (-11 : ℤ).natAbs)
  have hm : (-((109 : ℕ) : ZMod (-11 : ℤ).natAbs)) = ((1 : ℕ) : ZMod (-11 : ℤ).natAbs) := by
    decide
  have hc : chiD fundD0 (((1 : ℕ) : ZMod (-11 : ℤ).natAbs)) = 1 := by
    rw [chiD_D0_natCast, show eulerChi 11 1 = 1 by decide, Int.cast_one]
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hc
  rw [hm, hc] at h
  simpa using h

/-- The coefficients `χ_{-11}(m) aₘ(E)` of `f ⊗ χ_{-11}`. -/
noncomputable def c109 (m : ℕ) : ℝ := ((chiZ fundD0 m * E109Q.LFunction m : ℤ) : ℝ)

theorem coeff_twist109 (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (twistChiD 109 fundD0 cusp109)).coeff m = (c109 m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, ← modularity_E109Q, c109, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

theorem abs_c109_le (m : ℕ) : |c109 m| ≤ 1 * (m : ℝ) ^ 2 := by
  rw [c109, Int.cast_mul, abs_mul]
  have h1 := abs_chiZ_le fundD0 m
  have h2 := TauTrack.TwistFamily.abs_LFunction_le_sq E109Q m
  calc _ ≤ 1 * (1 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The table `χ_{-11}(m) aₘ` from the corpus table of `f`. -/
def a109 (m : ℕ) : ℤ := eulerChi 11 m * an109.getD m 0

theorem c109_eq (m : ℕ) (hm : m ≤ 348) : c109 m = a109 m := by
  have ha : E109Q.LFunction m = an109.getD m 0 := by
    have h := (modularity_E109Q m).trans (qExpansion_cusp109_coeff_eq m (by omega))
    exact_mod_cast h
  rw [c109, chiZ_D0, ha]
  rfl

/-- The pieces `(bᵢ, sᵢ)` for `Ω⁻` from below. -/
def pieces109 : List (ℚ × ℚ) := [
  (-7109199/2000000, 271/10000),
  (-1777297/500000, 357/10000),
  (-3554583/1000000, 243/5000),
  (-35545609/10000000, 673/10000),
  (-2221573/625000, 471/5000),
  (-35544287/10000000, 331/2500),
  (-8885631/2500000, 1867/10000),
  (-17769499/5000000, 2637/10000),
  (-7106389/2000000, 1863/5000),
  (-443973/125000, 1053/2000),
  (-35489631/10000000, 7441/10000),
  (-8858303/2500000, 10511/10000),
  (-17660187/5000000, 14831/10000),
  (-17547349/5000000, 5221/2500),
  (-17321673/5000000, 366/125),
  (-33740643/10000000, 2543/625),
  (-7983809/2500000, 11101/2000),
  (-14162211/5000000, 72727/10000),
  (-10551397/5000000, 10809/1250),
  (-3329769/5000000, 90241/10000),
  (56209/1000000, 4416/625),
  (521613/1250000, 12811/2500),
  (3891859/5000000, 39379/10000),
  (76713/80000, 26081/10000),
  (2848633/2500000, 1899/1000),
  (3074309/2500000, 1453/1250),
  (3187147/2500000, 79/100),
  (13199939/10000000, 607/1000),
  (1365129/1000000, 4327/10000),
  (7051321/5000000, 1439/5000),
  (7276997/5000000, 1681/5000),
  (7502673/5000000, 2511/5000),
  (318161/200000, 1777/2000),
  (16810753/10000000, 12987/10000),
  (116351/62500, 10761/5000),
  (319087/156250, 30379/10000),
  (889079/400000, 39521/10000),
  (2583779/1000000, 14651/2500),
  (7362151/2500000, 78699/10000),
  (4583779/1250000, 60877/5000),
  (2194593/500000, 42099/2500),
  (3194593/625000, 218397/10000),
  (8194593/1250000, 163869/5000),
  (8, 224277/5000)]

/-- **`Ω⁻(109a1)` from below.** -/
theorem negOnePeriod_E109Q_ge :
    ((2 * piecesSum (-710921 / 200000 : ℚ) pieces109 + 4 / (28723 / 5000 : ℚ) : ℚ) : ℝ) ≤
      negOnePeriod (E109Q.baseChange ℝ) :=
  negOnePeriod_ge_of_cert E109Q (β := 3) (γ := -32) (δ := 28)
    (by norm_num [WeierstrassCurve.b₂]) (by norm_num [WeierstrassCurve.b₄])
    (by norm_num [WeierstrassCurve.b₆]) _ _ (-2501 / 10000 : ℚ) (4 : ℚ) _ (by decide +kernel) (by decide +kernel)

/-- **`√11 · L(f ⊗ χ_{-11}, 1) < 2Ω⁻(109a1)`.** -/
theorem hlt109 (ℓ : ℝ) (hℓ : ModularForm.L two_pos (twistChiD 109 fundD0 cusp109) 1 = ℓ) :
    Real.sqrt ((-11 : ℤ).natAbs : ℝ) * ℓ < 2 * negOnePeriod (E109Q.baseChange ℝ) := by
  obtain ⟨ℓ', hℓ', hle⟩ := L_le_of_cert hasRootNumber_twist109
    (one_mem_strictPeriods_Gamma1_map _) coeff_twist109 abs_c109_le a109 348 c109_eq
    (xl := (27355449 / 500000000 : ℚ)) (xh := (13677729 / 250000000 : ℚ)) (ql := (946758801 / 1000000000 : ℚ))
    (qh := (946758819 / 1000000000 : ℚ)) (rh := (973015323 / 1000000000 : ℚ)) (u := (182779 / 10000 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num [expLo, expTaylor, expErr]) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num) (by norm_num)
  have e : ℓ = ℓ' := by exact_mod_cast hℓ.symm.trans hℓ'
  subst e
  refine lt_two_mul_of_le (sq := (33167 / 10000 : ℚ)) (Real.sqrt_nonneg _) ?_ hle negOnePeriod_E109Q_ge
    (by decide +kernel) (by decide +kernel)
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- Gross's formula at `D₀ = -11` with `c = -2²/4` as a real number. -/
theorem gross109_D0 :
    (Real.sqrt ((-11 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp109 1 *
        ModularForm.L two_pos (twistChiD 109 fundD0 cusp109) 1 =
      2 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp109 (CuspForm.toModularFormₗ cusp109) *
        ((1 : ℝ) : ℂ) := by
  rw [show ((1 : ℝ) : ℂ) = (((((-2 : ℚ) ^ 2 / 4 : ℚ)) : ℚ) : ℂ) by push_cast; norm_num]
  exact TauTrack.GrossPrime.Q109.gross_formula_109_m11

/-- **`√11 · L(f ⊗ χ_{-11}, 1) = Ω⁻` and `8π² ⟨f, f⟩ = (4q/c) Ω Ω⁻`.** -/
theorem petersson109_and :
    (Real.sqrt ((-11 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 109 fundD0 bridge109.f) 1 =
        (negOnePeriod (E109Q.baseChange ℝ) : ℂ) ∧
      8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF bridge109.f (CuspForm.toModularFormₗ bridge109.f) =
        ((4 * (1) / (1) * E109Q.minimalRealPeriod * negOnePeriod (E109Q.baseChange ℝ) : ℝ) : ℂ) := by
  obtain ⟨-, hpre, hpim⟩ := TauTrack.GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos
    (ne_zero_of_heckeSeq TauTrack.GrossPrime.Q109.isWeightTwoHeckeSeq109)
  exact petersson_of_lt bridge109 Δ_E109Q_neg fundD0 (by norm_num) (by norm_num) (q := 1)
    (c := 1) (by norm_num) (by norm_num) L_cusp109_one gross109_D0 hpre hpim hlt109

/-- **`√11 · L(f ⊗ χ_{-11}, 1) = Ω⁻(109a1)`**, with no hypothesis. -/
theorem sqrt_mul_L_twist109_D0 :
    (Real.sqrt ((-11 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 109 fundD0 cusp109) 1 =
      (negOnePeriod (E109Q.baseChange ℝ) : ℂ) :=
  petersson109_and.1

/-- **The Petersson identity at `109a1`**, with no hypothesis:
`8π² ⟨f, f⟩ = 4 · Ω(109a1) · Ω⁻(109a1)`. -/
theorem petersson109 :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp109 (CuspForm.toModularFormₗ cusp109) =
      ((4 * E109Q.minimalRealPeriod * negOnePeriod (E109Q.baseChange ℝ) : ℝ) : ℂ) := by
  rw [show cusp109 = bridge109.f from rfl, petersson109_and.2]
  congr 1
  norm_num

end TauTrack.Corners.ShaAmplitude.Level109
