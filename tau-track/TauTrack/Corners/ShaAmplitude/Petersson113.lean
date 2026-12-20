/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Certify
public import TauTrack.GrossPrime.Q113GrossSmall
public import TauTrack.Level113.Bridge113

/-!
# The Petersson identity at `113a1`, unconditionally

The lattice argument of `Lattice17`, in the form `Certify.petersson_of_lt`, at `E = 113a1`
(`Δ < 0`) and `D₀ = -3`:

* Gross's formula at `D₀` (`gross_formula_113_neg_three`, a kernel check) reads
  `√3 · L(f, 1) · L(f ⊗ χ_{-3}, 1) = 2π² ⟨f, f⟩ · 2²/12`;
* `L(f, 1) = 1 / 2 · Ω(E)` (`L_cusp113_one`);
* `√3 · L(f ⊗ χ_{-3}, 1) < 2Ω⁻(E)` (`hlt113`): the series of `f ⊗ χ_{-3}` at
  `x = 2π/√1017`, 110 terms with signs, against `Ω⁻(E)` from below by 26 pieces of
  `Ψ₂Sq = 4x³ + 7x² + 16x + 28` (the twist by `−1`) and a cubic tail.

Hence `√3 · L(f ⊗ χ_{-3}, 1) = Ω⁻(E)` and (`petersson113`)

  **`8π² ⟨f, f⟩ = 6 · Ω(E) · Ω⁻(E)`**, `deg φ = 6`.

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

namespace TauTrack.Corners.ShaAmplitude.Level113

open TauTrack.Level113

theorem Δ_E113Q_neg : E113Q.Δ < 0 := by
  change (curve113.map (algebraMap ℤ ℚ)).Δ < 0
  rw [map_Δ, Δ_curve113]
  norm_num

/-- `T₀` has order `2`. -/
theorem addOrderOf_T₀113 : addOrderOf fricke113.T₀ = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine addOrderOf_eq_prime ?_ fricke113_T₀_ne_zero
  show 2 • (Affine.Point.some (7 / 4 : ℚ) (-7 / 8) nonsingular_T0_113 : E113Q.toAffine.Point) = 0
  rw [two_nsmul, Affine.Point.add_self_of_Y_eq]
  change (-7 / 8 : ℚ) = -(-7 / 8) - E113Q.a₁ * (7 / 4) - E113Q.a₃
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₃]
  norm_num

/-- **`L(f, 1) = Ω/2`.** -/
theorem L_cusp113_one : ModularForm.L two_pos cusp113 1 = ((1 / 2 * E113Q.minimalRealPeriod : ℝ) : ℂ) := by
  have h := fricke113.L_one_eq_minimalRealPeriod_div_of_lt isGlobalMinimal_E113Q Δ_E113Q_neg L113_re_pos
    (m := 2) (r := 3) addOrderOf_T₀113
    (fun k hk hcop ↦ by
      have hne2 : k ≠ 2 := by rintro rfl; rw [Nat.coprime_self] at hcop; omega
      omega)
    (by
      have h1 : (ModularForm.L two_pos bridge113.f 1).re < E113Q.minimalRealPeriod :=
        L113_re_lt_minimalRealPeriod
      push_cast
      linarith [E113Q.minimalRealPeriod_pos])
  rw [show ModularForm.L two_pos cusp113 1 = ModularForm.L two_pos bridge113.f 1 from rfl, h]
  congr 1
  push_cast
  ring

/-- `f` has root number `+1` (`FrickeEigen f (−1)`). -/
theorem hasRootNumber_f113 : HasRootNumber cusp113 113 1 :=
  hasRootNumber_one_iff.2 fun z ↦ (frickeEigen_cusp113 z).trans (by push_cast; ring)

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

/-- `f ⊗ χ_{-3}` has root number `χ_{-3}(−113) = +1`. -/
theorem hasRootNumber_twist113 :
    HasRootNumber (twistChiD 113 fundD0 cusp113) (113 * (-3 : ℤ).natAbs ^ 2) 1 := by
  have h := twistChiD_hasRootNumber fundD0 hasRootNumber_f113
    (by norm_num : Nat.Coprime 113 (-3 : ℤ).natAbs)
  have hm : (-((113 : ℕ) : ZMod (-3 : ℤ).natAbs)) = ((1 : ℕ) : ZMod (-3 : ℤ).natAbs) := by
    decide
  have hc : chiD fundD0 (((1 : ℕ) : ZMod (-3 : ℤ).natAbs)) = 1 := by
    rw [chiD_D0_natCast, show eulerChi 3 1 = 1 by decide, Int.cast_one]
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hc
  rw [hm, hc] at h
  simpa using h

/-- The coefficients `χ_{-3}(m) aₘ(E)` of `f ⊗ χ_{-3}`. -/
noncomputable def c113 (m : ℕ) : ℝ := ((chiZ fundD0 m * E113Q.LFunction m : ℤ) : ℝ)

theorem coeff_twist113 (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 (twistChiD 113 fundD0 cusp113)).coeff m = (c113 m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, ← modularity_E113Q, c113, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

theorem abs_c113_le (m : ℕ) : |c113 m| ≤ 1 * (m : ℝ) ^ 2 := by
  rw [c113, Int.cast_mul, abs_mul]
  have h1 := abs_chiZ_le fundD0 m
  have h2 := TauTrack.TwistFamily.abs_LFunction_le_sq E113Q m
  calc _ ≤ 1 * (1 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The table `χ_{-3}(m) aₘ` from the corpus table of `f`. -/
def a113 (m : ℕ) : ℤ := eulerChi 3 m * an113.getD m 0

theorem c113_eq (m : ℕ) (hm : m ≤ 110) : c113 m = a113 m := by
  have ha : E113Q.LFunction m = an113.getD m 0 := by
    have h := (modularity_E113Q m).trans (qExpansion_cusp113_coeff_eq m (by omega))
    exact_mod_cast h
  rw [c113, chiZ_D0, ha]
  rfl

/-- The pieces `(bᵢ, sᵢ)` for `Ω⁻` from below. -/
def pieces113 : List (ℚ × ℚ) := [
  (-8749987/5000000, 43/5000),
  (-8749979/5000000, 109/10000),
  (-8749963/5000000, 29/2000),
  (-17499861/10000000, 199/10000),
  (-4374933/2500000, 69/2500),
  (-699979/400000, 193/5000),
  (-218737/125000, 543/10000),
  (-1749793/1000000, 153/2000),
  (-1749587/1000000, 1081/10000),
  (-69967/40000, 1527/10000),
  (-1748351/1000000, 1079/5000),
  (-17467031/10000000, 61/200),
  (-2179259/1250000, 431/1000),
  (-8684077/5000000, 1217/2000),
  (-8618159/5000000, 8579/10000),
  (-8486323/5000000, 6029/5000),
  (-8222651/5000000, 8423/5000),
  (-3078123/2000000, 11627/5000),
  (-332031/250000, 31369/10000),
  (-9062491/10000000, 40691/10000),
  (-19531/312500, 51987/10000),
  (3906253/5000000, 68323/10000),
  (3250001/2000000, 94683/10000),
  (1542969/625000, 65259/5000),
  (16562501/5000000, 87063/5000),
  (5, 139911/5000)]

/-- **`Ω⁻(113a1)` from below.** -/
theorem negOnePeriod_E113Q_ge :
    ((2 * piecesSum (-1749999 / 1000000 : ℚ) pieces113 + 4 / (24097 / 5000 : ℚ) : ℚ) : ℝ) ≤
      negOnePeriod (E113Q.baseChange ℝ) :=
  negOnePeriod_ge_of_cert E113Q (β := 7) (γ := 16) (δ := 28)
    (by norm_num [WeierstrassCurve.b₂]) (by norm_num [WeierstrassCurve.b₄])
    (by norm_num [WeierstrassCurve.b₆]) _ _ (-1613 / 2000 : ℚ) (4 : ℚ) _ (by decide +kernel) (by decide +kernel)

/-- **`√3 · L(f ⊗ χ_{-3}, 1) < 2Ω⁻(113a1)`.** -/
theorem hlt113 (ℓ : ℝ) (hℓ : ModularForm.L two_pos (twistChiD 113 fundD0 cusp113) 1 = ℓ) :
    Real.sqrt ((-3 : ℤ).natAbs : ℝ) * ℓ < 2 * negOnePeriod (E113Q.baseChange ℝ) := by
  obtain ⟨ℓ', hℓ', hle⟩ := L_le_of_cert hasRootNumber_twist113
    (one_mem_strictPeriods_Gamma1_map _) coeff_twist113 abs_c113_le a113 110 c113_eq
    (xl := (49256019 / 250000000 : ℚ)) (xh := (9851207 / 50000000 : ℚ)) (ql := (821170809 / 1000000000 : ℚ))
    (qh := (821170863 / 1000000000 : ℚ)) (rh := (56636549 / 62500000 : ℚ)) (u := (12689 / 2500 : ℚ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num [expLo, expTaylor, expErr]) (by norm_num)
    (by norm_num [expHi, expTaylor, expErr]) (by norm_num) (by norm_num)
  have e : ℓ = ℓ' := by exact_mod_cast hℓ.symm.trans hℓ'
  subst e
  refine lt_two_mul_of_le (sq := (17321 / 10000 : ℚ)) (Real.sqrt_nonneg _) ?_ hle negOnePeriod_E113Q_ge
    (by decide +kernel) (by decide +kernel)
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- Gross's formula at `D₀ = -3` with `c = 2²/12` as a real number. -/
theorem gross113_D0 :
    (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp113 1 *
        ModularForm.L two_pos (twistChiD 113 fundD0 cusp113) 1 =
      2 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp113 (CuspForm.toModularFormₗ cusp113) *
        ((1 / 3 : ℝ) : ℂ) := by
  rw [show ((1 / 3 : ℝ) : ℂ) = (((((2 : ℚ) ^ 2 / 12 : ℚ)) : ℚ) : ℂ) by push_cast; norm_num]
  exact TauTrack.GrossPrime.Q113.gross_formula_113_neg_three

/-- **`√3 · L(f ⊗ χ_{-3}, 1) = Ω⁻` and `8π² ⟨f, f⟩ = (4q/c) Ω Ω⁻`.** -/
theorem petersson113_and :
    (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 113 fundD0 bridge113.f) 1 =
        (negOnePeriod (E113Q.baseChange ℝ) : ℂ) ∧
      8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF bridge113.f (CuspForm.toModularFormₗ bridge113.f) =
        ((4 * (1 / 2) / (1 / 3) * E113Q.minimalRealPeriod * negOnePeriod (E113Q.baseChange ℝ) : ℝ) : ℂ) := by
  obtain ⟨-, hpre, hpim⟩ := TauTrack.GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos
    (ne_zero_of_heckeSeq TauTrack.GrossPrime.Q113.isWeightTwoHeckeSeq113)
  exact petersson_of_lt bridge113 Δ_E113Q_neg fundD0 (by norm_num) (by norm_num) (q := 1 / 2)
    (c := 1 / 3) (by norm_num) (by norm_num) L_cusp113_one gross113_D0 hpre hpim hlt113

/-- **`√3 · L(f ⊗ χ_{-3}, 1) = Ω⁻(113a1)`**, with no hypothesis. -/
theorem sqrt_mul_L_twist113_D0 :
    (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD 113 fundD0 cusp113) 1 =
      (negOnePeriod (E113Q.baseChange ℝ) : ℂ) :=
  petersson113_and.1

/-- **The Petersson identity at `113a1`**, with no hypothesis:
`8π² ⟨f, f⟩ = 6 · Ω(113a1) · Ω⁻(113a1)`. -/
theorem petersson113 :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp113 (CuspForm.toModularFormₗ cusp113) =
      ((6 * E113Q.minimalRealPeriod * negOnePeriod (E113Q.baseChange ℝ) : ℝ) : ℂ) := by
  rw [show cusp113 = bridge113.f from rfl, petersson113_and.2]
  congr 1
  norm_num

end TauTrack.Corners.ShaAmplitude.Level113
