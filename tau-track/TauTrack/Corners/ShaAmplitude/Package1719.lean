/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Petersson1719
public import TauTrack.Corners.ShaAmplitude.Gross17m643
public import TauTrack.Corners.ShaAmplitude.Corner
public import TauTrack.Corners.ShaAmplitude.Minimal
public import TauTrack.GrossPrime.Q17GrossPrimeD
public import TauTrack.GrossPrime.Q19GrossPrimeD
public import TauTrack.GrossPrime.Q19Gross
import all Mathlib.Data.Fintype.Card
import all TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
import all TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel
import all TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.RingTheory.FormalGroup.Height.Basic
import all TauTrack.BSDBridge.Statements
import all TauTrack.BSDLadder.Curve17a1
import all TauTrack.BSDLadder.Curve19a1
import all TauTrack.Corners.ShaAmplitude.Corner
import all TauTrack.Corners.ShaAmplitude.EveryD11
import all TauTrack.Corners.ShaAmplitude.Package
import all TauTrack.Corners.ShaAmplitude.TwistPeriod
import all TauTrack.Corners.Twists.RankZero
import all TauTrack.GrossPrime.Formula
import all TauTrack.GrossZagier.RankinSelbergOne
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Manin.LevelN
import all TauTrack.RankinSelberg.EisensteinBound
import all TauTrack.S54.Gauss32
import all TauTrack.S62.WeilFrobenius
import all TauTrack.S73.LevelTwoNewform
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.Siegel.Petersson
import all TauTrack.Siegel.SiegelPhiN
import all TauTrack.Szpiro.SelmerDual11
import all TauTrack.TernarySplit.Q17Eigen
import all TauTrack.TernarySplit.Q17Spec
import all TauTrack.TernarySplit.Q19Eigen
import all TauTrack.TernarySplit.Q19Spec
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import all TauCeti.NumberTheory.BinaryQuadraticForm.Basic

/-!
# The squared-amplitude identity at levels 17 and 19

For `E = 17a1` (`#E(ℚ)_tors = 4`, `L(E, 1)/Ω = 1/4`) and `E = 19a1` (`#E(ℚ)_tors = 3`,
`L(E, 1)/Ω = 1/3`), and every odd negative fundamental discriminant `D` with `χ_D(N) = −1`, the
five inputs of `GrossTwistInputs` are proved, Gross's Proposition 6.4 for the Gross point `c_D`
(`GrossPrime.GrossProp64`) being the only hypothesis:

1. Gross's formula: `GrossPrime.Q17.gross_formula_17`, `Q19.gross_formula_19`, `P = ⟨ψ, ψ⟩ = 4`,
   resp. `3`, amplitude `t_D = Σ ψ_i e_i(D)` (`amp17`, `amp19`);
2. the Petersson identity `8π² ⟨f, f⟩ = Ω Ω⁻` (`Petersson1719`, no hypothesis);
3. `⟨ψ, ψ⟩ = deg φ · #tors`: `4 = 1 · 4`, `3 = 1 · 3`;
4. `L(E, 1) = Ω/4`, `Ω/3` (`GenusOneBSD.CentralValuePeriod`);
5. the period relation for the twist model, which is globally minimal (`isGlobalMinimal_twist17`).

So `κ_E = λ(D) = 1/2` and (`birchSwinnertonDyer_twist17_iff`, `birchSwinnertonDyer_twist19_iff`)

  **BSD for `E^D` with `Ш` finite ⟺ `rank E^D(ℚ) = 0`, `Ш` finite and
  `#Ш · ∏ c_p / #tors² = t_D² / 4`.**

The twisted `L`-series (`LFunction_twist17`, `LFunction_twist19`) and the analytic side are proved
as at level 11 (`TwistOdd`).

At the listed discriminants Gross's Proposition 6.4 is a kernel check (`GrossPrime.Q17`,
`GrossPrime.Q19`, `Gross17m643`), so the statements there have no hypothesis:

| level | `D` | `e(D)` | `t_D` | `#Ш · ∏ c_p / #tors²` |
|-------|-----|--------|-------|------------------------|
| 17 | `−3, −7, −11, −23, −31, −71, −79, −107, −131` | | `±2` | `1` |
| 17 | `−643` | `(18, 0)` | `18` | `81` |
| 19 | `−7, −11, −43, −47, −131` | | `±2` | `1` |

PARI agrees at every row (`#Ш = 1`, `∏ c_p = 4`, `#tors = 2` at 17; `#Ш = ∏ c_p = #tors = 1` at
19; `#Ш = 81` at `17a1 ⊗ χ₋₆₄₃`). At `19` and `D = −23`, `−83` the amplitude is `0` and PARI's
analytic rank is `2`.

**The corner at 17** (`birchSwinnertonDyer_corner17_iff`): if the embeddings of `O_D` all land in
the class `O₀` of weight `w₀ = 3` (the order with unit group of order `6`), Eichler's relation and
`corner_amplitude` give `t_D · u = 6 h(D)`, so the quotient is `(3 h(D)/u)²`. At `D = −643`,
`e(−643) = (18, 0)`, `h(−643) = 3` (`primitiveReducedForms_643`) and `u = 1`:

  **`#Ш(17a1 ⊗ χ₋₆₄₃) · ∏ c_p / #tors² = (3 · 3)² = 81`** ⟺ BSD (`birchSwinnertonDyer_m643_iff`).

Classical links (recalled): B. Gross (1987), Prop. 6.4 and Prop. 11.2; D. Zagier (1985);
M. Eichler (1955); J.-F. Mestre (1986). No novelty is claimed.
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.Multiquadratic TauCeti.WorkedExamples
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD peterssonInnerCosetsMF)
open TauTrack.GrossPrime (GrossProp64)
open TauTrack.Corners.Twists (AnalyticRankZeroTwist)
open TauTrack.RankTwoTwist.Rule (frobeniusTrace_map_eq_card)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude

/-! ### Level 17 -/

namespace Level17

open TauTrack.BSDLadder.Level17
open TauTrack.TernarySplit.Q17 (psi17_0 w17 latAll17)
open TauTrack.GrossPrime.Q17 (emb17)
open TauTrack.GrossZagier.GrossDefiniteFormula (isFundamentalDiscr_neg_three)

/-- **Gross's amplitude at level 17**: `t_D = Σ_i ψ_i e_i(D)`. -/
noncomputable def amp17 (D : ℤ) : ℤ := ∑ i, psi17_0 i * (emb17 D i : ℤ)

theorem amp17_of_emb {D : ℤ} {a b : ℕ} (h : emb17 D = ![a, b]) : amp17 D = a - b := by
  simp [amp17, h, Fin.sum_univ_two, psi17_0]
  ring

theorem Δ_curve17a1_eq : curve17a1.Δ = -((17 ^ 4 : ℕ) : ℤ) := by
  rw [Δ_curve17a1]; norm_num

/-- `p⁶ ∤ Δ(17a1) = −17⁴`. -/
theorem not_pow_six_dvd_Δ_curve17a1 (p : ℤ) (hp : Prime p) : ¬ p ^ 6 ∣ curve17a1.Δ :=
  not_pow_six_dvd_of_eq_pow (N := 17) (by norm_num) (a := 4) (by norm_num)
    (Or.inr Δ_curve17a1_eq) p hp

theorem baseChange_twist17 (t n : ℤ) :
    (curve17a1.quadraticTwistOf t n).baseChange ℚ = E17Q.quadraticTwistOf (t : ℚ) (n : ℚ) := by
  rw [baseChange_quadraticTwistOf]
  rfl

/-- **Every odd squarefree twist model of `17a1` is globally minimal.** -/
theorem isGlobalMinimal_twist17 {t n : ℤ} [(E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hD : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ t ^ 2 - 4 * n) :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have : ((curve17a1.quadraticTwistOf t n).baseChange ℚ).IsElliptic := by
    rw [baseChange_twist17]; infer_instance
  have h := isGlobalMinimal_quadraticTwistOf curve17a1 hD not_pow_six_dvd_Δ_curve17a1
  convert h using 1
  rw [one_smul, baseChange_twist17]

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem frobeniusTrace_two_twist17_zero :
    ((curve17a1.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (curve17a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

theorem frobeniusTrace_two_twist17_one :
    ((curve17a1.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(curve17a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- `17 ∤ D` when `χ_D(17) = −1`. -/
theorem not_dvd_of_chiD_17 {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hχ : chiD hD (17 : ZMod D.natAbs) = -1) : ¬ ((17 : ℕ) : ℤ) ∣ D := by
  intro h
  have h0 := chiZ_eq_zero hD (p := 17) (by norm_num) h
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hχ
  have e : ((17 : ℕ) : ZMod D.natAbs) = 17 := by norm_num
  simp only [chiZ, e] at h0
  rw [h0] at hχ
  norm_num at hχ

/-- **`aₙ(E^D) = χ_D(n) aₙ(17a1)` for every odd fundamental `D` prime to `17`.** -/
theorem LFunction_twist17 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (h17 : ¬ ((17 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((curve17a1.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (curve17a1.baseChange ℚ).LFunction m :=
  LFunction_twist_odd curve17a1 hD (not_sq_dvd_of_isFundamentalDiscr hD hodd) (N := 17)
    (by norm_num) h17 htn (fun _ hp h ↦ not_dvd_Δ_curve17a1 hp h)
    (by rw [Δ_curve17a1]; norm_num) (by rw [Δ_curve17a1]; norm_num)
    (frobeniusTrace_two_twist curve17a1 hD htn (Level11.odd_t_of_mod_four htn hodd)
      frobeniusTrace_two_twist17_zero frobeniusTrace_two_twist17_one) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(f₁₇)`**: the coefficients of `f₁₇ ⊗ χ_D`. -/
theorem hcoeff_twist17 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (h17 : ¬ ((17 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).LFunction m : ℂ) =
      chiD hD m * (UpperHalfPlane.qExpansion 1 cusp17).coeff m := by
  rw [← baseChange_twist17]
  exact hcoeff_twist_odd hD (fun k ↦ modularity17 k) (LFunction_twist17 hD hodd h17 htn) m

/-- **The package at `17a1`**: Gross's formula (`gross_formula_17`, given Prop. 6.4 for `c_D`),
the Petersson identity (`petersson17`), `deg φ = 1`, `#tors = 4`, `L(E, 1) = Ω/4`, and the period
relation for any minimalising `C`. -/
noncomputable def inputs17 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 17 latAll17 hD_fund (TauTrack.GrossPrime.grossPoint w17 (emb17 D)))
    {t n : ℚ} (htn : t ^ 2 - 4 * n = D) [(E17Q.quadraticTwistOf t n).IsElliptic]
    {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E17Q.quadraticTwistOf t n)) :
    GrossTwistInputs where
  r := Real.sqrt (D.natAbs : ℝ)
  Lf := ModularForm.L two_pos cusp17 1
  LD := ModularForm.L two_pos (twistChiD 17 hD_fund cusp17) 1
  pet := peterssonInnerCosetsMF cusp17 (CuspForm.toModularFormₗ cusp17)
  Ω := E17Q.minimalRealPeriod
  Ωm := negOnePeriod (E17Q.baseChange ℝ)
  ΩD := (E17Q.quadraticTwistOf t n).minimalRealPeriod
  t := amp17 D
  P := 4
  deg := 1
  tors := 4
  QE := 1 / 4
  u := |((C.u : ℚ) : ℝ)|
  r_pos := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne)
  Ω_ne := E17Q.minimalRealPeriod_pos.ne'
  QE_ne := by norm_num
  deg_ne := one_ne_zero
  tors_ne := by norm_num
  u_pos := abs_pos.mpr (by exact_mod_cast C.u.ne_zero)
  gross := by
    rw [TauTrack.GrossPrime.Q17.gross_formula_17 hD_neg hD_fund hχ hP, amp17]
    push_cast
    rfl
  petersson := by
    have h := petersson17
    push_cast at h ⊢
    exact h
  mestre := rfl
  bsd_E := by
    rw [GenusOneBSD.L_cusp17_one_eq_period_div_four]
    push_cast
    ring
  period := by
    have hDℚ : t ^ 2 - 4 * n < 0 := by rw [htn]; exact_mod_cast hD_neg
    have h2 := sqrt_mul_minimalRealPeriod_quadraticTwistOf E17Q hDℚ hC
    have harg : -((t : ℝ) ^ 2 - 4 * n) = (D.natAbs : ℝ) := by
      have : ((t : ℝ) ^ 2 - 4 * n) = (D : ℝ) := by exact_mod_cast htn
      rw [this, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hD_neg)]
    rwa [harg] at h2

/-- With the minimal model `C = 1`: `κ_E t_D² λ(D) = t_D²/4`. -/
theorem kappa_t_sq_lambda_inputs17 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 17 latAll17 hD_fund (TauTrack.GrossPrime.grossPoint w17 (emb17 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E17Q.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    let G := inputs17 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    G.kappa * G.t ^ 2 * G.lambda = (amp17 D : ℝ) ^ 2 / 4 := by
  simp only [inputs17, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

/-- **The rank-zero twist datum of `17a1 ⊗ χ_D`** for odd `D` with `t_D ≠ 0`. -/
noncomputable def analytic17 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 17 latAll17 hD_fund (TauTrack.GrossPrime.grossPoint w17 (emb17 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp17 D ≠ 0) : AnalyticRankZeroTwist where
  N := 17
  f := cusp17
  D := D
  hD := hD_fund
  hL := by
    have hC := isGlobalMinimal_twist17 (t := t) (n := n)
      (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
    set G := inputs17 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    have hval : G.kappa * G.t ^ 2 * G.lambda = (amp17 D : ℝ) ^ 2 / 4 :=
      kappa_t_sq_lambda_inputs17 hD_neg hD_fund hχ hP htn hC
    have h := G.L_twist_eq
    have e : (G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ) = (((amp17 D : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hval]
      push_cast
      ring
    rw [e] at h
    change ModularForm.L two_pos (twistChiD 17 hD_fund cusp17) 1 = _ at h
    rw [h]
    have hΩ : ((G.ΩD : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod_pos.ne'
    have hm' : ((amp17 D : ℝ) ^ 2 / 4 : ℝ) ≠ 0 := by
      have : (amp17 D : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    exact mul_ne_zero hΩ (by exact_mod_cast hm')
  E := E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)
  hcoeff := hcoeff_twist17 hD_fund hodd (not_dvd_of_chiD_17 hD_fund hχ) htn

/-- **Tate's side of `17a1 ⊗ χ_D`, for every odd `D`, given Gross's Proposition 6.4 for `c_D`.**
For every odd negative fundamental `D` with `χ_D(17) = −1` and `t_D ≠ 0`, and every `t, n ∈ ℤ`
with `t² − 4n = D`: BSD for `E^D` with `Ш` finite holds exactly when `rank E^D(ℚ) = 0`, `Ш` is
finite and `#Ш · ∏ c_p / #tors² = t_D²/4`.

The hypothesis `hP` is Gross's Proposition 6.4 (B. Gross, *Heights and the special values of
L-series*, 1987) for the Gross point `c_D`: the height form of `c_D` is the trace of
`Θ_K · V_N Θ_K`. It is a kernel check at each listed `D` (`GrossPrime.Q17`). -/
theorem birchSwinnertonDyer_twist17_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 17 latAll17 hD_fund (TauTrack.GrossPrime.grossPoint w17 (emb17 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp17 D ≠ 0) :
    (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (amp17 D : ℝ) ^ 2 / 4 := by
  have hC := isGlobalMinimal_twist17 (t := t) (n := n)
    (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
  set G := inputs17 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (amp17 D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs17 hD_neg hD_fund hχ hP htn hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic17 hD_neg hD_fund hodd hχ hP htn hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mpr hs

/-- **A listed discriminant at 17**: with Prop. 6.4 proved for `c_D` and `e(D) = (a, b)`, BSD for
`E^D` is the quotient `(a − b)²/4`. -/
theorem birchSwinnertonDyer_17_of_emb {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund ((17 : ℕ) : ZMod D.natAbs) = -1)
    (hP : GrossProp64 17 latAll17 hD_fund (TauTrack.GrossPrime.grossPoint w17 (emb17 D)))
    {a b : ℕ} (he : emb17 D = ![a, b]) (hab : a ≠ b) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    [(E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] :
    (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = ((a : ℝ) - b) ^ 2 / 4 := by
  have hamp := amp17_of_emb he
  have hm : amp17 D ≠ 0 := by rw [hamp]; omega
  have h := birchSwinnertonDyer_twist17_iff hD_neg hD_fund hodd (by simpa using hχ) hP htn hm
  rw [hamp] at h
  push_cast at h
  exact h

theorem isElliptic_twist17 {t n : ℤ} (h : t ^ 2 - 4 * n ≠ 0) :
    (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by exact_mod_cast h)

/-! #### The listed discriminants: `#Ш · ∏ c_p / #tors² = 1` -/

instance isElliptic_twist17_m3 : (E17Q.quadraticTwistOf 1 1).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ₋₃`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`e(−3) = (2, 0)`). -/
theorem birchSwinnertonDyer_17_m3_iff :
    (E17Q.quadraticTwistOf 1 1).BirchSwinnertonDyer ∧ Finite (E17Q.quadraticTwistOf 1 1).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 1).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 1).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 1) = 1 := by
  have := isElliptic_twist17 (t := 1) (n := 1) (by norm_num)
  have h := birchSwinnertonDyer_17_of_emb (D := -(3 : ℤ)) (by norm_num) isFundamentalDiscr_neg_three
    (by norm_num) (TauTrack.GrossPrime.chiD_neg_three_of_mod (M := 17) (by norm_num))
    TauTrack.GrossPrime.Q17.prop64_17_neg_three TauTrack.GrossPrime.Q17.emb17_neg_three
    (by norm_num) (t := 1) (n := 1) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist17_m7 : (E17Q.quadraticTwistOf 1 2).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ_{-7}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-7) = (0, 2)`). -/
theorem birchSwinnertonDyer_17_m7_iff :
    (E17Q.quadraticTwistOf 1 2).BirchSwinnertonDyer ∧ Finite (E17Q.quadraticTwistOf 1 2).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 2).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 2).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 2) = 1 := by
  have := isElliptic_twist17 (t := 1) (n := 2) (by norm_num)
  have h := birchSwinnertonDyer_17_of_emb (D := -7) (by norm_num) TauTrack.GrossPrime.Q17.fund_m7
    (by norm_num) TauTrack.GrossPrime.Q17.chi17_m7 TauTrack.GrossPrime.Q17.prop64_17_m7
    TauTrack.GrossPrime.Q17.emb17_m7 (by norm_num) (t := 1) (n := 2) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist17_m11 : (E17Q.quadraticTwistOf 1 3).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ_{-11}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-11) = (0, 2)`). -/
theorem birchSwinnertonDyer_17_m11_iff :
    (E17Q.quadraticTwistOf 1 3).BirchSwinnertonDyer ∧ Finite (E17Q.quadraticTwistOf 1 3).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 3).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 3).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 3) = 1 := by
  have := isElliptic_twist17 (t := 1) (n := 3) (by norm_num)
  have h := birchSwinnertonDyer_17_of_emb (D := -11) (by norm_num) TauTrack.GrossPrime.Q17.fund_m11
    (by norm_num) TauTrack.GrossPrime.Q17.chi17_m11 TauTrack.GrossPrime.Q17.prop64_17_m11
    TauTrack.GrossPrime.Q17.emb17_m11 (by norm_num) (t := 1) (n := 3) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist17_m23 : (E17Q.quadraticTwistOf 1 6).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ_{-23}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-23) = (6, 4)`). -/
theorem birchSwinnertonDyer_17_m23_iff :
    (E17Q.quadraticTwistOf 1 6).BirchSwinnertonDyer ∧ Finite (E17Q.quadraticTwistOf 1 6).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 6).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 6).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 6) = 1 := by
  have := isElliptic_twist17 (t := 1) (n := 6) (by norm_num)
  have h := birchSwinnertonDyer_17_of_emb (D := -23) (by norm_num) TauTrack.GrossPrime.Q17.fund_m23
    (by norm_num) TauTrack.GrossPrime.Q17.chi17_m23 TauTrack.GrossPrime.Q17.prop64_17_m23
    TauTrack.GrossPrime.Q17.emb17_m23 (by norm_num) (t := 1) (n := 6) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist17_m31 : (E17Q.quadraticTwistOf 1 8).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ_{-31}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-31) = (6, 4)`). -/
theorem birchSwinnertonDyer_17_m31_iff :
    (E17Q.quadraticTwistOf 1 8).BirchSwinnertonDyer ∧ Finite (E17Q.quadraticTwistOf 1 8).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 8).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 8).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 8) = 1 := by
  have := isElliptic_twist17 (t := 1) (n := 8) (by norm_num)
  have h := birchSwinnertonDyer_17_of_emb (D := -31) (by norm_num) TauTrack.GrossPrime.Q17.fund_m31
    (by norm_num) TauTrack.GrossPrime.Q17.chi17_m31 TauTrack.GrossPrime.Q17.prop64_17_m31
    TauTrack.GrossPrime.Q17.emb17_m31 (by norm_num) (t := 1) (n := 8) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist17_m71 : (E17Q.quadraticTwistOf 1 18).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ_{-71}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-71) = (12, 10)`). -/
theorem birchSwinnertonDyer_17_m71_iff :
    (E17Q.quadraticTwistOf 1 18).BirchSwinnertonDyer ∧ Finite (E17Q.quadraticTwistOf 1 18).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 18).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 18).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 18) = 1 := by
  have := isElliptic_twist17 (t := 1) (n := 18) (by norm_num)
  have h := birchSwinnertonDyer_17_of_emb (D := -71) (by norm_num) TauTrack.GrossPrime.Q17.fund_m71
    (by norm_num) TauTrack.GrossPrime.Q17.chi17_m71 TauTrack.GrossPrime.Q17.prop64_17_m71
    TauTrack.GrossPrime.Q17.emb17_m71 (by norm_num) (t := 1) (n := 18) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist17_m79 : (E17Q.quadraticTwistOf 1 20).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ_{-79}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-79) = (6, 8)`). -/
theorem birchSwinnertonDyer_17_m79_iff :
    (E17Q.quadraticTwistOf 1 20).BirchSwinnertonDyer ∧ Finite (E17Q.quadraticTwistOf 1 20).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 20).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 20).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 20) = 1 := by
  have := isElliptic_twist17 (t := 1) (n := 20) (by norm_num)
  have h := birchSwinnertonDyer_17_of_emb (D := -79) (by norm_num) TauTrack.GrossPrime.Q17.fund_m79
    (by norm_num) TauTrack.GrossPrime.Q17.chi17_m79 TauTrack.GrossPrime.Q17.prop64_17_m79
    TauTrack.GrossPrime.Q17.emb17_m79 (by norm_num) (t := 1) (n := 20) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist17_m107 : (E17Q.quadraticTwistOf 1 27).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ_{-107}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-107) = (6, 4)`). -/
theorem birchSwinnertonDyer_17_m107_iff :
    (E17Q.quadraticTwistOf 1 27).BirchSwinnertonDyer ∧ Finite (E17Q.quadraticTwistOf 1 27).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 27).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 27).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 27) = 1 := by
  have := isElliptic_twist17 (t := 1) (n := 27) (by norm_num)
  have h := birchSwinnertonDyer_17_of_emb (D := -107) (by norm_num) TauTrack.GrossPrime.Q17.fund_m107
    (by norm_num) TauTrack.GrossPrime.Q17.chi17_m107 TauTrack.GrossPrime.Q17.prop64_17_m107
    TauTrack.GrossPrime.Q17.emb17_m107 (by norm_num) (t := 1) (n := 27) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist17_m131 : (E17Q.quadraticTwistOf 1 33).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ_{-131}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-131) = (6, 8)`). -/
theorem birchSwinnertonDyer_17_m131_iff :
    (E17Q.quadraticTwistOf 1 33).BirchSwinnertonDyer ∧ Finite (E17Q.quadraticTwistOf 1 33).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 33).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 33).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 33) = 1 := by
  have := isElliptic_twist17 (t := 1) (n := 33) (by norm_num)
  have h := birchSwinnertonDyer_17_of_emb (D := -131) (by norm_num) TauTrack.GrossPrime.Q17.fund_m131
    (by norm_num) TauTrack.GrossPrime.Q17.chi17_m131 TauTrack.GrossPrime.Q17.prop64_17_m131
    TauTrack.GrossPrime.Q17.emb17_m131 (by norm_num) (t := 1) (n := 33) (by norm_num)
  norm_num at h
  simpa using h

/-! #### The corner at 17 -/

/-- **The corner factor at level 17.** If the embeddings of `O_D` all land in the class `O₀`
(`w₀ = 3`, `e₁(D) = 0`) and Eichler's relation `u(e₀/6 + e₁/2) = h` holds, then
`t_D · u = 6h`: `s_D = ψ₀ w₀ h / u = 3h/u` (`corner_amplitude`). -/
theorem amp17_mul_of_corner {D : ℤ} {u h : ℕ} (h1 : emb17 D 1 = 0)
    (heich : (emb17 D 0 : ℚ) * u / 6 + (emb17 D 1 : ℚ) * u / 2 = h) :
    (amp17 D : ℚ) * u = 6 * h := by
  have hc := corner_amplitude (ι := Fin 2) psi17_0 w17 (emb17 D) u h 0 (by decide)
    (fun i hi ↦ by
      fin_cases i
      · exact absurd rfl hi
      · exact h1)
    (by
      simp only [Fin.sum_univ_two, w17, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      linear_combination heich)
  simp only [psi17_0, w17, Matrix.cons_val_zero] at hc
  rw [amp17]
  simp only [psi17_0]
  push_cast at hc ⊢
  linear_combination hc

/-- **The corner class enters the BSD quotient as `w₀² = 9`** at level 17: for odd `D` with
`χ_D(17) = −1`, Prop. 6.4 for `c_D`, Gross's point on `O₀` (`e₁(D) = 0`), Eichler's relation
and `h ≠ 0`, BSD for `17a1 ⊗ χ_D` with `Ш` finite holds exactly when `rank = 0`, `Ш` is finite
and `#Ш · ∏ c_p / #tors² = (3h/u)²`. -/
theorem birchSwinnertonDyer_corner17_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 17 latAll17 hD_fund (TauTrack.GrossPrime.grossPoint w17 (emb17 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    {u h : ℕ} (hu : u ≠ 0) (hh : h ≠ 0) (h1 : emb17 D 1 = 0)
    (heich : (emb17 D 0 : ℚ) * u / 6 + (emb17 D 1 : ℚ) * u / 2 = h) :
    (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E17Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (3 * h / u : ℝ) ^ 2 := by
  have hm := amp17_mul_of_corner h1 heich
  have hm0 : amp17 D ≠ 0 := by
    intro h0
    rw [h0] at hm
    have : (h : ℚ) = 0 := by push_cast at hm; linarith
    exact hh (by exact_mod_cast this)
  have hval : (amp17 D : ℝ) ^ 2 / 4 = (3 * h / u : ℝ) ^ 2 := by
    have hmR : (amp17 D : ℝ) * u = 6 * h := by exact_mod_cast hm
    have hmr : (amp17 D : ℝ) = 6 * h / u := by
      rw [eq_div_iff (by exact_mod_cast hu)]; exact hmR
    rw [hmr]
    ring
  rw [← hval]
  exact birchSwinnertonDyer_twist17_iff hD_neg hD_fund hodd hχ hP htn hm0

/-- **The reduced forms of discriminant `−643`** are `[1, 1, 161]`, `[7, 1, 23]`, `[7, −1, 23]`.
A reduced form has `3a² ≤ 643`, so `a ≤ 14`, and `c = (b² + 643)/(4a)`; the kernel checks the
`14 · 29` pairs `(a, b)`. (Searching TauCeti's whole box `a ≤ 14`, `|b| ≤ 14`, `c ≤ 214` in the
kernel exceeds the memory cap.) -/
theorem primitiveReducedForms_643 :
    TauCeti.primitiveReducedForms 643 = {⟨1, 1, 161⟩, ⟨7, 1, 23⟩, ⟨7, -1, 23⟩} := by
  have key : ∀ a ∈ Finset.Icc (1 : ℤ) 14, ∀ b ∈ Finset.Icc (-14 : ℤ) 14, |b| ≤ a →
      (b * b + 643) % (4 * a) = 0 → a ≤ (b * b + 643) / (4 * a) →
      ((|b| = a ∨ a = (b * b + 643) / (4 * a)) → 0 ≤ b) →
      (a = 1 ∧ b = 1) ∨ (a = 7 ∧ b = 1) ∨ (a = 7 ∧ b = -1) := by
    decide +kernel
  ext ⟨a, b, c⟩
  rw [TauCeti.mem_primitiveReducedForms (by norm_num)]
  simp only [BinaryQuadraticForm.discrim_def, discrim, TauCeti.isReducedForm_iff,
    BinaryQuadraticForm.isPrimitive_iff, BinaryQuadraticForm.content_def,
    Finset.mem_insert, Finset.mem_singleton, BinaryQuadraticForm.mk.injEq]
  constructor
  · rintro ⟨hd, ⟨hb, hac, hs⟩, -⟩
    have hd' : 4 * a * c = b * b + 643 := by push_cast at hd; linear_combination -hd
    have hb0 := abs_nonneg b
    have hbb : b * b ≤ a * a := by nlinarith [abs_mul_abs_self b]
    have ha0 : 0 < a := by
      rcases (hb0.trans hb).lt_or_eq with h | h
      · exact h
      · rw [← h] at hd'; nlinarith
    have ha14 : a ≤ 14 := by nlinarith
    have h4 : (4 * a) ≠ 0 := by positivity
    have hc : c = (b * b + 643) / (4 * a) := by
      rw [← hd', Int.mul_ediv_cancel_left _ h4]
    have hmod : (b * b + 643) % (4 * a) = 0 := by
      rw [← hd']; exact Int.mul_emod_right _ _
    rw [hc] at hac hs
    have hb' := abs_le.mp hb
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :=
      key a (Finset.mem_Icc.mpr ⟨ha0, ha14⟩) b (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hb hmod
        hac hs <;> omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-- `h(−643) = 3`. -/
theorem classNo_m643 : Level11.classNo (-643) = 3 := by
  show (TauCeti.primitiveReducedForms 643).card = 3
  rw [primitiveReducedForms_643]
  decide

instance isElliptic_twist17_m643 : (E17Q.quadraticTwistOf 1 161).IsElliptic :=
  E17Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`17a1 ⊗ χ₋₆₄₃`, the corner instance**: `e(−643) = (18, 0)`, `h(−643) = 3`, `u = 1`, so BSD
for `E^{−643}` with `Ш` finite holds exactly when `rank E^{−643}(ℚ) = 0`, `Ш` is finite and
`#Ш · ∏ c_p / #tors² = (3 · 3)² = 81`. Eichler's relation `18/6 + 0 = 3 = h(−643)` is checked,
not assumed. PARI: `#Ш = 81`, `∏ c_p = 4`, `#tors = 2`. -/
theorem birchSwinnertonDyer_m643_iff :
    (E17Q.quadraticTwistOf 1 161).BirchSwinnertonDyer ∧
        Finite (E17Q.quadraticTwistOf 1 161).sha ↔
      Module.finrank ℤ (E17Q.quadraticTwistOf 1 161).toAffine.Point = 0 ∧
        ∃ _ : Finite (E17Q.quadraticTwistOf 1 161).sha,
          shaQuotient (E17Q.quadraticTwistOf 1 161) = 81 := by
  have := isElliptic_twist17 (t := 1) (n := 161) (by norm_num)
  have he := TauTrack.GrossPrime.Q17.emb17_m643
  have h0 : emb17 (-643) 0 = 18 := by rw [he]; rfl
  have h1 : emb17 (-643) 1 = 0 := by rw [he]; rfl
  have h := birchSwinnertonDyer_corner17_iff (D := -643) (by norm_num)
    TauTrack.GrossPrime.Q17.fund_m643 (by norm_num) (by simpa using TauTrack.GrossPrime.Q17.chi17_m643)
    TauTrack.GrossPrime.Q17.prop64_17_m643 (t := 1) (n := 161) (by norm_num)
    (u := 1) (h := Level11.classNo (-643)) one_ne_zero (by rw [classNo_m643]; norm_num) h1
    (by rw [h0, h1, classNo_m643]; norm_num)
  rw [classNo_m643] at h
  norm_num at h
  simpa using h

end Level17

/-! ### Level 19 -/

namespace Level19

open TauTrack.BSDLadder.Level19
open TauTrack.TernarySplit.Q19 (psi19_0 w19 latAll19)
open TauTrack.GrossPrime.Q19 (emb19)

/-- **Gross's amplitude at level 19**: `t_D = Σ_i ψ_i e_i(D)`. -/
noncomputable def amp19 (D : ℤ) : ℤ := ∑ i, psi19_0 i * (emb19 D i : ℤ)

theorem amp19_of_emb {D : ℤ} {a b : ℕ} (h : emb19 D = ![a, b]) : amp19 D = a - b := by
  simp [amp19, h, Fin.sum_univ_two, psi19_0]
  ring

theorem Δ_curve19a1_eq : curve19a1.Δ = -((19 ^ 3 : ℕ) : ℤ) := by
  rw [Δ_curve19a1]; norm_num

/-- `p⁶ ∤ Δ(19a1) = −19³`. -/
theorem not_pow_six_dvd_Δ_curve19a1 (p : ℤ) (hp : Prime p) : ¬ p ^ 6 ∣ curve19a1.Δ :=
  not_pow_six_dvd_of_eq_pow (N := 19) (by norm_num) (a := 3) (by norm_num)
    (Or.inr Δ_curve19a1_eq) p hp

theorem baseChange_twist19 (t n : ℤ) :
    (curve19a1.quadraticTwistOf t n).baseChange ℚ = E19Q.quadraticTwistOf (t : ℚ) (n : ℚ) := by
  rw [baseChange_quadraticTwistOf]
  rfl

/-- **Every odd squarefree twist model of `19a1` is globally minimal.** -/
theorem isGlobalMinimal_twist19 {t n : ℤ} [(E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hD : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ t ^ 2 - 4 * n) :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have : ((curve19a1.quadraticTwistOf t n).baseChange ℚ).IsElliptic := by
    rw [baseChange_twist19]; infer_instance
  have h := isGlobalMinimal_quadraticTwistOf curve19a1 hD not_pow_six_dvd_Δ_curve19a1
  convert h using 1
  rw [one_smul, baseChange_twist19]

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem frobeniusTrace_two_twist19_zero :
    ((curve19a1.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (curve19a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

theorem frobeniusTrace_two_twist19_one :
    ((curve19a1.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(curve19a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- `19 ∤ D` when `χ_D(19) = −1`. -/
theorem not_dvd_of_chiD_19 {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hχ : chiD hD (19 : ZMod D.natAbs) = -1) : ¬ ((19 : ℕ) : ℤ) ∣ D := by
  intro h
  have h0 := chiZ_eq_zero hD (p := 19) (by norm_num) h
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hχ
  have e : ((19 : ℕ) : ZMod D.natAbs) = 19 := by norm_num
  simp only [chiZ, e] at h0
  rw [h0] at hχ
  norm_num at hχ

/-- **`aₙ(E^D) = χ_D(n) aₙ(19a1)` for every odd fundamental `D` prime to `19`.** -/
theorem LFunction_twist19 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (h19 : ¬ ((19 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((curve19a1.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (curve19a1.baseChange ℚ).LFunction m :=
  LFunction_twist_odd curve19a1 hD (not_sq_dvd_of_isFundamentalDiscr hD hodd) (N := 19)
    (by norm_num) h19 htn (fun _ hp h ↦ not_dvd_Δ_curve19a1 hp h)
    (by rw [Δ_curve19a1]; norm_num) (by rw [Δ_curve19a1]; norm_num)
    (frobeniusTrace_two_twist curve19a1 hD htn (Level11.odd_t_of_mod_four htn hodd)
      frobeniusTrace_two_twist19_zero frobeniusTrace_two_twist19_one) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(f₁₉)`**. -/
theorem hcoeff_twist19 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (h19 : ¬ ((19 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).LFunction m : ℂ) =
      chiD hD m * (UpperHalfPlane.qExpansion 1 cusp19).coeff m := by
  rw [← baseChange_twist19]
  exact hcoeff_twist_odd hD (fun k ↦ modularity19 k) (LFunction_twist19 hD hodd h19 htn) m

/-- **The package at `19a1`**: Gross's formula (`gross_formula_19`, given Prop. 6.4 for `c_D`,
`P = 3`), the Petersson identity (`petersson19`), `deg φ = 1`, `#tors = 3`, `L(E, 1) = Ω/3`, and
the period relation for any minimalising `C`. -/
noncomputable def inputs19 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 19 latAll19 hD_fund (TauTrack.GrossPrime.grossPoint w19 (emb19 D)))
    {t n : ℚ} (htn : t ^ 2 - 4 * n = D) [(E19Q.quadraticTwistOf t n).IsElliptic]
    {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E19Q.quadraticTwistOf t n)) :
    GrossTwistInputs where
  r := Real.sqrt (D.natAbs : ℝ)
  Lf := ModularForm.L two_pos cusp19 1
  LD := ModularForm.L two_pos (twistChiD 19 hD_fund cusp19) 1
  pet := peterssonInnerCosetsMF cusp19 (CuspForm.toModularFormₗ cusp19)
  Ω := E19Q.minimalRealPeriod
  Ωm := negOnePeriod (E19Q.baseChange ℝ)
  ΩD := (E19Q.quadraticTwistOf t n).minimalRealPeriod
  t := amp19 D
  P := 3
  deg := 1
  tors := 3
  QE := 1 / 3
  u := |((C.u : ℚ) : ℝ)|
  r_pos := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne)
  Ω_ne := E19Q.minimalRealPeriod_pos.ne'
  QE_ne := by norm_num
  deg_ne := one_ne_zero
  tors_ne := by norm_num
  u_pos := abs_pos.mpr (by exact_mod_cast C.u.ne_zero)
  gross := by
    rw [TauTrack.GrossPrime.Q19.gross_formula_19 hD_neg hD_fund hχ hP, amp19]
    push_cast
    rfl
  petersson := by
    have h := petersson19
    push_cast at h ⊢
    exact h
  mestre := rfl
  bsd_E := by
    rw [GenusOneBSD.L_cusp19_one_eq_period_div_three]
    push_cast
    ring
  period := by
    have hDℚ : t ^ 2 - 4 * n < 0 := by rw [htn]; exact_mod_cast hD_neg
    have h2 := sqrt_mul_minimalRealPeriod_quadraticTwistOf E19Q hDℚ hC
    have harg : -((t : ℝ) ^ 2 - 4 * n) = (D.natAbs : ℝ) := by
      have : ((t : ℝ) ^ 2 - 4 * n) = (D : ℝ) := by exact_mod_cast htn
      rw [this, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hD_neg)]
    rwa [harg] at h2

theorem kappa_t_sq_lambda_inputs19 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 19 latAll19 hD_fund (TauTrack.GrossPrime.grossPoint w19 (emb19 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E19Q.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    let G := inputs19 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    G.kappa * G.t ^ 2 * G.lambda = (amp19 D : ℝ) ^ 2 / 4 := by
  simp only [inputs19, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

/-- **The rank-zero twist datum of `19a1 ⊗ χ_D`** for odd `D` with `t_D ≠ 0`. -/
noncomputable def analytic19 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 19 latAll19 hD_fund (TauTrack.GrossPrime.grossPoint w19 (emb19 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp19 D ≠ 0) : AnalyticRankZeroTwist where
  N := 19
  f := cusp19
  D := D
  hD := hD_fund
  hL := by
    have hC := isGlobalMinimal_twist19 (t := t) (n := n)
      (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
    set G := inputs19 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    have hval : G.kappa * G.t ^ 2 * G.lambda = (amp19 D : ℝ) ^ 2 / 4 :=
      kappa_t_sq_lambda_inputs19 hD_neg hD_fund hχ hP htn hC
    have h := G.L_twist_eq
    have e : (G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ) = (((amp19 D : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hval]
      push_cast
      ring
    rw [e] at h
    change ModularForm.L two_pos (twistChiD 19 hD_fund cusp19) 1 = _ at h
    rw [h]
    have hΩ : ((G.ΩD : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod_pos.ne'
    have hm' : ((amp19 D : ℝ) ^ 2 / 4 : ℝ) ≠ 0 := by
      have : (amp19 D : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    exact mul_ne_zero hΩ (by exact_mod_cast hm')
  E := E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)
  hcoeff := hcoeff_twist19 hD_fund hodd (not_dvd_of_chiD_19 hD_fund hχ) htn

/-- **Tate's side of `19a1 ⊗ χ_D`, for every odd `D`, given Gross's Proposition 6.4 for `c_D`**
(Gross 1987; a kernel check at each listed `D`, `GrossPrime.Q19`): BSD for `E^D` with `Ш` finite
holds exactly when `rank E^D(ℚ) = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = t_D²/4`. -/
theorem birchSwinnertonDyer_twist19_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 19 latAll19 hD_fund (TauTrack.GrossPrime.grossPoint w19 (emb19 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp19 D ≠ 0) :
    (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (amp19 D : ℝ) ^ 2 / 4 := by
  have hC := isGlobalMinimal_twist19 (t := t) (n := n)
    (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
  set G := inputs19 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (amp19 D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs19 hD_neg hD_fund hχ hP htn hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic19 hD_neg hD_fund hodd hχ hP htn hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mpr hs

theorem birchSwinnertonDyer_19_of_emb {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund ((19 : ℕ) : ZMod D.natAbs) = -1)
    (hP : GrossProp64 19 latAll19 hD_fund (TauTrack.GrossPrime.grossPoint w19 (emb19 D)))
    {a b : ℕ} (he : emb19 D = ![a, b]) (hab : a ≠ b) {t n : ℤ} (htn : t ^ 2 - 4 * n = D)
    [(E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic] :
    (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = ((a : ℝ) - b) ^ 2 / 4 := by
  have hamp := amp19_of_emb he
  have hm : amp19 D ≠ 0 := by rw [hamp]; omega
  have h := birchSwinnertonDyer_twist19_iff hD_neg hD_fund hodd (by simpa using hχ) hP htn hm
  rw [hamp] at h
  push_cast at h
  exact h

theorem isElliptic_twist19 {t n : ℤ} (h : t ^ 2 - 4 * n ≠ 0) :
    (E19Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic :=
  E19Q.isElliptic_quadraticTwistOf _ _ (by exact_mod_cast h)

/-! #### The listed discriminants: `#Ш · ∏ c_p / #tors² = 1` -/

instance isElliptic_twist19_m7 : (E19Q.quadraticTwistOf 1 2).IsElliptic :=
  E19Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`19a1 ⊗ χ_{-7}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-7) = (0, 2)`). -/
theorem birchSwinnertonDyer_19_m7_iff :
    (E19Q.quadraticTwistOf 1 2).BirchSwinnertonDyer ∧ Finite (E19Q.quadraticTwistOf 1 2).sha ↔
      Module.finrank ℤ (E19Q.quadraticTwistOf 1 2).toAffine.Point = 0 ∧
        ∃ _ : Finite (E19Q.quadraticTwistOf 1 2).sha,
          shaQuotient (E19Q.quadraticTwistOf 1 2) = 1 := by
  have := isElliptic_twist19 (t := 1) (n := 2) (by norm_num)
  have h := birchSwinnertonDyer_19_of_emb (D := -7) (by norm_num) TauTrack.GrossPrime.Q19.fund_m7
    (by norm_num) TauTrack.GrossPrime.Q19.chi19_m7 TauTrack.GrossPrime.Q19.prop64_19_m7
    TauTrack.GrossPrime.Q19.emb19_m7 (by norm_num) (t := 1) (n := 2) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist19_m11 : (E19Q.quadraticTwistOf 1 3).IsElliptic :=
  E19Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`19a1 ⊗ χ_{-11}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-11) = (0, 2)`). -/
theorem birchSwinnertonDyer_19_m11_iff :
    (E19Q.quadraticTwistOf 1 3).BirchSwinnertonDyer ∧ Finite (E19Q.quadraticTwistOf 1 3).sha ↔
      Module.finrank ℤ (E19Q.quadraticTwistOf 1 3).toAffine.Point = 0 ∧
        ∃ _ : Finite (E19Q.quadraticTwistOf 1 3).sha,
          shaQuotient (E19Q.quadraticTwistOf 1 3) = 1 := by
  have := isElliptic_twist19 (t := 1) (n := 3) (by norm_num)
  have h := birchSwinnertonDyer_19_of_emb (D := -11) (by norm_num) TauTrack.GrossPrime.Q19.fund_m11
    (by norm_num) TauTrack.GrossPrime.Q19.chi19_m11 TauTrack.GrossPrime.Q19.prop64_19_m11
    TauTrack.GrossPrime.Q19.emb19_m11 (by norm_num) (t := 1) (n := 3) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist19_m43 : (E19Q.quadraticTwistOf 1 11).IsElliptic :=
  E19Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`19a1 ⊗ χ_{-43}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-43) = (0, 2)`). -/
theorem birchSwinnertonDyer_19_m43_iff :
    (E19Q.quadraticTwistOf 1 11).BirchSwinnertonDyer ∧ Finite (E19Q.quadraticTwistOf 1 11).sha ↔
      Module.finrank ℤ (E19Q.quadraticTwistOf 1 11).toAffine.Point = 0 ∧
        ∃ _ : Finite (E19Q.quadraticTwistOf 1 11).sha,
          shaQuotient (E19Q.quadraticTwistOf 1 11) = 1 := by
  have := isElliptic_twist19 (t := 1) (n := 11) (by norm_num)
  have h := birchSwinnertonDyer_19_of_emb (D := -43) (by norm_num) TauTrack.GrossPrime.Q19.fund_m43
    (by norm_num) TauTrack.GrossPrime.Q19.chi19_m43 TauTrack.GrossPrime.Q19.prop64_19_m43
    TauTrack.GrossPrime.Q19.emb19_m43 (by norm_num) (t := 1) (n := 11) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist19_m47 : (E19Q.quadraticTwistOf 1 12).IsElliptic :=
  E19Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`19a1 ⊗ χ_{-47}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-47) = (8, 6)`). -/
theorem birchSwinnertonDyer_19_m47_iff :
    (E19Q.quadraticTwistOf 1 12).BirchSwinnertonDyer ∧ Finite (E19Q.quadraticTwistOf 1 12).sha ↔
      Module.finrank ℤ (E19Q.quadraticTwistOf 1 12).toAffine.Point = 0 ∧
        ∃ _ : Finite (E19Q.quadraticTwistOf 1 12).sha,
          shaQuotient (E19Q.quadraticTwistOf 1 12) = 1 := by
  have := isElliptic_twist19 (t := 1) (n := 12) (by norm_num)
  have h := birchSwinnertonDyer_19_of_emb (D := -47) (by norm_num) TauTrack.GrossPrime.Q19.fund_m47
    (by norm_num) TauTrack.GrossPrime.Q19.chi19_m47 TauTrack.GrossPrime.Q19.prop64_19_m47
    TauTrack.GrossPrime.Q19.emb19_m47 (by norm_num) (t := 1) (n := 12) (by norm_num)
  norm_num at h
  simpa using h

instance isElliptic_twist19_m131 : (E19Q.quadraticTwistOf 1 33).IsElliptic :=
  E19Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

set_option linter.concreteInstances false in
/-- **`19a1 ⊗ χ_{-131}`**: `#Ш · ∏ c_p / #tors² = 1` (`e(-131) = (8, 6)`). -/
theorem birchSwinnertonDyer_19_m131_iff :
    (E19Q.quadraticTwistOf 1 33).BirchSwinnertonDyer ∧ Finite (E19Q.quadraticTwistOf 1 33).sha ↔
      Module.finrank ℤ (E19Q.quadraticTwistOf 1 33).toAffine.Point = 0 ∧
        ∃ _ : Finite (E19Q.quadraticTwistOf 1 33).sha,
          shaQuotient (E19Q.quadraticTwistOf 1 33) = 1 := by
  have := isElliptic_twist19 (t := 1) (n := 33) (by norm_num)
  have h := birchSwinnertonDyer_19_of_emb (D := -131) (by norm_num) TauTrack.GrossPrime.Q19.fund_m131
    (by norm_num) TauTrack.GrossPrime.Q19.chi19_m131 TauTrack.GrossPrime.Q19.prop64_19_m131
    TauTrack.GrossPrime.Q19.emb19_m131 (by norm_num) (t := 1) (n := 33) (by norm_num)
  norm_num at h
  simpa using h

end Level19

end TauTrack.Corners.ShaAmplitude
