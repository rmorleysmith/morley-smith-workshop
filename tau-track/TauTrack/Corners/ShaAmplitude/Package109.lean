/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Petersson109
public import TauTrack.Corners.ShaAmplitude.Package1719
public import TauTrack.GrossPrime.Q109GrossPrimeD
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic

/-!
# The squared-amplitude identity at `109a1`

For `E = 109a1` (`deg φ = 4`, `#E(ℚ)_tors = 1`, `L(E, 1)/Ω = 1`, `⟨ψ, ψ⟩ = 4`) and
every odd negative fundamental discriminant `D` with `χ_D(109) = −1`, the five inputs of
`GrossTwistInputs` are proved, Gross's Proposition 6.4 for the Gross point `c_D`
(`GrossPrime.GrossProp64`) being the only hypothesis:

1. Gross's formula `GrossPrime.Q109.gross_formula_109`, amplitude `t_D = Σ ψ_i e_i(D)` (`amp109`);
2. the Petersson identity `8π² ⟨f, f⟩ = 4 · Ω Ω⁻` (`Petersson109`, no hypothesis);
3. `⟨ψ, ψ⟩ = deg φ · #tors`: `4 = 4 · 1`;
4. `L(E, 1) = 1 · Ω` (`Petersson109.L_cusp109_one`);
5. the period relation for the twist model, which is globally minimal (`isGlobalMinimal_twist109`).

So `κ_E = λ(D) = 1/2` and (`birchSwinnertonDyer_twist109_iff`)

  **BSD for `E^D` with `Ш` finite ⟺ `rank E^D(ℚ) = 0`, `Ш` finite and
  `#Ш · ∏ c_p / #tors² = t_D² / 4`.**

At the listed discriminants Gross's Proposition 6.4 is a kernel check in the corpus
(`GrossPrime.Q109`), so the statements there have no hypothesis
(`birchSwinnertonDyer_109_<D>_iff`); the values agree with PARI's `#Ш_an` at every row of
`scripts/numerics/corners/sha_amplitude/sha_amplitude_table.tsv`.

**Corners** (`birchSwinnertonDyer_corner109_iff`): if the embeddings of `O_D` all land in one class
`c` and Eichler's relation `Σ e_i u/(2w_i) = h(D)` holds, then `t_D u = 2 ψ_c w_c h(D)`
(`corner_amplitude`) and the quotient is `(ψ_c w_c h(D)/u)²`. The instances `corner109_<D>` are
the listed discriminants at which `e(D)` sits on one class.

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

namespace TauTrack.Corners.ShaAmplitude.Level109

open TauTrack.Level109
open TauTrack.TernarySplit.Q109 (psi109_0 w109 latAll109)
open TauTrack.GrossPrime.Q109 (emb109)

/-- **Gross's amplitude at level 109**: `t_D = Σ_i ψ_i e_i(D)`. -/
noncomputable def amp109 (D : ℤ) : ℤ := ∑ i, psi109_0 i * (emb109 D i : ℤ)

theorem Δ_curve109a1_eq : curve109a1.Δ = -((109 ^ 1 : ℕ) : ℤ) := by
  rw [Δ_curve109a1]; norm_num

/-- `p⁶ ∤ Δ(109a1) = −109^1`. -/
theorem not_pow_six_dvd_Δ_curve109a1 (p : ℤ) (hp : Prime p) : ¬ p ^ 6 ∣ curve109a1.Δ :=
  not_pow_six_dvd_of_eq_pow (N := 109) (by norm_num) (a := 1) (by norm_num)
    (Or.inr Δ_curve109a1_eq) p hp

theorem baseChange_twist109 (t n : ℤ) :
    (curve109a1.quadraticTwistOf t n).baseChange ℚ = E109Q.quadraticTwistOf (t : ℚ) (n : ℚ) := by
  rw [baseChange_quadraticTwistOf]
  rfl

/-- **Every odd squarefree twist model of `109a1` is globally minimal.** -/
theorem isGlobalMinimal_twist109 {t n : ℤ} [(E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hD : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ t ^ 2 - 4 * n) :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have : ((curve109a1.quadraticTwistOf t n).baseChange ℚ).IsElliptic := by
    rw [baseChange_twist109]; infer_instance
  have h := isGlobalMinimal_quadraticTwistOf curve109a1 hD not_pow_six_dvd_Δ_curve109a1
  convert h using 1
  rw [one_smul, baseChange_twist109]

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem frobeniusTrace_two_twist109_zero :
    ((curve109a1.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (curve109a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

theorem frobeniusTrace_two_twist109_one :
    ((curve109a1.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(curve109a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- `109 ∤ D` when `χ_D(109) = −1`. -/
theorem not_dvd_of_chiD_109 {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hχ : chiD hD (109 : ZMod D.natAbs) = -1) : ¬ ((109 : ℕ) : ℤ) ∣ D := by
  intro h
  have h0 := chiZ_eq_zero hD (p := 109) (by norm_num) h
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hχ
  have e : ((109 : ℕ) : ZMod D.natAbs) = 109 := by norm_num
  simp only [chiZ, e] at h0
  rw [h0] at hχ
  norm_num at hχ

/-- **`aₙ(E^D) = χ_D(n) aₙ(109a1)` for every odd fundamental `D` prime to `109`.** -/
theorem LFunction_twist109 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ ((109 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((curve109a1.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (curve109a1.baseChange ℚ).LFunction m :=
  LFunction_twist_odd curve109a1 hD (not_sq_dvd_of_isFundamentalDiscr hD hodd) (N := 109)
    (by norm_num) hN htn
    (fun p hp h ↦ by
      rw [Δ_curve109a1]
      exact TauTrack.S56.not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp (by norm_num) h (by norm_num))
    (by rw [Δ_curve109a1]; norm_num) (by rw [Δ_curve109a1]; norm_num)
    (frobeniusTrace_two_twist curve109a1 hD htn (Level11.odd_t_of_mod_four htn hodd)
      frobeniusTrace_two_twist109_zero frobeniusTrace_two_twist109_one) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(f)`**: the coefficients of `f ⊗ χ_D`. -/
theorem hcoeff_twist109 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ ((109 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).LFunction m : ℂ) =
      chiD hD m * (UpperHalfPlane.qExpansion 1 cusp109).coeff m := by
  rw [← baseChange_twist109]
  exact hcoeff_twist_odd hD (fun k ↦ modularity_E109Q k) (LFunction_twist109 hD hodd hN htn) m

/-- **The package at `109a1`**: Gross's formula (`gross_formula_109`, given Prop. 6.4 for `c_D`),
the Petersson identity (`petersson109`), `deg φ = 4`, `#tors = 1`,
`L(E, 1) = 1 · Ω`, and the period relation for any minimalising `C`. -/
noncomputable def inputs109 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 109 latAll109 hD_fund (TauTrack.GrossPrime.grossPoint w109 (emb109 D)))
    {t n : ℚ} (htn : t ^ 2 - 4 * n = D) [(E109Q.quadraticTwistOf t n).IsElliptic]
    {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E109Q.quadraticTwistOf t n)) :
    GrossTwistInputs where
  r := Real.sqrt (D.natAbs : ℝ)
  Lf := ModularForm.L two_pos cusp109 1
  LD := ModularForm.L two_pos (twistChiD 109 hD_fund cusp109) 1
  pet := peterssonInnerCosetsMF cusp109 (CuspForm.toModularFormₗ cusp109)
  Ω := E109Q.minimalRealPeriod
  Ωm := negOnePeriod (E109Q.baseChange ℝ)
  ΩD := (E109Q.quadraticTwistOf t n).minimalRealPeriod
  t := amp109 D
  P := 4
  deg := 4
  tors := 1
  QE := 1
  u := |((C.u : ℚ) : ℝ)|
  r_pos := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne)
  Ω_ne := E109Q.minimalRealPeriod_pos.ne'
  QE_ne := by norm_num
  deg_ne := by norm_num
  tors_ne := by norm_num
  u_pos := abs_pos.mpr (by exact_mod_cast C.u.ne_zero)
  gross := by
    rw [TauTrack.GrossPrime.Q109.gross_formula_109 hD_neg hD_fund hχ hP, amp109]
    push_cast
    rfl
  petersson := by
    have h := petersson109
    push_cast at h ⊢
    exact h
  mestre := rfl
  bsd_E := by
    rw [L_cusp109_one]
    push_cast
    ring
  period := by
    have hDℚ : t ^ 2 - 4 * n < 0 := by rw [htn]; exact_mod_cast hD_neg
    have h2 := sqrt_mul_minimalRealPeriod_quadraticTwistOf E109Q hDℚ hC
    have harg : -((t : ℝ) ^ 2 - 4 * n) = (D.natAbs : ℝ) := by
      have : ((t : ℝ) ^ 2 - 4 * n) = (D : ℝ) := by exact_mod_cast htn
      rw [this, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hD_neg)]
    rwa [harg] at h2

/-- With the minimal model `C = 1`: `κ_E t_D² λ(D) = t_D²/4`. -/
theorem kappa_t_sq_lambda_inputs109 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 109 latAll109 hD_fund (TauTrack.GrossPrime.grossPoint w109 (emb109 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E109Q.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    let G := inputs109 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    G.kappa * G.t ^ 2 * G.lambda = (amp109 D : ℝ) ^ 2 / 4 := by
  simp only [inputs109, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

/-- **The rank-zero twist datum of `109a1 ⊗ χ_D`** for odd `D` with `t_D ≠ 0`. -/
noncomputable def analytic109 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 109 latAll109 hD_fund (TauTrack.GrossPrime.grossPoint w109 (emb109 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp109 D ≠ 0) : AnalyticRankZeroTwist where
  N := 109
  f := cusp109
  D := D
  hD := hD_fund
  hL := by
    have hC := isGlobalMinimal_twist109 (t := t) (n := n)
      (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
    set G := inputs109 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    have hval : G.kappa * G.t ^ 2 * G.lambda = (amp109 D : ℝ) ^ 2 / 4 :=
      kappa_t_sq_lambda_inputs109 hD_neg hD_fund hχ hP htn hC
    have h := G.L_twist_eq
    have e : (G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ) = (((amp109 D : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hval]
      push_cast
      ring
    rw [e] at h
    change ModularForm.L two_pos (twistChiD 109 hD_fund cusp109) 1 = _ at h
    rw [h]
    have hΩ : ((G.ΩD : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod_pos.ne'
    have hm' : ((amp109 D : ℝ) ^ 2 / 4 : ℝ) ≠ 0 := by
      have : (amp109 D : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    exact mul_ne_zero hΩ (by exact_mod_cast hm')
  E := E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)
  hcoeff := hcoeff_twist109 hD_fund hodd (not_dvd_of_chiD_109 hD_fund hχ) htn

/-- **Tate's side of `109a1 ⊗ χ_D`, for every odd `D`, given Gross's Proposition 6.4 for `c_D`.**
For every odd negative fundamental `D` with `χ_D(109) = −1` and `t_D ≠ 0`, and every `t, n ∈ ℤ`
with `t² − 4n = D`: BSD for `E^D` with `Ш` finite holds exactly when `rank E^D(ℚ) = 0`, `Ш` is
finite and `#Ш · ∏ c_p / #tors² = t_D²/4`.

The hypothesis `hP` is Gross's Proposition 6.4 (B. Gross, *Heights and the special values of
L-series*, 1987) for the Gross point `c_D`: the height form of `c_D` is the trace of
`Θ_K · V_N Θ_K`. It is a kernel check at each listed `D` (`GrossPrime.Q109`). -/
theorem birchSwinnertonDyer_twist109_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 109 latAll109 hD_fund (TauTrack.GrossPrime.grossPoint w109 (emb109 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp109 D ≠ 0) :
    (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (amp109 D : ℝ) ^ 2 / 4 := by
  have hC := isGlobalMinimal_twist109 (t := t) (n := n)
    (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
  set G := inputs109 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (amp109 D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs109 hD_neg hD_fund hχ hP htn hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic109 hD_neg hD_fund hodd hχ hP htn hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mpr hs

theorem isElliptic_twist109 {t n : ℤ} (h : t ^ 2 - 4 * n ≠ 0) :
    (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic :=
  E109Q.isElliptic_quadraticTwistOf _ _ (by exact_mod_cast h)

/-! #### The corner theorem -/

/-- **The corner factor at level 109.** If the embeddings of `O_D` all land in the class `c` and
Eichler's relation `Σ_i e_i u/(2w_i) = h` holds, then `t_D · u = 2 ψ_c w_c h`
(`corner_amplitude`). -/
theorem amp109_mul_of_corner {D : ℤ} {u h : ℕ} (c : Fin 9) (hsupp : ∀ i, i ≠ c → emb109 D i = 0)
    (heich : ∑ i, (emb109 D i : ℚ) * u / (2 * w109 i) = h) :
    (amp109 D : ℚ) * u = 2 * psi109_0 c * w109 c * h :=
  corner_amplitude psi109_0 w109 (emb109 D) u h c (by fin_cases c <;> decide) hsupp heich

/-- **The corner class enters the BSD quotient as `(ψ_c w_c h/u)²`** at level 109: for odd `D`
with `χ_D(109) = −1`, Prop. 6.4 for `c_D`, Gross's point on the class `c` with `ψ_c ≠ 0`, Eichler's
relation (M. Eichler, 1955; B. Gross, 1987, §1) and `h ≠ 0`, BSD for `109a1 ⊗ χ_D` with `Ш` finite
holds exactly when `rank = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = (ψ_c w_c h/u)²`. -/
theorem birchSwinnertonDyer_corner109_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 109 latAll109 hD_fund (TauTrack.GrossPrime.grossPoint w109 (emb109 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    {u h : ℕ} (hu : u ≠ 0) (c : Fin 9) (hψ : psi109_0 c ≠ 0) (hh : h ≠ 0)
    (hsupp : ∀ i, i ≠ c → emb109 D i = 0)
    (heich : ∑ i, (emb109 D i : ℚ) * u / (2 * w109 i) = h) :
    (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E109Q.quadraticTwistOf (t : ℚ) (n : ℚ)) =
            (((psi109_0 c * w109 c * h : ℤ) : ℝ) / u) ^ 2 := by
  have hm := amp109_mul_of_corner c hsupp heich
  have hw : (w109 c : ℚ) ≠ 0 := by exact_mod_cast (by fin_cases c <;> decide : w109 c ≠ 0)
  have hm0 : amp109 D ≠ 0 := by
    intro h0
    rw [h0] at hm
    have hψ' : (psi109_0 c : ℚ) ≠ 0 := by exact_mod_cast hψ
    have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh
    have : (2 : ℚ) * psi109_0 c * w109 c * h ≠ 0 := by positivity
    push_cast at hm
    exact this (by linarith)
  have hval : (amp109 D : ℝ) ^ 2 / 4 = (((psi109_0 c * w109 c * h : ℤ) : ℝ) / u) ^ 2 := by
    have hmR : (amp109 D : ℝ) * u = 2 * psi109_0 c * w109 c * h := by exact_mod_cast hm
    have hmr : (amp109 D : ℝ) = 2 * psi109_0 c * w109 c * h / u := by
      rw [eq_div_iff (by exact_mod_cast hu)]; exact hmR
    rw [hmr]
    push_cast
    ring
  rw [← hval]
  exact birchSwinnertonDyer_twist109_iff hD_neg hD_fund hodd hχ hP htn hm0

/-! #### The listed discriminants -/

instance isElliptic_twist109_m11 : (E109Q.quadraticTwistOf 1 3).IsElliptic :=
  E109Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp109_m11 : amp109 (-11) = -2 := by
  rw [amp109, TauTrack.GrossPrime.Q109.emb109_m11]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`109a1 ⊗ χ_{-11}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_109_m11_iff :
    (E109Q.quadraticTwistOf 1 3).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 3).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf 1 3).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf 1 3).sha,
          shaQuotient (E109Q.quadraticTwistOf 1 3) = 1 := by
  have := isElliptic_twist109 (t := 1) (n := 3) (by norm_num)
  have h := birchSwinnertonDyer_twist109_iff (D := -11) (by norm_num) TauTrack.GrossPrime.Q109.fund_m11 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m11) TauTrack.GrossPrime.Q109.prop64_109_m11 (t := 1) (n := 3) (by norm_num)
    (by rw [amp109_m11]; norm_num)
  rw [amp109_m11] at h
  norm_num at h
  simpa using h

instance isElliptic_twist109_m19 : (E109Q.quadraticTwistOf 1 5).IsElliptic :=
  E109Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp109_m19 : amp109 (-19) = -2 := by
  rw [amp109, TauTrack.GrossPrime.Q109.emb109_m19]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`109a1 ⊗ χ_{-19}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_109_m19_iff :
    (E109Q.quadraticTwistOf 1 5).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 5).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf 1 5).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf 1 5).sha,
          shaQuotient (E109Q.quadraticTwistOf 1 5) = 1 := by
  have := isElliptic_twist109 (t := 1) (n := 5) (by norm_num)
  have h := birchSwinnertonDyer_twist109_iff (D := -19) (by norm_num) TauTrack.GrossPrime.Q109.fund_m19 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m19) TauTrack.GrossPrime.Q109.prop64_109_m19 (t := 1) (n := 5) (by norm_num)
    (by rw [amp109_m19]; norm_num)
  rw [amp109_m19] at h
  norm_num at h
  simpa using h

instance isElliptic_twist109_m23 : (E109Q.quadraticTwistOf 1 6).IsElliptic :=
  E109Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp109_m23 : amp109 (-23) = -2 := by
  rw [amp109, TauTrack.GrossPrime.Q109.emb109_m23]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`109a1 ⊗ χ_{-23}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_109_m23_iff :
    (E109Q.quadraticTwistOf 1 6).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 6).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf 1 6).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf 1 6).sha,
          shaQuotient (E109Q.quadraticTwistOf 1 6) = 1 := by
  have := isElliptic_twist109 (t := 1) (n := 6) (by norm_num)
  have h := birchSwinnertonDyer_twist109_iff (D := -23) (by norm_num) TauTrack.GrossPrime.Q109.fund_m23 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m23) TauTrack.GrossPrime.Q109.prop64_109_m23 (t := 1) (n := 6) (by norm_num)
    (by rw [amp109_m23]; norm_num)
  rw [amp109_m23] at h
  norm_num at h
  simpa using h

instance isElliptic_twist109_m47 : (E109Q.quadraticTwistOf 1 12).IsElliptic :=
  E109Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp109_m47 : amp109 (-47) = 2 := by
  rw [amp109, TauTrack.GrossPrime.Q109.emb109_m47]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`109a1 ⊗ χ_{-47}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_109_m47_iff :
    (E109Q.quadraticTwistOf 1 12).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 12).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf 1 12).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf 1 12).sha,
          shaQuotient (E109Q.quadraticTwistOf 1 12) = 1 := by
  have := isElliptic_twist109 (t := 1) (n := 12) (by norm_num)
  have h := birchSwinnertonDyer_twist109_iff (D := -47) (by norm_num) TauTrack.GrossPrime.Q109.fund_m47 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m47) TauTrack.GrossPrime.Q109.prop64_109_m47 (t := 1) (n := 12) (by norm_num)
    (by rw [amp109_m47]; norm_num)
  rw [amp109_m47] at h
  norm_num at h
  simpa using h

instance isElliptic_twist109_m79 : (E109Q.quadraticTwistOf 1 20).IsElliptic :=
  E109Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp109_m79 : amp109 (-79) = 4 := by
  rw [amp109, TauTrack.GrossPrime.Q109.emb109_m79]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`109a1 ⊗ χ_{-79}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 4` (`t_D = 4`). -/
theorem birchSwinnertonDyer_109_m79_iff :
    (E109Q.quadraticTwistOf 1 20).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 20).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf 1 20).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf 1 20).sha,
          shaQuotient (E109Q.quadraticTwistOf 1 20) = 4 := by
  have := isElliptic_twist109 (t := 1) (n := 20) (by norm_num)
  have h := birchSwinnertonDyer_twist109_iff (D := -79) (by norm_num) TauTrack.GrossPrime.Q109.fund_m79 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m79) TauTrack.GrossPrime.Q109.prop64_109_m79 (t := 1) (n := 20) (by norm_num)
    (by rw [amp109_m79]; norm_num)
  rw [amp109_m79] at h
  norm_num at h
  simpa using h

instance isElliptic_twist109_m103 : (E109Q.quadraticTwistOf 1 26).IsElliptic :=
  E109Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp109_m103 : amp109 (-103) = 2 := by
  rw [amp109, TauTrack.GrossPrime.Q109.emb109_m103]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`109a1 ⊗ χ_{-103}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_109_m103_iff :
    (E109Q.quadraticTwistOf 1 26).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 26).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf 1 26).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf 1 26).sha,
          shaQuotient (E109Q.quadraticTwistOf 1 26) = 1 := by
  have := isElliptic_twist109 (t := 1) (n := 26) (by norm_num)
  have h := birchSwinnertonDyer_twist109_iff (D := -103) (by norm_num) TauTrack.GrossPrime.Q109.fund_m103 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m103) TauTrack.GrossPrime.Q109.prop64_109_m103 (t := 1) (n := 26) (by norm_num)
    (by rw [amp109_m103]; norm_num)
  rw [amp109_m103] at h
  norm_num at h
  simpa using h

instance isElliptic_twist109_m107 : (E109Q.quadraticTwistOf 1 27).IsElliptic :=
  E109Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp109_m107 : amp109 (-107) = -2 := by
  rw [amp109, TauTrack.GrossPrime.Q109.emb109_m107]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`109a1 ⊗ χ_{-107}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_109_m107_iff :
    (E109Q.quadraticTwistOf 1 27).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 27).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf 1 27).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf 1 27).sha,
          shaQuotient (E109Q.quadraticTwistOf 1 27) = 1 := by
  have := isElliptic_twist109 (t := 1) (n := 27) (by norm_num)
  have h := birchSwinnertonDyer_twist109_iff (D := -107) (by norm_num) TauTrack.GrossPrime.Q109.fund_m107 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m107) TauTrack.GrossPrime.Q109.prop64_109_m107 (t := 1) (n := 27) (by norm_num)
    (by rw [amp109_m107]; norm_num)
  rw [amp109_m107] at h
  norm_num at h
  simpa using h

instance isElliptic_twist109_m127 : (E109Q.quadraticTwistOf 1 32).IsElliptic :=
  E109Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp109_m127 : amp109 (-127) = -2 := by
  rw [amp109, TauTrack.GrossPrime.Q109.emb109_m127]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`109a1 ⊗ χ_{-127}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_109_m127_iff :
    (E109Q.quadraticTwistOf 1 32).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 32).sha ↔
      Module.finrank ℤ (E109Q.quadraticTwistOf 1 32).toAffine.Point = 0 ∧
        ∃ _ : Finite (E109Q.quadraticTwistOf 1 32).sha,
          shaQuotient (E109Q.quadraticTwistOf 1 32) = 1 := by
  have := isElliptic_twist109 (t := 1) (n := 32) (by norm_num)
  have h := birchSwinnertonDyer_twist109_iff (D := -127) (by norm_num) TauTrack.GrossPrime.Q109.fund_m127 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m127) TauTrack.GrossPrime.Q109.prop64_109_m127 (t := 1) (n := 32) (by norm_num)
    (by rw [amp109_m127]; norm_num)
  rw [amp109_m127] at h
  norm_num at h
  simpa using h

/-! #### Corner instances -/

set_option linter.concreteInstances false in
/-- **The corner at `109a1`, `D = -11`**: `e(-11)` sits on the class `4` (`ψ = -1`, `w = 1`),
`h(-11) = 1`, `u = 1`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner109_m11 :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-11) = 1 ∧
      ((E109Q.quadraticTwistOf 1 3).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 3).sha ↔
        Module.finrank ℤ (E109Q.quadraticTwistOf 1 3).toAffine.Point = 0 ∧
          ∃ _ : Finite (E109Q.quadraticTwistOf 1 3).sha,
            shaQuotient (E109Q.quadraticTwistOf 1 3) =
              (((psi109_0 4 * w109 4 * 1 : ℤ) : ℝ) / 1) ^ 2) := by
  have := isElliptic_twist109 (t := 1) (n := 3) (by norm_num)
  refine ⟨(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo (-11) = 1), ?_⟩
  have h := birchSwinnertonDyer_corner109_iff (D := -11) (by norm_num) TauTrack.GrossPrime.Q109.fund_m11 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m11) TauTrack.GrossPrime.Q109.prop64_109_m11 (t := 1) (n := 3) (by norm_num)
    (u := 1) (h := 1) (by norm_num) (4 : Fin 9) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q109.emb109_m11]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q109.emb109_m11]; norm_num [Fin.sum_univ_succ, w109])
  simpa using h

set_option linter.concreteInstances false in
/-- **The corner at `109a1`, `D = -19`**: `e(-19)` sits on the class `7` (`ψ = -1`, `w = 1`),
`h(-19) = 1`, `u = 1`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner109_m19 :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-19) = 1 ∧
      ((E109Q.quadraticTwistOf 1 5).BirchSwinnertonDyer ∧ Finite (E109Q.quadraticTwistOf 1 5).sha ↔
        Module.finrank ℤ (E109Q.quadraticTwistOf 1 5).toAffine.Point = 0 ∧
          ∃ _ : Finite (E109Q.quadraticTwistOf 1 5).sha,
            shaQuotient (E109Q.quadraticTwistOf 1 5) =
              (((psi109_0 7 * w109 7 * 1 : ℤ) : ℝ) / 1) ^ 2) := by
  have := isElliptic_twist109 (t := 1) (n := 5) (by norm_num)
  refine ⟨(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo (-19) = 1), ?_⟩
  have h := birchSwinnertonDyer_corner109_iff (D := -19) (by norm_num) TauTrack.GrossPrime.Q109.fund_m19 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q109.chi109_m19) TauTrack.GrossPrime.Q109.prop64_109_m19 (t := 1) (n := 5) (by norm_num)
    (u := 1) (h := 1) (by norm_num) (7 : Fin 9) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q109.emb109_m19]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q109.emb109_m19]; norm_num [Fin.sum_univ_succ, w109])
  simpa using h

end TauTrack.Corners.ShaAmplitude.Level109
