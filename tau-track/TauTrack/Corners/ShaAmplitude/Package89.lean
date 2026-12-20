/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Petersson89
public import TauTrack.Corners.ShaAmplitude.Package1719
public import TauTrack.GrossPrime.Q89GrossPrimeD
public import TauTrack.GrossPrime.Q89GrossSmall
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic

/-!
# The squared-amplitude identity at `89b1`

For `E = 89b1` (`deg φ = 5`, `#E(ℚ)_tors = 2`, `L(E, 1)/Ω = 1 / 2`, `⟨ψ, ψ⟩ = 10`) and
every odd negative fundamental discriminant `D` with `χ_D(89) = −1`, the five inputs of
`GrossTwistInputs` are proved, Gross's Proposition 6.4 for the Gross point `c_D`
(`GrossPrime.GrossProp64`) being the only hypothesis:

1. Gross's formula `GrossPrime.Q89.gross_formula_89`, amplitude `t_D = Σ ψ_i e_i(D)` (`amp89`);
2. the Petersson identity `8π² ⟨f, f⟩ = 5 · Ω Ω⁻` (`Petersson89`, no hypothesis);
3. `⟨ψ, ψ⟩ = deg φ · #tors`: `10 = 5 · 2`;
4. `L(E, 1) = 1 / 2 · Ω` (`Petersson89.L_cusp89_one`);
5. the period relation for the twist model, which is globally minimal (`isGlobalMinimal_twist89`).

So `κ_E = λ(D) = 1/2` and (`birchSwinnertonDyer_twist89_iff`)

  **BSD for `E^D` with `Ш` finite ⟺ `rank E^D(ℚ) = 0`, `Ш` finite and
  `#Ш · ∏ c_p / #tors² = t_D² / 4`.**

At the listed discriminants Gross's Proposition 6.4 is a kernel check in the corpus
(`GrossPrime.Q89`), so the statements there have no hypothesis
(`birchSwinnertonDyer_89_<D>_iff`); the values agree with PARI's `#Ш_an` at every row of
`scripts/numerics/corners/sha_amplitude/sha_amplitude_table.tsv`.

**Corners** (`birchSwinnertonDyer_corner89_iff`): if the embeddings of `O_D` all land in one class
`c` and Eichler's relation `Σ e_i u/(2w_i) = h(D)` holds, then `t_D u = 2 ψ_c w_c h(D)`
(`corner_amplitude`) and the quotient is `(ψ_c w_c h(D)/u)²`. The instances `corner89_<D>` are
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

namespace TauTrack.Corners.ShaAmplitude.Level89

open TauTrack.Level89
open TauTrack.TernarySplit.Q89 (psi89_0 w89 latAll89)
open TauTrack.GrossPrime.Q89 (emb89)

/-- **Gross's amplitude at level 89**: `t_D = Σ_i ψ_i e_i(D)`. -/
noncomputable def amp89 (D : ℤ) : ℤ := ∑ i, psi89_0 i * (emb89 D i : ℤ)

theorem Δ_curve89_eq : curve89.Δ = -((89 ^ 2 : ℕ) : ℤ) := by
  rw [Δ_curve89]; norm_num

/-- `p⁶ ∤ Δ(89b1) = −89^2`. -/
theorem not_pow_six_dvd_Δ_curve89 (p : ℤ) (hp : Prime p) : ¬ p ^ 6 ∣ curve89.Δ :=
  not_pow_six_dvd_of_eq_pow (N := 89) (by norm_num) (a := 2) (by norm_num)
    (Or.inr Δ_curve89_eq) p hp

theorem baseChange_twist89 (t n : ℤ) :
    (curve89.quadraticTwistOf t n).baseChange ℚ = E89Q.quadraticTwistOf (t : ℚ) (n : ℚ) := by
  rw [baseChange_quadraticTwistOf]
  rfl

/-- **Every odd squarefree twist model of `89b1` is globally minimal.** -/
theorem isGlobalMinimal_twist89 {t n : ℤ} [(E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hD : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ t ^ 2 - 4 * n) :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have : ((curve89.quadraticTwistOf t n).baseChange ℚ).IsElliptic := by
    rw [baseChange_twist89]; infer_instance
  have h := isGlobalMinimal_quadraticTwistOf curve89 hD not_pow_six_dvd_Δ_curve89
  convert h using 1
  rw [one_smul, baseChange_twist89]

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem frobeniusTrace_two_twist89_zero :
    ((curve89.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (curve89.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

theorem frobeniusTrace_two_twist89_one :
    ((curve89.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(curve89.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- `89 ∤ D` when `χ_D(89) = −1`. -/
theorem not_dvd_of_chiD_89 {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hχ : chiD hD (89 : ZMod D.natAbs) = -1) : ¬ ((89 : ℕ) : ℤ) ∣ D := by
  intro h
  have h0 := chiZ_eq_zero hD (p := 89) (by norm_num) h
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hχ
  have e : ((89 : ℕ) : ZMod D.natAbs) = 89 := by norm_num
  simp only [chiZ, e] at h0
  rw [h0] at hχ
  norm_num at hχ

/-- **`aₙ(E^D) = χ_D(n) aₙ(89b1)` for every odd fundamental `D` prime to `89`.** -/
theorem LFunction_twist89 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ ((89 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((curve89.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (curve89.baseChange ℚ).LFunction m :=
  LFunction_twist_odd curve89 hD (not_sq_dvd_of_isFundamentalDiscr hD hodd) (N := 89)
    (by norm_num) hN htn
    (fun p hp h ↦ by
      rw [Δ_curve89]
      exact TauTrack.S56.not_natCast_dvd_of_natAbs_eq_pow (n := 2) hp (by norm_num) h (by norm_num))
    (by rw [Δ_curve89]; norm_num) (by rw [Δ_curve89]; norm_num)
    (frobeniusTrace_two_twist curve89 hD htn (Level11.odd_t_of_mod_four htn hodd)
      frobeniusTrace_two_twist89_zero frobeniusTrace_two_twist89_one) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(f)`**: the coefficients of `f ⊗ χ_D`. -/
theorem hcoeff_twist89 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ ((89 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).LFunction m : ℂ) =
      chiD hD m * (UpperHalfPlane.qExpansion 1 cusp89).coeff m := by
  rw [← baseChange_twist89]
  exact hcoeff_twist_odd hD (fun k ↦ modularity_E89Q k) (LFunction_twist89 hD hodd hN htn) m

/-- **The package at `89b1`**: Gross's formula (`gross_formula_89`, given Prop. 6.4 for `c_D`),
the Petersson identity (`petersson89`), `deg φ = 5`, `#tors = 2`,
`L(E, 1) = 1 / 2 · Ω`, and the period relation for any minimalising `C`. -/
noncomputable def inputs89 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (TauTrack.GrossPrime.grossPoint w89 (emb89 D)))
    {t n : ℚ} (htn : t ^ 2 - 4 * n = D) [(E89Q.quadraticTwistOf t n).IsElliptic]
    {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E89Q.quadraticTwistOf t n)) :
    GrossTwistInputs where
  r := Real.sqrt (D.natAbs : ℝ)
  Lf := ModularForm.L two_pos cusp89 1
  LD := ModularForm.L two_pos (twistChiD 89 hD_fund cusp89) 1
  pet := peterssonInnerCosetsMF cusp89 (CuspForm.toModularFormₗ cusp89)
  Ω := E89Q.minimalRealPeriod
  Ωm := negOnePeriod (E89Q.baseChange ℝ)
  ΩD := (E89Q.quadraticTwistOf t n).minimalRealPeriod
  t := amp89 D
  P := 10
  deg := 5
  tors := 2
  QE := 1 / 2
  u := |((C.u : ℚ) : ℝ)|
  r_pos := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne)
  Ω_ne := E89Q.minimalRealPeriod_pos.ne'
  QE_ne := by norm_num
  deg_ne := by norm_num
  tors_ne := by norm_num
  u_pos := abs_pos.mpr (by exact_mod_cast C.u.ne_zero)
  gross := by
    rw [TauTrack.GrossPrime.Q89.gross_formula_89 hD_neg hD_fund hχ hP, amp89]
    push_cast
    rfl
  petersson := by
    have h := petersson89
    push_cast at h ⊢
    exact h
  mestre := rfl
  bsd_E := by
    rw [L_cusp89_one]
    push_cast
    ring
  period := by
    have hDℚ : t ^ 2 - 4 * n < 0 := by rw [htn]; exact_mod_cast hD_neg
    have h2 := sqrt_mul_minimalRealPeriod_quadraticTwistOf E89Q hDℚ hC
    have harg : -((t : ℝ) ^ 2 - 4 * n) = (D.natAbs : ℝ) := by
      have : ((t : ℝ) ^ 2 - 4 * n) = (D : ℝ) := by exact_mod_cast htn
      rw [this, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hD_neg)]
    rwa [harg] at h2

/-- With the minimal model `C = 1`: `κ_E t_D² λ(D) = t_D²/4`. -/
theorem kappa_t_sq_lambda_inputs89 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (TauTrack.GrossPrime.grossPoint w89 (emb89 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E89Q.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    let G := inputs89 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    G.kappa * G.t ^ 2 * G.lambda = (amp89 D : ℝ) ^ 2 / 4 := by
  simp only [inputs89, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

/-- **The rank-zero twist datum of `89b1 ⊗ χ_D`** for odd `D` with `t_D ≠ 0`. -/
noncomputable def analytic89 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (TauTrack.GrossPrime.grossPoint w89 (emb89 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp89 D ≠ 0) : AnalyticRankZeroTwist where
  N := 89
  f := cusp89
  D := D
  hD := hD_fund
  hL := by
    have hC := isGlobalMinimal_twist89 (t := t) (n := n)
      (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
    set G := inputs89 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    have hval : G.kappa * G.t ^ 2 * G.lambda = (amp89 D : ℝ) ^ 2 / 4 :=
      kappa_t_sq_lambda_inputs89 hD_neg hD_fund hχ hP htn hC
    have h := G.L_twist_eq
    have e : (G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ) = (((amp89 D : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hval]
      push_cast
      ring
    rw [e] at h
    change ModularForm.L two_pos (twistChiD 89 hD_fund cusp89) 1 = _ at h
    rw [h]
    have hΩ : ((G.ΩD : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod_pos.ne'
    have hm' : ((amp89 D : ℝ) ^ 2 / 4 : ℝ) ≠ 0 := by
      have : (amp89 D : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    exact mul_ne_zero hΩ (by exact_mod_cast hm')
  E := E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)
  hcoeff := hcoeff_twist89 hD_fund hodd (not_dvd_of_chiD_89 hD_fund hχ) htn

/-- **Tate's side of `89b1 ⊗ χ_D`, for every odd `D`, given Gross's Proposition 6.4 for `c_D`.**
For every odd negative fundamental `D` with `χ_D(89) = −1` and `t_D ≠ 0`, and every `t, n ∈ ℤ`
with `t² − 4n = D`: BSD for `E^D` with `Ш` finite holds exactly when `rank E^D(ℚ) = 0`, `Ш` is
finite and `#Ш · ∏ c_p / #tors² = t_D²/4`.

The hypothesis `hP` is Gross's Proposition 6.4 (B. Gross, *Heights and the special values of
L-series*, 1987) for the Gross point `c_D`: the height form of `c_D` is the trace of
`Θ_K · V_N Θ_K`. It is a kernel check at each listed `D` (`GrossPrime.Q89`). -/
theorem birchSwinnertonDyer_twist89_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (TauTrack.GrossPrime.grossPoint w89 (emb89 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp89 D ≠ 0) :
    (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (amp89 D : ℝ) ^ 2 / 4 := by
  have hC := isGlobalMinimal_twist89 (t := t) (n := n)
    (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
  set G := inputs89 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (amp89 D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs89 hD_neg hD_fund hχ hP htn hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic89 hD_neg hD_fund hodd hχ hP htn hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mpr hs

theorem isElliptic_twist89 {t n : ℤ} (h : t ^ 2 - 4 * n ≠ 0) :
    (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by exact_mod_cast h)

/-! #### The corner theorem -/

/-- **The corner factor at level 89.** If the embeddings of `O_D` all land in the class `c` and
Eichler's relation `Σ_i e_i u/(2w_i) = h` holds, then `t_D · u = 2 ψ_c w_c h`
(`corner_amplitude`). -/
theorem amp89_mul_of_corner {D : ℤ} {u h : ℕ} (c : Fin 8) (hsupp : ∀ i, i ≠ c → emb89 D i = 0)
    (heich : ∑ i, (emb89 D i : ℚ) * u / (2 * w89 i) = h) :
    (amp89 D : ℚ) * u = 2 * psi89_0 c * w89 c * h :=
  corner_amplitude psi89_0 w89 (emb89 D) u h c (by fin_cases c <;> decide) hsupp heich

/-- **The corner class enters the BSD quotient as `(ψ_c w_c h/u)²`** at level 89: for odd `D`
with `χ_D(89) = −1`, Prop. 6.4 for `c_D`, Gross's point on the class `c` with `ψ_c ≠ 0`, Eichler's
relation (M. Eichler, 1955; B. Gross, 1987, §1) and `h ≠ 0`, BSD for `89b1 ⊗ χ_D` with `Ш` finite
holds exactly when `rank = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = (ψ_c w_c h/u)²`. -/
theorem birchSwinnertonDyer_corner89_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (TauTrack.GrossPrime.grossPoint w89 (emb89 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    {u h : ℕ} (hu : u ≠ 0) (c : Fin 8) (hψ : psi89_0 c ≠ 0) (hh : h ≠ 0)
    (hsupp : ∀ i, i ≠ c → emb89 D i = 0)
    (heich : ∑ i, (emb89 D i : ℚ) * u / (2 * w89 i) = h) :
    (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E89Q.quadraticTwistOf (t : ℚ) (n : ℚ)) =
            (((psi89_0 c * w89 c * h : ℤ) : ℝ) / u) ^ 2 := by
  have hm := amp89_mul_of_corner c hsupp heich
  have hw : (w89 c : ℚ) ≠ 0 := by exact_mod_cast (by fin_cases c <;> decide : w89 c ≠ 0)
  have hm0 : amp89 D ≠ 0 := by
    intro h0
    rw [h0] at hm
    have hψ' : (psi89_0 c : ℚ) ≠ 0 := by exact_mod_cast hψ
    have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh
    have : (2 : ℚ) * psi89_0 c * w89 c * h ≠ 0 := by positivity
    push_cast at hm
    exact this (by linarith)
  have hval : (amp89 D : ℝ) ^ 2 / 4 = (((psi89_0 c * w89 c * h : ℤ) : ℝ) / u) ^ 2 := by
    have hmR : (amp89 D : ℝ) * u = 2 * psi89_0 c * w89 c * h := by exact_mod_cast hm
    have hmr : (amp89 D : ℝ) = 2 * psi89_0 c * w89 c * h / u := by
      rw [eq_div_iff (by exact_mod_cast hu)]; exact hmR
    rw [hmr]
    push_cast
    ring
  rw [← hval]
  exact birchSwinnertonDyer_twist89_iff hD_neg hD_fund hodd hχ hP htn hm0

/-! #### The listed discriminants -/

instance isElliptic_twist89_neg_three : (E89Q.quadraticTwistOf 1 1).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_neg_three : amp89 (-3) = 2 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_neg_three]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-3}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_89_neg_three_iff :
    (E89Q.quadraticTwistOf 1 1).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 1).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 1).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 1).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 1) = 1 := by
  have := isElliptic_twist89 (t := 1) (n := 1) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -3) (by norm_num) TauTrack.GrossPrime.isFundamentalDiscr_neg_three (by norm_num)
    (by simpa using TauTrack.GrossPrime.chiD_neg_three_of_mod (M := 89) (by norm_num)) TauTrack.GrossPrime.Q89.prop64_89_neg_three (t := 1) (n := 1) (by norm_num)
    (by rw [amp89_neg_three]; norm_num)
  rw [amp89_neg_three] at h
  norm_num at h
  simpa using h

instance isElliptic_twist89_m7 : (E89Q.quadraticTwistOf 1 2).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_m7 : amp89 (-7) = -2 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_m7]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-7}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_89_m7_iff :
    (E89Q.quadraticTwistOf 1 2).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 2).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 2).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 2).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 2) = 1 := by
  have := isElliptic_twist89 (t := 1) (n := 2) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -7) (by norm_num) TauTrack.GrossPrime.Q89.fund_m7 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m7) TauTrack.GrossPrime.Q89.prop64_89_m7 (t := 1) (n := 2) (by norm_num)
    (by rw [amp89_m7]; norm_num)
  rw [amp89_m7] at h
  norm_num at h
  simpa using h

instance isElliptic_twist89_m19 : (E89Q.quadraticTwistOf 1 5).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_m19 : amp89 (-19) = -2 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_m19]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-19}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_89_m19_iff :
    (E89Q.quadraticTwistOf 1 5).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 5).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 5).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 5).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 5) = 1 := by
  have := isElliptic_twist89 (t := 1) (n := 5) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -19) (by norm_num) TauTrack.GrossPrime.Q89.fund_m19 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m19) TauTrack.GrossPrime.Q89.prop64_89_m19 (t := 1) (n := 5) (by norm_num)
    (by rw [amp89_m19]; norm_num)
  rw [amp89_m19] at h
  norm_num at h
  simpa using h

instance isElliptic_twist89_m23 : (E89Q.quadraticTwistOf 1 6).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_m23 : amp89 (-23) = -6 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_m23]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-23}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 9` (`t_D = -6`). -/
theorem birchSwinnertonDyer_89_m23_iff :
    (E89Q.quadraticTwistOf 1 6).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 6).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 6).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 6).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 6) = 9 := by
  have := isElliptic_twist89 (t := 1) (n := 6) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -23) (by norm_num) TauTrack.GrossPrime.Q89.fund_m23 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m23) TauTrack.GrossPrime.Q89.prop64_89_m23 (t := 1) (n := 6) (by norm_num)
    (by rw [amp89_m23]; norm_num)
  rw [amp89_m23] at h
  norm_num at h
  simpa using h

instance isElliptic_twist89_m31 : (E89Q.quadraticTwistOf 1 8).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_m31 : amp89 (-31) = -2 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_m31]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-31}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_89_m31_iff :
    (E89Q.quadraticTwistOf 1 8).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 8).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 8).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 8).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 8) = 1 := by
  have := isElliptic_twist89 (t := 1) (n := 8) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -31) (by norm_num) TauTrack.GrossPrime.Q89.fund_m31 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m31) TauTrack.GrossPrime.Q89.prop64_89_m31 (t := 1) (n := 8) (by norm_num)
    (by rw [amp89_m31]; norm_num)
  rw [amp89_m31] at h
  norm_num at h
  simpa using h

instance isElliptic_twist89_m43 : (E89Q.quadraticTwistOf 1 11).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_m43 : amp89 (-43) = 2 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_m43]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-43}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_89_m43_iff :
    (E89Q.quadraticTwistOf 1 11).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 11).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 11).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 11).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 11) = 1 := by
  have := isElliptic_twist89 (t := 1) (n := 11) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -43) (by norm_num) TauTrack.GrossPrime.Q89.fund_m43 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m43) TauTrack.GrossPrime.Q89.prop64_89_m43 (t := 1) (n := 11) (by norm_num)
    (by rw [amp89_m43]; norm_num)
  rw [amp89_m43] at h
  norm_num at h
  simpa using h

instance isElliptic_twist89_m59 : (E89Q.quadraticTwistOf 1 15).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_m59 : amp89 (-59) = -2 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_m59]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-59}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_89_m59_iff :
    (E89Q.quadraticTwistOf 1 15).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 15).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 15).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 15).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 15) = 1 := by
  have := isElliptic_twist89 (t := 1) (n := 15) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -59) (by norm_num) TauTrack.GrossPrime.Q89.fund_m59 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m59) TauTrack.GrossPrime.Q89.prop64_89_m59 (t := 1) (n := 15) (by norm_num)
    (by rw [amp89_m59]; norm_num)
  rw [amp89_m59] at h
  norm_num at h
  simpa using h

instance isElliptic_twist89_m83 : (E89Q.quadraticTwistOf 1 21).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_m83 : amp89 (-83) = -6 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_m83]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-83}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 9` (`t_D = -6`). -/
theorem birchSwinnertonDyer_89_m83_iff :
    (E89Q.quadraticTwistOf 1 21).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 21).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 21).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 21).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 21) = 9 := by
  have := isElliptic_twist89 (t := 1) (n := 21) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -83) (by norm_num) TauTrack.GrossPrime.Q89.fund_m83 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m83) TauTrack.GrossPrime.Q89.prop64_89_m83 (t := 1) (n := 21) (by norm_num)
    (by rw [amp89_m83]; norm_num)
  rw [amp89_m83] at h
  norm_num at h
  simpa using h

instance isElliptic_twist89_m103 : (E89Q.quadraticTwistOf 1 26).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_m103 : amp89 (-103) = 2 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_m103]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-103}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_89_m103_iff :
    (E89Q.quadraticTwistOf 1 26).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 26).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 26).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 26).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 26) = 1 := by
  have := isElliptic_twist89 (t := 1) (n := 26) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -103) (by norm_num) TauTrack.GrossPrime.Q89.fund_m103 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m103) TauTrack.GrossPrime.Q89.prop64_89_m103 (t := 1) (n := 26) (by norm_num)
    (by rw [amp89_m103]; norm_num)
  rw [amp89_m103] at h
  norm_num at h
  simpa using h

instance isElliptic_twist89_m127 : (E89Q.quadraticTwistOf 1 32).IsElliptic :=
  E89Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp89_m127 : amp89 (-127) = 6 := by
  rw [amp89, TauTrack.GrossPrime.Q89.emb89_m127]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`89b1 ⊗ χ_{-127}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 9` (`t_D = 6`). -/
theorem birchSwinnertonDyer_89_m127_iff :
    (E89Q.quadraticTwistOf 1 32).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 32).sha ↔
      Module.finrank ℤ (E89Q.quadraticTwistOf 1 32).toAffine.Point = 0 ∧
        ∃ _ : Finite (E89Q.quadraticTwistOf 1 32).sha,
          shaQuotient (E89Q.quadraticTwistOf 1 32) = 9 := by
  have := isElliptic_twist89 (t := 1) (n := 32) (by norm_num)
  have h := birchSwinnertonDyer_twist89_iff (D := -127) (by norm_num) TauTrack.GrossPrime.Q89.fund_m127 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m127) TauTrack.GrossPrime.Q89.prop64_89_m127 (t := 1) (n := 32) (by norm_num)
    (by rw [amp89_m127]; norm_num)
  rw [amp89_m127] at h
  norm_num at h
  simpa using h

/-! #### Corner instances -/

set_option linter.concreteInstances false in
/-- **The corner at `89b1`, `D = -3`**: `e(-3)` sits on the class `0` (`ψ = 1`, `w = 3`),
`h(-3) = 1`, `u = 3`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner89_neg_three :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-3) = 1 ∧
      ((E89Q.quadraticTwistOf 1 1).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 1).sha ↔
        Module.finrank ℤ (E89Q.quadraticTwistOf 1 1).toAffine.Point = 0 ∧
          ∃ _ : Finite (E89Q.quadraticTwistOf 1 1).sha,
            shaQuotient (E89Q.quadraticTwistOf 1 1) =
              (((psi89_0 0 * w89 0 * 1 : ℤ) : ℝ) / 3) ^ 2) := by
  have := isElliptic_twist89 (t := 1) (n := 1) (by norm_num)
  refine ⟨TauTrack.Corners.ShaAmplitude.Level11.classNo_m3, ?_⟩
  have h := birchSwinnertonDyer_corner89_iff (D := -3) (by norm_num) TauTrack.GrossPrime.isFundamentalDiscr_neg_three (by norm_num)
    (by simpa using TauTrack.GrossPrime.chiD_neg_three_of_mod (M := 89) (by norm_num)) TauTrack.GrossPrime.Q89.prop64_89_neg_three (t := 1) (n := 1) (by norm_num)
    (u := 3) (h := 1) (by norm_num) (0 : Fin 8) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q89.emb89_neg_three]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q89.emb89_neg_three]; norm_num [Fin.sum_univ_succ, w89])
  simpa using h

set_option linter.concreteInstances false in
/-- **The corner at `89b1`, `D = -7`**: `e(-7)` sits on the class `7` (`ψ = -1`, `w = 1`),
`h(-7) = 1`, `u = 1`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner89_m7 :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-7) = 1 ∧
      ((E89Q.quadraticTwistOf 1 2).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 2).sha ↔
        Module.finrank ℤ (E89Q.quadraticTwistOf 1 2).toAffine.Point = 0 ∧
          ∃ _ : Finite (E89Q.quadraticTwistOf 1 2).sha,
            shaQuotient (E89Q.quadraticTwistOf 1 2) =
              (((psi89_0 7 * w89 7 * 1 : ℤ) : ℝ) / 1) ^ 2) := by
  have := isElliptic_twist89 (t := 1) (n := 2) (by norm_num)
  refine ⟨(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo (-7) = 1), ?_⟩
  have h := birchSwinnertonDyer_corner89_iff (D := -7) (by norm_num) TauTrack.GrossPrime.Q89.fund_m7 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m7) TauTrack.GrossPrime.Q89.prop64_89_m7 (t := 1) (n := 2) (by norm_num)
    (u := 1) (h := 1) (by norm_num) (7 : Fin 8) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q89.emb89_m7]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q89.emb89_m7]; norm_num [Fin.sum_univ_succ, w89])
  simpa using h

set_option linter.concreteInstances false in
/-- **The corner at `89b1`, `D = -19`**: `e(-19)` sits on the class `4` (`ψ = -1`, `w = 1`),
`h(-19) = 1`, `u = 1`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner89_m19 :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-19) = 1 ∧
      ((E89Q.quadraticTwistOf 1 5).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 5).sha ↔
        Module.finrank ℤ (E89Q.quadraticTwistOf 1 5).toAffine.Point = 0 ∧
          ∃ _ : Finite (E89Q.quadraticTwistOf 1 5).sha,
            shaQuotient (E89Q.quadraticTwistOf 1 5) =
              (((psi89_0 4 * w89 4 * 1 : ℤ) : ℝ) / 1) ^ 2) := by
  have := isElliptic_twist89 (t := 1) (n := 5) (by norm_num)
  refine ⟨(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo (-19) = 1), ?_⟩
  have h := birchSwinnertonDyer_corner89_iff (D := -19) (by norm_num) TauTrack.GrossPrime.Q89.fund_m19 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m19) TauTrack.GrossPrime.Q89.prop64_89_m19 (t := 1) (n := 5) (by norm_num)
    (u := 1) (h := 1) (by norm_num) (4 : Fin 8) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q89.emb89_m19]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q89.emb89_m19]; norm_num [Fin.sum_univ_succ, w89])
  simpa using h

set_option linter.concreteInstances false in
/-- **The corner at `89b1`, `D = -43`**: `e(-43)` sits on the class `5` (`ψ = 1`, `w = 1`),
`h(-43) = 1`, `u = 1`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner89_m43 :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-43) = 1 ∧
      ((E89Q.quadraticTwistOf 1 11).BirchSwinnertonDyer ∧ Finite (E89Q.quadraticTwistOf 1 11).sha ↔
        Module.finrank ℤ (E89Q.quadraticTwistOf 1 11).toAffine.Point = 0 ∧
          ∃ _ : Finite (E89Q.quadraticTwistOf 1 11).sha,
            shaQuotient (E89Q.quadraticTwistOf 1 11) =
              (((psi89_0 5 * w89 5 * 1 : ℤ) : ℝ) / 1) ^ 2) := by
  have := isElliptic_twist89 (t := 1) (n := 11) (by norm_num)
  refine ⟨(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo (-43) = 1), ?_⟩
  have h := birchSwinnertonDyer_corner89_iff (D := -43) (by norm_num) TauTrack.GrossPrime.Q89.fund_m43 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q89.chi89_m43) TauTrack.GrossPrime.Q89.prop64_89_m43 (t := 1) (n := 11) (by norm_num)
    (u := 1) (h := 1) (by norm_num) (5 : Fin 8) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q89.emb89_m43]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q89.emb89_m43]; norm_num [Fin.sum_univ_succ, w89])
  simpa using h

end TauTrack.Corners.ShaAmplitude.Level89
