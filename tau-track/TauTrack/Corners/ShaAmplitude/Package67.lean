/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Petersson67
public import TauTrack.Corners.ShaAmplitude.Package1719
public import TauTrack.GrossPrime.Q67GrossPrimeD
public import TauTrack.GrossPrime.Q67GrossSmall
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic

/-!
# The squared-amplitude identity at `67a1`

For `E = 67a1` (`deg φ = 5`, `#E(ℚ)_tors = 1`, `L(E, 1)/Ω = 1`, `⟨ψ, ψ⟩ = 5`) and
every odd negative fundamental discriminant `D` with `χ_D(67) = −1`, the five inputs of
`GrossTwistInputs` are proved, Gross's Proposition 6.4 for the Gross point `c_D`
(`GrossPrime.GrossProp64`) being the only hypothesis:

1. Gross's formula `GrossPrime.Q67.gross_formula_67`, amplitude `t_D = Σ ψ_i e_i(D)` (`amp67`);
2. the Petersson identity `8π² ⟨f, f⟩ = 5 · Ω Ω⁻` (`Petersson67`, no hypothesis);
3. `⟨ψ, ψ⟩ = deg φ · #tors`: `5 = 5 · 1`;
4. `L(E, 1) = 1 · Ω` (`Petersson67.L_cusp67_one`);
5. the period relation for the twist model, which is globally minimal (`isGlobalMinimal_twist67`).

So `κ_E = λ(D) = 1/2` and (`birchSwinnertonDyer_twist67_iff`)

  **BSD for `E^D` with `Ш` finite ⟺ `rank E^D(ℚ) = 0`, `Ш` finite and
  `#Ш · ∏ c_p / #tors² = t_D² / 4`.**

At the listed discriminants Gross's Proposition 6.4 is a kernel check in the corpus
(`GrossPrime.Q67`), so the statements there have no hypothesis
(`birchSwinnertonDyer_67_<D>_iff`); the values agree with PARI's `#Ш_an` at every row of
`scripts/numerics/corners/sha_amplitude/sha_amplitude_table.tsv`.

**Corners** (`birchSwinnertonDyer_corner67_iff`): if the embeddings of `O_D` all land in one class
`c` and Eichler's relation `Σ e_i u/(2w_i) = h(D)` holds, then `t_D u = 2 ψ_c w_c h(D)`
(`corner_amplitude`) and the quotient is `(ψ_c w_c h(D)/u)²`. The instances `corner67_<D>` are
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

namespace TauTrack.Corners.ShaAmplitude.Level67

open TauTrack.Level67
open TauTrack.TernarySplit.Q67 (psi67_0 w67 latAll67)
open TauTrack.GrossPrime.Q67 (emb67)

/-- **Gross's amplitude at level 67**: `t_D = Σ_i ψ_i e_i(D)`. -/
noncomputable def amp67 (D : ℤ) : ℤ := ∑ i, psi67_0 i * (emb67 D i : ℤ)

theorem Δ_curve67a1_eq : curve67a1.Δ = -((67 ^ 1 : ℕ) : ℤ) := by
  rw [Δ_curve67a1]; norm_num

/-- `p⁶ ∤ Δ(67a1) = −67^1`. -/
theorem not_pow_six_dvd_Δ_curve67a1 (p : ℤ) (hp : Prime p) : ¬ p ^ 6 ∣ curve67a1.Δ :=
  not_pow_six_dvd_of_eq_pow (N := 67) (by norm_num) (a := 1) (by norm_num)
    (Or.inr Δ_curve67a1_eq) p hp

theorem baseChange_twist67 (t n : ℤ) :
    (curve67a1.quadraticTwistOf t n).baseChange ℚ = E67Q.quadraticTwistOf (t : ℚ) (n : ℚ) := by
  rw [baseChange_quadraticTwistOf]
  rfl

/-- **Every odd squarefree twist model of `67a1` is globally minimal.** -/
theorem isGlobalMinimal_twist67 {t n : ℤ} [(E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hD : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ t ^ 2 - 4 * n) :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have : ((curve67a1.quadraticTwistOf t n).baseChange ℚ).IsElliptic := by
    rw [baseChange_twist67]; infer_instance
  have h := isGlobalMinimal_quadraticTwistOf curve67a1 hD not_pow_six_dvd_Δ_curve67a1
  convert h using 1
  rw [one_smul, baseChange_twist67]

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem frobeniusTrace_two_twist67_zero :
    ((curve67a1.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (curve67a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

theorem frobeniusTrace_two_twist67_one :
    ((curve67a1.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(curve67a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- `67 ∤ D` when `χ_D(67) = −1`. -/
theorem not_dvd_of_chiD_67 {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hχ : chiD hD (67 : ZMod D.natAbs) = -1) : ¬ ((67 : ℕ) : ℤ) ∣ D := by
  intro h
  have h0 := chiZ_eq_zero hD (p := 67) (by norm_num) h
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hχ
  have e : ((67 : ℕ) : ZMod D.natAbs) = 67 := by norm_num
  simp only [chiZ, e] at h0
  rw [h0] at hχ
  norm_num at hχ

/-- **`aₙ(E^D) = χ_D(n) aₙ(67a1)` for every odd fundamental `D` prime to `67`.** -/
theorem LFunction_twist67 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ ((67 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((curve67a1.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (curve67a1.baseChange ℚ).LFunction m :=
  LFunction_twist_odd curve67a1 hD (not_sq_dvd_of_isFundamentalDiscr hD hodd) (N := 67)
    (by norm_num) hN htn
    (fun p hp h ↦ by
      rw [Δ_curve67a1]
      exact TauTrack.S56.not_natCast_dvd_of_natAbs_eq_pow (n := 1) hp (by norm_num) h (by norm_num))
    (by rw [Δ_curve67a1]; norm_num) (by rw [Δ_curve67a1]; norm_num)
    (frobeniusTrace_two_twist curve67a1 hD htn (Level11.odd_t_of_mod_four htn hodd)
      frobeniusTrace_two_twist67_zero frobeniusTrace_two_twist67_one) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(f)`**: the coefficients of `f ⊗ χ_D`. -/
theorem hcoeff_twist67 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ ((67 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).LFunction m : ℂ) =
      chiD hD m * (UpperHalfPlane.qExpansion 1 cusp67).coeff m := by
  rw [← baseChange_twist67]
  exact hcoeff_twist_odd hD (fun k ↦ modularity_E67Q k) (LFunction_twist67 hD hodd hN htn) m

/-- **The package at `67a1`**: Gross's formula (`gross_formula_67`, given Prop. 6.4 for `c_D`),
the Petersson identity (`petersson67`), `deg φ = 5`, `#tors = 1`,
`L(E, 1) = 1 · Ω`, and the period relation for any minimalising `C`. -/
noncomputable def inputs67 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 67 latAll67 hD_fund (TauTrack.GrossPrime.grossPoint w67 (emb67 D)))
    {t n : ℚ} (htn : t ^ 2 - 4 * n = D) [(E67Q.quadraticTwistOf t n).IsElliptic]
    {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E67Q.quadraticTwistOf t n)) :
    GrossTwistInputs where
  r := Real.sqrt (D.natAbs : ℝ)
  Lf := ModularForm.L two_pos cusp67 1
  LD := ModularForm.L two_pos (twistChiD 67 hD_fund cusp67) 1
  pet := peterssonInnerCosetsMF cusp67 (CuspForm.toModularFormₗ cusp67)
  Ω := E67Q.minimalRealPeriod
  Ωm := negOnePeriod (E67Q.baseChange ℝ)
  ΩD := (E67Q.quadraticTwistOf t n).minimalRealPeriod
  t := amp67 D
  P := 5
  deg := 5
  tors := 1
  QE := 1
  u := |((C.u : ℚ) : ℝ)|
  r_pos := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne)
  Ω_ne := E67Q.minimalRealPeriod_pos.ne'
  QE_ne := by norm_num
  deg_ne := by norm_num
  tors_ne := by norm_num
  u_pos := abs_pos.mpr (by exact_mod_cast C.u.ne_zero)
  gross := by
    rw [TauTrack.GrossPrime.Q67.gross_formula_67 hD_neg hD_fund hχ hP, amp67]
    push_cast
    rfl
  petersson := by
    have h := petersson67
    push_cast at h ⊢
    exact h
  mestre := rfl
  bsd_E := by
    rw [L_cusp67_one]
    push_cast
    ring
  period := by
    have hDℚ : t ^ 2 - 4 * n < 0 := by rw [htn]; exact_mod_cast hD_neg
    have h2 := sqrt_mul_minimalRealPeriod_quadraticTwistOf E67Q hDℚ hC
    have harg : -((t : ℝ) ^ 2 - 4 * n) = (D.natAbs : ℝ) := by
      have : ((t : ℝ) ^ 2 - 4 * n) = (D : ℝ) := by exact_mod_cast htn
      rw [this, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hD_neg)]
    rwa [harg] at h2

/-- With the minimal model `C = 1`: `κ_E t_D² λ(D) = t_D²/4`. -/
theorem kappa_t_sq_lambda_inputs67 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 67 latAll67 hD_fund (TauTrack.GrossPrime.grossPoint w67 (emb67 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E67Q.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    let G := inputs67 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    G.kappa * G.t ^ 2 * G.lambda = (amp67 D : ℝ) ^ 2 / 4 := by
  simp only [inputs67, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

/-- **The rank-zero twist datum of `67a1 ⊗ χ_D`** for odd `D` with `t_D ≠ 0`. -/
noncomputable def analytic67 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 67 latAll67 hD_fund (TauTrack.GrossPrime.grossPoint w67 (emb67 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp67 D ≠ 0) : AnalyticRankZeroTwist where
  N := 67
  f := cusp67
  D := D
  hD := hD_fund
  hL := by
    have hC := isGlobalMinimal_twist67 (t := t) (n := n)
      (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
    set G := inputs67 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    have hval : G.kappa * G.t ^ 2 * G.lambda = (amp67 D : ℝ) ^ 2 / 4 :=
      kappa_t_sq_lambda_inputs67 hD_neg hD_fund hχ hP htn hC
    have h := G.L_twist_eq
    have e : (G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ) = (((amp67 D : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hval]
      push_cast
      ring
    rw [e] at h
    change ModularForm.L two_pos (twistChiD 67 hD_fund cusp67) 1 = _ at h
    rw [h]
    have hΩ : ((G.ΩD : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod_pos.ne'
    have hm' : ((amp67 D : ℝ) ^ 2 / 4 : ℝ) ≠ 0 := by
      have : (amp67 D : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    exact mul_ne_zero hΩ (by exact_mod_cast hm')
  E := E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)
  hcoeff := hcoeff_twist67 hD_fund hodd (not_dvd_of_chiD_67 hD_fund hχ) htn

/-- **Tate's side of `67a1 ⊗ χ_D`, for every odd `D`, given Gross's Proposition 6.4 for `c_D`.**
For every odd negative fundamental `D` with `χ_D(67) = −1` and `t_D ≠ 0`, and every `t, n ∈ ℤ`
with `t² − 4n = D`: BSD for `E^D` with `Ш` finite holds exactly when `rank E^D(ℚ) = 0`, `Ш` is
finite and `#Ш · ∏ c_p / #tors² = t_D²/4`.

The hypothesis `hP` is Gross's Proposition 6.4 (B. Gross, *Heights and the special values of
L-series*, 1987) for the Gross point `c_D`: the height form of `c_D` is the trace of
`Θ_K · V_N Θ_K`. It is a kernel check at each listed `D` (`GrossPrime.Q67`). -/
theorem birchSwinnertonDyer_twist67_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 67 latAll67 hD_fund (TauTrack.GrossPrime.grossPoint w67 (emb67 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp67 D ≠ 0) :
    (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (amp67 D : ℝ) ^ 2 / 4 := by
  have hC := isGlobalMinimal_twist67 (t := t) (n := n)
    (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
  set G := inputs67 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (amp67 D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs67 hD_neg hD_fund hχ hP htn hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic67 hD_neg hD_fund hodd hχ hP htn hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mpr hs

theorem isElliptic_twist67 {t n : ℤ} (h : t ^ 2 - 4 * n ≠ 0) :
    (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic :=
  E67Q.isElliptic_quadraticTwistOf _ _ (by exact_mod_cast h)

/-! #### The corner theorem -/

/-- **The corner factor at level 67.** If the embeddings of `O_D` all land in the class `c` and
Eichler's relation `Σ_i e_i u/(2w_i) = h` holds, then `t_D · u = 2 ψ_c w_c h`
(`corner_amplitude`). -/
theorem amp67_mul_of_corner {D : ℤ} {u h : ℕ} (c : Fin 6) (hsupp : ∀ i, i ≠ c → emb67 D i = 0)
    (heich : ∑ i, (emb67 D i : ℚ) * u / (2 * w67 i) = h) :
    (amp67 D : ℚ) * u = 2 * psi67_0 c * w67 c * h :=
  corner_amplitude psi67_0 w67 (emb67 D) u h c (by fin_cases c <;> decide) hsupp heich

/-- **The corner class enters the BSD quotient as `(ψ_c w_c h/u)²`** at level 67: for odd `D`
with `χ_D(67) = −1`, Prop. 6.4 for `c_D`, Gross's point on the class `c` with `ψ_c ≠ 0`, Eichler's
relation (M. Eichler, 1955; B. Gross, 1987, §1) and `h ≠ 0`, BSD for `67a1 ⊗ χ_D` with `Ш` finite
holds exactly when `rank = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = (ψ_c w_c h/u)²`. -/
theorem birchSwinnertonDyer_corner67_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 67 latAll67 hD_fund (TauTrack.GrossPrime.grossPoint w67 (emb67 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    {u h : ℕ} (hu : u ≠ 0) (c : Fin 6) (hψ : psi67_0 c ≠ 0) (hh : h ≠ 0)
    (hsupp : ∀ i, i ≠ c → emb67 D i = 0)
    (heich : ∑ i, (emb67 D i : ℚ) * u / (2 * w67 i) = h) :
    (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E67Q.quadraticTwistOf (t : ℚ) (n : ℚ)) =
            (((psi67_0 c * w67 c * h : ℤ) : ℝ) / u) ^ 2 := by
  have hm := amp67_mul_of_corner c hsupp heich
  have hw : (w67 c : ℚ) ≠ 0 := by exact_mod_cast (by fin_cases c <;> decide : w67 c ≠ 0)
  have hm0 : amp67 D ≠ 0 := by
    intro h0
    rw [h0] at hm
    have hψ' : (psi67_0 c : ℚ) ≠ 0 := by exact_mod_cast hψ
    have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh
    have : (2 : ℚ) * psi67_0 c * w67 c * h ≠ 0 := by positivity
    push_cast at hm
    exact this (by linarith)
  have hval : (amp67 D : ℝ) ^ 2 / 4 = (((psi67_0 c * w67 c * h : ℤ) : ℝ) / u) ^ 2 := by
    have hmR : (amp67 D : ℝ) * u = 2 * psi67_0 c * w67 c * h := by exact_mod_cast hm
    have hmr : (amp67 D : ℝ) = 2 * psi67_0 c * w67 c * h / u := by
      rw [eq_div_iff (by exact_mod_cast hu)]; exact hmR
    rw [hmr]
    push_cast
    ring
  rw [← hval]
  exact birchSwinnertonDyer_twist67_iff hD_neg hD_fund hodd hχ hP htn hm0

/-! #### The listed discriminants -/

instance isElliptic_twist67_m19 : (E67Q.quadraticTwistOf 1 5).IsElliptic :=
  E67Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp67_m19 : amp67 (-19) = 2 := by
  rw [amp67, TauTrack.GrossPrime.Q67.emb67_m19]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`67a1 ⊗ χ_{-19}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_67_m19_iff :
    (E67Q.quadraticTwistOf 1 5).BirchSwinnertonDyer ∧ Finite (E67Q.quadraticTwistOf 1 5).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf 1 5).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf 1 5).sha,
          shaQuotient (E67Q.quadraticTwistOf 1 5) = 1 := by
  have := isElliptic_twist67 (t := 1) (n := 5) (by norm_num)
  have h := birchSwinnertonDyer_twist67_iff (D := -19) (by norm_num) TauTrack.GrossPrime.Q67.fund_m19 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q67.chi67_m19) TauTrack.GrossPrime.Q67.prop64_67_m19 (t := 1) (n := 5) (by norm_num)
    (by rw [amp67_m19]; norm_num)
  rw [amp67_m19] at h
  norm_num at h
  simpa using h

instance isElliptic_twist67_m23 : (E67Q.quadraticTwistOf 1 6).IsElliptic :=
  E67Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp67_m23 : amp67 (-23) = 2 := by
  rw [amp67, TauTrack.GrossPrime.Q67.emb67_m23]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`67a1 ⊗ χ_{-23}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_67_m23_iff :
    (E67Q.quadraticTwistOf 1 6).BirchSwinnertonDyer ∧ Finite (E67Q.quadraticTwistOf 1 6).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf 1 6).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf 1 6).sha,
          shaQuotient (E67Q.quadraticTwistOf 1 6) = 1 := by
  have := isElliptic_twist67 (t := 1) (n := 6) (by norm_num)
  have h := birchSwinnertonDyer_twist67_iff (D := -23) (by norm_num) TauTrack.GrossPrime.Q67.fund_m23 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q67.chi67_m23) TauTrack.GrossPrime.Q67.prop64_67_m23 (t := 1) (n := 6) (by norm_num)
    (by rw [amp67_m23]; norm_num)
  rw [amp67_m23] at h
  norm_num at h
  simpa using h

instance isElliptic_twist67_m47 : (E67Q.quadraticTwistOf 1 12).IsElliptic :=
  E67Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp67_m47 : amp67 (-47) = -2 := by
  rw [amp67, TauTrack.GrossPrime.Q67.emb67_m47]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`67a1 ⊗ χ_{-47}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_67_m47_iff :
    (E67Q.quadraticTwistOf 1 12).BirchSwinnertonDyer ∧ Finite (E67Q.quadraticTwistOf 1 12).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf 1 12).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf 1 12).sha,
          shaQuotient (E67Q.quadraticTwistOf 1 12) = 1 := by
  have := isElliptic_twist67 (t := 1) (n := 12) (by norm_num)
  have h := birchSwinnertonDyer_twist67_iff (D := -47) (by norm_num) TauTrack.GrossPrime.Q67.fund_m47 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q67.chi67_m47) TauTrack.GrossPrime.Q67.prop64_67_m47 (t := 1) (n := 12) (by norm_num)
    (by rw [amp67_m47]; norm_num)
  rw [amp67_m47] at h
  norm_num at h
  simpa using h

instance isElliptic_twist67_m59 : (E67Q.quadraticTwistOf 1 15).IsElliptic :=
  E67Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp67_m59 : amp67 (-59) = -2 := by
  rw [amp67, TauTrack.GrossPrime.Q67.emb67_m59]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`67a1 ⊗ χ_{-59}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_67_m59_iff :
    (E67Q.quadraticTwistOf 1 15).BirchSwinnertonDyer ∧ Finite (E67Q.quadraticTwistOf 1 15).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf 1 15).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf 1 15).sha,
          shaQuotient (E67Q.quadraticTwistOf 1 15) = 1 := by
  have := isElliptic_twist67 (t := 1) (n := 15) (by norm_num)
  have h := birchSwinnertonDyer_twist67_iff (D := -59) (by norm_num) TauTrack.GrossPrime.Q67.fund_m59 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q67.chi67_m59) TauTrack.GrossPrime.Q67.prop64_67_m59 (t := 1) (n := 15) (by norm_num)
    (by rw [amp67_m59]; norm_num)
  rw [amp67_m59] at h
  norm_num at h
  simpa using h

instance isElliptic_twist67_m71 : (E67Q.quadraticTwistOf 1 18).IsElliptic :=
  E67Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp67_m71 : amp67 (-71) = 4 := by
  rw [amp67, TauTrack.GrossPrime.Q67.emb67_m71]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`67a1 ⊗ χ_{-71}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 4` (`t_D = 4`). -/
theorem birchSwinnertonDyer_67_m71_iff :
    (E67Q.quadraticTwistOf 1 18).BirchSwinnertonDyer ∧ Finite (E67Q.quadraticTwistOf 1 18).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf 1 18).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf 1 18).sha,
          shaQuotient (E67Q.quadraticTwistOf 1 18) = 4 := by
  have := isElliptic_twist67 (t := 1) (n := 18) (by norm_num)
  have h := birchSwinnertonDyer_twist67_iff (D := -71) (by norm_num) TauTrack.GrossPrime.Q67.fund_m71 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q67.chi67_m71) TauTrack.GrossPrime.Q67.prop64_67_m71 (t := 1) (n := 18) (by norm_num)
    (by rw [amp67_m71]; norm_num)
  rw [amp67_m71] at h
  norm_num at h
  simpa using h

instance isElliptic_twist67_m103 : (E67Q.quadraticTwistOf 1 26).IsElliptic :=
  E67Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp67_m103 : amp67 (-103) = 8 := by
  rw [amp67, TauTrack.GrossPrime.Q67.emb67_m103]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`67a1 ⊗ χ_{-103}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 16` (`t_D = 8`). -/
theorem birchSwinnertonDyer_67_m103_iff :
    (E67Q.quadraticTwistOf 1 26).BirchSwinnertonDyer ∧ Finite (E67Q.quadraticTwistOf 1 26).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf 1 26).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf 1 26).sha,
          shaQuotient (E67Q.quadraticTwistOf 1 26) = 16 := by
  have := isElliptic_twist67 (t := 1) (n := 26) (by norm_num)
  have h := birchSwinnertonDyer_twist67_iff (D := -103) (by norm_num) TauTrack.GrossPrime.Q67.fund_m103 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q67.chi67_m103) TauTrack.GrossPrime.Q67.prop64_67_m103 (t := 1) (n := 26) (by norm_num)
    (by rw [amp67_m103]; norm_num)
  rw [amp67_m103] at h
  norm_num at h
  simpa using h

instance isElliptic_twist67_m107 : (E67Q.quadraticTwistOf 1 27).IsElliptic :=
  E67Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp67_m107 : amp67 (-107) = 2 := by
  rw [amp67, TauTrack.GrossPrime.Q67.emb67_m107]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`67a1 ⊗ χ_{-107}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_67_m107_iff :
    (E67Q.quadraticTwistOf 1 27).BirchSwinnertonDyer ∧ Finite (E67Q.quadraticTwistOf 1 27).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf 1 27).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf 1 27).sha,
          shaQuotient (E67Q.quadraticTwistOf 1 27) = 1 := by
  have := isElliptic_twist67 (t := 1) (n := 27) (by norm_num)
  have h := birchSwinnertonDyer_twist67_iff (D := -107) (by norm_num) TauTrack.GrossPrime.Q67.fund_m107 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q67.chi67_m107) TauTrack.GrossPrime.Q67.prop64_67_m107 (t := 1) (n := 27) (by norm_num)
    (by rw [amp67_m107]; norm_num)
  rw [amp67_m107] at h
  norm_num at h
  simpa using h

instance isElliptic_twist67_m127 : (E67Q.quadraticTwistOf 1 32).IsElliptic :=
  E67Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp67_m127 : amp67 (-127) = -2 := by
  rw [amp67, TauTrack.GrossPrime.Q67.emb67_m127]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`67a1 ⊗ χ_{-127}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_67_m127_iff :
    (E67Q.quadraticTwistOf 1 32).BirchSwinnertonDyer ∧ Finite (E67Q.quadraticTwistOf 1 32).sha ↔
      Module.finrank ℤ (E67Q.quadraticTwistOf 1 32).toAffine.Point = 0 ∧
        ∃ _ : Finite (E67Q.quadraticTwistOf 1 32).sha,
          shaQuotient (E67Q.quadraticTwistOf 1 32) = 1 := by
  have := isElliptic_twist67 (t := 1) (n := 32) (by norm_num)
  have h := birchSwinnertonDyer_twist67_iff (D := -127) (by norm_num) TauTrack.GrossPrime.Q67.fund_m127 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q67.chi67_m127) TauTrack.GrossPrime.Q67.prop64_67_m127 (t := 1) (n := 32) (by norm_num)
    (by rw [amp67_m127]; norm_num)
  rw [amp67_m127] at h
  norm_num at h
  simpa using h

/-! #### Corner instances -/

set_option linter.concreteInstances false in
/-- **The corner at `67a1`, `D = -19`**: `e(-19)` sits on the class `1` (`ψ = 1`, `w = 1`),
`h(-19) = 1`, `u = 1`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner67_m19 :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-19) = 1 ∧
      ((E67Q.quadraticTwistOf 1 5).BirchSwinnertonDyer ∧ Finite (E67Q.quadraticTwistOf 1 5).sha ↔
        Module.finrank ℤ (E67Q.quadraticTwistOf 1 5).toAffine.Point = 0 ∧
          ∃ _ : Finite (E67Q.quadraticTwistOf 1 5).sha,
            shaQuotient (E67Q.quadraticTwistOf 1 5) =
              (((psi67_0 1 * w67 1 * 1 : ℤ) : ℝ) / 1) ^ 2) := by
  have := isElliptic_twist67 (t := 1) (n := 5) (by norm_num)
  refine ⟨(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo (-19) = 1), ?_⟩
  have h := birchSwinnertonDyer_corner67_iff (D := -19) (by norm_num) TauTrack.GrossPrime.Q67.fund_m19 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q67.chi67_m19) TauTrack.GrossPrime.Q67.prop64_67_m19 (t := 1) (n := 5) (by norm_num)
    (u := 1) (h := 1) (by norm_num) (1 : Fin 6) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q67.emb67_m19]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q67.emb67_m19]; norm_num [Fin.sum_univ_succ, w67])
  simpa using h

end TauTrack.Corners.ShaAmplitude.Level67
