/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.Petersson73
public import TauTrack.Corners.ShaAmplitude.Package1719
public import TauTrack.GrossPrime.Q73GrossPrimeD
import TauCeti.Analysis.Complex.Fuchsian.TriangleOrder.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic

/-!
# The squared-amplitude identity at `73a1`

For `E = 73a1` (`deg φ = 3`, `#E(ℚ)_tors = 2`, `L(E, 1)/Ω = 1 / 2`, `⟨ψ, ψ⟩ = 6`) and
every odd negative fundamental discriminant `D` with `χ_D(73) = −1`, the five inputs of
`GrossTwistInputs` are proved, Gross's Proposition 6.4 for the Gross point `c_D`
(`GrossPrime.GrossProp64`) being the only hypothesis:

1. Gross's formula `GrossPrime.Q73.gross_formula_73`, amplitude `t_D = Σ ψ_i e_i(D)` (`amp73`);
2. the Petersson identity `8π² ⟨f, f⟩ = 3 · Ω Ω⁻` (`Petersson73`, no hypothesis);
3. `⟨ψ, ψ⟩ = deg φ · #tors`: `6 = 3 · 2`;
4. `L(E, 1) = 1 / 2 · Ω` (`Petersson73.L_cusp73_one`);
5. the period relation for the twist model, which is globally minimal (`isGlobalMinimal_twist73`).

So `κ_E = λ(D) = 1/2` and (`birchSwinnertonDyer_twist73_iff`)

  **BSD for `E^D` with `Ш` finite ⟺ `rank E^D(ℚ) = 0`, `Ш` finite and
  `#Ш · ∏ c_p / #tors² = t_D² / 4`.**

At the listed discriminants Gross's Proposition 6.4 is a kernel check in the corpus
(`GrossPrime.Q73`), so the statements there have no hypothesis
(`birchSwinnertonDyer_73_<D>_iff`); the values agree with PARI's `#Ш_an` at every row of
`scripts/numerics/corners/sha_amplitude/sha_amplitude_table.tsv`.

**Corners** (`birchSwinnertonDyer_corner73_iff`): if the embeddings of `O_D` all land in one class
`c` and Eichler's relation `Σ e_i u/(2w_i) = h(D)` holds, then `t_D u = 2 ψ_c w_c h(D)`
(`corner_amplitude`) and the quotient is `(ψ_c w_c h(D)/u)²`. The instances `corner73_<D>` are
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

namespace TauTrack.Corners.ShaAmplitude.Level73

open TauTrack.Level73
open TauTrack.TernarySplit.Q73 (psi73_0 w73 latAll73)
open TauTrack.GrossPrime.Q73 (emb73)

/-- **Gross's amplitude at level 73**: `t_D = Σ_i ψ_i e_i(D)`. -/
noncomputable def amp73 (D : ℤ) : ℤ := ∑ i, psi73_0 i * (emb73 D i : ℤ)

theorem Δ_curve73a1_eq : curve73a1.Δ = -((73 ^ 2 : ℕ) : ℤ) := by
  rw [Δ_curve73a1]; norm_num

/-- `p⁶ ∤ Δ(73a1) = −73^2`. -/
theorem not_pow_six_dvd_Δ_curve73a1 (p : ℤ) (hp : Prime p) : ¬ p ^ 6 ∣ curve73a1.Δ :=
  not_pow_six_dvd_of_eq_pow (N := 73) (by norm_num) (a := 2) (by norm_num)
    (Or.inr Δ_curve73a1_eq) p hp

theorem baseChange_twist73 (t n : ℤ) :
    (curve73a1.quadraticTwistOf t n).baseChange ℚ = E73Q.quadraticTwistOf (t : ℚ) (n : ℚ) := by
  rw [baseChange_quadraticTwistOf]
  rfl

/-- **Every odd squarefree twist model of `73a1` is globally minimal.** -/
theorem isGlobalMinimal_twist73 {t n : ℤ} [(E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hD : ∀ p : ℤ, Prime p → ¬ p ^ 2 ∣ t ^ 2 - 4 * n) :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) := by
  have : ((curve73a1.quadraticTwistOf t n).baseChange ℚ).IsElliptic := by
    rw [baseChange_twist73]; infer_instance
  have h := isGlobalMinimal_quadraticTwistOf curve73a1 hD not_pow_six_dvd_Δ_curve73a1
  convert h using 1
  rw [one_smul, baseChange_twist73]

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem frobeniusTrace_two_twist73_zero :
    ((curve73a1.quadraticTwistOf 1 0).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      (curve73a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

theorem frobeniusTrace_two_twist73_one :
    ((curve73a1.quadraticTwistOf 1 1).map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      -(curve73a1.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- `73 ∤ D` when `χ_D(73) = −1`. -/
theorem not_dvd_of_chiD_73 {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (hχ : chiD hD (73 : ZMod D.natAbs) = -1) : ¬ ((73 : ℕ) : ℤ) ∣ D := by
  intro h
  have h0 := chiZ_eq_zero hD (p := 73) (by norm_num) h
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hχ
  have e : ((73 : ℕ) : ZMod D.natAbs) = 73 := by norm_num
  simp only [chiZ, e] at h0
  rw [h0] at hχ
  norm_num at hχ

/-- **`aₙ(E^D) = χ_D(n) aₙ(73a1)` for every odd fundamental `D` prime to `73`.** -/
theorem LFunction_twist73 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ ((73 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((curve73a1.quadraticTwistOf t n).baseChange ℚ).LFunction m =
      chiZ hD m * (curve73a1.baseChange ℚ).LFunction m :=
  LFunction_twist_odd curve73a1 hD (not_sq_dvd_of_isFundamentalDiscr hD hodd) (N := 73)
    (by norm_num) hN htn
    (fun p hp h ↦ by
      rw [Δ_curve73a1]
      exact TauTrack.S56.not_natCast_dvd_of_natAbs_eq_pow (n := 2) hp (by norm_num) h (by norm_num))
    (by rw [Δ_curve73a1]; norm_num) (by rw [Δ_curve73a1]; norm_num)
    (frobeniusTrace_two_twist curve73a1 hD htn (Level11.odd_t_of_mod_four htn hodd)
      frobeniusTrace_two_twist73_zero frobeniusTrace_two_twist73_one) m

/-- **`aₙ(E^D) = χ_D(n) aₙ(f)`**: the coefficients of `f ⊗ χ_D`. -/
theorem hcoeff_twist73 {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hN : ¬ ((73 : ℕ) : ℤ) ∣ D) {t n : ℤ} (htn : t ^ 2 - 4 * n = D) (m : ℕ) :
    ((E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).LFunction m : ℂ) =
      chiD hD m * (UpperHalfPlane.qExpansion 1 cusp73).coeff m := by
  rw [← baseChange_twist73]
  exact hcoeff_twist_odd hD (fun k ↦ modularity_E73Q k) (LFunction_twist73 hD hodd hN htn) m

/-- **The package at `73a1`**: Gross's formula (`gross_formula_73`, given Prop. 6.4 for `c_D`),
the Petersson identity (`petersson73`), `deg φ = 3`, `#tors = 2`,
`L(E, 1) = 1 / 2 · Ω`, and the period relation for any minimalising `C`. -/
noncomputable def inputs73 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 73 latAll73 hD_fund (TauTrack.GrossPrime.grossPoint w73 (emb73 D)))
    {t n : ℚ} (htn : t ^ 2 - 4 * n = D) [(E73Q.quadraticTwistOf t n).IsElliptic]
    {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E73Q.quadraticTwistOf t n)) :
    GrossTwistInputs where
  r := Real.sqrt (D.natAbs : ℝ)
  Lf := ModularForm.L two_pos cusp73 1
  LD := ModularForm.L two_pos (twistChiD 73 hD_fund cusp73) 1
  pet := peterssonInnerCosetsMF cusp73 (CuspForm.toModularFormₗ cusp73)
  Ω := E73Q.minimalRealPeriod
  Ωm := negOnePeriod (E73Q.baseChange ℝ)
  ΩD := (E73Q.quadraticTwistOf t n).minimalRealPeriod
  t := amp73 D
  P := 6
  deg := 3
  tors := 2
  QE := 1 / 2
  u := |((C.u : ℚ) : ℝ)|
  r_pos := Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne)
  Ω_ne := E73Q.minimalRealPeriod_pos.ne'
  QE_ne := by norm_num
  deg_ne := by norm_num
  tors_ne := by norm_num
  u_pos := abs_pos.mpr (by exact_mod_cast C.u.ne_zero)
  gross := by
    rw [TauTrack.GrossPrime.Q73.gross_formula_73 hD_neg hD_fund hχ hP, amp73]
    push_cast
    rfl
  petersson := by
    have h := petersson73
    push_cast at h ⊢
    exact h
  mestre := rfl
  bsd_E := by
    rw [L_cusp73_one]
    push_cast
    ring
  period := by
    have hDℚ : t ^ 2 - 4 * n < 0 := by rw [htn]; exact_mod_cast hD_neg
    have h2 := sqrt_mul_minimalRealPeriod_quadraticTwistOf E73Q hDℚ hC
    have harg : -((t : ℝ) ^ 2 - 4 * n) = (D.natAbs : ℝ) := by
      have : ((t : ℝ) ^ 2 - 4 * n) = (D : ℝ) := by exact_mod_cast htn
      rw [this, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hD_neg)]
    rwa [harg] at h2

/-- With the minimal model `C = 1`: `κ_E t_D² λ(D) = t_D²/4`. -/
theorem kappa_t_sq_lambda_inputs73 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 73 latAll73 hD_fund (TauTrack.GrossPrime.grossPoint w73 (emb73 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hC : IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E73Q.quadraticTwistOf (t : ℚ) (n : ℚ))) :
    let G := inputs73 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    G.kappa * G.t ^ 2 * G.lambda = (amp73 D : ℝ) ^ 2 / 4 := by
  simp only [inputs73, GrossTwistInputs.kappa, GrossTwistInputs.lambda, VariableChange.one_def,
    Units.val_one, Rat.cast_one, abs_one]
  push_cast
  ring

/-- **The rank-zero twist datum of `73a1 ⊗ χ_D`** for odd `D` with `t_D ≠ 0`. -/
noncomputable def analytic73 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 73 latAll73 hD_fund (TauTrack.GrossPrime.grossPoint w73 (emb73 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp73 D ≠ 0) : AnalyticRankZeroTwist where
  N := 73
  f := cusp73
  D := D
  hD := hD_fund
  hL := by
    have hC := isGlobalMinimal_twist73 (t := t) (n := n)
      (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
    set G := inputs73 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
    have hval : G.kappa * G.t ^ 2 * G.lambda = (amp73 D : ℝ) ^ 2 / 4 :=
      kappa_t_sq_lambda_inputs73 hD_neg hD_fund hχ hP htn hC
    have h := G.L_twist_eq
    have e : (G.kappa : ℂ) * (G.t : ℂ) ^ 2 * (G.lambda : ℂ) = (((amp73 D : ℝ) ^ 2 / 4 : ℝ) : ℂ) := by
      rw [← hval]
      push_cast
      ring
    rw [e] at h
    change ModularForm.L two_pos (twistChiD 73 hD_fund cusp73) 1 = _ at h
    rw [h]
    have hΩ : ((G.ΩD : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).minimalRealPeriod_pos.ne'
    have hm' : ((amp73 D : ℝ) ^ 2 / 4 : ℝ) ≠ 0 := by
      have : (amp73 D : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    exact mul_ne_zero hΩ (by exact_mod_cast hm')
  E := E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)
  hcoeff := hcoeff_twist73 hD_fund hodd (not_dvd_of_chiD_73 hD_fund hχ) htn

/-- **Tate's side of `73a1 ⊗ χ_D`, for every odd `D`, given Gross's Proposition 6.4 for `c_D`.**
For every odd negative fundamental `D` with `χ_D(73) = −1` and `t_D ≠ 0`, and every `t, n ∈ ℤ`
with `t² − 4n = D`: BSD for `E^D` with `Ш` finite holds exactly when `rank E^D(ℚ) = 0`, `Ш` is
finite and `#Ш · ∏ c_p / #tors² = t_D²/4`.

The hypothesis `hP` is Gross's Proposition 6.4 (B. Gross, *Heights and the special values of
L-series*, 1987) for the Gross point `c_D`: the height form of `c_D` is the trace of
`Θ_K · V_N Θ_K`. It is a kernel check at each listed `D` (`GrossPrime.Q73`). -/
theorem birchSwinnertonDyer_twist73_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 73 latAll73 hD_fund (TauTrack.GrossPrime.grossPoint w73 (emb73 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (hm : amp73 D ≠ 0) :
    (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) = (amp73 D : ℝ) ^ 2 / 4 := by
  have hC := isGlobalMinimal_twist73 (t := t) (n := n)
    (fun p hp ↦ htn ▸ not_sq_dvd_of_isFundamentalDiscr hD_fund hodd p hp)
  set G := inputs73 hD_neg hD_fund hχ hP (t := (t : ℚ)) (n := (n : ℚ)) (by exact_mod_cast htn) hC
  have hval : G.kappa * G.t ^ 2 * G.lambda = (amp73 D : ℝ) ^ 2 / 4 :=
    kappa_t_sq_lambda_inputs73 hD_neg hD_fund hχ hP htn hC
  refine Iff.trans (@AnalyticRankZeroTwist'.birchSwinnertonDyer_and_finite_iff
    (analytic73 hD_neg hD_fund hodd hχ hP htn hm) ‹_›) ?_
  constructor
  · rintro ⟨h0, hfin, hq⟩
    have : Finite (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha := hfin
    refine ⟨h0, this, ?_⟩
    rw [← hval]
    exact (G.bsdQuotient_eq_iff (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mp hq
  · rintro ⟨h0, hfin, hs⟩
    refine ⟨h0, hfin, ?_⟩
    rw [← hval] at hs
    exact (G.bsdQuotient_eq_iff (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) h0 rfl).mpr hs

theorem isElliptic_twist73 {t n : ℤ} (h : t ^ 2 - 4 * n ≠ 0) :
    (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by exact_mod_cast h)

/-! #### The corner theorem -/

/-- **The corner factor at level 73.** If the embeddings of `O_D` all land in the class `c` and
Eichler's relation `Σ_i e_i u/(2w_i) = h` holds, then `t_D · u = 2 ψ_c w_c h`
(`corner_amplitude`). -/
theorem amp73_mul_of_corner {D : ℤ} {u h : ℕ} (c : Fin 6) (hsupp : ∀ i, i ≠ c → emb73 D i = 0)
    (heich : ∑ i, (emb73 D i : ℚ) * u / (2 * w73 i) = h) :
    (amp73 D : ℚ) * u = 2 * psi73_0 c * w73 c * h :=
  corner_amplitude psi73_0 w73 (emb73 D) u h c (by fin_cases c <;> decide) hsupp heich

/-- **The corner class enters the BSD quotient as `(ψ_c w_c h/u)²`** at level 73: for odd `D`
with `χ_D(73) = −1`, Prop. 6.4 for `c_D`, Gross's point on the class `c` with `ψ_c ≠ 0`, Eichler's
relation (M. Eichler, 1955; B. Gross, 1987, §1) and `h ≠ 0`, BSD for `73a1 ⊗ χ_D` with `Ш` finite
holds exactly when `rank = 0`, `Ш` is finite and `#Ш · ∏ c_p / #tors² = (ψ_c w_c h/u)²`. -/
theorem birchSwinnertonDyer_corner73_iff {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hodd : D % 4 = 1)
    (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 73 latAll73 hD_fund (TauTrack.GrossPrime.grossPoint w73 (emb73 D)))
    {t n : ℤ} (htn : t ^ 2 - 4 * n = D) [(E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    {u h : ℕ} (hu : u ≠ 0) (c : Fin 6) (hψ : psi73_0 c ≠ 0) (hh : h ≠ 0)
    (hsupp : ∀ i, i ≠ c → emb73 D i = 0)
    (heich : ∑ i, (emb73 D i : ℚ) * u / (2 * w73 i) = h) :
    (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).BirchSwinnertonDyer ∧
        Finite (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)).sha,
          shaQuotient (E73Q.quadraticTwistOf (t : ℚ) (n : ℚ)) =
            (((psi73_0 c * w73 c * h : ℤ) : ℝ) / u) ^ 2 := by
  have hm := amp73_mul_of_corner c hsupp heich
  have hw : (w73 c : ℚ) ≠ 0 := by exact_mod_cast (by fin_cases c <;> decide : w73 c ≠ 0)
  have hm0 : amp73 D ≠ 0 := by
    intro h0
    rw [h0] at hm
    have hψ' : (psi73_0 c : ℚ) ≠ 0 := by exact_mod_cast hψ
    have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh
    have : (2 : ℚ) * psi73_0 c * w73 c * h ≠ 0 := by positivity
    push_cast at hm
    exact this (by linarith)
  have hval : (amp73 D : ℝ) ^ 2 / 4 = (((psi73_0 c * w73 c * h : ℤ) : ℝ) / u) ^ 2 := by
    have hmR : (amp73 D : ℝ) * u = 2 * psi73_0 c * w73 c * h := by exact_mod_cast hm
    have hmr : (amp73 D : ℝ) = 2 * psi73_0 c * w73 c * h / u := by
      rw [eq_div_iff (by exact_mod_cast hu)]; exact hmR
    rw [hmr]
    push_cast
    ring
  rw [← hval]
  exact birchSwinnertonDyer_twist73_iff hD_neg hD_fund hodd hχ hP htn hm0

/-! #### The listed discriminants -/

instance isElliptic_twist73_m7 : (E73Q.quadraticTwistOf 1 2).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m7 : amp73 (-7) = 2 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m7]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-7}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_73_m7_iff :
    (E73Q.quadraticTwistOf 1 2).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 2).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 2).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 2).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 2) = 1 := by
  have := isElliptic_twist73 (t := 1) (n := 2) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -7) (by norm_num) TauTrack.GrossPrime.Q73.fund_m7 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m7) TauTrack.GrossPrime.Q73.prop64_73_m7 (t := 1) (n := 2) (by norm_num)
    (by rw [amp73_m7]; norm_num)
  rw [amp73_m7] at h
  norm_num at h
  simpa using h

instance isElliptic_twist73_m11 : (E73Q.quadraticTwistOf 1 3).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m11 : amp73 (-11) = -2 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m11]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-11}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_73_m11_iff :
    (E73Q.quadraticTwistOf 1 3).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 3).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 3).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 3).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 3) = 1 := by
  have := isElliptic_twist73 (t := 1) (n := 3) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -11) (by norm_num) TauTrack.GrossPrime.Q73.fund_m11 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m11) TauTrack.GrossPrime.Q73.prop64_73_m11 (t := 1) (n := 3) (by norm_num)
    (by rw [amp73_m11]; norm_num)
  rw [amp73_m11] at h
  norm_num at h
  simpa using h

instance isElliptic_twist73_m31 : (E73Q.quadraticTwistOf 1 8).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m31 : amp73 (-31) = -6 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m31]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-31}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 9` (`t_D = -6`). -/
theorem birchSwinnertonDyer_73_m31_iff :
    (E73Q.quadraticTwistOf 1 8).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 8).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 8).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 8).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 8) = 9 := by
  have := isElliptic_twist73 (t := 1) (n := 8) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -31) (by norm_num) TauTrack.GrossPrime.Q73.fund_m31 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m31) TauTrack.GrossPrime.Q73.prop64_73_m31 (t := 1) (n := 8) (by norm_num)
    (by rw [amp73_m31]; norm_num)
  rw [amp73_m31] at h
  norm_num at h
  simpa using h

instance isElliptic_twist73_m43 : (E73Q.quadraticTwistOf 1 11).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m43 : amp73 (-43) = 2 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m43]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-43}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_73_m43_iff :
    (E73Q.quadraticTwistOf 1 11).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 11).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 11).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 11).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 11) = 1 := by
  have := isElliptic_twist73 (t := 1) (n := 11) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -43) (by norm_num) TauTrack.GrossPrime.Q73.fund_m43 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m43) TauTrack.GrossPrime.Q73.prop64_73_m43 (t := 1) (n := 11) (by norm_num)
    (by rw [amp73_m43]; norm_num)
  rw [amp73_m43] at h
  norm_num at h
  simpa using h

instance isElliptic_twist73_m47 : (E73Q.quadraticTwistOf 1 12).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m47 : amp73 (-47) = -2 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m47]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-47}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_73_m47_iff :
    (E73Q.quadraticTwistOf 1 12).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 12).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 12).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 12).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 12) = 1 := by
  have := isElliptic_twist73 (t := 1) (n := 12) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -47) (by norm_num) TauTrack.GrossPrime.Q73.fund_m47 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m47) TauTrack.GrossPrime.Q73.prop64_73_m47 (t := 1) (n := 12) (by norm_num)
    (by rw [amp73_m47]; norm_num)
  rw [amp73_m47] at h
  norm_num at h
  simpa using h

instance isElliptic_twist73_m59 : (E73Q.quadraticTwistOf 1 15).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m59 : amp73 (-59) = 6 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m59]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-59}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 9` (`t_D = 6`). -/
theorem birchSwinnertonDyer_73_m59_iff :
    (E73Q.quadraticTwistOf 1 15).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 15).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 15).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 15).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 15) = 9 := by
  have := isElliptic_twist73 (t := 1) (n := 15) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -59) (by norm_num) TauTrack.GrossPrime.Q73.fund_m59 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m59) TauTrack.GrossPrime.Q73.prop64_73_m59 (t := 1) (n := 15) (by norm_num)
    (by rw [amp73_m59]; norm_num)
  rw [amp73_m59] at h
  norm_num at h
  simpa using h

instance isElliptic_twist73_m83 : (E73Q.quadraticTwistOf 1 21).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m83 : amp73 (-83) = -2 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m83]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-83}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_73_m83_iff :
    (E73Q.quadraticTwistOf 1 21).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 21).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 21).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 21).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 21) = 1 := by
  have := isElliptic_twist73 (t := 1) (n := 21) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -83) (by norm_num) TauTrack.GrossPrime.Q73.fund_m83 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m83) TauTrack.GrossPrime.Q73.prop64_73_m83 (t := 1) (n := 21) (by norm_num)
    (by rw [amp73_m83]; norm_num)
  rw [amp73_m83] at h
  norm_num at h
  simpa using h

instance isElliptic_twist73_m103 : (E73Q.quadraticTwistOf 1 26).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m103 : amp73 (-103) = -2 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m103]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-103}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = -2`). -/
theorem birchSwinnertonDyer_73_m103_iff :
    (E73Q.quadraticTwistOf 1 26).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 26).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 26).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 26).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 26) = 1 := by
  have := isElliptic_twist73 (t := 1) (n := 26) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -103) (by norm_num) TauTrack.GrossPrime.Q73.fund_m103 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m103) TauTrack.GrossPrime.Q73.prop64_73_m103 (t := 1) (n := 26) (by norm_num)
    (by rw [amp73_m103]; norm_num)
  rw [amp73_m103] at h
  norm_num at h
  simpa using h

instance isElliptic_twist73_m107 : (E73Q.quadraticTwistOf 1 27).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m107 : amp73 (-107) = 2 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m107]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-107}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_73_m107_iff :
    (E73Q.quadraticTwistOf 1 27).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 27).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 27).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 27).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 27) = 1 := by
  have := isElliptic_twist73 (t := 1) (n := 27) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -107) (by norm_num) TauTrack.GrossPrime.Q73.fund_m107 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m107) TauTrack.GrossPrime.Q73.prop64_73_m107 (t := 1) (n := 27) (by norm_num)
    (by rw [amp73_m107]; norm_num)
  rw [amp73_m107] at h
  norm_num at h
  simpa using h

instance isElliptic_twist73_m131 : (E73Q.quadraticTwistOf 1 33).IsElliptic :=
  E73Q.isElliptic_quadraticTwistOf _ _ (by norm_num)

theorem amp73_m131 : amp73 (-131) = 2 := by
  rw [amp73, TauTrack.GrossPrime.Q73.emb73_m131]
  decide +kernel

set_option linter.concreteInstances false in
/-- **`73a1 ⊗ χ_{-131}`**: BSD with `Ш` finite ⟺ `rank = 0`, `Ш` finite and
`#Ш · ∏ c_p / #tors² = 1` (`t_D = 2`). -/
theorem birchSwinnertonDyer_73_m131_iff :
    (E73Q.quadraticTwistOf 1 33).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 33).sha ↔
      Module.finrank ℤ (E73Q.quadraticTwistOf 1 33).toAffine.Point = 0 ∧
        ∃ _ : Finite (E73Q.quadraticTwistOf 1 33).sha,
          shaQuotient (E73Q.quadraticTwistOf 1 33) = 1 := by
  have := isElliptic_twist73 (t := 1) (n := 33) (by norm_num)
  have h := birchSwinnertonDyer_twist73_iff (D := -131) (by norm_num) TauTrack.GrossPrime.Q73.fund_m131 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m131) TauTrack.GrossPrime.Q73.prop64_73_m131 (t := 1) (n := 33) (by norm_num)
    (by rw [amp73_m131]; norm_num)
  rw [amp73_m131] at h
  norm_num at h
  simpa using h

/-! #### Corner instances -/

set_option linter.concreteInstances false in
/-- **The corner at `73a1`, `D = -7`**: `e(-7)` sits on the class `0` (`ψ = 1`, `w = 1`),
`h(-7) = 1`, `u = 1`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner73_m7 :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-7) = 1 ∧
      ((E73Q.quadraticTwistOf 1 2).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 2).sha ↔
        Module.finrank ℤ (E73Q.quadraticTwistOf 1 2).toAffine.Point = 0 ∧
          ∃ _ : Finite (E73Q.quadraticTwistOf 1 2).sha,
            shaQuotient (E73Q.quadraticTwistOf 1 2) =
              (((psi73_0 0 * w73 0 * 1 : ℤ) : ℝ) / 1) ^ 2) := by
  have := isElliptic_twist73 (t := 1) (n := 2) (by norm_num)
  refine ⟨(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo (-7) = 1), ?_⟩
  have h := birchSwinnertonDyer_corner73_iff (D := -7) (by norm_num) TauTrack.GrossPrime.Q73.fund_m7 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m7) TauTrack.GrossPrime.Q73.prop64_73_m7 (t := 1) (n := 2) (by norm_num)
    (u := 1) (h := 1) (by norm_num) (0 : Fin 6) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q73.emb73_m7]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q73.emb73_m7]; norm_num [Fin.sum_univ_succ, w73])
  simpa using h

set_option linter.concreteInstances false in
/-- **The corner at `73a1`, `D = -11`**: `e(-11)` sits on the class `1` (`ψ = -1`, `w = 1`),
`h(-11) = 1`, `u = 1`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner73_m11 :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-11) = 1 ∧
      ((E73Q.quadraticTwistOf 1 3).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 3).sha ↔
        Module.finrank ℤ (E73Q.quadraticTwistOf 1 3).toAffine.Point = 0 ∧
          ∃ _ : Finite (E73Q.quadraticTwistOf 1 3).sha,
            shaQuotient (E73Q.quadraticTwistOf 1 3) =
              (((psi73_0 1 * w73 1 * 1 : ℤ) : ℝ) / 1) ^ 2) := by
  have := isElliptic_twist73 (t := 1) (n := 3) (by norm_num)
  refine ⟨(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo (-11) = 1), ?_⟩
  have h := birchSwinnertonDyer_corner73_iff (D := -11) (by norm_num) TauTrack.GrossPrime.Q73.fund_m11 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m11) TauTrack.GrossPrime.Q73.prop64_73_m11 (t := 1) (n := 3) (by norm_num)
    (u := 1) (h := 1) (by norm_num) (1 : Fin 6) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q73.emb73_m11]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q73.emb73_m11]; norm_num [Fin.sum_univ_succ, w73])
  simpa using h

set_option linter.concreteInstances false in
/-- **The corner at `73a1`, `D = -43`**: `e(-43)` sits on the class `0` (`ψ = 1`, `w = 1`),
`h(-43) = 1`, `u = 1`, so the quotient is `(ψ w h/u)² = 1`. -/
theorem corner73_m43 :
    TauTrack.Corners.ShaAmplitude.Level11.classNo (-43) = 1 ∧
      ((E73Q.quadraticTwistOf 1 11).BirchSwinnertonDyer ∧ Finite (E73Q.quadraticTwistOf 1 11).sha ↔
        Module.finrank ℤ (E73Q.quadraticTwistOf 1 11).toAffine.Point = 0 ∧
          ∃ _ : Finite (E73Q.quadraticTwistOf 1 11).sha,
            shaQuotient (E73Q.quadraticTwistOf 1 11) =
              (((psi73_0 0 * w73 0 * 1 : ℤ) : ℝ) / 1) ^ 2) := by
  have := isElliptic_twist73 (t := 1) (n := 11) (by norm_num)
  refine ⟨(by decide +kernel : TauTrack.Corners.ShaAmplitude.Level11.classNo (-43) = 1), ?_⟩
  have h := birchSwinnertonDyer_corner73_iff (D := -43) (by norm_num) TauTrack.GrossPrime.Q73.fund_m43 (by norm_num)
    (by simpa using TauTrack.GrossPrime.Q73.chi73_m43) TauTrack.GrossPrime.Q73.prop64_73_m43 (t := 1) (n := 11) (by norm_num)
    (u := 1) (h := 1) (by norm_num) (0 : Fin 6) (by decide) (by norm_num)
    (fun i hi ↦ by rw [TauTrack.GrossPrime.Q73.emb73_m43]; fin_cases i <;> simp_all)
    (by rw [TauTrack.GrossPrime.Q73.emb73_m43]; norm_num [Fin.sum_univ_succ, w73])
  simpa using h

end TauTrack.Corners.ShaAmplitude.Level73
