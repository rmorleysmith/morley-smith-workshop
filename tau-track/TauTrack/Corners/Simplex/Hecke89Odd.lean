/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Simplex.Hecke89
import TauTrack.Corners.Simplex.Level89Odd

/-!
# Level 89: the theta eigenform of `psi89_1` is a normalised Hecke eigenform

`form89_1 = φ_2⁻¹ Σ_j (φ_j/2w_j) θ_{L_2j}` (`TernarySplit.Q89`), `φ = w · psi89_1`,
`psi89_1 = (0, 0, 1, −1, 0, 0, 0, 0)`, has coefficients `λ_m = (r_22(2m) − r_23(2m))/2`
(`lam89_1_eq_row`), read on row `2` of the theta table to `q^195` (`Row89.lean`).

* `heckeTab89odd`: the Hecke relations at the primes below `S = 16` (Sturm's bound
  `⌊2·90/12⌋ = 15`) on these coefficients, one integer check.
* `isWeightTwoHeckeSeq_form89_1`: **the coefficients of `form89_1` form a normalised Hecke
  sequence of level 89** (`HeckeCoeff.CoeffEigen`). This discharges the hypothesis `hhecke` of
  `Level89Odd` (STRUCTURES 1.339).
* `gross_formula_89_form89_1`, `mul_eq_zero_iff_mem_hyperplane_89_form89_1`: Gross's formula for
  `form89_1` and the second hyperplane, with only the corpus's inputs (`hP`: Gross's
  Proposition 6.4, proved for the listed `D`).
* `mul_eq_zero_89_form89_1_<D>`: **`L(g, 1) L(g ⊗ χ_D, 1) = 0`, `g = form89_1`, for every listed
  `D`**, with no hypothesis.
* `mem_eisLine_iff_L_89`: **`e(D)` lies on the equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0`
  for every newform `g` of level 89**, without the mirror; the only named hypotheses are Gross's
  formula for the five conjugate newforms of the quintic orbit (`GrossFormulaReal`), each applied to
  a form proved to be a normalised Hecke eigenform (`Hecke89.orbHecke89_2`).

No novelty is claimed.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Simplex.Q89

open TauTrack.Corners.Trace TauTrack.Corners.Simplex TauTrack.GrossPrime
open TauTrack.GrossPrime.Q89
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q89
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Level89

/-- Twice the coefficient `λ_m` of `form89_1`: `r_22(2m) − r_23(2m)`. -/
def tab89odd (m : ℕ) : ℤ := ((shR89 2).getD m 0 : ℤ) - ((shR89 3).getD m 0 : ℤ)

/-- **`λ_m = (r_22(2m) − r_23(2m))/2`** for `m ≤ 195`. -/
theorem lam89_1_eq_row (m : ℕ) (hm : m ≤ 195) : lam89_1 m = (tab89odd m : ℚ) / 2 := by
  have e : ∀ j, thetaData89.bQ m 2 j * thetaData89.phiOf psi89_1 j =
      (r2 (latAll89 2 j) m : ℚ) * psi89_1 j / 2 := by
    intro j
    have hw := thetaData89.w_cast_ne j
    simp only [ThetaBrandtData.bQ, ThetaBrandtData.phiOf]
    rw [show thetaData89.L = latAll89 from rfl]
    field_simp
  have h2 := r2_row89 2 hm
  have h3 := r2_row89 3 hm
  have hφ : thetaData89.phiOf psi89_1 2 = 1 := by
    simp [ThetaBrandtData.phiOf, psi89_1, show thetaData89.w = w89 from rfl, w89]
  rw [lam89_1, ThetaBrandtData.lam, hφ, div_one, Matrix.mulVec, dotProduct]
  simp only [e, Fin.sum_univ_eight]
  simp [psi89_1, h2, h3, tab89odd]
  ring

/-- **The Hecke relations below Sturm's bound**, on twice the coefficients. -/
theorem heckeTab89odd : ∀ q ∈ [2, 3, 5, 7, 11, 13], ∀ i < 16,
    2 * tab89odd (q * i) + (if q ∣ i then 2 * (q : ℤ) * tab89odd (i / q) else 0) =
      tab89odd q * tab89odd i := by
  decide +kernel

theorem coeff_form89_1_row (m : ℕ) (hm : m ≤ 195) :
    (qExpansion 1 form89_1).coeff m = (tab89odd m : ℂ) / 2 := by
  rw [coeff_form89_1, lam89_1_eq_row m hm]
  push_cast
  rfl

/-- `form89_1` with its Hecke relations below Sturm's bound. -/
noncomputable def coeffEigen89odd : CoeffEigen 89 where
  f := form89_1
  S := 16
  prime := by norm_num
  sturm := by decide
  S_le := by norm_num
  two_lt := by norm_num
  one := by
    rw [coeff_form89_1, lam89_1_eq 1 (by norm_num)]
    simp [lamList89_1]
  hecke := fun q hq hqp i hi ↦ by
    have hqs := primes89 q hq hqp
    have hqM : q * i ≤ 195 := primesM89 q hqs i hi
    have hq1 : q ≤ 195 := by
      have := primesM89 q hqs 1 (by norm_num)
      rwa [mul_one] at this
    have hiM : i ≤ 195 := by omega
    have hk := heckeTab89odd q hqs i hi
    rw [coeff_form89_1_row _ hqM, coeff_form89_1_row _ hq1, coeff_form89_1_row _ hiM]
    by_cases hd : q ∣ i
    · simp only [hd, ↓reduceIte] at hk ⊢
      rw [coeff_form89_1_row _ (le_trans (Nat.div_le_self i q) hiM)]
      have hk' : 2 * (tab89odd (q * i) : ℂ) + 2 * (q : ℂ) * tab89odd (i / q) =
          tab89odd q * tab89odd i := by exact_mod_cast hk
      linear_combination hk' / 4
    · simp only [hd, ↓reduceIte, add_zero] at hk ⊢
      have hk' : 2 * (tab89odd (q * i) : ℂ) = tab89odd q * tab89odd i := by exact_mod_cast hk
      linear_combination hk' / 4

/-- **The coefficients of `form89_1` form a normalised Hecke sequence of level 89.** -/
theorem isWeightTwoHeckeSeq_form89_1 :
    IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m) :=
  coeffEigen89odd.isWeightTwoHeckeSeq

/-- **Gross's formula for `form89_1`**, with the corpus's inputs only. -/
theorem gross_formula_89_form89_1 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (grossPoint w89 (emb89 D))) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos form89_1 1 *
        ModularForm.L two_pos (twistChiD 89 hD_fund form89_1) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF form89_1 (CuspForm.toModularFormₗ form89_1) *
        (((∑ i, (psi89_1 i : ℚ) * emb89 D i) ^ 2 /
          wpair thetaData89.w (fun j ↦ (psi89_1 j : ℚ)) (fun j ↦ (psi89_1 j : ℚ)) : ℚ) : ℂ) :=
  gross_formula_89_odd isWeightTwoHeckeSeq_form89_1 hD_neg hD_fund hχ hP

/-- **The second hyperplane at 89**: `L(g, 1) L(g ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ psi89_1^⊥`,
`g = form89_1`. -/
theorem mul_eq_zero_iff_mem_hyperplane_89_form89_1 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (grossPoint w89 (emb89 D))) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 hD_fund form89_1) 1 = 0 ↔
      (fun i ↦ (emb89 D i : ℚ)) ∈ hyperplane (fun i ↦ (psi89_1 i : ℚ)) :=
  mul_eq_zero_iff_mem_hyperplane_89_odd isWeightTwoHeckeSeq_form89_1 hD_neg hD_fund hχ hP

/-- **Gross's point at the equilibrium ⟺ every central product vanishes** (level 89, no
mirror): for every negative fundamental `D` with `χ_D(89) = −1`, with Gross's Proposition 6.4 for
`c_D` (`hP`) and Gross's formula for the five conjugate newforms of the quintic orbit
(`GrossFormulaReal`, named hypotheses: B. Gross 1987, Prop. 11.2 and Cor. 11.6; each is applied to
`orbForm89_2 m`, proved to be a normalised Hecke eigenform in `Hecke89.orbHecke89_2`), `e(D)` lies
on the equilibrium line iff `L(g, 1) L(g ⊗ χ_D, 1) = 0` for every newform `g` of level 89. -/
theorem mem_eisLine_iff_L_89 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (grossPoint w89 (emb89 D)))
    (hG2 : ∀ m, GrossFormulaReal (orbForm89_2 m) hD_fund w89
      (psiAt orbV89_2 (orbRoots89_2 m)) (emb89 D)) :
    (fun i ↦ (emb89 D i : ℚ)) ∈ (eisLine : Submodule ℚ (Fin 8 → ℚ)) ↔
      ModularForm.L two_pos cusp89 1 * ModularForm.L two_pos (twistChiD 89 hD_fund cusp89) 1 = 0 ∧
      ModularForm.L two_pos form89_1 1 *
        ModularForm.L two_pos (twistChiD 89 hD_fund form89_1) 1 = 0 ∧
      (∀ m, ModularForm.L two_pos (orbForm89_2 m) 1 *
        ModularForm.L two_pos (twistChiD 89 hD_fund (orbForm89_2 m)) 1 = 0) := by
  rw [mem_eisLine_iff_orbits_89, mul_eq_zero_iff_mem_hyperplane_89 hD_neg hD_fund hχ hP,
    mul_eq_zero_iff_mem_hyperplane_89_form89_1 hD_neg hD_fund hχ hP, natCast_mem_hyperplane_iff,
    natCast_mem_hyperplane_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun m ↦
      (mul_eq_zero_iff_of_grossFormulaReal (orbForm89_2_ne_zero m)
        hD_neg.ne w89_pos' (orbPsi89_2_ne_zero m) (hG2 m)).symm))

/-! ### The `D` of the corpus's lists, unconditionally -/

theorem mul_eq_zero_89_form89_1_neg_three :
    ModularForm.L two_pos form89_1 1 *
      ModularForm.L two_pos (twistChiD 89 isFundamentalDiscr_neg_three form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_neg_three isWeightTwoHeckeSeq_form89_1

theorem mul_eq_zero_89_form89_1_m7 :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m7 form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_m7 isWeightTwoHeckeSeq_form89_1

theorem mul_eq_zero_89_form89_1_m19 :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m19 form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_m19 isWeightTwoHeckeSeq_form89_1

theorem mul_eq_zero_89_form89_1_m23 :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m23 form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_m23 isWeightTwoHeckeSeq_form89_1

theorem mul_eq_zero_89_form89_1_m31 :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m31 form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_m31 isWeightTwoHeckeSeq_form89_1

theorem mul_eq_zero_89_form89_1_m43 :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m43 form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_m43 isWeightTwoHeckeSeq_form89_1

theorem mul_eq_zero_89_form89_1_m59 :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m59 form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_m59 isWeightTwoHeckeSeq_form89_1

theorem mul_eq_zero_89_form89_1_m83 :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m83 form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_m83 isWeightTwoHeckeSeq_form89_1

theorem mul_eq_zero_89_form89_1_m103 :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m103 form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_m103 isWeightTwoHeckeSeq_form89_1

theorem mul_eq_zero_89_form89_1_m127 :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m127 form89_1) 1 = 0 :=
  mul_eq_zero_89_odd_m127 isWeightTwoHeckeSeq_form89_1

end TauTrack.Corners.Simplex.Q89
