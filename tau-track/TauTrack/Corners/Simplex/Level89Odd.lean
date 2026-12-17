/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.Simplex.Level89

/-!
# Level 89: the second hyperplane

At level `89` the corpus has two Brandt eigenvectors of rational newforms:
`psi89_0 = (1, 1, -1, -1, -1, 1, 1, -1)` (the newform `cusp89`, `Simplex.Q89`) and
`psi89_1 = (0, 0, 1, -1, 0, 0, 0, 0)`, whose theta eigenform is `form89_1`
(`TernarySplit.Q89.theta_form89_1`, Eichler's identity). The vector `psi89_1` is odd under the mirror
`σ = mirror89` (`psi89_1 ∘ σ = −psi89_1`, `psi89_1_comp_mirror`), so its hyperplane contains every
`σ`-invariant vector, in particular the Gross points of the corpus's lists (`emb89_comp_mirror_<D>`).

* `gross_formula_89_odd`: Gross's formula for `form89_1` at every negative fundamental `D` with
  `χ_D(89) = −1`, from the same inputs as `GrossPrime.Q89.gross_formula_89` plus the named
  hypothesis `hhecke`: the coefficients of the theta eigenform `form89_1` form a normalised Hecke
  sequence. This is classical (Eichler 1955: the theta eigenform of a Brandt eigenline is a newform);
  the corpus does not yet identify `form89_1` with a newform (`Corners.Twists.BrandtVanishing89`).
* `mul_eq_zero_iff_mem_hyperplane_89_odd`: **`L(g, 1) · L(g ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ psi89_1^⊥`**
  for `g = form89_1`.
* `mul_eq_zero_iff_mem_two_hyperplanes_89`: **both products vanish exactly when `e(D)` lies on the
  intersection of the two hyperplanes**; `eisLine_le_two_hyperplanes_89`: the equilibrium line lies
  in it.
* `mem_hyperplane_odd_of_comp_mirror`: a `σ`-invariant vector lies on `psi89_1^⊥`; hence
  `mul_eq_zero_89_odd_<D>`: **`L(g, 1) · L(g ⊗ χ_D, 1) = 0` for every listed `D`** (given `hhecke`).

The degree-zero space at 89 has dimension 7, and the two hyperplanes cut out a subspace of
codimension 2; the remaining five dimensions belong to the newform with a Hecke field of degree 5,
whose Brandt eigenvector is not in the corpus.

Classical links (recalled): M. Eichler (1955); B. Gross (1987), Prop. 11.2; J.-L. Waldspurger (1981).
No novelty is claimed.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.Corners.Simplex.Q89

open TauTrack.Corners.Trace TauTrack.Corners.Simplex TauTrack.GrossPrime
open TauTrack.GrossPrime.Q89
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.TernarySplit.Q89
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Level89

theorem real_form89_odd (m : ℕ) :
    conj ((qExpansion 1 form89_1).coeff m) = (qExpansion 1 form89_1).coeff m := by
  rw [coeff_form89_1]
  exact map_ratCast (starRingEnd ℂ) _

theorem coeff_form89_odd_ells (k : Fin 1) :
    (qExpansion 1 form89_1).coeff (ells89_1 k) = ((aps89_1 k : ℤ) : ℂ) := by
  rw [Subsingleton.elim k 0, coeff_form89_1, show ells89_1 0 = 2 from rfl,
    lam89_1_eq 2 (by norm_num)]
  simp [lamList89_1, aps89_1]

theorem cert_form89_odd :
    LineCert (fun k ↦ thetaData89.eigN (ells89_1 k) (aps89_1 k)) kerC89_1 48 psi89_1 2 := by
  rw [show (fun k ↦ thetaData89.eigN (ells89_1 k) (aps89_1 k)) = kerN89_1 from funext eigN89_1]
  exact kerCert89_1

theorem wpair_psi89_odd_ne_zero :
    wpair thetaData89.w (fun j ↦ (psi89_1 j : ℚ)) (fun j ↦ (psi89_1 j : ℚ)) ≠ 0 :=
  wpair_self_ne_zero thetaData89.w_pos (i₀ := 2) (by exact_mod_cast psi89_1_ne)

/-- **Gross's formula for `form89_1`**, given that its coefficients form a normalised Hecke sequence
(`hhecke`, classical: Eichler 1955). -/
theorem gross_formula_89_odd
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m))
    {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (grossPoint w89 (emb89 D))) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos form89_1 1 *
        ModularForm.L two_pos (twistChiD 89 hD_fund form89_1) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF form89_1 (CuspForm.toModularFormₗ form89_1) *
        (((∑ i, (psi89_1 i : ℚ) * emb89 D i) ^ 2 /
          wpair thetaData89.w (fun j ↦ (psi89_1 j : ℚ)) (fun j ↦ (psi89_1 j : ℚ)) : ℚ) : ℂ) :=
  gross_formula (by norm_num : Nat.Prime 89) hD_neg hD_fund hχ form89_1 hhecke real_form89_odd
    thetaData89 psi89_1 theta_form89_1 (ℓ := ells89_1)
    (fun k ↦ by rw [Subsingleton.elim k 0]; exact (by norm_num : Nat.Prime 2))
    (fun k ↦ by rw [Subsingleton.elim k 0]; exact (by norm_num : Nat.Coprime 2 89))
    (fun k ↦ by fin_cases k; exact heckeThetaRel89) coeff_form89_odd_ells (by norm_num) psi89_1_ne
    cert_form89_odd (emb89 D) hP

/-- **The second hyperplane at 89**: `L(g, 1) · L(g ⊗ χ_D, 1) = 0 ⟺ e(D) ∈ psi89_1^⊥`,
`g = form89_1`. -/
theorem mul_eq_zero_iff_mem_hyperplane_89_odd
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m))
    {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (grossPoint w89 (emb89 D))) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 hD_fund form89_1) 1 = 0 ↔
      (fun i ↦ (emb89 D i : ℚ)) ∈ hyperplane (fun i ↦ (psi89_1 i : ℚ)) := by
  rw [mem_hyperplane]
  exact mul_eq_zero_iff_of_gross_formula (ne_zero_of_heckeSeq hhecke) hD_neg.ne
    wpair_psi89_odd_ne_zero (gross_formula_89_odd hhecke hD_neg hD_fund hχ hP)

/-- **The two hyperplanes at 89**: both products of central values vanish exactly when `e(D)` lies
on `psi89_0^⊥ ⊓ psi89_1^⊥`. -/
theorem mul_eq_zero_iff_mem_two_hyperplanes_89
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m))
    {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1)
    (hP : GrossProp64 89 latAll89 hD_fund (grossPoint w89 (emb89 D))) :
    (ModularForm.L two_pos cusp89 1 * ModularForm.L two_pos (twistChiD 89 hD_fund cusp89) 1 = 0 ∧
      ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 hD_fund form89_1) 1 = 0) ↔
      (fun i ↦ (emb89 D i : ℚ)) ∈
        hyperplane (fun i ↦ (psi89_0 i : ℚ)) ⊓ hyperplane (fun i ↦ (psi89_1 i : ℚ)) := by
  rw [Submodule.mem_inf, mul_eq_zero_iff_mem_hyperplane_89 hD_neg hD_fund hχ hP,
    mul_eq_zero_iff_mem_hyperplane_89_odd hhecke hD_neg hD_fund hχ hP]

theorem psi89_odd_deg : (fun i ↦ (psi89_1 i : ℚ)) ∈ (degZero : Submodule ℚ (Fin 8 → ℚ)) :=
  intCast_mem_degZero sum_psi89_1

/-- The equilibrium line lies in both hyperplanes. -/
theorem eisLine_le_two_hyperplanes_89 :
    (eisLine : Submodule ℚ (Fin 8 → ℚ)) ≤
      hyperplane (fun i ↦ (psi89_0 i : ℚ)) ⊓ hyperplane (fun i ↦ (psi89_1 i : ℚ)) :=
  le_inf (eisLine_le_hyperplane psi89_deg) (eisLine_le_hyperplane psi89_odd_deg)

/-- `psi89_1` is odd under the mirror: `psi89_1 ∘ σ = −psi89_1`. -/
theorem psi89_1_comp_mirror : psi89_1 ∘ mirror89 = -psi89_1 := by decide

/-- **A `σ`-invariant vector lies on `psi89_1^⊥`.** -/
theorem mem_hyperplane_odd_of_comp_mirror {e : Fin 8 → ℕ} (he : e ∘ mirror89 = e) :
    (fun i ↦ (e i : ℚ)) ∈ hyperplane (fun i ↦ (psi89_1 i : ℚ)) := by
  rw [natCast_mem_hyperplane_iff]
  have h2 := congrFun he 2
  have h3 := congrFun he 3
  simp only [Function.comp_apply, show mirror89 2 = 3 from rfl, show mirror89 3 = 2 from rfl]
    at h2 h3
  simp [Fin.sum_univ_eight, psi89_1, h2]

/-! ### The `D` of the corpus's lists -/

/-- `D = -3`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_neg_three
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 isFundamentalDiscr_neg_three form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) isFundamentalDiscr_neg_three (chiD_neg_three_of_mod (M := 89) (by norm_num)) prop64_89_neg_three).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_neg_three)

/-- `D = -7`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_m7
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m7 form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) fund_m7 chi89_m7 prop64_89_m7).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_m7)

/-- `D = -19`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_m19
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m19 form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) fund_m19 chi89_m19 prop64_89_m19).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_m19)

/-- `D = -23`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_m23
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m23 form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) fund_m23 chi89_m23 prop64_89_m23).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_m23)

/-- `D = -31`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_m31
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m31 form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) fund_m31 chi89_m31 prop64_89_m31).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_m31)

/-- `D = -43`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_m43
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m43 form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) fund_m43 chi89_m43 prop64_89_m43).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_m43)

/-- `D = -59`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_m59
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m59 form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) fund_m59 chi89_m59 prop64_89_m59).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_m59)

/-- `D = -83`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_m83
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m83 form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) fund_m83 chi89_m83 prop64_89_m83).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_m83)

/-- `D = -103`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_m103
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m103 form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) fund_m103 chi89_m103 prop64_89_m103).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_m103)

/-- `D = -127`: `L(g, 1) · L(g ⊗ χ_D, 1) = 0`, from `e(D) ∘ σ = e(D)`. -/
theorem mul_eq_zero_89_odd_m127
    (hhecke : IsWeightTwoHeckeSeq 89 (fun m ↦ (qExpansion 1 form89_1).coeff m)) :
    ModularForm.L two_pos form89_1 1 * ModularForm.L two_pos (twistChiD 89 fund_m127 form89_1) 1 = 0 :=
  (mul_eq_zero_iff_mem_hyperplane_89_odd hhecke (by norm_num) fund_m127 chi89_m127 prop64_89_m127).mpr
    (mem_hyperplane_odd_of_comp_mirror emb89_comp_mirror_m127)
end TauTrack.Corners.Simplex.Q89
