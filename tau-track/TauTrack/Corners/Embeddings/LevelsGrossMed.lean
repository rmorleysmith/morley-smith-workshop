module

public import TauTrack.Corners.Embeddings.AmplitudeRule
public import TauTrack.MassFormula.Level67
public import TauTrack.MassFormula.Level73
public import TauTrack.MassFormula.Level89
public import TauTrack.GrossPrime.Q67GrossSmall
public import TauTrack.GrossPrime.Q73GrossPrimeD
public import TauTrack.GrossPrime.Q89GrossSmall

/-!
# Unconditional Gross Proposition 6.4, Gross's Formula, and the Amplitude Rule at Levels 67, 73, 89

For each level `p ∈ {67, 73, 89}` and every negative fundamental discriminant `D < 0`
with `χ_D(p) = -1` (no per-discriminant hypothesis):

* `grossProp64_{p}_all`: discharges `GrossPrime.GrossProp64 p latAll{p} hD_fund (grossPoint w{p} (emb{p} D))`.
* `gross_formula_{p}_all`: unconditional Gross formula with no `GrossProp64` hypothesis.
* `amplitude_rule_{p}`, `amplitude_rule_{p}_eq_zero`:
  `∑ i, (psi{p}_0 i : ℚ) * emb{p} D i ≠ 0 ↔ L(f, 1) * L(f ⊗ χ_D, 1) ≠ 0`.
* `twist_L_ne_zero_iff_{p}`: unconditional corollary
  `L(f ⊗ χ_D, 1) ≠ 0 ↔ ∑ i, (psi{p}_0 i : ℚ) * emb{p} D i ≠ 0`.

Classical (recalled): B. Gross (1987), Prop. 6.4, Prop. 11.2, Cor. 11.6; J.-L. Waldspurger (1981).
No novelty is claimed.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt
open TauTrack.MassFormula
open TauTrack.GrossPrime
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.S75.TwistFricke (chiD)

/-! ## Level 67 -/

section Level67

open TauTrack.TernarySplit.Q67 TauTrack.GrossPrime.Q67 TauTrack.MassFormula.Level67
open TauTrack.Level67

/-- **Gross's Proposition 6.4 at level 67**, for every inert fundamental `D < 0`. -/
theorem grossProp64_67_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1) :
    GrossProp64 67 latAll67 hD_fund (grossPoint w67 (emb67 D)) :=
  grossProp64_of_classList_eq classList67 (fun i j ↦ (qglueAll67_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll67_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 67**, for every inert fundamental `D < 0`. -/
theorem gross_formula_67_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp67 1 *
        ModularForm.L two_pos (twistChiD 67 hD_fund cusp67) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp67 (CuspForm.toModularFormₗ cusp67) *
        (((∑ i, (psi67_0 i : ℚ) * emb67 D i) ^ 2 / 5 : ℚ) : ℂ) :=
  gross_formula_67 hD_neg hD_fund hχ (grossProp64_67_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 67**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_67 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1) :
    (∑ i, (psi67_0 i : ℚ) * (emb67 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos cusp67 1 *
        ModularForm.L two_pos (twistChiD 67 hD_fund cusp67) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq67)
    (by norm_num) (gross_formula_67_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 67**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_67_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1) :
    (∑ i, (psi67_0 i : ℚ) * (emb67 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos cusp67 1 *
        ModularForm.L two_pos (twistChiD 67 hD_fund cusp67) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq67)
    (by norm_num) (gross_formula_67_all hD_neg hD_fund hχ)

/-- **Unconditional twist nonvanishing criterion at level 67**, for every inert fundamental `D < 0`. -/
theorem twist_L_ne_zero_iff_67 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (67 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 67 hD_fund cusp67) 1 ≠ 0 ↔
      (∑ i, (psi67_0 i : ℚ) * (emb67 D i : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq67)
    central_values_ne_zero_67_neg_four.1 (by norm_num) (gross_formula_67_all hD_neg hD_fund hχ)

end Level67

/-! ## Level 73 -/

section Level73

open TauTrack.TernarySplit.Q73 TauTrack.GrossPrime.Q73 TauTrack.MassFormula.Level73
open TauTrack.Level73

/-- **Gross's Proposition 6.4 at level 73**, for every inert fundamental `D < 0`. -/
theorem grossProp64_73_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1) :
    GrossProp64 73 latAll73 hD_fund (grossPoint w73 (emb73 D)) :=
  grossProp64_of_classList_eq classList73 (fun i j ↦ (qglueAll73_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll73_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 73**, for every inert fundamental `D < 0`. -/
theorem gross_formula_73_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp73 1 *
        ModularForm.L two_pos (twistChiD 73 hD_fund cusp73) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp73 (CuspForm.toModularFormₗ cusp73) *
        (((∑ i, (psi73_0 i : ℚ) * emb73 D i) ^ 2 / 6 : ℚ) : ℂ) :=
  gross_formula_73 hD_neg hD_fund hχ (grossProp64_73_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 73**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_73 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1) :
    (∑ i, (psi73_0 i : ℚ) * (emb73 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos cusp73 1 *
        ModularForm.L two_pos (twistChiD 73 hD_fund cusp73) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq73)
    (by norm_num) (gross_formula_73_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 73**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_73_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1) :
    (∑ i, (psi73_0 i : ℚ) * (emb73 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos cusp73 1 *
        ModularForm.L two_pos (twistChiD 73 hD_fund cusp73) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq73)
    (by norm_num) (gross_formula_73_all hD_neg hD_fund hχ)

/-- **Unconditional twist nonvanishing criterion at level 73**, for every inert fundamental `D < 0`. -/
theorem twist_L_ne_zero_iff_73 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (73 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 73 hD_fund cusp73) 1 ≠ 0 ↔
      (∑ i, (psi73_0 i : ℚ) * (emb73 D i : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq73)
    central_values_ne_zero_73_m7.1 (by norm_num) (gross_formula_73_all hD_neg hD_fund hχ)

end Level73

/-! ## Level 89 -/

section Level89

open TauTrack.TernarySplit.Q89 TauTrack.GrossPrime.Q89 TauTrack.MassFormula.Level89
open TauTrack.Level89

/-- **Gross's Proposition 6.4 at level 89**, for every inert fundamental `D < 0`. -/
theorem grossProp64_89_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1) :
    GrossProp64 89 latAll89 hD_fund (grossPoint w89 (emb89 D)) :=
  grossProp64_of_classList_eq classList89 (fun i j ↦ (qglueAll89_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll89_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 89**, for every inert fundamental `D < 0`. -/
theorem gross_formula_89_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp89 1 *
        ModularForm.L two_pos (twistChiD 89 hD_fund cusp89) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp89 (CuspForm.toModularFormₗ cusp89) *
        (((∑ i, (psi89_0 i : ℚ) * emb89 D i) ^ 2 / 10 : ℚ) : ℂ) :=
  gross_formula_89 hD_neg hD_fund hχ (grossProp64_89_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 89**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_89 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1) :
    (∑ i, (psi89_0 i : ℚ) * (emb89 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos cusp89 1 *
        ModularForm.L two_pos (twistChiD 89 hD_fund cusp89) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq89)
    (by norm_num) (gross_formula_89_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 89**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_89_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1) :
    (∑ i, (psi89_0 i : ℚ) * (emb89 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos cusp89 1 *
        ModularForm.L two_pos (twistChiD 89 hD_fund cusp89) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq89)
    (by norm_num) (gross_formula_89_all hD_neg hD_fund hχ)

/-- **Unconditional twist nonvanishing criterion at level 89**, for every inert fundamental `D < 0`. -/
theorem twist_L_ne_zero_iff_89 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (89 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 89 hD_fund cusp89) 1 ≠ 0 ↔
      (∑ i, (psi89_0 i : ℚ) * (emb89 D i : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq89)
    central_values_ne_zero_89_neg_three.1 (by norm_num) (gross_formula_89_all hD_neg hD_fund hχ)

end Level89

end TauTrack.Corners.Embeddings
