module

public import TauTrack.Corners.Embeddings.AmplitudeRule
public import TauTrack.MassFormula.Level109
public import TauTrack.MassFormula.Level113
public import TauTrack.GrossPrime.Q109GrossPrimeD
public import TauTrack.GrossPrime.Q113GrossSmall

/-!
# Unconditional Gross Proposition 6.4, Gross's Formula, and the Amplitude Rule at Levels 109 and 113

For each level `p ∈ {109, 113}` and every negative fundamental discriminant `D < 0`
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

/-! ## Level 109 -/

section Level109

open TauTrack.TernarySplit.Q109 TauTrack.GrossPrime.Q109 TauTrack.MassFormula.Level109
open TauTrack.Level109

/-- **Gross's Proposition 6.4 at level 109**, for every inert fundamental `D < 0`. -/
theorem grossProp64_109_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1) :
    GrossProp64 109 latAll109 hD_fund (grossPoint w109 (emb109 D)) :=
  grossProp64_of_classList_eq classList109 (fun i j ↦ (qglueAll109_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll109_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 109**, for every inert fundamental `D < 0`. -/
theorem gross_formula_109_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp109 1 *
        ModularForm.L two_pos (twistChiD 109 hD_fund cusp109) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp109 (CuspForm.toModularFormₗ cusp109) *
        (((∑ i, (psi109_0 i : ℚ) * emb109 D i) ^ 2 / 4 : ℚ) : ℂ) :=
  gross_formula_109 hD_neg hD_fund hχ (grossProp64_109_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 109**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_109 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1) :
    (∑ i, (psi109_0 i : ℚ) * (emb109 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos cusp109 1 *
        ModularForm.L two_pos (twistChiD 109 hD_fund cusp109) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq109)
    (by norm_num) (gross_formula_109_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 109**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_109_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1) :
    (∑ i, (psi109_0 i : ℚ) * (emb109 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos cusp109 1 *
        ModularForm.L two_pos (twistChiD 109 hD_fund cusp109) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq109)
    (by norm_num) (gross_formula_109_all hD_neg hD_fund hχ)

/-- **Unconditional twist nonvanishing criterion at level 109**, for every inert fundamental `D < 0`. -/
theorem twist_L_ne_zero_iff_109 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (109 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 109 hD_fund cusp109) 1 ≠ 0 ↔
      (∑ i, (psi109_0 i : ℚ) * (emb109 D i : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq109)
    central_values_ne_zero_109_m11.1 (by norm_num) (gross_formula_109_all hD_neg hD_fund hχ)

end Level109

/-! ## Level 113 -/

section Level113

open TauTrack.TernarySplit.Q113 TauTrack.GrossPrime.Q113 TauTrack.MassFormula.Level113
open TauTrack.Level113

/-- **Gross's Proposition 6.4 at level 113**, for every inert fundamental `D < 0`. -/
theorem grossProp64_113_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (113 : ZMod D.natAbs) = -1) :
    GrossProp64 113 latAll113 hD_fund (grossPoint w113 (emb113 D)) :=
  grossProp64_of_classList_eq classList113 (fun i j ↦ (qglueAll113_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll113_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 113**, for every inert fundamental `D < 0`. -/
theorem gross_formula_113_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (113 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp113 1 *
        ModularForm.L two_pos (twistChiD 113 hD_fund cusp113) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp113 (CuspForm.toModularFormₗ cusp113) *
        (((∑ i, (psi113_0 i : ℚ) * emb113 D i) ^ 2 / 12 : ℚ) : ℂ) :=
  gross_formula_113 hD_neg hD_fund hχ (grossProp64_113_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 113**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_113 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (113 : ZMod D.natAbs) = -1) :
    (∑ i, (psi113_0 i : ℚ) * (emb113 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos cusp113 1 *
        ModularForm.L two_pos (twistChiD 113 hD_fund cusp113) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq113)
    (by norm_num) (gross_formula_113_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 113**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_113_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (113 : ZMod D.natAbs) = -1) :
    (∑ i, (psi113_0 i : ℚ) * (emb113 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos cusp113 1 *
        ModularForm.L two_pos (twistChiD 113 hD_fund cusp113) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq113)
    (by norm_num) (gross_formula_113_all hD_neg hD_fund hχ)

/-- **Unconditional twist nonvanishing criterion at level 113**, for every inert fundamental `D < 0`. -/
theorem twist_L_ne_zero_iff_113 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (113 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 113 hD_fund cusp113) 1 ≠ 0 ↔
      (∑ i, (psi113_0 i : ℚ) * (emb113 D i : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq113)
    central_values_ne_zero_113_neg_three.1 (by norm_num) (gross_formula_113_all hD_neg hD_fund hχ)

end Level113

end TauTrack.Corners.Embeddings
