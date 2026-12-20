module

public import TauTrack.Corners.Embeddings.AmplitudeRule
public import TauTrack.MassFormula.Level11
public import TauTrack.MassFormula.Level17
public import TauTrack.MassFormula.Level19
public import TauTrack.MassFormula.Level43
public import TauTrack.MassFormula.Level53
public import TauTrack.GrossPrime.Q11GrossSmall
public import TauTrack.GrossPrime.Q17GrossSmall
public import TauTrack.GrossPrime.Q19GrossSmall
public import TauTrack.Corners.Twists.Q43Gross
public import TauTrack.Corners.Twists.Q53Gross

/-!
# Unconditional Gross Proposition 6.4, Gross's Formula, and the Amplitude Rule at Levels 11, 17, 19, 43, 53

For each level `p ∈ {11, 17, 19, 43, 53}` and every negative fundamental discriminant `D < 0`
with `χ_D(p) = -1` (no per-discriminant hypothesis):

* `grossProp64_{p}_all`: discharges `GrossPrime.GrossProp64 p latAll{p} hD_fund (grossPoint w{p} (emb{p} D))`.
* `gross_formula_{p}_all`: unconditional Gross formula with no `GrossProp64` hypothesis.
* `amplitude_rule_{p}`, `amplitude_rule_{p}_eq_zero`:
  `∑ i, (psi{p}_0 i : ℚ) * emb{p} D i ≠ 0 ↔ L(f, 1) * L(f ⊗ χ_D, 1) ≠ 0`.
* `twist_L_ne_zero_iff_{11,17,19}`: unconditional corollary
  `L(f ⊗ χ_D, 1) ≠ 0 ↔ ∑ i, (psi{p}_0 i : ℚ) * emb{p} D i ≠ 0`
  at the rank-zero levels `11, 17, 19`.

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

/-! ## Level 11 -/

section Level11

open TauTrack.TernarySplit.Q11 TauTrack.GrossPrime.Q11 TauTrack.MassFormula.Level11

/-- **Gross's Proposition 6.4 at level 11**, for every inert fundamental `D < 0`. -/
theorem grossProp64_11_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    GrossProp64 11 latAll11 hD_fund (grossPoint w11 (emb11 D)) :=
  grossProp64_of_classList_eq classList11 (fun i j ↦ (qglueAll11_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll11_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 11**, for every inert fundamental `D < 0`. -/
theorem gross_formula_11_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund eta11Form) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF eta11Form (CuspForm.toModularFormₗ eta11Form) *
        (((∑ i, (psi11_0 i : ℚ) * emb11 D i) ^ 2 / 5 : ℚ) : ℂ) :=
  gross_formula_11 hD_neg hD_fund hχ (grossProp64_11_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 11**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (∑ i, (psi11_0 i : ℚ) * (emb11 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund eta11Form) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq11)
    (by norm_num) (gross_formula_11_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 11**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_11_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (∑ i, (psi11_0 i : ℚ) * (emb11 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund eta11Form) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq11)
    (by norm_num) (gross_formula_11_all hD_neg hD_fund hχ)

/-- **Unconditional twist nonvanishing criterion at level 11**, for every inert fundamental `D < 0`. -/
theorem twist_L_ne_zero_iff_11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 11 hD_fund eta11Form) 1 ≠ 0 ↔
      (∑ i, (psi11_0 i : ℚ) * (emb11 D i : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq11)
    central_values_ne_zero_11_neg_four.1 (by norm_num) (gross_formula_11_all hD_neg hD_fund hχ)

end Level11

/-! ## Level 17 -/

section Level17

open TauTrack.TernarySplit.Q17 TauTrack.GrossPrime.Q17 TauTrack.MassFormula.Level17
open TauTrack.BSDLadder.Level17

/-- **Gross's Proposition 6.4 at level 17**, for every inert fundamental `D < 0`. -/
theorem grossProp64_17_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1) :
    GrossProp64 17 latAll17 hD_fund (grossPoint w17 (emb17 D)) :=
  grossProp64_of_classList_eq classList17 (fun i j ↦ (qglueAll17_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll17_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 17**, for every inert fundamental `D < 0`. -/
theorem gross_formula_17_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp17 1 *
        ModularForm.L two_pos (twistChiD 17 hD_fund cusp17) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp17 (CuspForm.toModularFormₗ cusp17) *
        (((∑ i, (psi17_0 i : ℚ) * emb17 D i) ^ 2 / 4 : ℚ) : ℂ) :=
  gross_formula_17 hD_neg hD_fund hχ (grossProp64_17_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 17**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_17 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1) :
    (∑ i, (psi17_0 i : ℚ) * (emb17 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos cusp17 1 *
        ModularForm.L two_pos (twistChiD 17 hD_fund cusp17) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq17)
    (by norm_num) (gross_formula_17_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 17**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_17_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1) :
    (∑ i, (psi17_0 i : ℚ) * (emb17 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos cusp17 1 *
        ModularForm.L two_pos (twistChiD 17 hD_fund cusp17) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq17)
    (by norm_num) (gross_formula_17_all hD_neg hD_fund hχ)

/-- **Unconditional twist nonvanishing criterion at level 17**, for every inert fundamental `D < 0`. -/
theorem twist_L_ne_zero_iff_17 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (17 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 17 hD_fund cusp17) 1 ≠ 0 ↔
      (∑ i, (psi17_0 i : ℚ) * (emb17 D i : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq17)
    central_values_ne_zero_17_neg_three.1 (by norm_num) (gross_formula_17_all hD_neg hD_fund hχ)

end Level17

/-! ## Level 19 -/

section Level19

open TauTrack.TernarySplit.Q19 TauTrack.GrossPrime.Q19 TauTrack.MassFormula.Level19
open TauTrack.BSDLadder.Level19

/-- **Gross's Proposition 6.4 at level 19**, for every inert fundamental `D < 0`. -/
theorem grossProp64_19_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1) :
    GrossProp64 19 latAll19 hD_fund (grossPoint w19 (emb19 D)) :=
  grossProp64_of_classList_eq classList19 (fun i j ↦ (qglueAll19_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll19_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 19**, for every inert fundamental `D < 0`. -/
theorem gross_formula_19_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp19 1 *
        ModularForm.L two_pos (twistChiD 19 hD_fund cusp19) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp19 (CuspForm.toModularFormₗ cusp19) *
        (((∑ i, (psi19_0 i : ℚ) * emb19 D i) ^ 2 / 3 : ℚ) : ℂ) :=
  gross_formula_19 hD_neg hD_fund hχ (grossProp64_19_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 19**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_19 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1) :
    (∑ i, (psi19_0 i : ℚ) * (emb19 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos cusp19 1 *
        ModularForm.L two_pos (twistChiD 19 hD_fund cusp19) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq19)
    (by norm_num) (gross_formula_19_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 19**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_19_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1) :
    (∑ i, (psi19_0 i : ℚ) * (emb19 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos cusp19 1 *
        ModularForm.L two_pos (twistChiD 19 hD_fund cusp19) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq19)
    (by norm_num) (gross_formula_19_all hD_neg hD_fund hχ)

/-- **Unconditional twist nonvanishing criterion at level 19**, for every inert fundamental `D < 0`. -/
theorem twist_L_ne_zero_iff_19 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (19 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 19 hD_fund cusp19) 1 ≠ 0 ↔
      (∑ i, (psi19_0 i : ℚ) * (emb19 D i : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq19)
    central_values_ne_zero_19_neg_four.1 (by norm_num) (gross_formula_19_all hD_neg hD_fund hχ)

end Level19

/-! ## Level 43 -/

section Level43

open TauTrack.TernarySplit.Q43 TauTrack.Corners.Twists.Q43 TauTrack.MassFormula.Level43
open TauTrack.BSDLadder.Newform43

/-- **Gross's Proposition 6.4 at level 43**, for every inert fundamental `D < 0`. -/
theorem grossProp64_43_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (43 : ZMod D.natAbs) = -1) :
    GrossProp64 43 latAll43 hD_fund (grossPoint w43 (emb43 D)) :=
  grossProp64_of_classList_eq classList43 (fun i j ↦ (qglueAll43_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll43_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 43**, for every inert fundamental `D < 0`. -/
theorem gross_formula_43_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (43 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp43 1 *
        ModularForm.L two_pos (twistChiD 43 hD_fund cusp43) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp43 (CuspForm.toModularFormₗ cusp43) *
        (((∑ i, (psi43_0 i : ℚ) * emb43 D i) ^ 2 / 2 : ℚ) : ℂ) :=
  gross_formula_43 hD_neg hD_fund hχ (grossProp64_43_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 43**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_43 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (43 : ZMod D.natAbs) = -1) :
    (∑ i, (psi43_0 i : ℚ) * (emb43 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos cusp43 1 *
        ModularForm.L two_pos (twistChiD 43 hD_fund cusp43) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq43)
    (by norm_num) (gross_formula_43_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 43**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_43_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (43 : ZMod D.natAbs) = -1) :
    (∑ i, (psi43_0 i : ℚ) * (emb43 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos cusp43 1 *
        ModularForm.L two_pos (twistChiD 43 hD_fund cusp43) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq43)
    (by norm_num) (gross_formula_43_all hD_neg hD_fund hχ)

end Level43

/-! ## Level 53 -/

section Level53

open TauTrack.TernarySplit.Q53 TauTrack.Corners.Twists.Q53 TauTrack.MassFormula.Level53
open TauTrack.BSDLadder.Level53

/-- **Gross's Proposition 6.4 at level 53**, for every inert fundamental `D < 0`. -/
theorem grossProp64_53_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (53 : ZMod D.natAbs) = -1) :
    GrossProp64 53 latAll53 hD_fund (grossPoint w53 (emb53 D)) :=
  grossProp64_of_classList_eq classList53 (fun i j ↦ (qglueAll53_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (glueAll53_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Unconditional Gross formula at level 53**, for every inert fundamental `D < 0`. -/
theorem gross_formula_53_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (53 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp53 1 *
        ModularForm.L two_pos (twistChiD 53 hD_fund cusp53) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF cusp53 (CuspForm.toModularFormₗ cusp53) *
        (((∑ i, (psi53_0 i : ℚ) * emb53 D i) ^ 2 / 2 : ℚ) : ℂ) :=
  gross_formula_53 hD_neg hD_fund hχ (grossProp64_53_all hD_neg hD_fund hχ)

/-- **Amplitude rule at level 53**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_53 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (53 : ZMod D.natAbs) = -1) :
    (∑ i, (psi53_0 i : ℚ) * (emb53 D i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos cusp53 1 *
        ModularForm.L two_pos (twistChiD 53 hD_fund cusp53) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq53)
    (by norm_num) (gross_formula_53_all hD_neg hD_fund hχ)

/-- **Vanishing form of the amplitude rule at level 53**, for every inert fundamental `D < 0`. -/
theorem amplitude_rule_53_eq_zero {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (53 : ZMod D.natAbs) = -1) :
    (∑ i, (psi53_0 i : ℚ) * (emb53 D i : ℚ)) = 0 ↔
      ModularForm.L two_pos cusp53 1 *
        ModularForm.L two_pos (twistChiD 53 hD_fund cusp53) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq isWeightTwoHeckeSeq53)
    (by norm_num) (gross_formula_53_all hD_neg hD_fund hχ)

end Level53

end TauTrack.Corners.Embeddings
