import TauTrack.Corners.Embeddings.GrossProp64General
import TauTrack.MassFormula.Level61
import TauTrack.MassFormula.Level163
import TauTrack.MassFormula.Level197

/-!
# Unconditional Gross Proposition 6.4 at Levels 61, 163, and 197

Completes the instantiation of `GrossPrime.GrossProp64` for every inert negative fundamental
discriminant `D < 0` across all thirteen `TernarySplit` prime levels (`11, 17, 19, 43, 53, 61,
67, 73, 89, 109, 113, 163, 197`).

Classical (recalled): B. Gross (1987), Prop. 6.4. No novelty is claimed.
-/

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel.LatticeCholesky
open TauTrack.MassFormula
open TauTrack.GrossPrime
open TauTrack.S75.TwistFricke (chiD)

/-- **Gross's Proposition 6.4 at level 61**, for every inert fundamental `D < 0`. -/
theorem grossProp64_61_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (61 : ZMod D.natAbs) = -1) :
    GrossProp64 61 TauTrack.TernarySplit.Q61.latAll61 hD_fund
      (grossPoint TauTrack.TernarySplit.Q61.w61
        (fun i ↦ (ternSet (TauTrack.TernarySplit.Q61.S61 i) (-D)).ncard)) :=
  grossProp64_of_classList_eq Level61.classList61
    (fun i j ↦ (TauTrack.TernarySplit.Q61.qglueAll61_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (TauTrack.TernarySplit.Q61.glueAll61_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Gross's Proposition 6.4 at level 163**, for every inert fundamental `D < 0`. -/
theorem grossProp64_163_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (163 : ZMod D.natAbs) = -1) :
    GrossProp64 163 TauTrack.TernarySplit.Q163.latAll163 hD_fund
      (grossPoint TauTrack.TernarySplit.Q163.w163
        (fun i ↦ (ternSet (TauTrack.TernarySplit.Q163.S163 i) (-D)).ncard)) :=
  grossProp64_of_classList_eq Level163.classList163
    (fun i j ↦ (TauTrack.TernarySplit.Q163.qglueAll163_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (TauTrack.TernarySplit.Q163.glueAll163_spec i i).2.1.symm) hD_neg hD_fund hχ

/-- **Gross's Proposition 6.4 at level 197**, for every inert fundamental `D < 0`. -/
theorem grossProp64_197_all {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (197 : ZMod D.natAbs) = -1) :
    GrossProp64 197 TauTrack.TernarySplit.Q197.latAll197 hD_fund
      (grossPoint TauTrack.TernarySplit.Q197.w197
        (fun i ↦ (ternSet (TauTrack.TernarySplit.Q197.S197 i) (-D)).ncard)) :=
  grossProp64_of_classList_eq Level197.classList197
    (fun i j ↦ (TauTrack.TernarySplit.Q197.qglueAll197_L i j).symm) (fun _ ↦ rfl)
    (fun i ↦ (TauTrack.TernarySplit.Q197.glueAll197_spec i i).2.1.symm) hD_neg hD_fund hχ

end TauTrack.Corners.Embeddings
