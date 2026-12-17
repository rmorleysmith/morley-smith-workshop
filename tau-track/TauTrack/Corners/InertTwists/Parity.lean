import TauTrack.Corners.Embeddings.LevelsGrossSmall
import TauTrack.Corners.Embeddings.LevelsGrossMed
import TauTrack.Corners.Embeddings.LevelsGrossLarge
import TauTrack.RankLadder.Geometric.Basic

/-!
# Where the CM points live, for every negative fundamental discriminant

Eichler's optimal embedding count (1955) determines exactly when the entire
ternary vector is zero. This differs from its projection on a single eigenline
being zero. The equality of indicators includes ramified D. Its interpretation
as a root number uses the coprimality condition in RankLadder.Parity.
-/

open TauCeti TauCeti.GlobalNumberFields TauCeti.Multiquadratic TauCeti.QuadraticOrder
open TauTrack.MassFormula TauTrack.Corners.Embeddings
open TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier.QuadFieldConj
open TauTrack.RankLadder TauTrack.RankLadder.Geometric

namespace TauTrack.Corners.InertTwists

variable {p h : ℕ} [NeZero h] {a b : ℚ} (C : ClassList p a b h) {D : ℤ}

/-- Transport Eichler's count to any ternary presentation of the diagonal lattices. -/
theorem emb_eq_zero_iff_split (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    {S : Fin h → Matrix (Fin 3) (Fin 3) ℤ} (hs : ∀ i, S i = (C.glue i i).S₁) :
    (fun i ↦ (ternSet (S i) (-D)).ncard) = 0 ↔
      fundamentalDiscriminantChar D hf (p : ZMod D.natAbs) = 1 := by
  let : Fact (¬ IsSquare D) := fact_not_isSquare_of_neg hn
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  have hp := (hp_prime C).odd_of_ne_two (hp_ne_two C)
  rw [Geometric.fundamentalDiscriminantChar_natCast_eq_jacobiSym hf hp]
  let hd := hf.emod_four_eq_zero_or_one
  have hh : 0 < Nat.card (Pic (numberFieldOrder D hd)) := by
    rw [Nat.card_congr (picEquivClassGroup hn hf).toEquiv]
    exact Nat.card_pos
  have hu : 0 < Nat.card (numberFieldOrder D hd).toSubalgebraˣ := by
    rw [numberFieldOrder_toSubalgebra, card_units_of_neg D hd hn]
    split_ifs <;> decide
  refine eq_zero_iff_of_eichlerCount C.w_pos hh hu ?_
  unfold EichlerCount
  simp_rw [hs, ← classList_natCard_optEmb_eq_ncard_ternSet C _ hn hf]
  exact eichler_E1 C hn hd (hf.2.2 p (hp_prime C) hp)

/-- The geometric parity bit on an arbitrary class list. -/
theorem parityBit_of_classList (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    {S : Fin h → Matrix (Fin 3) (Fin 3) ℤ} (hs : ∀ i, S i = (C.glue i i).S₁) :
    parityBit hf p = if (fun i ↦ (ternSet (S i) (-D)).ncard) = 0 then 1 else 0 := by
  unfold parityBit
  simp only [emb_eq_zero_iff_split C hn hf hs]

open TauTrack.TernarySplit.Q11 TauTrack.GrossPrime.Q11 TauTrack.MassFormula.Level11 in
theorem parityBit11 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) :
    parityBit hf 11 = if emb11 D = 0 then 1 else 0 :=
  parityBit_of_classList classList11 hn hf (S := S11) (fun i ↦ (glueAll11_spec i i).2.1.symm)

open TauTrack.TernarySplit.Q17 TauTrack.GrossPrime.Q17 TauTrack.MassFormula.Level17 in
theorem parityBit17 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) :
    parityBit hf 17 = if emb17 D = 0 then 1 else 0 :=
  parityBit_of_classList classList17 hn hf (S := S17) (fun i ↦ (glueAll17_spec i i).2.1.symm)

open TauTrack.TernarySplit.Q19 TauTrack.GrossPrime.Q19 TauTrack.MassFormula.Level19 in
theorem parityBit19 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) :
    parityBit hf 19 = if emb19 D = 0 then 1 else 0 :=
  parityBit_of_classList classList19 hn hf (S := S19) (fun i ↦ (glueAll19_spec i i).2.1.symm)

open TauTrack.TernarySplit.Q67 TauTrack.GrossPrime.Q67 TauTrack.MassFormula.Level67 in
theorem parityBit67 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) :
    parityBit hf 67 = if emb67 D = 0 then 1 else 0 :=
  parityBit_of_classList classList67 hn hf (S := S67) (fun i ↦ (glueAll67_spec i i).2.1.symm)

open TauTrack.TernarySplit.Q73 TauTrack.GrossPrime.Q73 TauTrack.MassFormula.Level73 in
theorem parityBit73 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) :
    parityBit hf 73 = if emb73 D = 0 then 1 else 0 :=
  parityBit_of_classList classList73 hn hf (S := S73) (fun i ↦ (glueAll73_spec i i).2.1.symm)

open TauTrack.TernarySplit.Q89 TauTrack.GrossPrime.Q89 TauTrack.MassFormula.Level89 in
theorem parityBit89 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) :
    parityBit hf 89 = if emb89 D = 0 then 1 else 0 :=
  parityBit_of_classList classList89 hn hf (S := S89) (fun i ↦ (glueAll89_spec i i).2.1.symm)

open TauTrack.TernarySplit.Q109 TauTrack.GrossPrime.Q109 TauTrack.MassFormula.Level109 in
theorem parityBit109 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) :
    parityBit hf 109 = if emb109 D = 0 then 1 else 0 :=
  parityBit_of_classList classList109 hn hf (S := S109) (fun i ↦ (glueAll109_spec i i).2.1.symm)

open TauTrack.TernarySplit.Q113 TauTrack.GrossPrime.Q113 TauTrack.MassFormula.Level113 in
theorem parityBit113 (hn : D < 0) (hf : Int.IsFundamentalDiscr D) :
    parityBit hf 113 = if emb113 D = 0 then 1 else 0 :=
  parityBit_of_classList classList113 hn hf (S := S113) (fun i ↦ (glueAll113_spec i i).2.1.symm)

end TauTrack.Corners.InertTwists
