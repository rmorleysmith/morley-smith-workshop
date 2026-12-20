module

public import TauTrack.Corners.Embeddings.GrossProp64Trace
public import TauTrack.GrossPrime.Formula

/-!
# Gross's Proposition 6.4 for Every Inert Fundamental Discriminant

Packages `GrossProp64Trace.grossPoint_heightCoeff_eq_grossTraceRHS` into the `GrossPrime.GrossProp64`
interface: for any odd-prime definite quaternion class list `C : MassFormula.ClassList p q₁ q₃ h`
and every negative fundamental discriminant `D < 0` with `χ_D(p) = -1`, the Gross height form
`heightForm L c_D c_D` equals `tr_{p|D| → p}(Θ_K · V_p Θ_K)` with no per-discriminant hypothesis.

* `grossProp64_of_classList`: `GrossProp64 p (fun i j ↦ (C.glue i j).L) hD_fund (grossPoint C.w e_D)`
  with `e_D i = (ternSet (C.glue i i).S₁ (-D)).ncard`.
* `grossProp64_of_classList_eq`: the same statement transported along `L i j = (C.glue i j).L` and
  `S i = (C.glue i i).S₁` (matching the generated `latAll{p}` and `S{p}` definitions).
* `grossProp64_of_classList_optEmb`: the same statement with `e_D i = Nat.card (OptEmb (C.O i) D hd)`.
* `traceMF_eq_heightForm_of_classList`: the modular-form identity
  `traceMF p (p * |D|) (thetaKProd p hD_fund) = heightForm L c_D c_D`.

Classical (recalled): B. Gross, *Heights and the special values of L-series* (1987), Prop. 6.4
and Prop. 8.3. No novelty is claimed.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt
open TauTrack.MassFormula
open TauTrack.GrossPrime
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.S75.TwistFricke (chiD)

variable {q₁ q₃ : ℚ}

/-- **Uniform Gross (1987) Proposition 6.4 on any `ClassList`**: for every negative fundamental
discriminant `D < 0` with `χ_D(p) = -1`, the height form at the Gross point
`c_D = ((ternSet (C.glue i i).S₁ (-D)).ncard / (2 * C.w i))_i` satisfies `GrossPrime.GrossProp64`. -/
theorem grossProp64_of_classList {p h : ℕ} [NeZero h] [NeZero p] (C : ClassList p q₁ q₃ h)
    {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1) :
    GrossProp64 p (fun i j ↦ (C.glue i j).L) hD_fund
      (grossPoint C.w (fun i ↦ (ternSet (C.glue i i).S₁ (-D)).ncard)) := by
  intro m
  rw [coeff_heightForm]
  dsimp only [grossPoint]
  exact grossPoint_heightCoeff_eq_grossTraceRHS C hD_neg hD_fund hχp m

/-- Transport `grossProp64_of_classList` along explicit `L`, `w`, `S` matching a `ClassList`. -/
theorem grossProp64_of_classList_eq {p h : ℕ} [NeZero h] [NeZero p] (C : ClassList p q₁ q₃ h)
    {L : Fin h → Fin h → EvenQuatGram p} {w : Fin h → ℕ} {S : Fin h → Matrix (Fin 3) (Fin 3) ℤ}
    (hL : ∀ i j, L i j = (C.glue i j).L) (hw : ∀ i, w i = C.w i)
    (hS : ∀ i, S i = (C.glue i i).S₁)
    {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1) :
    GrossProp64 p L hD_fund (grossPoint w (fun i ↦ (ternSet (S i) (-D)).ncard)) := by
  have hL' : L = fun i j ↦ (C.glue i j).L := funext fun i ↦ funext fun j ↦ hL i j
  have hw' : w = C.w := funext hw
  have hS' : S = fun i ↦ (C.glue i i).S₁ := funext hS
  rw [hL', hw', hS']
  exact grossProp64_of_classList C hD_neg hD_fund hχp

/-- **Uniform Gross (1987) Proposition 6.4 in terms of `OptEmb` counts**:
`e_D i = Nat.card (OptEmb (C.O i) D hd)`. -/
theorem grossProp64_of_classList_optEmb {p h : ℕ} [NeZero h] [NeZero p] (C : ClassList p q₁ q₃ h)
    {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1) :
    GrossProp64 p (fun i j ↦ (C.glue i j).L) hD_fund
      (grossPoint C.w (fun i ↦ Nat.card (OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one))) := by
  have he : (fun i ↦ Nat.card (OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one)) =
      (fun i ↦ (ternSet (C.glue i i).S₁ (-D)).ncard) :=
    funext fun i ↦ classList_natCard_optEmb_eq_ncard_ternSet C i hD_neg hD_fund
  rw [he]
  exact grossProp64_of_classList C hD_neg hD_fund hχp

/-- **Gross (1987) Proposition 6.4 as a modular-form identity**:
`tr_{p|D| → p}(Θ_K · V_p Θ_K) = heightForm L c_D c_D` in `M₂(Γ₀(p))`. -/
theorem traceMF_eq_heightForm_of_classList {p h : ℕ} [NeZero h] [NeZero p]
    (C : ClassList p q₁ q₃ h)
    {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1) :
    traceMF p (p * D.natAbs) (dvd_mul_right p D.natAbs) (thetaKProd p hD_fund) =
      heightForm (fun i j ↦ (C.glue i j).L)
        (grossPoint C.w (fun i ↦ (ternSet (C.glue i i).S₁ (-D)).ncard))
        (grossPoint C.w (fun i ↦ (ternSet (C.glue i i).S₁ (-D)).ncard)) :=
  traceMF_eq_heightForm (fun i j ↦ (C.glue i j).L) hD_neg hD_fund hχp
    (grossProp64_of_classList C hD_neg hD_fund hχp)

end TauTrack.Corners.Embeddings
