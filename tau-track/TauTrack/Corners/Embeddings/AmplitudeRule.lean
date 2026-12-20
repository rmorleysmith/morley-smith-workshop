module

public import TauTrack.Corners.Embeddings.GrossProp64General
public import TauTrack.GrossPrime.SmallD

/-!
# The Amplitude Rule for Every Inert Fundamental Discriminant

Generalises `TauTrack.Corners.Twists.Rule.corner_rule` from the two corners `D = −3, −4` to
every negative fundamental discriminant `D < 0` in which the prime level `p` is inert
(`χ_D(p) = −1`).

Given any odd-prime definite quaternion class list `C : MassFormula.ClassList p q₁ q₃ h`,
a normalised weight-two newform `f ∈ S₂(Γ₀(p))` with real coefficients, and its Brandt eigenline
`ψ` with Eichler's identity and Hecke-theta certificate:

* `gross_formula_of_classList`: **unconditional Gross formula for every inert fundamental `D < 0`**,
  discharging `GrossPrime.GrossProp64` via `GrossProp64General.grossProp64_of_classList`:
  `√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = 2π² · ⟨f, f⟩ · (Σ_i ψ_i e_i(D))² / ⟨ψ, ψ⟩`.
* `amplitude_rule_of_gross_formula`, `amplitude_rule_eq_zero_of_gross_formula`,
  `twist_L_ne_zero_iff_of_gross_formula`: extract the equivalence
  `Σ_i ψ_i e_i(D) ≠ 0 ↔ L(f, 1) · L(f ⊗ χ_D, 1) ≠ 0` (and the `L(f, 1) ≠ 0` corollary
  `L(f ⊗ χ_D, 1) ≠ 0 ↔ Σ_i ψ_i e_i(D) ≠ 0`) from any instance of Gross's formula.
* `amplitude_rule_of_classList`, `amplitude_rule_eq_zero_of_classList`,
  `twist_L_ne_zero_iff_of_classList`: the uniform amplitude rule on any `ClassList` with
  `e_i(D) = (ternSet (C.glue i i).S₁ (-D)).ncard`, and `_optEmb` variants with
  `e_i(D) = Nat.card (OptEmb (C.O i) D hd)`.

Classical (recalled): B. Gross, *Heights and the special values of L-series* (1987),
Prop. 6.4, Prop. 11.2, Cor. 11.6; J.-L. Waldspurger (1981). No novelty is claimed.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt
open TauTrack.MassFormula
open TauTrack.GrossPrime
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.S75.TwistFricke (chiD)

variable {q₁ q₃ : ℚ}

/-! ## Section 1: Extracting the amplitude rule from Gross's formula -/

section FromGrossFormula

/-- **The amplitude rule from any instance of Gross's formula**:
`Σ_i ψ_i e_i ≠ 0 ↔ L(f, 1) · L(f ⊗ χ_D, 1) ≠ 0`. -/
theorem amplitude_rule_of_gross_formula {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} (hf : f ≠ 0)
    {ψ : ι → ℤ} {e : ι → ℕ} {q : ℚ} (hq : q ≠ 0)
    (hGF : (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD N hD_fund f) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((∑ i, (ψ i : ℚ) * (e i : ℚ)) ^ 2 / q : ℚ) : ℂ)) :
    (∑ i, (ψ i : ℚ) * (e i : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N hD_fund f) 1 ≠ 0 := by
  have hP : peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) ≠ 0 :=
    (GrossProjections.peterssonInnerCosetsMF_self_pos hf).1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt (D.natAbs : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
    exact_mod_cast this.ne'
  have key : ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N hD_fund f) 1 =
      (Real.sqrt (D.natAbs : ℝ) : ℂ)⁻¹ * (2 * (Real.pi : ℂ) ^ 2 *
        peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((∑ i, (ψ i : ℚ) * (e i : ℚ)) ^ 2 / q : ℚ) : ℂ)) := by
    rw [← hGF]
    field_simp [hsq]
  rw [key]
  constructor
  · intro hamp
    have hq_ne : (((∑ i, (ψ i : ℚ) * (e i : ℚ)) ^ 2 / q : ℚ) : ℂ) ≠ 0 := by
      exact_mod_cast div_ne_zero (pow_ne_zero 2 hamp) hq
    exact mul_ne_zero (inv_ne_zero hsq)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hpi)) hP) hq_ne)
  · intro hne hamp
    apply hne
    simp [hamp]

/-- **Vanishing form of the amplitude rule**:
`Σ_i ψ_i e_i = 0 ↔ L(f, 1) · L(f ⊗ χ_D, 1) = 0`. -/
theorem amplitude_rule_eq_zero_of_gross_formula {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} (hf : f ≠ 0)
    {ψ : ι → ℤ} {e : ι → ℕ} {q : ℚ} (hq : q ≠ 0)
    (hGF : (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD N hD_fund f) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((∑ i, (ψ i : ℚ) * (e i : ℚ)) ^ 2 / q : ℚ) : ℂ)) :
    (∑ i, (ψ i : ℚ) * (e i : ℚ)) = 0 ↔
      ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N hD_fund f) 1 = 0 := by
  have h := amplitude_rule_of_gross_formula hD_fund hf hq hGF
  tauto

/-- **Corollary when `L(f, 1) ≠ 0`**: `L(f ⊗ χ_D, 1) ≠ 0 ↔ Σ_i ψ_i e_i ≠ 0`. -/
theorem twist_L_ne_zero_iff_of_gross_formula {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} (hf : f ≠ 0)
    (hLf : ModularForm.L two_pos f 1 ≠ 0)
    {ψ : ι → ℤ} {e : ι → ℕ} {q : ℚ} (hq : q ≠ 0)
    (hGF : (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD N hD_fund f) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((∑ i, (ψ i : ℚ) * (e i : ℚ)) ^ 2 / q : ℚ) : ℂ)) :
    ModularForm.L two_pos (twistChiD N hD_fund f) 1 ≠ 0 ↔
      (∑ i, (ψ i : ℚ) * (e i : ℚ)) ≠ 0 := by
  rw [amplitude_rule_of_gross_formula hD_fund hf hq hGF]
  exact ⟨fun h ↦ mul_ne_zero hLf h, fun h ↦ right_ne_zero_of_mul h⟩

end FromGrossFormula

/-! ## Section 2: Unconditional Gross formula and amplitude rule on any `ClassList` -/

section UniformClassList

/-- **Unconditional Gross formula on any `ClassList`**: discharges `GrossPrime.GrossProp64`
uniformly for every negative fundamental discriminant `D < 0` with `χ_D(p) = -1`. -/
theorem gross_formula_of_classList {p h r : ℕ} [NeZero h] [NeZero p]
    (C : ClassList p q₁ q₃ h) {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 p).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq p (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (Θ : ThetaBrandtData p (Fin h))
    (hL : ∀ i j, Θ.L i j = (C.glue i j).L) (hw : ∀ i, Θ.w i = C.w i)
    (ψ : Fin h → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓp : ∀ k, (ℓ k).Coprime p)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin h) (Fin h) ℤ} {d : ℤ} {a₀ : Fin h} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD p hD_fund f) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((∑ i, (ψ i : ℚ) * ((ternSet (C.glue i i).S₁ (-D)).ncard : ℚ)) ^ 2 /
          wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ)) : ℚ) : ℂ) := by
  have hP : GrossProp64 p Θ.L hD_fund
      (grossPoint Θ.w (fun i ↦ (ternSet (C.glue i i).S₁ (-D)).ncard)) :=
    grossProp64_of_classList_eq C hL hw (fun _ ↦ rfl) hD_neg hD_fund hχp
  exact gross_formula (hp_prime C) hD_neg hD_fund hχp f hhecke hreal Θ ψ hE hℓ hℓp hT ha
    hd hψ₀ hcert (fun i ↦ (ternSet (C.glue i i).S₁ (-D)).ncard) hP

/-- **Unconditional Gross formula in terms of `OptEmb` counts**. -/
theorem gross_formula_of_classList_optEmb {p h r : ℕ} [NeZero h] [NeZero p]
    (C : ClassList p q₁ q₃ h) {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 p).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq p (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (Θ : ThetaBrandtData p (Fin h))
    (hL : ∀ i j, Θ.L i j = (C.glue i j).L) (hw : ∀ i, Θ.w i = C.w i)
    (ψ : Fin h → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓp : ∀ k, (ℓ k).Coprime p)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin h) (Fin h) ℤ} {d : ℤ} {a₀ : Fin h} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD p hD_fund f) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((∑ i, (ψ i : ℚ) * (Nat.card (OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one) : ℚ)) ^ 2 /
          wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ)) : ℚ) : ℂ) := by
  have hGF := gross_formula_of_classList C hD_neg hD_fund hχp f hhecke hreal Θ hL hw ψ hE
    hℓ hℓp hT ha hd hψ₀ hcert
  have he : ∀ i : Fin h, (ternSet (C.glue i i).S₁ (-D)).ncard =
      Nat.card (OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one) :=
    fun i ↦ (classList_natCard_optEmb_eq_ncard_ternSet C i hD_neg hD_fund).symm
  simpa only [he] using hGF

/-- **The amplitude rule for every inert fundamental discriminant `D < 0`** on any `ClassList`:
`Σ_i ψ_i e_i(D) ≠ 0 ↔ L(f, 1) · L(f ⊗ χ_D, 1) ≠ 0`. -/
theorem amplitude_rule_of_classList {p h r : ℕ} [NeZero h] [NeZero p]
    (C : ClassList p q₁ q₃ h) {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 p).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq p (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (Θ : ThetaBrandtData p (Fin h))
    (hL : ∀ i j, Θ.L i j = (C.glue i j).L) (hw : ∀ i, Θ.w i = C.w i)
    (ψ : Fin h → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓp : ∀ k, (ℓ k).Coprime p)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin h) (Fin h) ℤ} {d : ℤ} {a₀ : Fin h} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀) :
    (∑ i, (ψ i : ℚ) * ((ternSet (C.glue i i).S₁ (-D)).ncard : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD p hD_fund f) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq hhecke)
    (wpair_self_ne_zero Θ.w_pos (i₀ := a₀) (by exact_mod_cast hψ₀))
    (gross_formula_of_classList C hD_neg hD_fund hχp f hhecke hreal Θ hL hw ψ hE
      hℓ hℓp hT ha hd hψ₀ hcert)

/-- **Vanishing form of the amplitude rule for every inert fundamental `D < 0`**. -/
theorem amplitude_rule_eq_zero_of_classList {p h r : ℕ} [NeZero h] [NeZero p]
    (C : ClassList p q₁ q₃ h) {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 p).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq p (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (Θ : ThetaBrandtData p (Fin h))
    (hL : ∀ i j, Θ.L i j = (C.glue i j).L) (hw : ∀ i, Θ.w i = C.w i)
    (ψ : Fin h → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓp : ∀ k, (ℓ k).Coprime p)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin h) (Fin h) ℤ} {d : ℤ} {a₀ : Fin h} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀) :
    (∑ i, (ψ i : ℚ) * ((ternSet (C.glue i i).S₁ (-D)).ncard : ℚ)) = 0 ↔
      ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD p hD_fund f) 1 = 0 :=
  amplitude_rule_eq_zero_of_gross_formula hD_fund (ne_zero_of_heckeSeq hhecke)
    (wpair_self_ne_zero Θ.w_pos (i₀ := a₀) (by exact_mod_cast hψ₀))
    (gross_formula_of_classList C hD_neg hD_fund hχp f hhecke hreal Θ hL hw ψ hE
      hℓ hℓp hT ha hd hψ₀ hcert)

/-- **Twist nonvanishing corollary for every inert fundamental `D < 0`**:
when `L(f, 1) ≠ 0`, `L(f ⊗ χ_D, 1) ≠ 0 ↔ Σ_i ψ_i e_i(D) ≠ 0`. -/
theorem twist_L_ne_zero_iff_of_classList {p h r : ℕ} [NeZero h] [NeZero p]
    (C : ClassList p q₁ q₃ h) {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 p).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq p (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (hLf : ModularForm.L two_pos f 1 ≠ 0)
    (Θ : ThetaBrandtData p (Fin h))
    (hL : ∀ i j, Θ.L i j = (C.glue i j).L) (hw : ∀ i, Θ.w i = C.w i)
    (ψ : Fin h → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓp : ∀ k, (ℓ k).Coprime p)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin h) (Fin h) ℤ} {d : ℤ} {a₀ : Fin h} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀) :
    ModularForm.L two_pos (twistChiD p hD_fund f) 1 ≠ 0 ↔
      (∑ i, (ψ i : ℚ) * ((ternSet (C.glue i i).S₁ (-D)).ncard : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq hhecke) hLf
    (wpair_self_ne_zero Θ.w_pos (i₀ := a₀) (by exact_mod_cast hψ₀))
    (gross_formula_of_classList C hD_neg hD_fund hχp f hhecke hreal Θ hL hw ψ hE
      hℓ hℓp hT ha hd hψ₀ hcert)

/-- **The amplitude rule in terms of `OptEmb` counts**. -/
theorem amplitude_rule_of_classList_optEmb {p h r : ℕ} [NeZero h] [NeZero p]
    (C : ClassList p q₁ q₃ h) {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 p).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq p (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (Θ : ThetaBrandtData p (Fin h))
    (hL : ∀ i j, Θ.L i j = (C.glue i j).L) (hw : ∀ i, Θ.w i = C.w i)
    (ψ : Fin h → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓp : ∀ k, (ℓ k).Coprime p)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin h) (Fin h) ℤ} {d : ℤ} {a₀ : Fin h} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀) :
    (∑ i, (ψ i : ℚ) * (Nat.card (OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one) : ℚ)) ≠ 0 ↔
      ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD p hD_fund f) 1 ≠ 0 :=
  amplitude_rule_of_gross_formula hD_fund (ne_zero_of_heckeSeq hhecke)
    (wpair_self_ne_zero Θ.w_pos (i₀ := a₀) (by exact_mod_cast hψ₀))
    (gross_formula_of_classList_optEmb C hD_neg hD_fund hχp f hhecke hreal Θ hL hw ψ hE
      hℓ hℓp hT ha hd hψ₀ hcert)

/-- **Twist nonvanishing corollary in terms of `OptEmb` counts**. -/
theorem twist_L_ne_zero_iff_of_classList_optEmb {p h r : ℕ} [NeZero h] [NeZero p]
    (C : ClassList p q₁ q₃ h) {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 p).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq p (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (hLf : ModularForm.L two_pos f 1 ≠ 0)
    (Θ : ThetaBrandtData p (Fin h))
    (hL : ∀ i j, Θ.L i j = (C.glue i j).L) (hw : ∀ i, Θ.w i = C.w i)
    (ψ : Fin h → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓp : ∀ k, (ℓ k).Coprime p)
    (hT : ∀ k, HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin h) (Fin h) ℤ} {d : ℤ} {a₀ : Fin h} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀) :
    ModularForm.L two_pos (twistChiD p hD_fund f) 1 ≠ 0 ↔
      (∑ i, (ψ i : ℚ) * (Nat.card (OptEmb (C.O i) D hD_fund.emod_four_eq_zero_or_one) : ℚ)) ≠ 0 :=
  twist_L_ne_zero_iff_of_gross_formula hD_fund (ne_zero_of_heckeSeq hhecke) hLf
    (wpair_self_ne_zero Θ.w_pos (i₀ := a₀) (by exact_mod_cast hψ₀))
    (gross_formula_of_classList_optEmb C hD_neg hD_fund hχp f hhecke hreal Θ hL hw ψ hE
      hℓ hℓp hT ha hd hψ₀ hcert)

end UniformClassList

end TauTrack.Corners.Embeddings
