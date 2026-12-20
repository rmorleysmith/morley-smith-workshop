module

public import TauTrack.GrossZagier.GrossTraceAllD
public import TauTrack.GrossZagier.GrossHeightPrime
public import TauTrack.GrossZagier.GrossHeight37
public import TauTrack.GrossZagier.GrossProjections
public import TauTrack.GrossZagier.RankinSelbergOne
public import TauTrack.GrossZagier.GrossPoints11
public import TauTrack.GrossZagier.GrossPoints37
public import TauTrack.GrossZagier.Brandt11
public import TauTrack.GrossZagier.Brandt37
public import TauTrack.GrossZagier.TunnellWaldspurger

/-!
# Gross's Definite Central L-Value Formulas at Levels 11 (`11a1`) and 37 (`37b1`)

This file closes Gross (1987) unconditionally for both prime levels `N = 11` (`11a1`,
`f₁₁ = η(z)²η(11z)²`) and `N = 37` (`37b1`, `f₃₇b = cusp37b`):

## Level 11 (`11a1`)
For every negative fundamental discriminant `D < 0` with `χ_D(11) = -1`:
* **`traceMF_thetaKProd_eq_grossTheta11`**:
  `tr_{11|D| → 11}(Θ_K · V₁₁ Θ_K) = grossTheta11 (e₁(D)/4) (e₂(D)/6)`.
* **`gross_definite_formula_11`**:
  `√|D| · L(f₁₁, 1) · L(f₁₁ ⊗ χ_D, 1) = (2π² / 5) · ⟨f₁₁, f₁₁⟩ · (grossM11 D)²`.
* **`L_eta11_one_ne_zero`**: unconditional `L(f₁₁, 1) ≠ 0` (via `D = -3`, `grossM11 (-3) = -2`).
* **`L_twist_eta11_one_eq_zero_iff`**: `L(f₁₁ ⊗ χ_D, 1) = 0 ↔ grossM11 D = 0`.
* **`L_twist_eta11_ratio_eq`**: normalized rational ratio at basepoint `D = -3`.

## Level 37 (`37b1`)
For every negative fundamental discriminant `D < 0` with `χ_D(37) = -1`:
* **`traceMF_thetaKProd_eq_grossTheta37`**:
  `tr_{37|D| → 37}(Θ_K · V₃₇ Θ_K) = grossTheta (e_A(D)/2) (e_C(D)/2) (e_C(D)/2)`.
* **`gross_definite_formula_37b`**:
  `√|D| · L(f₃₇b, 1) · L(f₃₇b ⊗ χ_D, 1) = (4π² / 3) · ⟨f₃₇b, f₃₇b⟩ · (grossM D)²`.
* **`L_cusp37b_one_ne_zero`**: unconditional `L(f₃₇b, 1) ≠ 0` (via `D = -8`, `grossM (-8) = 2`).
* **`L_twist_cusp37b_one_eq_zero_iff`**: `L(f₃₇b ⊗ χ_D, 1) = 0 ↔ grossM D = 0`.
* **`L_twist_cusp37b_ratio_eq`**: normalized rational ratio at basepoint `D = -8`.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries
open scoped MatrixGroups BigOperators

namespace TauTrack.GrossZagier.GrossDefiniteFormula

open TauTrack.GrossZagier
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.GrossZagier.GrossProjections
open TauTrack.GrossZagier.GrossHeightPrime
open TauTrack.GrossZagier.GrossHeight37
open TauTrack.GrossZagier.TunnellWaldspurger (modularForm_eq_of_qExpansion_coeff)
open TauTrack.S75.TwistFricke (chiD)

/-! ## Section 1: Shared character-coprimality helper -/

/-- If `χ_D(N) = -1`, then `gcd(N, |D|) = 1`. -/
theorem coprime_of_chiD_eq_neg_one {N : ℕ} {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    (hχN : chiD hD_fund (N : ZMod D.natAbs) = -1) :
    Nat.Coprime N D.natAbs := by
  rw [← ZMod.isUnit_iff_coprime]
  by_contra hnu
  have h0 := MulChar.map_nonunit (chiD hD_fund) hnu
  rw [hχN] at h0
  norm_num at h0

/-! ## Section 2: Gross's definite formula at Level 11 (`11a1`) -/

/-- **Trace-height identity at level 11**: for every negative fundamental discriminant `D < 0`
with `χ_D(11) = -1`,
`tr_{11|D| → 11}(Θ_K · V₁₁ Θ_K) = grossTheta11 (e₁(D)/4) (e₂(D)/6)` in `M₂(Γ₀(11))`. -/
theorem traceMF_thetaKProd_eq_grossTheta11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    traceMF 11 (11 * D.natAbs) (dvd_mul_right 11 D.natAbs) (thetaKProd 11 hD_fund) =
      grossTheta11 ((emb1 D : ℚ) / 4) ((emb2 D : ℚ) / 6) := by
  apply modularForm_eq_of_qExpansion_coeff
  intro m
  have hcop := coprime_of_chiD_eq_neg_one hD_fund hχ11
  rw [qExpansion_traceMF_thetaKProd_coeff 11 hD_neg hD_fund hcop hχ11 m]
  exact (coeff11_grossTheta11_eq_grossTraceRHS hD_neg hD_fund hχ11 m).symm

/-- **Gross's definite central `L`-value formula at level 11 (`11a1`)**:
for every negative fundamental discriminant `D < 0` with `χ_D(11) = -1`,
`√|D| · L(f₁₁, 1) · L(f₁₁ ⊗ χ_D, 1) = (2π² / 5) · ⟨f₁₁, f₁₁⟩ · (grossM11 D)²`. -/
theorem gross_definite_formula_11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      (2 * (Real.pi : ℂ) ^ 2 / 5) *
        peterssonInnerCosetsMF TauTrack.eta11Form (CuspForm.toModularFormₗ TauTrack.eta11Form) *
        (grossM11 D : ℂ) ^ 2 := by
  have hcop := coprime_of_chiD_eq_neg_one hD_fund hχ11
  have hRS := petersson_trace_eq_central_L_product hD_neg hD_fund TauTrack.eta11Form
    isWeightTwoHeckeSeq_eta11Form qExpansion_eta11Form_conj
  have htr11 := traceMF_thetaKE1Prod_eq_prime (by decide : Nat.Prime 11) hD_fund hcop
  have hpet_tr : peterssonInnerCosetsMF TauTrack.eta11Form
        (traceMF 11 (11 * D.natAbs) (dvd_mul_right 11 D.natAbs) (thetaKE1Prod 11 hD_fund)) =
      (11 : ℂ) * peterssonInnerCosetsMF TauTrack.eta11Form
        (traceMF 11 (11 * D.natAbs) (dvd_mul_right 11 D.natAbs) (thetaKProd 11 hD_fund)) := by
    rw [htr11, peterssonInnerCosetsMF_smul_right]
    norm_num
  have hpet_ht : peterssonInnerCosetsMF TauTrack.eta11Form
        (traceMF 11 (11 * D.natAbs) (dvd_mul_right 11 D.natAbs) (thetaKProd 11 hD_fund)) =
      ((grossM11 D : ℂ) ^ 2 / 20) *
        peterssonInnerCosetsMF TauTrack.eta11Form (CuspForm.toModularFormₗ TauTrack.eta11Form) := by
    rw [traceMF_thetaKProd_eq_grossTheta11 hD_neg hD_fund hχ11]
    have hgt := grossTheta11_grossPoint 1 D
    simp only [mul_one, one_pow, one_mul] at hgt
    rw [hgt, form11_eq, peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_smul_right,
      peterssonInnerCosetsMF_smul_right, peterssonInnerCosetsMF_eta11_eis11, mul_zero, zero_add]
    push_cast
    ring
  have hcomb : ((11 : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) * (Real.sqrt (D.natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos TauTrack.eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      (11 : ℂ) * (((grossM11 D : ℂ) ^ 2 / 20) *
        peterssonInnerCosetsMF TauTrack.eta11Form (CuspForm.toModularFormₗ TauTrack.eta11Form)) :=
    hRS.symm.trans (hpet_tr.trans (congrArg ((11 : ℂ) * ·) hpet_ht))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (((8 * (Real.pi : ℂ) ^ 2) / 11) * ·) hcomb
  have hL : ((8 * (Real.pi : ℂ) ^ 2) / 11) *
        (((11 : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) * (Real.sqrt (D.natAbs : ℝ) : ℂ) *
          ModularForm.L two_pos TauTrack.eta11Form 1 *
          ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1) =
      (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 := by
    field_simp [hpi]
  have hR : ((8 * (Real.pi : ℂ) ^ 2) / 11) *
        ((11 : ℂ) * (((grossM11 D : ℂ) ^ 2 / 20) *
          peterssonInnerCosetsMF TauTrack.eta11Form
            (CuspForm.toModularFormₗ TauTrack.eta11Form))) =
      (2 * (Real.pi : ℂ) ^ 2 / 5) *
        peterssonInnerCosetsMF TauTrack.eta11Form (CuspForm.toModularFormₗ TauTrack.eta11Form) *
        (grossM11 D : ℂ) ^ 2 := by
    ring
  rw [hL, hR] at hmul
  exact hmul

/-- `-3` is a negative fundamental discriminant. -/
theorem isFundamentalDiscr_neg_three : Int.IsFundamentalDiscr (-(3 : ℤ)) :=
  GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 Nat.prime_three.squarefree
    (by decide)

/-- `χ_{-3}(11) = -1`. -/
theorem chiD_11_neg_three
    (hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := isFundamentalDiscr_neg_three) :
    chiD hD3 (11 : ZMod (-(3 : ℤ)).natAbs) = -1 := by
  have h11_2 : (11 : ZMod (-(3 : ℤ)).natAbs) = (2 : ZMod (-(3 : ℤ)).natAbs) := by decide
  rw [h11_2, chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_two hD3,
    ZMod.χ₈_int_eq_if_mod_eight]
  norm_num

/-- At the basepoint `D = -3`, `grossM11 (-3) = -2`. -/
theorem grossM11_neg_three : grossM11 (-3) = -2 := by
  change grossM11 (-((3 : ℕ) : ℤ)) = -2
  rw [grossM11, emb1_eq (by decide) (by decide), emb2_eq (by decide) (by decide)]
  decide

/-- `TauTrack.eta11Form` is nonzero (`q¹`-coefficient is `1`). -/
theorem eta11Form_ne_zero : TauTrack.eta11Form ≠ 0 := by
  intro h0
  have h1 := isWeightTwoHeckeSeq_eta11Form.one
  have hz : (qExpansion 1 TauTrack.eta11Form).coeff 1 = 0 := by
    have hana := _root_.ModularFormClass.analyticAt_cuspFunction_zero TauTrack.eta11Form one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 11)
    have h0sum : ∀ z : ℍ, HasSum (fun k : ℕ ↦ (0 : ℂ) *
        Function.Periodic.qParam 1 (z : ℂ) ^ k) (TauTrack.eta11Form z) := fun z ↦ by
      simp [h0, hasSum_zero]
    exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hana h0sum 1).symm
  rw [hz] at h1
  exact zero_ne_one h1

/-- **Unconditional non-vanishing of `L(f₁₁, 1)`**: `L(f₁₁, 1) ≠ 0`, deduced directly from
Gross's definite formula at `D = -3` (`grossM11 (-3) = -2 ≠ 0`). -/
theorem L_eta11_one_ne_zero : ModularForm.L two_pos TauTrack.eta11Form 1 ≠ 0 := by
  have hG := gross_definite_formula_11 (by decide : (-(3 : ℤ)) < 0) isFundamentalDiscr_neg_three
    (chiD_11_neg_three isFundamentalDiscr_neg_three)
  intro hL0
  rw [hL0, mul_zero, zero_mul] at hG
  have hpi : (2 * (Real.pi : ℂ) ^ 2 / 5) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (by norm_num)
  have hpet : peterssonInnerCosetsMF TauTrack.eta11Form
      (CuspForm.toModularFormₗ TauTrack.eta11Form) ≠ 0 :=
    (peterssonInnerCosetsMF_self_pos eta11Form_ne_zero).1
  have hm3 : (grossM11 (-(3 : ℤ)) : ℂ) ^ 2 ≠ 0 := by
    rw [grossM11_neg_three]
    norm_num
  exact mul_ne_zero (mul_ne_zero hpi hpet) hm3 hG.symm

/-- **Exact Gross vanishing equivalence at level 11**:
for every negative fundamental discriminant `D < 0` with `χ_D(11) = -1`,
`L(f₁₁ ⊗ χ_D, 1) = 0 ↔ grossM11 D = 0`. -/
theorem L_twist_eta11_one_eq_zero_iff {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 = 0 ↔
      grossM11 D = 0 := by
  have hG := gross_definite_formula_11 hD_neg hD_fund hχ11
  have hsqrt : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos D.natAbs)))
  have hpi : (2 * (Real.pi : ℂ) ^ 2 / 5) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (by norm_num)
  have hpet : peterssonInnerCosetsMF TauTrack.eta11Form
      (CuspForm.toModularFormₗ TauTrack.eta11Form) ≠ 0 :=
    (peterssonInnerCosetsMF_self_pos eta11Form_ne_zero).1
  constructor
  · intro hL0
    rw [hL0, mul_zero] at hG
    have hsq0 : (grossM11 D : ℂ) ^ 2 = 0 :=
      (mul_eq_zero.mp hG.symm).resolve_left (mul_ne_zero hpi hpet)
    exact_mod_cast sq_eq_zero_iff.mp hsq0
  · intro hm0
    rw [hm0, Int.cast_zero, zero_pow two_ne_zero, mul_zero] at hG
    exact (mul_eq_zero.mp hG).resolve_left (mul_ne_zero hsqrt L_eta11_one_ne_zero)

/-- **Normalized rational ratio at level 11 (basepoint `D = -3`)**:
`√|D| · L(f₁₁ ⊗ χ_D, 1) / (√3 · L(f₁₁ ⊗ χ_{-3}, 1)) = (grossM11 D)² / 4`. -/
theorem L_twist_eta11_ratio_eq {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    (hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := isFundamentalDiscr_neg_three) :
    ((Real.sqrt (D.natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1) /
      ((Real.sqrt (3 : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 11 hD3 TauTrack.eta11Form) 1) =
      (grossM11 D : ℂ) ^ 2 / 4 := by
  have hGD := gross_definite_formula_11 hD_neg hD_fund hχ11
  have hG3 := gross_definite_formula_11 (by decide : (-(3 : ℤ)) < 0) hD3 (chiD_11_neg_three hD3)
  rw [show ((-(3 : ℤ)).natAbs : ℝ) = 3 by norm_num, grossM11_neg_three] at hG3
  have hL3_ne : ModularForm.L two_pos (twistChiD 11 hD3 TauTrack.eta11Form) 1 ≠ 0 := by
    rw [ne_eq, L_twist_eta11_one_eq_zero_iff (by decide : (-(3 : ℤ)) < 0) hD3
      (chiD_11_neg_three hD3), grossM11_neg_three]
    norm_num
  have hsqrt3 : (Real.sqrt (3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hden : (Real.sqrt (3 : ℝ) : ℂ) *
      ModularForm.L two_pos (twistChiD 11 hD3 TauTrack.eta11Form) 1 ≠ 0 :=
    mul_ne_zero hsqrt3 hL3_ne
  rw [div_eq_div_iff hden (by norm_num : (4 : ℂ) ≠ 0)]
  apply mul_left_cancel₀ L_eta11_one_ne_zero
  have h1 : ModularForm.L two_pos TauTrack.eta11Form 1 *
        ((Real.sqrt (D.natAbs : ℝ) : ℂ) *
          ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 * 4) =
      4 * ((Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1) := by ring
  have h2 : ModularForm.L two_pos TauTrack.eta11Form 1 *
        ((grossM11 D : ℂ) ^ 2 *
          ((Real.sqrt (3 : ℝ) : ℂ) *
            ModularForm.L two_pos (twistChiD 11 hD3 TauTrack.eta11Form) 1)) =
      (grossM11 D : ℂ) ^ 2 *
        ((Real.sqrt (3 : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.eta11Form 1 *
          ModularForm.L two_pos (twistChiD 11 hD3 TauTrack.eta11Form) 1) := by ring
  rw [h1, h2, hGD, hG3]
  norm_num
  ring

/-! ## Section 3: Gross's definite formula at Level 37 (`37b1`) -/

private lemma form37b_eq_cusp37b :
    TauTrack.S52.form37b = CuspForm.toModularFormₗ TauTrack.S52.cusp37b := by
  ext z
  rfl

/-- **Trace-height identity at level 37**: for every negative fundamental discriminant `D < 0`
with `χ_D(37) = -1`,
`tr_{37|D| → 37}(Θ_K · V₃₇ Θ_K) = grossTheta (e_A(D)/2) (e_C(D)/2) (e_C(D)/2)` in `M₂(Γ₀(37))`. -/
theorem traceMF_thetaKProd_eq_grossTheta37 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    traceMF 37 (37 * D.natAbs) (dvd_mul_right 37 D.natAbs) (thetaKProd 37 hD_fund) =
      grossTheta ((embA D : ℚ) / 2) ((embC D : ℚ) / 2) ((embC D : ℚ) / 2) := by
  apply modularForm_eq_of_qExpansion_coeff
  intro m
  have hcop := coprime_of_chiD_eq_neg_one hD_fund hχ37
  rw [qExpansion_traceMF_thetaKProd_coeff 37 hD_neg hD_fund hcop hχ37 m]
  exact (coeff37_grossTheta_eq_grossTraceRHS hD_neg hD_fund hχ37 m).symm

/-- **Gross's definite central `L`-value formula at level 37 (`37b1`)**:
for every negative fundamental discriminant `D < 0` with `χ_D(37) = -1`,
`√|D| · L(f₃₇b, 1) · L(f₃₇b ⊗ χ_D, 1) = (4π² / 3) · ⟨f₃₇b, f₃₇b⟩ · (grossM D)²`. -/
theorem gross_definite_formula_37b {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
        ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 =
      (4 * (Real.pi : ℂ) ^ 2 / 3) *
        peterssonInnerCosetsMF TauTrack.S52.cusp37b
          (CuspForm.toModularFormₗ TauTrack.S52.cusp37b) *
        (grossM D : ℂ) ^ 2 := by
  have hcop := coprime_of_chiD_eq_neg_one hD_fund hχ37
  have hRS := petersson_trace_eq_central_L_product hD_neg hD_fund TauTrack.S52.cusp37b
    isWeightTwoHeckeSeq_cusp37b qExpansion_cusp37b_conj
  have htr37 := traceMF_thetaKE1Prod_eq_prime (by decide : Nat.Prime 37) hD_fund hcop
  have hpet_tr : peterssonInnerCosetsMF TauTrack.S52.cusp37b
        (traceMF 37 (37 * D.natAbs) (dvd_mul_right 37 D.natAbs) (thetaKE1Prod 37 hD_fund)) =
      (37 : ℂ) * peterssonInnerCosetsMF TauTrack.S52.cusp37b
        (traceMF 37 (37 * D.natAbs) (dvd_mul_right 37 D.natAbs) (thetaKProd 37 hD_fund)) := by
    rw [htr37, peterssonInnerCosetsMF_smul_right]
    norm_num
  have hpet_ht : peterssonInnerCosetsMF TauTrack.S52.cusp37b
        (traceMF 37 (37 * D.natAbs) (dvd_mul_right 37 D.natAbs) (thetaKProd 37 hD_fund)) =
      ((grossM D : ℂ) ^ 2 / 6) *
        peterssonInnerCosetsMF TauTrack.S52.cusp37b
          (CuspForm.toModularFormₗ TauTrack.S52.cusp37b) := by
    rw [traceMF_thetaKProd_eq_grossTheta37 hD_neg hD_fund hχ37, grossTheta_grossPoint D,
      form37b_eq_cusp37b, peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_smul_right,
      peterssonInnerCosetsMF_smul_right, peterssonInnerCosetsMF_cusp37b_eis37, mul_zero, zero_add]
    push_cast
    ring
  have hcomb : ((37 : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) * (Real.sqrt (D.natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
        ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 =
      (37 : ℂ) * (((grossM D : ℂ) ^ 2 / 6) *
        peterssonInnerCosetsMF TauTrack.S52.cusp37b
          (CuspForm.toModularFormₗ TauTrack.S52.cusp37b)) :=
    hRS.symm.trans (hpet_tr.trans (congrArg ((37 : ℂ) * ·) hpet_ht))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hmul := congrArg (((8 * (Real.pi : ℂ) ^ 2) / 37) * ·) hcomb
  have hL : ((8 * (Real.pi : ℂ) ^ 2) / 37) *
        (((37 : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) * (Real.sqrt (D.natAbs : ℝ) : ℂ) *
          ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
          ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1) =
      (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
        ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 := by
    field_simp [hpi]
  have hR : ((8 * (Real.pi : ℂ) ^ 2) / 37) *
        ((37 : ℂ) * (((grossM D : ℂ) ^ 2 / 6) *
          peterssonInnerCosetsMF TauTrack.S52.cusp37b
            (CuspForm.toModularFormₗ TauTrack.S52.cusp37b))) =
      (4 * (Real.pi : ℂ) ^ 2 / 3) *
        peterssonInnerCosetsMF TauTrack.S52.cusp37b
          (CuspForm.toModularFormₗ TauTrack.S52.cusp37b) *
        (grossM D : ℂ) ^ 2 := by
    ring
  rw [hL, hR] at hmul
  exact hmul

instance : NeZero (-(8 : ℤ)).natAbs := ⟨by decide⟩

/-- `-8` is a negative fundamental discriminant. -/
theorem isFundamentalDiscr_neg_eight : Int.IsFundamentalDiscr (-(8 : ℤ)) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inr ⟨by decide, ?_, by decide⟩)
  rw [show (-8 : ℤ) / 4 = -(2 : ℕ) by decide]
  exact (Int.squarefree_natCast.mpr Nat.prime_two.squarefree).neg

/-- `χ_{-8}(37) = -1`. -/
theorem chiD_37_neg_eight
    (hD8 : Int.IsFundamentalDiscr (-(8 : ℤ)) := isFundamentalDiscr_neg_eight) :
    chiD hD8 (37 : ZMod (-(8 : ℤ)).natAbs) = -1 := by
  have h37_5 : (37 : ZMod (-(8 : ℤ)).natAbs) = (((5 : ℕ) : ℤ) : ZMod (-(8 : ℤ)).natAbs) := by
    decide
  rw [h37_5, chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym hD8
      (by decide : Odd 5)]
  have hj : jacobiSym (-(8 : ℤ)) 5 = -1 := by
    rw [jacobiSym.mod_left, show (-(8 : ℤ)) % (5 : ℕ) = 2 by decide,
      jacobiSym.at_two (by decide : Odd 5), ZMod.χ₈_nat_eq_if_mod_eight]
    decide
  rw [hj]
  norm_num

/-- At the basepoint `D = -8`, `grossM (-8) = 2`. -/
theorem grossM_neg_eight : grossM (-8) = 2 := by
  change grossM (-((8 : ℕ) : ℤ)) = 2
  rw [grossM, embA_eq (by decide) (by decide), embC_eq (by decide) (by decide)]
  decide

/-- `TauTrack.S52.cusp37b` is nonzero (`q¹`-coefficient is `1`). -/
theorem cusp37b_ne_zero : TauTrack.S52.cusp37b ≠ 0 := by
  intro h0
  have h1 := isWeightTwoHeckeSeq_cusp37b.one
  have hz : (qExpansion 1 TauTrack.S52.cusp37b).coeff 1 = 0 := by
    have hana := _root_.ModularFormClass.analyticAt_cuspFunction_zero TauTrack.S52.cusp37b one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 37)
    have h0sum : ∀ z : ℍ, HasSum (fun k : ℕ ↦ (0 : ℂ) *
        Function.Periodic.qParam 1 (z : ℂ) ^ k) (TauTrack.S52.cusp37b z) := fun z ↦ by
      simp [h0, hasSum_zero]
    exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hana h0sum 1).symm
  rw [hz] at h1
  exact zero_ne_one h1

/-- **Unconditional non-vanishing of `L(f₃₇b, 1)`**: `L(f₃₇b, 1) ≠ 0`, deduced directly from
Gross's definite formula at `D = -8` (`grossM (-8) = 2 ≠ 0`). -/
theorem L_cusp37b_one_ne_zero : ModularForm.L two_pos TauTrack.S52.cusp37b 1 ≠ 0 := by
  have hG := gross_definite_formula_37b (by decide : (-(8 : ℤ)) < 0) isFundamentalDiscr_neg_eight
    (chiD_37_neg_eight isFundamentalDiscr_neg_eight)
  intro hL0
  rw [hL0, mul_zero, zero_mul] at hG
  have hpi : (4 * (Real.pi : ℂ) ^ 2 / 3) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (by norm_num)
  have hpet : peterssonInnerCosetsMF TauTrack.S52.cusp37b
      (CuspForm.toModularFormₗ TauTrack.S52.cusp37b) ≠ 0 :=
    (peterssonInnerCosetsMF_self_pos cusp37b_ne_zero).1
  have hm8 : (grossM (-(8 : ℤ)) : ℂ) ^ 2 ≠ 0 := by
    rw [grossM_neg_eight]
    norm_num
  exact mul_ne_zero (mul_ne_zero hpi hpet) hm8 hG.symm

/-- **Exact Gross vanishing equivalence at level 37 (`37b1`)**:
for every negative fundamental discriminant `D < 0` with `χ_D(37) = -1`,
`L(f₃₇b ⊗ χ_D, 1) = 0 ↔ grossM D = 0`. -/
theorem L_twist_cusp37b_one_eq_zero_iff {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 = 0 ↔
      grossM D = 0 := by
  have hG := gross_definite_formula_37b hD_neg hD_fund hχ37
  have hsqrt : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos D.natAbs)))
  have hpi : (4 * (Real.pi : ℂ) ^ 2 / 3) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (by norm_num)
  have hpet : peterssonInnerCosetsMF TauTrack.S52.cusp37b
      (CuspForm.toModularFormₗ TauTrack.S52.cusp37b) ≠ 0 :=
    (peterssonInnerCosetsMF_self_pos cusp37b_ne_zero).1
  constructor
  · intro hL0
    rw [hL0, mul_zero] at hG
    have hsq0 : (grossM D : ℂ) ^ 2 = 0 :=
      (mul_eq_zero.mp hG.symm).resolve_left (mul_ne_zero hpi hpet)
    exact_mod_cast sq_eq_zero_iff.mp hsq0
  · intro hm0
    rw [hm0, Int.cast_zero, zero_pow two_ne_zero, mul_zero] at hG
    exact (mul_eq_zero.mp hG).resolve_left (mul_ne_zero hsqrt L_cusp37b_one_ne_zero)

/-- **Normalized rational ratio at level 37 (basepoint `D = -8`)**:
`√|D| · L(f₃₇b ⊗ χ_D, 1) / (√8 · L(f₃₇b ⊗ χ_{-8}, 1)) = (grossM D)² / 4`. -/
theorem L_twist_cusp37b_ratio_eq {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1)
    (hD8 : Int.IsFundamentalDiscr (-(8 : ℤ)) := isFundamentalDiscr_neg_eight) :
    ((Real.sqrt (D.natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1) /
      ((Real.sqrt (8 : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 37 hD8 TauTrack.S52.cusp37b) 1) =
      (grossM D : ℂ) ^ 2 / 4 := by
  have hGD := gross_definite_formula_37b hD_neg hD_fund hχ37
  have hG8 := gross_definite_formula_37b (by decide : (-(8 : ℤ)) < 0) hD8 (chiD_37_neg_eight hD8)
  rw [show ((-(8 : ℤ)).natAbs : ℝ) = 8 by norm_num, grossM_neg_eight] at hG8
  have hL8_ne : ModularForm.L two_pos (twistChiD 37 hD8 TauTrack.S52.cusp37b) 1 ≠ 0 := by
    rw [ne_eq, L_twist_cusp37b_one_eq_zero_iff (by decide : (-(8 : ℤ)) < 0) hD8
      (chiD_37_neg_eight hD8), grossM_neg_eight]
    norm_num
  have hsqrt8 : (Real.sqrt (8 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hden : (Real.sqrt (8 : ℝ) : ℂ) *
      ModularForm.L two_pos (twistChiD 37 hD8 TauTrack.S52.cusp37b) 1 ≠ 0 :=
    mul_ne_zero hsqrt8 hL8_ne
  rw [div_eq_div_iff hden (by norm_num : (4 : ℂ) ≠ 0)]
  apply mul_left_cancel₀ L_cusp37b_one_ne_zero
  have h1 : ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
        ((Real.sqrt (D.natAbs : ℝ) : ℂ) *
          ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 * 4) =
      4 * ((Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
        ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1) := by ring
  have h2 : ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
        ((grossM D : ℂ) ^ 2 *
          ((Real.sqrt (8 : ℝ) : ℂ) *
            ModularForm.L two_pos (twistChiD 37 hD8 TauTrack.S52.cusp37b) 1)) =
      (grossM D : ℂ) ^ 2 *
        ((Real.sqrt (8 : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
          ModularForm.L two_pos (twistChiD 37 hD8 TauTrack.S52.cusp37b) 1) := by ring
  rw [h1, h2, hGD, hG8]
  norm_num
  ring

end TauTrack.GrossZagier.GrossDefiniteFormula
