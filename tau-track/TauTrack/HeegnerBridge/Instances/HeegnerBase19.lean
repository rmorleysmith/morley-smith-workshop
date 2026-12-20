/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.Instances.Bridge19
public import TauTrack.HeegnerBridge.Instances.SplitNeg2
public import TauTrack.HeegnerBridge.Instances.BaseOneModularCert
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.FieldTheory.Minpoly
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Divisibility
import TauCeti.RingTheory.Norm.Quotient
import TauCeti.RingTheory.NormTrace.Prod
import TauCeti.RingTheory.TensorProduct.DirectLimit
import TauCeti.RingTheory.TensorProduct.LiftEquiv
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Unramified.Diagonal

/-!
# Class-number-one Heegner base and system for `19a1` over `Kneg2 = ℚ(√−2)`

Evaluates `bridge19` at the conductor-1 CM point `tau19Neg2 = (−6 + i√2) / 19` and constructs the
class-number-one Heegner base and full `RingClassHeegnerPoints` system for `E19Q = 19a1` over
`Kneg2 = ℚ(√−2)`:

* `yK19 = (−1 − ω, −3 − 2ω) ∈ (E19Q⁄Kneg2)(Kneg2)`.
* Three modular identities on `Γ₀(19)` certified by Kronecker substitution up to `q⁴⁶`:
  1. Weight 8 (Sturm bound `13`): `7 (E₄(z) − E₄(19z))(E₄(z) − 19⁴ E₄(19z)) = φ₁₉ · R₆`, giving
     `phiMF gA gB tau19Neg2 ≠ 0`.
  2. Weight 20 (Sturm bound `33`): `2 F₁₉² φ₁₉ e10_2 = (21 F₁₉² φ₁₉ − 8 F₁₉ G₁₉ φ₁₉ − 2 H₁₉) e6_6`,
     giving `10 − 4 x − y = 17 + 6 i√2`.
  3. Weight 24 (Sturm bound `40`): `E₄(z) D₁₉ = E₄(19z) N₁₉`, giving the second algebraic relation.
* Exact Bézout GCD elimination over `ℚ(√−2)` pins `bridge19.x tau19Neg2 = −1 − i√2` and
  `bridge19.y tau19Neg2 = −3 − 2 i√2`.
* `heegnerBaseOne19 : HeegnerBaseOne bridge19 fricke19 Kneg2 finrank_Kneg2`.
* `badPrimes19Base`, `finite_badPrimes19Base`, `hasGoodReductionAt_E19Q_of_not_mem_base`, and
  `ringClassHeegnerPoints19Base`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Matrix Matrix.SpecialLinearGroup ModularGroup ModularForm PowerSeries WeierstrassCurve
open IsDedekindDomain CongruenceSubgroup NumberField QuadraticAlgebra
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauTrack TauTrack.Siegel TauTrack.BSDLadder TauTrack.BSDLadder.GenusOne
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.Level19
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Congruence
open TauTrack.Kolyvagin
open scoped MatrixGroups PeriodPair Real NumberField

noncomputable section

namespace TauTrack.HeegnerBridge.Instances

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

instance fact_prime_19 : Fact (Nat.Prime 19) := ⟨Level19.prime_19⟩

/-! ## Explicit `Kneg2`-rational point `yK19 = (−1 − ω, −3 − 2ω)` on `19a1` -/

theorem nonsingular_yK19 :
    (E19Q⁄Kneg2).toAffine.Nonsingular (-1 - (QuadraticAlgebra.omega : Kneg2))
      (-3 - 2 * (QuadraticAlgebra.omega : Kneg2)) := by
  have hω : (QuadraticAlgebra.omega : Kneg2) ^ 2 = -2 := TauTrack.Index11.omega_sq_neg2
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [E19Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    WeierstrassCurve.toAffine]
  refine ⟨?_, Or.inr ?_⟩
  · norm_num [curve19a1]
    linear_combination (QuadraticAlgebra.omega + 6) * hω
  · intro h
    have hre := congrArg QuadraticAlgebra.re h
    simp at hre
    norm_num at hre

/-- The explicit CM base point `yK19 = (−1 − ω, −3 − 2ω) ∈ (E19Q⁄Kneg2)(Kneg2)`. -/
def yK19 : (E19Q⁄Kneg2).toAffine.Point :=
  .some (-1 - (QuadraticAlgebra.omega : Kneg2)) (-3 - 2 * (QuadraticAlgebra.omega : Kneg2))
    nonsingular_yK19

/-! ## Weight-6 eta products on `Γ₀(19)` -/

/-- `e6_6_19 = η(z)⁶ η(19z)⁶ ∈ M₆(Γ₀(19))`, vanishing to order `5` at `∞`. -/
def e6_6_19 : ModularForm (Γ0 19) 6 :=
  etaTwoForm 19 6 6 (by norm_num) (by norm_num) ⟨3, rfl⟩ ⟨3, rfl⟩ ⟨3, rfl⟩ (by decide) (by decide)

/-- `e10_2_19 = η(z)¹⁰ η(19z)² ∈ M₆(Γ₀(19))`, vanishing to order `2` at `∞`. -/
def e10_2_19 : ModularForm (Γ0 19) 6 :=
  etaTwoForm 19 10 2 (by norm_num) (by norm_num) ⟨5, rfl⟩ ⟨1, rfl⟩ ⟨3, rfl⟩ (by decide) (by decide)

private theorem e6_6_19_ne_zero (τ : ℍ) : e6_6_19 τ ≠ 0 :=
  etaTwoForm_ne_zero 19 6 6 (by norm_num) (by norm_num) ⟨3, rfl⟩ ⟨3, rfl⟩ ⟨3, rfl⟩
    (by decide) (by decide) τ

private theorem e6_6_19_eq_etaSq (τ : ℍ) :
    e6_6_19 τ = etaSq τ ^ 3 * etaSq (scaleGL 19 • τ) ^ 3 :=
  etaTwoForm_eq_etaSq 19 3 3 (by norm_num) (by norm_num) ⟨3, rfl⟩ ⟨3, rfl⟩ ⟨3, rfl⟩
    (by decide) (by decide) τ

private theorem e10_2_19_eq_etaSq (τ : ℍ) :
    e10_2_19 τ = etaSq τ ^ 5 * etaSq (scaleGL 19 • τ) ^ 1 :=
  etaTwoForm_eq_etaSq 19 5 1 (by norm_num) (by norm_num) ⟨5, rfl⟩ ⟨1, rfl⟩ ⟨3, rfl⟩
    (by decide) (by decide) τ

private theorem map_e6_6_19Z :
    PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ 19 6 6 5) = qExpansion 1 e6_6_19 :=
  map_etaTwoZ 19 6 6 (by norm_num) (by norm_num) ⟨3, rfl⟩ ⟨3, rfl⟩ ⟨3, rfl⟩ (by decide) (by decide)

private theorem map_e10_2_19Z :
    PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ 19 10 2 2) = qExpansion 1 e10_2_19 :=
  map_etaTwoZ 19 10 2 (by norm_num) (by norm_num) ⟨5, rfl⟩ ⟨1, rfl⟩ ⟨3, rfl⟩
    (by decide) (by decide)

/-! ## `SL₂(ℤ)` transformations at `tau19Neg2 = (−6 + i√2)/19` -/

/-- `γ₁₉ = (−1, 0; 3, −1) ∈ SL₂(ℤ)`. -/
def gamma19Neg2 : SL(2, ℤ) := ⟨!![-1, 0; 3, -1], by norm_num [Matrix.det_fin_two_of]⟩

def tMinusSix : SL(2, ℤ) := ⟨!![1, -6; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

private theorem denom_gamma19Neg2 : denom gamma19Neg2 tau0Neg2 = 3 * s2C - 1 := by
  rw [ModularGroup.denom_apply, coe_tau0Neg2]
  simp [gamma19Neg2]
  ring

private theorem denom_tMinusSix : denom tMinusSix tau0Neg2 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusSix]

private theorem nu19_ne_zero : (3 * s2C - 1 : ℂ) ≠ 0 := by
  intro h
  have him : (3 * s2C - 1 : ℂ).im = 0 := by rw [h]; simp
  simp [s2C] at him

theorem gamma19Neg2_smul : gamma19Neg2 • tau0Neg2 = tau19Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau19Neg2]
  simp only [gamma19Neg2, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  rw [div_eq_div_iff (by convert nu19_ne_zero) (by norm_num)]
  linear_combination -3 * s2C_sq

theorem scale19_smul_tau19Neg2 : scaleGL 19 • tau19Neg2 = tMinusSix • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau19Neg2]
  simp only [tMinusSix, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

private theorem etaSqExp_gamma19 : etaSqExp gamma19Neg2 = etaSqExp tMinusSix + 3 := by decide

private theorem stdAddChar_three_19 : ZMod.stdAddChar (3 : ZMod 12) = Complex.I := by
  have h := ZMod.stdAddChar_coe (N := 12) 3
  push_cast at h
  rw [h, show 2 * (π : ℂ) * Complex.I * 3 / 12 = π / 2 * Complex.I by ring, Complex.exp_mul_I]
  simp

theorem etaSq_tau19Neg2 :
    etaSq tau19Neg2 = Complex.I * (3 * s2C - 1) * etaSq (scaleGL 19 • tau19Neg2) := by
  rw [scale19_smul_tau19Neg2, ← gamma19Neg2_smul, etaSq_smul, etaSq_smul, etaSqExp_gamma19,
    AddChar.map_add_eq_mul, stdAddChar_three_19, denom_gamma19Neg2, denom_tMinusSix]
  ring

theorem e10_2_eq_u19_mul_e6_6 :
    e10_2_19 tau19Neg2 = (17 + 6 * s2C) * e6_6_19 tau19Neg2 := by
  rw [e10_2_19_eq_etaSq, e6_6_19_eq_etaSq, etaSq_tau19Neg2]
  have hfac : (Complex.I * (3 * s2C - 1)) ^ 2 = 17 + 6 * s2C := by
    rw [mul_pow, Complex.I_sq]
    linear_combination -9 * s2C_sq
  calc (Complex.I * (3 * s2C - 1) * etaSq (scaleGL 19 • tau19Neg2)) ^ 5 *
          etaSq (scaleGL 19 • tau19Neg2) ^ 1
      = (Complex.I * (3 * s2C - 1)) ^ 2 *
          ((Complex.I * (3 * s2C - 1) * etaSq (scaleGL 19 • tau19Neg2)) ^ 3 *
            etaSq (scaleGL 19 • tau19Neg2) ^ 3) := by ring
    _ = (17 + 6 * s2C) *
          ((Complex.I * (3 * s2C - 1) * etaSq (scaleGL 19 • tau19Neg2)) ^ 3 *
            etaSq (scaleGL 19 • tau19Neg2) ^ 3) := by rw [hfac]

theorem E₄_scale19_tau19Neg2 :
    ModularForm.E₄ (scaleGL 19 • tau19Neg2) = ModularForm.E₄ tau0Neg2 := by
  rw [scale19_smul_tau19Neg2, E₄_smul, denom_tMinusSix]
  simp

theorem E₄_tau19Neg2 :
    ModularForm.E₄ tau19Neg2 = (217 + 204 * s2C) * ModularForm.E₄ (scaleGL 19 • tau19Neg2) := by
  rw [E₄_scale19_tau19Neg2, ← gamma19Neg2_smul, E₄_smul, denom_gamma19Neg2]
  have h4 : (3 * s2C - 1) ^ 4 = 217 + 204 * s2C := by
    linear_combination (81 * s2C ^ 2 - 108 * s2C - 108) * s2C_sq
  rw [h4]

/-! ## Three Kronecker-certified Sturm identities on `Γ₀(19)` -/

section ModularIdentities19

private def p19E (B : ℤ) : ℤ := packZ B pent46
private def p19M : ℤ := packZAbs pent46
private def p19NE (B : ℤ) : ℤ := packZ B (expandList 19 47 pent46)
private def p19NM : ℤ := packZAbs (expandList 19 47 pent46)
private def e4_19E (B : ℤ) : ℤ := packZ B (e4List 46)
private def e4_19M : ℤ := packZAbs (e4List 46)
private def e4N_19E (B : ℤ) : ℤ := packZ B (expandList 19 47 (e4List 46))
private def e4N_19M : ℤ := packZAbs (expandList 19 47 (e4List 46))

private def e66_19E (B : ℤ) : ℤ := B ^ 5 * (p19E B ^ 6 * p19NE B ^ 6)
private def e66_19M : ℤ := p19M ^ 6 * p19NM ^ 6
private def e102_19E (B : ℤ) : ℤ := B ^ 2 * (p19E B ^ 10 * p19NE B ^ 2)
private def e102_19M : ℤ := p19M ^ 10 * p19NM ^ 2

private theorem cert_e66_19 (B : ℤ) : Cert B 46 (etaTwoZ 19 6 6 5) (e66_19E B) e66_19M := by
  have hp := cert_of_agreeZ B agreeZ_pent46 length_pent46
  have hpN := cert_of_agreeZ B (agreeZ_expand (N := 19) (by norm_num) agreeZ_pent46)
    (length_expandList 19 47 pent46)
  exact cert_X_pow_mul 5 ((cert_pow hp 6).mul (cert_pow hpN 6))

private theorem cert_e102_19 (B : ℤ) : Cert B 46 (etaTwoZ 19 10 2 2) (e102_19E B) e102_19M := by
  have hp := cert_of_agreeZ B agreeZ_pent46 length_pent46
  have hpN := cert_of_agreeZ B (agreeZ_expand (N := 19) (by norm_num) agreeZ_pent46)
    (length_expandList 19 47 pent46)
  exact cert_X_pow_mul 2 ((cert_pow hp 10).mul (cert_pow hpN 2))

private theorem cert_e4_19 (B : ℤ) : Cert B 46 e4Z (e4_19E B) e4_19M :=
  cert_of_agreeZ B (agreeZ_e4 46) (length_e4List 46)

private theorem cert_e4N_19 (B : ℤ) : Cert B 46 (e4NZ 19) (e4N_19E B) e4N_19M :=
  cert_of_agreeZ B (agreeZ_expand (N := 19) (by norm_num) (agreeZ_e4 46))
    (length_expandList 19 47 (e4List 46))

/-! ### Identity 1 (weight 8, Sturm bound 13): `phiMF gA gB tau19Neg2 ≠ 0` -/

private def lhsW8_19 : ModularForm (Γ0 19) 8 :=
  (7 : ℂ) • ((e4Form 19 - e4NForm 19).mul (e4Form 19 - (130321 : ℂ) • e4NForm 19))

private def rhsW8_19_R6 : ModularForm (Γ0 19) 6 :=
  (-522216000 : ℂ) • ModularForm.mcast (by norm_num) ((gA.thetaForm.mul gA.thetaForm).mul gA.thetaForm) +
  (914788800 : ℂ) • ModularForm.mcast (by norm_num) ((gA.thetaForm.mul gA.thetaForm).mul gB.thetaForm) +
  (450742500 : ℂ) • ModularForm.mcast (by norm_num) ((gA.thetaForm.mul gB.thetaForm).mul gB.thetaForm) +
  (-46897200 : ℂ) • ModularForm.mcast (by norm_num) ((gB.thetaForm.mul gB.thetaForm).mul gB.thetaForm) +
  (-2502450 : ℂ) • ModularForm.mcast (by norm_num) (gA.thetaForm.mul (e4Form 19)) +
  (-903384450 : ℂ) • ModularForm.mcast (by norm_num) (gA.thetaForm.mul (e4NForm 19)) +
  (-557020800 : ℂ) • e6_6_19

private def rhsW8_19 : ModularForm (Γ0 19) 8 :=
  ModularForm.mcast (by norm_num) ((phiMF gA gB).mul rhsW8_19_R6)

private def lhsW8_19Z : ℤ⟦X⟧ :=
  C 7 * ((e4Z - e4NZ 19) * (e4Z - C 130321 * e4NZ 19))

private def rhsW8_19Z : ℤ⟦X⟧ :=
  phiZ gA gB *
    (C (-522216000) * (thetaZ gA * thetaZ gA * thetaZ gA) +
     C 914788800 * (thetaZ gA * thetaZ gA * thetaZ gB) +
     C 450742500 * (thetaZ gA * thetaZ gB * thetaZ gB) +
     C (-46897200) * (thetaZ gB * thetaZ gB * thetaZ gB) +
     C (-2502450) * (thetaZ gA * e4Z) +
     C (-903384450) * (thetaZ gA * e4NZ 19) +
     C (-557020800) * etaTwoZ 19 6 6 5)

private def eW8_19 (B : ℤ) : ℤ :=
  let a := packI B Level19.shA
  let b := packI B Level19.shB
  let e4 := e4_19E B
  let e4N := e4N_19E B
  7 * ((e4 - e4N) * (e4 - 130321 * e4N)) -
    (a - b) *
      ((-522216000) * (a * a * a) + 914788800 * (a * a * b) + 450742500 * (a * b * b) +
        (-46897200) * (b * b * b) + (-2502450) * (a * e4) + (-903384450) * (a * e4N) +
        (-557020800) * e66_19E B)

private def mW8_19 : ℤ :=
  let a := packI 1 Level19.shA
  let b := packI 1 Level19.shB
  let e4 := e4_19M
  let e4N := e4N_19M
  |7| * ((e4 + e4N) * (e4 + |130321| * e4N)) +
    (a + b) *
      (|-522216000| * (a * a * a) + |914788800| * (a * a * b) + |450742500| * (a * b * b) +
        |-46897200| * (b * b * b) + |-2502450| * (a * e4) + |-903384450| * (a * e4N) +
        |-557020800| * e66_19M)

private def BW8_19 : ℤ := 2 ^ 80

set_option maxRecDepth 100000 in
private theorem eW8_19_mod : eW8_19 BW8_19 % BW8_19 ^ (46 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem mW8_19_lt : mW8_19 < BW8_19 := by decide +kernel

private theorem sturmW8_19 : lhsW8_19 = rhsW8_19 := by
  have hA := cert_of_agree BW8_19 Level19.agreeA Level19.length_shA
  have hB := cert_of_agree BW8_19 Level19.agreeB Level19.length_shB
  have hφ := hA.sub hB
  have hE4 := cert_e4_19 BW8_19
  have hE4N := cert_e4N_19 BW8_19
  have h66 := cert_e66_19 BW8_19
  have hC : Cert BW8_19 46 (lhsW8_19Z - rhsW8_19Z) (eW8_19 BW8_19) mW8_19 := by
    have hL := ((hE4.sub hE4N).mul (hE4.sub (hE4N.C_mul 130321))).C_mul 7
    have hR := hφ.mul (((((((((hA.mul hA).mul hA).C_mul (-522216000)).add
      (((hA.mul hA).mul hB).C_mul 914788800)).add
      (((hA.mul hB).mul hB).C_mul 450742500)).add
      (((hB.mul hB).mul hB).C_mul (-46897200))).add
      ((hA.mul hE4).C_mul (-2502450))).add
      ((hA.mul hE4N).C_mul (-903384450))).add
      (h66.C_mul (-557020800)))
    exact hL.sub hR
  refine modularForm_eq_of_cert Level19.prime_19 (by norm_num) ?_ ?_ hC eW8_19_mod mW8_19_lt
  · simp only [lhsW8_19, lhsW8_19Z, qExpansion_smulN, qExpansion_mulN, qExpansion_subN,
      ← map_e4Z 19, ← map_e4NZ 19, map_mul, map_sub, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_ofNat]
  · simp only [rhsW8_19, rhsW8_19_R6, rhsW8_19Z, ModularForm.qExpansion_mcast, qExpansion_mulN,
      qExpansion_addN, qExpansion_smulN, ← map_phiZ, ← map_thetaZ, ← map_e4Z 19, ← map_e4NZ 19,
      ← map_e6_6_19Z, map_mul, map_add, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]

/-- **`phiMF gA gB tau19Neg2 ≠ 0`**, from the weight-8 Sturm factorization and `E₄(i√2) ≠ 0`. -/
theorem phiMF19_tau19Neg2_ne_zero : phiMF gA gB tau19Neg2 ≠ 0 := by
  intro hφ0
  have heq := congrArg (fun f : ModularForm (Γ0 19) 8 ↦ f tau19Neg2) sturmW8_19
  have hR : rhsW8_19 tau19Neg2 = 0 := by
    change phiMF gA gB tau19Neg2 * rhsW8_19_R6 tau19Neg2 = 0
    rw [hφ0, zero_mul]
  have hL : lhsW8_19 tau19Neg2 =
      7 * ((217 + 204 * s2C - 1) * (217 + 204 * s2C - 130321)) *
        ModularForm.E₄ tau0Neg2 ^ 2 := by
    change (7 : ℂ) * ((e4Form 19 tau19Neg2 - e4NForm 19 tau19Neg2) *
      (e4Form 19 tau19Neg2 - 130321 * e4NForm 19 tau19Neg2)) = _
    rw [e4Form_apply, e4NForm_apply, E₄_tau19Neg2, E₄_scale19_tau19Neg2]
    ring
  rw [hL, hR] at heq
  have hfac1 : (217 + 204 * s2C - 1 : ℂ) ≠ 0 := by
    intro h0
    have him : (217 + 204 * s2C - 1 : ℂ).im = 0 := by rw [h0]; simp
    simp [s2C] at him
  have hfac2 : (217 + 204 * s2C - 130321 : ℂ) ≠ 0 := by
    intro h0
    have him : (217 + 204 * s2C - 130321 : ℂ).im = 0 := by rw [h0]; simp
    simp [s2C] at him
  have hne : 7 * ((217 + 204 * s2C - 1) * (217 + 204 * s2C - 130321)) *
      ModularForm.E₄ tau0Neg2 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hfac1 hfac2))
      (pow_ne_zero 2 E₄_tau0Neg2_ne_zero)
  exact hne heq

/-! ### Identity 2 (weight 20, Sturm bound 33): `u₁₉ = 10 − 4x − y` -/

private def lhsW20_19 : ModularForm (Γ0 19) 20 :=
  (2 : ℂ) • ModularForm.mcast (by norm_num)
    ((((fMF gA gB).mul (fMF gA gB)).mul (phiMF gA gB)).mul e10_2_19)

private def rhsW20_19_14 : ModularForm (Γ0 19) 14 :=
  (21 : ℂ) • ModularForm.mcast (by norm_num) (((fMF gA gB).mul (fMF gA gB)).mul (phiMF gA gB)) +
  (-8 : ℂ) • ModularForm.mcast (by norm_num) (((fMF gA gB).mul (gMF gA gB P19)).mul (phiMF gA gB)) +
  (-2 : ℂ) • hMF gA gB P19

private def rhsW20_19 : ModularForm (Γ0 19) 20 :=
  ModularForm.mcast (by norm_num) (rhsW20_19_14.mul e6_6_19)

private def lhsW20_19Z : ℤ⟦X⟧ :=
  C 2 * ((fZ gA gB * fZ gA gB * phiZ gA gB) * etaTwoZ 19 10 2 2)

private def rhsW20_19Z : ℤ⟦X⟧ :=
  (C 21 * (fZ gA gB * fZ gA gB * phiZ gA gB) +
   C (-8) * (fZ gA gB * gZ gA gB P19 * phiZ gA gB) +
   C (-2) * hintZ gA gB P19) * etaTwoZ 19 6 6 5

private def eW20_19 (B : ℤ) : ℤ :=
  let φ := (phiDV B Level19.shA Level19.shB).e
  let F := (fDV B Level19.shA Level19.shB).e
  let G := (gDV B Level19.shA Level19.shB P19).e
  let H := hE B Level19.shA Level19.shB P19
  2 * ((F * F * φ) * e102_19E B) -
    (21 * (F * F * φ) + (-8) * (F * G * φ) + (-2) * H) * e66_19E B

private def mW20_19 (B : ℤ) : ℤ :=
  let φ := (phiDV B Level19.shA Level19.shB).m
  let F := (fDV B Level19.shA Level19.shB).m
  let G := (gDV B Level19.shA Level19.shB P19).m
  let H := hM B Level19.shA Level19.shB P19
  |2| * ((F * F * φ) * e102_19M) +
    (|21| * (F * F * φ) + |-8| * (F * G * φ) + |-2| * H) * e66_19M

private def BW20_19 : ℤ := 2 ^ 128

set_option maxRecDepth 100000 in
private theorem eW20_19_mod : eW20_19 BW20_19 % BW20_19 ^ (46 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem mW20_19_lt : mW20_19 BW20_19 < BW20_19 := by decide +kernel

private theorem sturmW20_19 : lhsW20_19 = rhsW20_19 := by
  have hφ := (cert2_phi (B := BW20_19) Level19.agreeA Level19.agreeB
    Level19.length_shA Level19.length_shB).1
  have hF2 := cert2_f (B := BW20_19) Level19.agreeA Level19.agreeB
    Level19.length_shA Level19.length_shB
  have hG2 := cert2_g (B := BW20_19) (P := P19) Level19.agreeA Level19.agreeB
    Level19.length_shA Level19.length_shB
  have hH : Cert BW20_19 46 (hintZ gA gB P19)
      (hE BW20_19 Level19.shA Level19.shB P19) (hM BW20_19 Level19.shA Level19.shB P19) :=
    (hF2.1.mul hG2.2).sub (hG2.1.mul hF2.2)
  have h102 := cert_e102_19 BW20_19
  have h66 := cert_e66_19 BW20_19
  have hC : Cert BW20_19 46 (lhsW20_19Z - rhsW20_19Z) (eW20_19 BW20_19) (mW20_19 BW20_19) := by
    have hL := (((hF2.1.mul hF2.1).mul hφ).mul h102).C_mul 2
    have hR := (((((hF2.1.mul hF2.1).mul hφ).C_mul 21).add
      (((hF2.1.mul hG2.1).mul hφ).C_mul (-8))).add (hH.C_mul (-2))).mul h66
    exact hL.sub hR
  refine modularForm_eq_of_cert Level19.prime_19 (by norm_num) ?_ ?_ hC eW20_19_mod mW20_19_lt
  · simp only [lhsW20_19, lhsW20_19Z, ModularForm.qExpansion_mcast, qExpansion_smulN,
      qExpansion_mulN, ← map_fZ, ← map_phiZ, ← map_e10_2_19Z, map_mul, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_ofNat]
  · simp only [rhsW20_19, rhsW20_19_14, rhsW20_19Z, ModularForm.qExpansion_mcast, qExpansion_mulN,
      qExpansion_addN, qExpansion_smulN, ← map_fZ, ← map_gZ, ← map_phiZ, ← map_hintZ,
      ← map_e6_6_19Z, map_mul, map_add, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]

/-! ### Identity 3 (weight 24, Sturm bound 40): `E₄(z) D₁₉ = E₄(19z) N₁₉` -/

private def D19_MF : ModularForm (Γ0 19) 20 :=
  (2 : ℂ) • ModularForm.mcast (by norm_num)
    ((((gMF gA gB P19).mul (gMF gA gB P19)).mul (gMF gA gB P19)).mul (phiMF gA gB)) +
  (2 : ℂ) • ModularForm.mcast (by norm_num) ((gMF gA gB P19).mul (hMF gA gB P19)) +
  (-6 : ℂ) • ModularForm.mcast (by norm_num)
    ((((fMF gA gB).mul (gMF gA gB P19)).mul (gMF gA gB P19)).mul (phiMF gA gB)) +
  (-5 : ℂ) • ModularForm.mcast (by norm_num)
    ((((fMF gA gB).mul (fMF gA gB)).mul (gMF gA gB P19)).mul (phiMF gA gB)) +
  (22 : ℂ) • ModularForm.mcast (by norm_num)
    ((((fMF gA gB).mul (fMF gA gB)).mul (fMF gA gB)).mul (phiMF gA gB))

private def N19_MF : ModularForm (Γ0 19) 20 :=
  (2 : ℂ) • ModularForm.mcast (by norm_num)
    ((((gMF gA gB P19).mul (gMF gA gB P19)).mul (gMF gA gB P19)).mul (phiMF gA gB)) +
  (-478 : ℂ) • ModularForm.mcast (by norm_num) ((gMF gA gB P19).mul (hMF gA gB P19)) +
  (3834 : ℂ) • ModularForm.mcast (by norm_num)
    ((((fMF gA gB).mul (gMF gA gB P19)).mul (gMF gA gB P19)).mul (phiMF gA gB)) +
  (-7680 : ℂ) • ModularForm.mcast (by norm_num) ((fMF gA gB).mul (hMF gA gB P19)) +
  (12715 : ℂ) • ModularForm.mcast (by norm_num)
    ((((fMF gA gB).mul (fMF gA gB)).mul (gMF gA gB P19)).mul (phiMF gA gB)) +
  (5302 : ℂ) • ModularForm.mcast (by norm_num)
    ((((fMF gA gB).mul (fMF gA gB)).mul (fMF gA gB)).mul (phiMF gA gB))

private def lhsW24_19 : ModularForm (Γ0 19) 24 :=
  ModularForm.mcast (by norm_num) ((e4Form 19).mul D19_MF)

private def rhsW24_19 : ModularForm (Γ0 19) 24 :=
  ModularForm.mcast (by norm_num) ((e4NForm 19).mul N19_MF)

private def D19Z : ℤ⟦X⟧ :=
  C 2 * (gZ gA gB P19 * gZ gA gB P19 * gZ gA gB P19 * phiZ gA gB) +
  C 2 * (gZ gA gB P19 * hintZ gA gB P19) +
  C (-6) * (fZ gA gB * gZ gA gB P19 * gZ gA gB P19 * phiZ gA gB) +
  C (-5) * (fZ gA gB * fZ gA gB * gZ gA gB P19 * phiZ gA gB) +
  C 22 * (fZ gA gB * fZ gA gB * fZ gA gB * phiZ gA gB)

private def N19Z : ℤ⟦X⟧ :=
  C 2 * (gZ gA gB P19 * gZ gA gB P19 * gZ gA gB P19 * phiZ gA gB) +
  C (-478) * (gZ gA gB P19 * hintZ gA gB P19) +
  C 3834 * (fZ gA gB * gZ gA gB P19 * gZ gA gB P19 * phiZ gA gB) +
  C (-7680) * (fZ gA gB * hintZ gA gB P19) +
  C 12715 * (fZ gA gB * fZ gA gB * gZ gA gB P19 * phiZ gA gB) +
  C 5302 * (fZ gA gB * fZ gA gB * fZ gA gB * phiZ gA gB)

private def eW24_19 (B : ℤ) : ℤ :=
  let φ := (phiDV B Level19.shA Level19.shB).e
  let F := (fDV B Level19.shA Level19.shB).e
  let G := (gDV B Level19.shA Level19.shB P19).e
  let H := hE B Level19.shA Level19.shB P19
  let D := 2 * (G * G * G * φ) + 2 * (G * H) + (-6) * (F * G * G * φ) +
    (-5) * (F * F * G * φ) + 22 * (F * F * F * φ)
  let N := 2 * (G * G * G * φ) + (-478) * (G * H) + 3834 * (F * G * G * φ) +
    (-7680) * (F * H) + 12715 * (F * F * G * φ) + 5302 * (F * F * F * φ)
  e4_19E B * D - e4N_19E B * N

private def mW24_19 (B : ℤ) : ℤ :=
  let φ := (phiDV B Level19.shA Level19.shB).m
  let F := (fDV B Level19.shA Level19.shB).m
  let G := (gDV B Level19.shA Level19.shB P19).m
  let H := hM B Level19.shA Level19.shB P19
  let D := |2| * (G * G * G * φ) + |2| * (G * H) + |-6| * (F * G * G * φ) +
    |-5| * (F * F * G * φ) + |22| * (F * F * F * φ)
  let N := |2| * (G * G * G * φ) + |-478| * (G * H) + |3834| * (F * G * G * φ) +
    |-7680| * (F * H) + |12715| * (F * F * G * φ) + |5302| * (F * F * F * φ)
  e4_19M * D + e4N_19M * N

private def BW24_19 : ℤ := 2 ^ 160

set_option maxRecDepth 100000 in
private theorem eW24_19_mod : eW24_19 BW24_19 % BW24_19 ^ (46 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem mW24_19_lt : mW24_19 BW24_19 < BW24_19 := by decide +kernel

private theorem sturmW24_19 : lhsW24_19 = rhsW24_19 := by
  have hφ := (cert2_phi (B := BW24_19) Level19.agreeA Level19.agreeB
    Level19.length_shA Level19.length_shB).1
  have hF2 := cert2_f (B := BW24_19) Level19.agreeA Level19.agreeB
    Level19.length_shA Level19.length_shB
  have hG2 := cert2_g (B := BW24_19) (P := P19) Level19.agreeA Level19.agreeB
    Level19.length_shA Level19.length_shB
  have hH : Cert BW24_19 46 (hintZ gA gB P19)
      (hE BW24_19 Level19.shA Level19.shB P19) (hM BW24_19 Level19.shA Level19.shB P19) :=
    (hF2.1.mul hG2.2).sub (hG2.1.mul hF2.2)
  have hE4 := cert_e4_19 BW24_19
  have hE4N := cert_e4N_19 BW24_19
  have hC : Cert BW24_19 46 (e4Z * D19Z - e4NZ 19 * N19Z) (eW24_19 BW24_19) (mW24_19 BW24_19) := by
    have hD := ((((((hG2.1.mul hG2.1).mul hG2.1).mul hφ).C_mul 2).add
      ((hG2.1.mul hH).C_mul 2)).add
      ((((hF2.1.mul hG2.1).mul hG2.1).mul hφ).C_mul (-6))).add
      ((((hF2.1.mul hF2.1).mul hG2.1).mul hφ).C_mul (-5)) |>.add
      ((((hF2.1.mul hF2.1).mul hF2.1).mul hφ).C_mul 22)
    have hN := (((((((hG2.1.mul hG2.1).mul hG2.1).mul hφ).C_mul 2).add
      ((hG2.1.mul hH).C_mul (-478))).add
      ((((hF2.1.mul hG2.1).mul hG2.1).mul hφ).C_mul 3834)).add
      ((hF2.1.mul hH).C_mul (-7680))).add
      ((((hF2.1.mul hF2.1).mul hG2.1).mul hφ).C_mul 12715) |>.add
      ((((hF2.1.mul hF2.1).mul hF2.1).mul hφ).C_mul 5302)
    exact (hE4.mul hD).sub (hE4N.mul hN)
  refine modularForm_eq_of_cert Level19.prime_19 (by norm_num) ?_ ?_ hC eW24_19_mod mW24_19_lt
  · simp only [lhsW24_19, D19_MF, D19Z, ModularForm.qExpansion_mcast, qExpansion_mulN,
      qExpansion_addN, qExpansion_smulN, ← map_e4Z 19, ← map_fZ, ← map_gZ, ← map_phiZ, ← map_hintZ,
      map_mul, map_add, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]
  · simp only [rhsW24_19, N19_MF, N19Z, ModularForm.qExpansion_mcast, qExpansion_mulN,
      qExpansion_addN, qExpansion_smulN, ← map_e4NZ 19, ← map_fZ, ← map_gZ, ← map_phiZ, ← map_hintZ,
      map_mul, map_add, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]

private theorem D19_MF_apply (τ : ℍ) :
    D19_MF τ =
      2 * (gMF gA gB P19 τ * gMF gA gB P19 τ * gMF gA gB P19 τ * phiMF gA gB τ) +
      2 * (gMF gA gB P19 τ * hMF gA gB P19 τ) +
      (-6) * (fMF gA gB τ * gMF gA gB P19 τ * gMF gA gB P19 τ * phiMF gA gB τ) +
      (-5) * (fMF gA gB τ * fMF gA gB τ * gMF gA gB P19 τ * phiMF gA gB τ) +
      22 * (fMF gA gB τ * fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) := rfl

private theorem N19_MF_apply (τ : ℍ) :
    N19_MF τ =
      2 * (gMF gA gB P19 τ * gMF gA gB P19 τ * gMF gA gB P19 τ * phiMF gA gB τ) +
      (-478) * (gMF gA gB P19 τ * hMF gA gB P19 τ) +
      3834 * (fMF gA gB τ * gMF gA gB P19 τ * gMF gA gB P19 τ * phiMF gA gB τ) +
      (-7680) * (fMF gA gB τ * hMF gA gB P19 τ) +
      12715 * (fMF gA gB τ * fMF gA gB τ * gMF gA gB P19 τ * phiMF gA gB τ) +
      5302 * (fMF gA gB τ * fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) := rfl

private theorem sturmW20_19_apply (τ : ℍ) :
    2 * (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ * e10_2_19 τ) =
      (21 * (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) +
        (-8) * (fMF gA gB τ * gMF gA gB P19 τ * phiMF gA gB τ) +
        (-2) * hMF gA gB P19 τ) * e6_6_19 τ :=
  congrArg (fun f : ModularForm (Γ0 19) 20 ↦ f τ) sturmW20_19

private theorem sturmW24_19_apply (τ : ℍ) :
    ModularForm.E₄ τ * D19_MF τ = ModularForm.E₄ (scaleGL 19 • τ) * N19_MF τ := by
  have h := congrArg (fun f : ModularForm (Γ0 19) 24 ↦ f τ) sturmW24_19
  change e4Form 19 τ * D19_MF τ = e4NForm 19 τ * N19_MF τ at h
  rwa [e4Form_apply, e4NForm_apply] at h

end ModularIdentities19

/-! ## Exact Bézout elimination and CM evaluation at `tau19Neg2` -/

private theorem cm_algebra_19 {s x y : ℂ} (hs : s ^ 2 = -2)
    (hCurve : y ^ 2 + y - (x ^ 3 + x ^ 2 - 9 * x - 15) = 0)
    (hU : 10 - 4 * x - y - (17 + 6 * s) = 0)
    (hE4 : (217 + 204 * s) * (x ^ 3 + x * y - 3 * x ^ 2 - 2 * x + 11) -
      (x ^ 3 - 239 * x * y + 1917 * x ^ 2 - 3840 * y + 6238 * x + 731) = 0) :
    x = -1 - s ∧ y = -3 - 2 * s := by
  have hy_sub : y - (-7 - 6 * s - 4 * x) = 0 := by linear_combination -hU
  have hf1 : (-15 + 78 * s) + (61 + 48 * s) * x + 15 * x ^ 2 - x ^ 3 = 0 := by
    linear_combination hCurve - (y + (-7 - 6 * s - 4 * x) + 1) * hy_sub - 36 * hs
  have hf2 : (-25224 - 20796 * s) + (-22776 - 4572 * s) * x + (-4392 - 1428 * s) * x ^ 2 +
      (216 + 204 * s) * x ^ 3 = 0 := by
    linear_combination hE4 - ((217 + 204 * s) * x + 239 * x + 3840) * hy_sub + 1224 * x * hs
  have hxD : (450389376 : ℂ) * (x + 1 + s) = 0 := by
    linear_combination
      (((-125640 - 3355512 * s) + (-408 + 130104 * s) * x) : ℂ) * hf1 +
      (((-10096 - 7925 * s) + (408 + 217 * s) * x) : ℂ) * hf2 -
      ((-96921636 - 119196096 * x + 16569768 * x ^ 2 - 1926576 * x ^ 3 + 44268 * x ^ 4) : ℂ) * hs
  have hx : x + 1 + s = 0 := by linear_combination hxD / 450389376
  exact ⟨by linear_combination hx, by linear_combination hy_sub - 4 * hx⟩

/-- **Exact CM evaluation of `bridge19` at `tau19Neg2`**:
`bridge19.x tau19Neg2 = −1 − i√2` and `bridge19.y tau19Neg2 = −3 − 2i√2`. -/
theorem bridge19_xy_tau19Neg2 :
    bridge19.x tau19Neg2 = -1 - s2C ∧ bridge19.y tau19Neg2 = -3 - 2 * s2C := by
  set x := bridge19.x tau19Neg2
  set y := bridge19.y tau19Neg2
  set φ := phiMF gA gB tau19Neg2
  set F := fMF gA gB tau19Neg2
  set G := gMF gA gB P19 tau19Neg2
  set H := hMF gA gB P19 tau19Neg2
  have hφ0 : φ ≠ 0 := phiMF19_tau19Neg2_ne_zero
  have hF0 : F ≠ 0 := by
    change φ * (φ * φ) ≠ 0
    exact mul_ne_zero hφ0 (mul_ne_zero hφ0 hφ0)
  have hlift := eich_notMem_lattice genusOne19 tau19Neg2
  have hG_eq : G = F * x := hlift.2.1.symm
  have hH_eq : 2 * H = F ^ 2 * φ * (2 * y + 1) := by
    have h := hlift.2.2
    have hydef : ℘'[periodPair E19Q] (eich data19 tau19Neg2) = 2 * y + 1 := by
      change ℘'[periodPair E19Q] (eich data19 tau19Neg2) =
        2 * ((℘'[periodPair E19Q] (eich data19 tau19Neg2) -
          (E19Q.a₁ : ℂ) * x - (E19Q.a₃ : ℂ)) / 2) + 1
      have ha1 : (E19Q.a₁ : ℂ) = 0 := by simp [E19Q, curve19a1]
      have ha3 : (E19Q.a₃ : ℂ) = 1 := by simp [E19Q, curve19a1]
      rw [ha1, ha3]; ring
    rw [hydef] at h
    exact h.symm
  have hCurve : y ^ 2 + y - (x ^ 3 + x ^ 2 - 9 * x - 15) = 0 := by
    have heq : (E19Q⁄ℂ).toAffine.Equation x y := equation_bridge genusOne19 tau19Neg2
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [E19Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.toAffine] at heq
    norm_num [curve19a1] at heq
    linear_combination heq
  have hU : 10 - 4 * x - y - (17 + 6 * s2C) = 0 := by
    have h20 := sturmW20_19_apply tau19Neg2
    change 2 * (F * F * φ * e10_2_19 tau19Neg2) =
      (21 * (F * F * φ) + (-8) * (F * G * φ) + (-2) * H) * e6_6_19 tau19Neg2 at h20
    rw [e10_2_eq_u19_mul_e6_6] at h20
    have hfac : 2 * F ^ 2 * φ * e6_6_19 tau19Neg2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hF0)) hφ0)
        (e6_6_19_ne_zero tau19Neg2)
    apply mul_left_cancel₀ hfac
    rw [mul_zero]
    linear_combination -h20 + e6_6_19 tau19Neg2 * (8 * F * φ * hG_eq + hH_eq)
  have hE4 : (217 + 204 * s2C) * (x ^ 3 + x * y - 3 * x ^ 2 - 2 * x + 11) -
      (x ^ 3 - 239 * x * y + 1917 * x ^ 2 - 3840 * y + 6238 * x + 731) = 0 := by
    have h24 := sturmW24_19_apply tau19Neg2
    rw [D19_MF_apply, N19_MF_apply, E₄_tau19Neg2, E₄_scale19_tau19Neg2] at h24
    have hD : 2 * (G * G * G * φ) + 2 * (G * H) + (-6) * (F * G * G * φ) +
        (-5) * (F * F * G * φ) + 22 * (F * F * F * φ) =
        2 * F ^ 3 * φ * (x ^ 3 + x * y - 3 * x ^ 2 - 2 * x + 11) := by
      rw [hG_eq]
      linear_combination (F * x) * hH_eq
    have hN : 2 * (G * G * G * φ) + (-478) * (G * H) + 3834 * (F * G * G * φ) +
        (-7680) * (F * H) + 12715 * (F * F * G * φ) + 5302 * (F * F * F * φ) =
        2 * F ^ 3 * φ * (x ^ 3 - 239 * x * y + 1917 * x ^ 2 - 3840 * y + 6238 * x + 731) := by
      rw [hG_eq]
      linear_combination (-239 * F * x - 3840 * F) * hH_eq
    change (217 + 204 * s2C) * ModularForm.E₄ tau0Neg2 *
        (2 * (G * G * G * φ) + 2 * (G * H) + (-6) * (F * G * G * φ) +
          (-5) * (F * F * G * φ) + 22 * (F * F * F * φ)) =
      ModularForm.E₄ tau0Neg2 *
        (2 * (G * G * G * φ) + (-478) * (G * H) + 3834 * (F * G * G * φ) +
          (-7680) * (F * H) + 12715 * (F * F * G * φ) + 5302 * (F * F * F * φ)) at h24
    rw [hD, hN] at h24
    have hfac : 2 * F ^ 3 * φ * ModularForm.E₄ tau0Neg2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hF0)) hφ0)
        E₄_tau0Neg2_ne_zero
    apply mul_left_cancel₀ hfac
    rw [mul_zero]
    linear_combination h24
  exact cm_algebra_19 s2C_sq hCurve hU hE4

theorem mapPointKToC_yK19 :
    mapPointKToC E19Q Kneg2 ιKneg2 yK19 = bridge19.pointC tau19Neg2 := by
  rw [yK19]
  refine mapPointKToC_some_eq_pointC E19Q bridge19 Kneg2 ιKneg2 ?_ ?_
  · rw [bridge19_xy_tau19Neg2.1, map_sub, map_neg, map_one, ιKneg2_omega]
  · rw [bridge19_xy_tau19Neg2.2, map_sub, map_neg, map_mul, map_ofNat, map_ofNat, ιKneg2_omega]

private theorem fricke19_T₀ : fricke19.T₀ = T19 := rfl

private theorem nonsingular_yK19Conj :
    (E19Q⁄Kneg2).toAffine.Nonsingular (-1 + (QuadraticAlgebra.omega : Kneg2))
      (-3 + 2 * (QuadraticAlgebra.omega : Kneg2)) := by
  have hω : (QuadraticAlgebra.omega : Kneg2) ^ 2 = -2 := TauTrack.Index11.omega_sq_neg2
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [E19Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    WeierstrassCurve.toAffine]
  refine ⟨?_, Or.inr ?_⟩
  · norm_num [curve19a1]
    linear_combination (-QuadraticAlgebra.omega + 6) * hω
  · intro h
    have hre := congrArg QuadraticAlgebra.re h
    simp at hre
    norm_num at hre

private def yK19Conj : (E19Q⁄Kneg2).toAffine.Point :=
  .some (-1 + (QuadraticAlgebra.omega : Kneg2)) (-3 + 2 * (QuadraticAlgebra.omega : Kneg2))
    nonsingular_yK19Conj

private theorem yK19_add_conj :
    yK19 + yK19Conj =
      Affine.Point.mapAlong (algebraMap ℚ Kneg2) (algebraMap ℚ Kneg2).injective T19 := by
  have hω0 : (QuadraticAlgebra.omega : Kneg2) ≠ 0 := by
    intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him
  have hXne : (-1 - (QuadraticAlgebra.omega : Kneg2)) ≠
      (-1 + (QuadraticAlgebra.omega : Kneg2)) := by
    intro h; apply hω0; linear_combination -h / 2
  have hsl : (E19Q⁄Kneg2).toAffine.slope (-1 - (QuadraticAlgebra.omega : Kneg2))
      (-1 + (QuadraticAlgebra.omega : Kneg2)) (-3 - 2 * (QuadraticAlgebra.omega : Kneg2))
      (-3 + 2 * (QuadraticAlgebra.omega : Kneg2)) = 2 := by
    rw [Affine.slope_of_X_ne hXne]
    have hden : (-1 - (QuadraticAlgebra.omega : Kneg2)) -
        (-1 + (QuadraticAlgebra.omega : Kneg2)) ≠ 0 := sub_ne_zero.mpr hXne
    rw [div_eq_iff hden]; ring
  have ha1 : (E19Q⁄Kneg2).toAffine.a₁ = 0 := by
    simp [E19Q, curve19a1, WeierstrassCurve.baseChange]
  have ha2 : (E19Q⁄Kneg2).toAffine.a₂ = 1 := by
    simp [E19Q, curve19a1, WeierstrassCurve.baseChange]
  have ha3 : (E19Q⁄Kneg2).toAffine.a₃ = 1 := by
    simp [E19Q, curve19a1, WeierstrassCurve.baseChange]
  rw [yK19, yK19Conj, T19, Affine.Point.add_of_X_ne hXne, Affine.Point.mapAlong_some]
  congr 1
  · rw [Affine.addX, hsl, ha1, ha2]; norm_num; ring
  · rw [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, hsl, ha1, ha2, ha3]
    norm_num; ring

theorem hconj_tau19Neg2 :
    conjPointC E19Q (bridge19.pointC tau19Neg2) =
      (-1 : ℤ) • bridge19.pointC tau19Neg2 + ratPointC E19Q fricke19.T₀ := by
  rw [fricke19_T₀, neg_one_zsmul]
  apply eq_neg_add_of_add_eq
  have hmap := congrArg (mapPointKToC E19Q Kneg2 ιKneg2) yK19_add_conj
  rw [map_add, mapPointKToC_yK19] at hmap
  have h2 : mapPointKToC E19Q Kneg2 ιKneg2 yK19Conj =
      conjPointC E19Q (bridge19.pointC tau19Neg2) := by
    rw [← mapPointKToC_yK19, yK19, yK19Conj]
    obtain ⟨_, hP⟩ := mapPointKToC_some E19Q Kneg2 ιKneg2 nonsingular_yK19
    obtain ⟨_, hPc⟩ := mapPointKToC_some E19Q Kneg2 ιKneg2 nonsingular_yK19Conj
    rw [hP, hPc, conjPointC_some]
    congr 1
    · simp [ιKneg2_omega, s2C]
    · simp [ιKneg2_omega, s2C, map_ofNat]
  have hT : mapPointKToC E19Q Kneg2 ιKneg2
      (Affine.Point.mapAlong (algebraMap ℚ Kneg2) (algebraMap ℚ Kneg2).injective T19) =
      ratPointC E19Q T19 := by
    rw [T19, Affine.Point.mapAlong_some]
    have hnsTK : (E19Q⁄Kneg2).toAffine.Nonsingular (algebraMap ℚ Kneg2 ((5 : ℤ) : ℚ))
        (algebraMap ℚ Kneg2 ((-10 : ℤ) : ℚ)) :=
      (Affine.map_nonsingular E19Q.toAffine (algebraMap ℚ Kneg2).injective
        ((5 : ℤ) : ℚ) ((-10 : ℤ) : ℚ)).mpr nonsingular_T19
    obtain ⟨_, hTK⟩ := mapPointKToC_some E19Q Kneg2 ιKneg2 hnsTK
    change mapPointKToC E19Q Kneg2 ιKneg2 (.some _ _ hnsTK) = _
    rw [hTK, ratPointC, Affine.Point.mapAlong_some]
    congr 1 <;> (norm_num; exact map_ofNat _ _)
  rw [h2, hT] at hmap
  exact hmap

/-! ## Headline class-number-one base and Heegner system for `19a1` over `ℚ(√−2)` -/

/-- **Class-number-one Heegner base data** for `19a1` over `Kneg2 = ℚ(√−2)` with explicit
base point `yK19 = (−1 − ω, −3 − 2ω)`. -/
def heegnerBaseOne19 : HeegnerBaseOne bridge19 fricke19 Kneg2 finrank_Kneg2 where
  hdiscr := hdiscr_Kneg2
  hCl := hCl_Kneg2
  H := H19Neg2
  hmul := H19Neg2_mul
  hne := H19Neg2_ne
  ιK := ιKneg2
  τ₁ := tau19Neg2
  yK := yK19
  hyK_C := mapPointKToC_yK19
  hlat_top := hlat_top_19
  hlat_bot := hlat_bot_19
  hconj_τ₁ := hconj_tau19Neg2

/-- The finite set of excluded rational primes for the class-number-one Heegner system of `19a1`
over `ℚ(√−2)`: `{2, 19}` together with `baseOneSmallPrimes 19 Kneg2`. -/
def badPrimes19Base : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  badPrimes19 ∪ baseOneSmallPrimes 19 Kneg2

theorem finite_badPrimes19Base : badPrimes19Base.Finite :=
  finite_badPrimes19.union (finite_baseOneSmallPrimes 19 Kneg2)

theorem hasGoodReductionAt_E19Q_of_not_mem_base (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes19Base) : HasGoodReductionAt E19Q v :=
  hasGoodReductionAt_E19Q_of_not_mem v (fun h ↦ hv (Or.inl h))

theorem not_dvd_two_of_not_mem_badPrimes19Base (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes19Base) :
    ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (2 : ℤ)) := by
  intro hdvd
  have hq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    (Rat.HeightOneSpectrum.primesEquiv v).2
  have hnat : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ 2 := Int.ofNat_dvd.mp hdvd
  exact prime_ne_two_of_not_mem_badPrimes19 (fun h ↦ hv (Or.inl h))
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hnat)

/-- **Unconditional class-number-one `RingClassHeegnerPoints` system** for `19a1` over
`Kneg2 = ℚ(√−2)`, with explicit base point `yK19 = (−1 − ω, −3 − 2ω)` and Fricke sign `−1`. -/
def ringClassHeegnerPoints19Base
    (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg2 hdiscr_Kneg2 σ₀ E19Q p badPrimes19Base
      hasGoodReductionAt_E19Q_of_not_mem_base (-1) yK19 :=
  ringClassHeegnerPointsOfBaseAway bridge19 fricke19 finrank_Kneg2 heegnerBaseOne19
    (M := 2) (by norm_num) isGamma0Fn_away2_bridge19_x isGamma0Fn_away2_bridge19_y
    Set.subset_union_right not_dvd_two_of_not_mem_badPrimes19Base σ₀
    hasGoodReductionAt_E19Q_of_not_mem_base
    (fun q τ ↦ hecke19 q.1.v (fun h ↦ q.2 (Or.inl h)) τ)

end TauTrack.HeegnerBridge.Instances
