/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.BaseOne.SystemOne
public import TauTrack.HeegnerBridge.Instances.BaseOneModularCert
public import TauTrack.HeegnerBridge.Instances.Bridge17
public import TauTrack.HeegnerBridge.Instances.SplitNeg2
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
# Class-number-one CM base point and Heegner system for `17a1` over `ℚ(√−2)`

Evaluates the modular bridge `bridge17 : ModularBridge 17 E17Q` at the class-number-one CM point
`tau17Neg2 = (−7 + i√2)/17` of discriminant `−8` (`Kneg2 = ℚ(√−2)`), proving

  `bridge17.pointC tau17Neg2 = mapPointKToC E17Q Kneg2 ιKneg2 yK17`

for the explicit rational point `yK17 = (−ω, −1 − 2ω) ∈ (E17Q⁄Kneg2)(Kneg2)`, and assembles:

* `heegnerBaseOne17 : HeegnerBaseOne bridge17 fricke17 Kneg2 finrank_Kneg2`,
* `badPrimes17Base := badPrimes17 ∪ baseOneSmallPrimes 17 Kneg2` (`finite_badPrimes17Base`), and
* `ringClassHeegnerPoints17Base`: an unconditional `RingClassHeegnerPoints` system for `17a1` over
  `Kneg2 = ℚ(√−2)` with explicit base point `yK17` and Fricke sign `−1`.

## Modular identities (verified by Kronecker certificates up to `q⁴²`)

1. **Weight 10 (Sturm bound `15 ≤ 42`)**: `(E₄(z) − E₄(17z)) (E₆(z) − 17⁶ E₆(17z)) = φ₁₇ · R₈`,
   giving `phiMF gA gB tau17Neg2 ≠ 0` from `E₄(i√2) ≠ 0` and `E₆(i√2) ≠ 0`.
2. **Weight 22 (Sturm bound `33 ≤ 42`)**:
   `F₁₇² φ₁₇ e₁₄,₂ = (G₁₇² φ₁₇ + 18 F₁₇ G₁₇ φ₁₇ − 39 F₁₇² φ₁₇ + 8 H₁₇) e₈,₈`,
   evaluating at `tau17Neg2` to `8y = −10 − 38i√2 − 22x − x²`.
3. **Weight 26 (Sturm bound `39 ≤ 42`)**: `E₄(z) D₁₇ = E₄(17z) N₁₇`,
   evaluating at `tau17Neg2` to `(−26 + 59i√2) + (38 + 7i√2) x + (8 + 5i√2) y = 0`.
4. **Bézout elimination** over `ℚ(√−2)` together with `y² + xy + y = x³ − x² − x − 14` pins
   `(x, y) = (−i√2, −1 − 2i√2)`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Matrix PowerSeries WeierstrassCurve IsDedekindDomain ModularForm
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauTrack.Siegel TauTrack.BSDLadder TauTrack.BSDLadder.GenusOne TauTrack.BSDLadder.Kronecker
open TauTrack.BSDLadder.Level17
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Congruence
open TauTrack.Kolyvagin
open scoped MatrixGroups NumberField PeriodPair Real WeierstrassCurve

noncomputable section

namespace TauTrack.HeegnerBridge.Instances

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

/-! ## Explicit `Kneg2`-rational point `yK17 = (−ω, −1 − 2ω)` on `17a1` -/

theorem nonsingular_yK17 :
    (E17Q⁄Kneg2).toAffine.Nonsingular (-(QuadraticAlgebra.omega : Kneg2))
      (-1 - 2 * (QuadraticAlgebra.omega : Kneg2)) := by
  have hω : (QuadraticAlgebra.omega : Kneg2) ^ 2 = -2 := TauTrack.Index11.omega_sq_neg2
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    WeierstrassCurve.toAffine]
  refine ⟨?_, Or.inr ?_⟩
  · norm_num [curve17a1]
    linear_combination (QuadraticAlgebra.omega + 7) * hω
  · intro h
    have h' : (-1 - 5 * (QuadraticAlgebra.omega : Kneg2)) = 0 := by
      norm_num [curve17a1] at h
      linear_combination h
    have hre : (ιKneg2 (-1 - 5 * (QuadraticAlgebra.omega : Kneg2))).re = 0 := by
      rw [h', map_zero, Complex.zero_re]
    simp [ιKneg2_omega, s2C, map_ofNat] at hre

/-- The explicit CM base point `yK17 = (−ω, −1 − 2ω) ∈ (E17Q⁄Kneg2)(Kneg2)`. -/
def yK17 : (E17Q⁄Kneg2).toAffine.Point :=
  .some (-(QuadraticAlgebra.omega : Kneg2)) (-1 - 2 * (QuadraticAlgebra.omega : Kneg2))
    nonsingular_yK17

/-! ## Weight-8 eta products on `Γ₀(17)` -/

/-- `e8_8_17 = η(z)⁸ η(17z)⁸ ∈ M₈(Γ₀(17))`, vanishing to order `6` at `∞`. -/
def e8_8_17 : ModularForm (Γ0 17) 8 :=
  etaTwoForm 17 8 8 (by norm_num) (by norm_num) ⟨4, rfl⟩ ⟨4, rfl⟩ ⟨4, rfl⟩ (by decide) (by decide)

/-- `e14_2_17 = η(z)¹⁴ η(17z)² ∈ M₈(Γ₀(17))`, vanishing to order `2` at `∞`. -/
def e14_2_17 : ModularForm (Γ0 17) 8 :=
  etaTwoForm 17 14 2 (by norm_num) (by norm_num) ⟨7, rfl⟩ ⟨1, rfl⟩ ⟨4, rfl⟩ (by decide) (by decide)

/-- `e2_14_17 = η(z)² η(17z)¹⁴ ∈ M₈(Γ₀(17))`, vanishing to order `10` at `∞`. -/
def e2_14_17 : ModularForm (Γ0 17) 8 :=
  etaTwoForm 17 2 14 (by norm_num) (by norm_num) ⟨1, rfl⟩ ⟨7, rfl⟩ ⟨4, rfl⟩ (by decide) (by decide)

private theorem e8_8_17_ne_zero (τ : ℍ) : e8_8_17 τ ≠ 0 :=
  etaTwoForm_ne_zero 17 8 8 (by norm_num) (by norm_num) ⟨4, rfl⟩ ⟨4, rfl⟩ ⟨4, rfl⟩
    (by decide) (by decide) τ

private theorem e8_8_17_eq_etaSq (τ : ℍ) :
    e8_8_17 τ = etaSq τ ^ 4 * etaSq (scaleGL 17 • τ) ^ 4 :=
  etaTwoForm_eq_etaSq 17 4 4 (by norm_num) (by norm_num) ⟨4, rfl⟩ ⟨4, rfl⟩ ⟨4, rfl⟩
    (by decide) (by decide) τ

private theorem e14_2_17_eq_etaSq (τ : ℍ) :
    e14_2_17 τ = etaSq τ ^ 7 * etaSq (scaleGL 17 • τ) ^ 1 :=
  etaTwoForm_eq_etaSq 17 7 1 (by norm_num) (by norm_num) ⟨7, rfl⟩ ⟨1, rfl⟩ ⟨4, rfl⟩
    (by decide) (by decide) τ

private theorem e2_14_17_eq_etaSq (τ : ℍ) :
    e2_14_17 τ = etaSq τ ^ 1 * etaSq (scaleGL 17 • τ) ^ 7 :=
  etaTwoForm_eq_etaSq 17 1 7 (by norm_num) (by norm_num) ⟨1, rfl⟩ ⟨7, rfl⟩ ⟨4, rfl⟩
    (by decide) (by decide) τ

private theorem map_e8_8_17Z :
    PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ 17 8 8 6) = qExpansion 1 e8_8_17 :=
  map_etaTwoZ 17 8 8 (by norm_num) (by norm_num) ⟨4, rfl⟩ ⟨4, rfl⟩ ⟨4, rfl⟩ (by decide) (by decide)

private theorem map_e14_2_17Z :
    PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ 17 14 2 2) = qExpansion 1 e14_2_17 :=
  map_etaTwoZ 17 14 2 (by norm_num) (by norm_num) ⟨7, rfl⟩ ⟨1, rfl⟩ ⟨4, rfl⟩
    (by decide) (by decide)

private theorem map_e2_14_17Z :
    PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ 17 2 14 10) = qExpansion 1 e2_14_17 :=
  map_etaTwoZ 17 2 14 (by norm_num) (by norm_num) ⟨1, rfl⟩ ⟨7, rfl⟩ ⟨4, rfl⟩
    (by decide) (by decide)

/-! ## `SL₂(ℤ)` transformations at `tau17Neg2 = (−7 + i√2)/17` -/

/-- `γ₁₇ = (−1, 1; 2, −3) ∈ SL₂(ℤ)`. -/
def gamma17Neg2 : SL(2, ℤ) := ⟨!![-1, 1; 2, -3], by norm_num [Matrix.det_fin_two_of]⟩

def tMinusSeven : SL(2, ℤ) := ⟨!![1, -7; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

private theorem denom_gamma17Neg2 : denom gamma17Neg2 tau0Neg2 = 2 * s2C - 3 := by
  rw [ModularGroup.denom_apply, coe_tau0Neg2]
  simp [gamma17Neg2]
  ring

private theorem denom_tMinusSeven : denom tMinusSeven tau0Neg2 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusSeven]

private theorem nu17_ne_zero : (2 * s2C - 3 : ℂ) ≠ 0 := by
  intro h
  have him : (2 * s2C - 3 : ℂ).im = 0 := by rw [h]; simp
  simp [s2C] at him

theorem gamma17Neg2_smul : gamma17Neg2 • tau0Neg2 = tau17Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau17Neg2]
  simp only [gamma17Neg2, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  rw [div_eq_div_iff (by convert nu17_ne_zero) (by norm_num)]
  linear_combination -2 * s2C_sq

theorem scale17_smul_tau17Neg2 : scaleGL 17 • tau17Neg2 = tMinusSeven • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau17Neg2]
  simp only [tMinusSeven, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

private theorem etaSqExp_gamma17 : etaSqExp gamma17Neg2 = etaSqExp tMinusSeven + 2 := by decide

private theorem stdAddChar_two_cube_17 : (ZMod.stdAddChar (2 : ZMod 12) : ℂ) ^ 3 = -1 := by
  have h := ZMod.stdAddChar_coe (N := 12) 2
  push_cast at h
  rw [h, ← Complex.exp_natCast_mul]
  rw [show ((3 : ℕ) : ℂ) * (2 * (π : ℂ) * Complex.I * 2 / 12) = π * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem etaSq_cube_tau17Neg2 :
    etaSq tau17Neg2 ^ 3 = (-45 - 38 * s2C) * etaSq (scaleGL 17 • tau17Neg2) ^ 3 := by
  have h1 : etaSq tau17Neg2 =
      ZMod.stdAddChar (2 : ZMod 12) * (2 * s2C - 3) * etaSq (scaleGL 17 • tau17Neg2) := by
    rw [scale17_smul_tau17Neg2, ← gamma17Neg2_smul, etaSq_smul, etaSq_smul, etaSqExp_gamma17,
      AddChar.map_add_eq_mul, denom_gamma17Neg2, denom_tMinusSeven]
    ring
  rw [h1, mul_pow, mul_pow, stdAddChar_two_cube_17]
  have h3 : -((2 * s2C - 3) ^ 3) = -45 - 38 * s2C := by
    linear_combination (36 - 8 * s2C) * s2C_sq
  rw [show (-1 : ℂ) * (2 * s2C - 3) ^ 3 = -((2 * s2C - 3) ^ 3) by ring, h3]

theorem e14_2_eq_u17_mul_e8_8 :
    e14_2_17 tau17Neg2 = (-45 - 38 * s2C) * e8_8_17 tau17Neg2 := by
  rw [e14_2_17_eq_etaSq, e8_8_17_eq_etaSq]
  calc etaSq tau17Neg2 ^ 7 * etaSq (scaleGL 17 • tau17Neg2) ^ 1
      = etaSq tau17Neg2 ^ 3 * (etaSq tau17Neg2 ^ 4 * etaSq (scaleGL 17 • tau17Neg2) ^ 1) := by ring
    _ = ((-45 - 38 * s2C) * etaSq (scaleGL 17 • tau17Neg2) ^ 3) *
          (etaSq tau17Neg2 ^ 4 * etaSq (scaleGL 17 • tau17Neg2) ^ 1) := by rw [etaSq_cube_tau17Neg2]
    _ = (-45 - 38 * s2C) * (etaSq tau17Neg2 ^ 4 * etaSq (scaleGL 17 • tau17Neg2) ^ 4) := by ring

theorem e2_14_eq_u17inv_mul_e8_8 :
    4913 * e2_14_17 tau17Neg2 = (-45 + 38 * s2C) * e8_8_17 tau17Neg2 := by
  have hrel : (-45 - 38 * s2C) * e2_14_17 tau17Neg2 = e8_8_17 tau17Neg2 := by
    rw [e2_14_17_eq_etaSq, e8_8_17_eq_etaSq]
    calc (-45 - 38 * s2C) * (etaSq tau17Neg2 ^ 1 * etaSq (scaleGL 17 • tau17Neg2) ^ 7)
        = ((-45 - 38 * s2C) * etaSq (scaleGL 17 • tau17Neg2) ^ 3) *
            (etaSq tau17Neg2 ^ 1 * etaSq (scaleGL 17 • tau17Neg2) ^ 4) := by ring
      _ = etaSq tau17Neg2 ^ 3 * (etaSq tau17Neg2 ^ 1 * etaSq (scaleGL 17 • tau17Neg2) ^ 4) := by
          rw [← etaSq_cube_tau17Neg2]
      _ = etaSq tau17Neg2 ^ 4 * etaSq (scaleGL 17 • tau17Neg2) ^ 4 := by ring
  have hnorm : (-45 + 38 * s2C) * (-45 - 38 * s2C) = 4913 := by
    linear_combination -1444 * s2C_sq
  calc 4913 * e2_14_17 tau17Neg2
      = ((-45 + 38 * s2C) * (-45 - 38 * s2C)) * e2_14_17 tau17Neg2 := by rw [hnorm]
    _ = (-45 + 38 * s2C) * ((-45 - 38 * s2C) * e2_14_17 tau17Neg2) := by ring
    _ = (-45 + 38 * s2C) * e8_8_17 tau17Neg2 := by rw [hrel]

theorem E₄_scale17_tau17Neg2 :
    ModularForm.E₄ (scaleGL 17 • tau17Neg2) = ModularForm.E₄ tau0Neg2 := by
  rw [scale17_smul_tau17Neg2, E₄_smul, denom_tMinusSeven]
  simp

theorem E₄_tau17Neg2 :
    ModularForm.E₄ tau17Neg2 = (-287 - 24 * s2C) * ModularForm.E₄ (scaleGL 17 • tau17Neg2) := by
  rw [E₄_scale17_tau17Neg2, ← gamma17Neg2_smul, E₄_smul, denom_gamma17Neg2]
  have h4 : (2 * s2C - 3) ^ 4 = -287 - 24 * s2C := by
    linear_combination (16 * s2C ^ 2 - 96 * s2C + 184) * s2C_sq
  rw [h4]

theorem E₆_scale17_tau17Neg2 :
    ModularForm.E₆ (scaleGL 17 • tau17Neg2) = ModularForm.E₆ tau0Neg2 := by
  rw [scale17_smul_tau17Neg2, E₆_smul, denom_tMinusSeven]
  simp

theorem E₆_tau17Neg2 :
    ModularForm.E₆ tau17Neg2 = (-863 + 3420 * s2C) * ModularForm.E₆ (scaleGL 17 • tau17Neg2) := by
  rw [E₆_scale17_tau17Neg2, ← gamma17Neg2_smul, E₆_smul, denom_gamma17Neg2]
  have h6 : (2 * s2C - 3) ^ 6 = -863 + 3420 * s2C := by
    linear_combination (64 * s2C ^ 4 - 576 * s2C ^ 3 + 2032 * s2C ^ 2 - 3168 * s2C + 796) * s2C_sq
  rw [h6]

/-! ## Three Kronecker-certified Sturm identities on `Γ₀(17)` -/

section ModularIdentities17

private def p17E (B : ℤ) : ℤ := packZ B pent42
private def p17M : ℤ := packZAbs pent42
private def p17NE (B : ℤ) : ℤ := packZ B (expandList 17 43 pent42)
private def p17NM : ℤ := packZAbs (expandList 17 43 pent42)
private def e4_17E (B : ℤ) : ℤ := packZ B (e4List 42)
private def e4_17M : ℤ := packZAbs (e4List 42)
private def e4N_17E (B : ℤ) : ℤ := packZ B (expandList 17 43 (e4List 42))
private def e4N_17M : ℤ := packZAbs (expandList 17 43 (e4List 42))
private def e6_17E (B : ℤ) : ℤ := packZ B (e6List 42)
private def e6_17M : ℤ := packZAbs (e6List 42)
private def e6N_17E (B : ℤ) : ℤ := packZ B (expandList 17 43 (e6List 42))
private def e6N_17M : ℤ := packZAbs (expandList 17 43 (e6List 42))

private def e88_17E (B : ℤ) : ℤ := B ^ 6 * (p17E B ^ 8 * p17NE B ^ 8)
private def e88_17M : ℤ := p17M ^ 8 * p17NM ^ 8
private def e142_17E (B : ℤ) : ℤ := B ^ 2 * (p17E B ^ 14 * p17NE B ^ 2)
private def e142_17M : ℤ := p17M ^ 14 * p17NM ^ 2
private def e214_17E (B : ℤ) : ℤ := B ^ 10 * (p17E B ^ 2 * p17NE B ^ 14)
private def e214_17M : ℤ := p17M ^ 2 * p17NM ^ 14

private theorem cert_e88_17 (B : ℤ) : Cert B 42 (etaTwoZ 17 8 8 6) (e88_17E B) e88_17M := by
  have hp := cert_of_agreeZ B agreeZ_pent42 length_pent42
  have hpN := cert_of_agreeZ B (agreeZ_expand (N := 17) (by norm_num) agreeZ_pent42)
    (length_expandList 17 43 pent42)
  exact cert_X_pow_mul 6 ((cert_pow hp 8).mul (cert_pow hpN 8))

private theorem cert_e142_17 (B : ℤ) : Cert B 42 (etaTwoZ 17 14 2 2) (e142_17E B) e142_17M := by
  have hp := cert_of_agreeZ B agreeZ_pent42 length_pent42
  have hpN := cert_of_agreeZ B (agreeZ_expand (N := 17) (by norm_num) agreeZ_pent42)
    (length_expandList 17 43 pent42)
  exact cert_X_pow_mul 2 ((cert_pow hp 14).mul (cert_pow hpN 2))

private theorem cert_e214_17 (B : ℤ) : Cert B 42 (etaTwoZ 17 2 14 10) (e214_17E B) e214_17M := by
  have hp := cert_of_agreeZ B agreeZ_pent42 length_pent42
  have hpN := cert_of_agreeZ B (agreeZ_expand (N := 17) (by norm_num) agreeZ_pent42)
    (length_expandList 17 43 pent42)
  exact cert_X_pow_mul 10 ((cert_pow hp 2).mul (cert_pow hpN 14))

private theorem cert_e4_17 (B : ℤ) : Cert B 42 e4Z (e4_17E B) e4_17M :=
  cert_of_agreeZ B (agreeZ_e4 42) (length_e4List 42)

private theorem cert_e4N_17 (B : ℤ) : Cert B 42 (e4NZ 17) (e4N_17E B) e4N_17M :=
  cert_of_agreeZ B (agreeZ_expand (N := 17) (by norm_num) (agreeZ_e4 42))
    (length_expandList 17 43 (e4List 42))

private theorem cert_e6_17 (B : ℤ) : Cert B 42 e6Z (e6_17E B) e6_17M :=
  cert_of_agreeZ B (agreeZ_e6 42) (length_e6List 42)

private theorem cert_e6N_17 (B : ℤ) : Cert B 42 (e6NZ 17) (e6N_17E B) e6N_17M :=
  cert_of_agreeZ B (agreeZ_expand (N := 17) (by norm_num) (agreeZ_e6 42))
    (length_expandList 17 43 (e6List 42))

/-! ### Identity 1 (weight 10, Sturm bound 15): `phiMF gA gB tau17Neg2 ≠ 0` -/

private def lhsW10_17 : ModularForm (Γ0 17) 10 :=
  ModularForm.mcast (by norm_num)
    ((e4Form 17 - e4NForm 17).mul (e6Form 17 - (24137569 : ℂ) • e6NForm 17))

private def rhsW10_17_R8 : ModularForm (Γ0 17) 8 :=
  (1100811600 : ℂ) • ModularForm.mcast (by norm_num)
    (((gA.thetaForm.mul gA.thetaForm).mul gA.thetaForm).mul gA.thetaForm) +
  (-19586001960 : ℂ) • ModularForm.mcast (by norm_num)
    (((gA.thetaForm.mul gA.thetaForm).mul gA.thetaForm).mul gB.thetaForm) +
  (-15429681540 : ℂ) • ModularForm.mcast (by norm_num)
    (((gA.thetaForm.mul gA.thetaForm).mul gB.thetaForm).mul gB.thetaForm) +
  (2935919700 : ℂ) • ModularForm.mcast (by norm_num)
    (((gA.thetaForm.mul gB.thetaForm).mul gB.thetaForm).mul gB.thetaForm) +
  (-867861120 : ℂ) • ModularForm.mcast (by norm_num)
    (((gB.thetaForm.mul gB.thetaForm).mul gB.thetaForm).mul gB.thetaForm) +
  (7688973600 : ℂ) • ModularForm.mcast (by norm_num) (gA.thetaForm.mul (wMF gA gB)) +
  (459043200 : ℂ) • ModularForm.mcast (by norm_num) (gB.thetaForm.mul (wMF gA gB)) +
  (44473464 : ℂ) • ModularForm.mcast (by norm_num)
    ((gA.thetaForm.mul gA.thetaForm).mul (e4Form 17)) +
  (102577860 : ℂ) • ModularForm.mcast (by norm_num)
    ((gA.thetaForm.mul gB.thetaForm).mul (e4Form 17)) +
  (28798885836 : ℂ) • ModularForm.mcast (by norm_num)
    ((gA.thetaForm.mul gA.thetaForm).mul (e4NForm 17)) +
  (-133056 : ℂ) • ModularForm.mcast (by norm_num) ((e4Form 17).mul (e4Form 17)) +
  (4501056 : ℂ) • ModularForm.mcast (by norm_num) ((e4Form 17).mul (e4NForm 17))

private def rhsW10_17 : ModularForm (Γ0 17) 10 :=
  ModularForm.mcast (by norm_num) ((phiMF gA gB).mul rhsW10_17_R8)

private def lhsW10_17Z : ℤ⟦X⟧ :=
  (e4Z - e4NZ 17) * (e6Z - C 24137569 * e6NZ 17)

private def rhsW10_17Z : ℤ⟦X⟧ :=
  phiZ gA gB *
    (C 1100811600 * (thetaZ gA * thetaZ gA * thetaZ gA * thetaZ gA) +
     C (-19586001960) * (thetaZ gA * thetaZ gA * thetaZ gA * thetaZ gB) +
     C (-15429681540) * (thetaZ gA * thetaZ gA * thetaZ gB * thetaZ gB) +
     C 2935919700 * (thetaZ gA * thetaZ gB * thetaZ gB * thetaZ gB) +
     C (-867861120) * (thetaZ gB * thetaZ gB * thetaZ gB * thetaZ gB) +
     C 7688973600 * (thetaZ gA * wZ gA gB) +
     C 459043200 * (thetaZ gB * wZ gA gB) +
     C 44473464 * (thetaZ gA * thetaZ gA * e4Z) +
     C 102577860 * (thetaZ gA * thetaZ gB * e4Z) +
     C 28798885836 * (thetaZ gA * thetaZ gA * e4NZ 17) +
     C (-133056) * (e4Z * e4Z) +
     C 4501056 * (e4Z * e4NZ 17))

private def eW10_17 (B : ℤ) : ℤ :=
  let a := packI B Level17.shA
  let b := packI B Level17.shB
  let W := (wDV B Level17.shA Level17.shB).e
  let e4 := e4_17E B
  let e4N := e4N_17E B
  let e6 := e6_17E B
  let e6N := e6N_17E B
  (e4 - e4N) * (e6 - 24137569 * e6N) -
    (a - b) *
      (1100811600 * (a * a * a * a) + (-19586001960) * (a * a * a * b) +
        (-15429681540) * (a * a * b * b) + 2935919700 * (a * b * b * b) +
        (-867861120) * (b * b * b * b) + 7688973600 * (a * W) + 459043200 * (b * W) +
        44473464 * (a * a * e4) + 102577860 * (a * b * e4) + 28798885836 * (a * a * e4N) +
        (-133056) * (e4 * e4) + 4501056 * (e4 * e4N))

private def mW10_17 (B : ℤ) : ℤ :=
  let a := packI 1 Level17.shA
  let b := packI 1 Level17.shB
  let W := (wDV B Level17.shA Level17.shB).m
  let e4 := e4_17M
  let e4N := e4N_17M
  let e6 := e6_17M
  let e6N := e6N_17M
  (e4 + e4N) * (e6 + |24137569| * e6N) +
    (a + b) *
      (|1100811600| * (a * a * a * a) + |-19586001960| * (a * a * a * b) +
        |-15429681540| * (a * a * b * b) + |2935919700| * (a * b * b * b) +
        |-867861120| * (b * b * b * b) + |7688973600| * (a * W) + |459043200| * (b * W) +
        |44473464| * (a * a * e4) + |102577860| * (a * b * e4) + |28798885836| * (a * a * e4N) +
        |-133056| * (e4 * e4) + |4501056| * (e4 * e4N))

private def BW10_17 : ℤ := 2 ^ 96

set_option maxRecDepth 100000 in
private theorem eW10_17_mod : eW10_17 BW10_17 % BW10_17 ^ (42 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem mW10_17_lt : mW10_17 BW10_17 < BW10_17 := by decide +kernel

private theorem sturmW10_17 : lhsW10_17 = rhsW10_17 := by
  have hA := cert_of_agree BW10_17 Level17.agreeA Level17.length_shA
  have hB := cert_of_agree BW10_17 Level17.agreeB Level17.length_shB
  have hφ := hA.sub hB
  have hW := (cert2_w (B := BW10_17) Level17.agreeA Level17.agreeB
    Level17.length_shA Level17.length_shB).1
  have hE4 := cert_e4_17 BW10_17
  have hE4N := cert_e4N_17 BW10_17
  have hE6 := cert_e6_17 BW10_17
  have hE6N := cert_e6N_17 BW10_17
  have hC : Cert BW10_17 42 (lhsW10_17Z - rhsW10_17Z) (eW10_17 BW10_17) (mW10_17 BW10_17) := by
    have hL := (hE4.sub hE4N).mul (hE6.sub (hE6N.C_mul 24137569))
    have hR := hφ.mul ((((((((((((((hA.mul hA).mul hA).mul hA).C_mul 1100811600).add
      ((((hA.mul hA).mul hA).mul hB).C_mul (-19586001960))).add
      ((((hA.mul hA).mul hB).mul hB).C_mul (-15429681540))).add
      ((((hA.mul hB).mul hB).mul hB).C_mul 2935919700)).add
      ((((hB.mul hB).mul hB).mul hB).C_mul (-867861120))).add
      ((hA.mul hW).C_mul 7688973600)).add
      ((hB.mul hW).C_mul 459043200)).add
      (((hA.mul hA).mul hE4).C_mul 44473464)).add
      (((hA.mul hB).mul hE4).C_mul 102577860)).add
      (((hA.mul hA).mul hE4N).C_mul 28798885836)).add
      ((hE4.mul hE4).C_mul (-133056)) |>.add
      ((hE4.mul hE4N).C_mul 4501056))
    exact hL.sub hR
  refine modularForm_eq_of_cert Level17.prime_17 (by norm_num) ?_ ?_ hC eW10_17_mod mW10_17_lt
  · simp only [lhsW10_17, lhsW10_17Z, ModularForm.qExpansion_mcast, qExpansion_mulN,
      qExpansion_subN, qExpansion_smulN, ← map_e4Z 17, ← map_e4NZ 17, ← map_e6Z 17, ← map_e6NZ 17,
      map_mul, map_sub, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_ofNat]
  · simp only [rhsW10_17, rhsW10_17_R8, rhsW10_17Z, ModularForm.qExpansion_mcast, qExpansion_mulN,
      qExpansion_addN, qExpansion_smulN, ← map_phiZ, ← map_thetaZ, ← map_wZ, ← map_e4Z 17,
      ← map_e4NZ 17, map_mul, map_add, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]

/-- **`phiMF gA gB tau17Neg2 ≠ 0`**, from the weight-10 Sturm factorization and
`E₄(i√2) ≠ 0`, `E₆(i√2) ≠ 0`. -/
theorem phiMF17_tau17Neg2_ne_zero : phiMF gA gB tau17Neg2 ≠ 0 := by
  intro hφ0
  have heq := congrArg (fun f : ModularForm (Γ0 17) 10 ↦ f tau17Neg2) sturmW10_17
  have hR : rhsW10_17 tau17Neg2 = 0 := by
    change phiMF gA gB tau17Neg2 * rhsW10_17_R8 tau17Neg2 = 0
    rw [hφ0, zero_mul]
  have hL : lhsW10_17 tau17Neg2 =
      ((-287 - 24 * s2C - 1) * (-863 + 3420 * s2C - 24137569)) *
        (ModularForm.E₄ tau0Neg2 * ModularForm.E₆ tau0Neg2) := by
    change (e4Form 17 tau17Neg2 - e4NForm 17 tau17Neg2) *
      (e6Form 17 tau17Neg2 - 24137569 * e6NForm 17 tau17Neg2) = _
    rw [e4Form_apply, e4NForm_apply, e6Form_apply, e6NForm_apply, E₄_tau17Neg2,
      E₄_scale17_tau17Neg2, E₆_tau17Neg2, E₆_scale17_tau17Neg2]
    ring
  rw [hL, hR] at heq
  have hfac1 : (-287 - 24 * s2C - 1 : ℂ) ≠ 0 := by
    intro h0
    have him : (-287 - 24 * s2C - 1 : ℂ).im = 0 := by rw [h0]; simp
    simp [s2C] at him
  have hfac2 : (-863 + 3420 * s2C - 24137569 : ℂ) ≠ 0 := by
    intro h0
    have him : (-863 + 3420 * s2C - 24137569 : ℂ).im = 0 := by rw [h0]; simp
    simp [s2C] at him
  have hne : ((-287 - 24 * s2C - 1) * (-863 + 3420 * s2C - 24137569)) *
      (ModularForm.E₄ tau0Neg2 * ModularForm.E₆ tau0Neg2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hfac1 hfac2)
      (mul_ne_zero E₄_tau0Neg2_ne_zero E₆_tau0Neg2_ne_zero)
  exact hne heq

/-! ### Identity 2 (weight 22, Sturm bound 33): `x² + 22x + 8y − 35 = u₁₇` -/

private def lhsW22_17 : ModularForm (Γ0 17) 22 :=
  ModularForm.mcast (by norm_num)
    ((((fMF gA gB).mul (fMF gA gB)).mul (phiMF gA gB)).mul e14_2_17)

private def rhsW22_17_14 : ModularForm (Γ0 17) 14 :=
  ModularForm.mcast (by norm_num) (((gMF gA gB P17).mul (gMF gA gB P17)).mul (phiMF gA gB)) +
  (18 : ℂ) • ModularForm.mcast (by norm_num) (((fMF gA gB).mul (gMF gA gB P17)).mul (phiMF gA gB)) +
  (-39 : ℂ) • ModularForm.mcast (by norm_num) (((fMF gA gB).mul (fMF gA gB)).mul (phiMF gA gB)) +
  (8 : ℂ) • hMF gA gB P17

private def rhsW22_17 : ModularForm (Γ0 17) 22 :=
  ModularForm.mcast (by norm_num) (rhsW22_17_14.mul e8_8_17)

private def lhsW22_17Z : ℤ⟦X⟧ :=
  (fZ gA gB * fZ gA gB * phiZ gA gB) * etaTwoZ 17 14 2 2

private def rhsW22_17Z : ℤ⟦X⟧ :=
  (gZ gA gB P17 * gZ gA gB P17 * phiZ gA gB +
   C 18 * (fZ gA gB * gZ gA gB P17 * phiZ gA gB) +
   C (-39) * (fZ gA gB * fZ gA gB * phiZ gA gB) +
   C 8 * hintZ gA gB P17) * etaTwoZ 17 8 8 6

private def eW22_17 (B : ℤ) : ℤ :=
  let φ := (phiDV B Level17.shA Level17.shB).e
  let F := (fDV B Level17.shA Level17.shB).e
  let G := (gDV B Level17.shA Level17.shB P17).e
  let H := hE B Level17.shA Level17.shB P17
  (F * F * φ) * e142_17E B -
    (G * G * φ + 18 * (F * G * φ) + (-39) * (F * F * φ) + 8 * H) * e88_17E B

private def mW22_17 (B : ℤ) : ℤ :=
  let φ := (phiDV B Level17.shA Level17.shB).m
  let F := (fDV B Level17.shA Level17.shB).m
  let G := (gDV B Level17.shA Level17.shB P17).m
  let H := hM B Level17.shA Level17.shB P17
  (F * F * φ) * e142_17M +
    (G * G * φ + |18| * (F * G * φ) + |-39| * (F * F * φ) + |8| * H) * e88_17M

private def BW22_17 : ℤ := 2 ^ 140

set_option maxRecDepth 100000 in
private theorem eW22_17_mod : eW22_17 BW22_17 % BW22_17 ^ (42 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem mW22_17_lt : mW22_17 BW22_17 < BW22_17 := by decide +kernel

private theorem sturmW22_17 : lhsW22_17 = rhsW22_17 := by
  have hφ := (cert2_phi (B := BW22_17) Level17.agreeA Level17.agreeB
    Level17.length_shA Level17.length_shB).1
  have hF2 := cert2_f (B := BW22_17) Level17.agreeA Level17.agreeB
    Level17.length_shA Level17.length_shB
  have hG2 := cert2_g (B := BW22_17) (P := P17) Level17.agreeA Level17.agreeB
    Level17.length_shA Level17.length_shB
  have hH : Cert BW22_17 42 (hintZ gA gB P17)
      (hE BW22_17 Level17.shA Level17.shB P17) (hM BW22_17 Level17.shA Level17.shB P17) :=
    (hF2.1.mul hG2.2).sub (hG2.1.mul hF2.2)
  have h142 := cert_e142_17 BW22_17
  have h88 := cert_e88_17 BW22_17
  have hC : Cert BW22_17 42 (lhsW22_17Z - rhsW22_17Z) (eW22_17 BW22_17) (mW22_17 BW22_17) := by
    have hL := ((hF2.1.mul hF2.1).mul hφ).mul h142
    have hR := (((((hG2.1.mul hG2.1).mul hφ).add
      (((hF2.1.mul hG2.1).mul hφ).C_mul 18)).add
      (((hF2.1.mul hF2.1).mul hφ).C_mul (-39))).add
      (hH.C_mul 8)).mul h88
    exact hL.sub hR
  refine modularForm_eq_of_cert Level17.prime_17 (by norm_num) ?_ ?_ hC eW22_17_mod mW22_17_lt
  · simp only [lhsW22_17, lhsW22_17Z, ModularForm.qExpansion_mcast, qExpansion_mulN,
      ← map_fZ, ← map_phiZ, ← map_e14_2_17Z, map_mul]
  · simp only [rhsW22_17, rhsW22_17_14, rhsW22_17Z, ModularForm.qExpansion_mcast, qExpansion_mulN,
      qExpansion_addN, qExpansion_smulN, ← map_fZ, ← map_gZ, ← map_phiZ, ← map_hintZ,
      ← map_e8_8_17Z, map_mul, map_add, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]

/-! ### Identity 3 (weight 26, Sturm bound 39): `E₄(z) D₁₇ = E₄(17z) N₁₇` -/

private def FFphi17 : ModularForm (Γ0 17) 14 :=
  ModularForm.mcast (by norm_num) (((fMF gA gB).mul (fMF gA gB)).mul (phiMF gA gB))

private def FGphi17 : ModularForm (Γ0 17) 14 :=
  ModularForm.mcast (by norm_num) (((fMF gA gB).mul (gMF gA gB P17)).mul (phiMF gA gB))

private def D17_A14 : ModularForm (Γ0 17) 14 :=
  (88 : ℂ) • FFphi17 + (-18 : ℂ) • FGphi17 + (-4 : ℂ) • hMF gA gB P17

private def D17_B14 : ModularForm (Γ0 17) 14 :=
  (2111 : ℂ) • FFphi17 + (-950 : ℂ) • FGphi17 + (-268 : ℂ) • hMF gA gB P17

private def D17_MF : ModularForm (Γ0 17) 22 :=
  ModularForm.mcast (by norm_num) (e14_2_17.mul FFphi17) +
  ModularForm.mcast (by norm_num) (e8_8_17.mul D17_A14) +
  ModularForm.mcast (by norm_num) (e2_14_17.mul D17_B14)

private def N17_A14 : ModularForm (Γ0 17) 14 :=
  (-4592 : ℂ) • FFphi17 + (1302 : ℂ) • FGphi17 + (-244 : ℂ) • hMF gA gB P17

private def N17_B14 : ModularForm (Γ0 17) 14 :=
  (34391 : ℂ) • FFphi17 + (245650 : ℂ) • FGphi17 + (19652 : ℂ) • hMF gA gB P17

private def N17_MF : ModularForm (Γ0 17) 22 :=
  ModularForm.mcast (by norm_num) (e14_2_17.mul FFphi17) +
  ModularForm.mcast (by norm_num) (e8_8_17.mul N17_A14) +
  ModularForm.mcast (by norm_num) (e2_14_17.mul N17_B14)

private def lhsW26_17 : ModularForm (Γ0 17) 26 :=
  ModularForm.mcast (by norm_num) ((e4Form 17).mul D17_MF)

private def rhsW26_17 : ModularForm (Γ0 17) 26 :=
  ModularForm.mcast (by norm_num) ((e4NForm 17).mul N17_MF)

private def D17Z : ℤ⟦X⟧ :=
  etaTwoZ 17 14 2 2 * (fZ gA gB * fZ gA gB * phiZ gA gB) +
  etaTwoZ 17 8 8 6 *
    (C 88 * (fZ gA gB * fZ gA gB * phiZ gA gB) +
     C (-18) * (fZ gA gB * gZ gA gB P17 * phiZ gA gB) +
     C (-4) * hintZ gA gB P17) +
  etaTwoZ 17 2 14 10 *
    (C 2111 * (fZ gA gB * fZ gA gB * phiZ gA gB) +
     C (-950) * (fZ gA gB * gZ gA gB P17 * phiZ gA gB) +
     C (-268) * hintZ gA gB P17)

private def N17Z : ℤ⟦X⟧ :=
  etaTwoZ 17 14 2 2 * (fZ gA gB * fZ gA gB * phiZ gA gB) +
  etaTwoZ 17 8 8 6 *
    (C (-4592) * (fZ gA gB * fZ gA gB * phiZ gA gB) +
     C 1302 * (fZ gA gB * gZ gA gB P17 * phiZ gA gB) +
     C (-244) * hintZ gA gB P17) +
  etaTwoZ 17 2 14 10 *
    (C 34391 * (fZ gA gB * fZ gA gB * phiZ gA gB) +
     C 245650 * (fZ gA gB * gZ gA gB P17 * phiZ gA gB) +
     C 19652 * hintZ gA gB P17)

private def eW26_17 (B : ℤ) : ℤ :=
  let φ := (phiDV B Level17.shA Level17.shB).e
  let F := (fDV B Level17.shA Level17.shB).e
  let G := (gDV B Level17.shA Level17.shB P17).e
  let H := hE B Level17.shA Level17.shB P17
  let D := e142_17E B * (F * F * φ) +
    e88_17E B * (88 * (F * F * φ) + (-18) * (F * G * φ) + (-4) * H) +
    e214_17E B * (2111 * (F * F * φ) + (-950) * (F * G * φ) + (-268) * H)
  let N := e142_17E B * (F * F * φ) +
    e88_17E B * ((-4592) * (F * F * φ) + 1302 * (F * G * φ) + (-244) * H) +
    e214_17E B * (34391 * (F * F * φ) + 245650 * (F * G * φ) + 19652 * H)
  e4_17E B * D - e4N_17E B * N

private def mW26_17 (B : ℤ) : ℤ :=
  let φ := (phiDV B Level17.shA Level17.shB).m
  let F := (fDV B Level17.shA Level17.shB).m
  let G := (gDV B Level17.shA Level17.shB P17).m
  let H := hM B Level17.shA Level17.shB P17
  let D := e142_17M * (F * F * φ) +
    e88_17M * (|88| * (F * F * φ) + |-18| * (F * G * φ) + |-4| * H) +
    e214_17M * (|2111| * (F * F * φ) + |-950| * (F * G * φ) + |-268| * H)
  let N := e142_17M * (F * F * φ) +
    e88_17M * (|-4592| * (F * F * φ) + |1302| * (F * G * φ) + |-244| * H) +
    e214_17M * (|34391| * (F * F * φ) + |245650| * (F * G * φ) + |19652| * H)
  e4_17M * D + e4N_17M * N

private def BW26_17 : ℤ := 2 ^ 168

set_option maxRecDepth 100000 in
private theorem eW26_17_mod : eW26_17 BW26_17 % BW26_17 ^ (42 + 1) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem mW26_17_lt : mW26_17 BW26_17 < BW26_17 := by decide +kernel

private theorem sturmW26_17 : lhsW26_17 = rhsW26_17 := by
  have hφ := (cert2_phi (B := BW26_17) Level17.agreeA Level17.agreeB
    Level17.length_shA Level17.length_shB).1
  have hF2 := cert2_f (B := BW26_17) Level17.agreeA Level17.agreeB
    Level17.length_shA Level17.length_shB
  have hG2 := cert2_g (B := BW26_17) (P := P17) Level17.agreeA Level17.agreeB
    Level17.length_shA Level17.length_shB
  have hH : Cert BW26_17 42 (hintZ gA gB P17)
      (hE BW26_17 Level17.shA Level17.shB P17) (hM BW26_17 Level17.shA Level17.shB P17) :=
    (hF2.1.mul hG2.2).sub (hG2.1.mul hF2.2)
  have hE4 := cert_e4_17 BW26_17
  have hE4N := cert_e4N_17 BW26_17
  have h142 := cert_e142_17 BW26_17
  have h88 := cert_e88_17 BW26_17
  have h214 := cert_e214_17 BW26_17
  have hFFφ := (hF2.1.mul hF2.1).mul hφ
  have hFGφ := (hF2.1.mul hG2.1).mul hφ
  have hC : Cert BW26_17 42 (e4Z * D17Z - e4NZ 17 * N17Z) (eW26_17 BW26_17) (mW26_17 BW26_17) := by
    have hD := ((h142.mul hFFφ).add
      (h88.mul (((hFFφ.C_mul 88).add (hFGφ.C_mul (-18))).add (hH.C_mul (-4))))).add
      (h214.mul (((hFFφ.C_mul 2111).add (hFGφ.C_mul (-950))).add (hH.C_mul (-268))))
    have hN := ((h142.mul hFFφ).add
      (h88.mul (((hFFφ.C_mul (-4592)).add (hFGφ.C_mul 1302)).add (hH.C_mul (-244))))).add
      (h214.mul (((hFFφ.C_mul 34391).add (hFGφ.C_mul 245650)).add (hH.C_mul 19652)))
    exact (hE4.mul hD).sub (hE4N.mul hN)
  refine modularForm_eq_of_cert Level17.prime_17 (by norm_num) ?_ ?_ hC eW26_17_mod mW26_17_lt
  · simp only [lhsW26_17, D17_MF, D17_A14, D17_B14, FFphi17, FGphi17, D17Z,
      ModularForm.qExpansion_mcast, qExpansion_mulN, qExpansion_addN, qExpansion_smulN,
      ← map_e4Z 17, ← map_e14_2_17Z, ← map_e8_8_17Z, ← map_e2_14_17Z, ← map_fZ, ← map_gZ,
      ← map_phiZ, ← map_hintZ, map_mul, map_add, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]
  · simp only [rhsW26_17, N17_MF, N17_A14, N17_B14, FFphi17, FGphi17, N17Z,
      ModularForm.qExpansion_mcast, qExpansion_mulN, qExpansion_addN, qExpansion_smulN,
      ← map_e4NZ 17, ← map_e14_2_17Z, ← map_e8_8_17Z, ← map_e2_14_17Z, ← map_fZ, ← map_gZ,
      ← map_phiZ, ← map_hintZ, map_mul, map_add, PowerSeries.map_C]
    simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]

private theorem D17_MF_apply (τ : ℍ) :
    D17_MF τ =
      e14_2_17 τ * (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) +
      e8_8_17 τ * (88 * (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) +
        (-18) * (fMF gA gB τ * gMF gA gB P17 τ * phiMF gA gB τ) +
        (-4) * hMF gA gB P17 τ) +
      e2_14_17 τ * (2111 * (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) +
        (-950) * (fMF gA gB τ * gMF gA gB P17 τ * phiMF gA gB τ) +
        (-268) * hMF gA gB P17 τ) := rfl

private theorem N17_MF_apply (τ : ℍ) :
    N17_MF τ =
      e14_2_17 τ * (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) +
      e8_8_17 τ * ((-4592) * (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) +
        1302 * (fMF gA gB τ * gMF gA gB P17 τ * phiMF gA gB τ) +
        (-244) * hMF gA gB P17 τ) +
      e2_14_17 τ * (34391 * (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) +
        245650 * (fMF gA gB τ * gMF gA gB P17 τ * phiMF gA gB τ) +
        19652 * hMF gA gB P17 τ) := rfl

private theorem sturmW22_17_apply (τ : ℍ) :
    (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) * e14_2_17 τ =
      (gMF gA gB P17 τ * gMF gA gB P17 τ * phiMF gA gB τ +
        18 * (fMF gA gB τ * gMF gA gB P17 τ * phiMF gA gB τ) +
        (-39) * (fMF gA gB τ * fMF gA gB τ * phiMF gA gB τ) +
        8 * hMF gA gB P17 τ) * e8_8_17 τ :=
  congrArg (fun f : ModularForm (Γ0 17) 22 ↦ f τ) sturmW22_17

private theorem sturmW26_17_apply (τ : ℍ) :
    ModularForm.E₄ τ * D17_MF τ = ModularForm.E₄ (scaleGL 17 • τ) * N17_MF τ := by
  have h := congrArg (fun f : ModularForm (Γ0 17) 26 ↦ f τ) sturmW26_17
  change e4Form 17 τ * D17_MF τ = e4NForm 17 τ * N17_MF τ at h
  rwa [e4Form_apply, e4NForm_apply] at h

end ModularIdentities17

/-! ## Exact Bézout elimination and CM evaluation at `tau17Neg2` -/

private theorem cm_algebra_17 {s x y : ℂ} (hs : s ^ 2 = -2)
    (hCurve : y ^ 2 + x * y + y - (x ^ 3 - x ^ 2 - x - 14) = 0)
    (hU : 8 * y - (-10 - 38 * s - 22 * x - x ^ 2) = 0)
    (hLin : (-26 + 59 * s) + (38 + 7 * s) * x + (8 + 5 * s) * y = 0) :
    x = -s ∧ y = -1 - 2 * s := by
  have hf1 : (-1972 + 456 * s) + (248 + 1368 * s) * x + (384 + 76 * s) * x ^ 2 -
      28 * x ^ 3 + x ^ 4 = 0 := by
    linear_combination
      64 * hCurve - (8 * y + (-10 - 38 * s - 22 * x - x ^ 2) + 8 * x + 8) * hU - 1444 * hs
  have hf2 : (92 + 118 * s) + (128 - 54 * s) * x + (-8 - 5 * s) * x ^ 2 = 0 := by
    linear_combination 8 * hLin - (8 + 5 * s) * hU + 190 * hs
  have hxD : (338957696 : ℂ) * (x + s) = 0 := by
    linear_combination
      ((58094 - 11500 * s : ℂ)) * hf1 +
      (((2147084 + 396010 * s) + (-135976 + 50846 * s) * x + (3068 - 3355 * s) * x ^ 2) : ℂ) * hf2 -
      ((41485180 - 31116712 * x - 5995624 * x ^ 2 - 73060 * x ^ 3 + 16775 * x ^ 4) : ℂ) * hs
  have hx : x + s = 0 := by linear_combination hxD / 338957696
  refine ⟨by linear_combination hx, ?_⟩
  have hy8 : 8 * (y - (-1 - 2 * s)) = 0 := by
    linear_combination hU - (22 + x - s) * hx - hs
  linear_combination hy8 / 8

/-- **Exact CM evaluation of `bridge17` at `tau17Neg2`**:
`bridge17.x tau17Neg2 = −i√2` and `bridge17.y tau17Neg2 = −1 − 2i√2`. -/
theorem bridge17_xy_tau17Neg2 :
    bridge17.x tau17Neg2 = -s2C ∧ bridge17.y tau17Neg2 = -1 - 2 * s2C := by
  set x := bridge17.x tau17Neg2
  set y := bridge17.y tau17Neg2
  set φ := phiMF gA gB tau17Neg2
  set F := fMF gA gB tau17Neg2
  set G := gMF gA gB P17 tau17Neg2
  set H := hMF gA gB P17 tau17Neg2
  have hφ0 : φ ≠ 0 := phiMF17_tau17Neg2_ne_zero
  have hF0 : F ≠ 0 := by
    change φ * (φ * φ) ≠ 0
    exact mul_ne_zero hφ0 (mul_ne_zero hφ0 hφ0)
  have hlift := eich_notMem_lattice genusOne17 tau17Neg2
  have hG_eq : G = F * x := hlift.2.1.symm
  have hH_eq : 2 * H = F ^ 2 * φ * (2 * y + x + 1) := by
    have h := hlift.2.2
    have hydef : ℘'[periodPair E17Q] (eich data17 tau17Neg2) = 2 * y + x + 1 := by
      change ℘'[periodPair E17Q] (eich data17 tau17Neg2) =
        2 * ((℘'[periodPair E17Q] (eich data17 tau17Neg2) -
          (E17Q.a₁ : ℂ) * x - (E17Q.a₃ : ℂ)) / 2) + x + 1
      have ha1 : (E17Q.a₁ : ℂ) = 1 := by simp [E17Q, curve17a1]
      have ha3 : (E17Q.a₃ : ℂ) = 1 := by simp [E17Q, curve17a1]
      rw [ha1, ha3]; ring
    rw [hydef] at h
    exact h.symm
  have hCurve : y ^ 2 + x * y + y - (x ^ 3 - x ^ 2 - x - 14) = 0 := by
    have heq : (E17Q⁄ℂ).toAffine.Equation x y := equation_bridge genusOne17 tau17Neg2
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      WeierstrassCurve.toAffine] at heq
    norm_num [curve17a1] at heq
    linear_combination heq
  have hU : 8 * y - (-10 - 38 * s2C - 22 * x - x ^ 2) = 0 := by
    have h22 := sturmW22_17_apply tau17Neg2
    change (F * F * φ) * e14_2_17 tau17Neg2 =
      (G * G * φ + 18 * (F * G * φ) + (-39) * (F * F * φ) + 8 * H) * e8_8_17 tau17Neg2 at h22
    rw [e14_2_eq_u17_mul_e8_8] at h22
    have hfac : F ^ 2 * φ * e8_8_17 tau17Neg2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hF0) hφ0) (e8_8_17_ne_zero tau17Neg2)
    apply mul_left_cancel₀ hfac
    rw [mul_zero]
    linear_combination -h22 -
      e8_8_17 tau17Neg2 * ((G * φ + F * x * φ + 18 * F * φ) * hG_eq + 4 * hH_eq)
  have hLin : (-26 + 59 * s2C) + (38 + 7 * s2C) * x + (8 + 5 * s2C) * y = 0 := by
    have h26 := sturmW26_17_apply tau17Neg2
    rw [D17_MF_apply, N17_MF_apply, E₄_tau17Neg2, E₄_scale17_tau17Neg2] at h26
    have hD : 4913 * D17_MF tau17Neg2 =
        F ^ 2 * φ * e8_8_17 tau17Neg2 *
          (4913 * (-45 - 38 * s2C) +
           4913 * (88 - 18 * x - 2 * (2 * y + x + 1)) +
           (-45 + 38 * s2C) * (2111 - 950 * x - 134 * (2 * y + x + 1))) := by
      rw [D17_MF_apply]
      change 4913 * (e14_2_17 tau17Neg2 * (F * F * φ) +
        e8_8_17 tau17Neg2 * (88 * (F * F * φ) + (-18) * (F * G * φ) + (-4) * H) +
        e2_14_17 tau17Neg2 * (2111 * (F * F * φ) + (-950) * (F * G * φ) + (-268) * H)) = _
      have h142 := e14_2_eq_u17_mul_e8_8
      have h214 := e2_14_eq_u17inv_mul_e8_8
      rw [hG_eq]
      linear_combination
        4913 * (F * F * φ) * h142 +
        (2111 * (F * F * φ) - 950 * (F * (F * x) * φ) - 268 * H) * h214 -
        (9826 * e8_8_17 tau17Neg2 + 134 * (-45 + 38 * s2C) * e8_8_17 tau17Neg2) * hH_eq
    have hN : 4913 * N17_MF tau17Neg2 =
        F ^ 2 * φ * e8_8_17 tau17Neg2 *
          (4913 * (-45 - 38 * s2C) +
           4913 * (-4592 + 1302 * x - 122 * (2 * y + x + 1)) +
           (-45 + 38 * s2C) * (34391 + 245650 * x + 9826 * (2 * y + x + 1))) := by
      rw [N17_MF_apply]
      change 4913 * (e14_2_17 tau17Neg2 * (F * F * φ) +
        e8_8_17 tau17Neg2 * ((-4592) * (F * F * φ) + 1302 * (F * G * φ) + (-244) * H) +
        e2_14_17 tau17Neg2 * (34391 * (F * F * φ) + 245650 * (F * G * φ) + 19652 * H)) = _
      have h142 := e14_2_eq_u17_mul_e8_8
      have h214 := e2_14_eq_u17inv_mul_e8_8
      rw [hG_eq]
      linear_combination
        4913 * (F * F * φ) * h142 +
        (34391 * (F * F * φ) + 245650 * (F * (F * x) * φ) + 19652 * H) * h214 -
        (599386 * e8_8_17 tau17Neg2 - 9826 * (-45 + 38 * s2C) * e8_8_17 tau17Neg2) * hH_eq
    have h26' : (-287 - 24 * s2C) * ModularForm.E₄ tau0Neg2 * (4913 * D17_MF tau17Neg2) =
        ModularForm.E₄ tau0Neg2 * (4913 * N17_MF tau17Neg2) := by
      rw [D17_MF_apply, N17_MF_apply]
      linear_combination 4913 * h26
    rw [hD, hN] at h26'
    have hfac : 471648 * (F ^ 2 * φ * e8_8_17 tau17Neg2 * ModularForm.E₄ tau0Neg2) ≠ 0 :=
      mul_ne_zero (by norm_num)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hF0) hφ0) (e8_8_17_ne_zero tau17Neg2))
          E₄_tau0Neg2_ne_zero)
    apply mul_left_cancel₀ hfac
    rw [mul_zero]
    linear_combination h26' -
      (F ^ 2 * φ * e8_8_17 tau17Neg2 * ModularForm.E₄ tau0Neg2) *
        (2677632 + 988608 * x + 244416 * y) * s2C_sq
  exact cm_algebra_17 s2C_sq hCurve hU hLin

theorem mapPointKToC_yK17 :
    mapPointKToC E17Q Kneg2 ιKneg2 yK17 = bridge17.pointC tau17Neg2 := by
  rw [yK17]
  refine mapPointKToC_some_eq_pointC E17Q bridge17 Kneg2 ιKneg2 ?_ ?_
  · rw [bridge17_xy_tau17Neg2.1, map_neg, ιKneg2_omega]
  · rw [bridge17_xy_tau17Neg2.2, map_sub, map_neg, map_one, map_mul, map_ofNat, ιKneg2_omega]

private theorem fricke17_T₀ : fricke17.T₀ = T17 := rfl

private theorem nonsingular_yK17Conj :
    (E17Q⁄Kneg2).toAffine.Nonsingular (QuadraticAlgebra.omega : Kneg2)
      (-1 + 2 * (QuadraticAlgebra.omega : Kneg2)) := by
  have hω : (QuadraticAlgebra.omega : Kneg2) ^ 2 = -2 := TauTrack.Index11.omega_sq_neg2
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    WeierstrassCurve.toAffine]
  refine ⟨?_, Or.inr ?_⟩
  · norm_num [curve17a1]
    linear_combination (-QuadraticAlgebra.omega + 7) * hω
  · intro h
    have h' : (-1 + 5 * (QuadraticAlgebra.omega : Kneg2)) = 0 := by
      norm_num [curve17a1] at h
      linear_combination h
    have hre : (ιKneg2 (-1 + 5 * (QuadraticAlgebra.omega : Kneg2))).re = 0 := by
      rw [h', map_zero, Complex.zero_re]
    simp [ιKneg2_omega, s2C, map_ofNat] at hre

private def yK17Conj : (E17Q⁄Kneg2).toAffine.Point :=
  .some (QuadraticAlgebra.omega : Kneg2) (-1 + 2 * (QuadraticAlgebra.omega : Kneg2))
    nonsingular_yK17Conj

private theorem yK17_add_conj :
    yK17 + yK17Conj =
      Affine.Point.mapAlong (algebraMap ℚ Kneg2) (algebraMap ℚ Kneg2).injective T17 := by
  have hω0 : (QuadraticAlgebra.omega : Kneg2) ≠ 0 := by
    intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him
  have hXne : -(QuadraticAlgebra.omega : Kneg2) ≠ (QuadraticAlgebra.omega : Kneg2) := by
    intro h; apply hω0; linear_combination -h / 2
  have hsl : (E17Q⁄Kneg2).toAffine.slope (-(QuadraticAlgebra.omega : Kneg2))
      (QuadraticAlgebra.omega : Kneg2) (-1 - 2 * (QuadraticAlgebra.omega : Kneg2))
      (-1 + 2 * (QuadraticAlgebra.omega : Kneg2)) = 2 := by
    rw [Affine.slope_of_X_ne hXne]
    have hden : -(QuadraticAlgebra.omega : Kneg2) - (QuadraticAlgebra.omega : Kneg2) ≠ 0 :=
      sub_ne_zero.mpr hXne
    rw [div_eq_iff hden]; ring
  have ha1 : (E17Q⁄Kneg2).toAffine.a₁ = 1 := by
    simp [E17Q, curve17a1, WeierstrassCurve.baseChange]
  have ha2 : (E17Q⁄Kneg2).toAffine.a₂ = -1 := by
    simp [E17Q, curve17a1, WeierstrassCurve.baseChange]
  have ha3 : (E17Q⁄Kneg2).toAffine.a₃ = 1 := by
    simp [E17Q, curve17a1, WeierstrassCurve.baseChange]
  rw [yK17, yK17Conj, T17, Affine.Point.add_of_X_ne hXne, Affine.Point.mapAlong_some]
  congr 1
  · rw [Affine.addX, hsl, ha1, ha2]; norm_num
  · rw [Affine.addY, Affine.negY, Affine.negAddY, Affine.addX, hsl, ha1, ha2, ha3]
    norm_num; ring

theorem hconj_tau17Neg2 :
    conjPointC E17Q (bridge17.pointC tau17Neg2) =
      (-1 : ℤ) • bridge17.pointC tau17Neg2 + ratPointC E17Q fricke17.T₀ := by
  rw [fricke17_T₀, neg_one_zsmul]
  apply eq_neg_add_of_add_eq
  have hmap := congrArg (mapPointKToC E17Q Kneg2 ιKneg2) yK17_add_conj
  rw [map_add, mapPointKToC_yK17] at hmap
  have h2 : mapPointKToC E17Q Kneg2 ιKneg2 yK17Conj =
      conjPointC E17Q (bridge17.pointC tau17Neg2) := by
    rw [← mapPointKToC_yK17, yK17, yK17Conj]
    obtain ⟨_, hP⟩ := mapPointKToC_some E17Q Kneg2 ιKneg2 nonsingular_yK17
    obtain ⟨_, hPc⟩ := mapPointKToC_some E17Q Kneg2 ιKneg2 nonsingular_yK17Conj
    rw [hP, hPc, conjPointC_some]
    congr 1
    · simp [ιKneg2_omega, s2C]
    · simp [ιKneg2_omega, s2C, map_ofNat]
  have hT : mapPointKToC E17Q Kneg2 ιKneg2
      (Affine.Point.mapAlong (algebraMap ℚ Kneg2) (algebraMap ℚ Kneg2).injective T17) =
      ratPointC E17Q T17 := by
    rw [T17, Affine.Point.mapAlong_some]
    have hnsTK : (E17Q⁄Kneg2).toAffine.Nonsingular (algebraMap ℚ Kneg2 ((7 : ℤ) : ℚ))
        (algebraMap ℚ Kneg2 ((-21 : ℤ) : ℚ)) :=
      (Affine.map_nonsingular E17Q.toAffine (algebraMap ℚ Kneg2).injective
        ((7 : ℤ) : ℚ) ((-21 : ℤ) : ℚ)).mpr nonsingular_T17
    obtain ⟨_, hTK⟩ := mapPointKToC_some E17Q Kneg2 ιKneg2 hnsTK
    change mapPointKToC E17Q Kneg2 ιKneg2 (.some _ _ hnsTK) = _
    rw [hTK, ratPointC, Affine.Point.mapAlong_some]
    congr 1 <;> (norm_num; exact map_ofNat _ _)
  rw [h2, hT] at hmap
  exact hmap

/-! ## Headline class-number-one base and Heegner system for `17a1` over `ℚ(√−2)` -/

/-- **Class-number-one Heegner base data** for `17a1` over `Kneg2 = ℚ(√−2)` with explicit
base point `yK17 = (−ω, −1 − 2ω)`. -/
def heegnerBaseOne17 : HeegnerBaseOne bridge17 fricke17 Kneg2 finrank_Kneg2 where
  hdiscr := hdiscr_Kneg2
  hCl := hCl_Kneg2
  H := H17Neg2
  hmul := H17Neg2_mul
  hne := H17Neg2_ne
  ιK := ιKneg2
  τ₁ := tau17Neg2
  yK := yK17
  hyK_C := mapPointKToC_yK17
  hlat_top := hlat_top_17
  hlat_bot := hlat_bot_17
  hconj_τ₁ := hconj_tau17Neg2

/-- The finite set of excluded rational primes for the class-number-one Heegner system of `17a1`
over `ℚ(√−2)`: `{2, 17}` together with `baseOneSmallPrimes 17 Kneg2`. -/
def badPrimes17Base : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  badPrimes17 ∪ baseOneSmallPrimes 17 Kneg2

theorem finite_badPrimes17Base : badPrimes17Base.Finite :=
  finite_badPrimes17.union (finite_baseOneSmallPrimes 17 Kneg2)

theorem hasGoodReductionAt_E17Q_of_not_mem_base (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes17Base) : HasGoodReductionAt E17Q v :=
  hasGoodReductionAt_E17Q_of_not_mem v (fun h ↦ hv (Or.inl h))

theorem not_dvd_two_of_not_mem_badPrimes17Base (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes17Base) :
    ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (2 : ℤ)) := by
  intro hdvd
  have hq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime :=
    (Rat.HeightOneSpectrum.primesEquiv v).2
  have hnat : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ 2 := Int.ofNat_dvd.mp hdvd
  exact prime_ne_two_of_not_mem_badPrimes17 (fun h ↦ hv (Or.inl h))
    ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hnat)

/-- **Unconditional class-number-one `RingClassHeegnerPoints` system** for `17a1` over
`Kneg2 = ℚ(√−2)`, with explicit base point `yK17 = (−ω, −1 − 2ω)` and Fricke sign `−1`. -/
def ringClassHeegnerPoints17Base
    (σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ)
    (p : ℕ) [Fact p.Prime] :
    RingClassHeegnerPoints finrank_Kneg2 hdiscr_Kneg2 σ₀ E17Q p badPrimes17Base
      hasGoodReductionAt_E17Q_of_not_mem_base (-1) yK17 :=
  ringClassHeegnerPointsOfBaseAway bridge17 fricke17 finrank_Kneg2 heegnerBaseOne17
    (M := 2) (by norm_num) isGamma0Fn_away2_bridge17_x isGamma0Fn_away2_bridge17_y
    Set.subset_union_right not_dvd_two_of_not_mem_badPrimes17Base σ₀
    hasGoodReductionAt_E17Q_of_not_mem_base
    (fun q τ ↦ hecke17 q.1.v (fun h ↦ q.2 (Or.inl h)) τ)

end TauTrack.HeegnerBridge.Instances
