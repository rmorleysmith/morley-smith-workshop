/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Heegner.ModularPolynomialKronecker
public import TauTrack.HeegnerBridge.Instances.BaseOneModularCert
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.Geometry.Hodge.Morphism
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.Degeneracy
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.BSDLadder.KroneckerCert
import all TauTrack.BSDLadder.X0ThirtySevenShells
import all TauTrack.BSDLadder.X0ThreeEightyNineShells
import all TauTrack.Heegner.ModularPolynomialKronecker
import all TauTrack.HeegnerBridge.Instances.BaseOneModularCert
import all TauTrack.LevelEleven.Integral
import all TauTrack.Siegel.Form

/-!
# Explicit formula for the level-2 modular polynomial `Φ₂(X, Y)`

Proves the classical formula for `TauTrack.Heegner.ModularPolynomial.modularPoly 2`:
```
Φ₂(X, Y) = Y³ + (-X² + 1488 X - 162000) Y²
              + (1488 X² + 40773375 X + 8748000000) Y
              + (X³ - 162000 X² + 8748000000 X - 157464000000000)
```
and its rational lift `phiTwoQ`.

## Method

1. **Weight-12 `Γ₀(2)` identity** (`sturm12_gamma0_two`):
   `η(z)⁸ η(2z)⁸ · E₄(z) = Δ(z) + 256 · Δ(2z)` in `M₁₂(Γ₀(2))`, proved by Sturm's bound
   `⌊12 · 3 / 12⌋ = 3` (four `q`-coefficients: `0, 1, 232, 252`).
2. **Genus-0 Hauptmodul parametrisation** (`j_eq_t2`, `j_two_eq_t2`):
   with `t(τ) = Δ(τ) / Δ(2τ)` (`t(τ) · t(-1/(2τ)) = 4096` from `S ∈ SL₂(ℤ)`), cubing the
   weight-12 identity yields `j(τ) = (t + 256)³ / t²`, and applying `τ ↦ -1/(2τ)` yields
   `j(2τ) = (t + 16)³ / t`.
3. **Vanishing on the `2`-isogeny orbit** (`eval_phiTwo_j_two`, `eval_phiTwo_j_primitiveReps`):
   substituting `(t + 256)³ / t²` and `(t + 16)³ / t` into `phiTwo` closes by `field_simp; ring`;
   symmetry of `phiTwo` and `SL₂(ℤ)`-invariance of `j` extend vanishing to `j(τ/2)` and
   `j((τ+1)/2)`.
4. **Identification** (`modularPoly_two_eq`):
   along `τ = i y` as `y → ∞`, `q(τ) j(τ) → 1` shows the three roots `j(2 i y)`, `j(i y / 2)`,
   `j((i y + 1) / 2)` are pairwise distinct and `‖j(i y)‖ → ∞`, forcing `modularPoly 2 = phiTwo`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Filter ModularForm Polynomial CongruenceSubgroup Matrix.SpecialLinearGroup Topology
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.ModularPolynomial TauTrack.HeegnerBridge.Instances
open scoped MatrixGroups

noncomputable section

namespace TauTrack.HeegnerDenom

private theorem fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two

/-! ## Explicit definition of `Φ₂` over `ℤ` and `ℚ` -/

/-- The classical level-2 modular polynomial `Φ₂(X, Y) ∈ (ℤ[X])[Y]`. -/
def phiTwo : (ℤ[X])[X] :=
  X ^ 3 +
    C (-(X ^ 2) + C 1488 * X - C 162000) * X ^ 2 +
    C (C 1488 * X ^ 2 + C 40773375 * X + C 8748000000) * X +
    C (X ^ 3 - C 162000 * X ^ 2 + C 8748000000 * X - C 157464000000000)

/-- The level-2 modular polynomial `Φ₂(X, Y)` lifted to `(ℚ[X])[Y]`. -/
def phiTwoQ : (ℚ[X])[X] :=
  X ^ 3 +
    C (-(X ^ 2) + C 1488 * X - C 162000) * X ^ 2 +
    C (C 1488 * X ^ 2 + C 40773375 * X + C 8748000000) * X +
    C (X ^ 3 - C 162000 * X ^ 2 + C 8748000000 * X - C 157464000000000)

theorem phiTwo_map_rat :
    phiTwo.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) = phiTwoQ := by
  simp only [phiTwo, phiTwoQ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_X, Polynomial.map_C,
    Polynomial.coe_mapRingHom, Polynomial.map_ofNat, map_ofNat]

theorem phiTwo_eval₂ {R : Type*} [CommRing R] (x y : R) :
    phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) x) y =
      y ^ 3 + (-x ^ 2 + 1488 * x - 162000) * y ^ 2 +
        (1488 * x ^ 2 + 40773375 * x + 8748000000) * y +
        (x ^ 3 - 162000 * x ^ 2 + 8748000000 * x - 157464000000000) := by
  simp only [phiTwo, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_neg, Polynomial.eval₂_ofNat, map_ofNat]

theorem phiTwo_eval₂_symm {R : Type*} [CommRing R] (x y : R) :
    phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) x) y =
      phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom R) y) x := by
  rw [phiTwo_eval₂, phiTwo_eval₂]
  ring

private theorem monic_X_cube_add_quad {R : Type*} [CommRing R] (a b c : R) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c : R[X]).Monic := by
  rw [add_assoc, add_assoc]
  refine Polynomial.monic_X_pow_add ?_
  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact (Polynomial.degree_C_mul_X_pow_le 2 a).trans_lt (WithBot.coe_lt_coe.mpr (by omega))
  · refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · have h1 : (C b * X : R[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
        simpa [pow_one] using Polynomial.degree_C_mul_X_pow_le 1 b
      exact h1.trans_lt (WithBot.coe_lt_coe.mpr (by omega))
    · exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))

private theorem natDegree_X_cube_add_quad {R : Type*} [CommRing R] [Nontrivial R] (a b c : R) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c : R[X]).natDegree = 3 := by
  rw [add_assoc, add_assoc]
  have hdeg : (C a * X ^ 2 + (C b * X + C c) : R[X]).natDegree < (X ^ 3 : R[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_X_pow_le a 2).trans_lt (by omega)
    · refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · have h1 : (C b * X : R[X]).natDegree ≤ 1 := by
          simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1
        exact h1.trans_lt (by omega)
      · rw [Polynomial.natDegree_C]; omega
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]

theorem phiTwo_monic_map {R : Type*} [CommRing R] (f : ℤ[X] →+* R) :
    (phiTwo.map f).Monic := by
  simp only [phiTwo, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  exact monic_X_cube_add_quad _ _ _

theorem phiTwo_natDegree_map {R : Type*} [CommRing R] [Nontrivial R] (f : ℤ[X] →+* R) :
    (phiTwo.map f).natDegree = 3 := by
  simp only [phiTwo, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  exact natDegree_X_cube_add_quad _ _ _

/-! ## Step 1: Weight-12 `Γ₀(2)` identity `η(z)⁸ η(2z)⁸ E₄(z) = Δ(z) + 256 Δ(2z)` -/

section Weight12Gamma0Two

private abbrev Γ₂ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 2).map (mapGL ℝ)

private def eta88Form : ModularForm Γ₂ 8 :=
  ModularForm.mcast (by norm_num)
    (etaTwoForm 2 8 8 (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ⟨4, by norm_num⟩
      ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩)

private theorem Γ₂_le_SL : Γ₂ ≤ (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range :=
  fun _ ⟨γ, _, hγ⟩ ↦ ⟨γ, hγ⟩

private def deltaForm2 : ModularForm Γ₂ 12 :=
  ModularForm.restrict Γ₂_le_SL (CuspForm.toModularFormₗ CuspForm.discriminant)

private def delta2Form2 : ModularForm Γ₂ 12 :=
  TauCeti.ModularForm.levelRaise 2 (Γ0_le_conjAct_scaleGL_SL 2)
    (CuspForm.toModularFormₗ CuspForm.discriminant)

def lhs12 : ModularForm Γ₂ 12 :=
  ModularForm.mcast (by norm_num) (eta88Form.mul (e4Form 2))

def rhs12 : ModularForm Γ₂ 12 :=
  deltaForm2 + (256 : ℂ) • delta2Form2

private theorem discriminant_eq_eta_pow24 (τ : ℍ) :
    ModularForm.discriminant τ = ModularForm.eta (τ : ℂ) ^ 24 :=
  rfl

private theorem qExpansion_deltaForm2 :
    PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24) = qExpansion 1 deltaForm2 := by
  have hrep : TauTrack.Rep
      (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24)
      (fun q ↦ q ^ 1 * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24) :=
    (TauTrack.Rep.var.pow (by norm_num : (1 : ℕ) ≠ 0)).mul
      (TauTrack.Rep.euler.pow (by norm_num : (24 : ℕ) ≠ 0))
  have hprod : ∀ τ : ℍ, deltaForm2 τ = Function.Periodic.qParam 1 (τ : ℂ) ^ 1 *
      (∏' n : ℕ, (1 - Function.Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ 24 := by
    intro τ
    change (CuspForm.toModularFormₗ CuspForm.discriminant) τ = _
    rw [CuspForm.toModularFormₗ_apply, CuspForm.coe_discriminant,
      TauCeti.ModularForm.discriminant_eq_qParam_mul_tprod_pow, pow_one]
  ext n
  rw [PowerSeries.coeff_map]
  refine UpperHalfPlane.qExpansion_coeff_unique (f := deltaForm2)
    (c := fun k ↦ ((PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24).coeff k : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero deltaForm2 zero_lt_one
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2)) (fun τ ↦ ?_) n
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := hrep _ hq
  beta_reduce at he
  rw [hprod, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

private theorem one_mem_strictPeriods_SL' :
    (1 : ℝ) ∈ ((mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  have h := TauCeti.one_mem_strictPeriods_Gamma0_map 1
  have hsub : (Gamma0 1).map (mapGL ℝ) = (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range := by
    ext g
    simp [CongruenceSubgroup.Gamma0, Subsingleton.elim _ (0 : ZMod 1)]
  rwa [hsub] at h

private theorem qExpansion_delta2Form2 :
    PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.X ^ 2 * PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 24) =
      qExpansion 1 delta2Form2 := by
  have hqΔ : qExpansion 1 (CuspForm.toModularFormₗ CuspForm.discriminant) =
      PowerSeries.map (Int.castRingHom ℂ)
        (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24) := by
    have hcoe : (⇑(CuspForm.toModularFormₗ CuspForm.discriminant) : ℍ → ℂ) = (deltaForm2 : ℍ → ℂ) := rfl
    rw [congrArg (qExpansion 1) hcoe]
    exact qExpansion_deltaForm2.symm
  have hexp : PowerSeries.expand 2 (by norm_num)
      (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24) =
      PowerSeries.X ^ 2 * PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 24 := by
    rw [map_mul, map_pow, map_pow, PowerSeries.expand_X, pow_one]
  rw [delta2Form2, TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL',
    hqΔ, ← PowerSeries.map_expand, hexp]

private theorem qExpansion_lhs12 :
    PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ 2 8 8 1 * e4Z) = qExpansion 1 lhs12 := by
  have heta : PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ 2 8 8 1) = qExpansion 1 eta88Form := by
    rw [eta88Form, ModularForm.qExpansion_mcast]
    exact map_etaTwoZ 2 8 8 (by norm_num) (by norm_num) ⟨4, by norm_num⟩ ⟨4, by norm_num⟩
      ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩
  have he4 : PowerSeries.map (Int.castRingHom ℂ) e4Z = qExpansion 1 (e4Form 2) :=
    map_e4Z 2
  rw [lhs12, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
    ← heta, ← he4, map_mul]

private theorem qExpansion_rhs12 :
    PowerSeries.map (Int.castRingHom ℂ)
      (PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24 +
        PowerSeries.C 256 * (PowerSeries.X ^ 2 *
          PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 24)) =
      qExpansion 1 rhs12 := by
  rw [rhs12, FunLike.coe_add,
    ModularForm.qExpansion_add one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
      deltaForm2 ((256 : ℂ) • delta2Form2),
    FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2)
      (256 : ℂ) delta2Form2,
    ← qExpansion_deltaForm2, ← qExpansion_delta2Form2, map_add]
  congr 1
  rw [map_mul, PowerSeries.map_C]
  have h256 : (Int.castRingHom ℂ) 256 = (256 : ℂ) := by norm_num
  rw [h256, PowerSeries.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private abbrev B12 : ℤ := 10 ^ 12

private theorem cert_mod {B : ℤ} {N : ℕ} {A : PowerSeries ℤ} {e m : ℤ}
    (h : TauTrack.BSDLadder.Kronecker.Cert B N A e m) :
    TauTrack.BSDLadder.Kronecker.Cert B N A (e % B ^ (N + 1)) m :=
  ⟨h.1.trans (Int.mod_modEq e _).symm, h.2⟩

private theorem agreeZ_pent3 :
    TauTrack.BSDLadder.X0ThreeEightyNine.AgreeTo 3 (PowerSeries.pentagonalSeries ℤ)
      (TauTrack.BSDLadder.X0ThirtySeven.zT [1, -1, -1, 0]) := by
  intro n hn
  rw [agreeZ_pent46 n (by omega)]
  interval_cases n <;> decide

/-- **Weight-12 `Γ₀(2)` identity**: `η(z)⁸ η(2z)⁸ · E₄(z) = Δ(z) + 256 · Δ(2z)` in `M₁₂(Γ₀(2))`. -/
theorem sturm12_gamma0_two : lhs12 = rhs12 := by
  have cP := cert_of_agreeZ B12 agreeZ_pent3 (by decide)
  have hP2_ag := agreeZ_expand (N := 2) (K := 3) (by norm_num) agreeZ_pent3
  have cP2 := cert_of_agreeZ B12 hP2_ag (length_expandList 2 4 _)
  have cE4 := cert_of_agreeZ B12 (agreeZ_e4 3) (by decide)
  have cP8 := cert_mod (cert_pow cP 8)
  have cP2_8 := cert_mod (cert_pow cP2 8)
  have cEta88 := cert_mod (cert_X_pow_mul 1 (cP8.mul cP2_8))
  have cLHS := cert_mod (cEta88.mul cE4)
  have cP24 := cert_mod ((cP8.mul cP8).mul cP8)
  have hP24_eq : PowerSeries.pentagonalSeries ℤ ^ 8 * PowerSeries.pentagonalSeries ℤ ^ 8 *
      PowerSeries.pentagonalSeries ℤ ^ 8 = PowerSeries.pentagonalSeries ℤ ^ 24 := by ring
  rw [hP24_eq] at cP24
  have cD1 := cert_mod (cert_X_pow_mul 1 cP24)
  have cP2_24 := cert_mod ((cP2_8.mul cP2_8).mul cP2_8)
  have hP2_24_eq : PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 8 *
      PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 8 *
      PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 8 =
      PowerSeries.expand 2 (by norm_num) (PowerSeries.pentagonalSeries ℤ) ^ 24 := by ring
  rw [hP2_24_eq] at cP2_24
  have cD2 := cert_mod ((cert_X_pow_mul 2 cP2_24).C_mul 256)
  have cDiff := cLHS.sub (cD1.add cD2)
  exact modularForm_eq_of_cert Nat.prime_two (K := 3) (by norm_num)
    qExpansion_lhs12 qExpansion_rhs12 cDiff (by decide) (by decide)

theorem apply_sturm12_gamma0_two (τ : ℍ) :
    ModularForm.eta (τ : ℂ) ^ 8 * ModularForm.eta (2 * (τ : ℂ)) ^ 8 * ModularForm.E₄ τ =
      ModularForm.discriminant τ + 256 * ModularForm.discriminant (scaleGL 2 • τ) := by
  have h := congrArg (fun M : ModularForm Γ₂ 12 ↦ M τ) sturm12_gamma0_two
  have h88 : eta88Form τ = ModularForm.eta (τ : ℂ) ^ 8 * ModularForm.eta (2 * (τ : ℂ)) ^ 8 := by
    have h1 := etaTwoForm_apply 2 8 8 (by norm_num) (by norm_num) ⟨4, by norm_num⟩
      ⟨4, by norm_num⟩ ⟨4, by norm_num⟩ ⟨1, by norm_num⟩ ⟨1, by norm_num⟩ τ
    simpa [eta88Form] using h1
  have hl : lhs12 τ =
      ModularForm.eta (τ : ℂ) ^ 8 * ModularForm.eta (2 * (τ : ℂ)) ^ 8 * ModularForm.E₄ τ := by
    change eta88Form τ * e4Form 2 τ = _
    rw [h88, e4Form_apply]
  have hr : rhs12 τ =
      ModularForm.discriminant τ + 256 * ModularForm.discriminant (scaleGL 2 • τ) := by
    change deltaForm2 τ + 256 * delta2Form2 τ = _
    have h1 : deltaForm2 τ = ModularForm.discriminant τ := by
      change (CuspForm.toModularFormₗ CuspForm.discriminant) τ = _
      rw [CuspForm.toModularFormₗ_apply, CuspForm.coe_discriminant]
    have h2 : delta2Form2 τ = ModularForm.discriminant (scaleGL 2 • τ) := by
      rw [delta2Form2, TauCeti.ModularForm.levelRaise_apply, CuspForm.toModularFormₗ_apply,
        CuspForm.coe_discriminant]
    rw [h1, h2]
  rw [← hl, ← hr]
  exact h

end Weight12Gamma0Two

/-! ## Step 2: Genus-0 Hauptmodul parametrisation of `(j(τ), j(2τ))` -/

section Hauptmodul

/-- The level-2 Hauptmodul `t₂(τ) = Δ(τ) / Δ(2τ)`. -/
def haupt2 (τ : ℍ) : ℂ :=
  ModularForm.discriminant τ / ModularForm.discriminant (scaleGL 2 • τ)

theorem haupt2_ne_zero (τ : ℍ) : haupt2 τ ≠ 0 :=
  div_ne_zero (ModularForm.discriminant_ne_zero τ)
    (ModularForm.discriminant_ne_zero (scaleGL 2 • τ))

private theorem discriminant_S_smul (τ : ℍ) :
    ModularForm.discriminant (ModularGroup.S • τ) = (τ : ℂ) ^ 12 * ModularForm.discriminant τ := by
  have h := (CuspForm.toModularFormₗ CuspForm.discriminant).slash_action_eq'
    (mapGL ℝ ModularGroup.S) ⟨ModularGroup.S, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h
  have h2 := congrFun h τ
  rw [ModularForm.SL_slash_apply] at h2
  change ModularForm.discriminant (ModularGroup.S • τ) * denom ModularGroup.S τ ^ (-12 : ℤ) =
    ModularForm.discriminant τ at h2
  have hden : denom ModularGroup.S τ = (τ : ℂ) := by
    simp [UpperHalfPlane.denom, ModularGroup.S]
  rw [hden, zpow_neg] at h2
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [← h2]
  field_simp [hτ0]

/-- `w₂(τ) = -1/(2τ)` satisfies `t₂(τ) · t₂(w₂ τ) = 4096`. -/
theorem haupt2_mul_S_scale (τ : ℍ) :
    haupt2 τ * haupt2 (ModularGroup.S • (scaleGL 2 • τ)) = 4096 := by
  set w : ℍ := ModularGroup.S • (scaleGL 2 • τ)
  have h2w : scaleGL 2 • w = ModularGroup.S • τ := by
    apply UpperHalfPlane.ext
    rw [coe_scaleGL_smul, show w = ModularGroup.S • (scaleGL 2 • τ) from rfl]
    simp only [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, coe_scaleGL_smul]
    push_cast
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    field_simp [hτ0]
  have hΔw : ModularForm.discriminant w = (2 * (τ : ℂ)) ^ 12 * ModularForm.discriminant (scaleGL 2 • τ) := by
    rw [discriminant_S_smul, coe_scaleGL_smul]
    norm_cast
  have hΔ2w : ModularForm.discriminant (scaleGL 2 • w) = (τ : ℂ) ^ 12 * ModularForm.discriminant τ := by
    rw [h2w, discriminant_S_smul]
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hΔ0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hΔ20 : ModularForm.discriminant (scaleGL 2 • τ) ≠ 0 :=
    ModularForm.discriminant_ne_zero (scaleGL 2 • τ)
  simp only [haupt2, hΔw, hΔ2w]
  field_simp [hτ0, hΔ0, hΔ20]
  norm_num

/-- **`j(τ) = (t₂(τ) + 256)³ / t₂(τ)²`**. -/
theorem j_eq_haupt2 (τ : ℍ) :
    j τ = (haupt2 τ + 256) ^ 3 / haupt2 τ ^ 2 := by
  have h2coe : ((scaleGL 2 • τ : ℍ) : ℂ) = 2 * (τ : ℂ) := by
    rw [coe_scaleGL_smul]; norm_cast
  have hcube := congrArg (· ^ 3) (apply_sturm12_gamma0_two τ)
  have hlhs : (ModularForm.eta (τ : ℂ) ^ 8 * ModularForm.eta (2 * (τ : ℂ)) ^ 8 *
      ModularForm.E₄ τ) ^ 3 =
      ModularForm.discriminant τ * ModularForm.discriminant (scaleGL 2 • τ) *
        ModularForm.E₄ τ ^ 3 := by
    rw [discriminant_eq_eta_pow24, discriminant_eq_eta_pow24, h2coe]
    ring
  rw [hlhs] at hcube
  rw [TauCeti.ModularForm.j_apply, haupt2]
  set d1 : ℂ := ModularForm.discriminant τ
  set d2 : ℂ := ModularForm.discriminant (scaleGL 2 • τ)
  set e4 : ℂ := ModularForm.E₄ τ
  have hΔ : d1 ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hΔ2 : d2 ≠ 0 := ModularForm.discriminant_ne_zero (scaleGL 2 • τ)
  field_simp [hΔ, hΔ2]
  linear_combination hcube

/-- **`j(2τ) = (t₂(τ) + 16)³ / t₂(τ)`**. -/
theorem j_two_eq_haupt2 (τ : ℍ) :
    j (scaleGL 2 • τ) = (haupt2 τ + 16) ^ 3 / haupt2 τ := by
  set w : ℍ := ModularGroup.S • (scaleGL 2 • τ)
  have ht : haupt2 τ ≠ 0 := haupt2_ne_zero τ
  have htw : haupt2 w = 4096 / haupt2 τ :=
    eq_div_of_mul_eq ht ((mul_comm _ _).trans (haupt2_mul_S_scale τ))
  have hjw : j w = j (scaleGL 2 • τ) := j_smul_SL2Z ModularGroup.S (scaleGL 2 • τ)
  rw [← hjw, j_eq_haupt2 w, htw]
  set t : ℂ := haupt2 τ
  field_simp [ht]
  ring

/-- `Φ₂(j(τ), j(2τ)) = 0` for every `τ : ℍ`. -/
theorem eval_phiTwo_j_two (τ : ℍ) :
    phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) (j (scaleGL 2 • τ)) = 0 := by
  have ht : haupt2 τ ≠ 0 := haupt2_ne_zero τ
  rw [phiTwo_eval₂, j_eq_haupt2 τ, j_two_eq_haupt2 τ]
  set t : ℂ := haupt2 τ
  field_simp [ht]
  ring

def shiftMat2 (b : Fin 2) : FixedDetMatrix (Fin 2) ℤ 2 :=
  ⟨!![1, (b : ℤ); 0, 2], by simp⟩

set_option maxHeartbeats 1000000 in
private theorem j_shift2_two_smul (b : Fin 2) (τ : ℍ) :
    j (scaleGL 2 • (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 b) • τ)) = j τ := by
  set τ' : ℍ := toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 b) • τ
  have hcoe : ((scaleGL 2 • τ' : ℍ) : ℂ) = (τ : ℂ) + (b : ℂ) := by
    rw [coe_scaleGL_smul]
    have hτ' : (τ' : ℂ) = ((τ : ℂ) + (b : ℂ)) / 2 := by
      have hdet : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 b)).det : ℝ) := by
        rw [det_toGLReal]; norm_num
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
      simp [shiftMat2]
    rw [hτ']
    push_cast
    ring
  have hT : scaleGL 2 • τ' = ModularGroup.T ^ (b : ℤ) • τ := by
    apply UpperHalfPlane.ext
    rw [hcoe, UpperHalfPlane.modular_T_zpow_smul]
    simp [add_comm]
  rw [hT]
  exact j_smul_SL2Z _ τ

/-- `Φ₂(j(τ), j(shiftMat2 b • τ)) = 0` for `b : Fin 2` and every `τ : ℍ`. -/
theorem eval_phiTwo_j_shift2 (b : Fin 2) (τ : ℍ) :
    phiTwo.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ))
      (j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 b) • τ)) = 0 := by
  rw [phiTwo_eval₂_symm, ← j_shift2_two_smul b τ]
  exact eval_phiTwo_j_two _

end Hauptmodul

/-! ## Step 3: Identification `modularPoly 2 = phiTwo` via asymptotics at `i∞` -/

section Identification

private def imagPt (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨Complex.I * (y : ℂ), by simp [hy]⟩

private theorem re_pos_of_norm_mul_sub_one_lt {r : ℝ} (hr : 0 < r) {z : ℂ}
    (h : ‖(r : ℂ) * z - 1‖ < (1 / 2 : ℝ)) : 0 < z.re := by
  have h1 : |((r : ℂ) * z - 1).re| ≤ ‖(r : ℂ) * z - 1‖ := Complex.abs_re_le_norm _
  have h2 : ((r : ℂ) * z - 1).re = r * z.re - 1 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [h2] at h1
  have h3 : |r * z.re - 1| < 1 / 2 := lt_of_le_of_lt h1 h
  have h4 : -(1 / 2 : ℝ) < r * z.re - 1 := (abs_lt.mp h3).1
  exact pos_of_mul_pos_right (by linarith : 0 < r * z.re) hr.le

private theorem re_neg_of_norm_neg_mul_sub_one_lt {r : ℝ} (hr : 0 < r) {z : ℂ}
    (h : ‖-(r : ℂ) * z - 1‖ < (1 / 2 : ℝ)) : z.re < 0 := by
  have h1 : |(-(r : ℂ) * z - 1).re| ≤ ‖-(r : ℂ) * z - 1‖ := Complex.abs_re_le_norm _
  have h2 : (-(r : ℂ) * z - 1).re = -(r * z.re) - 1 := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul]
  rw [h2] at h1
  have h3 : |-(r * z.re) - 1| < 1 / 2 := lt_of_le_of_lt h1 h
  have h4 : -(1 / 2 : ℝ) < -(r * z.re) - 1 := (abs_lt.mp h3).1
  have hneg : r * z.re < 0 := by linarith
  by_contra hge
  push Not at hge
  linarith [mul_nonneg hr.le hge]

private theorem pairwise_ne_of_asymp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hgap : 3 * a < b)
    {z₂ z₀ z₁ : ℂ}
    (h2 : ‖(a : ℂ) * z₂ - 1‖ < (1 / 2 : ℝ))
    (h0 : ‖(b : ℂ) * z₀ - 1‖ < (1 / 2 : ℝ))
    (h1 : ‖-(b : ℂ) * z₁ - 1‖ < (1 / 2 : ℝ)) :
    z₂ ≠ z₀ ∧ z₂ ≠ z₁ ∧ z₀ ≠ z₁ := by
  have hnorm_lo : (1 / 2 : ℝ) < a * ‖z₂‖ := by
    have hsub := abs_norm_sub_norm_le ((a : ℂ) * z₂) 1
    rw [norm_one] at hsub
    have hnorm : ‖(a : ℂ) * z₂‖ = a * ‖z₂‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    rw [hnorm] at hsub
    linarith [(abs_le.mp hsub).1]
  have hnorm0_hi : b * ‖z₀‖ < (3 / 2 : ℝ) := by
    have hsub := abs_norm_sub_norm_le ((b : ℂ) * z₀) 1
    rw [norm_one] at hsub
    have hnorm : ‖(b : ℂ) * z₀‖ = b * ‖z₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
    rw [hnorm] at hsub
    linarith [(abs_le.mp hsub).2]
  have hnorm1_hi : b * ‖z₁‖ < (3 / 2 : ℝ) := by
    have hsub := abs_norm_sub_norm_le (-(b : ℂ) * z₁) 1
    rw [norm_one] at hsub
    have hnorm : ‖-(b : ℂ) * z₁‖ = b * ‖z₁‖ := by
      rw [neg_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.le]
    rw [hnorm] at hsub
    linarith [(abs_le.mp hsub).2]
  have h2_gt_0 : ‖z₀‖ < ‖z₂‖ := by
    have hmul : 3 * a * ‖z₀‖ < 3 * a * ‖z₂‖ := by
      have hle : 3 * a * ‖z₀‖ ≤ b * ‖z₀‖ := mul_le_mul_of_nonneg_right hgap.le (norm_nonneg _)
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have h2_gt_1 : ‖z₁‖ < ‖z₂‖ := by
    have hmul : 3 * a * ‖z₁‖ < 3 * a * ‖z₂‖ := by
      have hle : 3 * a * ‖z₁‖ ≤ b * ‖z₁‖ := mul_le_mul_of_nonneg_right hgap.le (norm_nonneg _)
      linarith
    exact lt_of_mul_lt_mul_left hmul (by linarith)
  have hre0 : 0 < z₀.re := re_pos_of_norm_mul_sub_one_lt hb h0
  have hre1 : z₁.re < 0 := re_neg_of_norm_neg_mul_sub_one_lt hb h1
  exact ⟨fun h ↦ h2_gt_0.ne' (congrArg norm h), fun h ↦ h2_gt_1.ne' (congrArg norm h),
    fun h ↦ by linarith [congrArg Complex.re h]⟩

private theorem dist_j_large_im :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → ∀ hy : 0 < y,
      j (scaleGL 2 • imagPt y hy) ≠ j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • imagPt y hy) ∧
      j (scaleGL 2 • imagPt y hy) ≠ j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • imagPt y hy) ∧
      j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • imagPt y hy) ≠
        j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • imagPt y hy) := by
  have hlim := TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty
  have hball := (Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num)
  obtain ⟨Y₀, hY₀⟩ := (UpperHalfPlane.atImInfty_mem _).mp hball
  refine ⟨max (2 * Y₀ + 2) 2, by linarith [le_max_right (2 * Y₀ + 2) 2], fun y hy hy_pos ↦ ?_⟩
  have hy2 : 2 ≤ y := le_trans (le_max_right _ _) hy
  have hyY : Y₀ ≤ y / 2 := by linarith [le_max_left (2 * Y₀ + 2) 2]
  let τ : ℍ := imagPt y hy_pos
  let τ₂ : ℍ := scaleGL 2 • τ
  let τ₀ : ℍ := toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • τ
  let τ₁ : ℍ := toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • τ
  have hcoe2 : (τ₂ : ℂ) = Complex.I * ((2 * y : ℝ) : ℂ) := by
    rw [coe_scaleGL_smul]; simp [τ, imagPt]; ring
  have hcoe0 : (τ₀ : ℂ) = Complex.I * ((y / 2 : ℝ) : ℂ) := by
    have hdet : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0)).det : ℝ) := by
      rw [det_toGLReal]; norm_num
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
    simp [shiftMat2, τ, imagPt]
    ring
  have hcoe1 : (τ₁ : ℂ) = Complex.I * ((y / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) := by
    have hdet : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1)).det : ℝ) := by
      rw [det_toGLReal]; norm_num
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
    simp [shiftMat2, τ, imagPt]
    ring
  have him2 : Y₀ ≤ τ₂.im := by rw [UpperHalfPlane.im, hcoe2]; simp; linarith
  have him0 : Y₀ ≤ τ₀.im := by rw [UpperHalfPlane.im, hcoe0]; simp; linarith
  have him1 : Y₀ ≤ τ₁.im := by rw [UpperHalfPlane.im, hcoe1]; simp; linarith
  have hq2 : Function.Periodic.qParam 1 (τ₂ : ℂ) = ((Real.exp (-(4 * Real.pi * y)) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, hcoe2, Complex.ofReal_exp]
    congr 1; simp only [Complex.ofReal_one, div_one]; push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 4 * (Real.pi : ℂ) * (y : ℂ) * hI2
  have hq0 : Function.Periodic.qParam 1 (τ₀ : ℂ) = ((Real.exp (-(Real.pi * y)) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, hcoe0, Complex.ofReal_exp]
    congr 1; simp only [Complex.ofReal_one, div_one]; push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (Real.pi : ℂ) * (y : ℂ) * hI2
  have hq1 : Function.Periodic.qParam 1 (τ₁ : ℂ) = -((Real.exp (-(Real.pi * y)) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, hcoe1, Complex.ofReal_exp]
    simp only [Complex.ofReal_one, div_one]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ((y / 2 : ℝ) : ℂ) + 1 / 2) =
        (-(Real.pi * y : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Real.pi : ℂ) * (y : ℂ) * hI2
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    push_cast
    rfl
  have hb2 := hY₀ τ₂ him2
  have hb0 := hY₀ τ₀ him0
  have hb1 := hY₀ τ₁ him1
  simp only [Set.mem_ofPred_eq, dist_eq_norm, hq2] at hb2
  simp only [Set.mem_ofPred_eq, dist_eq_norm, hq0] at hb0
  simp only [Set.mem_ofPred_eq, dist_eq_norm, hq1] at hb1
  have hgap : 3 * Real.exp (-(4 * Real.pi * y)) < Real.exp (-(Real.pi * y)) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h3 : (3 : ℝ) < 3 * Real.pi * y := by nlinarith
    have hexp : 3 < Real.exp (3 * Real.pi * y) := by
      have hlin := Real.add_one_lt_exp (by linarith : (3 * Real.pi * y) ≠ 0)
      linarith
    have he1 : Real.exp (-(Real.pi * y)) =
        Real.exp (-(4 * Real.pi * y)) * Real.exp (3 * Real.pi * y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he1, mul_comm (3 : ℝ)]
    exact mul_lt_mul_of_pos_left hexp (Real.exp_pos _)
  exact pairwise_ne_of_asymp (Real.exp_pos _) (Real.exp_pos _) hgap hb2 hb0 hb1

private theorem phiTwo_map_eq_modularPoly_at {τ : ℍ}
    (h12 : j (scaleGL 2 • τ) ≠ j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • τ))
    (h13 : j (scaleGL 2 • τ) ≠ j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • τ))
    (h23 : j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • τ) ≠
      j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • τ)) :
    phiTwo.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) =
      (modularPoly 2).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)) := by
  let f : ℤ[X] →+* ℂ := Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ)
  let P : ℂ[X] := phiTwo.map f
  let Q : ℂ[X] := (modularPoly 2).map f
  have hQ_cyc : Q = cyclicIsogenyPolynomial 2 j τ := modularPoly_map_eval_j Nat.prime_two τ
  have hP_mon : P.Monic := phiTwo_monic_map f
  have hQ_mon : Q.Monic := (monic_modularPoly Nat.prime_two).map f
  have hP_deg : P.natDegree = 3 := phiTwo_natDegree_map f
  have hQ_deg : Q.natDegree = 3 := by
    change ((modularPoly 2).map f).natDegree = 3
    rw [(monic_modularPoly Nat.prime_two).natDegree_map, natDegree_modularPoly Nat.prime_two]
  let r₀ := j (scaleGL 2 • τ)
  let r₁ := j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 0) • τ)
  let r₂ := j (toGLReal (by norm_num : (2 : ℤ) ≠ 0) (shiftMat2 1) • τ)
  have hP_r₀ : P.eval r₀ = 0 := by rw [Polynomial.eval_map]; exact eval_phiTwo_j_two τ
  have hP_r₁ : P.eval r₁ = 0 := by rw [Polynomial.eval_map]; exact eval_phiTwo_j_shift2 0 τ
  have hP_r₂ : P.eval r₂ = 0 := by rw [Polynomial.eval_map]; exact eval_phiTwo_j_shift2 1 τ
  let A₀ : FixedDetMatrix (Fin 2) ℤ 2 := ⟨!![(2 : ℤ), 0; 0, 1], by simp⟩
  have hmem0 : A₀ ∈ primitiveReps (2 : ℤ) := by
    rw [mem_primitiveReps]
    exact ⟨⟨by simp [A₀], by simp [A₀], by simp [A₀], by simp [A₀]⟩,
      ⟨(Matrix.entryAddMonoidHom ℤ 1 1).toIntLinearMap, by simp [A₀]⟩⟩
  have hmem1 : shiftMat2 0 ∈ primitiveReps (2 : ℤ) := by
    rw [mem_primitiveReps]
    exact ⟨⟨by simp [shiftMat2], by simp [shiftMat2], by simp [shiftMat2], by simp [shiftMat2]⟩,
      ⟨(Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap, rfl⟩⟩
  have hmem2 : shiftMat2 1 ∈ primitiveReps (2 : ℤ) := by
    rw [mem_primitiveReps]
    exact ⟨⟨by simp [shiftMat2], by simp [shiftMat2], by simp [shiftMat2], by simp [shiftMat2]⟩,
      ⟨(Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap, rfl⟩⟩
  have hQ_r₀ : Q.eval r₀ = 0 := by
    rw [hQ_cyc, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    refine Finset.prod_eq_zero hmem0 ?_
    have hsm : toGLReal (by norm_num : (2 : ℤ) ≠ 0) A₀ • τ = scaleGL 2 • τ := by
      apply UpperHalfPlane.ext
      have hdet : 0 < ((toGLReal (by norm_num : (2 : ℤ) ≠ 0) A₀).det : ℝ) := by
        rw [det_toGLReal]; norm_num
      rw [UpperHalfPlane.coe_smul_of_det_pos hdet, coe_scaleGL_smul]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, FixedDetMatrices.toGLReal_apply]
      simp [A₀]
    simp [r₀, hsm]
  have hQ_r₁ : Q.eval r₁ = 0 := by
    rw [hQ_cyc, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hmem1 (by simp [r₁])
  have hQ_r₂ : Q.eval r₂ = 0 := by
    rw [hQ_cyc, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hmem2 (by simp [r₂])
  have hsub_deg : (P - Q).natDegree < 3 := by
    by_cases h0 : P - Q = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · refine lt_of_le_of_ne (Polynomial.natDegree_sub_le_of_le hP_deg.le hQ_deg.le) ?_
      intro heq
      have hlc : (P - Q).coeff 3 = 0 := by
        rw [Polynomial.coeff_sub, ← hP_deg, hP_mon.coeff_natDegree, hP_deg, ← hQ_deg,
          hQ_mon.coeff_natDegree, sub_self]
      have hne : (P - Q).coeff 3 ≠ 0 := by
        rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
      exact hne hlc
  by_contra hne
  have hsub0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hR_sub : ({r₀, r₁, r₂} : Finset ℂ) ⊆ (P - Q).roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub0, Polynomial.IsRoot, Polynomial.eval_sub]
    rcases Finset.mem_insert.mp hr with rfl | hr1
    · rw [hP_r₀, hQ_r₀, sub_self]
    · rcases Finset.mem_insert.mp hr1 with rfl | hr2
      · rw [hP_r₁, hQ_r₁, sub_self]
      · rw [Finset.mem_singleton.mp hr2, hP_r₂, hQ_r₂, sub_self]
  have hnotmem : r₀ ∉ ({r₁, r₂} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  have hcard3 : ({r₀, r₁, r₂} : Finset ℂ).card = 3 := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_pair h23]
  have hle1 : 3 ≤ (P - Q).roots.toFinset.card := hcard3 ▸ Finset.card_le_card hR_sub
  have hle2 : (P - Q).roots.toFinset.card ≤ Multiset.card (P - Q).roots :=
    Multiset.toFinset_card_le _
  have hle3 : Multiset.card (P - Q).roots ≤ (P - Q).natDegree := Polynomial.card_roots' _
  omega

private theorem eq_of_map_eval_j_eventually_eq (Φ₁ Φ₂ : (ℤ[X])[X]) (Y₂ : ℝ)
    (hmatch : ∀ y : ℝ, Y₂ ≤ y → ∀ hy : 0 < y,
      Φ₂.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j (imagPt y hy))) =
        Φ₁.map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j (imagPt y hy)))) :
    Φ₁ = Φ₂ := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  have hlim := TauCeti.ModularForm.tendsto_qParam_mul_j_atImInfty
  have hball := (Metric.tendsto_nhds.mp hlim) (1 / 2) (by norm_num)
  obtain ⟨Y₁, hY₁⟩ := (UpperHalfPlane.atImInfty_mem _).mp hball
  set P : ℂ[X] := (Φ₂.coeff k - Φ₁.coeff k).map (Int.castRingHom ℂ)
  have hP_zero : P = 0 := by
    by_contra hP0
    let Y₀ : ℝ := max (max Y₁ Y₂) 1
    have hY₀_pos : 0 < Y₀ := by linarith [le_max_right (max Y₁ Y₂) 1]
    have hroot : ∀ y : ℝ, Y₀ ≤ y → ∀ hy : 0 < y, P.eval (j (imagPt y hy)) = 0 := by
      intro y hy hy_pos
      have hy2 : Y₂ ≤ y := le_trans (le_max_right Y₁ Y₂) (le_trans (le_max_left _ _) hy)
      have hpoly := hmatch y hy2 hy_pos
      have hk := congrArg (fun Q : ℂ[X] ↦ Q.coeff k) hpoly
      simp only [Polynomial.coeff_map, Polynomial.coe_eval₂RingHom] at hk
      rw [show P = (Φ₂.coeff k - Φ₁.coeff k).map (Int.castRingHom ℂ) from rfl,
        Polynomial.eval_map, Polynomial.eval₂_sub, hk, sub_self]
    have hnorm_ge : ∀ y : ℝ, Y₀ ≤ y → ∀ hy : 0 < y,
        (1 / 2 : ℝ) * Real.exp (2 * Real.pi * y) ≤ ‖j (imagPt y hy)‖ := by
      intro y hy hy_pos
      have hy1 : Y₁ ≤ y := le_trans (le_max_left Y₁ Y₂) (le_trans (le_max_left _ _) hy)
      let τ : ℍ := imagPt y hy_pos
      have hb := hY₁ τ (by simpa [UpperHalfPlane.im, τ, imagPt] using hy1)
      have hq : Function.Periodic.qParam 1 (τ : ℂ) =
          ((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) := by
        rw [Function.Periodic.qParam, Complex.ofReal_exp]
        congr 1; simp only [Complex.ofReal_one, div_one, τ, imagPt]; push_cast
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination 2 * (Real.pi : ℂ) * (y : ℂ) * hI2
      simp only [Set.mem_ofPred_eq, dist_eq_norm, hq] at hb
      have h1 : 1 - ‖((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) * j τ‖ ≤
          ‖((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) * j τ - 1‖ := by
        have := abs_norm_sub_norm_le (((Real.exp (-(2 * Real.pi * y)) : ℝ) : ℂ) * j τ) 1
        rw [norm_one] at this
        linarith [(abs_le.mp this).1]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      have hlo : (1 / 2 : ℝ) ≤ Real.exp (-(2 * Real.pi * y)) * ‖j τ‖ := by linarith
      calc (1 / 2 : ℝ) * Real.exp (2 * Real.pi * y)
          ≤ (Real.exp (-(2 * Real.pi * y)) * ‖j τ‖) * Real.exp (2 * Real.pi * y) :=
            mul_le_mul_of_nonneg_right hlo (Real.exp_pos _).le
        _ = (Real.exp (-(2 * Real.pi * y)) * Real.exp (2 * Real.pi * y)) * ‖j τ‖ := by ring
        _ = ‖j τ‖ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hne_roots : P.roots.toFinset.Nonempty :=
      ⟨j (imagPt Y₀ hY₀_pos),
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hroot Y₀ le_rfl hY₀_pos))⟩
    set B : ℝ := P.roots.toFinset.sup' hne_roots fun r ↦ ‖r‖
    have hB : ∀ r : ℂ, P.eval r = 0 → ‖r‖ ≤ B := fun r hr ↦
      Finset.le_sup' (fun x : ℂ ↦ ‖x‖) (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hr))
    let y : ℝ := max Y₀ (max B 0 + 1)
    have hy_ge : Y₀ ≤ y := le_max_left _ _
    have hy_pos : 0 < y := lt_of_lt_of_le hY₀_pos hy_ge
    have hy_B : max B 0 + 1 ≤ y := le_max_right _ _
    have hleB := hB _ (hroot y hy_ge hy_pos)
    have hge := hnorm_ge y hy_ge hy_pos
    have hexp_gt : 2 * (max B 0 + 1) < Real.exp (2 * Real.pi * y) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy_ge
      have hlin := Real.add_one_lt_exp (by nlinarith : (2 * Real.pi * y) ≠ 0)
      nlinarith
    linarith [le_max_left B 0]
  have h0 : Φ₂.coeff k - Φ₁.coeff k = 0 :=
    Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [P] using hP_zero)
  exact (sub_eq_zero.mp h0).symm

/-- **Explicit formula for `modularPoly 2` in `(ℤ[X])[Y]`**. -/
theorem modularPoly_two_eq : modularPoly 2 = phiTwo := by
  obtain ⟨Y₂, -, hY₂⟩ := dist_j_large_im
  exact eq_of_map_eval_j_eventually_eq (modularPoly 2) phiTwo Y₂ fun y hy hy_pos ↦ by
    obtain ⟨h12, h13, h23⟩ := hY₂ y hy hy_pos
    exact phiTwo_map_eq_modularPoly_at h12 h13 h23

end Identification

end TauTrack.HeegnerDenom
