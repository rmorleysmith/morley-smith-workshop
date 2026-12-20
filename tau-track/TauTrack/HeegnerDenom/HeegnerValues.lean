/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.Bridge
public import TauTrack.HeegnerBridge.Transport
public import TauTrack.HeegnerBridge.Instances.GenusOneBridge
import all Mathlib.Algebra.Group.Subgroup.Map
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.NumberTheory.ModularForms.Basic
import all Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import all TauTrack.PeriodBridge.EichlerFricke
import Aesop.Search.Queue
import TauCeti.Algebra.Prime.Basic
import TauCeti.Data.Nat.Squarefree
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.LevelOne.PeriodPolynomial.LValue
import TauCeti.NumberTheory.ModularForms.Petersson.Conjugate
import TauCeti.NumberTheory.ModularForms.Twist.Hecke
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Multiplicity
import all TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.Algebra.GroupWithZero.Units.Basic
import all TauTrack.HeegnerBridge.Roots

/-!
# Heegner points and norm relations for a `DenomBridge`

Constructs Heegner points over ring class fields `K[f]` for any `D : DenomBridge N W`, where the
modular parametrisation `D.base.param : X₀(N) → W(ℂ)` may have poles in `ℍ`:

* `DenomBridge.dVal`, `AVal`, `CVal` (and `dfVal`, `AfVal`, `CfVal` for the Fricke-twisted
  functions `d ∘ w_N`, `A ∘ w_N`, `C ∘ w_N`): elements of `K[f]` obtained from `heegnerValue`.
* **Single-chart construction** (`DenomBridge.pointChart1`, `mapPointToC_pointChart1`,
  `artin_smul_pointChart1`): wherever `D.dVal c ≠ 0` (for example, for `DenomBridge.ofPolyJ` when
  no root of `D` is a singular modulus `j(τ)`), `(AVal c / dVal c², CVal c / dVal c³)` defines a
  point in `((W⁄K)⁄K[f])(K[f])` mapping to `D.base.param τ` and respecting the Artin action.
* **Two-chart construction under `FrickeBezout`** (`DenomBridge.FrickeBezout.point`,
  `mapPointToC_point`, `artin_smul_point`, `point_eq_chart1`, `point_eq_chart2`): uses chart 1
  when `dVal c ≠ 0` and chart 2 (`ε • (Q − ratPointAt fr.T₀)`) when `dfVal c ≠ 0`. Since
  `u·d + v·(d ∘ w_N) = m ≠ 0`, at least one chart is defined at every class `c`, and both charts
  agree whenever both denominators are nonzero.
* **Coordinate-free Hecke relation on any `PeriodBridge`** (`PeriodBridge.sum_eichler_primitiveReps`,
  `PeriodBridge.sum_param_primitiveReps_of_heckeT`): for any `B : PeriodBridge N W` and prime
  `ℓ ∤ N` with `T_ℓ B.f = a • B.f`, `∑_{A ∈ primitiveReps ℓ} B.param (A • τ) = a • B.param τ`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open Complex Filter Topology ModularForm
open TauCeti TauCeti.ModularForm HeckeRing.GL2 FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.PeriodBridge
open TauTrack.EichlerFricke TauTrack.Manin.LevelN
open scoped MatrixGroups Manifold Classical

noncomputable section

namespace TauTrack.HeegnerDenom

/-! ## Ring-class-field values of `(d, A, C)` and their Fricke companions -/

section Values

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  (D : DenomBridge N W)
  {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
  (f : ℕ) [NeZero f]

/-- Value of `D.d` at the Heegner class `c ∈ Pic(O_f)` in `K[f]`. -/
def DenomBridge.dVal (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  heegnerValue hK ψ H f (D.hd.ratExpr Fact.out) hNf c

/-- Value of `D.A` at the Heegner class `c ∈ Pic(O_f)` in `K[f]`. -/
def DenomBridge.AVal (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  heegnerValue hK ψ H f (D.hA.ratExpr Fact.out) hNf c

/-- Value of `D.C` at the Heegner class `c ∈ Pic(O_f)` in `K[f]`. -/
def DenomBridge.CVal (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  heegnerValue hK ψ H f (D.hC.ratExpr Fact.out) hNf c

/-- Value of `D.d ∘ w_N` at the Heegner class `c ∈ Pic(O_f)` in `K[f]`. -/
def DenomBridge.dfVal (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  heegnerValue hK ψ H f (D.hd.fricke.ratExpr Fact.out) hNf c

/-- Value of `D.A ∘ w_N` at the Heegner class `c ∈ Pic(O_f)` in `K[f]`. -/
def DenomBridge.AfVal (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  heegnerValue hK ψ H f (D.hA.fricke.ratExpr Fact.out) hNf c

/-- Value of `D.C ∘ w_N` at the Heegner class `c ∈ Pic(O_f)` in `K[f]`. -/
def DenomBridge.CfVal (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  heegnerValue hK ψ H f (D.hC.fricke.ratExpr Fact.out) hNf c

theorem DenomBridge.psi_dVal (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (D.dVal hK ψ H f hNf c) = D.d τ :=
  psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ

theorem DenomBridge.psi_AVal (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (D.AVal hK ψ H f hNf c) = D.A τ :=
  psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ

theorem DenomBridge.psi_CVal (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (D.CVal hK ψ H f hNf c) = D.C τ :=
  psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ

theorem DenomBridge.psi_dfVal (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (D.dfVal hK ψ H f hNf c) = D.d (fricke N τ) :=
  psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ

theorem DenomBridge.psi_AfVal (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (D.AfVal hK ψ H f hNf c) = D.A (fricke N τ) :=
  psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ

theorem DenomBridge.psi_CfVal (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (D.CfVal hK ψ H f hNf c) = D.C (fricke N τ) :=
  psi_heegnerValue hK ψ H f _ hNf hunit hnd c hτ

theorem DenomBridge.artin_dVal (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (D.dVal hK ψ H f hNf c) =
      D.dVal hK ψ H f hNf (RatExpr.star hK ψ f g c) :=
  artin_heegnerValue hK ψ H f _ hNf g c

theorem DenomBridge.artin_AVal (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (D.AVal hK ψ H f hNf c) =
      D.AVal hK ψ H f hNf (RatExpr.star hK ψ f g c) :=
  artin_heegnerValue hK ψ H f _ hNf g c

theorem DenomBridge.artin_CVal (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (D.CVal hK ψ H f hNf c) =
      D.CVal hK ψ H f hNf (RatExpr.star hK ψ f g c) :=
  artin_heegnerValue hK ψ H f _ hNf g c

theorem DenomBridge.artin_dfVal (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (D.dfVal hK ψ H f hNf c) =
      D.dfVal hK ψ H f hNf (RatExpr.star hK ψ f g c) :=
  artin_heegnerValue hK ψ H f _ hNf g c

theorem DenomBridge.artin_AfVal (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (D.AfVal hK ψ H f hNf c) =
      D.AfVal hK ψ H f hNf (RatExpr.star hK ψ f g c) :=
  artin_heegnerValue hK ψ H f _ hNf g c

theorem DenomBridge.artin_CfVal (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (D.CfVal hK ψ H f hNf c) =
      D.CfVal hK ψ H f hNf (RatExpr.star hK ψ f g c) :=
  artin_heegnerValue hK ψ H f _ hNf g c

/-! ## Single-chart points (Chart 1 and Chart 2) -/

/-- Whenever `D.dVal c ≠ 0`, `(AVal c / dVal c², CVal c / dVal c³)` satisfies the Weierstrass
equation of `W` over `K[f]`. -/
theorem DenomBridge.equation_div_heegner (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    (hd : D.dVal hK ψ H f hNf c ≠ 0) :
    ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Equation
      (D.AVal hK ψ H f hNf c / D.dVal hK ψ H f hNf c ^ 2)
      (D.CVal hK ψ H f hNf c / D.dVal hK ψ H f hNf c ^ 3) := by
  have hτ := heegnerTau_spec hK ψ H f hNf c
  have hdC : D.d (heegnerTau hK ψ H f hNf c) ≠ 0 := by
    rw [← D.psi_dVal hK ψ H f hNf hunit hnd c hτ]
    exact (map_ne_zero_iff _ (RatExpr.psiRCF_injective ψ f)).mpr hd
  have heq := D.equation_div hdC
  rw [Affine.equation_iff] at heq ⊢
  apply RatExpr.psiRCF_injective ψ f
  rw [← D.psi_AVal hK ψ H f hNf hunit hnd c hτ, ← D.psi_CVal hK ψ H f hNf hunit hnd c hτ,
    ← D.psi_dVal hK ψ H f hNf hunit hnd c hτ] at heq
  have hcoe : ∀ a : ℚ, RatExpr.psiRCF ψ f
      (algebraMap K (ringClassFieldOf K f) (algebraMap ℚ K a)) = algebraMap ℚ ℂ a := fun a ↦ by
    rw [eq_ratCast, eq_ratCast, map_ratCast, map_ratCast]
  simp only [map_add, map_mul, map_div₀, map_pow]
  simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map, hcoe] using heq

/-- Whenever `D.dfVal c ≠ 0`, `(AfVal c / dfVal c², CfVal c / dfVal c³)` satisfies the Weierstrass
equation of `W` over `K[f]`. -/
theorem DenomBridge.equation_div_fricke_heegner (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    (hdf : D.dfVal hK ψ H f hNf c ≠ 0) :
    ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Equation
      (D.AfVal hK ψ H f hNf c / D.dfVal hK ψ H f hNf c ^ 2)
      (D.CfVal hK ψ H f hNf c / D.dfVal hK ψ H f hNf c ^ 3) := by
  have hτ := heegnerTau_spec hK ψ H f hNf c
  have hdC : D.d (fricke N (heegnerTau hK ψ H f hNf c)) ≠ 0 := by
    rw [← D.psi_dfVal hK ψ H f hNf hunit hnd c hτ]
    exact (map_ne_zero_iff _ (RatExpr.psiRCF_injective ψ f)).mpr hdf
  have heq := D.equation_div hdC
  rw [Affine.equation_iff] at heq ⊢
  apply RatExpr.psiRCF_injective ψ f
  rw [← D.psi_AfVal hK ψ H f hNf hunit hnd c hτ, ← D.psi_CfVal hK ψ H f hNf hunit hnd c hτ,
    ← D.psi_dfVal hK ψ H f hNf hunit hnd c hτ] at heq
  have hcoe : ∀ a : ℚ, RatExpr.psiRCF ψ f
      (algebraMap K (ringClassFieldOf K f) (algebraMap ℚ K a)) = algebraMap ℚ ℂ a := fun a ↦ by
    rw [eq_ratCast, eq_ratCast, map_ratCast, map_ratCast]
  simp only [map_add, map_mul, map_div₀, map_pow]
  simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map, hcoe] using heq

/-- **Chart-1 Heegner point** `(AVal c / dVal c², CVal c / dVal c³) ∈ ((W⁄K)⁄K[f])(K[f])`,
defined whenever `D.dVal c ≠ 0`. -/
def DenomBridge.pointChart1 (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    (hd : D.dVal hK ψ H f hNf c ≠ 0) :
    ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point :=
  .some (D.AVal hK ψ H f hNf c / D.dVal hK ψ H f hNf c ^ 2)
    (D.CVal hK ψ H f hNf c / D.dVal hK ψ H f hNf c ^ 3)
    (Affine.equation_iff_nonsingular.mp (D.equation_div_heegner hK ψ H f hNf hunit hnd c hd))

/-- **Chart-2 raw point** `(AfVal c / dfVal c², CfVal c / dfVal c³) ∈ ((W⁄K)⁄K[f])(K[f])`,
mapping to `D.base.param (fricke N τ)` whenever `D.dfVal c ≠ 0`. -/
def DenomBridge.pointChart2Raw (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    (hdf : D.dfVal hK ψ H f hNf c ≠ 0) :
    ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point :=
  .some (D.AfVal hK ψ H f hNf c / D.dfVal hK ψ H f hNf c ^ 2)
    (D.CfVal hK ψ H f hNf c / D.dfVal hK ψ H f hNf c ^ 3)
    (Affine.equation_iff_nonsingular.mp
      (D.equation_div_fricke_heegner hK ψ H f hNf hunit hnd c hdf))

theorem DenomBridge.mapPointToC_pointChart1 [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    (hd : D.dVal hK ψ H f hNf c ≠ 0) {τ : ℍ} (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    mapPointToC W K (ringClassFieldOf K f) (ψ.comp (ringClassFieldOf K f).val.toRingHom)
      (D.pointChart1 hK ψ H f hNf hunit hnd c hd) = D.base.param τ := by
  have hdC : D.d τ ≠ 0 := by
    rw [← D.psi_dVal hK ψ H f hNf hunit hnd c hτ]
    exact (map_ne_zero_iff _ (RatExpr.psiRCF_injective ψ f)).mpr hd
  obtain ⟨h', e'⟩ := mapPointToC_some W K (ringClassFieldOf K f)
    (ψ.comp (ringClassFieldOf K f).val.toRingHom)
    (Affine.equation_iff_nonsingular.mp (D.equation_div_heegner hK ψ H f hNf hunit hnd c hd))
  obtain ⟨hp, ep⟩ := D.param_eq_some τ hdC
  rw [DenomBridge.pointChart1, e', ep, Affine.Point.some.injEq]
  have hψA : (ψ.comp (ringClassFieldOf K f).val.toRingHom) (D.AVal hK ψ H f hNf c) = D.A τ :=
    D.psi_AVal hK ψ H f hNf hunit hnd c hτ
  have hψC : (ψ.comp (ringClassFieldOf K f).val.toRingHom) (D.CVal hK ψ H f hNf c) = D.C τ :=
    D.psi_CVal hK ψ H f hNf hunit hnd c hτ
  have hψd : (ψ.comp (ringClassFieldOf K f).val.toRingHom) (D.dVal hK ψ H f hNf c) = D.d τ :=
    D.psi_dVal hK ψ H f hNf hunit hnd c hτ
  simp only [map_div₀, map_pow, hψA, hψC, hψd, and_self]

theorem DenomBridge.mapPointToC_pointChart2Raw [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    (hdf : D.dfVal hK ψ H f hNf c ≠ 0) {τ : ℍ} (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    mapPointToC W K (ringClassFieldOf K f) (ψ.comp (ringClassFieldOf K f).val.toRingHom)
      (D.pointChart2Raw hK ψ H f hNf hunit hnd c hdf) = D.base.param (fricke N τ) := by
  have hdC : D.d (fricke N τ) ≠ 0 := by
    rw [← D.psi_dfVal hK ψ H f hNf hunit hnd c hτ]
    exact (map_ne_zero_iff _ (RatExpr.psiRCF_injective ψ f)).mpr hdf
  obtain ⟨h', e'⟩ := mapPointToC_some W K (ringClassFieldOf K f)
    (ψ.comp (ringClassFieldOf K f).val.toRingHom)
    (Affine.equation_iff_nonsingular.mp
      (D.equation_div_fricke_heegner hK ψ H f hNf hunit hnd c hdf))
  obtain ⟨hp, ep⟩ := D.param_eq_some (fricke N τ) hdC
  rw [DenomBridge.pointChart2Raw, e', ep, Affine.Point.some.injEq]
  have hψA : (ψ.comp (ringClassFieldOf K f).val.toRingHom) (D.AfVal hK ψ H f hNf c) =
      D.A (fricke N τ) := D.psi_AfVal hK ψ H f hNf hunit hnd c hτ
  have hψC : (ψ.comp (ringClassFieldOf K f).val.toRingHom) (D.CfVal hK ψ H f hNf c) =
      D.C (fricke N τ) := D.psi_CfVal hK ψ H f hNf hunit hnd c hτ
  have hψd : (ψ.comp (ringClassFieldOf K f).val.toRingHom) (D.dfVal hK ψ H f hNf c) =
      D.d (fricke N τ) := D.psi_dfVal hK ψ H f hNf hunit hnd c hτ
  simp only [map_div₀, map_pow, hψA, hψC, hψd, and_self]

/-- **Single-chart Artin equivariance**: if `D.dVal c ≠ 0`, then `D.dVal (g ⋆ c) ≠ 0` and the
Artin automorphism of `g` carries `pointChart1 c` to `pointChart1 (g ⋆ c)`. -/
theorem DenomBridge.artin_smul_pointChart1 [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (g c : Pic (intAddMulOrder K f))
    (hd : D.dVal hK ψ H f hNf c ≠ 0) :
    let hd' : D.dVal hK ψ H f hNf (RatExpr.star hK ψ f g c) ≠ 0 := by
      rw [← D.artin_dVal hK ψ H f hNf g c]
      exact (map_ne_zero_iff _ (ringClassArtinEquiv (intAddMulOrder K f) g).injective).mpr hd
    (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g)) •
        D.pointChart1 hK ψ H f hNf hunit hnd c hd =
      D.pointChart1 hK ψ H f hNf hunit hnd (RatExpr.star hK ψ f g c) hd' := by
  intro hd'
  rw [AbelianGal.smul_def, DenomBridge.pointChart1, Affine.Point.map_some,
    DenomBridge.pointChart1, Affine.Point.some.injEq]
  have hA := D.artin_AVal hK ψ H f hNf g c
  have hC := D.artin_CVal hK ψ H f hNf g c
  have hD := D.artin_dVal hK ψ H f hNf g c
  simp only [AlgEquiv.coe_toAlgHom, map_div₀, map_pow, hA, hC, hD, and_self]

/-- **Single-chart theorem for `DenomBridge.ofPolyJ`**: if the polynomial `P ∈ ℚ[X]` does not
vanish at `j(c)` (for instance, `P = X - C j₀` when `j₀` is not a singular modulus of `O_f`),
then `(A/d², C/d³)` is well-defined at `c`, maps to `base.param τ`, and is Artin-equivariant. -/
theorem DenomBridge.dVal_ne_zero_of_ne_zero (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    {τ : ℍ} (hτ : IsHeegnerPoint hK ψ H f hNf c τ) (hd : D.d τ ≠ 0) :
    D.dVal hK ψ H f hNf c ≠ 0 := by
  intro h0
  apply hd
  rw [← D.psi_dVal hK ψ H f hNf hunit hnd c hτ, h0, map_zero]

end Values

/-! ## Unconditional two-chart Heegner point under `FrickeBezout` -/

section TwoChart

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (bez : D.FrickeBezout fr)
  {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
  (f : ℕ) [NeZero f]

include bez in
theorem DenomBridge.FrickeBezout.dVal_ne_zero_or_dfVal_ne_zero (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) :
    D.dVal hK ψ H f hNf c ≠ 0 ∨ D.dfVal hK ψ H f hNf c ≠ 0 := by
  have hτ := heegnerTau_spec hK ψ H f hNf c
  rcases bez.d_ne_zero_or_fricke (heegnerTau hK ψ H f hNf c) with hd | hdf
  · left
    exact D.dVal_ne_zero_of_ne_zero hK ψ H f hNf hunit hnd c hτ hd
  · right
    intro h0
    apply hdf
    rw [← D.psi_dfVal hK ψ H f hNf hunit hnd c hτ, h0, map_zero]

/-- **Unconditional two-chart Heegner point** in `((W⁄K)⁄K[f])(K[f])` under `FrickeBezout`:
uses `(A/d², C/d³)` where `d ≠ 0`, and `ε • ((A∘w_N)/(d∘w_N)², (C∘w_N)/(d∘w_N)³) − ε • T₀`
otherwise. -/
def DenomBridge.FrickeBezout.point [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) :
    ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point :=
  if hd : D.dVal hK ψ H f hNf c ≠ 0 then
    D.pointChart1 hK ψ H f hNf hunit hnd c hd
  else
    let hdf : D.dfVal hK ψ H f hNf c ≠ 0 :=
      (bez.dVal_ne_zero_or_dfVal_ne_zero hK ψ H f hNf hunit hnd c).resolve_left hd
    ε • (D.pointChart2Raw hK ψ H f hNf hunit hnd c hdf -
      ratPointAt W K (ringClassFieldOf K f) fr.T₀)

/-- The complex embedding sends `bez.point c` to `D.base.param τ` at every Heegner point `τ` for
`c`, regardless of which chart was chosen. -/
theorem DenomBridge.FrickeBezout.mapPointToC_point [DecidableEq (ringClassFieldOf K f)]
    (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    {τ : ℍ} (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    mapPointToC W K (ringClassFieldOf K f) (ψ.comp (ringClassFieldOf K f).val.toRingHom)
      (bez.point hK ψ H f hNf hunit hnd c) = D.base.param τ := by
  unfold DenomBridge.FrickeBezout.point
  split_ifs with hd
  · exact D.mapPointToC_pointChart1 hK ψ H f hNf hunit hnd c hd hτ
  · dsimp only
    rw [map_zsmul, map_sub, D.mapPointToC_pointChart2Raw hK ψ H f hNf hunit hnd c _ hτ,
      mapPointToC_ratPointAt, fr.param_fricke τ, add_sub_cancel_right]
    rcases bez.hε with rfl | rfl <;> simp

/-- Wherever `D.dVal c ≠ 0`, `bez.point c` equals the Chart-1 point. -/
theorem DenomBridge.FrickeBezout.point_eq_chart1 [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    (hd : D.dVal hK ψ H f hNf c ≠ 0) :
    bez.point hK ψ H f hNf hunit hnd c = D.pointChart1 hK ψ H f hNf hunit hnd c hd := by
  unfold DenomBridge.FrickeBezout.point
  simp [hd]

/-- Wherever `D.dfVal c ≠ 0`, `bez.point c` equals the Chart-2 point `ε • (Q − T₀)`. -/
theorem DenomBridge.FrickeBezout.point_eq_chart2 [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    (hdf : D.dfVal hK ψ H f hNf c ≠ 0) :
    bez.point hK ψ H f hNf hunit hnd c =
      ε • (D.pointChart2Raw hK ψ H f hNf hunit hnd c hdf -
        ratPointAt W K (ringClassFieldOf K f) fr.T₀) := by
  apply mapPointToC_injective W K (ringClassFieldOf K f) (ψ.comp (ringClassFieldOf K f).val.toRingHom)
  have hτ := heegnerTau_spec hK ψ H f hNf c
  rw [bez.mapPointToC_point hK ψ H f hNf hunit hnd c hτ, map_zsmul, map_sub,
    D.mapPointToC_pointChart2Raw hK ψ H f hNf hunit hnd c hdf hτ, mapPointToC_ratPointAt,
    fr.param_fricke, add_sub_cancel_right]
  rcases bez.hε with rfl | rfl <;> simp

include bez in
/-- Under `FrickeBezout`, `D.base.param τ` depends only on the Heegner class `c`. -/
theorem DenomBridge.FrickeBezout.param_eq (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f))
    {τ τ' : ℍ} (hτ : IsHeegnerPoint hK ψ H f hNf c τ)
    (hτ' : IsHeegnerPoint hK ψ H f hNf c τ') :
    D.base.param τ = D.base.param τ' := by
  rw [← bez.mapPointToC_point hK ψ H f hNf hunit hnd c hτ,
    ← bez.mapPointToC_point hK ψ H f hNf hunit hnd c hτ']

omit [W.IsElliptic] [IsTotallyComplex K] in
/-- Any `K`-automorphism `σ : AbelianGal K L` fixes `ratPointAt W K L T`. -/
theorem smul_ratPointAt {L : IntermediateField K (SeparableClosure K)} [DecidableEq L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (σ : AbelianGal K L) (T : W.toAffine.Point) :
    σ • ratPointAt W K L T = ratPointAt W K L T := by
  cases T with
  | zero =>
    have h0 : ratPointAt W K L Affine.Point.zero = (0 : ((W⁄K)⁄L).toAffine.Point) := by
      rw [ratPointAt]
      exact Affine.Point.mapAlong_zero _ _
    rw [h0, smul_zero]
  | some x y h =>
    have hns : ((W⁄K)⁄L).toAffine.Nonsingular ((algebraMap K L) (algebraMap ℚ K x))
        ((algebraMap K L) (algebraMap ℚ K y)) :=
      (Affine.map_nonsingular W.toAffine (RingHom.injective ((algebraMap K L).comp
        (algebraMap ℚ K))) x y).mpr h
    have e1 : ratPointAt W K L (.some x y h) = .some _ _ hns := by
      rw [ratPointAt, Affine.Point.mapAlong_some]
      rfl
    rw [e1, AbelianGal.smul_def, Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨σ.val.commutes _, σ.val.commutes _⟩

/-- **Galois equivariance (S1) for `FrickeBezout.point`**:
`σ_g • bez.point c = bez.point (g ⋆ c)` for every `g, c ∈ Pic(O_f)`. -/
theorem DenomBridge.FrickeBezout.artin_smul_point [DecidableEq (ringClassFieldOf K f)]
    (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (g c : Pic (intAddMulOrder K f)) :
    (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g)) •
        bez.point hK ψ H f hNf hunit hnd c =
      bez.point hK ψ H f hNf hunit hnd (RatExpr.star hK ψ f g c) := by
  rcases bez.dVal_ne_zero_or_dfVal_ne_zero hK ψ H f hNf hunit hnd c with hd | hdf
  · have hd' : D.dVal hK ψ H f hNf (RatExpr.star hK ψ f g c) ≠ 0 := by
      rw [← D.artin_dVal hK ψ H f hNf g c]
      exact (map_ne_zero_iff _ (ringClassArtinEquiv (intAddMulOrder K f) g).injective).mpr hd
    rw [bez.point_eq_chart1 hK ψ H f hNf hunit hnd c hd,
      bez.point_eq_chart1 hK ψ H f hNf hunit hnd _ hd']
    exact D.artin_smul_pointChart1 hK ψ H f hNf hunit hnd g c hd
  · have hdf' : D.dfVal hK ψ H f hNf (RatExpr.star hK ψ f g c) ≠ 0 := by
      rw [← D.artin_dfVal hK ψ H f hNf g c]
      exact (map_ne_zero_iff _ (ringClassArtinEquiv (intAddMulOrder K f) g).injective).mpr hdf
    rw [bez.point_eq_chart2 hK ψ H f hNf hunit hnd c hdf,
      bez.point_eq_chart2 hK ψ H f hNf hunit hnd _ hdf']
    have hq : (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g)) •
        D.pointChart2Raw hK ψ H f hNf hunit hnd c hdf =
        D.pointChart2Raw hK ψ H f hNf hunit hnd (RatExpr.star hK ψ f g c) hdf' := by
      rw [AbelianGal.smul_def, DenomBridge.pointChart2Raw, Affine.Point.map_some,
        DenomBridge.pointChart2Raw, Affine.Point.some.injEq]
      have hA := D.artin_AfVal hK ψ H f hNf g c
      have hC := D.artin_CfVal hK ψ H f hNf g c
      have hD := D.artin_dfVal hK ψ H f hNf g c
      simp only [AlgEquiv.coe_toAlgHom, map_div₀, map_pow, hA, hC, hD, and_self]
    rcases bez.hε with rfl | rfl
    · rw [one_zsmul, one_zsmul, AbelianGal.smul_def, map_sub, ← AbelianGal.smul_def,
        ← AbelianGal.smul_def, hq, smul_ratPointAt]
    · rw [neg_one_zsmul, neg_one_zsmul, AbelianGal.smul_def, map_neg, map_sub,
        ← AbelianGal.smul_def, ← AbelianGal.smul_def, hq, smul_ratPointAt]

include bez in
/-- **Norm relation (S2) in `W(ℂ)`** for a `DenomBridge` with `FrickeBezout`. -/
theorem DenomBridge.FrickeBezout.sum_param_fibre {q : ℕ} [Fact q.Prime]
    [Fintype (Pic (intAddMulOrder K (f * q)))] (hqf : ¬ q ∣ f)
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNf : ¬ N ∣ f) (hNfq : ¬ N ∣ f * q)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf)
    (hnd_fq : H.cls hK (f * q) hNfq ≠ H.cls' hK (f * q) hNfq)
    (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (q : ℤ),
      D.base.param (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) =
        a • D.base.param τ)
    (c : Pic (intAddMulOrder K f)) :
    ∑ c' ∈ Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c,
        D.base.param (heegnerTau hK ψ H (f * q) hNfq c') =
      a • D.base.param (heegnerTau hK ψ H f hNf c) := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hfq1 : f * q ≠ 1 := fun h ↦ hq.ne_one (Nat.eq_one_of_mul_eq_one_left h)
  rw [← hHecke, sum_hecke_eq_sum_heegnerTau hK ψ H f hqf hinert hNf hNfq hunit hnd c
    (heegnerTau_spec hK ψ H f hNf c) D.base.param]
  intro c' τ τ' hτ hτ'
  exact bez.param_eq hK ψ H (f * q) hNfq (Or.inl hfq1) hnd_fq c' hτ hτ'

end TwoChart

/-! ## Coordinate-free Hecke relation on any `PeriodBridge` -/

section PeriodBridgeHecke

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- Pointwise Hecke action on any weight-2 cusp form on `Γ₀(N)` from `heckeTCuspNat`. -/
theorem cuspForm_hecke_pointwise
    (f : CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ N) (ev : ℂ)
    (hT : heckeTCuspNat (N := N) 2 ℓ (res f) = ev • res f) (τ : ℍ) :
    (ℓ : ℂ) * f (scaleGL ℓ • τ) +
      ∑ k : Fin ℓ, (ℓ : ℂ)⁻¹ *
        f (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ) =
      ev * f τ := by
  have hfn := congrFun (slash_diagRep_add_heckeSlashUpperTri f hℓ hndvd hT) τ
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heckeSlashUpperTri_apply] at hfn
  rw [← hfn]
  congr 1
  · rw [show Manin.diagRep ℓ = scaleRep ℓ from (scaleRep_def ℓ).symm,
      ModularForm.rat_slash_apply_of_det_pos 2 (det_scaleRep_pos ℓ)]
    have hmat : (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![(ℓ : ℝ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_scaleRep ℓ hℓ.pos]
    have hdet : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ)).det : ℝ) = (ℓ : ℝ) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hmat, Matrix.det_fin_two_of]; ring
    have hden : denom (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ)) τ = 1 := by
      simp [UpperHalfPlane.denom, coe_scaleRep ℓ hℓ.pos]
    have hsm : Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ) • τ = scaleGL ℓ • τ := by
      apply UpperHalfPlane.ext
      have hdetp : 0 < ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (scaleRep ℓ)).det : ℝ) := by
        rw [hdet]; exact_mod_cast hℓ.pos
      rw [UpperHalfPlane.coe_smul_of_det_pos hdetp, coe_scaleGL_smul]
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, coe_scaleRep ℓ hℓ.pos]
    rw [hdet, hden, hsm, abs_of_nonneg (Nat.cast_nonneg ℓ), Complex.ofReal_natCast]
    norm_num; ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [slash_upperTriRep_apply]
    congr 2
    apply UpperHalfPlane.ext
    rw [show toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ = shift ℓ k τ from rfl,
      coe_shift]
    have hmatk : (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep ℓ k) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![(1 : ℝ), ((k : ℕ) : ℝ); 0, (ℓ : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdetp : 0 < ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep ℓ k)).det : ℝ) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hmatk, Matrix.det_fin_two_of]
      simp; exact_mod_cast hℓ.pos
    rw [UpperHalfPlane.coe_smul_of_det_pos hdetp]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom]

/-- **Coordinate-free Hecke identity on the Eichler integral** for ANY weight-2 cusp form on
`Γ₀(N)` that is an eigenform of `T_ℓ` (`ℓ ∤ N`). -/
theorem sum_eichler_primitiveReps
    (f : CuspForm ((Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ N) (ev : ℂ)
    (hT : heckeTCuspNat (N := N) 2 ℓ (res f) = ev • res f) (τ : ℍ) :
    ∑ A ∈ primitiveReps (ℓ : ℤ),
        eichler f (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ) =
      ev * eichler f τ := by
  classical
  have hsum_split : ∀ τ' : ℍ,
      ∑ A ∈ primitiveReps (ℓ : ℤ),
          eichler f (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ') =
        eichler f (scaleGL ℓ • τ') +
          ∑ k : Fin ℓ, eichler f (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ') := by
    intro τ'
    rw [primitiveReps_eq_image_orbitMat hℓ,
      Finset.sum_image (fun a _ b _ h ↦ orbitMat_injective ℓ hℓ.one_lt h), Fin.sum_univ_succ]
    congr 1
  rw [hsum_split τ]
  set U : Set ℂ := {z : ℂ | 0 < z.im}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  let ψ : ℂ → ℂ := fun z ↦
    (eichler f ∘ ofComplex) ((ℓ : ℂ) * z) +
      (∑ k : Fin ℓ, (eichler f ∘ ofComplex) ((z + (k : ℂ)) / (ℓ : ℂ))) -
      ev * (eichler f ∘ ofComplex) z
  have hψ_of : ∀ z ∈ U,
      ψ z = eichler f (scaleGL ℓ • ofComplex z) +
        (∑ k : Fin ℓ, eichler f (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z)) -
        ev * eichler f (ofComplex z) := by
    intro z hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have hsc : ((scaleGL ℓ • ofComplex z : ℍ) : ℂ) = (ℓ : ℂ) * z := by rw [coe_scaleGL_smul, h1]
    have hut : ∀ k : Fin ℓ,
        ((toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z : ℍ) : ℂ) =
          (z + (k : ℂ)) / (ℓ : ℂ) := fun k ↦ by
      rw [show toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z =
        shift ℓ k (ofComplex z) from rfl, coe_shift, h1]
    simp only [ψ, Function.comp_apply, ← hsc, ← hut, ofComplex_apply]
  have hψ_deriv : ∀ z ∈ U, HasDerivAt ψ 0 z := by
    intro z hz
    have h1 : ((ofComplex z : ℍ) : ℂ) = z := coe_ofComplex_of_im_pos hz
    have hsc_coe : ((scaleGL ℓ • ofComplex z : ℍ) : ℂ) = (ℓ : ℂ) * z := by rw [coe_scaleGL_smul, h1]
    have hsc_im : 0 < ((ℓ : ℂ) * z).im := by rw [← hsc_coe]; exact (scaleGL ℓ • ofComplex z).im_pos
    have hd_sc : HasDerivAt (fun s ↦ (eichler f ∘ ofComplex) ((ℓ : ℂ) * s))
        (2 * Real.pi * Complex.I * ((ℓ : ℂ) * f (scaleGL ℓ • ofComplex z))) z := by
      have hdiff := hasDerivAt_eichler f hsc_im
      have hof : ofComplex ((ℓ : ℂ) * z) = scaleGL ℓ • ofComplex z := by
        rw [← hsc_coe, ofComplex_apply]
      rw [hof] at hdiff
      have hm : HasDerivAt (fun s : ℂ ↦ (ℓ : ℂ) * s) (ℓ : ℂ) z :=
        ((hasDerivAt_id z).const_mul (ℓ : ℂ)).congr_deriv (mul_one _)
      exact (HasDerivAt.comp (h₂ := eichler f ∘ ofComplex) (h := fun s : ℂ ↦ (ℓ : ℂ) * s)
        z hdiff hm).congr_deriv (by ring)
    have hd_ut : ∀ k : Fin ℓ,
        HasDerivAt (fun s ↦ (eichler f ∘ ofComplex) ((s + (k : ℂ)) / (ℓ : ℂ)))
          (2 * Real.pi * Complex.I * ((ℓ : ℂ)⁻¹ *
            f (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z))) z := by
      intro k
      have hk_coe :
          ((toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z : ℍ) : ℂ) =
            (z + (k : ℂ)) / (ℓ : ℂ) := by
        rw [show toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z =
          shift ℓ k (ofComplex z) from rfl, coe_shift, h1]
      have hk_im : 0 < ((z + (k : ℂ)) / (ℓ : ℂ)).im := by
        rw [← hk_coe]
        exact (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z).im_pos
      have hdiff := hasDerivAt_eichler f hk_im
      have hof : ofComplex ((z + (k : ℂ)) / (ℓ : ℂ)) =
          toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • ofComplex z := by
        rw [← hk_coe, ofComplex_apply]
      rw [hof] at hdiff
      have ha : HasDerivAt (fun s : ℂ ↦ (s + (k : ℂ)) / (ℓ : ℂ)) (1 / (ℓ : ℂ)) z :=
        ((hasDerivAt_id z).add_const (k : ℂ)).div_const (ℓ : ℂ)
      refine (HasDerivAt.comp (h₂ := eichler f ∘ ofComplex)
        (h := fun s : ℂ ↦ (s + (k : ℂ)) / (ℓ : ℂ)) z hdiff ha).congr_deriv ?_
      rw [one_div]; ring
    have hd_z : HasDerivAt (fun s ↦ ev * (eichler f ∘ ofComplex) s)
        (2 * Real.pi * Complex.I * (ev * f (ofComplex z))) z := by
      have hdiff := hasDerivAt_eichler f hz
      exact (hdiff.const_mul ev).congr_deriv (by ring)
    have hd_sum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hd_ut k
    refine ((hd_sc.add hd_sum).sub hd_z).congr_deriv ?_
    have hpt := cuspForm_hecke_pointwise f hℓ hndvd ev hT (ofComplex z)
    rw [← Finset.mul_sum, ← mul_add, hpt, sub_self]
  obtain ⟨c, hc⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc
    (fun z hz ↦ (hψ_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hψ_deriv z hz).deriv)
  have hconst : ∀ τ' : ℍ,
      eichler f (scaleGL ℓ • τ') +
        (∑ k : Fin ℓ, eichler f (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ')) -
        ev * eichler f τ' = c := by
    intro τ'
    have h := hc (τ' : ℂ) τ'.im_pos
    rw [hψ_of (τ' : ℂ) τ'.im_pos, ofComplex_apply] at h
    exact h
  have htend : Tendsto (eichler f) atImInfty (𝓝 0) :=
    isZeroAtImInfty_eichlerIntegral one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map N))
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) 0
  have hscale_lim : Tendsto (fun τ' : ℍ ↦ scaleGL ℓ • τ') atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    have him : ∀ τ' : ℍ, (scaleGL ℓ • τ').im = (ℓ : ℝ) * τ'.im := fun τ' ↦ by
      show ((scaleGL ℓ • τ' : ℍ) : ℂ).im = _; rw [coe_scaleGL_smul]; simp
    simp_rw [Function.comp_def, him]
    exact tendsto_comap.const_mul_atTop (Nat.cast_pos.mpr hℓ.pos)
  have hshift_lim : ∀ k : Fin ℓ,
      Tendsto (fun τ' : ℍ ↦ toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ')
        atImInfty atImInfty := fun k ↦ by
    rw [atImInfty, tendsto_comap_iff]
    have him : ∀ τ' : ℍ,
        (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ').im = τ'.im / (ℓ : ℝ) := fun τ' ↦ by
      show ((shift ℓ k τ' : ℍ) : ℂ).im = _
      rw [coe_shift, show (ℓ : ℂ) = ((ℓ : ℝ) : ℂ) from by norm_cast, Complex.div_ofReal_im]
      simp
    simp_rw [Function.comp_def, him]
    exact tendsto_comap.atTop_div_const (Nat.cast_pos.mpr hℓ.pos)
  have hlim : Tendsto (fun τ' : ℍ ↦
      eichler f (scaleGL ℓ • τ') +
        (∑ k : Fin ℓ, eichler f (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ')) -
        ev * eichler f τ') atImInfty (𝓝 0) := by
    have h1 := htend.comp hscale_lim
    have h2 : ∀ s : Finset (Fin ℓ), Tendsto (fun τ' : ℍ ↦ ∑ k ∈ s,
        eichler f (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (shiftMat ℓ k) • τ')) atImInfty (𝓝 0) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (htend.comp (hshift_lim a)).add ih
    have h3 : Tendsto (fun τ' : ℍ ↦ ev * eichler f τ') atImInfty (𝓝 0) := by
      simpa using htend.const_mul ev
    simpa using (h1.add (h2 Finset.univ)).sub h3
  have hc0 : c = 0 := tendsto_nhds_unique (by simp [hconst]) hlim
  exact sub_eq_zero.mp ((hconst τ).trans hc0)

/-- **Coordinate-free Hecke relation on `PeriodBridge.param`**: for any `B : PeriodBridge N W`
and prime `ℓ ∤ N` with `T_ℓ B.f = (a : ℂ) • B.f`, `∑_{A ∈ primitiveReps ℓ} B.param (A • τ) = a • B.param τ`. -/
theorem PeriodBridge.sum_param_primitiveReps_of_heckeT (B : PeriodBridge N W)
    {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ∣ N) (a : ℤ)
    (hT : heckeTCuspNat (N := N) 2 ℓ (res B.f) = (a : ℂ) • res B.f) (τ : ℍ) :
    ∑ A ∈ primitiveReps (ℓ : ℤ),
        B.param (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ) =
      a • B.param τ := by
  have h := congrArg (expCurve W) (sum_eichler_primitiveReps B.f hℓ hndvd (a : ℂ) hT τ)
  rw [map_sum, ← zsmul_eq_mul, map_zsmul] at h
  simpa only [B.param_eq] using h

end PeriodBridgeHecke

end TauTrack.HeegnerDenom
