/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RaySplit
import all Mathlib.Basic.Denumerable
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.RingTheory.Morita.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.GaloisCohomology.Coefficients
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauTrack.Corners.InertTwists.RaySplit
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.S54.Gauss32
import all TauTrack.S73.ThreeSquaresMod8
import TauCeti.Algebra.Module.ProjectiveCover.Basic
import TauCeti.Analysis.PositiveDefinite.Pullback
import TauCeti.FieldTheory.Frobenius.PIndependent
import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.RingTheory.LambdaRing.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Antilipschitz

/-!
# Transporting the supported Kummer class to elliptic torsion
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open IntermediateField

variable {F : Type} [Field F] [NumberField F]

section
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {U V A B : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace U] [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology U] [DiscreteTopology A] [DiscreteTopology B]
    [DistribMulAction G U] [DistribMulAction G V] [DistribMulAction H A] [DistribMulAction H B]
    [ContinuousSMul G U] [ContinuousSMul H A] [ContinuousSMul H B]

/-- Pull a coefficient map down to the local group via a bijective
change of coefficients. The local map needs no choice of a basis. -/
private theorem pull_factor (φ : H →ₜ* G) (u : U →+ A) (v : V →+ B)
    (i : U →+ V) (eu : ∀ h x, u (φ h • x) = h • u x)
    (ev : ∀ h x, v (φ h • x) = h • v x)
    (ei : ∀ (g : G) x, i (g • x) = g • i x) (bij : Function.Bijective u)
    (c : H1 G U) :
    ∃ q : A →+[H] B, explicitCoeff1 H A q continuous_of_discreteTopology
        (explicitMap1 G U H A φ u continuous_of_discreteTopology eu c) =
      explicitMap1 G U H B φ (v.comp i) continuous_of_discreteTopology
        (fun h x => by simp only [AddMonoidHom.comp_apply,ei,ev]) c := by
  let e := AddEquiv.ofBijective u bij
  let q := (v.comp i).comp e.symm.toAddMonoidHom
  have eq (x : U) : q (u x) = v (i x) :=
    congrArg (v.comp i) (e.symm_apply_apply x)
  have eqv (h : H) (a : A) : q (ContinuousMonoidHom.id H h • a) = h • q a := by
    obtain ⟨x,rfl⟩ := bij.surjective a
    change q (h • u x) = h • q (u x)
    rw [← eu,eq,eq,ei,ev]
  refine ⟨{ q with map_smul' := eqv },?_⟩
  change explicitMap1 H A H B (ContinuousMonoidHom.id H) q continuous_of_discreteTopology
    eqv _ = _
  rw [← AddMonoidHom.comp_apply,← explicitMap1_comp G U H A φ u
    continuous_of_discreteTopology eu H B (ContinuousMonoidHom.id H) q
      continuous_of_discreteTopology eqv]
  exact congrArg (fun f : H1 G U →+ H1 H B => f c)
    (explicitMap1_congr_of_eq G U H B (φ.comp (ContinuousMonoidHom.id H)) φ
      (q.comp u) (v.comp i) rfl (AddMonoidHom.ext eq))

end

variable {E : WeierstrassCurve F} [E.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
local notation "V" => E.TorsionCoeff p
local notation "G" => AbsoluteGaloisGroup F
local notation "μ" => KummerCoeff F p

def RaySplit.seed (d : RaySplit E p) (a : Fˣ) : H1 G V :=
  explicitMap1 G μ G V (ContinuousMonoidHom.id G) d.inc continuous_of_discreteTopology
    d.inc_smul (kummerMap F p (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit a).toAdd

/-- Local coefficient maps carry the two localized classes to each
other, in both directions. This retains inertia information. -/
theorem RaySplit.local_maps (d : RaySplit E p) (a : Fˣ) (v : HeightOneSpectrum (𝓞 F)) :
    let L := v.adicCompletion F
    let A := (E⁄L).TorsionCoeff p
    let B := KummerCoeff L p
    let y := E.torsionRes (localization v) p (d.seed a)
    let z := (kummerMap L p (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
      (Units.map (algebraMap F L).toMonoidHom a)).toAdd
    ∃ (f : A →+[AbsoluteGaloisGroup L] B) (j : B →+[AbsoluteGaloisGroup L] A),
      explicitCoeff1 _ A f continuous_of_discreteTopology y = z ∧
      explicitCoeff1 _ B j continuous_of_discreteTopology z = y := by
  dsimp only
  let τ := localization v
  let φ := absoluteGaloisGroupMap τ
  let u := kummerCoeffBaseChange p τ
  let t := E.torsionCoeffBaseChange τ p
  have eu := kummerCoeffBaseChange_smul p τ
  have et := E.torsionCoeffBaseChange_smul τ p
  have hF : IsUnit (p : F) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  have hv : IsUnit (p : v.adicCompletion F) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  let c := (kummerMap F p hF a).toAdd
  have bij : Function.Bijective u := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    exact ⟨fun _ _ h => Additive.toMul.injective
      (restrictRootsOfUnity_injective τ p τ.injective h),
      (natCard_kummerCoeff hF).trans (natCard_kummerCoeff hv).symm⟩
  have loc : explicitMap1 _ _ _ _ φ u continuous_of_discreteTopology eu c =
      (kummerMap (v.adicCompletion F) p hv
        (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a)).toAdd :=
    explicitMap1_kummerMap p τ hF a
  obtain ⟨f,hf⟩ := pull_factor φ t u d.retr et eu d.retr_smul
    (torsionCoeffBaseChange_bijective_of_isUnit E τ hF hv) (d.seed a)
  obtain ⟨j,hj⟩ := pull_factor φ u t d.inc eu et d.inc_smul bij c
  refine ⟨f,j,?_,?_⟩
  · rw [torsionRes_eq_explicitMap1,← loc]
    refine hf.trans ?_
    unfold seed
    rw [← AddMonoidHom.comp_apply,← explicitMap1_comp G μ G V (ContinuousMonoidHom.id G)
      d.inc continuous_of_discreteTopology d.inc_smul _ _ _ _ _ _]
    exact congrArg (fun f : H1 G μ →+ _ => f c)
      (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl
        (AddMonoidHom.ext fun x => congrArg u (d.left x)))
  rw [← loc]
  refine hj.trans ?_
  conv_rhs =>
    rw [torsionRes_eq_explicitMap1,seed,← AddMonoidHom.comp_apply,
      ← explicitMap1_comp G μ G V (ContinuousMonoidHom.id G)
        d.inc continuous_of_discreteTopology d.inc_smul _ _ _ _ _ _]
  rfl

/-- After restriction to any completion the elliptic class vanishes
exactly when the field element becomes a p-th power. -/
theorem RaySplit.local_zero (d : RaySplit E p) (a : Fˣ) (v : HeightOneSpectrum (𝓞 F)) :
    E.torsionRes (localization v) p (d.seed a) = 0 ↔
    kummerMap (v.adicCompletion F) p (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) = 1 := by
  obtain ⟨f,j,hf,hj⟩ := d.local_maps a v
  rw [← Multiplicative.toAdd.injective.eq_iff]
  constructor
  · intro h
    rw [← hf,h,map_zero]
    rfl
  intro h
  rw [← hj,h]
  exact map_zero _

end TauTrack.Corners.InertTwists
