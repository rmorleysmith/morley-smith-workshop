/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.DerivativePoint
import all TauCeti.Algebra.Polynomial.Laurent.Derivative
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauTrack.GrossZagier.TunnellClassesOrders
import all TauTrack.Kolyvagin.DescentClass
import all TauTrack.Kolyvagin.HeegnerSystem
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Szpiro.SelmerDual11

/-!
# Kummer comparison at an arbitrary derivative level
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

variable {F : Type*} [Field F] {E : WeierstrassCurve F} [E.IsElliptic]
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]

/-- Equality with a Kummer class is exactly congruence with the base
point in the level group. Here n can be a prime power. -/
theorem derivative_kummer_iff {n : ℕ} (H : HeegnerSystem E n ι Γ A)
    (hA : ∀ s, ∀ a : A s, n • a = 0 → a = 0) (hu : IsUnit (n : F)) (s : Finset ι)
    (Q : E.toAffine.Point) :
    H.kappa hA hu s = E.kummerMap n hu Q ↔
      ∃ a, (H.level s).incl (H.derivativePoint s) =
        E.basePointCoeff Q + n • (H.level s).incl a := by
  let D := H.descentDatum hA s
  obtain ⟨R,hR⟩ := exists_nsmul_eq_of_isUnit (W := E) hu
    ((H.level s).incl (H.derivativePoint s))
  obtain ⟨U,hU⟩ := exists_nsmul_eq_of_isUnit (W := E) hu (E.basePointCoeff Q)
  rw [HeegnerSystem.kappa, DescentDatum.kappa_eq_descentClass _ hu hR]
  change D.descentClass hR = _ ↔ _
  constructor
  · intro he
    rw [DescentDatum.descentClass, E.kummerMap_eq_H1pi hu hU] at he
    obtain ⟨T,hT⟩ := H1pi_eq_iff.mp he
    have hf (g) (hg : g ∈ (H.level s).N) : g • (R - U - T.val) = R - U - T.val := by
      have hh : g • T.val - T.val = (g • R - R) - (g • U - U) := by
        have h := congrArg Subtype.val (congrFun hT g)
        change g • T.val - T.val = (D.descentCocycle hR g).val -
          (E.kummerCocycle hU g).val at h
        rwa [D.coe_descentCocycle_of_mem hR hg,WeierstrassCurve.coe_kummerCocycle] at h
      rw [smul_sub,smul_sub,← sub_eq_zero,
        show g • R - g • U - g • T.val - (R - U - T.val) =
          (g • R - R) - (g • U - U) - (g • T.val - T.val) by abel,hh,sub_self]
    obtain ⟨a,ha⟩ := (H.level s).exists_incl_eq _ hf
    refine ⟨a,?_⟩
    rw [ha,nsmul_sub,nsmul_sub,hR,hU,AddSubgroup.torsionBy.nsmul_iff.mp T.2]
    abel
  rintro ⟨a,ha⟩
  let C : DescentDatum (H.level s).N n (E.basePointCoeff Q) :=
    DescentDatum.ofForall D.normal D.isOpen (fun g _ => E.smul_basePointCoeff _ _)
      D.eq_zero_of_nsmul (fun g => ⟨0,fun _ _ => smul_zero _,
        by rw [E.smul_basePointCoeff,sub_self,smul_zero]⟩)
  rw [← C.descentClass_eq_kummerMap hU hu rfl hU]
  simpa only [one_zsmul] using C.descentClass_eq_zsmul hU D hR 1
    (T := (H.level s).incl a) (fun _ hn => (H.level s).smul_incl_of_mem a hn)
    (by rw [one_zsmul]; exact ha)

end TauTrack.Corners.InertTwists
