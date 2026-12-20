/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.SiteDuality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Comm

/-!
# The two minus signs in the local Tate pairing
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

private theorem cup11_symmetric {G M P : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction G P] [ContinuousSMul G P]
    (μ : M →+ M →+ P) (hμ : Continuous fun t : M × M => μ t.1 t.2)
    (he : ∀ (g : G) (u v : M), μ (g • u) (g • v) = g • μ u v)
    (alt : ∀ u v, -μ u v = μ v u) (x y : H1 G M) :
    explicitCup11 G M M P μ hμ he x y = explicitCup11 G M M P μ hμ he y x := by
  rw [explicitCup11_eq_neg_flip _ _ _ _ _ _ _ x y]
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    induction y using QuotientAddGroup.induction_on with
    | _ b =>
      rw [explicitCup11_mk,explicitCup11_mk,← QuotientAddGroup.mk_neg]
      congr 1
      apply Subtype.ext
      funext q
      exact alt _ _

/-- Graded commutation of the two degree-one classes reverses the
alternating coefficient pairing. The two signs cancel. -/
theorem tate_symmetric {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (m : ℕ) (hm : IsUnit (m : F))
    (x y : H1 (AbsoluteGaloisGroup F) (E.TorsionCoeff m)) :
    E.localTateWeilPairing m hm x y = E.localTateWeilPairing m hm y x := by
  rw [localTateWeilPairing_apply,localTateWeilPairing_apply]
  congr 1
  rw [torsionH1WeilPairing_eq_explicitCup11,torsionH1WeilPairing_eq_explicitCup11]
  exact cup11_symmetric _ _ _ (E.neg_torsionCoeffWeilPairing m hm) x y

variable {k : Type} [Field k] [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 k))

theorem site_symmetric (x y : SiteSpace W p v) :
    sitePairing W p v x y = sitePairing W p v y x := tate_symmetric _ p _ x y

theorem kummer_isotropic :
    ∀ x ∈ siteKummer W p v, ∀ y ∈ siteKummer W p v, sitePairing W p v x y = 0 := by
  let E := W⁄(v.adicCompletion k)
  have unit : IsUnit (p : v.adicCompletion k) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  unfold siteKummer
  rw [← E.range_kummerMap p unit]
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  exact E.localTateWeilPairing_kummerMap_kummerMap_eq_zero p unit a b

end TauTrack.Corners.InertTwists
