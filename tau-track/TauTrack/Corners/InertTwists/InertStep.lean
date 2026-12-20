/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FrobeniusPair
public import TauTrack.Corners.InertTwists.TwistCoords

/-!
# One inert step, allowing split factors in the lower conductor
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open scoped MatrixGroups Manifold
open IsLocalRing ValuativeRel TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerDenom
open scoped AdicCompletionExtension ValuativeRel

structure InertStep (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (W : WeierstrassCurve ℚ) (p f g : ℕ) [Fact p.Prime] [NeZero f] [NeZero g] where
  hK : Module.finrank ℚ K = 2
  u : KolyvaginPlace K W p
  he : g = f * (Rat.HeightOneSpectrum.primesEquiv u.v : ℕ)
  hr : ¬ (Rat.HeightOneSpectrum.primesEquiv u.v : ℕ) ∣ f
  hw : u.w.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.primesEquiv u.v : ℕ) : 𝓞 K)}
  split : ∀ σ : AbsoluteGaloisGroup (u.w.adicCompletion K),
    absoluteGaloisGroupMap (localization u.w) σ ∈ (ringClassFieldOf K f).fixingSubgroup

namespace InertStep

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {W : WeierstrassCurve ℚ} {p f g : ℕ} [Fact p.Prime] [NeZero f] [NeZero g]
  (a : InertStep K W p f g) (γ : AbelianGal K (ringClassFieldOf K g))

abbrev r := (Rat.HeightOneSpectrum.primesEquiv a.u.v : ℕ)

include a in
theorem le : ringClassFieldOf K f ≤ ringClassFieldOf K g :=
  ringClassFieldOf_le a.hK (by rw [a.he]; exact dvd_mul_right _ _)

abbrev i : ringClassFieldOf K g →+* ringClassLocalField K a.u.w g :=
  (ringClassToLocal K a.u.w g).toRingHom.comp γ.val.toRingHom

abbrev j : ringClassFieldOf K f →+* a.u.w.adicCompletion K :=
  (ringClassSplitToLocal K a.u.w f a.split).toRingHom.comp (abelianGalProj a.le γ).val.toRingHom

def Pair (x : ringClassFieldOf K g) (y : ringClassFieldOf K f) : Prop :=
  let L := a.u.w.adicCompletion K
  let F := ringClassLocalField K a.u.w g
  letI := finiteIntermediateFieldValuativeRel L (AlgebraicClosure L) F
  haveI := finiteIntermediateField_valuativeExtension L (AlgebraicClosure L) F
  FrobPair (a.i γ) (a.j γ) a.r x y

theorem char : CharP 𝓀[a.u.w.adicCompletion K] a.r := by
  let _ := a.u.w.finitePadicExtension
  have hunder : a.u.w.under (𝓞 ℚ) = a.u.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := a.u.v.asIdeal) (P := a.u.w.asIdeal)).symm
  have h := charP_residueField (a.u.w.adicCompletion K)
    (Rat.HeightOneSpectrum.primesEquiv (a.u.w.under (𝓞 ℚ)) : ℕ)
  rw [hunder] at h
  exact h

end InertStep

end TauTrack.Corners.InertTwists
