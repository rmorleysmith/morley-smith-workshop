module

public import TauTrack.Kolyvagin.HeegnerLocal
public import TauTrack.Unramified.Cohomology
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Descent classes at unramified places of good reduction, in any residue characteristic

Let `E/K` be an elliptic curve, `N ≤ G_K` an open normal subgroup and `D : DescentDatum N p P` a
descent datum (`DescentClass.lean`). Let `L` be a nonarchimedean local field over `K` with
`2 ≠ 0` at which `E` has good reduction, and suppose the inertia subgroup of `G_L` maps into `N`.
Then the class of the cocycle `D.Q` restricts to zero in `H¹(L, E)`, and so does the image of the
descent class `κ(P)`. In contrast with
`DescentDatum.pointRes_toPointH1_descentClass_eq_zero_of_unramified`, the prime `p` is allowed to
be the residue characteristic of `L`.

The restricted cocycle vanishes on the preimage of `N` in `G_L`, an open normal subgroup
containing inertia, so `TauTrack.Unramified.isCoboundary₁_of_unramified_of_good` applies.

## Main results

* `DescentDatum.pointRes_classQ_eq_zero_of_unramified_good`.
* `DescentDatum.pointRes_toPointH1_descentClass_eq_zero_of_unramified_good`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology ValuativeRel

variable {K : Type*} {L : Type} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]
  (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
  {W : WeierstrassCurve K} [IsIntegral 𝒪[L] (W⁄L)] [(integralModel 𝒪[L] (W⁄L)).IsElliptic]
  {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff} (D : DescentDatum N p P)

/-- **Unramified places of good reduction kill `classQ`, in any residue characteristic.** If
`W⁄L` has good reduction, `2 ≠ 0` in `L` and the inertia subgroup of `G_L` maps into `N`, then
`pointRes ρ D.classQ = 0`. -/
theorem DescentDatum.pointRes_classQ_eq_zero_of_unramified_good (h2 : (2 : L) ≠ 0)
    (hunr : ∀ g ∈ separableClosureInertiaSubgroup L, absoluteGaloisGroupMap ρ g ∈ N) :
    W.pointRes ρ D.classQ = 0 := by
  rw [DescentDatum.classQ, W.pointRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply,
    explicitMap1_mk]
  have key : ∀ z : Z1 (AbsoluteGaloisGroup L) (W⁄L).PointCoeff,
      (∀ g, (z : AbsoluteGaloisGroup L → (W⁄L).PointCoeff) g =
        W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ g))) →
      (z : H1 (AbsoluteGaloisGroup L) (W⁄L).PointCoeff) = 0 := by
    intro z hz
    refine H1pi_eq_zero_iff.2 (mem_B1_iff.2 ?_)
    obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.1 z.property
    have hnormal : (N.comap (absoluteGaloisGroupMap ρ : AbsoluteGaloisGroup L →*
        AbsoluteGaloisGroup K)).Normal := D.normal.comap _
    refine Unramified.isCoboundary₁_of_unramified_of_good (W⁄L) h2 hcoc hcont
      (N.comap (absoluteGaloisGroupMap ρ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K))
      (D.isOpen.preimage (absoluteGaloisGroupMap ρ).continuous) (fun g hg => hunr g hg)
      fun g hg => ?_
    have hgN : absoluteGaloisGroupMap ρ g ∈ N := hg
    rw [hz, D.Q_eq_zero_of_mem hgN, map_zero]
  exact key _ fun g => rfl

/-- **Unramified places of good reduction satisfy the local Selmer condition, in any residue
characteristic.** -/
theorem DescentDatum.pointRes_toPointH1_descentClass_eq_zero_of_unramified_good
    {R : W.PointCoeff} (hR : p • R = P) (h2 : (2 : L) ≠ 0)
    (hunr : ∀ g ∈ separableClosureInertiaSubgroup L, absoluteGaloisGroupMap ρ g ∈ N) :
    W.pointRes ρ (explicitCoeff1 _ _ (W.torsionCoeffIncl p) continuous_of_discreteTopology
      (D.descentClass hR)) = 0 := by
  rw [D.explicitCoeff1_descentClass, map_neg,
    D.pointRes_classQ_eq_zero_of_unramified_good ρ h2 hunr, neg_zero]

end TauTrack.Kolyvagin
