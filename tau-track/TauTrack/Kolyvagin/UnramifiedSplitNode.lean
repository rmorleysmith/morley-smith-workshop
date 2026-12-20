module

public import TauTrack.Kolyvagin.UnramifiedGood
public import TauTrack.Unramified.CohomologySplitNode
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Descent classes at unramified places of split multiplicative reduction

Let `E/K` be an elliptic curve, `N ≤ G_K` an open normal subgroup, `p` a prime and
`D : DescentDatum N p P` a descent datum (`DescentClass.lean`). Let `L` be a nonarchimedean local
field over `K` with `2 ≠ 0`, at which `E` is given by a minimal equation whose reduction has a
node with tangent slopes in the residue field, and suppose that `max 4 v(Δ_min) < p` and that the
inertia subgroup of `G_L` maps into `N`. Then the class of the cocycle `D.Q` restricts to zero in
`H¹(L, E)`.

The restricted cocycle vanishes on the preimage of `N` in `G_L`, and `p` times it is the
coboundary of `P`, because `p • D.Q g = g • P - P`. So
`TauTrack.Unramified.isCoboundary₁_of_unramified_of_splitNode` applies.

## Main result

* `DescentDatum.pointRes_classQ_eq_zero_of_unramified_splitNode`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology ValuativeRel IsLocalRing

variable {K : Type*} {L : Type} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]
  (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
  {W : WeierstrassCurve K} [(W⁄L).IsElliptic] [IsMinimal 𝒪[L] (W⁄L)]
  {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff} (D : DescentDatum N p P)

/-- **Unramified places of split multiplicative reduction kill `classQ` for large `p`.** If
`W⁄L` is minimal with a split node in its reduction, `2 ≠ 0` in `L`, `p` is a prime with
`max 4 v(Δ_min) < p`, and the inertia subgroup of `G_L` maps into `N`, then
`pointRes ρ D.classQ = 0`. -/
theorem DescentDatum.pointRes_classQ_eq_zero_of_unramified_splitNode (h2 : (2 : L) ≠ 0)
    {x₀ y₀ α : 𝓀[L]}
    (h : ((integralModel 𝒪[L] (W⁄L)).map (residue 𝒪[L])).toAffine.IsSingular x₀ y₀)
    (hα : α ^ 2 + ((integralModel 𝒪[L] (W⁄L)).map (residue 𝒪[L])).a₁ * α -
      (3 * x₀ + ((integralModel 𝒪[L] (W⁄L)).map (residue 𝒪[L])).a₂) = 0)
    (hn : 2 * α + ((integralModel 𝒪[L] (W⁄L)).map (residue 𝒪[L])).a₁ ≠ 0)
    (hp : p.Prime) (hlt : max 4 ((W⁄L).localMinimalDiscriminantValuation 𝒪[L]) < p)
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
    refine Unramified.isCoboundary₁_of_unramified_of_splitNode (W⁄L) h2 h hα hn hp hlt hcoc
      hcont (N.comap (absoluteGaloisGroupMap ρ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K))
      (D.isOpen.preimage (absoluteGaloisGroupMap ρ).continuous) (fun g hg => hunr g hg)
      (fun g hg => ?_) ⟨W.pointCoeffBaseChange ρ P, fun g => ?_⟩
    · have hgN : absoluteGaloisGroupMap ρ g ∈ N := hg
      rw [hz, D.Q_eq_zero_of_mem hgN, map_zero]
    · change _ = p • (z : AbsoluteGaloisGroup L → (W⁄L).PointCoeff) g
      rw [hz, ← map_nsmul, D.nsmul_Q, map_sub, W.pointCoeffBaseChange_smul]
  exact key _ fun g => rfl

end TauTrack.Kolyvagin
