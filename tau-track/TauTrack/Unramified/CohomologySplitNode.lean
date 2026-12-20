module

public import TauTrack.Unramified.Cohomology
public import TauTrack.Unramified.SplitNode

/-!
# Unramified cocycles killed by a large prime are coboundaries at a split node

Let `L` be a nonarchimedean local field with `2 ≠ 0` and `E` an elliptic curve over `L` given by
a minimal equation whose reduction has a node with tangent slopes in the residue field. Let `p`
be a prime larger than `4` and than the valuation of the minimal discriminant. A continuous
`1`-cocycle `c` of `G_L` with values in `E(Lˢ)` which vanishes on an open normal subgroup
containing the inertia subgroup, and such that `p • c` is a coboundary, is a coboundary.

Over the unramified extension `M` of degree `f`, the group `Ĥ⁻¹(Gal(M/L), E(M))` is killed by the
index `m = [E(M) : E₀(M)] ≤ max 4 v(Δ_min) < p`
(`exists_nsmul_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode`), so the hypothesis of
`isCoboundary₁_of_unramified_of_norm` holds with `m` prime to `p`.

## Main result

* `TauTrack.Unramified.isCoboundary₁_of_unramified_of_splitNode`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.Unramified

open WeierstrassCurve ValuativeRel TauCeti IsLocalRing IntermediateField Finset

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  (E : WeierstrassCurve L)

open scoped Classical in
/-- **Unramified cocycles killed by a large prime are coboundaries at a split node.** Let `E` be
an elliptic curve over a nonarchimedean local field `L` with `2 ≠ 0`, given by a minimal equation
whose reduction has a singular point `(x₀, y₀)` with tangent quadratic `T² + a₁ T - (3 x₀ + a₂)`
having two distinct roots in `𝓀[L]`, and let `p` be a prime with `max 4 v(Δ_min) < p`. A
continuous `1`-cocycle `c` of `G_L` with values in `E(Lˢ)` which vanishes on an open normal
subgroup containing the inertia subgroup, and such that `p • c` is a coboundary, is a
coboundary. -/
theorem isCoboundary₁_of_unramified_of_splitNode [E.IsElliptic] [IsMinimal 𝒪[L] E]
    (h2 : (2 : L) ≠ 0) {x₀ y₀ α : 𝓀[L]}
    (h : ((integralModel 𝒪[L] E).map (residue 𝒪[L])).toAffine.IsSingular x₀ y₀)
    (hα : α ^ 2 + ((integralModel 𝒪[L] E).map (residue 𝒪[L])).a₁ * α -
      (3 * x₀ + ((integralModel 𝒪[L] E).map (residue 𝒪[L])).a₂) = 0)
    (hn : 2 * α + ((integralModel 𝒪[L] E).map (residue 𝒪[L])).a₁ ≠ 0)
    {p : ℕ} (hp : p.Prime) (hlt : max 4 (E.localMinimalDiscriminantValuation 𝒪[L]) < p)
    {c : AbsoluteGaloisGroup L → E.PointCoeff} (hc : groupCohomology.IsCocycle₁ c)
    (hcont : Continuous c) (N' : Subgroup (AbsoluteGaloisGroup L)) [N'.Normal]
    (hN'open : IsOpen (N' : Set (AbsoluteGaloisGroup L)))
    (hI : separableClosureInertiaSubgroup L ≤ N') (hcN : ∀ g ∈ N', c g = 0)
    (hcp : groupCohomology.IsCoboundary₁ (p • c)) :
    groupCohomology.IsCoboundary₁ c := by
  refine isCoboundary₁_of_unramified_of_norm E p (fun f _ => ?_) hc hcont N' hN'open hI hcN hcp
  intro _ _ _ _ _
  have h2M : (2 : unramifiedExtension L (SeparableClosure L) f) ≠ 0 := by
    intro h'
    apply h2
    have := congrArg (algebraMap (unramifiedExtension L (SeparableClosure L) f)
      (SeparableClosure L)) h'
    rw [map_ofNat, map_zero] at this
    exact (map_eq_zero_iff (algebraMap L (SeparableClosure L))
      (algebraMap L (SeparableClosure L)).injective).1 (by rw [map_ofNat]; exact this)
  obtain ⟨m, hpos, hle, hm⟩ :=
    exists_nsmul_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode (K := L)
      (L := unramifiedExtension L (SeparableClosure L) f) h2M E h hα hn
  exact ⟨m, (Nat.coprime_of_lt_prime hpos.ne' (hle.trans_lt hlt) hp).symm, hm⟩

end TauTrack.Unramified
