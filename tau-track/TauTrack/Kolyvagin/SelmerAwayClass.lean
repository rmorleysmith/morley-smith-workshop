module

public import TauTrack.Kolyvagin.HeegnerLocal

/-!
# The local Selmer conditions of a descent class, from the vanishing of `classQ`

`DescentDatum.isSelmerAway` (`HeegnerLocal.lean`) lists three sufficient conditions at a finite
place `v`: `v` splits in `N`; `v` is unramified in `N`, of good reduction and of residue
characteristic different from `p`; or `E(K_v)[p] = 0` with `v ∤ p`. The first is used only
through the vanishing of `pointRes ρ D.classQ` in `H¹(K_v, E)`. This file states the criterion
with that vanishing as the first alternative, so that further local vanishing theorems (for
instance at the places above `p`) can be supplied separately.

## Main results

* `DescentDatum.isSelmerAway_of_classQ`: `κ(P)` satisfies the Selmer conditions away from `S` if
  every finite place `v ∉ S` has `pointRes ρ D.classQ = 0` for some `ρ`, or is a good unramified
  place away from `p`, or has `(p : 𝓀[K_v]) ≠ 0` and `E(K_v)[p] = 0`.
* `HeegnerSystem.isSelmerAway_kappa_of_classQ`: the same for the Kolyvagin classes of a Heegner
  system.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory ValuativeRel
  IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
  {p : ℕ} [Fact p.Prime]

/-- **The Selmer conditions of a descent class from the vanishing of `classQ`.** The class `κ(P)`
satisfies the Selmer conditions away from `S` provided every infinite place is complex or splits
in `N`, and at every finite place `v ∉ S` either the class of the cocycle `D.Q` restricts to zero
in `H¹(K_v, E)`, or `v` is a good unramified place away from `p`, or `(p : 𝓀[K_v]) ≠ 0` and
`E(K_v)[p] = 0`. -/
theorem DescentDatum.isSelmerAway_of_classQ {N : Subgroup (AbsoluteGaloisGroup K)}
    {P : E.PointCoeff} (D : DescentDatum N p P) {R : E.PointCoeff} (hR : p • R = P)
    (S : Set (HeightOneSpectrum (𝓞 K)))
    (hinf : ∀ w : InfinitePlace K, w.IsComplex ∨
      ∀ g : AbsoluteGaloisGroup w.Completion,
        absoluteGaloisGroupMap (placeEmb (Sum.inr w)) g ∈ N)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      (∃ ρ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        E.pointRes ρ D.classQ = 0) ∨
      (∃ ρ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        (p : 𝓀[v.adicCompletion K]) ≠ 0 ∧
        (∀ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
          absoluteGaloisGroupMap ρ g ∈ N) ∧
        ∃ _ : IsIntegral 𝒪[v.adicCompletion K] (E⁄(v.adicCompletion K)),
          (integralModel 𝒪[v.adicCompletion K] (E⁄(v.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[v.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (v.adicCompletion K)] (Q : (E⁄(v.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0)) :
    IsSelmerAway E p S (D.descentClass hR) := by
  intro v hv
  rcases v with v | w
  · have hvS : v ∉ S := fun h => hv ⟨v, h, rfl⟩
    rcases hfin v hvS with ⟨ρ, hρ⟩ | ⟨ρ, hp, hunr, _, _⟩ | ⟨hp, htors⟩
    · rw [E.pointRes_eq_pointRes (placeEmb (Sum.inl v)) ρ, toPointH1,
        D.explicitCoeff1_descentClass, map_neg, hρ, neg_zero]
    · rw [E.pointRes_eq_pointRes (placeEmb (Sum.inl v)) ρ]
      exact D.pointRes_toPointH1_descentClass_eq_zero_of_unramified ρ hR hp hunr
    · classical
      exact pointRes_toPointH1_eq_zero_of_localTorsion_eq_zero E v hp htors _
  · rcases hinf w with hw | hsplit
    · have := subsingleton_absoluteGaloisGroup_of_isComplex w hw
      exact D.pointRes_toPointH1_descentClass_eq_zero_of_subsingleton _ hR
    · exact D.pointRes_toPointH1_descentClass_eq_zero_of_split _ hR hsplit

/-- **The Selmer conditions of a Kolyvagin class from the vanishing of `classQ`.** -/
theorem HeegnerSystem.isSelmerAway_kappa_of_classQ {ι : Type*} [DecidableEq ι]
    {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    (H : HeegnerSystem E p ι Γ A) (hA : ∀ s, ∀ a : A s, p • a = 0 → a = 0)
    (hm : IsUnit (p : K)) (s : Finset ι) (S : Set (HeightOneSpectrum (𝓞 K)))
    (hinf : ∀ w : InfinitePlace K, w.IsComplex ∨
      ∀ g : AbsoluteGaloisGroup w.Completion,
        absoluteGaloisGroupMap (placeEmb (Sum.inr w)) g ∈ (H.level s).N)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      (∃ ρ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        E.pointRes ρ (H.descentDatum hA s).classQ = 0) ∨
      (∃ ρ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        (p : 𝓀[v.adicCompletion K]) ≠ 0 ∧
        (∀ g ∈ separableClosureInertiaSubgroup (v.adicCompletion K),
          absoluteGaloisGroupMap ρ g ∈ (H.level s).N) ∧
        ∃ _ : IsIntegral 𝒪[v.adicCompletion K] (E⁄(v.adicCompletion K)),
          (integralModel 𝒪[v.adicCompletion K] (E⁄(v.adicCompletion K))).IsElliptic) ∨
      ((p : 𝓀[v.adicCompletion K]) ≠ 0 ∧
        ∀ [DecidableEq (v.adicCompletion K)] (Q : (E⁄(v.adicCompletion K)).toAffine.Point),
          p • Q = 0 → Q = 0)) :
    IsSelmerAway E p S (H.kappa hA hm s) :=
  (H.descentDatum hA s).isSelmerAway_of_classQ E _ S hinf hfin

end TauTrack.Kolyvagin
