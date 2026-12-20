module

public import TauTrack.Kolyvagin.LocalFrobenius
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Topology

/-!
# Unramified classes are determined by their value at Frobenius

Let `F` be a nonarchimedean local field, `W'` a Weierstrass curve over `F` and `g ∈ G_F` an
element mapping to the arithmetic Frobenius of the unramified quotient `G_F ⧸ I_F`. If inertia and
`g` act trivially on `E(Fˢ)[p]`, an unramified class `u ∈ H¹(F, E[p])` with `u(g) = 0` is zero.
Indeed a representative cocycle vanishes on inertia, since its restriction there is a coboundary
for the trivial action, and at `g`; and `g` together with inertia generates `G_F` topologically,
because `g` maps to a topological generator of `G_F ⧸ I_F ≃ ℤ̂`.

This is the step of Kolyvagin's argument that turns the vanishing of a Frobenius value into the
vanishing of a localization (the hypothesis `cheb_one` of `TauTrack.Kolyvagin.KolyvaginArgument`).

## Main results

* `TauTrack.Kolyvagin.apply_eq_zero_of_explicitRes1_eq_zero`: a cocycle whose class restricts to
  zero on a subgroup acting trivially vanishes on that subgroup.
* `TauTrack.Kolyvagin.topologicalClosure_zpowers_sup_separableClosureInertiaSubgroup`: a Frobenius
  and inertia generate `G_F` topologically.
* `TauTrack.Kolyvagin.eq_zero_of_mem_unramified_of_evalH1_eq_zero`: unramified classes are
  determined by their value at Frobenius.
* `TauTrack.Kolyvagin.evalH1_torsionRes`: the value at `g` of a restricted class is the value of
  the class at the image of `g`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology ValuativeRel

section Vanishing

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- If a subgroup `S` acts trivially on `M`, a cocycle whose class restricts to zero on `S`
vanishes on `S`: the restricted class is a coboundary for the trivial action, hence zero. -/
theorem apply_eq_zero_of_explicitRes1_eq_zero (S : Subgroup G)
    (hS : ∀ s ∈ S, ∀ m : M, s • m = m) (c : Z1 G M)
    (hc : explicitRes1 G M S (c : H1 G M) = 0) {s : G} (hs : s ∈ S) : (c : G → M) s = 0 := by
  have htriv : ∀ (t : S) (m : M), t • m = m := fun t m => by
    rw [Subgroup.smul_def]
    exact hS t t.2 m
  rw [explicitRes1_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
    B1_eq_bot_of_smul_eq_self htriv, AddSubgroup.mem_bot] at hc
  simpa [cocyclesMap1_apply] using congrFun hc ⟨s, hs⟩

end Vanishing

section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **A Frobenius and inertia generate `G_F` topologically**, in the separable-closure model. -/
theorem topologicalClosure_zpowers_sup_separableClosureInertiaSubgroup
    {g : AbsoluteGaloisGroup F}
    (hg : (g : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F) :
    (Subgroup.zpowers g ⊔ separableClosureInertiaSubgroup F).topologicalClosure = ⊤ := by
  set e := quotientSeparableClosureInertiaSubgroupEquivZHat F
  let r : AbsoluteGaloisGroup F →* _ :=
    e.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' (separableClosureInertiaSubgroup F))
  have hr : Continuous r := e.continuous.comp continuous_quot_mk
  set C := (Subgroup.zpowers g ⊔ separableClosureInertiaSubgroup F).topologicalClosure
  have hker : r.ker ≤ C := by
    intro x hx
    have hx1 : (x : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) = 1 := by
      apply e.injective
      rw [map_one]
      exact hx
    rw [QuotientGroup.eq_one_iff] at hx1
    exact Subgroup.le_topologicalClosure _ (le_sup_right (a := Subgroup.zpowers g) hx1)
  have hrg : r g = zHat.gen := by
    change e (g : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) = zHat.gen
    rw [hg, quotientSeparableClosureInertiaSubgroupEquivZHat_unramifiedQuotientFrobenius]
  have hmap : C.map r = ⊤ := by
    rw [r.map_topologicalClosure hr _ (Subgroup.isClosed_topologicalClosure _).isCompact]
    refine top_le_iff.1 ?_
    rw [← zHat.topologicalClosure_zpowers_gen]
    refine Subgroup.topologicalClosure_mono ?_
    rw [Subgroup.zpowers_le, ← hrg]
    exact Subgroup.mem_map_of_mem r
      (le_sup_left (b := separableClosureInertiaSubgroup F) (Subgroup.mem_zpowers g))
  rw [← Subgroup.comap_map_eq_self hker, hmap, Subgroup.comap_top]

variable (W' : WeierstrassCurve F) (p : ℕ)

/-- **Unramified classes are determined by their value at Frobenius.** If `g` maps to the
arithmetic Frobenius of `G_F ⧸ I_F` and inertia and `g` act trivially on `E(Fˢ)[p]`, an unramified
class vanishing at `g` is zero. -/
theorem eq_zero_of_mem_unramified_of_evalH1_eq_zero {g : AbsoluteGaloisGroup F}
    (hg : (g : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F)
    (hgP : ∀ P : W'.TorsionCoeff p, g • P = P)
    (hI : ∀ i ∈ separableClosureInertiaSubgroup F, ∀ P : W'.TorsionCoeff p, i • P = P)
    {u : H1 (AbsoluteGaloisGroup F) (W'.TorsionCoeff p)} (hu : u ∈ unramified W' p)
    (h0 : evalH1 g hgP u = 0) : u = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [mem_unramified, mem_unramifiedTorsionCohomology_iff] at hu
  have hzI : ∀ i ∈ separableClosureInertiaSubgroup F,
      (z : AbsoluteGaloisGroup F → W'.TorsionCoeff p) i = 0 :=
    fun i hi => apply_eq_zero_of_explicitRes1_eq_zero _ hI z hu hi
  have hzg : (z : AbsoluteGaloisGroup F → W'.TorsionCoeff p) g = 0 := h0
  have hz := mem_Z1_iff.1 z.property
  have hzero : (z : AbsoluteGaloisGroup F → W'.TorsionCoeff p) = 0 := by
    refine groupCohomology.eq_zero_of_eqOn_zero_of_topologicalClosure_closure_eq_top hz.2 hz.1
      (s := {g} ∪ (separableClosureInertiaSubgroup F : Set (AbsoluteGaloisGroup F))) ?_ ?_
    · rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, Subgroup.closure_eq]
      exact topologicalClosure_zpowers_sup_separableClosureInertiaSubgroup hg
    · rintro x (rfl | hx)
      · exact hzg
      · exact hzI x hx
  have hz0 : z = 0 := Subtype.ext hzero
  rw [hz0]
  rfl

end Local

/-- **Evaluation of a restricted class.** The value at `g ∈ G_L` of the restriction along `τ` of
the class of a cocycle `c` is the image of `c` at `absoluteGaloisGroupMap τ g`. -/
theorem evalH1_torsionRes {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (τ : SeparableClosure K →ₐ[K] SeparableClosure L) (p : ℕ)
    (g : AbsoluteGaloisGroup L) (hg : ∀ P : (W⁄L).TorsionCoeff p, g • P = P)
    (c : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)) :
    evalH1 g hg (W.torsionRes τ p (c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p))) =
      W.torsionCoeffBaseChange τ p
        ((c : AbsoluteGaloisGroup K → W.TorsionCoeff p) (absoluteGaloisGroupMap τ g)) := by
  rw [torsionRes_eq_explicitMap1, explicitMap1_mk, evalH1_mk, cocyclesMap1_apply]

end TauTrack.Kolyvagin
