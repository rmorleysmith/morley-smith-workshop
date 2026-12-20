module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# `H¹` of a compact group with discrete coefficients is torsion

Let `G` be a compact topological group, for instance a profinite group, acting continuously on a
discrete abelian group `M`. Every class of the explicit first cohomology group
`TauCeti.ContCohomology.H1 G M = Z¹/B¹` is killed by the index of an open subgroup of `G`, so
`H¹(G, M)` is a torsion group.

A continuous cocycle `c : G → M` is locally constant, `M` being discrete, and a locally constant
function on a compact group is invariant under right translation by an open subgroup `U`
(`TauCeti.isOpen_rightTranslationStabilizer`). Since `c 1 = 0`, the cocycle vanishes on `U`. An open
subgroup of a compact group has finite index, and for a cocycle vanishing on a subgroup `U` of
finite index

```text
[G : U] • c = d⁰ (-∑_{q ∈ G ⧸ U} c (q.out)),
```

which is the identity `cor¹ (res c) = [G : U] • c + d⁰ (∑ c (q.out))` of
`TauCeti.ContCohomology.cochainsCor1_res` at `res c = 0`. No total disconnectedness is used.

TauCeti proves the same statement for the canonical model, Mathlib's `continuousCohomology (n + 1)`
of a discrete `TopRep` (`TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology`); its
comparison with the explicit `H1` (`explicitH1AddEquivContinuousCohomology`) asks for `G` and `M`
in one universe. The statements here are on the explicit model, in two universes, which is the
model in which `WeierstrassCurve.sha` is defined.

## Main results

* `index_nsmul_eq_d0_of_forall_mem_eq_zero`: the cochain identity above, with no topology.
* `exists_openSubgroup_index_nsmul_H1_eq_zero`: every class of `H¹(G, M)` is killed by the index of
  an open subgroup.
* `exists_ne_zero_nsmul_H1_eq_zero`, `isAddTorsion_H1`: `H¹(G, M)` is torsion.
-/

@[expose] public section

open TauCeti TauCeti.ContCohomology

namespace TauTrack.Unramified

universe u v

section Cochain

variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- **A cocycle vanishing on a subgroup of finite index is killed by the index, up to an explicit
coboundary**: `[G : U] • c = d⁰ (-∑_{q ∈ G ⧸ U} c (q.out))`. -/
theorem index_nsmul_eq_d0_of_forall_mem_eq_zero (U : Subgroup G) [U.FiniteIndex] {c : G → M}
    (hc : groupCohomology.IsCocycle₁ c) (hU : ∀ u ∈ U, c u = 0) :
    U.index • c = d0 G M (-∑ q : G ⧸ U, c q.out) := by
  have h := cochainsCor1_res G M U Quotient.out Quotient.out_eq hc
  have h0 : (fun x : U => c (x : G)) = 0 := funext fun x => hU x x.2
  rw [h0, map_zero] at h
  rw [map_neg, eq_neg_iff_add_eq_zero]
  exact h.symm

/-- A cocycle vanishing on a subgroup of finite index has its index multiple in `B¹`. -/
theorem index_nsmul_mem_B1_of_forall_mem_eq_zero (U : Subgroup G) [U.FiniteIndex] {c : G → M}
    (hc : groupCohomology.IsCocycle₁ c) (hU : ∀ u ∈ U, c u = 0) :
    U.index • c ∈ B1 G M := by
  rw [index_nsmul_eq_d0_of_forall_mem_eq_zero U hc hU]
  exact d0_mem_B1 _

end Cochain

section Compact

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [IsTopologicalAddGroup M] [DistribMulAction G M] [ContinuousSMul G M]

/-- **`H¹` of a compact group with discrete coefficients is killed by finite indices**: every class
of `H¹(G, M)` is annihilated by the index `[G : U]` of some open subgroup `U` of `G`. -/
theorem exists_openSubgroup_index_nsmul_H1_eq_zero (x : H1 G M) :
    ∃ U : OpenSubgroup G, (U : Subgroup G).index ≠ 0 ∧ (U : Subgroup G).index • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.1 c.property
    have hlc : IsLocallyConstant (c : G → M) := (IsLocallyConstant.iff_continuous _).2 hcont
    let U : OpenSubgroup G :=
      ⟨rightTranslationStabilizer (c : G → M), isOpen_rightTranslationStabilizer hlc⟩
    have hfin : Finite (G ⧸ (U : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    have hfi : (U : Subgroup G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hU : ∀ u ∈ (U : Subgroup G), (c : G → M) u = 0 := fun u hu => by
      have h1 := mem_rightTranslationStabilizer.1 hu 1
      rwa [one_mul, map_one_of_mem_Z1 c.property] at h1
    refine ⟨U, Subgroup.FiniteIndex.index_ne_zero, ?_⟩
    have hns : (((U : Subgroup G).index • c : Z1 G M) : H1 G M) =
        (U : Subgroup G).index • (c : H1 G M) :=
      map_nsmul (H1pi G M) (U : Subgroup G).index c
    rw [← hns, H1pi_eq_zero_iff, AddSubgroup.coe_nsmul]
    exact index_nsmul_mem_B1_of_forall_mem_eq_zero (U : Subgroup G) hcoc hU

/-- Every class of `H¹(G, M)`, for `G` compact and `M` discrete, is killed by a non-zero natural
number. -/
theorem exists_ne_zero_nsmul_H1_eq_zero (x : H1 G M) : ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨U, hU0, hU⟩ := exists_openSubgroup_index_nsmul_H1_eq_zero x
  exact ⟨_, hU0, hU⟩

variable (G M) in
/-- **`H¹` of a compact group with discrete coefficients is torsion.** -/
theorem isAddTorsion_H1 : IsAddTorsion (H1 G M) := fun x => by
  obtain ⟨n, hn0, hn⟩ := exists_ne_zero_nsmul_H1_eq_zero x
  exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn0, hn⟩

end Compact

end TauTrack.Unramified
