module

public import TauTrack.Kolyvagin.RhoBar
public import TauTrack.Kolyvagin.LocalAtKolyvaginPrime
public import TauTrack.Kolyvagin.ConjugationAction
public import TauTrack.LargeImage.SahRestriction
import all Mathlib.CategoryTheory.Conj
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.Geometry.Symplectic.AlmostComplex
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import all TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauTrack.Cohomology.Parabolic
import all TauTrack.FontaineLaffaille.OmegaTwo
import all TauTrack.Kolyvagin.ConjugationAction
import all TauTrack.Kolyvagin.RhoBar
import all TauTrack.S54.Gauss32
import all TauTrack.S56.Sha27ThreeMuLocal
import all TauTrack.Siegel.Hodge
import all TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# The joint image of two independent classes

Let `p` be an odd prime, `K` a field with `p ≠ 0` in `K`, and `E/K` an elliptic curve such that
the square of every additive automorphism of `E(Kˢ)[p]` is the action of an element of `G_K` (for
instance `K` quadratic over a field `k` over which `ρ̄_p` is surjective,
`TauTrack.Kolyvagin.exists_smul_eq_sq_of_rhoBarSurjective`). Let `U ⊆ G_K` be the subgroup acting
trivially on `E[p]`, so `U = G_{K(E[p])}`.

**Theorem** (`exists_mem_fixingSubgroup_apply_eq`). If `z₁, z₂` are cocycles whose classes in
`H¹(K, E[p])` are linearly independent over `𝔽_p`, then `u ↦ (z₁(u), z₂(u))` maps `U` onto
`E[p] × E[p]`.

On `U` the cocycles are homomorphisms, so the values form a subgroup of `E[p]²`, and it is stable
under `G_K` since `z(g u g⁻¹) = g • z(u)` for `u ∈ U` (`apply_conj_of_smul_eq_self`). A relation
`a z₁(u) + c z₂(u) = 0` on `U` says that the class `a [z₁] + c [z₂]` restricts to zero on `U`;
restriction to `U` is injective by Sah's lemma (lane A's
`TauTrack.LargeImage.explicitRes1_fixingSubgroup_injective`, with the element acting as `−1` from
`TauTrack.Kolyvagin.exists_smul_eq_neg`), so `a = c = 0`. The joint-image lemma
`TauTrack.Kolyvagin.eq_top_of_forall_relation` concludes.

**The eigen relation** (`conjCoeff_apply_conjAut_of_conj1_eq`). If a class `[z]` of `H¹(H, M')` is
an eigenvector, `g · [z] = δ [z]`, for the conjugation action of `g ∈ G` (`conj1`), then the
equality holds on the nose at every `h ∈ H` acting trivially on `M'`: the two cocycles differ by a
coboundary `h ↦ h m − m`, which vanishes there.

Classical: Gross, *Kolyvagin's work on modular elliptic curves* (1991), Prop. 9.1 and its use in
the choice of auxiliary primes.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology

section Cocycle

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

omit [ContinuousSMul G M] in
/-- A cocycle is additive on a product whose left factor acts trivially. -/
theorem apply_mul_of_smul_eq_self (z : Z1 G M) {g : G} (hg : ∀ m : M, g • m = m) (h : G) :
    (z : G → M) (g * h) = (z : G → M) g + (z : G → M) h := by
  rw [(mem_Z1_iff.1 z.2).2 g h, hg, add_comm]

omit [ContinuousSMul G M] in
/-- **Conjugates of trivially acting elements.** If `u` acts trivially, `z(g u g⁻¹) = g • z(u)`. -/
theorem apply_conj_of_smul_eq_self (z : Z1 G M) {u : G} (hu : ∀ m : M, u • m = m) (g : G) :
    (z : G → M) (g * u * g⁻¹) = g • (z : G → M) u := by
  have hz := (mem_Z1_iff.1 z.2).2
  have h2 : g • (z : G → M) g⁻¹ + (z : G → M) g = 0 := by
    rw [← hz, mul_inv_cancel, groupCohomology.map_one_of_isCocycle₁ hz]
  rw [hz (g * u) g⁻¹, hz g u, mul_smul, hu]
  calc g • (z : G → M) g⁻¹ + (g • (z : G → M) u + (z : G → M) g) =
      g • (z : G → M) u + (g • (z : G → M) g⁻¹ + (z : G → M) g) := by abel
    _ = g • (z : G → M) u := by rw [h2, add_zero]

/-- If a subgroup `S` acts trivially and a cocycle vanishes on `S`, its class restricts to zero
on `S`. -/
theorem explicitRes1_eq_zero_of_apply_eq_zero (S : Subgroup G) (c : Z1 G M)
    (hc : ∀ s ∈ S, (c : G → M) s = 0) : explicitRes1 G M S (c : H1 G M) = 0 := by
  rw [explicitRes1_mk]
  have : cocyclesMap1 G M S M (ContinuousMonoidHom.subgroupSubtype S) (AddMonoidHom.id M)
      continuous_id (ContinuousMonoidHom.id_subgroupSubtype_smul M S) c = 0 := by
    apply Subtype.ext
    funext s
    rw [cocyclesMap1_apply]
    exact hc s s.2
  rw [this]
  rfl

end Cocycle

/-- In a `ZMod p`-module, `a • m = a.val • m`. -/
theorem zmod_smul_eq_val_nsmul {p : ℕ} [NeZero p] {M : Type*} [AddCommGroup M]
    [Module (ZMod p) M] (a : ZMod p) (m : M) : a • m = a.val • m := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  exact Nat.cast_smul_eq_nsmul _ _ _

section JointImage

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (p : ℕ)

/-- The subgroup of `G_K` acting trivially on `E(Kˢ)[p]`, that is `G_{K(E[p])}`. -/
noncomputable abbrev torsionKernel : Subgroup (AbsoluteGaloisGroup K) :=
  fixingSubgroup (AbsoluteGaloisGroup K) (Set.univ : Set (W.TorsionCoeff p))

variable {W p}

theorem smul_eq_self_of_mem_torsionKernel {u : AbsoluteGaloisGroup K}
    (hu : u ∈ torsionKernel W p) (P : W.TorsionCoeff p) : u • P = P :=
  (mem_fixingSubgroup_iff _).1 hu P (Set.mem_univ P)

theorem conj_mem_torsionKernel {u : AbsoluteGaloisGroup K} (hu : u ∈ torsionKernel W p)
    (g : AbsoluteGaloisGroup K) : g * u * g⁻¹ ∈ torsionKernel W p := by
  refine (mem_fixingSubgroup_iff _).2 fun P _ => ?_
  rw [mul_smul, mul_smul, smul_eq_self_of_mem_torsionKernel hu, smul_inv_smul]

/-- The pairs of values of two cocycles on `G_{K(E[p])}`, an additive subgroup of `E[p]²`. -/
noncomputable def jointValues (z₁ z₂ : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)) :
    AddSubgroup (W.TorsionCoeff p × W.TorsionCoeff p) where
  carrier := {w | ∃ u ∈ torsionKernel W p,
    ((z₁ : AbsoluteGaloisGroup K → W.TorsionCoeff p) u,
      (z₂ : AbsoluteGaloisGroup K → W.TorsionCoeff p) u) = w}
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨u', hu', rfl⟩
    refine ⟨u * u', mul_mem hu hu', ?_⟩
    rw [apply_mul_of_smul_eq_self z₁ (smul_eq_self_of_mem_torsionKernel hu),
      apply_mul_of_smul_eq_self z₂ (smul_eq_self_of_mem_torsionKernel hu)]
    rfl
  zero_mem' := ⟨1, one_mem _, by
    rw [groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 z₁.2).2,
      groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 z₂.2).2]
    rfl⟩
  neg_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u⁻¹, inv_mem hu, ?_⟩
    have h₁ := groupCohomology.map_inv_of_isCocycle₁ (mem_Z1_iff.1 z₁.2).2 u
    have h₂ := groupCohomology.map_inv_of_isCocycle₁ (mem_Z1_iff.1 z₂.2).2 u
    rw [smul_eq_self_of_mem_torsionKernel hu] at h₁ h₂
    rw [h₁, h₂]
    rfl

/-- **The joint image of two independent classes.** If `p` is odd and invertible in `K`, the
square of every additive automorphism of `E(Kˢ)[p]` is the action of an element of `G_K`, and the
classes of `z₁, z₂` are linearly independent over `𝔽_p`, then every pair `(x, y)` of points of
`E[p]` is `(z₁(u), z₂(u))` for some `u ∈ G_{K(E[p])}`. -/
theorem exists_mem_torsionKernel_apply_eq [Fact p.Prime] [W.IsElliptic] (hp : p ≠ 2)
    (hpK : IsUnit (p : K))
    (hsq : ∀ A : W.TorsionCoeff p ≃+ W.TorsionCoeff p,
      ∃ g : AbsoluteGaloisGroup K, ∀ P, g • P = A (A P))
    (z₁ z₂ : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p))
    (hli : LinearIndependent (ZMod p)
      ![(z₁ : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)),
        (z₂ : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p))])
    (x y : W.TorsionCoeff p) :
    ∃ u ∈ torsionKernel W p, (z₁ : AbsoluteGaloisGroup K → W.TorsionCoeff p) u = x ∧
      (z₂ : AbsoluteGaloisGroup K → W.TorsionCoeff p) u = y := by
  set b := torsionCoeffBasis W p hpK
  have hinj := TauTrack.LargeImage.explicitRes1_fixingSubgroup_injective W p hp
    (exists_smul_eq_neg hsq b)
  set A := jointValues z₁ z₂ with hA
  have hW : ∀ g : AbsoluteGaloisGroup K, ∀ w ∈ AddSubgroup.toZModSubmodule p A,
      g • w ∈ AddSubgroup.toZModSubmodule p A := by
    rintro g _ ⟨u, hu, rfl⟩
    refine ⟨g * u * g⁻¹, conj_mem_torsionKernel hu g, ?_⟩
    rw [apply_conj_of_smul_eq_self z₁ (smul_eq_self_of_mem_torsionKernel hu),
      apply_conj_of_smul_eq_self z₂ (smul_eq_self_of_mem_torsionKernel hu)]
    rfl
  have hrel : ∀ a c : ZMod p, (∀ w ∈ AddSubgroup.toZModSubmodule p A,
      a • w.1 + c • w.2 = 0) → a = 0 ∧ c = 0 := by
    intro a c hac
    set z : Z1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p) := a.val • z₁ + c.val • z₂
    have hz : (z : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)) =
        a • (z₁ : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)) +
          c • (z₂ : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)) := by
      rw [zmod_smul_eq_val_nsmul a, zmod_smul_eq_val_nsmul c]
      rfl
    have hres : explicitRes1 _ _ (torsionKernel W p)
        (z : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff p)) = 0 := by
      refine explicitRes1_eq_zero_of_apply_eq_zero _ z fun u hu => ?_
      have := hac _ ⟨u, hu, rfl⟩
      rw [zmod_smul_eq_val_nsmul a, zmod_smul_eq_val_nsmul c] at this
      exact this
    rw [← map_zero (explicitRes1 _ _ (torsionKernel W p))] at hres
    have h0 := hinj hres
    rw [hz] at h0
    exact LinearIndependent.pair_iff.1 hli a c h0
  have htop := eq_top_of_forall_relation hsq hp b _ hW hrel
  have hxy : (x, y) ∈ AddSubgroup.toZModSubmodule p A := htop ▸ Submodule.mem_top
  obtain ⟨u, hu, huxy⟩ := hxy
  exact ⟨u, hu, congrArg Prod.fst huxy, congrArg Prod.snd huxy⟩

end JointImage

section Eigen

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [N.Normal] {H : Type*} [Group H] [TopologicalSpace H] (e : H ≃ₜ* N)
  {M : Type*} [AddCommGroup M] [DistribMulAction G M]
  {M' : Type*} [AddCommGroup M'] [DistribMulAction H M']
  (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m)
  [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousSMul H M']

/-- **The eigen relation holds on the nose where the action is trivial.** If
`g · [z] = n • [z]` in `H¹(H, M')`, then `g · z(g⁻¹ h g) = n • z(h)` for every `h ∈ H` acting
trivially on `M'`, where `g⁻¹ h g` is read in `H` through `e`. -/
theorem conjCoeff_apply_conjAut_of_conj1_eq (g : G) (z : Z1 H M') (n : ℕ)
    (hz : conj1 N e c hc g (z : H1 H M') = n • (z : H1 H M')) {h : H}
    (hh : ∀ m : M', h • m = m) :
    conjCoeff c g ((z : H → M') (conjAut N e g h)) = n • (z : H → M') h := by
  unfold conj1 at hz
  rw [explicitMap1_mk] at hz
  change ((cocyclesMap1 H M' H M' (conjAut N e g) (conjCoeff c g) continuous_of_discreteTopology
    (conjCoeff_smul N e c hc g) z : Z1 H M') : H1 H M') = ((n • z : Z1 H M') : H1 H M') at hz
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hz
  obtain ⟨m, hm⟩ := hz
  have hmh := congrFun hm h
  rw [d0_apply, hh, sub_self] at hmh
  have h' : -(conjCoeff c g ((z : H → M') (conjAut N e g h))) + n • (z : H → M') h = 0 := by
    rw [hmh]
    rfl
  rw [neg_add_eq_zero] at h'
  exact h'

end Eigen

end TauTrack.Kolyvagin
