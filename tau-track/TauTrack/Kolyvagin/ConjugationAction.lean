module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Restriction

/-!
# The action of `G ⧸ N` on the cohomology of a group identified with `N`

Let `N` be a normal subgroup of a topological group `G`, and `e : H ≃ₜ* N` an identification of a
topological group `H` with `N`. Let `M` be a discrete `G`-module and `M'` a discrete `H`-module
with an additive isomorphism `c : M ≃ M'` that is equivariant along `e`. For `g ∈ G`, conjugation
`v ↦ g⁻¹ v g` of `N`, read on `H` through `e`, and the action of `g` on `M`, read on `M'` through
`c`, form a compatible pair (`conjAut`, `conjCoeff`). It induces maps

`conj1 g : H¹(H, M') → H¹(H, M')`,  `conj2 g : H²(H, M') → H²(H, M')`.

For an extension of fields `F/k`, with `G = G_k`, `N` the subgroup fixing the image of `F` and
`H = G_F` (TauCeti's `galoisSubgroupEquiv`), this is the action of `Gal(F/k)` on `H¹(F, M)` for a
`G_k`-module `M`. For an imaginary quadratic field `K` it is the action of complex conjugation
in Kolyvagin's argument, and for `K_λ/ℚ_ℓ` at an inert prime it is the local action at `λ`.

## Main results

* `conj1_mul`: `conj1 (g' * g) = conj1 g' ∘ conj1 g`, an action.
* `conj1_apply_of_mem`: elements of `N` act trivially.
* `conj1_conj1_of_mul_self_mem`: if `g * g ∈ N` (for instance `N` of index two), `conj1 g` is an
  involution.
* `conj2_transport_explicitRes2`: on classes restricted from `G` and transported to `H`, `conj2 g`
  is the identity. For `M` the units of a separable closure this says that the action of
  `Gal(F/k)` fixes the classes of `Br F` restricted from `Br k`.

## The argument

`conjAut` and `conjCoeff` compose as `g` multiplies, by `explicitMap1_comp`. For `g = e h₀`, the
pair is conjugation by `h₀` inside `H` with the action of `h₀` on `M'`, which is the identity on
cohomology (`explicitMap1_eq_of_conj`). In degree two, the composite of the transport along
`(e, c)` with `(conjAut g, conjCoeff g)` is the transport after conjugation by `g` on `N`, and
conjugation fixes restricted classes (`explicitMap2_explicitRes2_of_conj`).
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open TauCeti.ContCohomology

variable {G : Type*} [Group G] [TopologicalSpace G] (N : Subgroup G)
  {H : Type*} [Group H] [TopologicalSpace H] (e : H ≃ₜ* N)

section Coefficients

variable {M : Type*} [AddCommGroup M] [DistribMulAction G M]
  {M' : Type*} [AddCommGroup M'] [DistribMulAction H M']
  (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m)

/-- The action of `g` on `M`, read on `M'` through `c`. -/
def conjCoeff (g : G) : M' →+ M' :=
  c.toAddMonoidHom.comp ((DistribSMul.toAddMonoidHom M g).comp c.symm.toAddMonoidHom)

omit [TopologicalSpace G] in
@[simp]
theorem conjCoeff_apply (g : G) (m : M') : conjCoeff c g m = c (g • c.symm m) :=
  rfl

include hc in
theorem symm_smul (h : H) (m : M') : c.symm (h • m) = e h • c.symm m := by
  apply c.injective
  rw [hc, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

omit [TopologicalSpace G] in
theorem conjCoeff_mul (g g' : G) (m : M') :
    conjCoeff c g' (conjCoeff c g m) = conjCoeff c (g' * g) m := by
  simp [mul_smul]

include hc in
theorem conjCoeff_of_mem (h₀ : H) (m : M') : conjCoeff c (e h₀ : G) m = h₀ • m := by
  rw [conjCoeff_apply, ← Subgroup.smul_def, hc, AddEquiv.apply_symm_apply]

end Coefficients

section Conjugation

variable [IsTopologicalGroup G] [hN : N.Normal]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conj_mem_of_normal (g : G) (v : N) : g⁻¹ * v * g ∈ N := by
  simpa using hN.conj_mem _ v.2 g⁻¹

/-- Conjugation `v ↦ g⁻¹ v g` of a normal subgroup, as a continuous homomorphism. -/
def conjNormal (g : G) : N →ₜ* N where
  toFun v := ⟨g⁻¹ * v * g, conj_mem_of_normal N g v⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left])
  continuous_toFun :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _

@[simp]
theorem coe_conjNormal (g : G) (v : N) : (conjNormal N g v : G) = g⁻¹ * v * g :=
  rfl

/-- Conjugation by `g` of `N`, read on `H` through `e`. -/
def conjAut (g : G) : H →ₜ* H :=
  (e.symm : N →ₜ* H).comp ((conjNormal N g).comp (e : H →ₜ* N))

@[simp]
theorem coe_conjAut (g : G) (h : H) : (e (conjAut N e g h) : G) = g⁻¹ * e h * g := by
  simp [conjAut]

theorem conjAut_mul (g g' : G) (h : H) :
    conjAut N e g (conjAut N e g' h) = conjAut N e (g' * g) h := by
  apply e.injective
  apply Subtype.ext
  simp only [coe_conjAut, mul_inv_rev]
  group

theorem conjAut_of_mem (h₀ h : H) : conjAut N e (e h₀) h = h₀⁻¹ * h * h₀ := by
  apply e.injective
  apply Subtype.ext
  simp

section Coefficients

variable {M : Type*} [AddCommGroup M] [DistribMulAction G M]
  {M' : Type*} [AddCommGroup M'] [DistribMulAction H M']
  (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m)

include hc in
theorem conjCoeff_smul (g : G) (h : H) (m : M') :
    conjCoeff c g (conjAut N e g h • m) = h • conjCoeff c g m := by
  simp only [conjCoeff_apply, symm_smul N e c hc, Subgroup.smul_def, coe_conjAut, ← hc,
    smul_smul]
  congr 2
  group

variable [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousSMul H M']

/-- **The action of `g ∈ G` on `H¹(H, M')`**: pullback along `(conjAut g, conjCoeff g)`. -/
noncomputable def conj1 (g : G) : H1 H M' →+ H1 H M' :=
  explicitMap1 H M' H M' (conjAut N e g) (conjCoeff c g) continuous_of_discreteTopology
    (conjCoeff_smul N e c hc g)

/-- `conj1` is an action: `conj1 (g' * g) = conj1 g' ∘ conj1 g`. -/
theorem conj1_mul (g g' : G) (x : H1 H M') :
    conj1 N e c hc (g' * g) x = conj1 N e c hc g' (conj1 N e c hc g x) := by
  have h := explicitMap1_comp H M' H M' (conjAut N e g) (conjCoeff c g)
    continuous_of_discreteTopology (conjCoeff_smul N e c hc g) H M' (conjAut N e g')
    (conjCoeff c g') continuous_of_discreteTopology (conjCoeff_smul N e c hc g')
  unfold conj1
  rw [← AddMonoidHom.comp_apply, ← h]
  refine DFunLike.congr_fun (explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_) x
  · ext h
    exact (conjAut_mul N e g g' h).symm
  · ext m
    exact (conjCoeff_mul c g g' m).symm

/-- **Elements of `N` act trivially on `H¹(H, M')`.** -/
theorem conj1_apply_of_mem (h₀ : H) (x : H1 H M') : conj1 N e c hc (e h₀ : G) x = x := by
  unfold conj1
  have hid := explicitMap1_id H M'
  rw [← explicitMap1_eq_of_conj H M' H M' (ContinuousMonoidHom.id H) (conjAut N e (e h₀))
    (AddMonoidHom.id M') (conjCoeff c (e h₀ : G)) continuous_id (fun _ _ => rfl) h₀
    (fun h => by rw [conjAut_of_mem]; rfl)
    (fun m => conjCoeff_of_mem N e c hc h₀ m)] at hid
  exact DFunLike.congr_fun hid x

/-- **An element whose square lies in `N` acts as an involution.** -/
theorem conj1_conj1_of_mul_self_mem {g : G} (hg : g * g ∈ N) (x : H1 H M') :
    conj1 N e c hc g (conj1 N e c hc g x) = x := by
  rw [← conj1_mul]
  obtain ⟨h₀, hh₀⟩ := e.surjective ⟨g * g, hg⟩
  have : g * g = (e h₀ : G) := by rw [hh₀]
  rw [this, conj1_apply_of_mem]

end Coefficients

section DegreeTwo

variable [IsTopologicalGroup H]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {M' : Type*} [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
  [DistribMulAction H M'] [ContinuousSMul H M']
  (c : M ≃+ M') (hc : ∀ (h : H) (m : M), c (e h • m) = h • c m)

/-- **The action of `g ∈ G` on `H²(H, M')`**: pullback along `(conjAut g, conjCoeff g)`. -/
noncomputable def conj2 (g : G) : H2 H M' →+ H2 H M' :=
  explicitMap2 H M' H M' (conjAut N e g) (conjCoeff c g) continuous_of_discreteTopology
    (conjCoeff_smul N e c hc g)

/-- The transport `H²(N, M) → H²(H, M')` along `(e, c)`. -/
noncomputable def transport2 : H2 N M →+ H2 H M' :=
  explicitMap2 N M H M' (e : H →ₜ* N) c.toAddMonoidHom continuous_of_discreteTopology hc

/-- **`G` fixes the classes restricted from `G`**: `conj2 g` is the identity on the transport of
`res_N x`. -/
theorem conj2_transport_explicitRes2 (g : G) (x : H2 G M) :
    conj2 N e c hc g (transport2 N e c hc (explicitRes2 G M N x)) =
      transport2 N e c hc (explicitRes2 G M N x) := by
  have hκ := inverseConjugation_smul_of_eq G M N N g (conjNormal N g) (coe_conjNormal N g)
    (DistribSMul.toAddMonoidHom M g) (fun _ => rfl)
  have h1 := explicitMap2_comp N M H M' (e : H →ₜ* N) c.toAddMonoidHom
    continuous_of_discreteTopology hc H M' (conjAut N e g) (conjCoeff c g)
    continuous_of_discreteTopology (conjCoeff_smul N e c hc g)
  have h2 := explicitMap2_comp N M N M (conjNormal N g) (DistribSMul.toAddMonoidHom M g)
    continuous_of_discreteTopology hκ H M' (e : H →ₜ* N) c.toAddMonoidHom
    continuous_of_discreteTopology hc
  have hres := explicitMap2_explicitRes2_of_conj G M N N g (conjNormal N g)
    (coe_conjNormal N g) (DistribSMul.toAddMonoidHom M g) (fun _ => rfl) x
  unfold conj2 transport2
  rw [← AddMonoidHom.comp_apply, ← h1]
  conv_rhs => rw [← hres, ← AddMonoidHom.comp_apply, ← h2]
  refine DFunLike.congr_fun (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ ?_ ?_) _
  · ext h
    simp [conjAut]
  · ext m
    simp

end DegreeTwo

end Conjugation

end TauTrack.Kolyvagin
