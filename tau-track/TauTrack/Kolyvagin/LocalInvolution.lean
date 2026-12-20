module

public import TauTrack.Kolyvagin.Conjugation
public import TauTrack.Kolyvagin.RhoBar
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
public import TauCeti.NumberTheory.LocalField.InertiaDegree
import all Mathlib.Algebra.Ring.Action.Submonoid
import all Mathlib.Probability.Kernel.Basic
import all Mathlib.Tactic.Simproc.IsIndecomposable
import all Mathlib.Topology.Algebra.MulAction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import Mathlib.Algebra.Order.Archimedean.Class
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.Tactic.AddGroup
import Mathlib.Tactic.Basify.Attr
import Mathlib.Tactic.CategoryTheory.Bicategory.PureCoherence
import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Monomial.Basic
import Mathlib.Tactic.DuplicateDecls
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.ITauto
import Mathlib.Tactic.Inclusion.Core.ToSet
import Mathlib.Tactic.Linarith.Oracle.FourierMotzkin
import Mathlib.Tactic.Linter.FindDeprecations
import Mathlib.Tactic.Matrix.Cert
import Mathlib.Tactic.ModCases
import Mathlib.Tactic.Simproc.IsIndecomposable
import Mathlib.Tactic.Widget.CommDiag
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified
import all Mathlib.Data.Seq.Defs
import all Mathlib.Data.Vector.Basic
import all Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.Unramified.Maximal
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
import all TauCeti.RepresentationTheory.Subrepresentation
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.ConjugationAction
import all TauTrack.Kolyvagin.LagrangianEigen
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Cases
import Mathlib.Tactic.CategoryTheory.Bicategory.Normalize
import Mathlib.Tactic.Clean
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
import Mathlib.Tactic.Echelon.Bareiss
import Mathlib.Tactic.Echelon.Rat
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.PNatToNat
import Mathlib.Tactic.Primality.Cert
import Mathlib.Tactic.Replace

/-!
# The local involution at a Kolyvagin prime

Let `F/k` be a quadratic extension of nonarchimedean local fields, embedded in `kˢ` by `σ₀`, `E/k`
an elliptic curve and `p` a prime with `p ≠ ℓ`, the residue characteristic. Let `Φ ∈ G_k` be such
that `Φ²` fixes `σ₀(F)` and is a Frobenius element of `F`, that inertia of `F` acts trivially on
`E[p]`, and that `Φ` acts on `E[p]` as an involution which is neither `1` nor `−1`.

**Theorem** (`lagrangianInvolution_galoisConj`). The action of `Φ` on `V = H¹(F, E[p])`
(`galoisConj`) makes the unramified classes `U` a `LagrangianInvolution` for the local Tate
pairing.

At a Kolyvagin prime `ℓ` for an imaginary quadratic field `K`, with `k = ℚ_ℓ`, `F = K_λ` and `Φ` an
arithmetic Frobenius of `ℚ_ℓ`, these are the hypotheses that the sheet `CS-KOLYVAGIN-K1` §2 lists:
`λ = ℓO_K` is inert, `E` has good reduction at `ℓ`, and `Frob_ℓ` acts on `E[p]` with eigenvalues
`1` and `−1`.

## The argument

* *Inertia.* `σ ∈ G_F` lies in the inertia group of `F` as soon as its image in `G_k` lies in that
  of `k` (`mem_separableClosureInertiaSubgroup_of_absoluteGaloisGroupMap_mem`): the maximal
  unramified extension of `F` is generated over `F` by roots of `X^{q_F^f} − X`, and
  `q_F = q_k^{f(F/k)}`. As inertia of `k` is normal, conjugation by `Φ` preserves inertia of `F`,
  and `galoisConj` preserves `U` (`galoisConj_mem_unramified`).
* *Frobenius.* Let `g_F ∈ G_F` correspond to `Φ²`. It acts trivially on `E[p]`, so evaluation of
  cocycles at `g_F` is defined on cohomology (`evalH1`). Conjugation by `Φ` fixes `g_F`, so
  `ev(Φ c) = Φ ev(c)` (`evalH1_galoisConj`). Every `P ∈ E[p]` is the value at `g_F` of an
  unramified class, inflated from a cocycle of `G_F/I_F ≅ Ẑ`
  (`exists_mem_unramified_evalH1_eq`). So `Φ = δ` on `U` would force `Φ = δ` on `E[p]`.
* With the isometry `localTateWeilPairing_galoisConj`, `lagrangianInvolution_unramified` applies.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology IntermediateField ValuativeRel

section Evaluation

variable {G : Type*} [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Evaluation at an element acting trivially**: `H¹(G, M) → M`, `[c] ↦ c(g)`. It is well
defined since every coboundary `h ↦ h m − m` vanishes at `g`. -/
noncomputable def evalH1 (g : G) (hg : ∀ m : M, g • m = m) : H1 G M →+ M :=
  QuotientAddGroup.lift _ ((Pi.evalAddMonoidHom (fun _ : G => M) g).comp (Z1 G M).subtype)
    (by
      intro f hf
      rw [AddSubgroup.mem_addSubgroupOf] at hf
      obtain ⟨m, hm⟩ := hf
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
        Pi.evalAddMonoidHom_apply, ← hm, d0_apply, hg, sub_self])

@[simp]
theorem evalH1_mk (g : G) (hg : ∀ m : M, g • m = m) (c : Z1 G M) :
    evalH1 g hg (c : H1 G M) = (c : G → M) g :=
  rfl

end Evaluation

section Inertia

variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra k F] [ValuativeExtension k F]

/-- **Inertia of `F` is the preimage of inertia of `k`.** If `τ : kˢ → Fˢ` is onto and the image
of `σ ∈ G_F` in `G_k` lies in the inertia group of `k`, then `σ` lies in that of `F`. -/
theorem mem_separableClosureInertiaSubgroup_of_absoluteGaloisGroupMap_mem
    (τ : SeparableClosure k →ₐ[k] SeparableClosure F) (hτ : Function.Surjective τ)
    {σ : AbsoluteGaloisGroup F}
    (hσ : absoluteGaloisGroupMap τ σ ∈ separableClosureInertiaSubgroup k) :
    σ ∈ separableClosureInertiaSubgroup F := by
  rw [separableClosureInertiaSubgroup_eq_fixingSubgroup, IntermediateField.mem_fixingSubgroup_iff,
    maximalUnramifiedExtension_eq_adjoin]
  simp only [← AlgEquiv.smul_def, forall_mem_adjoin_smul_eq_self_iff, Set.mem_ofPred_eq]
  rintro y ⟨f, hf, hy⟩
  obtain ⟨x, rfl⟩ := hτ y
  have hx : x ^ Nat.card 𝓀[k] ^ (inertiaDegree k F * f) = x := by
    apply τ.injective
    rw [map_pow, pow_mul, ← natCard_residueField k F]
    exact hy
  have hmem : x ∈ maximalUnramifiedExtension k (SeparableClosure k) :=
    (maximalUnramifiedExtension_eq_adjoin k _).ge
      (subset_adjoin _ _ ⟨_, mul_ne_zero inertiaDegree_pos.ne' hf, hx⟩)
  rw [AlgEquiv.smul_def, ← absoluteGaloisGroupMap_commutes τ σ x,
    mem_separableClosureInertiaSubgroup_iff.1 hσ x hmem]

variable (σ₀ : F →ₐ[k] SeparableClosure k) [Normal k F]

/-- **Conjugation by `g ∈ G_k` preserves the inertia group of `F`.** -/
theorem conjAut_mem_separableClosureInertiaSubgroup (g : AbsoluteGaloisGroup k)
    {σ : AbsoluteGaloisGroup F} (hσ : σ ∈ separableClosureInertiaSubgroup F) :
    conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₀) g σ ∈
      separableClosureInertiaSubgroup F := by
  refine mem_separableClosureInertiaSubgroup_of_absoluteGaloisGroupMap_mem
    (sepEquiv k F σ₀ : SeparableClosure k →ₐ[k] SeparableClosure F) (sepEquiv k F σ₀).surjective ?_
  rw [absoluteGaloisGroupMap_sepEquiv, coe_conjAut]
  have hk : (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ σ : AbsoluteGaloisGroup k) ∈
      separableClosureInertiaSubgroup k := by
    rw [← absoluteGaloisGroupMap_sepEquiv]
    exact AlgHom.map_absoluteGaloisGroupMap_separableClosureInertiaSubgroup_le
      (sepEquiv k F σ₀ : SeparableClosure k →ₐ[k] SeparableClosure F) ⟨σ, hσ, rfl⟩
  simpa using (separableClosureInertiaSubgroup_normal k).conj_mem _ hk g⁻¹

end Inertia

section Frobenius

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra k F] [ValuativeExtension k F] (σ₀ : F →ₐ[k] SeparableClosure k) [Normal k F]
  (W : WeierstrassCurve k) (p : ℕ)

/-- **`G_k` preserves the unramified classes** in `H¹(F, E[p])`. -/
theorem galoisConj_mem_unramified (g : AbsoluteGaloisGroup k)
    {x : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)} (hx : x ∈ unramified (W⁄F) p) :
    galoisConj k F σ₀ W p g x ∈ unramified (W⁄F) p := by
  rw [mem_unramified, mem_unramifiedTorsionCohomology_iff] at hx ⊢
  exact ContinuousMonoidHom.explicitRes1_explicitMap1_eq_zero_of_map_le _ _ _ _
    (by rintro _ ⟨σ, hσ, rfl⟩; exact conjAut_mem_separableClosureInertiaSubgroup σ₀ g hσ) hx

/-- The element of `G_F` corresponding to `Φ²`, for `Φ²` fixing `σ₀(F)`. -/
noncomputable abbrev frobSq (Φ : AbsoluteGaloisGroup k)
    (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) : AbsoluteGaloisGroup F :=
  (absoluteGaloisGroupEquivFixingSubgroup k F σ₀).symm ⟨Φ * Φ, hΦN⟩

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] [Normal k F] in
theorem coe_frobSq (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) :
    (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ (frobSq σ₀ Φ hΦN) : AbsoluteGaloisGroup k) =
      Φ * Φ := by
  simp [frobSq]

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] [Normal k F] in
/-- `Φ²` acts trivially on `E(Fˢ)[p]` when `Φ` is an involution of `E(kˢ)[p]`. -/
theorem frobSq_smul (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup)
    (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P) (P : (W⁄F).TorsionCoeff p) :
    frobSq σ₀ Φ hΦN • P = P := by
  obtain ⟨Q, rfl⟩ := (torsionEquiv k F σ₀ W p).surjective P
  rw [← torsionEquiv_smul, Subgroup.smul_def, coe_frobSq, mul_smul, hΦ2]

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] in
/-- Conjugation by `Φ` fixes the element corresponding to `Φ²`. -/
theorem conjAut_frobSq (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) :
    conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₀) Φ
      (frobSq σ₀ Φ hΦN) = frobSq σ₀ Φ hΦN := by
  apply (absoluteGaloisGroupEquivFixingSubgroup k F σ₀).injective
  apply Subtype.ext
  rw [coe_conjAut, coe_frobSq]
  group

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] in
/-- **Evaluation at `Φ²` intertwines `galoisConj Φ` with the action of `Φ` on `E[p]`.** -/
theorem evalH1_galoisConj (Φ : AbsoluteGaloisGroup k)
    (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P)
    (x : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)) :
    evalH1 (frobSq σ₀ Φ hΦN) (frobSq_smul σ₀ W p Φ hΦN hΦ2) (galoisConj k F σ₀ W p Φ x) =
      torsionEquiv k F σ₀ W p (Φ • (torsionEquiv k F σ₀ W p).symm
        (evalH1 (frobSq σ₀ Φ hΦN) (frobSq_smul σ₀ W p Φ hΦN hΦ2) x)) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [galoisConj, conj1]
    rw [explicitMap1_mk, evalH1_mk, evalH1_mk, cocyclesMap1_apply, conjAut_frobSq]
    rfl

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeExtension k F]
  [Normal k F] in
/-- **Every point of `E[p]` is the value at `Φ²` of an unramified class**, when `Φ²` is a
Frobenius element of `F` and inertia acts trivially on `E[p]`. -/
theorem exists_mem_unramified_evalH1_eq (hp : 0 < p) (Φ : AbsoluteGaloisGroup k)
    (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P)
    (hFrob : (frobSq σ₀ Φ hΦN : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F)
    (hI : ∀ i ∈ separableClosureInertiaSubgroup F, ∀ P : (W⁄F).TorsionCoeff p, i • P = P)
    (P : (W⁄F).TorsionCoeff p) :
    ∃ u ∈ unramified (W⁄F) p,
      evalH1 (frobSq σ₀ Φ hΦN) (frobSq_smul σ₀ W p Φ hΦN hΦ2) u = P := by
  have hP : P ∈ FixedPoints.addSubgroup (separableClosureInertiaSubgroup F)
      ((W⁄F).TorsionCoeff p) := fun i => hI i i.2 P
  have hfin : IsOfFinAddOrder (⟨P, hP⟩ : FixedPoints.addSubgroup _ _) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨p, hp, Subtype.ext (AddSubgroup.torsionBy.nsmul P)⟩
  obtain ⟨f, hf⟩ := exists_apply_unramifiedQuotientFrobenius_eq_of_isOfFinAddOrder F _ hfin
  refine ⟨explicitInfl1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)
    (separableClosureInertiaSubgroup F) (f : H1 _ _), explicitInfl1_mem_unramifiedH1 _, ?_⟩
  rw [explicitInfl1_mk, evalH1_mk, cocyclesMap1_apply]
  have hq : Subgroup.quotientMkContinuousMonoidHom (separableClosureInertiaSubgroup F)
      (frobSq σ₀ Φ hΦN) = unramifiedQuotientFrobenius F := hFrob
  rw [hq]
  exact congrArg Subtype.val hf

variable [Fact p.Prime]

/-- `galoisConj` as an `𝔽_p`-linear map. -/
noncomputable def galoisConjLin (g : AbsoluteGaloisGroup k) :
    H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p) →ₗ[ZMod p]
      H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p) :=
  (galoisConj k F σ₀ W p g).toZModLinearMap p

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeExtension k F] in
@[simp]
theorem galoisConjLin_apply (g : AbsoluteGaloisGroup k)
    (x : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)) :
    galoisConjLin σ₀ W p g x = galoisConj k F σ₀ W p g x :=
  rfl

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [ValuativeExtension k F] in
/-- **`Φ` is neither `1` nor `−1` on the unramified classes** when it is neither on `E[p]`. -/
theorem exists_galoisConj_ne_smul (Φ : AbsoluteGaloisGroup k)
    (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup) (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P)
    (hFrob : (frobSq σ₀ Φ hΦN : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F)
    (hI : ∀ i ∈ separableClosureInertiaSubgroup F, ∀ P : (W⁄F).TorsionCoeff p, i • P = P)
    (δ : ZMod p) (hΦne : ∃ P : W.TorsionCoeff p, Φ • P ≠ δ • P) :
    ∃ u ∈ unramified (W⁄F) p, galoisConjLin σ₀ W p Φ u ≠ δ • u := by
  obtain ⟨P, hP⟩ := hΦne
  set c := torsionEquiv k F σ₀ W p
  set ev := evalH1 (frobSq σ₀ Φ hΦN) (frobSq_smul σ₀ W p Φ hΦN hΦ2)
  obtain ⟨u, hu, hev⟩ := exists_mem_unramified_evalH1_eq σ₀ W p (Fact.out : p.Prime).pos Φ hΦN
    hΦ2 hFrob hI (c P)
  refine ⟨u, hu, fun h => hP (c.injective ?_)⟩
  have h1 := evalH1_galoisConj σ₀ W p Φ hΦN hΦ2 u
  have h2 : ev (δ • u) = δ • ev u := (ev.toZModLinearMap p).map_smul δ u
  have h3 : c (δ • P) = δ • c P := (c.toAddMonoidHom.toZModLinearMap p).map_smul δ P
  rw [galoisConjLin_apply] at h
  change ev _ = c (Φ • c.symm (ev u)) at h1
  rw [h, h2, hev, AddEquiv.symm_apply_apply] at h1
  rw [h3, ← h1]

/-- **The local structure at a Kolyvagin prime.** Let `Φ ∈ G_k` have square a Frobenius element of
`F` fixing `σ₀(F)`, let inertia of `F` act trivially on `E[p]`, and let `Φ` act on `E[p]` as an
involution that is neither `1` nor `−1`. Then `Φ` makes the unramified classes of `H¹(F, E[p])` a
`LagrangianInvolution` for the local Tate pairing. -/
theorem lagrangianInvolution_galoisConj (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension F ℓ]
    [W.IsElliptic] (hℓp : ¬ ℓ ∣ p) (hp : IsUnit (p : k)) (hpF : IsUnit (p : F))
    (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₀.fieldRange.fixingSubgroup)
    (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P)
    (hFrob : (frobSq σ₀ Φ hΦN : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F)
    (hI : ∀ i ∈ separableClosureInertiaSubgroup F, ∀ P : (W⁄F).TorsionCoeff p, i • P = P)
    (hΦne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, Φ • P ≠ δ • P) :
    LagrangianInvolution (localPairing (W⁄F) p hpF) (galoisConjLin σ₀ W p Φ)
      (unramified (W⁄F) p) :=
  lagrangianInvolution_unramified (W⁄F) ℓ hℓp hpF _
    (fun c => galoisConj_galoisConj k F σ₀ W p hΦN c)
    (fun a b => localTateWeilPairing_galoisConj k F σ₀ W p hp hpF Φ a b)
    (fun _ hu => galoisConj_mem_unramified σ₀ W p Φ hu)
    (fun δ hδ => exists_galoisConj_ne_smul σ₀ W p Φ hΦN hΦ2 hFrob hI δ (hΦne δ hδ))

end Frobenius

end TauTrack.Kolyvagin
