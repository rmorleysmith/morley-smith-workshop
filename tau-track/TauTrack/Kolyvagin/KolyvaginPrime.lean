module

public import TauTrack.Kolyvagin.GlobalFrobenius
public import TauTrack.Kolyvagin.LocalGlobal
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic

/-!
# The local square at a place of a quadratic extension

Let `K/k` be a quadratic extension of number fields embedded in `kˢ` by `σ₀`, `v` a finite place
of `k` and `w` a place of `K` above `v`. This file fixes the data through which Kolyvagin's
argument localizes at `w`:

* an embedding `σ₁ : K_w → k_vˢ` over `k_v` (`localEmb`) and a localization `τ_w : Kˢ → K_wˢ`
  over `K` (`localization`);
* the embedding `ι : kˢ → k_vˢ` over `k` that makes the square of separable closures commute
  (`sepLocalization`, `sepLocalization_spec`); on `σ₀(K)` it is `σ₁` (`sepLocalization_apply`);
* a Frobenius element `Φ ∈ G_{k_v}` (`frobLift`).

**Theorem.** Let `τ ∈ G_k` not fix `σ₀(K)`, and let the residue degree `f(K_w/k_v)` be different
from `1`. Then:

* `Φ` does not fix `σ₁(K_w)` (`frobLift_not_mem_fixingSubgroup`): its image in the unramified
  quotient `ℤ̂` of `G_{k_v}` is `1`, while that of `G_{K_w}` is `f ℤ̂`;
* `ι^*(Φ)` does not fix `σ₀(K)` (`absoluteGaloisGroupMap_not_mem_fixingSubgroup`): an element of
  `G_{k_v}` whose image fixes `σ₀(K)` fixes `σ₁(K)`, hence `σ₁(K_w)` by continuity
  (Tau Ceti's `mem_fixingSubgroup_fieldRange_of_forall_apply_algebraMap`);
* localization at `w` carries the action of `τ` on `H¹(K, E[p])` to the action of `Φ` on
  `H¹(K_w, E[p])` (`torsionRes_galoisConj_frobLift`): `τ` and `ι^*(Φ)` both lie outside the
  index-two subgroup `G_K`, so they act alike on `H¹(K, E[p])`, and the square does the rest
  (`TauTrack.Kolyvagin.torsionRes_galoisConj`).

Conversely, if `ι^*(Φ)` does not fix `σ₀(K)` and `w` is unramified over `v`, then `f = 2`
(`inertiaDegree_eq_two`): `e f = [K_w : k_v] ≤ [K : k] = 2`, and `f = 1` would make
`K_w = k_v`, fixed by `Φ`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology IntermediateField ValuativeRel IsDedekindDomain
  NumberField
open scoped AdicCompletionExtension

section FrobeniusLift

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A Frobenius element of `G_F`, in the separable-closure model: the restriction of a chosen
arithmetic Frobenius lift. -/
noncomputable def frobLift : AbsoluteGaloisGroup F :=
  absoluteGaloisGroupRestrictEquiv F (Classical.choose (exists_isArithFrobeniusLift F))

theorem mk_frobLift :
    (frobLift F : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F :=
  (unramifiedQuotientFrobenius_eq_mk_of_isArithFrobeniusLift
    (Classical.choose_spec (exists_isArithFrobeniusLift F))).symm

end FrobeniusLift

section NotMem

variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra k F] [ValuativeExtension k F] [FiniteDimensional k F] (σ₁ : F →ₐ[k] SeparableClosure k)

/-- **A Frobenius does not fix an extension of residue degree `f ≠ 1`.** The image in `ℤ̂` of an
element of `G_F` is divisible by `f`, while that of a Frobenius of `k` is `1`. -/
theorem frobLift_not_mem_fixingSubgroup (hf : inertiaDegree k F ≠ 1) :
    frobLift k ∉ σ₁.fieldRange.fixingSubgroup := by
  intro hmem
  obtain ⟨g, hg⟩ := (absoluteGaloisGroupEquivFixingSubgroup k F σ₁).surjective ⟨_, hmem⟩
  set t := (absoluteGaloisGroupRestrictEquiv F).symm g
  have h1 : absoluteGaloisGroupRestrictEquiv k (absoluteGaloisGroupExtend k F σ₁ t) =
      absoluteGaloisGroupRestrictEquiv k (Classical.choose (exists_isArithFrobeniusLift k)) := by
    rw [absoluteGaloisGroupRestrictEquiv_absoluteGaloisGroupExtend k F σ₁ t]
    simp only [t, ContinuousMulEquiv.apply_symm_apply]
    exact congrArg Subtype.val hg
  have h3 := Classical.choose_spec (exists_isArithFrobeniusLift k)
  rw [← (absoluteGaloisGroupRestrictEquiv k).injective h1] at h3
  have h4 := inertiaDegree_dvd_of_restrictMaximalUnramifiedHom_absoluteGaloisGroupExtend_eq_zpow
    σ₁ (m := 1) (by rw [zpow_one]; exact h3)
  exact hf (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h4)

end NotMem

section Index

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (σ₀ : K →ₐ[k] SeparableClosure k)

/-- `G_K` has index `[K : k]` in `G_k`; here, two. -/
theorem index_fixingSubgroup_fieldRange (hK : Module.finrank k K = 2) :
    σ₀.fieldRange.fixingSubgroup.index = 2 := by
  rw [← finrank_eq_fixingSubgroup_index, ← hK]
  exact (AlgEquiv.ofInjectiveField σ₀).symm.toLinearEquiv.finrank_eq

/-- Two elements outside `G_K` differ by an element of `G_K`. -/
theorem inv_mul_mem_of_not_mem (hK : Module.finrank k K = 2) {g g' : AbsoluteGaloisGroup k}
    (hg : g ∉ σ₀.fieldRange.fixingSubgroup) (hg' : g' ∉ σ₀.fieldRange.fixingSubgroup) :
    g'⁻¹ * g ∈ σ₀.fieldRange.fixingSubgroup :=
  (Subgroup.mul_mem_iff_of_index_two (index_fixingSubgroup_fieldRange σ₀ hK)).2
    (iff_of_false (fun h => hg' (by simpa using inv_mem h)) hg)

end Index

section Square

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
  (σ₀ : K →ₐ[k] SeparableClosure k)
  (v : HeightOneSpectrum (𝓞 k)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]

/-- An embedding `K_w → k_vˢ` over `k_v`. -/
noncomputable def localEmb :
    w.adicCompletion K →ₐ[v.adicCompletion k] SeparableClosure (v.adicCompletion k) :=
  IsSepClosed.lift

/-- A localization `Kˢ → K_wˢ` over `K`. -/
noncomputable def localization :
    SeparableClosure K →ₐ[K] SeparableClosure (w.adicCompletion K) :=
  IsSepClosed.lift

/-- The embedding `kˢ → k_vˢ` over `k` completing the square: `σ₁^{-1} ∘ τ_w ∘ σ₀`, read on
separable closures. -/
noncomputable def sepLocalization :
    SeparableClosure k →ₐ[k] SeparableClosure (v.adicCompletion k) where
  toRingHom :=
    ((sepEquiv (v.adicCompletion k) (w.adicCompletion K) (localEmb v w)).symm :
      SeparableClosure (w.adicCompletion K) →+* SeparableClosure (v.adicCompletion k)).comp
      ((localization w : SeparableClosure K →+* SeparableClosure (w.adicCompletion K)).comp
        (sepEquiv k K σ₀ : SeparableClosure k →+* SeparableClosure K))
  commutes' a := by
    change (sepEquiv (v.adicCompletion k) (w.adicCompletion K) (localEmb v w)).symm
      (localization w (sepEquiv k K σ₀ (algebraMap k _ a))) = _
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply k K (SeparableClosure K),
      AlgHom.commutes, IsScalarTower.algebraMap_apply K (w.adicCompletion K),
      ← IsScalarTower.algebraMap_apply k K (w.adicCompletion K),
      IsScalarTower.algebraMap_apply k (v.adicCompletion k) (w.adicCompletion K),
      ← IsScalarTower.algebraMap_apply (v.adicCompletion k) (w.adicCompletion K), AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]

/-- **The square commutes.** -/
theorem sepLocalization_spec (y : SeparableClosure k) :
    sepEquiv (v.adicCompletion k) (w.adicCompletion K) (localEmb v w)
        (sepLocalization σ₀ v w y) = localization w (sepEquiv k K σ₀ y) :=
  AlgEquiv.apply_symm_apply _ _

/-- On `σ₀(K)`, `ι` is `σ₁`. -/
theorem sepLocalization_apply (x : K) :
    sepLocalization σ₀ v w (σ₀ x) = localEmb v w (algebraMap K (w.adicCompletion K) x) := by
  apply (sepEquiv (v.adicCompletion k) (w.adicCompletion K) (localEmb v w)).injective
  rw [sepLocalization_spec, sepEquiv, sepEquiv, separableClosureAlgEquiv_apply,
    separableClosureAlgEquiv_apply, separableClosureRingEquiv_symm_apply_eq_algebraMap,
    separableClosureRingEquiv_symm_apply_eq_algebraMap, AlgHom.commutes]
  rfl

/-- If `Φ ∈ G_{k_v}` fixes `σ₁(K_w)`, then `ι^*(Φ)` fixes `σ₀(K)`. -/
theorem absoluteGaloisGroupMap_mem_fixingSubgroup {Φ : AbsoluteGaloisGroup (v.adicCompletion k)}
    (h : Φ ∈ (localEmb v w).fieldRange.fixingSubgroup) :
    absoluteGaloisGroupMap (sepLocalization σ₀ v w) Φ ∈ σ₀.fieldRange.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  apply (sepLocalization σ₀ v w).injective
  change sepLocalization σ₀ v w (absoluteGaloisGroupMap (sepLocalization σ₀ v w) Φ (σ₀ x)) =
    sepLocalization σ₀ v w (σ₀ x)
  rw [absoluteGaloisGroupMap_commutes, sepLocalization_apply]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)

/-- If `ι^*(Φ)` fixes `σ₀(K)`, then `Φ` fixes `σ₁(K_w)`. -/
theorem mem_fixingSubgroup_of_absoluteGaloisGroupMap_mem
    {Φ : AbsoluteGaloisGroup (v.adicCompletion k)}
    (h : absoluteGaloisGroupMap (sepLocalization σ₀ v w) Φ ∈ σ₀.fieldRange.fixingSubgroup) :
    Φ ∈ (localEmb v w).fieldRange.fixingSubgroup :=
  AlgHom.mem_fixingSubgroup_fieldRange_of_forall_apply_algebraMap w (localEmb v w) fun a => by
    rw [← sepLocalization_apply σ₀ v w, ← absoluteGaloisGroupMap_commutes,
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)]

/-- If the residue degree of `K_w/k_v` is not `1`, the image of the Frobenius of `k_v` does not
fix `σ₀(K)`. -/
theorem absoluteGaloisGroupMap_not_mem_fixingSubgroup
    (hf : inertiaDegree (v.adicCompletion k) (w.adicCompletion K) ≠ 1) :
    absoluteGaloisGroupMap (sepLocalization σ₀ v w) (frobLift (v.adicCompletion k)) ∉
      σ₀.fieldRange.fixingSubgroup := fun h =>
  frobLift_not_mem_fixingSubgroup (localEmb v w) hf
    (mem_fixingSubgroup_of_absoluteGaloisGroupMap_mem σ₀ v w h)

/-- **The residue degree is two** if `w` is unramified over `v` and the image of the Frobenius
of `k_v` does not fix `σ₀(K)`. -/
theorem inertiaDegree_eq_two [IsGalois k K] (hK : Module.finrank k K = 2)
    (he : ramificationIndex (v.adicCompletion k) (w.adicCompletion K) = 1)
    (hX : absoluteGaloisGroupMap (sepLocalization σ₀ v w) (frobLift (v.adicCompletion k)) ∉
      σ₀.fieldRange.fixingSubgroup) :
    inertiaDegree (v.adicCompletion k) (w.adicCompletion K) = 2 := by
  have hfr : Module.finrank (v.adicCompletion k) (w.adicCompletion K) =
      inertiaDegree (v.adicCompletion k) (w.adicCompletion K) := by
    rw [← ramificationIndex_mul_inertiaDegree, he, one_mul]
  have hle : Module.finrank (v.adicCompletion k) (w.adicCompletion K) ≤ 2 := by
    rw [← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w, ← hK,
      ← IsGalois.card_aut_eq_finrank]
    exact Subgroup.card_le_card_group _
  have hpos := inertiaDegree_pos (K := v.adicCompletion k) (L := w.adicCompletion K)
  have hne : inertiaDegree (v.adicCompletion k) (w.adicCompletion K) ≠ 1 := by
    intro h1
    refine hX (absoluteGaloisGroupMap_mem_fixingSubgroup σ₀ v w ?_)
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    have hbot := Subalgebra.bot_eq_top_of_finrank_eq_one (hfr.trans h1)
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (hbot ▸ Algebra.mem_top : x ∈ (⊥ : Subalgebra _ _))
    rw [AlgHom.commutes, AlgEquiv.commutes]
  omega

variable [IsGalois k K] (W : WeierstrassCurve k) (p : ℕ)

/-- **Localization carries `τ` to the Frobenius.** If `τ ∈ G_k` does not fix `σ₀(K)` and the
residue degree of `K_w/k_v` is not `1`, localization at `w` carries the action of `τ` on
`H¹(K, E[p])` to that of the Frobenius of `k_v` on `H¹(K_w, E[p])`. -/
theorem torsionRes_galoisConj_frobLift (hK : Module.finrank k K = 2) {τ : AbsoluteGaloisGroup k}
    (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup)
    (hf : inertiaDegree (v.adicCompletion k) (w.adicCompletion K) ≠ 1)
    (x : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) :
    (W⁄K).torsionRes (localization w) p (galoisConj k K σ₀ W p τ x) =
      galoisConjOf (v.adicCompletion k) (w.adicCompletion K) (localEmb v w)
        (W⁄(v.adicCompletion k)) p
        (baseChange_square (k := v.adicCompletion k) (F₀ := K) (F := w.adicCompletion K) W)
        (frobLift (v.adicCompletion k)) ((W⁄K).torsionRes (localization w) p x) := by
  rw [galoisConj_eq_of_inv_mul_mem k K σ₀ W p
    (inv_mul_mem_of_not_mem σ₀ hK hτ (absoluteGaloisGroupMap_not_mem_fixingSubgroup σ₀ v w hf))]
  exact torsionRes_galoisConj σ₀ (localEmb v w) (localization w) (sepLocalization σ₀ v w)
    (sepLocalization_spec σ₀ v w) W p _ x

end Square

end TauTrack.Kolyvagin
