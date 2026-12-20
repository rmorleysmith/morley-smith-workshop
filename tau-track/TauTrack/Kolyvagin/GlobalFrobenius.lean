module

public import TauTrack.Kolyvagin.LocalFrobenius
public import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
public import TauCeti.NumberTheory.NumberField.ArtinSymbol
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
public import TauCeti.NumberTheory.LocalField.Teichmuller
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Extension.Unramified
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.Galois.Restriction
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import all TauCeti.NumberTheory.LocalField.Teichmuller
import all TauCeti.NumberTheory.LocalField.Unramified.Basic
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.LocalField.Unramified.Maximal
import all TauCeti.NumberTheory.NumberField.ArtinSymbol
import all TauCeti.RepresentationTheory.Continuous.Subrepresentation
import all TauTrack.Kolyvagin.LocalAtKolyvaginPrime
import Mathlib.Tactic.Basify.Attr
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Normalize
import Mathlib.Tactic.CategoryTheory.CheckCompositions
import Mathlib.Tactic.Determinant.Bird.Cert
import Mathlib.Tactic.Echelon.Rat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Have
import Mathlib.Tactic.Matrix.OfLists
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.Ring.NamePolyVars
import Mathlib.Tactic.Widget.CommDiag

/-!
# Local Frobenius elements are global Frobenius elements

Let `L/K` be a finite Galois extension of number fields embedded in `Kˢ` by `j`, and `v` a finite
place of `K` unramified in `L`. For any embedding of separable closures `τ : Kˢ → K_vˢ` and any
`Φ ∈ G_{K_v}` mapping to the arithmetic Frobenius of the unramified quotient, the restriction to
`L` of the image of `Φ` in `G_K` is an arithmetic Frobenius at some prime `w` of `L` above `v`. In
particular its conjugacy class is the Artin symbol of `v`.

The proof passes through the completion `L_w` at the place `w` through which `τ ∘ j` factors
(Tau Ceti's `exists_algHom_adicCompletion_eq`). On `L_w`, which is unramified over `K_v`, `Φ` acts
as the arithmetic Frobenius of `L_w/K_v`: it raises the Teichmüller representatives to the `q`-th
power, and an automorphism of an unramified extension is determined by its action on the residue
field. Tau Ceti's `decompositionHom_eq_frobeniusAlgEquiv` identifies the global arithmetic
Frobenius at `w` with that local Frobenius, and the decomposition group embeds in the local Galois
group.

## Main results

* `TauTrack.Kolyvagin.apply_eq_pow_of_mk_eq_unramifiedQuotientFrobenius`: a Frobenius of `k`
  raises every root in `kˢ` of `X^{q^g} − X` to the `q`-th power.
* `TauTrack.Kolyvagin.restrictNormalHom_eq_frobeniusAlgEquiv`: on a finite unramified Galois
  extension embedded in `kˢ`, a Frobenius of `k` acts as its arithmetic Frobenius.
* `TauTrack.Kolyvagin.exists_isArithFrobAt_restrictNormalHom_absoluteGaloisGroupMap`: the image
  of a local Frobenius restricts to a global arithmetic Frobenius.
* `TauTrack.Kolyvagin.artinSymbol_eq_mk_restrictNormalHom_absoluteGaloisGroupMap`: its class is
  the Artin symbol.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open TauCeti IntermediateField ValuativeRel IsDedekindDomain NumberField
open scoped AdicCompletionExtension

section LocalFrobeniusRestriction

variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- **A Frobenius of `k` on the roots of `X^{q^g} − X`.** If `Φ ∈ G_k` maps to the arithmetic
Frobenius of the unramified quotient, it raises every root in `kˢ` of `X^{q^g} − X`, `g ≠ 0`, to the
`q`-th power. -/
theorem apply_eq_pow_of_mk_eq_unramifiedQuotientFrobenius {Φ : AbsoluteGaloisGroup k}
    (hΦ : (Φ : AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) =
      unramifiedQuotientFrobenius k)
    {y : SeparableClosure k} {g : ℕ} (hg : g ≠ 0) (hy : y ^ Nat.card 𝓀[k] ^ g = y) :
    Φ y = y ^ Nat.card 𝓀[k] := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift k
  rw [unramifiedQuotientFrobenius_eq_mk_of_isArithFrobeniusLift hσ, QuotientGroup.eq] at hΦ
  have hymem : y ∈ maximalUnramifiedExtension k (SeparableClosure k) :=
    (maximalUnramifiedExtension_eq_adjoin k _).ge (subset_adjoin _ _ ⟨g, hg, hy⟩)
  have h1 := mem_separableClosureInertiaSubgroup_iff.1 hΦ y hymem
  have h2 : absoluteGaloisGroupRestrictEquiv k σ y = y ^ Nat.card 𝓀[k] := by
    apply Subtype.ext
    refine (coe_absoluteGaloisGroupRestrictEquiv_apply k σ y).trans ?_
    rw [SubmonoidClass.coe_pow]
    exact isArithFrobeniusLift_iff.1 hσ _ g hg (by rw [← SubmonoidClass.coe_pow, hy])
  rw [AlgEquiv.mul_apply, h2] at h1
  have h3 := congrArg Φ h1
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h3
  exact h3.symm

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E] [IsUnramified k E]

/-- **A Frobenius of `k` acts on a finite unramified extension as its Frobenius.** For a finite
unramified Galois extension `E/k` of local fields embedded in `kˢ` by `j`, the automorphism of `E`
induced by a Frobenius `Φ` of `k` is the arithmetic Frobenius of `E/k`. -/
theorem restrictNormalHom_eq_frobeniusAlgEquiv (j : E →ₐ[k] SeparableClosure k)
    {Φ : AbsoluteGaloisGroup k}
    (hΦ : (Φ : AbsoluteGaloisGroup k ⧸ separableClosureInertiaSubgroup k) =
      unramifiedQuotientFrobenius k) :
    j.restrictNormalHom Φ = frobeniusAlgEquiv (K := k) (L := E) := by
  set ρ := j.restrictNormalHom Φ
  apply (residueFieldAutEquiv (K := k) (L := E)).injective
  ext x
  simp only [residueFieldAutEquiv_apply, MulSemiringAction.toAlgAut_apply,
    residueField_toAlgEquiv_frobeniusAlgEquiv, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    Fintype.card_eq_nat_card, MulSemiringAction.toAlgEquiv_apply]
  -- The Teichmüller representative `ω` of `x` is a root of `X^{q^f} − X`, so `ρ ω = ω ^ q`.
  set ω := teichmullerLift E x
  have hωE : (ω : E) ^ Nat.card 𝓀[k] ^ inertiaDegree k E = ω := by
    rw [← natCard_residueField k E]
    exact_mod_cast congrArg (fun z : 𝒪[E] ↦ (z : E)) (teichmullerLift_pow_natCard E x)
  have hρω : ρ • ω = ω ^ Nat.card 𝓀[k] := by
    apply Subtype.ext
    rw [AlgEquiv.coe_smul_integerRing, SubmonoidClass.coe_pow]
    apply j.injective
    change j (ρ (ω : E)) = j ((ω : E) ^ Nat.card 𝓀[k])
    rw [AlgHom.restrictNormalHom_commutes, map_pow]
    exact apply_eq_pow_of_mk_eq_unramifiedQuotientFrobenius hΦ inertiaDegree_pos.ne'
      (by rw [← map_pow, hωE])
  rw [← residue_teichmullerLift E x, ← IsLocalRing.ResidueField.residue_smul, hρω, map_pow]

end LocalFrobeniusRestriction

section GlobalFrobenius

variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- **The image of a local Frobenius is a global Frobenius.** Let `L/K` be a finite Galois
extension of number fields embedded in `Kˢ` by `j`, `v` a finite place of `K` unramified in `L`,
`τ : Kˢ → K_vˢ` an embedding of separable closures and `Φ ∈ G_{K_v}` a Frobenius. Then the
restriction to `L` of the image of `Φ` in `G_K` is an arithmetic Frobenius at some prime of `L`
above `v`. -/
theorem exists_isArithFrobAt_restrictNormalHom_absoluteGaloisGroupMap
    (j : L →ₐ[K] SeparableClosure K) (v : HeightOneSpectrum (𝓞 K))
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ : (Φ : AbsoluteGaloisGroup (v.adicCompletion K) ⧸
      separableClosureInertiaSubgroup (v.adicCompletion K)) =
        unramifiedQuotientFrobenius (v.adicCompletion K)) :
    ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal),
      IsArithFrobAt (𝓞 K) (j.restrictNormalHom (absoluteGaloisGroupMap τ Φ)) w.asIdeal := by
  obtain ⟨w, hw, φ', hφ'⟩ := exists_algHom_adicCompletion_eq L v (τ.comp j)
  have : Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal := hur w.asIdeal
  have : IsUnramified (v.adicCompletion K) (w.adicCompletion L) :=
    HeightOneSpectrum.isUnramified_adicCompletion_of_isUnramifiedAt v w
  have : IsGalois (v.adicCompletion K) (w.adicCompletion L) :=
    HeightOneSpectrum.isGalois_adicCompletion v w
  set σ := j.restrictNormalHom (absoluteGaloisGroupMap τ Φ)
  set ρ := φ'.restrictNormalHom Φ
  have hρ : ρ = frobeniusAlgEquiv := restrictNormalHom_eq_frobeniusAlgEquiv φ' hΦ
  -- `ρ` is `σ` read on `L_w`.
  have hσρ (x : L) :
      algebraMap L (w.adicCompletion L) (σ x) = ρ (algebraMap L (w.adicCompletion L) x) := by
    apply φ'.injective
    calc φ' (algebraMap L _ (σ x)) = τ (j (σ x)) := (hφ' (σ x)).symm
      _ = τ (absoluteGaloisGroupMap τ Φ (j x)) := by rw [AlgHom.restrictNormalHom_commutes]
      _ = Φ (τ (j x)) := absoluteGaloisGroupMap_commutes τ Φ (j x)
      _ = Φ (φ' (algebraMap L _ x)) := congrArg Φ (hφ' x)
      _ = φ' (ρ (algebraMap L _ x)) := (AlgHom.restrictNormalHom_commutes φ' Φ _).symm
  -- The global arithmetic Frobenius at `w` acts on `L_w` as local Frobenius, as `σ` does.
  have hσF := IsArithFrobAt.arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal
  have hdec := HeightOneSpectrum.decompositionHom_eq_frobeniusAlgEquiv v w hσF
  have hσ : σ = arithFrobAt (𝓞 K) (L ≃ₐ[K] L) w.asIdeal := by
    ext x
    apply (algebraMap L (w.adicCompletion L)).injective
    rw [hσρ, hρ, ← hdec, HeightOneSpectrum.decompositionHom_algebraMap]
  exact ⟨w, hw, hσ ▸ hσF⟩

/-- **The Artin symbol of `v` is the class of the image of a local Frobenius.** -/
theorem artinSymbol_eq_mk_restrictNormalHom_absoluteGaloisGroupMap
    (j : L →ₐ[K] SeparableClosure K) (v : HeightOneSpectrum (𝓞 K))
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {Φ : AbsoluteGaloisGroup (v.adicCompletion K)}
    (hΦ : (Φ : AbsoluteGaloisGroup (v.adicCompletion K) ⧸
      separableClosureInertiaSubgroup (v.adicCompletion K)) =
        unramifiedQuotientFrobenius (v.adicCompletion K)) :
    artinSymbol v.asIdeal hur =
      ConjClasses.mk (j.restrictNormalHom (absoluteGaloisGroupMap τ Φ)) := by
  obtain ⟨w, hw, hσ⟩ := exists_isArithFrobAt_restrictNormalHom_absoluteGaloisGroupMap j v hur τ hΦ
  exact artinSymbol_eq_mk_of_isArithFrobAt v.asIdeal hur w.asIdeal _ hσ

end GlobalFrobenius

end TauTrack.Kolyvagin
