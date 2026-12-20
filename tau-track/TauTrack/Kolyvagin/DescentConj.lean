module

public import TauTrack.Kolyvagin.Conjugation
public import TauTrack.Kolyvagin.DescentClass
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.DescentClass
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.CategoryTheory.BicategoricalComp
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import all Mathlib.CategoryTheory.Limits.Shapes.Terminal
import all Mathlib.Tactic.ITauto
import all Mathlib.Tactic.Inclusion.Core.ToSet
import all Mathlib.Tactic.Monotonicity.Attr
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.Topology.Algebra.Group.TopologicalAbelianization
import all TauTrack.Kolyvagin.ConjugationAction
import Mathlib.Tactic.ITauto
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow

/-!
# Galois conjugation of descent classes

Let `K/k` be a normal extension, embedded in `kˢ` by `σ₀`, and `W` an elliptic curve over `k`.
Every `τ ∈ G_k` acts on `H¹(K, E[p])` (`galoisConj`) and, through the identification
`E(kˢ) ≃ E(Kˢ)` along `σ₀` (`pointEquiv`), on the points `E(Kˢ)` (`conjPoint`).

**Theorem** (`DescentDatum.galoisConj_descentClass`). Let `N ≤ G_K` be a subgroup with
`τ⁻¹ N τ ⊆ N`, and `κ(P)` the descent class of a point `P ∈ E(Kˢ)^N` invariant modulo `p`
(`DescentClass.lean`). Then `τ κ(P) = κ(τ P)`. The descent data of `τ P` are
`Q^τ_h = τ Q_{τ⁻¹ h τ}` (`DescentDatum.conj`). The two cocycles agree on the nose:
`τ (τ⁻¹ h τ R - R - Q_{τ⁻¹ h τ}) = h (τ R) - τ R - Q^τ_h`.

For `K` imaginary quadratic, `k = ℚ`, `τ` complex conjugation and `N = G_{K[n]}` with `K[n]/ℚ`
Galois, this turns the sign of `τ` on the derivative point modulo `p` into the eigenvalue of
`τ` on `κ_n` (step B5 of the sheet `CS-KOLYVAGIN-K1`).
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology

section Galois

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]
  (σ₀ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k)

/-- `E(kˢ) ≃ E(Kˢ)` along the identification of separable closures. -/
noncomputable def pointEquiv : W.PointCoeff ≃+ (W⁄K).PointCoeff :=
  AddEquiv.ofBijective (W.pointCoeffBaseChange
      (sepEquiv k K σ₀ : SeparableClosure k →ₐ[k] SeparableClosure K))
    (W.pointCoeffBaseChange_bijective (sepEquiv k K σ₀).bijective)

theorem pointEquiv_smul (h : AbsoluteGaloisGroup K) (P : W.PointCoeff) :
    pointEquiv k K σ₀ W (absoluteGaloisGroupEquivFixingSubgroup k K σ₀ h • P) =
      h • pointEquiv k K σ₀ W P := by
  change W.pointCoeffBaseChange _ ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀ h :
    AbsoluteGaloisGroup k) • P) = _
  rw [← absoluteGaloisGroupMap_sepEquiv, pointCoeffBaseChange_smul]
  rfl

variable (p : ℕ)

theorem coe_torsionEquiv (t : W.TorsionCoeff p) :
    (torsionEquiv k K σ₀ W p t : (W⁄K).PointCoeff) = pointEquiv k K σ₀ W t :=
  by rfl

theorem coe_torsionEquiv_symm (t : (W⁄K).TorsionCoeff p) :
    ((torsionEquiv k K σ₀ W p).symm t : W.PointCoeff) = (pointEquiv k K σ₀ W).symm t := by
  apply (pointEquiv k K σ₀ W).injective
  rw [AddEquiv.apply_symm_apply, ← coe_torsionEquiv, AddEquiv.apply_symm_apply]

/-- **The action of `τ` on the torsion is the restriction of its action on points.** -/
theorem coe_conjCoeff_torsionEquiv (τ : AbsoluteGaloisGroup k) (t : (W⁄K).TorsionCoeff p) :
    (conjCoeff (torsionEquiv k K σ₀ W p) τ t : (W⁄K).PointCoeff) =
      conjCoeff (pointEquiv k K σ₀ W) τ t := by
  rw [conjCoeff_apply, conjCoeff_apply, coe_torsionEquiv, coe_smul_torsionCoeff,
    coe_torsionEquiv_symm]

variable [Normal k K]

/-- **The action of `τ ∈ G_k` on `E(Kˢ)`.** -/
noncomputable abbrev conjPoint (τ : AbsoluteGaloisGroup k) : (W⁄K).PointCoeff →+ (W⁄K).PointCoeff :=
  conjCoeff (pointEquiv k K σ₀ W) τ

/-- Conjugation by `τ` on `G_K`, through `G_K ≃ Gal(kˢ/σ₀(K))`. -/
noncomputable abbrev conjGal (τ : AbsoluteGaloisGroup k) :
    AbsoluteGaloisGroup K →ₜ* AbsoluteGaloisGroup K :=
  conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k K σ₀) τ

/-- **`τ` intertwines the actions**: `τ (τ⁻¹ h τ • P) = h • τ P`. -/
theorem conjPoint_smul (τ : AbsoluteGaloisGroup k) (h : AbsoluteGaloisGroup K)
    (P : (W⁄K).PointCoeff) :
    conjPoint k K σ₀ W τ (conjGal k K σ₀ τ h • P) = h • conjPoint k K σ₀ W τ P :=
  conjCoeff_smul _ _ _ (pointEquiv_smul k K σ₀ W) τ h P

end Galois

section Descent

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]
  {σ₀ : K →ₐ[k] SeparableClosure k} {W : WeierstrassCurve k} {p : ℕ} [Normal k K]
  {N : Subgroup (AbsoluteGaloisGroup K)} {P : (W⁄K).PointCoeff}

namespace DescentDatum

variable (D : DescentDatum N p P) {τ : AbsoluteGaloisGroup k}
  (hτ : ∀ n ∈ N, conjGal k K σ₀ τ n ∈ N)

/-- **Descent data of `τ P`**: `Q^τ_h = τ Q_{τ⁻¹ h τ}`. -/
noncomputable def conj : DescentDatum N p (conjPoint k K σ₀ W τ P) where
  normal := D.normal
  isOpen := D.isOpen
  smul_P n hn := by rw [← conjPoint_smul, D.smul_P _ (hτ n hn)]
  eq_zero_of_nsmul := D.eq_zero_of_nsmul
  Q h := conjPoint k K σ₀ W τ (D.Q (conjGal k K σ₀ τ h))
  smul_Q h n hn := by rw [← conjPoint_smul, D.smul_Q _ _ (hτ n hn)]
  nsmul_Q h := by rw [← map_nsmul, D.nsmul_Q, map_sub, conjPoint_smul]

/-- **`τ κ(P) = κ(τ P)`.** -/
theorem galoisConj_descentClass {R : (W⁄K).PointCoeff} (hR : p • R = P) :
    galoisConj k K σ₀ W p τ (D.descentClass hR) =
      (D.conj hτ).descentClass (by rw [← map_nsmul, hR] :
        p • conjPoint k K σ₀ W τ R = conjPoint k K σ₀ W τ P) := by
  simp only [descentClass, H1pi, QuotientAddGroup.mk'_apply]
  rw [galoisConj, conj1, explicitMap1_mk]
  refine congrArg _ (Subtype.ext (funext fun h => Subtype.ext ?_))
  change (conjCoeff (torsionEquiv k K σ₀ W p) τ (D.descentCocycle hR (conjGal k K σ₀ τ h)) :
    (W⁄K).PointCoeff) = h • conjPoint k K σ₀ W τ R - conjPoint k K σ₀ W τ R -
      conjPoint k K σ₀ W τ (D.Q (conjGal k K σ₀ τ h))
  rw [coe_conjCoeff_torsionEquiv, coe_descentCocycle, map_sub, map_sub, conjPoint_smul]

end DescentDatum

end Descent

end TauTrack.Kolyvagin
