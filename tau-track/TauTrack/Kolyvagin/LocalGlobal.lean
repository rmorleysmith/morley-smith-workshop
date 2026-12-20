module

public import TauTrack.Kolyvagin.LocalInvolution
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map

/-!
# Localization commutes with the Galois action

Consider a square of fields, a global extension `F₀/k₀` and a local extension `F/k`, with
`k₀ → k`, `F₀ → F` and both towers `k₀ → F₀ → F`, `k₀ → k → F`. For an imaginary quadratic
field `K` and an inert prime `λ = ℓO_K` this is `K/ℚ` and `K_λ/ℚ_ℓ`. Choose embeddings
`σ₀ : F₀ → k₀ˢ`, `σ₁ : F → kˢ`, a localization `τ_v : F₀ˢ → Fˢ` over `F₀`, and `ι : k₀ˢ → kˢ`
over `k₀` making the square of separable closures commute (`hι`).

**Theorem** (`torsionRes_galoisConj`). For `Φ ∈ G_k` with image `g = ι^*(Φ) ∈ G_{k₀}`, localization
`H¹(F₀, E[p]) → H¹(F, E[p])` along `τ_v` carries the action of `g` to the action of `Φ`:

`res_{τ_v} (g · x) = Φ · res_{τ_v} x`.

Restriction does not depend on the embedding `τ_v` (TauCeti's `torsionRes_eq_torsionRes`), so
this holds for every localization once one compatible square is chosen.

The local action is on the curve `(E⁄F₀)⁄F`, which equals `(E⁄k)⁄F` but not by definition. So it
is taken along a coefficient identification through that equality (`galoisConjOf`), and its local
properties are those of `galoisConj` (`lagrangianInvolution_galoisConjOf`).

## The argument

On groups: the images of `h ∈ G_F` in `G_{k₀}` through `G_k` and through `G_{F₀}` agree
(`absoluteGaloisGroupMap_ι_eq`), as both are the automorphism of `k₀ˢ` that `h` induces through
the square; so conjugation by `Φ` on `G_F` and by `g` on `G_{F₀}` correspond. On coefficients: the
two ways `E(k₀ˢ)[p] → E(Fˢ)[p]` around the square agree up to the identification of curves
(TauCeti's `torsionCoeffBaseChange_torsionCoeffBaseChange`), and `ι` is equivariant for `Φ ↦ g`.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology

theorem addEquivCast_addEquivCast {ι : Type*} {M : ι → Type*} [∀ i, Add (M i)] {i j l : ι}
    (h₁ : i = j) (h₂ : j = l) (x : M i) :
    AddEquiv.cast (M := M) h₂ (AddEquiv.cast (M := M) h₁ x) =
      AddEquiv.cast (M := M) (h₁.trans h₂) x := by
  subst h₁ h₂
  rfl

section Lift

variable (k : Type*) [Field k] (F : Type*) [Field F] [Algebra k F]
  (σ₀ : F →ₐ[k] SeparableClosure k) [Normal k F] (W : WeierstrassCurve k) (p : ℕ)

/-- **The action depends only on the image in `Gal(F/k)`**: if `g'⁻¹ g` fixes `σ₀(F)`, then `g`
and `g'` act alike on `H¹(F, E[p])`. -/
theorem galoisConj_eq_of_inv_mul_mem {g g' : AbsoluteGaloisGroup k}
    (h : g'⁻¹ * g ∈ σ₀.fieldRange.fixingSubgroup)
    (x : H1 (AbsoluteGaloisGroup F) ((W⁄F).TorsionCoeff p)) :
    galoisConj k F σ₀ W p g x = galoisConj k F σ₀ W p g' x := by
  obtain ⟨h₀, hh₀⟩ := (absoluteGaloisGroupEquivFixingSubgroup k F σ₀).surjective ⟨_, h⟩
  have hg :
      g = g' * (absoluteGaloisGroupEquivFixingSubgroup k F σ₀ h₀ : AbsoluteGaloisGroup k) := by
    rw [hh₀]
    simp
  rw [hg]
  unfold galoisConj
  rw [conj1_mul, conj1_apply_of_mem]

end Lift

section Of

variable (k : Type*) [Field k] (F : Type*) [Field F] [Algebra k F]
  (σ₁ : F →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) (p : ℕ)
  {W' : WeierstrassCurve F} (hW : W⁄F = W')

/-- `E(kˢ)[p] ≃ E'(Fˢ)[p]` for a curve `E'` equal to `E⁄F`. -/
noncomputable def torsionEquivOf : W.TorsionCoeff p ≃+ W'.TorsionCoeff p :=
  (torsionEquiv k F σ₁ W p).trans
    (AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.TorsionCoeff p) hW)

theorem torsionEquivOf_smul (h : AbsoluteGaloisGroup F) (P : W.TorsionCoeff p) :
    torsionEquivOf k F σ₁ W p hW (absoluteGaloisGroupEquivFixingSubgroup k F σ₁ h • P) =
      h • torsionEquivOf k F σ₁ W p hW P := by
  simp only [torsionEquivOf, AddEquiv.trans_apply, torsionEquiv_smul, cast_torsionCoeff_smul]

variable [Normal k F]

/-- **The action of `σ ∈ G_k` on `H¹(F, E'[p])`** for a curve `E'` equal to `E⁄F`. -/
noncomputable def galoisConjOf (σ : AbsoluteGaloisGroup k) :
    H1 (AbsoluteGaloisGroup F) (W'.TorsionCoeff p) →+
      H1 (AbsoluteGaloisGroup F) (W'.TorsionCoeff p) :=
  conj1 σ₁.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₁)
    (torsionEquivOf k F σ₁ W p hW) (torsionEquivOf_smul k F σ₁ W p hW) σ

theorem galoisConjOf_rfl : galoisConjOf k F σ₁ W p (rfl : W⁄F = W⁄F) = galoisConj k F σ₁ W p :=
  rfl

/-- `galoisConjOf` as an `𝔽_p`-linear map. -/
noncomputable def galoisConjLinOf [Fact p.Prime] (σ : AbsoluteGaloisGroup k) :
    H1 (AbsoluteGaloisGroup F) (W'.TorsionCoeff p) →ₗ[ZMod p]
      H1 (AbsoluteGaloisGroup F) (W'.TorsionCoeff p) :=
  (galoisConjOf k F σ₁ W p hW σ).toZModLinearMap p

end Of

section LocalOf

variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra k F] [ValuativeExtension k F] (σ₁ : F →ₐ[k] SeparableClosure k) [Normal k F]
  (W : WeierstrassCurve k) (p : ℕ) [Fact p.Prime]

/-- **The local structure at a Kolyvagin prime**, for a curve `E'` over `F` equal to `E⁄F`; see
`lagrangianInvolution_galoisConj`. -/
theorem lagrangianInvolution_galoisConjOf (ℓ : ℕ) [Fact ℓ.Prime] [FinitePadicExtension F ℓ]
    [W.IsElliptic] {W' : WeierstrassCurve F} [W'.IsElliptic] (hW : W⁄F = W') (hℓp : ¬ ℓ ∣ p)
    (hp : IsUnit (p : k)) (hpF : IsUnit (p : F))
    (Φ : AbsoluteGaloisGroup k) (hΦN : Φ * Φ ∈ σ₁.fieldRange.fixingSubgroup)
    (hΦ2 : ∀ P : W.TorsionCoeff p, Φ • Φ • P = P)
    (hFrob : (frobSq σ₁ Φ hΦN : AbsoluteGaloisGroup F ⧸ separableClosureInertiaSubgroup F) =
      unramifiedQuotientFrobenius F)
    (hI : ∀ i ∈ separableClosureInertiaSubgroup F, ∀ P : W'.TorsionCoeff p, i • P = P)
    (hΦne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, Φ • P ≠ δ • P) :
    LagrangianInvolution (localPairing W' p hpF) (galoisConjLinOf k F σ₁ W p hW Φ)
      (unramified W' p) := by
  subst hW
  exact lagrangianInvolution_galoisConj σ₁ W p ℓ hℓp hp hpF Φ hΦN hΦ2 hFrob hI hΦne

end LocalOf

section Square

variable {k₀ F₀ k F : Type*} [Field k₀] [Field F₀] [Field k] [Field F]
  [Algebra k₀ F₀] [Algebra k₀ k] [Algebra k F] [Algebra F₀ F] [Algebra k₀ F]
  [IsScalarTower k₀ F₀ F] [IsScalarTower k₀ k F]
  (σ₀ : F₀ →ₐ[k₀] SeparableClosure k₀) (σ₁ : F →ₐ[k] SeparableClosure k)
  (τv : SeparableClosure F₀ →ₐ[F₀] SeparableClosure F)
  (ι : SeparableClosure k₀ →ₐ[k₀] SeparableClosure k)
  (hι : ∀ y, sepEquiv k F σ₁ (ι y) = τv (sepEquiv k₀ F₀ σ₀ y))

omit [Algebra k₀ F] [IsScalarTower k₀ F₀ F] [IsScalarTower k₀ k F] in
include hι in
/-- **The two images of `h ∈ G_F` in `G_{k₀}` agree**: through `G_k` (along `ι`) and through
`G_{F₀}` (along `τ_v`). -/
theorem absoluteGaloisGroupMap_ι_eq (h : AbsoluteGaloisGroup F) :
    absoluteGaloisGroupMap ι (absoluteGaloisGroupEquivFixingSubgroup k F σ₁ h : _) =
      (absoluteGaloisGroupEquivFixingSubgroup k₀ F₀ σ₀ (absoluteGaloisGroupMap τv h) : _) := by
  refine AlgEquiv.ext fun y => ι.injective ((sepEquiv k F σ₁).injective ?_)
  have h1 := absoluteGaloisGroupMap_commutes
    (sepEquiv k F σ₁ : SeparableClosure k →ₐ[k] SeparableClosure F) h (ι y)
  have h2 := absoluteGaloisGroupMap_commutes
    (sepEquiv k₀ F₀ σ₀ : SeparableClosure k₀ →ₐ[k₀] SeparableClosure F₀)
    (absoluteGaloisGroupMap τv h) y
  have h3 := absoluteGaloisGroupMap_commutes τv h (sepEquiv k₀ F₀ σ₀ y)
  simp only [AlgEquiv.coe_toAlgHom] at h1 h2
  change sepEquiv k F σ₁ (ι (absoluteGaloisGroupMap ι
      (absoluteGaloisGroupEquivFixingSubgroup k F σ₁ h : AbsoluteGaloisGroup k) y)) =
    sepEquiv k F σ₁ (ι ((absoluteGaloisGroupEquivFixingSubgroup k₀ F₀ σ₀
      (absoluteGaloisGroupMap τv h) : AbsoluteGaloisGroup k₀) y))
  rw [absoluteGaloisGroupMap_commutes, hι, ← absoluteGaloisGroupMap_sepEquiv k F σ₁,
    ← absoluteGaloisGroupMap_sepEquiv k₀ F₀ σ₀, h1, h2, h3, hι]

variable [Normal k₀ F₀] [Normal k F]

omit [Algebra k₀ F] [IsScalarTower k₀ F₀ F] [IsScalarTower k₀ k F] in
include hι in
/-- **Conjugation by `Φ` on `G_F` and by `ι^*(Φ)` on `G_{F₀}` correspond under `τ_v`.** -/
theorem absoluteGaloisGroupMap_conjAut (Φ : AbsoluteGaloisGroup k) (h : AbsoluteGaloisGroup F) :
    absoluteGaloisGroupMap τv
        (conjAut σ₁.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k F σ₁) Φ h) =
      conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k₀ F₀ σ₀)
        (absoluteGaloisGroupMap ι Φ) (absoluteGaloisGroupMap τv h) := by
  apply (absoluteGaloisGroupEquivFixingSubgroup k₀ F₀ σ₀).injective
  apply Subtype.ext
  rw [coe_conjAut, ← absoluteGaloisGroupMap_ι_eq σ₀ σ₁ τv ι hι,
    ← absoluteGaloisGroupMap_ι_eq σ₀ σ₁ τv ι hι, coe_conjAut, map_mul, map_mul, map_inv]

variable (W : WeierstrassCurve k₀) (p : ℕ)

omit [Normal k₀ F₀] [Normal k F] in
/-- The identification `(E⁄k)⁄F = (E⁄F₀)⁄F` of the two base changes around the square. -/
theorem baseChange_square : (W⁄k)⁄F = (W⁄F₀)⁄F :=
  (show (W⁄k)⁄F = W⁄F from W.map_baseChange (IsScalarTower.toAlgHom k₀ k F)).trans
    (show (W⁄F₀)⁄F = W⁄F from W.map_baseChange (IsScalarTower.toAlgHom k₀ F₀ F)).symm

omit [Normal k₀ F₀] [Normal k F] in
include hι in
/-- **The two maps `E(k₀ˢ)[p] → E(Fˢ)[p]` around the square agree.** -/
theorem torsionCoeffBaseChange_torsionEquiv (P : W.TorsionCoeff p) :
    (W⁄F₀).torsionCoeffBaseChange τv p (torsionEquiv k₀ F₀ σ₀ W p P) =
      torsionEquivOf k F σ₁ (W⁄k) p (baseChange_square (k := k) (F₀ := F₀) (F := F) W)
        (W.torsionCoeffBaseChange ι p P) := by
  set τ'' := compSeparableClosure
    (sepEquiv k₀ F₀ σ₀ : SeparableClosure k₀ →ₐ[k₀] SeparableClosure F₀) τv
  have hA := W.torsionCoeffBaseChange_torsionCoeffBaseChange
    (sepEquiv k₀ F₀ σ₀ : SeparableClosure k₀ →ₐ[k₀] SeparableClosure F₀) τv τ''
    (fun x => rfl) p P
  have hB := W.torsionCoeffBaseChange_torsionCoeffBaseChange ι
    (sepEquiv k F σ₁ : SeparableClosure k →ₐ[k] SeparableClosure F) τ''
    (fun x => (hι x).symm) p P
  change (W⁄F₀).torsionCoeffBaseChange τv p (W.torsionCoeffBaseChange _ p P) =
    AddEquiv.cast (M := fun V : WeierstrassCurve F ↦ V.TorsionCoeff p)
      (baseChange_square (k := k) (F₀ := F₀) (F := F) W)
      ((W⁄k).torsionCoeffBaseChange _ p (W.torsionCoeffBaseChange ι p P))
  rw [hA, hB, addEquivCast_addEquivCast]

omit [Normal k₀ F₀] [Normal k F] in
include hι in
/-- `ι` carries the action of `Φ` to that of `ι^*(Φ)`, around the square. -/
theorem conjCoeff_torsionCoeffBaseChange (Φ : AbsoluteGaloisGroup k)
    (m : (W⁄F₀).TorsionCoeff p) :
    (W⁄F₀).torsionCoeffBaseChange τv p
        (conjCoeff (torsionEquiv k₀ F₀ σ₀ W p) (absoluteGaloisGroupMap ι Φ) m) =
      conjCoeff (torsionEquivOf k F σ₁ (W⁄k) p
        (baseChange_square (k := k) (F₀ := F₀) (F := F) W)) Φ
        ((W⁄F₀).torsionCoeffBaseChange τv p m) := by
  obtain ⟨P, rfl⟩ := (torsionEquiv k₀ F₀ σ₀ W p).surjective m
  rw [conjCoeff_apply, conjCoeff_apply, AddEquiv.symm_apply_apply,
    torsionCoeffBaseChange_torsionEquiv σ₀ σ₁ τv ι hι,
    torsionCoeffBaseChange_torsionEquiv σ₀ σ₁ τv ι hι, AddEquiv.symm_apply_apply,
    torsionCoeffBaseChange_smul]

include hι in
/-- **Localization commutes with the Galois action**: `res_{τ_v} (ι^*(Φ) · x) = Φ · res_{τ_v} x`. -/
theorem torsionRes_galoisConj (Φ : AbsoluteGaloisGroup k)
    (x : H1 (AbsoluteGaloisGroup F₀) ((W⁄F₀).TorsionCoeff p)) :
    (W⁄F₀).torsionRes τv p (galoisConj k₀ F₀ σ₀ W p (absoluteGaloisGroupMap ι Φ) x) =
      galoisConjOf k F σ₁ (W⁄k) p (baseChange_square (k := k) (F₀ := F₀) (F := F) W) Φ
        ((W⁄F₀).torsionRes τv p x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    simp only [galoisConj, galoisConjOf, conj1, torsionRes_eq_explicitMap1]
    rw [explicitMap1_mk, explicitMap1_mk, explicitMap1_mk, explicitMap1_mk]
    congr 1
    apply Subtype.ext
    funext h
    simp only [cocyclesMap1_apply]
    rw [absoluteGaloisGroupMap_conjAut σ₀ σ₁ τv ι hι]
    exact conjCoeff_torsionCoeffBaseChange σ₀ σ₁ τv ι hι W p Φ _

end Square

end TauTrack.Kolyvagin
