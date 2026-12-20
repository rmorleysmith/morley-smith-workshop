module

public import TauTrack.Kolyvagin.JointImage
public import TauTrack.Kolyvagin.Conjugation

/-!
# The value of a class at the square of `τ h`

Let `K/k` be a normal extension embedded in `kˢ` by `σ₀`, so that `G_K` is the normal subgroup of
`G_k` fixing `σ₀(K)`, and let `τ ∈ G_k` have `τ² ∈ G_K` acting trivially on `E[p]`. Let `z` be a
cocycle on `G_K` whose class is an eigenvector of `τ`, `τ · [z] = δ [z]` with `δ² = 1`, and let
`u ∈ G_K` act trivially on `E[p]`. Write `T` for the action of `τ` on `E(Kˢ)[p]`.

**Theorem** (`apply_mul_self_eq`). With `σ = τ u`, so that `σ² ∈ G_K`,

`z(σ²) = y + δ T y`, where `y = z(u) + z(τ²)/2`.

Indeed `σ² = (τ u τ⁻¹) · τ² · u` is a product of elements acting trivially, so `z` is additive on
it; the eigen relation holds on the nose at trivially acting elements
(`TauTrack.Kolyvagin.conjCoeff_apply_conjAut_of_conj1_eq`), which gives
`z(τ u τ⁻¹) = δ T z(u)` and `T z(τ²) = δ z(τ²)`.

**Corollary** (`exists_mem_torsionKernel_apply_mul_self`). If moreover the classes of two such
cocycles `z₁, z₂` are linearly independent and every square of an automorphism of `E[p]` is the
action of an element of `G_K`, then for any `y₁, y₂ ∈ E[p]` some `u ∈ G_{K(E[p])}` gives
`zᵢ(σ²) = yᵢ + δᵢ T yᵢ`, by the joint image
(`TauTrack.Kolyvagin.exists_mem_torsionKernel_apply_eq`).
If `τ` acts on `E[p]` neither as `1` nor as `−1`, then `y + δ T y ≠ 0` for some `y`
(`exists_add_smul_conjCoeff_ne_zero`), and `y = 0` gives the value `0`. This is Kolyvagin's choice
of `σ = τ h` in Gross, *Kolyvagin's work on modular elliptic curves* (1991), §9.
-/

@[expose] public section

namespace TauTrack.Kolyvagin

open WeierstrassCurve TauCeti TauCeti.ContCohomology

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (σ₀ : K →ₐ[k] SeparableClosure k)
  (W : WeierstrassCurve k) (p : ℕ)

/-- An element of `G_K` whose image in `G_k` fixes `E(kˢ)[p]` fixes `E(Kˢ)[p]`. -/
theorem smul_eq_self_of_coe_smul_eq_self {h : AbsoluteGaloisGroup K}
    (hh : ∀ P : W.TorsionCoeff p,
      (absoluteGaloisGroupEquivFixingSubgroup k K σ₀ h : AbsoluteGaloisGroup k) • P = P)
    (m : (W⁄K).TorsionCoeff p) : h • m = m := by
  obtain ⟨P, rfl⟩ := (torsionEquiv k K σ₀ W p).surjective m
  rw [← torsionEquiv_smul, Subgroup.smul_def, hh]

/-- An element of `G_K` fixing `E(Kˢ)[p]` has image in `G_k` fixing `E(kˢ)[p]`. -/
theorem coe_smul_eq_self_of_smul_eq_self {h : AbsoluteGaloisGroup K}
    (hh : ∀ m : (W⁄K).TorsionCoeff p, h • m = m) (P : W.TorsionCoeff p) :
    (absoluteGaloisGroupEquivFixingSubgroup k K σ₀ h : AbsoluteGaloisGroup k) • P = P := by
  apply (torsionEquiv k K σ₀ W p).injective
  rw [← Subgroup.smul_def, torsionEquiv_smul, hh]

variable [Normal k K]

/-- **The eigen relation at trivially acting elements**, for the action `galoisConj`. -/
theorem conjCoeff_apply_conjAut_of_galoisConj_eq [Fact p.Prime] (τ : AbsoluteGaloisGroup k)
    (z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) {δ : ZMod p}
    (hz : galoisConj k K σ₀ W p τ (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) =
      δ • (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)))
    {h : AbsoluteGaloisGroup K} (hh : ∀ m : (W⁄K).TorsionCoeff p, h • m = m) :
    conjCoeff (torsionEquiv k K σ₀ W p) τ
        ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
          (conjAut σ₀.fieldRange.fixingSubgroup (absoluteGaloisGroupEquivFixingSubgroup k K σ₀) τ
            h)) =
      δ • (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) h := by
  rw [zmod_smul_eq_val_nsmul] at hz ⊢
  exact conjCoeff_apply_conjAut_of_conj1_eq _ _ _ (torsionEquiv_smul k K σ₀ W p) τ z δ.val hz hh

/-- **The value at `σ² = (τ u)²`.** -/
theorem apply_mul_self_eq [Fact p.Prime] (hp : p ≠ 2) {τ : AbsoluteGaloisGroup k}
    (hτN : τ * τ ∈ σ₀.fieldRange.fixingSubgroup) (hτ2 : ∀ P : W.TorsionCoeff p, τ • τ • P = P)
    (z : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) {δ : ZMod p} (hδ : δ * δ = 1)
    (hz : galoisConj k K σ₀ W p τ (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) =
      δ • (z : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)))
    {u : AbsoluteGaloisGroup K} (hu : u ∈ torsionKernel (W⁄K) p)
    (h : τ * absoluteGaloisGroupEquivFixingSubgroup k K σ₀ u *
      (τ * absoluteGaloisGroupEquivFixingSubgroup k K σ₀ u) ∈ σ₀.fieldRange.fixingSubgroup) :
    (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
        ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨_, h⟩) =
      ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) u + (2 : ZMod p)⁻¹ •
          (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
            ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨τ * τ, hτN⟩)) +
        δ • conjCoeff (torsionEquiv k K σ₀ W p) τ
          ((z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) u + (2 : ZMod p)⁻¹ •
            (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
              ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨τ * τ, hτN⟩)) := by
  set e := absoluteGaloisGroupEquivFixingSubgroup k K σ₀
  set T := conjCoeff (torsionEquiv k K σ₀ W p) τ
  set zf := (z : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
  set t := e.symm ⟨τ * τ, hτN⟩
  set a := conjAut σ₀.fieldRange.fixingSubgroup e τ⁻¹ u
  have hut : ∀ m : (W⁄K).TorsionCoeff p, u • m = m := smul_eq_self_of_mem_torsionKernel hu
  have het : (e t : AbsoluteGaloisGroup k) = τ * τ := by simp [t]
  have hea : (e a : AbsoluteGaloisGroup k) = τ * e u * τ⁻¹ := by simp [a]
  have htt : ∀ m : (W⁄K).TorsionCoeff p, t • m = m :=
    smul_eq_self_of_coe_smul_eq_self σ₀ W p fun P => by
      change (e t : AbsoluteGaloisGroup k) • P = P
      rw [het, mul_smul, hτ2]
  have hat : ∀ m : (W⁄K).TorsionCoeff p, a • m = m :=
    smul_eq_self_of_coe_smul_eq_self σ₀ W p fun P => by
      change (e a : AbsoluteGaloisGroup k) • P = P
      rw [hea, mul_smul, mul_smul, coe_smul_eq_self_of_smul_eq_self σ₀ W p hut, smul_inv_smul]
  have hdec : e.symm ⟨_, h⟩ = a * t * u := by
    apply e.injective
    apply Subtype.ext
    rw [ContinuousMulEquiv.apply_symm_apply, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      hea, het]
    group
  have hconj_a : conjAut σ₀.fieldRange.fixingSubgroup e τ a = u := by
    rw [conjAut_mul]
    apply e.injective
    apply Subtype.ext
    rw [coe_conjAut]
    group
  have hconj_t : conjAut σ₀.fieldRange.fixingSubgroup e τ t = t := by
    apply e.injective
    apply Subtype.ext
    rw [coe_conjAut, het]
    group
  have hza : T (zf u) = δ • zf a := by
    have := conjCoeff_apply_conjAut_of_galoisConj_eq σ₀ W p τ z hz hat
    rwa [hconj_a] at this
  have hzt : T (zf t) = δ • zf t := by
    have := conjCoeff_apply_conjAut_of_galoisConj_eq σ₀ W p τ z hz htt
    rwa [hconj_t] at this
  have hTlin : T (zf u + (2 : ZMod p)⁻¹ • zf t) = T (zf u) + (2 : ZMod p)⁻¹ • T (zf t) := by
    rw [map_add]
    exact congrArg _ ((T.toZModLinearMap p).map_smul _ _)
  have h2 : 2 * (2 : ZMod p)⁻¹ = 1 := by rw [two_mul]; exact two_inv_add_two_inv hp
  have hsum : zf (a * t * u) = zf a + zf t + zf u := by
    simp only [zf]
    rw [apply_mul_of_smul_eq_self z (fun m => by rw [mul_smul, htt, hat]),
      apply_mul_of_smul_eq_self z hat]
  rw [hdec, hsum, hTlin, hza, hzt]
  linear_combination (norm := module) -(hδ • zf a) - hδ • ((2 : ZMod p)⁻¹ • zf t) - h2 • zf t

omit [Normal k K] in
/-- If `τ` acts on `E(kˢ)[p]` neither as `1` nor as `−1`, some `y ∈ E(Kˢ)[p]` has
`y + δ T y ≠ 0`. -/
theorem exists_add_smul_conjCoeff_ne_zero [Fact p.Prime] {τ : AbsoluteGaloisGroup k}
    (hτne : ∀ δ' : ZMod p, δ' * δ' = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ' • P)
    {δ : ZMod p} (hδ : δ * δ = 1) :
    ∃ y : (W⁄K).TorsionCoeff p, y + δ • conjCoeff (torsionEquiv k K σ₀ W p) τ y ≠ 0 := by
  set c := torsionEquiv k K σ₀ W p
  obtain ⟨P, hP⟩ := hτne (-δ) (by rw [neg_mul_neg, hδ])
  refine ⟨c P, fun h0 => hP ?_⟩
  rw [conjCoeff_apply, AddEquiv.symm_apply_apply] at h0
  apply c.injective
  have hlin : c ((-δ) • P) = (-δ) • c P := (c.toAddMonoidHom.toZModLinearMap p).map_smul _ _
  rw [hlin]
  have h1 := congrArg (δ • ·) h0
  simp only [smul_add, smul_smul, hδ, one_smul, smul_zero] at h1
  rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
  exact h1

/-- **Prescribed values at `σ²`.** For cocycles `z₁, z₂` with linearly independent eigenclasses of
`τ`, and any `y₁, y₂ ∈ E[p]`, some `u ∈ G_{K(E[p])}` gives `zᵢ((τ u)²) = yᵢ + δᵢ T yᵢ`. -/
theorem exists_mem_torsionKernel_apply_mul_self [Fact p.Prime] [W.IsElliptic] (hp : p ≠ 2)
    (hpK : IsUnit (p : K))
    (hsq : ∀ A : (W⁄K).TorsionCoeff p ≃+ (W⁄K).TorsionCoeff p,
      ∃ g : AbsoluteGaloisGroup K, ∀ P, g • P = A (A P))
    {τ : AbsoluteGaloisGroup k} (hτN : τ * τ ∈ σ₀.fieldRange.fixingSubgroup)
    (hτ2 : ∀ P : W.TorsionCoeff p, τ • τ • P = P)
    (z₁ z₂ : Z1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))
    (hli : LinearIndependent (ZMod p)
      ![(z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)),
        (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p))])
    {δ₁ δ₂ : ZMod p} (hδ₁ : δ₁ * δ₁ = 1) (hδ₂ : δ₂ * δ₂ = 1)
    (hz₁ : galoisConj k K σ₀ W p τ (z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) =
      δ₁ • (z₁ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)))
    (hz₂ : galoisConj k K σ₀ W p τ (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)) =
      δ₂ • (z₂ : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p)))
    (y₁ y₂ : (W⁄K).TorsionCoeff p) :
    ∃ u ∈ torsionKernel (W⁄K) p,
      ∃ h : τ * absoluteGaloisGroupEquivFixingSubgroup k K σ₀ u *
          (τ * absoluteGaloisGroupEquivFixingSubgroup k K σ₀ u) ∈ σ₀.fieldRange.fixingSubgroup,
        (z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
            ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨_, h⟩) =
          y₁ + δ₁ • conjCoeff (torsionEquiv k K σ₀ W p) τ y₁ ∧
        (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p)
            ((absoluteGaloisGroupEquivFixingSubgroup k K σ₀).symm ⟨_, h⟩) =
          y₂ + δ₂ • conjCoeff (torsionEquiv k K σ₀ W p) τ y₂ := by
  set e := absoluteGaloisGroupEquivFixingSubgroup k K σ₀
  set t := e.symm ⟨τ * τ, hτN⟩
  obtain ⟨u, hu, h1, h2⟩ := exists_mem_torsionKernel_apply_eq hp hpK hsq z₁ z₂ hli
    (y₁ - (2 : ZMod p)⁻¹ • (z₁ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) t)
    (y₂ - (2 : ZMod p)⁻¹ • (z₂ : AbsoluteGaloisGroup K → (W⁄K).TorsionCoeff p) t)
  have hN : τ * e u * (τ * e u) ∈ σ₀.fieldRange.fixingSubgroup := by
    have h3 : τ * e u * (τ * e u) = τ * e u * τ⁻¹ * (τ * τ) * e u := by group
    rw [h3]
    exact mul_mem (mul_mem ((inferInstance : σ₀.fieldRange.fixingSubgroup.Normal).conj_mem _
      (e u).2 τ) hτN) (e u).2
  refine ⟨u, hu, hN, ?_, ?_⟩
  · rw [apply_mul_self_eq σ₀ W p hp hτN hτ2 z₁ hδ₁ hz₁ hu hN, h1, sub_add_cancel]
  · rw [apply_mul_self_eq σ₀ W p hp hτN hτ2 z₂ hδ₂ hz₂ hu hN, h2, sub_add_cancel]

end TauTrack.Kolyvagin
