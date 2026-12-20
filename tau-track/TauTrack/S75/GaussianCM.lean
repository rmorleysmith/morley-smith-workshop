module

public import TauTrack.S75.TateHom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.DegreeOneReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import all TauCeti.FieldTheory.FunctionField.Place.Basic

/-!
# The complex multiplication `[i]` on points and on `T_ℓ`, and its Galois conjugates

TauCeti's `gaussianIntCMAction` makes `ℤ[i]` act on `y² = x³ + a₄x` over a field containing a
square root `ι` of `−1`; the Gaussian integer `i` acts by the endomorphism whose pullback sends
`x ↦ −x`, `y ↦ ιy`. This file computes what that endomorphism does to points and how the Galois
group moves it.

* `pointMap_gaussianIntCMAction_sqrtd_some`: **`[i](a, b) = (−a, ιb)`**, from TauCeti's
  `Hom.pointMap_eq_iff` (the image of `P` is the reduction of the tautological point at the
  place of `P`) and the pullback formulas.
* `pointMap_gaussianIntCMAction_neg`: **`[i]` built from `−ι` is `−[i]` on points**.
* `map_pointMap_gaussCM_sqrtd`: for a curve over `F`, a square root `ι ∈ L` of `−1` and
  `σ ∈ Aut(L/F)`, **`σ([i]_ι P) = [i]_{σι}(σP)`**.
* `tate_gaussCM_galois`: on `T_ℓ`, **`σ ∘ T_ℓ[α]_ι = T_ℓ[α]_{σι} ∘ σ` for every `α ∈ ℤ[i]`**: the
  Galois group conjugates the CM action through its action on `ι` (Silverman, *Advanced Topics
  in the Arithmetic of Elliptic Curves*, II.2; *AEC* III.7).
* `tate_gaussCM_neg`: **`T_ℓ[α]_{−ι} = T_ℓ[ᾱ]_ι`**, so `σ` with `σι = −ι` conjugates `T_ℓ[α]` to
  `T_ℓ[ᾱ]`.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped WeierstrassCurve

namespace TauTrack.S75

section Point

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsShortNF]

/-- `(−a, ιb)` lies on `y² = x³ + a₄x` with `(a, b)`, and is nonsingular with it. -/
theorem nonsingular_neg_mul (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1) {a b : K}
    (h : W.Nonsingular a b) : W.Nonsingular (-a) (i * b) := by
  rw [nonsingular_iff', equation_iff] at h ⊢
  simp only [a₁_of_isShortNF, a₂_of_isShortNF, a₃_of_isShortNF, ha₆] at h ⊢
  obtain ⟨he, hn⟩ := h
  refine ⟨by linear_combination b ^ 2 * hi - he, ?_⟩
  rcases hn with hn | hn
  · exact Or.inl fun h0 ↦ hn (by linear_combination h0)
  · exact Or.inr fun h0 ↦ hn (by linear_combination (-i) * h0 + 2 * b * hi)

variable [W.IsElliptic]

/-- The Gaussian integer `i` does not act by zero. -/
theorem gaussianIntCMAction_sqrtd_ne_zero (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1) :
    W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd ≠ 0 := fun h0 ↦ by
  have := (W.gaussianIntCMAction ha₆ i hi).injective (h0.trans (map_zero _).symm)
  exact absurd (congrArg Zsqrtd.im this) (by simp)

variable [DecidableEq K]

/-- **`[i](a, b) = (−a, ιb)`**: the Gaussian integer `i` acts on points by `(x, y) ↦ (−x, ιy)`. -/
theorem pointMap_gaussianIntCMAction_sqrtd_some (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1)
    {a b : K} (h : W.Nonsingular a b) :
    (W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd).pointMap (.some a b h) =
      .some (-a) (i * b) (nonsingular_neg_mul W ha₆ hi h) := by
  obtain ⟨φ, hφ⟩ := (Hom.eq_zero_or_exists_ofIsogeny _).resolve_left
    (gaussianIntCMAction_sqrtd_ne_zero W ha₆ hi)
  have hx := W.gaussianIntCMAction_sqrtd_mk_C_X ha₆ hi
  have hy := W.gaussianIntCMAction_sqrtd_mk_Y ha₆ hi
  rw [hφ, Hom.toNonUnitalAlgHom_ofIsogeny] at hx hy
  have hx' : φ.pullback (AdjoinRoot.of W.polynomial X) = -genericX W := hx
  have hy' : φ.pullback (AdjoinRoot.root W.polynomial) =
      algebraMap K W.FunctionField i * genericY W := hy
  rw [hφ, Hom.pointMap_eq_iff, Hom.tautologicalPoint_ofIsogeny,
    ← Point.some_coords (CoordinatePullback.tautologicalPoint_ne_zero _),
    Point.equivBaseChangeSelf_some, some_sub_baseChange_mem_polePoints_iff,
    coe_pointEquivDegreeOnePlace_some, CoordinatePullback.xCoord_tautologicalPoint,
    CoordinatePullback.yCoord_tautologicalPoint, hx', hy']
  refine ⟨?_, ?_⟩
  · rw [show -genericX W - algebraMap K W.FunctionField (-a) =
        -(genericX W - algebraMap K W.FunctionField a) by rw [map_neg]; ring, Valuation.map_neg]
    exact valuation_pointPlace_genericX_sub_lt_one W h.1
  · rw [show algebraMap K W.FunctionField i * genericY W - algebraMap K W.FunctionField (i * b) =
        algebraMap K W.FunctionField i * (genericY W - algebraMap K W.FunctionField b) by
        rw [map_mul]; ring, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (Place.algebraMap_mem_integers _ i))
      (valuation_pointPlace_genericY_sub_lt_one W h.1)

/-- **`[i]` built from `−ι` is `−[i]` on points.** -/
theorem pointMap_gaussianIntCMAction_neg (ha₆ : W.a₆ = 0) {i : K} (hi : i ^ 2 = -1)
    (hi' : (-i) ^ 2 = -1) (P : W.Point) :
    (W.gaussianIntCMAction ha₆ (-i) hi' Zsqrtd.sqrtd).pointMap P =
      -(W.gaussianIntCMAction ha₆ i hi Zsqrtd.sqrtd).pointMap P := by
  rcases P with _ | ⟨a, b, h⟩
  · rw [← Point.zero_def, Hom.pointMap_zero, Hom.pointMap_zero, neg_zero]
  rw [pointMap_gaussianIntCMAction_sqrtd_some, pointMap_gaussianIntCMAction_sqrtd_some,
    Point.neg_some, Point.some.injEq]
  exact ⟨rfl, by simp [negY]⟩

end Point

section Galois

variable {F L : Type*} [Field F] [Field L] [DecidableEq L] [Algebra F L]
  (W : WeierstrassCurve F) [W.IsShortNF] [W.IsElliptic] (ha₆ : W.a₆ = 0)

omit [DecidableEq L] [W.IsShortNF] [W.IsElliptic] in
theorem a₆_baseChange_eq_zero (h : W.a₆ = 0) : (W⁄L).toAffine.a₆ = 0 := by
  simp [h]

/-- **The Gaussian action on `W` over `L`** built from a square root `ι ∈ L` of `−1`. -/
noncomputable def gaussCM (ι : L) (hι : ι ^ 2 = -1) : CMAction GaussianInt (W⁄L).toAffine :=
  (W⁄L).toAffine.gaussianIntCMAction (a₆_baseChange_eq_zero (L := L) W ha₆) ι hι

omit [DecidableEq L] in
/-- `σ(ι)` is again a square root of `−1`. -/
theorem sq_algEquiv_apply {ι : L} (hι : ι ^ 2 = -1) (σ : L ≃ₐ[F] L) : σ ι ^ 2 = -1 := by
  rw [← map_pow, hι, map_neg, map_one]

/-- **Galois conjugation of the CM action on points**: `σ([i]_ι P) = [i]_{σι}(σP)`. -/
theorem map_pointMap_gaussCM_sqrtd {ι : L} (hι : ι ^ 2 = -1) (σ : L ≃ₐ[F] L)
    {ι' : L} (hι' : ι' ^ 2 = -1) (hσ : σ ι = ι') (P : (W⁄L).toAffine.Point) :
    Point.map σ.toAlgHom ((gaussCM W ha₆ ι hι Zsqrtd.sqrtd).pointMap P) =
      (gaussCM W ha₆ ι' hι' Zsqrtd.sqrtd).pointMap (Point.map σ.toAlgHom P) := by
  subst hσ
  rcases P with _ | ⟨a, b, h⟩
  · rw [← Point.zero_def, Hom.pointMap_zero, map_zero, Hom.pointMap_zero]
  unfold gaussCM
  rw [pointMap_gaussianIntCMAction_sqrtd_some, Point.map_some, Point.map_some,
    pointMap_gaussianIntCMAction_sqrtd_some, Point.some.injEq]
  exact ⟨map_neg _ _, map_mul _ _ _⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`T_ℓ` of the Gaussian action**, a ring homomorphism `ℤ[i] → End_{ℤ_ℓ}(T_ℓ E)`. -/
noncomputable def tateGauss (ι : L) (hι : ι ^ 2 = -1) :
    GaussianInt →+* Module.End ℤ_[ℓ] (TateModule ℓ (W⁄L).toAffine.Point) :=
  (tateEnd ℓ).comp (gaussCM W ha₆ ι hι : GaussianInt →+* Hom (W⁄L).toAffine (W⁄L).toAffine)

theorem tateGauss_apply {ι : L} (hι : ι ^ 2 = -1) (α : GaussianInt) :
    tateGauss W ha₆ ℓ ι hι α = tateHom ℓ (gaussCM W ha₆ ι hι α) :=
  rfl

/-- `T_ℓ` of a morphism depends only on its action on points. -/
theorem tateHom_congr {W₁ W₂ : WeierstrassCurve.Affine L} [W₁.IsElliptic] [W₂.IsElliptic]
    {f g : Hom W₁ W₂} (h : ∀ P, f.pointMap P = g.pointMap P) : tateHom ℓ f = tateHom ℓ g := by
  have : f.pointMapHom = g.pointMapHom := AddMonoidHom.ext h
  rw [show tateHom ℓ f = TateModule.mapLinearMap f.pointMapHom from rfl, this]
  rfl

/-- **Galois conjugation of `T_ℓ[i]`**: `σ ∘ T_ℓ[i]_ι = T_ℓ[i]_{σι} ∘ σ`. -/
theorem tate_gaussCM_sqrtd_galois {ι : L} (hι : ι ^ 2 = -1) (σ : L ≃ₐ[F] L)
    {ι' : L} (hι' : ι' ^ 2 = -1) (hσ : σ ι = ι') :
    W.tateModuleGaloisRepresentation ℓ σ * tateGauss W ha₆ ℓ ι hι Zsqrtd.sqrtd =
      tateGauss W ha₆ ℓ ι' hι' Zsqrtd.sqrtd * W.tateModuleGaloisRepresentation ℓ σ := by
  refine LinearMap.ext fun x ↦ TateModule.ext fun n ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, WeierstrassCurve.tateModuleGaloisRepresentation_apply,
    tateGauss_apply, tateHom_apply, TateModule.proj_map, TateModule.levelMap_apply,
    Hom.pointMapHom_apply]
  exact map_pointMap_gaussCM_sqrtd W ha₆ hι σ hι' hσ _

/-- **Galois conjugation of the whole CM action on `T_ℓ`**: `σ ∘ T_ℓ[α]_ι = T_ℓ[α]_{σι} ∘ σ`
for every Gaussian integer `α`. The intertwined `α` form a subring containing `i`. -/
theorem tate_gaussCM_galois {ι : L} (hι : ι ^ 2 = -1) (σ : L ≃ₐ[F] L)
    {ι' : L} (hι' : ι' ^ 2 = -1) (hσ : σ ι = ι') (α : GaussianInt) :
    W.tateModuleGaloisRepresentation ℓ σ * tateGauss W ha₆ ℓ ι hι α =
      tateGauss W ha₆ ℓ ι' hι' α * W.tateModuleGaloisRepresentation ℓ σ := by
  set ρ := W.tateModuleGaloisRepresentation ℓ σ
  set f := tateGauss W ha₆ ℓ ι hι
  set g := tateGauss W ha₆ ℓ ι' hι'
  let S : Subring GaussianInt :=
    { carrier := {α | ρ * f α = g α * ρ}
      mul_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
        rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]
      one_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add, mul_add, add_mul] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp
      neg_mem' := fun {a} ha ↦ by
        simp only [Set.mem_ofPred_eq, map_neg, mul_neg, neg_mul] at ha ⊢
        rw [ha] }
  have hsq : Zsqrtd.sqrtd ∈ S := tate_gaussCM_sqrtd_galois W ha₆ ℓ hι σ hι' hσ
  have hα : α = (α.re : GaussianInt) + Zsqrtd.sqrtd * (α.im : GaussianInt) := by
    ext <;> simp
  have : α ∈ S := hα ▸ S.add_mem (intCast_mem S _) (S.mul_mem hsq (intCast_mem S _))
  exact this

/-- **`T_ℓ[α]_{−ι} = T_ℓ[ᾱ]_ι`**: replacing `ι` by `−ι` conjugates the Gaussian action. -/
theorem tate_gaussCM_neg {ι : L} (hι : ι ^ 2 = -1) (hι' : (-ι) ^ 2 = -1) (α : GaussianInt) :
    tateGauss W ha₆ ℓ (-ι) hι' α = tateGauss W ha₆ ℓ ι hι (star α) := by
  have h := Zsqrtd.hom_ext (tateGauss W ha₆ ℓ (-ι) hι')
    ((tateGauss W ha₆ ℓ ι hι).comp (starRingEnd GaussianInt)) ?_
  · exact congrArg (fun φ ↦ φ α) h
  have hstar : starRingEnd GaussianInt Zsqrtd.sqrtd = -Zsqrtd.sqrtd := by
    ext <;> simp [starRingEnd_apply]
  rw [RingHom.comp_apply, hstar, map_neg, tateGauss_apply, tateGauss_apply, ← map_neg]
  apply tateHom_congr
  intro P
  rw [Hom.neg_pointMap]
  unfold gaussCM
  exact pointMap_gaussianIntCMAction_neg _ _ hι hι' P

end Galois

end TauTrack.S75
