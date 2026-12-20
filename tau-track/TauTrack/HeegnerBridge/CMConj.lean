module

public import TauTrack.HeegnerBridge.ConjJ
public import TauTrack.HeegnerBridge.Bridge
public import TauTrack.Kolyvagin.RingClassDihedral

/-!
# Complex conjugation on singular moduli and on Heegner points

Let `K` be an imaginary quadratic field, `σ₀ : K → ℚˢ` an embedding, `ψ : Kˢ → ℂ` a complex
embedding and `e : Kˢ ≃ ℚˢ` the identification of separable closures along `σ₀`.

**Complex conjugation in `G_ℚ`.** An element `τ ∈ G_ℚ` is *complex conjugation for `ψ`*
(`IsComplexConj σ₀ ψ τ`) when `ψ(e⁻¹(τ z)) = conj ψ(e⁻¹ z)` for all `z ∈ ℚˢ`. Such a `τ` exists
(`complexConj σ₀ ψ`, by pulling `conj` back along the embedding `ψ ∘ e⁻¹` of `ℚˢ`, whose image is
stable under `conj` since it consists of roots of rational polynomials), and it does not fix
`σ₀(K)` (`complexConj_not_mem_fixingSubgroup`): otherwise `ψ|_K` would be a real embedding.
This is the general form of the private `embQ`, `embK`, `complexConjQ` of
`Heegner/Level11HeegnerSystem.lean` §2, which are also restated (`embQ`, `embK`, `complexConjQ`).

**Singular moduli.** `conj j(c)` is again a singular modulus of the same order: `conj j(c) = j(u)`
for a class `u` (`exists_conj_jPic`, the Hilbert class polynomial has integer coefficients). The
dihedral relation `τ σ_g τ⁻¹ = σ_g⁻¹` on `Gal(K[f]/K)` (`res_conjGal_ringClassFieldOf`) and the
main theorem of complex multiplication give

  `conj j(c) = j(u)  ⟹  conj j(a c) = j(a⁻¹ u)` for every `a ∈ Pic(O_f)` (`conj_jPic_mul`).

**Heegner points.** If `τ` is a Heegner point for `(𝔫, c)` and `conj j(c) = j(u)`, then `−τ̄` is
a Heegner point for `(𝔫', u)` (`isHeegnerPoint_J_smul`): `j(−τ̄) = conj j(c) = j(u)` and
`j(−Nτ̄) = conj j([𝔫]c) = j([𝔫]⁻¹u) = j([𝔫']u)`. No count of roots of `Φ_N` is needed.
-/

@[expose] public section

open Polynomial UpperHalfPlane CongruenceSubgroup NumberField ComplexConjugate
open TauCeti TauCeti.ModularForm
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Kolyvagin TauTrack.Heegner.AlgebraicEndomorphism
open TauCeti.BinaryQuadraticForm

noncomputable section

namespace TauTrack.HeegnerBridge

/-! ## Complex conjugation in `G_ℚ` -/

section ComplexConjugation

/-- Every embedding of `ℚˢ` into `ℂ` has image stable under complex conjugation. -/
theorem exists_preimage_conj (φ : SeparableClosure ℚ →+* ℂ) (z : SeparableClosure ℚ) :
    ∃ w : SeparableClosure ℚ, φ w = conj (φ z) := by
  set P : ℚ[X] := minpoly ℚ z
  have halg : IsIntegral ℚ z := Algebra.IsIntegral.isIntegral z
  have hsep : P.Separable := (minpoly.irreducible halg).separable
  have hsplits : (P.map (algebraMap ℚ (SeparableClosure ℚ))).Splits :=
    IsSepClosed.splits_codomain _ hsep
  have hmon : (P.map (algebraMap ℚ (SeparableClosure ℚ))).Monic := (minpoly.monic halg).map _
  have hprod : P.map (algebraMap ℚ (SeparableClosure ℚ)) =
      ((P.map (algebraMap ℚ (SeparableClosure ℚ))).roots.map
        fun a => Polynomial.X - Polynomial.C a).prod := by
    have h := hsplits.eq_prod_roots
    rw [hmon.leadingCoeff, map_one, one_mul] at h
    exact h
  have hcomp : φ.comp (algebraMap ℚ (SeparableClosure ℚ)) = algebraMap ℚ ℂ :=
    RingHom.ext fun q => by simp
  have hprodC : P.map (algebraMap ℚ ℂ) =
      ((P.map (algebraMap ℚ (SeparableClosure ℚ))).roots.map
        fun a => Polynomial.X - Polynomial.C (φ a)).prod := by
    rw [← hcomp, ← Polynomial.map_map]
    conv_lhs => rw [hprod]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => by
      simp [Function.comp_apply])
  have hroot_z : (P.map (algebraMap ℚ ℂ)).eval (φ z) = 0 := by
    rw [← hcomp, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_map,
      ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hroot_conj : (P.map (algebraMap ℚ ℂ)).eval (conj (φ z)) = 0 := by
    have h1 := congrArg (starRingEnd ℂ) hroot_z
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at h1
    have hq : (starRingEnd ℂ).comp (algebraMap ℚ ℂ) = algebraMap ℚ ℂ :=
      RingHom.ext fun q => by simp
    rw [hq, ← Polynomial.eval_map] at h1
    exact h1
  rw [hprodC, Polynomial.eval_multiset_prod, Multiset.map_map] at hroot_conj
  obtain ⟨w, -, hw⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hroot_conj)
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at hw
  exact ⟨w, hw.symm⟩

/-- **Complex conjugation on `ℚˢ` for an embedding `φ : ℚˢ → ℂ`**: the element of `G_ℚ` with
`φ ∘ τ = conj ∘ φ`. -/
def complexConjOf (φ : SeparableClosure ℚ →+* ℂ) : AbsoluteGaloisGroup ℚ where
  toFun z := (exists_preimage_conj φ z).choose
  invFun z := (exists_preimage_conj φ z).choose
  left_inv z := φ.injective (by
    rw [(exists_preimage_conj φ _).choose_spec, (exists_preimage_conj φ z).choose_spec,
      Complex.conj_conj])
  right_inv z := φ.injective (by
    rw [(exists_preimage_conj φ _).choose_spec, (exists_preimage_conj φ z).choose_spec,
      Complex.conj_conj])
  map_mul' x y := φ.injective (by
    rw [(exists_preimage_conj φ (x * y)).choose_spec, map_mul, map_mul, map_mul,
      (exists_preimage_conj φ x).choose_spec, (exists_preimage_conj φ y).choose_spec])
  map_add' x y := φ.injective (by
    rw [(exists_preimage_conj φ (x + y)).choose_spec, map_add, map_add, map_add,
      (exists_preimage_conj φ x).choose_spec, (exists_preimage_conj φ y).choose_spec])
  commutes' q := φ.injective (by
    rw [(exists_preimage_conj φ _).choose_spec]
    simp)

theorem complexConjOf_apply (φ : SeparableClosure ℚ →+* ℂ) (z : SeparableClosure ℚ) :
    φ (complexConjOf φ z) = conj (φ z) :=
  (exists_preimage_conj φ z).choose_spec

variable {K : Type} [Field K] [NumberField K] (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
  (ψ : SeparableClosure K →+* ℂ)

/-- The embedding `ψ ∘ e⁻¹ : ℚˢ → ℂ`, with `e : Kˢ ≃ ℚˢ` the identification along `σ₀`. -/
def sepEmbQ : SeparableClosure ℚ →+* ℂ :=
  ψ.comp (separableClosureRingEquiv ℚ K σ₀).symm.toRingHom

theorem sepEmbQ_sigma0 (x : K) : sepEmbQ σ₀ ψ (σ₀ x) = ψ (algebraMap K (SeparableClosure K) x) := by
  rw [sepEmbQ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    separableClosureRingEquiv_symm_apply_eq_algebraMap]

/-- `τ ∈ G_ℚ` **is complex conjugation for `ψ`**: `ψ(e⁻¹(τ z)) = conj ψ(e⁻¹ z)`. -/
def IsComplexConj (τ : AbsoluteGaloisGroup ℚ) : Prop :=
  ∀ z : SeparableClosure ℚ, sepEmbQ σ₀ ψ (τ z) = conj (sepEmbQ σ₀ ψ z)

/-- The complex conjugation of `G_ℚ` attached to `ψ` and `σ₀`. -/
def complexConj : AbsoluteGaloisGroup ℚ := complexConjOf (sepEmbQ σ₀ ψ)

theorem isComplexConj_complexConj : IsComplexConj σ₀ ψ (complexConj σ₀ ψ) :=
  complexConjOf_apply (sepEmbQ σ₀ ψ)

/-- **Complex conjugation is not in `G_K`** when `K` is totally complex. -/
theorem not_mem_fixingSubgroup_of_isComplexConj [IsTotallyComplex K] {τ : AbsoluteGaloisGroup ℚ}
    (hτ : IsComplexConj σ₀ ψ τ) : τ ∉ σ₀.fieldRange.fixingSubgroup := by
  intro hmem
  set ι : K →+* ℂ := ψ.comp (algebraMap K (SeparableClosure K))
  have hcomp := IsTotallyComplex.isComplex (InfinitePlace.mk ι)
  have hnotreal : ¬ ComplexEmbedding.IsReal ι := fun hr =>
    (InfinitePlace.not_isReal_iff_isComplex.mpr hcomp) (InfinitePlace.isReal_mk_iff.mpr hr)
  apply hnotreal
  rw [ComplexEmbedding.isReal_iff]
  ext x
  have hfix : τ (σ₀ x) = σ₀ x :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem (σ₀ x) ⟨x, rfl⟩
  have h := hτ (σ₀ x)
  rw [hfix, sepEmbQ_sigma0] at h
  exact h.symm

theorem complexConj_not_mem_fixingSubgroup [IsTotallyComplex K] :
    complexConj σ₀ ψ ∉ σ₀.fieldRange.fixingSubgroup :=
  not_mem_fixingSubgroup_of_isComplexConj σ₀ ψ (isComplexConj_complexConj σ₀ ψ)

variable {σ₀ ψ}

/-- The automorphism `κ = e⁻¹ τ e` of `Kˢ` lies over complex conjugation. -/
theorem psi_conjSep {τ : AbsoluteGaloisGroup ℚ} (hτ : IsComplexConj σ₀ ψ τ)
    (y : SeparableClosure K) :
    ψ ((separableClosureRingEquiv ℚ K σ₀).symm (τ (separableClosureRingEquiv ℚ K σ₀ y))) =
      conj (ψ y) := by
  have h := hτ (separableClosureRingEquiv ℚ K σ₀ y)
  simp only [sepEmbQ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] at h
  exact h

theorem psi_conjSep_symm {τ : AbsoluteGaloisGroup ℚ} (hτ : IsComplexConj σ₀ ψ τ)
    (y : SeparableClosure K) :
    ψ ((separableClosureRingEquiv ℚ K σ₀).symm (τ⁻¹ (separableClosureRingEquiv ℚ K σ₀ y))) =
      conj (ψ y) := by
  set e := separableClosureRingEquiv ℚ K σ₀
  have h := psi_conjSep hτ (e.symm (τ⁻¹ (e y)))
  rw [RingEquiv.apply_symm_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply,
    RingEquiv.symm_apply_apply] at h
  rw [AlgEquiv.aut_inv, h, Complex.conj_conj]

variable (σ₀)

/-- `conjGal τ g` acts on `Kˢ` as `κ⁻¹ g κ` with `κ = e⁻¹ τ e`. -/
theorem conjGal_apply [Normal ℚ K] (τ : AbsoluteGaloisGroup ℚ) (g : AbsoluteGaloisGroup K)
    (x : SeparableClosure K) :
    conjGal ℚ K σ₀ τ g x =
      (separableClosureRingEquiv ℚ K σ₀).symm (τ⁻¹ (separableClosureRingEquiv ℚ K σ₀
        (g ((separableClosureRingEquiv ℚ K σ₀).symm (τ (separableClosureRingEquiv ℚ K σ₀ x)))))) := by
  change (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀).symm
      ⟨τ⁻¹ * (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ g : AbsoluteGaloisGroup ℚ) * τ, _⟩ x = _
  rw [absoluteGaloisGroupEquivFixingSubgroup_symm_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    absoluteGaloisGroupEquivFixingSubgroup_apply]

/-! ### The embeddings of the level-11 file, in general form -/

theorem exists_embQ_comp_sigma0 (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K]
    (ιK : K →+* ℂ) : ∃ ψQ : SeparableClosure ℚ →+* ℂ, ∀ x : K, ψQ (σ₀ x) = ιK x := by
  classical
  let emb0 : SeparableClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let φ₀ : K →+* ℂ := emb0.toRingHom.comp σ₀.toRingHom
  let φ₁ : K →+* ℂ := ιK
  let φ₂ : K →+* ℂ := (starRingEnd ℂ).comp ιK
  have hne : φ₁ ≠ φ₂ := by
    intro h
    have hcomp := IsTotallyComplex.isComplex (InfinitePlace.mk ιK)
    have hnotreal : ¬ ComplexEmbedding.IsReal ιK := fun hr =>
      (InfinitePlace.not_isReal_iff_isComplex.mpr hcomp) (InfinitePlace.isReal_mk_iff.mpr hr)
    apply hnotreal
    rw [ComplexEmbedding.isReal_iff]
    exact h.symm
  have hcard : Fintype.card (K →+* ℂ) = 2 := by
    rw [NumberField.Embeddings.card K ℂ, hK]
  have hor : φ₀ = φ₁ ∨ φ₀ = φ₂ := by
    have hpair : ({φ₁, φ₂} : Finset (K →+* ℂ)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_pair hne, hcard]
    have hmem : φ₀ ∈ ({φ₁, φ₂} : Finset (K →+* ℂ)) := hpair.symm ▸ Finset.mem_univ φ₀
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hor with h1 | h2
  · refine ⟨emb0.toRingHom, fun x => ?_⟩
    exact congrArg (fun f : K →+* ℂ => f x) h1
  · refine ⟨(starRingEnd ℂ).comp emb0.toRingHom, fun x => ?_⟩
    have hx := congrArg (fun f : K →+* ℂ => starRingEnd ℂ (f x)) h2
    simpa [φ₀, φ₂] using hx

/-- An embedding `ℚˢ → ℂ` extending `ιK` along `σ₀`. -/
def embQ (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (ιK : K →+* ℂ) :
    SeparableClosure ℚ →+* ℂ :=
  (exists_embQ_comp_sigma0 σ₀ hK ιK).choose

theorem embQ_sigma0 (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (ιK : K →+* ℂ) (x : K) :
    embQ σ₀ hK ιK (σ₀ x) = ιK x :=
  (exists_embQ_comp_sigma0 σ₀ hK ιK).choose_spec x

/-- The embedding `Kˢ → ℂ` extending `ιK : K → ℂ`, compatible with `σ₀`. -/
def embK (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (ιK : K →+* ℂ) :
    SeparableClosure K →+* ℂ :=
  (embQ σ₀ hK ιK).comp (separableClosureRingEquiv ℚ K σ₀).toRingHom

theorem embK_algebraMap (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (ιK : K →+* ℂ)
    (x : K) : embK σ₀ hK ιK (algebraMap K (SeparableClosure K) x) = ιK x := by
  change embQ σ₀ hK ιK (separableClosureRingEquiv ℚ K σ₀ (algebraMap K (SeparableClosure K) x)) = _
  rw [separableClosureRingEquiv_algebraMap, embQ_sigma0]

theorem sepEmbQ_embK (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (ιK : K →+* ℂ) :
    sepEmbQ σ₀ (embK σ₀ hK ιK) = embQ σ₀ hK ιK :=
  RingHom.ext fun z => by
    simp [sepEmbQ, embK, RingEquiv.apply_symm_apply]

/-- Complex conjugation for `embK σ₀ hK ιK` (the `complexConjQ` of the level-11 file). -/
def complexConjQ (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (ιK : K →+* ℂ) :
    AbsoluteGaloisGroup ℚ :=
  complexConj σ₀ (embK σ₀ hK ιK)

theorem embQ_complexConjQ (hK : Module.finrank ℚ K = 2) [IsTotallyComplex K] (ιK : K →+* ℂ)
    (z : SeparableClosure ℚ) :
    embQ σ₀ hK ιK (complexConjQ σ₀ hK ιK z) = conj (embQ σ₀ hK ιK z) := by
  rw [← sepEmbQ_embK]
  exact isComplexConj_complexConj σ₀ _ z

end ComplexConjugation

/-! ## Complex conjugation of singular moduli -/

section SingularModuli

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
  (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]

omit [IsGalois ℚ K] in
/-- **The conjugate of a singular modulus is a singular modulus of the same order**, because the
Hilbert class polynomial has integer coefficients. -/
theorem exists_conj_jPic (c : Pic (intAddMulOrder K f)) :
    ∃ u : Pic (intAddMulOrder K f), conj (jPic K hK ψ f c) = jPic K hK ψ f u := by
  have h := isRoot_hilbertClassPolynomial_jPic hK ψ f c
  have hc : (hilbertClassPolynomial (orderDiscrNat K f)).IsRoot (conj (jPic K hK ψ f c)) := by
    rw [← map_hilbertClassPolynomialInt] at h ⊢
    rw [Polynomial.IsRoot, Polynomial.eval_map] at h ⊢
    have h1 := congrArg (starRingEnd ℂ) h
    rw [map_zero, Polynomial.hom_eval₂] at h1
    have hq : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := RingHom.ext_int _ _
    rwa [hq] at h1
  obtain ⟨u, hu⟩ := (isRoot_hilbertClassPolynomial_jPic_iff hK ψ f _).mp hc
  exact ⟨u, hu.symm⟩

variable {σ₀ ψ}

omit [IsGalois ℚ K] in
theorem conj_jPic_eq_iff {c u : Pic (intAddMulOrder K f)} :
    conj (jPic K hK ψ f c) = jPic K hK ψ f u ↔ conj (jPic K hK ψ f u) = jPic K hK ψ f c := by
  constructor <;> intro h <;> rw [← h, Complex.conj_conj]

/-- **The dihedral relation on singular moduli.** If `conj j(c) = j(u)`, then
`conj j(g ⋆ u) = j(g⁻¹ ⋆ c)` for every `g ∈ Pic(O_f)`. -/
theorem conj_jPic_star {τ : AbsoluteGaloisGroup ℚ} (hτ : IsComplexConj σ₀ ψ τ)
    (hτK : τ ∉ σ₀.fieldRange.fixingSubgroup) (g : Pic (intAddMulOrder K f))
    {c u : Pic (intAddMulOrder K f)} (hu : conj (jPic K hK ψ f c) = jPic K hK ψ f u) :
    conj (jPic K hK ψ f (RatExpr.star hK ψ f g u)) = jPic K hK ψ f (RatExpr.star hK ψ f g⁻¹ c) := by
  set L := ringClassFieldOf K f
  set e := separableClosureRingEquiv ℚ K σ₀
  set σg := ringClassArtinEquiv (intAddMulOrder K f) g
  obtain ⟨h, hh⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L)
    (E := SeparableClosure K) σg
  have hdih := res_conjGal_ringClassFieldOf σ₀ hK f hτK h
  rw [hh] at hdih
  -- the element `x = j(c)` of `Kˢ`
  set x : SeparableClosure K := L.val (jRCF K hK ψ f c)
  -- `κ x = j(u)`
  have hκx : e.symm (τ (e x)) = L.val (jRCF K hK ψ f u) := by
    apply ψ.injective
    rw [psi_conjSep hτ, psi_jRCF, psi_jRCF, hu]
  -- `h (j(u)) = j(g ⋆ u)`
  have hh_u : h (L.val (jRCF K hK ψ f u)) = L.val (jRCF K hK ψ f (RatExpr.star hK ψ f g u)) := by
    have h1 := AlgEquiv.restrictNormal_commutes h L (jRCF K hK ψ f u)
    change L.val _ = h (L.val _) at h1
    rw [← h1]
    change L.val ((AlgEquiv.restrictNormalHom L h) (jRCF K hK ψ f u)) = _
    rw [hh, RatExpr.artin_jRCF]
  -- `κ⁻¹ h κ x = σ_g⁻¹ x = j(g⁻¹ ⋆ c)`
  have hconj_x : conjGal ℚ K σ₀ τ h x = L.val (jRCF K hK ψ f (RatExpr.star hK ψ f g⁻¹ c)) := by
    have h1 := AlgEquiv.restrictNormal_commutes (conjGal ℚ K σ₀ τ h) L (jRCF K hK ψ f c)
    change L.val _ = (conjGal ℚ K σ₀ τ h) x at h1
    rw [← h1]
    change L.val ((AlgEquiv.restrictNormalHom L (conjGal ℚ K σ₀ τ h)) (jRCF K hK ψ f c)) = _
    rw [hdih, ← map_inv, RatExpr.artin_jRCF]
  have key := congrArg ψ hconj_x
  rw [conjGal_apply, hκx, hh_u, psi_conjSep_symm hτ, psi_jRCF, psi_jRCF] at key
  exact key

/-- **Complex conjugation inverts the action of `Pic(O_f)` on singular moduli**: if
`conj j(c) = j(u)`, then `conj j(a c) = j(a⁻¹ u)`. -/
theorem conj_jPic_mul {τ : AbsoluteGaloisGroup ℚ} (hτ : IsComplexConj σ₀ ψ τ)
    (hτK : τ ∉ σ₀.fieldRange.fixingSubgroup) {c u : Pic (intAddMulOrder K f)}
    (hu : conj (jPic K hK ψ f c) = jPic K hK ψ f u) (a : Pic (intAddMulOrder K f)) :
    conj (jPic K hK ψ f (a * c)) = jPic K hK ψ f (a⁻¹ * u) := by
  have hu' := (conj_jPic_eq_iff hK f).mp hu
  have h := conj_jPic_star hK f hτ hτK (if cmSign K hK ψ f then a else a⁻¹) hu'
  by_cases hs : cmSign K hK ψ f
  · simpa [RatExpr.star, hs] using h
  · simpa [RatExpr.star, hs] using h

end SingularModuli

/-! ## Complex conjugation of Heegner points -/

section HeegnerPoints

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ}
  {ψ : SeparableClosure K →+* ℂ} {N : ℕ} [Fact N.Prime] [NeZero N] (H : HeegnerPrime K N)
  (f : ℕ) [NeZero f]

/-- **Complex conjugation exchanges the two families of Heegner points**: if `τ` is a Heegner point
for `(𝔫, c)` and `conj j(c) = j(u)`, then `−τ̄` is a Heegner point for `(𝔫', u)`. -/
theorem isHeegnerPoint_J_smul {τc : AbsoluteGaloisGroup ℚ} (hτc : IsComplexConj σ₀ ψ τc)
    (hτK : τc ∉ σ₀.fieldRange.fixingSubgroup) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
    (hNf : ¬ N ∣ f) {c u : Pic (intAddMulOrder K f)}
    (hu : conj (jPic K hK ψ f c) = jPic K hK ψ f u) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    IsHeegnerPoint hK ψ H.swap f hNf u (J • τ) := by
  refine ⟨?_, ?_⟩
  · rw [j_J_smul, hτ.1, hu]
  · have hsw : H.swap.cls hK f hNf = H.cls' hK f hNf := rfl
    have hinv : (H.cls hK f hNf)⁻¹ = H.cls' hK f hNf :=
      inv_eq_of_mul_eq_one_right (H.cls_mul_cls' hK f hmul hNf)
    rw [jN_J_smul, hτ.2, conj_jPic_mul hK f hτc hτK hu, hsw, hinv]

end HeegnerPoints

end TauTrack.HeegnerBridge
