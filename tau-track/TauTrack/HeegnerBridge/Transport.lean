import TauTrack.HeegnerBridge.Points
import TauTrack.Kolyvagin.Main

/-!
# Transport of points to `W(ℂ)`

For a Weierstrass curve `W/ℚ`, a field `K`, an extension `L/K` and a ring homomorphism
`φ : L →+* ℂ`, the map `mapPointToC W K L φ : ((W⁄K)⁄L)(L) →+ (W⁄ℂ)(ℂ)` applies `φ` to the
coordinates; `mapPointCoeffToC W K ψ` is the same on the coefficient module `(W⁄K).PointCoeff`
of Galois cohomology. Both are injective, and they are compatible with the inclusions
`E(L) → E(Kˢ)` of `abelianGaloisLevel` and `E(K) → E(Kˢ)`.

This is the level-free form of the private transport of `Heegner/Level11HeegnerSystem.lean`, §2
(there for `curve11a2` over `ℤ`).

The Heegner point `B.point … c ∈ W(K[f])` of a modular bridge is sent to the complex point
`B.pointC τ` at a Heegner point `τ` for `c` (`mapPointToC_point`).
-/

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open scoped MatrixGroups Manifold

noncomputable section

namespace TauTrack.HeegnerBridge

section Transport

variable (W : WeierstrassCurve ℚ)

theorem baseChange_baseChange (K L : Type*) [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]
    [Algebra K L] : (W⁄K)⁄L = W⁄L := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg W.map (Subsingleton.elim _ _)

theorem baseChange_self_rat (K : Type*) [Field K] [Algebra ℚ K] : (W⁄K)⁄K = W⁄K := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg W.map (Subsingleton.elim _ _)

/-- Identify `((W⁄K)⁄L)(L)` with `(W⁄L)(L)`. -/
def toW (K L : Type*) [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] [DecidableEq L]
    [Algebra K L] : ((W⁄K)⁄L).toAffine.Point ≃+ (W⁄L).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
    (baseChange_baseChange W K L)

/-- Push a point of `((W⁄K)⁄L)(L)` to `W(ℂ)` along a ring homomorphism `φ : L →+* ℂ`. -/
def mapPointToC (K L : Type*) [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] [DecidableEq L]
    [Algebra K L] (φ : L →+* ℂ) : ((W⁄K)⁄L).toAffine.Point →+ (W⁄ℂ).toAffine.Point :=
  letI := Classical.decEq ℂ
  (Affine.Point.map (W' := W.toAffine) (RingHom.toRatAlgHom φ)).comp (toW W K L).toAddMonoidHom

theorem mapPointToC_some (K L : Type*) [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]
    [DecidableEq L] [Algebra K L] (φ : L →+* ℂ) {x y : L}
    (hns : ((W⁄K)⁄L).toAffine.Nonsingular x y) :
    ∃ hns' : (W⁄ℂ).toAffine.Nonsingular (φ x) (φ y),
      mapPointToC W K L φ (.some x y hns) = .some (φ x) (φ y) hns' := by
  let _ := Classical.decEq ℂ
  have h1 : mapPointToC W K L φ (.some x y hns) =
      Affine.Point.map (W' := W.toAffine) (RingHom.toRatAlgHom φ)
        (AddEquiv.cast (M := fun V : WeierstrassCurve L => V.toAffine.Point)
          (baseChange_baseChange W K L) (.some x y hns)) := rfl
  rw [h1, AddEquiv.cast_apply, Affine.Point.cast_some (baseChange_baseChange W K L),
    Affine.Point.map_some]
  exact ⟨_, rfl⟩

theorem mapPointToC_injective (K L : Type*) [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]
    [DecidableEq L] [Algebra K L] (φ : L →+* ℂ) : Function.Injective (mapPointToC W K L φ) := by
  let _ := Classical.decEq ℂ
  exact (Affine.Point.map_injective (RingHom.toRatAlgHom φ)).comp (toW W K L).injective

/-- Push a point of `(W⁄K).PointCoeff` to `W(ℂ)` along `ψ : Kˢ →+* ℂ`. -/
def mapPointCoeffToC (K : Type*) [Field K] [Algebra ℚ K] (ψ : SeparableClosure K →+* ℂ) :
    (W⁄K).PointCoeff →+ (W⁄ℂ).toAffine.Point :=
  letI := Classical.decEq (AlgebraicClosure K)
  (mapPointToC W K (SeparableClosure K) ψ).comp (W⁄K).pointCoeffEquiv.symm.toAddMonoidHom

theorem mapPointCoeffToC_injective (K : Type*) [Field K] [Algebra ℚ K]
    (ψ : SeparableClosure K →+* ℂ) : Function.Injective (mapPointCoeffToC W K ψ) := by
  let _ := Classical.decEq (AlgebraicClosure K)
  exact (mapPointToC_injective W K (SeparableClosure K) ψ).comp
    (W⁄K).pointCoeffEquiv.symm.injective

theorem mapPointCoeffToC_incl (K : Type*) [Field K] [Algebra ℚ K]
    (ψ : SeparableClosure K →+* ℂ) (L : IntermediateField K (SeparableClosure K))
    [DecidableEq L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (P : ((W⁄K)⁄L).toAffine.Point) :
    mapPointCoeffToC W K ψ ((abelianGaloisLevel (W⁄K) L).incl P) =
      mapPointToC W K L (ψ.comp L.val.toRingHom) P := by
  let _ := Classical.decEq (AlgebraicClosure K)
  cases P with
  | zero =>
    change mapPointCoeffToC W K ψ ((abelianGaloisLevel (W⁄K) L).incl 0) =
      mapPointToC W K L (ψ.comp L.val.toRingHom) 0
    rw [map_zero, map_zero, map_zero]
  | some x y hns =>
    have hincl : (abelianGaloisLevel (W⁄K) L).incl (.some x y hns) =
        (W⁄K).pointCoeffEquiv
          (.some (L.val x) (L.val y)
            (((W⁄K).toAffine.baseChange_nonsingular L.val.injective x y).mpr hns)) :=
      rfl
    rw [hincl, mapPointCoeffToC, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply]
    obtain ⟨h1, e1⟩ := mapPointToC_some W K (SeparableClosure K) ψ
      (((W⁄K).toAffine.baseChange_nonsingular L.val.injective x y).mpr hns)
    obtain ⟨h2, e2⟩ := mapPointToC_some W K L (ψ.comp L.val.toRingHom) hns
    rw [e1, e2]
    rfl

end Transport

/-! ## Heegner points of a bridge, transported -/

section Point

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  (B : ModularBridge N W)
  {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)

/-- The complex embedding sends the Heegner point of `c` over `K[f]` to the complex point of the
parametrisation at a Heegner point for `c`. -/
theorem mapPointToC_point (f : ℕ) [NeZero f] [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    mapPointToC W K (ringClassFieldOf K f) (ψ.comp (ringClassFieldOf K f).val.toRingHom)
      (B.point hK ψ H f hNf hunit hnd c) = B.pointC τ := by
  obtain ⟨h, e⟩ := mapPointToC_some W K (ringClassFieldOf K f)
    (ψ.comp (ringClassFieldOf K f).val.toRingHom)
    (Affine.equation_iff_nonsingular.mp (B.equation_heegner hK ψ H f hNf hunit hnd c))
  rw [ModularBridge.point, e, ModularBridge.pointC, Affine.Point.some.injEq]
  exact ⟨B.psi_X hK ψ H f hNf hunit hnd c hτ, B.psi_Y hK ψ H f hNf hunit hnd c hτ⟩

/-- The Galois action on Heegner points, for any decidability instance on `K[f]`. -/
theorem artin_smul_point' (f : ℕ) [NeZero f] [DecidableEq (ringClassFieldOf K f)] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (g c : Pic (intAddMulOrder K f)) :
    (AbelianGal.mk (ringClassArtinEquiv (intAddMulOrder K f) g)) •
        B.point hK ψ H f hNf hunit hnd c =
      B.point hK ψ H f hNf hunit hnd (RatExpr.star hK ψ f g c) := by
  rw [AbelianGal.smul_def, ModularBridge.point, Affine.Point.map_some, ModularBridge.point,
    Affine.Point.some.injEq]
  exact ⟨B.artin_X hK ψ H f hNf g c, B.artin_Y hK ψ H f hNf g c⟩

/-- **The norm relation along a generator.** Let `q ∤ fN` be inert, `σ` an element of order
`q + 1` of `Gal(K[fq]/K)` trivial on `K[f]`, and suppose the parametrisation intertwines `T_q`
with multiplication by `a`. Then `∑_{i ≤ q} σ^{i+1} y_{fq}` is sent to `a • P(τ_f)` in `W(ℂ)`,
where `y_{fq}` is the Heegner point of the trivial class of conductor `fq` and `τ_f` a Heegner
point of the trivial class of conductor `f`. -/
theorem sum_pow_smul_point (f q f_s : ℕ) [NeZero f] [NeZero f_s] [Fact q.Prime]
    (hf_eq : f_s = f * q) (hqf : ¬ q ∣ f) (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime)
    (hNf : ¬ N ∣ f) (hNfs : ¬ N ∣ f_s)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hunit_s : f_s ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (hnd_s : H.cls hK f_s hNfs ≠ H.cls' hK f_s hNfs)
    (a : ℤ)
    (hHecke : ∀ τ : ℍ, ∑ A ∈ primitiveReps (q : ℤ),
      B.pointC (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) =
        a • B.pointC τ)
    [DecidableEq (ringClassFieldOf K f_s)] (σ : AbelianGal K (ringClassFieldOf K f_s))
    (hmem : σ ∈ (abelianGalProj (ringClassFieldOf_le hK (hf_eq ▸ dvd_mul_right f q))).ker)
    (hord : orderOf σ = q + 1) :
    ∑ i ∈ Finset.range (q + 1),
      mapPointToC W K (ringClassFieldOf K f_s) (ψ.comp (ringClassFieldOf K f_s).val.toRingHom)
        ((σ ^ (i + 1)) • B.point hK ψ H f_s hNfs hunit_s hnd_s 1) =
      a • B.pointC (heegnerTau hK ψ H f hNf 1) := by
  classical
  subst hf_eq
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  let O := intAddMulOrder K (f * q)
  have hcard_ker := natCard_ker_mapPic_of_inert hK f hqf hinert hunit
  let g : Pic O := (ringClassArtinEquiv O).symm σ.val
  have hσ_eq : σ = AbelianGal.mk (ringClassArtinEquiv O g) := by
    apply AbelianGal.ext; exact ((ringClassArtinEquiv O).apply_symm_apply σ.val).symm
  have hg_ker : (conductorOrderHom hK f q).mapPic g = 1 := by
    apply (ringClassArtinEquiv (intAddMulOrder K f)).injective
    rw [map_one, ← restrictNormalHom_ringClassArtinEquiv hK f q g]
    have h1 : (IntermediateField.inclusion
        (ringClassFieldOf_le hK (dvd_mul_right f q))).restrictNormalHom σ.val = 1 :=
      congrArg AbelianGal.val ((MonoidHom.mem_ker).mp hmem)
    dsimp only [g, O]
    rw [MulEquiv.apply_symm_apply]
    exact h1
  have hord_g : orderOf g = q + 1 := by
    have h1 : orderOf g = orderOf σ.val := (ringClassArtinEquiv O).symm.orderOf_eq σ.val
    have h2 : orderOf σ.val = orderOf σ := by
      have : σ.val = AbelianGal.mulEquiv K (ringClassFieldOf K (f * q)) σ := rfl
      rw [this, (AbelianGal.mulEquiv K (ringClassFieldOf K (f * q))).orderOf_eq]
    rw [h1, h2, hord]
  let g' : Pic O := if cmSign K hK ψ (f * q) then g else g⁻¹
  have hg'_ker : (conductorOrderHom hK f q).mapPic g' = 1 := by
    by_cases hs : cmSign K hK ψ (f * q)
    · simpa [g', hs] using hg_ker
    · simp [g', hs, hg_ker]
  have hord_g' : orderOf g' = q + 1 := by
    by_cases hs : cmSign K hK ψ (f * q)
    · simpa [g', hs] using hord_g
    · simpa [g', hs, orderOf_inv] using hord_g
  have hterm : ∀ i : ℕ,
      mapPointToC W K (ringClassFieldOf K (f * q))
        (ψ.comp (ringClassFieldOf K (f * q)).val.toRingHom)
        ((σ ^ (i + 1)) • B.point hK ψ H (f * q) hNfs hunit_s hnd_s 1) =
      B.pointC (heegnerTau hK ψ H (f * q) hNfs (g' ^ (i + 1))) := by
    intro i
    have hpow : σ ^ (i + 1) = AbelianGal.mk (ringClassArtinEquiv O (g ^ (i + 1))) := by
      apply AbelianGal.ext
      rw [hσ_eq]
      change (AbelianGal.mulEquiv K (ringClassFieldOf K (f * q))
        ((AbelianGal.mk (ringClassArtinEquiv O g)) ^ (i + 1))) = _
      rw [map_pow, map_pow]; rfl
    have hstar : RatExpr.star hK ψ (f * q) (g ^ (i + 1)) 1 = g' ^ (i + 1) := by
      by_cases hs : cmSign K hK ψ (f * q)
      · simp [RatExpr.star, g', hs]
      · simp [RatExpr.star, g', hs, inv_pow]
    rw [hpow, artin_smul_point' B hK ψ H (f * q) hNfs hunit_s hnd_s, hstar]
    exact mapPointToC_point B hK ψ H (f * q) hNfs hunit_s hnd_s _
      (heegnerTau_spec hK ψ H (f * q) hNfs _)
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have : Fintype (Pic (intAddMulOrder K (f * q))) := Fintype.ofFinite _
  rw [← B.sum_pointC_fibre hK ψ H f hqf hinert hNf hNfs hunit hnd a hHecke 1]
  have hinj : Set.InjOn (fun i : ℕ => g' ^ (i + 1)) (Finset.range (q + 1)) := by
    intro i hi j hj hij
    have hpow_eq : g' ^ i = g' ^ j := by
      have h := hij
      simp only [pow_succ] at h
      exact mul_right_cancel h
    have hi' : i < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hi
    have hj' : j < orderOf g' := by rw [hord_g']; exact Finset.mem_range.mp hj
    exact pow_injOn_Iio_orderOf hi' hj' hpow_eq
  have himg : (Finset.range (q + 1)).image (fun i : ℕ => g' ^ (i + 1)) =
      Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = 1 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c' hc'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_pow, hg'_ker, one_pow]
    · rw [card_fibre_mapPic, hcard_ker, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himg, Finset.sum_image hinj]

end Point

end TauTrack.HeegnerBridge
