/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.BaseOneCoord
public import TauTrack.HeegnerDenom.HeckeBezout
public import TauTrack.HeegnerDenom.HeckeOrbitGeneral
public import TauTrack.HeegnerDenom.RedFunctoriality
public import TauTrack.HeegnerDenom.FrobCongPair

/-!
# General Frobenius congruence `(S3_{a_ℓ})` in a Hecke chart

Proves the Eichler–Shimura Frobenius congruence with multiplier `k = a_ℓ`:
`a_ℓ • red(γ • y_s) = a_ℓ • Fr(red(proj γ • y_{s \ q}))`
for ANY `DenomBridge N W` at ANY prime level `N`, equipped with a `HeckeBezout ℓ` certificate
`u · d + v · ∏_{A ∈ primitiveReps ℓ} (d ∘ A) = m` (`m ∈ ℚˣ`, `ℓ ∤ N`) and a `HeckeBaseOne`
base datum over a class-number-one imaginary quadratic field `K` (`discr K ≠ -4, -3`), keeping
the bad-prime set `B₁` **FINITE**:

* `HeckeAwayWitness`: `IsGamma0Fn N (AwayInt M)` witnesses for `(d, A, C, u, v)`.
* `valuation_eq_one_or_forall_nbr_val`: ultrametric Hecke–Bézout unit dichotomy for
  `ValuativeRel.valuation`.
* `frob_cong_hecke_nonempty`: `(S3_{a_ℓ})` when `(s.erase q).Nonempty`.
* `frob_cong_hecke_singleton`: `(S3_{a_ℓ})` when `s = {q}` (`s.erase q = ∅`).
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField IsDedekindDomain
open IsLocalRing ValuativeRel WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerBridge.BaseOne
open scoped MatrixGroups Manifold NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.HeegnerDenom

/-! ## `HeckeAwayWitness` and `ValuativeRel` Bézout dichotomy -/

/-- Package of `IsGamma0Fn N (AwayInt M)` witnesses for the five functions `(d, A, C, u, v)`
appearing in a `DenomBridge` + `HeckeBezout ℓ` pair. -/
structure HeckeAwayWitness {N ℓ : ℕ} [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {D : DenomBridge N W} (hb : D.HeckeBezout ℓ) (M : ℤ) : Prop where
  hM : M ≠ 0
  hd : IsGamma0Fn N (AwayInt M) D.d
  hA : IsGamma0Fn N (AwayInt M) D.A
  hC : IsGamma0Fn N (AwayInt M) D.C
  hu : IsGamma0Fn N (AwayInt M) hb.u
  hv : IsGamma0Fn N (AwayInt M) hb.v

/-- Ultrametric Hecke–Bézout unit dichotomy stated directly for `ValuativeRel.valuation L`. -/
theorem valuation_eq_one_or_forall_nbr_val {L : Type*} [Field L] [ValuativeRel L]
    {ι : Type*} {s : Finset ι} {u v d m : L} {d_nbr : ι → L}
    (hbez : u * d + v * (∏ i ∈ s, d_nbr i) = m)
    (hu : valuation L u ≤ 1) (hv : valuation L v ≤ 1)
    (hd : valuation L d ≤ 1) (hnbr : ∀ i ∈ s, valuation L (d_nbr i) ≤ 1)
    (hm : valuation L m = 1) :
    valuation L d = 1 ∨ ∀ i ∈ s, valuation L (d_nbr i) = 1 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hd_ne, i₀, hi₀, hi₀_ne⟩ := h
  have hd_lt : valuation L d < 1 := lt_of_le_of_ne hd hd_ne
  have hi₀_lt : valuation L (d_nbr i₀) < 1 := lt_of_le_of_ne (hnbr i₀ hi₀) hi₀_ne
  have hprod_lt : valuation L (∏ i ∈ s, d_nbr i) < 1 := by
    rw [map_prod, ← Finset.mul_prod_erase s _ hi₀]
    have hrest : ∏ i ∈ s.erase i₀, valuation L (d_nbr i) ≤ 1 :=
      Finset.prod_le_one (fun i hi ↦ hnbr i (Finset.mem_of_mem_erase hi))
    calc valuation L (d_nbr i₀) * ∏ i ∈ s.erase i₀, valuation L (d_nbr i)
        ≤ valuation L (d_nbr i₀) * 1 := mul_le_mul_of_nonneg_left hrest zero_le
      _ = valuation L (d_nbr i₀) := mul_one _
      _ < 1 := hi₀_lt
  have h1 : valuation L (u * d) < 1 := by
    rw [map_mul]
    calc valuation L u * valuation L d ≤ 1 * valuation L d :=
          mul_le_mul_of_nonneg_right hu zero_le
      _ = valuation L d := one_mul _
      _ < 1 := hd_lt
  have h2 : valuation L (v * ∏ i ∈ s, d_nbr i) < 1 := by
    rw [map_mul]
    calc valuation L v * valuation L (∏ i ∈ s, d_nbr i)
        ≤ 1 * valuation L (∏ i ∈ s, d_nbr i) := mul_le_mul_of_nonneg_right hv zero_le
      _ = valuation L (∏ i ∈ s, d_nbr i) := one_mul _
      _ < 1 := hprod_lt
  have hlt : valuation L m < 1 := by
    rw [← hbez]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
  exact hlt.ne hm

/-! ## Helper lemmas for point transport and quotient reduction -/

section Helpers

private theorem mapPointToC_map_inclusion {W : WeierstrassCurve ℚ}
    {K : Type} [Field K] [NumberField K] (ψ : SeparableClosure K →+* ℂ)
    {m m_ext : ℕ} [NeZero m] [NeZero m_ext]
    [DecidableEq (ringClassFieldOf K m)] [DecidableEq (ringClassFieldOf K m_ext)]
    (hle : ringClassFieldOf K m ≤ ringClassFieldOf K m_ext)
    (P : ((W⁄K)⁄(ringClassFieldOf K m)).toAffine.Point) :
    mapPointToC W K (ringClassFieldOf K m_ext)
        (ψ.comp (ringClassFieldOf K m_ext).val.toRingHom)
        (Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle) P) =
      mapPointToC W K (ringClassFieldOf K m)
        (ψ.comp (ringClassFieldOf K m).val.toRingHom) P := by
  cases P with
  | zero => rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero]
  | some x y hxy =>
    rw [Affine.Point.map_some]
    obtain ⟨_, e1⟩ := mapPointToC_some W K (ringClassFieldOf K m_ext)
      (ψ.comp (ringClassFieldOf K m_ext).val.toRingHom)
      (((W⁄K).toAffine.baseChange_nonsingular (IntermediateField.inclusion hle).injective x y).mpr
        hxy)
    obtain ⟨_, e2⟩ := mapPointToC_some W K (ringClassFieldOf K m)
      (ψ.comp (ringClassFieldOf K m).val.toRingHom) hxy
    rw [e1, e2]
    rfl

private theorem smul_map_inclusion_eq {W : WeierstrassCurve ℚ}
    {K : Type} [Field K] [NumberField K]
    {m m_ext : ℕ} [NeZero m] [NeZero m_ext]
    [DecidableEq (ringClassFieldOf K m)] [DecidableEq (ringClassFieldOf K m_ext)]
    (hle : ringClassFieldOf K m ≤ ringClassFieldOf K m_ext)
    (γ : AbelianGal K (ringClassFieldOf K m_ext))
    (P : ((W⁄K)⁄(ringClassFieldOf K m)).toAffine.Point) :
    γ • Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle) P =
      Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle)
        (abelianGalProj hle γ • P) := by
  cases P with
  | zero => rw [← Affine.Point.zero_def, map_zero, smul_zero, smul_zero, map_zero]
  | some x y hxy =>
    simp only [AbelianGal.smul_def, Affine.Point.map_some, Affine.Point.some.injEq]
    have hcomm : ∀ a : ringClassFieldOf K m,
        γ.val (IntermediateField.inclusion hle a) =
          IntermediateField.inclusion hle ((abelianGalProj hle γ).val a) :=
      fun a ↦ (AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hle) γ.val a).symm
    exact ⟨hcomm x, hcomm y⟩

private theorem isHeegnerPoint_one_of_eq {N : ℕ} [Fact N.Prime] [NeZero N]
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁ = m₂)
    (hN₁ : ¬ N ∣ m₁) (hN₂ : ¬ N ∣ m₂) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H m₁ hN₁ 1 τ) :
    IsHeegnerPoint hK ψ H m₂ hN₂ 1 τ := by
  subst h; exact hτ

open scoped Classical in
private theorem ringClassRedAt_eq_frob_of_div_h {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (W : WeierstrassCurve ℚ) {p : ℕ} [Fact p.Prime] (place : KolyvaginPlace K W p)
    (hgood : HasGoodReductionAt W place.v) (f_s f : ℕ) [NeZero f_s] [NeZero f]
    (hsplit : ∀ g : AbsoluteGaloisGroup (place.w.adicCompletion K),
      absoluteGaloisGroupMap (localization place.w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    {P : ((W⁄K)⁄(ringClassFieldOf K f_s)).toAffine.Point}
    {A₁ C₁ d₁ : ringClassFieldOf K f_s} {hns₁ : _}
    (hP : P = .some (A₁ / d₁ ^ 2) (C₁ / d₁ ^ 3) hns₁)
    {Q : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point}
    {A₀ C₀ d₀ : ringClassFieldOf K f} {hns₀ : _}
    (hQ : Q = .some (A₀ / d₀ ^ 2) (C₀ / d₀ ^ 3) hns₀)
    (n : ℕ) (hn : Nat.card 𝓀[place.v.adicCompletion ℚ] = n) :
    let Kw := place.w.adicCompletion K
    let F := ringClassLocalField K place.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
    ∀ (hx₁ : valuation F (ringClassToLocal K place.w f_s A₁ /
          ringClassToLocal K place.w f_s d₁ ^ 2) ≤ 1)
      (hy₁ : valuation F (ringClassToLocal K place.w f_s C₁ /
          ringClassToLocal K place.w f_s d₁ ^ 3) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit A₀ /
          ringClassSplitToLocal K place.w f hsplit d₀ ^ 2) ≤ 1)
      (hy₀ : valuation Kw (ringClassSplitToLocal K place.w f hsplit C₀ /
          ringClassSplitToLocal K place.w f hsplit d₀ ^ 3) ≤ 1),
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s A₁ /
            ringClassToLocal K place.w f_s d₁ ^ 2,
          ((valuation F).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit A₀ /
            ringClassSplitToLocal K place.w f hsplit d₀ ^ 2,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ n →
      residue 𝒪[F] ⟨ringClassToLocal K place.w f_s C₁ /
            ringClassToLocal K place.w f_s d₁ ^ 3,
          ((valuation F).mem_valuationSubring_iff _).mpr hy₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] ⟨ringClassSplitToLocal K place.w f hsplit C₀ /
            ringClassSplitToLocal K place.w f hsplit d₀ ^ 3,
          ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀⟩) ^ n →
      ringClassRedAt W place hgood f_s P =
        ringClassFrobRedAt W place hgood f_s f hsplit Q := by
  intro Kw F hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
  let ιF := ringClassToLocal K place.w f_s
  let ιKw := ringClassSplitToLocal K place.w f hsplit
  have hmap_x₁ : ιF (A₁ / d₁ ^ 2) = ιF A₁ / ιF d₁ ^ 2 := by rw [map_div₀, map_pow]
  have hmap_y₁ : ιF (C₁ / d₁ ^ 3) = ιF C₁ / ιF d₁ ^ 3 := by rw [map_div₀, map_pow]
  have hmap_x₀ : ιKw (A₀ / d₀ ^ 2) = ιKw A₀ / ιKw d₀ ^ 2 := by rw [map_div₀, map_pow]
  have hmap_y₀ : ιKw (C₀ / d₀ ^ 3) = ιKw C₀ / ιKw d₀ ^ 3 := by rw [map_div₀, map_pow]
  have hx₁' : valuation F (ιF (A₁ / d₁ ^ 2)) ≤ 1 := hmap_x₁.symm ▸ hx₁
  have hy₁' : valuation F (ιF (C₁ / d₁ ^ 3)) ≤ 1 := hmap_y₁.symm ▸ hy₁
  have hx₀' : valuation Kw (ιKw (A₀ / d₀ ^ 2)) ≤ 1 := hmap_x₀.symm ▸ hx₀
  have hy₀' : valuation Kw (ιKw (C₀ / d₀ ^ 3)) ≤ 1 := hmap_y₀.symm ▸ hy₀
  refine ringClassRedAt_eq_ringClassFrobRedAt_of_coords W place hgood f_s f hsplit hP hQ n hn
    hx₁' hy₁' hx₀' hy₀' ?_ ?_
  · have h1 : (⟨ιF (A₁ / d₁ ^ 2), ((valuation F).mem_valuationSubring_iff _).mpr hx₁'⟩ : 𝒪[F]) =
        ⟨ιF A₁ / ιF d₁ ^ 2, ((valuation F).mem_valuationSubring_iff _).mpr hx₁⟩ := Subtype.ext hmap_x₁
    have h0 : (⟨ιKw (A₀ / d₀ ^ 2), ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀'⟩ : 𝒪[Kw]) =
        ⟨ιKw A₀ / ιKw d₀ ^ 2, ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩ := Subtype.ext hmap_x₀
    exact (congrArg (residue 𝒪[F]) h1).trans (hx_eq.trans
      (congrArg (fun z : 𝒪[Kw] ↦ algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] z) ^ n) h0.symm))
  · have h1 : (⟨ιF (C₁ / d₁ ^ 3), ((valuation F).mem_valuationSubring_iff _).mpr hy₁'⟩ : 𝒪[F]) =
        ⟨ιF C₁ / ιF d₁ ^ 3, ((valuation F).mem_valuationSubring_iff _).mpr hy₁⟩ := Subtype.ext hmap_y₁
    have h0 : (⟨ιKw (C₀ / d₀ ^ 3), ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀'⟩ : 𝒪[Kw]) =
        ⟨ιKw C₀ / ιKw d₀ ^ 3, ((valuation Kw).mem_valuationSubring_iff _).mpr hy₀⟩ := Subtype.ext hmap_y₀
    exact (congrArg (residue 𝒪[F]) h1).trans (hy_eq.trans
      (congrArg (fun z : 𝒪[Kw] ↦ algebraMap 𝓀[Kw] 𝓀[F] (residue 𝒪[Kw] z) ^ n) h0.symm))

end Helpers

/-! ## Curve-level Frobenius congruence `(S3_{a_ℓ})` in a Hecke chart -/

section CurveAssembly

variable {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {D : DenomBridge N W} {ε : ℤ} {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezout ℓ)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
  (ψ : SeparableClosure K →+* ℂ)

private theorem smul_pointChart1_incl {m m_ext : ℕ} [NeZero m] [NeZero m_ext]
    [DecidableEq (ringClassFieldOf K m)] [DecidableEq (ringClassFieldOf K m_ext)]
    (hle : ringClassFieldOf K m ≤ ringClassFieldOf K m_ext)
    (hNm : ¬ N ∣ m) (hunit : m ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK m hNm ≠ base.H.cls' hK m hNm)
    (c : Pic (intAddMulOrder K m)) (hd : D.dVal hK ψ base.H m hNm c ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K m_ext)) :
    let incl := IntermediateField.inclusion hle
    ∃ hns : ((W⁄K)⁄(ringClassFieldOf K m_ext)).toAffine.Nonsingular
        (γ.val (incl (D.AVal hK ψ base.H m hNm c)) /
          γ.val (incl (D.dVal hK ψ base.H m hNm c)) ^ 2)
        (γ.val (incl (D.CVal hK ψ base.H m hNm c)) /
          γ.val (incl (D.dVal hK ψ base.H m hNm c)) ^ 3),
      γ • Affine.Point.map (W' := (W⁄K).toAffine) incl
          (D.pointChart1 hK ψ base.H m hNm hunit hnd c hd) = .some _ _ hns := by
  intro incl
  have hns0 := Affine.equation_iff_nonsingular.mp
    (D.equation_div_heegner hK ψ base.H m hNm hunit hnd c hd)
  have hns_ext := ((W⁄K).toAffine.baseChange_nonsingular (f := incl) incl.injective _ _).mpr hns0
  have hns1 := ((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
    (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _).mpr hns_ext
  have heq : γ • Affine.Point.map (W' := (W⁄K).toAffine) incl
      (D.pointChart1 hK ψ base.H m hNm hunit hnd c hd) =
      .some (γ.val (incl (D.AVal hK ψ base.H m hNm c / D.dVal hK ψ base.H m hNm c ^ 2)))
        (γ.val (incl (D.CVal hK ψ base.H m hNm c / D.dVal hK ψ base.H m hNm c ^ 3))) hns1 := by
    rw [AbelianGal.smul_def, DenomBridge.pointChart1, Affine.Point.map_some]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ hns_ext) = _
    rw [Affine.Point.map_some]
    rfl
  simp only [map_div₀, map_pow] at heq hns1
  exact ⟨hns1, heq⟩

private theorem smul_pointChart1_self {m : ℕ} [NeZero m] [DecidableEq (ringClassFieldOf K m)]
    (hNm : ¬ N ∣ m) (hunit : m ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : base.H.cls hK m hNm ≠ base.H.cls' hK m hNm)
    (c : Pic (intAddMulOrder K m)) (hd : D.dVal hK ψ base.H m hNm c ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K m)) :
    ∃ hns : ((W⁄K)⁄(ringClassFieldOf K m)).toAffine.Nonsingular
        (γ.val (D.AVal hK ψ base.H m hNm c) / γ.val (D.dVal hK ψ base.H m hNm c) ^ 2)
        (γ.val (D.CVal hK ψ base.H m hNm c) / γ.val (D.dVal hK ψ base.H m hNm c) ^ 3),
      γ • D.pointChart1 hK ψ base.H m hNm hunit hnd c hd = .some _ _ hns := by
  have hns0 := Affine.equation_iff_nonsingular.mp
    (D.equation_div_heegner hK ψ base.H m hNm hunit hnd c hd)
  have hns1 := ((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
    (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _).mpr hns0
  have heq : γ • D.pointChart1 hK ψ base.H m hNm hunit hnd c hd =
      .some (γ.val (D.AVal hK ψ base.H m hNm c / D.dVal hK ψ base.H m hNm c ^ 2))
        (γ.val (D.CVal hK ψ base.H m hNm c / D.dVal hK ψ base.H m hNm c ^ 3)) hns1 := by
    rw [AbelianGal.smul_def, DenomBridge.pointChart1]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ hns0) = _
    rw [Affine.Point.map_some]
    rfl
  simp only [map_div₀, map_pow] at heq hns1
  exact ⟨hns1, heq⟩

/-- A single `T_ℓ`-neighbour `orbitMat ℓ i • τ₀` has conductor `m ∈ {f, f * ℓ}` and class
`c ∈ Pic(O_m)`. -/
private structure NbrHeegner {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ]
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hℓ : ℓ.Prime) (τ₀ : ℍ) (i : Fin (ℓ + 1)) where
  m : ℕ
  hm_ne : NeZero m
  hm_dvd : m ∣ f * ℓ
  hNm : ¬ N ∣ m
  hnd : H.cls hK m hNm ≠ H.cls' hK m hNm
  c : Pic (intAddMulOrder K m)
  hτ : IsHeegnerPoint hK ψ H m hNm c
    (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (orbitMat ℓ i) • τ₀)

open scoped Classical in
private theorem exists_nbrHeegner {f : ℕ} [NeZero f] (hℓf : ¬ ℓ ∣ f) (hNf : ¬ N ∣ f)
    (hlt : 4 * ((N : ℤ) * (ℓ : ℤ)) ^ 2 < (f : ℤ) ^ 2 * |NumberField.discr K|)
    (hnd_f : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    {τ₀ : ℍ} (hτ₀ : IsHeegnerPoint hK ψ base.H f hNf 1 τ₀)
    (i : Fin (ℓ + 1)) :
    Nonempty (NbrHeegner hK ψ base.H f hb.hℓ τ₀ i) := by
  have : Fact ℓ.Prime := ⟨hb.hℓ⟩
  have hℓN : ℓ ≠ N := fun h ↦ hb.hℓN (h ▸ dvd_refl N)
  have hNfℓ : ¬ N ∣ f * ℓ := fun hd ↦ by
    rcases (Fact.out : N.Prime).dvd_mul.mp hd with h1 | h2
    · exact hNf h1
    · exact hℓN ((Nat.prime_dvd_prime_iff_eq Fact.out hb.hℓ).mp h2).symm
  have hA0 : (orbitMat ℓ i).val 1 0 = 0 := by
    have hmem : orbitMat ℓ i ∈ primitiveReps (ℓ : ℤ) := by
      rw [primitiveReps_eq_image_orbitMat hb.hℓ]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (mem_primitiveReps.mp hmem).1.1
  rcases hecke_orbit_isHeegnerPoint_any_prime hK ψ base.H hℓN base.hmul base.hne f hℓf hNf
      base.hdiscr hlt 1 hτ₀ (orbitMat ℓ i) hA0 with ⟨c', hc'⟩ | ⟨c', _, hc'⟩
  · exact ⟨⟨f, inferInstance, dvd_mul_right f ℓ, hNf, hnd_f, c', hc'⟩⟩
  · exact ⟨⟨f * ℓ, inferInstance, dvd_refl _, hNfℓ,
      cls_ne_cls'_mul hK base.H f hNf hNfℓ hnd_f, c', hc'⟩⟩

open scoped Classical in
private theorem frob_cong_hecke_nonempty_chart1 {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hW : HeckeAwayWitness hb M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (hd_s : D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) 1 ≠ 0)
    (hd_f : D.dVal hK ψ base.H (kolyvaginConductor (s.erase q))
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (hd₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q))
        (kolyvagin_localGalois_le_erase hK s q)
        ((abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ).val
          (heegnerValue hK ψ base.H (kolyvaginConductor (s.erase q))
            ((hW.hd.baseChange ℚ).ratExpr Fact.out)
            (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1))) = 1) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
          (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            D.pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
              (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1 hd_f) := by
  set q_p := kolyvaginPrime K W p B₁ q
  set f := kolyvaginConductor (s.erase q)
  set f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hqM : ¬ ((q_p : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd_f := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne
  have hnd_s := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩
  have hNf := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = q_p :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hd hK base.hdiscr ψ base.H s q hq hnd_f hqM γ
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hA hK base.hdiscr ψ base.H s q hq hnd_f hqM γ
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_of_hnd hW.hM hW.hC hK base.hdiscr ψ base.H s q hq hnd_f hqM γ
  obtain ⟨_, _, hx₁, hx₀, hx_eq⟩ := frob_cong_div_pow q_p 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ := frob_cong_div_pow q_p 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨hns₁, hP⟩ := smul_pointChart1_self hK base ψ hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s γ
  obtain ⟨hns₀, hQ⟩ := smul_pointChart1_self hK base ψ hNf (Or.inr base.hdiscr) hnd_f 1 hd_f hγ_proj
  simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP hQ
  exact ringClassRedAt_eq_frob_of_div_h W q.1 (hgood q.1.v q.2) f_s f hsplit
    hP hQ q_p hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

open scoped Classical in
/-- Single-neighbour step in Case 2 of `frob_cong_hecke_nonempty`: for a Heegner pair
`(m, c₀) → (m * q_p, c₁)` inside `K[f_bot] ⊆ K[f_top]` (`f_top = f_bot * q_p`) with
`v(d₀) = 1`, constructs `P_i ∈ E(K[f_top])` satisfying both complex identification and
Frobenius congruence against `Q_nbr`. -/
private theorem frob_cong_hecke_nbr_step {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hW : HeckeAwayWitness hb M)
    (q : KolyvaginPlaceAway K W p B₁) (hgood : HasGoodReductionAt W q.1.v)
    (m f_bot f_top : ℕ) [NeZero m] [NeZero f_bot] [NeZero f_top]
    (hm_dvd : m ∣ f_bot) (htop_eq : f_top = f_bot * kolyvaginPrime K W p B₁ q)
    (hq_bot : ¬ kolyvaginPrime K W p B₁ q ∣ f_bot)
    (hNm : ¬ N ∣ m) (hNmq : ¬ N ∣ m * kolyvaginPrime K W p B₁ q)
    (hnd_m : base.H.cls hK m hNm ≠ base.H.cls' hK m hNm)
    (hqM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (c₀ : Pic (intAddMulOrder K m))
    (c₁ : Pic (intAddMulOrder K (m * kolyvaginPrime K W p B₁ q)))
    {τ₀ : ℍ} (hτ₀ : IsHeegnerPoint hK ψ base.H m hNm c₀ τ₀)
    {B : FixedDetMatrix (Fin 2) ℤ ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ)}
    (hB : B ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ))
    (hτ₁ : IsHeegnerPoint hK ψ base.H (m * kolyvaginPrime K W p B₁ q) hNmq c₁
      (toGLReal (natCast_int_ne_zero (kolyvaginPrime K W p B₁ q)) B • τ₀))
    (hsplit_bot : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (ringClassFieldOf K f_bot).fixingSubgroup)
    (γ_top : AbelianGal K (ringClassFieldOf K f_top))
    (hd₀_ne : D.dVal hK ψ base.H m hNm c₀ ≠ 0)
    (hd₀_u : valuation (q.1.w.adicCompletion K)
      (ringClassSplitToLocal K q.1.w f_bot hsplit_bot
        ((abelianGalProj (ringClassFieldOf_le hK (htop_eq ▸ dvd_mul_right f_bot
            (kolyvaginPrime K W p B₁ q))) γ_top).val
          (IntermediateField.inclusion (ringClassFieldOf_le hK hm_dvd)
            (heegnerValue hK ψ base.H m ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNm c₀)))) = 1) :
    let q_p := kolyvaginPrime K W p B₁ q
    let hle_bt : ringClassFieldOf K f_bot ≤ ringClassFieldOf K f_top :=
      ringClassFieldOf_le hK (htop_eq ▸ dvd_mul_right f_bot q_p)
    let Q_i : ((W⁄K)⁄(ringClassFieldOf K f_bot)).toAffine.Point :=
      Affine.Point.map (W' := (W⁄K).toAffine)
        (IntermediateField.inclusion (ringClassFieldOf_le hK hm_dvd))
        (D.pointChart1 hK ψ base.H m hNm (Or.inr base.hdiscr) hnd_m c₀ hd₀_ne)
    ∃ P_i : ((W⁄K)⁄(ringClassFieldOf K f_top)).toAffine.Point,
      mapPointToC W K (ringClassFieldOf K f_top)
        (ψ.comp (ringClassFieldOf K f_top).val.toRingHom) P_i =
        D.base.param (toGLReal (natCast_int_ne_zero q_p) B • τ₀) ∧
      ringClassRedAt W q.1 hgood f_top (γ_top • P_i) =
        ringClassFrobRedAt W q.1 hgood f_top f_bot hsplit_bot
          (abelianGalProj hle_bt γ_top • Q_i) := by
  dsimp only
  let q_p := kolyvaginPrime K W p B₁ q
  let hle_bt : ringClassFieldOf K f_bot ≤ ringClassFieldOf K f_top :=
    ringClassFieldOf_le hK (htop_eq ▸ dvd_mul_right f_bot q_p)
  let γ_bot := abelianGalProj hle_bt γ_top
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_top
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = q_p :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  have hnd_mq : base.H.cls hK (m * q_p) hNmq ≠ base.H.cls' hK (m * q_p) hNmq :=
    cls_ne_cls'_mul hK base.H m hNm hNmq hnd_m
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_at_pair_in_ext hW.hM hW.hd hK base.hdiscr
    ψ base.H q m f_bot f_top hm_dvd htop_eq hq_bot hNm hNmq hnd_m hqM c₀ c₁ hτ₀ hB hτ₁
    hsplit_bot γ_top
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_at_pair_in_ext hW.hM hW.hA hK base.hdiscr
    ψ base.H q m f_bot f_top hm_dvd htop_eq hq_bot hNm hNmq hnd_m hqM c₀ c₁ hτ₀ hB hτ₁
    hsplit_bot γ_top
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_at_pair_in_ext hW.hM hW.hC hK base.hdiscr
    ψ base.H q m f_bot f_top hm_dvd htop_eq hq_bot hNm hNmq hnd_m hqM c₀ c₁ hτ₀ hB hτ₁
    hsplit_bot γ_top
  obtain ⟨_, hd₁_ne_loc, hx₁, hx₀, hx_eq⟩ :=
    frob_cong_div_pow q_p 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ :=
    frob_cong_div_pow q_p 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  have hd₁_ne : D.dVal hK ψ base.H (m * q_p) hNmq c₁ ≠ 0 := fun h0 ↦ by
    apply hd₁_ne_loc
    have h0' : heegnerValue hK ψ base.H (m * q_p) ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNmq c₁ = 0 := h0
    change ringClassToLocal K q.1.w f_top
      (γ_top.val (IntermediateField.inclusion _
        (heegnerValue hK ψ base.H (m * q_p) ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNmq c₁))) = 0
    rw [h0', map_zero, map_zero, map_zero]
  have hle_mq_top : ringClassFieldOf K (m * q_p) ≤ ringClassFieldOf K f_top :=
    ringClassFieldOf_le hK (htop_eq ▸ Nat.mul_dvd_mul_right hm_dvd q_p)
  let P_i : ((W⁄K)⁄(ringClassFieldOf K f_top)).toAffine.Point :=
    Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_mq_top)
      (D.pointChart1 hK ψ base.H (m * q_p) hNmq (Or.inr base.hdiscr) hnd_mq c₁ hd₁_ne)
  refine ⟨P_i, ?_, ?_⟩
  · rw [mapPointToC_map_inclusion ψ hle_mq_top,
      D.mapPointToC_pointChart1 hK ψ base.H (m * q_p) hNmq (Or.inr base.hdiscr) hnd_mq c₁
        hd₁_ne hτ₁]
  · obtain ⟨hns₁, hP⟩ := smul_pointChart1_incl hK base ψ hle_mq_top hNmq
      (Or.inr base.hdiscr) hnd_mq c₁ hd₁_ne γ_top
    obtain ⟨hns₀, hQ⟩ := smul_pointChart1_incl hK base ψ (ringClassFieldOf_le hK hm_dvd) hNm
      (Or.inr base.hdiscr) hnd_m c₀ hd₀_ne γ_bot
    simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP hQ
    exact ringClassRedAt_eq_frob_of_div_h W q.1 hgood f_top f_bot hsplit_bot
      hP hQ q_p hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

open scoped Classical in
/-- Auxiliary sum of `frob_cong_hecke_nbr_step` over `i : Fin (ℓ + 1)` inside `K[f_s * ℓ]` for
arbitrary conductors `(f, f_s)`. -/
private theorem frob_cong_hecke_chart2_ext {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hW : HeckeAwayWitness hb M)
    (q : KolyvaginPlaceAway K W p B₁) (hgood : HasGoodReductionAt W q.1.v)
    (f f_s : ℕ) [NeZero f] [NeZero f_s]
    (hfs_eq : f_s = f * kolyvaginPrime K W p B₁ q)
    (hℓq : ℓ ≠ kolyvaginPrime K W p B₁ q)
    (hq_ndvd_fℓ : ¬ kolyvaginPrime K W p B₁ q ∣ f * ℓ)
    (hNf : ¬ N ∣ f) (hNfs : ¬ N ∣ f_s)
    (hnd_f : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    (hnd_s : base.H.cls hK f_s hNfs ≠ base.H.cls' hK f_s hNfs)
    (hqM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (hd_s : D.dVal hK ψ base.H f_s hNfs 1 ≠ 0)
    (hd_f : D.dVal hK ψ base.H f hNf 1 ≠ 0)
    (hsplit_ℓ : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈
        (ringClassFieldOf K (f * ℓ)).fixingSubgroup)
    (hle_s_sℓ : ringClassFieldOf K f_s ≤ ringClassFieldOf K (f_s * ℓ))
    (hle_f_fℓ : ringClassFieldOf K f ≤ ringClassFieldOf K (f * ℓ))
    (hle_fℓ_sℓ : ringClassFieldOf K (f * ℓ) ≤ ringClassFieldOf K (f_s * ℓ))
    (γ_ℓ : AbelianGal K (ringClassFieldOf K (f_s * ℓ)))
    {τ₀ : ℍ} (hτ₀ : IsHeegnerPoint hK ψ base.H f hNf 1 τ₀)
    (j : Fin (kolyvaginPrime K W p B₁ q + 1))
    (hτ₁ : IsHeegnerPoint hK ψ base.H f_s hNfs 1
      (toGLReal (natCast_int_ne_zero (kolyvaginPrime K W p B₁ q))
        (orbitMat (kolyvaginPrime K W p B₁ q) j) • τ₀))
    (nbr : (i' : Fin (ℓ + 1)) → NbrHeegner hK ψ base.H f hb.hℓ τ₀ i')
    (hnbr_u : ∀ i' : Fin (ℓ + 1),
      haveI := (nbr i').hm_ne
      valuation (q.1.w.adicCompletion K)
        (ringClassSplitToLocal K q.1.w (f * ℓ) hsplit_ℓ
          ((abelianGalProj hle_fℓ_sℓ γ_ℓ).val
            (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr i').hm_dvd)
              (heegnerValue hK ψ base.H (nbr i').m ((hW.hd.baseChange ℚ).ratExpr Fact.out)
                (nbr i').hNm (nbr i').c)))) = 1) :
    hb.a_ℓ • ringClassRedAt W q.1 hgood (f_s * ℓ)
        (γ_ℓ • Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_s_sℓ)
          (D.pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s)) =
      hb.a_ℓ • ringClassFrobRedAt W q.1 hgood (f_s * ℓ) (f * ℓ) hsplit_ℓ
        (abelianGalProj hle_fℓ_sℓ γ_ℓ •
          Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_f_fℓ)
            (D.pointChart1 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hd_f)) := by
  let q_p := kolyvaginPrime K W p B₁ q
  have hq_p : q_p.Prime := kolyvaginPrime_prime q
  have : Fact q_p.Prime := ⟨hq_p⟩
  have hℓ : ℓ.Prime := hb.hℓ
  have hfsℓ_eq : f_s * ℓ = (f * ℓ) * q_p := by rw [hfs_eq]; ring
  have hinert : (Ideal.span {(q_p : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]; exact q.1.w.isPrime
  let γ₀_ℓ := abelianGalProj hle_fℓ_sℓ γ_ℓ
  have _ : ∀ i', NeZero (nbr i').m := fun i' ↦ (nbr i').hm_ne
  let P_top : ((W⁄K)⁄(ringClassFieldOf K (f_s * ℓ))).toAffine.Point :=
    Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_s_sℓ)
      (D.pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s)
  let Q_bot : ((W⁄K)⁄(ringClassFieldOf K (f * ℓ))).toAffine.Point :=
    Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_f_fℓ)
      (D.pointChart1 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hd_f)
  have hd_nbr_ne : ∀ i' : Fin (ℓ + 1),
      D.dVal hK ψ base.H (nbr i').m (nbr i').hNm (nbr i').c ≠ 0 := fun i' h0 ↦ by
    have hu := hnbr_u i'
    have h0' : heegnerValue hK ψ base.H (nbr i').m ((hW.hd.baseChange ℚ).ratExpr Fact.out)
        (nbr i').hNm (nbr i').c = 0 := h0
    rw [h0', map_zero, map_zero, map_zero, map_zero] at hu
    exact zero_ne_one hu
  let Q_nbr : Fin (ℓ + 1) → ((W⁄K)⁄(ringClassFieldOf K (f * ℓ))).toAffine.Point := fun i' ↦
    Affine.Point.map (W' := (W⁄K).toAffine)
      (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr i').hm_dvd))
      (D.pointChart1 hK ψ base.H (nbr i').m (nbr i').hNm (Or.inr base.hdiscr) (nbr i').hnd
        (nbr i').c (hd_nbr_ne i'))
  let τ₁ := toGLReal (natCast_int_ne_zero q_p) (orbitMat q_p j) • τ₀
  have hpair : ∀ i : Fin (ℓ + 1),
      let i' := heckePermIdx hℓ j i
      ∃ P_i : ((W⁄K)⁄(ringClassFieldOf K (f_s * ℓ))).toAffine.Point,
        mapPointToC W K (ringClassFieldOf K (f_s * ℓ))
          (ψ.comp (ringClassFieldOf K (f_s * ℓ)).val.toRingHom) P_i =
          D.base.param (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (orbitMat ℓ i) • τ₁) ∧
        ringClassRedAt W q.1 hgood (f_s * ℓ) (γ_ℓ • P_i) =
          ringClassFrobRedAt W q.1 hgood (f_s * ℓ) (f * ℓ) hsplit_ℓ (γ₀_ℓ • Q_nbr i') := by
    intro i
    dsimp only
    let i' := heckePermIdx hℓ j i
    let j' := heckeStepIdx hq_p j i
    let m := (nbr i').m
    have hqm : ¬ q_p ∣ m := fun hd ↦ hq_ndvd_fℓ (hd.trans (nbr i').hm_dvd)
    have hNm_q : ¬ N ∣ m * q_p := fun hd ↦ by
      rcases (Fact.out : N.Prime).dvd_mul.mp hd with h1 | h2
      · exact (nbr i').hNm h1
      · exact base.H.not_isPrime_span hK
          (((Nat.prime_dvd_prime_iff_eq Fact.out hq_p).mp h2) ▸ hinert)
    have hB_mem : orbitMat q_p j' ∈ primitiveReps (q_p : ℤ) := by
      rw [primitiveReps_eq_image_orbitMat hq_p]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j')
    obtain ⟨c₁, _, hc₁⟩ := hecke_orbit_isHeegnerPoint hK ψ base.H m hqm hinert
      (nbr i').hNm hNm_q (Or.inr base.hdiscr) (nbr i').hnd (nbr i').c (nbr i').hτ
      (orbitMat q_p j') (mem_primitiveReps.mp hB_mem).1.1
    obtain ⟨P_i, hPC, hPfrob⟩ := frob_cong_hecke_nbr_step hb hK base ψ hW q hgood
      m (f * ℓ) (f_s * ℓ) (nbr i').hm_dvd hfsℓ_eq hq_ndvd_fℓ (nbr i').hNm hNm_q
      (nbr i').hnd hqM (nbr i').c c₁ (nbr i').hτ hB_mem hc₁ hsplit_ℓ γ_ℓ (hd_nbr_ne i') (hnbr_u i')
    exact ⟨P_i, hPC.trans (hecke_commute_Gamma0 hℓ hq_p hℓq D.base.param_smul j i τ₀).symm, hPfrob⟩
  choose P_nbr hP_C hP_frob using hpair
  have hsum_top : ∑ i : Fin (ℓ + 1), P_nbr i = hb.a_ℓ • P_top := by
    apply mapPointToC_injective W K (ringClassFieldOf K (f_s * ℓ))
      (ψ.comp (ringClassFieldOf K (f_s * ℓ)).val.toRingHom)
    rw [map_sum, map_zsmul, Finset.sum_congr rfl fun i _ ↦ hP_C i,
      mapPointToC_map_inclusion ψ hle_s_sℓ,
      D.mapPointToC_pointChart1 hK ψ base.H f_s hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s hτ₁,
      ← hb.hHecke τ₁, primitiveReps_eq_image_orbitMat hℓ,
      Finset.sum_image (fun a _ b _ h ↦ orbitMat_injective ℓ hℓ.one_lt h)]
  have hsum_bot : ∑ i : Fin (ℓ + 1), Q_nbr (heckePermIdx hℓ j i) = hb.a_ℓ • Q_bot := by
    have hreindex : ∑ i : Fin (ℓ + 1), Q_nbr (heckePermIdx hℓ j i) =
        ∑ i' : Fin (ℓ + 1), Q_nbr i' :=
      Fintype.sum_bijective (heckePermIdx hℓ j) (heckePermIdx_bijective hℓ hq_p hℓq j)
        (fun i ↦ Q_nbr (heckePermIdx hℓ j i)) Q_nbr fun _ ↦ rfl
    rw [hreindex]
    apply mapPointToC_injective W K (ringClassFieldOf K (f * ℓ))
      (ψ.comp (ringClassFieldOf K (f * ℓ)).val.toRingHom)
    rw [map_sum, map_zsmul, mapPointToC_map_inclusion ψ hle_f_fℓ,
      D.mapPointToC_pointChart1 hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hd_f hτ₀,
      ← hb.hHecke τ₀, primitiveReps_eq_image_orbitMat hℓ,
      Finset.sum_image (fun a _ b _ h ↦ orbitMat_injective ℓ hℓ.one_lt h)]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [mapPointToC_map_inclusion ψ (ringClassFieldOf_le hK (nbr i').hm_dvd),
      D.mapPointToC_pointChart1 hK ψ base.H (nbr i').m (nbr i').hNm (Or.inr base.hdiscr)
        (nbr i').hnd (nbr i').c (hd_nbr_ne i') (nbr i').hτ]
  have hsum_frob :
      ∑ i : Fin (ℓ + 1), ringClassRedAt W q.1 hgood (f_s * ℓ) (γ_ℓ • P_nbr i) =
      ∑ i : Fin (ℓ + 1), ringClassFrobRedAt W q.1 hgood (f_s * ℓ) (f * ℓ) hsplit_ℓ
        (γ₀_ℓ • Q_nbr (heckePermIdx hℓ j i)) :=
    Finset.sum_congr rfl fun i _ ↦ hP_frob i
  rw [← map_sum, ← map_sum, ← Finset.smul_sum, ← Finset.smul_sum, hsum_top, hsum_bot,
    smul_comm γ_ℓ hb.a_ℓ, smul_comm γ₀_ℓ hb.a_ℓ, map_zsmul, map_zsmul] at hsum_frob
  exact hsum_frob

open scoped Classical in
/-- Case 2 of `frob_cong_hecke_nonempty`: pull back `frob_cong_hecke_chart2_ext` from
`K[f_s * ℓ]` to `K[f_s]` via `eq_of_ringClassRedAt_ext_eq`. -/
private theorem frob_cong_hecke_nonempty_chart2 {p : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} {M : ℤ} (hW : HeckeAwayWitness hb M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (hfs_eq : kolyvaginConductor s = kolyvaginConductor (s.erase q) * kolyvaginPrime K W p B₁ q)
    (hℓq : ℓ ≠ kolyvaginPrime K W p B₁ q)
    (hq_ndvd_fℓ : ¬ kolyvaginPrime K W p B₁ q ∣ kolyvaginConductor (s.erase q) * ℓ)
    (hqM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (hd_s : D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) 1 ≠ 0)
    (hd_f : D.dVal hK ψ base.H (kolyvaginConductor (s.erase q))
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1 ≠ 0)
    (hsplit_ℓ : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈
        (ringClassFieldOf K (kolyvaginConductor (s.erase q) * ℓ)).fixingSubgroup)
    (hle_fℓ_sℓ : ringClassFieldOf K (kolyvaginConductor (s.erase q) * ℓ) ≤
      ringClassFieldOf K (kolyvaginConductor s * ℓ))
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s)))
    (γ_ℓ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s * ℓ)))
    (hγ_ℓ : abelianGalProj (ringClassFieldOf_le hK (dvd_mul_right (kolyvaginConductor s) ℓ)) γ_ℓ = γ)
    {τ₀ : ℍ} (hτ₀ : IsHeegnerPoint hK ψ base.H (kolyvaginConductor (s.erase q))
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1 τ₀)
    (j : Fin (kolyvaginPrime K W p B₁ q + 1))
    (hτ₁ : IsHeegnerPoint hK ψ base.H (kolyvaginConductor s)
      (not_dvd_kolyvaginConductor hK base.H s) 1
      (toGLReal (natCast_int_ne_zero (kolyvaginPrime K W p B₁ q))
        (orbitMat (kolyvaginPrime K W p B₁ q) j) • τ₀))
    (nbr : (i' : Fin (ℓ + 1)) →
      NbrHeegner hK ψ base.H (kolyvaginConductor (s.erase q)) hb.hℓ τ₀ i')
    (hnbr_u : ∀ i' : Fin (ℓ + 1),
      haveI := (nbr i').hm_ne
      valuation (q.1.w.adicCompletion K)
        (ringClassSplitToLocal K q.1.w (kolyvaginConductor (s.erase q) * ℓ) hsplit_ℓ
          ((abelianGalProj hle_fℓ_sℓ γ_ℓ).val
            (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr i').hm_dvd)
              (heegnerValue hK ψ base.H (nbr i').m ((hW.hd.baseChange ℚ).ratExpr Fact.out)
                (nbr i').hNm (nbr i').c)))) = 1) :
    hb.a_ℓ • ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
          (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) =
      hb.a_ℓ • ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            D.pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
              (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1 hd_f) := by
  have hle_fs : ringClassFieldOf K (kolyvaginConductor (s.erase q)) ≤
      ringClassFieldOf K (kolyvaginConductor s) :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  have hle_s_sℓ : ringClassFieldOf K (kolyvaginConductor s) ≤
      ringClassFieldOf K (kolyvaginConductor s * ℓ) :=
    ringClassFieldOf_le hK (dvd_mul_right (kolyvaginConductor s) ℓ)
  have hle_f_fℓ : ringClassFieldOf K (kolyvaginConductor (s.erase q)) ≤
      ringClassFieldOf K (kolyvaginConductor (s.erase q) * ℓ) :=
    ringClassFieldOf_le hK (dvd_mul_right (kolyvaginConductor (s.erase q)) ℓ)
  have hγ₀_eq : abelianGalProj hle_f_fℓ (abelianGalProj hle_fℓ_sℓ γ_ℓ) = abelianGalProj hle_fs γ := by
    rw [abelianGalProj_comp, ← hγ_ℓ, abelianGalProj_comp]
  refine eq_of_ringClassRedAt_ext_eq W q.1 (hgood q.1.v q.2) hle_s_sℓ hle_f_fℓ
    (kolyvagin_localGalois_le_erase hK s q) hsplit_ℓ hb.a_ℓ _ _ ?_
  have hP_smul : Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_s_sℓ)
      (γ • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
        (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
        (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) =
      γ_ℓ • Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_s_sℓ)
        (D.pointChart1 hK ψ base.H (kolyvaginConductor s)
          (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) := by
    rw [← hγ_ℓ, ← smul_map_inclusion_eq hle_s_sℓ γ_ℓ]
  have hQ_smul : Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_f_fℓ)
      (abelianGalProj hle_fs γ • D.pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q))
        (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
        (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1 hd_f) =
      abelianGalProj hle_fℓ_sℓ γ_ℓ •
        Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle_f_fℓ)
          (D.pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q))
            (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
            (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1 hd_f) := by
    rw [← hγ₀_eq, ← smul_map_inclusion_eq hle_f_fℓ (abelianGalProj hle_fℓ_sℓ γ_ℓ)]
  rw [hP_smul, hQ_smul]
  exact frob_cong_hecke_chart2_ext hb hK base ψ hW q (hgood q.1.v q.2)
    (kolyvaginConductor (s.erase q)) (kolyvaginConductor s) hfs_eq hℓq hq_ndvd_fℓ
    (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (not_dvd_kolyvaginConductor hK base.H s)
    (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne)
    (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) hqM hd_s hd_f
    hsplit_ℓ hle_s_sℓ hle_f_fℓ hle_fℓ_sℓ γ_ℓ hτ₀ j hτ₁ nbr hnbr_u

open scoped Classical in
/-- **Curve-level `(S3_{a_ℓ})` when `(s.erase q).Nonempty`** in a Hecke chart `hb : D.HeckeBezout ℓ`,
keeping `B₁` finite. -/
theorem frob_cong_hecke_nonempty {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : HeckeAwayWitness hb M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_small_ℓ : baseOneSmallPrimes (N * ℓ) K ⊆ B₁)
    (hB₁_ℓ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ ℓ)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ hb.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (hb.m.den : ℤ)))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (hd_s : D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) 1 ≠ 0)
    (hd_f : D.dVal hK ψ base.H (kolyvaginConductor (s.erase q))
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    hb.a_ℓ • ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
          (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) =
      hb.a_ℓ • ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            D.pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
              (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1 hd_f) := by
  let q_p := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hq_p : q_p.Prime := kolyvaginPrime_prime q
  have : Fact q_p.Prime := ⟨hq_p⟩
  have : NeZero q_p := ⟨hq_p.ne_zero⟩
  have hℓ : ℓ.Prime := hb.hℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓq : ℓ ≠ q_p := (hB₁_ℓ q.1.v q.2).symm
  have hq_ndvd_f : ¬ q_p ∣ f :=
    not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
  have hℓ_ndvd_f : ¬ ℓ ∣ f := by
    intro hdvd
    have hmem : ∃ r ∈ s.erase q, ℓ ∣ kolyvaginPrime K W p B₁ r := by
      have : ∀ t : Finset (KolyvaginPlaceAway K W p B₁),
          ℓ ∣ t.prod (kolyvaginPrime K W p B₁) → ∃ r ∈ t, ℓ ∣ kolyvaginPrime K W p B₁ r := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro h; exact absurd (Nat.dvd_one.mp h) hℓ.ne_one
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          intro h
          rcases hℓ.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a t, h1⟩
          · obtain ⟨r, hr, hlr⟩ := ih h2
            exact ⟨r, Finset.mem_insert_of_mem hr, hlr⟩
      exact this (s.erase q) hdvd
    obtain ⟨r, _, hlr⟩ := hmem
    exact hB₁_ℓ r.1.v r.2 ((Nat.prime_dvd_prime_iff_eq hℓ (kolyvaginPrime_prime r)).mp hlr).symm
  have hq_ndvd_fℓ : ¬ q_p ∣ f * ℓ := fun hd ↦ by
    rcases hq_p.dvd_mul.mp hd with h1 | h2
    · exact hq_ndvd_f h1
    · exact hℓq ((Nat.prime_dvd_prime_iff_eq hq_p hℓ).mp h2).symm
  have hfs_eq : f_s = f * q_p := by
    have hmul := Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hq
    exact hmul.symm.trans (mul_comm _ _)
  have hfsℓ_eq : f_s * ℓ = (f * ℓ) * q_p := by rw [hfs_eq]; ring
  have hinert : (Ideal.span {(q_p : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]; exact q.1.w.isPrime
  have hNf : ¬ N ∣ f := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  have hNfs : ¬ N ∣ f_s := not_dvd_kolyvaginConductor hK base.H s
  have hnd_f : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf :=
    cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne
  have hnd_s : base.H.cls hK f_s hNfs ≠ base.H.cls' hK f_s hNfs :=
    cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩
  have hlt_f : 4 * ((N : ℤ) * (ℓ : ℤ)) ^ 2 < (f : ℤ) ^ 2 * |NumberField.discr K| := by
    simpa [Nat.cast_mul] using lt_conductor_sq_mul_abs_discr_of_nonempty hB₁_small_ℓ hne
  have hqM : ¬ ((q_p : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hle_fs : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  have hle_s_sℓ : ringClassFieldOf K f_s ≤ ringClassFieldOf K (f_s * ℓ) :=
    ringClassFieldOf_le hK (dvd_mul_right f_s ℓ)
  have hle_f_fℓ : ringClassFieldOf K f ≤ ringClassFieldOf K (f * ℓ) :=
    ringClassFieldOf_le hK (dvd_mul_right f ℓ)
  have hle_fℓ_sℓ : ringClassFieldOf K (f * ℓ) ≤ ringClassFieldOf K (f_s * ℓ) :=
    ringClassFieldOf_le hK (hfsℓ_eq ▸ dvd_mul_right (f * ℓ) q_p)
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  have hsplit_ℓ : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (ringClassFieldOf K (f * ℓ)).fixingSubgroup :=
    localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert hK (f * ℓ) hq_ndvd_fℓ
      (kolyvaginPlace_asIdeal_eq hK q) (localization q.1.w)
  let Kw := q.1.w.adicCompletion K
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] q_p := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h; exact h
  obtain ⟨γ_ℓ, hγ_ℓ⟩ := abelianGalProj_surjective hle_s_sℓ γ
  let γ₀ := abelianGalProj hle_fs γ
  let γ₀_ℓ := abelianGalProj hle_fℓ_sℓ γ_ℓ
  have hγ₀_eq : abelianGalProj hle_f_fℓ γ₀_ℓ = γ₀ := by
    rw [show γ₀_ℓ = abelianGalProj hle_fℓ_sℓ γ_ℓ from rfl, abelianGalProj_comp,
      show γ₀ = abelianGalProj hle_fs γ from rfl, ← hγ_ℓ, abelianGalProj_comp]
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  let ιKw_ℓ := ringClassSplitToLocal K q.1.w (f * ℓ) hsplit_ℓ
  let τ₀ := heegnerTau hK ψ base.H f hNf 1
  have hτ₀ := heegnerTau_spec hK ψ base.H f hNf 1
  obtain ⟨B₀, hB₀_mem, hB₀_pt⟩ := exists_primitiveRep_isHeegnerPoint_one hK ψ base.H f hq_ndvd_f
    hinert hNf (hfs_eq ▸ hNfs) (Or.inr base.hdiscr) hnd_f
  have hB₀_img : B₀ ∈ Finset.univ.image (orbitMat q_p) := by
    rwa [← primitiveReps_eq_image_orbitMat hq_p]
  obtain ⟨j, -, hj_eq⟩ := Finset.mem_image.mp hB₀_img
  let τ₁ := toGLReal (natCast_int_ne_zero q_p) (orbitMat q_p j) • τ₀
  have hτ₁ : IsHeegnerPoint hK ψ base.H f_s hNfs 1 τ₁ :=
    isHeegnerPoint_one_of_eq hK ψ base.H hfs_eq.symm (hfs_eq ▸ hNfs) hNfs
      (by simpa [τ₁, hj_eq] using hB₀_pt)
  have hnbr_ex : ∀ i' : Fin (ℓ + 1), Nonempty (NbrHeegner hK ψ base.H f hℓ τ₀ i') :=
    fun i' ↦ exists_nbrHeegner hb hK base ψ hℓ_ndvd_f hNf hlt_f hnd_f hτ₀ i'
  let nbr : (i' : Fin (ℓ + 1)) → NbrHeegner hK ψ base.H f hℓ τ₀ i' :=
    fun i' ↦ Classical.choice (hnbr_ex i')
  have _ : ∀ i', NeZero (nbr i').m := fun i' ↦ (nbr i').hm_ne
  let d₀_fℓ : ringClassFieldOf K (f * ℓ) :=
    IntermediateField.inclusion hle_f_fℓ
      (heegnerValue hK ψ base.H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNf 1)
  let u₀_fℓ : ringClassFieldOf K (f * ℓ) :=
    IntermediateField.inclusion hle_f_fℓ
      (heegnerValue hK ψ base.H f ((hW.hu.baseChange ℚ).ratExpr Fact.out) hNf 1)
  let v₀_fℓ : ringClassFieldOf K (f * ℓ) :=
    IntermediateField.inclusion hle_f_fℓ
      (heegnerValue hK ψ base.H f ((hW.hv.baseChange ℚ).ratExpr Fact.out) hNf 1)
  let d_nbr_fℓ : Fin (ℓ + 1) → ringClassFieldOf K (f * ℓ) := fun i' ↦
    IntermediateField.inclusion (ringClassFieldOf_le hK (nbr i').hm_dvd)
      (heegnerValue hK ψ base.H (nbr i').m ((hW.hd.baseChange ℚ).ratExpr Fact.out) (nbr i').hNm
        (nbr i').c)
  have hbez_fℓ : u₀_fℓ * d₀_fℓ + v₀_fℓ * (∏ i' : Fin (ℓ + 1), d_nbr_fℓ i') =
      (hb.m : ringClassFieldOf K (f * ℓ)) := by
    apply RatExpr.psiRCF_injective ψ (f * ℓ)
    simp only [map_add, map_mul, map_prod, map_ratCast]
    have hpsi_inc : ∀ {m : ℕ} [NeZero m] (hle : ringClassFieldOf K m ≤ ringClassFieldOf K (f * ℓ))
        (a : ringClassFieldOf K m),
        RatExpr.psiRCF ψ (f * ℓ) (IntermediateField.inclusion hle a) = RatExpr.psiRCF ψ m a :=
      fun _ _ ↦ rfl
    have hu_psi : RatExpr.psiRCF ψ (f * ℓ) u₀_fℓ = hb.u τ₀ :=
      (hpsi_inc _ _).trans (psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd_f 1 hτ₀)
    have hv_psi : RatExpr.psiRCF ψ (f * ℓ) v₀_fℓ = hb.v τ₀ :=
      (hpsi_inc _ _).trans (psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd_f 1 hτ₀)
    have hd_psi : RatExpr.psiRCF ψ (f * ℓ) d₀_fℓ = D.d τ₀ :=
      (hpsi_inc _ _).trans (psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd_f 1 hτ₀)
    have hdnbr_psi : ∀ i' : Fin (ℓ + 1),
        RatExpr.psiRCF ψ (f * ℓ) (d_nbr_fℓ i') =
          D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (orbitMat ℓ i') • τ₀) := fun i' ↦
      (hpsi_inc _ _).trans
        (psi_heegnerValue hK ψ base.H (nbr i').m _ (nbr i').hNm (Or.inr base.hdiscr) (nbr i').hnd
          (nbr i').c (nbr i').hτ)
    rw [hu_psi, hv_psi, hd_psi, Finset.prod_congr rfl fun i' _ ↦ hdnbr_psi i']
    have hprod_eq : ∏ i' : Fin (ℓ + 1),
        D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (orbitMat ℓ i') • τ₀) =
        ∏ A ∈ primitiveReps (ℓ : ℤ),
          D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ₀) := by
      rw [primitiveReps_eq_image_orbitMat hℓ,
        Finset.prod_image (fun a _ b _ h ↦ orbitMat_injective ℓ hℓ.one_lt h)]
    rw [hprod_eq]
    exact hb.bezout τ₀
  have hu_le : valuation Kw (ιKw_ℓ (γ₀_ℓ.val u₀_fℓ)) ≤ 1 :=
    valuation_heegnerValue_le_one hW.hM hW.hu hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hqM
      ((ιKw_ℓ.toRingHom.comp γ₀_ℓ.val.toRingHom).comp (IntermediateField.inclusion hle_f_fℓ).toRingHom)
  have hv_le : valuation Kw (ιKw_ℓ (γ₀_ℓ.val v₀_fℓ)) ≤ 1 :=
    valuation_heegnerValue_le_one hW.hM hW.hv hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hqM
      ((ιKw_ℓ.toRingHom.comp γ₀_ℓ.val.toRingHom).comp (IntermediateField.inclusion hle_f_fℓ).toRingHom)
  have hd_le : valuation Kw (ιKw_ℓ (γ₀_ℓ.val d₀_fℓ)) ≤ 1 :=
    valuation_heegnerValue_le_one hW.hM hW.hd hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hqM
      ((ιKw_ℓ.toRingHom.comp γ₀_ℓ.val.toRingHom).comp (IntermediateField.inclusion hle_f_fℓ).toRingHom)
  have hdnbr_le : ∀ i' ∈ (Finset.univ : Finset (Fin (ℓ + 1))),
      valuation Kw (ιKw_ℓ (γ₀_ℓ.val (d_nbr_fℓ i'))) ≤ 1 := fun i' _ ↦
    valuation_heegnerValue_le_one hW.hM hW.hd hK ψ base.H (nbr i').m (nbr i').hNm
      (Or.inr base.hdiscr) (nbr i').hnd (nbr i').c hqM
      ((ιKw_ℓ.toRingHom.comp γ₀_ℓ.val.toRingHom).comp
        (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr i').hm_dvd)).toRingHom)
  have hm_unit : valuation Kw (hb.m : Kw) = 1 :=
    valuation_ratCast_eq_one_of_not_dvd (hB₁_m q.1.v q.2).1 (hB₁_m q.1.v q.2).2
  have hbez_Kw :
      ιKw_ℓ (γ₀_ℓ.val u₀_fℓ) * ιKw_ℓ (γ₀_ℓ.val d₀_fℓ) +
        ιKw_ℓ (γ₀_ℓ.val v₀_fℓ) * (∏ i' : Fin (ℓ + 1), ιKw_ℓ (γ₀_ℓ.val (d_nbr_fℓ i'))) =
      (hb.m : Kw) := by
    have h := congrArg (ιKw_ℓ.toRingHom.comp γ₀_ℓ.val.toRingHom) hbez_fℓ
    simpa [map_add, map_mul, map_prod, map_ratCast] using h
  rcases valuation_eq_one_or_forall_nbr_val hbez_Kw hu_le hv_le hd_le hdnbr_le hm_unit with
      hd₀_u_fℓ | hnbr_u
  · -- **Case 1**: `v(d(τ₀)) = 1`: Chart 1 directly on `(f_s, f)`, then multiply by `hb.a_ℓ`.
    congr 1
    have hd₀_eq : ιKw_ℓ (γ₀_ℓ.val d₀_fℓ) =
        ιKw (γ₀.val (heegnerValue hK ψ base.H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNf 1)) := by
      change ιKw_ℓ (γ₀_ℓ.val (IntermediateField.inclusion hle_f_fℓ _)) = _
      rw [← AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hle_f_fℓ) γ₀_ℓ.val]
      change ιKw_ℓ (IntermediateField.inclusion hle_f_fℓ ((abelianGalProj hle_f_fℓ γ₀_ℓ).val _)) = _
      rw [hγ₀_eq, ringClassSplitToLocal_inclusion]
    have hd₀_u : valuation Kw
        (ιKw (γ₀.val (heegnerValue hK ψ base.H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNf 1))) = 1 :=
      hd₀_eq ▸ hd₀_u_fℓ
    exact frob_cong_hecke_nonempty_chart1 hb hK base ψ hW hB₁_small hB₁_M hgood s q hq hne
      hd_s hd_f γ hd₀_u
  · -- **Case 2**: every `T_ℓ`-neighbour `d(orbitMat ℓ i' • τ₀)` is a local unit in `Kw`.
    exact frob_cong_hecke_nonempty_chart2 hb hK base ψ hW hB₁_small hgood s q hq hne hfs_eq hℓq
      hq_ndvd_fℓ hqM hd_s hd_f hsplit_ℓ hle_fℓ_sℓ γ γ_ℓ hγ_ℓ
      hτ₀ j hτ₁ nbr fun i' ↦ hnbr_u i' (Finset.mem_univ i')

private theorem yK_eq_chart1_some_hecke (base : HeckeBaseOne D fr K hK) :
    ∃ hnsK : (W⁄K).toAffine.Nonsingular (base.A₀ / base.d₀ ^ 2) (base.C₀ / base.d₀ ^ 3),
      base.yK = .some (base.A₀ / base.d₀ ^ 2) (base.C₀ / base.d₀ ^ 3) hnsK := by
  have hd₁_C_ne : D.d base.τ₁ ≠ 0 := by
    rw [← base.hd₀]; exact (map_ne_zero base.ιK).mpr base.hd₀_ne
  have hnsK : (W⁄K).toAffine.Nonsingular (base.A₀ / base.d₀ ^ 2) (base.C₀ / base.d₀ ^ 3) := by
    have hnsC := D.nonsingular_div hd₁_C_ne
    rw [← base.hA₀, ← base.hC₀, ← base.hd₀] at hnsC
    have h1 : (W⁄ℂ).toAffine.Nonsingular (base.ιK (base.A₀ / base.d₀ ^ 2))
        (base.ιK (base.C₀ / base.d₀ ^ 3)) := by
      simpa only [map_div₀, map_pow] using hnsC
    rw [← map_baseChange_K W K base.ιK] at h1
    exact (Affine.map_nonsingular (W⁄K).toAffine base.ιK.injective _ _).mp h1
  refine ⟨hnsK, ?_⟩
  apply mapPointKToC_injective W K base.ιK
  obtain ⟨_, e1⟩ := mapPointKToC_some W K base.ιK hnsK
  obtain ⟨_, e2⟩ := D.param_eq_some base.τ₁ hd₁_C_ne
  rw [base.hyK_C, e1, e2, Affine.Point.some.injEq]
  simp only [map_div₀, map_pow, base.hA₀, base.hC₀, base.hd₀, and_self]

open scoped Classical in
/-- **Curve-level `(S3_{a_ℓ})` when `s = {q}` (`s.erase q = ∅`)** for `HeckeBaseOne`:
away from primes dividing `(Tr base.d₀).den`, `(N base.d₀).num`, and `(N base.d₀).den`, `base.d₀`
is a local unit in `K_w`, so Chart 1 holds directly (even before multiplying by `hb.a_ℓ`). -/
theorem frob_cong_hecke_singleton (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : HeckeAwayWitness hb M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_d₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.trace ℚ K base.d₀).den : ℤ)) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (Algebra.norm ℚ base.d₀).num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.norm ℚ base.d₀).den : ℤ)))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hempty : ¬ (s.erase q).Nonempty)
    (hd_s : D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    hb.a_ℓ • ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
          (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) =
      hb.a_ℓ • ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
              base.yK) := by
  congr 1
  set q_p := kolyvaginPrime K W p B₁ q
  set f := kolyvaginConductor (s.erase q)
  set f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] q_p := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h; exact h
  have hqM : ¬ ((q_p : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd_s := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩
  have hNfs := not_dvd_kolyvaginConductor hK base.H s
  let hγ_proj := abelianGalProj hle γ
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = q_p :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  obtain ⟨hd₁, hd₀, hd_eq⟩ := heegnerValue_frob_cong_hecke_base_one hK base ψ hψ hW.hM hW.hd base.hd₀ hB₁_small s q hq hempty hqM γ
  obtain ⟨hA₁, hA₀, hA_eq⟩ := heegnerValue_frob_cong_hecke_base_one hK base ψ hψ hW.hM hW.hA base.hA₀ hB₁_small s q hq hempty hqM γ
  obtain ⟨hC₁, hC₀, hC_eq⟩ := heegnerValue_frob_cong_hecke_base_one hK base ψ hψ hW.hM hW.hC base.hC₀ hB₁_small s q hq hempty hqM γ
  have hd₀_u : valuation Kw
      (ringClassSplitToLocal K q.1.w f hsplit (algebraMap K (ringClassFieldOf K f) base.d₀)) = 1 := by
    have hcomm := (ringClassSplitToLocal K q.1.w f hsplit).commutes base.d₀
    rw [hcomm]
    exact valuation_eq_one_of_not_dvd_trace_norm hK (algebraMap K Kw)
      (hcomm ▸ hd₀) (hB₁_d₀ q.1.v q.2).1 (hB₁_d₀ q.1.v q.2).2.1 (hB₁_d₀ q.1.v q.2).2.2
  obtain ⟨_, _, hx₁, hx₀, hx_eq⟩ := frob_cong_div_pow q_p 2 hA₁ hA₀ hA_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨_, _, hy₁, hy₀, hy_eq⟩ := frob_cong_div_pow q_p 3 hC₁ hC₀ hC_eq hd₁ hd₀ hd_eq hd₀_u
  obtain ⟨hnsK, hyK_eq⟩ := yK_eq_chart1_some_hecke hK base
  have hQ_ns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
      (algebraMap K (ringClassFieldOf K f) (base.A₀ / base.d₀ ^ 2))
      (algebraMap K (ringClassFieldOf K f) (base.C₀ / base.d₀ ^ 3)) :=
    (Affine.map_nonsingular (W⁄K).toAffine (algebraMap K (ringClassFieldOf K f)).injective
      _ _).mpr hnsK
  have hQ : hγ_proj • mapPointKToBaseChange W K (ringClassFieldOf K f) base.yK =
      .some (algebraMap K (ringClassFieldOf K f) (base.A₀ / base.d₀ ^ 2))
        (algebraMap K (ringClassFieldOf K f) (base.C₀ / base.d₀ ^ 3)) hQ_ns := by
    rw [AbelianGal.smul_def, mapPointKToBaseChange, hyK_eq, Affine.Point.mapAlong_some]
    change Affine.Point.map (W' := (W⁄K).toAffine) hγ_proj.val.toAlgHom (.some _ _ hQ_ns) = _
    rw [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hγ_proj.val.commutes _, hγ_proj.val.commutes _⟩
  obtain ⟨hns₁, hP⟩ := smul_pointChart1_self hK base ψ hNfs (Or.inr base.hdiscr) hnd_s 1 hd_s γ
  simp only [DenomBridge.AVal, DenomBridge.CVal, DenomBridge.dVal] at hP
  simp only [map_div₀, map_pow] at hQ
  exact ringClassRedAt_eq_frob_of_div_h W q.1 (hgood q.1.v q.2) f_s f hsplit
    hP hQ q_p hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

end CurveAssembly

end TauTrack.HeegnerDenom
