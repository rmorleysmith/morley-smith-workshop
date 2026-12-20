/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import TauTrack.KolyvaginDeep.Interface
public import TauTrack.KolyvaginDeep.Induction
public import TauTrack.KolyvaginDeep.FiniteSingularDeep
public import TauTrack.KolyvaginDeep.ChebotarevDeep
public import TauTrack.KolyvaginDeep.SelmerConjPow
import all Mathlib.Algebra.Algebra.Subalgebra.Basic
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Field.Subfield.Basic
import all Mathlib.Algebra.Group.Equiv.Defs
import all Mathlib.Algebra.Group.Units.Defs
import all Mathlib.Algebra.Module.Torsion.Basic
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Finset.Image
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Data.Set.Defs
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IntermediateField.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.FieldTheory.Normal.Defs
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import all Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import all Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import all Mathlib.SetTheory.Cardinal.Finite
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Algebra.MonoidAlgebra.KolyvaginDerivative
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Local
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.CategoryTheory.Exact.Resolution.Basic
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.Geometry.Hodge.Conjugation
import all TauCeti.Geometry.Hodge.Substructure
import all TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.LocalField.InertiaDegree
import all TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauCeti.Topology.PathComponent
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.DerivativeInvariance
import all TauTrack.Kolyvagin.DescentConj
import all TauTrack.Kolyvagin.FiniteSingular
import all TauTrack.Kolyvagin.HeegnerSigns
import all TauTrack.Kolyvagin.HeegnerSingular
import all TauTrack.Kolyvagin.HeegnerSystem
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.KolyvaginSystem
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RhoBar
import all TauTrack.Kolyvagin.RingClassDihedral
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.Kolyvagin.UnramifiedEvaluation
import all TauTrack.KolyvaginDeep.FiniteSingularDeep
import all TauTrack.KolyvaginDeep.Induction
import all TauTrack.KolyvaginDeep.Interface
import all TauTrack.KolyvaginDeep.KolyvaginPlacePow
import all TauTrack.KolyvaginDeep.ModuleOrder
import all TauTrack.KolyvaginDeep.SelmerConjPow
import all TauTrack.S54.Gauss32
import all TauTrack.Szpiro.ShaThree11
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Line
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Radical

/-!
# Kolyvagin's theorem at arbitrary depth `n`

Combines the depth-`n` Heegner interface (`Interface.lean`), level-`p^N` Kolyvagin places
(`KolyvaginPlacePow.lean`), depth-`N` finite–singular divisibility (`FiniteSingularDeep.lean`),
depth-`N` Sah lemma and 2-class Chebotarev (`ChebotarevDeep.lean`), Galois-conjugation invariance
and local vanishing (`SelmerConjPow.lean`), and the abstract module-length induction
(`Induction.lean`) to prove Kolyvagin's full depth-`n` theorem over `K` and its descent to `ℚ` for
both root-number signs `ε = ±1`.

## Main results

* `kolyvaginDeepArgument_of_ringClass`: instantiates `KolyvaginDeepArgument` at every modulus
  `p ^ N` (`1 ≤ N`) from `RingClassHeegnerPointsDeep`.
* `kolyvagin_deep_over_K` (and `_of_vanishing`, `_of_mul`): under `y_K ∉ p ^ (m + 1) • E(K)`,
  1. `Module.finrank ℤ (W⁄K).toAffine.Point = 1`,
  2. `∀ n, Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) = p ^ n * Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n))`,
  3. `∀ n, Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * m)`.
* `kolyvagin_deep_over_rat_of_sign_neg_one` (and `_of_vanishing`, `_of_mul`): for `ε = -1`,
  `Module.finrank ℤ W.toAffine.Point = 0` and
  `∀ n, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m)`.
* `kolyvagin_deep_over_rat_of_sign_one` (and `_of_vanishing`, `_of_mul`): for `ε = +1`,
  `Module.finrank ℤ W.toAffine.Point = 1` and
  `∀ n, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m)`.

Bookkeeping structure inspired by the cyclotomic depth-`n` descent in `lsernau/grh-lean`
(Apache 2.0, after Alpöge/Rubin; `Lib/Cyclotomic/Kolyvagin/` and `Lib/Cyclotomic/OddSha`).
The elliptic-curve Heegner, local Tate duality, and Galois-cohomology arguments are ours, following
Kolyvagin (1990), Gross (1991), and McCallum (1991).
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields TauCeti.Multiquadratic MonoidAlgebra IsDedekindDomain
  IsLocalRing NumberField ValuativeRel TauTrack.Kolyvagin TauTrack.LocalTamagawa
open scoped AdicCompletionExtension NumberField Classical

namespace TauTrack.KolyvaginDeep

/-! ### Section 1: Deep Heegner system and `KolyvaginDeepArgument` assembly -/

section DeepArgumentAssembly

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]

instance finite_selmerSpacePow_inst {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (M : ℕ) : Finite (selmerSpacePow (K := K) W p M) := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.out.ne_zero⟩
  have : Finite ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ M)) :=
    (W⁄K).finite_selmerGroup_place (p ^ M) (placeEmb (K := K))
  exact Finite.of_equiv _
    (Equiv.subtypeEquivRight fun x ↦ (AddSubgroup.mem_toZModSubmodule (p ^ M)).symm)

private theorem exists_coprime_nsmul_eq_zero_of_torsion_free_deep {A : Type*} [AddCommGroup A]
    {p : ℕ} (hp : p.Prime) (hfree : ∀ a : A, p • a = 0 → a = 0)
    {t : A} (ht : IsOfFinAddOrder t) :
    ∃ n : ℕ, n.Coprime p ∧ n • t = 0 := by
  refine ⟨addOrderOf t, ?_, addOrderOf_nsmul_eq_zero t⟩
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : p • (k • t) = 0 := by rw [← mul_smul, ← hk, addOrderOf_nsmul_eq_zero]
  have hkt : k • t = 0 := hfree _ hk0
  have hord : addOrderOf t ∣ k := addOrderOf_dvd_of_nsmul_eq_zero hkt
  have hpos : 0 < addOrderOf t := addOrderOf_pos_iff.mpr ht
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · rw [mul_zero] at hk; omega
    · exact hkp
  have hle : addOrderOf t ≤ k := Nat.le_of_dvd hkpos hord
  have h2 : 2 ≤ p := hp.two_le
  nlinarith

omit [IsTotallyComplex K] [DecidableEq K] in
theorem conjPoint_transfer_deep (hK : Module.finrank ℚ K = 2)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) (f : ℕ) [NeZero f]
    {τ₀ τ : AbsoluteGaloisGroup ℚ}
    (hτ₀ : τ₀ ∉ σ₀.fieldRange.fixingSubgroup) (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup)
    (y : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point) (ε : ℤ)
    (σ' : AbelianGal K (ringClassFieldOf K f))
    (t : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point)
    (ht : IsOfFinAddOrder t)
    (hconj : conjPoint ℚ K σ₀ W τ₀ ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl y) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl (ε • σ' • y + t)) :
    ∃ (σ'' : AbelianGal K (ringClassFieldOf K f))
      (t' : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point),
      IsOfFinAddOrder t' ∧
      conjPoint ℚ K σ₀ W τ ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl y) =
        (abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)).incl (ε • σ'' • y + t') := by
  let lv := abelianGaloisLevel (W⁄K) (ringClassFieldOf K f)
  have hmem : τ₀⁻¹ * τ ∈ σ₀.fieldRange.fixingSubgroup :=
    inv_mul_mem_of_not_mem σ₀ hK hτ hτ₀
  set h₀ : AbsoluteGaloisGroup K :=
    (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀).symm ⟨τ₀⁻¹ * τ, hmem⟩
  have heh₀ : (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ h₀ : AbsoluteGaloisGroup ℚ) =
      τ₀⁻¹ * τ :=
    congrArg Subtype.val ((absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀).apply_symm_apply _)
  have hτ_eq : τ = τ₀ * (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀ h₀ :
      AbsoluteGaloisGroup ℚ) := by
    rw [heh₀, mul_inv_cancel_left]
  set h' : AbsoluteGaloisGroup K := conjGal ℚ K σ₀ τ₀⁻¹ h₀
  have hh' : conjGal ℚ K σ₀ τ₀ h' = h₀ := conjGal_conjGal_inv σ₀ τ₀ h₀
  refine ⟨lv.res h' * σ', lv.res h' • t, ?_, ?_⟩
  · obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
    rw [smul_comm n (lv.res h') t, hnt, smul_zero]
  · rw [hτ_eq, ← conjCoeff_mul,
      conjCoeff_of_mem _ (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ₀)
        (pointEquiv ℚ K σ₀ W) (pointEquiv_smul ℚ K σ₀ W) h₀,
      ← hh', conjPoint_smul, hconj, ← lv.incl_smul, smul_add, smul_comm (lv.res h') ε, mul_smul]

/-- Injective embedding of level-`p^N` Kolyvagin places (`1 ≤ N`) into level-`p` Kolyvagin places
away from `B₁`. -/
def kolyvaginPlacePowAwayEmb {W : WeierstrassCurve ℚ} {p N : ℕ} [Fact p.Prime]
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hN : 1 ≤ N) :
    KolyvaginPlacePowAway K W p N B₁ ↪ KolyvaginPlaceAway K W p B₁ where
  toFun ℓ := ⟨ℓ.1.toKolyvaginPlace hN, ℓ.2⟩
  inj' _ _ hab := Subtype.ext (KolyvaginPlacePow.toKolyvaginPlace_injective hN
    (congrArg Subtype.val hab))

/-- Single global `HeegnerSystem` at modulus `p ^ N` (`1 ≤ N`) over ALL finite subsets of
`KolyvaginPlacePowAway K W p N B₁`, built directly from `RingClassHeegnerPointsDeep`. -/
noncomputable def deepHeegnerSystem (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK) :
    HeegnerSystem (W⁄K) (p ^ N) (KolyvaginPlacePowAway K W p N B₁)
      (fun s ↦ AbelianGal K (ringClassFieldOf K
        (kolyvaginConductor (s.map (kolyvaginPlacePowAwayEmb hN)))))
      (fun s ↦ ((W⁄K)⁄(ringClassFieldOf K
        (kolyvaginConductor (s.map (kolyvaginPlacePowAwayEmb hN))))).toAffine.Point) := by
  let emb := kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p) (B₁ := B₁) hN
  let prim := kolyvaginPrime K W p B₁
  have hprim_p := kolyvaginPrime_prime (K := K) (W := W) (p := p) (B₁ := B₁)
  have hprim_inj := kolyvaginPrime_injective (K := K) (W := W) (p := p) (B₁ := B₁) hK
  have hplace := kolyvaginPlace_asIdeal_eq (K := K) (W := W) (p := p) (B₁ := B₁) hK
  have hdiv : ∀ q : KolyvaginPlacePowAway K W p N B₁,
      p ^ N ∣ prim (emb q) + 1 ∧ ((p ^ N : ℕ) : ℤ) ∣ frobeniusTraceAt W q.1.v (hgood q.1.v q.2) :=
    fun q ↦ by
      let : IsIntegral 𝒪[q.1.v.adicCompletion ℚ] (ratAdicBaseChange W q.1.v) :=
        (hgood q.1.v q.2).choose
      have : (integralModel 𝒪[q.1.v.adicCompletion ℚ] (ratAdicBaseChange W q.1.v)).IsElliptic :=
        (hgood q.1.v q.2).choose_spec
      have h := @pow_dvd_card_add_one_and_trace_of_kolyvaginPlacePow ℚ K _ _ _ _ _ _ W p _ hp2 N hN
        q.1 _ _
      rw [natCard_residueField_rat_eq_primesEquiv] at h
      exact h
  refine
    { level := fun s ↦ abelianGaloisLevel (W⁄K)
        (ringClassFieldOf K (kolyvaginConductor (s.map emb)))
      N_le := fun {s₁ s₂} hsub ↦ abelianGaloisLevel_N_le (W⁄K)
        (ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim (Finset.map_subset_map.mpr hsub)))
      σ := fun s q ↦ ringClassGen hK hdiscr hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w) hplace
        (s.map emb) (emb q)
      m := fun q ↦ prim (emb q) + 1
      pow_m := fun s q hq ↦ ringClassGen_pow_eq_one hK hdiscr hprim_p hprim_inj
        (fun ℓ ↦ ℓ.1.w) hplace (s.map emb) (Finset.mem_map_of_mem emb hq)
      a := fun q ↦ frobeniusTraceAt W q.1.v (hgood q.1.v q.2)
      p_dvd_m := fun q ↦ (hdiv q).1
      p_dvd_a := fun q ↦ (hdiv q).2
      R := fun s ↦ ringClassTransversal K prim (s.map emb)
      isTransversal := fun s g ↦ by
        have himg : (fun q : KolyvaginPlacePowAway K W p N B₁ ↦
              ringClassGen hK hdiscr hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w) hplace (s.map emb) (emb q)) ''
            (s : Set _) =
            ringClassGen hK hdiscr hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w) hplace (s.map emb) ''
              ((s.map emb : Finset _) : Set _) := by
          ext x
          constructor
          · rintro ⟨q, hqs, rfl⟩
            exact ⟨emb q, Finset.mem_coe.mpr (Finset.mem_map_of_mem emb hqs), rfl⟩
          · rintro ⟨ℓ, hℓ, rfl⟩
            obtain ⟨q, hqs, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hℓ)
            exact ⟨q, hqs, rfl⟩
        rw [himg]
        exact ringClassTransversal_isTransversal hK hdiscr hprim_p hprim_inj
          (fun ℓ ↦ ℓ.1.w) hplace (s.map emb) g
      y := fun s ↦ pts.y (s.map emb)
      trace := fun s q hq ↦ by
        have herase : (s.erase q).map emb = (s.map emb).erase (emb q) := by
          ext x
          simp only [Finset.mem_map, Finset.mem_erase]
          constructor
          · rintro ⟨a, ⟨hne, has⟩, rfl⟩
            exact ⟨fun h ↦ hne (emb.injective h), ⟨a, has, rfl⟩⟩
          · rintro ⟨hne, ⟨a, has, rfl⟩⟩
            exact ⟨a, ⟨fun h ↦ hne (congrArg emb h), has⟩, rfl⟩
        have htr := pts.trace (s.map emb) (emb q) (Finset.mem_map_of_mem emb hq)
        have hval : ∀ {u₁ u₂ : Finset (KolyvaginPlaceAway K W p B₁)} (hu : u₁ = u₂),
            (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor u₁))).incl (pts.y u₁) =
            (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor u₂))).incl (pts.y u₂) := by
          rintro u₁ _ rfl; rfl
        rw [← hval herase] at htr
        exact htr }

/-- Conjugation data `HeegnerConj` on `deepHeegnerSystem` for any `τ ∈ G_ℚ \ G_K`. -/
noncomputable def deepHeegnerConj (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N) (hρ : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    {τ : AbsoluteGaloisGroup ℚ} (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup) :
    HeegnerConj σ₀ (deepHeegnerSystem hK hdiscr hp2 hN pts) τ ε := by
  let emb := kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p) (B₁ := B₁) hN
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  have htr : ∀ s : Finset (KolyvaginPlacePowAway K W p N B₁),
      ∃ (σ'' : AbelianGal K (ringClassFieldOf K (kolyvaginConductor (s.map emb))))
        (t' : ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor (s.map emb)))).toAffine.Point),
        IsOfFinAddOrder t' ∧
        conjPoint ℚ K σ₀ W τ
          ((abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.map emb)))).incl
            (pts.y (s.map emb))) =
          (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor (s.map emb)))).incl
            (ε • σ'' • pts.y (s.map emb) + t') := fun s ↦
    conjPoint_transfer_deep hK σ₀ W (kolyvaginConductor (s.map emb)) pts.τ₀_not_mem hτ
      (pts.y (s.map emb)) ε (pts.σ' (s.map emb)) (pts.t (s.map emb))
      (pts.isOfFinAddOrder_t (s.map emb)) (pts.conj_y (s.map emb))
  refine
    { conjGal_mem := fun s _ hn ↦
        conjGal_mem_fixingSubgroup_ringClassFieldOf σ₀ hK (kolyvaginConductor (s.map emb)) τ hn
      res_conjGal := fun s h ↦
        abelianGaloisLevel_res_conjGal_ringClassFieldOf σ₀ hK (W⁄K)
          (kolyvaginConductor (s.map emb)) hτ h
      σ' := fun s ↦ (htr s).choose
      t := fun s ↦ (htr s).choose_spec.choose
      exists_coprime := fun s ↦ by
        obtain ⟨n, hncop, hnt⟩ := exists_coprime_nsmul_eq_zero_of_torsion_free_deep hp.out
          (fun a ha ↦ torsion_eq_zero_of_isAbelianGalois hp2 hK hρ hpK
            (ringClassFieldOf K (kolyvaginConductor (s.map emb))) a ha)
          (htr s).choose_spec.choose_spec.1
        exact ⟨n, hncop.pow_right N, hnt⟩
      conj_y := fun s ↦ (htr s).choose_spec.choose_spec.2 }

/-- At `s = ∅`, `deepHeegnerSystem.derivativePoint ∅` agrees with `y_K`. -/
theorem deepHeegnerSystem_basePointCoeff_yK (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    (W⁄K).basePointCoeff yK = (H.level ∅).incl (H.derivativePoint ∅) := by
  intro H
  let _ : Finite (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) :=
    Finite.of_injective AbelianGal.val (fun _ _ h ↦ AbelianGal.ext h)
  let _ : Fintype (AbelianGal K (ringClassFieldOf K
      (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))) := Fintype.ofFinite _
  rw [pts.trace_y_empty]
  have hR0 : ringClassTransversal K (kolyvaginPrime K W p B₁)
      (∅ : Finset (KolyvaginPlaceAway K W p B₁)) = Finset.univ := by
    ext γ
    simp only [mem_ringClassTransversal_iff, Finset.mem_univ, iff_true]
    have h1 : kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁)) = 1 :=
      conductorOf_empty _
    have hEq : ringClassFieldOf K (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))) =
        ringClassFieldOf K 1 :=
      le_antisymm (ringClassFieldOf_le hK (by rw [h1])) (ringClassFieldOf_le hK (by rw [h1]))
    let γ₁ : AbelianGal K (ringClassFieldOf K 1) := abelianGalProj (le_of_eq hEq.symm) γ
    refine ⟨γ₁, ?_⟩
    have hproj := abelianGalProj_restrictNormalHom (le_of_eq hEq.symm) (ringClassBaseSection K γ₁)
    rw [restrictNormalHom_ringClassBaseSection] at hproj
    have hinj : Function.Injective (abelianGalProj (le_of_eq hEq.symm)) := fun a b hab ↦ by
      have h1' := congrArg (abelianGalProj (le_of_eq hEq)) hab
      rw [abelianGalProj_comp, abelianGalProj_comp, abelianGalProj_refl, abelianGalProj_refl] at h1'
      exact h1'
    exact hinj hproj
  have hcast : ∀ {u : Finset (KolyvaginPlaceAway K W p B₁)} (hu : u = ∅),
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K
        (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁))))).incl
        (∑ γ : AbelianGal K (ringClassFieldOf K
          (kolyvaginConductor (∅ : Finset (KolyvaginPlaceAway K W p B₁)))),
          γ • pts.y ∅) =
      (abelianGaloisLevel (W⁄K) (ringClassFieldOf K (kolyvaginConductor u))).incl
        (∑ r ∈ ringClassTransversal K (kolyvaginPrime K W p B₁) u,
          r • groupRingAct (AbelianGal K (ringClassFieldOf K (kolyvaginConductor u))) _
            1 (pts.y u)) := by
    rintro _ rfl
    congr 1
    rw [hR0]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp [groupRingAct]
  dsimp only [H, HeegnerSystem.derivativePoint, deepHeegnerSystem]
  rw [Finset.prod_empty]
  exact hcast (Finset.map_empty _)

/-- Every depth-`N` Kolyvagin class `κ_s` satisfies `IsSelmerAway` outside `s.image (·.1.w)`. -/
theorem deepHeegnerSystem_isSelmerAway (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N) (hρ : RhoBarSurjective W p)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p ^ N) w)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁)) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    have hmN : IsUnit ((p ^ N : ℕ) : K) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)).isUnit
    let hAN : ∀ (t : Finset (KolyvaginPlacePowAway K W p N B₁)),
        ∀ a : ((W⁄K)⁄(ringClassFieldOf K
          (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))).toAffine.Point,
          p ^ N • a = 0 → a = 0 :=
      fun t a ha ↦ nsmul_pow_eq_zero_of_nsmul_eq_zero
        (torsion_eq_zero_of_isAbelianGalois hp2 hK hρ hpK
          (ringClassFieldOf K (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))) N a ha
    IsSelmerAway (W⁄K) (p ^ N) ((s.image (fun ℓ ↦ ℓ.1.w) : Finset _) : Set _)
      (H.kappa hAN hmN s) := by
  intro H hpK hmN hAN v hv
  let emb := kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p) (B₁ := B₁) hN
  rcases v with w | w
  · have hw : w ∉ (s.image (fun ℓ ↦ ℓ.1.w) : Set _) := fun h ↦ hv ⟨w, h, rfl⟩
    have hw_ndvd : ¬ w.asIdeal ∣ Ideal.span {(kolyvaginConductor (s.map emb) : 𝓞 K)} := by
      intro hdvd
      have hspan : Ideal.span {(kolyvaginConductor (s.map emb) : 𝓞 K)} =
          ∏ ℓ ∈ s.map emb, ℓ.1.w.asIdeal := by
        rw [kolyvaginConductor, conductorOf, Nat.cast_prod, ← Ideal.prod_span_singleton]
        exact Finset.prod_congr rfl fun ℓ _ ↦ (kolyvaginPlace_asIdeal_eq hK ℓ).symm
      rw [hspan] at hdvd
      have hmem_s : ∀ u : Finset (KolyvaginPlaceAway K W p B₁),
          w.asIdeal ∣ ∏ ℓ ∈ u, ℓ.1.w.asIdeal → ∃ ℓ ∈ u, w.asIdeal ∣ ℓ.1.w.asIdeal := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          rw [Finset.prod_empty]
          intro h1'
          exact absurd (Ideal.isUnit_iff.mp (isUnit_of_dvd_one h1')) w.isPrime.ne_top
        | insert a t ha ih =>
          rw [Finset.prod_insert ha]
          intro hmul
          rcases w.prime.dvd_or_dvd hmul with hwa | hwt
          · exact ⟨a, Finset.mem_insert_self a t, hwa⟩
          · obtain ⟨ℓ, hℓ, hwℓ⟩ := ih hwt
            exact ⟨ℓ, Finset.mem_insert_of_mem hℓ, hwℓ⟩
      obtain ⟨ℓ, hℓ, hwℓ⟩ := hmem_s (s.map emb) hdvd
      obtain ⟨q, hqs, rfl⟩ := Finset.mem_map.mp hℓ
      have heqw : w = q.1.w := HeightOneSpectrum.ext
        (q.1.w.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp hwℓ)).symm
      exact hw (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hqs, heqw.symm⟩))
    rw [toPointH1, H.explicitCoeff1_kappa hAN hmN s, map_neg, neg_eq_zero,
      (W⁄K).pointRes_eq_pointRes (placeEmb (Sum.inl w)) (localization w)]
    exact hloc w (kolyvaginConductor (s.map emb)) hw_ndvd (H.descentDatum hAN s)
  · have : Subsingleton (AbsoluteGaloisGroup w.Completion) :=
      subsingleton_absoluteGaloisGroup_of_isComplex w (IsTotallyComplex.isComplex w)
    set y := (W⁄K).pointRes (placeEmb (Sum.inr w)) (toPointH1 (W⁄K) (p ^ N) (H.kappa hAN hmN s))
    induction y using QuotientAddGroup.induction_on with
    | H z' =>
      change H1pi _ _ z' = 0
      rw [← map_zero (H1pi _ _)]
      congr 1
      refine Subtype.ext (funext fun g ↦ ?_)
      rw [Subsingleton.elim g 1]
      have h1 := (mem_Z1_iff.mp z'.2).2 1 1
      rw [mul_one, one_smul] at h1
      have h0 : z'.1 1 = 0 := add_right_cancel (by rw [zero_add]; exact h1.symm)
      exact h0

private theorem isIntegral_valExt_main {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] : IsIntegral 𝒪[M] (E⁄M) :=
  isIntegral_valuationSubring_baseChange E

private theorem isElliptic_integralModel_valExt_main {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] [(integralModel 𝒪[L] E).IsElliptic] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).IsElliptic := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_main E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  have : (integralModel 𝒪[M] (E⁄M)).IsElliptic := by rw [h]; infer_instance
  exact inferInstanceAs ((integralModel 𝒪[M] (E⁄M)).IsElliptic)

private theorem isElliptic_integralModel_eq_main {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂) [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂]
    (hE₁ : (integralModel 𝒪[L] E₁).IsElliptic) :
    (integralModel 𝒪[L] E₂).IsElliptic := by
  subst h; exact hE₁

private theorem integralModel_map_residue_valExt_main {L M : Type*} [Field L] [ValuativeRel L]
    [Field M] [ValuativeRel M] [Algebra L M] [ValuativeExtension L M]
    (E : WeierstrassCurve L) [IsIntegral 𝒪[L] E] :
    (integralModel (valuation M).valuationSubring (E⁄M).toAffine).map
        (residue (valuation M).valuationSubring) =
      ((integralModel 𝒪[L] E).map (residue 𝒪[L]))⁄𝓀[M] := by
  have : IsIntegral 𝒪[M] (E⁄M) := isIntegral_valExt_main E
  have h : integralModel 𝒪[M] (E⁄M) = (integralModel 𝒪[L] E).map (algebraMap 𝒪[L] 𝒪[M]) :=
    integralModel_baseChange (R := 𝒪[L]) (S := 𝒪[M])
      (RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation M) x) E
  change (integralModel 𝒪[M] (E⁄M)).map (residue 𝒪[M]) = _
  rw [h, WeierstrassCurve.baseChange, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  exact congrArg _ (RingHom.ext fun x ↦ (ResidueField.algebraMap_residue x).symm)

private theorem integralModel_map_residue_congr_main {L : Type*} [Field L] [ValuativeRel L]
    {E₁ E₂ : WeierstrassCurve L} (h : E₁ = E₂) [IsIntegral 𝒪[L] E₁] [IsIntegral 𝒪[L] E₂] :
    (integralModel (valuation L).valuationSubring E₁.toAffine).map
        (residue (valuation L).valuationSubring) =
      (integralModel (valuation L).valuationSubring E₂.toAffine).map
        (residue (valuation L).valuationSubring) := by
  subst h; rfl

private theorem eq_of_ringClassRedAt_eq_ringClassFrobRedAt_deep {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] (W : WeierstrassCurve ℚ) {p N : ℕ} [Fact p.Prime] (hN : 1 ≤ N)
    (ℓ : KolyvaginPlacePow K W p N)
    (hgood : HasGoodReductionAt W ℓ.v) (f f₀ : ℕ) [NeZero f] [NeZero f₀]
    (hsplit : ∀ g : AbsoluteGaloisGroup (ℓ.w.adicCompletion K),
      absoluteGaloisGroupMap (localization ℓ.w) g ∈ (ringClassFieldOf K f₀).fixingSubgroup)
    (P : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Point)
    (Q : ((W⁄K)⁄(ringClassFieldOf K f₀)).toAffine.Point)
    (h : ringClassRedAt W (ℓ.toKolyvaginPlace hN) hgood f P =
      ringClassFrobRedAt W (ℓ.toKolyvaginPlace hN) hgood f f₀ hsplit Q) :
    let kv := ℓ.v.adicCompletion ℚ
    let Kw := ℓ.w.adicCompletion K
    let F := ringClassLocalField K ℓ.w f
    letI : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ ℓ.v
    letI : IsIntegral 𝒪[kv] (W⁄kv) := hgood.choose
    haveI : (integralModel 𝒪[kv] (W⁄kv)).IsElliptic := hgood.choose_spec
    letI : Fintype 𝓀[kv] := Fintype.ofFinite _
    letI : Fintype 𝓀[Kw] := Fintype.ofFinite _
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F
    letI := finiteIntermediateFieldTopology Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_isNonarchimedeanLocalField Kw (AlgebraicClosure Kw) F
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F
    let C := (integralModel 𝒪[kv] (W⁄kv)).map (residue 𝒪[kv])
    have hW : (W⁄kv)⁄Kw = (W⁄K)⁄Kw :=
      baseChange_square (k := kv) (F₀ := K) (F := Kw) W
    haveI : IsIntegral 𝒪[Kw] ((W⁄kv)⁄Kw) := isIntegral_valExt_main (W⁄kv)
    haveI : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW ▸ inferInstance
    haveI : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
      isElliptic_integralModel_eq_main hW (isElliptic_integralModel_valExt_main _)
    haveI : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).IsElliptic :=
      inferInstanceAs ((integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic)
    haveI := isElliptic_integralModel_valExt_main (M := F) ((W⁄K)⁄Kw)
    have hKw_red : (integralModel (valuation Kw).valuationSubring ((W⁄K)⁄Kw).toAffine).map
        (residue (valuation Kw).valuationSubring) = C⁄𝓀[Kw] :=
      (integralModel_map_residue_congr_main hW.symm).trans
        (integralModel_map_residue_valExt_main (M := Kw) (W⁄kv))
    have hCF : (integralModel (valuation F).valuationSubring (((W⁄K)⁄Kw)⁄F).toAffine).map
        (residue (valuation F).valuationSubring) = (C⁄𝓀[Kw])⁄𝓀[F] := by
      rw [integralModel_map_residue_valExt_main (M := F) ((W⁄K)⁄Kw)]
      exact congrArg (·⁄𝓀[F]) hKw_red
    AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hCF
        (Affine.Point.reductionHom (valuation F) (ringClassLocalPoint K W ℓ.w f P)) =
      Affine.Point.mapAlong (algebraMap 𝓀[Kw] 𝓀[F]) (algebraMap 𝓀[Kw] 𝓀[F]).injective
        (quadFrob C (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hKw_red
          (Affine.Point.reductionHom (valuation Kw)
            (ringClassSplitLocalPoint K W ℓ.w f₀ hsplit Q)))) :=
  h

private theorem hom_partialDerivative_eq_of_smul {ι : Type*} [DecidableEq ι]
    {G₁ G₂ : Type*} [CommGroup G₁] [CommGroup G₂]
    {A₁ A₂ M : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup M]
    [DistribMulAction G₁ A₁] [DistribMulAction G₂ A₂]
    (proj : G₁ →* G₂) (φ₁ : A₁ →+ M) (φ₂ : A₂ →+ M)
    (s : Finset ι) (q : ι) (σ₁ : ι → G₁) (σ₂ : ι → G₂) (m : ι → ℕ)
    (R₁ : Finset G₁) (R₂ : Finset G₂) (y₁ : A₁) (y₂ : A₂)
    (hσ : ∀ t ∈ s.erase q, proj (σ₁ t) = σ₂ t)
    (hR_img : Finset.image proj R₁ = R₂) (hR_inj : Set.InjOn proj R₁)
    (hbase : ∀ γ : G₁, φ₁ (γ • y₁) = φ₂ (proj γ • y₂)) :
    φ₁ (∑ r ∈ R₁, r • groupRingAct G₁ A₁
        (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (σ₁ t) (m t)) y₁) =
      φ₂ (∑ r ∈ R₂, r • groupRingAct G₂ A₂
        (∏ t ∈ s.erase q, kolyvaginDerivative ℤ (σ₂ t) (m t)) y₂) := by
  have hmap_of : ∀ γ : G₁,
      MonoidAlgebra.mapDomainRingHom ℤ proj (MonoidAlgebra.of ℤ G₁ γ) =
        MonoidAlgebra.of ℤ G₂ (proj γ) := fun γ ↦ by
    change MonoidAlgebra.mapDomain proj (MonoidAlgebra.single γ (1 : ℤ)) =
      MonoidAlgebra.single (proj γ) (1 : ℤ)
    exact MonoidAlgebra.mapDomain_single
  have hring : ∀ x : MonoidAlgebra ℤ G₁,
      φ₁ (groupRingAct G₁ A₁ x y₁) =
        φ₂ (groupRingAct G₂ A₂ (MonoidAlgebra.mapDomainRingHom ℤ proj x) y₂) := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g => rw [groupRingAct_of, hmap_of, groupRingAct_of]; exact hbase g
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
    | smul c x hx => simp only [map_zsmul, LinearMap.smul_apply, hx]
  let D₁ : MonoidAlgebra ℤ G₁ := ∏ t ∈ s.erase q, kolyvaginDerivative ℤ (σ₁ t) (m t)
  let D₂ : MonoidAlgebra ℤ G₂ := ∏ t ∈ s.erase q, kolyvaginDerivative ℤ (σ₂ t) (m t)
  have hD : MonoidAlgebra.mapDomainRingHom ℤ proj D₁ = D₂ := by
    simp only [D₁, D₂, map_prod]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    simp only [kolyvaginDerivative, map_sum, map_nsmul, map_pow, hmap_of, hσ t ht]
  have hterm : ∀ r : G₁,
      φ₁ (r • groupRingAct G₁ A₁ D₁ y₁) = φ₂ (proj r • groupRingAct G₂ A₂ D₂ y₂) := fun r ↦ by
    have h1 := hring (MonoidAlgebra.of ℤ G₁ r * D₁)
    rw [map_mul (MonoidAlgebra.mapDomainRingHom ℤ proj), hmap_of, hD, map_mul, map_mul,
      mul_apply_eq_comp, mul_apply_eq_comp, groupRingAct_of, groupRingAct_of] at h1
    exact h1
  rw [map_sum, map_sum, ← hR_img, Finset.sum_image (fun x hx y hy hxy ↦ hR_inj hx hy hxy)]
  exact Finset.sum_congr rfl fun r _ ↦ hterm r

private theorem deepHeegnerSystem_red_partialDerivative (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁))
    {q : KolyvaginPlacePowAway K W p N B₁} (hq : q ∈ s)
    (hsplit : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈
        (ringClassFieldOf K
          (kolyvaginConductor ((s.erase q).map (kolyvaginPlacePowAwayEmb hN)))).fixingSubgroup) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    let emb := kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p) (B₁ := B₁) hN
    ringClassRedAt W (q.1.toKolyvaginPlace hN) (hgood q.1.v q.2)
        (kolyvaginConductor (s.map emb)) (H.partialDerivativePoint s q) =
      ringClassFrobRedAt W (q.1.toKolyvaginPlace hN) (hgood q.1.v q.2)
        (kolyvaginConductor (s.map emb)) (kolyvaginConductor ((s.erase q).map emb)) hsplit
        (H.derivativePoint (s.erase q)) := by
  intro H emb
  let prim := kolyvaginPrime K W p B₁
  have hprim_p := kolyvaginPrime_prime (K := K) (W := W) (p := p) (B₁ := B₁)
  have hprim_inj := kolyvaginPrime_injective (K := K) (W := W) (p := p) (B₁ := B₁) hK
  have hplace := kolyvaginPlace_asIdeal_eq (K := K) (W := W) (p := p) (B₁ := B₁) hK
  have herase_map : (s.erase q).map emb = (s.map emb).erase (emb q) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨a, ⟨hne, has⟩, rfl⟩
      exact ⟨fun h ↦ hne (emb.injective h), ⟨a, has, rfl⟩⟩
    · rintro ⟨hne, ⟨a, has, rfl⟩⟩
      exact ⟨a, ⟨fun h ↦ hne (congrArg emb h), has⟩, rfl⟩
  let f_s := kolyvaginConductor (s.map emb)
  let f_e := kolyvaginConductor ((s.erase q).map emb)
  have hle : ringClassFieldOf K f_e ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim
      (Finset.map_subset_map.mpr (Finset.erase_subset q s)))
  let proj := abelianGalProj hle
  have hproj_σ : ∀ t ∈ s.erase q, proj (H.σ s t) = H.σ (s.erase q) t := by
    intro t ht
    have hproj_gen : ∀ {u₁ u₂ : Finset (KolyvaginPlaceAway K W p B₁)}
        (hle' : u₂ ⊆ u₁) (hu₂ : u₂ = u₁.erase (emb q)) (ht' : emb t ∈ u₂),
        abelianGalProj (ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim hle'))
          (ringClassGen hK hdiscr hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w) hplace u₁ (emb t)) =
          ringClassGen hK hdiscr hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w) hplace u₂ (emb t) := by
      rintro u₁ _ _ rfl ht'
      exact abelianGalProj_ringClassGen hK hdiscr hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w) hplace u₁ ht'
    exact hproj_gen (Finset.map_subset_map.mpr (Finset.erase_subset q s)) herase_map
      (Finset.mem_map_of_mem emb ht)
  have hproj_R_img : Finset.image proj (H.R s) = H.R (s.erase q) :=
    ringClassTransversal_image hK (Finset.map_subset_map.mpr (Finset.erase_subset q s))
  have hproj_R_inj : Set.InjOn proj (H.R s) :=
    ringClassTransversal_injOn hK (Finset.map_subset_map.mpr (Finset.erase_subset q s))
  have hbase : ∀ γ : AbelianGal K (ringClassFieldOf K f_s),
      ringClassRedAt W (q.1.toKolyvaginPlace hN) (hgood q.1.v q.2) f_s (γ • H.y s) =
        ringClassFrobRedAt W (q.1.toKolyvaginPlace hN) (hgood q.1.v q.2) f_s f_e hsplit
          (proj γ • H.y (s.erase q)) := by
    have haux : ∀ (t : Finset (KolyvaginPlaceAway K W p B₁)) (ht : t = (s.map emb).erase (emb q))
        (hsub : t ⊆ s.map emb)
        (hsp : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
          absoluteGaloisGroupMap (localization q.1.w) g ∈
            (ringClassFieldOf K (kolyvaginConductor t)).fixingSubgroup)
        (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor (s.map emb)))),
        ringClassRedAt W (q.1.toKolyvaginPlace hN) (hgood q.1.v q.2)
            (kolyvaginConductor (s.map emb)) (γ • pts.y (s.map emb)) =
          ringClassFrobRedAt W (q.1.toKolyvaginPlace hN) (hgood q.1.v q.2)
            (kolyvaginConductor (s.map emb)) (kolyvaginConductor t) hsp
            (abelianGalProj (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ hsub)) γ •
              pts.y t) := by
      rintro _ rfl hsub hsp γ
      exact pts.frob_cong (s.map emb) (emb q) (Finset.mem_map_of_mem emb hq) γ
    intro γ
    exact haux ((s.erase q).map emb) herase_map
      (Finset.map_subset_map.mpr (Finset.erase_subset q s)) hsplit γ
  rw [HeegnerSystem.partialDerivativePoint, HeegnerSystem.derivativePoint]
  exact hom_partialDerivative_eq_of_smul proj
    (ringClassRedAt W (q.1.toKolyvaginPlace hN) (hgood q.1.v q.2) f_s)
    (ringClassFrobRedAt W (q.1.toKolyvaginPlace hN) (hgood q.1.v q.2) f_s f_e hsplit)
    s q (H.σ s) (H.σ (s.erase q)) H.m (H.R s) (H.R (s.erase q)) (H.y s) (H.y (s.erase q))
    hproj_σ hproj_R_img hproj_R_inj hbase

/-- Depth-`N` finite–singular divisibility inequality for `deepHeegnerSystem`. -/
theorem deepHeegnerSystem_singDiv_le (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {σ₀ : K →ₐ[ℚ] SeparableClosure ℚ} {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p N : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N) (hρ : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    (s : Finset (KolyvaginPlacePowAway K W p N B₁))
    {q : KolyvaginPlacePowAway K W p N B₁} (hq : q ∈ s) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    have hmN : IsUnit ((p ^ N : ℕ) : K) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)).isUnit
    let hAN : ∀ (t : Finset (KolyvaginPlacePowAway K W p N B₁)),
        ∀ a : ((W⁄K)⁄(ringClassFieldOf K
          (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))).toAffine.Point,
          p ^ N • a = 0 → a = 0 :=
      fun t a ha ↦ nsmul_pow_eq_zero_of_nsmul_eq_zero
        (torsion_eq_zero_of_isAbelianGalois hp2 hK hρ hpK
          (ringClassFieldOf K (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))) N a ha
    singDiv p N (unramifiedAtPow W p N q.1) (locAtPow W p N q.1 (H.kappa hAN hmN s)) ≤
      divExp p N (locAtPow W p N q.1 (H.kappa hAN hmN (s.erase q))) := by
  intro H hpK hmN hAN
  let emb := kolyvaginPlacePowAwayEmb (K := K) (W := W) (p := p) (B₁ := B₁) hN
  let prim := kolyvaginPrime K W p B₁
  have hprim_p := kolyvaginPrime_prime (K := K) (W := W) (p := p) (B₁ := B₁)
  have hprim_inj := kolyvaginPrime_injective (K := K) (W := W) (p := p) (B₁ := B₁) hK
  have hplace := kolyvaginPlace_asIdeal_eq (K := K) (W := W) (p := p) (B₁ := B₁) hK
  have hAp : ∀ (t : Finset (KolyvaginPlacePowAway K W p N B₁)),
      ∀ a : ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor (t.map emb)))).toAffine.Point,
        p • a = 0 → a = 0 := fun t a ha ↦
    torsion_eq_zero_of_isAbelianGalois hp2 hK hρ hpK
      (ringClassFieldOf K (kolyvaginConductor (t.map emb))) a ha
  have herase_map : (s.erase q).map emb = (s.map emb).erase (emb q) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨a, ⟨hne, has⟩, rfl⟩
      exact ⟨fun h ↦ hne (emb.injective h), ⟨a, has, rfl⟩⟩
    · rintro ⟨hne, ⟨a, has, rfl⟩⟩
      exact ⟨a, ⟨fun h ↦ hne (congrArg emb h), has⟩, rfl⟩
  let kv := q.1.v.adicCompletion ℚ
  let Kw := q.1.w.adicCompletion K
  let _ : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ q.1.v
  let _ : IsIntegral 𝒪[kv] (ratAdicBaseChange W q.1.v) := (hgood q.1.v q.2).choose
  have : (integralModel 𝒪[kv] (ratAdicBaseChange W q.1.v)).IsElliptic :=
    (hgood q.1.v q.2).choose_spec
  let _ : Fintype 𝓀[kv] := Fintype.ofFinite _
  let _ : Fintype 𝓀[Kw] := Fintype.ofFinite _
  have hle : ringClassFieldOf K (kolyvaginConductor ((s.erase q).map emb)) ≤
      ringClassFieldOf K (kolyvaginConductor (s.map emb)) :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim
      (Finset.map_subset_map.mpr (Finset.erase_subset q s)))
  let proj := abelianGalProj hle
  let y' : ((W⁄K)⁄(ringClassFieldOf K (kolyvaginConductor (s.map emb)))).toAffine.Point :=
    Affine.Point.map (W' := (W⁄K).toAffine) (IntermediateField.inclusion hle) (H.y (s.erase q))
  have hy' : (H.level s).incl y' = (H.level (s.erase q)).incl (H.y (s.erase q)) :=
    abelianGaloisLevel_incl_map (W⁄K) hle (H.y (s.erase q))
  have hproj_res : ∀ g : AbsoluteGaloisGroup K, proj ((H.level s).res g) = (H.level (s.erase q)).res g :=
    abelianGalProj_res (W⁄K) hle
  have hproj_σ : ∀ t ∈ s.erase q, proj (H.σ s t) = H.σ (s.erase q) t := by
    intro t ht
    have hproj_gen : ∀ {u₁ u₂ : Finset (KolyvaginPlaceAway K W p B₁)}
        (hle' : u₂ ⊆ u₁) (hu₂ : u₂ = u₁.erase (emb q)) (ht' : emb t ∈ u₂),
        abelianGalProj (ringClassFieldOf_le hK (conductorOf_dvd_of_subset prim hle'))
          (ringClassGen hK hdiscr hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w) hplace u₁ (emb t)) =
          ringClassGen hK hdiscr hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w) hplace u₂ (emb t) := by
      rintro u₁ _ _ rfl ht'
      exact abelianGalProj_ringClassGen hK hdiscr hprim_p hprim_inj (fun ℓ ↦ ℓ.1.w) hplace u₁ ht'
    exact hproj_gen (Finset.map_subset_map.mpr (Finset.erase_subset q s)) herase_map
      (Finset.mem_map_of_mem emb ht)
  have hproj_R_img : Finset.image proj (H.R s) = H.R (s.erase q) :=
    ringClassTransversal_image hK (Finset.map_subset_map.mpr (Finset.erase_subset q s))
  have hproj_R_inj : Set.InjOn proj (H.R s) :=
    ringClassTransversal_injOn hK (Finset.map_subset_map.mpr (Finset.erase_subset q s))
  have hcompat := H.incl_sum_derivative_eq_derivativePoint s proj hproj_res hproj_σ
    hproj_R_img hproj_R_inj hy'
  have hsplit : ∀ g : AbsoluteGaloisGroup Kw,
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (H.level (s.erase q)).N := by
    intro g
    change absoluteGaloisGroupMap (localization q.1.w) g ∈
      (ringClassFieldOf K (kolyvaginConductor ((s.erase q).map emb))).fixingSubgroup
    rw [herase_map]
    exact kolyvagin_localGalois_le_erase hK (s.map emb) (emb q) g
  have hram : ∃ g ∈ separableClosureInertiaSubgroup Kw,
      (H.level s).res (absoluteGaloisGroupMap (localization q.1.w) g) = H.σ s q :=
    exists_mem_inertia_res_eq_ringClassGen hK hdiscr (W⁄K) hprim_p hprim_inj
      (fun ℓ ↦ ℓ.1.w) hplace (s.map emb) (Finset.mem_map_of_mem emb hq) (localization q.1.w)
  have hm_eq : (H.m q : ℤ) = (Nat.card 𝓀[kv] : ℤ) + 1 := by
    change ((kolyvaginPrime K W p B₁ (emb q) + 1 : ℕ) : ℤ) = (Nat.card 𝓀[kv] : ℤ) + 1
    rw [natCard_residueField_rat_eq_primesEquiv]
    push_cast; rfl
  have ha_eq : H.a q =
      ((integralModel 𝒪[kv] (ratAdicBaseChange W q.1.v)).map (residue 𝒪[kv])).frobeniusTrace := rfl
  refine singDiv_locAtPow_le_divExp H hAp hAN hmN hp2 s hq q.1 hm_eq ha_eq hy' hcompat hsplit hram ?_
  -- Discharge `hfrob_cong` by pure linearity from `pts.frob_cong`.
  intro P₀ hP₀
  let f_s := kolyvaginConductor (s.map emb)
  let f_e := kolyvaginConductor ((s.erase q).map emb)
  let F := ringClassLocalField K q.1.w f_s
  refine ⟨F, inferInstance,
    ringClassLocalPoint K W q.1.w f_s (H.partialDerivativePoint s q),
    map_val_ringClassLocalPoint K W q.1.w f_s (H.partialDerivativePoint s q), ?_⟩
  have hP₀_eq : P₀ = ringClassSplitLocalPoint K W q.1.w f_e hsplit (H.derivativePoint (s.erase q)) := by
    apply ((W⁄K)⁄Kw).basePointCoeff_injective
    exact hP₀.trans (basePointCoeff_ringClassSplitLocalPoint K W q.1.w f_e hsplit _).symm
  rw [hP₀_eq]
  exact eq_of_ringClassRedAt_eq_ringClassFrobRedAt_deep W hN q.1 (hgood q.1.v q.2) f_s f_e hsplit
    (H.partialDerivativePoint s q) (H.derivativePoint (s.erase q))
    (deepHeegnerSystem_red_partialDerivative hK hdiscr hp2 hN pts s hq hsplit)

omit [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] in
private theorem localPairingAtPow_locAtPow_eq (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p M N : ℕ} [hp : Fact p.Prime] (ℓ : KolyvaginPlacePow K W p N)
    (c κ' : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M))) :
    localPairingAtPow W p M ℓ (locAtPow W p M ℓ c) (locAtPow W p M ℓ κ') =
      ((W⁄K)⁄(ℓ.w.adicCompletion K)).localTateWeilPairing (p ^ M)
        (Nat.cast_ne_zero.2 (pow_ne_zero M hp.out.ne_zero)).isUnit
        ((W⁄K).torsionRes (localization ℓ.w) (p ^ M) κ')
        ((W⁄K).torsionRes (localization ℓ.w) (p ^ M) c) :=
  rfl

/-- **Assembly of `KolyvaginDeepArgument`** at any ambient modulus `p ^ N` (`1 ≤ N`) from
`RingClassHeegnerPointsDeep` and `DescentClassesVanishAt W (p ^ N) w`. -/
theorem kolyvaginDeepArgument_of_ringClass (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p N : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hN : 1 ≤ N)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p ^ N) w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    {τ : AbsoluteGaloisGroup ℚ} (hτ : τ ∉ σ₀.fieldRange.fixingSubgroup)
    (hτ2 : ∀ P : W.TorsionCoeff (p ^ N), τ • τ • P = P)
    (hτne : ∀ δ : ZMod p, δ * δ = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ δ • P) :
    let H := deepHeegnerSystem hK hdiscr hp2 hN pts
    have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    have hmN : IsUnit ((p ^ N : ℕ) : K) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)).isUnit
    let hAN : ∀ (t : Finset (KolyvaginPlacePowAway K W p N B₁)),
        ∀ a : ((W⁄K)⁄(ringClassFieldOf K
          (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))).toAffine.Point,
          p ^ N • a = 0 → a = 0 :=
      fun t a ha ↦ nsmul_pow_eq_zero_of_nsmul_eq_zero
        (torsion_eq_zero_of_isAbelianGalois hp2 hK h2 hpK
          (ringClassFieldOf K (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN))))) N a ha
    KolyvaginDeepArgument p N
      (P := KolyvaginPlacePowAway K W p N B₁)
      (fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
      (fun M ↦ globalConjPow σ₀ W p M τ)
      (fun M ↦ selmerSpacePow W p M)
      (fun M ℓ ↦ LocalH1Pow W p M ℓ.1)
      (fun M ℓ ↦ localPairingAtPow W p M ℓ.1)
      (fun M ℓ ↦ localConjAtPow W p M ℓ.1)
      (fun M ℓ ↦ unramifiedAtPow W p M ℓ.1)
      (fun M ℓ ↦ locAtPow W p M ℓ.1)
      (fun {_} hMN ↦ h1PowIncl (W⁄K) hMN)
      (fun {_} hMN ℓ ↦ h1PowIncl ((W⁄K)⁄(ℓ.1.w.adicCompletion K)) hMN)
      ε (fun s ↦ H.kappa hAN hmN s) := by
  intro H hpK hmN hAN
  have hτN : τ * τ ∈ σ₀.fieldRange.fixingSubgroup :=
    (Subgroup.mul_mem_iff_of_index_two (index_fixingSubgroup_fieldRange σ₀ hK)).2 Iff.rfl
  have htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0 :=
    torsion_over_K_eq_zero hK hp2 h2
  let C := deepHeegnerConj hK hdiscr hp2 hN h2 pts hτ
  refine
    { hp2 := hp2
      ε_mul_ε := hε
      involutive := fun M c ↦ galoisConj_galoisConj ℚ K σ₀ W (p ^ M) hτN c
      sel_τ := fun M c hc ↦ galoisConj_mem_selmerSpacePow σ₀ W p M τ hc
      lagrangian := fun M ℓ hM hMN ↦ lagrangianInvolutionDeep_at_kolyvaginPlacePow hp2 hM hMN ℓ.1
      loc_map := fun M ℓ c ↦ by
        have hf : inertiaDegree (ℓ.1.v.adicCompletion ℚ) (ℓ.1.w.adicCompletion K) ≠ 1 := by
          rw [ℓ.1.isKolyvagin.inertiaDegree_eq]; decide
        exact torsionRes_galoisConj_frobLift σ₀ ℓ.1.v ℓ.1.w W (p ^ M) hK hτ hf c
      loc_mem := fun M ℓ c hc ↦ ?_
      inclH_injective := fun {M} hMN ↦
        h1PowIncl_injective_of_torsion_eq_zero (W⁄K) hMN htorsK
      inclV_injective := fun {M} hMN ℓ ↦ h1PowIncl_local_injective hMN ℓ.1
      inclH_τ := fun {M} hMN c ↦ (galoisConj_h1PowIncl σ₀ W hMN τ c).symm
      inclV_loc := fun {M} hMN ℓ c ↦ torsionRes_h1PowIncl (W⁄K) (localization ℓ.1.w) hMN c
      inclV_mem_U := fun {M} hMN ℓ v ↦ h1PowIncl_local_mem_unramified_iff hMN ℓ.1 v
      inclH_mem_Sel := fun {M} hMN c ↦ h1PowIncl_mem_selmerSpacePow_iff hMN c
      inclH_surj_Sel := fun {M} hMN c _ hkill ↦
        h1PowIncl_surj_of_pow_nsmul_eq_zero (W⁄K) hMN
          (Nat.cast_ne_zero.mpr (pow_ne_zero M hp.out.ne_zero)).isUnit htorsK hkill
      κ_eigen := fun s ↦ by
        change galoisConj ℚ K σ₀ W (p ^ N) τ (H.kappa hAN hmN s) = _
        rw [C.galoisConj_kappa hAN hmN s, Int.cast_smul_eq_zsmul]
      κ_lift_recip := fun s {M} hMN hkill ↦ ?_
      singDiv_le := fun s ℓ hℓ ↦ deepHeegnerSystem_singDiv_le hK hdiscr hp2 hN h2 pts s hℓ
      cheb_pair := fun c₁ c₂ δ₁ δ₂ hδ₁ hδ₂ hc₁ hc₂ S ↦ ?_ }
  · -- `loc_mem`: at `ℓ.1` (`ℓ.1.v ∉ B₁`), `W⁄K` has good reduction and `(p ^ M : 𝓀[K_w]) ≠ 0`.
    let kv := ℓ.1.v.adicCompletion ℚ
    let Kw := ℓ.1.w.adicCompletion K
    let _ : Algebra ℚ kv := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ ℓ.1.v
    let _ : IsIntegral 𝒪[kv] (ratAdicBaseChange W ℓ.1.v) := (hgood ℓ.1.v ℓ.2).choose
    have : (integralModel 𝒪[kv] (ratAdicBaseChange W ℓ.1.v)).IsElliptic :=
      (hgood ℓ.1.v ℓ.2).choose_spec
    have hW : (ratAdicBaseChange W ℓ.1.v)⁄Kw = (W⁄K)⁄Kw :=
      baseChange_square (k := kv) (F₀ := K) (F := Kw) W
    have : IsIntegral 𝒪[Kw] ((ratAdicBaseChange W ℓ.1.v)⁄Kw) :=
      isIntegral_valExt_main (ratAdicBaseChange W ℓ.1.v)
    have : IsIntegral 𝒪[Kw] ((W⁄K)⁄Kw) := hW ▸ inferInstance
    have : (integralModel 𝒪[Kw] ((W⁄K)⁄Kw)).IsElliptic :=
      isElliptic_integralModel_eq_main hW
        (isElliptic_integralModel_valExt_main (ratAdicBaseChange W ℓ.1.v))
    have hp_res : (p : 𝓀[Kw]) ≠ 0 := by
      let := HeightOneSpectrum.finitePadicExtension ℓ.1.w
      set q₀ := Rat.HeightOneSpectrum.primesEquiv (HeightOneSpectrum.under (𝓞 ℚ) ℓ.1.w)
      have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
      have hchar : CharP 𝓀[Kw] (q₀ : ℕ) := charP_residueField Kw (q₀ : ℕ)
      exact (CharP.cast_eq_zero_iff 𝓀[Kw] (q₀ : ℕ) p).not.mpr ℓ.1.isKolyvagin.not_dvd
    have hpM_res : ((p ^ M : ℕ) : 𝓀[Kw]) ≠ 0 := by push_cast; exact pow_ne_zero M hp_res
    have hc' : c ∈ (W⁄K).selmerGroup (fun v : HeightOneSpectrum (𝓞 K) ↦ localization v) (p ^ M) := by
      rw [(W⁄K).selmerGroup_eq_selmerGroup (fun v ↦ localization v)
        (fun v ↦ placeEmb (Sum.inl v)) (p ^ M)]
      exact (W⁄K).selmerGroup_le_comp placeEmb (p ^ M) Sum.inl
        ((AddSubgroup.mem_toZModSubmodule (p ^ M)).mp hc)
    exact (W⁄K).torsionRes_mem_unramifiedTorsionCohomology_of_mem_selmerGroup
      (fun v ↦ localization v) ℓ.1.w hpM_res hc'
  · -- `κ_lift_recip`: lift `κ_s` into `H¹(K, E[p^M])` and invoke global reciprocity at `p ^ M`.
    obtain ⟨κ', hκ'_eq⟩ := h1PowIncl_surj_of_pow_nsmul_eq_zero (W⁄K) hMN
      (Nat.cast_ne_zero.mpr (pow_ne_zero M hp.out.ne_zero)).isUnit htorsK hkill
    refine ⟨κ', hκ'_eq, fun c hc ↦ ?_⟩
    have hsel_N := deepHeegnerSystem_isSelmerAway hK hdiscr hp2 hN h2 hloc pts s
    have hsel_M : IsSelmerAway (W⁄K) (p ^ M) ((s.image (fun ℓ ↦ ℓ.1.w) : Finset _) : Set _) κ' :=
      isSelmerAway_pow_of_h1PowIncl hMN _ (hκ'_eq.symm ▸ hsel_N)
    have hc_sel : IsSelmerAway (W⁄K) (p ^ M) ((s.image (fun ℓ ↦ ℓ.1.w) : Finset _) : Set _) c := by
      intro v _
      have hc' := (AddSubgroup.mem_toZModSubmodule (p ^ M)).mp hc
      rw [mem_selmerGroup_iff, mem_shafarevichTateGroup_iff] at hc'
      exact hc' v
    have hm0 : p ^ M ≠ 0 := pow_ne_zero M hp.out.ne_zero
    have hrecip := sum_localTateWeilPairing_pow_eq_zero_of_isSelmerAway (E := W⁄K) (m := p ^ M)
      hm0 (fun v ↦ localization v) (s.image (fun ℓ ↦ ℓ.1.w)) hsel_M hc_sel
    rw [Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (KolyvaginPlacePow.w_injective hab))]
      at hrecip
    refine (Finset.sum_congr rfl fun ℓ _ ↦ localPairingAtPow_locAtPow_eq W ℓ.1 c κ').trans hrecip
  · -- `cheb_pair`: avoid `B₁ ∪ S.image (·.1.v)`.
    have hfin : (B₁ ∪ (S.image (fun ℓ' : KolyvaginPlacePowAway K W p N B₁ ↦ ℓ'.1.v) : Set _)).Finite :=
      hB₁.union (Finset.finite_toSet _)
    obtain ⟨ℓ, hℓB, h1, h2'⟩ := exists_kolyvaginPlacePow_ordExp_eq_pair σ₀ W p hN hK hp2 h2
      hτ hτ2 hτne c₁ c₂ hδ₁ hδ₂ hc₁ hc₂ _ hfin
    refine ⟨⟨ℓ, fun h ↦ hℓB (Or.inl h)⟩,
      fun hS ↦ hℓB (Or.inr (Finset.mem_coe.2
        (Finset.mem_image_of_mem (fun ℓ' : KolyvaginPlacePowAway K W p N B₁ ↦ ℓ'.1.v) hS))),
      h1, h2'⟩

end DeepArgumentAssembly

/-! ### Section 2: Headline depth-`n` Kolyvagin theorems over `K` and descent to `ℚ` -/

section DepthNMain

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]

/-- For a finite `ZMod (p ^ N)`-module `A`, `expExp p A ≤ lenExp p A`. -/
theorem expExp_le_lenExp {p N : ℕ} [hp : Fact p.Prime] (A : Type*) [AddCommGroup A]
    [Module (ZMod (p ^ N)) A] [Finite A] : expExp p A ≤ lenExp p A := by
  obtain ⟨x, hx⟩ := exists_ordExp_eq_expExp (p := p) A
  have hdvd : p ^ ordExp p x ∣ p ^ lenExp p A := by
    rw [← addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := N) x),
      ← natCard_eq_pow_lenExp_zmod (p := p) (N := N) A]
    exact addOrderOf_dvd_natCard x
  rw [← hx]
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd

private theorem natCard_dvd_of_injective_hom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) : Nat.card A ∣ Nat.card B := by
  have h1 : Nat.card A = Nat.card f.range :=
    Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨f x, ⟨x, rfl⟩⟩)
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
  rw [h1]
  exact ⟨f.range.index, by rw [mul_comm, AddSubgroup.index_mul_card]⟩

private theorem torsion_over_rat_eq_zero (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (h2 : RhoBarSurjective W p)
    (Q : W.toAffine.Point) (hQ : p • Q = 0) : Q = 0 := by
  let P : W.TorsionCoeff p := ⟨W.basePointCoeff Q,
    AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [← map_nsmul, hQ, map_zero])⟩
  obtain ⟨σ, hσ⟩ := h2 (AddEquiv.neg (W.TorsionCoeff p))
  have h1 : σ • P = P := Subtype.ext (WeierstrassCurve.smul_basePointCoeff W σ Q)
  have h2' : σ • P = -P := hσ P
  have h2P : 2 • P = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp (h1.symm.trans h2')
  have hpP : p • P = 0 := Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp P.2)
  have hP : P = 0 := by
    have hcop : Nat.Coprime 2 p :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm
    have hord := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2P)
      (addOrderOf_dvd_of_nsmul_eq_zero hpP)
    rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hord
    exact hord
  exact W.basePointCoeff_injective ((congrArg Subtype.val hP).trans (map_zero _).symm)

/-- Under `E(F)[p] = 0`, `#Sel_{p^n}(E/F) = p ^ (n * rank E(F)) * #Ш(E/F)[p^n]` for every `n`. -/
theorem natCard_selmerGroup_pow_eq {F : Type} [Field F] [NumberField F] [DecidableEq F]
    (E : WeierstrassCurve F) [E.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
    (htors : ∀ Q : E.toAffine.Point, p • Q = 0 → Q = 0) (n : ℕ) :
    Nat.card (E.selmerGroup (placeEmb (K := F)) (p ^ n)) =
      p ^ (n * Module.finrank ℤ E.toAffine.Point) *
        Nat.card (AddSubgroup.torsionBy E.sha (p ^ n)) := by
  have hpFn : IsUnit ((p ^ n : ℕ) : F) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero n hp.out.ne_zero)).isUnit
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have : AddGroup.FG E.toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := E.toAffine)
  have hseq := TauTrack.Szpiro.ShaFive.card_selmerGroup_eq_card_mul_card_torsionBy E
    (placeEmb (K := F)) hpFn
  rw [← E.sha_eq_shafarevichTateGroup (placeEmb (K := F))] at hseq
  have hidx : Nat.card (E.toAffine.Point ⧸ (nsmulAddMonoidHom (α := E.toAffine.Point) (p ^ n)).range) =
      p ^ (n * Module.finrank ℤ E.toAffine.Point) := by
    have h := AddSubgroup.index_range_nsmul_of_fg E.toAffine.Point (p ^ n)
    have hker : (nsmulAddMonoidHom (α := E.toAffine.Point) (p ^ n)).ker = ⊥ := by
      rw [AddSubgroup.eq_bot_iff_forall]
      intro Q hQ
      exact nsmul_pow_eq_zero_of_nsmul_eq_zero htors n Q (AddMonoidHom.mem_ker.mp hQ)
    rw [hker, AddSubgroup.card_bot, mul_one, ← pow_mul] at h
    exact h
  rw [hidx] at hseq
  exact hseq

/-- Divisibility of `κ_∅(p^N) = kummerMap (p^N) y_K` is independent of `N ≥ m + 1` and at most `m`
whenever `E(K)[p] = 0` and `y_K ∉ p ^ (m + 1) • E(K)`. -/
theorem divExp_kummerMap_eq_const {F : Type} [Field F] [NumberField F] [DecidableEq F]
    (E : WeierstrassCurve F) [E.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
    (htors : ∀ Q : E.toAffine.Point, p • Q = 0 → Q = 0)
    {m : ℕ} {y : E.toAffine.Point} (hy : ∀ Q : E.toAffine.Point, p ^ (m + 1) • Q ≠ y)
    {N : ℕ} (hN : m + 1 ≤ N) :
    have hm1 : IsUnit ((p ^ (m + 1) : ℕ) : F) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero (m + 1) hp.out.ne_zero)).isUnit
    have hN' : IsUnit ((p ^ N : ℕ) : F) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)).isUnit
    divExp p N (E.kummerMap (p ^ N) hN' y) = divExp p (m + 1) (E.kummerMap (p ^ (m + 1)) hm1 y) ∧
      divExp p (m + 1) (E.kummerMap (p ^ (m + 1)) hm1 y) ≤ m := by
  intro hm1 hN'
  have hchar : ∀ {M : ℕ} (hM : IsUnit ((p ^ M : ℕ) : F)) {k : ℕ} (hk : k ≤ M),
      k ≤ divExp p M (E.kummerMap (p ^ M) hM y) ↔ ∃ Q : E.toAffine.Point, p ^ k • Q = y := by
    intro M hM k hk
    have hpow := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := M) (E.kummerMap (p ^ M) hM y)
    have hle_M : ordExp p (E.kummerMap (p ^ M) hM y) ≤ M := ordExp_le_of_pow_nsmul hpow
    have hiff1 : k ≤ divExp p M (E.kummerMap (p ^ M) hM y) ↔
        ordExp p (E.kummerMap (p ^ M) hM y) ≤ M - k := by
      change k ≤ M - ordExp p (E.kummerMap (p ^ M) hM y) ↔ _
      omega
    rw [hiff1, ← pow_nsmul_eq_zero_iff_ordExp_le hpow, ← map_nsmul,
      WeierstrassCurve.kummerMap_eq_zero_iff hM]
    constructor
    · rintro ⟨Q, hQ⟩
      refine ⟨Q, ?_⟩
      have hsub : p ^ (M - k) • (p ^ k • Q - y) = 0 := by
        rw [smul_sub, ← mul_nsmul, ← pow_add, Nat.add_sub_cancel' hk, hQ, sub_self]
      exact sub_eq_zero.mp (nsmul_pow_eq_zero_of_nsmul_eq_zero htors (M - k) _ hsub)
    · rintro ⟨Q, rfl⟩
      refine ⟨Q, ?_⟩
      rw [← mul_nsmul, ← pow_add, Nat.add_sub_cancel' hk]
  have hnot_m1_m1 : ¬ (m + 1) ≤ divExp p (m + 1) (E.kummerMap (p ^ (m + 1)) hm1 y) := by
    rw [hchar hm1 le_rfl]; push Not; exact hy
  have hnot_m1_N : ¬ (m + 1) ≤ divExp p N (E.kummerMap (p ^ N) hN' y) := by
    rw [hchar hN' hN]; push Not; exact hy
  have hd1 : divExp p (m + 1) (E.kummerMap (p ^ (m + 1)) hm1 y) ≤ m := by omega
  have hd2 : divExp p N (E.kummerMap (p ^ N) hN' y) ≤ m := by omega
  refine ⟨le_antisymm ?_ ?_, hd1⟩
  · exact (hchar hm1 (by omega)).mpr ((hchar hN' (by omega)).mp le_rfl)
  · exact (hchar hN' (by omega)).mpr ((hchar hm1 (by omega)).mp le_rfl)

/-- Core depth-`n` Selmer divisibility bounds for every `n ≥ m + 1`:
1. `Nat.card ((W⁄K).selmerGroup _ (p ^ n)) ∣ p ^ (n + 2 * m)`,
2. when `ε = -1`, `Nat.card (W.selmerGroup _ (p ^ n)) ∣ p ^ (2 * m)`. -/
theorem kolyvagin_deep_selmer_bounds_of_vanishing (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), ∀ N : ℕ, DescentClassesVanishAt W (p ^ N) w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK)
    {n : ℕ} (hn : m + 1 ≤ n) :
    Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) ∣ p ^ (n + 2 * m) ∧
      (ε = -1 → Nat.card (W.selmerGroup (placeEmb (K := ℚ)) (p ^ n)) ∣ p ^ (2 * m)) := by
  have htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0 :=
    torsion_over_K_eq_zero hK hp2 h2
  have hm1 : IsUnit ((p ^ (m + 1) : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero (m + 1) hp.out.ne_zero)).isUnit
  set d₀ := divExp p (m + 1) ((W⁄K).kummerMap (p ^ (m + 1)) hm1 yK)
  set N := n + d₀
  have hN_ge : m + 1 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have ⟨hdN, hd0_le⟩ := divExp_kummerMap_eq_const (W⁄K) htorsK h5 hN_ge
  have h2d : 2 * d₀ < N := by omega
  obtain ⟨τ, -, hτ, hτ2, hτne⟩ := exists_complexConj_pow_of_isTotallyComplex σ₀ W p hp2 N
  have hArg := kolyvaginDeepArgument_of_ringClass hK hdiscr σ₀ W hp2 hN1 (fun w ↦ hloc w N)
    h2 hB₁ hε pts hτ hτ2 hτne
  let H := deepHeegnerSystem hK hdiscr hp2 hN1 pts
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
  have hmN : IsUnit ((p ^ N : ℕ) : K) :=
    (Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)).isUnit
  let hAN : ∀ (t : Finset (KolyvaginPlacePowAway K W p N B₁)),
      ∀ a : ((W⁄K)⁄(ringClassFieldOf K
        (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN1))))).toAffine.Point,
        p ^ N • a = 0 → a = 0 :=
    fun t a ha ↦ nsmul_pow_eq_zero_of_nsmul_eq_zero
      (torsion_eq_zero_of_isAbelianGalois hp2 hK h2 hpK
        (ringClassFieldOf K (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hN1))))) N a ha
  have hκ0 : H.kappa hAN hmN ∅ = (W⁄K).kummerMap (p ^ N) hmN yK :=
    H.kappa_empty_eq_kummerMap hAN hmN (deepHeegnerSystem_basePointCoeff_yK hK hdiscr hp2 hN1 pts)
  have hdiv_κ0 : divExp p N (H.kappa hAN hmN ∅) = d₀ := by rw [hκ0]; exact hdN
  have hNsub : N - d₀ = n := by omega
  have hlen := hArg.lenExp_selmer_le (by rw [hdiv_κ0]; exact h2d)
  rw [hdiv_κ0, hNsub] at hlen
  have hcardK : Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) ∣ p ^ (n + 2 * m) := by
    have heq : Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) =
        Nat.card (selmerSpacePow (K := K) W p n) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ (AddSubgroup.mem_toZModSubmodule (p ^ n)).symm)
    rw [heq, natCard_eq_pow_lenExp_zmod (p := p) (N := n) (selmerSpacePow (K := K) W p n)]
    exact Nat.pow_dvd_pow p (by omega)
  refine ⟨hcardK, fun hε_neg ↦ ?_⟩
  have hmaster := hArg.lenExp_strictSelmer_le_of_divExp d₀ ∅ hdiv_κ0 h2d
  dsimp only at hmaster
  have hsign0 : ((KolyvaginDeepArgument.signInt (P := KolyvaginPlacePowAway K W p N B₁) ε ∅ : ℤ) :
      ZMod (p ^ N)) = (-1 : ZMod (p ^ N)) := by
    simp [KolyvaginDeepArgument.signInt, hε_neg]
  rw [hsign0, neg_neg, hNsub] at hmaster
  set Spos := KolyvaginDeepArgument.strictEigen (p := p) (N := N)
    (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
    (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
    (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
    (fun ℓ : KolyvaginPlacePowAway K W p N B₁ ↦ locAtPow W p N ℓ.1) ∅ n (-1)
  set Sneg := KolyvaginDeepArgument.strictEigen (p := p) (N := N)
    (H := fun M ↦ H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff (p ^ M)))
    (V := fun M (ℓ : KolyvaginPlacePowAway K W p N B₁) ↦ LocalH1Pow W p M ℓ.1)
    (selmerSpacePow (K := K) W p N) (globalConjPow σ₀ W p N τ)
    (fun ℓ : KolyvaginPlacePowAway K W p N B₁ ↦ locAtPow W p N ℓ.1) ∅ n 1
  have : Finite Spos := Finite.of_injective
    (fun x : Spos ↦ (⟨x.1, x.2.1⟩ : selmerSpacePow (K := K) W p N))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : selmerSpacePow (K := K) W p N ↦ z.1) h))
  have : Finite Sneg := Finite.of_injective
    (fun x : Sneg ↦ (⟨x.1, x.2.1⟩ : selmerSpacePow (K := K) W p N))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : selmerSpacePow (K := K) W p N ↦ z.1) h))
  have hexp_le := expExp_le_lenExp (p := p) (N := N) Spos
  have hlen_Sneg : lenExp p Sneg ≤ 2 * m := by
    change lenExp p Spos + lenExp p Sneg ≤ expExp p Spos + 2 * d₀ at hmaster
    omega
  have hnN : n ≤ N := by omega
  let φ : W.selmerGroup (placeEmb (K := ℚ)) (p ^ n) →+ Sneg :=
    { toFun := fun x ↦
        ⟨h1PowIncl (W⁄K) hnN (W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ n) x.1), by
          refine ⟨(h1PowIncl_mem_selmerSpacePow_iff hnN _).mp
              ((AddSubgroup.mem_toZModSubmodule (p ^ n)).mpr
                (torsionRes_sepEquiv_mem_selmerGroup_pow σ₀ W (p ^ n) x.2)),
            by rw [← map_nsmul, pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n), map_zero],
            ?_, fun _ hq ↦ absurd hq (Finset.notMem_empty _)⟩
          change globalConjPow σ₀ W p N τ _ = (1 : ZMod (p ^ N)) • _
          rw [one_smul]
          change galoisConj ℚ K σ₀ W (p ^ N) τ (h1PowIncl (W⁄K) hnN _) = _
          rw [galoisConj_h1PowIncl σ₀ W hnN τ, galoisConj_torsionRes_sepEquiv σ₀ W (p ^ n) τ x.1]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp) }
  have hφ_inj : Function.Injective φ := fun _ _ hab ↦
    Subtype.ext (torsionRes_sepEquiv_injective_pow hK σ₀ W hp2 n
      (h1PowIncl_injective_of_torsion_eq_zero (W⁄K) hnN htorsK (congrArg Subtype.val hab)))
  have hcard_dvd := natCard_dvd_of_injective_hom φ hφ_inj
  rw [natCard_eq_pow_lenExp_zmod (p := p) (N := N) Sneg] at hcard_dvd
  exact hcard_dvd.trans (Nat.pow_dvd_pow p hlen_Sneg)

/-- **Kolyvagin's depth-`n` theorem over `K`** (from `DescentClassesVanishAt W (p ^ N) w` at every
place `w` and every `N`): under `y_K ∉ p ^ (m + 1) • E(K)`,
1. `rank E(K) = 1`,
2. `Sel_{p^∞}(E/K)` has corank `1` (`#Sel_{p^n}(E/K) = p^n · #Ш(E/K)[p^n]` for every `n`),
3. `#Ш(E/K)[p^n] ∣ p ^ (2 * m)` for every `n`. -/
theorem kolyvagin_deep_over_K_of_vanishing (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), ∀ N : ℕ, DescentClassesVanishAt W (p ^ N) w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ (W⁄K).toAffine.Point = 1 ∧
      (∀ n : ℕ, Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) =
        p ^ n * Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n))) ∧
      (∀ n : ℕ, Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * m)) := by
  have htorsK : ∀ Q : (W⁄K).toAffine.Point, p • Q = 0 → Q = 0 :=
    torsion_over_K_eq_zero hK hp2 h2
  have hr_pos : 1 ≤ Module.finrank ℤ (W⁄K).toAffine.Point := by
    by_contra hr0
    have hr : Module.finrank ℤ (W⁄K).toAffine.Point = 0 := by omega
    have : AddGroup.FG (W⁄K).toAffine.Point :=
      WeierstrassCurve.Affine.fg_point_of_numberField (W := (W⁄K).toAffine)
    have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.out.ne_zero⟩
    have hidx := AddSubgroup.index_range_nsmul_of_fg (W⁄K).toAffine.Point (p ^ (m + 1))
    have hker : (nsmulAddMonoidHom (α := (W⁄K).toAffine.Point) (p ^ (m + 1))).ker = ⊥ := by
      rw [AddSubgroup.eq_bot_iff_forall]
      intro Q hQ
      exact nsmul_pow_eq_zero_of_nsmul_eq_zero htorsK (m + 1) Q (AddMonoidHom.mem_ker.mp hQ)
    rw [hker, AddSubgroup.card_bot, mul_one, hr, pow_zero] at hidx
    have hsub : Subsingleton ((W⁄K).toAffine.Point ⧸
        (nsmulAddMonoidHom (α := (W⁄K).toAffine.Point) (p ^ (m + 1))).range) :=
      (Nat.card_eq_one_iff_unique.mp hidx).1
    have hmem : yK ∈ (nsmulAddMonoidHom (α := (W⁄K).toAffine.Point) (p ^ (m + 1))).range :=
      (QuotientAddGroup.eq_zero_iff yK).mp (Subsingleton.elim _ 0)
    obtain ⟨Q, hQ⟩ := hmem
    exact h5 Q hQ
  have hr_le : Module.finrank ℤ (W⁄K).toAffine.Point ≤ 1 := by
    set n₀ := 2 * m + 1 with hn₀
    have hbd := (kolyvagin_deep_selmer_bounds_of_vanishing hK hdiscr σ₀ W hp2 hloc h2 hB₁ hε pts h5
      (by omega : m + 1 ≤ n₀)).1
    rw [natCard_selmerGroup_pow_eq (W⁄K) htorsK n₀] at hbd
    have hpow_dvd : p ^ (n₀ * Module.finrank ℤ (W⁄K).toAffine.Point) ∣ p ^ (n₀ + 2 * m) :=
      (dvd_mul_right _ _).trans hbd
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hpow_dvd
    by_contra hgt
    have hr2 : 2 ≤ Module.finrank ℤ (W⁄K).toAffine.Point := by omega
    nlinarith
  have hr_eq : Module.finrank ℤ (W⁄K).toAffine.Point = 1 := le_antisymm hr_le hr_pos
  have hcorank : ∀ n : ℕ, Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) =
      p ^ n * Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) := fun n ↦ by
    have h := natCard_selmerGroup_pow_eq (W⁄K) htorsK n
    rwa [hr_eq, mul_one] at h
  have hsha_ge : ∀ {n : ℕ}, m + 1 ≤ n →
      Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * m) := fun {n} hn ↦ by
    have hbd := (kolyvagin_deep_selmer_bounds_of_vanishing hK hdiscr σ₀ W hp2 hloc h2 hB₁ hε pts h5
      hn).1
    rw [hcorank n] at hbd
    conv_rhs at hbd => rw [pow_add]
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos n)).mp hbd
  refine ⟨hr_eq, hcorank, fun n ↦ ?_⟩
  by_cases hn : m + 1 ≤ n
  · exact hsha_ge hn
  · have hle : AddSubgroup.torsionBy (W⁄K).sha (p ^ n) ≤
        AddSubgroup.torsionBy (W⁄K).sha (p ^ (m + 1)) := by
      intro x hx
      rw [← Nat.cast_pow, AddSubgroup.torsionBy.nsmul_iff] at hx ⊢
      rw [show m + 1 = n + (m + 1 - n) by omega, pow_add, mul_nsmul, hx, smul_zero]
    exact (natCard_dvd_of_injective_hom (AddSubgroup.inclusion hle)
      (AddSubgroup.inclusion_injective hle)).trans (hsha_ge le_rfl)

/-- **Kolyvagin's depth-`n` theorem over `K` under the single-prime local condition
`GoodOrVanishingAtPow`**. -/
theorem kolyvagin_deep_over_K (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood ε yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ (W⁄K).toAffine.Point = 1 ∧
      (∀ n : ℕ, Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) =
        p ^ n * Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n))) ∧
      (∀ n : ℕ, Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * m)) :=
  kolyvagin_deep_over_K_of_vanishing hK hdiscr σ₀ W hp2
    (fun w N ↦ descentClassesVanishAt_pow_of_goodOrVanishingAtPow hK W w (hloc w) N)
    h2 hB₁ hε pts h5

/-- **Kolyvagin's depth-`n` theorem over `K` from `(S3ₖ)` (`RingClassHeegnerPointsMulDeep`)**
with `(k : ZMod p) ≠ 0`. -/
theorem kolyvagin_deep_over_K_of_mul (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε k : ℤ} (hε : ε * ε = 1) (hk : (k : ZMod p) ≠ 0) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsMulDeep hK hdiscr σ₀ W p B₁ hgood ε k yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ (W⁄K).toAffine.Point = 1 ∧
      (∀ n : ℕ, Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) =
        p ^ n * Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n))) ∧
      (∀ n : ℕ, Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p ^ n)) ∣ p ^ (2 * m)) :=
  kolyvagin_deep_over_K hK hdiscr σ₀ W hp2 hloc h2 hB₁ hε pts.toRingClassHeegnerPointsDeep
    (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk h5)

/-- **Descent to `ℚ` for sign `ε = -1` (rank 0)**:
`rank E(ℚ) = 0` and `∀ n, #Ш(E/ℚ)[p^n] ∣ p ^ (2 * m)`. -/
theorem kolyvagin_deep_over_rat_of_sign_neg_one_of_vanishing (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), ∀ N : ℕ, DescentClassesVanishAt W (p ^ N) w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood (-1) yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 0 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m) := by
  have htorsQ : ∀ Q : W.toAffine.Point, p • Q = 0 → Q = 0 :=
    torsion_over_rat_eq_zero W hp2 h2
  have hselQ_ge : ∀ {n : ℕ}, m + 1 ≤ n →
      Nat.card (W.selmerGroup (placeEmb (K := ℚ)) (p ^ n)) ∣ p ^ (2 * m) := fun {n} hn ↦
    (kolyvagin_deep_selmer_bounds_of_vanishing hK hdiscr σ₀ W hp2 hloc h2 hB₁ (by norm_num)
      pts h5 hn).2 rfl
  have hrQ : Module.finrank ℤ W.toAffine.Point = 0 := by
    set n₀ := 2 * m + 1 with hn₀
    have hbd := hselQ_ge (by omega : m + 1 ≤ n₀)
    rw [natCard_selmerGroup_pow_eq W htorsQ n₀] at hbd
    have hpow := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp ((dvd_mul_right _ _).trans hbd)
    by_contra hne
    have h1 : 1 ≤ Module.finrank ℤ W.toAffine.Point := Nat.pos_of_ne_zero hne
    nlinarith
  refine ⟨hrQ, fun n ↦ ?_⟩
  by_cases hn : m + 1 ≤ n
  · have hbd := hselQ_ge hn
    rw [natCard_selmerGroup_pow_eq W htorsQ n, hrQ, mul_zero, pow_zero, one_mul] at hbd
    exact hbd
  · have hle : AddSubgroup.torsionBy W.sha (p ^ n) ≤
        AddSubgroup.torsionBy W.sha (p ^ (m + 1)) := by
      intro x hx
      rw [← Nat.cast_pow, AddSubgroup.torsionBy.nsmul_iff] at hx ⊢
      rw [show m + 1 = n + (m + 1 - n) by omega, pow_add, mul_nsmul, hx, smul_zero]
    have hbd_m1 := hselQ_ge le_rfl
    rw [natCard_selmerGroup_pow_eq W htorsQ (m + 1), hrQ, mul_zero, pow_zero, one_mul] at hbd_m1
    exact (natCard_dvd_of_injective_hom (AddSubgroup.inclusion hle)
      (AddSubgroup.inclusion_injective hle)).trans hbd_m1

/-- **Descent to `ℚ` for sign `ε = -1` under `GoodOrVanishingAtPow`**. -/
theorem kolyvagin_deep_over_rat_of_sign_neg_one (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood (-1) yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 0 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m) :=
  kolyvagin_deep_over_rat_of_sign_neg_one_of_vanishing hK hdiscr σ₀ W hp2
    (fun w N ↦ descentClassesVanishAt_pow_of_goodOrVanishingAtPow hK W w (hloc w) N)
    h2 hB₁ pts h5

/-- **Descent to `ℚ` for sign `ε = -1` from `(S3ₖ)` (`RingClassHeegnerPointsMulDeep`)**. -/
theorem kolyvagin_deep_over_rat_of_sign_neg_one_of_mul (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {k : ℤ} (hk : (k : ZMod p) ≠ 0) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsMulDeep hK hdiscr σ₀ W p B₁ hgood (-1) k yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 0 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m) :=
  kolyvagin_deep_over_rat_of_sign_neg_one hK hdiscr σ₀ W hp2 hloc h2 hB₁
    pts.toRingClassHeegnerPointsDeep (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk h5)

/-- **Descent to `ℚ` for sign `ε = +1` (rank 1)**:
`rank E(ℚ) = 1` and `∀ n, #Ш(E/ℚ)[p^n] ∣ p ^ (2 * m)`. -/
theorem kolyvagin_deep_over_rat_of_sign_one_of_vanishing (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), ∀ N : ℕ, DescentClassesVanishAt W (p ^ N) w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood 1 yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 1 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m) := by
  have ⟨hrK, hcorankK, hshaK⟩ :=
    kolyvagin_deep_over_K_of_vanishing hK hdiscr σ₀ W hp2 hloc h2 hB₁ (by norm_num) pts h5
  have htorsQ : ∀ Q : W.toAffine.Point, p • Q = 0 → Q = 0 :=
    torsion_over_rat_eq_zero W hp2 h2
  have hsel_dvd : ∀ n : ℕ,
      Nat.card (W.selmerGroup (placeEmb (K := ℚ)) (p ^ n)) ∣
        Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n)) := fun n ↦ by
    let res : W.selmerGroup (placeEmb (K := ℚ)) (p ^ n) →+
        (W⁄K).selmerGroup (placeEmb (K := K)) (p ^ n) :=
      { toFun := fun x ↦ ⟨W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ n) x.1,
          torsionRes_sepEquiv_mem_selmerGroup_pow σ₀ W (p ^ n) x.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b ↦ Subtype.ext (map_add _ _ _) }
    exact natCard_dvd_of_injective_hom res fun _ _ h ↦
      Subtype.ext (torsionRes_sepEquiv_injective_pow hK σ₀ W hp2 n (congrArg Subtype.val h))
  have hrQ_le : Module.finrank ℤ W.toAffine.Point ≤ 1 := by
    set n₀ := 2 * m + 1 with hn₀
    have hbd : Nat.card (W.selmerGroup (placeEmb (K := ℚ)) (p ^ n₀)) ∣ p ^ (n₀ + 2 * m) :=
      (hsel_dvd n₀).trans (by
        rw [hcorankK n₀]
        conv_rhs => rw [pow_add]
        exact Nat.mul_dvd_mul_left (p ^ n₀) (hshaK n₀))
    rw [natCard_selmerGroup_pow_eq W htorsQ n₀] at hbd
    have hpow := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp ((dvd_mul_right _ _).trans hbd)
    by_contra hgt
    have hr2 : 2 ≤ Module.finrank ℤ W.toAffine.Point := by omega
    nlinarith
  have hrQ_pos : 1 ≤ Module.finrank ℤ W.toAffine.Point := by
    have hm1_pos : 1 ≤ m + 1 := Nat.succ_pos m
    have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
    have hm1Q : IsUnit ((p ^ (m + 1) : ℕ) : ℚ) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero (m + 1) hp.out.ne_zero)).isUnit
    have hm1K : IsUnit ((p ^ (m + 1) : ℕ) : K) :=
      (Nat.cast_ne_zero.mpr (pow_ne_zero (m + 1) hp.out.ne_zero)).isUnit
    obtain ⟨τ, -, hτ, -, -⟩ := exists_complexConj_pow_of_isTotallyComplex σ₀ W p hp2 (m + 1)
    let H := deepHeegnerSystem hK hdiscr hp2 hm1_pos pts
    let C := deepHeegnerConj hK hdiscr hp2 hm1_pos h2 pts hτ
    let hA : ∀ (t : Finset (KolyvaginPlacePowAway K W p (m + 1) B₁)),
        ∀ a : ((W⁄K)⁄(ringClassFieldOf K
          (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hm1_pos))))).toAffine.Point,
          p ^ (m + 1) • a = 0 → a = 0 :=
      fun t a ha ↦ nsmul_pow_eq_zero_of_nsmul_eq_zero
        (torsion_eq_zero_of_isAbelianGalois hp2 hK h2 hpK
          (ringClassFieldOf K (kolyvaginConductor (t.map (kolyvaginPlacePowAwayEmb hm1_pos)))))
        (m + 1) a ha
    have hκ0 : H.kappa hA hm1K ∅ = (W⁄K).kummerMap (p ^ (m + 1)) hm1K yK :=
      H.kappa_empty_eq_kummerMap hA hm1K
        (deepHeegnerSystem_basePointCoeff_yK hK hdiscr hp2 hm1_pos pts)
    have hconj : galoisConj ℚ K σ₀ W (p ^ (m + 1)) τ ((W⁄K).kummerMap (p ^ (m + 1)) hm1K yK) =
        (W⁄K).kummerMap (p ^ (m + 1)) hm1K yK := by
      rw [← hκ0, C.galoisConj_kappa hA hm1K ∅, Finset.card_empty, pow_zero, mul_one, one_zsmul]
    have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    let e₀ : K ≃ₐ[ℚ] σ₀.fieldRange := AlgEquiv.ofInjectiveField σ₀
    let σ : K ≃ₐ[ℚ] K := e₀.trans ((AlgEquiv.restrictNormal τ σ₀.fieldRange).trans e₀.symm)
    have hσ_ne : σ ≠ 1 := by
      intro h1'
      apply hτ
      rw [IntermediateField.mem_fixingSubgroup_iff]
      rintro _ ⟨x, rfl⟩
      have h := congrArg (fun f : K ≃ₐ[ℚ] K ↦ (e₀ (f x) : SeparableClosure ℚ)) h1'
      simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.one_apply] at h
      exact (AlgEquiv.restrictNormal_commutes τ σ₀.fieldRange (e₀ x)).symm.trans h
    have hinv : Affine.Point.map σ.toAlgHom (yK + Affine.Point.map σ.toAlgHom yK) =
        yK + Affine.Point.map σ.toAlgHom yK := by
      rw [map_add, TauTrack.Index11.map_map_of_quadratic, add_comm]
    obtain ⟨yQ', hyQ'⟩ := Affine.Point.exists_baseChange_eq_of_map_eq K hσ_ne hinv
    have hWself : W⁄ℚ = W := W.map_id
    let yQ : W.toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hWself yQ'
    have hyQ : W.toAffine.pointMap K yQ = yK + Affine.Point.map σ.toAlgHom yK := by
      rw [← hyQ']
      rcases yQ' with _ | ⟨x, y, hxy⟩
      · change W.toAffine.pointMap K (AddEquiv.cast _ 0) = _
        rw [map_zero, map_zero, ← Affine.Point.zero_def, map_zero]
      · simp only [yQ, AddEquiv.cast_apply, Affine.Point.cast_some hWself]; rfl
    have hres_yQ : W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom (p ^ (m + 1))
        (W.kummerMap (p ^ (m + 1)) hm1Q yQ) =
        2 • (W⁄K).kummerMap (p ^ (m + 1)) hm1K yK := by
      rw [W.torsionRes_kummerMap (sepEquiv ℚ K σ₀).toAlgHom hm1Q yQ, hyQ, map_add,
        ← galoisConj_kummerMap_eq_map_pow σ₀ W hm1K τ yK, hconj, two_nsmul]
    have hκ_ne : (W⁄K).kummerMap (p ^ (m + 1)) hm1K yK ≠ 0 := by
      rw [Ne, WeierstrassCurve.kummerMap_eq_zero_iff hm1K, not_exists]; exact h5
    have h2κ_ne : 2 • (W⁄K).kummerMap (p ^ (m + 1)) hm1K yK ≠ 0 := by
      intro h0
      have hcop : Nat.Coprime 2 (p ^ (m + 1)) :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h).symm).pow_right (m + 1)
      have hord : addOrderOf ((W⁄K).kummerMap (p ^ (m + 1)) hm1K yK) ∣
          Nat.gcd 2 (p ^ (m + 1)) :=
        Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h0)
          (addOrderOf_dvd_of_nsmul_eq_zero
            (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m + 1) _))
      rw [hcop, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at hord
      exact hκ_ne hord
    have hyQ_ndiv : ∀ Q : W.toAffine.Point, p ^ (m + 1) • Q ≠ yQ := by
      rw [← not_exists, ← WeierstrassCurve.kummerMap_eq_zero_iff hm1Q]
      intro h0
      rw [h0, map_zero] at hres_yQ
      exact h2κ_ne hres_yQ.symm
    by_contra hr0
    have hr : Module.finrank ℤ W.toAffine.Point = 0 := by omega
    have : AddGroup.FG W.toAffine.Point :=
      WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine)
    have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero (m + 1) hp.out.ne_zero⟩
    have hidx := AddSubgroup.index_range_nsmul_of_fg W.toAffine.Point (p ^ (m + 1))
    have hker : (nsmulAddMonoidHom (α := W.toAffine.Point) (p ^ (m + 1))).ker = ⊥ := by
      rw [AddSubgroup.eq_bot_iff_forall]
      intro Q hQ
      exact nsmul_pow_eq_zero_of_nsmul_eq_zero htorsQ (m + 1) Q (AddMonoidHom.mem_ker.mp hQ)
    rw [hker, AddSubgroup.card_bot, mul_one, hr, pow_zero] at hidx
    have hsub : Subsingleton (W.toAffine.Point ⧸
        (nsmulAddMonoidHom (α := W.toAffine.Point) (p ^ (m + 1))).range) :=
      (Nat.card_eq_one_iff_unique.mp hidx).1
    have hmem : yQ ∈ (nsmulAddMonoidHom (α := W.toAffine.Point) (p ^ (m + 1))).range :=
      (QuotientAddGroup.eq_zero_iff yQ).mp (Subsingleton.elim _ 0)
    obtain ⟨Q, hQ⟩ := hmem
    exact hyQ_ndiv Q hQ
  have hrQ : Module.finrank ℤ W.toAffine.Point = 1 := le_antisymm hrQ_le hrQ_pos
  refine ⟨hrQ, fun n ↦ ?_⟩
  have hdvd := hsel_dvd n
  rw [natCard_selmerGroup_pow_eq W htorsQ n, hrQ, mul_one, hcorankK n] at hdvd
  exact ((Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos n)).mp hdvd).trans (hshaK n)

/-- **Descent to `ℚ` for sign `ε = +1` under `GoodOrVanishingAtPow`**. -/
theorem kolyvagin_deep_over_rat_of_sign_one (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hdiscr σ₀ W p B₁ hgood 1 yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 1 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m) :=
  kolyvagin_deep_over_rat_of_sign_one_of_vanishing hK hdiscr σ₀ W hp2
    (fun w N ↦ descentClassesVanishAt_pow_of_goodOrVanishingAtPow hK W w (hloc w) N)
    h2 hB₁ pts h5

/-- **Descent to `ℚ` for sign `ε = +1` from `(S3ₖ)` (`RingClassHeegnerPointsMulDeep`)**. -/
theorem kolyvagin_deep_over_rat_of_sign_one_of_mul (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAtPow W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {k : ℤ} (hk : (k : ZMod p) ≠ 0) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsMulDeep hK hdiscr σ₀ W p B₁ hgood 1 k yK)
    {m : ℕ} (h5 : ∀ Q : (W⁄K).toAffine.Point, p ^ (m + 1) • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 1 ∧
      ∀ n : ℕ, Nat.card (AddSubgroup.torsionBy W.sha (p ^ n)) ∣ p ^ (2 * m) :=
  kolyvagin_deep_over_rat_of_sign_one hK hdiscr σ₀ W hp2 hloc h2 hB₁
    pts.toRingClassHeegnerPointsDeep (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk h5)

end DepthNMain

end TauTrack.KolyvaginDeep
