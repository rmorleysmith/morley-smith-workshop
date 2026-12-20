module

public import Batteries.Tactic.OpenPrivate
public import TauTrack.LocalTamagawa.DescentVanishing
import all Mathlib.Algebra.Algebra.Subalgebra.Basic
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Field.Subfield.Basic
import all Mathlib.Algebra.Group.Equiv.Defs
import all Mathlib.Algebra.Group.Units.Defs
import all Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.FieldTheory.Galois.Basic
import all Mathlib.FieldTheory.IntermediateField.Basic
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.FieldTheory.Normal.Defs
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import all Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import all Mathlib.SetTheory.Cardinal.Finite
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Galois
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.GaloisCohomology.Kummer
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.RingTheory.Spectrum.Prime.Point
import all TauTrack.Kolyvagin.Conjugation
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.KolyvaginSystem
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RhoBar
import all TauTrack.Kolyvagin.RingClassDihedral
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.SelmerSystem
import all TauTrack.Kolyvagin.UnramifiedEvaluation
import all TauTrack.S54.Gauss32
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Complex
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Real
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Translation
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Unimodular
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Cover
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.NumberTheory.NumberField.Global.Places.Height
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-!
# Kolyvagin's theorem with the local condition at every place

`Kolyvagin.kolyvagin_selmer_eq_span_of_local` (`Kolyvagin/Main.lean`) takes the local condition
`DescentClassesVanishAt W p w` at the places above `p`, and at every other place either good
reduction or `E(K_w)[p] = 0`. Both alternatives are instances of `DescentClassesVanishAt`
(`Kolyvagin.descentClassesVanishAt_of_good`, `descentClassesVanishAt_of_localTorsion`), and so is
split multiplicative reduction with `p ∤ c_w` (`descentClassesVanishAt_of_splitMultiplicative`).
This file states Kolyvagin's theorem with the single hypothesis `DescentClassesVanishAt W p w` at
every finite place `w` of `K`, which is Kolyvagin's local condition in the form recalled by Gross
(*Kolyvagin's work on modular elliptic curves*, 1991): the descent classes are locally
trivial at every place prime to the conductor, and at a bad place the obstruction is the
`p`-part of the Tamagawa number.

The proofs follow `Kolyvagin/Main.lean`, with the Selmer condition at a place `w` outside the
Kolyvagin primes taken from the vanishing of the local class of `D.Q` in every case. The
restricted Heegner systems of `Main.lean` (`restrictedHeegnerSystem`, `restrictedHeegnerConj`) are reused.

## Main results

* `kolyvagin_selmer_eq_span_of_vanishing`: `Sel_p(E/K) = 𝔽_p · κ(y_K)`.
* `kolyvagin_rank_and_sha_over_K_of_vanishing`: `rank E(K) = 1` and `Ш(E/K)[p] = 0`.
* `kolyvagin_over_rat_of_sign_neg_one_of_vanishing`: for `ε = −1`, `rank E(ℚ) = 0` and
  `Ш(E/ℚ)[p] = 0`.
* `kolyvagin_over_rat_of_sign_one_of_vanishing`: for `ε = +1`, `rank E(ℚ) = 1` and
  `Ш(E/ℚ)[p] = 0`.
* `kolyvagin_*_of_good_or_vanishing`: the same with the hypothesis at every `w` in the form
  "good reduction, or `w ∤ p` and `E(K_w)[p] = 0`, or `DescentClassesVanishAt W p w`".
-/

@[expose] public section

namespace TauTrack.LocalTamagawa

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields TauCeti.Multiquadratic MonoidAlgebra IsDedekindDomain
  IsLocalRing NumberField ValuativeRel TauTrack.Kolyvagin
open scoped AdicCompletionExtension NumberField

section Selmer

open scoped Classical

/-- **Kolyvagin's Theorem K1 (Selmer bound over `K`) with the local condition at every place.**
Let `K/ℚ` be imaginary quadratic with `discr K ∉ {−4, −3}`, `p` an odd prime with `ρ̄_{E,p}`
surjective, and `y_K` a Heegner point with sign `ε` (`ε² = 1`) and `y_K ∉ p E(K)`. If
`DescentClassesVanishAt W p w` holds at every finite place `w` of `K`, then
`Sel_p(E/K) = 𝔽_p · κ(y_K)`. -/
theorem kolyvagin_selmer_eq_span_of_vanishing {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    selmerSpace (W⁄K) p = Submodule.span (ZMod p)
      {(W⁄K).kummerMap p (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit yK} := by
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  obtain ⟨τ, -, hτ, hτ2, hτne⟩ := exists_complexConj_of_isTotallyComplex σ₀ W p hp2
  let hA := fun {s₀ : Finset (KolyvaginPlaceAway K W p B₁)}
      (t : Finset {q : KolyvaginPlaceAway K W p B₁ // q ∈ s₀}) a ha =>
    torsion_eq_zero_of_isAbelianGalois hp2 hK h2 hpK
      (ringClassFieldOf K (kolyvaginConductor (t.map ⟨Subtype.val, Subtype.val_injective⟩))) a ha
  let H₀ := restrictedHeegnerSystem hK hdiscr hp2 pts ∅ (by simp)
  let C₀ := restrictedHeegnerConj hK hdiscr hp2 h2 pts ∅ (by simp) hτ
  have hyK_eq : (W⁄K).basePointCoeff yK = (H₀.level ∅).incl (H₀.derivativePoint ∅) :=
    basePointCoeff_yK_eq_empty_derivative hK hdiscr hp2 pts
  have hκ₁_eq : H₀.kappa hA hpK ∅ = (W⁄K).kummerMap p hpK yK :=
    H₀.kappa_empty_eq_kummerMap hA hpK hyK_eq
  -- Local Selmer conditions away from `s₀.image (·.1.w)` for `H_{s₀}.kappa univ`: at every such
  -- place the local class of `D.Q` vanishes by `hloc`.
  have hsel_of : ∀ (s₀ : Finset (KolyvaginPlaceAway K W p B₁)) (hs₀ : s₀.card ≤ 2),
      IsSelmerAway (W⁄K) p ((s₀.image (fun ℓ => ℓ.1.w) : Finset _) : Set _)
        ((restrictedHeegnerSystem hK hdiscr hp2 pts s₀ hs₀).kappa hA hpK Finset.univ) := by
    intro s₀ hs₀
    let H := restrictedHeegnerSystem hK hdiscr hp2 pts s₀ hs₀
    refine H.isSelmerAway_kappa_of_classQ (W⁄K) hA hpK Finset.univ _
      (fun w => Or.inl (IsTotallyComplex.isComplex w)) fun w hw => ?_
    have huniv_map : (Finset.univ : Finset {q // q ∈ s₀}).map
        ⟨Subtype.val, Subtype.val_injective⟩ = s₀ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    have hw_ndvd : ¬ w.asIdeal ∣ Ideal.span {(kolyvaginConductor s₀ : 𝓞 K)} := by
      intro hdvd
      have hspan : Ideal.span {(kolyvaginConductor s₀ : 𝓞 K)} =
          ∏ ℓ ∈ s₀, ℓ.1.w.asIdeal := by
        rw [kolyvaginConductor, conductorOf, Nat.cast_prod, ← Ideal.prod_span_singleton]
        exact Finset.prod_congr rfl fun ℓ _ => (kolyvaginPlace_asIdeal_eq hK ℓ).symm
      rw [hspan] at hdvd
      have hmem_s : ∃ ℓ ∈ s₀, w.asIdeal ∣ ℓ.1.w.asIdeal := by
        have : ∀ s : Finset (KolyvaginPlaceAway K W p B₁),
            w.asIdeal ∣ ∏ ℓ ∈ s, ℓ.1.w.asIdeal → ∃ ℓ ∈ s, w.asIdeal ∣ ℓ.1.w.asIdeal := by
          intro s
          induction s using Finset.induction_on with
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
        exact this s₀ hdvd
      obtain ⟨ℓ, hℓ, hwℓ⟩ := hmem_s
      have heqw : w = ℓ.1.w := HeightOneSpectrum.ext
        (ℓ.1.w.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.dvd_iff_le.mp hwℓ)).symm
      exact hw (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ℓ, hℓ, heqw.symm⟩))
    left
    refine ⟨localization w, hloc w (kolyvaginConductor
      ((Finset.univ : Finset {q // q ∈ s₀}).map ⟨Subtype.val, Subtype.val_injective⟩)) ?_
      (H.descentDatum hA Finset.univ)⟩
    rw [huniv_map]
    exact hw_ndvd
  -- `κ₁`, `κ₂`, `κ₃` form a Kolyvagin family.
  let κ₁ := (W⁄K).kummerMap p hpK yK
  let κ₂ : KolyvaginPlaceAway K W p B₁ → H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p) :=
    fun ℓ => (restrictedHeegnerSystem hK hdiscr hp2 pts {ℓ} (by simp)).kappa hA hpK Finset.univ
  let κ₃ : KolyvaginPlaceAway K W p B₁ → KolyvaginPlaceAway K W p B₁ →
      H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff p) :=
    fun ℓ₁ ℓ₂ => if h : ℓ₁ = ℓ₂ then 0 else
      (restrictedHeegnerSystem hK hdiscr hp2 pts {ℓ₁, ℓ₂}
        (by rw [Finset.card_pair h])).kappa hA hpK Finset.univ
  have hfam : IsKolyvaginFamily σ₀ τ B₁ (ε : ZMod p) κ₁ κ₂ κ₃ :=
    { ε_mul_ε := by rw [← Int.cast_mul, hε, Int.cast_one]
      κ₁_mem := by
        dsimp only [κ₁]
        rw [← hκ₁_eq]
        exact H₀.kappa_empty_mem_selmerSpace (W⁄K) hA hpK
      κ₁_ne_zero := by
        dsimp only [κ₁]
        rw [← hκ₁_eq]
        exact (H₀.kappa_empty_ne_zero_iff hA hpK hyK_eq).mpr h5
      selmerAway₂ := fun ℓ => by simpa [κ₂] using hsel_of {ℓ} (by simp)
      selmerAway₃ := fun ℓ₁ ℓ₂ => by
        by_cases h : ℓ₁ = ℓ₂
        · simp only [κ₃, h, ↓reduceDIte]
          intro v _
          simp only [toPointH1, map_zero]
        · simp only [κ₃, h, ↓reduceDIte]
          simpa using hsel_of {ℓ₁, ℓ₂} (by rw [Finset.card_pair h])
      map_κ₁ := by
        change galoisConj ℚ K σ₀ W p τ ((W⁄K).kummerMap p hpK yK) =
          (ε : ZMod p) • (W⁄K).kummerMap p hpK yK
        rw [← hκ₁_eq, C₀.galoisConj_kappa hA hpK ∅, Finset.card_empty, pow_zero, mul_one,
          Int.cast_smul_eq_zsmul]
      map_κ₂ := fun ℓ => by
        change galoisConj ℚ K σ₀ W p τ (κ₂ ℓ) = (-(ε : ZMod p)) • κ₂ ℓ
        let C₁ := restrictedHeegnerConj hK hdiscr hp2 h2 pts {ℓ} (by simp) hτ
        have hcard1 : (Finset.univ : Finset {q // q ∈ ({ℓ} : Finset _)}).card = 1 := by
          rw [Finset.card_univ, Fintype.card_coe, Finset.card_singleton]
        rw [C₁.galoisConj_kappa hA hpK Finset.univ, hcard1, pow_one, mul_neg, mul_one,
          ← Int.cast_neg, Int.cast_smul_eq_zsmul]
      map_κ₃ := fun ℓ₁ ℓ₂ => by
        by_cases h : ℓ₁ = ℓ₂
        · simp only [κ₃, h, ↓reduceDIte, map_zero, smul_zero]
        · simp only [κ₃, h, ↓reduceDIte]
          change galoisConj ℚ K σ₀ W p τ
              ((restrictedHeegnerSystem hK hdiscr hp2 pts {ℓ₁, ℓ₂}
                (by rw [Finset.card_pair h])).kappa hA hpK Finset.univ) =
            (ε : ZMod p) •
              (restrictedHeegnerSystem hK hdiscr hp2 pts {ℓ₁, ℓ₂}
                (by rw [Finset.card_pair h])).kappa hA hpK Finset.univ
          let C₂ := restrictedHeegnerConj hK hdiscr hp2 h2 pts {ℓ₁, ℓ₂}
            (by rw [Finset.card_pair h]) hτ
          have hcard2 : (Finset.univ : Finset {q // q ∈ ({ℓ₁, ℓ₂} : Finset _)}).card = 2 := by
            rw [Finset.card_univ, Fintype.card_coe, Finset.card_pair h]
          rw [C₂.galoisConj_kappa hA hpK Finset.univ, hcard2]
          norm_num
          rw [Int.cast_smul_eq_zsmul]
      sing₂ := fun ℓ hne => by
        let q : {q // q ∈ ({ℓ} : Finset _)} := ⟨ℓ, Finset.mem_singleton_self ℓ⟩
        have heq0 : κ₁ = (restrictedHeegnerSystem hK hdiscr hp2 pts {ℓ} (by simp)).kappa hA hpK
            (Finset.univ.erase q) := by
          dsimp only [κ₁]
          rw [← hκ₁_eq]
          refine restrictedHeegnerSystem_kappa_eq hK hdiscr hp2 h2 pts ∅ {ℓ} (by simp) (by simp)
            ∅ (Finset.univ.erase q) ?_
          ext x
          simp only [Finset.map_empty, Finset.notMem_empty, Finset.mem_map, Finset.mem_erase,
            Finset.mem_univ, and_true, Function.Embedding.coeFn_mk, false_iff, not_exists, not_and]
          rintro ⟨a, ha⟩ hne' rfl
          exact hne' (Subtype.ext (Finset.mem_singleton.mp ha))
        rw [heq0] at hne
        exact restrictedHeegnerSystem_sing hK hdiscr hp2 h2 pts {ℓ} (by simp) q hne
      sing₃ := fun ℓ₁ ℓ₂ hne_ℓ hne => by
        simp only [κ₃, hne_ℓ, ↓reduceDIte]
        let q₂ : {q // q ∈ ({ℓ₁, ℓ₂} : Finset _)} := ⟨ℓ₂, by simp⟩
        have heq1 : κ₂ ℓ₁ = (restrictedHeegnerSystem hK hdiscr hp2 pts {ℓ₁, ℓ₂}
            (by rw [Finset.card_pair hne_ℓ])).kappa hA hpK (Finset.univ.erase q₂) := by
          refine restrictedHeegnerSystem_kappa_eq hK hdiscr hp2 h2 pts {ℓ₁} {ℓ₁, ℓ₂}
            (by simp) (by rw [Finset.card_pair hne_ℓ]) Finset.univ (Finset.univ.erase q₂) ?_
          ext x
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨⟨a, ha⟩, rfl⟩
            rcases Finset.mem_singleton.mp ha with rfl
            exact ⟨⟨a, by simp⟩, fun h => hne_ℓ (congrArg Subtype.val h), rfl⟩
          · rintro ⟨⟨a, ha⟩, hne', rfl⟩
            rcases Finset.mem_insert.mp ha with rfl | ha2
            · exact ⟨⟨a, Finset.mem_singleton_self a⟩, rfl⟩
            · exact absurd (Subtype.ext (Finset.mem_singleton.mp ha2)) hne'
        rw [heq1] at hne
        exact restrictedHeegnerSystem_sing hK hdiscr hp2 h2 pts {ℓ₁, ℓ₂}
          (by rw [Finset.card_pair hne_ℓ]) q₂ hne }
  exact selmerSpace_eq_span_of_isKolyvaginFamily σ₀ hK hp2 h2 hτ hτ2 hτne hB₁ hfam

/-- **Kolyvagin's Theorem K1 over `K` with the local condition at every place**:
`rank E(K) = 1` and `Ш(E/K)[p] = 0`. -/
theorem kolyvagin_rank_and_sha_over_K_of_vanishing {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ (W⁄K).toAffine.Point = 1 ∧ AddSubgroup.torsionBy (W⁄K).sha p = ⊥ := by
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  have hsel := kolyvagin_selmer_eq_span_of_vanishing hK hdiscr σ₀ W hp2 hloc h2 hB₁ hε pts h5
  have hκ : (W⁄K).kummerMap p hpK yK ≠ 0 := by
    rw [Ne, WeierstrassCurve.kummerMap_eq_zero_iff hpK, not_exists]
    exact h5
  have hcard := natCard_selmerGroup_eq_prime_of_selmerSpace_eq_span (W⁄K) hκ hsel
  exact rank_and_sha_of_card_selmerGroup_eq_prime (W⁄K)
    (torsion_over_K_eq_zero hK hp2 h2) hcard ⟨yK, h5⟩

end Selmer

section DescentToRat

open scoped Classical

/-- **Descent to `ℚ` for sign `ε = −1` with the local condition at every place**:
`Sel_p(E/ℚ) = 0`, hence `rank E(ℚ) = 0` and `Ш(E/ℚ)[p] = 0`. -/
theorem kolyvagin_over_rat_of_sign_neg_one_of_vanishing {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood (-1) yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 0 ∧ AddSubgroup.torsionBy W.sha p = ⊥ := by
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit
  obtain ⟨τ, -, hτ, -, -⟩ := exists_complexConj_of_isTotallyComplex σ₀ W p hp2
  have hsel := kolyvagin_selmer_eq_span_of_vanishing hK hdiscr σ₀ W hp2 hloc h2 hB₁
    (by norm_num) pts h5
  have hconj := galoisConj_kummerMap_yK hK hdiscr σ₀ W hp2 h2 pts hτ
  have hres_inj := torsionRes_sepEquiv_injective hK σ₀ W hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2z))
  have hbot : W.selmerGroup (placeEmb (K := ℚ)) p = ⊥ := by
    rw [AddSubgroup.eq_bot_iff_forall]
    intro x hx
    have hmem : W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom p x ∈
        Submodule.span (ZMod p) {(W⁄K).kummerMap p hpK yK} :=
      hsel ▸ torsionRes_sepEquiv_mem_selmerSpace σ₀ W ((AddSubgroup.mem_toZModSubmodule p).mpr hx)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hfix := galoisConj_torsionRes_sepEquiv σ₀ W p τ x
    rw [← hc] at hfix
    have hneg : galoisConj ℚ K σ₀ W p τ (c • (W⁄K).kummerMap p hpK yK) =
        -(c • (W⁄K).kummerMap p hpK yK) := by
      change (galoisConj ℚ K σ₀ W p τ).toZModLinearMap p (c • (W⁄K).kummerMap p hpK yK) = _
      rw [LinearMap.map_smul]
      change c • galoisConj ℚ K σ₀ W p τ ((W⁄K).kummerMap p hpK yK) = _
      rw [hconj, neg_one_zsmul, smul_neg]
    rw [hneg] at hfix
    have h20 : (2 : ZMod p) • (c • (W⁄K).kummerMap p hpK yK) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hfix]
      exact neg_add_cancel _
    have hc0 : c • (W⁄K).kummerMap p hpK yK = 0 := (smul_eq_zero.mp h20).resolve_left h2ne
    rw [hc] at hc0
    exact hres_inj (hc0.trans (map_zero _).symm)
  exact rank_zero_and_sha_of_card_selmerGroup_eq_one W (by rw [hbot, AddSubgroup.card_bot])

/-- **Descent to `ℚ` for sign `ε = +1` with the local condition at every place**:
`y_K + τ(y_K)` descends to `y_ℚ ∈ E(ℚ)` with `res κ(y_ℚ) = 2 κ(y_K) ≠ 0`, so `#Sel_p(E/ℚ) = p`,
`rank E(ℚ) = 1` and `Ш(E/ℚ)[p] = 0`. -/
theorem kolyvagin_over_rat_of_sign_one_of_vanishing {K : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K] (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hloc : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood 1 yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 1 ∧ AddSubgroup.torsionBy W.sha p = ⊥ := by
  have hp : p.Prime := Fact.out
  have hpQ : IsUnit (p : ℚ) := (Nat.cast_ne_zero.mpr hp.ne_zero).isUnit
  have hpK : IsUnit (p : K) := (Nat.cast_ne_zero.mpr hp.ne_zero).isUnit
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨τ, -, hτ, -, -⟩ := exists_complexConj_of_isTotallyComplex σ₀ W p hp2
  have hsel := kolyvagin_selmer_eq_span_of_vanishing hK hdiscr σ₀ W hp2 hloc h2 hB₁
    (by norm_num) pts h5
  have hconj := galoisConj_kummerMap_yK hK hdiscr σ₀ W hp2 h2 pts hτ
  rw [one_zsmul] at hconj
  have hκ_ne : (W⁄K).kummerMap p hpK yK ≠ 0 := by
    rw [Ne, WeierstrassCurve.kummerMap_eq_zero_iff hpK, not_exists]
    exact h5
  have hcardK := natCard_selmerGroup_eq_prime_of_selmerSpace_eq_span (W⁄K) hκ_ne hsel
  -- Descend `yK + σ(yK)` to `yQ ∈ E(ℚ)`.
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  let e₀ : K ≃ₐ[ℚ] σ₀.fieldRange := AlgEquiv.ofInjectiveField σ₀
  let σ : K ≃ₐ[ℚ] K := e₀.trans ((AlgEquiv.restrictNormal τ σ₀.fieldRange).trans e₀.symm)
  have hσ_ne : σ ≠ 1 := by
    intro h1'
    apply hτ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨x, rfl⟩
    have h := congrArg (fun f : K ≃ₐ[ℚ] K => (e₀ (f x) : SeparableClosure ℚ)) h1'
    simp only [σ, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.one_apply] at h
    exact (AlgEquiv.restrictNormal_commutes τ σ₀.fieldRange (e₀ x)).symm.trans h
  have hinv : Affine.Point.map σ.toAlgHom (yK + Affine.Point.map σ.toAlgHom yK) =
      yK + Affine.Point.map σ.toAlgHom yK := by
    rw [map_add, TauTrack.Index11.map_map_of_quadratic, add_comm]
  obtain ⟨yQ', hyQ'⟩ := Affine.Point.exists_baseChange_eq_of_map_eq K hσ_ne hinv
  have hWself : W⁄ℚ = W := W.map_id
  let yQ : W.toAffine.Point :=
    AddEquiv.cast (M := fun V : WeierstrassCurve ℚ => V.toAffine.Point) hWself yQ'
  have hyQ : W.toAffine.pointMap K yQ = yK + Affine.Point.map σ.toAlgHom yK := by
    rw [← hyQ']
    rcases yQ' with _ | ⟨x, y, hxy⟩
    · change W.toAffine.pointMap K (AddEquiv.cast _ 0) = _
      rw [map_zero, map_zero, ← Affine.Point.zero_def, map_zero]
    · simp only [yQ, AddEquiv.cast_apply, Affine.Point.cast_some hWself]
      rfl
  -- `res κ(y_ℚ) = 2 κ(y_K) ≠ 0`.
  have hres_yQ : W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom p (W.kummerMap p hpQ yQ) =
      (2 : ZMod p) • (W⁄K).kummerMap p hpK yK := by
    rw [W.torsionRes_kummerMap (sepEquiv ℚ K σ₀).toAlgHom hpQ yQ, hyQ, map_add,
      ← galoisConj_kummerMap_eq_map σ₀ W τ yK, hconj, two_smul]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2z))
  have hκQ_ne : W.kummerMap p hpQ yQ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hres_yQ
    exact hκ_ne ((smul_eq_zero.mp hres_yQ.symm).resolve_left h2ne)
  have hyQ_ndiv : ∀ Q : W.toAffine.Point, p • Q ≠ yQ := by
    rw [← not_exists, ← WeierstrassCurve.kummerMap_eq_zero_iff hpQ]
    exact hκQ_ne
  -- `#Sel_p(E/ℚ) = p`.
  have : Finite ((W⁄K).selmerGroup (placeEmb (K := K)) p) :=
    (W⁄K).finite_selmerGroup_place p (placeEmb (K := K))
  have : Finite (W.selmerGroup (placeEmb (K := ℚ)) p) :=
    W.finite_selmerGroup_place p (placeEmb (K := ℚ))
  have hle : Nat.card (W.selmerGroup (placeEmb (K := ℚ)) p) ≤ p := calc
    Nat.card (W.selmerGroup (placeEmb (K := ℚ)) p)
        ≤ Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) p) :=
      Nat.card_le_card_of_injective
        (fun x => ⟨W.torsionRes (sepEquiv ℚ K σ₀).toAlgHom p x.1,
          (AddSubgroup.mem_toZModSubmodule p).mp
            (torsionRes_sepEquiv_mem_selmerSpace σ₀ W
              ((AddSubgroup.mem_toZModSubmodule p).mpr x.2))⟩)
        fun x y h => Subtype.ext
          (torsionRes_sepEquiv_injective hK σ₀ W hp2 (congrArg Subtype.val h))
    _ = p := hcardK
  have hmemQ : W.kummerMap p hpQ yQ ∈ W.selmerGroup (placeEmb (K := ℚ)) p := by
    rw [mem_selmerGroup_iff, mem_shafarevichTateGroup_iff]
    intro v
    have hker : W.kummerMap p hpQ yQ ∈
        (explicitCoeff1 _ _ (W.torsionCoeffIncl p) continuous_of_discreteTopology).ker := by
      rw [← W.range_kummerMap p hpQ]; exact ⟨yQ, rfl⟩
    rw [AddMonoidHom.mem_ker.mp hker, map_zero]
  have hp_dvd : p ∣ Nat.card (W.selmerGroup (placeEmb (K := ℚ)) p) := by
    let cQ : W.selmerGroup (placeEmb (K := ℚ)) p := ⟨W.kummerMap p hpQ yQ, hmemQ⟩
    have hcQ_ne : cQ ≠ 0 := fun h => hκQ_ne (congrArg Subtype.val h)
    have hcQ_p : p • cQ = 0 := Subtype.ext <| by
      change p • W.kummerMap p hpQ yQ = 0
      rw [← map_nsmul, WeierstrassCurve.kummerMap_eq_zero_iff hpQ]
      exact ⟨yQ, rfl⟩
    have hord : addOrderOf cQ = p :=
      ((hp.dvd_iff_eq (AddMonoid.addOrderOf_eq_one_iff.not.mpr hcQ_ne)).mp
        (addOrderOf_dvd_of_nsmul_eq_zero hcQ_p)).symm
    simpa [hord] using addOrderOf_dvd_natCard cQ
  have hcardQ : Nat.card (W.selmerGroup (placeEmb (K := ℚ)) p) = p :=
    le_antisymm hle (Nat.le_of_dvd Nat.card_pos hp_dvd)
  have htorsQ : ∀ Q : W.toAffine.Point, p • Q = 0 → Q = 0 := fun Q hQ => by
    let eQ : (W⁄ℚ).toAffine.Point ≃+ W.toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve ℚ => V.toAffine.Point) hWself
    apply eQ.symm.injective
    rw [map_zero]
    apply Affine.Point.map_injective (W' := W.toAffine) (Algebra.ofId ℚ K)
    rw [map_zero]
    exact torsion_over_K_eq_zero hK hp2 h2 _
      (by rw [← map_nsmul, ← map_nsmul, hQ, map_zero, map_zero])
  exact rank_and_sha_of_card_selmerGroup_eq_prime W htorsQ hcardQ ⟨yQ, hyQ_ndiv⟩

end DescentToRat

section GoodOrVanishing

/-- The hypothesis of `kolyvagin_*_of_good_or_vanishing` at a place `w`: good reduction, or
`w ∤ p` and `E(K_w)[p] = 0`, or the local condition `DescentClassesVanishAt W p w`. -/
def GoodOrVanishingAt {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve ℚ) (p : ℕ)
    (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  (∃ (_ : IsIntegral 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))),
      (integralModel 𝒪[w.adicCompletion K] ((W⁄K)⁄(w.adicCompletion K))).IsElliptic) ∨
    ((p : 𝓀[w.adicCompletion K]) ≠ 0 ∧
      ∀ [DecidableEq (w.adicCompletion K)] (Q : ((W⁄K)⁄(w.adicCompletion K)).toAffine.Point),
        p • Q = 0 → Q = 0) ∨
    DescentClassesVanishAt W p w

/-- Each alternative of `GoodOrVanishingAt` gives the local condition. -/
theorem descentClassesVanishAt_of_goodOrVanishingAt {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (W : WeierstrassCurve ℚ) [W.IsElliptic] {p : ℕ}
    [Fact p.Prime] {w : HeightOneSpectrum (𝓞 K)} (h : GoodOrVanishingAt W p w) :
    DescentClassesVanishAt W p w :=
  descentClassesVanishAt_of_good_or_torsion_or_vanishing hK W w h

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
  (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
  {p : ℕ} [Fact p.Prime]

/-- **Kolyvagin's Theorem K1 (Selmer bound over `K`)** with the hypothesis at every finite place
`w`: good reduction, or `w ∤ p` and `E(K_w)[p] = 0`, or `DescentClassesVanishAt W p w`. -/
theorem kolyvagin_selmer_eq_span_of_good_or_vanishing (hp2 : p ≠ 2)
    (h3 : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAt W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    selmerSpace (W⁄K) p = Submodule.span (ZMod p)
      {(W⁄K).kummerMap p (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero).isUnit yK} :=
  kolyvagin_selmer_eq_span_of_vanishing hK hdiscr σ₀ W hp2
    (fun w => descentClassesVanishAt_of_goodOrVanishingAt hK W (h3 w)) h2 hB₁ hε pts h5

/-- **Kolyvagin's Theorem K1 over `K`** (`rank E(K) = 1`, `Ш(E/K)[p] = 0`) with the hypothesis
`GoodOrVanishingAt W p w` at every finite place. -/
theorem kolyvagin_rank_and_sha_over_K_of_good_or_vanishing (hp2 : p ≠ 2)
    (h3 : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAt W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {ε : ℤ} (hε : ε * ε = 1) {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ (W⁄K).toAffine.Point = 1 ∧ AddSubgroup.torsionBy (W⁄K).sha p = ⊥ :=
  kolyvagin_rank_and_sha_over_K_of_vanishing hK hdiscr σ₀ W hp2
    (fun w => descentClassesVanishAt_of_goodOrVanishingAt hK W (h3 w)) h2 hB₁ hε pts h5

/-- **Descent to `ℚ` for sign `ε = −1`** (`rank E(ℚ) = 0`, `Ш(E/ℚ)[p] = 0`) with the hypothesis
`GoodOrVanishingAt W p w` at every finite place. -/
theorem kolyvagin_over_rat_of_sign_neg_one_of_good_or_vanishing (hp2 : p ≠ 2)
    (h3 : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAt W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood (-1) yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 0 ∧ AddSubgroup.torsionBy W.sha p = ⊥ :=
  kolyvagin_over_rat_of_sign_neg_one_of_vanishing hK hdiscr σ₀ W hp2
    (fun w => descentClassesVanishAt_of_goodOrVanishingAt hK W (h3 w)) h2 hB₁ pts h5

/-- **Descent to `ℚ` for sign `ε = +1`** (`rank E(ℚ) = 1`, `Ш(E/ℚ)[p] = 0`) with the hypothesis
`GoodOrVanishingAt W p w` at every finite place. -/
theorem kolyvagin_over_rat_of_sign_one_of_good_or_vanishing (hp2 : p ≠ 2)
    (h3 : ∀ w : HeightOneSpectrum (𝓞 K), GoodOrVanishingAt W p w)
    (h2 : RhoBarSurjective W p)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v}
    {yK : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood 1 yK)
    (h5 : ∀ Q : (W⁄K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ W.toAffine.Point = 1 ∧ AddSubgroup.torsionBy W.sha p = ⊥ :=
  kolyvagin_over_rat_of_sign_one_of_vanishing hK hdiscr σ₀ W hp2
    (fun w => descentClassesVanishAt_of_goodOrVanishingAt hK W (h3 w)) h2 hB₁ pts h5

end GoodOrVanishing

end TauTrack.LocalTamagawa
