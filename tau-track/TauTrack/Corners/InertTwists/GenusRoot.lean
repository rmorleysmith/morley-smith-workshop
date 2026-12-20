/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Heegner.MainTheoremCM
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import all Mathlib.LinearAlgebra.FiniteDimensional.Defs
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import all TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import all TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.NumberTheory.NumberField.ResidueDegree
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauTrack.Kolyvagin.RingClassTower
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Determinant.Bird.Cert
import Mathlib.Tactic.Matrix.MulExpand
import Mathlib.Tactic.NormNum.LegendreSymbol
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.Chebotarev.Density.Cyclotomic
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.NormLeOneLipschitz
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Frobenius.FiberCount
import TauCeti.NumberTheory.NumberField.Global.Places.UnitPowerClasses
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.Index.PowerBasis
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.InfiniteGaloisAction
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.Countable
import TauCeti.RingTheory.DedekindDomain.Overring
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# The genus field needed for twisting

Generalize the Bauer argument of Corners/BSD99/SqrtNegThree from −3 over
ℚ(√−2) to a negative prime discriminant −q over any imaginary quadratic K.
Away from 2q, a degree-one prime splitting in K[q] has a generator a + qy. Its norm p is
a square modulo q, so −q is a square modulo p by reciprocity. Bauer's
theorem applied to K(√−q) and K[q] gives the inclusion, which persists at
every conductor divisible by q. See Cox, Primes of the Form x² + ny², §6.
-/

@[expose] public section

open NumberField IsDedekindDomain Polynomial
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Kolyvagin

noncomputable section

namespace TauTrack.Corners.InertTwists

namespace GenusRoot

section Residue

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {q : ℕ} [hq : Fact q.Prime]

omit [IsTotallyComplex K] in
private theorem norm_mod (hK : Module.finrank ℚ K = 2) (a : ℤ) (y : 𝓞 K) :
    (Algebra.norm ℤ ((a : 𝓞 K) + q * y) : ZMod q) = (a : ZMod q)^2 := by
  classical
  let b := RingOfIntegers.basis K
  let φ := Int.castRingHom (ZMod q)
  have ha : Algebra.norm ℤ (a : 𝓞 K) = a^2 := by
    simpa only [map_intCast, RingOfIntegers.rank, hK, eq_intCast] using
      (Algebra.norm_algebraMap (S := 𝓞 K) a)
  -- Modulo q, multiplication by a + qy has the same matrix as multiplication by a.
  have he : φ (Algebra.norm ℤ ((a : 𝓞 K) + q * y)) = φ (Algebra.norm ℤ (a : 𝓞 K)) := by
    rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b, RingHom.map_det,
      RingHom.map_det, map_add, map_mul, map_natCast, map_add, map_mul, map_natCast]
    simp
    rw [← Matrix.diagonal_natCast, ZMod.natCast_self]
    simp
  rw [ha, map_pow] at he
  exact he

-- For q ≡ 3 mod 4 the reciprocity sign is exactly the sign of (−1/p).
private theorem reciprocity {p : ℕ} [hp : Fact p.Prime] (h4 : q % 4 = 3)
    (hp2 : p ≠ 2) (hne : p ≠ q) (hs : IsSquare (p : ZMod q)) :
    IsSquare (-(q : ZMod p)) := by
  have hpq : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq.out hp.out]
    exact Ne.symm hne
  have hqp : ↑(-(q : ℤ)) ≠ (0 : ZMod p) := by
    rw [Int.cast_neg, neg_ne_zero, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq hp.out hq.out]
    exact hne
  have he := (legendreSym.eq_one_iff' q hpq).mpr hs
  have hl : legendreSym p (-(q : ℤ)) = 1 := by
    rw [legendreSym.at_neg hp2]
    have hpodd := hp.out.odd_of_ne_two hp2
    rcases (show p % 4 = 1 ∨ p % 4 = 3 from by rw [Nat.odd_iff] at hpodd; omega) with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul, ← legendreSym.quadratic_reciprocity_one_mod_four h1
        (show q ≠ 2 by omega), he]
    · rw [ZMod.χ₄_nat_three_mod_four h3, neg_one_mul,
        ← legendreSym.quadratic_reciprocity_three_mod_four h3 h4, he]
  simpa using (legendreSym.eq_one_iff p hqp).mp hl

private theorem split_residue (hK : Module.finrank ℚ K = 2) (h4 : q % 4 = 3)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hdeg : 𝔭.asIdeal.inertiaDeg ℤ = 1)
    (hbad : 4 * (q : 𝓞 K) ∉ 𝔭.asIdeal) {β : 𝓞 K}
    (hβ : β ∈ (intAddMulOrder K q).toRingOfIntegers) (h𝔭 : 𝔭.asIdeal = Ideal.span {β}) :
    ∃ s : 𝓞 K, s ^ 2 + q ∈ 𝔭.asIdeal := by
  let p := Ideal.absNorm 𝔭.asIdeal
  have hp_eq : p = TauCeti.rationalPrimeBelow 𝔭 := by
    simpa [p, hdeg] using TauCeti.absNorm_eq_rationalPrimeBelow_pow 𝔭
  have hp : Fact p.Prime := ⟨hp_eq ▸ TauCeti.prime_rationalPrimeBelow 𝔭⟩
  have hpmem : (p : 𝓞 K) ∈ 𝔭.asIdeal := by
    have hpZ : (p : ℤ) ∈ 𝔭.asIdeal.under ℤ := by
      rw [TauCeti.under_eq_span_rationalPrimeBelow 𝔭, ← hp_eq]
      exact Ideal.subset_span rfl
    simpa [Ideal.mem_comap] using hpZ
  have hp2 : p ≠ 2 := by
    intro he
    rw [he, Nat.cast_ofNat] at hpmem
    exact hbad (Ideal.mem_of_dvd _ ⟨2 * q, by ring⟩ hpmem)
  have hpq : p ≠ q := by
    intro he
    rw [he] at hpmem
    exact hbad (𝔭.asIdeal.mul_mem_left _ hpmem)
  have hn : (p : ℤ) = Algebra.norm ℤ β := by
    change (Ideal.absNorm 𝔭.asIdeal : ℤ) = _
    rw [h𝔭, Ideal.absNorm_span_singleton, Int.natCast_natAbs,
      abs_of_nonneg (RingOfIntegers.norm_nonneg_of_isTotallyComplex β)]
  have hs : IsSquare (p : ZMod q) := by
    obtain ⟨a, y, rfl⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hβ
    refine ⟨a, ?_⟩
    rw [← sq, ← norm_mod (q := q) hK a y, ← hn, Int.cast_natCast]
  obtain ⟨x, hx⟩ := reciprocity h4 hp2 hpq hs
  have hd : p ∣ x.val ^ 2 + q := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hx, neg_add_cancel]
  refine ⟨x.val, Ideal.mem_of_dvd _ ?_ hpmem⟩
  simpa using (map_dvd (Nat.castRingHom (𝓞 K)) hd)

end Residue

variable (K : Type) [Field K] [NumberField K] (q : ℕ) [hq : Fact q.Prime]

abbrev genusPoly : K[X] := X ^ 2 - C (-(q : K))

private theorem separable_genusPoly : (genusPoly K q).Separable :=
  separable_X_pow_sub_C (-(q : K)) (by norm_num)
    (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.out.ne_zero))

private theorem splits_genusPoly :
    ((genusPoly K q).map (algebraMap K (SeparableClosure K))).Splits :=
  IsSepClosed.splits_codomain _ (separable_genusPoly K q)

def genusField : IntermediateField K (SeparableClosure K) :=
  IntermediateField.adjoin K ((genusPoly K q).rootSet (SeparableClosure K))

local instance isSplittingField_genusField :
    Polynomial.IsSplittingField K (genusField K q) (genusPoly K q) :=
  IntermediateField.adjoin_rootSet_isSplittingField (splits_genusPoly K q)

local instance finiteDimensional_genusField : FiniteDimensional K (genusField K q) :=
  Polynomial.IsSplittingField.finiteDimensional _ (genusPoly K q)

local instance normal_genusField : Normal K (genusField K q) :=
  Normal.of_isSplittingField (genusPoly K q)

local instance numberField_genusField : NumberField (genusField K q) :=
  TauTrack.Heegner.MainTheoremCM.numberField_of_finiteDimensional K

local instance isGalois_genusField : IsGalois K (genusField K q) := ⟨⟩

variable {K q}

omit [NumberField K] hq in
private theorem mem_rootSet_genusPoly {x : SeparableClosure K} :
    x ∈ (genusPoly K q).rootSet (SeparableClosure K) ↔ x ^ 2 = -(q : _) := by
  rw [Polynomial.mem_rootSet, and_iff_right (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _)]
  simp only [map_sub, map_pow, aeval_X, map_neg, map_natCast]
  rw [sub_eq_zero]

private def ringOfIntegersOfSqEqNegPrime {E : Type*} [Field E] [NumberField E] (x : E)
    (hx : x ^ 2 = -(q : _)) : 𝓞 E :=
  ⟨x, ⟨X ^ 2 + C (q : ℤ), Polynomial.monic_X_pow_add_C (q : ℤ) two_ne_zero, by simp [hx]⟩⟩

omit hq in
private theorem ringOfIntegersOfSqEqNegPrime_sq {E : Type*} [Field E] [NumberField E] (x : E)
    (hx : x ^ 2 = -(q : _)) : ringOfIntegersOfSqEqNegPrime x hx ^ 2 = -(q : _) := by
  apply FaithfulSMul.algebraMap_injective (𝓞 E) E
  rw [map_pow, map_neg, map_natCast]
  exact hx

omit hq in
private theorem mk_sq_eq_neg_prime {E : IntermediateField K (SeparableClosure K)}
    {x : SeparableClosure K} (hx : x ∈ E) (h : x ^ 2 = -(q : _)) :
    (⟨x, hx⟩ : E) ^ 2 = -(q : _) := by
  apply (algebraMap E (SeparableClosure K)).injective
  rw [map_pow, map_neg, map_natCast]
  exact h

private theorem mem_frobeniusPrimeSet_genusField (𝔭 : HeightOneSpectrum (𝓞 K))
    (h4q : 4 * (q : 𝓞 K) ∉ 𝔭.asIdeal)
    (hram : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K (genusField K q))
    {s : 𝓞 K} (hs : s ^ 2 + q ∈ 𝔭.asIdeal) :
    𝔭 ∈ NumberField.Chebotarev.frobeniusPrimeSet K (genusField K q) 1 := by
  set E := (genusField K q)
  have hur : ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 K) Q :=
    not_not.mp ((NumberField.Chebotarev.mem_ramifiedPrimes_iff 𝔭).not.mp hram)
  obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 E)))
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver 𝔭.asIdeal := hQ.2
  have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQne
  have hunder : Q.under (𝓞 K) = 𝔭.asIdeal := (Ideal.LiesOver.over (P := Q)).symm
  -- Every `c ∈ 𝓞_K` satisfies `c^r ≡ c (mod Q)`, with `r = #(𝓞_K/𝔭)`.
  set r := Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) with hr
  have hfin : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := hσ.finite_quotient
  have hpow : ∀ c : 𝓞 K, algebraMap (𝓞 K) (𝓞 E) c ^ r -
      algebraMap (𝓞 K) (𝓞 E) c ∈ Q := by
    intro c
    have hmax : (Q.under (𝓞 K)).IsMaximal := by rw [hunder]; exact 𝔭.isMaximal
    let : Field (𝓞 K ⧸ Q.under (𝓞 K)) := Ideal.Quotient.field _
    let : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
    have hc : c ^ r - c ∈ Q.under (𝓞 K) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hr, Nat.card_eq_fintype_card,
        FiniteField.pow_card, sub_self]
    have := Ideal.mem_comap.mp hc
    rwa [map_sub, map_pow] at this
  -- `4q ∉ Q`.
  have h4qQ : 4 * (q : 𝓞 E) ∉ Q := by
    intro h
    apply h4q
    rw [← hunder, Ideal.mem_comap, map_mul, map_ofNat, map_natCast]
    exact h
  -- The Frobenius fixes every root of `X² + q`.
  have hfix : ∀ x ∈ (genusPoly K q).rootSet (SeparableClosure K),
      ∀ hx : x ∈ E, σ ⟨x, hx⟩ = ⟨x, hx⟩ := by
    intro x hroot hxE
    have hx2 : x ^ 2 = -(q : _) := mem_rootSet_genusPoly.mp hroot
    have hxE2 : (⟨x, hxE⟩ : E) ^ 2 = -(q : _) := mk_sq_eq_neg_prime hxE hx2
    set xx : 𝓞 E := ringOfIntegersOfSqEqNegPrime (⟨x, hxE⟩ : E) hxE2
    have hxx2 : xx ^ 2 = -(q : _) := ringOfIntegersOfSqEqNegPrime_sq _ hxE2
    -- `σ • xx = ± xx`.
    have hσx2 : (σ • xx) ^ 2 = -(q : _) := by
      apply RingOfIntegers.coe_injective
      rw [map_pow, NumberField.algebraMap_smul_eq_apply, ← map_pow, ← map_pow, hxx2]
      simp only [map_neg, map_natCast]
    have hpm : σ • xx = xx ∨ σ • xx = -xx := by
      have hmul : (σ • xx - xx) * (σ • xx + xx) = 0 := by
        linear_combination hσx2 - hxx2
      rcases mul_eq_zero.mp hmul with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    -- `xx ≡ c (mod Q)` for `c = ± s`, hence `xx^r ≡ xx (mod Q)`.
    have hsQ : (algebraMap (𝓞 K) (𝓞 E) s) ^ 2 + q ∈ Q := by
      have := Ideal.mem_comap.mp (hunder ▸ hs : s ^ 2 + q ∈ Q.under (𝓞 K))
      rwa [map_add, map_pow, map_natCast] at this
    have hdiff : (xx - algebraMap (𝓞 K) (𝓞 E) s) * (xx + algebraMap (𝓞 K) (𝓞 E) s)
        ∈ Q := by
      have : (xx - algebraMap (𝓞 K) (𝓞 E) s) * (xx + algebraMap (𝓞 K) (𝓞 E) s) =
          -((algebraMap (𝓞 K) (𝓞 E) s) ^ 2 + q) := by
        linear_combination hxx2
      rw [this]
      exact Q.neg_mem hsQ
    have hxr : xx ^ r - xx ∈ Q := by
      obtain ⟨c, hc⟩ : ∃ c : 𝓞 K, xx - algebraMap (𝓞 K) (𝓞 E) c ∈ Q := by
        rcases (inferInstance : Q.IsPrime).mem_or_mem hdiff with h | h
        · exact ⟨s, h⟩
        · exact ⟨-s, by simpa [sub_eq_add_neg] using h⟩
      have h1 : xx ^ r - (algebraMap (𝓞 K) (𝓞 E) c) ^ r ∈ Q :=
        Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ r) hc
      have : xx ^ r - xx = (xx ^ r - (algebraMap (𝓞 K) (𝓞 E) c) ^ r) +
          ((algebraMap (𝓞 K) (𝓞 E) c) ^ r - algebraMap (𝓞 K) (𝓞 E) c) -
          (xx - algebraMap (𝓞 K) (𝓞 E) c) := by ring
      rw [this]
      exact Q.sub_mem (Q.add_mem h1 (hpow c)) hc
    have hσxx : σ • xx - xx ∈ Q := by
      have h := hσ xx
      have : σ • xx - xx = (σ • xx - xx ^ r) + (xx ^ r - xx) := by ring
      rw [this]
      exact Q.add_mem h hxr
    rcases hpm with h | h
    · have := congrArg (algebraMap (𝓞 E) E) h
      rw [NumberField.algebraMap_smul_eq_apply] at this
      exact this
    · exfalso
      rw [h] at hσxx
      have h2 : (-xx - xx) * (-xx - xx) ∈ Q := Q.mul_mem_left _ hσxx
      have : (-xx - xx) * (-xx - xx) = -(4 * (q : 𝓞 E)) := by linear_combination 4 * hxx2
      rw [this] at h2
      exact h4qQ (by simpa using Q.neg_mem h2)
  -- Hence `σ = 1`.
  have hσ1 : σ = 1 := by
    let F : IntermediateField K E := IntermediateField.fixedField (Subgroup.zpowers σ)
    have hE_le : E ≤ F.map E.val := by
      change IntermediateField.adjoin K ((genusPoly K q).rootSet (SeparableClosure K)) ≤
        F.map E.val
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      have hxE : x ∈ E := IntermediateField.subset_adjoin _ _ hx
      refine ⟨⟨x, hxE⟩, ?_, rfl⟩
      rintro ⟨g, hg⟩
      have hle : Subgroup.zpowers σ ≤
          MulAction.stabilizer (E ≃ₐ[K] E) (⟨x, hxE⟩ : E) :=
        Subgroup.zpowers_le.mpr (by
          rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
          exact hfix x hx hxE)
      have := hle hg
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
      exact this
    refine AlgEquiv.ext fun z ↦ ?_
    obtain ⟨w, hw, hwz⟩ := hE_le z.property
    have hweq : w = z := Subtype.ext hwz
    rw [← hweq]
    exact hw ⟨σ, Subgroup.mem_zpowers σ⟩
  rw [hσ1] at hσ
  rw [ConjClasses.one_eq_mk_one]
  exact NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q hσ

private theorem mem_integralIdealsPrimeTo_of_not_dvd_conductor (O : NumberFieldOrder K)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hndvd : ¬ 𝔭.asIdeal ∣ O.conductor) :
    𝔭.asIdeal ∈ integralIdealsPrimeTo O.conductorModulus := by
  rw [O.mem_integralIdealsPrimeTo_conductorModulus_iff]
  refine ⟨𝔭.ne_bot, ?_⟩
  by_contra hne
  have hle : O.conductor ≤ 𝔭.asIdeal := by
    have heq := 𝔭.isMaximal.eq_of_le hne le_sup_left
    exact le_sup_right.trans heq.symm.le
  exact hndvd (Ideal.dvd_iff_le.mpr hle)

-- Compare the degree-one splitting sets outside the primes over 4q and the ramified primes.
private theorem genusField_le [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (h4 : q % 4 = 3) :
    (genusField K q) ≤ ringClassFieldOf K q := by
  let O := intAddMulOrder K q
  have hcond : O.conductor = Ideal.span {(q : 𝓞 K)} :=
    conductor_intAddMulOrder hK q
  let B : Set (HeightOneSpectrum (𝓞 K)) :=
    {𝔭 | 𝔭.asIdeal ∣ Ideal.span {4 * (q : 𝓞 K)}} ∪
      (NumberField.Chebotarev.ramifiedPrimes K (genusField K q) :
        Set (HeightOneSpectrum (𝓞 K)))
  have h4qne : Ideal.span {4 * (q : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hq.out.ne_zero)
  have hB : B.Finite :=
    (Ideal.finite_factors h4qne).union
      (NumberField.Chebotarev.ramifiedPrimes K (genusField K q)).finite_toSet
  refine TauTrack.Heegner.MainTheoremCM.intermediateField_le_of_frobeniusPrimeSet_one_subset
    (ringClassFieldOf K q) (genusField K q) B hB fun 𝔭 h𝔭B hdeg h𝔭rcf ↦ ?_
  have h4q : 4 * (q : 𝓞 K) ∉ 𝔭.asIdeal := fun h ↦
    h𝔭B (Or.inl (Ideal.dvd_span_singleton.mpr h))
  have hram : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes K (genusField K q) := fun h ↦
    h𝔭B (Or.inr h)
  have hqnot : (q : 𝓞 K) ∉ 𝔭.asIdeal := fun h ↦
    h4q (𝔭.asIdeal.mul_mem_left 4 h)
  have hndvd : ¬ 𝔭.asIdeal ∣ O.conductor := by
    rw [hcond, Ideal.dvd_span_singleton]
    exact hqnot
  let J : integralIdealsPrimeTo O.conductorModulus :=
    ⟨𝔭.asIdeal, mem_integralIdealsPrimeTo_of_not_dvd_conductor O hndvd⟩
  -- Splitting completely in `K[q]` makes the Picard class of `𝔭 ∩ O_q` trivial.
  have hpic1 : O.picClass J = 1 := by
    obtain ⟨Q', hQ'⟩ :=
      (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 (ringClassFieldOf K q))))
    have : Q'.IsPrime := hQ'.1
    have : Q'.LiesOver 𝔭.asIdeal := hQ'.2
    have hfrob : IsArithFrobAt (𝓞 K) (ringClassArtinEquiv O (O.picClass J)) Q' :=
      isArithFrobAt_ringClassArtinEquiv_picClass O J Q'
    have hur : ∀ (Q : Ideal (𝓞 (ringClassFieldOf K q))) [Q.IsPrime]
        [Q.LiesOver 𝔭.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q :=
      fun Q _ _ ↦ isUnramifiedAt_ringClassField O hndvd Q
    have hmem := NumberField.Chebotarev.mem_frobeniusPrimeSet_mk_of_isArithFrobAt hur Q' hfrob
    have heq : ConjClasses.mk (ringClassArtinEquiv O (O.picClass J)) = 1 := by
      by_contra hne
      exact Set.disjoint_left.mp (NumberField.Chebotarev.disjoint_frobeniusPrimeSet hne) hmem
        h𝔭rcf
    rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj] at heq
    exact (ringClassArtinEquiv O).injective
      ((isConj_one_right.mp heq.symm).trans (map_one _).symm)
  obtain ⟨β, hβO, hβ⟩ := (picClass_eq_one_iff O J).mp hpic1
  obtain ⟨s, hs⟩ := split_residue hK h4 𝔭 hdeg h4q hβO hβ
  exact mem_frobeniusPrimeSet_genusField 𝔭 h4q hram hs

end GenusRoot

open GenusRoot

/-- The ring class field of every conductor divisible by q contains a square root of −q. -/
theorem exists_genus_root {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    {q : ℕ} [Fact q.Prime] (hK : Module.finrank ℚ K = 2) (h4 : q % 4 = 3)
    (f : ℕ) [NeZero f] (hd : q ∣ f) :
    ∃ r ∈ ringClassFieldOf K f, r ^ 2 = -(q : SeparableClosure K) := by
  obtain ⟨r, hr⟩ := IsSepClosed.exists_pow_nat_eq (-(q : SeparableClosure K)) 2
  exact ⟨r, ringClassFieldOf_le hK hd ((genusField_le hK h4)
    (IntermediateField.subset_adjoin _ _ (mem_rootSet_genusPoly.mpr hr))), hr⟩

end TauTrack.Corners.InertTwists
