import TauTrack.Grossen.GaussianPsi
import TauTrack.S62.IdealSum

/-!
# S62's `ψ` is the idelic Grössencharakter `ψ_i²`

S41 and S62 work with Hecke's character `ψ(α) = λ(α)α²` of `ℚ(i)` on generators (`psiGauss`,
`psiIdeal`), the character of `η(4z)⁶`. Here it is identified with the square of the idelic
`ψ_i` of `GaussianPsi.lean`, for the embedding `σ_i` with `σ_i(i) = √−1`. This gives S62's `ψ`
as a TauCeti `Grossencharacter`, which was open in S62 (`IdealSum.lean`, status of 29 Nov 2026).

* `sigmaI`: the complex embedding of `ℚ(i)` with `σ_i(i) = √−1` (`sigmaI_zeta`);
  `sigmaI_eq_toComplex`: on `𝓞 K` it is S62's coordinate map `toZi` followed by `ℤ[i] → ℂ`.
* `psiK_eq_sq`: for `π` primary, `ψ(π) = λ(π)π² = σ_i(π)²`, since `λ(π) = 1`.
* `psiIdeal_eq_sq`, `psiIdeal_eq_zero_of_not_isPrimeTo`: `ψ(𝔞) = σ_i(π_𝔞)²` on the ideals prime to
  `1 + i`, and `0` on the others.
* `psiSqData`: `ψ_i²` as Hecke's ideal data of modulus `(1 + i)³` (`IdealData.mul`), pure of
  weight `−2`; **`psiSqData_weight`: its ideal weight is S62's `psiIdeal`**.
* `conductorExponent_psiSqData_ne_zero`: `ψ_i²` is ramified at `1 + i` (on the unit `i`:
  `σ_i(i)^{−2} = −1`).
* `psiSq`: **S62's `ψ` as a TauCeti `Grossencharacter`**, and `unitaryIdealWeight_psiSq_apply`:
  **TauCeti's primitive unitary weight of `ψ_i²` is `𝔞 ↦ ψ(𝔞) N(𝔞)^{−1}`** for every ideal `𝔞`.

Classical sources: E. Hecke, Math. Z. 6 (1920), §1; G. Shimura, *Introduction to the arithmetic
theory of automorphic functions* (1971), §7.6, for `η(4z)⁶` as the theta series of `ψ`.
-/

noncomputable section

namespace TauTrack.Grossen.GaussianPsi

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions TauTrack.S62 TauTrack.S41 TauTrack.S56
open scoped NumberField ComplexConjugate nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-! ### The embedding `σ_i` -/

open scoped Classical in
/-- **The complex embedding with `σ_i(i) = √−1`.** -/
def sigmaI : K →+* ℂ :=
  if Classical.arbitrary (K →+* ℂ) (IsCyclotomicExtension.zeta 4 ℚ K) = Complex.I then
    Classical.arbitrary (K →+* ℂ)
  else ComplexEmbedding.conjugate (Classical.arbitrary (K →+* ℂ))

theorem sigmaI_zeta : sigmaI (IsCyclotomicExtension.zeta 4 ℚ K) = Complex.I := by
  classical
  set σ := Classical.arbitrary (K →+* ℂ)
  have hsq : σ (IsCyclotomicExtension.zeta 4 ℚ K) ^ 2 = -1 := by
    rw [← map_pow, (IsCyclotomicExtension.zeta_spec 4 ℚ K).sq_eq_neg_one, map_neg, map_one]
  have h : (σ (IsCyclotomicExtension.zeta 4 ℚ K) - Complex.I) *
      (σ (IsCyclotomicExtension.zeta 4 ℚ K) + Complex.I) = 0 := by
    linear_combination hsq - Complex.I_sq
  by_cases hI : σ (IsCyclotomicExtension.zeta 4 ℚ K) = Complex.I
  · simp only [sigmaI, σ, hI, ↓reduceIte]
  · have hm : σ (IsCyclotomicExtension.zeta 4 ℚ K) = -Complex.I := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd (sub_eq_zero.mp h) hI
      · exact eq_neg_of_add_eq_zero_left h
    simp only [sigmaI, σ, hI, ↓reduceIte]
    rw [ComplexEmbedding.conjugate_coe_eq, hm, map_neg, Complex.conj_I, neg_neg]

theorem sigmaI_gi : sigmaI (algebraMap (𝓞 K) K (gi K)) = Complex.I :=
  sigmaI_zeta

theorem sigmaI_algebraMap_gaussCoord (x : Fin 2 → ℤ) :
    sigmaI (algebraMap (𝓞 K) K (gaussCoord K x)) = (x 1 : ℂ) + x 0 * Complex.I := by
  rw [gaussCoord, map_add, map_mul, map_add, map_mul, map_intCast, map_intCast, map_intCast,
    map_intCast, sigmaI_gi]

/-- On `𝓞 K`, `σ_i` is S62's coordinate map `𝓞 K → ℤ[i]` followed by `ℤ[i] → ℂ`. -/
theorem sigmaI_eq_toComplex (p : 𝓞 K) :
    sigmaI (algebraMap (𝓞 K) K p) = GaussianInt.toComplex (toZi K p) := by
  obtain ⟨x, rfl⟩ := (gaussCoord_bijective K).2 p
  rw [sigmaI_algebraMap_gaussCoord, toZi_gaussCoord, GaussianInt.toComplex_def']

/-! ### `ψ = ψ_i²` on ideals -/

/-- **On a primary element, `ψ(π) = λ(π)π² = σ_i(π)²`.** -/
theorem psiK_eq_sq {p : 𝓞 K} (hp : IsPrimaryGaussian p) :
    psiK K p = sigmaI (algebraMap (𝓞 K) K p) ^ 2 := by
  obtain ⟨x, rfl⟩ := (gaussCoord_bijective K).2 p
  have hp' := hp
  rw [gaussCoord, (IsCyclotomicExtension.zeta_spec 4 ℚ K).isPrimaryGaussian_add_mul_iff] at hp'
  simp only [Int.ModEq] at hp'
  obtain ⟨k, hk⟩ : ∃ k, x 1 = 2 * k + 1 := ⟨x 1 / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, x 0 = 2 * m := ⟨x 0 / 2, by omega⟩
  have hs : gaussSign ⟨x 1, x 0⟩ = 1 := by
    have h1 : ((x 1 : ℤ) : ZMod 2) = 1 := by
      rw [hk]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
    have h0 : ((x 0 : ℤ) : ZMod 2) = 0 := by
      rw [hm]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
    simp [gaussSign, signTable, h1, h0]
  rw [psiK, toZi_gaussCoord, psiGauss_apply, hs, Int.cast_one, one_mul, sigmaI_eq_toComplex,
    toZi_gaussCoord]

/-- **`ψ(𝔞) = σ_i(π_𝔞)²`** on the ideals prime to `1 + i`, `π_𝔞` the primary generator. -/
theorem psiIdeal_eq_sq {I : Ideal (𝓞 K)} (hI : I ∈ integralIdealsPrimeTo (modulusI K)) :
    psiIdeal K I = sigmaI (algebraMap (𝓞 K) K (primaryGen ⟨I, hI⟩)) ^ 2 := by
  rw [psiIdeal, ← psiK_eq_sq (isPrimaryGaussian_primaryGen _)]
  obtain ⟨u, hu⟩ := associated_primaryAssoc (odd_norm_generator ⟨I, hI⟩)
  rw [primaryGen, ← hu, mul_comm, psiK_unit_mul]

/-- `ψ` vanishes on the ideals not prime to `1 + i`. -/
theorem psiIdeal_eq_zero_of_not_isPrimeTo {I : Ideal (𝓞 K)}
    (hI : ¬ Ideal.IsPrimeTo I ((modulusI K).support : Set (HeightOneSpectrum (𝓞 K)))) :
    psiIdeal K I = 0 := by
  apply psiIdeal_eq_zero_of_even
  by_cases hbot : I = ⊥
  · rw [hbot, Ideal.absNorm_bot]
    exact ⟨0, rfl⟩
  · rw [Ideal.isPrimeTo_iff] at hI
    push Not at hI
    obtain ⟨v, hv, hvI⟩ := hI hbot
    have h2 : Ideal.absNorm v.asIdeal = 2 := by
      rw [asIdeal_eq_of_mem_support (Finset.mem_coe.mp hv), Ideal.absNorm_span_singleton,
        norm_one_add_gi]
      rfl
    exact even_iff_two_dvd.mpr (h2 ▸ Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hvI))

/-! ### The Grössencharakter -/

variable (K) in
/-- **`ψ_i²` as Hecke's ideal data** of modulus `(1 + i)³`. -/
def psiSqData : IdealData K (modulusI K) :=
  (psiData sigmaI).mul (psiData sigmaI)

theorem isPureType_psiSqData : IsPureType (psiSqData K).infType (-2) := by
  have h := (isPureType_infTypeI (sigmaI (K := K))).add (isPureType_infTypeI sigmaI)
  norm_num at h
  exact h

/-- **The ideal weight of `ψ_i²` is S62's `ψ`.** -/
theorem psiSqData_weight (I : Ideal (𝓞 K)) : (psiSqData K).weight I = psiIdeal K I := by
  rw [psiSqData, IdealData.weight_mul_apply, psiData, IdealData.weight_ofIntegral]
  by_cases hI : Ideal.IsPrimeTo I ((modulusI K).support : Set (HeightOneSpectrum (𝓞 K)))
  · have hmem : I ∈ integralIdealsPrimeTo (modulusI K) :=
      NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr hI
    rw [MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo _ hI,
      psiIdeal_eq_sq hmem, sq]
    rfl
  · rw [MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_not_isPrimeTo _ hI, zero_mul,
      psiIdeal_eq_zero_of_not_isPrimeTo hI]

/-- **`ψ_i²` is ramified at `1 + i`**: on the unit `i`, `σ_i(i)^{−2} = −1`. -/
theorem conductorExponent_psiSqData_ne_zero {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ (modulusI K).support) :
    (psiSqData K).toHeckeCharacter.conductorExponent v ≠ 0 := by
  have hγ : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ (modulusI K).finitePart → w ≠ v →
      w.valuation K ((iUnit (K := K) : K) - 1) ≤
        WithZero.exp (-((modulusI K).exponent w : ℤ)) := fun w hw hne ↦
    absurd (eq_of_mem_support (((modulusI K).mem_support_iff w).mpr hw) hv) hne
  refine (psiSqData K).conductorExponent_ne_zero_of_algebraMap (valuation_iUnit v) hγ ?_
  have h1 : (⟨_, toPrincipalIdeal_mem_of_away (valuation_iUnit v) hγ⟩ : idealsPrimeTo _) = 1 :=
    Subtype.ext toPrincipalIdeal_iUnit
  rw [h1, map_one, one_mul, archValue_eq_embeddingCharacter, psiSqData, IdealData.mul_infType,
    psiData_infType, AlgebraicInfinityType.embeddingCharacter_add, MonoidHom.mul_apply, Ne,
    Units.ext_iff, Units.val_mul, coe_embeddingCharacter_infTypeI, coe_iUnit, sigmaI_gi,
    Units.val_one, ← mul_inv, Complex.I_mul_I]
  norm_num

/-- **S62's `ψ` as a TauCeti Grössencharakter** of modulus `(1 + i)³`. -/
def psiSq : Grossencharacter K (modulusI K) :=
  (psiSqData K).toGrossencharacter isPureType_psiSqData

/-- **TauCeti's primitive unitary weight of the idelic `ψ_i²` is `𝔞 ↦ ψ(𝔞) N(𝔞)^{−1}`**, with S62's
`ψ`, for every ideal `𝔞`. -/
theorem unitaryIdealWeight_psiSq_apply (I : Ideal (𝓞 K)) :
    (psiSq (K := K)).toHeckeCharacter.unitaryIdealWeight.val I =
      psiIdeal K I * (Ideal.absNorm I : ℂ) ^ (-1 : ℂ) := by
  rw [psiSq, IdealData.toGrossencharacter_toHeckeCharacter,
    (psiSqData K).unitaryIdealWeight_eq isPureType_psiSqData
      fun _ hv ↦ conductorExponent_psiSqData_ne_zero hv]
  change (psiSqData K).twistedWeight (-2) I = _
  rw [IdealData.twistedWeight, MultiplicativeIdealWeight.normTwist_apply, psiSqData_weight]
  norm_num

end TauTrack.Grossen.GaussianPsi
