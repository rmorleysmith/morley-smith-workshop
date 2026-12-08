import TauTrack.Grossen.OfIntegral
import TauTrack.Grossen.LocalGlobal
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Primary

/-!
# Calibration: Hecke's character `ψ_i` of `ℚ(i)` as a Grössencharakter

Let `K = ℚ(i)` (`IsCyclotomicExtension {4} ℚ K`), so `𝓞 K = ℤ[i]`, and let `σ : K → ℂ` be either
complex embedding. Every ideal of `ℤ[i]` prime to `1 + i` has exactly one *primary* generator,
`π ≡ 1 mod (1 + i)³` (TauCeti's `IsPrimaryGaussian`), and Hecke's character of `E_i : y² = x³ − x`
(32a2) is `ψ_i((π)) = σ(π)`. Here the general constructor (`OfIdealData`, `OfIntegral`) is run on
it.

* `modulusI`: the modulus `(1 + i)³`; `sub_one_mem_modulusI_iff`: `a ≡ 1` modulo it is
  `IsPrimaryGaussian a`; `eq_of_mem_support`: its only prime is `(1 + i)`.
* `odd_norm_of_mem`: a generator of an ideal prime to `(1 + i)³` has odd norm.
* `primaryGen`: the primary generator of such an ideal; `primaryGen_mul`: it is multiplicative.
* `psiIntegral σ`: `𝔞 ↦ σ(primary generator of 𝔞)`, a character of the integral ideals prime to
  `(1 + i)³`; `infTypeI σ`: the infinity type `σ⁻¹`, pure of weight `−1` (`isPureType_infTypeI`).
* `psiData σ`, `psiI σ`: **`ψ_i` as Hecke's ideal data and as a TauCeti `Grossencharacter`** of
  modulus `(1 + i)³`; `psiData_weight_prime`: its ideal weight at an odd prime is `σ(π)`.
* `conductorExponent_psiData_ne_zero`: `ψ_i` is ramified at `(1 + i)`, seen on the global unit
  `i`: `ψ_i((i)) · σ(i)⁻¹ = σ(i)⁻¹ ≠ 1`.
* `unitaryIdealWeight_psiData`: **TauCeti's primitive unitary weight of `ψ_i` is
  `𝔞 ↦ σ(π_𝔞) N(𝔞)^{−1/2}` on the ideals prime to `1 + i`, and `0` on the others**: these are
  the coefficients of S75's `L(s, χ_u)` for `χ = ψ_i`.

Classical sources: E. Hecke, Math. Z. 6 (1920), §1 (the character `λ(α) = α` on primary
generators); M. Deuring, *Die Zetafunktion einer algebraischen Kurve vom Geschlechte Eins*, Gött.
Nachr. (1953), for `L(E_i, s) = L(ψ_i, s)`; K. Ireland and M. Rosen, *A Classical Introduction to
Modern Number Theory*, Chapter 18, §4, for the primary normalisation.
-/

noncomputable section

namespace TauTrack.Grossen.GaussianPsi

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField ComplexConjugate nonZeroDivisors

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

instance isPrincipalIdealRing_four : IsPrincipalIdealRing (𝓞 K) :=
  isPrincipalIdealRing_ringOfIntegers_four K

instance isTotallyComplex_four : IsTotallyComplex K :=
  IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) K (by norm_num)

/-! ### The modulus `(1 + i)³` -/

/-- `i ∈ 𝓞 K`. -/
abbrev gi : 𝓞 K := (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger

theorem gi_sq : gi K ^ 2 = -1 :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger_isPrimitiveRoot.sq_eq_neg_one

theorem isUnit_gi : IsUnit (gi K) :=
  (IsCyclotomicExtension.zeta_spec 4 ℚ K).toInteger_isPrimitiveRoot.isUnit (by norm_num)

theorem norm_one_add_gi : Algebra.norm ℤ (1 + gi K) = 2 := by
  have h := (IsCyclotomicExtension.zeta_spec 4 ℚ K).norm_intCast_add_intCast_mul_toInteger_of_four
    1 1
  simp only [Int.cast_one, one_mul] at h
  rw [h]
  norm_num

theorem one_add_gi_ne_zero : 1 + gi K ≠ 0 := fun h ↦ by
  have := norm_one_add_gi K
  rw [h, Algebra.norm_zero] at this
  norm_num at this

theorem not_isUnit_one_add_gi : ¬ IsUnit (1 + gi K) := fun h ↦ by
  have := h.map (Algebra.norm ℤ)
  rw [norm_one_add_gi, Int.isUnit_iff] at this
  omega

/-- `1 + i` is prime: its ideal has norm `2`. -/
theorem prime_one_add_gi : Prime (1 + gi K) := by
  refine Ideal.prime_of_irreducible_absNorm_span ?_
  rw [Ideal.absNorm_span_singleton, norm_one_add_gi, Nat.irreducible_iff_prime]
  exact Nat.prime_iff.mp Nat.prime_two

/-- The modulus `(1 + i)³`. -/
def modulusI : Modulus K :=
  Modulus.ofIdeal (Ideal.span {(1 + gi K) ^ 3})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact pow_ne_zero 3 (one_add_gi_ne_zero K))

variable {K}

theorem sub_one_mem_modulusI_iff {a : 𝓞 K} :
    a - 1 ∈ (modulusI K).finitePart ↔ IsPrimaryGaussian a := by
  rw [modulusI, Modulus.ofIdeal_finitePart, Ideal.mem_span_singleton]
  rfl

/-- **The only prime of `(1 + i)³` is `(1 + i)`.** -/
theorem asIdeal_eq_of_mem_support {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ (modulusI K).support) :
    v.asIdeal = Ideal.span {1 + gi K} := by
  have hdvd := ((modulusI K).mem_support_iff v).mp hv
  rw [modulusI, Modulus.ofIdeal_finitePart, Ideal.dvd_span_singleton] at hdvd
  have hmem : 1 + gi K ∈ v.asIdeal := v.isPrime.mem_of_pow_mem 3 hdvd
  have hmax : (Ideal.span {1 + gi K}).IsMaximal :=
    ((Ideal.span_singleton_prime (one_add_gi_ne_zero K)).mpr (prime_one_add_gi K)).isMaximal
      (by rw [Ne, Ideal.span_singleton_eq_bot]; exact one_add_gi_ne_zero K)
  exact (hmax.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hmem)).symm

theorem eq_of_mem_support {v w : HeightOneSpectrum (𝓞 K)} (hv : v ∈ (modulusI K).support)
    (hw : w ∈ (modulusI K).support) : v = w :=
  HeightOneSpectrum.ext (by rw [asIdeal_eq_of_mem_support hv, asIdeal_eq_of_mem_support hw])

/-- A generator of an ideal prime to `(1 + i)³` has odd norm. -/
theorem odd_norm_of_mem {x : 𝓞 K} (hx : Ideal.span {x} ∈ integralIdealsPrimeTo (modulusI K)) :
    Odd (Algebra.norm ℤ x) := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  obtain ⟨a, b, rfl⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) x
  rw [hζ.odd_norm_intCast_add_intCast_mul_toInteger_iff_of_four]
  by_contra hodd
  obtain ⟨c, hc⟩ := Int.not_odd_iff_even.mp hodd
  have hdvd : 1 + gi K ∣ (a : 𝓞 K) + b * hζ.toInteger := by
    refine ⟨-gi K * (c * (1 + gi K) - b), ?_⟩
    have ha : (a : 𝓞 K) = c + c - b := by exact_mod_cast (by omega : a = c + c - b)
    rw [ha]
    linear_combination (2 * (c : 𝓞 K) - b + c * gi K) * gi_sq K
  have htop := (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp hx)).2
  refine not_isUnit_one_add_gi K (Ideal.span_singleton_eq_top.mp (top_le_iff.mp ?_))
  rw [← htop]
  refine sup_le (Ideal.span_singleton_le_span_singleton.mpr hdvd) ?_
  rw [modulusI, Modulus.ofIdeal_finitePart]
  exact Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ three_ne_zero)

/-! ### Primary generators -/

variable (K) in
/-- The primary associate of an element of odd norm (`0` for even norm). -/
def primaryAssoc (x : 𝓞 K) : 𝓞 K :=
  if h : Odd (Algebra.norm ℤ x) then
    ((existsUnique_unit_mul_isPrimaryGaussian h).exists.choose : 𝓞 K) * x
  else 0

theorem isPrimaryGaussian_primaryAssoc {x : 𝓞 K} (h : Odd (Algebra.norm ℤ x)) :
    IsPrimaryGaussian (primaryAssoc K x) := by
  simp only [primaryAssoc, h, ↓reduceDIte]
  exact (existsUnique_unit_mul_isPrimaryGaussian h).exists.choose_spec

theorem associated_primaryAssoc {x : 𝓞 K} (h : Odd (Algebra.norm ℤ x)) :
    Associated x (primaryAssoc K x) := by
  simp only [primaryAssoc, h, ↓reduceDIte]
  rw [mul_comm]
  exact associated_mul_unit_right x _ (Units.isUnit _)

/-- **Associated primary elements are equal.** -/
theorem eq_of_associated {p q : 𝓞 K} (hp : IsPrimaryGaussian p) (hq : IsPrimaryGaussian q)
    (h : Associated p q) : p = q := by
  obtain ⟨v, rfl⟩ := h
  have h1 : IsPrimaryGaussian (((1 : (𝓞 K)ˣ) : 𝓞 K) * p) := by rwa [Units.val_one, one_mul]
  have hv : IsPrimaryGaussian ((v : 𝓞 K) * p) := by rwa [mul_comm]
  rw [← (existsUnique_unit_mul_isPrimaryGaussian hp.odd_norm).unique h1 hv, Units.val_one, mul_one]

theorem odd_norm_generator (I : integralIdealsPrimeTo (modulusI K)) :
    Odd (Algebra.norm ℤ (Submodule.IsPrincipal.generator (I : Ideal (𝓞 K)))) :=
  odd_norm_of_mem (by rw [Ideal.span_singleton_generator]; exact I.2)

/-- **The primary generator** of an ideal prime to `(1 + i)³`. -/
def primaryGen (I : integralIdealsPrimeTo (modulusI K)) : 𝓞 K :=
  primaryAssoc K (Submodule.IsPrincipal.generator (I : Ideal (𝓞 K)))

theorem isPrimaryGaussian_primaryGen (I : integralIdealsPrimeTo (modulusI K)) :
    IsPrimaryGaussian (primaryGen I) :=
  isPrimaryGaussian_primaryAssoc (odd_norm_generator I)

theorem span_primaryGen (I : integralIdealsPrimeTo (modulusI K)) :
    Ideal.span {primaryGen I} = I := by
  rw [primaryGen, ← Ideal.span_singleton_eq_span_singleton.mpr
    (associated_primaryAssoc (odd_norm_generator I)), Ideal.span_singleton_generator]

/-- The primary generator of `(a)`, for `a` primary, is `a`. -/
theorem primaryGen_eq {I : integralIdealsPrimeTo (modulusI K)} {a : 𝓞 K}
    (ha : IsPrimaryGaussian a) (hI : (I : Ideal (𝓞 K)) = Ideal.span {a}) : primaryGen I = a :=
  eq_of_associated (isPrimaryGaussian_primaryGen I) ha
    (Ideal.span_singleton_eq_span_singleton.mp (by rw [span_primaryGen, hI]))

theorem primaryGen_mul (I J : integralIdealsPrimeTo (modulusI K)) :
    primaryGen (I * J) = primaryGen I * primaryGen J :=
  primaryGen_eq ((isPrimaryGaussian_primaryGen I).mul (isPrimaryGaussian_primaryGen J))
    (by rw [Submonoid.coe_mul, ← Ideal.span_singleton_mul_span_singleton, span_primaryGen,
      span_primaryGen])

theorem primaryGen_one : primaryGen (1 : integralIdealsPrimeTo (modulusI K)) = 1 :=
  primaryGen_eq isPrimaryGaussian_one (by simp)

/-! ### The character -/

/-- **`ψ_i` on the integral ideals prime to `(1 + i)³`**: `σ` of the primary generator. -/
def psiIntegral (σ : K →+* ℂ) : integralIdealsPrimeTo (modulusI K) →* ℂˣ where
  toFun I := Units.mk0 (σ (algebraMap (𝓞 K) K (primaryGen I))) (by
    rw [map_ne_zero_iff _ σ.injective, Ne, RingOfIntegers.coe_eq_zero_iff]
    exact (isPrimaryGaussian_primaryGen I).ne_zero)
  map_one' := Units.ext (by simp [primaryGen_one])
  map_mul' I J := Units.ext (by simp [primaryGen_mul])

theorem coe_psiIntegral (σ : K →+* ℂ) (I : integralIdealsPrimeTo (modulusI K)) :
    (psiIntegral σ I : ℂ) = σ (algebraMap (𝓞 K) K (primaryGen I)) :=
  rfl

open scoped Classical in
/-- The infinity type `σ⁻¹`: exponent `−1` at `σ`, `0` at `σ̄`. -/
def infTypeI (σ : K →+* ℂ) : AlgebraicInfinityType K := fun τ ↦ if τ = σ then -1 else 0

omit [IsCyclotomicExtension {4} ℚ K] in
theorem coe_embeddingCharacter_infTypeI (σ : K →+* ℂ) (x : Kˣ) :
    ((infTypeI σ).embeddingCharacter x : ℂ) = (σ x)⁻¹ := by
  rw [AlgebraicInfinityType.coe_embeddingCharacter_apply, Finset.prod_eq_single σ]
  · simp [infTypeI]
  · intro τ _ hτ
    simp [infTypeI, hτ]
  · simp

theorem conjugate_ne (σ : K →+* ℂ) : ComplexEmbedding.conjugate σ ≠ σ := fun h ↦
  not_isReal_of_isTotallyComplex (InfinitePlace.mk σ)
    (InfinitePlace.isReal_mk_iff.mpr (ComplexEmbedding.isReal_iff.mpr h))

/-- `ℚ(i)` has two complex embeddings, `σ` and `σ̄`. -/
theorem eq_or_conjugate_eq (σ τ : K →+* ℂ) : τ = σ ∨ ComplexEmbedding.conjugate τ = σ := by
  classical
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have h2' : τ ≠ ComplexEmbedding.conjugate σ := fun e ↦ h2 (by
    rw [e]
    exact star_star σ)
  have hcard := Finset.card_le_univ ({σ, ComplexEmbedding.conjugate σ, τ} : Finset (K →+* ℂ))
  rw [NumberField.Embeddings.card K ℂ, finrank_eq_two_of_isCyclotomicExtension_four,
    Finset.card_insert_of_notMem (by simp [(conjugate_ne σ).symm, Ne.symm h1]),
    Finset.card_pair h2'.symm] at hcard
  omega

theorem isPureType_infTypeI (σ : K →+* ℂ) : IsPureType (infTypeI σ) (-1) := fun τ ↦ by
  rcases eq_or_conjugate_eq σ τ with rfl | h
  · simp [infTypeI, conjugate_ne τ]
  · have hτ : τ ≠ σ := fun e ↦ conjugate_ne σ (e ▸ h)
    simp [infTypeI, hτ, h]

theorem psi_compat (σ : K →+* ℂ) (a : 𝓞 K) (x : Kˣ) (hxa : (x : K) = algebraMap (𝓞 K) K a)
    (ha : a - 1 ∈ (modulusI K).finitePart)
    (hmem : Ideal.span {a} ∈ integralIdealsPrimeTo (modulusI K)) :
    psiIntegral σ ⟨_, hmem⟩ * (infTypeI σ).embeddingCharacter x = 1 := by
  refine Units.ext ?_
  rw [Units.val_mul, coe_embeddingCharacter_infTypeI, Units.val_one, coe_psiIntegral,
    primaryGen_eq (sub_one_mem_modulusI_iff.mp ha) rfl, ← hxa]
  exact mul_inv_cancel₀ ((map_ne_zero_iff _ σ.injective).mpr x.ne_zero)

/-- **`ψ_i` as Hecke's ideal data** of modulus `(1 + i)³`. -/
def psiData (σ : K →+* ℂ) : IdealData K (modulusI K) :=
  IdealData.ofIntegral (psiIntegral σ) (infTypeI σ) (psi_compat σ)

@[simp]
theorem psiData_infType (σ : K →+* ℂ) : (psiData σ).infType = infTypeI σ :=
  rfl

/-- **`ψ_i` as a TauCeti Grössencharakter** of modulus `(1 + i)³`. -/
def psiI (σ : K →+* ℂ) : Grossencharacter K (modulusI K) :=
  (psiData σ).toGrossencharacter (isPureType_infTypeI σ)

/-- At a prime `𝔭 ∤ 2`, the ideal weight of `ψ_i` is `σ(π)`, `π` the primary generator. -/
theorem psiData_weight_prime (σ : K →+* ℂ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∈ integralIdealsPrimeTo (modulusI K)) :
    (psiData σ).weight v.asIdeal = σ (algebraMap (𝓞 K) K (primaryGen ⟨_, hv⟩)) := by
  rw [psiData, IdealData.weight_ofIntegral,
    MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo _ hv]
  rfl

/-! ### Ramification at `1 + i` -/

/-- `i` as an element of `Kˣ`. -/
def iUnit : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom (isUnit_gi K).unit

theorem coe_iUnit : ((iUnit : Kˣ) : K) = algebraMap (𝓞 K) K (gi K) :=
  rfl

theorem toPrincipalIdeal_iUnit : toPrincipalIdeal (𝓞 K) K (iUnit (K := K)) = 1 := by
  refine Units.ext ?_
  rw [coe_toPrincipalIdeal, coe_iUnit, ← FractionalIdeal.coeIdeal_span_singleton,
    Ideal.span_singleton_eq_top.mpr (isUnit_gi K), FractionalIdeal.coeIdeal_top, Units.val_one]

theorem valuation_iUnit (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (iUnit (K := K)) = 1 := by
  rw [coe_iUnit, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  exact fun h ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (isUnit_gi K))

theorem sigma_iUnit_ne_one (σ : K →+* ℂ) : σ (iUnit (K := K)) ≠ 1 := by
  rw [← map_one σ, Ne, σ.injective.eq_iff, coe_iUnit]
  exact (IsCyclotomicExtension.zeta_spec 4 ℚ K).ne_one (by norm_num)

/-- **`ψ_i` is ramified at `1 + i`**, seen on the global unit `i`. -/
theorem conductorExponent_psiData_ne_zero (σ : K →+* ℂ) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ (modulusI K).support) :
    (psiData σ).toHeckeCharacter.conductorExponent v ≠ 0 := by
  have hγ : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal ∣ (modulusI K).finitePart → w ≠ v →
      w.valuation K ((iUnit (K := K) : K) - 1) ≤
        WithZero.exp (-((modulusI K).exponent w : ℤ)) := fun w hw hne ↦
    absurd (eq_of_mem_support (((modulusI K).mem_support_iff w).mpr hw) hv) hne
  refine (psiData σ).conductorExponent_ne_zero_of_algebraMap (valuation_iUnit v) hγ ?_
  have h1 : (⟨_, toPrincipalIdeal_mem_of_away (valuation_iUnit v) hγ⟩ : idealsPrimeTo _) = 1 :=
    Subtype.ext toPrincipalIdeal_iUnit
  rw [h1, map_one, one_mul, archValue_eq_embeddingCharacter, psiData_infType, Ne, Units.ext_iff,
    coe_embeddingCharacter_infTypeI, Units.val_one, inv_eq_one]
  exact sigma_iUnit_ne_one σ

/-- **TauCeti's primitive unitary weight of `ψ_i`** is `σ(π_𝔞) N(𝔞)^{−1/2}` on the ideals prime to
`1 + i` and `0` on the others: the general constructor, calibrated. -/
theorem unitaryIdealWeight_psiData (σ : K →+* ℂ) :
    (psiData σ).toHeckeCharacter.unitaryIdealWeight =
      (psiData σ).unitaryWeight (isPureType_infTypeI σ) :=
  (psiData σ).unitaryIdealWeight_eq (isPureType_infTypeI σ)
    fun _ hv ↦ conductorExponent_psiData_ne_zero σ hv

end TauTrack.Grossen.GaussianPsi
