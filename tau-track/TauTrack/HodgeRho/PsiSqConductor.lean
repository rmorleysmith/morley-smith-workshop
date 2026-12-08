import TauTrack.HodgeRho.PsiSqIdelic

/-!
# The conductor of `Ψ²` is `(6)`

The Grössencharakter `Ψ²` of `PsiSqIdelic` has modulus `(6)`. Here its conductor is exactly
`(6)`, and its primitive weight gives `L(f₁₆ ⊗ f₂₇, s)`.

* `absNorm_ne_two`, `absNorm_ne_three`: **no ideal of `ℤ[ζ₁₂]` has norm `2` or `3`**: the norm is
  `a² + b²` with `a + bi = N_{K/ℚ(i)}` and `c² − cd + d²` with `c + dρ = N_{K/ℚ(ρ)}`.
* `pTwo`, `pThree`: **the primes `𝔭₂ = (1 + ζ³)` and `𝔭₃ = (2 − ζ²)`**, of norms `4` and `9`
  (`isPrime_of_absNorm_eq_sq`); `pTwo_sq`, `pThree_sq`, `span_six_eq`: **`𝔭₂² = (2)`,
  `𝔭₃² = (3)` and `(6) = 𝔭₂² 𝔭₃²`**, from `(1 + ζ³)² = 2ζ³` and `(2 − ζ²)² = 3(1 − ζ²)`;
  `mem_support_modSix`, `exponent_modSix`: the primes of `(6)`, each with exponent `2`.
* `one_lt_conductorExponent`: a ramification criterion with depth, from `LocalGlobal`'s
  `IdealData.lt_conductorExponent_of_algebraMap`; `psiC_sq_coord_of_units`: `Ψ(π)²` from the
  units of the two primary associates.
* `cTwo`, `cThree`: **the witnesses** `g₂ = 1 + 3(1 + i)ρ ≡ 1 mod 𝔭₂ 𝔭₃²` and
  `g₃ = 1 + 2(1 − ρ) ≡ 1 mod 𝔭₂² 𝔭₃`, at which `Ψ(g)²` differs from `τ₁⁴ τ₅² τ̄₅²(g)` by `−1` and
  by `w¹⁶` (`chiI_cTwo`, `chiR_cTwo`, `chiI_cThree`, `chiR_cThree`).
* `conductorExponent_psiSq`: **`a_𝔭(Ψ²) = 2` at `𝔭₂` and `𝔭₃`**; `finiteConductor_psiSq`:
  **the conductor of `Ψ²` is `(6)`**, of norm `1296` (`absNorm_finiteConductor_psiSq`).
* `unitaryIdealWeight_psiSq`: **TauCeti's primitive unitary weight of `Ψ²` is `Ψ₀² = Ψ² N⁻²`**;
  `LSeries_unitaryIdealWeight_psiSq`: **its `L`-series is `L(f₁₆ ⊗ f₂₇, s + 2)`** on `Re s > 1`.

Classical sources: L. Washington, *Introduction to Cyclotomic Fields*, Chapter 2 (the primes
above `2` and `3` in `ℚ(ζ₁₂)`); J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6, (6.5)
and (6.12) (conductors of Grössencharaktere); E. Hecke, Math. Z. 6 (1920), §1.
-/

noncomputable section

namespace TauTrack.HodgeRho.PsiSqIdelic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions TauTrack.Grossen
open TauTrack TauTrack.S56 TauTrack.S69 TauTrack.S69.CycloTwelve TauTrack.S69.HeckeSplit
  TauTrack.S69.PsiIdeal TauTrack.Zeta12.JacobiHecke TauTrack.HodgeRho.PsiCross
  TauTrack.HodgeRho.RankinPsiSq
open scoped NumberField ComplexConjugate nonZeroDivisors

local notation "ℤ[i]" => GaussianInt

/-! ### No ideal of norm `2` or `3` -/

theorem nrmE_ne_two (z : Zω) : nrmE z ≠ 2 := by
  intro h
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) h
  simp only [nrmE] at h4
  push_cast at h4
  generalize (z.re : ZMod 4) = a at h4
  generalize (z.im : ZMod 4) = b at h4
  revert a b
  decide

theorem sq_add_sq_ne_three (a b : ℤ) : a ^ 2 + b ^ 2 ≠ 3 := by
  intro h
  have h4 := congrArg (Int.cast : ℤ → ZMod 4) h
  push_cast at h4
  generalize (a : ZMod 4) = x at h4
  generalize (b : ZMod 4) = y at h4
  revert x y
  decide

/-- **No ideal of `ℤ[ζ₁₂]` has norm `2`**: the norm is `c² − cd + d²` with `c + dρ = N_{K/ℚ(ρ)}`. -/
theorem absNorm_ne_two (I : Ideal (𝓞 Kz)) : Ideal.absNorm I ≠ 2 := by
  obtain ⟨x, rfl⟩ := exists_span I
  rw [← coord_coords x, absNorm_span_coord]
  intro h
  have h2 : normC (coords x) = 2 := by have := normC_nonneg (coords x); omega
  rw [← nrm_toZw_normRho] at h2
  exact nrmE_ne_two _ h2

/-- **No ideal of `ℤ[ζ₁₂]` has norm `3`**: the norm is `a² + b²` with `a + bi = N_{K/ℚ(i)}`. -/
theorem absNorm_ne_three (I : Ideal (𝓞 Kz)) : Ideal.absNorm I ≠ 3 := by
  obtain ⟨x, rfl⟩ := exists_span I
  rw [← coord_coords x, absNorm_span_coord]
  intro h
  have h3 : normC (coords x) = 3 := by have := normC_nonneg (coords x); omega
  exact sq_add_sq_ne_three _ _ h3

/-- An ideal of norm `p²` is prime when no ideal has norm `p`. -/
theorem irreducible_of_absNorm_eq_sq {P : Ideal (𝓞 Kz)} {p : ℕ} (hp : p.Prime)
    (hP : Ideal.absNorm P = p ^ 2) (hne : ∀ I : Ideal (𝓞 Kz), Ideal.absNorm I ≠ p) :
    Irreducible P := by
  refine ⟨fun hu ↦ ?_, @fun A B hAB ↦ ?_⟩
  · rw [Ideal.isUnit_iff] at hu
    rw [hu, Ideal.absNorm_top] at hP
    exact absurd hP (Nat.one_lt_pow two_ne_zero hp.one_lt).ne
  · have hdvd : Ideal.absNorm A ∣ p ^ 2 := ⟨Ideal.absNorm B, by rw [← hP, hAB, map_mul]⟩
    obtain ⟨k, hk, hA⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    interval_cases k
    · left
      rw [pow_zero, Ideal.absNorm_eq_one_iff] at hA
      rw [hA, Ideal.isUnit_iff]
    · exact absurd (by rw [hA, pow_one]) (hne A)
    · right
      have h := hP
      rw [hAB, map_mul, hA] at h
      have hB : Ideal.absNorm B = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (h.trans (mul_one _).symm)
      rw [Ideal.absNorm_eq_one_iff] at hB
      rw [hB, Ideal.isUnit_iff]

theorem isPrime_of_absNorm_eq_sq {P : Ideal (𝓞 Kz)} {p : ℕ} (hp : p.Prime)
    (hP : Ideal.absNorm P = p ^ 2) (hne : ∀ I : Ideal (𝓞 Kz), Ideal.absNorm I ≠ p) :
    P.IsPrime :=
  Ideal.isPrime_of_prime
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_absNorm_eq_sq hp hP hne))

theorem ne_bot_of_absNorm_eq_sq {P : Ideal (𝓞 Kz)} {p : ℕ} (hp : p.Prime)
    (hP : Ideal.absNorm P = p ^ 2) : P ≠ ⊥ := by
  rintro rfl
  rw [Ideal.absNorm_bot] at hP
  exact (pow_pos hp.pos 2).ne hP

/-! ### The primes `𝔭₂ = (1 + i)` and `𝔭₃ = (1 − ρ)` -/

/-- `1 + i`, with `i = ζ³`. -/
abbrev piTwo : 𝓞 Kz := 1 + ζ ^ 3

/-- `2 − ζ² = 1 − ρ`, with `ρ = ζ⁴ = ζ² − 1`. -/
abbrev piThree : 𝓞 Kz := 2 - ζ ^ 2

theorem coord_piTwo : coord ![1, 0, 0, 1] = piTwo := by simp [coord]

theorem coord_piThree : coord ![2, 0, -1, 0] = piThree := by
  simp [coord]
  ring

theorem absNorm_piTwo : Ideal.absNorm (Ideal.span {piTwo}) = 2 ^ 2 := by
  rw [← coord_piTwo, absNorm_span_coord]
  decide

theorem absNorm_piThree : Ideal.absNorm (Ideal.span {piThree}) = 3 ^ 2 := by
  rw [← coord_piThree, absNorm_span_coord]
  decide

/-- **The prime `𝔭₂ = (1 + i)` above `2`**, of norm `4`. -/
def pTwo : HeightOneSpectrum (𝓞 Kz) where
  asIdeal := Ideal.span {piTwo}
  isPrime := isPrime_of_absNorm_eq_sq Nat.prime_two absNorm_piTwo absNorm_ne_two
  ne_bot := ne_bot_of_absNorm_eq_sq Nat.prime_two absNorm_piTwo

/-- **The prime `𝔭₃ = (1 − ρ)` above `3`**, of norm `9`. -/
def pThree : HeightOneSpectrum (𝓞 Kz) where
  asIdeal := Ideal.span {piThree}
  isPrime := isPrime_of_absNorm_eq_sq Nat.prime_three absNorm_piThree absNorm_ne_three
  ne_bot := ne_bot_of_absNorm_eq_sq Nat.prime_three absNorm_piThree

theorem pTwo_asIdeal : pTwo.asIdeal = Ideal.span {piTwo} :=
  rfl

theorem pThree_asIdeal : pThree.asIdeal = Ideal.span {piThree} :=
  rfl

theorem pTwo_ne_pThree : pTwo ≠ pThree := by
  intro h
  have h2 : Ideal.absNorm pTwo.asIdeal = 2 ^ 2 := absNorm_piTwo
  have h3 : Ideal.absNorm pThree.asIdeal = 3 ^ 2 := absNorm_piThree
  rw [h] at h2
  omega

theorem isUnit_zeta : IsUnit ζ :=
  zeta_prim.isUnit (by norm_num)

theorem piTwo_sq : piTwo ^ 2 = 2 * ζ ^ 3 := by
  linear_combination (ζ ^ 2 + 1) * zeta_rel

theorem piThree_sq : piThree ^ 2 = 3 * (1 - ζ ^ 2) := by
  linear_combination zeta_rel

theorem isUnit_one_sub_zeta_sq : IsUnit (1 - ζ ^ 2 : 𝓞 Kz) :=
  IsUnit.of_mul_eq_one (ζ ^ 2) (by linear_combination -zeta_rel)

/-- `𝔭₂² = (2)`. -/
theorem pTwo_sq : pTwo.asIdeal ^ 2 = Ideal.span {2} := by
  rw [pTwo_asIdeal, Ideal.span_singleton_pow, piTwo_sq,
    Ideal.span_singleton_mul_right_unit (isUnit_zeta.pow 3)]

/-- `𝔭₃² = (3)`. -/
theorem pThree_sq : pThree.asIdeal ^ 2 = Ideal.span {3} := by
  rw [pThree_asIdeal, Ideal.span_singleton_pow, piThree_sq,
    Ideal.span_singleton_mul_right_unit isUnit_one_sub_zeta_sq]

/-- **`(6) = 𝔭₂² 𝔭₃²`.** -/
theorem span_six_eq : Ideal.span {(6 : 𝓞 Kz)} = pTwo.asIdeal ^ 2 * pThree.asIdeal ^ 2 := by
  rw [pTwo_sq, pThree_sq, Ideal.span_singleton_mul_span_singleton]
  norm_num

/-- **The primes of `(6)` are `𝔭₂` and `𝔭₃`.** -/
theorem mem_support_modSix {v : HeightOneSpectrum (𝓞 Kz)} :
    v ∈ modSix.support ↔ v = pTwo ∨ v = pThree := by
  rw [Modulus.mem_support_iff, finitePart_modSix, span_six_eq]
  constructor
  · intro h
    rcases v.prime.dvd_or_dvd h with h | h
    · exact Or.inl (HeightOneSpectrum.asIdeal_injective
        ((prime_dvd_prime_iff_eq v.prime pTwo.prime).mp (v.prime.dvd_of_dvd_pow h)))
    · exact Or.inr (HeightOneSpectrum.asIdeal_injective
        ((prime_dvd_prime_iff_eq v.prime pThree.prime).mp (v.prime.dvd_of_dvd_pow h)))
  · rintro (rfl | rfl)
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ two_ne_zero) _
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ two_ne_zero) _

theorem absNorm_six : Ideal.absNorm (Ideal.span {(6 : 𝓞 Kz)}) = 1296 := by
  rw [span_six_eq, map_mul, map_pow, map_pow]
  show (Ideal.absNorm (Ideal.span {piTwo})) ^ 2 * (Ideal.absNorm (Ideal.span {piThree})) ^ 2 = _
  rw [absNorm_piTwo, absNorm_piThree]
  norm_num

/-- The exponents of `(6)` are at most `2`. -/
theorem exponent_modSix_le_two (v : HeightOneSpectrum (𝓞 Kz)) : modSix.exponent v ≤ 2 := by
  by_contra h
  have h3 : v.asIdeal ^ 3 ∣ modSix.finitePart :=
    (modSix.pow_dvd_finitePart_iff_le_exponent v).mpr (by omega)
  have hv : v ∈ modSix.support :=
    (Modulus.mem_support_iff _ _).mpr (dvd_trans (dvd_pow_self _ (by norm_num)) h3)
  have hN := map_dvd Ideal.absNorm h3
  rw [finitePart_modSix, absNorm_six, map_pow] at hN
  rcases mem_support_modSix.mp hv with rfl | rfl
  · rw [pTwo_asIdeal, absNorm_piTwo] at hN
    norm_num at hN
  · rw [pThree_asIdeal, absNorm_piThree] at hN
    norm_num at hN

theorem exponent_modSix {v : HeightOneSpectrum (𝓞 Kz)} (hv : v ∈ modSix.support) :
    modSix.exponent v = 2 := by
  refine le_antisymm (exponent_modSix_le_two v)
    ((modSix.pow_dvd_finitePart_iff_le_exponent v).mp ?_)
  rw [finitePart_modSix, span_six_eq]
  rcases mem_support_modSix.mp hv with rfl | rfl
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _

/-! ### Ramification of `Ψ²` at `𝔭₂` and `𝔭₃` -/

theorem notMem_of_sub_one_mem {v : HeightOneSpectrum (𝓞 Kz)} {g : 𝓞 Kz}
    (h : g - 1 ∈ v.asIdeal) : g ∉ v.asIdeal := fun hg ↦
  v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    have := v.asIdeal.sub_mem hg h
    rwa [sub_sub_cancel] at this))

/-- `(g)` is prime to `6` when `g ≡ 1` modulo `𝔭₂` and `𝔭₃`. -/
theorem span_mem_of_sub_one_mem {g : 𝓞 Kz} (h2 : g - 1 ∈ pTwo.asIdeal)
    (h3 : g - 1 ∈ pThree.asIdeal) : Ideal.span {g} ∈ integralIdealsPrimeTo modSix := by
  refine Ideal.isPrimeTo_iff.mpr ⟨?_, fun w hw hdvd ↦ ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]
    rintro rfl
    exact notMem_of_sub_one_mem h2 (zero_mem _)
  · rw [Ideal.dvd_span_singleton] at hdvd
    rcases mem_support_modSix.mp (Finset.mem_coe.mp hw) with rfl | rfl
    · exact notMem_of_sub_one_mem h2 hdvd
    · exact notMem_of_sub_one_mem h3 hdvd

/-- `Ψ²((g))` from the ideal data, for `g` integral and prime to `6`. -/
theorem psiSqData_ideal_mk0 {g : 𝓞 Kz} (hg0 : (g : Kz) ≠ 0)
    (hint : Ideal.span {g} ∈ integralIdealsPrimeTo modSix)
    (hmem : toPrincipalIdeal (𝓞 Kz) Kz (Units.mk0 (g : Kz) hg0) ∈ idealsPrimeTo modSix) :
    (psiSqData.ideal ⟨_, hmem⟩ : ℂ) = psiC g ^ 2 := by
  have e : (⟨_, hmem⟩ : idealsPrimeTo modSix) =
      NumberFieldArithmetic.integralIdealsAwayHom Kz modSix.support ⟨_, hint⟩ := by
    refine Subtype.ext (Units.ext ?_)
    simp only [NumberFieldArithmetic.coe_integralIdealsAwayHom, coe_toPrincipalIdeal,
      Units.val_mk0, FractionalIdeal.coeIdeal_span_singleton]
  rw [e, psiSqData, IdealData.ofIntegral_ideal_apply, coe_psiSqIntegral]
  show psiCHom (Ideal.span {g}) ^ 2 = _
  rw [psiCHom_span]

/-- **The ramification criterion for `Ψ²`**: if `g ≡ 1` modulo `𝔭₂` and `𝔭₃`, `g ≡ 1 mod 𝔮²` at
the prime `𝔮 ≠ 𝔭` of `(6)`, and `Ψ(g)² ≠ τ₁(g)⁴ τ₅(g)² τ̄₅(g)²`, then `a_𝔭(Ψ²) ≥ 2`. -/
theorem one_lt_conductorExponent {v : HeightOneSpectrum (𝓞 Kz)} (hv : v ∈ modSix.support)
    {g : 𝓞 Kz} (h2 : g - 1 ∈ pTwo.asIdeal) (h3 : g - 1 ∈ pThree.asIdeal)
    (hother : ∀ w ∈ modSix.support, w ≠ v → g - 1 ∈ w.asIdeal ^ 2)
    (hval : psiC g ^ 2 ≠ tau1 (g : Kz) ^ 4 * tau5 (g : Kz) ^ 2 * conj (tau5 (g : Kz)) ^ 2) :
    1 < psiSqData.toHeckeCharacter.conductorExponent v := by
  have hint := span_mem_of_sub_one_mem h2 h3
  have hg0 : (g : Kz) ≠ 0 := by
    intro h
    exact notMem_of_sub_one_mem h2 (by rw [RingOfIntegers.coe_eq_zero_iff.mp h]; exact zero_mem _)
  have hgv : g - 1 ∈ v.asIdeal := by
    rcases mem_support_modSix.mp hv with rfl | rfl
    exacts [h2, h3]
  have hsub : ((Units.mk0 (g : Kz) hg0 : Kzˣ) : Kz) - 1 = algebraMap (𝓞 Kz) Kz (g - 1) := by
    rw [Units.val_mk0, map_sub, map_one]
  have hγv : v.valuation Kz ((Units.mk0 (g : Kz) hg0 : Kzˣ) : Kz) = 1 := by
    rw [Units.val_mk0, RingOfIntegers.coe_eq_algebraMap, valuation_of_algebraMap,
      intValuation_eq_one_iff]
    exact notMem_of_sub_one_mem hgv
  have hγm : v.valuation Kz (((Units.mk0 (g : Kz) hg0 : Kzˣ) : Kz) - 1) ≤
      WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [hsub, valuation_of_algebraMap, intValuation_le_pow_iff_mem, pow_one]
    exact hgv
  have hγ : ∀ w : HeightOneSpectrum (𝓞 Kz), w.asIdeal ∣ modSix.finitePart → w ≠ v →
      w.valuation Kz (((Units.mk0 (g : Kz) hg0 : Kzˣ) : Kz) - 1) ≤
        WithZero.exp (-(modSix.exponent w : ℤ)) := by
    intro w hw hne
    rw [hsub, valuation_of_algebraMap, intValuation_le_pow_iff_mem]
    exact Ideal.pow_le_pow_right (exponent_modSix_le_two w)
      (hother w ((Modulus.mem_support_iff _ _).mpr hw) hne)
  have hX : tau1 (g : Kz) ^ 4 * tau5 (g : Kz) ^ 2 * conj (tau5 (g : Kz)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hg0))
      (pow_ne_zero _ ((map_ne_zero _).mpr hg0)))
      (pow_ne_zero _ ((map_ne_zero _).mpr ((map_ne_zero _).mpr hg0)))
  refine psiSqData.lt_conductorExponent_of_algebraMap hγv hγm hγ fun h ↦ hval ?_
  rw [Units.ext_iff, Units.val_mul, Units.val_one, archValue_eq_embeddingCharacter,
    psiSqData_infType, coe_embeddingCharacter_infTypeSq, psiSqData_ideal_mk0 hg0 hint,
    Units.val_mk0] at h
  exact (mul_inv_eq_one₀ hX).mp h

/-! ### The two witnesses -/

/-- **`Ψ(π)² = (u_i u_ρ)² τ₁(π)⁴ τ₅(π)² τ̄₅(π)²`**, given the units `u_i`, `u_ρ` of the primary
associates of `N_{K/ℚ(i)} π` and `N_{K/ℚ(ρ)} π`. -/
theorem psiC_sq_coord_of_units {c : Fin 4 → ℤ} {uI uR : ℂ}
    (hI : chiI (toGI (normI c)) = uI * GaussianInt.toComplex (toGI (normI c)))
    (hR : chiR (toZw (normRho c)) = uR * embRhoC (toZw (normRho c))) :
    psiC (coord c) ^ 2 = (uI * uR) ^ 2 *
      (tau1 (coord c : Kz) ^ 4 * tau5 (coord c : Kz) ^ 2 * conj (tau5 (coord c : Kz)) ^ 2) := by
  rw [psiC, n1, n2, coords_coord, hI, hR, toComplex_toGI_normI, embRhoC_toZw_normRho, tau1_coord,
    conj_tau5_coord, tau5_coord]
  ring

/-- The witness at `𝔭₂`: `g₂ = −2 − 3ζ + 3ζ² = 1 + 3(1 + i)ρ`. -/
abbrev cTwo : Fin 4 → ℤ := ![-2, -3, 3, 0]

/-- The witness at `𝔭₃`: `g₃ = 5 − 2ζ² = 1 + 2(1 − ρ)`. -/
abbrev cThree : Fin 4 → ℤ := ![5, 0, -2, 0]

theorem coord_cTwo_sub_one : coord cTwo - 1 = piTwo * (3 * ζ ^ 4) := by
  simp [coord]
  linear_combination (-3 * (ζ ^ 3 + ζ + 1)) * zeta_rel

theorem coord_cThree_sub_one : coord cThree - 1 = 2 * piThree := by
  simp [coord]
  ring

/-- `N_{K/ℚ(i)} g₂ = −2 + 15i ≡ i mod (1 + i)³`: its primary associate is `−i(−2 + 15i)`. -/
theorem chiI_cTwo : chiI (toGI (normI cTwo)) =
    -Complex.I * GaussianInt.toComplex (toGI (normI cTwo)) := by
  have hag : (⟨15, 2⟩ : ℤ[i]) = ⟨0, -1⟩ * toGI (normI cTwo) := by decide
  have hcop : IsCoprime (ladderGauss.nrm (toGI (normI cTwo))) ladderGauss.f := by
    rw [nrm_toGI_normI]
    exact ⟨1, -114, by decide⟩
  have hprim : ladderGauss.Primary (⟨15, 2⟩ : ℤ[i]) := ⟨⟨4, -3⟩, by decide⟩
  have hu : (⟨0, -1⟩ : ℤ[i]) * star ⟨0, -1⟩ = 1 := by decide
  rw [chiI, prim_eq ladderGauss hcop hprim hu hag, hag, map_mul]
  simp [GaussianInt.toComplex_def]

/-- `N_{K/ℚ(ρ)} g₂ = −17 − 12ρ` is primary. -/
theorem chiR_cTwo : chiR (toZw (normRho cTwo)) = 1 * embRhoC (toZw (normRho cTwo)) := by
  rw [one_mul, chiR, prim_primary ladderRho (a := toZw (normRho cTwo))
    (primary_of_six_rho (by decide) (by decide))]

/-- `N_{K/ℚ(i)} g₃ = 19 ≡ −1 mod (1 + i)³`: its primary associate is `−19`. -/
theorem chiI_cThree : chiI (toGI (normI cThree)) =
    -1 * GaussianInt.toComplex (toGI (normI cThree)) := by
  have hag : (⟨-19, 0⟩ : ℤ[i]) = ⟨-1, 0⟩ * toGI (normI cThree) := by decide
  have hcop : IsCoprime (ladderGauss.nrm (toGI (normI cThree))) ladderGauss.f := by
    rw [nrm_toGI_normI]
    exact ⟨1, -180, by decide⟩
  have hprim : ladderGauss.Primary (⟨-19, 0⟩ : ℤ[i]) := ⟨⟨-5, 5⟩, by decide⟩
  have hu : (⟨-1, 0⟩ : ℤ[i]) * star ⟨-1, 0⟩ = 1 := by decide
  rw [chiI, prim_eq ladderGauss hcop hprim hu hag, hag, map_mul]
  simp [GaussianInt.toComplex_def]

/-- `N_{K/ℚ(ρ)} g₃ = 5 − 16ρ ≡ ρ² mod 3`: its primary associate is `ρ(5 − 16ρ) = 16 + 21ρ`. -/
theorem chiR_cThree : chiR (toZw (normRho cThree)) =
    F1Form.w24 ^ 8 * embRhoC (toZw (normRho cThree)) := by
  have hag : (⟨16, 21⟩ : Zω) = ⟨0, 1⟩ * toZw (normRho cThree) := by
    ext <;> simp [toZw, normRho]
  have hcop : IsCoprime (ladderRho.nrm (toZw (normRho cThree))) ladderRho.f := by
    rw [nrm_toZw_normRho]
    exact ⟨1, -120, by decide⟩
  have hprim : ladderRho.Primary (⟨16, 21⟩ : Zω) := by
    show (3 : Zω) ∣ _ - 1
    refine (three_dvd_iff _).mpr ⟨?_, ?_⟩ <;> simp <;> decide
  have hu : (⟨0, 1⟩ : Zω) * star ⟨0, 1⟩ = 1 := by
    ext <;> simp
  rw [chiR, prim_eq ladderRho hcop hprim hu hag, hag, map_mul, embRhoC_apply, ThetaCoeffs.embR]
  simp

theorem w24_pow_sixteen_ne_one : F1Form.w24 ^ 16 ≠ 1 :=
  isPrimitiveRoot_w24.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)

/-! ### The conductor -/

/-- **`a_{𝔭}(Ψ²) = 2` at `𝔭₂` and `𝔭₃`.** -/
theorem conductorExponent_psiSq {v : HeightOneSpectrum (𝓞 Kz)} (hv : v ∈ modSix.support) :
    psiSqData.toHeckeCharacter.conductorExponent v = 2 := by
  refine le_antisymm ((psiSqData.conductorExponent_le v).trans (exponent_modSix_le_two v)) ?_
  have hX (c : Fin 4 → ℤ) (hc : (coord c : Kz) ≠ 0) {κ : ℂ} (hκ : κ ≠ 1) :
      κ * (tau1 (coord c : Kz) ^ 4 * tau5 (coord c : Kz) ^ 2 * conj (tau5 (coord c : Kz)) ^ 2) ≠
        tau1 (coord c : Kz) ^ 4 * tau5 (coord c : Kz) ^ 2 * conj (tau5 (coord c : Kz)) ^ 2 := by
    intro h
    refine hκ (mul_right_cancel₀ ?_ (h.trans (one_mul _).symm))
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hc))
      (pow_ne_zero _ ((map_ne_zero _).mpr hc)))
      (pow_ne_zero _ ((map_ne_zero _).mpr ((map_ne_zero _).mpr hc)))
  rcases mem_support_modSix.mp hv with rfl | rfl
  · have h2 : coord cTwo - 1 ∈ pTwo.asIdeal :=
      Ideal.mem_span_singleton.mpr ⟨_, coord_cTwo_sub_one⟩
    have h3sq : coord cTwo - 1 ∈ pThree.asIdeal ^ 2 := by
      rw [pThree_sq, coord_cTwo_sub_one]
      exact Ideal.mem_span_singleton.mpr ⟨piTwo * ζ ^ 4, by ring⟩
    have h3 : coord cTwo - 1 ∈ pThree.asIdeal := Ideal.pow_le_self two_ne_zero h3sq
    refine one_lt_conductorExponent hv h2 h3 (fun w hw hne ↦ ?_) ?_
    · rcases mem_support_modSix.mp hw with rfl | rfl
      · exact absurd rfl hne
      · exact h3sq
    · rw [psiC_sq_coord_of_units chiI_cTwo chiR_cTwo]
      refine hX cTwo ?_ (by norm_num [mul_pow])
      intro h0
      exact notMem_of_sub_one_mem h2
        (by rw [RingOfIntegers.coe_eq_zero_iff.mp h0]; exact zero_mem _)
  · have h3 : coord cThree - 1 ∈ pThree.asIdeal :=
      Ideal.mem_span_singleton.mpr ⟨2, by rw [coord_cThree_sub_one, mul_comm]⟩
    have h2sq : coord cThree - 1 ∈ pTwo.asIdeal ^ 2 := by
      rw [pTwo_sq, coord_cThree_sub_one]
      exact Ideal.mem_span_singleton.mpr ⟨piThree, rfl⟩
    have h2 : coord cThree - 1 ∈ pTwo.asIdeal := Ideal.pow_le_self two_ne_zero h2sq
    refine one_lt_conductorExponent hv h2 h3 (fun w hw hne ↦ ?_) ?_
    · rcases mem_support_modSix.mp hw with rfl | rfl
      · exact h2sq
      · exact absurd rfl hne
    · rw [psiC_sq_coord_of_units chiI_cThree chiR_cThree]
      refine hX cThree ?_ ?_
      · intro h0
        exact notMem_of_sub_one_mem h2
          (by rw [RingOfIntegers.coe_eq_zero_iff.mp h0]; exact zero_mem _)
      · rw [mul_pow, ← pow_mul]
        simpa using w24_pow_sixteen_ne_one

/-- **The conductor of `Ψ²` is `(6)`.** -/
theorem finiteConductor_psiSq :
    psiSqData.toHeckeCharacter.finiteConductor = Ideal.span {(6 : 𝓞 Kz)} := by
  have h𝔣 : psiSqData.toHeckeCharacter.finiteConductor ∣ Ideal.span {(6 : 𝓞 Kz)} := by
    have := psiSqGross.finiteConductor_dvd_finitePart
    rw [finitePart_modSix] at this
    exact this
  have hc : IsCoprime (pTwo.asIdeal ^ 2) (pThree.asIdeal ^ 2) :=
    (Ideal.isCoprime_iff_sup_eq.mpr (pTwo.isMaximal.coprime_of_ne pThree.isMaximal
      fun h ↦ pTwo_ne_pThree (HeightOneSpectrum.asIdeal_injective h))).pow
  have h6 : Ideal.span {(6 : 𝓞 Kz)} ∣ psiSqData.toHeckeCharacter.finiteConductor := by
    rw [span_six_eq]
    exact hc.mul_dvd
      ((HeckeCharacter.pow_dvd_finiteConductor_iff _ _ _).mpr
        (conductorExponent_psiSq (mem_support_modSix.mpr (Or.inl rfl))).ge)
      ((HeckeCharacter.pow_dvd_finiteConductor_iff _ _ _).mpr
        (conductorExponent_psiSq (mem_support_modSix.mpr (Or.inr rfl))).ge)
  exact le_antisymm (Ideal.dvd_iff_le.mp h6) (Ideal.dvd_iff_le.mp h𝔣)

/-- `N((6)) = 6⁴ = 1296`. -/
theorem absNorm_finiteConductor_psiSq :
    Ideal.absNorm psiSqData.toHeckeCharacter.finiteConductor = 1296 := by
  rw [finiteConductor_psiSq, absNorm_six]

/-! ### The primitive weight and the L-series -/

/-- **The primitive weight of `Ψ²` is `Ψ₀² = Ψ² N⁻²`**: `Ψ²` is ramified at both primes of
`(6)`, so its primitive weight is the unitary twist extended by zero. -/
theorem unitaryIdealWeight_psiSq :
    psiSqData.toHeckeCharacter.unitaryIdealWeight = psiZero ^ 2 := by
  rw [psiSqData.unitaryIdealWeight_eq isPureType_infTypeSq
    (fun v hv ↦ by rw [conductorExponent_psiSq hv]; norm_num)]
  refine Subtype.ext ?_
  show psiSqData.twistedWeight (-4) = (psiZero ^ 2).val
  rw [IdealData.twistedWeight, psiSqData_weight, UnitaryIdealWeight.val_pow]
  show _ = MultiplicativeIdealWeight.normTwist 1 psiRaw ^ 2
  rw [MultiplicativeIdealWeight.normTwist_pow]
  norm_num

/-- **The L-series of the primitive weight of `Ψ²` is `L(f₁₆ ⊗ f₂₇, s + 2)`** on `Re s > 1`. -/
theorem LSeries_unitaryIdealWeight_psiSq {s : ℂ} (hs : 1 < s.re) :
    LSeries (normCoeff Kz psiSqData.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction)
      s = LRS (s + 2) := by
  rw [unitaryIdealWeight_psiSq, LRS,
    heckePsiSq.eq_LSeries (by simp only [Complex.sub_re, Complex.add_re]; norm_num; linarith),
    LSeries_natCast_mul]
  congr 1
  ring

end TauTrack.HodgeRho.PsiSqIdelic
