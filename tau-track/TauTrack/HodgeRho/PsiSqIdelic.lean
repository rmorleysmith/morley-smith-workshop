import TauTrack.Grossen.OfIntegral
import TauTrack.Grossen.LocalGlobal
import TauTrack.HodgeRho.RankinPsiSq
import TauTrack.HodgeRho.PsiCrossCone

/-!
# `Ψ²` over `ℚ(ζ₁₂)` as a Grössencharakter of modulus `(6)`

S69's `Ψ` on the ideals of `ℤ[ζ₁₂]` prime to `6` (`psiRaw`) is
`Ψ((π)) = χ_i(N_{K/ℚ(i)} π) · χ_ρ(N_{K/ℚ(ρ)} π)` (`psiC`), with `χ_i` and `χ_ρ` the primary
normalisations in `ℤ[i]` (`≡ 1 mod 2 + 2i`) and `ℤ[ρ]` (`≡ 1 mod 3`). Its square is Hecke's ideal
character behind `L(f₁₆ ⊗ f₂₇, s)` (`RankinPsiSq`). Here `Ψ²` becomes Hecke's ideal data of
modulus `(6)` through `IdealData.ofIntegral`, hence a TauCeti `Grossencharacter`.

* `embedding_cases`, `univ_embeddings`: **the embeddings of `ℚ(ζ₁₂)` are `τ₁, τ̄₁, τ₅, τ̄₅`**,
  with `τ_t(ζ) = w^{2t}`, `w = e^{2πi/24}`.
* `infTypeSq`, `isPureType_infTypeSq`: **the infinity type `−4, 0, −2, −2`** at `τ₁, τ̄₁, τ₅, τ̄₅`,
  pure of weight `−4`; `coe_embeddingCharacter_infTypeSq`: its monomial is `(τ₁⁴ τ₅² τ̄₅²)⁻¹`.
* `psiSqIntegral`: `Ψ²` on the integral ideals prime to `6`, where it does not vanish
  (`psiCHom_ne_zero_of_isPrimeTo`).
* `psiC_sq_of_sub_one_mem`: **for `a ≡ 1 mod 6`, `Ψ(a)² = τ₁(a)⁴ τ₅(a)² τ̄₅(a)²`**. The square of
  `N_{K/ℚ(i)} a ≡ 1 mod 6` is primary (`primary_sq_of_six`), and `N_{K/ℚ(ρ)} a` is primary
  (`primary_of_six_rho`).
* `psiSq_compat`, `psiSqData`, `psiSqGross`: **Hecke's compatibility on `a ≡ 1 mod 6`, the ideal
  data and the Grössencharakter**; `psiSqData_weight`: its ideal weight is `psiRaw²`.

Classical sources: E. Hecke, Math. Z. 1 (1918), 357–376, and Math. Z. 6 (1920), 11–51, §1;
J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6, (6.1) and (6.12); K. Ireland and
M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 9, §7 and §8 (primary
elements of `ℤ[ω]` and `ℤ[i]`); L. Washington, *Introduction to Cyclotomic Fields*, Chapter 2.
-/

noncomputable section

namespace TauTrack.HodgeRho.PsiSqIdelic

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions TauTrack.Grossen
open TauTrack TauTrack.S56 TauTrack.S69 TauTrack.S69.CycloTwelve TauTrack.S69.HeckeSplit
  TauTrack.S69.PsiIdeal TauTrack.Zeta12.JacobiHecke TauTrack.HodgeRho.PsiCross
open scoped NumberField ComplexConjugate nonZeroDivisors

local notation "ℤ[i]" => GaussianInt

instance isTotallyComplex_Kz : IsTotallyComplex Kz :=
  IsCyclotomicExtension.Rat.isTotallyComplex (n := 12) Kz (by norm_num)

noncomputable local instance decEqEmb : DecidableEq (Kz →+* ℂ) := Classical.decEq _

theorem conjugate_conjugate (σ : Kz →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate σ) = σ :=
  ComplexEmbedding.involutive_conjugate Kz σ

/-! ### The four embeddings of `ℚ(ζ₁₂)` -/

theorem conj_tau1_zeta : ComplexEmbedding.conjugate tau1 (ζ : Kz) = F1Form.w24 ^ 22 := by
  rw [ComplexEmbedding.conjugate_coe_eq, tau1_zeta, conj_w24_pow (by norm_num)]

theorem conj_tau5_zeta : ComplexEmbedding.conjugate tau5 (ζ : Kz) = F1Form.w24 ^ 14 := by
  rw [ComplexEmbedding.conjugate_coe_eq, tau5_zeta, conj_w24_pow (by norm_num)]

theorem ne_of_zeta_pow {φ ψ : Kz →+* ℂ} {a b : ℕ} (ha : φ (ζ : Kz) = F1Form.w24 ^ a)
    (hb : ψ (ζ : Kz) = F1Form.w24 ^ b) (ha24 : a < 24) (hb24 : b < 24) (hab : a ≠ b) :
    φ ≠ ψ := by
  rintro rfl
  exact hab (isPrimitiveRoot_w24.pow_inj ha24 hb24 (ha.symm.trans hb))

theorem tau1_ne_conj_tau1 : tau1 ≠ ComplexEmbedding.conjugate tau1 :=
  ne_of_zeta_pow tau1_zeta conj_tau1_zeta (by norm_num) (by norm_num) (by norm_num)

theorem tau5_ne_tau1 : tau5 ≠ tau1 :=
  ne_of_zeta_pow tau5_zeta tau1_zeta (by norm_num) (by norm_num) (by norm_num)

theorem tau5_ne_conj_tau1 : tau5 ≠ ComplexEmbedding.conjugate tau1 :=
  ne_of_zeta_pow tau5_zeta conj_tau1_zeta (by norm_num) (by norm_num) (by norm_num)

theorem conj_tau5_ne_tau1 : ComplexEmbedding.conjugate tau5 ≠ tau1 :=
  ne_of_zeta_pow conj_tau5_zeta tau1_zeta (by norm_num) (by norm_num) (by norm_num)

theorem conj_tau5_ne_conj_tau1 :
    ComplexEmbedding.conjugate tau5 ≠ ComplexEmbedding.conjugate tau1 :=
  ne_of_zeta_pow conj_tau5_zeta conj_tau1_zeta (by norm_num) (by norm_num) (by norm_num)

theorem tau5_ne_conj_tau5 : tau5 ≠ ComplexEmbedding.conjugate tau5 :=
  ne_of_zeta_pow tau5_zeta conj_tau5_zeta (by norm_num) (by norm_num) (by norm_num)

theorem card_embeddings : Fintype.card (Kz →+* ℂ) = 4 := by
  rw [NumberField.Embeddings.card, IsCyclotomicExtension.finrank Kz irreducible_cyclotomic_twelve,
    totient_twelve]

theorem notMem_three : tau1 ∉ ({ComplexEmbedding.conjugate tau1, tau5,
    ComplexEmbedding.conjugate tau5} : Finset (Kz →+* ℂ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨tau1_ne_conj_tau1, tau5_ne_tau1.symm, conj_tau5_ne_tau1.symm⟩

theorem notMem_two : ComplexEmbedding.conjugate tau1 ∉ ({tau5,
    ComplexEmbedding.conjugate tau5} : Finset (Kz →+* ℂ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨tau5_ne_conj_tau1.symm, conj_tau5_ne_conj_tau1.symm⟩

/-- **The embeddings of `ℚ(ζ₁₂)` are `τ₁, τ̄₁, τ₅, τ̄₅`.** -/
theorem univ_embeddings : (Finset.univ : Finset (Kz →+* ℂ)) =
    {tau1, ComplexEmbedding.conjugate tau1, tau5, ComplexEmbedding.conjugate tau5} := by
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [Finset.card_insert_of_notMem notMem_three, Finset.card_insert_of_notMem notMem_two,
    Finset.card_pair tau5_ne_conj_tau5, card_embeddings]

theorem embedding_cases (σ : Kz →+* ℂ) : σ = tau1 ∨ σ = ComplexEmbedding.conjugate tau1 ∨
    σ = tau5 ∨ σ = ComplexEmbedding.conjugate tau5 := by
  have h := Finset.mem_univ σ
  rw [univ_embeddings] at h
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

/-! ### The infinity type of `Ψ²` -/

/-- **The infinity type of `Ψ²`**: `−4` at `τ₁`, `0` at `τ̄₁`, `−2` at `τ₅` and `τ̄₅`. -/
def infTypeSq : AlgebraicInfinityType Kz := fun τ ↦
  if τ = tau1 then -4 else if τ = ComplexEmbedding.conjugate tau1 then 0 else -2

theorem infTypeSq_tau1 : infTypeSq tau1 = -4 := by simp [infTypeSq]

theorem infTypeSq_conj_tau1 : infTypeSq (ComplexEmbedding.conjugate tau1) = 0 := by
  simp [infTypeSq, tau1_ne_conj_tau1.symm]

theorem infTypeSq_tau5 : infTypeSq tau5 = -2 := by
  simp [infTypeSq, tau5_ne_tau1, tau5_ne_conj_tau1]

theorem infTypeSq_conj_tau5 : infTypeSq (ComplexEmbedding.conjugate tau5) = -2 := by
  simp [infTypeSq, conj_tau5_ne_tau1, tau5_ne_tau1]

/-- **`Ψ²` has pure weight `−4`.** -/
theorem isPureType_infTypeSq : IsPureType infTypeSq (-4) := by
  intro σ
  rcases embedding_cases σ with rfl | rfl | rfl | rfl
  · rw [infTypeSq_tau1, infTypeSq_conj_tau1]; norm_num
  · rw [conjugate_conjugate, infTypeSq_conj_tau1, infTypeSq_tau1]; norm_num
  · rw [infTypeSq_tau5, infTypeSq_conj_tau5]; norm_num
  · rw [conjugate_conjugate, infTypeSq_conj_tau5, infTypeSq_tau5]; norm_num

/-- `∏_σ σ(x)^{n σ} = (τ₁(x)⁴ τ₅(x)² τ̄₅(x)²)⁻¹`. -/
theorem coe_embeddingCharacter_infTypeSq (x : Kzˣ) :
    (infTypeSq.embeddingCharacter x : ℂ) =
      (tau1 (x : Kz) ^ 4 * tau5 (x : Kz) ^ 2 * conj (tau5 (x : Kz)) ^ 2)⁻¹ := by
  rw [AlgebraicInfinityType.coe_embeddingCharacter_apply, univ_embeddings,
    Finset.prod_insert notMem_three, Finset.prod_insert notMem_two,
    Finset.prod_pair tau5_ne_conj_tau5, infTypeSq_tau1, infTypeSq_conj_tau1, infTypeSq_tau5,
    infTypeSq_conj_tau5]
  simp only [zpow_neg, zpow_ofNat, ComplexEmbedding.conjugate_coe_eq]
  ring

/-! ### The modulus `(6)` and the character on integral ideals -/

/-- The modulus `(6)` of `ℚ(ζ₁₂)`. -/
abbrev modSix : Modulus Kz := Modulus.spanNat Kz 6

theorem finitePart_modSix : modSix.finitePart = Ideal.span {(6 : 𝓞 Kz)} := by
  rw [Modulus.spanNat_finitePart, Nat.cast_ofNat]

/-- `Ψ` vanishes on every proper ideal containing `6`. -/
theorem psiCHom_eq_zero_of_six_mem {I : Ideal (𝓞 Kz)} (hI : I ≠ ⊤) (h6 : (6 : 𝓞 Kz) ∈ I) :
    psiCHom I = 0 := by
  rw [psiCHom_eq_zero_iff]
  intro hc
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hc
  refine hI ((Ideal.eq_top_iff_one I).mpr ?_)
  have e : (1 : 𝓞 Kz) = (u : 𝓞 Kz) * (Ideal.absNorm I : 𝓞 Kz) + (v : 𝓞 Kz) * 6 := by
    have := congrArg (Int.cast : ℤ → 𝓞 Kz) huv
    push_cast at this
    exact this.symm
  rw [e]
  exact I.add_mem (I.mul_mem_left _ (Ideal.absNorm_mem I)) (I.mul_mem_left _ h6)

theorem six_mem_of_mem_support {𝔭 : HeightOneSpectrum (𝓞 Kz)} (h𝔭 : 𝔭 ∈ modSix.support) :
    (6 : 𝓞 Kz) ∈ 𝔭.asIdeal := by
  rw [Modulus.mem_support_iff, finitePart_modSix, Ideal.dvd_iff_le,
    Ideal.span_singleton_le_iff_mem] at h𝔭
  exact h𝔭

/-- `Ψ` does not vanish on the ideals prime to `6`. -/
theorem psiCHom_ne_zero_of_isPrimeTo {I : Ideal (𝓞 Kz)}
    (hI : Ideal.IsPrimeTo I (modSix.support : Set (HeightOneSpectrum (𝓞 Kz)))) :
    psiCHom I ≠ 0 := by
  refine Ideal.IsPrimeTo.induction_on hI ?_ fun 𝔭 J h𝔭 _ ih ↦ ?_
  · rw [← Ideal.one_eq_top, map_one]
    exact one_ne_zero
  · rw [map_mul]
    refine mul_ne_zero (fun h0 ↦ h𝔭 ?_) ih
    rw [Finset.mem_coe, Modulus.mem_support_iff, finitePart_modSix]
    exact dvd_six_of_psiCHom_eq_zero 𝔭 h0

/-- **`Ψ²` on the integral ideals prime to `6`.** -/
def psiSqIntegral : integralIdealsPrimeTo modSix →* ℂˣ where
  toFun I := Units.mk0 (psiCHom I ^ 2) (pow_ne_zero 2 (psiCHom_ne_zero_of_isPrimeTo I.2))
  map_one' := Units.ext (by
    show psiCHom 1 ^ 2 = 1
    rw [map_one, one_pow])
  map_mul' I J := Units.ext (by
    show psiCHom (I * J : Ideal (𝓞 Kz)) ^ 2 = psiCHom I ^ 2 * psiCHom J ^ 2
    rw [map_mul, mul_pow])

theorem coe_psiSqIntegral (I : integralIdealsPrimeTo modSix) :
    (psiSqIntegral I : ℂ) = psiCHom I ^ 2 :=
  rfl

/-! ### Compatibility on integral generators `a ≡ 1 mod 6` -/

/-- `a ≡ 1 mod 6` in coordinates. -/
theorem coords_cast_six {a : 𝓞 Kz} (ha : a - 1 ∈ Ideal.span {(6 : 𝓞 Kz)}) (k : Fin 4) :
    ((coords a k : ℤ) : ZMod 6) = (((![1, 0, 0, 0] : Fin 4 → ℤ) k : ℤ) : ZMod 6) := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp ha
  have e : a = 1 + (6 : ℤ) • y := by
    rw [zsmul_eq_mul, Int.cast_ofNat]
    linear_combination -hy
  have hco : coords a = coords 1 + (6 : ℤ) • coords y := by
    show basis4.equivFun a = basis4.equivFun 1 + (6 : ℤ) • basis4.equivFun y
    rw [e, map_add, map_zsmul]
  have h6 : ((6 : ℤ) : ZMod 6) = 0 := by decide
  rw [hco, coords_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, h6,
    zero_mul, add_zero]

section SixCongr

variable {c : Fin 4 → ℤ}
  (h : ∀ k, (c k : ZMod 6) = (((![1, 0, 0, 0] : Fin 4 → ℤ) k : ℤ) : ZMod 6))
include h

/-- `N_{K/ℚ(i)} π ≡ 1 mod 6` when `π ≡ 1 mod 6`. -/
theorem normI_six : (6 : ℤ) ∣ (normI c).1 - 1 ∧ (6 : ℤ) ∣ (normI c).2 := by
  have h0 : (c 0 : ZMod 6) = 1 := by simpa using h 0
  have h1 : (c 1 : ZMod 6) = 0 := by simpa using h 1
  have h2 : (c 2 : ZMod 6) = 0 := by simpa using h 2
  have h3 : (c 3 : ZMod 6) = 0 := by simpa using h 3
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp ?_⟩ <;>
  · simp only [normI]
    push_cast
    rw [h0, h1, h2, h3]
    ring

/-- `N_{K/ℚ(ρ)} π ≡ 1 mod 6` when `π ≡ 1 mod 6`. -/
theorem normRho_six : (6 : ℤ) ∣ (normRho c).1 - 1 ∧ (6 : ℤ) ∣ (normRho c).2 := by
  have h0 : (c 0 : ZMod 6) = 1 := by simpa using h 0
  have h1 : (c 1 : ZMod 6) = 0 := by simpa using h 1
  have h2 : (c 2 : ZMod 6) = 0 := by simpa using h 2
  have h3 : (c 3 : ZMod 6) = 0 := by simpa using h 3
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp ?_⟩ <;>
  · simp only [normRho]
    push_cast
    rw [h0, h1, h2, h3]
    ring

end SixCongr

/-- A Gaussian integer `≡ 1 mod 2` has primary square: `(1 + 2z)² − 1 = 4z(z + 1)`. -/
theorem primary_sq_of_six {p q : ℤ} (hp : (6 : ℤ) ∣ p - 1) (hq : (6 : ℤ) ∣ q) :
    ladderGauss.Primary ((⟨p, q⟩ : ℤ[i]) ^ 2) := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, rfl⟩ := hq
  obtain rfl : p = 1 + 6 * s := by linarith
  show (⟨2, 2⟩ : ℤ[i]) ∣ _ - 1
  refine ⟨⟨3 * s + 9 * s ^ 2 - 9 * t ^ 2 + 3 * t + 18 * s * t,
    3 * t + 18 * s * t - 3 * s - 9 * s ^ 2 + 9 * t ^ 2⟩, ?_⟩
  ext <;> simp [sq] <;> ring

/-- An Eisenstein integer `≡ 1 mod 6` is primary. -/
theorem primary_of_six_rho {p q : ℤ} (hp : (6 : ℤ) ∣ p - 1) (hq : (6 : ℤ) ∣ q) :
    ladderRho.Primary (toZw (p, q)) := by
  show (3 : Zω) ∣ toZw (p, q) - 1
  refine (three_dvd_iff _).mpr ⟨?_, ?_⟩
  · rw [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one]
    exact dvd_trans (by norm_num) hp
  · rw [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one, sub_zero]
    exact dvd_trans (by norm_num) hq

/-- **`Ψ(a)² = τ₁(a)⁴ τ₅(a)² τ̄₅(a)²` for `a ≡ 1 mod 6`**: the unit of the primary associate of
`N_{K/ℚ(i)} a ≡ 1 mod 2` is `±1`, and `N_{K/ℚ(ρ)} a ≡ 1 mod 3` is primary. -/
theorem psiC_sq_of_sub_one_mem {a : 𝓞 Kz} (ha : a - 1 ∈ Ideal.span {(6 : 𝓞 Kz)}) :
    psiC a ^ 2 = tau1 (a : Kz) ^ 4 * tau5 (a : Kz) ^ 2 * conj (tau5 (a : Kz)) ^ 2 := by
  have hcast := coords_cast_six ha
  obtain ⟨hI1, hI2⟩ := normI_six hcast
  obtain ⟨hR1, hR2⟩ := normRho_six hcast
  have hI : chiI (n1 a) ^ 2 = GaussianInt.toComplex (n1 a) ^ 2 := by
    rw [sq, ← chiI_mul, ← sq, chiI,
      prim_primary ladderGauss (a := n1 a ^ 2) (primary_sq_of_six hI1 hI2), map_pow]
  have hR : chiR (n2 a) = embRhoC (n2 a) := by
    rw [chiR, prim_primary ladderRho (a := n2 a) (primary_of_six_rho hR1 hR2)]
  have hac : (a : Kz) = (coord (coords a) : Kz) := by rw [coord_coords]
  rw [psiC, mul_pow, hI, hR, n1, n2, toComplex_toGI_normI, embRhoC_toZw_normRho, hac,
    tau1_coord, conj_tau5_coord, tau5_coord]
  ring

/-- **The compatibility of `Ψ²` with its infinity type** on integral `a ≡ 1 mod 6`. -/
theorem psiSq_compat (a : 𝓞 Kz) (x : Kzˣ) (hxa : (x : Kz) = algebraMap (𝓞 Kz) Kz a)
    (ha : a - 1 ∈ modSix.finitePart)
    (hmem : Ideal.span {a} ∈ integralIdealsPrimeTo modSix) :
    psiSqIntegral ⟨_, hmem⟩ * infTypeSq.embeddingCharacter x = 1 := by
  refine Units.ext ?_
  have hxa' : (x : Kz) = (a : Kz) := hxa
  have ha' : a - 1 ∈ Ideal.span {(6 : 𝓞 Kz)} := by rwa [finitePart_modSix] at ha
  have h1 : tau1 (a : Kz) ≠ 0 := by rw [← hxa']; exact (map_ne_zero _).mpr x.ne_zero
  have h5 : tau5 (a : Kz) ≠ 0 := by rw [← hxa']; exact (map_ne_zero _).mpr x.ne_zero
  have h5' : conj (tau5 (a : Kz)) ≠ 0 := (map_ne_zero _).mpr h5
  rw [Units.val_mul, coe_embeddingCharacter_infTypeSq, Units.val_one]
  show psiCHom (Ideal.span {a}) ^ 2 * _ = 1
  rw [psiCHom_span, psiC_sq_of_sub_one_mem ha', hxa']
  exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h5))
    (pow_ne_zero _ h5'))

/-! ### `Ψ²` as Hecke's ideal data and as a Grössencharakter -/

/-- **`Ψ²` as Hecke's ideal data** of modulus `(6)`. -/
def psiSqData : IdealData Kz modSix :=
  IdealData.ofIntegral psiSqIntegral infTypeSq psiSq_compat

@[simp]
theorem psiSqData_infType : psiSqData.infType = infTypeSq :=
  rfl

/-- **`Ψ²` as a TauCeti Grössencharakter** of modulus `(6)`, of pure weight `−4`. -/
def psiSqGross : Grossencharacter Kz modSix :=
  psiSqData.toGrossencharacter isPureType_infTypeSq

/-- **The ideal weight of `Ψ²` is `psiRaw²`** (S69's `Ψ`, squared): `Ψ(𝔞)²` on the ideals prime
to `6` and `0` on the others, where `Ψ` vanishes. -/
theorem psiSqData_weight : psiSqData.weight = psiRaw ^ 2 := by
  rw [psiSqData, IdealData.weight_ofIntegral]
  refine MultiplicativeIdealWeight.ext_heightOneSpectrum fun 𝔭 ↦ ?_
  rw [MultiplicativeIdealWeight.pow_apply _ two_ne_zero, psiRaw_apply]
  by_cases h𝔭 : 𝔭 ∈ modSix.support
  · rw [MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_not_isPrimeTo _
      (fun h ↦ Ideal.isPrimeTo_asIdeal_iff.mp h h𝔭),
      psiCHom_eq_zero_of_six_mem 𝔭.isPrime.ne_top (six_mem_of_mem_support h𝔭),
      zero_pow two_ne_zero]
  · rw [MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo _
      (Ideal.isPrimeTo_asIdeal_iff.mpr h𝔭)]
    rfl

end TauTrack.HodgeRho.PsiSqIdelic
