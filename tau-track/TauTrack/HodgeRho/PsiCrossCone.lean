module

public import TauTrack.HodgeRho.PsiCrossDictionary

/-!
# `Ψ` in the cone: two complex places of `ℚ(ζ₁₂)` and a character mod `12`

`PsiCrossDictionary.lean` reduced the analytic input for `Ψ` to Hecke's dictionary, an identity
between ideal sums and `crossWeight`-weighted counts of lattice points in Mathlib's fundamental
cone. Here the arithmetic side of that dictionary is made explicit for `K = ℚ(ζ₁₂)`, with
`w = e^{2πi/24}` and `ζ = w²`.

* **Two embeddings** (`tau1`, `tau5`): `τ₁ : ζ ↦ w²` and `τ₅ : ζ ↦ w¹⁰`, from Mathlib's
  bijection between embeddings and primitive roots (`tauOf`). In coordinates they are S69's
  `σ₁` and `σ₅` (`tau1_coord`, `tau5_coord`), and `τ̄₅ = σ₇` (`conj_tau5_coord`).
* **The two complex places** (`place1`, `place5`): `τ₁` and `τ₅` are not real, and the places
  differ (`place5_ne_place1`), since `w¹⁰ ∉ {w², w²²}`. Mathlib's embedding at `place1` is `τ₁`
  or `τ̄₁`; the bit `s₀` records which (`twist_embedding_place1`). At `place5` only `|·|²` is
  seen (`embedding_place5_mul_conj`).
* **The weight on lattice points** (`crossWeight_mixedEmbedding_coord`): at the image of
  `π = c₀ + c₁ζ + c₂ζ² + c₃ζ³` under the mixed embedding,
  `crossWeight place1 place5 s₀ k j = σ₁(π)^k (σ₅(π) σ₇(π))^j`.
* **The character mod `12`** (`chiC`, `psiC_coord`):
  `Ψ(π) = χ(π mod 12) · σ₁(π)² σ₅(π) σ₇(π)` for every `π`. Here `χ_i(N₁π) = u·N₁π` and
  `χ_ρ(N₂π) = v·N₂π` with units `u ∈ ℤ[i]`, `v ∈ ℤ[ω]` (`unitI`, `unitR`), and
  `N₁π = σ₁σ₅(π)`, `N₂π = σ₁σ₇(π)` (`toComplex_toGI_normI`, `embRhoC_toZw_normRho`). The unit
  `u` is fixed by `N₁π mod 4`, since `2 + 2i ∣ 4`, and `v` by `N₂π mod 3`
  (`prim_div_congr`); the norm maps are integer polynomials in the coordinates, so both depend
  only on `π mod 12` (`gauss_c_dvd`, `rho_c_dvd`), as does coprimality of `N(π)` to `6`
  (`isCoprime_normC_congr`). `χ(β)` is evaluated at the lift of `β` with coordinates in
  `[0, 12)` (`liftC`).

So `Ψ(π) = χ(π mod 12) τ₁(π)² |τ₅(π)|²`, the shape `a_ι · crossWeight` of a `CrossDictionary`
with `k = 2`, `j = 1`, once `τ₁` is matched to Mathlib's embedding by `s₀`.

Classical sources: Hecke (1918, 1920) for Grössencharaktere as a finite character times an
infinity type; Lang, *Algebraic Number Theory*, Ch. VI §3 for lattice points in the cone;
Washington, *Introduction to Cyclotomic Fields*, Ch. 2 for the embeddings of `ℚ(ζₙ)`.
-/

@[expose] public section

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Polynomial
open scoped ComplexConjugate

namespace TauTrack.HodgeRho.PsiCross

open TauTrack TauTrack.S56 TauTrack.S69 TauTrack.S69.CycloTwelve TauTrack.S69.HeckeSplit
  TauTrack.S69.PsiIdeal TauTrack.Zeta12.JacobiHecke

local notation "ℤ[i]" => GaussianInt

/-! ### Two embeddings `ℚ(ζ₁₂) → ℂ` -/

theorem isPrimitiveRoot_w24 : IsPrimitiveRoot F1Form.w24 24 := by
  have h := Complex.isPrimitiveRoot_exp 24 (by norm_num)
  rwa [Nat.cast_ofNat] at h

theorem w24_pow_24 : F1Form.w24 ^ 24 = 1 := isPrimitiveRoot_w24.pow_eq_one

theorem isPrimitiveRoot_w24_sq : IsPrimitiveRoot (F1Form.w24 ^ 2) 12 :=
  isPrimitiveRoot_w24.pow (by norm_num) (by norm_num)

theorem isPrimitiveRoot_w24_pow_ten : IsPrimitiveRoot (F1Form.w24 ^ 10) 12 := by
  have h := isPrimitiveRoot_w24_sq.pow_of_coprime 5 (by norm_num)
  rwa [← pow_mul] at h

theorem irreducible_cyclotomic_twelve : Irreducible (cyclotomic 12 ℚ) :=
  cyclotomic.irreducible_rat (by norm_num)

/-- The embedding `ζ ↦ x` of `ℚ(ζ₁₂)`, for a primitive twelfth root of unity `x ∈ ℂ`. -/
noncomputable def tauOf {x : ℂ} (hx : IsPrimitiveRoot x 12) : Kz →+* ℂ :=
  ((hζ.embeddingsEquivPrimitiveRoots ℂ irreducible_cyclotomic_twelve).symm
    ⟨x, (mem_primitiveRoots (by norm_num)).mpr hx⟩ : Kz →ₐ[ℚ] ℂ).toRingHom

theorem tauOf_zeta {x : ℂ} (hx : IsPrimitiveRoot x 12) : tauOf hx (ζ : Kz) = x := by
  have h := hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ irreducible_cyclotomic_twelve
    ((hζ.embeddingsEquivPrimitiveRoots ℂ irreducible_cyclotomic_twelve).symm
      ⟨x, (mem_primitiveRoots (by norm_num)).mpr hx⟩)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- **`τ₁ : ζ ↦ w²`**. -/
noncomputable def tau1 : Kz →+* ℂ := tauOf isPrimitiveRoot_w24_sq

/-- **`τ₅ : ζ ↦ w¹⁰`**. -/
noncomputable def tau5 : Kz →+* ℂ := tauOf isPrimitiveRoot_w24_pow_ten

theorem tau1_zeta : tau1 (ζ : Kz) = F1Form.w24 ^ 2 := tauOf_zeta _

theorem tau5_zeta : tau5 (ζ : Kz) = F1Form.w24 ^ 10 := tauOf_zeta _

theorem coe_coord (c : Fin 4 → ℤ) :
    ((coord c : 𝓞 Kz) : Kz) = (c 0 : Kz) + c 1 * (ζ : Kz) + c 2 * (ζ : Kz) ^ 2 +
      c 3 * (ζ : Kz) ^ 3 := by
  simp [coord]

/-- **`τ₁ = σ₁`** in coordinates. -/
theorem tau1_coord (c : Fin 4 → ℤ) : tau1 (coord c : Kz) = sig c F1Form.w24 1 := by
  rw [coe_coord]
  simp only [map_add, map_mul, map_intCast, map_pow, tau1_zeta, sig, Nat.reduceMul,
    Nat.reduceMod]
  ring

/-- **`τ₅ = σ₅`** in coordinates. -/
theorem tau5_coord (c : Fin 4 → ℤ) : tau5 (coord c : Kz) = sig c F1Form.w24 5 := by
  rw [coe_coord]
  simp only [map_add, map_mul, map_intCast, map_pow, tau5_zeta, sig, Nat.reduceMul,
    Nat.reduceMod]
  linear_combination (c 3 : ℂ) * F1Form.w24 ^ 6 * w24_pow_24

/-- `w̄ᵏ = w^{24 − k}`. -/
theorem conj_w24_pow {k : ℕ} (hk : k ≤ 24) : conj (F1Form.w24 ^ k) = F1Form.w24 ^ (24 - k) := by
  rw [← Complex.inv_eq_conj (PsiLSeries.norm_w24_pow k)]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_of_le hk, w24_pow_24]

/-- **`τ̄₅ = σ₇`** in coordinates. -/
theorem conj_tau5_coord (c : Fin 4 → ℤ) : conj (tau5 (coord c : Kz)) = sig c F1Form.w24 7 := by
  rw [tau5_coord]
  simp only [sig, Nat.reduceMul, Nat.reduceMod, map_add, map_mul, map_intCast]
  rw [conj_w24_pow (by norm_num), conj_w24_pow (by norm_num), conj_w24_pow (by norm_num)]

/-! ### The two complex places -/

theorem not_isReal_tau1 : ¬ ComplexEmbedding.IsReal tau1 := by
  rw [ComplexEmbedding.isReal_iff]
  intro h
  have e := congrArg (fun φ : Kz →+* ℂ ↦ φ (ζ : Kz)) h
  simp only [ComplexEmbedding.conjugate_coe_eq, tau1_zeta] at e
  rw [conj_w24_pow (by norm_num)] at e
  have := isPrimitiveRoot_w24.pow_inj (by norm_num) (by norm_num) e
  norm_num at this

theorem not_isReal_tau5 : ¬ ComplexEmbedding.IsReal tau5 := by
  rw [ComplexEmbedding.isReal_iff]
  intro h
  have e := congrArg (fun φ : Kz →+* ℂ ↦ φ (ζ : Kz)) h
  simp only [ComplexEmbedding.conjugate_coe_eq, tau5_zeta] at e
  rw [conj_w24_pow (by norm_num)] at e
  have := isPrimitiveRoot_w24.pow_inj (by norm_num) (by norm_num) e
  norm_num at this

/-- **The place of `τ₁`**. -/
noncomputable def place1 : {w : InfinitePlace Kz // IsComplex w} :=
  ⟨InfinitePlace.mk tau1, isComplex_mk_iff.mpr not_isReal_tau1⟩

/-- **The place of `τ₅`**. -/
noncomputable def place5 : {w : InfinitePlace Kz // IsComplex w} :=
  ⟨InfinitePlace.mk tau5, isComplex_mk_iff.mpr not_isReal_tau5⟩

/-- **The two places differ**: `w¹⁰ ≠ w²` and `w̄¹⁰ = w¹⁴ ≠ w²`. -/
theorem place5_ne_place1 : place5 ≠ place1 := by
  intro h
  have h' : InfinitePlace.mk tau5 = InfinitePlace.mk tau1 := congrArg Subtype.val h
  rcases InfinitePlace.mk_eq_iff.mp h' with e | e
  · have e' := congrArg (fun φ : Kz →+* ℂ ↦ φ (ζ : Kz)) e
    simp only [tau1_zeta, tau5_zeta] at e'
    have := isPrimitiveRoot_w24.pow_inj (by norm_num) (by norm_num) e'
    norm_num at this
  · have e' := congrArg (fun φ : Kz →+* ℂ ↦ φ (ζ : Kz)) e
    simp only [ComplexEmbedding.conjugate_coe_eq, tau1_zeta, tau5_zeta] at e'
    rw [conj_w24_pow (by norm_num)] at e'
    have := isPrimitiveRoot_w24.pow_inj (by norm_num) (by norm_num) e'
    norm_num at this

open Classical in
/-- **Whether Mathlib's embedding at `place1` is `τ̄₁`** rather than `τ₁`. -/
noncomputable def s₀ : Bool := if (place1 : InfinitePlace Kz).embedding = tau1 then false else true

/-- `τ_{s₀}` of Mathlib's embedding at `place1` is `τ₁`. -/
theorem twist_embedding_place1 (y : Kz) :
    twist s₀ ((place1 : InfinitePlace Kz).embedding y) = tau1 y := by
  have hp : (place1 : InfinitePlace Kz) = InfinitePlace.mk tau1 := rfl
  unfold s₀
  split_ifs with h
  · rw [h]
    rfl
  · rcases embedding_mk_eq tau1 with e | e
    · exact absurd (hp ▸ e) h
    · rw [hp, e, ComplexEmbedding.conjugate_coe_eq]
      simp [twist]

/-- At `place5` only `|τ₅|²` is seen. -/
theorem embedding_place5_mul_conj (y : Kz) :
    (place5 : InfinitePlace Kz).embedding y * conj ((place5 : InfinitePlace Kz).embedding y) =
      tau5 y * conj (tau5 y) := by
  have hp : (place5 : InfinitePlace Kz) = InfinitePlace.mk tau5 := rfl
  rw [hp]
  rcases embedding_mk_eq tau5 with e | e <;> rw [e]
  rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj, mul_comm]

/-! ### The weight on lattice points -/

/-- **The cross weight at `π = c₀ + c₁ζ + c₂ζ² + c₃ζ³`** is `σ₁(π)^k (σ₅(π) σ₇(π))^j`. -/
theorem crossWeight_mixedEmbedding_coord (k j : ℕ) (c : Fin 4 → ℤ) :
    crossWeight place1 place5 s₀ k j (mixedEmbedding Kz (coord c : Kz)) =
      sig c F1Form.w24 1 ^ k * (sig c F1Form.w24 5 * sig c F1Form.w24 7) ^ j := by
  rw [crossWeight, mixedEmbedding_apply_isComplex, mixedEmbedding_apply_isComplex,
    twist_embedding_place1, embedding_place5_mul_conj, tau1_coord, conj_tau5_coord, tau5_coord]

/-! ### The unit parts of `χ_i` and `χ_ρ` -/

/-- **The unit `χ_i(α)/α`**: `prim α = u α`. -/
noncomputable def unitI (α : ℤ[i]) : ℂ := chiI α / GaussianInt.toComplex α

/-- **The unit `χ_ρ(β)/β`**: `prim β = v β`. -/
noncomputable def unitR (β : Zω) : ℂ := chiR β / embRhoC β

/-- **The unit of the primary associate depends on `g` modulo the conductor only.** -/
theorem prim_div_congr {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [StarRing R]
    (L : LadderRing R) (φ : R →+* ℂ) {a a' : R} (ha : IsCoprime (L.nrm a) L.f)
    (ha' : IsCoprime (L.nrm a') L.f) (hd : L.c ∣ a' - a) (h0 : φ a ≠ 0) (h0' : φ a' ≠ 0) :
    φ (prim L a') / φ a' = φ (prim L a) / φ a := by
  obtain ⟨u, hu, hpa, hprim⟩ := prim_spec L ha
  have hp' : L.Primary (u * a') := by
    have e : u * a' - 1 = (prim L a - 1) + u * (a' - a) := by rw [hpa]; ring
    unfold LadderRing.Primary
    rw [e]
    exact dvd_add hprim (dvd_mul_of_dvd_right hd u)
  rw [prim_eq L ha' hp' hu rfl, hpa, map_mul, map_mul, mul_div_cancel_right₀ _ h0',
    mul_div_cancel_right₀ _ h0]

theorem normC_ne_zero {c : Fin 4 → ℤ} (h : IsCoprime (normC c) 6) : normC c ≠ 0 := by
  intro h0
  rw [h0, isCoprime_zero_left, Int.isUnit_iff] at h
  omega

theorem nrm_toGI_normI (c : Fin 4 → ℤ) : ladderGauss.nrm (toGI (normI c)) = normC c := rfl

theorem nrm_toZw_normRho (c : Fin 4 → ℤ) : ladderRho.nrm (toZw (normRho c)) = normC c := by
  have h := nrm_n2 (coord c)
  rwa [n2, coords_coord] at h

/-- **`N₁π = σ₁(π) σ₅(π)`** in `ℂ`. -/
theorem toComplex_toGI_normI (c : Fin 4 → ℤ) :
    GaussianInt.toComplex (toGI (normI c)) = sig c F1Form.w24 1 * sig c F1Form.w24 5 := by
  rw [GaussianInt.toComplex_def, ← PsiLSeries.w24_pow_six]
  exact normI_spec c F1Form.w24 Eta26Form.w24_rel

/-- **`N₂π = σ₁(π) σ₇(π)`** in `ℂ`. -/
theorem embRhoC_toZw_normRho (c : Fin 4 → ℤ) :
    embRhoC (toZw (normRho c)) = sig c F1Form.w24 1 * sig c F1Form.w24 7 :=
  normRho_spec c F1Form.w24 Eta26Form.w24_rel

theorem toComplex_toGI_ne_zero {c : Fin 4 → ℤ} (h : IsCoprime (normC c) 6) :
    GaussianInt.toComplex (toGI (normI c)) ≠ 0 := by
  intro h0
  have e := sq_norm_toComplex (toGI (normI c))
  rw [h0, norm_zero, nrm_toGI_normI] at e
  exact normC_ne_zero h (by exact_mod_cast (by rw [← e]; norm_num : ((normC c : ℤ) : ℝ) = 0))

theorem embRhoC_toZw_ne_zero {c : Fin 4 → ℤ} (h : IsCoprime (normC c) 6) :
    embRhoC (toZw (normRho c)) ≠ 0 := by
  intro h0
  have e := PsiLSeries.norm_embR (toZw (normRho c))
  rw [← embRhoC_apply, h0, norm_zero, nrm_toZw_normRho] at e
  exact normC_ne_zero h (by exact_mod_cast (by rw [← e]; norm_num : ((normC c : ℤ) : ℝ) = 0))

/-! ### Congruences mod `12` -/

theorem dvd_sub_of_cast_eq {a b : ℤ} (e : (a : ZMod 12) = (b : ZMod 12)) : (12 : ℤ) ∣ b - a := by
  exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub a b 12).mp e

section Congr

variable {c c' : Fin 4 → ℤ} (h : ∀ k, (c k : ZMod 12) = (c' k : ZMod 12))
include h

theorem normI_fst_congr : (12 : ℤ) ∣ (normI c').1 - (normI c).1 := by
  apply dvd_sub_of_cast_eq
  simp only [normI]
  push_cast
  simp only [h]

theorem normI_snd_congr : (12 : ℤ) ∣ (normI c').2 - (normI c).2 := by
  apply dvd_sub_of_cast_eq
  simp only [normI]
  push_cast
  simp only [h]

theorem normRho_fst_congr : (12 : ℤ) ∣ (normRho c').1 - (normRho c).1 := by
  apply dvd_sub_of_cast_eq
  simp only [normRho]
  push_cast
  simp only [h]

theorem normRho_snd_congr : (12 : ℤ) ∣ (normRho c').2 - (normRho c).2 := by
  apply dvd_sub_of_cast_eq
  simp only [normRho]
  push_cast
  simp only [h]

theorem normC_congr : (12 : ℤ) ∣ normC c' - normC c := by
  apply dvd_sub_of_cast_eq
  simp only [normC, normI]
  push_cast
  simp only [h]

/-- **`N(π) mod 6` depends on `π mod 12` only.** -/
theorem isCoprime_normC_congr (hc : IsCoprime (normC c) 6) : IsCoprime (normC c') 6 := by
  obtain ⟨z, hz⟩ := dvd_trans (by norm_num : (6 : ℤ) ∣ 12) (normC_congr h)
  have e : normC c' = normC c + 6 * z := by linarith
  rw [e]
  exact hc.add_mul_left_left z

/-- **`N₁π mod (2 + 2i)` depends on `π mod 12` only**, since `2 + 2i ∣ 4`. -/
theorem gauss_c_dvd : ladderGauss.c ∣ toGI (normI c') - toGI (normI c) := by
  obtain ⟨p, hp⟩ := dvd_trans (by norm_num : (4 : ℤ) ∣ 12) (normI_fst_congr h)
  obtain ⟨q, hq⟩ := dvd_trans (by norm_num : (4 : ℤ) ∣ 12) (normI_snd_congr h)
  show (⟨2, 2⟩ : ℤ[i]) ∣ _
  refine ⟨⟨p + q, q - p⟩, ?_⟩
  ext
  · simp only [toGI, Zsqrtd.re_sub, Zsqrtd.re_mul]
    linarith
  · simp only [toGI, Zsqrtd.im_sub, Zsqrtd.im_mul]
    linarith

/-- **`N₂π mod 3` depends on `π mod 12` only.** -/
theorem rho_c_dvd : ladderRho.c ∣ toZw (normRho c') - toZw (normRho c) := by
  show (3 : Zω) ∣ _
  refine (three_dvd_iff _).mpr ⟨?_, ?_⟩
  · simp only [toZw, QuadraticAlgebra.re_sub]
    exact dvd_trans (by norm_num) (normRho_fst_congr h)
  · simp only [toZw, QuadraticAlgebra.im_sub]
    exact dvd_trans (by norm_num) (normRho_snd_congr h)

end Congr

/-! ### The character mod `12` -/

/-- The lift of a class `β` mod `12` with coordinates in `[0, 12)`. -/
def liftC (β : Fin 4 → ZMod 12) : Fin 4 → ℤ := fun k ↦ ((β k).val : ℤ)

theorem cast_liftC (c : Fin 4 → ℤ) (k : Fin 4) :
    ((liftC (fun k ↦ (c k : ZMod 12)) k : ℤ) : ZMod 12) = (c k : ZMod 12) := by
  simp [liftC]

/-- **The character `χ` mod `12`**: the product of the units `χ_i(N₁ξ)/N₁ξ` and `χ_ρ(N₂ξ)/N₂ξ`
at the lift `ξ` of `β`; it is `0` when `N(ξ)` is not prime to `6`. -/
noncomputable def chiC (β : Fin 4 → ZMod 12) : ℂ :=
  unitI (toGI (normI (liftC β))) * unitR (toZw (normRho (liftC β)))

/-- **`Ψ(π) = χ(π mod 12) · σ₁(π)² σ₅(π) σ₇(π)`.** -/
theorem psiC_coord (c : Fin 4 → ℤ) :
    psiC (coord c) = chiC (fun k ↦ (c k : ZMod 12)) *
      (sig c F1Form.w24 1 ^ 2 * (sig c F1Form.w24 5 * sig c F1Form.w24 7)) := by
  set c₀ := liftC (fun k ↦ (c k : ZMod 12)) with hc₀
  have hz : ∀ k, (c₀ k : ZMod 12) = (c k : ZMod 12) := cast_liftC c
  have hz' : ∀ k, (c k : ZMod 12) = (c₀ k : ZMod 12) := fun k ↦ (hz k).symm
  have hchi : chiC (fun k ↦ (c k : ZMod 12)) =
      unitI (toGI (normI c₀)) * unitR (toZw (normRho c₀)) := rfl
  have e : psiC (coord c) = chiI (toGI (normI c)) * chiR (toZw (normRho c)) := by
    rw [psiC, n1, n2, coords_coord]
  by_cases h : IsCoprime (normC c) 6
  · have h₀ := isCoprime_normC_congr hz' h
    obtain ⟨h2, h3⟩ := (isCoprime_six_iff _).mp h
    obtain ⟨h2₀, h3₀⟩ := (isCoprime_six_iff _).mp h₀
    have eI : unitI (toGI (normI c)) = unitI (toGI (normI c₀)) := by
      unfold unitI chiI
      exact prim_div_congr ladderGauss GaussianInt.toComplex (a := toGI (normI c₀))
        (a' := toGI (normI c)) h2₀ h2 (gauss_c_dvd hz) (toComplex_toGI_ne_zero h₀)
        (toComplex_toGI_ne_zero h)
    have eR : unitR (toZw (normRho c)) = unitR (toZw (normRho c₀)) := by
      unfold unitR chiR
      exact prim_div_congr ladderRho embRhoC (a := toZw (normRho c₀))
        (a' := toZw (normRho c)) (by rwa [nrm_toZw_normRho]) (by rwa [nrm_toZw_normRho])
        (rho_c_dvd hz) (embRhoC_toZw_ne_zero h₀) (embRhoC_toZw_ne_zero h)
    have hI : chiI (toGI (normI c)) =
        unitI (toGI (normI c)) * GaussianInt.toComplex (toGI (normI c)) :=
      (div_mul_cancel₀ _ (toComplex_toGI_ne_zero h)).symm
    have hR : chiR (toZw (normRho c)) = unitR (toZw (normRho c)) * embRhoC (toZw (normRho c)) :=
      (div_mul_cancel₀ _ (embRhoC_toZw_ne_zero h)).symm
    rw [e, hI, hR, eI, eR, toComplex_toGI_normI, embRhoC_toZw_normRho, hchi]
    ring
  · have h₀ : ¬ IsCoprime (normC c₀) 6 := fun h' ↦ h (isCoprime_normC_congr hz h')
    have hpsi : psiC (coord c₀) = 0 := psiC_eq_zero_of_not_coprime (by rwa [coords_coord])
    rw [psiC, n1, n2, coords_coord] at hpsi
    have hchi0 : chiC (fun k ↦ (c k : ZMod 12)) = 0 := by
      rw [hchi, unitI, unitR, div_mul_div_comm, hpsi, zero_div]
    rw [psiC_eq_zero_of_not_coprime (by rwa [coords_coord]), hchi0, zero_mul]

end TauTrack.HodgeRho.PsiCross
