import TauTrack.HodgeRho.RankinPsiSqFE

/-!
# The residue character of `Ψ²` modulo `(6)`

First step of the exact root number of `Ψ²` (M4). The value of `Ψ²` at a unit modulo `(6)` is
the square of the unit that makes the norms to `ℚ(i)` and `ℚ(ρ)` primary.

* `chiI_sq`: `χ_i(g)² = ± g²`, with sign `+` exactly when `Im g` is even (the unit `u` with
  `ug ≡ 1 mod 2 + 2i` is `±1` or `±i`).
* `w24_sixteen`: `ρ² = −1 − ρ` for `ρ = w⁸`, `w = e^{2πi/24}`.
* `rhoSq`, `chiR_sq`: `χ_ρ(g)² = ρ^k g²`, with `k = 0` when `3 ∣ Im g`, `k = 1` when
  `3 ∣ Re g` but `3 ∤ Im g`, and `k = 2` otherwise (the unit with `ug ≡ 1 mod 3` is one of the six
  units of `ℤ[ρ]`).
* `psiC_sq_coord`: `Ψ(coord c)² = (±1) · rhoSq · τ₁⁴ τ₅² τ̄₅²` whenever `N(coord c)` is prime
  to `6`.
* `residueCharacter_psiSq_coord`: evaluates TauCeti's primitive residue character of `Ψ²` at
  `Ideal.Quotient.mk _ (coord c)` as `(±1) · rhoSq` when `N(coord c)` is prime to `6`, and `0`
  otherwise.

Sources: Ireland–Rosen, *A Classical Introduction to Modern Number Theory*, §9.3 and §9.7
(primary elements of `ℤ[ω]` and `ℤ[i]`).
-/

noncomputable section

namespace TauTrack.HodgeRho.PsiSqRoot

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
  TauTrack.Grossen
open TauTrack TauTrack.S56 TauTrack.S69 TauTrack.S69.CycloTwelve TauTrack.S69.HeckeSplit
  TauTrack.S69.PsiIdeal TauTrack.HodgeRho.PsiCross TauTrack.HodgeRho.PsiSqIdelic
  TauTrack.HodgeRho.RankinPsiSqFE
open scoped NumberField ComplexConjugate

local notation "ℤ[i]" => GaussianInt

open Lean.Parser.Tactic in
/-- Unfold the coordinates in `ℤ[ω]`. -/
local macro "qs" loc:(location)? : tactic =>
  `(tactic| simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_id] $[$loc]?)

/-! ### The squares of the primary units -/

/-- **`χ_i(g)² = ± g²`**: the unit `u` with `ug ≡ 1 mod 2 + 2i` has `u² = 1` when `Im g` is even
and `u² = −1` when it is odd. -/
theorem chiI_sq (g : ℤ[i]) (hg : IsCoprime (ladderGauss.nrm g) ladderGauss.f) :
    chiI g ^ 2 = (if Even g.im then 1 else -1) * GaussianInt.toComplex g ^ 2 := by
  obtain ⟨u, hu, hpu, hprim⟩ := prim_spec ladderGauss hg
  obtain ⟨hp1, hp2⟩ := (primary_iff _).mpr (hpu ▸ hprim)
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hp1 hp2
  rw [chiI, hpu, map_mul, mul_pow]
  rcases gauss_unit hu with rfl | rfl | rfl | rfl <;> simp at hp1 hp2
  · have h : Even g.im := Int.even_iff.mpr (by omega)
    simp [h]
  · have h : Even g.im := Int.even_iff.mpr (by omega)
    simp [h]
  · have h : ¬ Even g.im := Int.not_even_iff.mpr (by omega)
    simp [h, GaussianInt.toComplex_def']
  · have h : ¬ Even g.im := Int.not_even_iff.mpr (by omega)
    simp [h, GaussianInt.toComplex_def']

/-- `ρ = w⁸` satisfies `ρ² = −1 − ρ`. -/
theorem w24_sixteen : F1Form.w24 ^ 16 = -1 - F1Form.w24 ^ 8 := by
  have h := Eta26Form.w24_rel
  have h12 : F1Form.w24 ^ 12 = -1 := by linear_combination (F1Form.w24 ^ 4 + 1) * h
  linear_combination F1Form.w24 ^ 4 * h12 + h

/-- The square of the unit of the primary associate in `ℤ[ω]`: `1`, `ρ` or `ρ²`. -/
def rhoSq (re im : ℤ) : ℂ :=
  if (3 : ℤ) ∣ im then 1 else if (3 : ℤ) ∣ re then F1Form.w24 ^ 8 else F1Form.w24 ^ 16

/-- **`χ_ρ(g)² = ρ^k g²`**: the unit `u` with `ug ≡ 1 mod 3` has `u² = 1` when `3 ∣ Im g`,
`u² = ρ` when `3 ∣ Re g` but `3 ∤ Im g`, and `u² = ρ²` otherwise. -/
theorem chiR_sq (g : Zω) (hg : IsCoprime (ladderRho.nrm g) ladderRho.f) :
    chiR g ^ 2 = rhoSq g.re g.im * embRhoC g ^ 2 := by
  obtain ⟨u, hu, hpu, hprim⟩ := prim_spec ladderRho hg
  have hp : (3 : Zω) ∣ u * g - 1 := hpu ▸ hprim
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := (three_dvd_iff _).mp hp
  qs at hk hl
  rw [chiR, hpu, map_mul, mul_pow, embRhoC_apply u, ThetaCoeffs.embR, rhoSq]
  rcases eis_unit hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ <;> rw [h1, h2] at hk hl ⊢
  · have h : (3 : ℤ) ∣ g.im := by omega
    simp [h]
  · have h : (3 : ℤ) ∣ g.im := by omega
    simp [h]
  · have h : ¬ (3 : ℤ) ∣ g.im := by omega
    have h' : ¬ (3 : ℤ) ∣ g.re := by omega
    simp only [h, h', ↓reduceIte]
    push_cast
    ring
  · have h : ¬ (3 : ℤ) ∣ g.im := by omega
    have h' : ¬ (3 : ℤ) ∣ g.re := by omega
    simp only [h, h', ↓reduceIte]
    push_cast
    ring
  · have h : ¬ (3 : ℤ) ∣ g.im := by omega
    have h' : (3 : ℤ) ∣ g.re := by omega
    simp only [h, h', ↓reduceIte]
    push_cast
    linear_combination embRhoC g ^ 2 * w24_sixteen
  · have h : ¬ (3 : ℤ) ∣ g.im := by omega
    have h' : (3 : ℤ) ∣ g.re := by omega
    simp only [h, h', ↓reduceIte]
    push_cast
    linear_combination embRhoC g ^ 2 * w24_sixteen

/-! ### `Ψ(coord c)²` and the residue character modulo `(6)` -/

theorem isCoprime_two_of_six {n : ℤ} (h : IsCoprime n 6) : IsCoprime n 2 := by
  rw [show (6 : ℤ) = 2 * 3 by norm_num] at h
  exact h.of_mul_right_left

theorem isCoprime_three_of_six {n : ℤ} (h : IsCoprime n 6) : IsCoprime n 3 := by
  rw [show (6 : ℤ) = 2 * 3 by norm_num] at h
  exact h.of_mul_right_right

/-- **`Ψ(coord c)² = (±1) · rhoSq · τ₁⁴ τ₅² τ̄₅²`** whenever `N(coord c)` is prime to `6`. -/
theorem psiC_sq_coord {c : Fin 4 → ℤ} (hc : IsCoprime (normC c) 6) :
    psiC (coord c) ^ 2 =
      (if Even (normI c).2 then (1 : ℂ) else -1) * rhoSq (normRho c).1 (normRho c).2 *
        (tau1 (coord c : Kz) ^ 4 * tau5 (coord c : Kz) ^ 2 * conj (tau5 (coord c : Kz)) ^ 2) := by
  have hI : IsCoprime (ladderGauss.nrm (toGI (normI c))) ladderGauss.f := by
    rw [nrm_toGI_normI]
    exact isCoprime_two_of_six hc
  have hR : IsCoprime (ladderRho.nrm (toZw (normRho c))) ladderRho.f := by
    rw [nrm_toZw_normRho]
    exact isCoprime_three_of_six hc
  rw [psiC, mul_pow, n1, n2, coords_coord, chiI_sq _ hI, chiR_sq _ hR, toComplex_toGI_normI,
    embRhoC_toZw_normRho, tau1_coord, conj_tau5_coord, tau5_coord]
  change ((if Even (normI c).2 then (1 : ℂ) else -1) * _ ^ 2) *
      (rhoSq (normRho c).1 (normRho c).2 * _ ^ 2) = _
  ring

/-- The finite conductor of `psiSqGross` is `(6)`. -/
theorem finitePart_conductor_psiSqGross :
    psiSqGross.conductor.finitePart = Ideal.span {(6 : 𝓞 Kz)} := by
  rw [Grossencharacter.finitePart_conductor, toHeckeCharacter_psiSqGross, finiteConductor_psiSq]

theorem finitePart_conductor_psiSqGross_ne_top :
    psiSqGross.conductor.finitePart ≠ ⊤ := by
  rw [finitePart_conductor_psiSqGross]
  intro h
  have h6 := absNorm_six
  rw [h, Ideal.absNorm_top] at h6
  norm_num at h6

/-- The ideal-side shift of `Ψ²` is `2` (pure weight `−4`, shift `−2`). -/
theorem idealShift_psiSqGross : psiSqGross.idealShift = 2 := by
  rw [Grossencharacter.idealShift_def, toHeckeCharacter_psiSqGross,
    psiSqData.shift_toHeckeCharacter isPureType_infTypeSq]
  norm_num

/-- **The primitive finite character of `Ψ²`** at any nonzero `a ∈ 𝓞 K`:
`χ_f(a) = Ψ(a)² · (τ₁(a)⁴ τ₅(a)² τ̄₅(a)²)⁻¹`. -/
theorem finiteCharacter_psiSq_apply {a : 𝓞 Kz} (ha : a ≠ 0) :
    psiSqGross.primitive.finiteCharacter a =
      psiC a ^ 2 * (tau1 (a : Kz) ^ 4 * tau5 (a : Kz) ^ 2 * conj (tau5 (a : Kz)) ^ 2)⁻¹ := by
  have haK : (a : Kz) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  let x : Kzˣ := Units.mk0 (a : Kz) haK
  have hx : algebraMap (𝓞 Kz) Kz a = x := rfl
  have hN0 : ((Ideal.absNorm (Ideal.span {a}) : ℕ) : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr ?_
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact ha
  have harch : psiSqGross.primitive.archimedeanValue x = infTypeSq.embeddingCharacter x := by
    rw [Grossencharacter.archimedeanValue_eq_embeddingCharacter _ (fun w _ ↦ isEmptyElim w),
      Grossencharacter.infinityType_primitive, infinityType_psiSqGross]
  rw [Grossencharacter.finiteCharacter_apply_of_algebraMap_eq _ hx,
    Grossencharacter.unitaryWeight_primitive, toHeckeCharacter_psiSqGross,
    unitaryIdealWeight_psiSq, UnitaryIdealWeight.val_pow,
    MultiplicativeIdealWeight.pow_apply _ two_ne_zero, psiZero_apply, psiCHom_span,
    Grossencharacter.idealShift_primitive, idealShift_psiSqGross, harch,
    coe_embeddingCharacter_infTypeSq]
  change (psiC a * (Ideal.absNorm (Ideal.span {a}) : ℂ)⁻¹) ^ 2 *
      ((Ideal.absNorm (Ideal.span {a}) : ℕ) : ℂ) ^ (2 : ℂ) *
      (tau1 (a : Kz) ^ 4 * tau5 (a : Kz) ^ 2 * conj (tau5 (a : Kz)) ^ 2)⁻¹ = _
  rw [Complex.cpow_ofNat, mul_pow, inv_pow]
  field_simp [hN0]

/-- **The primitive residue character of `Ψ²` modulo `(6)` in coordinates**:
at `coord c` with `N(coord c)` prime to `6`, it is `(±1) · rhoSq`; otherwise it is `0`. -/
theorem residueCharacter_psiSq_coord (c : Fin 4 → ℤ) :
    psiSqGross.primitive.residueCharacter
        (Ideal.Quotient.mk psiSqGross.conductor.finitePart (coord c)) =
      if IsCoprime (normC c) 6 then
        (if Even (normI c).2 then (1 : ℂ) else -1) * rhoSq (normRho c).1 (normRho c).2
      else 0 := by
  by_cases hc : IsCoprime (normC c) 6
  · simp only [hc, ↓reduceIte]
    have ha : coord c ≠ 0 := by
      intro h0
      have hN : normC c = 0 := by
        rw [← norm_coord, h0, Algebra.norm_zero]
      rw [hN, isCoprime_zero_left] at hc
      exact absurd hc (by decide)
    have haK : (coord c : Kz) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
    have hX : tau1 (coord c : Kz) ^ 4 * tau5 (coord c : Kz) ^ 2 *
        conj (tau5 (coord c : Kz)) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr haK))
        (pow_ne_zero _ ((map_ne_zero _).mpr haK)))
        (pow_ne_zero _ ((map_ne_zero _).mpr ((map_ne_zero _).mpr haK)))
    rw [← Grossencharacter.finiteCharacter_eq_residueCharacter _ ha,
      finiteCharacter_psiSq_apply ha, psiC_sq_coord hc, mul_assoc, mul_inv_cancel₀ hX, mul_one]
  · simp only [hc, ↓reduceIte]
    by_cases ha : coord c = 0
    · rw [ha, map_zero]
      refine MulChar.map_nonunit _ fun hu ↦ ?_
      have hbot : (0 : 𝓞 Kz ⧸ psiSqGross.conductor.finitePart) = 1 := by
        obtain ⟨u, hu'⟩ := hu
        have := u.mul_inv
        rw [hu', zero_mul] at this
        exact this
      exact finitePart_conductor_psiSqGross_ne_top
        (Ideal.Quotient.subsingleton_iff.mp (subsingleton_of_zero_eq_one hbot))
    · rw [← Grossencharacter.finiteCharacter_eq_residueCharacter _ ha,
        finiteCharacter_psiSq_apply ha,
        psiC_eq_zero_of_not_coprime (by rwa [coords_coord]), zero_pow two_ne_zero, zero_mul]

/-! ### Expression as a power of `ω₆ = e^{2πi/6}` -/

/-- `ω₆ = e^{2πi/6} = w⁴`, satisfying `ω₆² = ω₆ − 1`. -/
abbrev omega6 : ℂ := F1Form.w24 ^ 4

theorem omega6_sq : omega6 ^ 2 = omega6 - 1 := by
  have h := Eta26Form.w24_rel
  change F1Form.w24 ^ 8 - F1Form.w24 ^ 4 + 1 = 0 at h
  linear_combination h

theorem omega6_cube : omega6 ^ 3 = -1 := by
  linear_combination (omega6 + 1) * omega6_sq

theorem omega6_six : omega6 ^ 6 = 1 := by
  linear_combination (omega6 ^ 3 - 1) * omega6_cube

/-- Exponent of `ω₆` for the `ℚ(i)`-sign: `0` if `Im` is even, `3` if odd. -/
def sgnExp (b : ℤ) : ℕ := if b % 2 = 0 then 0 else 3

/-- Exponent of `ω₆` for the `ℚ(ρ)`-unit square: `0`, `2`, or `4`. -/
def rhoExp (re im : ℤ) : ℕ := if im % 3 = 0 then 0 else if re % 3 = 0 then 2 else 4

theorem omega6_pow_sgnExp (b : ℤ) :
    omega6 ^ sgnExp b = if Even b then (1 : ℂ) else -1 := by
  unfold sgnExp
  by_cases h : Even b
  · have h2 : b % 2 = 0 := Int.even_iff.mp h
    simp [h, h2]
  · have h2 : b % 2 ≠ 0 := Int.even_iff.not.mp h
    simp [h, h2, omega6_cube]

theorem omega6_pow_rhoExp (re im : ℤ) :
    omega6 ^ rhoExp re im = rhoSq re im := by
  unfold rhoExp rhoSq
  by_cases h1 : (3 : ℤ) ∣ im
  · have h1' : im % 3 = 0 := Int.emod_eq_zero_of_dvd h1
    simp [h1, h1']
  · have h1' : im % 3 ≠ 0 := fun h ↦ h1 (Int.dvd_of_emod_eq_zero h)
    by_cases h2 : (3 : ℤ) ∣ re
    · have h2' : re % 3 = 0 := Int.emod_eq_zero_of_dvd h2
      simp only [h1, h1', h2, h2', ↓reduceIte]
      change (F1Form.w24 ^ 4) ^ 2 = F1Form.w24 ^ 8
      ring
    · have h2' : re % 3 ≠ 0 := fun h ↦ h2 (Int.dvd_of_emod_eq_zero h)
      simp only [h1, h1', h2, h2', ↓reduceIte]
      change (F1Form.w24 ^ 4) ^ 4 = F1Form.w24 ^ 16
      ring

/-- **The primitive residue character of `Ψ²` as a power of `ω₆`**. -/
theorem residueCharacter_psiSq_coord_omega6 (c : Fin 4 → ℤ) :
    psiSqGross.primitive.residueCharacter
        (Ideal.Quotient.mk psiSqGross.conductor.finitePart (coord c)) =
      if normC c % 2 ≠ 0 ∧ normC c % 3 ≠ 0 then
        omega6 ^ (sgnExp (normI c).2 + rhoExp (normRho c).1 (normRho c).2)
      else 0 := by
  have hcop : IsCoprime (normC c) 6 ↔ normC c % 2 ≠ 0 ∧ normC c % 3 ≠ 0 := by
    have h2 : IsCoprime (normC c) 2 ↔ normC c % 2 ≠ 0 := by
      rw [isCoprime_comm, Int.prime_two.coprime_iff_not_dvd]
      exact ⟨fun h hm ↦ h (Int.dvd_of_emod_eq_zero hm),
        fun h hd ↦ h (Int.emod_eq_zero_of_dvd hd)⟩
    have h3 : IsCoprime (normC c) 3 ↔ normC c % 3 ≠ 0 := by
      rw [isCoprime_comm, Int.prime_three.coprime_iff_not_dvd]
      exact ⟨fun h hm ↦ h (Int.dvd_of_emod_eq_zero hm),
        fun h hd ↦ h (Int.emod_eq_zero_of_dvd hd)⟩
    rw [show (6 : ℤ) = 2 * 3 by norm_num, IsCoprime.mul_right_iff, h2, h3]
  rw [residueCharacter_psiSq_coord]
  by_cases h : IsCoprime (normC c) 6
  · have h' := hcop.mp h
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn),
      pow_add, omega6_pow_sgnExp, omega6_pow_rhoExp]
  · have h' : ¬ (normC c % 2 ≠ 0 ∧ normC c % 3 ≠ 0) := fun hm ↦ h (hcop.mpr hm)
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h),
      ite_eq_right_iff.mpr (fun hp ↦ absurd hp h')]

end TauTrack.HodgeRho.PsiSqRoot
