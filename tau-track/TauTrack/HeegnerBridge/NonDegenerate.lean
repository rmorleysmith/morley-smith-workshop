module

public import TauTrack.HeegnerBridge.Bridge

/-!
# Non-degeneracy of large conductors

For a Heegner prime `𝔫 ≠ 𝔫'` with `𝔫𝔫' = (N)` of an imaginary quadratic field `K` of discriminant
`D`, and a conductor `f` prime to `N` with `f²|D| > 4N²`, the classes of `𝔫` and `𝔫'` in
`Pic(O_f)` are distinct (`cls_ne_cls'_of_lt`).

Proof: `[𝔫] = [𝔫']` means `[𝔫]² = 1`, so `𝔫² = (α)` with `α ∈ O_f = ℤ + f𝓞_K` of norm `N²`. If
`α ∈ ℤ`, then `α = ±N` and `𝔫² = (N) = 𝔫𝔫'`, so `𝔫 = 𝔫'`. Otherwise `α = a + fβ` with
`β ∈ 𝓞_K ∖ ℤ`, and for every complex embedding `ι`

  `N² = |ι α|² ≥ (Im ι α)² = f² (Im ι β)² ≥ f² |D| / 4`

by the lower bound `4 (Im ι β)² ≥ |D|` for `β ∈ 𝓞_K ∖ ℤ` (`abs_discr_le_four_mul_im_sq`). That
bound is the discriminant of the pair `(1, β)`: it equals `Tr(1)Tr(β²) − Tr(β)² = −4 (Im ι β)²`
and also `det(P)² · D` for the integer matrix `P` expressing `(1, β)` in an integral basis; as
`Im ι β ≠ 0`, `det P ≠ 0`.

Auxiliary: the complex conjugation automorphism `σ` of `K` (`ι ∘ σ = conj ∘ ι`,
`exists_conjAut`), and `Tr x = x + σ x`, `N x = x · σ x`.
-/

@[expose] public section

open Polynomial NumberField ComplexConjugate Module
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM

noncomputable section

namespace TauTrack.HeegnerBridge

section ImaginaryQuadratic

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

omit [NumberField K] in
theorem not_isReal_of_isTotallyComplex (ι : K →+* ℂ) : ¬ ComplexEmbedding.IsReal ι := fun hr =>
  (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex (InfinitePlace.mk ι)))
    (InfinitePlace.isReal_mk_iff.mpr hr)

variable [IsGalois ℚ K] (hK : Module.finrank ℚ K = 2)
include hK

/-- **Complex conjugation as an automorphism of `K`**: `ι ∘ σ = conj ∘ ι`, `σ ≠ 1`. -/
theorem exists_conjAut (ι : K →+* ℂ) :
    ∃ σ : K ≃ₐ[ℚ] K, (1 : K ≃ₐ[ℚ] K) ≠ σ ∧ ∀ x, ι (σ x) = conj (ι x) := by
  classical
  have hne : ι ≠ (starRingEnd ℂ).comp ι := fun h ↦
    not_isReal_of_isTotallyComplex ι (ComplexEmbedding.isReal_iff.mpr h.symm)
  have hcard : Fintype.card (K →+* ℂ) = 2 := by rw [NumberField.Embeddings.card K ℂ, hK]
  have hpair : ({ι, (starRingEnd ℂ).comp ι} : Finset (K →+* ℂ)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])
  have hcardG : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hK]
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 := by
    by_contra h
    push Not at h
    have : Fintype.card (K ≃ₐ[ℚ] K) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
    omega
  refine ⟨σ, Ne.symm hσ, ?_⟩
  have hmem : ι.comp σ.toRingEquiv.toRingHom ∈ ({ι, (starRingEnd ℂ).comp ι} : Finset _) :=
    hpair ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with h | h
  · exfalso
    apply hσ
    ext x
    exact ι.injective (congrArg (fun g : K →+* ℂ ↦ g x) h)
  · intro x
    exact congrArg (fun g : K →+* ℂ ↦ g x) (Finset.mem_singleton.mp h)

open scoped Classical in
omit [IsTotallyComplex K] in
theorem univ_aut_eq {σ : K ≃ₐ[ℚ] K} (h1σ : (1 : K ≃ₐ[ℚ] K) ≠ σ) :
    (Finset.univ : Finset (K ≃ₐ[ℚ] K)) = {1, σ} := by
  have hcardG : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hK]
  exact (Finset.eq_univ_of_card _ (by rw [Finset.card_pair h1σ, hcardG])).symm

omit [IsTotallyComplex K] in
theorem algebraMap_trace_eq {σ : K ≃ₐ[ℚ] K} (h1σ : (1 : K ≃ₐ[ℚ] K) ≠ σ) (x : K) :
    algebraMap ℚ K (Algebra.trace ℚ K x) = x + σ x := by
  classical
  rw [trace_eq_sum_automorphisms]
  change ∑ g : K ≃ₐ[ℚ] K, g x = _
  rw [univ_aut_eq hK h1σ, Finset.sum_pair h1σ]
  rfl

omit [IsTotallyComplex K] in
theorem algebraMap_norm_eq {σ : K ≃ₐ[ℚ] K} (h1σ : (1 : K ≃ₐ[ℚ] K) ≠ σ) (x : K) :
    algebraMap ℚ K (Algebra.norm ℚ x) = x * σ x := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms]
  change ∏ g : K ≃ₐ[ℚ] K, g x = _
  rw [univ_aut_eq hK h1σ, Finset.prod_pair h1σ]
  rfl

omit [IsTotallyComplex K] [IsGalois ℚ K] hK in
theorem embedding_algebraMap_rat (ι : K →+* ℂ) (q : ℚ) : ι (algebraMap ℚ K q) = (q : ℂ) := by
  rw [eq_ratCast, map_ratCast]

/-- `Tr x = 2 Re ι x`. -/
theorem trace_eq_two_mul_re (ι : K →+* ℂ) (x : K) :
    ((Algebra.trace ℚ K x : ℚ) : ℂ) = 2 * ((ι x).re : ℂ) := by
  obtain ⟨σ, h1σ, hσ⟩ := exists_conjAut hK ι
  have h := congrArg ι (algebraMap_trace_eq hK h1σ x)
  rw [embedding_algebraMap_rat, map_add, hσ, Complex.add_conj] at h
  rw [h]
  push_cast
  ring

/-- `N x = |ι x|²`. -/
theorem norm_eq_normSq (ι : K →+* ℂ) (x : K) :
    ((Algebra.norm ℚ x : ℚ) : ℝ) = Complex.normSq (ι x) := by
  obtain ⟨σ, h1σ, hσ⟩ := exists_conjAut hK ι
  have h := congrArg ι (algebraMap_norm_eq hK h1σ x)
  rw [embedding_algebraMap_rat, map_mul, hσ, Complex.mul_conj] at h
  exact_mod_cast h

/-- An integer of `K` with real image under a complex embedding is a rational integer. -/
theorem mem_range_intCast_of_im_eq_zero (ι : K →+* ℂ) {y : 𝓞 K} (him : (ι (y : K)).im = 0) :
    y ∈ Set.range ((↑) : ℤ → 𝓞 K) := by
  obtain ⟨σ, h1σ, hσ⟩ := exists_conjAut hK ι
  have hfix : σ (y : K) = y := by
    apply ι.injective
    rw [hσ, Complex.conj_eq_iff_im.mpr him]
  set q : ℚ := Algebra.trace ℚ K (y : K) / 2
  have hq : algebraMap ℚ K q = (y : K) := by
    have h := algebraMap_trace_eq hK h1σ (y : K)
    rw [hfix] at h
    rw [show q = Algebra.trace ℚ K (y : K) * (1 / 2) by ring, map_mul, h, one_div, map_inv₀,
      map_ofNat]
    field_simp
    ring
  have hint : IsIntegral ℤ q := by
    have hy : IsIntegral ℤ (algebraMap ℚ K q) := hq ▸ y.isIntegral_coe
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ)
      (algebraMap ℚ K).injective).mp hy
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hmy : ((m : 𝓞 K) : K) = (y : K) := by rw [← hq, ← hm]; simp
  exact ⟨m, RingOfIntegers.ext hmy⟩

/-- **The imaginary part of a non-rational integer of `K`**: `|D| ≤ 4 (Im ι β)²` for
`β ∈ 𝓞_K ∖ ℤ` and every complex embedding `ι`. -/
theorem abs_discr_le_four_mul_im_sq (ι : K →+* ℂ) {y : 𝓞 K}
    (hy : y ∉ Set.range ((↑) : ℤ → 𝓞 K)) :
    (|(discr K : ℝ)|) ≤ 4 * (ι (y : K)).im ^ 2 := by
  classical
  have him : (ι (y : K)).im ≠ 0 := fun h ↦ hy (mem_range_intCast_of_im_eq_zero hK ι h)
  -- an integral basis indexed by `Fin 2`
  have h2 : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hK]
  let e2 := Fintype.equivFinOfCardEq h2
  let B : Basis (Fin 2) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex e2
  have hB : Algebra.discr ℤ B = discr K := NumberField.discr_eq_discr K B
  let w : Fin 2 → 𝓞 K := ![1, y]
  let P : Matrix (Fin 2) (Fin 2) ℤ := fun i j ↦ B.repr (w i) j
  have hw : (P.map (algebraMap ℤ (𝓞 K))).mulVec B = w := by
    funext i
    simp only [Matrix.mulVec, dotProduct, P, algebraMap_int_eq]
    conv_rhs => rw [← B.sum_repr (w i)]
    exact Finset.sum_congr rfl fun j _ ↦ (zsmul_eq_mul _ _).symm
  have hdiscr : Algebra.discr ℤ w = P.det ^ 2 * discr K := by
    rw [← hw, Algebra.discr_of_matrix_mulVec, hB]
  -- the discriminant of `(1, y)` through the traces
  have htr : ∀ x : 𝓞 K, ((Algebra.trace ℤ (𝓞 K) x : ℤ) : ℂ) = 2 * ((ι (x : K)).re : ℂ) := by
    intro x
    have h := trace_eq_two_mul_re hK ι (x : K)
    rw [← Algebra.coe_trace_int] at h
    exact_mod_cast h
  have hcalc : ((Algebra.discr ℤ w : ℤ) : ℂ) = -4 * ((ι (y : K)).im : ℂ) ^ 2 := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one]
    push_cast
    simp only [htr, map_one, map_mul, Complex.one_re, Complex.mul_re]
    push_cast
    ring
  have hkey : (P.det : ℝ) ^ 2 * (discr K : ℝ) = -4 * (ι (y : K)).im ^ 2 := by
    have hR : ((P.det ^ 2 * discr K : ℤ) : ℝ) = -4 * (ι (y : K)).im ^ 2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast, ← hdiscr, hcalc]
      push_cast
      ring
    rwa [Int.cast_mul, Int.cast_pow] at hR
  have hpos : 0 < 4 * (ι (y : K)).im ^ 2 := by positivity
  have hdet : P.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hkey
    linarith
  have hdet1 : (1 : ℝ) ≤ (P.det : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ P.det ^ 2 := by
      have := pow_pos (Int.natAbs_pos.mpr hdet) 2
      rw [← Int.natAbs_sq]
      exact_mod_cast this
    exact_mod_cast this
  have hD : (discr K : ℝ) < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ (P.det : ℝ) ^ 2 * (discr K : ℝ) := mul_nonneg (by positivity) hge
    linarith
  rw [abs_of_neg hD]
  nlinarith [mul_nonneg (sub_nonneg.mpr hdet1) (neg_nonneg.mpr hD.le)]

end ImaginaryQuadratic

/-! ## Non-degeneracy -/

section NonDegenerate

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) {N : ℕ} [Fact N.Prime] (H : HeegnerPrime K N)
  (f : ℕ) [NeZero f]

/-- **Large conductors are non-degenerate**: if `𝔫 ≠ 𝔫'`, `𝔫𝔫' = (N)` and `f²|D| > 4N²`, then
the classes of `𝔫` and `𝔫'` in `Pic(O_f)` are distinct. -/
theorem cls_ne_cls'_of_lt (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (hNf : ¬ N ∣ f) (hlt : 4 * (N : ℤ) ^ 2 < (f : ℤ) ^ 2 * |discr K|) :
    H.cls hK f hNf ≠ H.cls' hK f hNf := by
  have hN : N.Prime := Fact.out
  intro hcc
  -- `[𝔫]² = 1`
  have h1 := H.cls_mul_cls' hK f hmul hNf
  rw [← hcc, HeegnerPrime.cls, ← map_mul, (intAddMulOrder K f).picClass_eq_one_iff] at h1
  obtain ⟨α, hα, hspan⟩ := h1
  change H.𝔫 * H.𝔫 = Ideal.span {α} at hspan
  -- `|N(α)| = N²`
  have hnorm : (Algebra.norm ℤ α).natAbs = N * N := by
    rw [← Ideal.absNorm_span_singleton, ← hspan, map_mul, H.absNorm_𝔫]
  obtain ⟨a, β, rfl⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hα
  have h𝔫0 : H.𝔫 ≠ 0 := fun h ↦ by
    have := H.absNorm_𝔫
    rw [h, Submodule.zero_eq_bot, Ideal.absNorm_bot] at this
    exact hN.ne_zero this.symm
  by_cases hβ : β ∈ Set.range ((↑) : ℤ → 𝓞 K)
  · -- `α ∈ ℤ`: then `α = ±N` and `𝔫 = 𝔫'`
    obtain ⟨m, rfl⟩ := hβ
    set k : ℤ := a + f * m
    have hk : ((a : 𝓞 K) + (f : 𝓞 K) * (m : 𝓞 K)) = (k : 𝓞 K) := by push_cast [k]; ring
    rw [hk] at hspan hnorm
    have hnk : Algebra.norm ℤ (k : 𝓞 K) = k ^ 2 := by
      have hcast : (k : 𝓞 K) = algebraMap ℤ (𝓞 K) k := by simp
      rw [hcast, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis K),
        ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hK]
    rw [hnk, Int.natAbs_pow, sq] at hnorm
    have hkN : k.natAbs = N := Nat.mul_self_inj.mp hnorm
    have hspanN : Ideal.span {(k : 𝓞 K)} = Ideal.span {(N : 𝓞 K)} := by
      rcases Int.natAbs_eq k with h | h
      · rw [h, hkN]; simp
      · rw [h, hkN]; simp [Ideal.span_singleton_neg]
    rw [hspanN, ← hmul] at hspan
    exact hne (mul_left_cancel₀ h𝔫0 hspan)
  · -- `α ∉ ℤ`: the imaginary part is too large
    let ι : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
    have hbound := abs_discr_le_four_mul_im_sq hK ι hβ
    have hcoe : ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K) = (a : K) + (f : K) * (β : K) := by
      push_cast; rfl
    have him : (ι ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K)).im = f * (ι (β : K)).im := by
      rw [hcoe, map_add, map_mul, map_intCast, map_natCast, Complex.add_im, Complex.mul_im]
      simp
    have hnormR : ((Algebra.norm ℚ ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K) : ℚ) : ℝ) =
        Complex.normSq (ι ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K)) :=
      norm_eq_normSq hK ι _
    have hN2 : |((Algebra.norm ℚ ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K) : ℚ) : ℝ)| =
        (N : ℝ) ^ 2 := by
      rw [← Algebra.coe_norm_int]
      have : ((Algebra.norm ℤ ((a : 𝓞 K) + (f : 𝓞 K) * β)).natAbs : ℝ) = (N : ℝ) ^ 2 := by
        rw [hnorm]; push_cast; ring
      rw [← this, Nat.cast_natAbs]
      push_cast
      rfl
    rw [hnormR, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_apply, him] at hN2
    have hre := mul_self_nonneg (ι ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K)).re
    have hltR : 4 * (N : ℝ) ^ 2 < (f : ℝ) ^ 2 * |(discr K : ℝ)| := by exact_mod_cast hlt
    have hf2 : 0 ≤ (f : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbound hf2]

end NonDegenerate

end TauTrack.HeegnerBridge
