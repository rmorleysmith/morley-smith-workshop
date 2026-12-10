import TauTrack.HodgeRho.PsiSqGaussSum

/-!
# The exact root number `W = +1` and symmetric functional equation of `L(f₁₆ ⊗ f₂₇, s)`

Third and final step of M4 (`docs/CS-PSISQ-FE.md`). Combining the Gauss sum `τ(Ψ², y₀) = 36`
(`PsiSqGaussSum`) with an explicit `HeckeXiData` built from `y₀ = (1 − 2ζ²)/36` (whose root
ideal `y₀ 𝔣 𝔡` is `(1)`), we evaluate the root number of `RankinPsiSqFE` unconditionally:

* `psiSqXiData'`: explicit `HeckeXiData psiSqGross` using `y₀ = (1 − 2ζ²)/36`, with
  `psiSqXiData'.rootIdeal = ⊤` (`rootIdeal_psiSqXiData'`).
* `harmonicDegree_psiSqGross`: `Tr p = 4`, so `(−i)^{Tr p} = 1`.
* `harmonicFactor_psiSqGross_y0Val`: `N(y₀^p) = τ₁(y₀)⁴ = 9 / 36⁴ > 0`, so
  `conj N(y₀^p) / |N(y₀^p)| = 1`.
* `heckeXiRoot_psiSqXiData'`: `W(Ψ², d') = τ(Ψ², y₀) / √1296 = 36 / 36 = 1`.
* `heckeXi_psiSqXiData'_eq`: `Ξ_{Ψ²}` does not depend on the choice of `HeckeXiData` (entire
  functions agreeing on `Re s > 1`).
* `rootNumberRS_eq_one`: **`rootNumberRS = 1`**.
* `LambdaRS_five_sub_eq`: **the symmetric functional equation `Λ(5 − s) = Λ(s)`** for the
  completed Rankin–Selberg `L`-function `Λ(s) = 432^s Γ_ℂ(s) Γ_ℂ(s − 2) L(f₁₆ ⊗ f₂₇, s)`.

Classical sources: E. Hecke, Math. Z. 6 (1920), 11–51; J. Neukirch, *Algebraic Number Theory*,
Chapter VII, §8, Theorem (8.5).
-/

noncomputable section

namespace TauTrack.HodgeRho.PsiSqRoot

open Complex Filter NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields TauTrack.S75
open TauTrack.S69.CycloTwelve TauTrack.HodgeRho.PsiCross TauTrack.HodgeRho.PsiSqIdelic
  TauTrack.HodgeRho.RankinPsiSqFE
open scoped ComplexConjugate

/-! ### Explicit `HeckeXiData` with `y₀ = (1 − 2ζ²)/36` and root ideal `⊤` -/

/-- Explicit `HeckeXiData` for `Ψ²` using `y₀ = (1 − 2ζ²)/36` (so `y₀ 𝔣 𝔡 = 1`). -/
def psiSqXiData' : HeckeXiData psiSqGross where
  rep := psiSqXiData.rep
  rep_sup := psiSqXiData.rep_sup
  mk0_rep := psiSqXiData.mk0_rep
  y₀ := y0Sub
  y₀_ne_zero := y0Val_ne_zero
  hy₀ := hy0Sub

/-- The root ideal `y₀ 𝔣 𝔡` of `psiSqXiData'` is `(1)`. -/
theorem rootIdeal_psiSqXiData' : psiSqXiData'.rootIdeal = ⊤ :=
  FractionalIdeal.coeIdeal_injective (K := Kz) (by
    dsimp only
    rw [psiSqXiData'.coe_rootIdeal, FractionalIdeal.coeIdeal_top]
    exact spanSingleton_y0Val_mul)

/-! ### Harmonic degree and harmonic factor at `y₀` -/

open scoped Classical in
/-- The total harmonic degree of `Ψ²` is `4 + 0 = 4`. -/
theorem harmonicDegree_psiSqGross : psiSqGross.harmonicDegree = 4 := by
  rw [Grossencharacter.harmonicDegree_def]
  let e : InfinitePlace Kz ≃ {w : InfinitePlace Kz // w.IsComplex} :=
    { toFun := fun w ↦ ⟨w, IsTotallyComplex.isComplex w⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm, univ_complexPlaces, Finset.sum_pair place5_ne_place1.symm]
  exact congrArg₂ (· + ·) harmonicExponent_place1 harmonicExponent_place5

theorem tau1_y0Val_pow_four : tau1 y0Val ^ 4 = ((9 / 36 ^ 4 : ℝ) : ℂ) := by
  have h1 : tau1 ((1 - 2 * ζ ^ 2 : 𝓞 Kz) : Kz) = 1 - 2 * omega6 := by
    push_cast
    simp only [map_sub, map_one, map_mul, map_ofNat, map_pow, tau1_zeta, omega6]
    ring
  have hsq : (1 - 2 * omega6) ^ 2 = -3 := by
    linear_combination 4 * omega6_sq
  have h4 : (1 - 2 * omega6) ^ 4 = 9 := by
    calc (1 - 2 * omega6) ^ 4 = ((1 - 2 * omega6) ^ 2) ^ 2 := by ring
      _ = (-3 : ℂ) ^ 2 := by rw [hsq]
      _ = 9 := by norm_num
  rw [y0Val, map_div₀, map_ofNat, h1, div_pow, h4]
  push_cast
  ring

open scoped Classical in
/-- **The harmonic factor at `y₀` is `τ₁(y₀)⁴ = 9 / 36⁴ > 0`.** -/
theorem harmonicFactor_psiSqGross_y0Val :
    psiSqGross.harmonicFactor (mixedEmbedding Kz y0Val) = ((9 / 36 ^ 4 : ℝ) : ℂ) := by
  rw [Grossencharacter.harmonicFactor_eq_prod_mul_prod_ite, infinityType_psiSqGross,
    Finset.univ_eq_empty, Finset.prod_empty, one_mul, univ_complexPlaces,
    Finset.prod_pair place5_ne_place1.symm]
  have h5 : (AlgebraicInfinityType.toContinuous infTypeSq).complexAngularFrequency place5 = 0 := by
    rw [AlgebraicInfinityType.toContinuous_complexAngularFrequency]
    have hp : (place5 : InfinitePlace Kz) = InfinitePlace.mk tau5 := rfl
    rcases InfinitePlace.embedding_mk_eq tau5 with e | e <;> rw [hp, e]
    · rw [infTypeSq_tau5, infTypeSq_conj_tau5, sub_self]
    · rw [conjugate_conjugate, infTypeSq_tau5, infTypeSq_conj_tau5, sub_self]
  have hterm5 : (if 0 ≤ (AlgebraicInfinityType.toContinuous infTypeSq).complexAngularFrequency
        place5 then
      conj ((mixedEmbedding Kz y0Val).2 place5) ^
        ((AlgebraicInfinityType.toContinuous infTypeSq).complexAngularFrequency place5).toNat
      else
      (mixedEmbedding Kz y0Val).2 place5 ^
        (-(AlgebraicInfinityType.toContinuous infTypeSq).complexAngularFrequency place5).toNat) =
      1 := by
    simp [h5]
  rw [hterm5, mul_one, mixedEmbedding_apply_isComplex]
  have hp1 : (place1 : InfinitePlace Kz) = InfinitePlace.mk tau1 := rfl
  rcases InfinitePlace.embedding_mk_eq tau1 with e | e
  · have hfreq : (AlgebraicInfinityType.toContinuous infTypeSq).complexAngularFrequency place1 =
        -4 := by
      rw [AlgebraicInfinityType.toContinuous_complexAngularFrequency, hp1, e, infTypeSq_tau1,
        infTypeSq_conj_tau1]
      norm_num
    rw [hfreq, hp1, e]
    simp only [show ¬ (0 : ℤ) ≤ -4 by norm_num, ↓reduceIte, neg_neg,
      show (4 : ℤ).toNat = 4 from rfl]
    exact tau1_y0Val_pow_four
  · have hfreq : (AlgebraicInfinityType.toContinuous infTypeSq).complexAngularFrequency place1 =
        4 := by
      rw [AlgebraicInfinityType.toContinuous_complexAngularFrequency, hp1, e, conjugate_conjugate,
        infTypeSq_tau1, infTypeSq_conj_tau1]
      norm_num
    rw [hfreq, hp1, e]
    simp only [show (0 : ℤ) ≤ 4 by norm_num, ↓reduceIte, show (4 : ℤ).toNat = 4 from rfl,
      ComplexEmbedding.conjugate_coe_eq, conj_conj]
    exact tau1_y0Val_pow_four

/-! ### Exact root number `W = +1` and symmetric functional equation -/

/-- **The explicit root number `W(Ψ², d')` equals `1`.** -/
theorem heckeXiRoot_psiSqXiData' : heckeXiRoot psiSqGross psiSqXiData' = 1 := by
  have htop : psiSqGross.toHeckeCharacter.unitaryIdealWeight.val psiSqXiData'.rootIdeal = 1 := by
    rw [rootIdeal_psiSqXiData', ← Ideal.one_eq_top, map_one]
  have hI4 : (-I : ℂ) ^ 4 = 1 := by
    calc (-I : ℂ) ^ 4 = ((-I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by simp [I_sq]
      _ = 1 := by norm_num
  have hpos : (0 : ℝ) < 9 / 36 ^ 4 := by positivity
  have hsqrt : Real.sqrt (1296 : ℝ) = 36 := by
    rw [show (1296 : ℝ) = 36 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [heckeXiRoot, htop, mul_one, heckeKernelRoot]
  change (-I) ^ psiSqGross.harmonicDegree * psiSqGross.primitive.gaussSum y0Sub *
      conj (psiSqGross.harmonicFactor (mixedEmbedding Kz y0Val)) /
      ((Real.sqrt (Ideal.absNorm psiSqGross.conductor.finitePart : ℝ) *
        ‖psiSqGross.harmonicFactor (mixedEmbedding Kz y0Val)‖ : ℝ) : ℂ) = 1
  rw [harmonicDegree_psiSqGross, hI4, one_mul, gaussSum_psiSq_y0Sub,
    harmonicFactor_psiSqGross_y0Val, Complex.conj_ofReal, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, Grossencharacter.finitePart_conductor, toHeckeCharacter_psiSqGross,
    absNorm_finiteConductor_psiSq, Nat.cast_ofNat, hsqrt]
  push_cast
  have hne : ((9 / 36 ^ 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  field_simp [hne]

/-- `heckeXi psiSqGross` does not depend on the choice of `HeckeXiData`. -/
theorem heckeXi_psiSqXiData'_eq :
    heckeXi psiSqGross psiSqXiData' = heckeXi psiSqGross psiSqXiData := by
  have hF := differentiable_heckeXi psiSqXiData' heckeEpsilon_psiSq
  have hG := differentiable_heckeXi psiSqXiData heckeEpsilon_psiSq
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hF.analyticAt z) (fun z _ ↦ hG.analyticAt z)
    (z₀ := 2) (by
      filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
        (by show (1 : ℝ) < (2 : ℂ).re; norm_num)] with z hz
      rw [heckeXi_eq_of_one_lt_re psiSqGross psiSqXiData' hz,
        heckeXi_eq_of_one_lt_re psiSqGross psiSqXiData hz])

/-- **The root number of `L(f₁₆ ⊗ f₂₇, s)` is `+1`.** -/
theorem rootNumberRS_eq_one : rootNumberRS = 1 := by
  have hne : heckeXi psiSqGross psiSqXiData 2 ≠ 0 := by
    intro h0
    apply LambdaRS_four_ne_zero
    rw [LambdaRS, show (4 : ℂ) - 2 = 2 by norm_num, h0, mul_zero]
  have hne_conj : conj (heckeXi psiSqGross psiSqXiData (conj (2 : ℂ))) ≠ 0 := by
    rw [show conj (2 : ℂ) = 2 from map_ofNat _ _]
    exact (map_ne_zero _).mpr hne
  have h1 := heckeXi_one_sub psiSqXiData heckeEpsilon_psiSq 2
  have h2 := heckeXi_one_sub psiSqXiData' heckeEpsilon_psiSq 2
  rw [heckeXi_psiSqXiData'_eq, heckeXiRoot_psiSqXiData'] at h2
  have heq : rootNumberRS * conj (heckeXi psiSqGross psiSqXiData (conj (2 : ℂ))) =
      1 * conj (heckeXi psiSqGross psiSqXiData (conj (2 : ℂ))) := by
    rw [rootNumberRS, ← h1, h2]
  exact mul_right_cancel₀ hne_conj heq

/-- **The symmetric functional equation of `L(f₁₆ ⊗ f₂₇, s)`**: `Λ(5 − s) = Λ(s)`. -/
theorem LambdaRS_five_sub_eq (s : ℂ) : LambdaRS (5 - s) = LambdaRS s := by
  rw [LambdaRS_five_sub, rootNumberRS_eq_one, one_mul]

end TauTrack.HodgeRho.PsiSqRoot
