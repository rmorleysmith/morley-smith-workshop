module

public import TauCeti.NumberTheory.LFunctions.Hecke.ModulusOne
public import TauCeti.NumberTheory.LFunctions.Hecke.Conjugate
public import TauCeti.NumberTheory.LFunctions.Hecke.Orthogonality
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.WeightedClassSum
public import TauCeti.NumberTheory.LFunctions.Data.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.GammaFactor.Order
public import TauCeti.Analysis.Meromorphic.Conj
public import TauCeti.Analysis.Meromorphic.NormalForm
public import TauCeti.Analysis.SpecialFunctions.Gamma.Order
public import TauCeti.Topology.Separation.Hausdorff
public import TauCeti.Topology.ContinuousOn.PuncturedNhds
import Mathlib.Tactic

/-!
# Hecke's completion of `L(s, χ)` for a character of the ideal class group (S75)

Let `K` be a number field with `r₁` real and `r₂` complex places and discriminant `d_K`, and
let `χ` be a character of its ideal class group, presented as a ray class character modulo `1`.
Hecke's completion is

  `ξ_χ(s) = |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} L(s, χ)`,

taken in meromorphic normal form on `ℂ` (`heckeClassXi`). Choose integral representatives
`I_c` with `[I_c]⁻¹ = c` for every class `c`. TauCeti's completed partial zeta function
`Z(I, s)` sums `N𝔟^{-s}` over the integral ideals `𝔟 ∈ [I]⁻¹`, completed by the same factor, so

  `ξ_χ = Σ_c χ(c) Z(I_c, ·)` (`heckeClassXi_eq_toMeromorphicNFOn_sum`).

The poles of `Z(I_c, ·)` at `0` and `1` have residues independent of `c`, and
`Σ_c χ(c) = 0` for `χ ≠ 1`, so `ξ_χ` is entire (`differentiable_heckeClassXi`).

Hecke's functional equation for one class is `Z(I, 1 − s) = Z(I^∨, s)` with
`I^∨ = 𝔡⁻¹ I⁻¹` the trace dual, `𝔡` the different. The dual sends the summation class
`[I]⁻¹ = c` to `[I^∨]⁻¹ = [𝔡] c⁻¹`. Reindexing the class sum by `c ↦ [𝔡] c⁻¹` gives

  `ξ_χ(1 − s) = χ([𝔡]) ξ_{χ⁻¹}(s)` (`heckeClassXi_one_sub`),

with root number `W(χ) = χ([𝔡])` of modulus one (`heckeClassRootNumber`). The direction is
fixed by the computation above: the root number is `χ` itself at the class of the different,
not `χ⁻¹`. Together with `ξ_{χ⁻¹}(s̄) = conj ξ_χ(s)` (`heckeClassXi_inv_conj`), the zeros of
`ξ_χ` are symmetric under `ρ ↦ 1 − ρ̄`, with multiplicities
(`analyticOrderNatAt_heckeClassXi_one_sub_conj`).

Sanity check: for `K = ℚ` the different is `(1)`, so `W = 1`; for `χ = 1` the functional
equation is `Λ_K(1 − s) = Λ_K(s)`. In general `[𝔡]` is a square in the class group (Hecke), so
`W(χ) = 1` for quadratic `χ`.

## Main results

* `heckeClassXi_eq_toMeromorphicNFOn_sum`: `ξ_χ` is the normal form of `Σ_c χ(c) Z(I_c, ·)`.
* `differentiable_heckeClassXi`: `ξ_χ` is entire for `χ ≠ 1`.
* `heckeClassXi_eq_of_re_pos`, `heckeClassXi_eq_of_one_lt_re`: the defining product.
* `heckeClassXi_one_sub`, `norm_heckeClassRootNumber`: the functional equation.
* `heckeClassXi_inv_conj`: conjugation.
* `analyticOrderNatAt_heckeClassXi_one_sub_conj`: the zero symmetry `ρ ↦ 1 − ρ̄`.

The class-sum representation reproduces, as a public statement, the argument of TauCeti's
private `analyticAt_and_eq_LSeries_heckeLFunctionC_of_modulus_one`
(`TauCeti/NumberTheory/LFunctions/Hecke/ModulusOne.lean`, the Tau Ceti contributors).

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper*, Nachr. Ges. Wiss.
  Göttingen (1917), 77–89.
* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der
  Primzahlen*, Math. Z. 6 (1920), 11–51.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §5–§8.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter Set NumberField NumberField.InfinitePlace TauCeti TauCeti.LFunctions
  TauCeti.GlobalNumberFields
open scoped ComplexConjugate nonZeroDivisors Topology

variable {K : Type*} [Field K] [NumberField K]

/-- Hecke's completion of `L(s, χ)` for an ideal class character. -/
noncomputable def heckeClassXi (χ : RayClassCharacter (Modulus.one K)) : ℂ → ℂ :=
  toMeromorphicNFOn (fun s ↦ ((|discr K| : ℤ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
    Gammaℂ s ^ nrComplexPlaces K * heckeLFunctionC χ s) Set.univ

/-! ### The completion factor -/

section Factor

variable (K)

/-- The completion factor `|d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂}`. -/
noncomputable def classGammaFactor (s : ℂ) : ℂ :=
  ((|discr K| : ℤ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

theorem heckeClassXi_def (χ : RayClassCharacter (Modulus.one K)) :
    heckeClassXi χ =
      toMeromorphicNFOn (fun s ↦ classGammaFactor K s * heckeLFunctionC χ s) univ :=
  rfl

theorem discr_cpow_ne_zero (z : ℂ) : ((|discr K| : ℤ) : ℂ) ^ z ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast abs_ne_zero.mpr (discr_ne_zero K)))

theorem analyticAt_discr_cpow (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ ((|discr K| : ℤ) : ℂ) ^ (z / 2)) s := by
  have hd : ((|discr K| : ℤ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr (discr_ne_zero K)
  exact (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ z / 2) s).const_cpow (.inl hd)

theorem meromorphic_classGammaFactor : Meromorphic (classGammaFactor K) := fun s ↦
  (((analyticAt_discr_cpow K s).meromorphicAt.mul ((meromorphic_Gammaℝ s).pow _)).mul
    ((meromorphic_Gammaℂ s).pow _))

theorem classGammaFactor_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    classGammaFactor K s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (discr_cpow_ne_zero K _)
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs))) (pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos hs))

theorem analyticAt_classGammaFactor_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (classGammaFactor K) s :=
  ((analyticAt_discr_cpow K s).mul
    ((analyticAt_Gammaℝ_of_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)).pow _)).mul
    ((analyticAt_Gammaℂ_of_ne_zero (Gammaℂ_ne_zero_of_re_pos hs)).pow _)

/-- The completion factor has no zeros on a punctured neighbourhood of any point. -/
theorem eventually_classGammaFactor_ne_zero (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, classGammaFactor K z ≠ 0 := by
  filter_upwards [(dedekindZetaData K).eventually_gammaFactor_ne_zero x] with z hz
  rw [dedekindZetaData_gammaFactor] at hz
  rw [classGammaFactor, mul_assoc]
  exact mul_ne_zero (discr_cpow_ne_zero K _) hz

/-- Where the completion factor is nonzero, TauCeti's reciprocal factor inverts it. -/
theorem invDedekindZetaCompletionFactor_mul_classGammaFactor {s : ℂ}
    (h : classGammaFactor K s ≠ 0) :
    invDedekindZetaCompletionFactor K s * classGammaFactor K s = 1 := by
  rw [classGammaFactor] at h ⊢
  have hD := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hR := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hC := right_ne_zero_of_mul h
  rw [invDedekindZetaCompletionFactor_def, neg_div, cpow_neg, inv_pow, inv_pow]
  field_simp

end Factor

/-! ### Class representatives and the class-sum representation -/

section ClassSum

/-- Integral representatives `I_c` of the classes, with `[I_c]⁻¹ = c`. -/
theorem exists_classReps (K : Type*) [Field K] [NumberField K] :
    ∃ I : RayClassGroup (Modulus.one K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ,
      ∀ c, oneEquivClassGroup.symm (ClassGroup.mk K (I c))⁻¹ = c := by
  choose J hJ using ClassGroup.mk0_surjective (R := 𝓞 K)
  exact ⟨fun c ↦ FractionalIdeal.mk0 K (J (oneEquivClassGroup c)⁻¹),
    fun c ↦ by simp [ClassGroup.mk_mk0, hJ]⟩

/-- A nontrivial character sums to zero over the class group. -/
theorem sum_heckeClass_eq_zero [Fintype (RayClassGroup (Modulus.one K))]
    {χ : RayClassCharacter (Modulus.one K)} (hχ : χ ≠ 1) :
    ∑ c : RayClassGroup (Modulus.one K), (χ c : ℂ) = 0 :=
  sum_hom_units_eq_zero ((Units.coeHom ℂ).comp χ) (by
    rwa [← MonoidHom.comp_one (Units.coeHom ℂ), ne_eq,
      MonoidHom.cancel_left Units.coeHom_injective])

variable [Fintype (RayClassGroup (Modulus.one K))]
  {I : RayClassGroup (Modulus.one K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ}

-- The following germ statement reproduces the argument of TauCeti's private
-- `analyticAt_and_eq_LSeries_heckeLFunctionC_of_modulus_one` (Hecke/ModulusOne.lean, the Tau
-- Ceti contributors), with the unnormalized class sum in place of its normal form.

/-- At every point the continued `L(s, χ)` has the punctured germ of the reciprocal completion
factor times `Σ_c χ(c) Z(I_c, s)`. -/
theorem heckeLFunctionC_eventuallyEq_sum (χ : RayClassCharacter (Modulus.one K))
    (hI : ∀ c, oneEquivClassGroup.symm (ClassGroup.mk K (I c))⁻¹ = c) (x : ℂ) :
    heckeLFunctionC χ =ᶠ[𝓝[≠] x] fun z ↦ invDedekindZetaCompletionFactor K z *
      ∑ c, (χ c : ℂ) * completedPartialZeta (I c) z := by
  have hsum : Meromorphic fun z ↦ ∑ c, (χ c : ℂ) * completedPartialZeta (I c) z := by
    fun_prop
  have hm : Meromorphic fun z ↦ invDedekindZetaCompletionFactor K z *
      ∑ c, (χ c : ℂ) * completedPartialZeta (I c) z := fun z ↦
    (analyticAt_invDedekindZetaCompletionFactor K z).meromorphicAt.mul (hsum z)
  rw [heckeLFunctionC_def]
  refine meromorphicContinuation_eventuallyEq hm (fun s hs ↦ ?_) (fun s hs ↦ ?_) x
  · have hs₀ : s ≠ 0 := by rintro rfl; norm_num at hs
    have hs₁ : s ≠ 1 := by rintro rfl; norm_num at hs
    exact (analyticAt_invDedekindZetaCompletionFactor K s).mul
      (Finset.analyticAt_fun_sum _ fun c _ ↦
        analyticAt_const.mul (analyticAt_completedPartialZeta (I c) hs₀ hs₁))
  · have hs' : 1 < s.re := hs
    simp_rw [completedPartialZeta_eq_mul_LSeries_rayClassCoeff_one _ hs', hI,
      mul_left_comm (χ _ : ℂ)]
    rw [← Finset.mul_sum, ← mul_assoc,
      invDedekindZetaCompletionFactor_mul_eq_one K (zero_lt_one.trans hs'), one_mul,
      sum_mul_LSeries_rayClassCoeff _ hs']

/-- **The class-sum representation of `ξ_χ`**: for representatives `I_c` with `[I_c]⁻¹ = c`,
`ξ_χ` is the meromorphic normal form of `Σ_c χ(c) Z(I_c, ·)`. -/
theorem heckeClassXi_eq_toMeromorphicNFOn_sum (χ : RayClassCharacter (Modulus.one K))
    (hI : ∀ c, oneEquivClassGroup.symm (ClassGroup.mk K (I c))⁻¹ = c) :
    heckeClassXi χ =
      toMeromorphicNFOn (fun s ↦ ∑ c, (χ c : ℂ) * completedPartialZeta (I c) s) univ := by
  rw [heckeClassXi_def]
  refine toMeromorphicNFOn_univ_congr_nhdsNE fun x ↦ ?_
  filter_upwards [heckeLFunctionC_eventuallyEq_sum χ hI x,
    eventually_classGammaFactor_ne_zero K x] with z hz hA
  rw [hz, ← mul_assoc, mul_comm (classGammaFactor K z),
    invDedekindZetaCompletionFactor_mul_classGammaFactor K hA, one_mul]

/-- For `χ ≠ 1` the class sum has an entire normal form. -/
theorem analyticAt_toMeromorphicNFOn_classSum {χ : RayClassCharacter (Modulus.one K)}
    (hχ : χ ≠ 1) (s : ℂ) : AnalyticAt ℂ
      (toMeromorphicNFOn (fun z ↦ ∑ c, (χ c : ℂ) * completedPartialZeta (I c) z) univ) s :=
  analyticAt_toMeromorphicNFOn_sum_mul_completedPartialZeta Finset.univ I _
    (sum_heckeClass_eq_zero hχ) s

end ClassSum

/-! ### Entirety and the defining product -/

section Product

variable {χ : RayClassCharacter (Modulus.one K)}

/-- **`ξ_χ` is entire** for every nontrivial ideal class character. -/
theorem differentiable_heckeClassXi (hχ : χ ≠ 1) : Differentiable ℂ (heckeClassXi χ) := by
  let _ := Fintype.ofFinite (RayClassGroup (Modulus.one K))
  obtain ⟨I, hI⟩ := exists_classReps K
  rw [heckeClassXi_eq_toMeromorphicNFOn_sum χ hI]
  exact fun s ↦ (analyticAt_toMeromorphicNFOn_classSum hχ s).differentiableAt

theorem analyticAt_heckeClassXi (hχ : χ ≠ 1) (s : ℂ) : AnalyticAt ℂ (heckeClassXi χ) s :=
  (differentiable_heckeClassXi hχ).analyticAt s

theorem meromorphic_classGammaFactor_mul (χ : RayClassCharacter (Modulus.one K)) :
    Meromorphic fun s ↦ classGammaFactor K s * heckeLFunctionC χ s := fun s ↦
  (meromorphic_classGammaFactor K s).mul (meromorphic_heckeLFunctionC χ s)

/-- Near a point of `Re s > 0` where `L(·, χ)` is analytic, `ξ_χ` is the defining product. -/
theorem heckeClassXi_eventuallyEq_of_analyticAt {s : ℂ} (hs : 0 < s.re)
    (hL : AnalyticAt ℂ (heckeLFunctionC χ) s) :
    heckeClassXi χ =ᶠ[𝓝 s] fun z ↦ classGammaFactor K z * heckeLFunctionC χ z := by
  rw [heckeClassXi_def]
  refine (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds
    (meromorphic_classGammaFactor_mul χ).meromorphicOn (mem_univ s)).trans ?_
  have han : AnalyticAt ℂ (fun z ↦ classGammaFactor K z * heckeLFunctionC χ z) s :=
    (analyticAt_classGammaFactor_of_re_pos K hs).mul hL
  rw [toMeromorphicNFAt_eq_self.mpr han.meromorphicNFAt]

/-- **The defining product on `Re s > 0`**: there the gamma factors are analytic and nonzero,
so `ξ_χ(s) = |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} L(s, χ)`. Since `L(·, χ)` is itself in normal
form, this holds for every ideal class character, including at the pole of `ζ_K`. -/
theorem heckeClassXi_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    heckeClassXi χ s = ((|discr K| : ℤ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
      Gammaℂ s ^ nrComplexPlaces K * heckeLFunctionC χ s := by
  have hNF : MeromorphicNFAt (fun z ↦ classGammaFactor K z * heckeLFunctionC χ z) s :=
    (meromorphicNFOn_heckeLFunctionC χ (mem_univ s)).smul_analytic
      (analyticAt_classGammaFactor_of_re_pos K hs) (classGammaFactor_ne_zero_of_re_pos K hs)
  rw [heckeClassXi_def, toMeromorphicNFOn_eq_toMeromorphicNFAt
    (meromorphic_classGammaFactor_mul χ).meromorphicOn (mem_univ s),
    toMeromorphicNFAt_eq_self.mpr hNF]
  rfl

/-- **The Dirichlet series form on `Re s > 1`**, for every ideal class character. -/
theorem heckeClassXi_eq_of_one_lt_re (χ : RayClassCharacter (Modulus.one K)) {s : ℂ}
    (hs : 1 < s.re) :
    heckeClassXi χ s = ((|discr K| : ℤ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
      Gammaℂ s ^ nrComplexPlaces K *
        LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  rw [(heckeClassXi_eventuallyEq_of_analyticAt (zero_lt_one.trans hs)
    (analyticOnNhd_heckeLFunctionC χ s hs)).self_of_nhds]
  dsimp only
  rw [heckeLFunctionC_eq_LSeries_of_modulus_one χ hs]
  rfl

end Product

/-! ### The root number -/

section RootNumber

variable (K) in
/-- The different `𝔡_K` of `K / ℚ`, as a nonzero integral ideal. -/
def differentNZ : (Ideal (𝓞 K))⁰ :=
  ⟨differentIdeal ℤ (𝓞 K), mem_nonZeroDivisors_of_ne_zero (by
    rw [ne_eq, ← FractionalIdeal.coeIdeal_inj (K := K), coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)]
    simp)⟩

variable (K) in
/-- The ideal class of the different, as a ray class modulo `1`. -/
def differentClass : RayClassGroup (Modulus.one K) :=
  oneEquivClassGroup.symm (ClassGroup.mk0 (differentNZ K))

/-- **The root number** `W(χ) = χ([𝔡_K])`: the value of `χ` at the class of the different. -/
def heckeClassRootNumber (χ : RayClassCharacter (Modulus.one K)) : ℂ :=
  (χ (differentClass K) : ℂ)

/-- The class of the different is the inverse of the class of the inverse different
`𝔡⁻¹ = (𝓞_K)^∨`. -/
theorem oneEquivClassGroup_differentClass :
    oneEquivClassGroup (differentClass K) =
      (ClassGroup.mk K (FractionalIdeal.dualEquiv ℤ ℚ 1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))⁻¹ := by
  rw [differentClass, MulEquiv.apply_symm_apply, ← ClassGroup.mk_mk0 (K := K), ← map_inv]
  congr 1
  refine Units.ext ?_
  rw [FractionalIdeal.coe_mk0, Units.val_inv_eq_inv_val, FractionalIdeal.coe_dualEquiv,
    Units.val_one, differentNZ, coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)]

/-- **The root number has modulus one.** -/
theorem norm_heckeClassRootNumber (χ : RayClassCharacter (Modulus.one K)) :
    ‖heckeClassRootNumber χ‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one ?_
    (Nat.card_pos (α := RayClassGroup (Modulus.one K))).ne'
  rw [heckeClassRootNumber, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one,
    Units.val_one]

theorem heckeClassRootNumber_ne_zero (χ : RayClassCharacter (Modulus.one K)) :
    heckeClassRootNumber χ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_heckeClassRootNumber]
  exact one_ne_zero

end RootNumber

/-! ### The functional equation -/

section FunctionalEquation

/-- Two entire functions with the same punctured germs everywhere are equal. -/
theorem eq_of_forall_eventuallyEq_nhdsNE {F H : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hH : Differentiable ℂ H) (h : ∀ x, F =ᶠ[𝓝[≠] x] H) : F = H :=
  funext fun x ↦ (hF x).continuousAt.eq_of_eventuallyEq_nhdsNE (hH x).continuousAt (h x)

variable [Fintype (RayClassGroup (Modulus.one K))]
  {I : RayClassGroup (Modulus.one K) → (FractionalIdeal (𝓞 K)⁰ K)ˣ}

omit [Fintype (RayClassGroup (Modulus.one K))] in
/-- The trace dual of the representative of `c` represents `[𝔡] c⁻¹`. -/
theorem completedPartialZeta_dualEquiv_classRep
    (hI : ∀ c, oneEquivClassGroup.symm (ClassGroup.mk K (I c))⁻¹ = c)
    (c : RayClassGroup (Modulus.one K)) :
    completedPartialZeta (FractionalIdeal.dualEquiv ℤ ℚ (I c)) =
      completedPartialZeta (I (differentClass K * c⁻¹)) := by
  have hmk (c : RayClassGroup (Modulus.one K)) :
      ClassGroup.mk K (I c) = (oneEquivClassGroup c)⁻¹ := by
    rw [← inv_inv (ClassGroup.mk K (I c)), ← oneEquivClassGroup.symm_apply_eq.mp (hI c)]
  refine completedPartialZeta_congr_class ?_
  rw [FractionalIdeal.dualEquiv_eq_mul_inv, map_mul, map_inv, hmk, hmk, map_mul, map_inv,
    oneEquivClassGroup_differentClass]
  group
  rw [mul_comm]

/-- **The class-sum functional equation**, before normalization. -/
theorem sum_completedPartialZeta_one_sub (χ : RayClassCharacter (Modulus.one K))
    (hI : ∀ c, oneEquivClassGroup.symm (ClassGroup.mk K (I c))⁻¹ = c) (z : ℂ) :
    ∑ c, (χ c : ℂ) * completedPartialZeta (I c) (1 - z) =
      heckeClassRootNumber χ * ∑ c, (χ⁻¹ c : ℂ) * completedPartialZeta (I c) z := by
  let e : RayClassGroup (Modulus.one K) ≃ RayClassGroup (Modulus.one K) :=
    (Equiv.inv _).trans (Equiv.mulLeft (differentClass K))
  have he (c : RayClassGroup (Modulus.one K)) : e c = differentClass K * c⁻¹ := rfl
  have hχ (c : RayClassGroup (Modulus.one K)) :
      (χ c : ℂ) = heckeClassRootNumber χ * (χ⁻¹ (e c) : ℂ) := by
    rw [heckeClassRootNumber, he, ← Units.val_mul, MonoidHom.inv_apply, map_mul, map_inv]
    congr 1
    simp only [mul_inv_rev, inv_inv]
    rw [mul_comm (χ c), mul_inv_cancel_left]
  simp_rw [completedPartialZeta_one_sub, completedPartialZeta_dualEquiv_classRep hI, hχ,
    mul_assoc, ← he, ← Finset.mul_sum]
  congr 1
  exact e.sum_comp fun c ↦ (χ⁻¹ c : ℂ) * completedPartialZeta (I c) z

end FunctionalEquation

variable {χ : RayClassCharacter (Modulus.one K)}

/-- **Hecke's functional equation** for an ideal class character `χ ≠ 1`:
`ξ_χ(1 − s) = W(χ) ξ_{χ⁻¹}(s)` with `W(χ) = χ([𝔡_K])`. -/
theorem heckeClassXi_one_sub (hχ : χ ≠ 1) (s : ℂ) :
    heckeClassXi χ (1 - s) = heckeClassRootNumber χ * heckeClassXi χ⁻¹ s := by
  let _ := Fintype.ofFinite (RayClassGroup (Modulus.one K))
  obtain ⟨I, hI⟩ := exists_classReps K
  have hχ' : χ⁻¹ ≠ 1 := fun h ↦ hχ (MonoidHom.ext fun c ↦ by
    simpa [MonoidHom.inv_apply] using DFunLike.congr_fun h c)
  set g : RayClassCharacter (Modulus.one K) → ℂ → ℂ :=
    fun ψ z ↦ ∑ c, (ψ c : ℂ) * completedPartialZeta (I c) z with hg
  have hgm (ψ : RayClassCharacter (Modulus.one K)) : Meromorphic (g ψ) := by
    simp only [hg]
    fun_prop
  have hξ (ψ : RayClassCharacter (Modulus.one K)) (y : ℂ) :
      heckeClassXi ψ =ᶠ[𝓝[≠] y] g ψ := by
    rw [heckeClassXi_eq_toMeromorphicNFOn_sum ψ hI]
    exact (hgm ψ).meromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ y)
  have hF : Differentiable ℂ fun z ↦ heckeClassXi χ (1 - z) :=
    (differentiable_heckeClassXi hχ).comp (differentiable_const _ |>.sub differentiable_id)
  have hH : Differentiable ℂ fun z ↦ heckeClassRootNumber χ * heckeClassXi χ⁻¹ z :=
    (differentiable_heckeClassXi hχ').const_mul _
  refine congrFun (eq_of_forall_eventuallyEq_nhdsNE hF hH fun x ↦ ?_) s
  have htend : Tendsto (fun z : ℂ ↦ 1 - z) (𝓝[≠] x) (𝓝[≠] (1 - x)) :=
    ((continuous_const.sub continuous_id).continuousAt (x := x)).tendsto_nhdsNE
      sub_right_injective
  filter_upwards [(hξ χ (1 - x)).comp_tendsto htend, hξ χ⁻¹ x] with z h1 h2
  simp only [Function.comp_apply] at h1
  rw [h1, h2, hg]
  exact sum_completedPartialZeta_one_sub χ hI z

/-! ### Conjugation and the zero symmetry -/

/-- **Conjugation**: `ξ_{χ⁻¹}(s̄) = conj ξ_χ(s)` for every ideal class character. -/
theorem heckeClassXi_inv_conj (χ : RayClassCharacter (Modulus.one K)) (s : ℂ) :
    heckeClassXi χ⁻¹ (conj s) = conj (heckeClassXi χ s) := by
  have hfun : (fun z ↦ classGammaFactor K z * heckeLFunctionC χ⁻¹ z) =
      conj ∘ (fun z ↦ classGammaFactor K z * heckeLFunctionC χ z) ∘ conj := by
    funext z
    have hD := ofReal_cpow_conj (r := ((discr K).natAbs : ℝ)) (by positivity) (conj z / 2)
    rw [ofReal_natCast, map_div₀, map_ofNat, conj_conj] at hD
    simp only [Function.comp_apply, classGammaFactor, Int.abs_eq_natAbs, Int.cast_natCast,
      map_mul, map_pow, hD, conj_conj, ← Gammaℝ_conj, ← Gammaℂ_conj]
    rw [← heckeLFunctionC_inv_conj, conj_conj]
  have h := congrFun (toMeromorphicNFOn_conj_conj
    (fun z ↦ classGammaFactor K z * heckeLFunctionC χ z) univ) (conj s)
  rw [← hfun, preimage_univ] at h
  simpa only [heckeClassXi_def, Function.comp_apply, conj_conj] using h

theorem heckeClassXi_inv_eq (χ : RayClassCharacter (Modulus.one K)) :
    heckeClassXi χ⁻¹ = conj ∘ heckeClassXi χ ∘ conj := by
  funext z
  simpa only [Function.comp_apply, conj_conj] using heckeClassXi_inv_conj χ (conj z)

/-- The functional equation reflects orders: `ord_{1 − s} ξ_χ = ord_s ξ_{χ⁻¹}`. -/
theorem meromorphicOrderAt_heckeClassXi_one_sub (hχ : χ ≠ 1) (s : ℂ) :
    meromorphicOrderAt (heckeClassXi χ) (1 - s) = meromorphicOrderAt (heckeClassXi χ⁻¹) s := by
  have hfun : heckeClassXi χ ∘ (fun z ↦ 1 - z) = heckeClassRootNumber χ • heckeClassXi χ⁻¹ := by
    funext z
    simp [heckeClassXi_one_sub hχ]
  have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero (f := heckeClassXi χ)
    (g := fun z : ℂ ↦ 1 - z) (x := s) (by fun_prop) (by simp)
  rw [hfun, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt
    (heckeClassRootNumber_ne_zero χ)] at hcomp
  exact hcomp.symm

/-- **Zero symmetry**: the multiplicities of the zeros of `ξ_χ` are invariant under
`ρ ↦ 1 − ρ̄`. -/
theorem analyticOrderNatAt_heckeClassXi_one_sub_conj (hχ : χ ≠ 1) (ρ : ℂ) :
    analyticOrderNatAt (heckeClassXi χ) (1 - conj ρ) =
      analyticOrderNatAt (heckeClassXi χ) ρ := by
  have hm : meromorphicOrderAt (heckeClassXi χ) (1 - conj ρ) =
      meromorphicOrderAt (heckeClassXi χ) ρ := by
    rw [meromorphicOrderAt_heckeClassXi_one_sub hχ, heckeClassXi_inv_eq,
      meromorphicOrderAt_conj_conj, conj_conj]
  rw [(analyticAt_heckeClassXi hχ _).meromorphicOrderAt_eq,
    (analyticAt_heckeClassXi hχ _).meromorphicOrderAt_eq] at hm
  exact congrArg ENat.toNat (ENat.map_natCast_injective hm)

end TauTrack.S75
