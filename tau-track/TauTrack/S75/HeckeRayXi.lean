module

public import TauTrack.S75.HeckeKernelFE
public import TauTrack.S75.HeckeRayClassSum
public import TauTrack.S75.RayExplicit
public import TauCeti.NumberTheory.LFunctions.Theta.UnitFundamentalDomain
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic

/-!
# Hecke's completion of a ramified ray class `L`-function (S75, stage H4b)

Let `χ` be a Grössencharacter of a number field `K` of degree `n`, with finite conductor `𝔣`,
unitary part `χ_u`, harmonic degree `Tr p` and `q = Tr p/(2n)`. Choose integral representatives
`𝔞_c` of the ideal classes `c`, comaximal with `𝔣`, and a nonzero `y₀ ∈ 𝔣^∨` with
`y₀ 𝔣 𝔡 + 𝔣 = 𝓞 K` (`HeckeXiData`; such data exist, `nonempty_heckeXiData`). Stage H2 gives at
each class Hecke's kernel pair, with completed function `Λ_c`, on `𝔞_c` and on the dual ideal
`J_c = y₀⁻¹ (𝔣 𝔞_c)^∨`. The completion is the class sum

  `Ξ_χ(s) = Σ_c χ_u(𝔞_c)⁻¹ Λ_c(s/2 + q)` (`heckeXi`).

When `ε(χ) = 0`:
* on `Re s > 1`, `Ξ_χ(s) = mellinConst χ s · L(s, χ_u)` (`heckeXi_eq_of_one_lt_re`): the values
  `χ_u(𝔞_c)` cancel against stage H2's `χ_u(𝔞_c)`, and `c ↦ c⁻¹` permutes the classes;
* `Ξ_χ` is entire of order at most one (`differentiable_heckeXi`, `orderLE_heckeXi`);
* **Hecke's functional equation** `Ξ_χ(1 − s) = W(χ) conj Ξ_χ(s̄)` holds with the global root
  number `W(χ) = W(χ, y₀) · χ_u(y₀ 𝔣 𝔡)`, `|W(χ)| = 1` (`heckeXi_one_sub`, `heckeXiRoot`,
  `norm_heckeXiRoot`).

The proof of the functional equation runs as follows. Stage H2 turns `Ξ_χ(1 − s)` into
`W(χ, y₀)` times the dual class sum `Σ_c χ_u(𝔞_c)⁻¹ Λ^∨_c(s/2 + q)`
(`heckeXi_one_sub_eq_heckeXiDual`). The ideal `𝔟 = y₀ 𝔣 𝔡` is integral and comaximal with `𝔣`,
and `J_c = (𝔟 𝔞_c)⁻¹` (`HeckeXiData.dualIdeal_eq_inv`). So every class carries the same constant
`χ_u(𝔞_c)⁻¹ χ⁻¹_u(J_c) = χ_u(𝔟)`, because `χ⁻¹_u = conj χ_u = χ_u⁻¹` on ideals prime to `𝔣`
(`HeckeXiData.repValue_inv_mul_dualValue`), and `[J_c]⁻¹ = [𝔟] c` runs over all classes. With
`mellinConst χ⁻¹ = mellinConst χ`, which is real on the real axis, and
`L(s, χ⁻¹_u) = conj L(s̄, χ_u)`, the dual sum is `χ_u(𝔟) conj Ξ_χ(s̄)` on `Re s > 1`, hence
everywhere (`heckeXiDual_eq_conj`).

For a primitive ray class character `ψ` of conductor `𝔣 · ∞_S ≠ 1`, take
`χ = ofRayClassCharacter ψ` (`rayGrossencharacter`, with `P_w = 1` exactly on `S`, so
`Tr p = #S` and `ε(χ) = 0`) and one choice of data (`rayXiData`); this gives `rayXi ψ`.
* `rayXi ψ s = (|d_K| N𝔣)^{s/2} Γ_ℝ(s)^{r₁ − #S} Γ_ℝ(s + 1)^{#S} Γ_ℂ(s)^{r₂} L(s, ψ)` on
  `Re s > 1` (`rayXi_eq_of_one_lt_re`).
* `L(s, ψ)` is `rayXi ψ` times the entire reciprocal gamma factor on the whole plane
  (`heckeLFunctionC_eq_rayXi_mul`, by TauCeti's `meromorphicContinuation_eq`). So `L(s, ψ)` is
  entire and the product formula holds on `Re s > 0` (`rayXi_eq_of_re_pos`).
* `rayXi ψ (1 − s) = W(ψ) conj rayXi ψ (s̄)` with `|W(ψ)| = 1` (`rayXi_one_sub`,
  `norm_rayRootNumber`), where `W(ψ) = W(χ, y₀) · ψ(y₀ 𝔣 𝔡)` (`rayRootNumber_eq`) and
  `W(χ, y₀) = (−i)^{#S} τ(χ, y₀) conj N(y₀^p) / (√N𝔣 |N(y₀^p)|)`, with `τ` TauCeti's Gauss sum.
* `isRayCompletion_rayXi`: the fields of `IsRayCompletion` with `e = r₁ − #S`, `o = #S`,
  `c₂ = r₂` and `Q = |d_K| N𝔣`.

The payoff is Weil's explicit formula in PaperLib's shape for ramified `ψ`
(`rayClassExplicitFormula`). It holds for every `ψ ≠ 1` through `exists_isRayCompletion`, whose
conductor-one case is account §7.9's `heckeClassXi`. Weil positivity follows with GRH for `ψ` as a
hypothesis (`rayClass_weil_positivity`).

## References

* E. Hecke, *Eine neue Art von Zetafunktionen und ihre Beziehungen zur Verteilung der
  Primzahlen*, Math. Z. 1 (1918), 357–376; Math. Z. 6 (1920), 11–51.
* A. Weil, *Sur les « formules explicites » de la théorie des nombres premiers*, Comm. Sém.
  Math. Univ. Lund, tome supplémentaire (1952), 252–265.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6–§8.
-/

@[expose] public section

noncomputable section

namespace TauTrack.S75

open Complex Filter Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate ComplexOrder nonZeroDivisors Topology

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-! ### The parameter `y₀` and the class representatives -/

/-- **A nonzero parameter `y₀`.** Stage H1's `y₀ ∈ 𝔣^∨` with `y₀ 𝔣 𝔡 + 𝔣 = 𝓞 K` may be `0` when
`𝔣 = 𝓞 K`; then `y₀ = 1` serves, since `1 ∈ 𝔡⁻¹` and `𝔡 ≤ 𝓞 K`. -/
theorem exists_ne_zero_mem_dual_spanSingleton_mul_add_eq_one {𝔣 : Ideal (𝓞 K)} (h𝔣 : 𝔣 ≠ ⊥) :
    ∃ y₀ : (FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K),
      (y₀ : K) ≠ 0 ∧ FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * 𝔣 *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + 𝔣 = 1 := by
  obtain ⟨y₀, hy₀⟩ := exists_mem_dual_spanSingleton_mul_add_eq_one h𝔣
  by_cases h0 : (y₀ : K) = 0
  · have h1 : (𝔣 : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rwa [h0, map_zero, zero_mul, zero_mul, zero_add] at hy₀
    have hmem : (1 : K) ∈
        (FractionalIdeal.dual ℤ ℚ (𝔣 : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) := by
      rw [h1]
      exact FractionalIdeal.one_le_dual_one ℤ ℚ (L := K) (B := 𝓞 K)
        (FractionalIdeal.one_mem_one _)
    refine ⟨⟨1, hmem⟩, one_ne_zero, ?_⟩
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ (1 : K) * 𝔣 *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + 𝔣 = 1
    rw [h1, map_one, one_mul, one_mul, ← FractionalIdeal.sup_eq_add,
      sup_eq_right]
    exact FractionalIdeal.coeIdeal_le_one
  · exact ⟨y₀, h0, hy₀⟩

/-- **The data of the class sum** for a Größencharakter `χ` with finite conductor `𝔣`: integral
representatives `𝔞_c` of the ideal classes `c`, comaximal with `𝔣`, and a nonzero parameter
`y₀ ∈ 𝔣^∨` with `y₀ 𝔣 𝔡 + 𝔣 = 𝓞 K` (the input of stages H1 and H2). -/
structure HeckeXiData (χ : Grossencharacter K 𝔪) where
  /-- The integral representative `𝔞_c` of the class `c`. -/
  rep : ClassGroup (𝓞 K) → (Ideal (𝓞 K))⁰
  rep_sup : ∀ c, (rep c : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤
  mk0_rep : ∀ c, ClassGroup.mk0 (rep c) = c
  /-- The parameter `y₀ ∈ 𝔣^∨` of Hecke's inversion. -/
  y₀ : (FractionalIdeal.dual ℤ ℚ (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) :
    Submodule (𝓞 K) K)
  y₀_ne_zero : (y₀ : K) ≠ 0
  hy₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (y₀ : K) * χ.conductor.finitePart *
    (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) + χ.conductor.finitePart = 1

/-- The data of the class sum exist for every Größencharakter: coprime representatives
(`ClassGroup.exists_mk0_eq_and_isCoprime`) and a nonzero `y₀`. -/
theorem nonempty_heckeXiData (χ : Grossencharacter K 𝔪) : Nonempty (HeckeXiData χ) := by
  have h𝔣 := χ.conductor.finitePart_ne_bot
  choose a ha using fun c : ClassGroup (𝓞 K) ↦ ClassGroup.exists_mk0_eq_and_isCoprime c h𝔣
  obtain ⟨y₀, hy0, hy₀⟩ := exists_ne_zero_mem_dual_spanSingleton_mul_add_eq_one h𝔣
  exact ⟨⟨a, fun c ↦ Ideal.isCoprime_iff_sup_eq.mp (ha c).2, fun c ↦ (ha c).1, y₀, hy0, hy₀⟩⟩

namespace HeckeXiData

variable {χ : Grossencharacter K 𝔪} (d : HeckeXiData χ)

theorem dualIdeal_ne_zero (c : ClassGroup (𝓞 K)) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (d.y₀ : K)⁻¹ *
      FractionalIdeal.dual ℤ ℚ
        ((χ.conductor.finitePart * d.rep c : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
  refine mul_ne_zero ?_ (FractionalIdeal.dual_ne_zero ℤ ℚ ?_)
  · rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact inv_ne_zero d.y₀_ne_zero
  · rw [ne_eq, FractionalIdeal.coeIdeal_eq_zero, ← ne_eq, ← Ideal.zero_eq_bot]
    exact mul_ne_zero (by simpa using χ.conductor.finitePart_ne_bot)
      (nonZeroDivisors.coe_ne_zero (d.rep c))

/-- The dual ideal `J_c = y₀⁻¹ (𝔣 𝔞_c)^∨` of stage H2. -/
def dualIdeal (c : ClassGroup (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 _ (d.dualIdeal_ne_zero c)

theorem coe_dualIdeal (c : ClassGroup (𝓞 K)) :
    (d.dualIdeal c : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (d.y₀ : K)⁻¹ *
        FractionalIdeal.dual ℤ ℚ
          ((χ.conductor.finitePart * d.rep c : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
  rfl

/-- **Hecke's kernel pair at the class `c`** (stage H2), on TauCeti's unit fundamental domain. -/
def pair (c : ClassGroup (𝓞 K)) : FEPairWithLevel ℂ :=
  heckeKernelFEPair χ (d.rep c) (d.rep_sup c) d.y₀ d.hy₀ (d.dualIdeal c) (d.coe_dualIdeal c)
    isUnitFundamentalDomain_unitFundamentalDomain

/-- The value `χ_u(𝔞_c)` of the unitary ideal character at the representative. -/
def repValue (c : ClassGroup (𝓞 K)) : ℂ :=
  (χ.toHeckeCharacter.unitaryPart.idealCharacter
    ⟨_, mk0_mem_idealsPrimeTo_unitaryModulus χ (d.rep c) (d.rep_sup c)⟩ : ℂ)

theorem repValue_ne_zero (c : ClassGroup (𝓞 K)) : d.repValue c ≠ 0 := Units.ne_zero _

end HeckeXiData

/-! ### The class sum -/

/-- **Hecke's class sum** `Ξ_χ(s) = Σ_c χ_u(𝔞_c)⁻¹ Λ_c(s/2 + q)`, `q = Tr p/(2n)`, with `Λ_c`
the completed function of Hecke's kernel pair at the class `c`. -/
def heckeXi (χ : Grossencharacter K 𝔪) (d : HeckeXiData χ) (s : ℂ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K), (d.repValue c)⁻¹ * (d.pair c).Λ
    (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))

/-- The dual class sum `Ξ^∨_χ(s) = Σ_c χ_u(𝔞_c)⁻¹ Λ^∨_c(s/2 + q)`, built from the swapped pairs. -/
def heckeXiDual (χ : Grossencharacter K 𝔪) (d : HeckeXiData χ) (s : ℂ) : ℂ :=
  ∑ c : ClassGroup (𝓞 K), (d.repValue c)⁻¹ * (d.pair c).symm.Λ
    (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ))

section ClassSum

variable (χ : Grossencharacter K 𝔪) (d : HeckeXiData χ)

open HeckeCone

open scoped Classical in
/-- **The class sum is the completed `L`-series** on `Re s > 1`:
`Ξ_χ(s) = mellinConst χ s · L(s, χ_u)`. Each class contributes
`mellinConst χ s · χ_u(𝔞_c) · L_{c⁻¹}(s)` (stage H2), the values `χ_u(𝔞_c)` cancel, and
`c ↦ c⁻¹` permutes the classes. -/
theorem heckeXi_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    heckeXi χ d s = mellinConst χ s *
      LSeries (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction) s := by
  have hterm (c : ClassGroup (𝓞 K)) : (d.repValue c)⁻¹ * (d.pair c).Λ
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) =
      mellinConst χ s * LSeries (normCoeff K
        (classWeight χ.toHeckeCharacter.unitaryIdealWeight c⁻¹)) s := by
    rw [HeckeXiData.pair, heckeKernelFEPair_Λ_eq_LSeries _ _ _ _ _ _ _ _ hs, ClassGroup.mk_mk0,
      d.mk0_rep c]
    have h0 := d.repValue_ne_zero c
    rw [HeckeXiData.repValue] at h0 ⊢
    field_simp
  rw [heckeXi]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [LSeries_normCoeff_eq_sum_classWeight _ hs]
  congr 1
  exact (Equiv.sum_comp (Equiv.inv (ClassGroup (𝓞 K)))
    fun c ↦ LSeries (normCoeff K (classWeight χ.toHeckeCharacter.unitaryIdealWeight c)) s)

variable {χ}

/-- **The class sum is entire** when `ε(χ) = 0`. -/
theorem differentiable_heckeXi (hε : χ.heckeEpsilon = 0) : Differentiable ℂ (heckeXi χ d) := by
  have h (c : ClassGroup (𝓞 K)) : Differentiable ℂ fun s : ℂ ↦ (d.repValue c)⁻¹ * (d.pair c).Λ
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) :=
    ((differentiable_heckeKernelFEPair_Λ χ _ _ _ _ _ _ _ hε).comp (by fun_prop)).const_mul _
  have hfun : heckeXi χ d = fun s ↦ ∑ c : ClassGroup (𝓞 K), (d.repValue c)⁻¹ * (d.pair c).Λ
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) := rfl
  rw [hfun]
  exact Differentiable.fun_sum fun c _ ↦ h c

/-- **The class sum has order at most one** when `ε(χ) = 0`. -/
theorem orderLE_heckeXi (hε : χ.heckeEpsilon = 0) : OrderLE (heckeXi χ d) 1 :=
  OrderLE.sum fun _ _ ↦
    (orderLE_heckeKernelFEPair_Λ_half_add χ _ _ _ _ _ _ _ hε).const_mul _

/-- The dual class sum is entire when `ε(χ) = 0`. -/
theorem differentiable_heckeXiDual (hε : χ.heckeEpsilon = 0) :
    Differentiable ℂ (heckeXiDual χ d) := by
  have h (c : ClassGroup (𝓞 K)) : Differentiable ℂ fun s : ℂ ↦ (d.repValue c)⁻¹ *
      (d.pair c).symm.Λ
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) :=
    ((differentiable_heckeKernelFEPair_symm_Λ χ _ _ _ _ _ _ _ hε).comp (by fun_prop)).const_mul _
  have hfun : heckeXiDual χ d = fun s ↦ ∑ c : ClassGroup (𝓞 K), (d.repValue c)⁻¹ *
      (d.pair c).symm.Λ
        (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) := rfl
  rw [hfun]
  exact Differentiable.fun_sum fun c _ ↦ h c

/-- **Stage H2 summed over the classes**: `Ξ_χ(1 − s) = W(χ, y₀) Ξ^∨_χ(s)` when `ε(χ) = 0`. -/
theorem heckeXi_one_sub_eq_heckeXiDual (hε : χ.heckeEpsilon = 0) (s : ℂ) :
    heckeXi χ d (1 - s) = heckeKernelRoot χ d.y₀ * heckeXiDual χ d s := by
  rw [heckeXi, heckeXiDual, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h := heckeKernelFEPair_Λ_half_add_eq_of_heckeEpsilon_eq_zero χ (d.rep c) (d.rep_sup c)
    d.y₀ d.hy₀ (d.dualIdeal c) (d.coe_dualIdeal c)
    isUnitFundamentalDomain_unitFundamentalDomain hε (1 - s)
  rw [sub_sub_cancel] at h
  rw [HeckeXiData.pair, h]
  ring

end ClassSum

/-! ### The unitary character on integral ideals prime to `𝔣` -/

section Values

variable (χ : Grossencharacter K 𝔪)

/-- On an integral ideal comaximal with `𝔣`, the unitary ideal character is the unitary ideal
weight (stage H3's `heckeCone_idealCharacter_unitaryPart_eq`). -/
theorem idealCharacter_unitaryPart_mk0 (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤) :
    (χ.toHeckeCharacter.unitaryPart.idealCharacter
        ⟨_, mk0_mem_idealsPrimeTo_unitaryModulus χ 𝔞 h𝔞⟩ : ℂ) =
      χ.toHeckeCharacter.unitaryIdealWeight.val (𝔞 : Ideal (𝓞 K)) := by
  have h𝔟 : (𝔞 : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo (HeckeCone.unitaryModulus χ) := by
    refine Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff_sup_eq_top.mpr
      ⟨nonZeroDivisors.coe_ne_zero 𝔞, ?_⟩)
    simpa [HeckeCharacter.finiteConductor_unitaryPart] using h𝔞
  rw [← heckeCone_idealCharacter_unitaryPart_eq χ.toHeckeCharacter ⟨_, h𝔟⟩]
  congr 2
  exact Subtype.ext (Units.ext (by
    rw [NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]))

/-- The unitary ideal weight has modulus one on the integral ideals comaximal with `𝔣`. -/
theorem norm_unitaryIdealWeight_of_sup_eq_top (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : (𝔞 : Ideal (𝓞 K)) ⊔ χ.conductor.finitePart = ⊤) :
    ‖χ.toHeckeCharacter.unitaryIdealWeight.val (𝔞 : Ideal (𝓞 K))‖ = 1 := by
  have hne : χ.toHeckeCharacter.unitaryIdealWeight.val (𝔞 : Ideal (𝓞 K)) ≠ 0 := by
    rw [← idealCharacter_unitaryPart_mk0 χ 𝔞 h𝔞]
    exact Units.ne_zero _
  exact UnitaryIdealWeight.norm_eq_one _
    ((MultiplicativeIdealWeight.apply_ne_zero_iff_isGood _ _).mp hne)

/-- Inversion conjugates the unitary ideal weight (TauCeti's `unitaryIdealWeight_inv`). -/
theorem unitaryIdealWeight_inverse_apply (I : Ideal (𝓞 K)) :
    χ.inverse.toHeckeCharacter.unitaryIdealWeight.val I =
      conj (χ.toHeckeCharacter.unitaryIdealWeight.val I) := by
  rw [Grossencharacter.toHeckeCharacter_inverse, HeckeCharacter.unitaryIdealWeight_inv,
    UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply]

/-- The inverse character has the same finite conductor. -/
theorem finitePart_conductor_inverse :
    χ.inverse.conductor.finitePart = χ.conductor.finitePart := by
  rw [Grossencharacter.finitePart_conductor, Grossencharacter.finitePart_conductor,
    Grossencharacter.toHeckeCharacter_inverse, HeckeCharacter.finiteConductor_inv]

end Values

/-! ### The ideal `𝔟 = y₀ 𝔣 𝔡` -/

namespace HeckeXiData

variable {χ : Grossencharacter K 𝔪} (d : HeckeXiData χ)

theorem exists_coeIdeal_eq : ∃ b : Ideal (𝓞 K), (b : FractionalIdeal (𝓞 K)⁰ K) =
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (d.y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by
  refine FractionalIdeal.le_one_iff_exists_coeIdeal.mp ?_
  rw [← d.hy₀]
  exact le_add_right le_rfl

/-- The integral ideal `𝔟 = y₀ 𝔣 𝔡`. It is comaximal with `𝔣`, and `J_c = (𝔟 𝔞_c)⁻¹`. -/
def rootIdeal : Ideal (𝓞 K) := d.exists_coeIdeal_eq.choose

theorem coe_rootIdeal : ((d.rootIdeal : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (d.y₀ : K) * χ.conductor.finitePart *
      (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) :=
  d.exists_coeIdeal_eq.choose_spec

theorem rootIdeal_sup : d.rootIdeal ⊔ χ.conductor.finitePart = ⊤ := by
  rw [← FractionalIdeal.coeIdeal_inj (K := K), FractionalIdeal.coeIdeal_sup, d.coe_rootIdeal,
    FractionalIdeal.coeIdeal_top, d.hy₀]

theorem rootIdeal_mem : d.rootIdeal ∈ (Ideal (𝓞 K))⁰ := by
  rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot, ne_eq,
    ← FractionalIdeal.coeIdeal_eq_zero (K := K), d.coe_rootIdeal]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact d.y₀_ne_zero
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr χ.conductor.finitePart_ne_bot
  · exact FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot

/-- `𝔟 = y₀ 𝔣 𝔡` as a nonzero integral ideal. -/
def rootIdealNZ : (Ideal (𝓞 K))⁰ := ⟨d.rootIdeal, d.rootIdeal_mem⟩

/-- **`J_c = (𝔟 𝔞_c)⁻¹`**, from `(𝔣𝔞)^∨ = (𝔣𝔞𝔡)⁻¹`. -/
theorem dualIdeal_eq_inv (c : ClassGroup (𝓞 K)) :
    d.dualIdeal c = (FractionalIdeal.mk0 K d.rootIdealNZ * FractionalIdeal.mk0 K (d.rep c))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
  have hs : FractionalIdeal.spanSingleton (𝓞 K)⁰ (d.y₀ : K) ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact d.y₀_ne_zero
  have hF : (χ.conductor.finitePart : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr χ.conductor.finitePart_ne_bot
  have hA : ((d.rep c : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.coe_ne_zero (d.rep c))
  have hX : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  rw [Units.val_mul, Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0,
    Units.val_one, d.coe_dualIdeal, rootIdealNZ, d.coe_rootIdeal,
    FractionalIdeal.dual_eq_mul_inv ℤ ℚ
      ((χ.conductor.finitePart * d.rep c : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K),
    coeIdeal_differentIdeal ℤ ℚ K (𝓞 K), FractionalIdeal.coeIdeal_mul, map_inv₀]
  field_simp

/-- The value `χ⁻¹_u(J_c)` of the unitary ideal character of the inverse at the dual ideal. -/
def dualValue (c : ClassGroup (𝓞 K)) : ℂ :=
  (χ.inverse.toHeckeCharacter.unitaryPart.idealCharacter
    ⟨d.dualIdeal c, mem_idealsPrimeTo_unitaryModulus_inverse χ (d.rep c) (d.rep_sup c) d.y₀
      d.hy₀ (d.dualIdeal c) (d.coe_dualIdeal c)⟩ : ℂ)

/-- **The constants of the class sum line up**: `χ_u(𝔞_c)⁻¹ χ⁻¹_u(J_c) = χ_u(𝔟)` for every class
`c`. Indeed `J_c = (𝔟 𝔞_c)⁻¹` and `χ⁻¹_u = conj χ_u = χ_u⁻¹` on ideals prime to `𝔣`. -/
theorem repValue_inv_mul_dualValue (c : ClassGroup (𝓞 K)) :
    (d.repValue c)⁻¹ * d.dualValue c =
      χ.toHeckeCharacter.unitaryIdealWeight.val d.rootIdeal := by
  have hb : (d.rootIdealNZ : Ideal (𝓞 K)) ⊔ χ.inverse.conductor.finitePart = ⊤ := by
    rw [finitePart_conductor_inverse]
    exact d.rootIdeal_sup
  have ha : (d.rep c : Ideal (𝓞 K)) ⊔ χ.inverse.conductor.finitePart = ⊤ := by
    rw [finitePart_conductor_inverse]
    exact d.rep_sup c
  have hsub : (⟨d.dualIdeal c, mem_idealsPrimeTo_unitaryModulus_inverse χ (d.rep c)
      (d.rep_sup c) d.y₀ d.hy₀ (d.dualIdeal c) (d.coe_dualIdeal c)⟩ :
        idealsPrimeTo (HeckeCone.unitaryModulus χ.inverse)) =
      (⟨_, mk0_mem_idealsPrimeTo_unitaryModulus χ.inverse d.rootIdealNZ hb⟩ *
        ⟨_, mk0_mem_idealsPrimeTo_unitaryModulus χ.inverse (d.rep c) ha⟩)⁻¹ :=
    Subtype.ext (by simp [d.dualIdeal_eq_inv c])
  have h1 := norm_unitaryIdealWeight_of_sup_eq_top χ d.rootIdealNZ d.rootIdeal_sup
  have h2 := norm_unitaryIdealWeight_of_sup_eq_top χ (d.rep c) (d.rep_sup c)
  have h2' : χ.toHeckeCharacter.unitaryIdealWeight.val (d.rep c : Ideal (𝓞 K)) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [h2]; exact one_ne_zero)
  rw [dualValue, hsub, map_inv, map_mul, Units.val_inv_eq_inv_val, Units.val_mul,
    idealCharacter_unitaryPart_mk0 χ.inverse d.rootIdealNZ hb,
    idealCharacter_unitaryPart_mk0 χ.inverse (d.rep c) ha,
    unitaryIdealWeight_inverse_apply, unitaryIdealWeight_inverse_apply, repValue,
    idealCharacter_unitaryPart_mk0 χ (d.rep c) (d.rep_sup c), ← Complex.inv_eq_conj h1,
    ← Complex.inv_eq_conj h2]
  simp only [rootIdealNZ]
  field_simp

end HeckeXiData

/-! ### Conjugation of the gamma factor and of the series -/

section Conj

variable (χ : Grossencharacter K 𝔪)

open HeckeCone

/-- The inverse character has the same Mellin constant: the same harmonic exponents and the same
finite conductor. -/
theorem mellinConst_inverse (s : ℂ) : mellinConst χ.inverse s = mellinConst χ s := by
  have hinv := Grossencharacter.toHeckeCharacter_inverse χ
  simp only [mellinConst_eq, Grossencharacter.harmonicExponent_of_toHeckeCharacter_eq_inv hinv]
  rw [hinv, HeckeCharacter.finiteConductor_inv]

/-- `conj (n ^ conj z) = n ^ z` for a natural number `n`. -/
theorem conj_natCast_cpow_conj (n : ℕ) (z : ℂ) : conj ((n : ℂ) ^ (conj z)) = (n : ℂ) ^ z := by
  have h := ofReal_cpow_conj (r := (n : ℝ)) (Nat.cast_nonneg n) z
  rw [ofReal_natCast] at h
  rw [h, conj_conj]

/-- `conj (n ^ (s̄/2)) = n ^ (s/2)` for a natural number `n`. -/
theorem conj_natCast_cpow_conj_div_two (n : ℕ) (s : ℂ) :
    conj ((n : ℂ) ^ (conj s / 2)) = (n : ℂ) ^ (s / 2) := by
  rw [show conj s / 2 = conj (s / 2) by rw [map_div₀, map_ofNat], conj_natCast_cpow_conj]

/-- **The Mellin constant is real on the real axis**: `conj (mellinConst χ (conj s)) =
mellinConst χ s`. -/
theorem conj_mellinConst_conj (s : ℂ) : conj (mellinConst χ (conj s)) = mellinConst χ s := by
  have hd : ((|discr K| : ℤ) : ℂ) = (((discr K).natAbs : ℕ) : ℂ) := by
    rw [Int.abs_eq_natAbs, Int.cast_natCast]
  simp only [mellinConst_eq, map_mul, map_prod, hd, conj_natCast_cpow_conj_div_two,
    ← Gammaℝ_conj, ← Gammaℂ_conj, map_add, map_div₀, map_natCast, map_ofNat, conj_conj]

/-- The `L`-series of the inverse is the reflected `L`-series:
`L(s, χ⁻¹_u) = conj L(s̄, χ_u)` (TauCeti's `LSeries_normCoeff_star`). -/
theorem LSeries_inverse_eq_conj (s : ℂ) :
    LSeries (normCoeff K χ.inverse.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction)
        s =
      conj (LSeries (normCoeff K χ.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction)
        (conj s)) := by
  rw [Grossencharacter.toHeckeCharacter_inverse, HeckeCharacter.unitaryIdealWeight_inv]
  simp only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_conj,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_conj]
  have h := LSeries_normCoeff_star K
    χ.toHeckeCharacter.unitaryIdealWeight.val.toIdealArithmeticFunction (conj s)
  rw [conj_conj] at h
  simpa [Complex.star_def] using h

end Conj

/-! ### The functional equation of the class sum -/

section FunctionalEquation

variable {χ : Grossencharacter K 𝔪} (d : HeckeXiData χ)

open HeckeCone

/-- **The global root number** `W(χ) = W(χ, y₀) · χ_u(y₀ 𝔣 𝔡)`, with `W(χ, y₀)` the root number
of Hecke's kernel pair (`heckeKernelRoot`). -/
def heckeXiRoot (χ : Grossencharacter K 𝔪) (d : HeckeXiData χ) : ℂ :=
  heckeKernelRoot χ d.y₀ * χ.toHeckeCharacter.unitaryIdealWeight.val d.rootIdeal

/-- **The global root number has modulus one.** -/
theorem norm_heckeXiRoot : ‖heckeXiRoot χ d‖ = 1 := by
  rw [heckeXiRoot, norm_mul, norm_heckeKernelRoot χ d.y₀ d.hy₀ d.y₀_ne_zero, one_mul]
  exact norm_unitaryIdealWeight_of_sup_eq_top χ d.rootIdealNZ d.rootIdeal_sup

theorem heckeXiRoot_ne_zero : heckeXiRoot χ d ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_heckeXiRoot]; exact one_ne_zero)

open scoped Classical in
/-- **The dual class sum on `Re s > 1`**: `Ξ^∨_χ(s) = χ_u(𝔟) · mellinConst χ⁻¹ s · L(s, χ⁻¹_u)`.
Each class contributes `χ_u(𝔞_c)⁻¹ χ⁻¹_u(J_c) · L_{[J_c]⁻¹}(s, χ⁻¹_u)` (stage H2), the constant is
`χ_u(𝔟)` for every class, and `[J_c]⁻¹ = [𝔟] c` runs over all classes. -/
theorem heckeXiDual_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    heckeXiDual χ d s = χ.toHeckeCharacter.unitaryIdealWeight.val d.rootIdeal *
      (mellinConst χ.inverse s * LSeries (normCoeff K
        χ.inverse.toHeckeCharacter.unitaryIdealWeight.toIdealArithmeticFunction) s) := by
  have hcls (c : ClassGroup (𝓞 K)) : (ClassGroup.mk K (d.dualIdeal c))⁻¹ =
      ClassGroup.mk0 d.rootIdealNZ * c := by
    rw [d.dualIdeal_eq_inv, map_inv, inv_inv, map_mul, ClassGroup.mk_mk0, ClassGroup.mk_mk0,
      d.mk0_rep]
  have hterm (c : ClassGroup (𝓞 K)) : (d.repValue c)⁻¹ * (d.pair c).symm.Λ
      (s / 2 + ((χ.harmonicDegree : ℝ) / (2 * (Module.finrank ℚ K : ℝ)) : ℝ)) =
      χ.toHeckeCharacter.unitaryIdealWeight.val d.rootIdeal * (mellinConst χ.inverse s *
        LSeries (normCoeff K (classWeight χ.inverse.toHeckeCharacter.unitaryIdealWeight
          (ClassGroup.mk0 d.rootIdealNZ * c))) s) := by
    rw [HeckeXiData.pair, heckeKernelFEPair_symm_Λ_eq_LSeries _ _ _ _ _ _ _ _ hs, hcls,
      ← d.repValue_inv_mul_dualValue c, HeckeXiData.dualValue]
    ring
  rw [heckeXiDual]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [LSeries_normCoeff_eq_sum_classWeight _ hs]
  congr 2
  exact Equiv.sum_comp (Equiv.mulLeft (ClassGroup.mk0 d.rootIdealNZ)) fun c ↦
    LSeries (normCoeff K (classWeight χ.inverse.toHeckeCharacter.unitaryIdealWeight c)) s

/-- `Ξ^∨_χ(s) = χ_u(𝔟) conj Ξ_χ(s̄)` on `Re s > 1`. -/
theorem heckeXiDual_eq_conj_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    heckeXiDual χ d s =
      χ.toHeckeCharacter.unitaryIdealWeight.val d.rootIdeal * conj (heckeXi χ d (conj s)) := by
  have hs' : 1 < (conj s).re := by rwa [conj_re]
  rw [heckeXiDual_eq_of_one_lt_re d hs, heckeXi_eq_of_one_lt_re χ d hs', mellinConst_inverse,
    LSeries_inverse_eq_conj, map_mul, conj_mellinConst_conj]

/-- **`Ξ^∨_χ(s) = χ_u(𝔟) conj Ξ_χ(s̄)` everywhere** when `ε(χ) = 0`: both sides are entire and
agree on `Re s > 1`. -/
theorem heckeXiDual_eq_conj (hε : χ.heckeEpsilon = 0) (s : ℂ) :
    heckeXiDual χ d s =
      χ.toHeckeCharacter.unitaryIdealWeight.val d.rootIdeal * conj (heckeXi χ d (conj s)) := by
  have hF := differentiable_heckeXiDual d hε
  have hG : Differentiable ℂ fun s ↦
      χ.toHeckeCharacter.unitaryIdealWeight.val d.rootIdeal * conj (heckeXi χ d (conj s)) := by
    intro z
    have h := ((differentiable_heckeXi d hε) (conj z)).conj_conj
    rw [conj_conj] at h
    exact h.const_mul _
  have heq := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hF.analyticAt z)
    (fun z _ ↦ hG.analyticAt z) (z₀ := 2) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      exact heckeXiDual_eq_conj_of_one_lt_re d hz)
  exact congrFun heq s

/-- **Hecke's functional equation for the class sum** when `ε(χ) = 0`:
`Ξ_χ(1 − s) = W(χ) conj Ξ_χ(s̄)`, `W(χ) = W(χ, y₀) χ_u(y₀ 𝔣 𝔡)`, `|W(χ)| = 1`. -/
theorem heckeXi_one_sub (hε : χ.heckeEpsilon = 0) (s : ℂ) :
    heckeXi χ d (1 - s) = heckeXiRoot χ d * conj (heckeXi χ d (conj s)) := by
  rw [heckeXi_one_sub_eq_heckeXiDual d hε, heckeXiDual_eq_conj d hε, heckeXiRoot, mul_assoc]

end FunctionalEquation

/-! ### The reciprocal gamma factor -/

section GammaInv

/-- The reciprocal gamma factor `Q^{-s/2} Γ_ℝ(s)⁻ᵉ Γ_ℝ(s + 1)⁻ᵒ Γ_ℂ(s)^{-c₂}`. It is entire, since
`1/Γ_ℝ` and `1/Γ_ℂ` are (`Complex.differentiable_Gammaℝ_inv`,
`Complex.differentiable_Gammaℂ_inv`). -/
def rayGammaFactorInv (e o c₂ : ℕ) (Q : ℝ) (s : ℂ) : ℂ :=
  (Q : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ e * (Gammaℝ (s + 1))⁻¹ ^ o * (Gammaℂ s)⁻¹ ^ c₂

theorem differentiable_rayGammaFactorInv (e o c₂ : ℕ) {Q : ℝ} (hQ : 0 < Q) :
    Differentiable ℂ (rayGammaFactorInv e o c₂ Q) := by
  have hQ' : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  have h1 : Differentiable ℂ fun s : ℂ ↦ (Q : ℂ) ^ (-(s / 2)) := fun s ↦
    ((differentiableAt_id.div_const 2).neg).const_cpow (.inl hQ')
  have h2 : Differentiable ℂ fun s : ℂ ↦ (Gammaℝ (s + 1))⁻¹ :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  exact ((h1.mul (differentiable_Gammaℝ_inv.pow e)).mul (h2.pow o)).mul
    (differentiable_Gammaℂ_inv.pow c₂)

/-- On `Re s > 0` the reciprocal gamma factor inverts the gamma factor. -/
theorem rayGammaFactor_mul_rayGammaFactorInv (e o c₂ : ℕ) {Q : ℝ} (hQ : 0 < Q) {s : ℂ}
    (hs : 0 < s.re) : rayGammaFactor e o c₂ Q s * rayGammaFactorInv e o c₂ Q s = 1 := by
  have hQ' : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  have hO : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hR := Gammaℝ_ne_zero_of_re_pos hs
  have hR1 := Gammaℝ_ne_zero_of_re_pos hO
  have hC := Gammaℂ_ne_zero_of_re_pos hs
  have hA : (Q : ℂ) ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hQ')
  rw [rayGammaFactor, rayGammaFactorInv, cpow_neg, inv_pow, inv_pow, inv_pow]
  field_simp

end GammaInv

/-! ### Hecke's completion of a primitive ray class `L`-function -/

section Ray

variable (ψ : PrimitiveRayClassCharacter K)

/-- The data of the class sum for `ψ`, chosen once: coprime representatives and `y₀`. -/
def rayXiData : HeckeXiData (rayGrossencharacter ψ) :=
  Classical.choice (nonempty_heckeXiData _)

/-- **Hecke's completion of `L(s, ψ)`** for a primitive ray class character `ψ`: the class sum
`Σ_c χ_u(𝔞_c)⁻¹ Λ_c(s/2 + #S/(2n))` of Hecke's kernel pairs of `χ = ofRayClassCharacter ψ`. -/
def rayXi : ℂ → ℂ :=
  heckeXi (rayGrossencharacter ψ) (rayXiData ψ)

/-- **The root number of `ψ`**: `W(ψ) = W(χ, y₀) · ψ(y₀ 𝔣 𝔡)` (`rayRootNumber_eq`) with
`W(χ, y₀) = (−i)^{#S} τ(χ, y₀) conj N(y₀^p) / (√N𝔣 |N(y₀^p)|)` (`heckeKernelRoot`), where `p` is
`1` at the places of `S` and `0` elsewhere. -/
def rayRootNumber : ℂ :=
  heckeXiRoot (rayGrossencharacter ψ) (rayXiData ψ)

theorem rayRootNumber_eq : rayRootNumber ψ = heckeKernelRoot (rayGrossencharacter ψ)
    (rayXiData ψ).y₀ * ψ.character.toUnitaryIdealWeight.val (rayXiData ψ).rootIdeal := by
  rw [rayRootNumber, heckeXiRoot, unitaryIdealWeight_rayGrossencharacter]

theorem norm_rayRootNumber : ‖rayRootNumber ψ‖ = 1 :=
  norm_heckeXiRoot _

theorem rayRootNumber_ne_zero : rayRootNumber ψ ≠ 0 :=
  heckeXiRoot_ne_zero _

variable {ψ}

/-- A ray class character of conductor `≠ 1` is nontrivial. -/
theorem ne_one_of_conductor_ne_one (hψ1 : ψ.conductor ≠ Modulus.one K) : ψ ≠ 1 := by
  rintro rfl
  exact hψ1 PrimitiveRayClassCharacter.conductor_one

theorem heckeEpsilon_rayGrossencharacter_eq_zero (hψ1 : ψ.conductor ≠ Modulus.one K) :
    (rayGrossencharacter ψ).heckeEpsilon = 0 := by
  simp [heckeEpsilon_rayGrossencharacter, hψ1]

variable (ψ) in
/-- **`rayXi ψ` is the completed Dirichlet series on `Re s > 1`**:
`rayXi ψ s = (|d_K| N𝔣)^{s/2} Γ_ℝ(s)^{r₁ − #S} Γ_ℝ(s + 1)^{#S} Γ_ℂ(s)^{r₂} L(s, ψ)`. -/
theorem rayXi_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    rayXi ψ s = rayGammaFactor (nrRealPlaces K - ψ.conductor.infinitePart.card)
        ψ.conductor.infinitePart.card (nrComplexPlaces K)
        (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) s *
      LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  rw [rayXi, heckeXi_eq_of_one_lt_re _ _ hs, mellinConst_rayGrossencharacter,
    unitaryIdealWeight_rayGrossencharacter]

/-- **`rayXi ψ` is entire** for `ψ` of conductor `≠ 1`. -/
theorem differentiable_rayXi (hψ1 : ψ.conductor ≠ Modulus.one K) :
    Differentiable ℂ (rayXi ψ) :=
  differentiable_heckeXi _ (heckeEpsilon_rayGrossencharacter_eq_zero hψ1)

/-- **`rayXi ψ` has order at most one** for `ψ` of conductor `≠ 1`. -/
theorem orderLE_rayXi (hψ1 : ψ.conductor ≠ Modulus.one K) : OrderLE (rayXi ψ) 1 :=
  orderLE_heckeXi _ (heckeEpsilon_rayGrossencharacter_eq_zero hψ1)

/-- **Hecke's functional equation for a ramified primitive ray class character**:
`rayXi ψ (1 − s) = W(ψ) conj (rayXi ψ s̄)`, `|W(ψ)| = 1`. -/
theorem rayXi_one_sub (hψ1 : ψ.conductor ≠ Modulus.one K) (s : ℂ) :
    rayXi ψ (1 - s) = rayRootNumber ψ * conj (rayXi ψ (conj s)) :=
  heckeXi_one_sub _ (heckeEpsilon_rayGrossencharacter_eq_zero hψ1) s

/-- **`L(s, ψ)` is entire and equals `rayXi ψ` times the reciprocal gamma factor.** The product is
entire and is the Dirichlet series on `Re s > 1`, so it is TauCeti's canonical continuation
(`meromorphicContinuation_eq`). -/
theorem heckeLFunctionC_eq_rayXi_mul (hψ1 : ψ.conductor ≠ Modulus.one K) :
    heckeLFunctionC ψ.character = fun s ↦ rayXi ψ s *
      rayGammaFactorInv (nrRealPlaces K - ψ.conductor.infinitePart.card)
        ψ.conductor.infinitePart.card (nrComplexPlaces K)
        (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) s := by
  have hd := (differentiable_rayXi hψ1).mul
    (differentiable_rayGammaFactorInv (nrRealPlaces K - ψ.conductor.infinitePart.card)
      ψ.conductor.infinitePart.card (nrComplexPlaces K) (rayConductor_pos ψ))
  rw [heckeLFunctionC_def]
  refine meromorphicContinuation_eq (AnalyticOnNhd.meromorphicNFOn fun z _ ↦ hd.analyticAt z)
    fun s (hs : 1 < s.re) ↦ ?_
  rw [rayXi_eq_of_one_lt_re ψ hs, mul_right_comm,
    rayGammaFactor_mul_rayGammaFactorInv _ _ _ (rayConductor_pos ψ) (zero_lt_one.trans hs),
    one_mul]

/-- `L(s, ψ)` is its Dirichlet series on `Re s > 1`. -/
theorem eqOn_LSeries_rayXi (hψ1 : ψ.conductor ≠ Modulus.one K) :
    EqOn (heckeLFunctionC ψ.character)
      (LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction))
      {s | 1 < s.re} := fun s (hs : 1 < s.re) ↦ by
  rw [heckeLFunctionC_eq_rayXi_mul hψ1]
  dsimp only
  rw [rayXi_eq_of_one_lt_re ψ hs, mul_right_comm,
    rayGammaFactor_mul_rayGammaFactorInv _ _ _ (rayConductor_pos ψ) (zero_lt_one.trans hs),
    one_mul]

/-- **`L(s, ψ)` is entire** for `ψ` of conductor `≠ 1`. -/
theorem analyticAt_heckeLFunctionC_of_conductor_ne_one (hψ1 : ψ.conductor ≠ Modulus.one K)
    (s : ℂ) : AnalyticAt ℂ (heckeLFunctionC ψ.character) s := by
  rw [heckeLFunctionC_eq_rayXi_mul hψ1]
  exact ((differentiable_rayXi hψ1).mul (differentiable_rayGammaFactorInv _ _ _
    (rayConductor_pos ψ))).analyticAt s

/-- **The defining product on `Re s > 0`**:
`rayXi ψ s = (|d_K| N𝔣)^{s/2} Γ_ℝ(s)^{r₁ − #S} Γ_ℝ(s + 1)^{#S} Γ_ℂ(s)^{r₂} L(s, ψ)`. -/
theorem rayXi_eq_of_re_pos (hψ1 : ψ.conductor ≠ Modulus.one K) {s : ℂ} (hs : 0 < s.re) :
    rayXi ψ s = rayGammaFactor (nrRealPlaces K - ψ.conductor.infinitePart.card)
        ψ.conductor.infinitePart.card (nrComplexPlaces K)
        (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) s *
      heckeLFunctionC ψ.character s := by
  rw [heckeLFunctionC_eq_rayXi_mul hψ1]
  dsimp only
  rw [mul_left_comm, rayGammaFactor_mul_rayGammaFactorInv _ _ _ (rayConductor_pos ψ) hs,
    mul_one]

/-- **Hecke's completion of a ramified primitive ray class character is a ray completion**
(`IsRayCompletion`), with `e = r₁ − #S`, `o = #S`, `c₂ = r₂` and `Q = |d_K| N𝔣`. -/
theorem isRayCompletion_rayXi (hψ1 : ψ.conductor ≠ Modulus.one K) :
    IsRayCompletion ψ (nrRealPlaces K - ψ.conductor.infinitePart.card)
      ψ.conductor.infinitePart.card (nrComplexPlaces K)
      (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) (rayXi ψ) where
  conductor_pos := rayConductor_pos ψ
  eqOn_LSeries := eqOn_LSeries_rayXi hψ1
  analyticAt_L := analyticAt_heckeLFunctionC_of_conductor_ne_one hψ1
  differentiable := differentiable_rayXi hψ1
  orderLE := orderLE_rayXi hψ1
  eq_of_re_pos _ hs := rayXi_eq_of_re_pos hψ1 hs
  functional_equation := ⟨rayRootNumber ψ, rayRootNumber_ne_zero ψ, rayXi_one_sub hψ1⟩

/-- **Weil's explicit formula for a ramified primitive ray class character** in PaperLib's shape:
zeros of `rayXi ψ`, no polar term, the archimedean term of `Γ_ℝ(s)^{r₁ − #S} Γ_ℝ(s + 1)^{#S}
Γ_ℂ(s)^{r₂}` with log-conductor `log(|d_K| N𝔣)`, and the prime side of `ψ`. -/
theorem rayClassExplicitFormula (hψ1 : ψ.conductor ≠ Modulus.one K) :
    ExplicitFormulaFor (rayXi ψ) (fun _ ↦ 0)
      (rayArchSide (nrRealPlaces K - ψ.conductor.infinitePart.card)
        ψ.conductor.infinitePart.card (nrComplexPlaces K)
        (Real.log (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ))))
      ψ.rieszCoeff (fun n ↦ conj (ψ.rieszCoeff n)) :=
  (isRayCompletion_rayXi hψ1).explicitFormula (ne_one_of_conductor_ne_one hψ1)

/-- **Every nontrivial primitive ray class character has a ray completion.** For conductor `≠ 1`
it is `rayXi ψ`; for conductor one, account §7.9's `heckeClassXi` (`#S = 0`, `N𝔣 = 1`). -/
theorem exists_isRayCompletion (hψ : ψ ≠ 1) :
    ∃ F, IsRayCompletion ψ (nrRealPlaces K - ψ.conductor.infinitePart.card)
      ψ.conductor.infinitePart.card (nrComplexPlaces K)
      (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) F := by
  by_cases hψ1 : ψ.conductor = Modulus.one K
  · obtain ⟨𝔣, χ, hχ⟩ := ψ
    change 𝔣 = Modulus.one K at hψ1
    subst hψ1
    have hne : χ ≠ 1 := fun h ↦ hψ ((PrimitiveRayClassCharacter.character_eq_one_iff _).mp h)
    have e1 : (Modulus.one K).infinitePart.card = 0 := by simp
    have e2 : (Ideal.absNorm (Modulus.one K).finitePart : ℝ) = 1 := by simp
    refine ⟨heckeClassXi χ, ?_⟩
    change IsRayCompletion ⟨Modulus.one K, χ, hχ⟩
      (nrRealPlaces K - (Modulus.one K).infinitePart.card) (Modulus.one K).infinitePart.card
      (nrComplexPlaces K) (|(discr K : ℝ)| * (Ideal.absNorm (Modulus.one K).finitePart : ℝ))
      (heckeClassXi χ)
    rw [e1, e2, Nat.sub_zero, mul_one]
    exact isRayCompletion_heckeClassXi hne
  · exact ⟨rayXi ψ, isRayCompletion_rayXi hψ1⟩

/-- **Weil's explicit formula for every nontrivial primitive ray class character**, from the
completion of `exists_isRayCompletion`. -/
theorem exists_rayClassExplicitFormula (hψ : ψ ≠ 1) :
    ∃ F, IsRayCompletion ψ (nrRealPlaces K - ψ.conductor.infinitePart.card)
        ψ.conductor.infinitePart.card (nrComplexPlaces K)
        (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)) F ∧
      ExplicitFormulaFor F (fun _ ↦ 0)
        (rayArchSide (nrRealPlaces K - ψ.conductor.infinitePart.card)
          ψ.conductor.infinitePart.card (nrComplexPlaces K)
          (Real.log (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ))))
        ψ.rieszCoeff (fun n ↦ conj (ψ.rieszCoeff n)) := by
  obtain ⟨F, hF⟩ := exists_isRayCompletion hψ
  exact ⟨F, hF, hF.explicitFormula hψ⟩

/-- **Weil positivity for every nontrivial primitive ray class character, under GRH for `ψ`**
(`HeckeGRH`, a hypothesis), in PaperLib's shape. -/
theorem rayClass_weil_positivity (hψ : ψ ≠ 1) (hGRH : HeckeGRH ψ.character) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    0 ≤ rayArchSide (nrRealPlaces K - ψ.conductor.infinitePart.card)
          ψ.conductor.infinitePart.card (nrComplexPlaces K)
          (Real.log (|(discr K : ℝ)| * (Ideal.absNorm ψ.conductor.finitePart : ℝ)))
          (weilConv u (weilAdjoint u)) -
        primeSide ψ.rieszCoeff (fun n ↦ conj (ψ.rieszCoeff n)) (weilConv u (weilAdjoint u)) := by
  obtain ⟨F, hF⟩ := exists_isRayCompletion hψ
  exact hF.weil_positivity hψ hGRH hu hus

/-! ### Independence of the choices -/

/-- **A ray completion is unique**: two completions with the same gamma factor are entire and
agree on `Re s > 0`. -/
theorem IsRayCompletion.unique {e o c₂ : ℕ} {Q : ℝ} {F G : ℂ → ℂ}
    (hF : IsRayCompletion ψ e o c₂ Q F) (hG : IsRayCompletion ψ e o c₂ Q G) : F = G :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun z _ ↦ hF.differentiable.analyticAt z)
    (fun z _ ↦ hG.differentiable.analyticAt z) (z₀ := 1) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0 : ℝ) < (1 : ℂ).re by norm_num)] with z hz
      rw [hF.eq_of_re_pos z hz, hG.eq_of_re_pos z hz])

/-- **The root number of a ray completion is unique**, since `F(2) ≠ 0`. -/
theorem IsRayCompletion.root_unique {e o c₂ : ℕ} {Q : ℝ} {F : ℂ → ℂ}
    (hF : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) {W W' : ℂ}
    (hW : ∀ s, F (1 - s) = W * conj (F (conj s)))
    (hW' : ∀ s, F (1 - s) = W' * conj (F (conj s))) : W = W' := by
  have h2 : F 2 ≠ 0 := hF.ne_zero_of_one_le_re hψ (by norm_num)
  have h := (hW 2).symm.trans (hW' 2)
  rw [map_ofNat] at h
  exact mul_right_cancel₀ ((map_ne_zero _).mpr h2) h

/-- **`rayXi ψ` does not depend on the choices**: the class sum built from any representatives
and any `y₀` is the same function. -/
theorem heckeXi_eq_rayXi (hψ1 : ψ.conductor ≠ Modulus.one K)
    (d : HeckeXiData (rayGrossencharacter ψ)) : heckeXi _ d = rayXi ψ :=
  AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ ↦
      (differentiable_heckeXi d (heckeEpsilon_rayGrossencharacter_eq_zero hψ1)).analyticAt z)
    (fun z _ ↦ (differentiable_rayXi hψ1).analyticAt z) (z₀ := 2) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      rw [rayXi, heckeXi_eq_of_one_lt_re _ d hz, heckeXi_eq_of_one_lt_re _ _ hz])

/-- **The root number `W(ψ)` does not depend on the choices**: for any representatives and any
`y₀`, `W(χ, y₀) · ψ(y₀ 𝔣 𝔡) = W(ψ)`. -/
theorem heckeXiRoot_eq_rayRootNumber (hψ1 : ψ.conductor ≠ Modulus.one K)
    (d : HeckeXiData (rayGrossencharacter ψ)) : heckeXiRoot _ d = rayRootNumber ψ :=
  (isRayCompletion_rayXi hψ1).root_unique (ne_one_of_conductor_ne_one hψ1)
    (fun s ↦ by
      rw [← heckeXi_eq_rayXi hψ1 d]
      exact heckeXi_one_sub d (heckeEpsilon_rayGrossencharacter_eq_zero hψ1) s)
    (rayXi_one_sub hψ1)

end Ray

end TauTrack.S75
