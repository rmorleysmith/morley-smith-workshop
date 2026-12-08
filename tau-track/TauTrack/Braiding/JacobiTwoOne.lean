import TauTrack.Braiding.JacobiMul
import TauTrack.Siegel.JacobiDimBound

/-!
# `J_{2,1} = 0` (S77, 7 Dec 2026)

S76 §1s (`docs/S76-BRAIDINGS.md`) left `J_{2,1} = 0` open: the corpus's Taylor argument
(`Siegel.jacobi_one_eq_zero_of_low`) needs a cusp form, and `Siegel.cuspFormOfQSeries` does not
reach the constant term of `φ(·, 0) ∈ M₂`. This file adds the constant.

* `modularFormOfQSeries`: **a constant plus a level-one `q`-series `Σ_{n ≥ 1} b(n)qⁿ` with the
  `S`-law of weight `k` is a modular form of weight `k`** (bounded at `i∞`, by `Siegel.qser_small`);
  the non-cuspidal companion of `Siegel.cuspFormOfQSeries`.
* `qser_eq_add_posPart`: `Σ_{n ≥ 0} A(n)qⁿ = A(0) + Σ_{n ≥ 1} A(n)qⁿ`.
* `jacobi_two_one_coeff_eq_zero`: **every coefficient function `d` of weight `2` and index `1`
  vanishes.** The function `χ₀ = φ(·, 0)` has constant term `d(0)` and lies in `M₂ = 0`
  (`Siegel.modularForm_eq_zero_of_dimM_le` at `k = 2`), so `d(0) = 0` (let `Im τ → ∞`). Then `d`
  is a cusp coefficient function and the Taylor argument applies with `S₂ = S₄ = 0`.
* `jacobiTwoOne_eq_zero`: **`J_{2,1} = 0`**: every `φ : Siegel.JacobiForm 2 1` vanishes on
  `ℍ × ℂ`.

So `dim J_{k,1} = dim M_k + dim S_{k+2}` holds at `k = 2` as `0 = 0 + 0`; S76 proved it for every
even `k ≥ 4` (`HeatOperator.finrank_jacobiOneCoeffs_even`) and `J_{k,1} = 0` for odd `k`
(`JacobiFourOne.jacobiOne_eq_zero_of_odd`). This file does not import those (it avoids the
`Braiding/Weil` import chain), so the statement here is unbundled from `jacobiOneCoeffs`.

Classical: Eichler–Zagier, *The theory of Jacobi forms* (1985), Theorem 3.5 (`J_{k,1} ↪ M_k ⊕
S_{k+2}` by the Taylor development, so `J_{2,1} = 0`) `[memory]`; `M₂(SL₂(ℤ)) = 0` (Hecke)
`[memory]`. No novelty is claimed.
-/

open Complex ModularForm Filter Topology
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

namespace TauTrack.Braiding.JacobiTwoOne

open TauTrack.Siegel TauTrack.Braiding.JacobiMul

/-! ## A constant plus a cuspidal `q`-series -/

/-- **A constant plus a level-one cuspidal `q`-series with the `S`-law is a modular form.** -/
noncomputable def modularFormOfQSeries (k : ℤ) (c : ℂ) (b : ℤ → ℂ) (hb : QSummable b)
    (hb0 : ∀ n ≤ 0, b n = 0)
    (hS : ∀ τ : ℂ, 0 < τ.im → c + qser b (-1 / τ) = τ ^ k * (c + qser b τ)) :
    ModularForm 𝒮ℒ k :=
  have hSl : ((fun τ : ℍ ↦ c + qser b τ) ∣[k] ModularGroup.S) = fun τ : ℍ ↦ c + qser b τ := by
    ext τ
    rw [SlashInvariantForm.slash_S_apply]
    show (c + qser b (-(τ : ℂ))⁻¹) * (τ : ℂ) ^ (-k) = c + qser b τ
    rw [show (-(τ : ℂ))⁻¹ = -1 / τ by rw [inv_neg, neg_div, one_div], hS τ τ.im_pos,
      mul_right_comm, ← zpow_add₀ (ne_zero τ), add_neg_cancel, zpow_zero, one_mul]
  have hTl : ((fun τ : ℍ ↦ c + qser b τ) ∣[k] ModularGroup.T) = fun τ : ℍ ↦ c + qser b τ := by
    ext τ
    rw [SL_slash_apply, denom, modular_T_smul]
    simp [qser_add_one, add_comm]
  { toFun := fun τ : ℍ ↦ c + qser b τ
    slash_action_eq' := by
      rintro _ ⟨γ, rfl⟩
      exact SlashInvariantForm.slash_action_generators_SL2Z hSl hTl γ
    holo' := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      refine ((differentiableOn_const c).add (differentiableOn_qser hb hb0)).congr
        fun z hz ↦ ?_
      simp [ofComplex_apply_of_im_pos hz]
    bdd_at_cusps' := by
      intro c' hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro γ _
      rw [SlashInvariantForm.slash_action_generators_SL2Z hSl hTl]
      rw [UpperHalfPlane.isBoundedAtImInfty_iff]
      obtain ⟨A, hA⟩ := qser_small hb hb0 one_pos
      exact ⟨‖c‖ + 1, A, fun τ hτ ↦ (norm_add_le _ _).trans (by gcongr; exact hA τ hτ)⟩ }

theorem modularFormOfQSeries_apply (k : ℤ) (c : ℂ) (b : ℤ → ℂ) (hb : QSummable b)
    (hb0 : ∀ n ≤ 0, b n = 0)
    (hS : ∀ τ : ℂ, 0 < τ.im → c + qser b (-1 / τ) = τ ^ k * (c + qser b τ)) (τ : ℍ) :
    modularFormOfQSeries k c b hb hb0 hS τ = c + qser b τ := rfl

/-- The part `n ≥ 1` of a coefficient function. -/
def posPart (A : ℤ → ℂ) (n : ℤ) : ℂ := if n ≤ 0 then 0 else A n

theorem posPart_nonpos (A : ℤ → ℂ) : ∀ n ≤ 0, posPart A n = 0 := fun n hn ↦ by
  simp [posPart, hn]

theorem qSummable_posPart {A : ℤ → ℂ} (hA : QSummable A) : QSummable (posPart A) :=
  fun y hy ↦ (hA y hy).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦
    mul_le_mul_of_nonneg_right (by unfold posPart; split_ifs <;> simp) (Real.exp_pos _).le

/-- `Σ_{n ≥ 0} A(n)qⁿ = A(0) + Σ_{n ≥ 1} A(n)qⁿ`. -/
theorem qser_eq_add_posPart {A : ℤ → ℂ} (hA : QSummable A) (hneg : ∀ n < 0, A n = 0) {τ : ℂ}
    (hτ : 0 < τ.im) : qser A τ = A 0 + qser (posPart A) τ := by
  have hs : Summable fun n : ℤ ↦ A n * cexp (2 * π * I * (n * τ)) :=
    Summable.of_norm ((hA τ.im hτ).congr fun n ↦ by rw [norm_mul, norm_cexp_qn])
  rw [qser, hs.tsum_eq_add_tsum_ite 0, qser]
  simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  congr 1
  refine tsum_congr fun n ↦ ?_
  unfold posPart
  rcases lt_trichotomy n 0 with h | rfl | h
  · simp [h.ne, h.le, hneg n h]
  · simp
  · simp [h.ne', not_le.mpr h]

/-! ## Weight two, index one -/

/-- **Every coefficient function of weight `2` and index `1` is zero**: if `d(N) = 0` for
`N < 0`, `d` is supported on discriminants, and `Σ d(4n − r²) qⁿζʳ` converges to a function with
the `S`-law of weight `2` and index `1`, then `d = 0`. -/
theorem jacobi_two_one_coeff_eq_zero {d : ℤ → ℂ} {f : ℂ → ℂ → ℂ}
    (hd0 : ∀ N < 0, d N = 0) (hd4 : DiscSupported d)
    (hexp : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      HasSum (fun nr : ℤ × ℤ ↦ jc d nr.1 nr.2 * cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) (f τ z))
    (hS : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
      f (-1 / τ) (z / τ) = τ ^ (2 : ℤ) * cexp (2 * π * I * (z ^ 2 / τ)) * f τ z) :
    d = 0 := by
  set A := jAcoef d with hAdef
  have hQ : QSummable A := (chi_fiber0 hexp).1
  have hAneg : ∀ n < 0, A n = 0 := fun n hn ↦ by
    rw [hAdef, jAcoef]
    simp only [jc]
    exact (tsum_congr fun r ↦ hd0 _ (by nlinarith [sq_nonneg r])).trans tsum_zero
  have hA0 : A 0 = d 0 := by
    rw [hAdef, jAcoef, tsum_eq_single (f := fun r : ℤ ↦ jc d 0 r) 0 fun r hr ↦ ?_]
    · simp [jc]
    · have : 0 < r ^ 2 := by positivity
      simp only [jc]
      exact hd0 _ (by omega)
  have hsplit : ∀ τ : ℂ, 0 < τ.im → f τ 0 = d 0 + qser (posPart A) τ := fun τ hτ ↦ by
    rw [f_zero_eq_qser hexp hτ, qser_eq_add_posPart hQ hAneg hτ, hA0]
  have hS0 : ∀ τ : ℂ, 0 < τ.im → f (-1 / τ) 0 = τ ^ (2 : ℤ) * f τ 0 := fun τ hτ ↦ by
    have h := hS τ hτ 0
    simpa using h
  set G : ModularForm 𝒮ℒ ((2 : ℕ) : ℤ) := modularFormOfQSeries ((2 : ℕ) : ℤ) (d 0) (posPart A)
    (qSummable_posPart hQ) (posPart_nonpos A) (fun τ hτ ↦ by
      rw [← hsplit _ (im_neg_inv_pos hτ), ← hsplit τ hτ, hS0 τ hτ]
      rfl) with hGdef
  have hG : G = 0 :=
    modularForm_eq_zero_of_dimM_le (by simp [levelOneDimM])
  -- `d(0) = 0`: the constant is the limit of `G` at `i∞`
  have hc : d 0 = 0 := by
    by_contra hne
    have hε : 0 < ‖d 0‖ / 2 := by positivity
    obtain ⟨M, hM⟩ := qser_small (qSummable_posPart hQ) (posPart_nonpos A) hε
    set y : ℝ := max M 1 with hy
    have hy0 : 0 < ((y : ℂ) * I).im := by simp [hy]
    have hval : d 0 + qser (posPart A) ((y : ℂ) * I) = 0 := by
      have h := congrArg (fun F : ModularForm 𝒮ℒ ((2 : ℕ) : ℤ) ↦ F ⟨(y : ℂ) * I, hy0⟩) hG
      simpa [hGdef, modularFormOfQSeries_apply] using h
    have hle := hM ((y : ℂ) * I) (by simp [hy])
    rw [show qser (posPart A) ((y : ℂ) * I) = -d 0 by linear_combination hval, norm_neg] at hle
    linarith
  have hneg : ∀ N ≤ 0, d N = 0 := fun N hN ↦ by
    rcases hN.lt_or_eq with h | rfl
    · exact hd0 N h
    · exact hc
  have hlowA : ∀ n : ℤ, n ≤ levelOneDimS 2 → jAcoef d n = 0 := fun n hn ↦
    jAcoef_nonpos hneg n (by simpa [levelOneDimS, levelOneDimM] using hn)
  have hlowB : ∀ n : ℤ, n ≤ levelOneDimS (2 + 2) → jBcoef d n = 0 := fun n hn ↦
    jBcoef_nonpos hneg n (by simpa [levelOneDimS, levelOneDimM] using hn)
  have key := jacobi_one_eq_zero_of_low 2 hexp hS hneg hlowA hlowB
  funext N
  rcases (by omega : N % 4 = 0 ∨ N % 4 = 3 ∨ N % 4 = 1 ∨ N % 4 = 2) with h | h | h | h
  · exact key N (.inl h)
  · exact key N (.inr h)
  · exact hd4 N (.inl h)
  · exact hd4 N (.inr h)

/-- **`J_{2,1} = 0`**: every Jacobi form of weight `2` and index `1` vanishes. -/
theorem jacobiTwoOne_eq_zero (φ : JacobiForm 2 1) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    φ.toFun τ z = 0 := by
  obtain ⟨c, -, hc⟩ := φ.expansion
  have hcs := JacobiForm.coef_support φ hc
  have hd := jacobi_two_one_coeff_eq_zero (d := indexOneC c) (f := φ.toFun)
    (fun N hN ↦ indexOneC_neg hcs hN) (discSupported_indexOneC c)
    (fun τ hτ z ↦ by simpa only [jc_indexOneC φ hc] using hc τ hτ z)
    (fun τ hτ z ↦ JacobiForm.S_law φ hτ z)
  refine (hc τ hτ z).unique ?_
  convert hasSum_zero with nr
  rw [← jc_indexOneC φ hc, hd]
  simp [jc]

end TauTrack.Braiding.JacobiTwoOne
