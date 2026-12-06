module

public import TauTrack.S75.RayRiesz
public import TauTrack.S75.RayNonvanishing
public import TauTrack.S75.HeckeClassExplicit
import Mathlib.Tactic
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv

/-!
# Weil's explicit formula for a ray class character, from its completion (S75)

Let `ψ ≠ 1` be a primitive ray class character of a number field `K`. Hecke's functional equation
(stage H4 of `docs/S75-RAMIFIED-HECKE.md`) is to deliver an entire completion `F` of `L(s, ψ)`. This
file records what it must deliver as one structure, `IsRayCompletion ψ e o c₂ Q F`:

* `L(s, ψ)` is its Dirichlet series on `Re s > 1` and is entire;
* `F` is entire of order at most one;
* `F(s) = Q^{s/2} Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂} L(s, ψ)` on `Re s > 0`;
* `F(1 − s) = W·conj F(s̄)` for some `W ≠ 0`.

For `ψ` of conductor `𝔣·∞_S` these hold with `e = r₁ − |S|`, `o = |S|`, `c₂ = r₂` and
`Q = |d_K| N𝔣`. From them alone, account §7.9's chain runs.
* The zeros of `F` lie in the open strip (`IsRayCompletion.re_mem_Ioo_of_eq_zero`), and are
  symmetric under `ρ ↦ 1 − ρ̄` with multiplicity.
* `F′/F` splits into gamma and `L` parts, and `F′/F(0) = −conj F′/F(1)`. So the finite part of
  `L′/L` at `0` is `c = −κ̄ + (e + o + 2c₂)(γ + log 2π) − log Q`, `κ = L′/L(1)`.
* The Riesz identity (`RayRiesz`), route B′, and the archimedean match (`ArchRay`) give **Weil's
  explicit formula in PaperLib's shape** (`IsRayCompletion.explicitFormula`), and with `HeckeGRH`
  as a hypothesis, Weil positivity (`IsRayCompletion.weil_positivity`).

The class group case is an instance (`isRayCompletion_heckeClassXi`, with `e = r₁`, `o = 0`,
`c₂ = r₂`, `Q = |d_K|`). It shows the inputs are satisfiable, and it recovers account §7.9's
formula (`heckeClassExplicitFormula_of_isRayCompletion`).

Classical: Hecke (1918, 1920); Weil (1952); Neukirch, *Algebraic Number Theory*, VII §8.
-/

@[expose] public section

namespace TauTrack.S75

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Set
open TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields
open scoped ComplexConjugate ComplexOrder Topology

variable {K : Type*} [Field K] [NumberField K]

/-- The gamma factor `Q^{s/2} Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`. -/
noncomputable def rayGammaFactor (e o c₂ : ℕ) (Q : ℝ) (s : ℂ) : ℂ :=
  (Q : ℂ) ^ (s / 2) * Gammaℝ s ^ e * Gammaℝ (s + 1) ^ o * Gammaℂ s ^ c₂

theorem rayGammaFactor_ne_zero_of_re_pos (e o c₂ : ℕ) {Q : ℝ} (hQ : 0 < Q) {s : ℂ}
    (hs : 0 < s.re) : rayGammaFactor e o c₂ Q s ≠ 0 := by
  have hQ' : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  have hO : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (.inl hQ'))
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)))
      (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hO))) (pow_ne_zero _ (Gammaℂ_ne_zero_of_re_pos hs))

/-- The logarithmic derivative of `Q^{s/2} Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂} L(s)` on `Re s > 0`
where `L` is differentiable and nonzero. -/
theorem logDeriv_rayGammaFactor_mul (e o c₂ : ℕ) {Q : ℝ} (hQ : 0 < Q) {L : ℂ → ℂ} {s : ℂ}
    (hs : 0 < s.re) (hLd : DifferentiableAt ℂ L s) (hL : L s ≠ 0) :
    logDeriv (fun z ↦ rayGammaFactor e o c₂ Q z * L z) s = (Real.log Q : ℂ) / 2 +
      e * logDeriv Gammaℝ s + o * logDeriv Gammaℝ (s + 1) + c₂ * logDeriv Gammaℂ s +
        logDeriv L s := by
  have hQ' : (Q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hQ.ne'
  have hO : 0 < (s + 1).re := by simp only [add_re, one_re]; linarith
  have hR := Gammaℝ_ne_zero_of_re_pos hs
  have hR1 := Gammaℝ_ne_zero_of_re_pos hO
  have hC := Gammaℂ_ne_zero_of_re_pos hs
  have hdR := (analyticAt_Gammaℝ_of_ne_zero hR).differentiableAt
  have hdR1 : DifferentiableAt ℂ (fun z ↦ Gammaℝ (z + 1)) s :=
    DifferentiableAt.comp (f := fun z : ℂ ↦ z + 1) s
      (analyticAt_Gammaℝ_of_ne_zero hR1).differentiableAt (by fun_prop)
  have hdC := (analyticAt_Gammaℂ_of_ne_zero hC).differentiableAt
  have hdA : DifferentiableAt ℂ (fun w : ℂ ↦ (Q : ℂ) ^ (w / 2)) s :=
    (differentiableAt_id.div_const 2).const_cpow (.inl hQ')
  have hA : (Q : ℂ) ^ (s / 2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hQ')
  have hpow : logDeriv (fun z : ℂ ↦ (Q : ℂ) ^ (z / 2)) s = log (Q : ℂ) / 2 := by
    have h := logDeriv_comp (f := fun z : ℂ ↦ (Q : ℂ) ^ z) (g := fun z : ℂ ↦ z / 2)
      (differentiableAt_id.const_cpow (.inl hQ')) (by fun_prop) (x := s)
    simpa [Function.comp_def, logDeriv_const_cpow hQ', div_eq_mul_inv] using h
  have hshift : logDeriv (fun z ↦ Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
    have h := logDeriv_comp (f := Gammaℝ) (g := fun z : ℂ ↦ z + 1)
      (analyticAt_Gammaℝ_of_ne_zero hR1).differentiableAt (by fun_prop) (x := s)
    simpa [Function.comp_def] using h
  have hlog : log (Q : ℂ) = (Real.log Q : ℂ) := (ofReal_log hQ.le).symm
  simp only [rayGammaFactor]
  rw [logDeriv_fun_mul (f := fun z ↦ (Q : ℂ) ^ (z / 2) * Gammaℝ z ^ e * Gammaℝ (z + 1) ^ o *
      Gammaℂ z ^ c₂) (g := L) s
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ hR)) (pow_ne_zero _ hR1))
        (pow_ne_zero _ hC)) hL
      (((hdA.mul (hdR.pow _)).mul (hdR1.pow _)).mul (hdC.pow _)) hLd,
    logDeriv_fun_mul (f := fun z ↦ (Q : ℂ) ^ (z / 2) * Gammaℝ z ^ e * Gammaℝ (z + 1) ^ o)
      (g := fun z ↦ Gammaℂ z ^ c₂) s
      (mul_ne_zero (mul_ne_zero hA (pow_ne_zero _ hR)) (pow_ne_zero _ hR1)) (pow_ne_zero _ hC)
      ((hdA.mul (hdR.pow _)).mul (hdR1.pow _)) (hdC.pow _),
    logDeriv_fun_mul (f := fun z ↦ (Q : ℂ) ^ (z / 2) * Gammaℝ z ^ e)
      (g := fun z ↦ Gammaℝ (z + 1) ^ o) s (mul_ne_zero hA (pow_ne_zero _ hR))
      (pow_ne_zero _ hR1) (hdA.mul (hdR.pow _)) (hdR1.pow _),
    logDeriv_fun_mul (f := fun z ↦ (Q : ℂ) ^ (z / 2)) (g := fun z ↦ Gammaℝ z ^ e) s
      hA (pow_ne_zero _ hR) hdA (hdR.pow _),
    logDeriv_fun_pow hdR, logDeriv_fun_pow hdR1, logDeriv_fun_pow hdC, hpow, hshift, hlog]

/-- **What Hecke's functional equation delivers for a primitive ray class character `ψ`**: an
entire completion `F` of order one with gamma factor `Q^{s/2} Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`,
satisfying `F(1 − s) = W·conj F(s̄)`, for an L-function that is entire and its Dirichlet series on
`Re s > 1`. -/
structure IsRayCompletion (ψ : PrimitiveRayClassCharacter K) (e o c₂ : ℕ) (Q : ℝ)
    (F : ℂ → ℂ) : Prop where
  conductor_pos : 0 < Q
  eqOn_LSeries : EqOn (heckeLFunctionC ψ.character)
    (LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction))
    {s | 1 < s.re}
  analyticAt_L : ∀ s, AnalyticAt ℂ (heckeLFunctionC ψ.character) s
  differentiable : Differentiable ℂ F
  orderLE : OrderLE F 1
  eq_of_re_pos : ∀ s : ℂ, 0 < s.re →
    F s = rayGammaFactor e o c₂ Q s * heckeLFunctionC ψ.character s
  functional_equation : ∃ W : ℂ, W ≠ 0 ∧ ∀ s, F (1 - s) = W * conj (F (conj s))

/-- The finite part `c = −κ̄ + (e + o + 2c₂)(γ + log 2π) − log Q` of `L′/L` at `0`, with
`κ = L′/L(1)`. -/
noncomputable def rayFinitePart (e o c₂ : ℕ) (Q : ℝ) (κ : ℂ) : ℂ :=
  -conj κ + ((((e + o + 2 * c₂ : ℕ) : ℝ) *
    (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) - Real.log Q : ℝ) : ℂ)

theorem continuousOn_rayRieszMain (e o c₂ : ℕ) (κ c : ℂ) (m : ℝ) :
    ContinuousOn (rayRieszMain e o c₂ κ c m) (Ici 1) := by
  have hlog : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  exact ((continuous_const.mul continuous_ofReal).continuousOn.sub
    (continuousOn_rayGammaCorrection e o c₂)).sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlog)))

namespace IsRayCompletion

variable {ψ : PrimitiveRayClassCharacter K} {e o c₂ : ℕ} {Q : ℝ} {F : ℂ → ℂ}

theorem character_ne_one (hψ : ψ ≠ 1) : ψ.character ≠ 1 := fun h ↦
  hψ ((PrimitiveRayClassCharacter.character_eq_one_iff _).mp h)

theorem heckeLFunctionC_ne_zero (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) {s : ℂ}
    (hs : 1 ≤ s.re) : heckeLFunctionC ψ.character s ≠ 0 :=
  heckeLFunctionC_ne_zero_of_one_le_re_of_entire (character_ne_one hψ) h.eqOn_LSeries
    h.analyticAt_L hs

theorem ne_zero_of_one_le_re (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) {s : ℂ}
    (hs : 1 ≤ s.re) : F s ≠ 0 := by
  have hs0 : 0 < s.re := by linarith
  rw [h.eq_of_re_pos s hs0]
  exact mul_ne_zero (rayGammaFactor_ne_zero_of_re_pos e o c₂ h.conductor_pos hs0)
    (h.heckeLFunctionC_ne_zero hψ hs)

theorem ne_zero_of_re_nonpos (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) {s : ℂ}
    (hs : s.re ≤ 0) : F s ≠ 0 := by
  obtain ⟨W, hW, hfe⟩ := h.functional_equation
  have h1 := hfe (1 - s)
  rw [sub_sub_cancel] at h1
  rw [h1]
  refine mul_ne_zero hW ((map_ne_zero _).mpr (h.ne_zero_of_one_le_re hψ ?_))
  simp only [conj_re, sub_re, one_re]
  linarith

/-- **The zeros of `F` lie in the open critical strip.** -/
theorem re_mem_Ioo_of_eq_zero (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) {ρ : ℂ}
    (hρ : F ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra h'
    exact h.ne_zero_of_re_nonpos hψ (not_lt.mp h') hρ
  · by_contra h'
    exact h.ne_zero_of_one_le_re hψ (not_lt.mp h') hρ

/-- **Zero symmetry**: the multiplicities of the zeros of `F` are invariant under `ρ ↦ 1 − ρ̄`. -/
theorem analyticOrderNatAt_one_sub_conj (h : IsRayCompletion ψ e o c₂ Q F) (ρ : ℂ) :
    analyticOrderNatAt F (1 - conj ρ) = analyticOrderNatAt F ρ := by
  obtain ⟨W, hW, hfe⟩ := h.functional_equation
  have hfun : F ∘ (fun z ↦ 1 - z) = W • (conj ∘ F ∘ conj) := by
    funext z
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    exact hfe z
  have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero (f := F) (g := fun z : ℂ ↦ 1 - z)
    (x := conj ρ) (by fun_prop) (by simp)
  rw [hfun, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hW,
    meromorphicOrderAt_conj_conj, conj_conj] at hcomp
  have hm : meromorphicOrderAt F (1 - conj ρ) = meromorphicOrderAt F ρ := hcomp.symm
  rw [(h.differentiable.analyticAt _).meromorphicOrderAt_eq,
    (h.differentiable.analyticAt _).meromorphicOrderAt_eq] at hm
  exact congrArg ENat.toNat (ENat.map_natCast_injective hm)

/-- **The functional equation of `F′/F` across the critical line**. -/
theorem logDeriv_one_sub_conj (h : IsRayCompletion ψ e o c₂ Q F) (z : ℂ) :
    logDeriv F (1 - conj z) = -conj (logDeriv F z) := by
  obtain ⟨W, hW, hfe⟩ := h.functional_equation
  exact logDeriv_sub_conj_nhds_of_ne_zero (Filter.Eventually.of_forall fun w ↦ by
    dsimp only
    rw [hfe (conj w), conj_conj]) hW

/-- `F′/F` on `Re s > 0` away from the zeros of `L(s, ψ)`. -/
theorem logDeriv_eq (h : IsRayCompletion ψ e o c₂ Q F) {s : ℂ} (hs : 0 < s.re)
    (hL : heckeLFunctionC ψ.character s ≠ 0) :
    logDeriv F s = (Real.log Q : ℂ) / 2 + e * logDeriv Gammaℝ s +
      o * logDeriv Gammaℝ (s + 1) + c₂ * logDeriv Gammaℂ s +
        logDeriv (heckeLFunctionC ψ.character) s := by
  have hev : F =ᶠ[𝓝 s] fun z ↦ rayGammaFactor e o c₂ Q z * heckeLFunctionC ψ.character z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact h.eq_of_re_pos z hz
  rw [(logDeriv_congr_nhds hev).eq_of_nhds]
  exact logDeriv_rayGammaFactor_mul e o c₂ h.conductor_pos hs
    (h.analyticAt_L s).differentiableAt hL

/-- `F′/F(1) = (log Q)/2 + e Γ_ℝ′/Γ_ℝ(1) + o Γ_ℝ′/Γ_ℝ(2) + c₂ Γ_ℂ′/Γ_ℂ(1) + L′/L(1)`. -/
theorem logDeriv_one (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) :
    logDeriv F 1 = (Real.log Q : ℂ) / 2 + e * logDeriv Gammaℝ 1 + o * logDeriv Gammaℝ 2 +
      c₂ * logDeriv Gammaℂ 1 + logDeriv (heckeLFunctionC ψ.character) 1 := by
  rw [h.logDeriv_eq (by norm_num) (h.heckeLFunctionC_ne_zero hψ (by norm_num)),
    one_add_one_eq_two]

/-- **`F′/F` at `0`**: `(log Q)/2 + e Γ_ℝ′/Γ_ℝ(2) + o Γ_ℝ′/Γ_ℝ(1) + c₂ Γ_ℂ′/Γ_ℂ(1) + c` with
`c = rayFinitePart e o c₂ Q (L′/L(1))`. -/
theorem logDeriv_zero (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) :
    logDeriv F 0 = (Real.log Q : ℂ) / 2 + e * logDeriv Gammaℝ 2 + o * logDeriv Gammaℝ 1 +
      c₂ * logDeriv Gammaℂ 1 +
        rayFinitePart e o c₂ Q (logDeriv (heckeLFunctionC ψ.character) 1) := by
  set c : ℂ := logDeriv F 0 - ((Real.log Q : ℂ) / 2 + e * logDeriv Gammaℝ 2 +
    o * logDeriv Gammaℝ 1 + c₂ * logDeriv Gammaℂ 1) with hc_def
  have h01 : logDeriv F 0 = -conj (logDeriv F 1) := by
    simpa using h.logDeriv_one_sub_conj 1
  have hc := rayFinitePart_eq_of_logDeriv_zero_eq_neg_conj e o c₂ (Real.log Q)
    (logDeriv (heckeLFunctionC ψ.character) 1) c (logDeriv F 0) (logDeriv F 1) h01
    (h.logDeriv_one hψ) (by rw [hc_def]; ring)
  rw [rayFinitePart, ← hc, hc_def]
  ring

/-- TauCeti's first Riesz explicit formula for `ψ`, solved for the zero series of `F`. -/
theorem rieszZeroSeries_eq (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) {y : ℝ}
    (hy : 1 ≤ y) :
    rieszZeroSeries F y = rieszSum ψ.rieszCoeff y +
      rayRieszMain e o c₂ (logDeriv (heckeLFunctionC ψ.character) 1)
        (rayFinitePart e o c₂ Q (logDeriv (heckeLFunctionC ψ.character) 1))
        ((e + c₂ : ℕ) : ℝ) y := by
  have hR := rieszRemainder_eq_rayRieszZeroSide_of ψ hψ h.eqOn_LSeries h.analyticAt_L e o c₂
    h.differentiable h.orderLE (fun z hz ↦ (h.re_mem_Ioo_of_eq_zero hψ hz).2.le)
    (h.ne_zero_of_re_nonpos hψ (by simp)) (h.ne_zero_of_one_le_re hψ (by simp))
    (fun s hs ↦ h.logDeriv_eq (by linarith) (h.heckeLFunctionC_ne_zero hψ hs.le))
    (h.logDeriv_one hψ) (h.logDeriv_zero hψ) hy
  rw [ψ.rieszRemainder_of_ne_one hψ y] at hR
  rw [rayRieszMain]
  push_cast at hR ⊢
  linear_combination -hR

/-- **Route B′ for `ψ`**: the zero side of `F` is minus the prime side `Σ_{N𝔞 = n} ψ(𝔞)Λ(𝔞)`,
paired with its conjugate, minus the conj-even archimedean term. -/
theorem rieszWeil (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u) :
    zeroSide F u = -primeSide ψ.rieszCoeff (fun n ↦ conj (ψ.rieszCoeff n)) u -
      rieszArchConj (rayRieszMain e o c₂ (logDeriv (heckeLFunctionC ψ.character) 1)
        (rayFinitePart e o c₂ Q (logDeriv (heckeLFunctionC ψ.character) 1))
        ((e + c₂ : ℕ) : ℝ)) u :=
  zeroSide_eq_of_riesz_conj h.orderLE h.differentiable (by norm_num)
    (fun _ hρ ↦ h.re_mem_Ioo_of_eq_zero hψ hρ) h.analyticOrderNatAt_one_sub_conj _
    (continuousOn_rayRieszMain _ _ _ _ _ _) (fun _ hy ↦ h.rieszZeroSeries_eq hψ hy) hu hus

/-- **Weil's explicit formula for a primitive ray class character in PaperLib's shape**: zeros of
the entire completion `F`, no polar term, the archimedean term of the gamma factor
`Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}` with log-conductor `log Q`, and the prime side. -/
theorem explicitFormula (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1) :
    ExplicitFormulaFor F (fun _ ↦ 0) (rayArchSide e o c₂ (Real.log Q)) ψ.rieszCoeff
      (fun n ↦ conj (ψ.rieszCoeff n)) := by
  unfold ExplicitFormulaFor
  intro u hu hus
  rw [h.rieszWeil hψ hu hus,
    rayArchSide_eq_neg_rieszArchConj_rayRieszMain e o c₂ (Real.log Q)
      (logDeriv (heckeLFunctionC ψ.character) 1)
      (rayFinitePart e o c₂ Q (logDeriv (heckeLFunctionC ψ.character) 1)) rfl hu hus]
  ring

/-- **GRH transfer**: under `HeckeGRH` for `ψ`, every zero of `F` lies on `Re s = 1/2`. -/
theorem re_eq_half_of_eq_zero (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1)
    (hGRH : HeckeGRH ψ.character) {ρ : ℂ} (hρ : F ρ = 0) : ρ.re = 1 / 2 := by
  obtain ⟨h0, h1⟩ := h.re_mem_Ioo_of_eq_zero hψ hρ
  have hLan := h.analyticAt_L
  have hL : heckeLFunctionC ψ.character ρ = 0 := by
    rw [h.eq_of_re_pos ρ h0] at hρ
    exact (mul_eq_zero.mp hρ).resolve_left
      (rayGammaFactor_ne_zero_of_re_pos e o c₂ h.conductor_pos h0)
  refine (heckeGRH_def ψ.character).mp hGRH ρ ⟨⟨h0, h1⟩, mem_univ _⟩ ?_
  rw [MeromorphicOn.divisor_apply (meromorphicNFOn_heckeLFunctionC ψ.character).meromorphicOn
    (mem_univ ρ)]
  have ht : Tendsto (heckeLFunctionC ψ.character) (𝓝[≠] ρ) (𝓝 0) := by
    rw [← hL]
    exact (hLan ρ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (meromorphic_heckeLFunctionC _ ρ)).mp ht
  have h2 : meromorphicOrderAt (heckeLFunctionC ψ.character) 2 ≠ ⊤ := by
    rw [(hLan 2).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (h.heckeLFunctionC_ne_zero hψ (by norm_num))]
    exact WithTop.zero_ne_top
  have htop := (meromorphic_heckeLFunctionC ψ.character).meromorphicOn
    |>.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2)
      (mem_univ ρ) h2
  generalize meromorphicOrderAt (heckeLFunctionC ψ.character) ρ = m at hpos htop ⊢
  induction m using WithTop.recTopCoe with
  | top => exact absurd rfl htop
  | coe m =>
    rw [WithTop.untop₀_coe]
    exact_mod_cast hpos

/-- **Weil positivity for a primitive ray class character in PaperLib's shape, under GRH for `ψ`**
(a hypothesis). -/
theorem weil_positivity (h : IsRayCompletion ψ e o c₂ Q F) (hψ : ψ ≠ 1)
    (hGRH : HeckeGRH ψ.character) {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hus : HasCompactSupport u) :
    0 ≤ rayArchSide e o c₂ (Real.log Q) (weilConv u (weilAdjoint u)) -
      primeSide ψ.rieszCoeff (fun n ↦ conj (ψ.rieszCoeff n)) (weilConv u (weilAdjoint u)) := by
  have hE := h.explicitFormula hψ _ (contDiff_weilConv_weilAdjoint hu hus)
    (hasCompactSupport_weilConv_weilAdjoint hus)
  simp only [zero_add] at hE
  rw [← hE]
  exact zeroSide_weilConv_nonneg (fun _ hρ ↦ h.re_eq_half_of_eq_zero hψ hGRH hρ)
    hu.continuous hus

end IsRayCompletion

/-! ### The class group case -/

/-- **Witness**: Hecke's completion of an ideal class character `χ ≠ 1` (account §7.9) is a ray
completion with `e = r₁`, `o = 0`, `c₂ = r₂`, `Q = |d_K|`. -/
theorem isRayCompletion_heckeClassXi {χ : RayClassCharacter (Modulus.one K)} (hχ : χ ≠ 1) :
    IsRayCompletion (heckeClassPrimitive χ) (nrRealPlaces K) 0 (nrComplexPlaces K)
      |(discr K : ℝ)| (heckeClassXi χ) := by
  obtain ⟨hEq, hA⟩ := eqOn_LSeries_and_analyticAt_of_conductor_eq_one (heckeClassPrimitive χ)
    (heckeClassPrimitive_ne_one hχ) rfl
  refine ⟨abs_pos.mpr (by exact_mod_cast discr_ne_zero K), hEq, hA,
    differentiable_heckeClassXi hχ, heckeClassXi_orderLE_one hχ, fun s hs ↦ ?_,
    ⟨heckeClassRootNumber χ, heckeClassRootNumber_ne_zero χ, fun s ↦ ?_⟩⟩
  · rw [heckeClassXi_eq_of_re_pos hs, rayGammaFactor, pow_zero, mul_one]
    congr 4
    rw [← Int.cast_abs, ofReal_intCast]
  · rw [heckeClassXi_one_sub hχ, ← heckeClassXi_inv_conj, conj_conj]

/-- The abstract formula recovers account §7.9's explicit formula for an ideal class character. -/
theorem heckeClassExplicitFormula_of_isRayCompletion {χ : RayClassCharacter (Modulus.one K)}
    (hχ : χ ≠ 1) : HeckeClassExplicitFormula χ := by
  have h := (isRayCompletion_heckeClassXi hχ).explicitFormula (heckeClassPrimitive_ne_one hχ)
  have harch : rayArchSide (nrRealPlaces K) 0 (nrComplexPlaces K) (Real.log |(discr K : ℝ)|) =
      dedekindArchSide K := funext (rayArchSide_dedekind K)
  rw [harch] at h
  exact h

end TauTrack.S75
