module

public import TauTrack.S75.HeckeClassRiesz
public import TauTrack.S75.ArchRay
import Mathlib.Tactic
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.MellinTransform.PowerLog
import TauCeti.Analysis.MellinTransform.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation.Nonvanishing
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Mellin

/-!
# The first Riesz explicit formula for a ray class character (S75)

Let `ψ ≠ 1` be a primitive ray class character of a number field `K`, with `L = L(s, ψ)` its
Hecke L-function, and let `F` be a completion with gamma factor
`Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`: for `ψ` of conductor `𝔣·∞_S`, `e = r₁ − |S|`, `o = |S|`,
`c₂ = r₂`. For `y ≥ 1` the first Riesz remainder satisfies
`R_ψ(y) = Σ_ρ m_ρ y^ρ / (ρ(1 − ρ)) + e G(2,2)(y) + o G(1,2)(y) + c₂ G(1,1)(y) + c + m(1 + log y)`,
with `m = e + c₂` the order of the zero of `L` at `0` and `c` the finite part of `L′/L` there
(`rieszRemainder_eq_rayRieszZeroSide_of`).

This is `HeckeClassRiesz` (conductor one) with two changes:

* the odd places: `G(1,2)` is the Riesz correction of `Γ_ℝ(s + 1)` itself, whose poles
  `−(1 + 2n)` miss `0`, so they need no shift and add nothing to the origin term;
* the conductor: the facts that `L` is its Dirichlet series on `Re s > 1` and is entire, which
  conductor one got from TauCeti, are the inputs `hEq` and `hA`. Hecke's functional equation for
  `ψ` (stage H4 of `docs/S75-RAMIFIED-HECKE.md`) discharges them.

Classical: Hecke (1918, 1920); the explicit formula in this smoothing goes back to Riemann,
von Mangoldt and Landau.
-/

@[expose] public section

namespace TauTrack.S75

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Set
open TauCeti TauCeti.LFunctions TauCeti.GlobalNumberFields
open scoped Topology

variable {K : Type*} [Field K] [NumberField K]

/-- If `F′/F = A + e Γ_ℝ′/Γ_ℝ(s) + o Γ_ℝ′/Γ_ℝ(s + 1) + c₂ Γ_ℂ′/Γ_ℂ(s) + L′/L` on `Re s > 1`, with
`F` entire and nonzero at `1` and `L` entire and not identically zero, then `L(1) ≠ 0`. -/
theorem ne_zero_one_of_logDeriv_eq_ray {L F : ℂ → ℂ} {A e o c₂ : ℂ}
    (hL : ∀ s, AnalyticAt ℂ L s) (hL2 : L 2 ≠ 0) (hd : Differentiable ℂ F) (hF1 : F 1 ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → logDeriv F s = A + e * logDeriv Gammaℝ s +
      o * logDeriv Gammaℝ (s + 1) + c₂ * logDeriv Gammaℂ s + logDeriv L s) :
    L 1 ≠ 0 := by
  have hmL : Meromorphic L := fun z ↦ (hL z).meromorphicAt
  have hmF : Meromorphic (logDeriv F) := fun z ↦ ((hd.analyticAt z).meromorphicAt).logDeriv
  have hmR : Meromorphic (fun s ↦ A + e * logDeriv Gammaℝ s + o * logDeriv Gammaℝ (s + 1) +
      c₂ * logDeriv Gammaℂ s + logDeriv L s) := fun z ↦ by
    have hR := (meromorphic_Gammaℝ z).logDeriv
    have hO : MeromorphicAt (logDeriv Gammaℝ ∘ fun s ↦ s + 1) z :=
      MeromorphicAt.comp_analyticAt (g := fun s ↦ s + 1) (meromorphic_Gammaℝ (z + 1)).logDeriv
        (by fun_prop)
    simp only [Function.comp_def] at hO
    have hC := (meromorphic_Gammaℂ z).logDeriv
    have hL' := (hmL z).logDeriv
    fun_prop
  have heq := eventuallyEq_of_meromorphic_of_eqOn_halfPlane (σ := 1) hmF hmR
    (fun s hs ↦ hlog s hs) 1
  let h : ℂ → ℂ := fun s ↦ logDeriv F s - A - e * logDeriv Gammaℝ s -
    o * logDeriv Gammaℝ (s + 1) - c₂ * logDeriv Gammaℂ s
  have ha : AnalyticAt ℂ h 1 := by
    have hF' := (hd.analyticAt 1).logDeriv hF1
    have hR := analyticAt_logDeriv_Gammaℝ (Gammaℝ_ne_zero_of_re_pos (by norm_num : (0 : ℝ) <
      (1 : ℂ).re))
    have hO : AnalyticAt ℂ (fun s ↦ logDeriv Gammaℝ (s + 1)) 1 :=
      (analyticAt_logDeriv_Gammaℝ (Gammaℝ_ne_zero_of_re_pos (by norm_num : (0 : ℝ) <
        ((1 : ℂ) + 1).re))).comp_of_eq (by fun_prop) rfl
    have hC := analyticAt_logDeriv_Gammaℂ (Gammaℂ_ne_zero_of_re_pos (by norm_num : (0 : ℝ) <
      (1 : ℂ).re))
    exact (((hF'.sub analyticAt_const).sub (analyticAt_const.mul hR)).sub
      (analyticAt_const.mul hO)).sub (analyticAt_const.mul hC)
  have hLh : logDeriv L =ᶠ[𝓝[≠] 1] h := by
    filter_upwards [heq] with z hz
    simp only [h, hz]
    ring
  have hres : Contour.residue (logDeriv L) 1 = 0 := by
    rw [Contour.residue_congr_nhdsNE hLh]
    exact Contour.residue_eq_zero_of_analyticAt ha
  have hfin : meromorphicOrderAt L 1 ≠ ⊤ := by
    refine (meromorphicOn_univ.mpr hmL).meromorphicOrderAt_ne_top_of_isPreconnected (x := 2)
      isPreconnected_univ (mem_univ _) (mem_univ _) ?_
    rw [(hL 2).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hL2]
    exact WithTop.zero_ne_top
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hn0 : (n : ℂ) = 0 := by
    rw [← Contour.residue_logDeriv_eq_meromorphicOrderAt (hmL 1) hn.symm, hres]
  have hord : meromorphicOrderAt L 1 = 0 := by
    rw [← hn, Int.cast_eq_zero.mp hn0]
    rfl
  exact (hL 1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp hord

/-- The Mellin transform of the zero side, from an abstract completion with gamma factor
`Γ_ℝ(s)^e Γ_ℝ(s + 1)^o Γ_ℂ(s)^{c₂}`: absolutely convergent on `Re s > 1`, with value
`(s L′/L(1) − L′/L(s)) / (s (s − 1))`. -/
theorem integrableOn_and_integral_rayZeroSide_mul_cpow (e o c₂ : ℕ) {L F : ℂ → ℂ}
    (hd : Differentiable ℂ F) (ho : OrderLE F 1) (hσ : ∀ z, F z = 0 → z.re ≤ 1)
    (hF0 : F 0 ≠ 0) (hF1 : F 1 ≠ 0) {A c : ℂ}
    (hlog : ∀ s : ℂ, 1 < s.re → logDeriv F s = A + e * logDeriv Gammaℝ s +
      o * logDeriv Gammaℝ (s + 1) + c₂ * logDeriv Gammaℂ s + logDeriv L s)
    (hlog1 : logDeriv F 1 = A + e * logDeriv Gammaℝ 1 + o * logDeriv Gammaℝ 2 +
      c₂ * logDeriv Gammaℂ 1 + logDeriv L 1)
    (hc : logDeriv F 0 = A + e * logDeriv Gammaℝ 2 + o * logDeriv Gammaℝ 1 +
      c₂ * logDeriv Gammaℂ 1 + c) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ ↦ (rieszZeroSeries F y + rayGammaCorrection e o c₂ y +
      (c + ((e + c₂ : ℕ) : ℂ) * (1 + (Real.log y : ℂ)))) * (y : ℂ) ^ (-s - 1)) (Ioi 1) ∧
    ∫ y in Ioi (1 : ℝ), (rieszZeroSeries F y + rayGammaCorrection e o c₂ y +
      (c + ((e + c₂ : ℕ) : ℂ) * (1 + (Real.log y : ℂ)))) * (y : ℂ) ^ (-s - 1) =
        (s * logDeriv L 1 - logDeriv L s) / (s * (s - 1)) := by
  set m : ℂ := ((e + c₂ : ℕ) : ℂ) with hm
  have h₀ : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  have h₁ : s ≠ 1 := by rintro rfl; simp at hs
  have hZ := ho.integrableOn_rieszZeroSeries_mul_cpow hd (by norm_num) hσ hs
  have hR := integrableOn_rieszGammaCorrection_mul_cpow (s := s) zero_lt_two zero_lt_two
    (by linarith : -2 < s.re)
  have hO := integrableOn_rieszGammaCorrection_mul_cpow (s := s) zero_lt_one zero_lt_two
    (by linarith : -1 < s.re)
  have hC := integrableOn_rieszGammaCorrection_mul_cpow (s := s) zero_lt_one zero_lt_one
    (by linarith : -1 < s.re)
  have hG : IntegrableOn (fun y : ℝ ↦ rayGammaCorrection e o c₂ y * (y : ℂ) ^ (-s - 1))
      (Ioi 1) := by
    simp only [rayGammaCorrection, add_mul, mul_assoc]
    exact ((hR.const_mul _).add (hO.const_mul _)).add (hC.const_mul _)
  have hp : (-s - 1).re < -1 := by simp only [sub_re, neg_re, one_re]; linarith
  have hE := integrableOn_cpow_mul_affine_log_Ioi_one (c + m) m hp
  have hsplit (y : ℝ) : (rieszZeroSeries F y + rayGammaCorrection e o c₂ y +
      (c + m * (1 + (Real.log y : ℂ)))) * (y : ℂ) ^ (-s - 1) =
      rieszZeroSeries F y * (y : ℂ) ^ (-s - 1) +
        rayGammaCorrection e o c₂ y * (y : ℂ) ^ (-s - 1) +
          (y : ℂ) ^ (-s - 1) * (c + m + m * (Real.log y : ℂ)) := by ring
  simp only [hsplit]
  refine ⟨(hZ.add hG).add hE, ?_⟩
  rw [integral_add (f := fun y : ℝ ↦ rieszZeroSeries F y * (y : ℂ) ^ (-s - 1) +
      rayGammaCorrection e o c₂ y * (y : ℂ) ^ (-s - 1)) (hZ.add hG) hE,
    integral_add hZ hG]
  have hZval := ho.mul_integral_rieszZeroSeries_mul_cpow hd hF0 hF1 hσ hs
  rw [hlog s hs, hlog1, hc] at hZval
  have hEval := integral_cpow_mul_affine_log_Ioi_one (c + m) m hp
  rw [show -(-s - 1 + 1) = s by ring] at hEval
  -- The gamma part: `Γ_ℝ(s + 2)` and `Γ_ℂ(s + 1)` moved back to `s`; `Γ_ℝ(s + 1)` stays.
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hR2 := logDeriv_Gammaℝ_add_two (Gammaℝ_ne_zero_of_re_pos hs0)
  have hR3 := logDeriv_Gammaℝ_add_two (s := 1) (Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have hC1 := logDeriv_Gammaℂ_add_one_of_re_pos hs0
  have hC2 := logDeriv_Gammaℂ_add_one_of_re_pos (s := 1) (by norm_num)
  have hGval : s * (s - 1) * ∫ y in Ioi (1 : ℝ),
      rayGammaCorrection e o c₂ y * (y : ℂ) ^ (-s - 1) =
      e * (logDeriv Gammaℝ (s + 2) - (1 - s) * logDeriv Gammaℝ 2 -
        s * logDeriv Gammaℝ (1 + 2)) +
      o * (logDeriv Gammaℝ (s + 1) - (1 - s) * logDeriv Gammaℝ 1 -
        s * logDeriv Gammaℝ (1 + 1)) +
      c₂ * (logDeriv Gammaℂ (s + 1) - (1 - s) * logDeriv Gammaℂ 1 -
        s * logDeriv Gammaℂ (1 + 1)) := by
    simp only [rayGammaCorrection, add_mul, mul_assoc]
    rw [integral_add (f := fun y : ℝ ↦
        (e : ℂ) * (rieszGammaCorrection 2 2 y * (y : ℂ) ^ (-s - 1)) +
          (o : ℂ) * (rieszGammaCorrection 1 2 y * (y : ℂ) ^ (-s - 1)))
        ((hR.const_mul _).add (hO.const_mul _)) (hC.const_mul _),
      integral_add (hR.const_mul _) (hO.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul]
    have hReal := mul_integral_rieszGammaCorrection_eq_logDeriv_Gammaℝ zero_lt_two
      (by linarith : -2 < s.re)
    have hOdd := mul_integral_rieszGammaCorrection_eq_logDeriv_Gammaℝ zero_lt_one
      (by linarith : -1 < s.re)
    have hComplex := mul_integral_rieszGammaCorrection_eq_logDeriv_Gammaℂ zero_lt_one
      (by linarith : -1 < s.re)
    simp only [ofReal_ofNat, ofReal_one] at hReal hOdd hComplex
    linear_combination (e : ℂ) * hReal + (o : ℂ) * hOdd + (c₂ : ℂ) * hComplex
  rw [hR2, hR3, hC1, hC2, one_add_one_eq_two] at hGval
  rw [hEval, eq_div_iff (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))]
  simp only [hm]
  push_cast
  linear_combination (norm := skip) hZval + hGval
  field_simp
  ring

/-- **The first Riesz explicit formula for a ray class character, from an abstract
completion.** Let `ψ ≠ 1`, with `L(s, ψ)` its Dirichlet series on `Re s > 1` and entire. Let
`F` be entire of order at most one, with zeros in `Re s ≤ 1`, `F(0) F(1) ≠ 0`, and
`F′/F = A + e Γ_ℝ′/Γ_ℝ(s) + o Γ_ℝ′/Γ_ℝ(s + 1) + c₂ Γ_ℂ′/Γ_ℂ(s) + L′/L` on `Re s > 1` and at `1`,
where `F′/F(0) = A + e Γ_ℝ′/Γ_ℝ(2) + o Γ_ℝ′/Γ_ℝ(1) + c₂ Γ_ℂ′/Γ_ℂ(1) + c`. Then every `y ≥ 1` has
`R_ψ(y) = Σ_ρ m_ρ y^ρ / (ρ(1 − ρ)) + e G(2,2)(y) + o G(1,2)(y) + c₂ G(1,1)(y) + c
  + (e + c₂)(1 + log y)`. -/
theorem rieszRemainder_eq_rayRieszZeroSide_of (ψ : PrimitiveRayClassCharacter K) (hψ : ψ ≠ 1)
    (hEq : EqOn (heckeLFunctionC ψ.character)
      (LSeries (normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction))
      {s | 1 < s.re})
    (hA : ∀ s, AnalyticAt ℂ (heckeLFunctionC ψ.character) s) (e o c₂ : ℕ)
    {F : ℂ → ℂ} (hd : Differentiable ℂ F) (ho : OrderLE F 1)
    (hσ : ∀ z, F z = 0 → z.re ≤ 1) (hF0 : F 0 ≠ 0) (hF1 : F 1 ≠ 0) {A c : ℂ}
    (hlog : ∀ s : ℂ, 1 < s.re → logDeriv F s = A + e * logDeriv Gammaℝ s +
      o * logDeriv Gammaℝ (s + 1) + c₂ * logDeriv Gammaℂ s +
        logDeriv (heckeLFunctionC ψ.character) s)
    (hlog1 : logDeriv F 1 = A + e * logDeriv Gammaℝ 1 + o * logDeriv Gammaℝ 2 +
      c₂ * logDeriv Gammaℂ 1 + logDeriv (heckeLFunctionC ψ.character) 1)
    (hc : logDeriv F 0 = A + e * logDeriv Gammaℝ 2 + o * logDeriv Gammaℝ 1 +
      c₂ * logDeriv Gammaℂ 1 + c)
    {y : ℝ} (hy : 1 ≤ y) :
    ψ.rieszRemainder y = rieszZeroSeries F y + rayGammaCorrection e o c₂ y +
      (c + ((e + c₂ : ℕ) : ℂ) * (1 + (Real.log y : ℂ))) := by
  have hL2 : heckeLFunctionC ψ.character 2 ≠ 0 :=
    heckeLFunctionC_ne_zero_of_eqOn ψ hEq (by norm_num)
  have h1 := ne_zero_one_of_logDeriv_eq_ray hA hL2 hd hF1 hlog
  have hM {s : ℂ} (hs : 1 < s.re) :=
    integrableOn_and_integral_rayZeroSide_mul_cpow e o c₂ hd ho hσ hF0 hF1 hlog hlog1 hc hs
  have hlogc : ContinuousOn (fun y : ℝ ↦ (Real.log y : ℂ)) (Ici 1) :=
    continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun y hy ↦
      (zero_lt_one.trans_le (mem_Ici.mp hy)).ne')
  have hcont : ContinuousOn (fun y : ℝ ↦ rieszZeroSeries F y + rayGammaCorrection e o c₂ y +
      (c + ((e + c₂ : ℕ) : ℂ) * (1 + (Real.log y : ℂ)))) (Ici 1) :=
    ((ho.continuousOn_rieszZeroSeries hd (by norm_num) hσ).add
      (continuousOn_rayGammaCorrection e o c₂)).add
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hlogc)))
  have htwo : 1 < (2 : ℂ).re := by norm_num
  refine eqOn_Ici_of_mellin_integral_Ioi_eq_on_verticalLine (c := 2) zero_le_one
    ψ.continuous_rieszRemainder.continuousOn hcont ?_ ?_ ?_ hy
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using
      ψ.integrableOn_rieszRemainder_mul_cpow htwo
  · simpa only [ofReal_ofNat, smul_eq_mul, mul_comm] using (hM htwo).1
  · intro s hs
    have hs' : 1 < s.re := hs.symm ▸ (by norm_num : (1 : ℝ) < 2)
    have h₀ : s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hs')
    have h₁ : s ≠ 1 := by rintro rfl; simp at hs'
    simp_rw [smul_eq_mul, mul_comm ((_ : ℂ) ^ (-s - 1))]
    rw [(integrableOn_and_integral_rieszRemainder_mul_cpow_of_eqOn ψ hψ hEq (hA 1) h1 hs').2,
      (hM hs').2,
      rieszRemainderMellin_eq_of_analyticAt_one (meromorphic_heckeLFunctionC _) (hA 1) h1 h₀ h₁
        (hA s) (heckeLFunctionC_ne_zero_of_eqOn ψ hEq hs')]

end TauTrack.S75
