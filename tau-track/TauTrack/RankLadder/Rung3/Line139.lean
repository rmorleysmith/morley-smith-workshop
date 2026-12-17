/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.Instance37b

/-!
# The fibres of the eta unit `t = (η(τ)/η(37τ))²` lie on lines of 37b1

Let `t(τ) = (η(τ)/η(37τ))²`, a function of degree 3 on `X₀(37)`, and let `(x_b, y_b)` be the
coordinates of the modular parametrisation `X₀(37) → 37b1 : y² + y = x³ + x² − 23x − 50`. Over the
function field `ℚ(X₀(37)) = ℚ(t, x_b)`, the three functions satisfy

  `(t + 1) · y_b = −(t² + 3t + 22) + (5 − 2t) · x_b`.

So for every `λ` the image of the fibre `t⁻¹(λ)` lies on the line `y = m(λ) x + c(λ)`, with
`m(λ) = (5 − 2λ)/(λ + 1)` and `c(λ) = −(λ² + 3λ + 22)/(λ + 1)`.

In the weighted coordinates of `HeegnerDenom.Instance37b`, `x_b = A/d²` and `y_b = C/d³` with
`d = t + 1`, the identity reads `C = (5 − 2t) A − (t² + 3t + 22) d²` (`C37b_eq_line`). Writing
`x_b = G/F` and `2y_b + 1 = 2h/(F² φ_b)` (`X0ThirtySevenBCurve`) and `t = η₁/η₀`, it is the
weight-22 identity

  `2 h (η₁ + η₀) = F φ_b ((10η₀ − 4η₁) G − (2η₂ + 5η₁ + 43η₀) F)`

in `M₂₂(Γ₀(37))` (`sturm22_line`), checked on the coefficients `q⁰, …, q⁶⁹` (Sturm's bound for
index 38 is `⌊22 · 38/12⌋ = 69`) by a Kronecker certificate in base `2¹²⁰`.

* `sturm22_line`, `apply_line`: the weight-22 identity.
* `C37b_eq_line`: **`C = (5 − 2t) A − (t² + 3t + 22) d²` on all of `ℍ`**, first where
  `F φ_b ≠ 0` and then everywhere by continuity and the density of that set (`mem_closure_U37`).

Classical source for Sturm's bound: J. Sturm, *On the congruence of modular forms*, Number Theory
(New York, 1984–1985), Lecture Notes in Math. 1240 (1987), 275–280.
-/

open UpperHalfPlane hiding I
open Complex Set Filter Topology ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup
open PowerSeries
open scoped MatrixGroups Manifold

noncomputable section

namespace TauTrack.RankLadder.Rung3.Line139

open TauTrack.HeegnerDenom TauTrack.S52 TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThirtySevenB TauTrack.Heegner.Level37
  TauTrack.Bridge37b

/-! ## The weight-22 identity -/

/-- `2 h (η₁ + η₀)`, of weight 22. -/
def lineLF : ModularForm Γ₃₇ 22 :=
  (2 : ℂ) • ModularForm.mcast (by norm_num) (hbF.mul (eta1F + eta0F))

/-- `F φ_b ((10η₀ − 4η₁) G − (2η₂ + 5η₁ + 43η₀) F)`, of weight 22. -/
def lineRF : ModularForm Γ₃₇ 22 :=
  ModularForm.mcast (by norm_num) ((FbF.mul phibF).mul
    (ModularForm.mcast (b := 16) (by norm_num) (((10 : ℂ) • eta0F - (4 : ℂ) • eta1F).mul GbF) -
      ModularForm.mcast (b := 16) (by norm_num)
        (((2 : ℂ) • eta2F + (5 : ℂ) • eta1F + (43 : ℂ) • eta0F).mul FbF)))

/-- Integral `q`-expansion of `lineLF`. -/
def lineLPS : ℤ⟦X⟧ := C 2 * (hintb * (etaSeries 1 11 + etaSeries 0 12))

/-- Integral `q`-expansion of `lineRF`. -/
def lineRPS : ℤ⟦X⟧ :=
  (Fb * phib2) * ((C 10 * etaSeries 0 12 - C 4 * etaSeries 1 11) * Gb -
    (C 2 * etaSeries 2 10 + C 5 * etaSeries 1 11 + C 43 * etaSeries 0 12) * Fb)

theorem qExpansion_lineLF :
    qExpansion 1 lineLF = PowerSeries.map (Int.castRingHom ℂ) lineLPS := by
  rw [lineLF, qExpansion_smul37, ModularForm.qExpansion_mcast, qExpansion_mul37, qExpansion_add37,
    ← map_hintb, eta1F, eta0F, ← map_etaSeries 1 11 rfl, ← map_etaSeries 0 12 rfl]
  simp only [lineLPS, map_mul, map_add, map_ofNat]

theorem qExpansion_lineRF :
    qExpansion 1 lineRF = PowerSeries.map (Int.castRingHom ℂ) lineRPS := by
  rw [lineRF, ModularForm.qExpansion_mcast, qExpansion_mul37, qExpansion_mul37, qExpansion_sub37,
    ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast, qExpansion_mul37, qExpansion_mul37,
    qExpansion_sub37, qExpansion_add37, qExpansion_add37, qExpansion_smul37, qExpansion_smul37,
    qExpansion_smul37, qExpansion_smul37, qExpansion_smul37,
    ← map_Fb, ← map_Gb, ← map_phib2, eta0F, eta1F, eta2F, ← map_etaSeries 0 12 rfl,
    ← map_etaSeries 1 11 rfl, ← map_etaSeries 2 10 rfl]
  simp only [lineRPS, map_mul, map_add, map_sub, map_ofNat]

private def B120 : ℤ := 2 ^ 120
private def eF69 : ℤ := pairE_N B120 69 cFb
private def eG69 : ℤ := pairE_N B120 69 cGb
private def eH69 : ℤ :=
  mulMod B120 69 eF69 (pairDE_N B120 69 cGb) - mulMod B120 69 eG69 (pairDE_N B120 69 cFb)
private def mH69 : ℤ := pairM_N 69 cFb * pairDM_N 69 cGb + pairM_N 69 cGb * pairDM_N 69 cFb
private def ev0 : ℤ := evEta B120 69 0 12
private def ev1 : ℤ := evEta B120 69 1 11
private def ev2 : ℤ := evEta B120 69 2 10

private def eLine : ℤ :=
  2 * mulMod B120 69 eH69 (ev1 + ev0) -
    mulMod B120 69 (mulMod B120 69 eF69 (ePb_N B120 69))
      (mulMod B120 69 (10 * ev0 - 4 * ev1) eG69 -
        mulMod B120 69 (2 * ev2 + 5 * ev1 + 43 * ev0) eF69)

private def mLine : ℤ :=
  |2| * (mH69 * (nuEta 69 1 11 + nuEta 69 0 12)) +
    (pairM_N 69 cFb * mPb_N 69) *
      ((|10| * nuEta 69 0 12 + |4| * nuEta 69 1 11) * pairM_N 69 cGb +
        ((|2| * nuEta 69 2 10 + |5| * nuEta 69 1 11) + |43| * nuEta 69 0 12) * pairM_N 69 cFb)

set_option maxRecDepth 200000 in
private theorem eLine_mod : eLine % B120 ^ 70 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mLine_lt : mLine < B120 := by decide +kernel

private theorem cert_line : Cert B120 69 (lineLPS - lineRPS) eLine mLine := by
  have hF := cert_pairSum37_N B120 (N := 69) (by norm_num) cFb
  have hG := cert_pairSum37_N B120 (N := 69) (by norm_num) cGb
  have hDF := cert_theta_pairSum37_N B120 (N := 69) (by norm_num) cFb
  have hDG := cert_theta_pairSum37_N B120 (N := 69) (by norm_num) cGb
  have hH : Cert B120 69 hintb eH69 mH69 := (cert_mulMod hF hDG).sub (cert_mulMod hG hDF)
  have he0 := cert_etaSeries B120 (N := 69) (a := 0) (b := 12) (by norm_num) (by norm_num)
  have he1 := cert_etaSeries B120 (N := 69) (a := 1) (b := 11) (by norm_num) (by norm_num)
  have he2 := cert_etaSeries B120 (N := 69) (a := 2) (b := 10) (by norm_num) (by norm_num)
  have hP := cert_phib2_N B120 (N := 69) (by norm_num)
  have hL := (cert_mulMod hH (he1.add he0)).C_mul 2
  have hR := cert_mulMod (cert_mulMod hF hP)
    ((cert_mulMod ((he0.C_mul 10).sub (he1.C_mul 4)) hG).sub
      (cert_mulMod (((he2.C_mul 2).add (he1.C_mul 5)).add (he0.C_mul 43)) hF))
  exact hL.sub hR

/-- **The weight-22 identity** `2 h (η₁ + η₀) = F φ_b ((10η₀ − 4η₁) G − (2η₂ + 5η₁ + 43η₀) F)`
in `M₂₂(Γ₀(37))`. -/
theorem sturm22_line : lineLF = lineRF := by
  have hw : Γ₃₇.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 37
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₃₇] at hi
  have hi69 : i ≤ 69 := by simpa using hi
  rw [hw, qExpansion_lineLF, qExpansion_lineRF, coeff_map, coeff_map]
  have h0 := cert_line.coeff_eq_zero eLine_mod mLine_lt i hi69
  rw [map_sub, sub_eq_zero] at h0
  exact congrArg (Int.castRingHom ℂ) h0

/-- Pointwise form of `sturm22_line`. -/
theorem apply_line (τ : ℍ) :
    2 * (hbF τ * (eta1F τ + eta0F τ)) =
      FbF τ * phibF τ * ((10 * eta0F τ - 4 * eta1F τ) * GbF τ -
        (2 * eta2F τ + 5 * eta1F τ + 43 * eta0F τ) * FbF τ) := by
  have h := congrArg (fun M : ModularForm Γ₃₇ 22 ↦ M τ) sturm22_line
  have hcast : ∀ {a b : ℤ} (hab : a = b) (f : ModularForm Γ₃₇ a),
      (ModularForm.mcast hab f) τ = f τ := fun hab f ↦ by subst hab; rfl
  have hmul : ∀ {a b : ℤ} (f : ModularForm Γ₃₇ a) (g : ModularForm Γ₃₇ b),
      (f.mul g) τ = f τ * g τ := fun _ _ ↦ rfl
  simp only [lineLF, lineRF, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, hcast, hmul,
    smul_eq_mul] at h
  linear_combination h

/-! ## The line on all of `ℍ` -/

theorem eta1F_eq_t37 (τ : ℍ) : eta1F τ = t37 τ * eta0F τ := by
  rw [t37_eq_etaSq, eta1F_apply, eta0F_apply]
  have hb := etaSq_scale_ne_zero τ
  field_simp [hb]

theorem eta2F_eq_t37 (τ : ℍ) : eta2F τ = t37 τ ^ 2 * eta0F τ := by
  rw [t37_eq_etaSq, eta2F_apply, eta0F_apply]
  have hb := etaSq_scale_ne_zero τ
  field_simp [hb]

/-- The line identity where `F φ_b ≠ 0`. -/
theorem C37b_eq_line_of_ne {τ : ℍ} (hF : FbF τ ≠ 0) (hφ : phibF τ ≠ 0) :
    C37b τ = (5 - 2 * t37 τ) * A37b τ - (t37 τ ^ 2 + 3 * t37 τ + 22) * d37b τ ^ 2 := by
  have hE : eta0F τ ≠ 0 := etaForm_ne_zero 0 12 rfl τ
  have hS := apply_line τ
  rw [eta1F_eq_t37, eta2F_eq_t37] at hS
  have hA := FbF_mul_A37b τ
  have hC := FbF_sq_phibF_mul_two_C37b τ
  have hd : d37b τ = t37 τ + 1 := rfl
  have key : FbF τ ^ 2 * phibF τ * eta0F τ * (2 * (C37b τ -
      ((5 - 2 * t37 τ) * A37b τ - (t37 τ ^ 2 + 3 * t37 τ + 22) * d37b τ ^ 2))) = 0 := by
    rw [hd] at hA hC ⊢
    linear_combination eta0F τ * hC + (t37 τ + 1) ^ 2 * hS -
      FbF τ * phibF τ * eta0F τ * (10 - 4 * t37 τ) * hA
  have hne : FbF τ ^ 2 * phibF τ * eta0F τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hF) hφ) hE
  have h2 := (mul_eq_zero.mp key).resolve_left hne
  have h3 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  exact sub_eq_zero.mp h3

private theorem continuousAt_comp_ofComplex' {F : ℍ → ℂ} (hF : MDiff F) (τ : ℍ) :
    ContinuousAt (F ∘ ofComplex) (τ : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_upper (τ : ℂ)
    τ.im_pos).continuousAt

/-- **The line identity on all of `ℍ`**: `C = (5 − 2t) A − (t² + 3t + 22) d²`, i.e.
`(t + 1) y_b = −(t² + 3t + 22) + (5 − 2t) x_b` wherever `t + 1 ≠ 0`. -/
theorem C37b_eq_line (τ : ℍ) :
    C37b τ = (5 - 2 * t37 τ) * A37b τ - (t37 τ ^ 2 + 3 * t37 τ + 22) * d37b τ ^ 2 := by
  let lhs : ℂ → ℂ := fun z ↦ (C37b ∘ ofComplex) z
  let rhs : ℂ → ℂ := fun z ↦
    (5 - 2 * (t37 ∘ ofComplex) z) * (A37b ∘ ofComplex) z -
      ((t37 ∘ ofComplex) z ^ 2 + 3 * (t37 ∘ ofComplex) z + 22) * (d37b ∘ ofComplex) z ^ 2
  have hU : ∀ z ∈ U37, lhs z = rhs z := by
    intro z hz
    obtain ⟨hF, hφ, -⟩ := mem_U37 hz
    exact C37b_eq_line_of_ne hF hφ
  have hA_c := continuousAt_comp_ofComplex' mdiff_A37b τ
  have hC_c := continuousAt_comp_ofComplex' mdiff_C37b τ
  have ht_c := continuousAt_comp_ofComplex' isGamma0Fn_t37.mdiff τ
  have hd_c := continuousAt_comp_ofComplex' isGamma0Fn_d37b.mdiff τ
  have hcont_l : ContinuousAt lhs (τ : ℂ) := hC_c
  have hcont_r : ContinuousAt rhs (τ : ℂ) := by
    dsimp only [rhs]
    fun_prop
  have : (𝓝[U37] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U37 τ)
  have heq := tendsto_nhds_unique
    ((hcont_l.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall hU))
    (hcont_r.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [lhs, rhs, Function.comp_apply, ofComplex_apply] using heq

end TauTrack.RankLadder.Rung3.Line139
