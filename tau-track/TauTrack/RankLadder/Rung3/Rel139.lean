/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.Instance37b

/-!
# `x_b` is quadratic over `ℚ(f_b/f_a)`

Let `f_a`, `f_b` be the newforms of 37a1 and 37b1 (`cusp37a`, `cusp37b`), and `x_b` the
`x`-coordinate of the modular parametrisation `X₀(37) → 37b1`. With `X = (f_b/f_a)²`,

  `(1 − X)² x_b² + 8 (1 − 2X)(1 + X) x_b + (20 + 44X + 64X²) = 0`.

In the weighted coordinates of `HeegnerDenom.Instance37b` (`x_b = A/d²`) the relation is

  `a A² + b A d² + c d⁴ = 0`,  `a = (f_a² − f_b²)²`, `b = 8 (f_a² − 2f_b²)(f_a² + f_b²)`,
  `c = 20 f_a⁴ + 44 f_a² f_b² + 64 f_b⁴`  (`rel_A_d`),

on all of `ℍ`. With `φ = 2f_a`, `φ_b = 2f_b` and `x_b = G/F` (`X0ThirtySevenBCurve`) it is the
weight-16 identity

  `(φ² − φ_b²)² G² + 8 (φ² − 2φ_b²)(φ² + φ_b²) G F + (20φ⁴ + 44φ²φ_b² + 64φ_b⁴) F² = 0`

in `M₁₆(Γ₀(37))` (`sturm16_rel`), checked on the coefficients `q⁰, …, q⁵⁰` (Sturm's bound for
index 38 is `⌊16 · 38/12⌋ = 50`) by a Kronecker certificate in base `2¹²⁰`. It holds first where
`F ≠ 0`, and then everywhere by continuity and the density of that set (`mem_closure_U37`).

* `sturm16_rel`, `apply_rel`: the weight-16 identity.
* `rel_A_d`: **`a A² + b A d² + c d⁴ = 0` on all of `ℍ`**.

Witness: `scripts/numerics/rank_ladder/gen_distinct139.py` (the relation was found as the kernel
of a coefficient matrix and is re-checked there on the `q`-expansions to `q⁶⁰`).

Classical source for Sturm's bound: J. Sturm, *On the congruence of modular forms*, Number Theory
(New York, 1984–1985), Lecture Notes in Math. 1240 (1987), 275–280.
-/

open UpperHalfPlane hiding I
open Complex Set Filter Topology ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup
open PowerSeries
open scoped MatrixGroups Manifold

noncomputable section

namespace TauTrack.RankLadder.Rung3.Rel139

open TauTrack.HeegnerDenom TauTrack.S52 TauTrack.BSDLadder.Kronecker
  TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThirtySevenB TauTrack.Heegner.Level37
  TauTrack.Bridge37b

/-! ## The coefficients of the quadratic -/

/-- `a = (f_a² − f_b²)²`. -/
def aQ (fa fb : ℂ) : ℂ := (fa ^ 2 - fb ^ 2) ^ 2

/-- `b = 8 (f_a² − 2f_b²)(f_a² + f_b²)`. -/
def bQ (fa fb : ℂ) : ℂ := 8 * ((fa ^ 2 - 2 * fb ^ 2) * (fa ^ 2 + fb ^ 2))

/-- `c = 20 f_a⁴ + 44 f_a² f_b² + 64 f_b⁴`. -/
def cQ (fa fb : ℂ) : ℂ := 20 * fa ^ 4 + 44 * (fa ^ 2 * fb ^ 2) + 64 * fb ^ 4

/-! ## The weight-16 identity -/

/-- `φ²`, of weight 4. -/
def p2F : ModularForm Γ₃₇ 4 := ModularForm.mcast (by norm_num) (phiF.mul phiF)

/-- `φ_b²`, of weight 4. -/
def pb2F : ModularForm Γ₃₇ 4 := ModularForm.mcast (by norm_num) (phibF.mul phibF)

/-- `(φ² − φ_b²)²`, of weight 8. -/
def aF : ModularForm Γ₃₇ 8 := ModularForm.mcast (by norm_num) ((p2F - pb2F).mul (p2F - pb2F))

/-- `8 (φ² − 2φ_b²)(φ² + φ_b²)`, of weight 8. -/
def bF : ModularForm Γ₃₇ 8 :=
  (8 : ℂ) • ModularForm.mcast (by norm_num) ((p2F - (2 : ℂ) • pb2F).mul (p2F + pb2F))

/-- `20φ⁴ + 44φ²φ_b² + 64φ_b⁴`, of weight 8. -/
def cF : ModularForm Γ₃₇ 8 :=
  (20 : ℂ) • ModularForm.mcast (by norm_num) (p2F.mul p2F) +
    (44 : ℂ) • ModularForm.mcast (by norm_num) (p2F.mul pb2F) +
    (64 : ℂ) • ModularForm.mcast (by norm_num) (pb2F.mul pb2F)

/-- The left side of the weight-16 identity. -/
def relF : ModularForm Γ₃₇ 16 :=
  ModularForm.mcast (by norm_num) (aF.mul (ModularForm.mcast (b := 8) (by norm_num) (GbF.mul GbF))) +
    ModularForm.mcast (by norm_num) (bF.mul (ModularForm.mcast (b := 8) (by norm_num) (GbF.mul FbF))) +
    ModularForm.mcast (by norm_num) (cF.mul (ModularForm.mcast (b := 8) (by norm_num) (FbF.mul FbF)))

/-- `φ²` as an integral series. -/
def p2PS : ℤ⟦X⟧ := phi2 * phi2

/-- `φ_b²` as an integral series. -/
def pb2PS : ℤ⟦X⟧ := phib2 * phib2

/-- Integral `q`-expansion of `relF`. -/
def relPS : ℤ⟦X⟧ :=
  ((p2PS - pb2PS) * (p2PS - pb2PS)) * (Gb * Gb) +
    (C 8 * ((p2PS - C 2 * pb2PS) * (p2PS + pb2PS))) * (Gb * Fb) +
    (C 20 * (p2PS * p2PS) + C 44 * (p2PS * pb2PS) + C 64 * (pb2PS * pb2PS)) * (Fb * Fb)

theorem qExpansion_p2F : qExpansion 1 p2F = PowerSeries.map (Int.castRingHom ℂ) p2PS := by
  rw [p2F, ModularForm.qExpansion_mcast, qExpansion_mul37, ← map_phi2F, p2PS, map_mul]

theorem qExpansion_pb2F : qExpansion 1 pb2F = PowerSeries.map (Int.castRingHom ℂ) pb2PS := by
  rw [pb2F, ModularForm.qExpansion_mcast, qExpansion_mul37, ← map_phib2, pb2PS, map_mul]

theorem qExpansion_relF :
    qExpansion 1 relF = PowerSeries.map (Int.castRingHom ℂ) relPS := by
  simp only [relF, aF, bF, cF, qExpansion_add37, qExpansion_sub37, qExpansion_smul37,
    ModularForm.qExpansion_mcast, qExpansion_mul37, qExpansion_p2F, qExpansion_pb2F, ← map_Fb,
    ← map_Gb]
  simp only [relPS, map_mul, map_add, map_sub, map_ofNat]

private def B120 : ℤ := 2 ^ 120
private def eA50 : ℤ := ePa_N B120 50
private def eB50 : ℤ := ePb_N B120 50
private def eP2 : ℤ := mulMod B120 50 eA50 eA50
private def ePb2 : ℤ := mulMod B120 50 eB50 eB50
private def eF50 : ℤ := pairE_N B120 50 cFb
private def eG50 : ℤ := pairE_N B120 50 cGb
private def mP2 : ℤ := mPa_N 50 * mPa_N 50
private def mPb2 : ℤ := mPb_N 50 * mPb_N 50

private def eRel : ℤ :=
  mulMod B120 50 (mulMod B120 50 (eP2 - ePb2) (eP2 - ePb2)) (mulMod B120 50 eG50 eG50) +
    mulMod B120 50 (8 * mulMod B120 50 (eP2 - 2 * ePb2) (eP2 + ePb2))
      (mulMod B120 50 eG50 eF50) +
    mulMod B120 50 (20 * mulMod B120 50 eP2 eP2 + 44 * mulMod B120 50 eP2 ePb2 +
      64 * mulMod B120 50 ePb2 ePb2) (mulMod B120 50 eF50 eF50)

private def mRel : ℤ :=
  (mP2 + mPb2) * (mP2 + mPb2) * (pairM_N 50 cGb * pairM_N 50 cGb) +
    |8| * ((mP2 + |2| * mPb2) * (mP2 + mPb2)) * (pairM_N 50 cGb * pairM_N 50 cFb) +
    (|20| * (mP2 * mP2) + |44| * (mP2 * mPb2) + |64| * (mPb2 * mPb2)) *
      (pairM_N 50 cFb * pairM_N 50 cFb)

set_option maxRecDepth 200000 in
private theorem eRel_mod : eRel % B120 ^ 51 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mRel_lt : mRel < B120 := by decide +kernel

private theorem cert_rel : Cert B120 50 relPS eRel mRel := by
  have hF := cert_pairSum37_N B120 (N := 50) (by norm_num) cFb
  have hG := cert_pairSum37_N B120 (N := 50) (by norm_num) cGb
  have hP := cert_phi2_N B120 (N := 50) (by norm_num)
  have hPb := cert_phib2_N B120 (N := 50) (by norm_num)
  have hp2 : Cert B120 50 p2PS eP2 mP2 := cert_mulMod hP hP
  have hpb2 : Cert B120 50 pb2PS ePb2 mPb2 := cert_mulMod hPb hPb
  have hA := cert_mulMod (hp2.sub hpb2) (hp2.sub hpb2)
  have hB := (cert_mulMod (hp2.sub (hpb2.C_mul 2)) (hp2.add hpb2)).C_mul 8
  have hC := (((cert_mulMod hp2 hp2).C_mul 20).add ((cert_mulMod hp2 hpb2).C_mul 44)).add
    ((cert_mulMod hpb2 hpb2).C_mul 64)
  exact ((cert_mulMod hA (cert_mulMod hG hG)).add (cert_mulMod hB (cert_mulMod hG hF))).add
    (cert_mulMod hC (cert_mulMod hF hF))

/-- **The weight-16 identity**
`(φ² − φ_b²)² G² + 8 (φ² − 2φ_b²)(φ² + φ_b²) G F + (20φ⁴ + 44φ²φ_b² + 64φ_b⁴) F² = 0`
in `M₁₆(Γ₀(37))`. -/
theorem sturm16_rel : relF = 0 := by
  have hw : Γ₃₇.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 37
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₃₇] at hi
  have hi50 : i ≤ 50 := by simpa using hi
  rw [hw, qExpansion_relF, FunLike.coe_zero, qExpansion_zero, coeff_map, map_zero]
  have h0 := cert_rel.coeff_eq_zero eRel_mod mRel_lt i hi50
  rw [h0, map_zero]

/-- Pointwise form of `sturm16_rel`. -/
theorem apply_rel (τ : ℍ) :
    (phiF τ ^ 2 - phibF τ ^ 2) ^ 2 * GbF τ ^ 2 +
        8 * ((phiF τ ^ 2 - 2 * phibF τ ^ 2) * (phiF τ ^ 2 + phibF τ ^ 2)) * (GbF τ * FbF τ) +
        (20 * phiF τ ^ 4 + 44 * (phiF τ ^ 2 * phibF τ ^ 2) + 64 * phibF τ ^ 4) * FbF τ ^ 2 = 0 := by
  have h := congrArg (fun M : ModularForm Γ₃₇ 16 ↦ M τ) sturm16_rel
  have hcast : ∀ {a b : ℤ} (hab : a = b) (f : ModularForm Γ₃₇ a),
      (ModularForm.mcast hab f) τ = f τ := fun hab f ↦ by subst hab; rfl
  have hmul : ∀ {a b : ℤ} (f : ModularForm Γ₃₇ a) (g : ModularForm Γ₃₇ b),
      (f.mul g) τ = f τ * g τ := fun _ _ ↦ rfl
  simp only [relF, aF, bF, cF, p2F, pb2F, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
    hcast, hmul, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply] at h
  linear_combination h

/-! ## The relation on all of `ℍ` -/

theorem phiF_eq_two_mul (τ : ℍ) : phiF τ = 2 * cusp37a τ := by
  change (gramC.thetaForm - gramD.thetaForm) τ =
    2 * ((1 / 2 : ℂ) * (gramC.thetaForm τ - gramD.thetaForm τ))
  simp only [sub_apply]
  ring

theorem phibF_eq_two_mul (τ : ℍ) : phibF τ = 2 * cusp37b τ := by
  change (gramA.thetaForm - gramB.thetaForm) τ =
    2 * ((1 / 2 : ℂ) * (gramA.thetaForm τ - gramB.thetaForm τ))
  simp only [sub_apply]
  ring

/-- The relation where `F ≠ 0`. -/
theorem rel_A_d_of_ne {τ : ℍ} (hF : FbF τ ≠ 0) :
    aQ (cusp37a τ) (cusp37b τ) * A37b τ ^ 2 + bQ (cusp37a τ) (cusp37b τ) * A37b τ * d37b τ ^ 2 +
      cQ (cusp37a τ) (cusp37b τ) * d37b τ ^ 4 = 0 := by
  have hS := apply_rel τ
  rw [phiF_eq_two_mul, phibF_eq_two_mul] at hS
  have hA := FbF_mul_A37b τ
  set fa := cusp37a τ
  set fb := cusp37b τ
  set F := FbF τ
  set G := GbF τ
  set A := A37b τ
  set d := d37b τ
  have key : F ^ 2 * (16 * (aQ fa fb * A ^ 2 + bQ fa fb * A * d ^ 2 + cQ fa fb * d ^ 4)) = 0 := by
    rw [aQ, bQ, cQ]
    linear_combination d ^ 4 * hS +
      16 * ((fa ^ 2 - fb ^ 2) ^ 2 * (F * A + G * d ^ 2) +
        8 * ((fa ^ 2 - 2 * fb ^ 2) * (fa ^ 2 + fb ^ 2)) * F * d ^ 2) * hA
  have h2 := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 2 hF)
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private theorem continuousAt_comp_ofComplex' {F : ℍ → ℂ} (hF : MDiff F) (τ : ℍ) :
    ContinuousAt (F ∘ ofComplex) (τ : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_upper (τ : ℂ)
    τ.im_pos).continuousAt

/-- **`a A² + b A d² + c d⁴ = 0` on all of `ℍ`**, i.e. `a x_b² + b x_b + c = 0` where `d ≠ 0`. -/
theorem rel_A_d (τ : ℍ) :
    aQ (cusp37a τ) (cusp37b τ) * A37b τ ^ 2 + bQ (cusp37a τ) (cusp37b τ) * A37b τ * d37b τ ^ 2 +
      cQ (cusp37a τ) (cusp37b τ) * d37b τ ^ 4 = 0 := by
  let fa : ℂ → ℂ := fun z ↦ (⇑cusp37a ∘ ofComplex) z
  let fb : ℂ → ℂ := fun z ↦ (⇑cusp37b ∘ ofComplex) z
  let lhs : ℂ → ℂ := fun z ↦
    aQ (fa z) (fb z) * (A37b ∘ ofComplex) z ^ 2 +
      bQ (fa z) (fb z) * (A37b ∘ ofComplex) z * (d37b ∘ ofComplex) z ^ 2 +
      cQ (fa z) (fb z) * (d37b ∘ ofComplex) z ^ 4
  have hU : ∀ z ∈ U37, lhs z = 0 := by
    intro z hz
    obtain ⟨hF, -, -⟩ := mem_U37 hz
    exact rel_A_d_of_ne hF
  have hA_c := continuousAt_comp_ofComplex' mdiff_A37b τ
  have hd_c := continuousAt_comp_ofComplex' isGamma0Fn_d37b.mdiff τ
  have ha_c : ContinuousAt fa (τ : ℂ) :=
    continuousAt_comp_ofComplex' (ModularFormClass.holo cusp37a) τ
  have hb_c : ContinuousAt fb (τ : ℂ) :=
    continuousAt_comp_ofComplex' (ModularFormClass.holo cusp37b) τ
  have hcont : ContinuousAt lhs (τ : ℂ) := by
    dsimp only [lhs, aQ, bQ, cQ]
    fun_prop
  have : (𝓝[U37] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U37 τ)
  have heq := tendsto_nhds_unique
    ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall hU))
    tendsto_const_nhds
  simpa [lhs, fa, fb, Function.comp_apply, ofComplex_apply] using heq

end TauTrack.RankLadder.Rung3.Rel139
