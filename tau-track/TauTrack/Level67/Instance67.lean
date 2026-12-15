/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.BridgeOfA
import TauTrack.HeegnerDenom.HeckeBezout
import TauTrack.HeegnerDenom.PhiTwo
import TauTrack.Level67.Bridge67
import TauTrack.Level67.Cert67_MA

/-!
# The `DenomBridge` and `HeckeBezout` certificate for `67a1`

Instantiates `denom67 : DenomBridge 67 E67Q` over `bridge67` (`fricke67.T₀ = 0`) using the
quadratic-in-`j` denominator `d₆₇(τ) = (j(τ) + 147197952000)(j(τ) − 16581375)` (vanishing at the
three non-cuspidal poles `P_{-67}` and `P_{-28, ±}` of `φ₆₇` on `X₀(67)`), and certifies
`heckeBezout67 : denom67.HeckeBezout 2` (`a₂(67a1) = 2`) via `HeckeBezout.ofPolyJ`,
`heckeResultant_mul`, `heckeResultant_X_sub_C`, and `PhiTwo.modularPoly_two_eq`:

* `polyD67 = (X − (−147197952000))(X − 16581375)`, `d₆₇(τ) = (j(τ) + 147197952000)(j(τ) − 16581375)`.
* `A₆₇(τ) = (MA_scaledF67 τ / denA67) / (Δ(τ)⁴ · e10_2_67 τ)`, certified by `sturm58_MA67`
  to satisfy `F₆₇ · A₆₇ = G₆₇ · d₆₇²`.
* `denom67 : DenomBridge 67 E67Q`, constructed directly via `DenomBridge.ofA_of_T0_zero`.
* `heckeBezout67 : denom67.HeckeBezout 2`, with `a₂ = 2`, explicit `polyU67` (deg 5),
  `polyV67` (deg 1), and `m67 ≠ 0`.
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open PowerSeries ModularForm TauCeti TauCeti.ModularForm
open scoped MatrixGroups Manifold PeriodPair LaurentSeries

noncomputable section

namespace TauTrack.Level67

open TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker TauTrack.Bridge37b
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom
open TauTrack.HeegnerDenom.DeltaFormN TauTrack.PeriodBridge TauTrack.EichlerFricke
open TauTrack.Manin.LevelN

private theorem fact_prime_67_inst : Fact (Nat.Prime 67) := ⟨prime_67⟩
attribute [local instance] fact_prime_67_inst

/-! ## The denominator `d₆₇(τ) = (j(τ) + 147197952000)(j(τ) − 16581375)` and `A₆₇` -/

/-- The denominator polynomial `D₆₇(X) = (X + 147197952000)(X − 16581375) ∈ ℚ[X]`. -/
def polyD67 : Polynomial ℚ :=
  (Polynomial.X - Polynomial.C (-147197952000)) * (Polynomial.X - Polynomial.C 16581375)

theorem polyD67_ne_zero : polyD67 ≠ 0 :=
  mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)

/-- `d₆₇(τ) = (j(τ) + 147197952000)(j(τ) − 16581375)`. -/
def d67 (τ : ℍ) : ℂ := Polynomial.aeval (j τ) polyD67

theorem d67_eq (τ : ℍ) : d67 τ = (j τ + 147197952000) * (j τ - 16581375) := by
  simp [d67, polyD67]

theorem isGamma0Fn_d67 : IsGamma0Fn 67 ℚ d67 :=
  isGamma0Fn_aeval_j 67 polyD67

/-- Holomorphic weighted `x`-coordinate `A₆₇ = x · d₆₇²` on `ℍ`. -/
def A67 (τ : ℍ) : ℂ :=
  (MA_scaledF67 τ / (denA67 : ℂ)) / (ModularForm.discriminant τ ^ 4 * e10_2_67 τ)

theorem F67MF_mul_A67 (τ : ℍ) : F67MF τ * A67 τ = G67MF τ * d67 τ ^ 2 := by
  have h := apply_MA67 τ
  have hden : (denA67 : ℂ) ≠ 0 := by norm_num [denA67]
  have hΔ : ModularForm.discriminant τ ≠ 0 := deltaFormN_ne_zero 67 τ
  have hη : e10_2_67 τ ≠ 0 := e10_2_67_ne_zero τ
  have hj : j τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ :=
    TauCeti.ModularForm.j_apply τ
  rw [A67, d67_eq, hj]
  field_simp [hden, hΔ, hη]
  linear_combination h

private theorem inv_div_mf67 {k : ℤ} (M N : ModularForm (Γ 67) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 67) (τ : ℍ) : M (γ • τ) / N (γ • τ) = M τ / N τ := by
  rw [apply_smul67 M hγ, apply_smul67 N hγ]
  have hd : denom γ τ ^ k ≠ 0 := zpow_ne_zero k (denom_ne_zero γ τ)
  field_simp [hd]

private def denomMF67 : ModularForm (Γ 67) 54 :=
  ModularForm.mcast (by norm_num) ((mfPowN (deltaFormN 67) 4).mul e10_2_67)

private theorem denomMF67_apply (τ : ℍ) :
    denomMF67 τ = ModularForm.discriminant τ ^ 4 * e10_2_67 τ := by
  change (mfPowN (deltaFormN 67) 4 τ) * e10_2_67 τ = _
  rw [mfPowN_apply, deltaFormN_apply]

private theorem denomMF67_ne_zero (τ : ℍ) : denomMF67 τ ≠ 0 := by
  rw [denomMF67_apply]
  exact mul_ne_zero (pow_ne_zero 4 (deltaFormN_ne_zero 67 τ)) (e10_2_67_ne_zero τ)

private theorem map_denomPS67 :
    PowerSeries.map (Int.castRingHom ℂ) (deltaZ ^ 4 * e10_2_67Z) = qExpansion 1 denomMF67 := by
  rw [denomMF67, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mfPowN, map_mul,
    map_pow, map_deltaZ 67, map_e10_2_67Z]

theorem A67_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 67) (τ : ℍ) : A67 (γ • τ) = A67 τ := by
  have heq : ∀ w : ℍ, A67 w = (MA_scaledF67 w / denomMF67 w) / (denA67 : ℂ) := fun w ↦ by
    rw [A67, denomMF67_apply]; ring
  rw [heq, heq, inv_div_mf67 MA_scaledF67 denomMF67 hγ τ]

theorem mdiff_A67 : MDiff A67 := by
  have h1 : MDiff (⇑MA_scaledF67) := MA_scaledF67.holo'
  have h2 : MDiff (⇑denomMF67) := denomMF67.holo'
  have heq : A67 = fun τ ↦ (MA_scaledF67 τ / (denA67 : ℂ)) / denomMF67 τ := by
    funext τ; rw [A67, denomMF67_apply]
  rw [heq]
  exact (h1.div mdifferentiable_const fun _ ↦ by norm_num [denA67]).div h2 denomMF67_ne_zero

private theorem mer_and_coeff_A67 :
    MeromorphicAt (cuspFunction 1 A67) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 A67 ∈ coeffSeries ℚ := by
  have hMA := mer_and_coeff_rat_of_mf MA_scaledF67 MA_scaledPS67 map_MA_scaled67
  have hD := mer_and_coeff_rat_of_mf denomMF67 (deltaZ ^ 4 * e10_2_67Z) map_denomPS67
  have hden := mer_and_coeff_rat_const (denA67 : ℚ)
  have h : A67 = (⇑MA_scaledF67 / fun _ : ℍ ↦ ((denA67 : ℚ) : ℂ)) / ⇑denomMF67 := by
    funext τ; simp [A67, denomMF67_apply]
  rw [h]
  exact mer_and_coeff_rat_div (mer_and_coeff_rat_div hMA hden) hD

/-! ## `q`-expansion model `C₀` for `C₆₇ = y · d₆₇³` at `i∞` and `denom67` -/

private def C0_67 (τ : ℍ) : ℂ :=
  ((4 * h67MF τ / (F67MF τ ^ 2 * phi67MF τ)) * d67 τ ^ 3 - d67 τ ^ 3) / 2

private theorem mer_and_coeff_C0_67 :
    MeromorphicAt (cuspFunction 1 C0_67) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C0_67 ∈ coeffSeries ℚ := by
  have hH := mer_and_coeff_rat_of_mf h67MF h67 map_h67
  have hF := mer_and_coeff_rat_of_mf F67MF F67 map_F67
  have hPhi := mer_and_coeff_rat_of_mf phi67MF phi67 map_phi67
  have hd : MeromorphicAt (cuspFunction 1 d67) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 d67 ∈ coeffSeries ℚ :=
    ⟨isGamma0Fn_d67.mer, isGamma0Fn_d67.coeff⟩
  have h4 := mer_and_coeff_rat_const (4 : ℚ)
  have h2 := mer_and_coeff_rat_const (2 : ℚ)
  have hF2 := mer_and_coeff_rat_mul hF hF
  have hF2Phi := mer_and_coeff_rat_mul hF2 hPhi
  have h4H := mer_and_coeff_rat_mul h4 hH
  have hY := mer_and_coeff_rat_div h4H hF2Phi
  have hd2 := mer_and_coeff_rat_mul hd hd
  have hd3 := mer_and_coeff_rat_mul hd2 hd
  have hYd3 := mer_and_coeff_rat_mul hY hd3
  have hnum := mer_and_coeff_rat_sub hYd3 hd3
  have hfin := mer_and_coeff_rat_div hnum h2
  have heq : C0_67 =
      ((((fun _ : ℍ ↦ ((4 : ℚ) : ℂ)) * ⇑h67MF) / ((⇑F67MF * ⇑F67MF) * ⇑phi67MF)) *
        ((d67 * d67) * d67) - ((d67 * d67) * d67)) / fun _ : ℍ ↦ ((2 : ℚ) : ℂ) := by
    funext τ; simp [C0_67, pow_succ]
  rwa [heq]

private theorem hA_U_67 (z : ℂ) (hz : z ∈ U67) :
    eichler bridge67.f (ofComplex z) ∉ (periodPair E67Q).lattice ∧
      (℘[periodPair E67Q] (eichler bridge67.f (ofComplex z)) - (E67Q.b₂ : ℂ) / 12) *
        d67 (ofComplex z) ^ 2 = A67 (ofComplex z) := by
  have hlift := lift67_zero z hz
  have hF := (mem_U67 hz).1
  refine ⟨hlift.1, ?_⟩
  have hb2 : (E67Q.b₂ : ℂ) = 4 := by
    simp only [E67Q, curve67a1, WeierstrassCurve.baseChange, WeierstrassCurve.b₂]
    norm_num
  have hp : ℘[periodPair E67Q] (eichler cusp67 (ofComplex z)) =
      G67MF (ofComplex z) / F67MF (ofComplex z) + 1 / 3 := hlift.2.1
  change (℘[periodPair E67Q] (eichler cusp67 (ofComplex z)) - (E67Q.b₂ : ℂ) / 12) *
      d67 (ofComplex z) ^ 2 = A67 (ofComplex z)
  rw [hp, hb2, show G67MF (ofComplex z) / F67MF (ofComplex z) + 1 / 3 - (4 : ℂ) / 12 =
      G67MF (ofComplex z) / F67MF (ofComplex z) by ring]
  have hFA := F67MF_mul_A67 (ofComplex z)
  field_simp [hF]
  linear_combination -hFA

private theorem hC0_ev_67 :
    ∀ᶠ τ : ℍ in atImInfty,
      eichler bridge67.f τ ∉ (periodPair E67Q).lattice ∧
      ℘'[periodPair E67Q] (eichler bridge67.f τ) * d67 τ ^ 3 =
        2 * C0_67 τ + (E67Q.a₁ : ℂ) * A67 τ * d67 τ + (E67Q.a₃ : ℂ) * d67 τ ^ 3 := by
  filter_upwards [eventually_ne_zero_atImInfty F67MF qExpansion_F67MF_ne_zero,
    eventually_ne_zero_atImInfty phi67MF qExpansion_phi67MF_ne_zero,
    eventually_ne_zero_atImInfty h67MF qExpansion_h67MF_ne_zero] with τ hF hPhi hH
  have hU : (τ : ℂ) ∈ U67 := mem_U67_coe.mpr ⟨hF, hPhi, hH⟩
  have hlift := lift67_zero (τ : ℂ) hU
  rw [eU67, Function.comp_apply, ofComplex_apply] at hlift
  have ha1 : (E67Q.a₁ : ℂ) = 0 := by simp [E67Q, curve67a1, WeierstrassCurve.baseChange]
  have ha3 : (E67Q.a₃ : ℂ) = 1 := by simp [E67Q, curve67a1, WeierstrassCurve.baseChange]
  refine ⟨hlift.1, ?_⟩
  change ℘'[periodPair E67Q] (eichler cusp67 τ) * d67 τ ^ 3 = _
  rw [hlift.2.2, qU67, ofComplex_apply, C0_67, ha1, ha3]
  ring

/-- **The `DenomBridge` for `67a1`** built via `DenomBridge.ofA_of_T0_zero`. -/
def denom67 : DenomBridge 67 E67Q :=
  DenomBridge.ofA_of_T0_zero bridge67 fricke67 fricke67_T₀ d67 A67
    isGamma0Fn_d67 mdiff_A67 (fun _ hγ τ ↦ A67_smul hγ τ)
    mer_and_coeff_A67.1 mer_and_coeff_A67.2
    (eventually_aeval_j_ne_zero polyD67_ne_zero)
    (eventually_aeval_j_fricke_ne_zero 67 polyD67_ne_zero)
    U67 mem_closure_U67 hA_U_67 C0_67 mer_and_coeff_C0_67 hC0_ev_67

@[simp] theorem denom67_base : denom67.base = bridge67 := rfl
@[simp] theorem denom67_d : denom67.d = d67 := rfl
@[simp] theorem denom67_A : denom67.A = A67 := rfl

/-! ## The `HeckeBezout 2` certificate for `67a1` (`a₂ = 2`) -/

/-- `U₆₇(X) ∈ ℚ[X]` (degree 5) in `U₆₇ · D₆₇ + V₆₇ · R₂(D₆₇) = m₆₇`. -/
def polyU67 : Polynomial ℚ :=
  Polynomial.C (-5936579534279521) * Polynomial.X ^ 5 +
  Polynomial.C 128629279104281254407704244082698236625 * Polynomial.X ^ 4 +
  Polynomial.C (-35362414613762311003803272236857961445534241492890625) * Polynomial.X ^ 3 +
  Polynomial.C (-586252127369231014269715886587974673336330057887414287109375) * Polynomial.X ^ 2 +
  Polynomial.C (-9726071023759392022025701753300760956530186831030592222113281250000) * Polynomial.X +
  Polynomial.C (-161289791938860797897004046408782355231098118820277115115407007812500000000)

/-- `V₆₇(X) ∈ ℚ[X]` (degree 1) in `U₆₇ · D₆₇ + V₆₇ · R₂(D₆₇) = m₆₇`. -/
def polyV67 : Polynomial ℚ :=
  Polynomial.C 5936579534279521 * Polynomial.X + Polynomial.C 873852349331059427437718625

/-- Constant `m₆₇ ≠ 0` in `U₆₇ · D₆₇ + V₆₇ · R₂(D₆₇) = m₆₇`. -/
def m67 : ℚ :=
  393667163107722624685716682786730533867575267141073260162323613729944019755859375000000000000

private theorem bezout_polyD67 :
    polyU67 * polyD67 + polyV67 * heckeResultant 2 polyD67 = Polynomial.C m67 := by
  rw [polyD67, polyU67, polyV67, m67,
    heckeResultant_mul Nat.prime_two (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
    heckeResultant_X_sub_C Nat.prime_two, heckeResultant_X_sub_C Nat.prime_two,
    modularPolyQ, modularPoly_two_eq, phiTwo]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.coe_mapRingHom, map_neg, map_ofNat]
  ring

/-- Hecke eigenrelation for `cusp67` at every prime `q`. -/
theorem heckeT_cusp67_prime {q : ℕ} [NeZero q] (hq : q.Prime) :
    HeckeRing.GL2.heckeTCuspNat (N := 67) 2 q (res cusp67) =
      ((qExpansion 1 cusp67).coeff q) • res cusp67 := by
  have hres : newform67.toCuspForm = res cusp67 := by
    ext τ
    exact congrFun coe_newform67 τ
  have hT := newform67.heckeTCuspNat_eq_qExpansion_coeff_smul hq
  rw [hres] at hT
  have hcoe : (qExpansion 1 (res cusp67)).coeff q = (qExpansion 1 cusp67).coeff q := rfl
  rw [hcoe] at hT
  exact hT

/-- **The `HeckeBezout 2` certificate for `67a1`**: `a₂ = 2`, `U₆₇ · D₆₇ + V₆₇ · R₂(D₆₇) = m₆₇ ≠ 0`. -/
def heckeBezout67 : denom67.HeckeBezout 2 :=
  DenomBridge.HeckeBezout.ofPolyJ (D := denom67) (ℓ := 2)
    Nat.prime_two (by norm_num) 2
    (fun τ ↦ by
      have hT : HeckeRing.GL2.heckeTCuspNat (N := 67) 2 2 (res bridge67.f) =
          ((2 : ℤ) : ℂ) • res bridge67.f := by
        have h := heckeT_cusp67_prime Nat.prime_two
        have ha2 : (qExpansion 1 cusp67).coeff 2 = ((2 : ℤ) : ℂ) := by
          rw [qExpansion_cusp67_coeff_eq 2 (by norm_num)]
          have : an67.getD 2 0 = 2 := by decide
          rw [this]
        rw [ha2] at h
        exact h
      exact PeriodBridge.sum_param_primitiveReps_of_heckeT bridge67 Nat.prime_two (by norm_num)
        2 hT τ)
    polyD67 (fun _ ↦ rfl) polyU67 polyV67 m67 (by norm_num [m67]) bezout_polyD67

@[simp] theorem heckeBezout67_a2 : heckeBezout67.a_ℓ = 2 := rfl

end TauTrack.Level67
