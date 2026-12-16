/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.HeegnerDenom.BridgeOfA
import TauTrack.HeegnerDenom.HeckeBezout
import TauTrack.HeegnerDenom.PhiTwo
import TauTrack.Level109.Bridge109
import TauTrack.Level109.Cert109_MA

/-!
# The `DenomBridge` and `HeckeBezout` certificate for `109a1`

Instantiates `denom109 : DenomBridge 109 E109Q` over `bridge109` (`fricke109.T₀ = 0`) using the
linear-in-`j` denominator `d₁₀₉(τ) = j(τ) − 287496` (vanishing at the conjugate pole pair
`P_{-16, ±}` of `φ₁₀₉` on `X₀(109)`), and certifies `heckeBezout109 : denom109.HeckeBezout 2`
(`a₂(109a1) = 1`) via `HeckeBezout.ofPolyJ` and `PhiTwo.modularPoly_two_eq`:

* `polyD109 = X − 287496`, `d₁₀₉(τ) = j(τ) − 287496`.
* `A₁₀₉(τ) = (MA_scaledF109 τ / denA109) / (Δ(τ)² · η_{22, 2}(τ))`, certified by `sturm38_MA109`
  to satisfy `F₁₀₉ · A₁₀₉ = G₁₀₉ · d₁₀₉²`.
* `denom109 : DenomBridge 109 E109Q`, constructed directly via `DenomBridge.ofA_of_T0_zero`
  (automatically building `C₁₀₉ = y · d₁₀₉³` by Riemann's removable singularity theorem and
  proving cusp meromorphicity/rationality at `0` via `T₀ = O`).
* `heckeBezout109 : denom109.HeckeBezout 2`, with `a₂ = 1`, `U = X² − 82226030472 X − 23504934848735304`,
  `V = 1`, `m = 6757562018980885750848 ≠ 0`.
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open PowerSeries ModularForm TauCeti TauCeti.ModularForm
open scoped MatrixGroups Manifold PeriodPair LaurentSeries

noncomputable section

namespace TauTrack.Level109

open TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker TauTrack.Bridge37b
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom
open TauTrack.HeegnerDenom.DeltaFormN TauTrack.PeriodBridge TauTrack.EichlerFricke
open TauTrack.Manin.LevelN

private theorem fact_prime_109_inst : Fact (Nat.Prime 109) := ⟨prime_109⟩
attribute [local instance] fact_prime_109_inst

/-! ## The denominator `d₁₀₉(τ) = j(τ) − 287496` and weighted `x`-coordinate `A₁₀₉` -/

/-- The denominator polynomial `D₁₀₉(X) = X − 287496 ∈ ℚ[X]`. -/
def polyD109 : Polynomial ℚ := Polynomial.X - Polynomial.C 287496

theorem polyD109_ne_zero : polyD109 ≠ 0 := Polynomial.X_sub_C_ne_zero 287496

/-- `d₁₀₉(τ) = j(τ) − 287496`. -/
def d109 (τ : ℍ) : ℂ := Polynomial.aeval (j τ) polyD109

theorem d109_eq (τ : ℍ) : d109 τ = j τ - 287496 := by
  simp [d109, polyD109]

theorem isGamma0Fn_d109 : IsGamma0Fn 109 ℚ d109 :=
  isGamma0Fn_aeval_j 109 polyD109

/-- Holomorphic weighted `x`-coordinate `A₁₀₉ = x · d₁₀₉²` on `ℍ`. -/
def A109 (τ : ℍ) : ℂ :=
  (MA_scaledF109 τ / (denA109 : ℂ)) /
    (ModularForm.discriminant τ ^ 2 * eta109 1 (by decide) τ)

theorem F109MF_mul_A109 (τ : ℍ) : F109MF τ * A109 τ = G109MF τ * d109 τ ^ 2 := by
  have h := apply_MA109 τ
  have hden : (denA109 : ℂ) ≠ 0 := by norm_num [denA109]
  have hΔ : ModularForm.discriminant τ ≠ 0 := deltaFormN_ne_zero 109 τ
  have hη : eta109 1 (by decide) τ ≠ 0 := eta109_ne_zero 1 (by decide) τ
  have hj : j τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ :=
    TauCeti.ModularForm.j_apply τ
  rw [A109, d109_eq, hj]
  field_simp [hden, hΔ, hη]
  linear_combination h

private theorem inv_div_mf109 {k : ℤ} (M N : ModularForm (Γ 109) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 109) (τ : ℍ) : M (γ • τ) / N (γ • τ) = M τ / N τ := by
  rw [apply_smul109 M hγ, apply_smul109 N hγ]
  have hd : denom γ τ ^ k ≠ 0 := zpow_ne_zero k (denom_ne_zero γ τ)
  field_simp [hd]

private def denomMF109 : ModularForm (Γ 109) 36 :=
  ModularForm.mcast (by norm_num) ((mfPowN (deltaFormN 109) 2).mul (eta109 1 (by decide)))

private theorem denomMF109_apply (τ : ℍ) :
    denomMF109 τ = ModularForm.discriminant τ ^ 2 * eta109 1 (by decide) τ := by
  change (mfPowN (deltaFormN 109) 2 τ) * eta109 1 (by decide) τ = _
  rw [mfPowN_apply, deltaFormN_apply]

private theorem denomMF109_ne_zero (τ : ℍ) : denomMF109 τ ≠ 0 := by
  rw [denomMF109_apply]
  exact mul_ne_zero (pow_ne_zero 2 (deltaFormN_ne_zero 109 τ)) (eta109_ne_zero 1 (by decide) τ)

private theorem map_denomPS109 :
    PowerSeries.map (Int.castRingHom ℂ) (deltaZ ^ 2 * eta109Z 1) = qExpansion 1 denomMF109 := by
  rw [denomMF109, ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mfPowN, map_mul,
    map_pow, map_deltaZ 109, map_eta109Z 1 (by decide)]

theorem A109_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 109) (τ : ℍ) : A109 (γ • τ) = A109 τ := by
  have heq : ∀ w : ℍ, A109 w = (MA_scaledF109 w / denomMF109 w) / (denA109 : ℂ) := fun w ↦ by
    rw [A109, denomMF109_apply]; ring
  rw [heq, heq, inv_div_mf109 MA_scaledF109 denomMF109 hγ τ]

theorem mdiff_A109 : MDiff A109 := by
  have h1 : MDiff (⇑MA_scaledF109) := MA_scaledF109.holo'
  have h2 : MDiff (⇑denomMF109) := denomMF109.holo'
  have heq : A109 = fun τ ↦ (MA_scaledF109 τ / (denA109 : ℂ)) / denomMF109 τ := by
    funext τ; rw [A109, denomMF109_apply]
  rw [heq]
  exact (h1.div mdifferentiable_const fun _ ↦ by norm_num [denA109]).div h2 denomMF109_ne_zero

private theorem mer_and_coeff_A109 :
    MeromorphicAt (cuspFunction 1 A109) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 A109 ∈ coeffSeries ℚ := by
  have hMA := mer_and_coeff_rat_of_mf MA_scaledF109 MA_scaledPS109 map_MA_scaled109
  have hD := mer_and_coeff_rat_of_mf denomMF109 (deltaZ ^ 2 * eta109Z 1) map_denomPS109
  have hden := mer_and_coeff_rat_const (denA109 : ℚ)
  have h : A109 = (⇑MA_scaledF109 / fun _ : ℍ ↦ ((denA109 : ℚ) : ℂ)) / ⇑denomMF109 := by
    funext τ; simp [A109, denomMF109_apply]
  rw [h]
  exact mer_and_coeff_rat_div (mer_and_coeff_rat_div hMA hden) hD

/-! ## `q`-expansion model `C₀` for `C₁₀₉ = y · d₁₀₉³` at `i∞` and `denom109` -/

private def C0_109 (τ : ℍ) : ℂ :=
  ((2 * h109MF τ / (F109MF τ ^ 2 * phi109MF τ)) * d109 τ ^ 3 - A109 τ * d109 τ) / 2

private theorem mer_and_coeff_C0_109 :
    MeromorphicAt (cuspFunction 1 C0_109) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C0_109 ∈ coeffSeries ℚ := by
  have hH := mer_and_coeff_rat_of_mf h109MF h109 map_h109
  have hF := mer_and_coeff_rat_of_mf F109MF F109 map_F109
  have hPhi := mer_and_coeff_rat_of_mf phi109MF phi109 map_phi109
  have hd : MeromorphicAt (cuspFunction 1 d109) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 d109 ∈ coeffSeries ℚ :=
    ⟨isGamma0Fn_d109.mer, isGamma0Fn_d109.coeff⟩
  have h2 := mer_and_coeff_rat_const (2 : ℚ)
  have hF2 := mer_and_coeff_rat_mul hF hF
  have hF2Phi := mer_and_coeff_rat_mul hF2 hPhi
  have h2H := mer_and_coeff_rat_mul h2 hH
  have hY := mer_and_coeff_rat_div h2H hF2Phi
  have hd2 := mer_and_coeff_rat_mul hd hd
  have hd3 := mer_and_coeff_rat_mul hd2 hd
  have hYd3 := mer_and_coeff_rat_mul hY hd3
  have hAd := mer_and_coeff_rat_mul mer_and_coeff_A109 hd
  have hnum := mer_and_coeff_rat_sub hYd3 hAd
  have hfin := mer_and_coeff_rat_div hnum h2
  have heq : C0_109 =
      ((((fun _ : ℍ ↦ ((2 : ℚ) : ℂ)) * ⇑h109MF) / ((⇑F109MF * ⇑F109MF) * ⇑phi109MF)) *
        ((d109 * d109) * d109) - A109 * d109) / fun _ : ℍ ↦ ((2 : ℚ) : ℂ) := by
    funext τ; simp [C0_109, pow_succ]
  rwa [heq]

private theorem hA_U_109 (z : ℂ) (hz : z ∈ U109) :
    eichler bridge109.f (ofComplex z) ∉ (periodPair E109Q).lattice ∧
      (℘[periodPair E109Q] (eichler bridge109.f (ofComplex z)) - (E109Q.b₂ : ℂ) / 12) *
        d109 (ofComplex z) ^ 2 = A109 (ofComplex z) := by
  have hlift := lift109_zero z hz
  have hF := (mem_U109 hz).1
  refine ⟨hlift.1, ?_⟩
  have hb2 : (E109Q.b₂ : ℂ) = -3 := by
    simp only [E109Q, curve109a1, WeierstrassCurve.baseChange, WeierstrassCurve.b₂]
    norm_num
  have hp : ℘[periodPair E109Q] (eichler cusp109 (ofComplex z)) =
      G109MF (ofComplex z) / F109MF (ofComplex z) - 1 / 4 := hlift.2.1
  change (℘[periodPair E109Q] (eichler cusp109 (ofComplex z)) - (E109Q.b₂ : ℂ) / 12) *
      d109 (ofComplex z) ^ 2 = A109 (ofComplex z)
  rw [hp, hb2, show G109MF (ofComplex z) / F109MF (ofComplex z) - 1 / 4 - (-3 : ℂ) / 12 =
      G109MF (ofComplex z) / F109MF (ofComplex z) by ring]
  have hFA := F109MF_mul_A109 (ofComplex z)
  field_simp [hF]
  linear_combination -hFA

private theorem hC0_ev_109 :
    ∀ᶠ τ : ℍ in atImInfty,
      eichler bridge109.f τ ∉ (periodPair E109Q).lattice ∧
      ℘'[periodPair E109Q] (eichler bridge109.f τ) * d109 τ ^ 3 =
        2 * C0_109 τ + (E109Q.a₁ : ℂ) * A109 τ * d109 τ + (E109Q.a₃ : ℂ) * d109 τ ^ 3 := by
  filter_upwards [eventually_ne_zero_atImInfty F109MF qExpansion_F109MF_ne_zero,
    eventually_ne_zero_atImInfty phi109MF qExpansion_phi109MF_ne_zero,
    eventually_ne_zero_atImInfty h109MF qExpansion_h109MF_ne_zero] with τ hF hPhi hH
  have hU : (τ : ℂ) ∈ U109 := mem_U109_coe.mpr ⟨hF, hPhi, hH⟩
  have hlift := lift109_zero (τ : ℂ) hU
  rw [eU109, Function.comp_apply, ofComplex_apply] at hlift
  have ha1 : (E109Q.a₁ : ℂ) = 1 := by simp [E109Q, curve109a1, WeierstrassCurve.baseChange]
  have ha3 : (E109Q.a₃ : ℂ) = 0 := by simp [E109Q, curve109a1, WeierstrassCurve.baseChange]
  refine ⟨hlift.1, ?_⟩
  change ℘'[periodPair E109Q] (eichler cusp109 τ) * d109 τ ^ 3 = _
  rw [hlift.2.2, qU109, ofComplex_apply, C0_109, ha1, ha3]
  ring

/-- **The `DenomBridge` for `109a1`** built via `DenomBridge.ofA_of_T0_zero`. -/
def denom109 : DenomBridge 109 E109Q :=
  DenomBridge.ofA_of_T0_zero bridge109 fricke109 fricke109_T₀ d109 A109
    isGamma0Fn_d109 mdiff_A109 (fun _ hγ τ ↦ A109_smul hγ τ)
    mer_and_coeff_A109.1 mer_and_coeff_A109.2
    (eventually_aeval_j_ne_zero polyD109_ne_zero)
    (eventually_aeval_j_fricke_ne_zero 109 polyD109_ne_zero)
    U109 mem_closure_U109 hA_U_109 C0_109 mer_and_coeff_C0_109 hC0_ev_109

@[simp] theorem denom109_base : denom109.base = bridge109 := rfl
@[simp] theorem denom109_d : denom109.d = d109 := rfl
@[simp] theorem denom109_A : denom109.A = A109 := rfl

/-! ## The `HeckeBezout 2` certificate for `109a1` (`a₂ = 1`) -/

/-- `U₁₀₉(X) = X² − 82226030472 X − 23504934848735304 ∈ ℚ[X]`. -/
def polyU109 : Polynomial ℚ :=
  Polynomial.X ^ 2 - Polynomial.C 82226030472 * Polynomial.X - Polynomial.C 23504934848735304

private theorem bezout_polyD109 :
    polyU109 * polyD109 + 1 * heckeResultant 2 polyD109 =
      Polynomial.C (6757562018980885750848 : ℚ) := by
  rw [polyD109, polyU109, heckeResultant_X_sub_C Nat.prime_two, modularPolyQ, modularPoly_two_eq,
    phiTwo, one_mul]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.coe_mapRingHom, map_ofNat]
  ring

/-- Hecke eigenrelation for `cusp109` at every prime `q`. -/
theorem heckeT_cusp109_prime {q : ℕ} [NeZero q] (hq : q.Prime) :
    HeckeRing.GL2.heckeTCuspNat (N := 109) 2 q (res cusp109) =
      ((qExpansion 1 cusp109).coeff q) • res cusp109 := by
  have hres : newform109.toCuspForm = res cusp109 := by
    ext τ
    exact congrFun coe_newform109 τ
  have hT := newform109.heckeTCuspNat_eq_qExpansion_coeff_smul hq
  rw [hres] at hT
  have hcoe : (qExpansion 1 (res cusp109)).coeff q = (qExpansion 1 cusp109).coeff q := rfl
  rw [hcoe] at hT
  exact hT

/-- **The `HeckeBezout 2` certificate for `109a1`**: `a₂ = 1`, `U · D₁₀₉ + 1 · R₂(D₁₀₉) = m ≠ 0`. -/
def heckeBezout109 : denom109.HeckeBezout 2 :=
  DenomBridge.HeckeBezout.ofPolyJ (D := denom109) (ℓ := 2)
    Nat.prime_two (by norm_num) 1
    (fun τ ↦ by
      have hT : HeckeRing.GL2.heckeTCuspNat (N := 109) 2 2 (res bridge109.f) =
          ((1 : ℤ) : ℂ) • res bridge109.f := by
        have h := heckeT_cusp109_prime Nat.prime_two
        have ha2 : (qExpansion 1 cusp109).coeff 2 = ((1 : ℤ) : ℂ) := by
          rw [qExpansion_cusp109_coeff_eq 2 (by norm_num)]
          have : an109.getD 2 0 = 1 := by decide
          rw [this]
        rw [ha2] at h
        exact h
      exact PeriodBridge.sum_param_primitiveReps_of_heckeT bridge109 Nat.prime_two (by norm_num)
        1 hT τ)
    polyD109 (fun _ ↦ rfl) polyU109 1 6757562018980885750848 (by norm_num) bezout_polyD109

@[simp] theorem heckeBezout109_a2 : heckeBezout109.a_ℓ = 1 := rfl

end TauTrack.Level109
