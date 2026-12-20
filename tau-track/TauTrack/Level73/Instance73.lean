/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.EtaUnitPoly
public import TauTrack.Level73.Bridge73
public import TauTrack.Level73.Cert73
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong

/-!
# The `DenomBridge` and `FrickeBezout` certificate for `73a1`

Instantiates `denom73 : DenomBridge 73 E73Q` over `bridge73` using the quadratic-in-eta-unit
denominator `d₇₃(τ) = t₇₃(τ)² + 15 t₇₃(τ) + 64`, where `t₇₃ = etaUnit 73 = (η(τ)/η(73τ))²`
(`t₇₃(τ) · t₇₃(w₇₃ τ) = 73`), and certifies `frickeBezout73 : denom73.FrickeBezout fricke73`
directly through `DenomBridge.FrickeBezout.ofEtaUnitPoly`:

* `polyD73 = X² + 15 X + 64`, `reciprocalScaled 73 polyD73 = 64 X² + 1095 X + 5329`,
  coprime via `U(X) = (40/879) X + 7657/21096`, `V(X) = −(5/7032) X − 11/2637`.
* `A73 = (MA_scaledF73 / denA73) / η_{14, 10}`,
  `C73 = ((MC2_scaledF73 / denC73) / η_{10, 14} − A73 · d73) / 2`.
* `lift73_zero`, `weighted_eq_73`, `param_eq_some_73`.
* `denom73 : DenomBridge 73 E73Q` and `frickeBezout73 : denom73.FrickeBezout fricke73`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open PowerSeries ModularForm TauCeti TauCeti.ModularForm
open scoped MatrixGroups Manifold PeriodPair LaurentSeries

noncomputable section

namespace TauTrack.Level73

open TauTrack.BSDLadder.ThetaParam TauTrack.BSDLadder.Kronecker TauTrack.Bridge37b
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom
open TauTrack.PeriodBridge TauTrack.EichlerFricke

/-! ## The eta unit `t₇₃ = (η/η₇₃)²`, polynomial `D(X) = X² + 15X + 64`, and Bézout coprimality -/

/-- `t₇₃(τ) = (η(τ) / η(73τ))²`. -/
abbrev t73 : ℍ → ℂ := etaUnit 73

theorem etaUnitDen_73 : etaUnitDen 73 = 1 :=
  etaUnitDen_eq_one_of_mod_twelve (N := 73) (by norm_num)

theorem t73_eq_sq (τ : ℍ) :
    t73 τ = (ModularForm.eta (τ : ℂ) / ModularForm.eta (73 * (τ : ℂ))) ^ 2 := by
  simpa using etaUnit_eq_sq_of_mod_twelve (N := 73) (by norm_num) (by norm_num) τ

theorem t73_ne_zero (τ : ℍ) : t73 τ ≠ 0 := etaUnit_ne_zero 73 τ

theorem t73_mul_fricke (τ : ℍ) : t73 τ * t73 (fricke 73 τ) = 73 := by
  simpa using etaUnit_mul_fricke_of_mod_twelve (N := 73) (by norm_num) (by norm_num) τ

theorem t73_fricke (τ : ℍ) : t73 (fricke 73 τ) = 73 / t73 τ :=
  eq_div_of_mul_eq (t73_ne_zero τ) ((mul_comm _ _).trans (t73_mul_fricke τ))

theorem isGamma0Fn_t73 : IsGamma0Fn 73 ℚ t73 :=
  isGamma0Fn_etaUnit (N := 73) (by norm_num)

/-- The denominator polynomial `D(X) = X² + 15X + 64 ∈ ℚ[X]` vanishing at the conjugate pole pair
`t(P), t(P') = (−15 ± √−31) / 2`. -/
def polyD73 : Polynomial ℚ :=
  Polynomial.X ^ 2 + Polynomial.C 15 * Polynomial.X + Polynomial.C 64

/-- `d₇₃(τ) = t₇₃(τ)² + 15 t₇₃(τ) + 64`. -/
def d73 (τ : ℍ) : ℂ := Polynomial.aeval (t73 τ) polyD73

theorem d73_eq (τ : ℍ) : d73 τ = t73 τ ^ 2 + 15 * t73 τ + 64 := by
  simp [d73, polyD73]

theorem isGamma0Fn_d73 : IsGamma0Fn 73 ℚ d73 :=
  isGamma0Fn_aeval isGamma0Fn_t73 polyD73

theorem natDegree_polyD73 : polyD73.natDegree = 2 := by
  have h1 : (Polynomial.C (15 : ℚ) * Polynomial.X + Polynomial.C 64).natDegree <
      (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt
      ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp))
      (by simp))
  rw [polyD73, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h1,
    Polynomial.natDegree_X_pow]

theorem coeff_polyD73 (n : ℕ) :
    polyD73.coeff n = if n = 0 then 64 else if n = 1 then 15 else if n = 2 then 1 else 0 := by
  simp only [polyD73, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  rcases n with _ | _ | _ | n <;> simp

/-- `D*(X) = X² D(73 / X) = 64 X² + 1095 X + 5329`. -/
theorem reciprocalScaled_polyD73 :
    reciprocalScaled 73 polyD73 =
      Polynomial.C 64 * Polynomial.X ^ 2 + Polynomial.C 1095 * Polynomial.X + Polynomial.C 5329 := by
  rw [reciprocalScaled, natDegree_polyD73, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [coeff_polyD73, ← Polynomial.C_mul_X_pow_eq_monomial]
  norm_num

/-- Explicit Bézout witness `U · D + V · D* = 1` in `ℚ[X]`. -/
theorem isCoprime_polyD73 : IsCoprime polyD73 (reciprocalScaled 73 polyD73) := by
  refine ⟨Polynomial.C (40 / 879 : ℚ) * Polynomial.X + Polynomial.C (7657 / 21096),
    Polynomial.C (-5 / 7032 : ℚ) * Polynomial.X + Polynomial.C (-11 / 2637), ?_⟩
  rw [reciprocalScaled_polyD73, polyD73]
  ext n
  rcases n with _ | _ | _ | _ | n
  · simp [Polynomial.coeff_mul, Polynomial.coeff_X]; norm_num
  · simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_X,
      Polynomial.coeff_one]; norm_num
  · simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_X,
      Polynomial.coeff_one]; norm_num
  · simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Polynomial.coeff_X,
      Polynomial.coeff_one]; norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one,
      ite_eq_right (show n + 4 ≠ 0 by omega)]
    have hdeg1 : ((Polynomial.C (40 / 879 : ℚ) * Polynomial.X + Polynomial.C (7657 / 21096)) *
        (Polynomial.X ^ 2 + Polynomial.C 15 * Polynomial.X + Polynomial.C 64)).natDegree ≤ 3 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have ha : (Polynomial.C (40 / 879 : ℚ) * Polynomial.X + Polynomial.C (7657 / 21096)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      have hb : (Polynomial.X ^ 2 + Polynomial.C (15 : ℚ) * Polynomial.X + Polynomial.C 64).natDegree ≤ 2 := by
        rw [← polyD73, natDegree_polyD73]
      omega
    have hdeg2 : ((Polynomial.C (-5 / 7032 : ℚ) * Polynomial.X + Polynomial.C (-11 / 2637)) *
        (Polynomial.C 64 * Polynomial.X ^ 2 + Polynomial.C 1095 * Polynomial.X + Polynomial.C 5329)).natDegree ≤ 3 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have ha : (Polynomial.C (-5 / 7032 : ℚ) * Polynomial.X + Polynomial.C (-11 / 2637)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      have hb : (Polynomial.C (64 : ℚ) * Polynomial.X ^ 2 + Polynomial.C 1095 * Polynomial.X +
          Polynomial.C 5329).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
            ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))) (by simp))
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < n + 4),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < n + 4), add_zero]

/-! ## Relation of `D2F73`, `D3F73` with `d73` and `eta73`, and holomorphic coordinates `A73, C73` -/

theorem eta73_eq_t73_pow_mul {r s : ℕ} (hr : 1 ≤ r ∧ r ≤ 11) (hs : 1 ≤ s ∧ s ≤ 11) (hrs : r ≤ s)
    (τ : ℍ) : eta73 r hr τ = t73 τ ^ (s - r) * eta73 s hs τ := by
  rw [eta73_apply, eta73_apply, t73_eq_sq, ← pow_mul, div_pow]
  have hη73 : ModularForm.eta (73 * (τ : ℂ)) ≠ 0 := by
    refine ModularForm.eta_ne_zero ?_
    show (0 : ℝ) < (73 * (τ : ℂ)).im
    rw [show (73 : ℂ) = ((73 : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul]
    exact mul_pos (by norm_num) τ.im_pos
  have ha : 24 - 2 * r = 2 * (s - r) + (24 - 2 * s) := by omega
  have hb : 2 * s = 2 * (s - r) + 2 * r := by omega
  rw [ha, hb, pow_add, pow_add]
  field_simp [pow_ne_zero _ hη73]

theorem D2F73_eq (τ : ℍ) : D2F73 τ = d73 τ ^ 2 * eta73 5 (by decide) τ := by
  have h1 := eta73_eq_t73_pow_mul (r := 1) (s := 5) (by decide) (by decide) (by omega) τ
  have h2 := eta73_eq_t73_pow_mul (r := 2) (s := 5) (by decide) (by decide) (by omega) τ
  have h3 := eta73_eq_t73_pow_mul (r := 3) (s := 5) (by decide) (by decide) (by omega) τ
  have h4 := eta73_eq_t73_pow_mul (r := 4) (s := 5) (by decide) (by decide) (by omega) τ
  change eta73 1 (by decide) τ + 30 * eta73 2 (by decide) τ + 353 * eta73 3 (by decide) τ +
    1920 * eta73 4 (by decide) τ + 4096 * eta73 5 (by decide) τ = _
  rw [h1, h2, h3, h4, d73_eq]
  ring

theorem D3F73_eq (τ : ℍ) : D3F73 τ = d73 τ ^ 3 * eta73 7 (by decide) τ := by
  have h1 := eta73_eq_t73_pow_mul (r := 1) (s := 7) (by decide) (by decide) (by omega) τ
  have h2 := eta73_eq_t73_pow_mul (r := 2) (s := 7) (by decide) (by decide) (by omega) τ
  have h3 := eta73_eq_t73_pow_mul (r := 3) (s := 7) (by decide) (by decide) (by omega) τ
  have h4 := eta73_eq_t73_pow_mul (r := 4) (s := 7) (by decide) (by decide) (by omega) τ
  have h5 := eta73_eq_t73_pow_mul (r := 5) (s := 7) (by decide) (by decide) (by omega) τ
  have h6 := eta73_eq_t73_pow_mul (r := 6) (s := 7) (by decide) (by decide) (by omega) τ
  change eta73 1 (by decide) τ + 45 * eta73 2 (by decide) τ + 867 * eta73 3 (by decide) τ +
    9135 * eta73 4 (by decide) τ + 55488 * eta73 5 (by decide) τ +
    184320 * eta73 6 (by decide) τ + 262144 * eta73 7 (by decide) τ = _
  rw [h1, h2, h3, h4, h5, h6, d73_eq]
  ring

/-- Holomorphic weighted `x`-coordinate `A₇₃ = x · d₇₃²` on `ℍ`. -/
def A73 (τ : ℍ) : ℂ := (MA_scaledF73 τ / (denA73 : ℂ)) / eta73 5 (by decide) τ

/-- Holomorphic weighted `y`-coordinate `C₇₃ = y · d₇₃³` on `ℍ` (since `2y + x = MC2 / η_{10,14}`). -/
def C73 (τ : ℍ) : ℂ :=
  ((MC2_scaledF73 τ / (denC73 : ℂ)) / eta73 7 (by decide) τ - A73 τ * d73 τ) / 2

theorem F73MF_mul_A73 (τ : ℍ) : F73MF τ * A73 τ = G73MF τ * d73 τ ^ 2 := by
  have h := apply_MA73 τ
  rw [D2F73_eq] at h
  have hden : (denA73 : ℂ) ≠ 0 := by norm_num [denA73]
  have heta : eta73 5 (by decide) τ ≠ 0 := eta73_ne_zero 5 (by decide) τ
  rw [A73]
  field_simp [hden, heta]
  linear_combination h

theorem A73_eq_on_U73 {z : ℂ} (hz : z ∈ U73) :
    A73 (ofComplex z) = (pU73 z + 1 / 4) * d73 (ofComplex z) ^ 2 := by
  have hF := (mem_U73 hz).1
  have h := F73MF_mul_A73 (ofComplex z)
  rw [pU73]
  field_simp [hF]
  linear_combination 4 * h

theorem C73_eq_on_U73 {z : ℂ} (hz : z ∈ U73) :
    2 * C73 (ofComplex z) + A73 (ofComplex z) * d73 (ofComplex z) =
      qU73 z * d73 (ofComplex z) ^ 3 := by
  obtain ⟨hF, hφ, -⟩ := mem_U73 hz
  have h := apply_MC273 (ofComplex z)
  rw [D3F73_eq] at h
  have hden : (denC73 : ℂ) ≠ 0 := by norm_num [denC73]
  have heta : eta73 7 (by decide) (ofComplex z) ≠ 0 := eta73_ne_zero 7 (by decide) (ofComplex z)
  rw [C73, qU73]
  field_simp [hF, hφ, hden, heta]
  linear_combination h

private theorem inv_div_mf73 {k : ℤ} (M N : ModularForm (Γ 73) k) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 73) (τ : ℍ) : M (γ • τ) / N (γ • τ) = M τ / N τ := by
  rw [apply_smul73 M hγ, apply_smul73 N hγ]
  have hd : denom γ τ ^ k ≠ 0 := zpow_ne_zero k (denom_ne_zero γ τ)
  field_simp [hd]

theorem A73_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 73) (τ : ℍ) : A73 (γ • τ) = A73 τ := by
  simp only [A73]
  rw [div_div, div_div, mul_comm (denA73 : ℂ), mul_comm (denA73 : ℂ), ← div_div, ← div_div,
    inv_div_mf73 MA_scaledF73 (eta73 5 (by decide)) hγ τ]

theorem C73_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 73) (τ : ℍ) : C73 (γ • τ) = C73 τ := by
  simp only [C73]
  have h1 : (MC2_scaledF73 (γ • τ) / (denC73 : ℂ)) / eta73 7 (by decide) (γ • τ) =
      (MC2_scaledF73 τ / (denC73 : ℂ)) / eta73 7 (by decide) τ := by
    rw [div_div, div_div, mul_comm (denC73 : ℂ), mul_comm (denC73 : ℂ), ← div_div, ← div_div,
      inv_div_mf73 MC2_scaledF73 (eta73 7 (by decide)) hγ τ]
  rw [h1, A73_smul hγ, isGamma0Fn_d73.inv γ hγ τ]

theorem mdiff_A73 : MDiff A73 := by
  have h1 : MDiff (⇑MA_scaledF73) := MA_scaledF73.holo'
  have h2 : MDiff (⇑(eta73 5 (by decide))) := (eta73 5 (by decide)).holo'
  exact (h1.div mdifferentiable_const fun _ ↦ by norm_num [denA73]).div h2 (eta73_ne_zero 5 (by decide))

theorem mdiff_C73 : MDiff C73 := by
  have h1 : MDiff (⇑MC2_scaledF73) := MC2_scaledF73.holo'
  have h2 : MDiff (⇑(eta73 7 (by decide))) := (eta73 7 (by decide)).holo'
  have hmc : MDiff (fun τ ↦ (MC2_scaledF73 τ / (denC73 : ℂ)) / eta73 7 (by decide) τ) :=
    (h1.div mdifferentiable_const fun _ ↦ by norm_num [denC73]).div h2 (eta73_ne_zero 7 (by decide))
  exact (hmc.sub (mdiff_A73.mul isGamma0Fn_d73.mdiff)).div mdifferentiable_const fun _ ↦ two_ne_zero

private theorem mer_and_coeff_A73 :
    MeromorphicAt (cuspFunction 1 A73) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 A73 ∈ coeffSeries ℚ := by
  have hMA := mer_and_coeff_rat_of_mf MA_scaledF73 MA_scaledPS73 map_MA_scaled73
  have hE := mer_and_coeff_rat_of_mf (eta73 5 (by decide)) (eta73Z 5) (map_eta73Z 5 (by decide))
  have hden := mer_and_coeff_rat_const (denA73 : ℚ)
  have h : A73 = (⇑MA_scaledF73 / fun _ : ℍ ↦ ((denA73 : ℚ) : ℂ)) / ⇑(eta73 5 (by decide)) := by
    funext τ; simp [A73]
  rw [h]
  exact mer_and_coeff_rat_div (mer_and_coeff_rat_div hMA hden) hE

private theorem mer_and_coeff_C73 :
    MeromorphicAt (cuspFunction 1 C73) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C73 ∈ coeffSeries ℚ := by
  have hMC := mer_and_coeff_rat_of_mf MC2_scaledF73 MC2_scaledPS73 map_MC2_scaled73
  have hE := mer_and_coeff_rat_of_mf (eta73 7 (by decide)) (eta73Z 7) (map_eta73Z 7 (by decide))
  have hden := mer_and_coeff_rat_const (denC73 : ℚ)
  have hd : MeromorphicAt (cuspFunction 1 d73) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 d73 ∈ coeffSeries ℚ :=
    ⟨isGamma0Fn_d73.mer, isGamma0Fn_d73.coeff⟩
  have h2 := mer_and_coeff_rat_const 2
  have h : C73 = (((⇑MC2_scaledF73 / fun _ : ℍ ↦ ((denC73 : ℚ) : ℂ)) /
      ⇑(eta73 7 (by decide))) - A73 * d73) / fun _ : ℍ ↦ ((2 : ℚ) : ℂ) := by
    funext τ; simp [C73]
  rw [h]
  exact mer_and_coeff_rat_div
    (mer_and_coeff_rat_sub (mer_and_coeff_rat_div (mer_and_coeff_rat_div hMC hden) hE)
      (mer_and_coeff_rat_mul mer_and_coeff_A73 hd)) h2

/-! ## Poles at `i∞`, `lift73_zero`, density of `U73`, and `param_eq_some_73` -/

private theorem orderTop_powerSeries_coe_eq73 {f : PowerSeries ℂ} {d : ℕ}
    (h0 : ∀ k < d, PowerSeries.coeff k f = 0) (hd : PowerSeries.coeff d f ≠ 0) :
    (f : LaurentSeries ℂ).orderTop = ((d : ℤ) : WithTop ℤ) := by
  refine HahnSeries.orderTop_eq_of_le ?_ ?_
  · rw [HahnSeries.mem_support, PowerSeries.coeff_coe]
    simpa using hd
  · intro g hg
    rw [HahnSeries.mem_support, PowerSeries.coeff_coe] at hg
    by_contra hlt
    push Not at hlt
    by_cases h0g : g < 0
    · simp [h0g] at hg
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h0g)
      have hmd : m < d := by exact_mod_cast hlt
      simp [h0 m hmd] at hg

private theorem tendsto_cobounded_of_div_mf73 {k : ℤ} (N M : ModularForm (Γ 73) k) (NZ MZ : ℤ⟦X⟧)
    {a b : ℕ} (hab : a < b)
    (hN : PowerSeries.map (Int.castRingHom ℂ) NZ = qExpansion 1 N)
    (hM : PowerSeries.map (Int.castRingHom ℂ) MZ = qExpansion 1 M)
    (hN0 : ∀ i < a, PowerSeries.coeff i NZ = 0) (hNa : PowerSeries.coeff a NZ ≠ 0)
    (hM0 : ∀ j < b, PowerSeries.coeff j MZ = 0) (hMb : PowerSeries.coeff b MZ ≠ 0) :
    Tendsto (fun τ : ℍ ↦ N τ / M τ) atImInfty (Bornology.cobounded ℂ) := by
  have hanN := ModularFormClass.analyticAt_cuspFunction_zero N one_pos (one_mem_strictPeriods_Gamma0_map 73)
  have hanM := ModularFormClass.analyticAt_cuspFunction_zero M one_pos (one_mem_strictPeriods_Gamma0_map 73)
  have hmer : MeromorphicAt (cuspFunction 1 (fun τ ↦ N τ / M τ)) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div hanN.meromorphicAt hanM.meromorphicAt
  have hord : meromorphicOrderAt (cuspFunction 1 (fun τ ↦ N τ / M τ)) 0 =
      (((a : ℤ) - (b : ℤ) : ℤ) : WithTop ℤ) := by
    rw [← TauCeti.UpperHalfPlane.orderTop_laurentQExpansion hmer,
      show (fun τ ↦ N τ / M τ) = (⇑N) / (⇑M) from rfl,
      TauCeti.UpperHalfPlane.laurentQExpansion_div hanN.meromorphicAt hanM.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hanN,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hanM, ← hN, ← hM]
    set NC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) NZ
    set MC : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) MZ
    have hordN : (NC : LaurentSeries ℂ).orderTop = ((a : ℤ) : WithTop ℤ) :=
      orderTop_powerSeries_coe_eq73 (fun i hi ↦ by simp [NC, PowerSeries.coeff_map, hN0 i hi])
        (by simp [NC, PowerSeries.coeff_map, hNa])
    have hordM : (MC : LaurentSeries ℂ).orderTop = ((b : ℤ) : WithTop ℤ) :=
      orderTop_powerSeries_coe_eq73 (fun j hj ↦ by simp [MC, PowerSeries.coeff_map, hM0 j hj])
        (by simp [MC, PowerSeries.coeff_map, hMb])
    have hMC_ne : (MC : LaurentSeries ℂ) ≠ 0 :=
      HahnSeries.orderTop_ne_top.mp (by rw [hordM]; exact WithTop.coe_ne_top)
    have hord_mul := congrArg HahnSeries.orderTop (div_mul_cancel₀ (NC : LaurentSeries ℂ) hMC_ne)
    rw [HahnSeries.orderTop_mul, hordM, hordN] at hord_mul
    cases hq : ((NC : LaurentSeries ℂ) / (MC : LaurentSeries ℂ)).orderTop with
    | top => rw [hq] at hord_mul; simp at hord_mul
    | coe m =>
      rw [hq] at hord_mul
      have hm : m + (b : ℤ) = (a : ℤ) := WithTop.coe_inj.mp hord_mul
      exact congrArg (WithTop.some : ℤ → WithTop ℤ) (by omega)
  have h1 := tendsto_cobounded_of_meromorphicOrderAt_neg (by
    rw [hord]; exact WithTop.coe_lt_coe.mpr (by omega))
  have hq : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨_root_.UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
       Eventually.of_forall fun τ ↦ Function.Periodic.qParam_ne_zero _⟩
  have hper : Function.Periodic ((fun τ ↦ N τ / M τ) ∘ ofComplex) 1 :=
    periodic_of_Gamma0_inv 73 fun γ hγ τ ↦ inv_div_mf73 N M hγ τ
  exact (h1.comp hq).congr fun τ ↦ UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper

theorem tendsto_G73MF_div_F73MF :
    Tendsto (fun τ : ℍ ↦ G73MF τ / F73MF τ) atImInfty (Bornology.cobounded ℂ) :=
  tendsto_cobounded_of_div_mf73 G73MF F73MF G73 F73 (a := 1) (b := 3) (by norm_num)
    map_G73 map_F73 (fun _ hi ↦ coeff_G73_lt hi) (by rw [coeff_G73_one]; norm_num)
    (fun _ hj ↦ coeff_F73_lt hj) (by rw [coeff_F73_three]; norm_num)

private theorem coeff_eta73Z_lt (r : ℕ) {i : ℕ} (hi : i < 1 + 6 * r) :
    PowerSeries.coeff i (eta73Z r) = 0 :=
  X_pow_dvd_iff.mp (dvd_mul_right _ _) i hi

private theorem coeff_eta73Z_lead (r : ℕ) : PowerSeries.coeff (1 + 6 * r) (eta73Z r) = 1 := by
  rw [eta73Z, etaTwoZ]
  have h := coeff_X_pow_mul
    (pentagonalSeries ℤ ^ (24 - 2 * r) *
      (PowerSeries.expand 73 (by norm_num) (pentagonalSeries ℤ)) ^ (2 * r))
    (1 + 6 * r) 0
  simp only [zero_add] at h
  rw [h, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow]
  have hp0 : constantCoeff (pentagonalSeries ℤ) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have h0 : (0 : ℕ) = pentagonal 0 := by simp [pentagonal_def]
    rw [h0, coeff_pentagonalSeries_pentagonal]; simp
  rw [PowerSeries.constantCoeff_expand, hp0, one_pow, one_pow, one_mul]

theorem tendsto_t73 : Tendsto t73 atImInfty (Bornology.cobounded ℂ) := by
  have heq : t73 = fun τ : ℍ ↦ eta73 1 (by decide) τ / eta73 2 (by decide) τ := by
    funext τ
    have h := eta73_eq_t73_pow_mul (r := 1) (s := 2) (by decide) (by decide) (by omega) τ
    have hne := eta73_ne_zero 2 (by decide) τ
    rw [h]; simp [mul_div_cancel_right₀ _ hne]
  rw [heq]
  exact tendsto_cobounded_of_div_mf73 (eta73 1 (by decide)) (eta73 2 (by decide))
    (eta73Z 1) (eta73Z 2) (a := 7) (b := 13) (by norm_num)
    (map_eta73Z 1 (by decide)) (map_eta73Z 2 (by decide))
    (fun _ hi ↦ coeff_eta73Z_lt 1 hi) (by rw [coeff_eta73Z_lead 1]; norm_num)
    (fun _ hj ↦ coeff_eta73Z_lt 2 hj) (by rw [coeff_eta73Z_lead 2]; norm_num)

theorem tendsto_eichler_cusp73 : Tendsto (eichler cusp73) atImInfty (𝓝 0) :=
  isZeroAtImInfty_eichlerIntegral one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex cusp73 (one_mem_strictPeriods_Gamma0_map 73))
    (ModularFormClass.holo cusp73) (ModularFormClass.bdd_at_infty cusp73) 0

/-- **The integration constant of `exists_lift73` lies in `Λ_{73a1}`.** -/
theorem lift73_zero : ∀ z ∈ U73, eU73 z ∉ (periodPair E73Q).lattice ∧
    ℘[periodPair E73Q] (eU73 z) = pU73 z ∧ ℘'[periodPair E73Q] (eU73 z) = qU73 z := by
  set Λ := periodPair E73Q
  obtain ⟨c, hc⟩ := exists_lift73
  have hcΛ : c ∈ Λ.lattice := by
    by_contra hcn
    have h0 : Tendsto (fun τ : ℍ ↦ eichler cusp73 τ + c) atImInfty (𝓝 c) := by
      simpa using tendsto_eichler_cusp73.add_const c
    have h1 := ((Λ.analyticOnNhd_weierstrassP c hcn).continuousAt.tendsto.comp h0).norm
    have hU_ev : ∀ᶠ τ : ℍ in atImInfty, (τ : ℂ) ∈ U73 := by
      filter_upwards [eventually_ne_zero_atImInfty F73MF qExpansion_F73MF_ne_zero,
        eventually_ne_zero_atImInfty phi73MF qExpansion_phi73MF_ne_zero,
        eventually_ne_zero_atImInfty h73MF qExpansion_h73MF_ne_zero] with τ h1 h2 h3
      exact mem_U73_coe.mpr ⟨h1, h2, h3⟩
    have hev : ∀ᶠ τ : ℍ in atImInfty,
        ‖℘[Λ] (eichler cusp73 τ + c)‖ = ‖G73MF τ / F73MF τ - 1 / 4‖ := by
      filter_upwards [hU_ev] with τ hτ
      have h := (hc (τ : ℂ) hτ).2.1
      simp only [eU73, pU73, Function.comp_apply, ofComplex_apply] at h
      rw [h]
    have h2 : Tendsto (fun τ : ℍ ↦ ‖G73MF τ / F73MF τ - 1 / 4‖) atImInfty (𝓝 ‖℘[Λ] c‖) :=
      h1.congr' hev
    have hp_cob : Tendsto (fun τ : ℍ ↦ ‖G73MF τ / F73MF τ - 1 / 4‖) atImInfty atTop := by
      have hG := tendsto_norm_atTop_iff_cobounded.mpr tendsto_G73MF_div_F73MF
      have hle : ∀ τ : ℍ, ‖G73MF τ / F73MF τ‖ - ‖(1 / 4 : ℂ)‖ ≤ ‖G73MF τ / F73MF τ - 1 / 4‖ := fun τ ↦ by
        have htri := norm_add_le (G73MF τ / F73MF τ - 1 / 4) (1 / 4 : ℂ)
        rw [sub_add_cancel] at htri
        linarith
      exact tendsto_atTop_mono hle (hG.atTop_add tendsto_const_nhds)
    exact not_tendsto_atTop_of_tendsto_nhds h2 hp_cob
  intro z hz
  obtain ⟨h1, h2, h3⟩ := hc z hz
  refine ⟨fun hmem ↦ h1 (add_mem hmem hcΛ), ?_, ?_⟩
  · exact (Λ.weierstrassP_add_coe (eU73 z) ⟨c, hcΛ⟩).symm.trans h2
  · exact (Λ.derivWeierstrassP_add_coe (eU73 z) ⟨c, hcΛ⟩).symm.trans h3

theorem mem_closure_U73 (τ : ℍ) : (τ : ℂ) ∈ closure U73 := by
  by_contra hnot
  rw [mem_closure_iff_nhds] at hnot
  push Not at hnot
  obtain ⟨t, ht, hdisj⟩ := hnot
  have h0_ev : gU73 =ᶠ[𝓝 (τ : ℂ)] 0 := by
    filter_upwards [ht,
      (isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (0 : ℝ))
        Complex.continuous_im).mem_nhds τ.im_pos] with z hzt hzim
    by_contra hgne
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzt, hzim, hgne⟩
  have h0_all : EqOn gU73 0 {z : ℂ | 0 < z.im} :=
    analyticOnNhd_gU73.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected τ.im_pos h0_ev
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U73
  exact hτ₀.2 (h0_all hτ₀.1)

private theorem continuousAt_comp_ofComplex73 {F : ℍ → ℂ} (hF : MDiff F) (τ : ℍ) :
    ContinuousAt (F ∘ ofComplex) (τ : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_im) (τ : ℂ) τ.im_pos).continuousAt

/-- **Weighted Weierstrass equation for `73a1` on all of `ℍ`.** -/
theorem weighted_eq_73 (τ : ℍ) :
    C73 τ ^ 2 + (E73Q.a₁ : ℂ) * A73 τ * C73 τ * d73 τ + (E73Q.a₃ : ℂ) * C73 τ * d73 τ ^ 3 =
      A73 τ ^ 3 + (E73Q.a₂ : ℂ) * A73 τ ^ 2 * d73 τ ^ 2 +
        (E73Q.a₄ : ℂ) * A73 τ * d73 τ ^ 4 + (E73Q.a₆ : ℂ) * d73 τ ^ 6 := by
  have hcoeffs : (E73Q.a₁ : ℂ) = 1 ∧ (E73Q.a₂ : ℂ) = -1 ∧ (E73Q.a₃ : ℂ) = 0 ∧
      (E73Q.a₄ : ℂ) = 4 ∧ (E73Q.a₆ : ℂ) = -3 := by
    simp [E73Q, WeierstrassCurve.baseChange]
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := hcoeffs
  rw [ha1, ha2, ha3, ha4, ha6]
  let lhs : ℂ → ℂ := fun z ↦
    (C73 ∘ ofComplex) z ^ 2 + 1 * (A73 ∘ ofComplex) z * (C73 ∘ ofComplex) z * (d73 ∘ ofComplex) z +
      0 * (C73 ∘ ofComplex) z * (d73 ∘ ofComplex) z ^ 3
  let rhs : ℂ → ℂ := fun z ↦
    (A73 ∘ ofComplex) z ^ 3 + (-1) * (A73 ∘ ofComplex) z ^ 2 * (d73 ∘ ofComplex) z ^ 2 +
      4 * (A73 ∘ ofComplex) z * (d73 ∘ ofComplex) z ^ 4 + (-3) * (d73 ∘ ofComplex) z ^ 6
  have hU : ∀ z ∈ U73, lhs z = rhs z := by
    intro z hz
    have hq := qU73_sq hz
    rw [g₂_E73Q, g₃_E73Q] at hq
    push_cast at hq
    have hA := A73_eq_on_U73 hz
    have hC := C73_eq_on_U73 hz
    simp only [lhs, rhs, Function.comp_apply]
    linear_combination (1 / 4 : ℂ) * (d73 (ofComplex z)) ^ 6 * hq +
      (1 / 4 : ℂ) * (2 * C73 (ofComplex z) + A73 (ofComplex z) * d73 (ofComplex z) +
        qU73 z * d73 (ofComplex z) ^ 3) * hC -
      (A73 (ofComplex z) ^ 2 + A73 (ofComplex z) * ((pU73 z + 1 / 4) * d73 (ofComplex z) ^ 2) +
        ((pU73 z + 1 / 4) * d73 (ofComplex z) ^ 2) ^ 2 -
        (3 / 4 : ℂ) * (A73 (ofComplex z) + (pU73 z + 1 / 4) * d73 (ofComplex z) ^ 2) *
          d73 (ofComplex z) ^ 2 +
        4 * d73 (ofComplex z) ^ 4) * hA
  have hA_c := continuousAt_comp_ofComplex73 mdiff_A73 τ
  have hC_c := continuousAt_comp_ofComplex73 mdiff_C73 τ
  have hd_c := continuousAt_comp_ofComplex73 isGamma0Fn_d73.mdiff τ
  have hcont_l : ContinuousAt lhs (τ : ℂ) := by dsimp only [lhs]; fun_prop
  have hcont_r : ContinuousAt rhs (τ : ℂ) := by dsimp only [rhs]; fun_prop
  have : (𝓝[U73] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U73 τ)
  have heq := tendsto_nhds_unique
    ((hcont_l.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall hU))
    (hcont_r.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [lhs, rhs, Function.comp_apply, ofComplex_apply] using heq

theorem eichler_notMem_of_d73_ne_zero {τ : ℍ} (hd : d73 τ ≠ 0) :
    eichler cusp73 τ ∉ (periodPair E73Q).lattice := by
  set Λ := periodPair E73Q
  intro hmem
  set l : ℂ := eichler cusp73 τ
  let δ : ℂ → ℂ := fun w ↦ eU73 w - l
  have he_cont : ContinuousAt eU73 (τ : ℂ) := (hasDerivAt_eichler cusp73 τ.im_pos).continuousAt
  have hδ_cont : ContinuousAt δ (τ : ℂ) := he_cont.sub continuousAt_const
  have hδ0 : δ (τ : ℂ) = 0 := by simp [δ, eU73, l, ofComplex_apply]
  have hPex : ContinuousAt (fun w ↦ Λ.weierstrassPExcept 0 (δ w)) (τ : ℂ) := by
    have h1 := (Λ.analyticAt_weierstrassPExcept (0 : ℂ)).continuousAt
    nth_rewrite 2 [← hδ0] at h1
    exact h1.comp hδ_cont
  have hA_cont := continuousAt_comp_ofComplex73 mdiff_A73 τ
  have hd_cont := continuousAt_comp_ofComplex73 isGamma0Fn_d73.mdiff τ
  have hd2_ne : (d73 ∘ ofComplex) (τ : ℂ) ^ 2 ≠ 0 := by
    simpa [Function.comp_apply, ofComplex_apply] using pow_ne_zero 2 hd
  have hLHS_tend : Tendsto (fun w ↦ δ w ^ 2 * ((A73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 2 - 1 / 4))
      (𝓝[U73] (τ : ℂ)) (𝓝 0) := by
    have hc : ContinuousAt
        (fun w ↦ δ w ^ 2 * ((A73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 2 - 1 / 4)) (τ : ℂ) :=
      (hδ_cont.pow 2).mul ((hA_cont.div (hd_cont.pow 2) hd2_ne).sub continuousAt_const)
    have hval : δ (τ : ℂ) ^ 2 * ((A73 ∘ ofComplex) (τ : ℂ) / (d73 ∘ ofComplex) (τ : ℂ) ^ 2 - 1 / 4) = 0 := by
      rw [hδ0]; ring
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hRHS_tend : Tendsto (fun w ↦ 1 + δ w ^ 2 * Λ.weierstrassPExcept 0 (δ w))
      (𝓝[U73] (τ : ℂ)) (𝓝 1) := by
    have hc : ContinuousAt (fun w ↦ 1 + δ w ^ 2 * Λ.weierstrassPExcept 0 (δ w)) (τ : ℂ) :=
      continuousAt_const.add ((hδ_cont.pow 2).mul hPex)
    have hval : 1 + δ (τ : ℂ) ^ 2 * Λ.weierstrassPExcept 0 (δ (τ : ℂ)) = 1 := by
      rw [hδ0]; ring
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := U73))
    rwa [hval] at h
  have hd_ne_ev : ∀ᶠ w in 𝓝 (τ : ℂ), d73 (ofComplex w) ≠ 0 :=
    hd_cont.eventually_ne (by simpa [Function.comp_apply, ofComplex_apply] using hd)
  have hagree : ∀ᶠ w in 𝓝[U73] (τ : ℂ),
      δ w ^ 2 * ((A73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 2 - 1 / 4) =
        1 + δ w ^ 2 * Λ.weierstrassPExcept 0 (δ w) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hd_ne_ev] with w hw hdw
    obtain ⟨hnot, hwp, -⟩ := lift73_zero w hw
    have hδw_ne : δ w ≠ 0 := fun h0 ↦ hnot (by have : eU73 w = l := sub_eq_zero.mp h0; rwa [this])
    have hwp_eq : ℘[Λ] (eU73 w) = (δ w ^ 2)⁻¹ + Λ.weierstrassPExcept 0 (δ w) := by
      have h1 : ℘[Λ] (eU73 w) = ℘[Λ] (δ w) := by
        have hadd : δ w + ((⟨l, hmem⟩ : Λ.lattice) : ℂ) = eU73 w := sub_add_cancel (eU73 w) l
        rw [← hadd, Λ.weierstrassP_add_coe (δ w) ⟨l, hmem⟩]
      have h2 := Λ.weierstrassPExcept_add ⟨0, Λ.lattice.zero_mem⟩ (δ w)
      simp only [sub_zero, one_div] at h2
      rw [h1, ← h2]; ring
    have hA := A73_eq_on_U73 hw
    have hp_eq : (A73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 2 - 1 / 4 = ℘[Λ] (eU73 w) := by
      simp only [Function.comp_apply]
      rw [hwp, hA]
      field_simp [hdw]; ring
    rw [hp_eq, hwp_eq]
    field_simp [hδw_ne]
  have : (𝓝[U73] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U73 τ)
  exact zero_ne_one (tendsto_nhds_unique (hLHS_tend.congr' hagree) hRHS_tend)

/-- **Agreement of `(A73 / d73², C73 / d73³)` with `bridge73.param` wherever `d73 τ ≠ 0`.** -/
theorem param_eq_some_73 (τ : ℍ) (hd : d73 τ ≠ 0) :
    ∃ h : (E73Q⁄ℂ).toAffine.Nonsingular (A73 τ / d73 τ ^ 2) (C73 τ / d73 τ ^ 3),
      bridge73.param τ = .some (A73 τ / d73 τ ^ 2) (C73 τ / d73 τ ^ 3) h := by
  set Λ := periodPair E73Q
  have hnot : eichler cusp73 τ ∉ Λ.lattice := eichler_notMem_of_d73_ne_zero hd
  have heq : (E73Q⁄ℂ).toAffine.Equation (A73 τ / d73 τ ^ 2) (C73 τ / d73 τ ^ 3) := by
    rw [Affine.equation_iff]
    have h := weighted_eq_73 τ
    simp only [E73Q, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄,
      map_a₆, eq_ratCast] at h ⊢
    have hd2 : d73 τ ^ 2 ≠ 0 := pow_ne_zero 2 hd
    have hd3 : d73 τ ^ 3 ≠ 0 := pow_ne_zero 3 hd
    field_simp [hd, hd2, hd3]
    linear_combination h
  have hns : (E73Q⁄ℂ).toAffine.Nonsingular (A73 τ / d73 τ ^ 2) (C73 τ / d73 τ ^ 3) :=
    Affine.equation_iff_nonsingular.mp heq
  refine ⟨hns, ?_⟩
  rw [bridge73.param_eq, bridge73_f, expCurve_eq_some_iff E73Q hns]
  have hb₂ : ((E73Q.b₂ : ℚ) : ℂ) = -3 := by
    simp [E73Q, WeierstrassCurve.baseChange, WeierstrassCurve.b₂]; norm_num
  have ha₁ : ((E73Q.a₁ : ℚ) : ℂ) = 1 := by simp [E73Q, WeierstrassCurve.baseChange]
  have ha₃ : ((E73Q.a₃ : ℚ) : ℂ) = 0 := by simp [E73Q, WeierstrassCurve.baseChange]
  have he_cont : ContinuousAt eU73 (τ : ℂ) := (hasDerivAt_eichler cusp73 τ.im_pos).continuousAt
  have hA_cont := continuousAt_comp_ofComplex73 mdiff_A73 τ
  have hC_cont := continuousAt_comp_ofComplex73 mdiff_C73 τ
  have hd_cont := continuousAt_comp_ofComplex73 isGamma0Fn_d73.mdiff τ
  have hd_ne_ev : ∀ᶠ w in 𝓝 (τ : ℂ), d73 (ofComplex w) ≠ 0 :=
    hd_cont.eventually_ne (by simpa [Function.comp_apply, ofComplex_apply] using hd)
  have : (𝓝[U73] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U73 τ)
  have hwp_cont : ContinuousAt (fun w ↦ ℘[Λ] (eU73 w)) (τ : ℂ) :=
    (Λ.analyticOnNhd_weierstrassP _ (by simpa [eU73, ofComplex_apply] using hnot)).continuousAt.comp
      he_cont
  have hwp'_cont : ContinuousAt (fun w ↦ ℘'[Λ] (eU73 w)) (τ : ℂ) :=
    (Λ.differentiableOn_derivWeierstrassP.differentiableAt
      (Λ.isClosed_lattice.isOpen_compl.mem_nhds
        (by simpa [eU73, ofComplex_apply] using hnot))).continuousAt.comp he_cont
  have hP : ℘[Λ] (eichler cusp73 τ) = A73 τ / d73 τ ^ 2 - 1 / 4 := by
    have hcont_r : ContinuousAt
        (fun w ↦ (A73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 2 - 1 / 4) (τ : ℂ) :=
      (hA_cont.div (hd_cont.pow 2)
        (by simpa [Function.comp_apply, ofComplex_apply] using pow_ne_zero 2 hd)).sub
        continuousAt_const
    have hev : ∀ᶠ w in 𝓝[U73] (τ : ℂ),
        ℘[Λ] (eU73 w) = (A73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 2 - 1 / 4 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hd_ne_ev] with w hw hdw
      rw [(lift73_zero w hw).2.1, Function.comp_apply, Function.comp_apply, A73_eq_on_U73 hw]
      field_simp [hdw]; ring
    have heq' := tendsto_nhds_unique
      ((hwp_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hcont_r.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [eU73, Function.comp_apply, ofComplex_apply] using heq'
  have hP' : ℘'[Λ] (eichler cusp73 τ) = 2 * (C73 τ / d73 τ ^ 3) + (A73 τ / d73 τ ^ 2) := by
    have hcont_r : ContinuousAt
        (fun w ↦ 2 * ((C73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 3) +
          (A73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 2) (τ : ℂ) :=
      (continuousAt_const.mul (hC_cont.div (hd_cont.pow 3)
        (by simpa [Function.comp_apply, ofComplex_apply] using pow_ne_zero 3 hd))).add
        (hA_cont.div (hd_cont.pow 2)
          (by simpa [Function.comp_apply, ofComplex_apply] using pow_ne_zero 2 hd))
    have hev : ∀ᶠ w in 𝓝[U73] (τ : ℂ),
        ℘'[Λ] (eU73 w) = 2 * ((C73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 3) +
          (A73 ∘ ofComplex) w / (d73 ∘ ofComplex) w ^ 2 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hd_ne_ev] with w hw hdw
      rw [(lift73_zero w hw).2.2]
      simp only [Function.comp_apply]
      have hC := C73_eq_on_U73 hw
      field_simp [hdw]
      linear_combination -hC
    have heq' := tendsto_nhds_unique
      ((hwp'_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hcont_r.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [eU73, Function.comp_apply, ofComplex_apply] using heq'
  refine ⟨hnot, ?_, ?_⟩
  · rw [hb₂, hP]; ring
  · rw [ha₁, ha₃, hP']; ring

/-! ## Fricke `q`-expansions of `A73`, `C73`, and `denom73` / `frickeBezout73` -/

private theorem eventually_d73_ne_zero : ∀ᶠ τ : ℍ in atImInfty, d73 τ ≠ 0 := by
  have h := (tendsto_norm_atTop_iff_cobounded.mpr tendsto_t73).eventually_gt_atTop (100 : ℝ)
  filter_upwards [h] with τ hτ h0
  rw [d73_eq] at h0
  have hsq : ‖t73 τ ^ 2‖ = ‖-(15 * t73 τ + 64)‖ := congrArg norm (by linear_combination h0)
  rw [norm_pow, norm_neg] at hsq
  have htri : ‖15 * t73 τ + 64‖ ≤ 15 * ‖t73 τ‖ + 64 := by
    calc ‖15 * t73 τ + 64‖ ≤ ‖15 * t73 τ‖ + ‖(64 : ℂ)‖ := norm_add_le _ _
      _ = 15 * ‖t73 τ‖ + 64 := by simp
  nlinarith

private theorem eventually_d73_fricke_ne_zero : ∀ᶠ τ : ℍ in atImInfty, d73 (fricke 73 τ) ≠ 0 := by
  have h := (tendsto_norm_atTop_iff_cobounded.mpr tendsto_t73).eventually_gt_atTop (100 : ℝ)
  filter_upwards [h] with τ hτ h0
  rw [d73_eq, t73_fricke] at h0
  have ht_ne := t73_ne_zero τ
  have hpoly : 64 * t73 τ ^ 2 + 1095 * t73 τ + 5329 = 0 := by
    have := mul_eq_zero_of_left h0 (t73 τ ^ 2)
    field_simp [ht_ne] at this
    linear_combination this
  have hsq : ‖64 * t73 τ ^ 2‖ = ‖-(1095 * t73 τ + 5329)‖ :=
    congrArg norm (by linear_combination hpoly)
  rw [norm_mul, norm_pow, norm_neg, show ‖(64 : ℂ)‖ = 64 by norm_num] at hsq
  have htri : ‖1095 * t73 τ + 5329‖ ≤ 1095 * ‖t73 τ‖ + 5329 := by
    calc ‖1095 * t73 τ + 5329‖ ≤ ‖1095 * t73 τ‖ + ‖(5329 : ℂ)‖ := norm_add_le _ _
      _ = 1095 * ‖t73 τ‖ + 5329 := by simp
  nlinarith

private theorem eventually_x73_ne_three_fourths :
    ∀ᶠ τ : ℍ in atImInfty, A73 τ / d73 τ ^ 2 ≠ (3 / 4 : ℂ) := by
  have h1 := (tendsto_norm_atTop_iff_cobounded.mpr tendsto_G73MF_div_F73MF).eventually_gt_atTop (1 : ℝ)
  filter_upwards [h1, eventually_ne_zero_atImInfty F73MF qExpansion_F73MF_ne_zero,
    eventually_d73_ne_zero] with τ hτ hF hd h34
  have hA := F73MF_mul_A73 τ
  have heq : A73 τ / d73 τ ^ 2 = G73MF τ / F73MF τ := by
    field_simp [hF, hd]; linear_combination hA
  rw [heq] at h34
  rw [h34] at hτ
  have hnorm : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  linarith

private theorem fricke_coords_eventuallyEq73 :
    ∀ᶠ τ : ℍ in atImInfty,
      let x := A73 τ / d73 τ ^ 2
      let y := C73 τ / d73 τ ^ 3
      let s := ((-y - x) - (-3 / 8)) / (x - 3 / 4)
      let x' := s ^ 2 + s + 1 - x - 3 / 4
      let y' := -(s * (x' - x) + (-y - x)) - x'
      A73 (fricke 73 τ) = x' * d73 (fricke 73 τ) ^ 2 ∧
        C73 (fricke 73 τ) = y' * d73 (fricke 73 τ) ^ 3 := by
  filter_upwards [eventually_d73_ne_zero, eventually_d73_fricke_ne_zero,
    eventually_x73_ne_three_fourths] with τ hd hdf hx34
  obtain ⟨h1, e1⟩ := param_eq_some_73 τ hd
  obtain ⟨h2, e2⟩ := param_eq_some_73 (fricke 73 τ) hdf
  have hfr := fricke73.param_fricke τ
  rw [fricke73_T₀, e1, e2, neg_one_zsmul] at hfr
  have hnsT : (E73Q⁄ℂ).toAffine.Nonsingular ((3 / 4 : ℚ) : ℂ) ((-3 / 8 : ℚ) : ℂ) := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    simp [E73Q, WeierstrassCurve.baseChange]; norm_num
  have hT0 : ratPointC E73Q T₀73 =
      Affine.Point.some ((3 / 4 : ℚ) : ℂ) ((-3 / 8 : ℚ) : ℂ) hnsT := rfl
  rw [hT0, Affine.Point.neg_some] at hfr
  have hne : A73 τ / d73 τ ^ 2 ≠ ((3 / 4 : ℚ) : ℂ) := by simpa using hx34
  rw [Affine.Point.add_of_X_ne hne, Affine.Point.some.injEq] at hfr
  obtain ⟨hx', hy'⟩ := hfr
  have ha1 : (E73Q⁄ℂ).toAffine.a₁ = 1 := by simp [E73Q, WeierstrassCurve.baseChange]
  have ha2 : (E73Q⁄ℂ).toAffine.a₂ = -1 := by simp [E73Q, WeierstrassCurve.baseChange]
  have ha3 : (E73Q⁄ℂ).toAffine.a₃ = 0 := by simp [E73Q, WeierstrassCurve.baseChange]
  simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.slope_of_X_ne hne, Affine.negY,
    ha1, ha2, ha3, one_mul, sub_zero] at hx' hy'
  push_cast at hx' hy'
  have hdf2 : d73 (fricke 73 τ) ^ 2 ≠ 0 := pow_ne_zero 2 hdf
  have hdf3 : d73 (fricke 73 τ) ^ 3 ≠ 0 := pow_ne_zero 3 hdf
  constructor
  · have := congrArg (· * d73 (fricke 73 τ) ^ 2) hx'
    rw [div_mul_cancel₀ _ hdf2] at this
    convert this using 2
    ring
  · have := congrArg (· * d73 (fricke 73 τ) ^ 3) hy'
    rw [div_mul_cancel₀ _ hdf3] at this
    convert this using 2
    ring

private theorem mer_and_coeff_A73_C73_fricke :
    (MeromorphicAt (cuspFunction 1 (A73 ∘ fricke 73)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (A73 ∘ fricke 73) ∈ coeffSeries ℚ) ∧
    (MeromorphicAt (cuspFunction 1 (C73 ∘ fricke 73)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (C73 ∘ fricke 73) ∈ coeffSeries ℚ) := by
  have hd : MeromorphicAt (cuspFunction 1 d73) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 d73 ∈ coeffSeries ℚ :=
    ⟨isGamma0Fn_d73.mer, isGamma0Fn_d73.coeff⟩
  have hdf : MeromorphicAt (cuspFunction 1 (d73 ∘ fricke 73)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (d73 ∘ fricke 73) ∈ coeffSeries ℚ :=
    ⟨isGamma0Fn_d73.mer_fricke, isGamma0Fn_d73.coeff_fricke⟩
  have hd2 := mer_and_coeff_rat_mul hd hd
  have hd3 := mer_and_coeff_rat_mul hd2 hd
  have hdf2 := mer_and_coeff_rat_mul hdf hdf
  have hdf3 := mer_and_coeff_rat_mul hdf2 hdf
  have hx := mer_and_coeff_rat_div mer_and_coeff_A73 hd2
  have hy := mer_and_coeff_rat_div mer_and_coeff_C73 hd3
  set xF : ℍ → ℂ := A73 / (d73 * d73)
  set yF : ℍ → ℂ := C73 / ((d73 * d73) * d73)
  set c0 : ℍ → ℂ := fun _ ↦ ((0 : ℚ) : ℂ)
  set c1 : ℍ → ℂ := fun _ ↦ ((1 : ℚ) : ℂ)
  set c34 : ℍ → ℂ := fun _ ↦ ((3 / 4 : ℚ) : ℂ)
  set cm38 : ℍ → ℂ := fun _ ↦ ((-3 / 8 : ℚ) : ℂ)
  have hc0 := mer_and_coeff_rat_const 0
  have hc1 := mer_and_coeff_rat_const 1
  have hc34 := mer_and_coeff_rat_const (3 / 4)
  have hcm38 := mer_and_coeff_rat_const (-3 / 8)
  have hny := mer_and_coeff_rat_sub (mer_and_coeff_rat_sub hc0 hy) hx
  have hs := mer_and_coeff_rat_div (mer_and_coeff_rat_sub hny hcm38) (mer_and_coeff_rat_sub hx hc34)
  set sF : ℍ → ℂ := (((c0 - yF) - xF) - cm38) / (xF - c34)
  have hx' := mer_and_coeff_rat_sub (mer_and_coeff_rat_sub
    (mer_and_coeff_rat_add (mer_and_coeff_rat_add (mer_and_coeff_rat_mul hs hs) hs) hc1) hx) hc34
  set x'F : ℍ → ℂ := (((sF * sF + sF) + c1) - xF) - c34
  have hy' := mer_and_coeff_rat_sub
    (mer_and_coeff_rat_sub hc0 (mer_and_coeff_rat_add (mer_and_coeff_rat_mul hs
      (mer_and_coeff_rat_sub hx' hx)) hny)) hx'
  set y'F : ℍ → ℂ := (c0 - (sF * (x'F - xF) + ((c0 - yF) - xF))) - x'F
  have hAf := mer_and_coeff_rat_mul hx' hdf2
  have hCf := mer_and_coeff_rat_mul hy' hdf3
  refine ⟨mer_and_coeff_rat_of_eventuallyEq ?_ hAf, mer_and_coeff_rat_of_eventuallyEq ?_ hCf⟩
  · filter_upwards [fricke_coords_eventuallyEq73] with τ hτ
    simpa [Function.comp_apply, x'F, sF, xF, yF, c0, c1, c34, cm38, sq, pow_succ] using hτ.1
  · filter_upwards [fricke_coords_eventuallyEq73] with τ hτ
    simpa [Function.comp_apply, y'F, x'F, sF, xF, yF, c0, c1, c34, cm38, sq, pow_succ] using hτ.2

theorem isGamma0Fn_A73 : IsGamma0Fn 73 ℚ A73 where
  mdiff := mdiff_A73
  inv _ hγ τ := A73_smul hγ τ
  mer := mer_and_coeff_A73.1
  coeff := mer_and_coeff_A73.2
  mer_fricke := mer_and_coeff_A73_C73_fricke.1.1
  coeff_fricke := mer_and_coeff_A73_C73_fricke.1.2

theorem isGamma0Fn_C73 : IsGamma0Fn 73 ℚ C73 where
  mdiff := mdiff_C73
  inv _ hγ τ := C73_smul hγ τ
  mer := mer_and_coeff_C73.1
  coeff := mer_and_coeff_C73.2
  mer_fricke := mer_and_coeff_A73_C73_fricke.2.1
  coeff_fricke := mer_and_coeff_A73_C73_fricke.2.2

/-- **The `DenomBridge 73 E73Q` for `73a1`**, with quadratic denominator `d₇₃ = t₇₃² + 15t₇₃ + 64`. -/
def denom73 : DenomBridge 73 E73Q where
  base := bridge73
  d := d73
  A := A73
  C := C73
  hd := isGamma0Fn_d73
  hA := isGamma0Fn_A73
  hC := isGamma0Fn_C73
  weighted_eq := weighted_eq_73
  param_eq_some := param_eq_some_73

/-- **The Fricke–Bézout certificate for `denom73`**, obtained via `FrickeBezout.ofEtaUnitPoly`. -/
def frickeBezout73 : denom73.FrickeBezout fricke73 :=
  DenomBridge.FrickeBezout.ofEtaUnitPoly (Or.inr rfl) t73 isGamma0Fn_t73 73 (by norm_num)
    (fun τ ↦ by simpa using t73_mul_fricke τ) polyD73 isCoprime_polyD73 (fun _ ↦ rfl)

end TauTrack.Level73
