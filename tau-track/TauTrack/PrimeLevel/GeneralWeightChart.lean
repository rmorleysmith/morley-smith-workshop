/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PrimeLevel.HeckeProdPrime
import TauTrack.PrimeLevel.PolyTruncExtraBridge
import TauTrack.HeegnerDenom.CmIdealFourteen

/-!
# General-Weight `etaMin` Hecke Charts, Half-Weight `D² · x = A` Bridges, and CM Evaluation

Unifies prime-level charts across all modular degrees and congruence classes of prime `N`
(covering `300 < N < 700` including high-modular-degree curves `431a1`, `443a1`, `503a1`,
`503b1`, `557a1`, `571a1`, `659a1`):

1. **Minimal symmetric eta form `etaMinForm N w₀` (`w₀ ∈ {2, 4, 6, 12}` dividing `12`)**:
   `E_min(τ) = η(τ)^{w₀} η(N τ)^{w₀} ∈ M_{w₀}(Γ₀(N))` whenever `24 ∣ w₀ + N · w₀`, with
   `E_min^{12/w₀} = E₀`, exact Fricke law `E_min(w_N τ) = (-1)^{w₀/2} N^{w₀/2} τ^{w₀} E_min(τ)`,
   `FrickeDualMF.etaMin`, and `PolyTrunc` certificate `tcert_etaMin`.
   - `N ≡ 11 (mod 12)` (`431, 443, 503, 659`): `w₀ = 2` (`η² η_N² ∈ S₂`)
   - `N ≡ 5 (mod 12)` (`353, 557, 593`): `w₀ = 4` (`η⁴ η_N⁴ ∈ S₄`)
   - `N ≡ 7 (mod 12)` (`307, 571`): `w₀ = 6` (`η⁶ η_N⁶ ∈ S₆`)
2. **Half-weight simple-zero `DenomBridge` constructors (`ofWeightKHeckeBridge` &
   `ofSqrtWeightBridge`)**:
   for any `kD, p : ℕ` with `p * kD = 24` (`(kD, p) ∈ {(2, 12), (4, 6), (6, 4)}`), builds
   `D_bridge : DenomBridge N W` with `d = D^p / E₀²` from either `F · x = G` (`F, G ∈ M_{kD}`)
   or the half-weight simple-zero relation `D² · x = A` (`D ∈ M_{kD}, A ∈ M_{2 kD}`).
3. **Universal `ofWeightKEtaMinHeckeBezout`**:
   from a single weight-`(m · w₀)` Bézout identity `U · D + V · D_{T_ℓ} = E_min^m` for ANY prime
   `ℓ ∤ N` (`ℓ = 2` or odd `ℓ`), ANY `kD` dividing `24`, and ANY `w₀` dividing `12`, produces
   `D_bridge.HeckeBezout ℓ` with `m = 1` (using `E_min^{24/w₀} = E₀² = Δ · Δ_N` so no sign
   verification for `E_min` under `T_ℓ` is needed).
4. **General CM ideal evaluation (`eval_of_cm_ideal_wt`) & `HeckeBaseOne` constructors**:
   extends `CmIdealFourteen` to `heckeBaseOne_of_sqrt_wt2_cm_eval`,
   `heckeBaseOne_of_sqrt_wt4_cm_eval` (all 4 evaluations still in weight 14!), and
   `heckeBaseOne_of_sqrt_wt6_cm_eval`.
-/

open UpperHalfPlane hiding I
open Complex Filter Topology CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open PowerSeries ModularForm NumberField QuadraticAlgebra WeierstrassCurve
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder FixedDetMatrices
open TauTrack.EichlerFricke TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerBridge.Instances TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN
open TauTrack.HeegnerDenom.WeightTwelve TauTrack.HeegnerDenom.CmIdealFourteen
open TauTrack.HeegnerDenom.PolyTruncPure TauTrack.HeegnerDenom.PolyTruncBridge
open TauTrack.PrimeLevel.PolyTruncExtraPure TauTrack.PrimeLevel.PolyTruncExtraBridge
open TauTrack.Kolyvagin TauTrack.PeriodBridge
open scoped MatrixGroups ModularForm PeriodPair Real NumberField Manifold Classical

noncomputable section

namespace TauTrack.PrimeLevel

private abbrev Γ0N (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)

/-! ## 1. Minimal symmetric eta form `etaMinForm N w₀` -/

section EtaMin

private theorem dvd_24_swap {N w₀ : ℕ} (h24 : 24 ∣ w₀ + N * w₀) :
    24 ∣ N * w₀ + w₀ := by
  rwa [add_comm]

/-- **`E_min(τ) = η(τ)^{w₀} η(Nτ)^{w₀} ∈ M_{w₀}(Γ₀(N))`** for prime `N` and positive even `w₀`
with `24 ∣ w₀ + N · w₀`. -/
def etaMinForm (N w₀ : ℕ) [hp : Fact N.Prime]
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀) :
    ModularForm (Γ0N N) (w₀ : ℤ) :=
  ModularForm.mcast (by omega)
    (etaTwoForm N w₀ w₀ hw₀_pos hw₀_pos hw₀_even hw₀_even
      (by rwa [show (w₀ + w₀) / 2 = w₀ by omega]) h24 (dvd_24_swap h24))

theorem etaMinForm_apply (N w₀ : ℕ) [hp : Fact N.Prime]
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀) (τ : ℍ) :
    etaMinForm N w₀ hw₀_pos hw₀_even h24 τ =
      η (τ : ℂ) ^ w₀ * η ((N : ℂ) * (τ : ℂ)) ^ w₀ := by
  rw [etaMinForm, ModularForm.mcast_apply]
  exact etaTwoForm_apply N w₀ w₀ hw₀_pos hw₀_pos hw₀_even hw₀_even _ h24 (dvd_24_swap h24) τ

theorem etaMinForm_ne_zero (N w₀ : ℕ) [hp : Fact N.Prime]
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀) (τ : ℍ) :
    etaMinForm N w₀ hw₀_pos hw₀_even h24 τ ≠ 0 := by
  rw [etaMinForm, ModularForm.mcast_apply]
  exact etaTwoForm_ne_zero N w₀ w₀ hw₀_pos hw₀_pos hw₀_even hw₀_even _ h24 (dvd_24_swap h24) τ

/-- **`E_min(τ)^{q₀} = E₀(τ)`** whenever `q₀ * w₀ = 12`. -/
theorem etaMinForm_pow_eq_etaSym (N w₀ q₀ : ℕ) [hp : Fact N.Prime] (hN2 : N ≠ 2)
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀)
    (hq₀ : q₀ * w₀ = 12) (τ : ℍ) :
    etaMinForm N w₀ hw₀_pos hw₀_even h24 τ ^ q₀ = etaSymFormN N hN2 τ := by
  rw [etaMinForm_apply, etaSymFormN_apply, mul_pow, ← pow_mul, ← pow_mul, mul_comm w₀ q₀, hq₀]

/-- **Exact Fricke law for `etaMinForm N w₀`**:
`E_min(w_N τ) = ((-1)^{w₀/2} · N^{w₀/2}) · τ^{w₀} · E_min(τ)`. -/
theorem etaMinForm_fricke (N w₀ : ℕ) [hp : Fact N.Prime] [NeZero N]
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀) (τ : ℍ) :
    etaMinForm N w₀ hw₀_pos hw₀_even h24 (fricke N τ) =
      (((-1 : ℤ) ^ (w₀ / 2) * (N : ℤ) ^ (w₀ / 2) : ℤ) : ℂ) * (τ : ℂ) ^ w₀ *
        etaMinForm N w₀ hw₀_pos hw₀_even h24 τ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hNτ_im : 0 < ((N : ℂ) * (τ : ℂ)).im := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul]
    exact mul_pos hNpos τ.im_pos
  have hfr_pt : ((fricke N τ : ℍ) : ℂ) = -1 / ((N : ℂ) * (τ : ℂ)) := coe_fricke N τ
  have hNfr_pt : (N : ℂ) * ((fricke N τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [hfr_pt]; field_simp [hN0, hτ0]
  have hη1 : η ((fricke N τ : ℍ) : ℂ) =
      Complex.sqrt (-Complex.I * ((N : ℂ) * (τ : ℂ))) * η ((N : ℂ) * (τ : ℂ)) := by
    rw [hfr_pt, eta_neg_one_div hNτ_im]
  have hη2 : η ((N : ℂ) * ((fricke N τ : ℍ) : ℂ)) =
      Complex.sqrt (-Complex.I * (τ : ℂ)) * η (τ : ℂ) := by
    rw [hNfr_pt, eta_neg_one_div τ.im_pos]
  set k := w₀ / 2
  have hw₀_eq : w₀ = 2 * k := by
    obtain ⟨m, hm⟩ := hw₀_even
    omega
  have hsqrt : ∀ z : ℂ, Complex.sqrt z ^ w₀ = z ^ k := fun z ↦ by
    rw [hw₀_eq, pow_mul, Complex.sq_sqrt]
  have hI : (-Complex.I) ^ k * (-Complex.I) ^ k = (-1 : ℂ) ^ k := by
    rw [← mul_pow]
    have hsq : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
      rw [neg_mul_neg, ← sq, Complex.I_sq]
    rw [hsq]
  rw [etaMinForm_apply, etaMinForm_apply, hη1, hη2, mul_pow, mul_pow, hsqrt, hsqrt]
  push_cast
  have hτ_pow : (τ : ℂ) ^ w₀ = (τ : ℂ) ^ k * (τ : ℂ) ^ k := by
    rw [hw₀_eq, two_mul, pow_add]
  rw [hτ_pow, ← hI]
  ring

/-- Integral `q`-expansion `q^{(w₀ + N w₀)/24} · pent^{w₀} · pent_N^{w₀}` of `etaMinForm N w₀`. -/
def etaMinZ (N w₀ : ℕ) [NeZero N] : ℤ⟦X⟧ :=
  etaTwoZ N w₀ w₀ ((w₀ + N * w₀) / 24)

theorem map_etaMinZ (N w₀ : ℕ) [hp : Fact N.Prime] [NeZero N]
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀) :
    PowerSeries.map (Int.castRingHom ℂ) (etaMinZ N w₀) =
      qExpansion 1 (etaMinForm N w₀ hw₀_pos hw₀_even h24) := by
  rw [etaMinForm, ModularForm.qExpansion_mcast, etaMinZ]
  exact map_etaTwoZ N w₀ w₀ hw₀_pos hw₀_pos hw₀_even hw₀_even _ h24 (dvd_24_swap h24)

/-- `FrickeDualMF` wrapper for `etaMinForm N w₀`. -/
def frickeDualEtaMin (N w₀ : ℕ) [hp : Fact N.Prime] [NeZero N]
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀) :
    FrickeDualMF N w₀ :=
  let Em := etaMinForm N w₀ hw₀_pos hw₀_even h24
  let hEm := mer_and_coeff_rat_of_mf Em (etaMinZ N w₀) (map_etaMinZ N w₀ hw₀_pos hw₀_even h24)
  let cQ : ℚ := ((-1 : ℚ) ^ (w₀ / 2) * (N : ℚ) ^ (w₀ / 2))
  { form := Em
    dual := (cQ : ℂ) • Em
    mer := hEm.1
    qRat := hEm.2
    merDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const cQ) hEm).1
    qRatDual := (mer_and_coeff_rat_mul (mer_and_coeff_rat_const cQ) hEm).2
    fricke_eq := fun τ ↦ by
      change Em (fricke N τ) = (τ : ℂ) ^ w₀ * ((cQ : ℂ) * Em τ)
      rw [etaMinForm_fricke N w₀ hw₀_pos hw₀_even h24 τ]
      simp only [cQ]
      push_cast
      ring }

@[simp] theorem frickeDualEtaMin_form (N w₀ : ℕ) [hp : Fact N.Prime] [NeZero N]
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀) :
    (frickeDualEtaMin N w₀ hw₀_pos hw₀_even h24).form =
      etaMinForm N w₀ hw₀_pos hw₀_even h24 := rfl

/-- `PolyTrunc` certificate for `etaMinZ N w₀`. -/
theorem tcert_etaMin {M N w₀ : ℕ} [NeZero N] {lp lpN : List ℤ}
    (hp : TCert M (pentagonalSeries ℤ) lp)
    (hpN : TCert M (PowerSeries.expand N (NeZero.ne N) (pentagonalSeries ℤ)) lpN) :
    TCert M (etaMinZ N w₀)
      (shiftT (M + 1) ((w₀ + N * w₀) / 24)
        (mulT (M + 1) (powT (M + 1) lp w₀) (powT (M + 1) lpN w₀))) :=
  ((hp.pow w₀).mul (hpN.pow w₀)).X_pow_mul

end EtaMin

/-! ## 2. General-weight `DenomBridge` constructors (`F · x = G` and half-weight `D² · x = A`) -/

section GeneralBridge

private def wtKD {N kD : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (p : ℕ)
    (D : FrickeDualMF N kD) (τ : ℍ) : ℂ :=
  D.form τ ^ p / etaSymFormN N hN2 τ ^ 2

private def wtKA {N kD : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (p : ℕ)
    (D : FrickeDualMF N kD) (A : FrickeDualMF N (2 * kD)) (τ : ℍ) : ℂ :=
  A.form τ * D.form τ ^ (2 * p - 2) / etaSymFormN N hN2 τ ^ 4

private def wtKFGA {N kF : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (p : ℕ)
    (F G : FrickeDualMF N kF) (τ : ℍ) : ℂ :=
  G.form τ * F.form τ ^ (2 * p - 1) / etaSymFormN N hN2 τ ^ 4

private theorem wtKD_g0 {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (hpk : p * kD = 24) (D : FrickeDualMF N kD) :
    IsGamma0Fn N ℚ (wtKD hN2 p D) := by
  have h := FrickeDualMF.pow_div_pow_isGamma0Fn D (FrickeDualMF.etaSym N hN2) p 2
    (by omega) (etaSymFormN_ne_zero N hN2)
  have heq : (fun τ : ℍ ↦ D.form τ ^ p / (FrickeDualMF.etaSym N hN2).form τ ^ 2) = wtKD hN2 p D :=
    rfl
  rwa [heq] at h

private theorem wtKA_g0 {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (hp_pos : 0 < p) (hpk : p * kD = 24)
    (D : FrickeDualMF N kD) (A : FrickeDualMF N (2 * kD)) :
    IsGamma0Fn N ℚ (wtKA hN2 p D A) := by
  have hwt : 2 * kD + (2 * p - 2) * kD = 4 * 12 := by
    have h1 : 2 * p - 2 + 2 = 2 * p := by omega
    nlinarith
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn A D (FrickeDualMF.etaSym N hN2)
    (2 * p - 2) 4 hwt (etaSymFormN_ne_zero N hN2)
  have heq : (fun τ : ℍ ↦ A.form τ * D.form τ ^ (2 * p - 2) /
      (FrickeDualMF.etaSym N hN2).form τ ^ 4) = wtKA hN2 p D A := rfl
  rwa [heq] at h

private theorem wtKFGA_g0 {N kF p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (hp_pos : 0 < p) (hpk : p * kF = 24) (F G : FrickeDualMF N kF) :
    IsGamma0Fn N ℚ (wtKFGA hN2 p F G) := by
  have hwt : kF + (2 * p - 1) * kF = 4 * 12 := by
    have h1 : 2 * p - 1 + 1 = 2 * p := by omega
    nlinarith
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn G F (FrickeDualMF.etaSym N hN2)
    (2 * p - 1) 4 hwt (etaSymFormN_ne_zero N hN2)
  have heq : (fun τ : ℍ ↦ G.form τ * F.form τ ^ (2 * p - 1) /
      (FrickeDualMF.etaSym N hN2).form τ ^ 4) = wtKFGA hN2 p F G := rfl
  rwa [heq] at h

private theorem wtKD_ev {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (D : FrickeDualMF N kD) (hD_ne : ∀ᶠ τ : ℍ in atImInfty, D.form τ ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, wtKD hN2 p D τ ≠ 0 :=
  hD_ne.mono fun τ hτ ↦ div_ne_zero (pow_ne_zero p hτ) (pow_ne_zero 2 (etaSymFormN_ne_zero N hN2 τ))

private theorem wtKD_fricke_ev {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (hpk : p * kD = 24) (D : FrickeDualMF N kD)
    (hDd_ne : ∀ᶠ τ : ℍ in atImInfty, D.dual τ ≠ 0) :
    ∀ᶠ τ : ℍ in atImInfty, wtKD hN2 p D (fricke N τ) ≠ 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine hDd_ne.mono fun τ hτ ↦ ?_
  rw [wtKD, D.fricke_eq, etaSymFormN_fricke N hN2, mul_pow, ← pow_mul, mul_comm kD p, hpk]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero 24 τ.ne_zero) (pow_ne_zero p hτ)) ?_
  exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hN0) (pow_ne_zero 12 τ.ne_zero))
    (etaSymFormN_ne_zero N hN2 τ))

/-- **Half-weight `D² · x = A` `DenomBridge` constructor** (`kD ∈ {2, 4, 6}`, `p = 24 / kD`):
from `D ∈ M_{kD}` and `A ∈ M_{2 kD}` with `(℘ − b₂/12) · D² = A`, builds `DenomBridge N W`
with `d = D^p / E₀²` and `A_fn = A · D^{2p − 2} / E₀⁴`. -/
def ofSqrtWeightBridge
    {N kD p : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (hp_pos : 0 < p) (hpk : p * kD = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (D : FrickeDualMF N kD) (A : FrickeDualMF N (2 * kD))
    (hD_ne : ∀ᶠ τ : ℍ in atImInfty, D.form τ ≠ 0)
    (hDd_ne : ∀ᶠ τ : ℍ in atImInfty, D.dual τ ≠ 0)
    (U_dom : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hDA_U : ∀ z ∈ U_dom,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      D.form (ofComplex z) ≠ 0 ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) *
          D.form (ofComplex z) ^ 2 = A.form (ofComplex z))
    (C₀ : ℍ → ℂ)
    (hC₀_mer : MeromorphicAt (cuspFunction 1 C₀) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C₀ ∈ coeffSeries ℚ)
    (hC₀_ev : ∀ᶠ τ : ℍ in atImInfty,
      eichler base.f τ ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler base.f τ) * (D.form τ ^ p / etaSymFormN N hN2 τ ^ 2) ^ 3 =
        2 * C₀ τ + (W.a₁ : ℂ) * (A.form τ * D.form τ ^ (2 * p - 2) / etaSymFormN N hN2 τ ^ 4) *
          (D.form τ ^ p / etaSymFormN N hN2 τ ^ 2) +
        (W.a₃ : ℂ) * (D.form τ ^ p / etaSymFormN N hN2 τ ^ 2) ^ 3) :
    DenomBridge N W :=
  DenomBridge.ofA_of_T0_zero base fr hT₀ (wtKD hN2 p D) (wtKA hN2 p D A)
    (wtKD_g0 hN2 hpk D) (wtKA_g0 hN2 hp_pos hpk D A).mdiff (wtKA_g0 hN2 hp_pos hpk D A).inv
    (wtKA_g0 hN2 hp_pos hpk D A).mer (wtKA_g0 hN2 hp_pos hpk D A).coeff
    (wtKD_ev hN2 D hD_ne) (wtKD_fricke_ev hN2 hpk D hDd_ne)
    U_dom hU_closure (fun z hz ↦ by
      obtain ⟨hnot, _, hwp⟩ := hDA_U z hz
      refine ⟨hnot, ?_⟩
      dsimp only [wtKD, wtKA]
      have hd2 : (D.form (ofComplex z) ^ p / etaSymFormN N hN2 (ofComplex z) ^ 2) ^ 2 =
          D.form (ofComplex z) ^ (2 * p) / etaSymFormN N hN2 (ofComplex z) ^ 4 := by
        rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p 2]
      have hpow : D.form (ofComplex z) ^ (2 * p) =
          D.form (ofComplex z) ^ 2 * D.form (ofComplex z) ^ (2 * p - 2) := by
        rw [← pow_add, show 2 + (2 * p - 2) = 2 * p by omega]
      rw [hd2, mul_div_assoc', hpow]
      exact congrArg (· / etaSymFormN N hN2 (ofComplex z) ^ 4)
        (by linear_combination D.form (ofComplex z) ^ (2 * p - 2) * hwp))
    C₀ hC₀_mer hC₀_ev

@[simp] theorem ofSqrtWeightBridge_base
    {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (hp_pos : 0 < p) (hpk : p * kD = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (D : FrickeDualMF N kD) (A : FrickeDualMF N (2 * kD))
    (hD_ne hDd_ne U_dom hU_closure hDA_U C₀ hC₀_mer hC₀_ev) :
    (ofSqrtWeightBridge hN2 hp_pos hpk base fr hT₀ D A hD_ne hDd_ne U_dom hU_closure hDA_U
      C₀ hC₀_mer hC₀_ev).base = base := rfl

@[simp] theorem ofSqrtWeightBridge_d
    {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (hp_pos : 0 < p) (hpk : p * kD = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (D : FrickeDualMF N kD) (A : FrickeDualMF N (2 * kD))
    (hD_ne hDd_ne U_dom hU_closure hDA_U C₀ hC₀_mer hC₀_ev) (τ : ℍ) :
    (ofSqrtWeightBridge hN2 hp_pos hpk base fr hT₀ D A hD_ne hDd_ne U_dom hU_closure hDA_U
      C₀ hC₀_mer hC₀_ev).d τ = D.form τ ^ p / etaSymFormN N hN2 τ ^ 2 := rfl

@[simp] theorem ofSqrtWeightBridge_A
    {N kD p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (hp_pos : 0 < p) (hpk : p * kD = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (D : FrickeDualMF N kD) (A : FrickeDualMF N (2 * kD))
    (hD_ne hDd_ne U_dom hU_closure hDA_U C₀ hC₀_mer hC₀_ev) (τ : ℍ) :
    (ofSqrtWeightBridge hN2 hp_pos hpk base fr hT₀ D A hD_ne hDd_ne U_dom hU_closure hDA_U
      C₀ hC₀_mer hC₀_ev).A τ = A.form τ * D.form τ ^ (2 * p - 2) / etaSymFormN N hN2 τ ^ 4 := rfl

/-- **General-weight `F · x = G` `DenomBridge` constructor** (`kF ∈ {2, 4, 6}`, `p = 24 / kF`,
e.g. `431a1` directly in `M₄` with `p = 6`). -/
def ofWeightKBridge
    {N kF p : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    (hp_pos : 0 < p) (hpk : p * kF = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (F G : FrickeDualMF N kF)
    (hF_ne : ∀ᶠ τ : ℍ in atImInfty, F.form τ ≠ 0)
    (hFd_ne : ∀ᶠ τ : ℍ in atImInfty, F.dual τ ≠ 0)
    (U_dom : Set ℂ) (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hFG_U : ∀ z ∈ U_dom,
      eichler base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      F.form (ofComplex z) ≠ 0 ∧
      (℘[periodPair W] (eichler base.f (ofComplex z)) - (W.b₂ : ℂ) / 12) * F.form (ofComplex z) =
        G.form (ofComplex z))
    (C₀ : ℍ → ℂ)
    (hC₀_mer : MeromorphicAt (cuspFunction 1 C₀) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 C₀ ∈ coeffSeries ℚ)
    (hC₀_ev : ∀ᶠ τ : ℍ in atImInfty,
      eichler base.f τ ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler base.f τ) * (F.form τ ^ p / etaSymFormN N hN2 τ ^ 2) ^ 3 =
        2 * C₀ τ + (W.a₁ : ℂ) * (G.form τ * F.form τ ^ (2 * p - 1) / etaSymFormN N hN2 τ ^ 4) *
          (F.form τ ^ p / etaSymFormN N hN2 τ ^ 2) +
        (W.a₃ : ℂ) * (F.form τ ^ p / etaSymFormN N hN2 τ ^ 2) ^ 3) :
    DenomBridge N W :=
  DenomBridge.ofA_of_T0_zero base fr hT₀ (wtKD hN2 p F) (wtKFGA hN2 p F G)
    (wtKD_g0 hN2 hpk F) (wtKFGA_g0 hN2 hp_pos hpk F G).mdiff (wtKFGA_g0 hN2 hp_pos hpk F G).inv
    (wtKFGA_g0 hN2 hp_pos hpk F G).mer (wtKFGA_g0 hN2 hp_pos hpk F G).coeff
    (wtKD_ev hN2 F hF_ne) (wtKD_fricke_ev hN2 hpk F hFd_ne)
    U_dom hU_closure (fun z hz ↦ by
      obtain ⟨hnot, _, hwp⟩ := hFG_U z hz
      refine ⟨hnot, ?_⟩
      dsimp only [wtKD, wtKFGA]
      have hd2 : (F.form (ofComplex z) ^ p / etaSymFormN N hN2 (ofComplex z) ^ 2) ^ 2 =
          F.form (ofComplex z) ^ (2 * p) / etaSymFormN N hN2 (ofComplex z) ^ 4 := by
        rw [div_pow, ← pow_mul, ← pow_mul, mul_comm p 2]
      have hpow : F.form (ofComplex z) ^ (2 * p) =
          F.form (ofComplex z) * F.form (ofComplex z) ^ (2 * p - 1) := by
        rw [← pow_succ', show (2 * p - 1) + 1 = 2 * p by omega]
      rw [hd2, mul_div_assoc', hpow]
      exact congrArg (· / etaSymFormN N hN2 (ofComplex z) ^ 4)
        (by linear_combination F.form (ofComplex z) ^ (2 * p - 1) * hwp))
    C₀ hC₀_mer hC₀_ev

@[simp] theorem ofWeightKBridge_base
    {N kF p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (hp_pos : 0 < p) (hpk : p * kF = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (F G : FrickeDualMF N kF)
    (hF_ne hFd_ne U_dom hU_closure hFG_U C₀ hC₀_mer hC₀_ev) :
    (ofWeightKBridge hN2 hp_pos hpk base fr hT₀ F G hF_ne hFd_ne U_dom hU_closure hFG_U
      C₀ hC₀_mer hC₀_ev).base = base := rfl

@[simp] theorem ofWeightKBridge_d
    {N kF p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (hp_pos : 0 < p) (hpk : p * kF = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (F G : FrickeDualMF N kF)
    (hF_ne hFd_ne U_dom hU_closure hFG_U C₀ hC₀_mer hC₀_ev) (τ : ℍ) :
    (ofWeightKBridge hN2 hp_pos hpk base fr hT₀ F G hF_ne hFd_ne U_dom hU_closure hFG_U
      C₀ hC₀_mer hC₀_ev).d τ = F.form τ ^ p / etaSymFormN N hN2 τ ^ 2 := rfl

@[simp] theorem ofWeightKBridge_A
    {N kF p : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2) (hp_pos : 0 < p) (hpk : p * kF = 24)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (base : PeriodBridge N W) (fr : base.FrickeRelation (-1)) (hT₀ : fr.T₀ = 0)
    (F G : FrickeDualMF N kF)
    (hF_ne hFd_ne U_dom hU_closure hFG_U C₀ hC₀_mer hC₀_ev) (τ : ℍ) :
    (ofWeightKBridge hN2 hp_pos hpk base fr hT₀ F G hF_ne hFd_ne U_dom hU_closure hFG_U
      C₀ hC₀_mer hC₀_ev).A τ = G.form τ * F.form τ ^ (2 * p - 1) / etaSymFormN N hN2 τ ^ 4 := rfl

end GeneralBridge

/-! ## 3. Universal `etaMin` Hecke Bézout constructor (`ofWeightKEtaMinHeckeBezout`) -/

section UniversalHeckeBezout

private theorem isGamma0Fn_binom_sum'' {N : ℕ} [NeZero N] {α β : ℍ → ℂ}
    (hα : IsGamma0Fn N ℚ α) (hβ : IsGamma0Fn N ℚ β) (m : ℕ) (f : ℕ → ℕ) :
    IsGamma0Fn N ℚ (fun τ : ℍ ↦
      ∑ k ∈ Finset.range (m + 1), ((f k : ℕ) : ℂ) * α τ ^ (m - k) * β τ ^ k) := by
  suffices ∀ s : Finset ℕ, IsGamma0Fn N ℚ (fun τ : ℍ ↦
      ∑ k ∈ s, ((f k : ℕ) : ℂ) * α τ ^ (m - k) * β τ ^ k) from this (Finset.range (m + 1))
  intro s
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun _ : ℍ ↦ (0 : ℂ)) = fun _ : ℍ ↦ ((0 : ℚ) : ℂ) := by funext _; simp
    simpa [h0] using IsGamma0Fn.const (N := N) (0 : ℚ)
  | @insert k s hk ih =>
    have heq : (fun τ : ℍ ↦ ∑ j ∈ insert k s, ((f j : ℕ) : ℂ) * α τ ^ (m - j) * β τ ^ j) =
        (fun τ ↦ (((f k : ℚ) : ℂ) * α τ ^ (m - k)) * β τ ^ k) +
          fun τ ↦ ∑ j ∈ s, ((f j : ℕ) : ℂ) * α τ ^ (m - j) * β τ ^ j := by
      funext τ; simp [Finset.sum_insert hk]
    rw [heq]
    exact (((IsGamma0Fn.const (N := N) (f k : ℚ)).mul (hα.pow (m - k))).mul (hβ.pow k)).add ih

private def etaMinAlpha {N w₀ m kD kU : ℕ} [Fact N.Prime] [NeZero N]
    (Emin : FrickeDualMF N w₀) (D : FrickeDualMF N kD) (U : FrickeDualMF N kU) (τ : ℍ) : ℂ :=
  U.form τ * D.form τ / Emin.form τ ^ m

private def etaMinBeta {N w₀ m kDT kV : ℕ} [Fact N.Prime] [NeZero N]
    (Emin : FrickeDualMF N w₀) (DT : FrickeDualMF N kDT) (V : FrickeDualMF N kV) (τ : ℍ) : ℂ :=
  V.form τ * DT.form τ / Emin.form τ ^ m

private theorem etaMinAlpha_g0 {N w₀ m kD kU : ℕ} [Fact N.Prime] [NeZero N]
    (hwtU : kU + kD = m * w₀) (Emin : FrickeDualMF N w₀)
    (hEne : ∀ τ : ℍ, Emin.form τ ≠ 0) (D : FrickeDualMF N kD) (U : FrickeDualMF N kU) :
    IsGamma0Fn N ℚ (etaMinAlpha (m := m) Emin D U) := by
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn U D Emin 1 m (by omega) hEne
  have heq : (fun τ : ℍ ↦ U.form τ * D.form τ ^ 1 / Emin.form τ ^ m) =
      etaMinAlpha (m := m) Emin D U := funext fun τ ↦ by simp [etaMinAlpha]
  rwa [heq] at h

private theorem etaMinBeta_g0 {N w₀ m kDT kV : ℕ} [Fact N.Prime] [NeZero N]
    (hwtV : kV + kDT = m * w₀) (Emin : FrickeDualMF N w₀)
    (hEne : ∀ τ : ℍ, Emin.form τ ≠ 0) (DT : FrickeDualMF N kDT) (V : FrickeDualMF N kV) :
    IsGamma0Fn N ℚ (etaMinBeta (m := m) Emin DT V) := by
  have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn V DT Emin 1 m (by omega) hEne
  have heq : (fun τ : ℍ ↦ V.form τ * DT.form τ ^ 1 / Emin.form τ ^ m) =
      etaMinBeta (m := m) Emin DT V := funext fun τ ↦ by simp [etaMinBeta]
  rwa [heq] at h

/-- **Universal prime-index `etaMin` `HeckeBezout ℓ` constructor (`m = 1`)**:
for ANY prime `ℓ ∤ N` (`ℓ = 2` or odd `ℓ`), ANY denominator weight `kD` dividing `24`
(`p * kD = 24`), and ANY minimal symmetric eta weight `w₀` dividing `12` (`q₀ * w₀ = 12`),
a single weight-`(m · w₀)` Bézout identity `U · D + V · D_{T_ℓ} = E_min^m` yields
`D_bridge.HeckeBezout ℓ` for `D_bridge.d = D^p / E₀²`. -/
def ofWeightKEtaMinHeckeBezout
    {N ℓ w₀ q₀ kD p m kU kV : ℕ} [hp : Fact N.Prime] [NeZero N] [NeZero ℓ]
    (hN2 : N ≠ 2) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀) (hq₀ : q₀ * w₀ = 12)
    (hp_pos : 0 < p) (hpk : p * kD = 24)
    (hwtU : kU + kD = m * w₀) (hwtV : kV + (ℓ + 1) * kD = m * w₀)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D_bridge : DenomBridge N W}
    (D : FrickeDualMF N kD) (DT : FrickeDualMF N ((ℓ + 1) * kD))
    (hDT : ∀ τ : ℍ, DT.form τ = heckeProdPrimeFun ℓ D.form τ)
    (U : FrickeDualMF N kU) (V : FrickeDualMF N kV)
    (hd : ∀ τ : ℍ, D_bridge.d τ = D.form τ ^ p / etaSymFormN N hN2 τ ^ 2)
    (hbez : ∀ τ : ℍ, U.form τ * D.form τ + V.form τ * DT.form τ =
      etaMinForm N w₀ hw₀_pos hw₀_even h24 τ ^ m)
    (a_ℓ : ℤ)
    (hHeckeℓ : ∀ τ : ℍ,
      ∑ A ∈ primitiveReps (ℓ : ℤ),
          D_bridge.base.param (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ) =
        a_ℓ • D_bridge.base.param τ) :
    D_bridge.HeckeBezout ℓ := by
  let Emin := frickeDualEtaMin N w₀ hw₀_pos hw₀_even h24
  have hEne : ∀ τ : ℍ, Emin.form τ ≠ 0 := etaMinForm_ne_zero N w₀ hw₀_pos hw₀_even h24
  have h2q₀ : 2 * q₀ * w₀ = 24 := by
    calc 2 * q₀ * w₀ = 2 * (q₀ * w₀) := by ring
      _ = 24 := by rw [hq₀]
  have h1U : p * kU + 2 * q₀ * w₀ = m * p * w₀ := by
    calc p * kU + 2 * q₀ * w₀ = p * kU + p * kD := by rw [h2q₀, hpk]
      _ = p * (kU + kD) := by ring
      _ = p * (m * w₀) := by rw [hwtU]
      _ = m * p * w₀ := by ring
  have h1V : p * kV + (ℓ + 1) * (2 * q₀) * w₀ = m * p * w₀ := by
    calc p * kV + (ℓ + 1) * (2 * q₀) * w₀
        = p * kV + (ℓ + 1) * (2 * q₀ * w₀) := by ring
      _ = p * kV + (ℓ + 1) * (p * kD) := by rw [h2q₀, hpk]
      _ = p * (kV + (ℓ + 1) * kD) := by ring
      _ = p * (m * w₀) := by rw [hwtV]
      _ = m * p * w₀ := by ring
  have h2q₀_le : 2 * q₀ ≤ m * p := Nat.le_of_mul_le_mul_right (by omega) hw₀_pos
  have hℓq₀_le : (ℓ + 1) * (2 * q₀) ≤ m * p := Nat.le_of_mul_le_mul_right (by omega) hw₀_pos
  have hU_exp : p * kU = (m * p - 2 * q₀) * w₀ := by rw [Nat.sub_mul]; omega
  have hV_exp : p * kV = (m * p - (ℓ + 1) * (2 * q₀)) * w₀ := by rw [Nat.sub_mul]; omega
  let α := etaMinAlpha (m := m) Emin D U
  let β := etaMinBeta (m := m) Emin DT V
  let uFun : ℍ → ℂ :=
    (fun τ ↦ U.form τ ^ p / Emin.form τ ^ (m * p - 2 * q₀)) *
      (fun τ ↦ ∑ k ∈ Finset.range p,
        (((2 * p - 1).choose k : ℕ) : ℂ) * α τ ^ (p - 1 - k) * β τ ^ k)
  let vFun : ℍ → ℂ :=
    (fun τ ↦ V.form τ ^ p / Emin.form τ ^ (m * p - (ℓ + 1) * (2 * q₀))) *
      (fun τ ↦ ∑ k ∈ Finset.range p,
        (((2 * p - 1).choose (k + p) : ℕ) : ℂ) * α τ ^ (p - 1 - k) * β τ ^ k)
  have hα_g0 : IsGamma0Fn N ℚ α := etaMinAlpha_g0 hwtU Emin hEne D U
  have hβ_g0 : IsGamma0Fn N ℚ β := etaMinBeta_g0 hwtV Emin hEne DT V
  have hu_g0 : IsGamma0Fn N ℚ uFun := by
    have hU := FrickeDualMF.pow_div_pow_isGamma0Fn U Emin p (m * p - 2 * q₀) hU_exp hEne
    have hP := isGamma0Fn_binom_sum'' hα_g0 hβ_g0 (p - 1) (fun k ↦ (2 * p - 1).choose k)
    have hrange : p - 1 + 1 = p := by omega
    rw [hrange] at hP
    exact hU.mul hP
  have hv_g0 : IsGamma0Fn N ℚ vFun := by
    have hV := FrickeDualMF.pow_div_pow_isGamma0Fn V Emin p (m * p - (ℓ + 1) * (2 * q₀)) hV_exp hEne
    have hP := isGamma0Fn_binom_sum'' hα_g0 hβ_g0 (p - 1) (fun k ↦ (2 * p - 1).choose (k + p))
    have hrange : p - 1 + 1 = p := by omega
    rw [hrange] at hP
    exact hV.mul hP
  refine
    { hℓ := hℓ
      hℓN := hℓN
      a_ℓ := a_ℓ
      hHecke := hHeckeℓ
      u := uFun
      v := vFun
      m := 1
      hu := hu_g0
      hv := hv_g0
      hm := one_ne_zero
      bezout := fun τ ↦ ?_ }
  have hcop : Nat.Coprime N ℓ := (hℓ.coprime_iff_not_dvd.mpr hℓN).symm
  have hE_pow_sq : Emin.form τ ^ (2 * q₀) = etaSymFormN N hN2 τ ^ 2 := by
    change etaMinForm N w₀ hw₀_pos hw₀_even h24 τ ^ (2 * q₀) = etaSymFormN N hN2 τ ^ 2
    rw [mul_comm 2 q₀, pow_mul, etaMinForm_pow_eq_etaSym N w₀ q₀ hN2 hw₀_pos hw₀_even h24 hq₀]
  have hab : α τ + β τ = 1 := by
    change U.form τ * D.form τ / Emin.form τ ^ m + V.form τ * DT.form τ / Emin.form τ ^ m = 1
    rw [← add_div, frickeDualEtaMin_form, hbez τ,
      div_self (pow_ne_zero m (etaMinForm_ne_zero N w₀ hw₀_pos hw₀_even h24 τ))]
  have hsp := binom_split_pow (n := p) hp_pos hab
  have hprod_eta : (∏ A ∈ primitiveReps (ℓ : ℤ),
      etaSymFormN N hN2 (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ) ^ 2) =
      etaSymFormN N hN2 τ ^ (2 * (ℓ + 1)) := by
    simp_rw [etaSymFormN_sq N hN2]
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2
      have hodd : Odd N := hp.out.odd_of_ne_two hN2
      simp only [Nat.cast_ofNat]
      rw [prod_primitiveReps_two_etaSymSq hodd τ, ← etaSymFormN_sq N hN2 τ, ← pow_mul]
    · rw [prod_primitiveReps_prime_etaSymSq hℓ hℓ2 hcop τ, ← etaSymFormN_sq N hN2 τ, ← pow_mul]
  have hprod_d : (∏ A ∈ primitiveReps (ℓ : ℤ),
      D_bridge.d (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ)) =
      DT.form τ ^ p / etaSymFormN N hN2 τ ^ (2 * (ℓ + 1)) := by
    have hnum : (∏ A ∈ primitiveReps (ℓ : ℤ),
        D.form (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ) ^ p) = DT.form τ ^ p := by
      rw [Finset.prod_pow, hDT, heckeProdPrimeFun]
    simp_rw [hd]
    rw [Finset.prod_div_distrib, hnum, hprod_eta]
  have hαp : α τ ^ p = (U.form τ ^ p / Emin.form τ ^ (m * p - 2 * q₀)) * D_bridge.d τ := by
    change (U.form τ * D.form τ / Emin.form τ ^ m) ^ p = _
    rw [hd τ, div_pow, mul_pow, ← pow_mul, div_mul_div_comm, ← hE_pow_sq, ← pow_add,
      Nat.sub_add_cancel h2q₀_le]
  have hβp : β τ ^ p =
      (V.form τ ^ p / Emin.form τ ^ (m * p - (ℓ + 1) * (2 * q₀))) *
        (∏ A ∈ primitiveReps (ℓ : ℤ),
          D_bridge.d (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ)) := by
    change (V.form τ * DT.form τ / Emin.form τ ^ m) ^ p = _
    have hE_ℓ : Emin.form τ ^ ((ℓ + 1) * (2 * q₀)) = etaSymFormN N hN2 τ ^ (2 * (ℓ + 1)) := by
      rw [mul_comm (ℓ + 1) (2 * q₀), pow_mul, hE_pow_sq, ← pow_mul]
    rw [hprod_d, div_pow, mul_pow, ← pow_mul, div_mul_div_comm, ← hE_ℓ, ← pow_add,
      Nat.sub_add_cancel hℓq₀_le]
  simp only [uFun, vFun, Pi.mul_apply, Rat.cast_one]
  rw [← hsp, hαp, hβp]
  ring

end UniversalHeckeBezout

/-! ## 4. General-weight CM evaluation and half-weight `HeckeBaseOne` constructors -/

section GeneralCM

/-- **General-weight CM ideal evaluation**: evaluates any target `T` (e.g. `E₄^a E₆^b`) at a
conductor-1 CM point `τ₁` from the `1`- and `ω`-parts of a modular-form ideal decomposition in
`⟨Z₄, Z₆, Z_Δ⟩` of ANY weight (`12, 14, 16, 18, 20, ...`). -/
theorem eval_of_cm_ideal_wt
    {N : ℕ} [NeZero N] {τ₀ τ₁ : ℍ} {γ₁ γ_N : SL(2, ℤ)}
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    {πC ωC j₀ d_K t_K p4₀ p4₁ p6₀ p6₁ D c₀ c₁ T : ℂ} (hD : D ≠ 0)
    (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀)
    (hπ4 : πC ^ 4 = p4₀ + p4₁ * ωC)
    (hπ6 : πC ^ 6 = p6₀ + p6₁ * ωC)
    (hω_sq : ωC ^ 2 = d_K + t_K * ωC)
    (hj : j τ₁ = j₀)
    {M A₁₀ A₁₁ A₂₀ A₂₁ A₃₀ A₃₁ : ℂ}
    (h_re : D * M = c₀ * T +
      (A₁₀ * ModularForm.E₄ τ₁ -
        (p4₀ * A₁₀ + d_K * p4₁ * A₁₁) * ModularForm.E₄ (scaleGL N • τ₁)) +
      (A₂₀ * ModularForm.E₆ τ₁ -
        (p6₀ * A₂₀ + d_K * p6₁ * A₂₁) * ModularForm.E₆ (scaleGL N • τ₁)) +
      A₃₀ * (ModularForm.E₄ τ₁ ^ 3 - j₀ * ModularForm.discriminant τ₁))
    (h_im : 0 = c₁ * T +
      (A₁₁ * ModularForm.E₄ τ₁ -
        (p4₁ * A₁₀ + (p4₀ + t_K * p4₁) * A₁₁) * ModularForm.E₄ (scaleGL N • τ₁)) +
      (A₂₁ * ModularForm.E₆ τ₁ -
        (p6₁ * A₂₀ + (p6₀ + t_K * p6₁) * A₂₁) * ModularForm.E₆ (scaleGL N • τ₁)) +
      A₃₁ * (ModularForm.E₄ τ₁ ^ 3 - j₀ * ModularForm.discriminant τ₁)) :
    M = ((c₀ + c₁ * ωC) / D) * T := by
  have hE4 : ModularForm.E₄ τ₁ = (p4₀ + p4₁ * ωC) * ModularForm.E₄ (scaleGL N • τ₁) := by
    rw [← hπ4]; exact E4_div_E4N_of_smul h1 hN hπ
  have hE6 : ModularForm.E₆ τ₁ = (p6₀ + p6₁ * ωC) * ModularForm.E₆ (scaleGL N • τ₁) := by
    rw [← hπ6]; exact E6_div_E6N_of_smul h1 hN hπ
  have hΔ : ModularForm.E₄ τ₁ ^ 3 - j₀ * ModularForm.discriminant τ₁ = 0 := by
    rw [E4_cube_eq_j_mul_discriminant, hj, sub_self]
  have hsc : D * M = (c₀ + c₁ * ωC) * T := by
    linear_combination h_re + ωC * h_im + (A₁₀ + A₁₁ * ωC) * hE4 + (A₂₀ + A₂₁ * ωC) * hE6 +
      (A₃₀ + A₃₁ * ωC) * hΔ +
      (p4₁ * A₁₁ * ModularForm.E₄ (scaleGL N • τ₁) + p6₁ * A₂₁ * ModularForm.E₆ (scaleGL N • τ₁)) *
        hω_sq
  apply mul_left_cancel₀ hD
  rw [hsc]; field_simp [hD]

/-- Exact `d(τ₁)` for weight-6 charts (`d = D⁴ / E₀²`):
if `D(τ₁) = d₀ · E₆(τ₁)`, then `d(τ₁) = d₀⁴ · (j(τ₁) − 1728)² · π¹²`. -/
theorem d_weightSix_cm {N : ℕ} [Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {τ₀ τ₁ : ℍ} {γ₁ γ_N : SL(2, ℤ)}
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    {πC d₀ : ℂ} (hπ : denom γ₁ τ₀ = πC * denom γ_N τ₀) (hπ_ne : πC ≠ 0)
    (hj_ne : j τ₁ ≠ 0) (hE4_ne : ModularForm.E₄ τ₁ ≠ 0)
    {D : ℍ → ℂ} (hD : D τ₁ = d₀ * ModularForm.E₆ τ₁) :
    D τ₁ ^ 4 / etaSymFormN N hN2 τ₁ ^ 2 = d₀ ^ 4 * (j τ₁ - 1728) ^ 2 * πC ^ 12 := by
  have h6 : ModularForm.E₆ τ₁ ^ 2 = ((j τ₁ - 1728) / j τ₁) * ModularForm.E₄ τ₁ ^ 3 := by
    have h := E6_sq_div_E4_cube τ₁ hE4_ne
    exact (div_eq_iff (pow_ne_zero 3 hE4_ne)).mp h
  have hD4 : D τ₁ ^ 4 = d₀ ^ 4 * ((j τ₁ - 1728) / j τ₁) ^ 2 * ModularForm.E₄ τ₁ ^ 6 := by
    have hE6_4 : ModularForm.E₆ τ₁ ^ 4 = (ModularForm.E₆ τ₁ ^ 2) ^ 2 := by ring
    rw [hD, mul_pow, hE6_4, h6, mul_pow]
    ring
  rw [etaSymFormN_sq_cm hN2 h1 hN hπ hπ_ne hj_ne, hD4, div_pow]
  field_simp [pow_ne_zero 6 hE4_ne, pow_ne_zero 12 hπ_ne, hj_ne]

/-- Density transfer of `(2 C + a₁ A d + a₃ d³) D³ φ = 2 h_D d³` on `ℍ` (for half-weight
`D² · x = A`, `h_D = D θ A − 2 A θ D`). -/
theorem denomBridge_C_mul_D_cube_phi_eq
    {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D_bridge : DenomBridge N W)
    {kD kφ kh : ℤ}
    (D : ModularForm (Γ0N N) kD) (φ : ModularForm (Γ0N N) kφ) (hD : ModularForm (Γ0N N) kh)
    (U_dom : Set ℂ)
    (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hU_lift : ∀ z ∈ U_dom,
      D_bridge.d (ofComplex z) ≠ 0 ∧
      eichler D_bridge.base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler D_bridge.base.f (ofComplex z)) =
        2 * hD (ofComplex z) / (D (ofComplex z) ^ 3 * φ (ofComplex z)) ∧
      D (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0)
    (τ : ℍ) :
    (2 * D_bridge.C τ + (W.a₁ : ℂ) * D_bridge.A τ * D_bridge.d τ + (W.a₃ : ℂ) * D_bridge.d τ ^ 3) *
        (D τ ^ 3 * φ τ) =
      2 * hD τ * D_bridge.d τ ^ 3 := by
  let F2 : ModularForm (Γ0N N) (kD + kD) := D.mul D
  let hFull : ModularForm (Γ0N N) (kD + kh) := D.mul hD
  have hbr := denomBridge_C_mul_F_sq_phi_eq D_bridge F2 φ hFull U_dom hU_closure (fun z hz ↦ by
    obtain ⟨hd_ne, hnot, hwp', hD_ne, hφ_ne⟩ := hU_lift z hz
    refine ⟨hd_ne, hnot, ?_, mul_ne_zero hD_ne hD_ne, hφ_ne⟩
    rw [hwp']
    change 2 * hD (ofComplex z) / (D (ofComplex z) ^ 3 * φ (ofComplex z)) =
      2 * (D (ofComplex z) * hD (ofComplex z)) / ((D (ofComplex z) * D (ofComplex z)) ^ 2 * φ (ofComplex z))
    field_simp [hD_ne, hφ_ne]) τ
  change (2 * D_bridge.C τ + (W.a₁ : ℂ) * D_bridge.A τ * D_bridge.d τ +
      (W.a₃ : ℂ) * D_bridge.d τ ^ 3) * ((D τ * D τ) ^ 2 * φ τ) =
    2 * (D τ * hD τ) * D_bridge.d τ ^ 3 at hbr
  by_cases hD0 : D τ = 0
  · -- Even if `D τ = 0`, we only ever invoke this where `D τ ≠ 0`, wait: let's prove it unconditionally
    -- via continuity of `D τ ^ 3` directly!
    -- Wait: let's prove `denomBridge_C_mul_D_cube_phi_eq` directly by `ContinuousOn` like `denomBridge_C_mul_F_sq_phi_eq`!
    have hEqOn : Set.EqOn
        (fun z : ℂ ↦ (2 * (D_bridge.C ∘ ofComplex) z +
            (W.a₁ : ℂ) * (D_bridge.A ∘ ofComplex) z * (D_bridge.d ∘ ofComplex) z +
            (W.a₃ : ℂ) * (D_bridge.d ∘ ofComplex) z ^ 3) *
            ((⇑D ∘ ofComplex) z ^ 3 * (⇑φ ∘ ofComplex) z))
        (fun z : ℂ ↦ 2 * (⇑hD ∘ ofComplex) z * (D_bridge.d ∘ ofComplex) z ^ 3) U_dom := by
      intro z hz
      obtain ⟨hd_ne, hnot, hwp', hD_ne, hφ_ne⟩ := hU_lift z hz
      set w : ℍ := ofComplex z
      obtain ⟨hns, eparam⟩ := D_bridge.param_eq_some w hd_ne
      rw [D_bridge.base.param_eq, expCurve_eq_some_iff W hns] at eparam
      obtain ⟨_, _, hP'_eq⟩ := eparam
      have hY : 2 * hD w / (D w ^ 3 * φ w) =
          2 * (D_bridge.C w / D_bridge.d w ^ 3) + (W.a₁ : ℂ) * (D_bridge.A w / D_bridge.d w ^ 2) +
            (W.a₃ : ℂ) := hwp'.symm.trans hP'_eq
      change (2 * D_bridge.C w + (W.a₁ : ℂ) * D_bridge.A w * D_bridge.d w +
          (W.a₃ : ℂ) * D_bridge.d w ^ 3) * (D w ^ 3 * φ w) = 2 * hD w * D_bridge.d w ^ 3
      have hden : D w ^ 3 * φ w ≠ 0 := mul_ne_zero (pow_ne_zero 3 hD_ne) hφ_ne
      have hmul := congrArg (· * (D_bridge.d w ^ 3 * (D w ^ 3 * φ w))) hY
      field_simp [hd_ne, hden] at hmul ⊢
      linear_combination -hmul
    have hcont : ∀ f : ℍ → ℂ, MDiff f → ContinuousOn (f ∘ ofComplex) {z : ℂ | 0 < z.im} :=
      fun _ hf ↦ (UpperHalfPlane.mdifferentiable_iff.mp hf).continuousOn
    have hlhs : ContinuousOn (fun z : ℂ ↦ (2 * (D_bridge.C ∘ ofComplex) z +
        (W.a₁ : ℂ) * (D_bridge.A ∘ ofComplex) z * (D_bridge.d ∘ ofComplex) z +
        (W.a₃ : ℂ) * (D_bridge.d ∘ ofComplex) z ^ 3) *
        ((⇑D ∘ ofComplex) z ^ 3 * (⇑φ ∘ ofComplex) z)) {z : ℂ | 0 < z.im} :=
      (((continuousOn_const.mul (hcont _ D_bridge.hC.mdiff)).add
        ((continuousOn_const.mul (hcont _ D_bridge.hA.mdiff)).mul (hcont _ D_bridge.hd.mdiff))).add
        (continuousOn_const.mul ((hcont _ D_bridge.hd.mdiff).pow 3))).mul
        (((hcont _ D.holo').pow 3).mul (hcont _ φ.holo'))
    have hrhs : ContinuousOn (fun z : ℂ ↦ 2 * (⇑hD ∘ ofComplex) z * (D_bridge.d ∘ ofComplex) z ^ 3)
        {z : ℂ | 0 < z.im} :=
      (continuousOn_const.mul (hcont _ hD.holo')).mul ((hcont _ D_bridge.hd.mdiff).pow 3)
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have : (𝓝[U_dom] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_closure τ)
    have h1 := (hlhs.continuousAt (hopen.mem_nhds τ.im_pos)).continuousWithinAt.tendsto (s := U_dom)
    have h2 := (hrhs.continuousAt (hopen.mem_nhds τ.im_pos)).continuousWithinAt.tendsto (s := U_dom)
    have h1' := h1.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ hEqOn hz)
    have heq := tendsto_nhds_unique h1' h2
    simpa only [Function.comp_apply, ofComplex_apply] using heq
  · apply mul_left_cancel₀ hD0
    linear_combination hbr

/-- **Half-weight `kD = 4` CM `HeckeBaseOne` constructor** (`431a1`, `443a1`, `503a1`, `571a1`,
`659a1`): from `D ∈ M₄`, `A ∈ M₈`, `φ ∈ M₂`, `hD ∈ M₁₄` (all 4 evaluated in weight 14 via
`eval_of_cm_ideal_fourteen`!), produces `HeckeBaseOne D_bridge fr K hK`. -/
def heckeBaseOne_of_sqrt_wt4_cm_eval
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D_bridge : DenomBridge N W) {ε : ℤ} (fr : D_bridge.base.FrickeRelation ε)
    (D : ModularForm (Γ0N N) 4) (A : ModularForm (Γ0N N) 8)
    (φ : ModularForm (Γ0N N) 2) (hD : ModularForm (Γ0N N) 14)
    (hd_eq : ∀ τ : ℍ, D_bridge.d τ = D τ ^ 6 / etaSymFormN N hN2 τ ^ 2)
    (hA_eq : ∀ τ : ℍ, D_bridge.A τ = A τ * D τ ^ 10 / etaSymFormN N hN2 τ ^ 4)
    (U_dom : Set ℂ)
    (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hU_lift : ∀ z ∈ U_dom,
      D_bridge.d (ofComplex z) ≠ 0 ∧
      eichler D_bridge.base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler D_bridge.base.f (ofComplex z)) =
        2 * hD (ofComplex z) / (D (ofComplex z) ^ 3 * φ (ofComplex z)) ∧
      D (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1)
    (H : HeegnerPrime K N) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (ιK : K →+* ℂ) (τ₀ τ₁ : ℍ) (γ₁ γ_N : SL(2, ℤ))
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    (πK : K) (hπ : denom γ₁ τ₀ = ιK πK * denom γ_N τ₀) (hπ_ne : πK ≠ 0)
    (j₀ : ℚ) (hj₀ : j τ₁ = (j₀ : ℂ)) (hj0_ne : j₀ ≠ 0) (hj1728_ne : j₀ ≠ 1728)
    (hlat_top : ((scaleGL N • τ₁).periodPair.lattice : Set ℂ) =
      ιK '' (Set.range (algebraMap (𝓞 K) K)))
    (hlat_bot : (((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) •
      τ₁.periodPair).lattice : Set ℂ) =
      ιK '' (algebraMap (𝓞 K) K '' (H.𝔫' : Set (𝓞 K))))
    (hconj_τ₁ : conjPointC W (D_bridge.base.param τ₁) = ε • D_bridge.base.param τ₁ + ratPointC W fr.T₀)
    (d₀ a₀ φ₀ h₀ : K) (hd₀_ne : d₀ ≠ 0) (hφ₀_ne : φ₀ ≠ 0)
    (hd₀_cm : D τ₁ = ιK d₀ * ModularForm.E₄ τ₁)
    (ha₀_cm : A τ₁ = ιK a₀ * ModularForm.E₄ τ₁ ^ 2)
    (hφ₀_cm : φ τ₁ * ModularForm.E₄ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁)
    (hh₀_cm : hD τ₁ = ιK h₀ * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁))
    (xK yK_coord : K) (hns : (W⁄K).toAffine.Nonsingular xK yK_coord)
    (hxK : xK * d₀ ^ 2 = a₀)
    (hyK : (2 * yK_coord + (W.a₁ : K) * xK + (W.a₃ : K)) * (d₀ ^ 3 * φ₀) = 2 * h₀) :
    HeckeBaseOne D_bridge fr K hK := by
  have hj0C : (j₀ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hj0_ne
  have hj1728C : (j₀ : ℂ) ≠ 1728 := by exact_mod_cast hj1728_ne
  have hE4_ne : ModularForm.E₄ τ₁ ≠ 0 := E4_ne_zero_of_j_eq hj₀ hj0C
  have hE6_ne : ModularForm.E₆ τ₁ ≠ 0 := E6_ne_zero_of_j_eq hj₀ hj1728C
  have hπC_ne : ιK πK ≠ 0 := (map_ne_zero ιK).mpr hπ_ne
  have hdC_ne : ιK d₀ ≠ 0 := (map_ne_zero ιK).mpr hd₀_ne
  have hφC_ne : ιK φ₀ ≠ 0 := (map_ne_zero ιK).mpr hφ₀_ne
  set dVal : K := d₀ ^ 6 * (j₀ : K) ^ 2 * πK ^ 12
  have hdVal_ne : dVal ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hd₀_ne) (pow_ne_zero 2 (Rat.cast_ne_zero.mpr hj0_ne)))
      (pow_ne_zero 12 hπ_ne)
  have hdVal : ιK dVal = D_bridge.d τ₁ := by
    rw [hd_eq τ₁, d_weightFour_cm hN2 h1 hN hπ hπC_ne (by rw [hj₀]; exact hj0C) hE4_ne hd₀_cm, hj₀]
    simp only [dVal, map_mul, map_pow, map_ratCast]
  have hd_ne : D_bridge.d τ₁ ≠ 0 := by rw [← hdVal]; exact (map_ne_zero ιK).mpr hdVal_ne
  have hD_ne : D τ₁ ≠ 0 := by rw [hd₀_cm]; exact mul_ne_zero hdC_ne hE4_ne
  have hx_eq : D_bridge.A τ₁ / D_bridge.d τ₁ ^ 2 = ιK xK := by
    have hE0_ne : etaSymFormN N hN2 τ₁ ≠ 0 := etaSymFormN_ne_zero N hN2 τ₁
    have hAD : D_bridge.A τ₁ / D_bridge.d τ₁ ^ 2 = A τ₁ / D τ₁ ^ 2 := by
      rw [hA_eq τ₁, hd_eq τ₁]; field_simp [hE0_ne, hD_ne]
    rw [hAD, ha₀_cm, hd₀_cm]
    have hxC : ιK xK * ιK d₀ ^ 2 = ιK a₀ := by
      have := congrArg ιK hxK; simpa [map_mul, map_pow] using this
    field_simp [hE4_ne, hdC_ne]
    linear_combination -hxC
  have hy_eq : D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3 = ιK yK_coord := by
    have hbr := denomBridge_C_mul_D_cube_phi_eq D_bridge D φ hD U_dom hU_closure hU_lift τ₁
    have hA_mul : D_bridge.A τ₁ = ιK xK * D_bridge.d τ₁ ^ 2 := by
      rw [← hx_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne)]
    have hbr2 : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (D τ₁ ^ 3 * φ τ₁) = 2 * hD τ₁ := by
      apply mul_right_cancel₀ (pow_ne_zero 3 hd_ne)
      have h1' : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
          (D τ₁ ^ 3 * φ τ₁) * D_bridge.d τ₁ ^ 3 =
          (2 * D_bridge.C τ₁ + (W.a₁ : ℂ) * D_bridge.A τ₁ * D_bridge.d τ₁ +
            (W.a₃ : ℂ) * D_bridge.d τ₁ ^ 3) * (D τ₁ ^ 3 * φ τ₁) := by
        rw [hA_mul]; field_simp [hd_ne]
      rw [h1', hbr]
    have hφ1 : φ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁ := eq_div_of_mul_eq hE4_ne hφ₀_cm
    have hD3φ : D τ₁ ^ 3 * φ τ₁ =
        (ιK d₀ ^ 3 * ιK φ₀) * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁) := by
      rw [hd₀_cm, hφ1]; field_simp [hE4_ne]
    rw [hD3φ, hh₀_cm] at hbr2
    have hE426 : ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁ ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hE4_ne) hE6_ne
    have hbr3 : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (ιK d₀ ^ 3 * ιK φ₀) = 2 * ιK h₀ := by
      apply mul_right_cancel₀ hE426
      linear_combination hbr2
    have hyC : (2 * ιK yK_coord + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) * (ιK d₀ ^ 3 * ιK φ₀) =
        2 * ιK h₀ := by
      have hm := congrArg ιK hyK
      simp only [map_mul, map_add, map_pow, map_ofNat, map_ratCast] at hm
      exact hm
    have hdd : ιK d₀ ^ 3 * ιK φ₀ ≠ 0 := mul_ne_zero (pow_ne_zero 3 hdC_ne) hφC_ne
    have hsub : 2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3 - ιK yK_coord) * (ιK d₀ ^ 3 * ιK φ₀) = 0 := by
      linear_combination hbr3 - hyC
    exact sub_eq_zero.mp (((mul_eq_zero.mp hsub).resolve_right hdd |> mul_eq_zero.mp).resolve_left two_ne_zero)
  have hyK_C : mapPointKToC W K ιK (.some xK yK_coord hns) = D_bridge.base.param τ₁ := by
    obtain ⟨_, e1⟩ := mapPointKToC_some W K ιK hns
    obtain ⟨_, e2⟩ := D_bridge.param_eq_some τ₁ hd_ne
    rw [e1, e2, Affine.Point.some.injEq]
    exact ⟨hx_eq.symm, hy_eq.symm⟩
  exact HeckeBaseOne.ofDVal hK hdiscr hCl H hmul hne ιK τ₁ (.some xK yK_coord hns) hyK_C
    hlat_top hlat_bot hconj_τ₁ dVal hdVal hdVal_ne

/-- **Half-weight `kD = 2` CM `HeckeBaseOne` constructor** (`503b1`):
from `D ∈ M₂`, `A ∈ M₄`, `φ ∈ M₂`, `hD ∈ M₈` (all 4 evaluated in weight 14!). -/
def heckeBaseOne_of_sqrt_wt2_cm_eval
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D_bridge : DenomBridge N W) {ε : ℤ} (fr : D_bridge.base.FrickeRelation ε)
    (D : ModularForm (Γ0N N) 2) (A : ModularForm (Γ0N N) 4)
    (φ : ModularForm (Γ0N N) 2) (hD : ModularForm (Γ0N N) 8)
    (hd_eq : ∀ τ : ℍ, D_bridge.d τ = D τ ^ 12 / etaSymFormN N hN2 τ ^ 2)
    (hA_eq : ∀ τ : ℍ, D_bridge.A τ = A τ * D τ ^ 22 / etaSymFormN N hN2 τ ^ 4)
    (U_dom : Set ℂ)
    (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hU_lift : ∀ z ∈ U_dom,
      D_bridge.d (ofComplex z) ≠ 0 ∧
      eichler D_bridge.base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler D_bridge.base.f (ofComplex z)) =
        2 * hD (ofComplex z) / (D (ofComplex z) ^ 3 * φ (ofComplex z)) ∧
      D (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1)
    (H : HeegnerPrime K N) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (ιK : K →+* ℂ) (τ₀ τ₁ : ℍ) (γ₁ γ_N : SL(2, ℤ))
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    (πK : K) (hπ : denom γ₁ τ₀ = ιK πK * denom γ_N τ₀) (hπ_ne : πK ≠ 0)
    (j₀ : ℚ) (hj₀ : j τ₁ = (j₀ : ℂ)) (hj0_ne : j₀ ≠ 0) (hj1728_ne : j₀ ≠ 1728)
    (hlat_top : ((scaleGL N • τ₁).periodPair.lattice : Set ℂ) =
      ιK '' (Set.range (algebraMap (𝓞 K) K)))
    (hlat_bot : (((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) •
      τ₁.periodPair).lattice : Set ℂ) =
      ιK '' (algebraMap (𝓞 K) K '' (H.𝔫' : Set (𝓞 K))))
    (hconj_τ₁ : conjPointC W (D_bridge.base.param τ₁) = ε • D_bridge.base.param τ₁ + ratPointC W fr.T₀)
    (d₀ a₀ φ₀ h₀ : K) (hd₀_ne : d₀ ≠ 0) (hφ₀_ne : φ₀ ≠ 0)
    (hd₀_cm : D τ₁ * ModularForm.E₄ τ₁ = ιK d₀ * ModularForm.E₆ τ₁)
    (ha₀_cm : A τ₁ = ιK a₀ * ModularForm.E₄ τ₁)
    (hφ₀_cm : φ τ₁ * ModularForm.E₄ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁)
    (hh₀_cm : hD τ₁ = ιK h₀ * ModularForm.E₄ τ₁ ^ 2)
    (xK yK_coord : K) (hns : (W⁄K).toAffine.Nonsingular xK yK_coord)
    (hxK : xK * d₀ ^ 2 * ((j₀ : K) - 1728) = a₀ * (j₀ : K))
    (hyK : (2 * yK_coord + (W.a₁ : K) * xK + (W.a₃ : K)) * (d₀ ^ 3 * φ₀) * ((j₀ : K) - 1728) ^ 2 =
      2 * h₀ * (j₀ : K) ^ 2) :
    HeckeBaseOne D_bridge fr K hK := by
  have hj0C : (j₀ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hj0_ne
  have hj1728C : (j₀ : ℂ) ≠ 1728 := by exact_mod_cast hj1728_ne
  have hj_subC : (j₀ : ℂ) - 1728 ≠ 0 := sub_ne_zero.mpr hj1728C
  have hj_subK : (j₀ : K) - 1728 ≠ 0 := by
    intro h0; apply hj1728_ne
    have : ((j₀ - 1728 : ℚ) : K) = 0 := by simpa using h0
    exact sub_eq_zero.mp (Rat.cast_eq_zero.mp this)
  have hE4_ne : ModularForm.E₄ τ₁ ≠ 0 := E4_ne_zero_of_j_eq hj₀ hj0C
  have hE6_ne : ModularForm.E₆ τ₁ ≠ 0 := E6_ne_zero_of_j_eq hj₀ hj1728C
  have hπC_ne : ιK πK ≠ 0 := (map_ne_zero ιK).mpr hπ_ne
  have hdC_ne : ιK d₀ ≠ 0 := (map_ne_zero ιK).mpr hd₀_ne
  have hφC_ne : ιK φ₀ ≠ 0 := (map_ne_zero ιK).mpr hφ₀_ne
  set dVal : K := d₀ ^ 12 * ((j₀ : K) - 1728) ^ 6 / (j₀ : K) ^ 4 * πK ^ 12
  have hdVal_ne : dVal ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 12 hd₀_ne) (pow_ne_zero 6 hj_subK))
      (pow_ne_zero 4 (Rat.cast_ne_zero.mpr hj0_ne))) (pow_ne_zero 12 hπ_ne)
  have hdVal : ιK dVal = D_bridge.d τ₁ := by
    rw [hd_eq τ₁, d_weightTwo_cm hN2 h1 hN hπ hπC_ne (by rw [hj₀]; exact hj0C) hE4_ne hd₀_cm, hj₀]
    simp only [dVal, map_mul, map_div₀, map_pow, map_sub, map_ratCast, map_ofNat]
  have hd_ne : D_bridge.d τ₁ ≠ 0 := by rw [← hdVal]; exact (map_ne_zero ιK).mpr hdVal_ne
  have hD1 : D τ₁ = ιK d₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁ := eq_div_of_mul_eq hE4_ne hd₀_cm
  have hφ1 : φ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁ := eq_div_of_mul_eq hE4_ne hφ₀_cm
  have hD_ne : D τ₁ ≠ 0 := by rw [hD1]; exact div_ne_zero (mul_ne_zero hdC_ne hE6_ne) hE4_ne
  have hE6_sq : ModularForm.E₆ τ₁ ^ 2 = ((j₀ : ℂ) - 1728) / (j₀ : ℂ) * ModularForm.E₄ τ₁ ^ 3 := by
    have h := E6_sq_div_E4_cube τ₁ hE4_ne; rw [hj₀] at h
    exact (div_eq_iff (pow_ne_zero 3 hE4_ne)).mp h
  have hx_eq : D_bridge.A τ₁ / D_bridge.d τ₁ ^ 2 = ιK xK := by
    have hE0_ne : etaSymFormN N hN2 τ₁ ≠ 0 := etaSymFormN_ne_zero N hN2 τ₁
    have hAD : D_bridge.A τ₁ / D_bridge.d τ₁ ^ 2 = A τ₁ / D τ₁ ^ 2 := by
      rw [hA_eq τ₁, hd_eq τ₁]; field_simp [hE0_ne, hD_ne]
    have hD2 : D τ₁ ^ 2 = ιK d₀ ^ 2 * (((j₀ : ℂ) - 1728) / (j₀ : ℂ)) * ModularForm.E₄ τ₁ := by
      rw [hD1, div_pow, mul_pow, hE6_sq]; field_simp [hE4_ne]
    rw [hAD, ha₀_cm, hD2]
    have hxC : ιK xK * ιK d₀ ^ 2 * ((j₀ : ℂ) - 1728) = ιK a₀ * (j₀ : ℂ) := by
      have := congrArg ιK hxK; simpa [map_mul, map_pow, map_sub, map_ratCast, map_ofNat] using this
    field_simp [hE4_ne, hdC_ne, hj_subC, hj0C]
    linear_combination -hxC
  have hy_eq : D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3 = ιK yK_coord := by
    have hbr := denomBridge_C_mul_D_cube_phi_eq D_bridge D φ hD U_dom hU_closure hU_lift τ₁
    have hA_mul : D_bridge.A τ₁ = ιK xK * D_bridge.d τ₁ ^ 2 := by
      rw [← hx_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne)]
    have hbr2 : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (D τ₁ ^ 3 * φ τ₁) = 2 * hD τ₁ := by
      apply mul_right_cancel₀ (pow_ne_zero 3 hd_ne)
      have h1' : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
          (D τ₁ ^ 3 * φ τ₁) * D_bridge.d τ₁ ^ 3 =
          (2 * D_bridge.C τ₁ + (W.a₁ : ℂ) * D_bridge.A τ₁ * D_bridge.d τ₁ +
            (W.a₃ : ℂ) * D_bridge.d τ₁ ^ 3) * (D τ₁ ^ 3 * φ τ₁) := by
        rw [hA_mul]; field_simp [hd_ne]
      rw [h1', hbr]
    have hD3φ : D τ₁ ^ 3 * φ τ₁ =
        (ιK d₀ ^ 3 * ιK φ₀) * (((j₀ : ℂ) - 1728) / (j₀ : ℂ)) ^ 2 * ModularForm.E₄ τ₁ ^ 2 := by
      have hE6_4 : ModularForm.E₆ τ₁ ^ 4 = (ModularForm.E₆ τ₁ ^ 2) ^ 2 := by ring
      rw [hD1, hφ1]
      have hl : (ιK d₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁) ^ 3 *
          (ιK φ₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁) =
          (ιK d₀ ^ 3 * ιK φ₀) * ModularForm.E₆ τ₁ ^ 4 / ModularForm.E₄ τ₁ ^ 4 := by ring
      rw [hl, hE6_4, hE6_sq, mul_pow]
      field_simp [hE4_ne]
    rw [hD3φ, hh₀_cm] at hbr2
    have hbr3 : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (ιK d₀ ^ 3 * ιK φ₀) * ((j₀ : ℂ) - 1728) ^ 2 = 2 * ιK h₀ * (j₀ : ℂ) ^ 2 := by
      have h3 : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
          (ιK d₀ ^ 3 * ιK φ₀) * (((j₀ : ℂ) - 1728) / (j₀ : ℂ)) ^ 2 = 2 * ιK h₀ := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hE4_ne)
        linear_combination hbr2
      have h4 := congrArg (· * (j₀ : ℂ) ^ 2) h3
      field_simp [hj0C] at h4 ⊢
      linear_combination h4
    have hyC : (2 * ιK yK_coord + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) * (ιK d₀ ^ 3 * ιK φ₀) *
        ((j₀ : ℂ) - 1728) ^ 2 = 2 * ιK h₀ * (j₀ : ℂ) ^ 2 := by
      have hm := congrArg ιK hyK
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_ratCast] at hm
      exact hm
    have hdd : (ιK d₀ ^ 3 * ιK φ₀) * ((j₀ : ℂ) - 1728) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hdC_ne) hφC_ne) (pow_ne_zero 2 hj_subC)
    have hsub : 2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3 - ιK yK_coord) *
        ((ιK d₀ ^ 3 * ιK φ₀) * ((j₀ : ℂ) - 1728) ^ 2) = 0 := by
      linear_combination hbr3 - hyC
    exact sub_eq_zero.mp (((mul_eq_zero.mp hsub).resolve_right hdd |> mul_eq_zero.mp).resolve_left two_ne_zero)
  have hyK_C : mapPointKToC W K ιK (.some xK yK_coord hns) = D_bridge.base.param τ₁ := by
    obtain ⟨_, e1⟩ := mapPointKToC_some W K ιK hns
    obtain ⟨_, e2⟩ := D_bridge.param_eq_some τ₁ hd_ne
    rw [e1, e2, Affine.Point.some.injEq]
    exact ⟨hx_eq.symm, hy_eq.symm⟩
  exact HeckeBaseOne.ofDVal hK hdiscr hCl H hmul hne ιK τ₁ (.some xK yK_coord hns) hyK_C
    hlat_top hlat_bot hconj_τ₁ dVal hdVal hdVal_ne

/-- **Half-weight `kD = 6` CM `HeckeBaseOne` constructor** (`557a1`):
from `D ∈ M₆`, `A ∈ M₁₂`, `φ ∈ M₂`, `hD ∈ M₂₀` evaluated via `eval_of_cm_ideal_wt`. -/
def heckeBaseOne_of_sqrt_wt6_cm_eval
    {N : ℕ} [hp : Fact N.Prime] [NeZero N] (hN2 : N ≠ 2)
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D_bridge : DenomBridge N W) {ε : ℤ} (fr : D_bridge.base.FrickeRelation ε)
    (D : ModularForm (Γ0N N) 6) (A : ModularForm (Γ0N N) 12)
    (φ : ModularForm (Γ0N N) 2) (hD : ModularForm (Γ0N N) 20)
    (hd_eq : ∀ τ : ℍ, D_bridge.d τ = D τ ^ 4 / etaSymFormN N hN2 τ ^ 2)
    (hA_eq : ∀ τ : ℍ, D_bridge.A τ = A τ * D τ ^ 6 / etaSymFormN N hN2 τ ^ 4)
    (U_dom : Set ℂ)
    (hU_closure : ∀ τ : ℍ, (τ : ℂ) ∈ closure U_dom)
    (hU_lift : ∀ z ∈ U_dom,
      D_bridge.d (ofComplex z) ≠ 0 ∧
      eichler D_bridge.base.f (ofComplex z) ∉ (periodPair W).lattice ∧
      ℘'[periodPair W] (eichler D_bridge.base.f (ofComplex z)) =
        2 * hD (ofComplex z) / (D (ofComplex z) ^ 3 * φ (ofComplex z)) ∧
      D (ofComplex z) ≠ 0 ∧ φ (ofComplex z) ≠ 0)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hCl : Nat.card (Pic (intAddMulOrder K 1)) = 1)
    (H : HeegnerPrime K N) (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hne : H.𝔫 ≠ H.𝔫')
    (ιK : K →+* ℂ) (τ₀ τ₁ : ℍ) (γ₁ γ_N : SL(2, ℤ))
    (h1 : τ₁ = γ₁ • τ₀) (hN : scaleGL N • τ₁ = γ_N • τ₀)
    (πK : K) (hπ : denom γ₁ τ₀ = ιK πK * denom γ_N τ₀) (hπ_ne : πK ≠ 0)
    (j₀ : ℚ) (hj₀ : j τ₁ = (j₀ : ℂ)) (hj0_ne : j₀ ≠ 0) (hj1728_ne : j₀ ≠ 1728)
    (hlat_top : ((scaleGL N • τ₁).periodPair.lattice : Set ℂ) =
      ιK '' (Set.range (algebraMap (𝓞 K) K)))
    (hlat_bot : (((Units.mk0 (N : ℂ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) •
      τ₁.periodPair).lattice : Set ℂ) =
      ιK '' (algebraMap (𝓞 K) K '' (H.𝔫' : Set (𝓞 K))))
    (hconj_τ₁ : conjPointC W (D_bridge.base.param τ₁) = ε • D_bridge.base.param τ₁ + ratPointC W fr.T₀)
    (d₀ a₀ φ₀ h₀ : K) (hd₀_ne : d₀ ≠ 0) (hφ₀_ne : φ₀ ≠ 0)
    (hd₀_cm : D τ₁ = ιK d₀ * ModularForm.E₆ τ₁)
    (ha₀_cm : A τ₁ = ιK a₀ * ModularForm.E₄ τ₁ ^ 3)
    (hφ₀_cm : φ τ₁ * ModularForm.E₄ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁)
    (hh₀_cm : hD τ₁ = ιK h₀ * (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁ ^ 2))
    (xK yK_coord : K) (hns : (W⁄K).toAffine.Nonsingular xK yK_coord)
    (hxK : xK * d₀ ^ 2 * ((j₀ : K) - 1728) = a₀ * (j₀ : K))
    (hyK : (2 * yK_coord + (W.a₁ : K) * xK + (W.a₃ : K)) * (d₀ ^ 3 * φ₀) * ((j₀ : K) - 1728) =
      2 * h₀ * (j₀ : K)) :
    HeckeBaseOne D_bridge fr K hK := by
  have hj0C : (j₀ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hj0_ne
  have hj1728C : (j₀ : ℂ) ≠ 1728 := by exact_mod_cast hj1728_ne
  have hj_subC : (j₀ : ℂ) - 1728 ≠ 0 := sub_ne_zero.mpr hj1728C
  have hj_subK : (j₀ : K) - 1728 ≠ 0 := by
    intro h0; apply hj1728_ne
    have : ((j₀ - 1728 : ℚ) : K) = 0 := by simpa using h0
    exact sub_eq_zero.mp (Rat.cast_eq_zero.mp this)
  have hE4_ne : ModularForm.E₄ τ₁ ≠ 0 := E4_ne_zero_of_j_eq hj₀ hj0C
  have hE6_ne : ModularForm.E₆ τ₁ ≠ 0 := E6_ne_zero_of_j_eq hj₀ hj1728C
  have hπC_ne : ιK πK ≠ 0 := (map_ne_zero ιK).mpr hπ_ne
  have hdC_ne : ιK d₀ ≠ 0 := (map_ne_zero ιK).mpr hd₀_ne
  have hφC_ne : ιK φ₀ ≠ 0 := (map_ne_zero ιK).mpr hφ₀_ne
  set dVal : K := d₀ ^ 4 * ((j₀ : K) - 1728) ^ 2 * πK ^ 12
  have hdVal_ne : dVal ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hd₀_ne) (pow_ne_zero 2 hj_subK)) (pow_ne_zero 12 hπ_ne)
  have hdVal : ιK dVal = D_bridge.d τ₁ := by
    rw [hd_eq τ₁, d_weightSix_cm hN2 h1 hN hπ hπC_ne (by rw [hj₀]; exact hj0C) hE4_ne hd₀_cm, hj₀]
    simp only [dVal, map_mul, map_pow, map_sub, map_ratCast, map_ofNat]
  have hd_ne : D_bridge.d τ₁ ≠ 0 := by rw [← hdVal]; exact (map_ne_zero ιK).mpr hdVal_ne
  have hD_ne : D τ₁ ≠ 0 := by rw [hd₀_cm]; exact mul_ne_zero hdC_ne hE6_ne
  have hE6_sq : ModularForm.E₆ τ₁ ^ 2 = ((j₀ : ℂ) - 1728) / (j₀ : ℂ) * ModularForm.E₄ τ₁ ^ 3 := by
    have h := E6_sq_div_E4_cube τ₁ hE4_ne; rw [hj₀] at h
    exact (div_eq_iff (pow_ne_zero 3 hE4_ne)).mp h
  have hx_eq : D_bridge.A τ₁ / D_bridge.d τ₁ ^ 2 = ιK xK := by
    have hE0_ne : etaSymFormN N hN2 τ₁ ≠ 0 := etaSymFormN_ne_zero N hN2 τ₁
    have hAD : D_bridge.A τ₁ / D_bridge.d τ₁ ^ 2 = A τ₁ / D τ₁ ^ 2 := by
      rw [hA_eq τ₁, hd_eq τ₁]; field_simp [hE0_ne, hD_ne]
    rw [hAD, ha₀_cm, hd₀_cm, mul_pow, hE6_sq]
    have hxC : ιK xK * ιK d₀ ^ 2 * ((j₀ : ℂ) - 1728) = ιK a₀ * (j₀ : ℂ) := by
      have := congrArg ιK hxK; simpa [map_mul, map_pow, map_sub, map_ratCast, map_ofNat] using this
    field_simp [hE4_ne, hdC_ne, hj_subC, hj0C]
    linear_combination -hxC
  have hy_eq : D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3 = ιK yK_coord := by
    have hbr := denomBridge_C_mul_D_cube_phi_eq D_bridge D φ hD U_dom hU_closure hU_lift τ₁
    have hA_mul : D_bridge.A τ₁ = ιK xK * D_bridge.d τ₁ ^ 2 := by
      rw [← hx_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hd_ne)]
    have hbr2 : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (D τ₁ ^ 3 * φ τ₁) = 2 * hD τ₁ := by
      apply mul_right_cancel₀ (pow_ne_zero 3 hd_ne)
      have h1' : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
          (D τ₁ ^ 3 * φ τ₁) * D_bridge.d τ₁ ^ 3 =
          (2 * D_bridge.C τ₁ + (W.a₁ : ℂ) * D_bridge.A τ₁ * D_bridge.d τ₁ +
            (W.a₃ : ℂ) * D_bridge.d τ₁ ^ 3) * (D τ₁ ^ 3 * φ τ₁) := by
        rw [hA_mul]; field_simp [hd_ne]
      rw [h1', hbr]
    have hφ1 : φ τ₁ = ιK φ₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁ := eq_div_of_mul_eq hE4_ne hφ₀_cm
    have hD3φ : D τ₁ ^ 3 * φ τ₁ =
        (ιK d₀ ^ 3 * ιK φ₀) * (((j₀ : ℂ) - 1728) / (j₀ : ℂ)) *
          (ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁ ^ 2) := by
      rw [hd₀_cm, hφ1]
      have hl : (ιK d₀ * ModularForm.E₆ τ₁) ^ 3 * (ιK φ₀ * ModularForm.E₆ τ₁ / ModularForm.E₄ τ₁) =
          (ιK d₀ ^ 3 * ιK φ₀) * ModularForm.E₆ τ₁ ^ 2 * ModularForm.E₆ τ₁ ^ 2 / ModularForm.E₄ τ₁ := by ring
      rw [hl, hE6_sq]
      field_simp [hE4_ne]
    rw [hD3φ, hh₀_cm] at hbr2
    have hTne : ModularForm.E₄ τ₁ ^ 2 * ModularForm.E₆ τ₁ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hE4_ne) (pow_ne_zero 2 hE6_ne)
    have hbr3 : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
        (ιK d₀ ^ 3 * ιK φ₀) * ((j₀ : ℂ) - 1728) = 2 * ιK h₀ * (j₀ : ℂ) := by
      have h3 : (2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3) + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) *
          (ιK d₀ ^ 3 * ιK φ₀) * (((j₀ : ℂ) - 1728) / (j₀ : ℂ)) = 2 * ιK h₀ := by
        apply mul_right_cancel₀ hTne
        linear_combination hbr2
      have h4 := congrArg (· * (j₀ : ℂ)) h3
      field_simp [hj0C] at h4 ⊢
      linear_combination h4
    have hyC : (2 * ιK yK_coord + (W.a₁ : ℂ) * ιK xK + (W.a₃ : ℂ)) * (ιK d₀ ^ 3 * ιK φ₀) *
        ((j₀ : ℂ) - 1728) = 2 * ιK h₀ * (j₀ : ℂ) := by
      have hm := congrArg ιK hyK
      simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_ratCast] at hm
      exact hm
    have hdd : (ιK d₀ ^ 3 * ιK φ₀) * ((j₀ : ℂ) - 1728) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hdC_ne) hφC_ne) hj_subC
    have hsub : 2 * (D_bridge.C τ₁ / D_bridge.d τ₁ ^ 3 - ιK yK_coord) *
        ((ιK d₀ ^ 3 * ιK φ₀) * ((j₀ : ℂ) - 1728)) = 0 := by
      linear_combination hbr3 - hyC
    exact sub_eq_zero.mp (((mul_eq_zero.mp hsub).resolve_right hdd |> mul_eq_zero.mp).resolve_left two_ne_zero)
  have hyK_C : mapPointKToC W K ιK (.some xK yK_coord hns) = D_bridge.base.param τ₁ := by
    obtain ⟨_, e1⟩ := mapPointKToC_some W K ιK hns
    obtain ⟨_, e2⟩ := D_bridge.param_eq_some τ₁ hd_ne
    rw [e1, e2, Affine.Point.some.injEq]
    exact ⟨hx_eq.symm, hy_eq.symm⟩
  exact HeckeBaseOne.ofDVal hK hdiscr hCl H hmul hne ιK τ₁ (.some xK yK_coord hns) hyK_C
    hlat_top hlat_bot hconj_τ₁ dVal hdVal hdVal_ne

end GeneralCM

end TauTrack.PrimeLevel
