/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PrimeLevel.HeckeChartCore
import TauTrack.PrimeLevel.GeneralWeightChart

/-!
# Two-Prime Hecke Bézout Charts (`U · D + V₁ · D_{T_{ℓ₁}} + V₂ · D_{T_{ℓ₂}} = E_min^m`)

Generalizes `HeckeBezout ℓ` and `SystemHecke` to a **joint two-prime Hecke Bézout identity**
`u · d + v₁ · ∏_{A ∈ prim ℓ₁} (d ∘ A) + v₂ · ∏_{B ∈ prim ℓ₂} (d ∘ B) = m` (`m ∈ ℚˣ`),
needed when neither `T_{ℓ₁}` nor `T_{ℓ₂}` separates every pole fibre alone, but together they
do (specifically `307d1` with `(ℓ₁, ℓ₂) = (2, 3)` and `571a1` with `(ℓ₁, ℓ₂) = (3, 5)`).

## Main declarations

* `TauTrack.HeegnerDenom.DenomBridge.HeckeBezoutTwo ℓ₁ ℓ₂`: joint two-prime Hecke Bézout data.
* `TauTrack.PrimeLevel.ofWeightKEtaMinHeckeBezoutTwo`: builds `D_bridge.HeckeBezoutTwo ℓ₁ ℓ₂`
  from a single weight-`(m · w₀)` modular-form identity
  `U · D + V₁ · D_{T_{ℓ₁}} + V₂ · D_{T_{ℓ₂}} = E_min^m`.
* `TauTrack.PrimeLevel.heckeTwoBadPrimes`, `finite_heckeTwoBadPrimes`,
  `ringClassHeegnerPointsOfHeckeTwoBase`: constructs a complete
  `RingClassHeegnerPointsMul ... ε (hb.a_ℓ₁ * hb.a_ℓ₂) base.yK` with a **FINITE** bad-prime set.
-/

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField WeierstrassCurve
open IsDedekindDomain IsLocalRing ValuativeRel ModularForm
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerBridge.BaseOne
open TauTrack.HeegnerDenom TauTrack.HeegnerDenom.DeltaFormN TauTrack.HeegnerDenom.WeightTwelve
open scoped MatrixGroups Manifold NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.HeegnerDenom

/-- **Joint two-prime Hecke–Bézout chart** on `D : DenomBridge N W`:
`u · d + v₁ · ∏_{A ∈ prim ℓ₁} (d ∘ A) + v₂ · ∏_{B ∈ prim ℓ₂} (d ∘ B) = m` (`m ∈ ℚˣ`). -/
structure DenomBridge.HeckeBezoutTwo {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (D : DenomBridge N W) (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₁] [NeZero ℓ₂] where
  hℓ₁ : ℓ₁.Prime
  hℓ₁N : ¬ ℓ₁ ∣ N
  a_ℓ₁ : ℤ
  hHecke₁ : ∀ τ : ℍ,
    ∑ A ∈ primitiveReps (ℓ₁ : ℤ),
      D.base.param (toGLReal (Int.natCast_ne_zero.mpr hℓ₁.ne_zero) A • τ) =
        a_ℓ₁ • D.base.param τ
  hℓ₂ : ℓ₂.Prime
  hℓ₂N : ¬ ℓ₂ ∣ N
  a_ℓ₂ : ℤ
  hHecke₂ : ∀ τ : ℍ,
    ∑ B ∈ primitiveReps (ℓ₂ : ℤ),
      D.base.param (toGLReal (Int.natCast_ne_zero.mpr hℓ₂.ne_zero) B • τ) =
        a_ℓ₂ • D.base.param τ
  u : ℍ → ℂ
  v₁ : ℍ → ℂ
  v₂ : ℍ → ℂ
  m : ℚ
  hu : IsGamma0Fn N ℚ u
  hv₁ : IsGamma0Fn N ℚ v₁
  hv₂ : IsGamma0Fn N ℚ v₂
  hm : m ≠ 0
  bezout : ∀ τ : ℍ,
    u τ * D.d τ +
      v₁ τ * (∏ A ∈ primitiveReps (ℓ₁ : ℤ),
        D.d (toGLReal (Int.natCast_ne_zero.mpr hℓ₁.ne_zero) A • τ)) +
      v₂ τ * (∏ B ∈ primitiveReps (ℓ₂ : ℤ),
        D.d (toGLReal (Int.natCast_ne_zero.mpr hℓ₂.ne_zero) B • τ)) = (m : ℂ)

end TauTrack.HeegnerDenom

namespace TauTrack.PrimeLevel

/-! ## 1. Universal `etaMin` constructor `ofWeightKEtaMinHeckeBezoutTwo` -/

section Constructor

private theorem isGamma0Fn_binom_sum_two {N : ℕ} [NeZero N] {α β : ℍ → ℂ}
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

private theorem binom_split_pow_hom {n : ℕ} (hn : 0 < n) (a b : ℂ) :
    (a + b) ^ (2 * n - 1) =
      (∑ k ∈ Finset.range n, (((2 * n - 1).choose k : ℕ) : ℂ) * a ^ (n - 1 - k) * b ^ k) * a ^ n +
      (∑ k ∈ Finset.range n, (((2 * n - 1).choose (k + n) : ℕ) : ℂ) * a ^ (n - 1 - k) * b ^ k) * b ^ n := by
  have h1 : (a + b) ^ (2 * n - 1) =
      ∑ k ∈ Finset.range (n + n), (((2 * n - 1).choose k : ℕ) : ℂ) * a ^ (2 * n - 1 - k) * b ^ k := by
    rw [add_comm a b, add_pow]
    have hr : 2 * n - 1 + 1 = n + n := by omega
    rw [hr]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h1, Finset.sum_range_add, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have hexp : 2 * n - 1 - k = (n - 1 - k) + n := by omega
    rw [hexp, pow_add]; ring
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have hexp1 : 2 * n - 1 - (n + k) = n - 1 - k := by omega
    rw [hexp1, add_comm n k, pow_add]; ring

private theorem prod_primitiveReps_etaSymSq_aux {N ℓ : ℕ} [hp : Fact N.Prime] [NeZero N] [NeZero ℓ]
    (hN2 : N ≠ 2) (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (τ : ℍ) :
    (∏ A ∈ primitiveReps (ℓ : ℤ),
      etaSymFormN N hN2 (toGLReal (Int.natCast_ne_zero.mpr hℓ.ne_zero) A • τ) ^ 2) =
      etaSymFormN N hN2 τ ^ (2 * (ℓ + 1)) := by
  have hcop : Nat.Coprime N ℓ := (hℓ.coprime_iff_not_dvd.mpr hℓN).symm
  simp_rw [etaSymFormN_sq N hN2]
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    have hodd : Odd N := hp.out.odd_of_ne_two hN2
    simp only [Nat.cast_ofNat]
    rw [prod_primitiveReps_two_etaSymSq hodd τ, ← etaSymFormN_sq N hN2 τ, ← pow_mul]
  · rw [prod_primitiveReps_prime_etaSymSq hℓ hℓ2 hcop τ, ← etaSymFormN_sq N hN2 τ, ← pow_mul]

/-- **Universal two-prime `etaMin` `HeckeBezoutTwo ℓ₁ ℓ₂` constructor (`m = 1`)**:
from a weight-`(m · w₀)` identity `U · D + V₁ · D_{T_{ℓ₁}} + V₂ · D_{T_{ℓ₂}} = E_min^m` for any
two primes `ℓ₁, ℓ₂ ∤ N`, produces `D_bridge.HeckeBezoutTwo ℓ₁ ℓ₂`. -/
def ofWeightKEtaMinHeckeBezoutTwo
    {N ℓ₁ ℓ₂ w₀ q₀ kD p m kU kV₁ kV₂ : ℕ}
    [hp : Fact N.Prime] [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    (hN2 : N ≠ 2) (hℓ₁ : ℓ₁.Prime) (hℓ₁N : ¬ ℓ₁ ∣ N) (hℓ₂ : ℓ₂.Prime) (hℓ₂N : ¬ ℓ₂ ∣ N)
    (hw₀_pos : 0 < w₀) (hw₀_even : Even w₀) (h24 : 24 ∣ w₀ + N * w₀) (hq₀ : q₀ * w₀ = 12)
    (hp_pos : 0 < p) (hpk : p * kD = 24)
    (hwtU : kU + kD = m * w₀) (hwtV₁ : kV₁ + (ℓ₁ + 1) * kD = m * w₀)
    (hwtV₂ : kV₂ + (ℓ₂ + 1) * kD = m * w₀)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D_bridge : DenomBridge N W}
    (D : FrickeDualMF N kD)
    (DT₁ : FrickeDualMF N ((ℓ₁ + 1) * kD)) (DT₂ : FrickeDualMF N ((ℓ₂ + 1) * kD))
    (hDT₁ : ∀ τ : ℍ, DT₁.form τ = heckeProdPrimeFun ℓ₁ D.form τ)
    (hDT₂ : ∀ τ : ℍ, DT₂.form τ = heckeProdPrimeFun ℓ₂ D.form τ)
    (U : FrickeDualMF N kU) (V₁ : FrickeDualMF N kV₁) (V₂ : FrickeDualMF N kV₂)
    (hd : ∀ τ : ℍ, D_bridge.d τ = D.form τ ^ p / etaSymFormN N hN2 τ ^ 2)
    (hbez : ∀ τ : ℍ, U.form τ * D.form τ + V₁.form τ * DT₁.form τ + V₂.form τ * DT₂.form τ =
      etaMinForm N w₀ hw₀_pos hw₀_even h24 τ ^ m)
    (a_ℓ₁ a_ℓ₂ : ℤ)
    (hHecke₁ : ∀ τ : ℍ,
      ∑ A ∈ primitiveReps (ℓ₁ : ℤ),
          D_bridge.base.param (toGLReal (Int.natCast_ne_zero.mpr hℓ₁.ne_zero) A • τ) =
        a_ℓ₁ • D_bridge.base.param τ)
    (hHecke₂ : ∀ τ : ℍ,
      ∑ B ∈ primitiveReps (ℓ₂ : ℤ),
          D_bridge.base.param (toGLReal (Int.natCast_ne_zero.mpr hℓ₂.ne_zero) B • τ) =
        a_ℓ₂ • D_bridge.base.param τ) :
    D_bridge.HeckeBezoutTwo ℓ₁ ℓ₂ := by
  let Emin := frickeDualEtaMin N w₀ hw₀_pos hw₀_even h24
  have hEne : ∀ τ : ℍ, Emin.form τ ≠ 0 := etaMinForm_ne_zero N w₀ hw₀_pos hw₀_even h24
  have h2q₀ : 2 * q₀ * w₀ = 24 := by calc 2 * q₀ * w₀ = 2 * (q₀ * w₀) := by ring
    _ = 24 := by rw [hq₀]
  have h1U : p * kU + 2 * q₀ * w₀ = m * p * w₀ := by
    calc p * kU + 2 * q₀ * w₀ = p * kU + p * kD := by rw [h2q₀, hpk]
      _ = p * (kU + kD) := by ring
      _ = p * (m * w₀) := by rw [hwtU]
      _ = m * p * w₀ := by ring
  have h1V₁ : p * kV₁ + (ℓ₁ + 1) * (2 * q₀) * w₀ = m * p * w₀ := by
    calc p * kV₁ + (ℓ₁ + 1) * (2 * q₀) * w₀
        = p * kV₁ + (ℓ₁ + 1) * (2 * q₀ * w₀) := by ring
      _ = p * kV₁ + (ℓ₁ + 1) * (p * kD) := by rw [h2q₀, hpk]
      _ = p * (kV₁ + (ℓ₁ + 1) * kD) := by ring
      _ = p * (m * w₀) := by rw [hwtV₁]
      _ = m * p * w₀ := by ring
  have h1V₂ : p * kV₂ + (ℓ₂ + 1) * (2 * q₀) * w₀ = m * p * w₀ := by
    calc p * kV₂ + (ℓ₂ + 1) * (2 * q₀) * w₀
        = p * kV₂ + (ℓ₂ + 1) * (2 * q₀ * w₀) := by ring
      _ = p * kV₂ + (ℓ₂ + 1) * (p * kD) := by rw [h2q₀, hpk]
      _ = p * (kV₂ + (ℓ₂ + 1) * kD) := by ring
      _ = p * (m * w₀) := by rw [hwtV₂]
      _ = m * p * w₀ := by ring
  have h2q₀_le : 2 * q₀ ≤ m * p := Nat.le_of_mul_le_mul_right (by omega) hw₀_pos
  have hℓ₁q₀_le : (ℓ₁ + 1) * (2 * q₀) ≤ m * p := Nat.le_of_mul_le_mul_right (by omega) hw₀_pos
  have hℓ₂q₀_le : (ℓ₂ + 1) * (2 * q₀) ≤ m * p := Nat.le_of_mul_le_mul_right (by omega) hw₀_pos
  have hU_exp : p * kU = (m * p - 2 * q₀) * w₀ := by rw [Nat.sub_mul]; omega
  have hV₁_exp : p * kV₁ = (m * p - (ℓ₁ + 1) * (2 * q₀)) * w₀ := by rw [Nat.sub_mul]; omega
  have hV₂_exp : p * kV₂ = (m * p - (ℓ₂ + 1) * (2 * q₀)) * w₀ := by rw [Nat.sub_mul]; omega
  let α : ℍ → ℂ := fun τ ↦ U.form τ * D.form τ / Emin.form τ ^ m
  let β₁ : ℍ → ℂ := fun τ ↦ V₁.form τ * DT₁.form τ / Emin.form τ ^ m
  let β₂ : ℍ → ℂ := fun τ ↦ V₂.form τ * DT₂.form τ / Emin.form τ ^ m
  let γFun : ℍ → ℂ := β₁ + β₂
  have hα_g0 : IsGamma0Fn N ℚ α := by
    have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn U D Emin 1 m (by omega) hEne
    have heq : (fun τ : ℍ ↦ U.form τ * D.form τ ^ 1 / Emin.form τ ^ m) = α := funext fun τ ↦ by simp [α]
    rwa [heq] at h
  have hβ₁_g0 : IsGamma0Fn N ℚ β₁ := by
    have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn V₁ DT₁ Emin 1 m (by omega) hEne
    have heq : (fun τ : ℍ ↦ V₁.form τ * DT₁.form τ ^ 1 / Emin.form τ ^ m) = β₁ := funext fun τ ↦ by simp [β₁]
    rwa [heq] at h
  have hβ₂_g0 : IsGamma0Fn N ℚ β₂ := by
    have h := FrickeDualMF.mul_pow_div_pow_isGamma0Fn V₂ DT₂ Emin 1 m (by omega) hEne
    have heq : (fun τ : ℍ ↦ V₂.form τ * DT₂.form τ ^ 1 / Emin.form τ ^ m) = β₂ := funext fun τ ↦ by simp [β₂]
    rwa [heq] at h
  have hγ_g0 : IsGamma0Fn N ℚ γFun := hβ₁_g0.add hβ₂_g0
  let pA : ℍ → ℂ := fun τ ↦
    ∑ k ∈ Finset.range (2 * p),
      (((4 * p - 1).choose k : ℕ) : ℂ) * α τ ^ (2 * p - 1 - k) * γFun τ ^ k
  let pG : ℍ → ℂ := fun τ ↦
    ∑ k ∈ Finset.range (2 * p),
      (((4 * p - 1).choose (k + 2 * p) : ℕ) : ℂ) * α τ ^ (2 * p - 1 - k) * γFun τ ^ k
  let qB₁ : ℍ → ℂ := fun τ ↦
    ∑ k ∈ Finset.range p,
      (((2 * p - 1).choose k : ℕ) : ℂ) * β₁ τ ^ (p - 1 - k) * β₂ τ ^ k
  let qB₂ : ℍ → ℂ := fun τ ↦
    ∑ k ∈ Finset.range p,
      (((2 * p - 1).choose (k + p) : ℕ) : ℂ) * β₁ τ ^ (p - 1 - k) * β₂ τ ^ k
  have hpA_g0 : IsGamma0Fn N ℚ pA := by
    have h := isGamma0Fn_binom_sum_two hα_g0 hγ_g0 (2 * p - 1) (fun k ↦ (4 * p - 1).choose k)
    rwa [show 2 * p - 1 + 1 = 2 * p by omega] at h
  have hpG_g0 : IsGamma0Fn N ℚ pG := by
    have h := isGamma0Fn_binom_sum_two hα_g0 hγ_g0 (2 * p - 1) (fun k ↦ (4 * p - 1).choose (k + 2 * p))
    rwa [show 2 * p - 1 + 1 = 2 * p by omega] at h
  have hqB₁_g0 : IsGamma0Fn N ℚ qB₁ := by
    have h := isGamma0Fn_binom_sum_two hβ₁_g0 hβ₂_g0 (p - 1) (fun k ↦ (2 * p - 1).choose k)
    rwa [show p - 1 + 1 = p by omega] at h
  have hqB₂_g0 : IsGamma0Fn N ℚ qB₂ := by
    have h := isGamma0Fn_binom_sum_two hβ₁_g0 hβ₂_g0 (p - 1) (fun k ↦ (2 * p - 1).choose (k + p))
    rwa [show p - 1 + 1 = p by omega] at h
  let uFun : ℍ → ℂ := (fun τ ↦ U.form τ ^ p / Emin.form τ ^ (m * p - 2 * q₀)) * (pA * (α ^ p))
  let v₁Fun : ℍ → ℂ :=
    (fun τ ↦ V₁.form τ ^ p / Emin.form τ ^ (m * p - (ℓ₁ + 1) * (2 * q₀))) * (pG * γFun * qB₁)
  let v₂Fun : ℍ → ℂ :=
    (fun τ ↦ V₂.form τ ^ p / Emin.form τ ^ (m * p - (ℓ₂ + 1) * (2 * q₀))) * (pG * γFun * qB₂)
  have hu_g0 : IsGamma0Fn N ℚ uFun :=
    (FrickeDualMF.pow_div_pow_isGamma0Fn U Emin p (m * p - 2 * q₀) hU_exp hEne).mul
      (hpA_g0.mul (hα_g0.pow p))
  have hv₁_g0 : IsGamma0Fn N ℚ v₁Fun :=
    (FrickeDualMF.pow_div_pow_isGamma0Fn V₁ Emin p (m * p - (ℓ₁ + 1) * (2 * q₀)) hV₁_exp hEne).mul
      ((hpG_g0.mul hγ_g0).mul hqB₁_g0)
  have hv₂_g0 : IsGamma0Fn N ℚ v₂Fun :=
    (FrickeDualMF.pow_div_pow_isGamma0Fn V₂ Emin p (m * p - (ℓ₂ + 1) * (2 * q₀)) hV₂_exp hEne).mul
      ((hpG_g0.mul hγ_g0).mul hqB₂_g0)
  refine
    { hℓ₁ := hℓ₁, hℓ₁N := hℓ₁N, a_ℓ₁ := a_ℓ₁, hHecke₁ := hHecke₁
      hℓ₂ := hℓ₂, hℓ₂N := hℓ₂N, a_ℓ₂ := a_ℓ₂, hHecke₂ := hHecke₂
      u := uFun, v₁ := v₁Fun, v₂ := v₂Fun, m := 1
      hu := hu_g0, hv₁ := hv₁_g0, hv₂ := hv₂_g0, hm := one_ne_zero
      bezout := fun τ ↦ ?_ }
  have hE_pow_sq : Emin.form τ ^ (2 * q₀) = etaSymFormN N hN2 τ ^ 2 := by
    change etaMinForm N w₀ hw₀_pos hw₀_even h24 τ ^ (2 * q₀) = etaSymFormN N hN2 τ ^ 2
    rw [mul_comm 2 q₀, pow_mul, etaMinForm_pow_eq_etaSym N w₀ q₀ hN2 hw₀_pos hw₀_even h24 hq₀]
  have hsum1 : α τ + γFun τ = 1 := by
    change U.form τ * D.form τ / Emin.form τ ^ m +
      (V₁.form τ * DT₁.form τ / Emin.form τ ^ m + V₂.form τ * DT₂.form τ / Emin.form τ ^ m) = 1
    rw [← add_div, ← add_div, ← add_assoc, frickeDualEtaMin_form, hbez τ,
      div_self (pow_ne_zero m (etaMinForm_ne_zero N w₀ hw₀_pos hw₀_even h24 τ))]
  have hsp1 := binom_split_pow_hom (n := 2 * p) (by omega) (α τ) (γFun τ)
  rw [hsum1, one_pow, show 2 * (2 * p) - 1 = 4 * p - 1 by omega] at hsp1
  have hsp2 := binom_split_pow_hom (n := p) hp_pos (β₁ τ) (β₂ τ)
  have hα2p : α τ ^ (2 * p) = α τ ^ p * α τ ^ p := by rw [← pow_add, show p + p = 2 * p by omega]
  have hγ2p : γFun τ ^ (2 * p) = γFun τ * (β₁ τ + β₂ τ) ^ (2 * p - 1) := by
    change (β₁ τ + β₂ τ) ^ (2 * p) = (β₁ τ + β₂ τ) * (β₁ τ + β₂ τ) ^ (2 * p - 1)
    rw [← pow_succ', show 2 * p - 1 + 1 = 2 * p by omega]
  have hαp : α τ ^ p = (U.form τ ^ p / Emin.form τ ^ (m * p - 2 * q₀)) * D_bridge.d τ := by
    change (U.form τ * D.form τ / Emin.form τ ^ m) ^ p = _
    rw [hd τ, div_pow, mul_pow, ← pow_mul, div_mul_div_comm, ← hE_pow_sq, ← pow_add,
      Nat.sub_add_cancel h2q₀_le]
  have hβ₁p : β₁ τ ^ p =
      (V₁.form τ ^ p / Emin.form τ ^ (m * p - (ℓ₁ + 1) * (2 * q₀))) *
        (∏ A ∈ primitiveReps (ℓ₁ : ℤ),
          D_bridge.d (toGLReal (Int.natCast_ne_zero.mpr hℓ₁.ne_zero) A • τ)) := by
    have hnum : (∏ A ∈ primitiveReps (ℓ₁ : ℤ),
        D.form (toGLReal (Int.natCast_ne_zero.mpr hℓ₁.ne_zero) A • τ) ^ p) = DT₁.form τ ^ p := by
      rw [Finset.prod_pow, hDT₁, heckeProdPrimeFun]
    have hprod_d : (∏ A ∈ primitiveReps (ℓ₁ : ℤ),
        D_bridge.d (toGLReal (Int.natCast_ne_zero.mpr hℓ₁.ne_zero) A • τ)) =
        DT₁.form τ ^ p / etaSymFormN N hN2 τ ^ (2 * (ℓ₁ + 1)) := by
      simp_rw [hd]; rw [Finset.prod_div_distrib, hnum, prod_primitiveReps_etaSymSq_aux hN2 hℓ₁ hℓ₁N τ]
    change (V₁.form τ * DT₁.form τ / Emin.form τ ^ m) ^ p = _
    rw [hprod_d, div_pow, mul_pow, ← pow_mul, div_mul_div_comm,
      pow_mul (etaSymFormN N hN2 τ) 2 (ℓ₁ + 1), ← hE_pow_sq, ← pow_mul,
      mul_comm (2 * q₀) (ℓ₁ + 1), ← pow_add, Nat.sub_add_cancel hℓ₁q₀_le]
  have hβ₂p : β₂ τ ^ p =
      (V₂.form τ ^ p / Emin.form τ ^ (m * p - (ℓ₂ + 1) * (2 * q₀))) *
        (∏ B ∈ primitiveReps (ℓ₂ : ℤ),
          D_bridge.d (toGLReal (Int.natCast_ne_zero.mpr hℓ₂.ne_zero) B • τ)) := by
    have hnum : (∏ B ∈ primitiveReps (ℓ₂ : ℤ),
        D.form (toGLReal (Int.natCast_ne_zero.mpr hℓ₂.ne_zero) B • τ) ^ p) = DT₂.form τ ^ p := by
      rw [Finset.prod_pow, hDT₂, heckeProdPrimeFun]
    have hprod_d : (∏ B ∈ primitiveReps (ℓ₂ : ℤ),
        D_bridge.d (toGLReal (Int.natCast_ne_zero.mpr hℓ₂.ne_zero) B • τ)) =
        DT₂.form τ ^ p / etaSymFormN N hN2 τ ^ (2 * (ℓ₂ + 1)) := by
      simp_rw [hd]; rw [Finset.prod_div_distrib, hnum, prod_primitiveReps_etaSymSq_aux hN2 hℓ₂ hℓ₂N τ]
    change (V₂.form τ * DT₂.form τ / Emin.form τ ^ m) ^ p = _
    rw [hprod_d, div_pow, mul_pow, ← pow_mul, div_mul_div_comm,
      pow_mul (etaSymFormN N hN2 τ) 2 (ℓ₂ + 1), ← hE_pow_sq, ← pow_mul,
      mul_comm (2 * q₀) (ℓ₂ + 1), ← pow_add, Nat.sub_add_cancel hℓ₂q₀_le]
  have h1_comb : pA τ * α τ ^ p * α τ ^ p + pG τ * γFun τ * qB₁ τ * β₁ τ ^ p +
      pG τ * γFun τ * qB₂ τ * β₂ τ ^ p = 1 := by
    have heq1 : (1 : ℂ) = pA τ * α τ ^ (2 * p) + pG τ * γFun τ ^ (2 * p) := hsp1
    rw [hα2p, hγ2p, hsp2] at heq1
    change pA τ * α τ ^ p * α τ ^ p + pG τ * γFun τ * qB₁ τ * β₁ τ ^ p +
      pG τ * γFun τ * qB₂ τ * β₂ τ ^ p = 1
    linear_combination -heq1
  rw [Rat.cast_one]
  change (U.form τ ^ p / Emin.form τ ^ (m * p - 2 * q₀)) * (pA τ * α τ ^ p) * D_bridge.d τ +
      (V₁.form τ ^ p / Emin.form τ ^ (m * p - (ℓ₁ + 1) * (2 * q₀))) * (pG τ * γFun τ * qB₁ τ) *
        (∏ A ∈ primitiveReps (ℓ₁ : ℤ),
          D_bridge.d (toGLReal (Int.natCast_ne_zero.mpr hℓ₁.ne_zero) A • τ)) +
      (V₂.form τ ^ p / Emin.form τ ^ (m * p - (ℓ₂ + 1) * (2 * q₀))) * (pG τ * γFun τ * qB₂ τ) *
        (∏ B ∈ primitiveReps (ℓ₂ : ℤ),
          D_bridge.d (toGLReal (Int.natCast_ne_zero.mpr hℓ₂.ne_zero) B • τ)) = 1
  have hα_term : pA τ * α τ ^ p * α τ ^ p =
      (U.form τ ^ p / Emin.form τ ^ (m * p - 2 * q₀)) * (pA τ * α τ ^ p) * D_bridge.d τ := by
    conv_lhs => arg 2; rw [hαp]
    ring
  rw [hα_term, hβ₁p, hβ₂p] at h1_comb
  linear_combination h1_comb

end Constructor

/-! ## 2. Ultrametric 3-way dichotomy and `RingClassHeegnerPointsMul` for `HeckeBezoutTwo` -/

section SystemHeckeTwo

/-- Ultrametric three-way Bézout unit dichotomy. -/
theorem valuation_eq_one_or_forall_nbr1_or_nbr2 {L : Type*} [Field L] [ValuativeRel L]
    {ι₁ ι₂ : Type*} {s₁ : Finset ι₁} {s₂ : Finset ι₂}
    {u v₁ v₂ d m : L} {d₁ : ι₁ → L} {d₂ : ι₂ → L}
    (hbez : u * d + v₁ * (∏ i ∈ s₁, d₁ i) + v₂ * (∏ j ∈ s₂, d₂ j) = m)
    (hu : valuation L u ≤ 1) (hv₁ : valuation L v₁ ≤ 1) (hv₂ : valuation L v₂ ≤ 1)
    (hd : valuation L d ≤ 1)
    (hn₁ : ∀ i ∈ s₁, valuation L (d₁ i) ≤ 1) (hn₂ : ∀ j ∈ s₂, valuation L (d₂ j) ≤ 1)
    (hm : valuation L m = 1) :
    valuation L d = 1 ∨ (∀ i ∈ s₁, valuation L (d₁ i) = 1) ∨ (∀ j ∈ s₂, valuation L (d₂ j) = 1) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hd_ne, ⟨i₀, hi₀, hi₀_ne⟩, ⟨j₀, hj₀, hj₀_ne⟩⟩ := h
  have hd_lt : valuation L d < 1 := lt_of_le_of_ne hd hd_ne
  have hp₁ : valuation L (∏ i ∈ s₁, d₁ i) < 1 := by
    rw [map_prod, ← Finset.mul_prod_erase s₁ _ hi₀]
    have hr : ∏ i ∈ s₁.erase i₀, valuation L (d₁ i) ≤ 1 :=
      Finset.prod_le_one (fun i hi ↦ hn₁ i (Finset.mem_of_mem_erase hi))
    calc valuation L (d₁ i₀) * ∏ i ∈ s₁.erase i₀, valuation L (d₁ i)
        ≤ valuation L (d₁ i₀) * 1 := mul_le_mul_of_nonneg_left hr zero_le
      _ = valuation L (d₁ i₀) := mul_one _
      _ < 1 := lt_of_le_of_ne (hn₁ i₀ hi₀) hi₀_ne
  have hp₂ : valuation L (∏ j ∈ s₂, d₂ j) < 1 := by
    rw [map_prod, ← Finset.mul_prod_erase s₂ _ hj₀]
    have hr : ∏ j ∈ s₂.erase j₀, valuation L (d₂ j) ≤ 1 :=
      Finset.prod_le_one (fun j hj ↦ hn₂ j (Finset.mem_of_mem_erase hj))
    calc valuation L (d₂ j₀) * ∏ j ∈ s₂.erase j₀, valuation L (d₂ j)
        ≤ valuation L (d₂ j₀) * 1 := mul_le_mul_of_nonneg_left hr zero_le
      _ = valuation L (d₂ j₀) := mul_one _
      _ < 1 := lt_of_le_of_ne (hn₂ j₀ hj₀) hj₀_ne
  have h1 : valuation L (u * d) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hu zero_le).trans_lt (by rwa [one_mul])
  have h2 : valuation L (v₁ * ∏ i ∈ s₁, d₁ i) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hv₁ zero_le).trans_lt (by rwa [one_mul])
  have h3 : valuation L (v₂ * ∏ j ∈ s₂, d₂ j) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right hv₂ zero_le).trans_lt (by rwa [one_mul])
  have hlt : valuation L m < 1 := by
    rw [← hbez]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt ((Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)) h3)
  exact hlt.ne hm

/-- `D.d` is not identically zero whenever `D` carries a `HeckeBezoutTwo ℓ₁ ℓ₂`. -/
theorem exists_d_ne_zero_of_heckeBezoutTwo {N ℓ₁ ℓ₂ : ℕ} [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂) : ∃ τ : ℍ, D.d τ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hbez := hb.bezout UpperHalfPlane.I
  obtain ⟨A, hA⟩ : (primitiveReps (ℓ₁ : ℤ)).Nonempty :=
    Finset.card_pos.mp (by rw [card_primitiveReps hb.hℓ₁]; omega)
  obtain ⟨B, hB⟩ : (primitiveReps (ℓ₂ : ℤ)).Nonempty :=
    Finset.card_pos.mp (by rw [card_primitiveReps hb.hℓ₂]; omega)
  rw [hall UpperHalfPlane.I, Finset.prod_eq_zero hA (hall _), Finset.prod_eq_zero hB (hall _),
    mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hbez
  exact hb.hm (Rat.cast_eq_zero.mp hbez.symm)

private structure HeckeTwoAwayWitness {N ℓ₁ ℓ₂ : ℕ} [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂) (M : ℤ) : Prop where
  hM : M ≠ 0
  hd : IsGamma0Fn N (AwayInt M) D.d
  hA : IsGamma0Fn N (AwayInt M) D.A
  hC : IsGamma0Fn N (AwayInt M) D.C
  hu : IsGamma0Fn N (AwayInt M) hb.u
  hv₁ : IsGamma0Fn N (AwayInt M) hb.v₁
  hv₂ : IsGamma0Fn N (AwayInt M) hb.v₂

private def heckeTwoAwayInt {N ℓ₁ ℓ₂ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂) : ℤ :=
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose *
    (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose *
    (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose *
    (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hu).choose *
    (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv₁).choose *
    (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv₂).choose

private theorem heckeTwoAwayInt_ne_zero {N ℓ₁ ℓ₂ : ℕ} [Fact N.Prime] [NeZero N]
    [NeZero ℓ₁] [NeZero ℓ₂] {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂) : heckeTwoAwayInt hb ≠ 0 := by
  have h1 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose_spec.choose
  have h2 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose_spec.choose
  have h3 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose_spec.choose
  have h4 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hu).choose_spec.choose
  have h5 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv₁).choose_spec.choose
  have h6 := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv₂).choose_spec.choose
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5) h6

private theorem heckeTwoAwayWitness_of {N ℓ₁ ℓ₂ : ℕ} [Fact N.Prime] [NeZero N]
    [NeZero ℓ₁] [NeZero ℓ₂] {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂) : HeckeTwoAwayWitness hb (heckeTwoAwayInt hb) := by
  have hne := heckeTwoAwayInt_ne_zero hb
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isGamma0Fn_away_of_dvd_core
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose_spec.choose hne
      (by simp only [heckeTwoAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hd).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd_core
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose_spec.choose hne
      (by simp only [heckeTwoAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hA).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd_core
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose_spec.choose hne
      (by simp only [heckeTwoAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) D.hC).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd_core
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hu).choose_spec.choose hne
      (by simp only [heckeTwoAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_left _ _) _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hu).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd_core
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv₁).choose_spec.choose hne
      (by simp only [heckeTwoAwayInt]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv₁).choose_spec.choose_spec
  · exact isGamma0Fn_away_of_dvd_core
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv₂).choose_spec.choose hne
      (by simp only [heckeTwoAwayInt]; exact dvd_mul_left _ _)
      (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) hb.hv₂).choose_spec.choose_spec

private def heckeTwoTotalInt {N ℓ₁ ℓ₂ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2} (base : HeckeBaseOne D fr K hK) : ℤ :=
  heckeTwoAwayInt hb * hb.m.num * (hb.m.den : ℤ) *
    ((Algebra.trace ℚ K base.d₀).den : ℤ) *
    (Algebra.norm ℚ base.d₀).num *
    ((Algebra.norm ℚ base.d₀).den : ℤ)

private theorem heckeTwoTotalInt_ne_zero {N ℓ₁ ℓ₂ : ℕ} [Fact N.Prime] [NeZero N]
    [NeZero ℓ₁] [NeZero ℓ₂] {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    {ε : ℤ} {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2} (base : HeckeBaseOne D fr K hK) :
    heckeTwoTotalInt hb base ≠ 0 := by
  have hnorm_ne : Algebra.norm ℚ base.d₀ ≠ 0 := fun h0 ↦
    base.hd₀_ne (Algebra.norm_eq_zero_iff.mp h0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (heckeTwoAwayInt_ne_zero hb) (Rat.num_ne_zero.mpr hb.hm))
    (Int.natCast_ne_zero.mpr hb.m.den_nz))
    (Int.natCast_ne_zero.mpr (Algebra.trace ℚ K base.d₀).den_nz))
    (Rat.num_ne_zero.mpr hnorm_ne))
    (Int.natCast_ne_zero.mpr (Algebra.norm ℚ base.d₀).den_nz)

/-- Finite bad-prime set for a two-prime Hecke chart `hb : D.HeckeBezoutTwo ℓ₁ ℓ₂`. -/
def heckeTwoBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) (N ℓ₁ ℓ₂ : ℕ) [Fact N.Prime]
    [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K] {hK : Module.finrank ℚ K = 2}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂)
    (base : HeckeBaseOne D fr K hK) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  ((((((B₀ ∪ {v | (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ heckeTwoTotalInt hb base)}) ∪
      {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = ℓ₁}) ∪
      {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = ℓ₂}) ∪
    {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) <
      (dPolyJ (exists_d_ne_zero_of_heckeBezoutTwo hb)).natDegree}) ∪
    baseOneSmallPrimes N K) ∪
    baseOneSmallPrimes (N * ℓ₁) K) ∪
  baseOneSmallPrimes (N * ℓ₂) K

theorem finite_heckeTwoBadPrimes {B₀ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₀ : B₀.Finite)
    (N ℓ₁ ℓ₂ : ℕ) [Fact N.Prime] [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    {hK : Module.finrank ℚ K = 2} {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W}
    {ε : ℤ} {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂)
    (base : HeckeBaseOne D fr K hK) :
    (heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base).Finite := by
  have hinj : Function.Injective
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
    fun a b hab ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hab)
  refine ((((((hB₀.union ?_).union ?_).union ?_).union ?_).union
    (finite_baseOneSmallPrimes N K)).union (finite_baseOneSmallPrimes (N * ℓ₁) K)).union
    (finite_baseOneSmallPrimes (N * ℓ₂) K)
  · have hne := heckeTwoTotalInt_ne_zero hb base
    have hsub : {v : HeightOneSpectrum (𝓞 ℚ) |
        (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ heckeTwoTotalInt hb base)} ⊆
        (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
          ((Finset.range ((heckeTwoTotalInt hb base).natAbs + 1) : Finset ℕ) : Set ℕ) := by
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.ofNat_dvd_left.mp hv)
      omega
    exact (Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Finset.finite_toSet _)).subset hsub
  · exact Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Set.finite_singleton ℓ₁)
  · exact Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Set.finite_singleton ℓ₂)
  · have hsub : {v : HeightOneSpectrum (𝓞 ℚ) |
        (Rat.HeightOneSpectrum.primesEquiv v : ℕ) <
          (dPolyJ (exists_d_ne_zero_of_heckeBezoutTwo hb)).natDegree} ⊆
        (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
          ((Finset.range (dPolyJ (exists_d_ne_zero_of_heckeBezoutTwo hb)).natDegree : Finset ℕ) :
            Set ℕ) := fun v hv ↦ by simpa using hv
    exact (Set.Finite.preimage (fun a _ b _ h ↦ hinj h) (Finset.finite_toSet _)).subset hsub

open scoped Classical in
private theorem exists_nbrHeegner_prime {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK) (ψ : SeparableClosure K →+* ℂ)
    (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
    {f : ℕ} [NeZero f] (hℓf : ¬ ℓ ∣ f) (hNf : ¬ N ∣ f)
    (hlt : 4 * ((N : ℤ) * (ℓ : ℤ)) ^ 2 < (f : ℤ) ^ 2 * |NumberField.discr K|)
    (hnd_f : base.H.cls hK f hNf ≠ base.H.cls' hK f hNf)
    {τ₀ : ℍ} (hτ₀ : IsHeegnerPoint hK ψ base.H f hNf 1 τ₀)
    (i : Fin (ℓ + 1)) :
    Nonempty (NbrHeegnerGen hK ψ base.H f ℓ
      (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (orbitMat ℓ i) • τ₀)) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓN_ne : ℓ ≠ N := fun h ↦ hℓN (h ▸ dvd_refl N)
  have hNfℓ : ¬ N ∣ f * ℓ := fun hd ↦ by
    rcases (Fact.out : N.Prime).dvd_mul.mp hd with h1 | h2
    · exact hNf h1
    · exact hℓN_ne ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).mp h2).symm
  have hA0 : (orbitMat ℓ i).val 1 0 = 0 := by
    have hmem : orbitMat ℓ i ∈ primitiveReps (ℓ : ℤ) := by
      rw [primitiveReps_eq_image_orbitMat hℓ]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact (mem_primitiveReps.mp hmem).1.1
  rcases hecke_orbit_isHeegnerPoint_any_prime hK ψ base.H hℓN_ne base.hmul base.hne f hℓf hNf
      base.hdiscr hlt 1 hτ₀ (orbitMat ℓ i) hA0 with ⟨c', hc'⟩ | ⟨c', _, hc'⟩
  · exact ⟨⟨f, inferInstance, dvd_mul_right f ℓ, hNf, hnd_f, c', hc'⟩⟩
  · exact ⟨⟨f * ℓ, inferInstance, dvd_refl _, hNfℓ,
      cls_ne_cls'_mul hK base.H f hNf hNfℓ hnd_f, c', hc'⟩⟩

open scoped Classical in
private theorem not_dvd_kolyvaginConductor_of_not_in {N ℓ : ℕ} [Fact N.Prime]
    {W : WeierstrassCurve ℚ} {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [IsTotallyComplex K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hℓ : ℓ.Prime)
    (hB₁_ℓ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ ℓ)
    (t : Finset (KolyvaginPlaceAway K W p B₁)) :
    ¬ ℓ ∣ kolyvaginConductor t := by
  intro hdvd
  have hmem : ∀ u : Finset (KolyvaginPlaceAway K W p B₁),
      ℓ ∣ u.prod (kolyvaginPrime K W p B₁) → ∃ r ∈ u, ℓ ∣ kolyvaginPrime K W p B₁ r := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro h; exact absurd (Nat.dvd_one.mp h) hℓ.ne_one
    | insert a u ha ih =>
      rw [Finset.prod_insert ha]; intro h
      rcases hℓ.dvd_mul.mp h with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a u, h1⟩
      · obtain ⟨r, hr, hlr⟩ := ih h2; exact ⟨r, Finset.mem_insert_of_mem hr, hlr⟩
  obtain ⟨r, _, hlr⟩ := hmem t hdvd
  exact hB₁_ℓ r.1.v r.2 ((Nat.prime_dvd_prime_iff_eq hℓ (kolyvaginPrime_prime r)).mp hlr).symm

set_option maxHeartbeats 800000 in
open scoped Classical in
private theorem frob_cong_heckeTwo_nonempty
    {N ℓ₁ ℓ₂ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK) (ψ : SeparableClosure K →+* ℂ)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hW : HeckeTwoAwayWitness hb M)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_small₁ : baseOneSmallPrimes (N * ℓ₁) K ⊆ B₁)
    (hB₁_small₂ : baseOneSmallPrimes (N * ℓ₂) K ⊆ B₁)
    (hB₁_ℓ₁ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ ℓ₁)
    (hB₁_ℓ₂ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ ℓ₂)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hB₁_m : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ hb.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (hb.m.den : ℤ)))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (hd_s : D.dVal hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s) 1 ≠ 0)
    (hd_f : D.dVal hK ψ base.H (kolyvaginConductor (s.erase q))
      (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1 ≠ 0)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    (hb.a_ℓ₁ * hb.a_ℓ₂) • ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • D.pointChart1 hK ψ base.H (kolyvaginConductor s)
          (not_dvd_kolyvaginConductor hK base.H s) (Or.inr base.hdiscr)
          (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small ⟨q, hq⟩) 1 hd_s) =
      (hb.a_ℓ₁ * hb.a_ℓ₂) • ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            D.pointChart1 hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr)
              (cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne) 1 hd_f) := by
  let q_p := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hq_p : q_p.Prime := kolyvaginPrime_prime q
  have : Fact q_p.Prime := ⟨hq_p⟩
  have hℓ₁ : ℓ₁.Prime := hb.hℓ₁
  have hℓ₂ : ℓ₂.Prime := hb.hℓ₂
  have hℓ₁q : ℓ₁ ≠ q_p := (hB₁_ℓ₁ q.1.v q.2).symm
  have hℓ₂q : ℓ₂ ≠ q_p := (hB₁_ℓ₂ q.1.v q.2).symm
  have hq_ndvd_f : ¬ q_p ∣ f :=
    not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
  have hℓ₁_ndvd_f : ¬ ℓ₁ ∣ f := not_dvd_kolyvaginConductor_of_not_in (N := N) hℓ₁ hB₁_ℓ₁ (s.erase q)
  have hℓ₂_ndvd_f : ¬ ℓ₂ ∣ f := not_dvd_kolyvaginConductor_of_not_in (N := N) hℓ₂ hB₁_ℓ₂ (s.erase q)
  have hq_ndvd_fℓ₁ : ¬ q_p ∣ f * ℓ₁ := fun hd ↦ by
    rcases hq_p.dvd_mul.mp hd with h1 | h2
    · exact hq_ndvd_f h1
    · exact hℓ₁q ((Nat.prime_dvd_prime_iff_eq hq_p hℓ₁).mp h2).symm
  have hq_ndvd_fℓ₂ : ¬ q_p ∣ f * ℓ₂ := fun hd ↦ by
    rcases hq_p.dvd_mul.mp hd with h1 | h2
    · exact hq_ndvd_f h1
    · exact hℓ₂q ((Nat.prime_dvd_prime_iff_eq hq_p hℓ₂).mp h2).symm
  have hq_ndvd_f12 : ¬ q_p ∣ f * (ℓ₁ * ℓ₂) := fun hd ↦ by
    rcases hq_p.dvd_mul.mp hd with h1 | h2
    · exact hq_ndvd_f h1
    · rcases hq_p.dvd_mul.mp h2 with h21 | h22
      · exact hℓ₁q ((Nat.prime_dvd_prime_iff_eq hq_p hℓ₁).mp h21).symm
      · exact hℓ₂q ((Nat.prime_dvd_prime_iff_eq hq_p hℓ₂).mp h22).symm
  have hfs_eq : f_s = f * q_p := (Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hq).symm.trans (mul_comm _ _)
  have hinert : (Ideal.span {(q_p : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]; exact q.1.w.isPrime
  have hNf : ¬ N ∣ f := not_dvd_kolyvaginConductor hK base.H (s.erase q)
  have hNfs : ¬ N ∣ f_s := not_dvd_kolyvaginConductor hK base.H s
  have hnd_f := cls_ne_cls'_of_nonempty_hecke hK base hB₁_small hne
  have hlt_f₁ : 4 * ((N : ℤ) * (ℓ₁ : ℤ)) ^ 2 < (f : ℤ) ^ 2 * |NumberField.discr K| := by
    simpa [Nat.cast_mul] using lt_conductor_sq_mul_abs_discr_of_nonempty hB₁_small₁ hne
  have hlt_f₂ : 4 * ((N : ℤ) * (ℓ₂ : ℤ)) ^ 2 < (f : ℤ) ^ 2 * |NumberField.discr K| := by
    simpa [Nat.cast_mul] using lt_conductor_sq_mul_abs_discr_of_nonempty hB₁_small₂ hne
  have hqM : ¬ ((q_p : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hle_fs : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  have hle_s_s12 : ringClassFieldOf K f_s ≤ ringClassFieldOf K (f_s * (ℓ₁ * ℓ₂)) :=
    ringClassFieldOf_le hK (dvd_mul_right f_s (ℓ₁ * ℓ₂))
  have hle_f_f12 : ringClassFieldOf K f ≤ ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) :=
    ringClassFieldOf_le hK (dvd_mul_right f (ℓ₁ * ℓ₂))
  have hle_f1_f12 : ringClassFieldOf K (f * ℓ₁) ≤ ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) :=
    ringClassFieldOf_le hK ⟨ℓ₂, by ring⟩
  have hle_f2_f12 : ringClassFieldOf K (f * ℓ₂) ≤ ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) :=
    ringClassFieldOf_le hK ⟨ℓ₁, by ring⟩
  have hle_f12_s12 : ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) ≤ ringClassFieldOf K (f_s * (ℓ₁ * ℓ₂)) :=
    ringClassFieldOf_le hK (Nat.mul_dvd_mul_right (conductorOf_dvd_of_subset _ (Finset.erase_subset q s)) _)
  have hle_s1_s12 : ringClassFieldOf K (f_s * ℓ₁) ≤ ringClassFieldOf K (f_s * (ℓ₁ * ℓ₂)) :=
    ringClassFieldOf_le hK ⟨ℓ₂, by ring⟩
  have hle_s2_s12 : ringClassFieldOf K (f_s * ℓ₂) ≤ ringClassFieldOf K (f_s * (ℓ₁ * ℓ₂)) :=
    ringClassFieldOf_le hK ⟨ℓ₁, by ring⟩
  have hle_f1_s1 : ringClassFieldOf K (f * ℓ₁) ≤ ringClassFieldOf K (f_s * ℓ₁) :=
    ringClassFieldOf_le hK (Nat.mul_dvd_mul_right (conductorOf_dvd_of_subset _ (Finset.erase_subset q s)) ℓ₁)
  have hle_f2_s2 : ringClassFieldOf K (f * ℓ₂) ≤ ringClassFieldOf K (f_s * ℓ₂) :=
    ringClassFieldOf_le hK (Nat.mul_dvd_mul_right (conductorOf_dvd_of_subset _ (Finset.erase_subset q s)) ℓ₂)
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  have hsplit_1 : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (ringClassFieldOf K (f * ℓ₁)).fixingSubgroup :=
    localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert hK (f * ℓ₁) hq_ndvd_fℓ₁
      (kolyvaginPlace_asIdeal_eq hK q) (localization q.1.w)
  have hsplit_2 : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (ringClassFieldOf K (f * ℓ₂)).fixingSubgroup :=
    localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert hK (f * ℓ₂) hq_ndvd_fℓ₂
      (kolyvaginPlace_asIdeal_eq hK q) (localization q.1.w)
  have hsplit_12 : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈
        (ringClassFieldOf K (f * (ℓ₁ * ℓ₂))).fixingSubgroup :=
    localGalois_le_fixingSubgroup_ringClassFieldOf_of_inert hK (f * (ℓ₁ * ℓ₂)) hq_ndvd_f12
      (kolyvaginPlace_asIdeal_eq hK q) (localization q.1.w)
  let Kw := q.1.w.adicCompletion K
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] q_p := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h; exact h
  obtain ⟨γ_12, hγ_12⟩ := abelianGalProj_surjective hle_s_s12 γ
  let γ₀ := abelianGalProj hle_fs γ
  let γ₀_12 := abelianGalProj hle_f12_s12 γ_12
  let γ_1 := abelianGalProj hle_s1_s12 γ_12
  let γ_2 := abelianGalProj hle_s2_s12 γ_12
  have hγ_1 : abelianGalProj (ringClassFieldOf_le hK (dvd_mul_right f_s ℓ₁)) γ_1 = γ := by
    rw [show γ_1 = abelianGalProj hle_s1_s12 γ_12 from rfl, abelianGalProj_comp, hγ_12]
  have hγ_2 : abelianGalProj (ringClassFieldOf_le hK (dvd_mul_right f_s ℓ₂)) γ_2 = γ := by
    rw [show γ_2 = abelianGalProj hle_s2_s12 γ_12 from rfl, abelianGalProj_comp, hγ_12]
  have hγ₀_eq : abelianGalProj hle_f_f12 γ₀_12 = γ₀ := by
    rw [show γ₀_12 = abelianGalProj hle_f12_s12 γ_12 from rfl, abelianGalProj_comp,
      show γ₀ = abelianGalProj hle_fs γ from rfl, ← hγ_12, abelianGalProj_comp]
  have hγ₀1_eq : abelianGalProj hle_f1_f12 γ₀_12 = abelianGalProj hle_f1_s1 γ_1 := by
    rw [show γ₀_12 = abelianGalProj hle_f12_s12 γ_12 from rfl,
      show γ_1 = abelianGalProj hle_s1_s12 γ_12 from rfl, abelianGalProj_comp, abelianGalProj_comp]
  have hγ₀2_eq : abelianGalProj hle_f2_f12 γ₀_12 = abelianGalProj hle_f2_s2 γ_2 := by
    rw [show γ₀_12 = abelianGalProj hle_f12_s12 γ_12 from rfl,
      show γ_2 = abelianGalProj hle_s2_s12 γ_12 from rfl, abelianGalProj_comp, abelianGalProj_comp]
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  let ιKw_1 := ringClassSplitToLocal K q.1.w (f * ℓ₁) hsplit_1
  let ιKw_2 := ringClassSplitToLocal K q.1.w (f * ℓ₂) hsplit_2
  let ιKw_12 := ringClassSplitToLocal K q.1.w (f * (ℓ₁ * ℓ₂)) hsplit_12
  let τ₀ := heegnerTau hK ψ base.H f hNf 1
  have hτ₀ := heegnerTau_spec hK ψ base.H f hNf 1
  obtain ⟨B₀, hB₀_mem, hB₀_pt⟩ := exists_primitiveRep_isHeegnerPoint_one hK ψ base.H f hq_ndvd_f
    hinert hNf (hfs_eq ▸ hNfs) (Or.inr base.hdiscr) hnd_f
  have hB₀_img : B₀ ∈ Finset.univ.image (orbitMat q_p) := by
    rwa [← primitiveReps_eq_image_orbitMat hq_p]
  obtain ⟨j, -, hj_eq⟩ := Finset.mem_image.mp hB₀_img
  let τ₁ := toGLReal (natCast_int_ne_zero q_p) (orbitMat q_p j) • τ₀
  have hτ₁ : IsHeegnerPoint hK ψ base.H f_s hNfs 1 τ₁ := by
    have htr : ∀ {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (_ : m₁ = m₂) (hm₁ : ¬ N ∣ m₁) (hm₂ : ¬ N ∣ m₂),
        IsHeegnerPoint hK ψ base.H m₁ hm₁ 1 τ₁ → IsHeegnerPoint hK ψ base.H m₂ hm₂ 1 τ₁ := by
      rintro m _ _ _ rfl _ _ hp; exact hp
    exact htr hfs_eq.symm (hfs_eq ▸ hNfs) hNfs (by simpa [τ₁, hj_eq] using hB₀_pt)
  let nbr₁ : (i' : Fin (ℓ₁ + 1)) → NbrHeegnerGen hK ψ base.H f ℓ₁
      (toGLReal (Nat.cast_ne_zero.mpr hℓ₁.ne_zero) (orbitMat ℓ₁ i') • τ₀) := fun i' ↦
    Classical.choice (exists_nbrHeegner_prime hK base ψ hℓ₁ hb.hℓ₁N hℓ₁_ndvd_f hNf hlt_f₁ hnd_f hτ₀ i')
  let nbr₂ : (j' : Fin (ℓ₂ + 1)) → NbrHeegnerGen hK ψ base.H f ℓ₂
      (toGLReal (Nat.cast_ne_zero.mpr hℓ₂.ne_zero) (orbitMat ℓ₂ j') • τ₀) := fun j' ↦
    Classical.choice (exists_nbrHeegner_prime hK base ψ hℓ₂ hb.hℓ₂N hℓ₂_ndvd_f hNf hlt_f₂ hnd_f hτ₀ j')
  have _ : ∀ i', NeZero (nbr₁ i').m := fun i' ↦ (nbr₁ i').hm_ne
  have _ : ∀ j', NeZero (nbr₂ j').m := fun j' ↦ (nbr₂ j').hm_ne
  let d₀_12 : ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) :=
    IntermediateField.inclusion hle_f_f12
      (heegnerValue hK ψ base.H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNf 1)
  let u₀_12 : ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) :=
    IntermediateField.inclusion hle_f_f12
      (heegnerValue hK ψ base.H f ((hW.hu.baseChange ℚ).ratExpr Fact.out) hNf 1)
  let v₁_12 : ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) :=
    IntermediateField.inclusion hle_f_f12
      (heegnerValue hK ψ base.H f ((hW.hv₁.baseChange ℚ).ratExpr Fact.out) hNf 1)
  let v₂_12 : ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) :=
    IntermediateField.inclusion hle_f_f12
      (heegnerValue hK ψ base.H f ((hW.hv₂.baseChange ℚ).ratExpr Fact.out) hNf 1)
  let d₁_12 : Fin (ℓ₁ + 1) → ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) := fun i' ↦
    IntermediateField.inclusion hle_f1_f12
      (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr₁ i').hm_dvd)
        (heegnerValue hK ψ base.H (nbr₁ i').m ((hW.hd.baseChange ℚ).ratExpr Fact.out)
          (nbr₁ i').hNm (nbr₁ i').c))
  let d₂_12 : Fin (ℓ₂ + 1) → ringClassFieldOf K (f * (ℓ₁ * ℓ₂)) := fun j' ↦
    IntermediateField.inclusion hle_f2_f12
      (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr₂ j').hm_dvd)
        (heegnerValue hK ψ base.H (nbr₂ j').m ((hW.hd.baseChange ℚ).ratExpr Fact.out)
          (nbr₂ j').hNm (nbr₂ j').c))
  have hbez_12 : u₀_12 * d₀_12 + v₁_12 * (∏ i' : Fin (ℓ₁ + 1), d₁_12 i') +
      v₂_12 * (∏ j' : Fin (ℓ₂ + 1), d₂_12 j') = (hb.m : ringClassFieldOf K (f * (ℓ₁ * ℓ₂))) := by
    apply RatExpr.psiRCF_injective ψ (f * (ℓ₁ * ℓ₂))
    simp only [map_add, map_mul, map_prod, map_ratCast]
    have hpsi_inc : ∀ {m : ℕ} [NeZero m]
        (hle : ringClassFieldOf K m ≤ ringClassFieldOf K (f * (ℓ₁ * ℓ₂)))
        (a : ringClassFieldOf K m),
        RatExpr.psiRCF ψ (f * (ℓ₁ * ℓ₂)) (IntermediateField.inclusion hle a) = RatExpr.psiRCF ψ m a :=
      fun _ _ ↦ rfl
    have hu_psi : RatExpr.psiRCF ψ (f * (ℓ₁ * ℓ₂)) u₀_12 = hb.u τ₀ :=
      (hpsi_inc _ _).trans (psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd_f 1 hτ₀)
    have hv₁_psi : RatExpr.psiRCF ψ (f * (ℓ₁ * ℓ₂)) v₁_12 = hb.v₁ τ₀ :=
      (hpsi_inc _ _).trans (psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd_f 1 hτ₀)
    have hv₂_psi : RatExpr.psiRCF ψ (f * (ℓ₁ * ℓ₂)) v₂_12 = hb.v₂ τ₀ :=
      (hpsi_inc _ _).trans (psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd_f 1 hτ₀)
    have hd_psi : RatExpr.psiRCF ψ (f * (ℓ₁ * ℓ₂)) d₀_12 = D.d τ₀ :=
      (hpsi_inc _ _).trans (psi_heegnerValue hK ψ base.H f _ hNf (Or.inr base.hdiscr) hnd_f 1 hτ₀)
    have hd₁_psi : ∀ i' : Fin (ℓ₁ + 1), RatExpr.psiRCF ψ (f * (ℓ₁ * ℓ₂)) (d₁_12 i') =
        D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ₁.ne_zero) (orbitMat ℓ₁ i') • τ₀) := fun i' ↦
      psi_heegnerValue hK ψ base.H (nbr₁ i').m _ (nbr₁ i').hNm (Or.inr base.hdiscr) (nbr₁ i').hnd
        (nbr₁ i').c (nbr₁ i').hτ
    have hd₂_psi : ∀ j' : Fin (ℓ₂ + 1), RatExpr.psiRCF ψ (f * (ℓ₁ * ℓ₂)) (d₂_12 j') =
        D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ₂.ne_zero) (orbitMat ℓ₂ j') • τ₀) := fun j' ↦
      psi_heegnerValue hK ψ base.H (nbr₂ j').m _ (nbr₂ j').hNm (Or.inr base.hdiscr) (nbr₂ j').hnd
        (nbr₂ j').c (nbr₂ j').hτ
    rw [hu_psi, hv₁_psi, hv₂_psi, hd_psi,
      Finset.prod_congr rfl fun i' _ ↦ hd₁_psi i', Finset.prod_congr rfl fun j' _ ↦ hd₂_psi j']
    have hp₁ : ∏ i' : Fin (ℓ₁ + 1),
        D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ₁.ne_zero) (orbitMat ℓ₁ i') • τ₀) =
        ∏ A ∈ primitiveReps (ℓ₁ : ℤ), D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ₁.ne_zero) A • τ₀) := by
      rw [primitiveReps_eq_image_orbitMat hℓ₁,
        Finset.prod_image (fun a _ b _ h ↦ orbitMat_injective ℓ₁ hℓ₁.one_lt h)]
    have hp₂ : ∏ j' : Fin (ℓ₂ + 1),
        D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ₂.ne_zero) (orbitMat ℓ₂ j') • τ₀) =
        ∏ B ∈ primitiveReps (ℓ₂ : ℤ), D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ₂.ne_zero) B • τ₀) := by
      rw [primitiveReps_eq_image_orbitMat hℓ₂,
        Finset.prod_image (fun a _ b _ h ↦ orbitMat_injective ℓ₂ hℓ₂.one_lt h)]
    rw [hp₁, hp₂]
    exact hb.bezout τ₀
  have hu_le : valuation Kw (ιKw_12 (γ₀_12.val u₀_12)) ≤ 1 :=
    valuation_heegnerValue_le_one hW.hM hW.hu hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hqM
      ((ιKw_12.toRingHom.comp γ₀_12.val.toRingHom).comp (IntermediateField.inclusion hle_f_f12).toRingHom)
  have hv₁_le : valuation Kw (ιKw_12 (γ₀_12.val v₁_12)) ≤ 1 :=
    valuation_heegnerValue_le_one hW.hM hW.hv₁ hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hqM
      ((ιKw_12.toRingHom.comp γ₀_12.val.toRingHom).comp (IntermediateField.inclusion hle_f_f12).toRingHom)
  have hv₂_le : valuation Kw (ιKw_12 (γ₀_12.val v₂_12)) ≤ 1 :=
    valuation_heegnerValue_le_one hW.hM hW.hv₂ hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hqM
      ((ιKw_12.toRingHom.comp γ₀_12.val.toRingHom).comp (IntermediateField.inclusion hle_f_f12).toRingHom)
  have hd_le : valuation Kw (ιKw_12 (γ₀_12.val d₀_12)) ≤ 1 :=
    valuation_heegnerValue_le_one hW.hM hW.hd hK ψ base.H f hNf (Or.inr base.hdiscr) hnd_f 1 hqM
      ((ιKw_12.toRingHom.comp γ₀_12.val.toRingHom).comp (IntermediateField.inclusion hle_f_f12).toRingHom)
  have hd₁_le : ∀ i' ∈ (Finset.univ : Finset (Fin (ℓ₁ + 1))),
      valuation Kw (ιKw_12 (γ₀_12.val (d₁_12 i'))) ≤ 1 := fun i' _ ↦
    valuation_heegnerValue_le_one hW.hM hW.hd hK ψ base.H (nbr₁ i').m (nbr₁ i').hNm
      (Or.inr base.hdiscr) (nbr₁ i').hnd (nbr₁ i').c hqM
      (((ιKw_12.toRingHom.comp γ₀_12.val.toRingHom).comp
        (IntermediateField.inclusion hle_f1_f12).toRingHom).comp
        (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr₁ i').hm_dvd)).toRingHom)
  have hd₂_le : ∀ j' ∈ (Finset.univ : Finset (Fin (ℓ₂ + 1))),
      valuation Kw (ιKw_12 (γ₀_12.val (d₂_12 j'))) ≤ 1 := fun j' _ ↦
    valuation_heegnerValue_le_one hW.hM hW.hd hK ψ base.H (nbr₂ j').m (nbr₂ j').hNm
      (Or.inr base.hdiscr) (nbr₂ j').hnd (nbr₂ j').c hqM
      (((ιKw_12.toRingHom.comp γ₀_12.val.toRingHom).comp
        (IntermediateField.inclusion hle_f2_f12).toRingHom).comp
        (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr₂ j').hm_dvd)).toRingHom)
  have hm_unit : valuation Kw (hb.m : Kw) = 1 :=
    valuation_ratCast_eq_one_of_not_dvd (hB₁_m q.1.v q.2).1 (hB₁_m q.1.v q.2).2
  have hbez_Kw :
      ιKw_12 (γ₀_12.val u₀_12) * ιKw_12 (γ₀_12.val d₀_12) +
        ιKw_12 (γ₀_12.val v₁_12) * (∏ i' : Fin (ℓ₁ + 1), ιKw_12 (γ₀_12.val (d₁_12 i'))) +
        ιKw_12 (γ₀_12.val v₂_12) * (∏ j' : Fin (ℓ₂ + 1), ιKw_12 (γ₀_12.val (d₂_12 j'))) =
      (hb.m : Kw) := by
    have h := congrArg (ιKw_12.toRingHom.comp γ₀_12.val.toRingHom) hbez_12
    simpa [map_add, map_mul, map_prod, map_ratCast] using h
  rcases valuation_eq_one_or_forall_nbr1_or_nbr2 hbez_Kw hu_le hv₁_le hv₂_le hd_le hd₁_le hd₂_le
      hm_unit with hd₀_u_12 | hnbr₁_u | hnbr₂_u
  · -- Case 1: `v(d(τ₀)) = 1`: Chart 1 directly, then multiply by `a_{ℓ₁} * a_{ℓ₂}`.
    congr 1
    have hd₀_eq : ιKw_12 (γ₀_12.val d₀_12) =
        ιKw (γ₀.val (heegnerValue hK ψ base.H f ((hW.hd.baseChange ℚ).ratExpr Fact.out) hNf 1)) := by
      change ιKw_12 (γ₀_12.val (IntermediateField.inclusion hle_f_f12 _)) = _
      rw [← AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hle_f_f12) γ₀_12.val]
      change ιKw_12 (IntermediateField.inclusion hle_f_f12 ((abelianGalProj hle_f_f12 γ₀_12).val _)) = _
      rw [hγ₀_eq, ringClassSplitToLocal_inclusion]
    exact frob_cong_nonempty_chart1_core hK base ψ hW.hM hW.hd hW.hA hW.hC hB₁_small hB₁_M hgood
      s q hq hne hd_s hd_f γ (hd₀_eq ▸ hd₀_u_12)
  · -- Case 2: all `T_{ℓ₁}`-neighbours are local units: get `a_{ℓ₁} • ...`, then multiply by `a_{ℓ₂}`.
    rw [mul_comm hb.a_ℓ₁ hb.a_ℓ₂, mul_zsmul, mul_zsmul]
    congr 1
    have hsum₁ : ∀ τ : ℍ,
        ∑ i : Fin (ℓ₁ + 1),
          D.base.param (toGLReal (Nat.cast_ne_zero.mpr hℓ₁.ne_zero) (orbitMat ℓ₁ i) • τ) =
          hb.a_ℓ₁ • D.base.param τ := fun τ ↦ by
      rw [← hb.hHecke₁ τ, primitiveReps_eq_image_orbitMat hℓ₁,
        Finset.sum_image (fun a _ b _ h ↦ orbitMat_injective ℓ₁ hℓ₁.one_lt h)]
    have hu₁ : ∀ i' : Fin (ℓ₁ + 1),
        haveI := (nbr₁ i').hm_ne
        valuation Kw (ιKw_1 ((abelianGalProj hle_f1_s1 γ_1).val
          (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr₁ i').hm_dvd)
            (heegnerValue hK ψ base.H (nbr₁ i').m ((hW.hd.baseChange ℚ).ratExpr Fact.out)
              (nbr₁ i').hNm (nbr₁ i').c)))) = 1 := fun i' ↦ by
      have heq : ιKw_12 (γ₀_12.val (d₁_12 i')) = ιKw_1 ((abelianGalProj hle_f1_s1 γ_1).val
          (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr₁ i').hm_dvd)
            (heegnerValue hK ψ base.H (nbr₁ i').m ((hW.hd.baseChange ℚ).ratExpr Fact.out)
              (nbr₁ i').hNm (nbr₁ i').c))) := by
        change ιKw_12 (γ₀_12.val (IntermediateField.inclusion hle_f1_f12 _)) = _
        rw [← AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hle_f1_f12) γ₀_12.val]
        change ιKw_12 (IntermediateField.inclusion hle_f1_f12 ((abelianGalProj hle_f1_f12 γ₀_12).val _)) = _
        rw [hγ₀1_eq, ringClassSplitToLocal_inclusion]
      exact heq ▸ hnbr₁_u i' (Finset.mem_univ i')
    exact frob_cong_nonempty_nbr_sum_core hK base ψ hW.hM hW.hd hW.hA hW.hC hB₁_small hgood
      s q hq hne ℓ₁ hq_ndvd_fℓ₁ hqM hd_s hd_f hsplit_1 γ γ_1 hγ_1 hτ₀ j hτ₁
      (fun i τ ↦ toGLReal (Nat.cast_ne_zero.mpr hℓ₁.ne_zero) (orbitMat ℓ₁ i) • τ) hb.a_ℓ₁ hsum₁
      (Equiv.ofBijective (heckePermIdx hℓ₁ j) (heckePermIdx_bijective hℓ₁ hq_p hℓ₁q j))
      (heckeStepIdx hq_p j)
      (fun i ↦ hecke_commute_Gamma0 hℓ₁ hq_p hℓ₁q D.base.param_smul j i τ₀)
      nbr₁ hu₁
  · -- Case 3: all `T_{ℓ₂}`-neighbours are local units: get `a_{ℓ₂} • ...`, then multiply by `a_{ℓ₁}`.
    rw [mul_zsmul, mul_zsmul]
    congr 1
    have hsum₂ : ∀ τ : ℍ,
        ∑ i : Fin (ℓ₂ + 1),
          D.base.param (toGLReal (Nat.cast_ne_zero.mpr hℓ₂.ne_zero) (orbitMat ℓ₂ i) • τ) =
          hb.a_ℓ₂ • D.base.param τ := fun τ ↦ by
      rw [← hb.hHecke₂ τ, primitiveReps_eq_image_orbitMat hℓ₂,
        Finset.sum_image (fun a _ b _ h ↦ orbitMat_injective ℓ₂ hℓ₂.one_lt h)]
    have hu₂ : ∀ j' : Fin (ℓ₂ + 1),
        haveI := (nbr₂ j').hm_ne
        valuation Kw (ιKw_2 ((abelianGalProj hle_f2_s2 γ_2).val
          (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr₂ j').hm_dvd)
            (heegnerValue hK ψ base.H (nbr₂ j').m ((hW.hd.baseChange ℚ).ratExpr Fact.out)
              (nbr₂ j').hNm (nbr₂ j').c)))) = 1 := fun j' ↦ by
      have heq : ιKw_12 (γ₀_12.val (d₂_12 j')) = ιKw_2 ((abelianGalProj hle_f2_s2 γ_2).val
          (IntermediateField.inclusion (ringClassFieldOf_le hK (nbr₂ j').hm_dvd)
            (heegnerValue hK ψ base.H (nbr₂ j').m ((hW.hd.baseChange ℚ).ratExpr Fact.out)
              (nbr₂ j').hNm (nbr₂ j').c))) := by
        change ιKw_12 (γ₀_12.val (IntermediateField.inclusion hle_f2_f12 _)) = _
        rw [← AlgHom.restrictNormalHom_commutes (IntermediateField.inclusion hle_f2_f12) γ₀_12.val]
        change ιKw_12 (IntermediateField.inclusion hle_f2_f12 ((abelianGalProj hle_f2_f12 γ₀_12).val _)) = _
        rw [hγ₀2_eq, ringClassSplitToLocal_inclusion]
      exact heq ▸ hnbr₂_u j' (Finset.mem_univ j')
    exact frob_cong_nonempty_nbr_sum_core hK base ψ hW.hM hW.hd hW.hA hW.hC hB₁_small hgood
      s q hq hne ℓ₂ hq_ndvd_fℓ₂ hqM hd_s hd_f hsplit_2 γ γ_2 hγ_2 hτ₀ j hτ₁
      (fun i τ ↦ toGLReal (Nat.cast_ne_zero.mpr hℓ₂.ne_zero) (orbitMat ℓ₂ i) • τ) hb.a_ℓ₂ hsum₂
      (Equiv.ofBijective (heckePermIdx hℓ₂ j) (heckePermIdx_bijective hℓ₂ hq_p hℓ₂q j))
      (heckeStepIdx hq_p j)
      (fun i ↦ hecke_commute_Gamma0 hℓ₂ hq_p hℓ₂q D.base.param_smul j i τ₀)
      nbr₂ hu₂

open scoped Classical in
/-- **Automatic `RingClassHeegnerPointsMul` constructor for a two-prime Hecke chart**:
discharges `(S1)`–`(S5)` with multiplier `hb.a_ℓ₁ * hb.a_ℓ₂` and a **FINITE** bad-prime set
`heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base`. -/
def ringClassHeegnerPointsOfHeckeTwoBase
    {N ℓ₁ ℓ₂ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ₁] [NeZero ℓ₂]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} {ε : ℤ}
    {fr : D.base.FrickeRelation ε} (hb : D.HeckeBezoutTwo ℓ₁ ℓ₂)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeckeBaseOne D fr K hK)
    {p : ℕ} [Fact p.Prime] (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v)
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p (heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base)) (τ : ℍ),
      ∑ A ∈ primitiveReps
          ((kolyvaginPrime K W p (heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base) q : ℕ) : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood₀ q.1.v fun h ↦
              q.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))) •
            D.base.param τ) :
    RingClassHeegnerPointsMul hK base.hdiscr σ₀ W p (heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base)
      (fun v hv ↦ hgood₀ v fun h ↦
        hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
      ε (hb.a_ℓ₁ * hb.a_ℓ₂) base.yK :=
  let hd_ne := exists_d_ne_zero_of_heckeBezoutTwo hb
  let ψ : SeparableClosure K →+* ℂ := embK σ₀ hK base.ιK
  have hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK :=
    RingHom.ext (embK_algebraMap σ₀ hK base.ιK)
  let hB₁_small : baseOneSmallPrimes N K ⊆ heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base :=
    fun _ hv ↦ Or.inl (Or.inl (Or.inr hv))
  let hB₁_small₁ : baseOneSmallPrimes (N * ℓ₁) K ⊆ heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base :=
    fun _ hv ↦ Or.inl (Or.inr hv)
  let hB₁_small₂ : baseOneSmallPrimes (N * ℓ₂) K ⊆ heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base :=
    Set.subset_union_right
  let hB₁_deg : ∀ v, v ∉ heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base →
      (dPolyJ hd_ne).natDegree ≤ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) :=
    fun _ hv ↦ not_lt.mp fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inr h))))
  let hB₁_ℓ₁ : ∀ v, v ∉ heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ ℓ₁ :=
    fun _ hv h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  let hB₁_ℓ₂ : ∀ v, v ∉ heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base →
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ ℓ₂ :=
    fun _ hv h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  let hB₁_M : ∀ v, v ∉ heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ heckeTwoAwayInt hb) :=
    fun _ hv h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _))))))))
  let hB₁_m : ∀ v, v ∉ heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ hb.m.num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (hb.m.den : ℤ)) :=
    fun _ hv ↦
      ⟨fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _) _)))))))),
       fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right h _) _) _) _))))))))⟩
  let hB₁_d₀ : ∀ v, v ∉ heckeTwoBadPrimes B₀ N ℓ₁ ℓ₂ K hb base →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.trace ℚ K base.d₀).den : ℤ)) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ (Algebra.norm ℚ base.d₀).num) ∧
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ ((Algebra.norm ℚ base.d₀).den : ℤ)) :=
    fun _ hv ↦
      ⟨fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)))))))),
       fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)))))))),
       fun h ↦ hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        (dvd_mul_of_dvd_right h _))))))))⟩
  let hgood := fun v hv ↦ hgood₀ v fun h ↦
    hv (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
  let hW := heckeTwoAwayWitness_of hb
  { y := fun s _ ↦ coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg s
    trace_y_empty := trace_y_empty_coreSystemPoint hd_ne hK base ψ hB₁_small hB₁_deg
    trace := fun s _ q hq ↦
      trace_coreSystemPoint hd_ne hK base ψ hψ hB₁_small hB₁_deg hgood hHecke s q hq
    frob_cong_mul := fun s _ q hq γ ↦ by
      rw [coreSystemPoint_of_nonempty hd_ne hK base ψ hB₁_small hB₁_deg ⟨q, hq⟩]
      by_cases hne : (s.erase q).Nonempty
      · rw [coreSystemPoint_of_nonempty hd_ne hK base ψ hB₁_small hB₁_deg hne]
        exact frob_cong_heckeTwo_nonempty hb hK base ψ hW hB₁_small hB₁_small₁ hB₁_small₂
          hB₁_ℓ₁ hB₁_ℓ₂ hB₁_M hB₁_m hgood s q hq hne _ _ γ
      · rw [coreSystemPoint_of_not_nonempty hd_ne hK base ψ hB₁_small hB₁_deg hne]
        congr 1
        exact frob_cong_singleton_core hK base ψ hψ hW.hM hW.hd hW.hA hW.hC hB₁_small hB₁_M
          hB₁_d₀ hgood s q hq hne _ γ
    τ₀ := complexConj σ₀ ψ
    τ₀_not_mem := complexConj_not_mem_fixingSubgroup σ₀ ψ
    σ' := fun s _ ↦ heckeConjSigma hK base ψ s
    t := fun s _ ↦ conjTorsion fr.T₀ s
    isOfFinAddOrder_t := fun s _ ↦ isOfFinAddOrder_conjTorsion fr.isOfFinAddOrder_T₀ s
    conj_y := fun s _ ↦
      conj_coreSystemPoint hd_ne hK base ψ hψ (isComplexConj_complexConj σ₀ ψ)
        (complexConj_not_mem_fixingSubgroup σ₀ ψ) hB₁_small hB₁_deg s }

end SystemHeckeTwo

end TauTrack.PrimeLevel
