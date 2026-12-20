/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.TwistFamily.DerivSeries
public import TauTrack.TwistFamily.TwistLFunction

/-!
# `L′(f ⊗ χ₋₈, 1)` as a rapidly convergent series, and its nonvanishing from a certificate

Let `f` be the newform of a `HalfDiffData N` (prime level `N`, Fricke relation
`f(−1/(Nz)) = −N z² f(z)`) with `χ₋₈(−N) = −1`. The twist `f ⊗ χ₋₈ = twistEight D` is a cusp form
on `Γ₁(N′)`, **`N′ = N · 8² = 64N`**, and Birch's twisting lemma (`FrickeLevel.twistForm_fricke_apply`)
gives, with `c₀ = −N`, `r = 8`, `ψ(−N) = −1`,

  `(f ⊗ χ₋₈)(−1/(N′z)) = c₀ r² ψ(−N) z² (f ⊗ χ₋₈)(z) = N′ z² (f ⊗ χ₋₈)(z)`  (`twistEight_fricke`),

i.e. `f ⊗ χ₋₈ ∣₂ W_{N′} = f ⊗ χ₋₈` for the Fricke matrix `W_{N′} = (0, −1; N′, 0)` with the
slash normalised by `det^{k−1}` (TauCeti's `normalizedFrickeOperatorCusp` eigenvalue `+1`); the
root number of `L(f ⊗ χ₋₈, s)` is `−1`.

* `deriv_L_twistEight_eq`: **`L′(f ⊗ χ₋₈, 1) = 2x Σ aₘ J(m x)`**, `x = 2π/√N′`, for any curve `M`
  with `aₙ(M) = aₙ(f ⊗ χ₋₈)` (the bound `|aₘ| ≤ m²` is Hasse's, `abs_LFunction_le_sq`).
* `deriv_L_twistEight_ne_zero_of_certificate`: **`L′(f ⊗ χ₋₈, 1) ≠ 0` from a rational certificate**
  (`DerivSeries.series_pos_of_certificate` with `C = 1`).
* `LFunction_eq_zero_of_two_dvd`: `a_m = 0` for even `m` when `a_{2^{e+1}} = 0`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Real WeierstrassCurve TauCeti TauCeti.Multiquadratic ModularForm CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.BSDLadder (HalfDiffData)
open TauTrack.BSDLadder.Rank37 (J)
open TauTrack.TwistFamily.DerivSeries

noncomputable section

namespace TauTrack.TwistFamily

/-! ### Coefficients -/

/-- **`|aₙ(M)| ≤ n²`** for every Weierstrass curve over `ℚ`: Hasse's `|aₙ| ≤ d(n)√n`
(`BSDBridge.abs_LFunction_le_card_divisors_mul_sqrt`) with `d(n) ≤ n`, `√n ≤ n`. -/
theorem abs_LFunction_le_sq (M : WeierstrassCurve ℚ) (n : ℕ) :
    |(M.LFunction n : ℝ)| ≤ 1 * (n : ℝ) ^ 2 := by
  have h := TauTrack.BSDBridge.abs_LFunction_le_card_divisors_mul_sqrt M n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : ((Nat.divisors n).card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hs : √(n : ℝ) ≤ n := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc |(M.LFunction n : ℝ)| ≤ ((Nat.divisors n).card : ℝ) * √(n : ℝ) := h
    _ ≤ (n : ℝ) * n := mul_le_mul hd hs (Real.sqrt_nonneg _) (by positivity)
    _ = 1 * (n : ℝ) ^ 2 := by ring

/-- **`aₘ = 0` for even `m`**, when the coefficients at `2^{e+1}` vanish (additive reduction at `2`). -/
theorem LFunction_eq_zero_of_two_dvd {M : WeierstrassCurve ℚ}
    (h2 : ∀ e : ℕ, M.LFunction (2 ^ (e + 1)) = 0) {m : ℕ} (hm : 2 ∣ m) : M.LFunction m = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact M.LFunction.map_zero
  obtain ⟨k, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0.ne'
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hm
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hm)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [M.isMultiplicative_LFunction.map_mul_of_coprime
    (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ho)), h2, zero_mul]

/-! ### The twist by `χ₋₈` -/

section HalfDiff

variable {N : ℕ} [NeZero N] (D : HalfDiffData N)

/-- **The Fricke relation of `f ⊗ χ₋₈` at level `N′ = 64N`** when `χ₋₈(−N) = −1`:
`(f ⊗ χ₋₈)(−1/(N′z)) = N′ z² (f ⊗ χ₋₈)(z)`. -/
theorem twistEight_fricke (hcop : Nat.Coprime N (-8 : ℤ).natAbs)
    (hχ : chi8 (-(N : ZMod (-8 : ℤ).natAbs)) = -1) (z : ℍ) :
    twistEight D (frickeGL ℝ (N * (-8 : ℤ).natAbs ^ 2) • z) =
      ((N * (-8 : ℤ).natAbs ^ 2 : ℕ) : ℂ) * (z : ℂ) ^ 2 * twistEight D z := by
  rw [twistEight, TauTrack.CentralValue32.FrickeLevel.twistForm_fricke_apply D.cusp
    (halfDiff_cusp_frickeGL_smul D) (isPrimitive_fundamentalDiscriminantCharCast hD8)
    (fundamentalDiscriminantCharCast_isQuadratic hD8) hcop z, chiD,
    fundamentalDiscriminantCharCast_apply, hχ]
  push_cast
  ring

variable {M : WeierstrassCurve ℚ}
  (hM : ∀ n : ℕ, (M.LFunction n : ℂ) = (qExpansion 1 (twistEight D)).coeff n)
include hM

theorem coeff_twistEight_eq_real (m : ℕ) :
    (qExpansion 1 (twistEight D)).coeff m = (((M.LFunction m : ℝ)) : ℂ) := by
  rw [← hM m]
  push_cast
  rfl

/-- **`L′(f ⊗ χ₋₈, 1) = 2x Σ aₘ(M) J(m x)`**, `x = 2π/√N′`, `N′ = 64N`. -/
theorem deriv_L_twistEight_eq (hcop : Nat.Coprime N (-8 : ℤ).natAbs)
    (hχ : chi8 (-(N : ZMod (-8 : ℤ).natAbs)) = -1) :
    deriv (ModularForm.L two_pos (twistEight D)) 1 =
      ((2 * xN (N * (-8 : ℤ).natAbs ^ 2) *
        ∑' m : ℕ, (M.LFunction m : ℝ) * J (m * xN (N * (-8 : ℤ).natAbs ^ 2)) : ℝ) : ℂ) :=
  deriv_L_eq_series (twistEight_fricke D hcop hχ) (one_mem_strictPeriods_Gamma1_map _)
    (coeff_twistEight_eq_real D hM) (abs_LFunction_le_sq M)

/-- **`L′(f ⊗ χ₋₈, 1) ≠ 0` from a rational certificate**: exact `aₘ(M)` for `m ≤ K` (the list
`v`), `ℓ ≤ J(x)`, `J(m x) ≤ Uₘ` where `aₘ < 0`, `1/x ≤ u'`, `e^{−x} ≤ q' < 1`, and
`u'² q'^{K+1}/(1 − q') − Σ_{2≤m≤K} min(aₘ, 0) Uₘ < ℓ`. -/
theorem deriv_L_twistEight_ne_zero_of_certificate (hcop : Nat.Coprime N (-8 : ℤ).natAbs)
    (hχ : chi8 (-(N : ZMod (-8 : ℤ).natAbs)) = -1)
    (K : ℕ) (hK : 1 ≤ K) (v : List ℤ) (hv : ∀ m, m ≤ K → M.LFunction m = v.getD m 0)
    (hv1 : v.getD 1 0 = 1) (ℓ : ℚ) (hℓ : (ℓ : ℝ) ≤ J (xN (N * (-8 : ℤ).natAbs ^ 2)))
    (U : List ℚ)
    (hU : ∀ m, 2 ≤ m → m ≤ K → v.getD m 0 < 0 →
      J (m * xN (N * (-8 : ℤ).natAbs ^ 2)) ≤ U.getD m 0)
    (u' q' : ℚ) (hu' : (xN (N * (-8 : ℤ).natAbs ^ 2))⁻¹ ≤ u')
    (hq' : exp (-xN (N * (-8 : ℤ).natAbs ^ 2)) ≤ q') (hq1 : q' < 1)
    (hcert : 1 * u' ^ 2 * q' ^ (K + 1) / (1 - q') -
      ∑ m ∈ Finset.Ico 2 (K + 1), (min (v.getD m 0 : ℚ) 0) * U.getD m 0 < ℓ) :
    deriv (ModularForm.L two_pos (twistEight D)) 1 ≠ 0 :=
  deriv_L_ne_zero_of_certificate (twistEight_fricke D hcop hχ)
    (one_mem_strictPeriods_Gamma1_map _) (coeff_twistEight_eq_real D hM) (abs_LFunction_le_sq M)
    K hK v (fun m hm ↦ by rw [hv m hm]) hv1 ℓ hℓ U hU u' q' 1 hu' hq' hq1 (by norm_num) hcert

end HalfDiff

end TauTrack.TwistFamily
