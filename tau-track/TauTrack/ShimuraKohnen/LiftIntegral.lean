module

public import TauTrack.ShimuraKohnen.TwistPoisson
public import TauTrack.ShimuraKohnen.PlusCuspBound
public import TauCeti.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-!
# The `D = −4` theta lift as an integral over `F₁` (round 5: CS-3, the `z`-laws, CS-4 seeds)

Let `H ∈ S⁺_{k−½}(Γ₀(4))` (`PlusCuspForm k`, `k = λ + 1` even) with components `h₀`, `h₁`
(`PlusCuspForm.hMu0`, `hMu1`), and let `√v K_μ = twKerV λ μ` be the twisted kernel of
`TwistPoisson`.

**CS-3(a), decay.** `norm_qser_le_exp_at` (a `q`-series without constant term at any height
`y₀ > 0`), hence **`exists_norm_hMu_le_exp`**: `|h_μ(τ)| ≤ C e^{−πv/2}` on `Im τ ≥ v₀`. (Directly
from the `q^{1/4}`-series and `QSummable`; Hecke's coefficient bound is not needed.)

**CS-3(b), the pairing.** `(h₀, h₁)` and `√v K_μ` have the *same* multiplier:
`S ↦ √τ^{2k−1} (1 + i)/2 · [[1, 1], [1, −1]]` (`hMu0_S`, `twKerV_S`, as `τ^λ √τ = √τ^{2λ+1}`) and
`T ↦ diag(1, −i)` (`hMu0_T`, `twKerV_T`). (So the remark in `TwistPoisson` that `(h₀, h₁)` is of
type `ρ` is corrected here: both are of the type there called `ρ*`, and the invariant pairing is
`Σ_μ h_μ \overline{√v K_μ}`.) The **lift density** (`liftDensity`)

`F_z(τ) = (h₀ \overline{√v K₀} + h₁ \overline{√v K₁})(τ, z) · v^{k−½}`

is therefore `SL₂(ℤ)`-invariant: **`liftDensity_T`**, **`liftDensity_S`** (unitarity of
`(1 + i)/2 · [[1, 1], [1, −1]]` and `|τ|^{2k−1} Im(−1/τ)^{k−½} = v^{k−½}`), **`liftDensity_smul`**.

**CS-3(c), integrability.** `continuous_twKer` (the series `twKer_eq_tsum` converges uniformly
on `Im τ > 4v₀`, `continuousOn_tsum`), `continuous_liftDensity`; on `𝒟ᵒ` (`v > √3/2`)
`|F_z| ≤ 2CL · v^{k} e^{−πv/2} ≤ 2CL · k! (2/π)^k` (`pow_mul_exp_le`, `norm_twKer_le`):
**`exists_bound_liftDensity`**, and with `vol(𝒟) = π/3` (Tau Ceti's `volume_fd_lt_top`)
**`integrableOn_liftDensity`**.

**The lift and its `z`-laws.** `shkLift H z = ∫_{𝒟ᵒ} F_z dμ`. From `twKer_smulT`, `twKer_smulS`
(`K(τ, −1/z) = z̄^{2λ} K(τ, z)`) and the conjugate in the pairing: **`shkLift_T`**:
`Φ(z + 1) = Φ(z)`, **`shkLift_S`**: `Φ(−1/z) = z^{2k−2} Φ(z)`; with Mathlib's
`slash_action_generators_SL2Z`, **`shkLiftSIF`**: `Φ` is a `SlashInvariantForm 𝒮ℒ (2k − 2)`.
(The `z`-laws need no parity of `k`; the `τ`-invariance uses `Even k` through `hMu_S`.)

**CS-4 seeds.** `pExpC_T`, `xiC_T`, `finite_identity_T` (a table mod 4: on the support
`ac₀ ≡ μ + β² (mod 4)`), `whatC_T`, **`twTerm_T`**: the `(a, d)`-term at `τ + 1` is `e(−μ/4)`
times the `(a, d + a)`-term at `τ`. With `twTerm_S` (index `(a, d) ↦ (−d, a)`) these are the
generators of the termwise `SL₂(ℤ)`-law, index action `(a, d) ↦ (a, d)γ`.

No named inputs. No novelty is claimed.

## Construction sheet: what is still missing for `Φ ∈ S_{2k−2}(SL₂(ℤ))`

`shkLiftSIF` plus (i) `MDifferentiable` and (ii) vanishing at `i∞` give a `CuspForm 𝒮ℒ (2k − 2)`
(template: Mathlib's `CuspForm.discriminant`). Both should come from the Fourier expansion
(Borcherds, Thm 7.1, as in `ShimuraPlus`), which needs the following.
1. **The kernel in Borcherds' form.** The `s^λ` coefficient of `twTheta_eq`: termwise
   `λ`-fold `s`-derivative of the `(a, d)`-sum (majorants for `e^{P}` and `θ_{1,ν}(τ, ξ)` uniform on
   `‖s‖ ≤ S`, as in `iteratedDeriv_twTheta`).
2. **The termwise law for every `γ`.** Compose `twTerm_S`, `twTerm_T` into a vector-valued law
   for `γ ∈ SL₂(ℤ)` (by induction on words in `S`, `T`, or via the Weil representation), and
   decompose `ℤ² ∖ {0} = ⊔_{n ≥ 1} n · {primitive}` with primitive `(c, d)` ↔ `Γ∞ \ SL₂(ℤ)`
   (`RankinSelberg/CosetSum.cosetOfPair`, two-to-one through `±`; the sign is handled by
   `twTheta_neg_s`). There is no `(0, 0)` term (`twTerm_zero_zero`).
3. **Unfolding with signs.** `∫_{𝒟ᵒ} Σ_γ G(γτ) dμ = ∫_{strip} G dμ` for complex `G`: the
   nonnegative version is `RankinSelberg.lintegral_strip_eq_lintegral_fdo` and the periodic one
   `setIntegral_strip_eq_iUnion`; what is missing is the domination `Σ_γ |G(γτ)|` integrable on
   `𝒟ᵒ` (from the decay of the `(0, n)`-terms) to exchange the sum and the integral.
4. **The `u`-integral.** `∫_0^1 h_μ \overline{(0, n)\text{-term}} du` picks
   `c(4n²/d²)` through `θ_{1,ν}` and the Gauss-sum weights `Ŵ_μ(0, b, n)`
   (`whatC`, `finite_identity`).
5. **The `v`-integral.** `∫_0^∞ v^{α} e^{−A/v − Bv} dv` at half-integral order, producing
   `e^{−2πny}`. Available: `Zeros/BesselK.mellin_exp_neg_add_div`
   (`= 2 (A/B)^{ν/2} K_ν(2√(AB))`), `besselK_one_half`, and Tau Ceti's `MacdonaldIntegral`,
   `positiveAxisBesselK_one_half`. Not found (declaration lists of `Zeros/BesselK.lean` and
   `TauCeti/Analysis/SpecialFunctions/Bessel/PositiveAxisK.lean`, 8 Dec 2026): the recurrence
   giving `K_{n+½}` for `n ≥ 1`, needed if the integral is taken after extracting `s^λ`.
6. **The match.** `Φ(z) = C_k Σ_{n ≥ 1} Σ_{d ∣ n} χ₋₄(d) d^{k−1} c(4n²/d²) qⁿ`, i.e. `A_4(n)` of
   `ShimuraPlus.shimuraLift_eq` at `t = 4` (check E of round 3), with an explicit `C_k`.
   Holomorphy and `Φ(i∞) = 0` then follow.

Classical: Borcherds, *Invent. Math.* 132 (1998), Thms 5.2, 7.1; Niwa, *Nagoya Math. J.* 56
(1975); Shintani, *Nagoya Math. J.* 58 (1975); Kohnen, *Math. Ann.* 271 (1985); Eichler–Zagier,
*The Theory of Jacobi Forms* (1985), Thm 5.4 `[memory]`; Hecke's bound and the finite volume
`π/3` of the fundamental domain (Shimura, *Introduction to the Arithmetic Theory of Automorphic
Functions*, §2.5 `[memory]`).
-/

@[expose] public section

open Complex Filter Topology Asymptotics MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## CS-3(a): exponential decay of `h₀`, `h₁` at the cusp -/

/-- A `q`-series without constant term decays at any height `y₀ > 0`:
`‖Σ b(N) e(Nx)‖ ≤ e^{−2π(Im x − y₀)} Σ ‖b(N)‖ e^{−2πN y₀}` for `Im x ≥ y₀`. -/
theorem norm_qser_le_exp_at {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ n ≤ 0, b n = 0) {y₀ : ℝ}
    (hy₀ : 0 < y₀) {x : ℂ} (hx : y₀ ≤ x.im) :
    ‖qser b x‖ ≤ Real.exp (-(2 * π * (x.im - y₀))) *
      ∑' n : ℤ, ‖b n‖ * Real.exp (-(2 * π * n * y₀)) := by
  have hs := hb y₀ hy₀
  rw [← tsum_mul_left]
  refine tsum_of_norm_bounded (hs.mul_left _).hasSum fun n ↦ ?_
  rw [norm_mul, norm_cexp_qn]
  rcases le_or_gt n 0 with hn | hn
  · simp [hb0 n hn]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hprod := mul_nonneg (mul_nonneg (sub_nonneg.2 hn1) (sub_nonneg.2 hx)) Real.pi_pos.le
    have h : Real.exp (-(2 * π * n * x.im)) ≤
        Real.exp (-(2 * π * (x.im - y₀))) * Real.exp (-(2 * π * n * y₀)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    calc ‖b n‖ * Real.exp (-(2 * π * n * x.im))
        ≤ ‖b n‖ * (Real.exp (-(2 * π * (x.im - y₀))) * Real.exp (-(2 * π * n * y₀))) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring

variable {k : ℤ} (H : PlusCuspForm k)

/-- **Exponential decay at the cusp**: on `Im τ ≥ v₀ > 0`,
`|h₀(τ)|, |h₁(τ)| ≤ C e^{−πv/2}` (the `q^{1/4}`-series have no constant term). -/
theorem exists_norm_hMu_le_exp {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ C, 0 ≤ C ∧ ∀ τ : ℂ, v₀ ≤ τ.im →
      ‖H.hMu0 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) ∧
        ‖H.hMu1 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) := by
  set S0 := ∑' n : ℤ, ‖resPart H.coeff 0 n‖ * Real.exp (-(2 * π * n * (v₀ / 4)))
  set S3 := ∑' n : ℤ, ‖resPart H.coeff 3 n‖ * Real.exp (-(2 * π * n * (v₀ / 4)))
  have hS0 : 0 ≤ S0 := tsum_nonneg fun n ↦ by positivity
  have hS3 : 0 ≤ S3 := tsum_nonneg fun n ↦ by positivity
  refine ⟨Real.exp (π * v₀ / 2) * (S0 + S3), by positivity, fun τ hτ ↦ ?_⟩
  have hx : v₀ / 4 ≤ (τ / 4).im := by rw [Complex.div_ofNat_im]; linarith
  have e : Real.exp (-(2 * π * ((τ / 4).im - v₀ / 4))) =
      Real.exp (π * v₀ / 2) * Real.exp (-(π * τ.im / 2)) := by
    rw [← Real.exp_add, Complex.div_ofNat_im]; congr 1; ring
  have h0 := norm_qser_le_exp_at (qsummable_resPart H.qsummable 0)
    (resPart_nonpos H.coeff_nonpos 0) (by positivity : 0 < v₀ / 4) hx
  have h3 := norm_qser_le_exp_at (qsummable_resPart H.qsummable 3)
    (resPart_nonpos H.coeff_nonpos 3) (by positivity : 0 < v₀ / 4) hx
  rw [e] at h0 h3
  have hP := mul_pos (Real.exp_pos (π * v₀ / 2)) (Real.exp_pos (-(π * τ.im / 2)))
  constructor
  · calc ‖H.hMu0 τ‖ = ‖qser (resPart H.coeff 0) (τ / 4)‖ := rfl
      _ ≤ _ := h0
      _ ≤ _ := by nlinarith [mul_nonneg hP.le hS3]
  · calc ‖H.hMu1 τ‖ = ‖qser (resPart H.coeff 3) (τ / 4)‖ := rfl
      _ ≤ _ := h3
      _ ≤ _ := by nlinarith [mul_nonneg hP.le hS0]

/-! ## CS-3(b): the lift density and its `SL₂(ℤ)`-invariance -/

theorem twKerV_T (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) :
    twKerV lam μ (τ + 1) z = cexp (-(π * I * μ / 2)) * twKerV lam μ τ z := by
  unfold twKerV
  rw [twKer_T, show (τ + 1).im = τ.im by simp]
  ring

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

/-- **The lift density** `Σ_μ h_μ(τ) \overline{√v K_μ(τ, z)} v^{k−½}`, `k = λ + 1`: the pairing
of the vector-valued form `(h₀, h₁)` of `H ∈ S⁺_{k−½}` with the twisted kernel. Both transform
with the same multiplier `√τ^{2k−1} (1 + i)/2 [[1, 1], [1, −1]]` under `S` and `diag(1, −i)`
under `T` (`hMu0_S`, `hMu0_T`; `twKerV_S`, `twKer_T`), so the density is `SL₂(ℤ)`-invariant. -/
noncomputable def liftDensity (z τ : ℍ) : ℂ :=
  (H.hMu0 τ * conj (twKerV lam 0 τ z) + H.hMu1 τ * conj (twKerV lam 1 τ z)) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem liftDensity_T (z τ : ℍ) :
    liftDensity H z (ModularGroup.T • τ) = liftDensity H z τ := by
  have hc : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  have hi : (ModularGroup.T • τ).im = τ.im := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]
  have e0 : cexp (-(π * I * ((0 : ℤ) : ℂ) / 2)) = 1 := by simp
  have e1 : cexp (-(π * I * ((1 : ℤ) : ℂ) / 2)) = -I := by
    rw [show -(π * I * ((1 : ℤ) : ℂ) / 2) = -π / 2 * I by push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I]
  unfold liftDensity
  rw [hc, hi, H.hMu0_T, H.hMu1_T, twKerV_T, twKerV_T, e0, e1]
  simp only [one_mul, map_mul, map_neg, Complex.conj_I, neg_neg]
  set R := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  linear_combination (-(H.hMu1 τ * conj (twKerV lam 1 τ z) * R)) * I_sq

theorem liftDensity_S (hk : Even ((lam : ℤ) + 1)) (z τ : ℍ) :
    liftDensity H z (ModularGroup.S • τ) = liftDensity H z τ := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have hτ0 : (τ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hτ
  set N := ‖(τ : ℂ)‖ with hN
  have hNpos : 0 < N := norm_pos_iff.mpr hτ0
  have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  have hi : (ModularGroup.S • τ).im = τ.im / N ^ 2 := by
    rw [← UpperHalfPlane.coe_im, hc, hN, ← Complex.normSq_eq_norm_sq, neg_div, one_div, neg_im,
      inv_im, neg_div, neg_neg, UpperHalfPlane.coe_im]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 2 * ((lam : ℤ) + 1) - 1 := ⟨_, rfl⟩
  have hs : ‖Complex.sqrt τ‖ ^ 2 = N := by rw [← norm_pow, Complex.sq_sqrt]
  have hz : ‖Complex.sqrt τ ^ m‖ ^ 2 = N ^ m := by
    rw [norm_zpow, sq, ← mul_zpow, ← sq, hs]
  have hI : ‖(1 + I) / 2‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have hr : (τ.im / N ^ 2) ^ ((lam : ℝ) + 1 / 2) = τ.im ^ ((lam : ℝ) + 1 / 2) / N ^ m := by
    rw [Real.div_rpow τ.im_pos.le (sq_nonneg N), ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show ((2 : ℕ) : ℝ) * ((lam : ℝ) + 1 / 2) = ((m : ℤ) : ℝ) by rw [hm]; push_cast; ring,
      Real.rpow_intCast]
  have hNm : ((N : ℂ) ^ m) ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hNpos.ne')
  obtain ⟨B, hB⟩ : ∃ B, B = Complex.sqrt τ ^ m * ((1 + I) / 2) := ⟨_, rfl⟩
  have hA : (τ : ℂ) ^ lam * (Complex.sqrt τ * ((1 + I) / 2)) = B := by
    rw [hB, hm, show 2 * ((lam : ℤ) + 1) - 1 = ((2 * lam + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_succ, pow_mul, Complex.sq_sqrt]
    ring
  have hBB : B * conj B = (N : ℂ) ^ m / 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hB, norm_mul, mul_pow, hz, hI]
    push_cast
    ring
  have hV0 : twKerV lam 0 (-1 / (τ : ℂ)) z = B * (twKerV lam 0 τ z + twKerV lam 1 τ z) := by
    rw [twKerV_S hτ z lam 0 (Or.inl rfl), hA]; push_cast; ring
  have hV1 : twKerV lam 1 (-1 / (τ : ℂ)) z = B * (twKerV lam 0 τ z - twKerV lam 1 τ z) := by
    rw [twKerV_S hτ z lam 1 (Or.inr rfl), hA]; push_cast; ring
  have hh0 : H.hMu0 (-1 / (τ : ℂ)) = B * (H.hMu0 τ + H.hMu1 τ) := by
    rw [H.hMu0_S hk hτ, hB, hm]
  have hh1 : H.hMu1 (-1 / (τ : ℂ)) = B * (H.hMu0 τ - H.hMu1 τ) := by
    rw [H.hMu1_S hk hτ, hB, hm]
  have hinv : (N : ℂ) ^ m * ((N : ℂ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ hNm
  unfold liftDensity
  rw [hc, hi, hh0, hh1, hV0, hV1, hr]
  simp only [map_mul, map_add, map_sub]
  push_cast
  set X := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  set P := H.hMu0 τ * conj (twKerV lam 0 τ z) + H.hMu1 τ * conj (twKerV lam 1 τ z)
  linear_combination (2 * P * X * ((N : ℂ) ^ m)⁻¹) * hBB + (P * X) * hinv

/-- **`SL₂(ℤ)`-invariance of the lift density** in `τ` (generated by `S`, `T`). -/
theorem liftDensity_smul (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (g : SL(2, ℤ)) (τ : ℍ) :
    liftDensity H z (g • τ) = liftDensity H z τ := by
  have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤
      invariantSubgroup (liftDensity H z) := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact liftDensity_S H hk z
    · exact liftDensity_T H z
  rw [SpecialLinearGroup.SL2Z_generators] at hle
  exact hle (Subgroup.mem_top g) τ

/-! ## Continuity in `τ` -/

theorem continuous_sgExp_uv (x y : ℝ) (s : ℂ) (a b c : ℤ) :
    Continuous fun p : ℝ × ℝ ↦ sgExp p.1 p.2 x y s a b c := by
  have h : (fun p : ℝ × ℝ ↦ sgExp p.1 p.2 x y s a b c) = fun p ↦
      sgExp 0 0 x y s a b c + (p.1 : ℂ) * (π * I * ((b : ℂ) ^ 2 - 4 * a * c) / 2) +
        (p.2 : ℂ) * (-(π * (((b : ℂ) ^ 2 - 4 * a * c) +
          2 * (((a : ℂ) * (x ^ 2 + y ^ 2) + b * x + c) / y) ^ 2) / 2)) := by
    funext p; unfold sgExp; push_cast; ring
  rw [h]
  exact (continuous_const.add
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- **`τ ↦ K_μ^{(λ)}(τ, z)` is continuous on `ℍ`**: the series `twKer_eq_tsum` converges
uniformly on `Im τ > 4v₀` (majorant `norm_qz_pow_mul_le`). -/
theorem continuous_twKer (lam : ℕ) (μ : ℤ) (z : ℍ) : Continuous fun τ : ℍ ↦ twKer lam μ τ z := by
  have heq : (fun τ : ℍ ↦ twKer lam μ τ z) = fun τ : ℍ ↦ ∑' Q : BQF, (wM4 μ Q.a Q.b Q.c : ℂ) *
      (qz z.re z.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp ((τ : ℂ) / 4).re ((τ : ℂ) / 4).im z.re z.im 0 Q.a Q.b Q.c)) :=
    funext fun τ ↦ twKer_eq_tsum τ.im_pos z lam μ
  rw [heq, continuous_iff_continuousAt]
  intro τ₀
  have hc4 : Continuous fun τ : ℍ ↦ (τ : ℂ) / 4 := UpperHalfPlane.continuous_coe.div_const 4
  set v₀ := ((τ₀ : ℂ) / 4).im / 2 with hv₀def
  have hpos : 0 < ((τ₀ : ℂ) / 4).im := by
    rw [Complex.div_ofNat_im]; exact div_pos τ₀.im_pos four_pos
  have hv₀ : 0 < v₀ := by rw [hv₀def]; positivity
  set U : Set ℍ := {τ | v₀ < ((τ : ℂ) / 4).im}
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.comp hc4)
  have hτ₀ : τ₀ ∈ U := by show v₀ < _; rw [hv₀def]; linarith
  have hδ : 0 < π * v₀ / (4 * majK z) := by have := majK_pos z; positivity
  refine (continuousOn_tsum (u := fun Q : BQF ↦ (lam.factorial : ℝ) *
      (Real.exp ((0 + 1) ^ 2 / (π * v₀ * z.im ^ 2)) *
        Real.exp (-(π * v₀ / (4 * majK z)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))))
    (fun Q ↦ ?_) (((summable_gauss3 hδ).mul_left _).mul_left _) ?_).continuousAt
    (hU.mem_nhds hτ₀)
  · have hP := (continuous_sgExp_uv z.re z.im 0 Q.a Q.b Q.c).comp
      ((Complex.continuous_re.comp hc4).prodMk (Complex.continuous_im.comp hc4))
    exact (continuous_const.mul (continuous_const.mul hP.cexp)).continuousOn
  · intro Q τ hτ
    rw [norm_mul]
    have hW : ‖(wM4 μ Q.a Q.b Q.c : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_wM4_le μ Q.a Q.b Q.c
    have hb := norm_qz_pow_mul_le (τ := (τ : ℂ) / 4) (w := 0) (S := 0) hv₀ z.im_pos
      ⟨le_of_lt hτ, le_rfl, le_rfl, by simp⟩ lam Q
    exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

theorem continuous_twKerV (lam : ℕ) (μ : ℤ) (z : ℍ) :
    Continuous fun τ : ℍ ↦ twKerV lam μ τ z :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (Complex.continuous_im.comp UpperHalfPlane.continuous_coe))).mul (continuous_twKer lam μ z)

theorem continuous_liftDensity (z : ℍ) : Continuous (liftDensity H z) := by
  unfold liftDensity
  exact (((continuous_hMu0 H).mul (Complex.continuous_conj.comp (continuous_twKerV lam 0 z))).add
    ((continuous_hMu1 H).mul (Complex.continuous_conj.comp (continuous_twKerV lam 1 z)))).mul
    (Complex.continuous_ofReal.comp
      (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ .inl τ.im_ne_zero))

/-! ## CS-3(c): a bound on `F₁` and integrability -/

/-- `v^m e^{−πv/2} ≤ m! (2/π)^m`. -/
theorem pow_mul_exp_le (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    v ^ m * Real.exp (-(π * v / 2)) ≤ m.factorial * (2 / π) ^ m := by
  have h := Real.pow_div_factorial_le_exp (x := π * v / 2) (hx := by positivity) (n := m)
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ hf] at h
  have he : Real.exp (π * v / 2) * Real.exp (-(π * v / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hv' : v ^ m = (π * v / 2) ^ m * (2 / π) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  rw [hv']
  have hE := Real.exp_pos (-(π * v / 2))
  have h2 : 0 ≤ (2 / π) ^ m := by positivity
  calc (π * v / 2) ^ m * (2 / π) ^ m * Real.exp (-(π * v / 2))
      = (2 / π) ^ m * ((π * v / 2) ^ m * Real.exp (-(π * v / 2))) := by ring
    _ ≤ (2 / π) ^ m * ((Real.exp (π * v / 2) * m.factorial) * Real.exp (-(π * v / 2))) := by
        gcongr
    _ = m.factorial * (2 / π) ^ m := by
        rw [mul_comm (Real.exp _) _, mul_assoc, he]; ring

/-- **The lift density is bounded on the fundamental domain** (exponential decay of `h_μ`,
boundedness of `K_μ` on `Im τ ≥ √3/2`). -/
theorem exists_bound_liftDensity (z : ℍ) :
    ∃ M, ∀ τ ∈ ModularGroup.fdo, ‖liftDensity H z τ‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hMu_le_exp H (v₀ := 1 / 2) (by norm_num)
  have hK0 := majK_pos z
  set L := (lam.factorial : ℝ) * (Real.exp (1 / (π * (1 / 8) * z.im ^ 2)) *
    ∑' Q : BQF, Real.exp (-(π * (1 / 8) / (4 * majK z)) *
      ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)))
  refine ⟨2 * C * L * ((lam + 1).factorial * (2 / π) ^ (lam + 1)), fun τ hτ ↦ ?_⟩
  have h3 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ
  have hv := τ.im_pos
  have hv2 : 1 / 2 ≤ τ.im := by nlinarith
  have hv' : 1 / 2 ≤ (τ : ℂ).im := hv2
  obtain ⟨e0, e1⟩ := hC τ hv'
  replace e0 : ‖H.hMu0 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) := e0
  replace e1 : ‖H.hMu1 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) := e1
  have hK : ∀ μ : ℤ, ‖twKer lam μ τ z‖ ≤ L := fun μ ↦
    norm_twKer_le (v₀ := 1 / 8) (y₀ := z.im) (M := majK z) (by norm_num) z.im_pos hK0
      (by rw [Complex.div_ofNat_im]; show 1 / 8 ≤ τ.im / 4; linarith) le_rfl le_rfl lam μ
  have hL : 0 ≤ L := (norm_nonneg _).trans (hK 0)
  have hV : ∀ μ : ℤ, ‖twKerV lam μ τ z‖ ≤ Real.sqrt τ.im * L := fun μ ↦ by
    unfold twKerV
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK μ) (Real.sqrt_nonneg _)
  have hpow : Real.sqrt τ.im * τ.im ^ ((lam : ℝ) + 1 / 2) = τ.im ^ (lam + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv, show (1 / 2 : ℝ) + ((lam : ℝ) + 1 / 2) =
      ((lam + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hR : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  have hE := Real.exp_pos (-(π * τ.im / 2))
  have hfin := pow_mul_exp_le (lam + 1) hv.le
  unfold liftDensity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  have hsum : ‖H.hMu0 τ * conj (twKerV lam 0 τ z) + H.hMu1 τ * conj (twKerV lam 1 τ z)‖ ≤
      2 * (C * Real.exp (-(π * τ.im / 2))) * (Real.sqrt τ.im * L) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have a0 := mul_le_mul e0 (hV 0) (norm_nonneg _) (by positivity)
    have a1 := mul_le_mul e1 (hV 1) (norm_nonneg _) (by positivity)
    linarith
  calc ‖H.hMu0 τ * conj (twKerV lam 0 τ z) + H.hMu1 τ * conj (twKerV lam 1 τ z)‖ *
        τ.im ^ ((lam : ℝ) + 1 / 2)
      ≤ 2 * (C * Real.exp (-(π * τ.im / 2))) * (Real.sqrt τ.im * L) *
          τ.im ^ ((lam : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_right hsum hR
    _ = 2 * C * L * (τ.im ^ (lam + 1) * Real.exp (-(π * τ.im / 2))) := by
        rw [← hpow]; ring
    _ ≤ 2 * C * L * ((lam + 1).factorial * (2 / π) ^ (lam + 1)) := by
        gcongr

/-- **CS-3: the lift density is integrable over the fundamental domain** `𝒟ᵒ` (bounded and
continuous, and `vol(𝒟) = π/3 < ∞`, Tau Ceti's `volume_fd_lt_top`). -/
theorem integrableOn_liftDensity (z : ℍ) :
    IntegrableOn (liftDensity H z) ModularGroup.fdo volume := by
  obtain ⟨M, hM⟩ := exists_bound_liftDensity H z
  have hsub : ModularGroup.fdo ⊆ ModularGroup.fd := fun τ h ↦ by
    rw [ModularGroup.fdo_eq_interior_fd] at h; exact interior_subset h
  refine Measure.integrableOn_of_bounded (M := M)
    ((measure_mono hsub).trans_lt ModularGroup.volume_fd_lt_top).ne
    (continuous_liftDensity H z).aestronglyMeasurable ?_
  exact (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
    (Filter.Eventually.of_forall hM)

/-! ## The lift and its `z`-laws -/

/-- **The twisted theta lift** of `H ∈ S⁺_{k−½}` (`k = λ + 1`, `D = −4`):
`Φ(z) = ∫_{𝒟ᵒ} Σ_μ h_μ(τ) \overline{√v K_μ^{(λ)}(τ, z)} v^{k−½} dμ(τ)`. -/
noncomputable def shkLift (z : ℍ) : ℂ := ∫ τ in ModularGroup.fdo, liftDensity H z τ

theorem twKerV_smulT (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) :
    twKerV lam μ τ (ModularGroup.T • z) = twKerV lam μ τ z := by
  unfold twKerV
  rw [twKer_smulT lam μ hμ]

theorem twKerV_smulS {τ : ℂ} (hτ : 0 < τ.im) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (z : ℍ) :
    twKerV lam μ τ (ModularGroup.S • z) =
      ((z.re : ℂ) - z.im * I) ^ (2 * lam) * twKerV lam μ τ z := by
  unfold twKerV
  rw [twKer_smulS hτ lam μ hμ]
  ring

theorem liftDensity_smulT_z (z τ : ℍ) :
    liftDensity H (ModularGroup.T • z) τ = liftDensity H z τ := by
  unfold liftDensity
  rw [twKerV_smulT lam 0 (Or.inl rfl), twKerV_smulT lam 1 (Or.inr rfl)]

theorem liftDensity_smulS_z (z τ : ℍ) :
    liftDensity H (ModularGroup.S • z) τ = (z : ℂ) ^ (2 * lam) * liftDensity H z τ := by
  have hz : ((z.re : ℝ) : ℂ) + (z.im : ℂ) * I = (z : ℂ) := by
    rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, Complex.re_add_im]
  have hc : conj (((z.re : ℂ) - z.im * I) ^ (2 * lam)) = (z : ℂ) ^ (2 * lam) := by
    rw [map_pow, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, ← hz]
    ring
  unfold liftDensity
  rw [twKerV_smulS τ.im_pos lam 0 (Or.inl rfl), twKerV_smulS τ.im_pos lam 1 (Or.inr rfl),
    map_mul, map_mul, hc]
  ring

/-- **The lift is invariant under `z ↦ z + 1`.** -/
theorem shkLift_T (z : ℍ) : shkLift H (ModularGroup.T • z) = shkLift H z := by
  unfold shkLift
  simp_rw [liftDensity_smulT_z]

/-- **The lift has weight `2k − 2 = 2λ` under `z ↦ −1/z`**: `Φ(−1/z) = z^{2k−2} Φ(z)`. -/
theorem shkLift_S (z : ℍ) :
    shkLift H (ModularGroup.S • z) = (z : ℂ) ^ (2 * lam) * shkLift H z := by
  unfold shkLift
  simp_rw [liftDensity_smulS_z]
  exact integral_const_mul _ _

theorem shkLift_slash_S :
    (shkLift H) ∣[((2 * lam : ℕ) : ℤ)] ModularGroup.S = shkLift H := by
  ext z
  rw [ModularForm.slash_action_eq'_iff, shkLift_S]
  simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_one, Int.cast_zero, one_mul, add_zero, zpow_natCast]

theorem shkLift_slash_T :
    (shkLift H) ∣[((2 * lam : ℕ) : ℤ)] ModularGroup.T = shkLift H := by
  ext z
  rw [ModularForm.slash_action_eq'_iff, shkLift_T]
  simp [ModularGroup.T]

/-- **The lift is a slash-invariant form of weight `2k − 2` for `SL₂(ℤ)`** (from the `S`- and
`T`-laws, `slash_action_generators_SL2Z`). Holomorphy and vanishing at `i∞` are CS-4. -/
noncomputable def shkLiftSIF : SlashInvariantForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) where
  toFun := shkLift H
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z (shkLift_slash_S H) (shkLift_slash_T H) A

/-! ## CS-4 seed: the termwise `T`-law of the twisted Borcherds form -/

theorem pExpC_T (u v x y : ℝ) (s A D : ℂ) :
    pExpC (u + 1) v x y s A D = pExpC u v x y s A (D + A) := by
  unfold pExpC; push_cast; ring

theorem xiC_T (u v x y : ℝ) (s A D : ℂ) : xiC (u + 1) v x y s A D = xiC u v x y s A (D + A) := by
  unfold xiC; push_cast; ring

/-- The finite identity behind the termwise `T`-law (a table mod 4): on the support
`ac₀ ≡ μ + β² (mod 4)`, so `e(ac₀/4) = e(μ/4) i^{β²}`. -/
theorem finite_identity_T (μ a d : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    (whRe μ a 0 d = (1 - μ) * whRe μ a 0 (d + a) + μ * whIm μ a 0 (d + a) ∧
      whIm μ a 0 d = (1 - μ) * whIm μ a 0 (d + a) - μ * whRe μ a 0 (d + a)) ∧
    (-whIm μ a 2 d = (1 - μ) * whRe μ a 2 (d + a) + μ * whIm μ a 2 (d + a) ∧
      whRe μ a 2 d = (1 - μ) * whIm μ a 2 (d + a) - μ * whRe μ a 2 (d + a)) := by
  rw [whRe_emod μ a 0 d, whRe_emod μ a 0 (d + a), whIm_emod μ a 0 d, whIm_emod μ a 0 (d + a),
    whRe_emod μ a 2 d, whRe_emod μ a 2 (d + a), whIm_emod μ a 2 d, whIm_emod μ a 2 (d + a),
    show (d + a) % 4 = (d % 4 + a % 4) % 4 by omega]
  obtain ⟨A, hA, hA0, hA4⟩ : ∃ A, a % 4 = A ∧ 0 ≤ A ∧ A < 4 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨D, hD, hD0, hD4⟩ : ∃ D, d % 4 = D ∧ 0 ≤ D ∧ D < 4 := ⟨_, rfl, by omega, by omega⟩
  rw [hA, hD]
  rcases hμ with rfl | rfl <;> interval_cases A <;> interval_cases D <;> decide

theorem whatC_T (μ a d : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    whatC μ a 0 d = cexp (-(π * I * μ / 2)) * whatC μ a 0 (d + a) ∧
      I * whatC μ a 2 d = cexp (-(π * I * μ / 2)) * whatC μ a 2 (d + a) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := finite_identity_T μ a d hμ
  have e : cexp (-(π * I * μ / 2)) = 1 - μ - μ * I := by
    rcases hμ with rfl | rfl
    · simp
    · rw [show -(π * I * ((1 : ℤ) : ℂ) / 2) = -π / 2 * I by push_cast; ring,
        Complex.exp_neg_pi_div_two_mul_I]
      push_cast; ring
  have c1 : (whRe μ a 0 d : ℂ) = (1 - μ) * whRe μ a 0 (d + a) + μ * whIm μ a 0 (d + a) := by
    exact_mod_cast h1
  have c2 : (whIm μ a 0 d : ℂ) = (1 - μ) * whIm μ a 0 (d + a) - μ * whRe μ a 0 (d + a) := by
    exact_mod_cast h2
  have c3 : -(whIm μ a 2 d : ℂ) = (1 - μ) * whRe μ a 2 (d + a) + μ * whIm μ a 2 (d + a) := by
    exact_mod_cast h3
  have c4 : (whRe μ a 2 d : ℂ) = (1 - μ) * whIm μ a 2 (d + a) - μ * whRe μ a 2 (d + a) := by
    exact_mod_cast h4
  have hμμ : (μ : ℂ) * μ = μ := by rcases hμ with rfl | rfl <;> norm_num
  simp only [whatC_eq, e]
  constructor
  · linear_combination c1 + I * c2 + ((μ : ℂ) * whIm μ a 0 (d + a)) * I_sq
  · linear_combination c3 + I * c4 +
      ((whIm μ a 2 d : ℂ) + (μ : ℂ) * whIm μ a 2 (d + a)) * I_sq

/-- **The termwise `T`-law**: the `(a, d)`-term at `τ + 1` is `e(−μ/4)` times the `(a, d + a)`-term
at `τ`. With `twTerm_S` (`(a, d) ↦ (−d, a)`) these are the generators of the termwise
`SL₂(ℤ)`-law, index action `(a, d) ↦ (a, d) γ`. -/
theorem twTerm_T (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) (s : ℂ) (p : ℤ × ℤ) :
    twTerm μ (τ + 1) z s p = cexp (-(π * I * μ / 2)) * twTerm μ τ z s (p.1, p.2 + p.1) := by
  obtain ⟨a, d⟩ := p
  obtain ⟨h0, h2⟩ := whatC_T μ a d hμ
  unfold twTerm
  dsimp only
  rw [show (τ + 1).re = τ.re + 1 by simp, show (τ + 1).im = τ.im by simp, pExpC_T, xiC_T,
    thetaMu0_T, thetaMu1_T, show ((d : ℂ) / 2 + (a : ℂ) / 2) = (((d + a : ℤ) : ℂ) / 2) by
      push_cast; ring]
  set ξ := xiC τ.re τ.im z.re z.im (2 * s) ((a : ℂ) / 2) (((d + a : ℤ) : ℂ) / 2)
  set P := pExpC τ.re τ.im z.re z.im (2 * s) ((a : ℂ) / 2) (((d + a : ℤ) : ℂ) / 2)
  linear_combination (cexp P * thetaMu0 τ ξ) * h0 + (cexp P * thetaMu1 τ ξ) * h2

end TauTrack.ShimuraKohnen
