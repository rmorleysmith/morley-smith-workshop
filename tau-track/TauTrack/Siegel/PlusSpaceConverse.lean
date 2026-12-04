import TauTrack.Siegel.PlusSpaceCusps

/-!
# From Kohnen's plus space back to Jacobi forms of index one

Stage 3 of `docs/GENUS-TWO-GOALS.md` P2: the converse of `toPlusCuspForm`.

For `h = Σ c(N) q^N` in `PlusCuspForm k` (`k` even), split `c` by `N mod 4` and put
`h_μ(τ) = Σ_{N ≡ −μ² (4)} c(N) e^{2πiNτ/4}` for `μ = 0, 1` (`hMu0`, `hMu1`). Then
`φ(τ, z) = h₀(τ) θ_{1,0}(τ, z) + h₁(τ) θ_{1,1}(τ, z)` is a Jacobi cusp form of weight `k` and
index 1 with coefficients `c(4n − r²)` (Eichler–Zagier, Theorem 5.4, the direction
`M⁺_{k−1/2} → J_{k,1}`, here for cusp forms).

The `S`-law of `(h₀, h₁)` comes from two elements of `Γ₀(4)`:
* `γ₁ = (1 0; 4 1)` sends `(τ − 1)/4` to `−1/(4τ) + ¼`;
* `γ₃ = (3 2; 4 3)` sends `(τ − 3)/4` to `−1/(4τ) + ¾`.
A shift by a quarter multiplies the two residue classes by `1` and `i^{3j}`, so the two laws are
two linear equations for `h₀(−1/τ)` and `h₁(−1/τ)`. The plus condition is what makes two equations
enough.
-/

open Complex Filter Topology
open scoped Real MatrixGroups UpperHalfPlane

namespace TauTrack.Siegel.PlusSpace

open TauTrack.Siegel TauCeti CongruenceSubgroup

/-! ## Residue classes mod 4 -/

/-- `b` cut to the residue class `ρ (mod 4)`. -/
def resPart (b : ℤ → ℂ) (ρ N : ℤ) : ℂ := if N % 4 = ρ then b N else 0

theorem resPart_ne_zero {b : ℤ → ℂ} {ρ N : ℤ} (h : resPart b ρ N ≠ 0) : N % 4 = ρ := by
  unfold resPart at h
  split_ifs at h with hN
  · exact hN
  · exact absurd rfl h

theorem norm_resPart_le (b : ℤ → ℂ) (ρ N : ℤ) : ‖resPart b ρ N‖ ≤ ‖b N‖ := by
  unfold resPart; split_ifs <;> simp

theorem qsummable_resPart {b : ℤ → ℂ} (hb : QSummable b) (ρ : ℤ) : QSummable (resPart b ρ) :=
  fun y hy ↦ (hb y hy).of_nonneg_of_le (fun N ↦ by positivity)
    (fun N ↦ mul_le_mul_of_nonneg_right (norm_resPart_le b ρ N) (Real.exp_pos _).le)

theorem resPart_nonpos {b : ℤ → ℂ} (hb0 : ∀ N ≤ 0, b N = 0) (ρ : ℤ) :
    ∀ N ≤ 0, resPart b ρ N = 0 :=
  fun N hN ↦ by simp [resPart, hb0 N hN]

theorem resPart_add {b : ℤ → ℂ} (hplus : ∀ N, b N ≠ 0 → N % 4 = 0 ∨ N % 4 = 3) (N : ℤ) :
    resPart b 0 N + resPart b 3 N = b N := by
  unfold resPart
  by_cases h : b N = 0
  · simp [h]
  rcases hplus N h with h0 | h3
  · simp [h0]
  · simp [h3]

/-- **Shifting by quarters**: if `b` lives on `N ≡ ρ (mod 4)`, then
`Σ b(N) e^{2πiN(w + j/4)} = i^{ρj} Σ b(N) e^{2πiNw}`. -/
theorem qser_add_quarter {b : ℤ → ℂ} {ρ : ℕ} (hb : ∀ N, b N ≠ 0 → N % 4 = (ρ : ℤ)) (j : ℕ)
    (w : ℂ) : qser b (w + j / 4) = I ^ (ρ * j) * qser b w := by
  unfold qser
  rw [← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  by_cases h : b N = 0
  · simp [h]
  have hd := Int.emod_add_mul_ediv N 4
  rw [hb N h] at hd
  have hdC : (N : ℂ) = (ρ : ℂ) + 4 * ((N / 4 : ℤ) : ℂ) := by exact_mod_cast hd.symm
  have e : 2 * π * I * ((N : ℂ) * (w + j / 4)) = 2 * π * I * (N * w) +
      (((N / 4) * j : ℤ) : ℂ) * (2 * π * I) + ((ρ * j : ℕ) : ℂ) * (π / 2 * I) := by
    push_cast
    linear_combination (π * I * j / 2) * hdC
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]
  ring

/-- `Σ b(N) q^N` splits over `N ≡ 0` and `N ≡ 3 (mod 4)`. -/
theorem qser_eq_resPart_add {b : ℤ → ℂ} (hb : QSummable b) (hb0 : ∀ N ≤ 0, b N = 0)
    (hplus : ∀ N, b N ≠ 0 → N % 4 = 0 ∨ N % 4 = 3) {w : ℂ} (hw : 0 < w.im) :
    qser b w = qser (resPart b 0) w + qser (resPart b 3) w := by
  unfold qser
  rw [← (summable_qser (qsummable_resPart hb 0) (resPart_nonpos hb0 0) hw).tsum_add
    (summable_qser (qsummable_resPart hb 3) (resPart_nonpos hb0 3) hw)]
  refine tsum_congr fun N ↦ ?_
  rw [← add_mul, resPart_add hplus]

/-! ## The two components `h₀`, `h₁` and their `S`-law -/

/-- `γ₁ = (1 0; 4 1) ∈ Γ₀(4)`. -/
def plusGammaOne : SL(2, ℤ) := ⟨!![1, 0; 4, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- `γ₃ = (3 2; 4 3) ∈ Γ₀(4)`. -/
def plusGammaThree : SL(2, ℤ) := ⟨!![3, 2; 4, 3], by norm_num [Matrix.det_fin_two_of]⟩

theorem plusGammaOne_mem : plusGammaOne ∈ Gamma0 4 := by
  rw [Gamma0_mem]
  show ((4 : ℤ) : ZMod 4) = 0
  decide

theorem plusGammaThree_mem : plusGammaThree ∈ Gamma0 4 := by
  rw [Gamma0_mem]
  show ((4 : ℤ) : ZMod 4) = 0
  decide

theorem im_neg_inv_div_four_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ / 4).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [Complex.div_ofNat_im, Complex.div_im]
  simp only [neg_re, one_re, neg_im, one_im, neg_zero, zero_mul, zero_div, neg_mul, one_mul,
    zero_sub, neg_div, neg_neg]
  exact div_pos (div_pos hτ (Complex.normSq_pos.mpr hτ0)) (by norm_num)

theorem I_pow_three_mul_one : I ^ (3 * 1) = -I := by
  rw [show 3 * 1 = 2 + 1 by rfl, pow_succ, I_sq]; ring

theorem I_pow_three_mul_three : I ^ (3 * 3) = I := by
  rw [show 3 * 3 = 2 * 4 + 1 by rfl, pow_succ, pow_mul, I_sq]; norm_num

theorem neg_I_zpow_of_even {k : ℤ} (hk : Even k) : (-I) ^ (2 * k - 1) = I := by
  obtain ⟨t, rfl⟩ := hk
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  rw [show 2 * (t + t) - 1 = 4 * t - 1 by ring, zpow_sub₀ hI, zpow_mul, zpow_one,
    show ((-I : ℂ) ^ (4 : ℤ)) = 1 by rw [zpow_ofNat]; ring_nf; rw [I_pow_four], one_zpow,
    one_div, inv_neg, inv_I, neg_neg]

namespace PlusCuspForm

variable {k : ℤ} (H : PlusCuspForm k)

/-- `h₀(τ) = Σ_{N ≡ 0 (4)} c(N) e^{2πiNτ/4}`, the component of `h` paired with `θ_{1,0}`. -/
noncomputable def hMu0 (τ : ℂ) : ℂ := qser (resPart H.coeff 0) (τ / 4)

/-- `h₁(τ) = Σ_{N ≡ 3 (4)} c(N) e^{2πiNτ/4}`, the component of `h` paired with `θ_{1,1}`. -/
noncomputable def hMu1 (τ : ℂ) : ℂ := qser (resPart H.coeff 3) (τ / 4)

/-- `h(x + j/4) = h₀-part + i^{3j} h₁-part`. -/
theorem qser_coeff_add_quarter {x : ℂ} (hx : 0 < x.im) (j : ℕ) :
    qser H.coeff (x + j / 4) =
      qser (resPart H.coeff 0) x + I ^ (3 * j) * qser (resPart H.coeff 3) x := by
  have hx' : 0 < (x + j / 4).im := by
    have : ((j : ℂ) / 4).im = 0 := by simp
    rw [add_im, this, add_zero]; exact hx
  rw [qser_eq_resPart_add H.qsummable H.coeff_nonpos H.coeff_plus hx',
    qser_add_quarter (ρ := 0) (fun N h ↦ by simpa using resPart_ne_zero h),
    qser_add_quarter (ρ := 3) (fun N h ↦ by simpa using resPart_ne_zero h)]
  simp

/-- The law at `γ₁`: `h₀(−1/τ) − i h₁(−1/τ) = √τ^{2k−1} (h₀(τ) + i h₁(τ))`. -/
theorem hMu_S_one {τ : ℂ} (hτ : 0 < τ.im) :
    H.hMu0 (-1 / τ) - I * H.hMu1 (-1 / τ) =
      Complex.sqrt τ ^ (2 * k - 1) * (H.hMu0 τ + I * H.hMu1 τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hw : 0 < ((τ - 1) / 4).im := by simp; linarith
  have hT := H.transform plusGammaOne plusGammaOne_mem ⟨(τ - 1) / 4, hw⟩
  have hl : ((plusGammaOne • (⟨(τ - 1) / 4, hw⟩ : ℍ) : ℍ) : ℂ) =
      (-1 / τ) / 4 + ((1 : ℕ) : ℂ) / 4 := by
    rw [coe_SL_smul]
    simp [plusGammaOne]
    rw [show 4 * ((τ - 1) / 4) + 1 = τ by ring]
    field_simp
    ring
  have hj : thetaAutomorphy plusGammaOne ⟨(τ - 1) / 4, hw⟩ = Complex.sqrt τ := by
    rw [thetaAutomorphy_eq_of_mem_Gamma0 plusGammaOne_mem]
    simp [plusGammaOne, thetaMultiplierPhase_one, kroneckerSym_one_right]
    congr 1
    ring
  have hr : qser H.coeff ((⟨(τ - 1) / 4, hw⟩ : ℍ) : ℂ) = qser H.coeff (τ / 4 + ((3 : ℕ) : ℂ) / 4) := by
    rw [← qser_add_one]
    congr 1
    push_cast
    ring
  have hτ4 : 0 < (τ / 4).im := by simp; linarith
  have hS4 : 0 < (-1 / τ / 4).im := im_neg_inv_div_four_pos hτ
  rw [hl, hj, hr, H.qser_coeff_add_quarter hS4, H.qser_coeff_add_quarter hτ4, I_pow_three_mul_one,
    I_pow_three_mul_three] at hT
  unfold hMu0 hMu1
  linear_combination hT

/-- The law at `γ₃`: `h₀(−1/τ) + i h₁(−1/τ) = √τ^{2k−1} (i h₀(τ) + h₁(τ))`, for even `k`. -/
theorem hMu_S_three (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) :
    H.hMu0 (-1 / τ) + I * H.hMu1 (-1 / τ) =
      Complex.sqrt τ ^ (2 * k - 1) * (I * H.hMu0 τ + H.hMu1 τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hw : 0 < ((τ - 3) / 4).im := by simp; linarith
  have hT := H.transform plusGammaThree plusGammaThree_mem ⟨(τ - 3) / 4, hw⟩
  have hl : ((plusGammaThree • (⟨(τ - 3) / 4, hw⟩ : ℍ) : ℍ) : ℂ) =
      (-1 / τ) / 4 + ((3 : ℕ) : ℂ) / 4 := by
    rw [coe_SL_smul]
    simp [plusGammaThree]
    rw [show 4 * ((τ - 3) / 4) + 3 = τ by ring]
    field_simp
    ring
  have hk43 : kroneckerSym 4 3 = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact kroneckerSym_sq_one (by norm_num)
  have hj : thetaAutomorphy plusGammaThree ⟨(τ - 3) / 4, hw⟩ = -I * Complex.sqrt τ := by
    rw [thetaAutomorphy_eq_of_mem_Gamma0 plusGammaThree_mem]
    simp [plusGammaThree, thetaMultiplierPhase_of_emod_eq_three, hk43]
    congr 1
    ring
  have hr : qser H.coeff ((⟨(τ - 3) / 4, hw⟩ : ℍ) : ℂ) =
      qser H.coeff (τ / 4 + ((1 : ℕ) : ℂ) / 4) := by
    rw [← qser_add_one]
    congr 1
    push_cast
    ring
  have hτ4 : 0 < (τ / 4).im := by simp; linarith
  have hS4 : 0 < (-1 / τ / 4).im := im_neg_inv_div_four_pos hτ
  rw [hl, hj, hr, H.qser_coeff_add_quarter hS4, H.qser_coeff_add_quarter hτ4, I_pow_three_mul_one,
    I_pow_three_mul_three, mul_zpow, neg_I_zpow_of_even hk] at hT
  unfold hMu0 hMu1
  linear_combination hT - Complex.sqrt τ ^ (2 * k - 1) * qser (resPart H.coeff 3) (τ / 4) * I_sq

/-- **The `S`-law of `h₀`**: `h₀(−1/τ) = √τ^{2k−1} (1 + i)/2 · (h₀(τ) + h₁(τ))`. -/
theorem hMu0_S (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) :
    H.hMu0 (-1 / τ) = Complex.sqrt τ ^ (2 * k - 1) * ((1 + I) / 2) * (H.hMu0 τ + H.hMu1 τ) := by
  linear_combination (1 / 2 : ℂ) * (H.hMu_S_one hτ + H.hMu_S_three hk hτ)

/-- **The `S`-law of `h₁`**: `h₁(−1/τ) = √τ^{2k−1} (1 + i)/2 · (h₀(τ) − h₁(τ))`. -/
theorem hMu1_S (hk : Even k) {τ : ℂ} (hτ : 0 < τ.im) :
    H.hMu1 (-1 / τ) = Complex.sqrt τ ^ (2 * k - 1) * ((1 + I) / 2) * (H.hMu0 τ - H.hMu1 τ) := by
  linear_combination (-I / 2) * (H.hMu_S_three hk hτ - H.hMu_S_one hτ) +
    (H.hMu1 (-1 / τ) - Complex.sqrt τ ^ (2 * k - 1) / 2 * (H.hMu0 τ - H.hMu1 τ)) * I_sq

end PlusCuspForm

end TauTrack.Siegel.PlusSpace
