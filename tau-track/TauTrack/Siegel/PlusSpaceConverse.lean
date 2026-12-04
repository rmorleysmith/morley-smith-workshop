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

/-! ## The theta functions `θ_{1,0}`, `θ_{1,1}` -/

/-- `θ_{1,0}(τ, z) = Σ_{r even} q^{r²/4} ζ^r = ϑ(2z, 2τ)`. -/
noncomputable def thetaMu0 (τ z : ℂ) : ℂ := jacobiTheta₂ (2 * z) (2 * τ)

/-- `θ_{1,1}(τ, z) = Σ_{r odd} q^{r²/4} ζ^r = e^{2πi(τ/4 + z)} ϑ(2z + τ, 2τ)`. -/
noncomputable def thetaMu1 (τ z : ℂ) : ℂ :=
  cexp (2 * π * I * (τ / 4 + z)) * jacobiTheta₂ (2 * z + τ) (2 * τ)

theorem jacobiTheta₂_term_two_mul (s : ℤ) (z τ : ℂ) :
    jacobiTheta₂_term (2 * s) z (τ / 2) = jacobiTheta₂_term s (2 * z) (2 * τ) := by
  unfold jacobiTheta₂_term; congr 1; push_cast; ring

theorem jacobiTheta₂_term_two_mul_add_one (s : ℤ) (z τ : ℂ) :
    jacobiTheta₂_term (2 * s + 1) z (τ / 2) =
      cexp (2 * π * I * (τ / 4 + z)) * jacobiTheta₂_term s (2 * z + τ) (2 * τ) := by
  unfold jacobiTheta₂_term; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **Parity split**: `ϑ(z, τ/2) = θ_{1,0}(τ, z) + θ_{1,1}(τ, z)`, the sum over `r` split into even
and odd `r`. -/
theorem jacobiTheta₂_half {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z (τ / 2) = thetaMu0 τ z + thetaMu1 τ z := by
  have h2 : 0 < (2 * τ).im := by simp; linarith
  have hh : 0 < (τ / 2).im := by simp; linarith
  have he : HasSum (fun s : ℤ ↦ jacobiTheta₂_term (2 * s) z (τ / 2)) (thetaMu0 τ z) := by
    simp_rw [jacobiTheta₂_term_two_mul]; exact hasSum_jacobiTheta₂_term (2 * z) h2
  have ho : HasSum (fun s : ℤ ↦ jacobiTheta₂_term (2 * s + 1) z (τ / 2)) (thetaMu1 τ z) := by
    simp_rw [jacobiTheta₂_term_two_mul_add_one]
    exact (hasSum_jacobiTheta₂_term (2 * z + τ) h2).mul_left _
  let g : ℤ ⊕ ℤ → ℤ := Sum.elim (fun s ↦ 2 * s) (fun s ↦ 2 * s + 1)
  have hg : Function.Injective g :=
    Function.Injective.sumElim (fun a b h ↦ by simpa using h) (fun a b h ↦ by simpa using h)
      (fun a b h ↦ by omega)
  have hrange : ∀ n ∉ Set.range g, jacobiTheta₂_term n z (τ / 2) = 0 := by
    intro n hn
    exfalso
    obtain ⟨s, rfl | rfl⟩ := Int.even_or_odd' n
    · exact hn ⟨Sum.inl s, rfl⟩
    · exact hn ⟨Sum.inr s, rfl⟩
  have hc := (hg.hasSum_iff hrange).mp
    (HasSum.sum (f := (fun n ↦ jacobiTheta₂_term n z (τ / 2)) ∘ g) he ho)
  exact (hasSum_jacobiTheta₂_term z hh).unique hc

theorem thetaMu0_add_half (τ z : ℂ) : thetaMu0 τ (z + 1 / 2) = thetaMu0 τ z := by
  unfold thetaMu0
  rw [show 2 * (z + 1 / 2) = 2 * z + 1 by ring, jacobiTheta₂_add_left]

theorem thetaMu1_add_half (τ z : ℂ) : thetaMu1 τ (z + 1 / 2) = -thetaMu1 τ z := by
  unfold thetaMu1
  rw [show 2 * (z + 1 / 2) + τ = 2 * z + τ + 1 by ring, jacobiTheta₂_add_left,
    show 2 * π * I * (τ / 4 + (z + 1 / 2)) = 2 * π * I * (τ / 4 + z) + π * I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- `ϑ(z + ½, τ/2) = θ_{1,0}(τ, z) − θ_{1,1}(τ, z)`. -/
theorem jacobiTheta₂_add_half_half {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ (z + 1 / 2) (τ / 2) = thetaMu0 τ z - thetaMu1 τ z := by
  rw [jacobiTheta₂_half hτ, thetaMu0_add_half, thetaMu1_add_half, sub_eq_add_neg]

/-- The functional equation solved for the value at `−1/τ`:
`ϑ(w/τ, −1/τ) = (−iτ)^{1/2} e^{πiw²/τ} ϑ(w, τ)`. -/
theorem jacobiTheta₂_S {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jacobiTheta₂ (w / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) * jacobiTheta₂ w τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hc : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ hτ0 (by simpa using h.1)
  have he : cexp (π * I * w ^ 2 / τ) * cexp (-π * I * w ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, show π * I * w ^ 2 / τ + -π * I * w ^ 2 / τ = 0 by ring,
      Complex.exp_zero]
  calc jacobiTheta₂ (w / τ) (-1 / τ)
      = ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
        (cexp (π * I * w ^ 2 / τ) * cexp (-π * I * w ^ 2 / τ)) * jacobiTheta₂ (w / τ) (-1 / τ) := by
        rw [mul_one_div_cancel hc, he]; ring
    _ = (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) * (1 / (-I * τ) ^ (1 / 2 : ℂ) *
        cexp (-π * I * w ^ 2 / τ) * jacobiTheta₂ (w / τ) (-1 / τ)) := by ring
    _ = _ := by rw [← jacobiTheta₂_functional_equation]

/-- **`θ_{1,0}(−1/τ, z/τ) = (−iτ/2)^{1/2} e^{2πiz²/τ} (θ_{1,0} + θ_{1,1})(τ, z)`.** -/
theorem thetaMu0_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaMu0 (-1 / τ) (z / τ) = (-I * (τ / 2)) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (z ^ 2 / τ)) *
      (thetaMu0 τ z + thetaMu1 τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hh : 0 < (τ / 2).im := by simp; linarith
  unfold thetaMu0
  rw [show 2 * (z / τ) = z / (τ / 2) by field_simp, show 2 * (-1 / τ) = -1 / (τ / 2) by field_simp,
    jacobiTheta₂_S hh, jacobiTheta₂_half hτ, show π * I * z ^ 2 / (τ / 2) = 2 * π * I * (z ^ 2 / τ)
      by field_simp]
  rfl

/-- **`θ_{1,1}(−1/τ, z/τ) = (−iτ/2)^{1/2} e^{2πiz²/τ} (θ_{1,0} − θ_{1,1})(τ, z)`.** -/
theorem thetaMu1_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaMu1 (-1 / τ) (z / τ) = (-I * (τ / 2)) ^ (1 / 2 : ℂ) * cexp (2 * π * I * (z ^ 2 / τ)) *
      (thetaMu0 τ z - thetaMu1 τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hh : 0 < (τ / 2).im := by simp; linarith
  have hJ : jacobiTheta₂ (z - 1 / 2) (τ / 2) = jacobiTheta₂ (z + 1 / 2) (τ / 2) := by
    rw [← jacobiTheta₂_add_left (z - 1 / 2)]; congr 1; ring
  unfold thetaMu1
  rw [show 2 * (z / τ) + -1 / τ = (z - 1 / 2) / (τ / 2) by field_simp; ring,
    show 2 * (-1 / τ) = -1 / (τ / 2) by field_simp, jacobiTheta₂_S hh, hJ,
    jacobiTheta₂_add_half_half hτ]
  have hexp : cexp (2 * π * I * (-1 / τ / 4 + z / τ)) * cexp (π * I * (z - 1 / 2) ^ 2 / (τ / 2)) =
      cexp (2 * π * I * (z ^ 2 / τ)) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  unfold thetaMu0 thetaMu1
  linear_combination (-I * (τ / 2)) ^ (1 / 2 : ℂ) * (jacobiTheta₂ (2 * z) (2 * τ) -
    cexp (2 * π * I * (τ / 4 + z)) * jacobiTheta₂ (2 * z + τ) (2 * τ)) * hexp

theorem thetaMu0_T (τ z : ℂ) : thetaMu0 (τ + 1) z = thetaMu0 τ z := by
  unfold thetaMu0
  rw [show 2 * (τ + 1) = 2 * τ + 2 by ring, jacobiTheta₂_add_right]

theorem thetaMu1_T (τ z : ℂ) : thetaMu1 (τ + 1) z = I * thetaMu1 τ z := by
  unfold thetaMu1
  rw [show 2 * (τ + 1) = 2 * τ + 2 by ring, jacobiTheta₂_add_right,
    show 2 * z + (τ + 1) = 2 * z + τ + 1 by ring, jacobiTheta₂_add_left,
    show 2 * π * I * ((τ + 1) / 4 + z) = 2 * π * I * (τ / 4 + z) + π / 2 * I by ring,
    Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  ring

/-- **Quasi-periodicity**: `ϑ(w + lτ + n, τ) = e^{−πi(l²τ + 2lw)} ϑ(w, τ)` for `l, n ∈ ℤ`. -/
theorem jacobiTheta₂_add_int_mul_add_int (w τ : ℂ) (l n : ℤ) :
    jacobiTheta₂ (w + l * τ + n) τ =
      cexp (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * w))) * jacobiTheta₂ w τ := by
  rw [jacobiTheta₂, jacobiTheta₂]
  conv_rhs => rw [← tsum_mul_left, ← (Equiv.addRight l).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.coe_addRight, jacobiTheta₂_term, Int.cast_add]
  rw [← Complex.exp_add]
  have e : 2 * π * I * j * (w + l * τ + n) + π * I * (j : ℂ) ^ 2 * τ =
      ((j * n : ℤ) : ℂ) * (2 * π * I) + (-(π * I * ((l : ℂ) ^ 2 * τ + 2 * l * w)) +
        (2 * π * I * ((j : ℂ) + l) * w + π * I * ((j : ℂ) + l) ^ 2 * τ)) := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem thetaMu0_elliptic (l n : ℤ) (τ z : ℂ) :
    thetaMu0 τ (z + l * τ + n) = cexp (-(2 * π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * thetaMu0 τ z := by
  unfold thetaMu0
  rw [show 2 * (z + l * τ + n) = 2 * z + l * (2 * τ) + ((2 * n : ℤ) : ℂ) by push_cast; ring,
    jacobiTheta₂_add_int_mul_add_int]
  congr 2
  ring

theorem thetaMu1_elliptic (l n : ℤ) (τ z : ℂ) :
    thetaMu1 τ (z + l * τ + n) = cexp (-(2 * π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z))) * thetaMu1 τ z := by
  unfold thetaMu1
  rw [show 2 * (z + l * τ + n) + τ = (2 * z + τ) + l * (2 * τ) + ((2 * n : ℤ) : ℂ) by push_cast; ring,
    jacobiTheta₂_add_int_mul_add_int,
    show 2 * π * I * (τ / 4 + (z + l * τ + n)) = ((n : ℤ) : ℂ) * (2 * π * I) +
      (2 * π * I * (τ / 4 + z) + 2 * π * I * (l * τ)) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]
  have e : cexp (2 * π * I * (l * τ)) * cexp (-(π * I * ((l : ℂ) ^ 2 * (2 * τ) + 2 * l * (2 * z + τ)))) =
      cexp (-(2 * π * I * ((l : ℂ) ^ 2 * τ + 2 * l * z))) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination cexp (2 * π * I * (τ / 4 + z)) * jacobiTheta₂ (2 * z + τ) (2 * τ) * e

/-- **The branch**: `(−iτ/2)^{1/2} (1 + i) = √τ` on `ℍ` (both square to `τ` and have positive real
part). -/
theorem cpow_half_mul_one_add_I {τ : ℂ} (hτ : 0 < τ.im) :
    (-I * (τ / 2)) ^ (1 / 2 : ℂ) * (1 + I) = Complex.sqrt τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set u := -I * (τ / 2) with hu
  set a := u ^ (1 / 2 : ℂ) * (1 + I) with ha
  have hsq : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by rw [one_div, Complex.cpow_ofNat_inv_pow]
  have ha2 : a ^ 2 = τ := by
    rw [ha, mul_pow, hsq, hu]
    linear_combination (-τ - I * τ / 2) * I_sq
  have hb2 : Complex.sqrt τ ^ 2 = τ := csqrt_sq' hτ0
  have hure : 0 < u.re := by simp [hu]; linarith
  have hare : 0 < a.re := by
    have h1 := cpow_inv_two_re u
    have h2 := abs_cpow_inv_two_im u
    rw [one_div] at ha
    have hlt : √((‖u‖ - u.re) / 2) < √((‖u‖ + u.re) / 2) := by
      apply Real.sqrt_lt_sqrt
      · have := Complex.re_le_norm u; linarith
      · linarith
    have hre : a.re = (u ^ (2⁻¹ : ℂ)).re - (u ^ (2⁻¹ : ℂ)).im := by simp [ha]
    rw [hre, h1]
    have := neg_abs_le (u ^ (2⁻¹ : ℂ)).im
    have := le_abs_self (u ^ (2⁻¹ : ℂ)).im
    linarith
  have hbre : 0 < (Complex.sqrt τ).re := by
    rw [Complex.sqrt, cpow_inv_two_re]
    apply Real.sqrt_pos.mpr
    have := Complex.abs_re_lt_norm.mpr hτ.ne'
    have := neg_abs_le τ.re
    linarith
  have hprod : (a - Complex.sqrt τ) * (a + Complex.sqrt τ) = 0 := by
    linear_combination ha2 - hb2
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have := congrArg Complex.re h
    simp only [add_re, zero_re] at this
    linarith

end TauTrack.Siegel.PlusSpace
