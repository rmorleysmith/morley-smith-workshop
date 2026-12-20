module

public import TauTrack.ShimuraKohnen.LiftAdjoint
public import TauTrack.ShimuraKohnen.LiftFourier
public import TauTrack.S69.ShimuraInputs

/-!
# Round 14, step 3: exponential decay of the adjoint `Φ*f` at `i∞`

**The kernel termwise.** `kTerm` (the term of `K_μ(τ, z)` at a form `Q = [a, b, c]`),
`hasSum_kTerm`, `bQ` (a summable majorant), `one_le_majorant`: the majorant
`S_Q = disc + 2 hypR²` is `≥ 1` off the forms `a = b = 0`, and on them below height `1`.

**The `a = b = 0` part.** `kerZero` (the sum over `[0, 0, c]`) depends on `y` only
(`kerZero_congr`); `norm_twKer_sub_kerZero_le`: on `v ≥ 1`, `|Re z| ≤ ½`, `Im z ≥ ½`,
`|K − K⁰| ≤ e^{−π(v−1)/8} kerC(y)`; `norm_twKer_le_decay`: below height `1` the whole kernel
decays.

**The constant term of `f`.** `fdo_diff_eq` (above height `1`, `𝒟ᵒ` is the half-strip
`|x| < ½, y > 1`), `integral_upper_iterated`, **`integral_Ioo_cuspForm_eq_zero`**
(`∫_{−½}^{½} f(x + iy) dx = 0`: Mathlib's `ModularFormClass.qExpansion_coeff_eq_intervalIntegral`
at `n = 0` with `qExpansion_coeff_zero_cuspForm`), so `K⁰` integrates to zero against `f`.

**`exists_norm_adjMu_le_exp`**: for `λ ≥ 1` and `f ∈ S_k(SL₂(ℤ))`, `k ≥ 0`,
`|(Φ*f)_μ(τ)| ≤ D √v e^{−π(v−1)/8}` on `v ≥ 1`.

No named inputs. No novelty is claimed.

**Links reached.** The growth half of the cuspidality of the Shintani lift (Shintani 1975;
Kohnen 1985 `[memory]`), by the classical argument: the part of the theta kernel that is constant
in `x` meets the vanishing constant term of `f`, and the rest decays exponentially.

Sources: T. Shintani, *On construction of holomorphic cusp forms of half integral weight*, Nagoya
Math. J. 58 (1975) `[memory]`; W. Kohnen, Math. Ann. 271 (1985) `[memory]`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## The terms of the kernel at height `v ≥ 1` -/

section Terms

/-- The `Q`-term of the series `twKer_eq_tsum`. -/
noncomputable def kTerm (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) (Q : BQF) : ℂ :=
  (wM4 μ Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im 0 Q.a Q.b Q.c))

theorem norm_cexp_sgExp_zero (τ : ℂ) (z : ℍ) (Q : BQF) :
    ‖cexp (sgExp τ.re τ.im z.re z.im 0 Q.a Q.b Q.c)‖ =
      Real.exp (-(π * τ.im * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2) / 2)) := by
  rw [sgExp_eq, zero_mul, zero_div, zero_add, Complex.norm_exp, Complex.add_re,
    Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add, Complex.ofReal_re]

/-- **Decay in `v`**: for `v ≥ 1` and `Δ + 2Q_z² ≥ 1`, the `Q`-exponential at `τ` is at most
`e^{−π(v − 1)/8}` times the one at `i`. -/
theorem norm_cexp_sgExp_le_decay {τ : ℂ} (hτ : 1 ≤ τ.im) (z : ℍ) (Q : BQF)
    (hS : 1 ≤ (Q.discrim : ℝ) + 2 * hypR Q z ^ 2) :
    ‖cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im 0 Q.a Q.b Q.c)‖ ≤
      Real.exp (-(π * (τ.im - 1) / 8)) *
        ‖cexp (sgExp ((I : ℂ) / 4).re ((I : ℂ) / 4).im z.re z.im 0 Q.a Q.b Q.c)‖ := by
  rw [norm_cexp_sgExp_zero, norm_cexp_sgExp_zero, ← Real.exp_add, Real.exp_le_exp]
  simp only [Complex.div_ofNat_im, Complex.I_im]
  have h := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hτ)) (sub_nonneg.2 hS)
  nlinarith

theorem norm_cexp_sgExp_le_one {τ : ℂ} (hτ : 1 ≤ τ.im) (z : ℍ) (Q : BQF) :
    ‖cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im 0 Q.a Q.b Q.c)‖ ≤
      ‖cexp (sgExp ((I : ℂ) / 4).re ((I : ℂ) / 4).im z.re z.im 0 Q.a Q.b Q.c)‖ := by
  rw [norm_cexp_sgExp_zero, norm_cexp_sgExp_zero, Real.exp_le_exp]
  simp only [Complex.div_ofNat_im, Complex.I_im]
  have h := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hτ)) (majorant_nonneg Q z)
  nlinarith

/-- The Gaussian majorant of the `Q`-term at `τ = i`. -/
noncomputable def bQ (lam : ℕ) (y : ℝ) (Q : BQF) : ℝ :=
  lam.factorial * (Real.exp (32 / π) * Real.exp (-(π * (1 / 8) / (4 * (14 + 5 * y ^ 2))) *
    ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)))

theorem bQ_nonneg (lam : ℕ) (y : ℝ) (Q : BQF) : 0 ≤ bQ lam y Q := by
  unfold bQ
  positivity

theorem norm_qz_pow_mul_I_le (lam : ℕ) {z : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im)
    (Q : BQF) :
    ‖qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp ((I : ℂ) / 4).re ((I : ℂ) / 4).im z.re z.im 0 Q.a Q.b Q.c)‖ ≤
      bQ lam z.im Q := by
  have hI : (1 / 8 : ℝ) ≤ ((I : ℂ) / 4).im := by
    rw [Complex.div_ofNat_im, Complex.I_im]
    norm_num
  have hb := norm_qz_pow_mul_le (τ := (I : ℂ) / 4) (w := 0) (S := 0) (v₀ := 1 / 8)
    (y₀ := 1 / 2) (M := 14 + 5 * z.im ^ 2) (by norm_num) (by norm_num)
    ⟨hI, hy, majK_le hx hy, by simp⟩ lam Q
  rw [zero_add, one_pow] at hb
  have e1 : 1 / (π * (1 / 8) * (1 / 2) ^ 2) = 32 / π := by field_simp; norm_num
  rw [e1] at hb
  exact hb

theorem summable_bQ (lam : ℕ) (y : ℝ) : Summable (bQ lam y) := by
  have hδ : 0 < π * (1 / 8) / (4 * (14 + 5 * y ^ 2)) := by positivity
  exact ((summable_gauss3 hδ).mul_left (Real.exp (32 / π))).mul_left (lam.factorial : ℝ)

theorem tsum_bQ_le (lam : ℕ) (y : ℝ) : ∑' Q, bQ lam y Q ≤ kerC lam y := by
  set M := 14 + 5 * y ^ 2 with hMdef
  have hM : 0 < M := by positivity
  have hδ : 0 < π * (1 / 8) / (4 * M) := by positivity
  have hg := tsum_gauss3_le hδ
  have e2 : 2 / (π * (1 / 8) / (4 * M)) = 64 * M / π := by field_simp; ring
  rw [e2] at hg
  unfold bQ kerC
  rw [tsum_mul_left, tsum_mul_left]
  gcongr

/-- **The majorant is at least `1`** off the `a = b = 0` forms, and on them below height `1`
(for `y² ≥ ½`): `Δ + 2Q_z² ≥ 2a²y²`, `≥ (2ax + b)²`, and `= 2c²/y²` when `a = b = 0`. -/
theorem one_le_majorant {Q : BQF} {z : ℍ} (hy2 : 1 / 2 ≤ z.im ^ 2)
    (h : (Q.a ≠ 0 ∨ Q.b ≠ 0) ∨ (Q.c ≠ 0 ∧ z.im ≤ 1)) :
    1 ≤ (Q.discrim : ℝ) + 2 * hypR Q z ^ 2 := by
  rw [majorant_eq]
  have hy0 := z.im_pos
  set L1 := ((Q.a : ℝ) * (z.re ^ 2 - z.im ^ 2) + Q.b * z.re + Q.c) / z.im with hL1
  set L2 := 2 * (Q.a : ℝ) * z.re + Q.b with hL2
  set L3 := hypR Q z with hL3
  have hd : L3 - L1 = 2 * z.im * Q.a := by
    rw [hL3, hL1, hypR]
    field_simp
    ring
  by_cases ha : Q.a = 0
  · have ha' : (Q.a : ℝ) = 0 := by exact_mod_cast ha
    by_cases hb : Q.b = 0
    · have hb' : (Q.b : ℝ) = 0 := by exact_mod_cast hb
      rcases h with (h | h) | ⟨hc, hy1⟩
      · exact absurd ha h
      · exact absurd hb h
      · have hc1 : (1 : ℝ) ≤ (Q.c : ℝ) ^ 2 := by
          have := Int.one_le_abs hc
          have h1 : (1 : ℝ) ≤ |(Q.c : ℝ)| := by exact_mod_cast this
          nlinarith [abs_nonneg (Q.c : ℝ), sq_abs (Q.c : ℝ)]
        have e1 : L1 = Q.c / z.im := by rw [hL1, ha', hb']; ring
        have e3 : L3 = Q.c / z.im := by rw [hL3, hypR, ha', hb']; ring
        rw [e1, e3]
        have hq : (Q.c / z.im) ^ 2 ≥ 1 := by
          rw [div_pow, ge_iff_le, le_div_iff₀ (by positivity)]
          nlinarith
        nlinarith [sq_nonneg L2]
    · have hb1 : (1 : ℝ) ≤ (Q.b : ℝ) ^ 2 := by
        have := Int.one_le_abs hb
        have h1 : (1 : ℝ) ≤ |(Q.b : ℝ)| := by exact_mod_cast this
        nlinarith [abs_nonneg (Q.b : ℝ), sq_abs (Q.b : ℝ)]
      have e2 : L2 = Q.b := by rw [hL2, ha']; ring
      rw [e2]
      nlinarith [sq_nonneg L1, sq_nonneg L3]
  · have ha1 : (1 : ℝ) ≤ (Q.a : ℝ) ^ 2 := by
      have := Int.one_le_abs ha
      have h1 : (1 : ℝ) ≤ |(Q.a : ℝ)| := by exact_mod_cast this
      nlinarith [abs_nonneg (Q.a : ℝ), sq_abs (Q.a : ℝ)]
    have hsq : (L3 - L1) ^ 2 = 4 * z.im ^ 2 * (Q.a : ℝ) ^ 2 := by rw [hd]; ring
    nlinarith [sq_nonneg (L3 + L1), sq_nonneg L2]

theorem norm_wM4_le (μ a b c : ℤ) : ‖(wM4 μ a b c : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_wM4_le μ a b c

theorem norm_kTerm_le (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ} (hx : |z.re| ≤ 1 / 2)
    (hy : 1 / 2 ≤ z.im) (Q : BQF) : ‖kTerm lam μ τ z Q‖ ≤ bQ lam z.im Q := by
  have h2 := norm_qz_pow_mul_I_le lam hx hy Q
  rw [norm_mul] at h2
  unfold kTerm
  rw [norm_mul, norm_mul]
  calc ‖(wM4 μ Q.a Q.b Q.c : ℂ)‖ * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im 0 Q.a Q.b Q.c)‖)
      ≤ 1 * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp ((I : ℂ) / 4).re ((I : ℂ) / 4).im z.re z.im 0 Q.a Q.b Q.c)‖) := by
        gcongr
        · exact norm_wM4_le _ _ _ _
        · exact norm_cexp_sgExp_le_one hτ z Q
    _ ≤ bQ lam z.im Q := by rw [one_mul]; exact h2

theorem norm_kTerm_le_decay (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ}
    (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) {Q : BQF}
    (hS : 1 ≤ (Q.discrim : ℝ) + 2 * hypR Q z ^ 2) :
    ‖kTerm lam μ τ z Q‖ ≤ Real.exp (-(π * (τ.im - 1) / 8)) * bQ lam z.im Q := by
  have h2 := norm_qz_pow_mul_I_le lam hx hy Q
  rw [norm_mul] at h2
  have hE := Real.exp_pos (-(π * (τ.im - 1) / 8))
  unfold kTerm
  rw [norm_mul, norm_mul]
  calc ‖(wM4 μ Q.a Q.b Q.c : ℂ)‖ * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im 0 Q.a Q.b Q.c)‖)
      ≤ 1 * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ * (Real.exp (-(π * (τ.im - 1) / 8)) *
        ‖cexp (sgExp ((I : ℂ) / 4).re ((I : ℂ) / 4).im z.re z.im 0 Q.a Q.b Q.c)‖)) := by
        gcongr
        · exact norm_wM4_le _ _ _ _
        · exact norm_cexp_sgExp_le_decay hτ z Q hS
    _ = Real.exp (-(π * (τ.im - 1) / 8)) * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp ((I : ℂ) / 4).re ((I : ℂ) / 4).im z.re z.im 0 Q.a Q.b Q.c)‖) := by ring
    _ ≤ _ := by gcongr

theorem hasSum_kTerm (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ} (hx : |z.re| ≤ 1 / 2)
    (hy : 1 / 2 ≤ z.im) : HasSum (kTerm lam μ τ z) (twKer lam μ τ z) := by
  have hs : Summable (kTerm lam μ τ z) :=
    Summable.of_norm_bounded (summable_bQ lam z.im) (norm_kTerm_le lam μ hτ hx hy)
  rw [twKer_eq_tsum (by linarith) z lam μ]
  exact hs.hasSum

end Terms

/-! ## The `a = b = 0` part of the kernel -/

section Zero

/-- The forms `[0, 0, c]`. -/
def mk0 (c : ℤ) : BQF := ⟨0, 0, c⟩

theorem mk0_injective : Function.Injective mk0 := fun c d h ↦ by
  simpa [mk0] using congrArg (fun Q : BQF ↦ Q.c) h

theorem mem_range_mk0 {Q : BQF} (ha : Q.a = 0) (hb : Q.b = 0) : Q ∈ Set.range mk0 :=
  ⟨Q.c, by ext <;> simp [mk0, ha, hb]⟩

/-- **The `a = b = 0` part** `K⁰(τ, z) = Σ_c W_μ([0, 0, c]) (c/y²)^λ e^{−πvc²/(4y²)}`: it depends on
`z` only through `y` (`kerZero_congr`). -/
noncomputable def kerZero (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : ℂ :=
  ∑' c : ℤ, kTerm lam μ τ z (mk0 c)

theorem kerZero_congr (lam : ℕ) (μ : ℤ) (τ : ℂ) {z z' : ℍ} (h : z.im = z'.im) :
    kerZero lam μ τ z = kerZero lam μ τ z' := by
  unfold kerZero
  refine tsum_congr fun c ↦ ?_
  simp [kTerm, mk0, qz, sgExp, h]

theorem kTerm_zero (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) (τ : ℂ) (z : ℍ) :
    kTerm lam μ τ z 0 = 0 := by
  simp [kTerm, qz, zero_pow hlam]

/-- **Off the `a = b = 0` forms the kernel decays**: for `v ≥ 1`, `|x| ≤ ½`, `y² ≥ ½`,
`|K(τ, z) − K⁰(τ, z)| ≤ e^{−π(v − 1)/8} kerC(y)`. -/
theorem norm_twKer_sub_kerZero_le (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ}
    (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (hy2 : 1 / 2 ≤ z.im ^ 2) :
    ‖twKer lam μ τ z - kerZero lam μ τ z‖ ≤ Real.exp (-(π * (τ.im - 1) / 8)) * kerC lam z.im := by
  have hK := hasSum_kTerm lam μ hτ hx hy
  have hs : Summable (kTerm lam μ τ z) := hK.summable
  have h0 : HasSum (kTerm lam μ τ z ∘ mk0) (kerZero lam μ τ z) :=
    (hs.comp_injective mk0_injective).hasSum
  have hind : HasSum ((Set.range mk0).indicator (kTerm lam μ τ z)) (kerZero lam μ τ z) := by
    refine (mk0_injective.hasSum_iff fun Q hQ ↦
      Set.indicator_of_notMem hQ (kTerm lam μ τ z)).mp ?_
    convert h0 using 1
    funext c
    exact Set.indicator_of_mem (Set.mem_range_self c) _
  have hd := hK.sub hind
  have hb : HasSum (fun Q ↦ Real.exp (-(π * (τ.im - 1) / 8)) * bQ lam z.im Q)
      (Real.exp (-(π * (τ.im - 1) / 8)) * ∑' Q, bQ lam z.im Q) :=
    (summable_bQ lam z.im).hasSum.mul_left _
  refine (hd.norm_le_of_bounded hb fun Q ↦ ?_).trans ?_
  · by_cases hQ : Q ∈ Set.range mk0
    · rw [Set.indicator_of_mem hQ, sub_self, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (bQ_nonneg _ _ _)
    · rw [Set.indicator_of_notMem hQ, sub_zero]
      have hab : Q.a ≠ 0 ∨ Q.b ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hQ (mem_range_mk0 hc.1 hc.2)
      exact norm_kTerm_le_decay lam μ hτ hx hy (one_le_majorant hy2 (Or.inl hab))
  · exact mul_le_mul_of_nonneg_left (tsum_bQ_le lam z.im) (Real.exp_pos _).le

/-- **Below height `1` the whole kernel decays**: `|K(τ, z)| ≤ e^{−π(v − 1)/8} kerC(y)`. -/
theorem norm_twKer_le_decay (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im)
    {z : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (hy2 : 1 / 2 ≤ z.im ^ 2)
    (hy1 : z.im ≤ 1) :
    ‖twKer lam μ τ z‖ ≤ Real.exp (-(π * (τ.im - 1) / 8)) * kerC lam z.im := by
  have hK := hasSum_kTerm lam μ hτ hx hy
  have hb : HasSum (fun Q ↦ Real.exp (-(π * (τ.im - 1) / 8)) * bQ lam z.im Q)
      (Real.exp (-(π * (τ.im - 1) / 8)) * ∑' Q, bQ lam z.im Q) :=
    (summable_bQ lam z.im).hasSum.mul_left _
  refine (hK.norm_le_of_bounded hb fun Q ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (tsum_bQ_le lam z.im) (Real.exp_pos _).le)
  by_cases hQ : Q = 0
  · rw [hQ, kTerm_zero lam hlam, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (bQ_nonneg _ _ _)
  · have h : (Q.a ≠ 0 ∨ Q.b ≠ 0) ∨ (Q.c ≠ 0 ∧ z.im ≤ 1) := by
      by_contra hc
      push Not at hc
      have hc0 : Q.c = 0 := by
        by_contra h'
        exact absurd hy1 (not_le.2 (hc.2 h'))
      exact hQ (by ext <;> simp [hc.1.1, hc.1.2, hc0])
    exact norm_kTerm_le_decay lam μ hτ hx hy (one_le_majorant hy2 h)

end Zero

/-! ## The region above height `1`, in coordinates -/

section Upper

open TauTrack.RankinSelberg TauTrack.Haberland

/-- The part of `𝒟ᵒ` above height `1` is the half-strip `|x| < ½`, `y > 1`. -/
theorem fdo_diff_eq :
    ModularGroup.fdo \ {z : ℍ | z.im ≤ 1} = {z : ℍ | |z.re| < 1 / 2 ∧ 1 < z.im} := by
  ext z
  simp only [ModularGroup.fdo, Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, h2⟩, h3⟩
    exact ⟨h2, not_le.mp h3⟩
  · rintro ⟨h2, h3⟩
    refine ⟨⟨?_, h2⟩, not_le.mpr h3⟩
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith [sq_nonneg z.re]

theorem measurableSet_upper : MeasurableSet {z : ℍ | |z.re| < 1 / 2 ∧ 1 < z.im} := by
  have h1 : MeasurableSet {z : ℍ | |z.re| < 1 / 2} :=
    measurableSet_lt (continuous_abs.comp UpperHalfPlane.continuous_re).measurable measurable_const
  have h2 : MeasurableSet {z : ℍ | 1 < z.im} :=
    measurableSet_lt measurable_const UpperHalfPlane.continuous_im.measurable
  exact h1.inter h2

/-- The half-strip in coordinates. -/
theorem toC_preimage_upper :
    toC ⁻¹' (UpperHalfPlane.coe '' {z : ℍ | |z.re| < 1 / 2 ∧ 1 < z.im}) =
      Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioi (1 : ℝ) := by
  ext p
  simp only [mem_preimage, mem_image, mem_ofPred_eq, mem_prod, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨τ, ⟨h0, h1⟩, hτ⟩
    have hre : τ.re = p.1 := by simpa [toC_apply] using congrArg Complex.re hτ
    have him : τ.im = p.2 := by simpa [toC_apply] using congrArg Complex.im hτ
    rw [hre] at h0
    rw [him] at h1
    exact ⟨abs_lt.mp h0, h1⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨⟨toC p, by simpa [toC_apply] using (zero_lt_one.trans h2)⟩, ⟨?_, ?_⟩, rfl⟩
    · have : |p.1| < 1 / 2 := abs_lt.mpr ⟨h0, h1⟩
      simpa [toC_apply] using this
    · simpa [toC_apply] using h2

/-- **Fubini on the half-strip**: `∫ G dμ = ∫_{y > 1} ∫_{|x| < ½} G(x + iy) dx dy/y²`. -/
theorem integral_upper_iterated (G : ℍ → ℂ)
    (hint : IntegrableOn G {z : ℍ | |z.re| < 1 / 2 ∧ 1 < z.im}) :
    ∫ z in {z : ℍ | |z.re| < 1 / 2 ∧ 1 < z.im}, G z =
      ∫ y in Ioi (1 : ℝ), ∫ x in Ioo (-(1 / 2) : ℝ) (1 / 2), planeIntegrand G (x, y) := by
  rw [setIntegral_upperHalfPlane _ measurableSet_upper, toC_preimage_upper]
  rw [integrableOn_upperHalfPlane_iff _ measurableSet_upper, toC_preimage_upper] at hint
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact hint

/-- **A cusp form has no constant term**: `∫_{−½}^{½} f(x + iy) dx = 0`. -/
theorem integral_Ioo_cuspForm_eq_zero {k : ℤ} (f : CuspForm 𝒮ℒ k) {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioo (-(1 / 2) : ℝ) (1 / 2), f (pt x hy) = 0 := by
  have h0 := ModularFormClass.qExpansion_coeff_eq_intervalIntegral f one_pos
    one_mem_strictPeriods_SL 0 hy
  rw [TauTrack.S69.ShimuraInputs.qExpansion_coeff_zero_cuspForm one_mem_strictPeriods_SL f] at h0
  simp only [pow_zero, div_one, one_mul] at h0
  have hq := TauTrack.S69.ShimuraInputs.isQSeries_cuspForm one_mem_strictPeriods_SL f
  have hper : Function.Periodic (fun x : ℝ ↦ f (pt x hy)) 1 := by
    intro x
    have e : pt (x + 1) hy = ((1 : ℤ) : ℝ) +ᵥ pt x hy := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_vadd, coe_pt, coe_pt]
      push_cast
      ring
    simp only
    rw [e, hq.vadd]
  have h1 := hper.intervalIntegral_add_eq (-(1 / 2)) 0
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at h1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num), h1]
  rw [h0, Complex.ofReal_one, div_one, one_mul]
  rfl

end Upper

/-! ## Exponential decay of the adjoint at the cusp -/

section Decay

open TauTrack.RankinSelberg TauTrack.Haberland

theorem continuous_pt {y : ℝ} (hy : 0 < y) : Continuous fun x : ℝ ↦ pt x hy := by
  refine UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr ?_
  change Continuous fun x : ℝ ↦ ((x : ℂ) + y * I)
  fun_prop

theorem re_pt (x : ℝ) {y : ℝ} (hy : 0 < y) : (pt x hy).re = x := by
  change ((x : ℂ) + y * I).re = x
  simp

theorem continuous_twKerV_pt (lam : ℕ) (μ : ℤ) (τ : ℍ) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ ↦ twKerV lam μ τ (pt x hy) := by
  have h := (continuous_twKerV_prod lam μ).comp
    (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ ↦ τ) (continuous_pt hy))
  exact h

theorem planeIntegrand_adj (lam : ℕ) (μ : ℤ) {k : ℤ} (f : CuspForm 𝒮ℒ k) (τ : ℍ) (x : ℝ)
    {y : ℝ} (hy : 0 < y) (s : ℂ) :
    planeIntegrand (fun z ↦ twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) (x, y) =
      (((y ^ 2)⁻¹ * y ^ (2 * lam) : ℝ) : ℂ) *
        ((twKerV lam μ τ (pt x hy) - s) * f (pt x hy) + s * f (pt x hy)) := by
  rw [planeIntegrand_pt _ x hy]
  simp only [im_pt]
  push_cast
  ring

theorem norm_adj_sub_le (lam : ℕ) (μ : ℤ) {k : ℤ} (f : CuspForm 𝒮ℒ k) {τ : ℍ}
    (hτ : 1 ≤ τ.im) {C : ℝ}
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-(2 * π * z.im))) {y : ℝ} (hy : 1 < y)
    {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ‖(twKerV lam μ τ (pt x (one_pos.trans hy)) -
        (Real.sqrt τ.im : ℂ) * kerZero lam μ τ (pt 0 (one_pos.trans hy))) *
        f (pt x (one_pos.trans hy))‖ ≤
      Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / 8)) * kerC lam y) *
        (C * Real.exp (-(2 * π * y))) := by
  have hy0 : 0 < y := one_pos.trans hy
  obtain ⟨hx0, hx1⟩ := hx
  have hxr : |(pt x hy0).re| ≤ 1 / 2 := by rw [re_pt]; exact abs_le.mpr ⟨hx0.le, hx1.le⟩
  have hyp : 1 / 2 ≤ (pt x hy0).im := by rw [im_pt]; linarith
  have hy2 : 1 / 2 ≤ (pt x hy0).im ^ 2 := by rw [im_pt]; nlinarith
  have hz : kerZero lam μ τ (pt 0 hy0) = kerZero lam μ τ (pt x hy0) :=
    kerZero_congr lam μ τ (by rw [im_pt, im_pt])
  have hD := norm_twKer_sub_kerZero_le lam μ (τ := τ) hτ hxr hyp hy2
  have hf := hC (pt x hy0) hyp
  rw [im_pt] at hD hf
  have e : twKerV lam μ τ (pt x hy0) - (Real.sqrt τ.im : ℂ) * kerZero lam μ τ (pt 0 hy0) =
      (Real.sqrt τ.im : ℂ) * (twKer lam μ τ (pt x hy0) - kerZero lam μ τ (pt x hy0)) := by
    rw [hz, twKerV, UpperHalfPlane.coe_im]
    ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h0 : 0 ≤ Real.sqrt τ.im := Real.sqrt_nonneg _
  have h1 : 0 ≤ ‖twKer lam μ τ (pt x hy0) - kerZero lam μ τ (pt x hy0)‖ := norm_nonneg _
  calc Real.sqrt τ.im * ‖twKer lam μ τ (pt x hy0) - kerZero lam μ τ (pt x hy0)‖ *
        ‖f (pt x hy0)‖
      ≤ Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / 8)) * kerC lam y) *
        (C * Real.exp (-(2 * π * y))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hD h0) hf (norm_nonneg _)
        exact mul_nonneg h0 (h1.trans hD)

/-- **The `x`-integral above height `1`**: the `a = b = 0` part of the kernel is constant in `x`
and `f` has no constant term, so only `K − K⁰` survives. -/
theorem norm_integral_Ioo_le (lam : ℕ) (μ : ℤ) {k : ℤ} (f : CuspForm 𝒮ℒ k) {τ : ℍ}
    (hτ : 1 ≤ τ.im) {C : ℝ}
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-(2 * π * z.im))) {y : ℝ} (hy : 1 < y) :
    ‖∫ x in Ioo (-(1 / 2) : ℝ) (1 / 2), planeIntegrand
        (fun z ↦ twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) (x, y)‖ ≤
      (y ^ 2)⁻¹ * y ^ (2 * lam) * (Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / 8)) *
        kerC lam y) * (C * Real.exp (-(2 * π * y)))) := by
  have hy0 : 0 < y := one_pos.trans hy
  have hFc : Continuous fun x : ℝ ↦ f (pt x hy0) := (continuous_cuspForm f).comp (continuous_pt hy0)
  have hiK : IntegrableOn (fun x : ℝ ↦ (twKerV lam μ τ (pt x hy0) -
      (Real.sqrt τ.im : ℂ) * kerZero lam μ τ (pt 0 hy0)) * f (pt x hy0))
      (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    (((continuous_twKerV_pt lam μ τ hy0).sub continuous_const).mul hFc).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hiF : IntegrableOn (fun x : ℝ ↦ (Real.sqrt τ.im : ℂ) * kerZero lam μ τ (pt 0 hy0) *
      f (pt x hy0)) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    (continuous_const.mul hFc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x _ ↦ planeIntegrand_adj lam μ f τ x hy0
    ((Real.sqrt τ.im : ℂ) * kerZero lam μ τ (pt 0 hy0))), integral_const_mul,
    integral_add hiK hiF, integral_const_mul, integral_Ioo_cuspForm_eq_zero f hy0, mul_zero,
    add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Ioo (-(1 / 2) : ℝ) (1 / 2)) measure_Ioo_lt_top
    (fun x hx ↦ norm_adj_sub_le lam μ f hτ hC hy hx)
  rwa [Real.volume_real_Ioo_of_le (by norm_num), show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num,
    mul_one] at h

/-- The `y`-majorant above height `1`: `y^{2λ+4} e^{−2πy}` is integrable on `(1, ∞)`. -/
theorem integrableOn_pow_exp (lam : ℕ) :
    IntegrableOn (fun y : ℝ ↦ y ^ (((2 * lam + 4 : ℕ) : ℝ)) * Real.exp (-(2 * π) * y ^ (1 : ℝ)))
      (Ioi 1) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow
    (by have : (0 : ℝ) ≤ ((2 * lam + 4 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith) one_pos
    (by positivity)).mono_set (Ioi_subset_Ioi zero_le_one)

theorem adj_upper_le (lam : ℕ) {C : ℝ} (hC0 : 0 ≤ C) {y : ℝ} (hy : 1 < y) (E : ℝ) (hE : 0 ≤ E) :
    (y ^ 2)⁻¹ * y ^ (2 * lam) * (E * kerC lam y * (C * Real.exp (-(2 * π * y)))) ≤
      E * (lam.factorial * Real.exp (32 / π) * 1400 ^ 3 * C *
        (y ^ (((2 * lam + 4 : ℕ) : ℝ)) * Real.exp (-(2 * π) * y ^ (1 : ℝ)))) := by
  have hy0 : 0 < y := one_pos.trans hy
  have hK := kerC_le lam (y := y) (by linarith)
  rw [Real.rpow_natCast, Real.rpow_one]
  have e : (y ^ 2)⁻¹ * y ^ (2 * lam) * y ^ 6 = y ^ (2 * lam + 4) := by
    field_simp
    ring
  have hexp : Real.exp (-(2 * π * y)) = Real.exp (-(2 * π) * y) := by ring_nf
  rw [← hexp]
  calc (y ^ 2)⁻¹ * y ^ (2 * lam) * (E * kerC lam y * (C * Real.exp (-(2 * π * y))))
      ≤ (y ^ 2)⁻¹ * y ^ (2 * lam) * (E * (lam.factorial * Real.exp (32 / π) * 1400 ^ 3 * y ^ 6) *
        (C * Real.exp (-(2 * π * y)))) := by gcongr
    _ = E * (lam.factorial * Real.exp (32 / π) * 1400 ^ 3 * C *
        (((y ^ 2)⁻¹ * y ^ (2 * lam) * y ^ 6) * Real.exp (-(2 * π * y)))) := by ring
    _ = _ := by rw [e]

/-- **Exponential decay of the adjoint at `i∞`** (round 14, step 3): for `λ ≥ 1` and a cusp form
`f` of weight `k ≥ 0`, `|(Φ*f)_μ(τ)| ≤ D √v e^{−π(v − 1)/8}` on `v ≥ 1`. Below height `1` the
whole kernel decays (`norm_twKer_le_decay`); above it, the `a = b = 0` part is constant in `x`
and `f` has no constant term (`integral_Ioo_cuspForm_eq_zero`), and the rest decays
(`norm_twKer_sub_kerZero_le`). -/
theorem exists_norm_adjMu_le_exp (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) :
    ∃ D, 0 ≤ D ∧ ∀ τ : ℍ, 1 ≤ τ.im →
      ‖adjMu lam μ f τ‖ ≤ D * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / 8))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cuspForm_le_exp hk f
  set Kf := lam.factorial * Real.exp (32 / π) * 1400 ^ 3 * C *
    ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6)) with hKf
  set V := volume.real ModularGroup.fdo with hV
  set K₁ := lam.factorial * Real.exp (32 / π) * 1400 ^ 3 * C with hK₁
  set J := ∫ y in Ioi (1 : ℝ), K₁ * (y ^ (((2 * lam + 4 : ℕ) : ℝ)) *
    Real.exp (-(2 * π) * y ^ (1 : ℝ))) with hJ
  have hKf0 : 0 ≤ Kf := by positivity
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun y hy ↦ by
    have : (0 : ℝ) < y := zero_lt_one.trans hy
    positivity
  refine ⟨Kf * V + J, by positivity, fun τ hτ ↦ ?_⟩
  have hτ' : (1 : ℝ) / 2 ≤ τ.im := by linarith
  have hint := integrableOn_adjMu (lam := lam) hk f μ hτ'
  set E := Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / 8)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hLo : MeasurableSet {z : ℍ | z.im ≤ 1} :=
    measurableSet_le UpperHalfPlane.continuous_im.measurable measurable_const
  unfold adjMu
  rw [← integral_inter_add_sdiff hLo hint]
  -- below height `1`
  have h1 : ‖∫ z in ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1},
      twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ E * Kf * V := by
    have hvol : volume (ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1}) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr volume_fdo_ne_top)
    have hb : ∀ z ∈ ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1},
        ‖twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ E * Kf := by
      rintro z ⟨hz, hz1⟩
      obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
      have h3 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
      have hy2 : 1 / 2 ≤ z.im ^ 2 := by linarith
      have hK := norm_twKer_le_decay lam hlam μ (τ := τ) hτ hx hy hy2 hz1
      rw [UpperHalfPlane.coe_im] at hK
      have hb := kerC_mul_norm_le f lam hC0 hC hy
      have hy0 := z.im_pos
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), twKerV,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        UpperHalfPlane.coe_im]
      calc Real.sqrt τ.im * ‖twKer lam μ τ z‖ * ‖f z‖ * z.im ^ (2 * lam)
          ≤ Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / 8)) * kerC lam z.im) * ‖f z‖ *
            z.im ^ (2 * lam) := by gcongr
        _ = E * (kerC lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by rw [hE]; ring
        _ ≤ E * Kf := by gcongr
    refine (norm_setIntegral_le_of_norm_le_const hvol hb).trans ?_
    have hm : volume.real (ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1}) ≤ V :=
      measureReal_mono inter_subset_left volume_fdo_ne_top
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  -- above height `1`
  have h2 : ‖∫ z in ModularGroup.fdo \ {z : ℍ | z.im ≤ 1},
      twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ E * J := by
    have hint' := hint.mono_set (sdiff_subset (t := {z : ℍ | z.im ≤ 1}))
    rw [fdo_diff_eq] at hint' ⊢
    rw [integral_upper_iterated _ hint']
    have hg : IntegrableOn (fun y : ℝ ↦ E * (K₁ * (y ^ (((2 * lam + 4 : ℕ) : ℝ)) *
        Real.exp (-(2 * π) * y ^ (1 : ℝ))))) (Ioi 1) :=
      ((integrableOn_pow_exp lam).const_mul K₁).const_mul E
    refine (norm_integral_le_of_norm_le hg ?_).trans (le_of_eq ?_)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦ ?_)
      refine (norm_integral_Ioo_le lam μ f hτ hC hy).trans ?_
      have h := adj_upper_le lam hC0 hy E hE0
      rw [hE] at h ⊢
      calc (y ^ 2)⁻¹ * y ^ (2 * lam) * (Real.sqrt τ.im *
            (Real.exp (-(π * (τ.im - 1) / 8)) * kerC lam y) * (C * Real.exp (-(2 * π * y))))
          = (y ^ 2)⁻¹ * y ^ (2 * lam) * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / 8)) *
            kerC lam y * (C * Real.exp (-(2 * π * y)))) := by ring
        _ ≤ _ := h
        _ = _ := by rw [hK₁]
    · rw [integral_const_mul]
  calc ‖(∫ z in ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1},
        twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) +
      ∫ z in ModularGroup.fdo \ {z : ℍ | z.im ≤ 1},
        twKerV lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖
      ≤ E * Kf * V + E * J := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (Kf * V + J) * E := by ring

end Decay

end TauTrack.ShimuraKohnen
