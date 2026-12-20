module

public import TauTrack.ShimuraKohnen.TwistCentral
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic

/-!
# The Petersson norms of Kohnen–Zagier at `D = −4`: `⟨h, h⟩` and `⟨f, f⟩` as positive reals

Stage (b) of Kohnen–Zagier at `D = −4`, `λ = 9`, and the exact statement of stage (e).

* **`integrableOn_petNorm`**: the invariant density `(|h₀|² + |h₁|²)v^{k−½}` of 1.160/1.164 (the
  diagonal of the pairing behind the lift) is integrable over `𝒟ᵒ`;
  **`setIntegral_petNorm_eq_of_isFundamentalDomain`**: its integral is the same over every
  fundamental domain of `PSL(2, ℤ)`.
* **`plusPet`**: `⟨h, h⟩ = 4^{−(k−½)} ∫_{𝒟} (|h₀|² + |h₁|²)v^{k−½} dμ`, which is
  Kohnen–Zagier's `(1/6)∫_{Γ₀(4)∖ℍ} |h|²v^{k−½} dμ` (`w = 4τ` takes `Γ₀(4)` to `Γ⁰(4)`, whose
  six cosets `T^j`, `S`, `T²S` sum `|h₀ + h₁|²` to `6(|h₀|² + |h₁|²)`).
  **`plusPet_pos`**: `⟨h, h⟩ > 0` for `h ≠ 0` — a zero integral forces the density to vanish on
  `𝒟ᵒ`, hence each `q`-series on a disc about `i/2`, hence everywhere (identity theorem), hence
  every coefficient (`resPart_eq_zero_of_vanish`, `coeff_eq_zero_of_petNorm_fdo`).
* **`petOne`**: `⟨f, f⟩ = ∫_{𝒟} |f|²y^k dμ`; **`petOne_eq_peterssonInnerFd`**: it is Tau Ceti's
  level-one pairing; **`petOne_pos`**: positive for `f ≠ 0`.
* **The witness**: **`plusPet_hTen_pos`**, **`petOne_deltaE6_pos`**.
* **`KohnenZagierMinusFour`** (the statement; proved in `PoincareAdjoint.kohnenZagierMinusFour`):
  `c(4)²/⟨h, h⟩ = (8!/π⁹)·2^{17}·L(ΔE₆ ⊗ χ₋₄, 9)/⟨ΔE₆, ΔE₆⟩`, `2^{17} = 4^{λ−½}`. The script
  `scripts/numerics/shk_kz_constant.py` computes both norms by Gauss–Legendre over `𝒟`
  (`⟨f, f⟩ = 4.594736 · 10^{−6}`, `⟨h, h⟩ = 6.074966 · 10^{−11}`) and finds the two sides equal
  to `1 + 10^{−14}`; equivalently `⟨h, h⟩/⟨f, f⟩ = π⁹/(2^{15}·8!·L(ΔE₆ ⊗ χ₋₄, 9))`.

**Links reached.** The diagonal of 1.164's invariant pairing, integrated over `𝒟`, is
Kohnen–Zagier's Petersson product on `Γ₀(4)` with their `1/6`; with Tau Ceti's level-one
Petersson product both sides of Kohnen–Zagier's formula are now defined in Lean as positive
reals, and the constant is checked against the corpus's own normalisations.

Sources: Kohnen–Zagier, *Invent. Math.* 64 (1981), Theorem 1; Kohnen, *Math. Ann.* 271 (1985);
Petersson (1939) `[memory]`. No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex MeasureTheory Filter Topology
open scoped Real MatrixGroups UpperHalfPlane ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## The plus side: `⟨h, h⟩` from the invariant density `petNorm` -/

section Plus

variable {k : ℤ} (H : PlusCuspForm k)

/-- The invariant density `(|h₀|² + |h₁|²) v^{k−½}` is integrable over `𝒟ᵒ` (bounded,
continuous, and `vol(𝒟) = π/3 < ∞`). -/
theorem integrableOn_petNorm (hk : Even k) :
    IntegrableOn (petNorm H) ModularGroup.fdo volume := by
  obtain ⟨M, hM⟩ := exists_bound_petNorm H hk
  have hsub : ModularGroup.fdo ⊆ ModularGroup.fd := fun τ h ↦ by
    rw [ModularGroup.fdo_eq_interior_fd] at h; exact interior_subset h
  refine Measure.integrableOn_of_bounded (M := M)
    ((measure_mono hsub).trans_lt ModularGroup.volume_fd_lt_top).ne
    (continuous_petNorm H).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun τ ↦ ?_
  rw [Real.norm_of_nonneg (petNorm_nonneg H τ)]
  exact hM τ

/-- **The integral does not depend on the fundamental domain**: any fundamental domain for
`PSL(2, ℤ)` gives the same value, the density being `SL(2, ℤ)`-invariant. -/
theorem setIntegral_petNorm_eq_of_isFundamentalDomain (hk : Even k) {S : Set ℍ}
    (hS : IsFundamentalDomain PSL(2, ℤ) S volume) :
    ∫ τ in S, petNorm H τ = ∫ τ in ModularGroup.fdo, petNorm H τ :=
  hS.setIntegral_eq ModularGroup.isFundamentalDomain_fdo fun g τ ↦
    QuotientGroup.induction_on g fun γ ↦ petNorm_smul H hk γ τ

/-- **Kohnen–Zagier's Petersson norm** of a plus cusp form of weight `k − ½`:
`⟨h, h⟩ = (1/6) ∫_{Γ₀(4)∖ℍ} |h|² v^{k−½} dμ = 4^{−(k−½)} ∫_{𝒟} (|h₀|² + |h₁|²) v^{k−½} dμ`
(the substitution `w = 4τ` takes `Γ₀(4)` to `Γ⁰(4)`, whose six cosets `T^j` (`j < 4`), `S`,
`T²S` sum `|h₀ + h₁|²` to `6(|h₀|² + |h₁|²)` by the unitary multiplier of 1.164). -/
noncomputable def plusPet : ℝ :=
  (4 : ℝ) ^ (-((k : ℝ) - 1 / 2)) * ∫ τ in ModularGroup.fdo, petNorm H τ

theorem plusPet_nonneg : 0 ≤ plusPet H :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (setIntegral_nonneg ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ petNorm_nonneg H τ)

theorem hMu_eq_zero_of_petNorm_eq_zero {τ : ℍ} (h : petNorm H τ = 0) :
    H.hMu0 τ = 0 ∧ H.hMu1 τ = 0 := by
  unfold petNorm at h
  have hv : 0 < τ.im ^ ((k : ℝ) - 1 / 2) := Real.rpow_pos_of_pos τ.im_pos _
  have h' : ‖H.hMu0 τ‖ ^ 2 + ‖H.hMu1 τ‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact absurd h hv.ne'
  have h0 : ‖H.hMu0 τ‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖H.hMu0 τ‖, sq_nonneg ‖H.hMu1 τ‖]
  have h1 : ‖H.hMu1 τ‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖H.hMu0 τ‖, sq_nonneg ‖H.hMu1 τ‖]
  exact ⟨norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0),
    norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)⟩

/-- The disc of radius `1/4` about `2i` lies in `𝒟ᵒ`. -/
theorem mem_fdo_of_norm_sub_lt {z : ℂ} (hz : ‖z - 2 * I‖ < 1 / 4) (hz' : 0 < z.im) :
    (⟨z, hz'⟩ : ℍ) ∈ ModularGroup.fdo := by
  have hre := Complex.abs_re_le_norm (z - 2 * I)
  have him := Complex.abs_im_le_norm (z - 2 * I)
  simp only [sub_re, mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self,
    sub_zero, sub_im, mul_im, add_zero] at hre him
  have hi : 7 / 4 < z.im := by
    have := (abs_lt.mp (him.trans_lt hz)).1
    linarith
  refine ⟨?_, ?_⟩
  · show 1 < Complex.normSq z
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg z.re]
  · show |z.re| < 1 / 2
    linarith

/-- If `h_ρ` vanishes on `𝒟ᵒ`, its `q`-series vanishes identically (identity theorem on the
half-plane, from a disc about `i/2`), so its coefficients vanish. -/
theorem resPart_eq_zero_of_vanish (ρ : ℤ)
    (hz : ∀ τ : ℍ, τ ∈ ModularGroup.fdo → qser (resPart H.coeff ρ) ((τ : ℂ) / 4) = 0)
    (N : ℤ) : resPart H.coeff ρ N = 0 := by
  set b := resPart H.coeff ρ
  have hb := qsummable_resPart H.qsummable ρ
  have hb0 := resPart_nonpos H.coeff_nonpos ρ
  have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have han := (differentiableOn_qser hb hb0).analyticOnNhd hU
  have hpre : IsPreconnected {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  have hmem : I / 2 ∈ {w : ℂ | 0 < w.im} := by
    show 0 < (I / 2).im
    simp
  have hev : qser b =ᶠ[𝓝 (I / 2)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (I / 2) (show (0 : ℝ) < 1 / 16 by norm_num)] with w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h4 : ‖4 * w - 2 * I‖ < 1 / 4 := by
      rw [show 4 * w - 2 * I = 4 * (w - I / 2) by ring, norm_mul]
      norm_num
      linarith
    have hi : 0 < (4 * w).im := by
      have := (abs_le.mp ((Complex.abs_im_le_norm _).trans h4.le)).1
      simp only [sub_im, mul_im, re_ofNat, im_ofNat, I_re, I_im, mul_zero, mul_one,
        zero_mul, add_zero] at this ⊢
      linarith
    have := hz ⟨4 * w, hi⟩ (mem_fdo_of_norm_sub_lt h4 hi)
    simpa [show (4 * w) / 4 = w by ring] using this
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hmem hev
  exact qser_coeff_eq_zero_of_eq_zero hb hb0 (fun τ hτ ↦ hall hτ) N

/-- A plus cusp form whose density vanishes on `𝒟ᵒ` is zero. -/
theorem coeff_eq_zero_of_petNorm_fdo (hz : ∀ τ ∈ ModularGroup.fdo, petNorm H τ = 0) :
    H.coeff = 0 := by
  have h0 := resPart_eq_zero_of_vanish H 0 fun τ hτ ↦
    (hMu_eq_zero_of_petNorm_eq_zero H (hz τ hτ)).1
  have h3 := resPart_eq_zero_of_vanish H 3 fun τ hτ ↦
    (hMu_eq_zero_of_petNorm_eq_zero H (hz τ hτ)).2
  funext N
  by_contra hN
  rcases H.coeff_plus N hN with h | h
  · have := h0 N
    simp only [resPart, h, ↓reduceIte] at this
    exact hN this
  · have := h3 N
    simp only [resPart, h, ↓reduceIte] at this
    exact hN this

/-- **Positivity**: `∫_{𝒟ᵒ} petNorm > 0` for a nonzero plus cusp form (a nonnegative
continuous function with zero integral vanishes on the open set `𝒟ᵒ`). -/
theorem integral_petNorm_pos (hk : Even k) (hH : H.coeff ≠ 0) :
    0 < ∫ τ in ModularGroup.fdo, petNorm H τ := by
  have hnn : 0 ≤ ∫ τ in ModularGroup.fdo, petNorm H τ :=
    setIntegral_nonneg ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ petNorm_nonneg H τ
  refine hnn.lt_of_ne fun h ↦ hH ?_
  have hae : petNorm H =ᵐ[volume.restrict ModularGroup.fdo] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (petNorm_nonneg H))
      (integrableOn_petNorm H hk)).mp h.symm
  have hon := Measure.eqOn_of_ae_eq hae (continuous_petNorm H).continuousOn continuousOn_const
    (by rw [ModularGroup.isOpen_fdo.interior_eq]; exact subset_closure)
  exact coeff_eq_zero_of_petNorm_fdo H fun τ hτ ↦ hon hτ

/-- **`⟨h, h⟩` is a positive real** for every nonzero `h ∈ S⁺_{k−½}(Γ₀(4))`, `k` even. -/
theorem plusPet_pos (hk : Even k) (hH : H.coeff ≠ 0) : 0 < plusPet H :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (integral_petNorm_pos H hk hH)

end Plus

/-! ## The level-one side: `⟨f, f⟩` -/

section LevelOne

variable {k : ℤ}

/-- The Petersson norm on `S_k(SL(2, ℤ))`: `⟨f, f⟩ = ∫_{𝒟ᵒ} |f|² y^k dμ`. -/
noncomputable def petOne (f : CuspForm 𝒮ℒ k) : ℝ :=
  ∫ τ in ModularGroup.fdo, Complex.normSq (f τ) * τ.im ^ k

/-- It is Tau Ceti's level-one pairing (`𝒟` and `𝒟ᵒ` differ by a null set). -/
theorem petOne_eq_peterssonInnerFd (f : CuspForm 𝒮ℒ k) :
    (petOne f : ℂ) = f.peterssonInnerFd f := by
  rw [CuspForm.peterssonInnerFd_def, UpperHalfPlane.peterssonInner_def]
  simp_rw [UpperHalfPlane.petersson_self_eq_ofReal]
  rw [integral_complex_ofReal, petOne, setIntegral_congr_set ModularGroup.fd_ae_eq_fdo]

theorem petOne_nonneg (f : CuspForm 𝒮ℒ k) : 0 ≤ petOne f :=
  setIntegral_nonneg ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦
    mul_nonneg (Complex.normSq_nonneg _) (zpow_nonneg τ.im_pos.le _)

/-- **`⟨f, f⟩` is a positive real** for every nonzero level-one cusp form. -/
theorem petOne_pos {f : CuspForm 𝒮ℒ k} (hf : f ≠ 0) : 0 < petOne f := by
  refine (petOne_nonneg f).lt_of_ne fun h ↦ hf ?_
  refine CuspForm.peterssonInnerFd_definite f ?_
  rw [← petOne_eq_peterssonInnerFd, ← h, Complex.ofReal_zero]

end LevelOne

/-! ## The witness at `λ = 9`, `D = −4` -/

theorem hTen_coeff_ne_zero : hTen.coeff ≠ 0 := fun h ↦ by
  have := hTen_coeff_four
  rw [h] at this
  norm_num at this

/-- `⟨h, h⟩ > 0` for the plus form of `φ_{10,1}`. -/
theorem plusPet_hTen_pos : 0 < plusPet hTen :=
  plusPet_pos hTen even_nine_add_one hTen_coeff_ne_zero

theorem deltaE6_ne_zero : deltaE6 ≠ 0 := by
  rw [deltaE6]
  exact smul_ne_zero (inv_ne_zero (by norm_num)) shkCusp_hTen_ne_zero

/-- `⟨ΔE₆, ΔE₆⟩ > 0`. -/
theorem petOne_deltaE6_pos : 0 < petOne deltaE6 :=
  petOne_pos deltaE6_ne_zero

/-- **Kohnen–Zagier at `D = −4` for the witness**, the target of stage (e), stated exactly:
`c(4)² / ⟨h, h⟩ = (8!/π⁹) · 4^{17/2} · L(ΔE₆ ⊗ χ₋₄, 9) / ⟨ΔE₆, ΔE₆⟩` with `4^{17/2} = 2^{17}`.
Not proved here; `scripts/numerics/shk_kz_constant.py` evaluates both sides
(`6.5843990922 · 10^{10}`, ratio `1 + 10^{−14}`). -/
def KohnenZagierMinusFour : Prop :=
  hTen.coeff 4 ^ 2 / (plusPet hTen : ℂ) =
    (Nat.factorial 8 : ℂ) / (π : ℂ) ^ 9 * 2 ^ 17 *
      ModularForm.L eighteen_pos (twistOne chiNeg4 deltaE6) 9 / (petOne deltaE6 : ℂ)

end TauTrack.ShimuraKohnen
