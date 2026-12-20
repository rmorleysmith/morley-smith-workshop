module

public import TauTrack.ShimuraKohnen.TwistKernelD
public import TauTrack.ShimuraKohnen.LiftIntegral

/-!
# Round 15: the theta lift of a Kohnen–Zagier datum as an integral over `F₁`

Round 5 (`LiftIntegral`) for any `KDatum` `T` (`D = −t`): the lift density
`F_z(τ) = (h₀ \overline{√v K₀} + h₁ \overline{√v K₁})(τ, z) v^{k−½}` (`liftDensity`) with the
kernel `T.twKerVD` of `TwistKernelD`; its `SL₂(ℤ)`-invariance (`liftDensity_T`, `liftDensity_S`,
`liftDensity_smul`: `(h₀, h₁)` and `√v K_μ` have the same multiplier for every datum),
continuity, the bound on `𝒟ᵒ` and integrability (`exists_bound_liftDensity`,
`integrableOn_liftDensity`), the lift `shkLift` and its `z`-laws (`shkLift_T`, `shkLift_S`,
`shkLiftSIF`). The proofs are round 5's with the datum's laws in place of `D = −4`'s.

No named inputs. No novelty is claimed.

**Links reached.** At `T = MinusFour.kdM4` this is round 5's lift (`MinusFour.twKerD_kdM4`).
-/

@[expose] public section

open Complex Filter Topology Asymptotics MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

namespace KDatum

variable (T : KDatum)

/-! ## CS-3(b): the lift density and its `SL₂(ℤ)`-invariance -/

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

/-- **The lift density** `Σ_μ h_μ(τ) \overline{√v K_μ(τ, z)} v^{k−½}`, `k = λ + 1`: the pairing
of the vector-valued form `(h₀, h₁)` of `H ∈ S⁺_{k−½}` with the twisted kernel. Both transform
with the same multiplier `√τ^{2k−1} (1 + i)/2 [[1, 1], [1, −1]]` under `S` and `diag(1, −i)`
under `T` (`hMu0_S`, `hMu0_T`; `T.twKerVD_S`, `T.twKerD_T`), so the density is
`SL₂(ℤ)`-invariant. -/
noncomputable def liftDensity (z τ : ℍ) : ℂ :=
  (H.hMu0 τ * conj (T.twKerVD lam 0 τ z) + H.hMu1 τ * conj (T.twKerVD lam 1 τ z)) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem liftDensity_T (z τ : ℍ) :
    T.liftDensity H z (ModularGroup.T • τ) = T.liftDensity H z τ := by
  have hc : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  have hi : (ModularGroup.T • τ).im = τ.im := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]
  have e0 : cexp (-(π * I * ((0 : ℤ) : ℂ) / 2)) = 1 := by simp
  have e1 : cexp (-(π * I * ((1 : ℤ) : ℂ) / 2)) = -I := by
    rw [show -(π * I * ((1 : ℤ) : ℂ) / 2) = -π / 2 * I by push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I]
  unfold KDatum.liftDensity
  rw [hc, hi, H.hMu0_T, H.hMu1_T, T.twKerVD_T, T.twKerVD_T, e0, e1]
  simp only [one_mul, map_mul, map_neg, Complex.conj_I, neg_neg]
  set R := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  linear_combination (-(H.hMu1 τ * conj (T.twKerVD lam 1 τ z) * R)) * I_sq

theorem liftDensity_S (hk : Even ((lam : ℤ) + 1)) (z τ : ℍ) :
    T.liftDensity H z (ModularGroup.S • τ) = T.liftDensity H z τ := by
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
  have hV0 : T.twKerVD lam 0 (-1 / (τ : ℂ)) z =
      B * (T.twKerVD lam 0 τ z + T.twKerVD lam 1 τ z) := by
    rw [T.twKerVD_S hτ z lam 0 (Or.inl rfl), hA]; push_cast; ring
  have hV1 : T.twKerVD lam 1 (-1 / (τ : ℂ)) z =
      B * (T.twKerVD lam 0 τ z - T.twKerVD lam 1 τ z) := by
    rw [T.twKerVD_S hτ z lam 1 (Or.inr rfl), hA]; push_cast; ring
  have hh0 : H.hMu0 (-1 / (τ : ℂ)) = B * (H.hMu0 τ + H.hMu1 τ) := by
    rw [H.hMu0_S hk hτ, hB, hm]
  have hh1 : H.hMu1 (-1 / (τ : ℂ)) = B * (H.hMu0 τ - H.hMu1 τ) := by
    rw [H.hMu1_S hk hτ, hB, hm]
  have hinv : (N : ℂ) ^ m * ((N : ℂ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ hNm
  unfold KDatum.liftDensity
  rw [hc, hi, hh0, hh1, hV0, hV1, hr]
  simp only [map_mul, map_add, map_sub]
  push_cast
  set X := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  set P := H.hMu0 τ * conj (T.twKerVD lam 0 τ z) + H.hMu1 τ * conj (T.twKerVD lam 1 τ z)
  linear_combination (2 * P * X * ((N : ℂ) ^ m)⁻¹) * hBB + (P * X) * hinv

/-- **`SL₂(ℤ)`-invariance of the lift density** in `τ` (generated by `S`, `T`). -/
theorem liftDensity_smul (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (g : SL(2, ℤ)) (τ : ℍ) :
    T.liftDensity H z (g • τ) = T.liftDensity H z τ := by
  have hle : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤
      invariantSubgroup (T.liftDensity H z) := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact T.liftDensity_S H hk z
    · exact T.liftDensity_T H z
  rw [SpecialLinearGroup.SL2Z_generators] at hle
  exact hle (Subgroup.mem_top g) τ

/-! ## Continuity in `τ` -/

/-- **`τ ↦ K_μ^{(λ)}(τ, z)` is continuous on `ℍ`**: the series `T.twKerD_eq_tsum` converges
uniformly on `Im τ > 4v₀` (majorant `norm_qz_pow_mul_le`). -/
theorem continuous_twKer (lam : ℕ) (μ : ℤ) (z : ℍ) : Continuous fun τ : ℍ ↦ T.twKerD lam μ τ z := by
  have heq : (fun τ : ℍ ↦ T.twKerD lam μ τ z) = fun τ : ℍ ↦ ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) *
      (qz z.re z.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp ((τ : ℂ) / T.t).re ((τ : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)) :=
    funext fun τ ↦ T.twKerD_eq_tsum τ.im_pos z lam μ
  rw [heq, continuous_iff_continuousAt]
  intro τ₀
  have hc4 : Continuous fun τ : ℍ ↦ (τ : ℂ) / T.t :=
    UpperHalfPlane.continuous_coe.div_const _
  set v₀ := ((τ₀ : ℂ) / T.t).im / 2 with hv₀def
  have hpos : 0 < ((τ₀ : ℂ) / T.t).im := T.im_div_t_pos τ₀.im_pos
  have hv₀ : 0 < v₀ := by rw [hv₀def]; positivity
  set U : Set ℍ := {τ | v₀ < ((τ : ℂ) / T.t).im}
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
    have hW := T.norm_W_le μ Q.a Q.b Q.c
    have hb := norm_qz_pow_mul_le (τ := (τ : ℂ) / T.t) (w := 0) (S := 0) hv₀ z.im_pos
      ⟨le_of_lt hτ, le_rfl, le_rfl, by simp⟩ lam Q
    exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

theorem continuous_twKerV (lam : ℕ) (μ : ℤ) (z : ℍ) :
    Continuous fun τ : ℍ ↦ T.twKerVD lam μ τ z :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (Complex.continuous_im.comp UpperHalfPlane.continuous_coe))).mul (T.continuous_twKer lam μ z)

theorem continuous_liftDensity (z : ℍ) : Continuous (T.liftDensity H z) := by
  unfold KDatum.liftDensity
  exact (((continuous_hMu0 H).mul (Complex.continuous_conj.comp (T.continuous_twKerV lam 0 z))).add
    ((continuous_hMu1 H).mul (Complex.continuous_conj.comp (T.continuous_twKerV lam 1 z)))).mul
    (Complex.continuous_ofReal.comp
      (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ .inl τ.im_ne_zero))

/-! ## CS-3(c): a bound on `F₁` and integrability -/

/-- **The lift density is bounded on the fundamental domain** (exponential decay of `h_μ`,
boundedness of `K_μ` on `Im τ ≥ √3/2`). -/
theorem exists_bound_liftDensity (z : ℍ) :
    ∃ M, ∀ τ ∈ ModularGroup.fdo, ‖T.liftDensity H z τ‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hMu_le_exp H (v₀ := 1 / 2) (by norm_num)
  have hK0 := majK_pos z
  set L := (lam.factorial : ℝ) * (Real.exp (1 / (π * (1 / (2 * T.t)) * z.im ^ 2)) *
    ∑' Q : BQF, Real.exp (-(π * (1 / (2 * T.t)) / (4 * majK z)) *
      ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)))
  refine ⟨2 * C * L * ((lam + 1).factorial * (2 / π) ^ (lam + 1)), fun τ hτ ↦ ?_⟩
  have h3 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hτ
  have hv := τ.im_pos
  have hv2 : 1 / 2 ≤ τ.im := by nlinarith
  have hv' : 1 / 2 ≤ (τ : ℂ).im := hv2
  obtain ⟨e0, e1⟩ := hC τ hv'
  replace e0 : ‖H.hMu0 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) := e0
  replace e1 : ‖H.hMu1 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) := e1
  have hK : ∀ μ : ℤ, ‖T.twKerD lam μ τ z‖ ≤ L := fun μ ↦
    T.norm_twKerD_le (v₀ := 1 / (2 * T.t)) (y₀ := z.im) (M := majK z)
      (div_pos one_pos (mul_pos two_pos (Nat.cast_pos.mpr T.t_pos))) z.im_pos
      hK0 (by
        have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
        rw [div_natCast_im, le_div_iff₀ ht,
          show 1 / (2 * (T.t : ℝ)) * T.t = 1 / 2 by field_simp]
        exact hv')
      le_rfl le_rfl lam μ
  have hL : 0 ≤ L := (norm_nonneg _).trans (hK 0)
  have hV : ∀ μ : ℤ, ‖T.twKerVD lam μ τ z‖ ≤ Real.sqrt τ.im * L := fun μ ↦ by
    unfold KDatum.twKerVD
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK μ) (Real.sqrt_nonneg _)
  have hpow : Real.sqrt τ.im * τ.im ^ ((lam : ℝ) + 1 / 2) = τ.im ^ (lam + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv, show (1 / 2 : ℝ) + ((lam : ℝ) + 1 / 2) =
      ((lam + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hR : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  have hE := Real.exp_pos (-(π * τ.im / 2))
  have hfin := pow_mul_exp_le (lam + 1) hv.le
  unfold KDatum.liftDensity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  have hsum : ‖H.hMu0 τ * conj (T.twKerVD lam 0 τ z) + H.hMu1 τ * conj (T.twKerVD lam 1 τ z)‖ ≤
      2 * (C * Real.exp (-(π * τ.im / 2))) * (Real.sqrt τ.im * L) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have a0 := mul_le_mul e0 (hV 0) (norm_nonneg _) (by positivity)
    have a1 := mul_le_mul e1 (hV 1) (norm_nonneg _) (by positivity)
    linarith
  calc ‖H.hMu0 τ * conj (T.twKerVD lam 0 τ z) + H.hMu1 τ * conj (T.twKerVD lam 1 τ z)‖ *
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
    IntegrableOn (T.liftDensity H z) ModularGroup.fdo volume := by
  obtain ⟨M, hM⟩ := T.exists_bound_liftDensity H z
  have hsub : ModularGroup.fdo ⊆ ModularGroup.fd := fun τ h ↦ by
    rw [ModularGroup.fdo_eq_interior_fd] at h; exact interior_subset h
  refine Measure.integrableOn_of_bounded (M := M)
    ((measure_mono hsub).trans_lt ModularGroup.volume_fd_lt_top).ne
    (T.continuous_liftDensity H z).aestronglyMeasurable ?_
  exact (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
    (Filter.Eventually.of_forall hM)

/-! ## The lift and its `z`-laws -/

/-- **The twisted theta lift** of `H ∈ S⁺_{k−½}` (`k = λ + 1`, `D = −4`):
`Φ(z) = ∫_{𝒟ᵒ} Σ_μ h_μ(τ) \overline{√v K_μ^{(λ)}(τ, z)} v^{k−½} dμ(τ)`. -/
noncomputable def shkLift (z : ℍ) : ℂ := ∫ τ in ModularGroup.fdo, T.liftDensity H z τ

theorem twKerV_smulT (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) :
    T.twKerVD lam μ τ (ModularGroup.T • z) = T.twKerVD lam μ τ z := by
  unfold KDatum.twKerVD
  rw [T.twKerD_smulT lam μ hμ]

theorem twKerV_smulS {τ : ℂ} (hτ : 0 < τ.im) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (z : ℍ) :
    T.twKerVD lam μ τ (ModularGroup.S • z) =
      ((z.re : ℂ) - z.im * I) ^ (2 * lam) * T.twKerVD lam μ τ z := by
  unfold KDatum.twKerVD
  rw [T.twKerD_smulS hτ lam μ hμ]
  ring

theorem liftDensity_smulT_z (z τ : ℍ) :
    T.liftDensity H (ModularGroup.T • z) τ = T.liftDensity H z τ := by
  unfold KDatum.liftDensity
  rw [T.twKerV_smulT lam 0 (Or.inl rfl), T.twKerV_smulT lam 1 (Or.inr rfl)]

theorem liftDensity_smulS_z (z τ : ℍ) :
    T.liftDensity H (ModularGroup.S • z) τ = (z : ℂ) ^ (2 * lam) * T.liftDensity H z τ := by
  have hz : ((z.re : ℝ) : ℂ) + (z.im : ℂ) * I = (z : ℂ) := by
    rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, Complex.re_add_im]
  have hc : conj (((z.re : ℂ) - z.im * I) ^ (2 * lam)) = (z : ℂ) ^ (2 * lam) := by
    rw [map_pow, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, ← hz]
    ring
  unfold KDatum.liftDensity
  rw [T.twKerV_smulS τ.im_pos lam 0 (Or.inl rfl), T.twKerV_smulS τ.im_pos lam 1 (Or.inr rfl),
    map_mul, map_mul, hc]
  ring

/-- **The lift is invariant under `z ↦ z + 1`.** -/
theorem shkLift_T (z : ℍ) : T.shkLift H (ModularGroup.T • z) = T.shkLift H z := by
  unfold KDatum.shkLift
  simp_rw [T.liftDensity_smulT_z]

/-- **The lift has weight `2k − 2 = 2λ` under `z ↦ −1/z`**: `Φ(−1/z) = z^{2k−2} Φ(z)`. -/
theorem shkLift_S (z : ℍ) :
    T.shkLift H (ModularGroup.S • z) = (z : ℂ) ^ (2 * lam) * T.shkLift H z := by
  unfold KDatum.shkLift
  simp_rw [T.liftDensity_smulS_z]
  exact integral_const_mul _ _

theorem shkLift_slash_S :
    (T.shkLift H) ∣[((2 * lam : ℕ) : ℤ)] ModularGroup.S = T.shkLift H := by
  ext z
  rw [ModularForm.slash_action_eq'_iff, T.shkLift_S]
  simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_one, Int.cast_zero, one_mul, add_zero, zpow_natCast]

theorem shkLift_slash_T :
    (T.shkLift H) ∣[((2 * lam : ℕ) : ℤ)] ModularGroup.T = T.shkLift H := by
  ext z
  rw [ModularForm.slash_action_eq'_iff, T.shkLift_T]
  simp [ModularGroup.T]

/-- **The lift is a slash-invariant form of weight `2k − 2` for `SL₂(ℤ)`** (from the `S`- and
`T`-laws, `slash_action_generators_SL2Z`). Holomorphy and vanishing at `i∞` are CS-4. -/
noncomputable def shkLiftSIF : SlashInvariantForm 𝒮ℒ ((2 * lam : ℕ) : ℤ) where
  toFun := T.shkLift H
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z (T.shkLift_slash_S H)
      (T.shkLift_slash_T H) A


end KDatum

end TauTrack.ShimuraKohnen
