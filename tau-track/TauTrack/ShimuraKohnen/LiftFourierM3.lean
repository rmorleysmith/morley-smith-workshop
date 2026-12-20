module

public import TauTrack.ShimuraKohnen.LiftZeroM3
public import TauTrack.ShimuraKohnen.LiftFourier

/-!
# The `D = −3` `(n, J)`-family, strip domination, `u`-integral and strip integral

This file mirrors `LiftFourier.lean` for the `D = −3` datum `kdM3` (`LiftZeroM3.lean`), skipping
a separate `LiftDominateM3`: the majorant `majTM3` of the `(n, J)`-family `tTM3` directly proves
both measurability and `∫_{strip} |G_z| dμ < ∞`, discharging the hypotheses of
`LiftUnfoldD.KDatum.shkLift_eq_strip` unconditionally (`shkLiftM3_eq_strip`).

* **Component bounds.** `exists_norm_hMu1_le` (mirroring `exists_norm_hMu0_le`) and
  `exists_norm_hMu_sum_le`: `|h₀(τ)| + |h₁(τ)| ≤ A (v + v⁻¹)^{λ+1} e^{−πv/2}`.
* **The `(n, J)`-family.** `tTM3` (`h_{J mod 2}(τ) \overline{∂_s^λ T_J|₀} v^{λ+½}` on `ℕ+ × ℤ`),
  `majTM3`, `norm_tTM3_le`, `hasSum_majTM3`, `hasSum_tTM3`, `exists_majorantM3_le`,
  **`tsum_lintegral_tTM3_ne_top`**, `measurable_tTM3`, `measurable_unfoldG_M3`,
  `lintegral_strip_unfoldG_M3_ne_top`, and **`shkLiftM3_eq_strip`**.
* **The `u`-integral.** `hMu1_eq_cexp_mul_qser`, `qsummable_coeff_four_add_three`,
  `integral_Ico_hMuOf_mul` (orthogonality picks `c(3J²)` for both parities of `J`), and
  **`integral_Ico_tTM3`**.
* **The strip integral.** `integrableOn_tTM3` and **`integral_strip_tTM3`**, landing in
  `VIntegral.vKer` at `w₀ = yn/√3`, `j = √3J/2`.

No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen.MinusThree

open TauTrack.Siegel TauTrack.Siegel.PlusSpace TauTrack.RankinSelberg TauTrack.Haberland

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

/-! ## The component bound on `|h₀| + |h₁|` -/

/-- **`h₁` on all of `ℍ`**: `|h₁(τ)| ≤ A (v + v⁻¹)^{k} e^{−πv/2}`, `k = λ + 1`
(mirror of `exists_norm_hMu0_le`). -/
theorem exists_norm_hMu1_le (hk : Even ((lam : ℤ) + 1)) :
    ∃ A, 0 ≤ A ∧ ∀ τ : ℍ,
      ‖H.hMu1 τ‖ ≤ A * (τ.im + τ.im⁻¹) ^ (lam + 1) * Real.exp (-(π * τ.im / 2)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hMu_le_exp H one_pos
  obtain ⟨P, hP⟩ := exists_bound_petNorm H hk
  have hP0 : 0 ≤ P := (petNorm_nonneg H UpperHalfPlane.I).trans (hP _)
  refine ⟨C + (1 + P) * Real.exp (π / 2), by positivity, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set w := v + v⁻¹ with hw
  have hvi : 0 < v⁻¹ := inv_pos.mpr hv
  have hw1 : 1 ≤ w := one_le_add_inv hv
  have hW : 1 ≤ w ^ (lam + 1) := one_le_pow₀ hw1
  have hE : 0 < Real.exp (-(π * v / 2)) := Real.exp_pos _
  rcases le_or_gt 1 v with h1 | h1
  · have h := (hC τ (by simpa using h1)).2
    simp only [UpperHalfPlane.coe_im] at h
    calc ‖H.hMu1 τ‖ ≤ C * Real.exp (-(π * v / 2)) := h
      _ ≤ (C + (1 + P) * Real.exp (π / 2)) * Real.exp (-(π * v / 2)) := by
          gcongr; nlinarith [Real.exp_pos (π / 2)]
      _ ≤ (C + (1 + P) * Real.exp (π / 2)) * w ^ (lam + 1) * Real.exp (-(π * v / 2)) := by
          have h0 : 0 ≤ (C + (1 + P) * Real.exp (π / 2)) * Real.exp (-(π * v / 2)) := by
            positivity
          nlinarith
  · have hp := hP τ
    unfold petNorm at hp
    have hexp : ((((lam : ℤ) + 1 : ℤ) : ℝ) - 1 / 2) = (lam : ℝ) + 1 / 2 := by push_cast; ring
    rw [hexp] at hp
    have hV : 0 < v ^ ((lam : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hv _
    have h2 : ‖H.hMu1 τ‖ ^ 2 * v ^ ((lam : ℝ) + 1 / 2) ≤ P := by
      have : 0 ≤ ‖H.hMu0 τ‖ ^ 2 * v ^ ((lam : ℝ) + 1 / 2) := by positivity
      nlinarith
    have hinv1 : 1 ≤ v⁻¹ := ((one_lt_inv₀ hv).mpr h1).le
    have h3 : (v ^ ((lam : ℝ) + 1 / 2))⁻¹ ≤ w ^ (lam + 1) := by
      rw [← Real.inv_rpow hv.le]
      calc v⁻¹ ^ ((lam : ℝ) + 1 / 2) ≤ v⁻¹ ^ (((lam + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hinv1 (by push_cast; linarith)
        _ = v⁻¹ ^ (lam + 1) := Real.rpow_natCast _ _
        _ ≤ w ^ (lam + 1) := pow_le_pow_left₀ hvi.le (by linarith) _
    have h4 : ‖H.hMu1 τ‖ ^ 2 ≤ P * w ^ (lam + 1) := by
      have : ‖H.hMu1 τ‖ ^ 2 ≤ P * (v ^ ((lam : ℝ) + 1 / 2))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hV]; exact h2
      exact this.trans (mul_le_mul_of_nonneg_left h3 hP0)
    have h5 : ‖H.hMu1 τ‖ ≤ 1 + ‖H.hMu1 τ‖ ^ 2 := by nlinarith [norm_nonneg (H.hMu1 τ)]
    have h6 : 1 ≤ Real.exp (π / 2) * Real.exp (-(π * v / 2)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    calc ‖H.hMu1 τ‖ ≤ (1 + P) * w ^ (lam + 1) := by nlinarith
      _ ≤ (1 + P) * w ^ (lam + 1) * (Real.exp (π / 2) * Real.exp (-(π * v / 2))) :=
          le_mul_of_one_le_right (by positivity) h6
      _ ≤ (C + (1 + P) * Real.exp (π / 2)) * w ^ (lam + 1) * Real.exp (-(π * v / 2)) := by
          have : 0 ≤ C * w ^ (lam + 1) * Real.exp (-(π * v / 2)) := by positivity
          nlinarith

theorem exists_norm_hMu_sum_le (hk : Even ((lam : ℤ) + 1)) :
    ∃ A, 0 ≤ A ∧ ∀ τ : ℍ,
      ‖H.hMu0 τ‖ + ‖H.hMu1 τ‖ ≤ A * (τ.im + τ.im⁻¹) ^ (lam + 1) * Real.exp (-(π * τ.im / 2)) := by
  obtain ⟨A₀, hA₀, h0⟩ := exists_norm_hMu0_le H hk
  obtain ⟨A₁, hA₁, h1⟩ := exists_norm_hMu1_le H hk
  refine ⟨A₀ + A₁, by positivity, fun τ ↦ ?_⟩
  have := h0 τ
  have := h1 τ
  linarith

theorem norm_hMuOf_le (J : ℤ) (τ : ℍ) : ‖hMuOf H J τ‖ ≤ ‖H.hMu0 τ‖ + ‖H.hMu1 τ‖ := by
  unfold hMuOf
  split_ifs
  · linarith [norm_nonneg (H.hMu1 τ)]
  · linarith [norm_nonneg (H.hMu0 τ)]

/-! ## The `(n, J)`-family on the strip -/

/-- **The `(n, J)`-term of `kdM3.unfoldG`**:
`F_z(τ; n, J) = h_{J mod 2}(τ) \overline{∂_s^λ T_J|₀} v^{λ+½}`. -/
noncomputable def tTM3 (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ℂ :=
  hMuOf H p.2 τ * conj (iteratedDeriv lam (tjF3 τ z ((p.1 : ℕ) : ℤ) p.2) 0) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem hasSum_tTM3_J (z τ : ℍ) (n : ℕ+) :
    HasSum (fun J : ℤ ↦ tTM3 H z (n, J) τ) (kdM3.termDensity H z τ (0, ((n : ℕ) : ℤ))) :=
  hasSum_termDensity_zero_n H z τ ((n : ℕ) : ℤ)

/-- The `n`-free kernel factor of the `D = −3` majorant. -/
noncomputable def kerBM3 (lam : ℕ) (z : ℍ) (v : ℝ) : ℝ :=
  lam.factorial * (Real.sqrt 3 * Real.exp (π * z.im ^ 2 / (48 * v)) *
    ∑' J : ℤ, Real.exp (-(π * (J : ℝ) ^ 2 * (3 * v / 4)))) / (π * z.im ^ 2 / 12) ^ lam

/-- The majorant of the `(n, J)`-term at `D = −3`. -/
noncomputable def majTM3 (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ℝ :=
  (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
    (lam.factorial * (Real.sqrt 3 * Real.exp (π * z.im ^ 2 / (48 * τ.im)) *
      Real.exp (-(π * (p.2 : ℝ) ^ 2 * (3 * τ.im / 4)))) / (π * z.im ^ 2 / 12) ^ lam) *
    Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) ^ (p.1 : ℕ)

theorem majTM3_nonneg (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : 0 ≤ majTM3 H z p τ := by
  have := z.im_pos
  have := τ.im_pos
  unfold majTM3
  positivity

theorem norm_tTM3_le (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : ‖tTM3 H z p τ‖ ≤ majTM3 H z p τ := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have hV : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  unfold tTM3 majTM3
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hV]
  have hK := norm_iteratedDeriv_tjF3_le τ.im_pos z lam (n := ((p.1 : ℕ) : ℤ))
    (by exact_mod_cast p.1.pos) p.2
  simp only [UpperHalfPlane.coe_im] at hK
  have hq : Real.exp (-(π * z.im ^ 2 * (((p.1 : ℕ) : ℤ) : ℝ) ^ 2 / (4 * τ.im))) ≤
      Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) ^ (p.1 : ℕ) := by
    have := exp_neg_mul_sq_le_pow (b := π * z.im ^ 2 / (4 * τ.im)) (by positivity) p.1
    convert this using 3
    push_cast
    ring
  set A := Real.exp (-(π * z.im ^ 2 * (((p.1 : ℕ) : ℤ) : ℝ) ^ 2 / (4 * τ.im)))
  set B := lam.factorial * (Real.sqrt 3 * Real.exp (π * z.im ^ 2 / (48 * τ.im)) *
      Real.exp (-(π * (p.2 : ℝ) ^ 2 * (3 * τ.im / 4)))) / (π * z.im ^ 2 / 12) ^ lam with hB
  have hB0 : 0 ≤ B := by positivity
  have hK' : ‖iteratedDeriv lam (tjF3 (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ ≤
      B * Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) ^ (p.1 : ℕ) := by
    refine hK.trans ?_
    calc lam.factorial * (Real.sqrt 3 * A * (Real.exp (π * z.im ^ 2 / (48 * τ.im)) *
          Real.exp (-(π * (p.2 : ℝ) ^ 2 * (3 * τ.im / 4))))) / (π * z.im ^ 2 / 12) ^ lam =
          B * A := by rw [hB]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hB0
  have hh := norm_hMuOf_le H p.2 τ
  calc ‖hMuOf H p.2 τ‖ * ‖iteratedDeriv lam (tjF3 (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ *
        τ.im ^ ((lam : ℝ) + 1 / 2)
      = ‖hMuOf H p.2 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
          ‖iteratedDeriv lam (tjF3 (τ : ℂ) z ((p.1 : ℕ) : ℤ) p.2) 0‖ := by ring
    _ ≤ (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
          (B * Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) ^ (p.1 : ℕ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hh hV) hK' (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem hasSum_majTM3 (z τ : ℍ) :
    HasSum (fun p ↦ majTM3 H z p τ) ((‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
      kerBM3 lam z τ.im * (Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) *
        (1 - Real.exp (-(π * z.im ^ 2 / (4 * τ.im))))⁻¹)) := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have hq1 := exp_neg_lt_one (x := π * z.im ^ 2 / (4 * τ.im)) (by positivity)
  have hP := hasSum_pow_pnat (Real.exp_pos (-(π * z.im ^ 2 / (4 * τ.im)))).le hq1
  have hJ := (summable_exp_theta3 hv).hasSum
  have hS : Summable fun p : ℕ+ × ℤ ↦ Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) ^ (p.1 : ℕ) *
      Real.exp (-(π * (p.2 : ℝ) ^ 2 * (3 * τ.im / 4))) :=
    Summable.mul_of_nonneg (f := fun n : ℕ+ ↦ Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) ^ (n : ℕ))
      (g := fun J : ℤ ↦ Real.exp (-(π * (J : ℝ) ^ 2 * (3 * τ.im / 4)))) hP.summable hJ.summable
      (fun n ↦ pow_nonneg (Real.exp_pos _).le _) fun J ↦ (Real.exp_pos _).le
  have hprod := HasSum.mul (f := fun n : ℕ+ ↦ Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) ^ (n : ℕ))
    (g := fun J : ℤ ↦ Real.exp (-(π * (J : ℝ) ^ 2 * (3 * τ.im / 4)))) hP hJ hS
  have h2 := hprod.mul_left ((‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
    (lam.factorial * (Real.sqrt 3 * Real.exp (π * z.im ^ 2 / (48 * τ.im))) /
      (π * z.im ^ 2 / 12) ^ lam))
  have hfun : (fun p ↦ majTM3 H z p τ) = fun p : ℕ+ × ℤ ↦ (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) *
      τ.im ^ ((lam : ℝ) + 1 / 2) * (lam.factorial *
        (Real.sqrt 3 * Real.exp (π * z.im ^ 2 / (48 * τ.im))) / (π * z.im ^ 2 / 12) ^ lam) *
      (Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) ^ (p.1 : ℕ) *
        Real.exp (-(π * (p.2 : ℝ) ^ 2 * (3 * τ.im / 4)))) := by
    funext p
    unfold majTM3
    ring
  rw [hfun]
  convert h2 using 1
  unfold kerBM3
  ring

theorem hasSum_tTM3 (z τ : ℍ) : HasSum (fun p ↦ tTM3 H z p τ) (kdM3.unfoldG H z τ) := by
  have hs : Summable fun p ↦ tTM3 H z p τ :=
    Summable.of_norm_bounded (hasSum_majTM3 H z τ).summable fun p ↦ norm_tTM3_le H z p τ
  have h := hs.tsum_prod' fun n ↦ (hasSum_tTM3_J H z τ n).summable
  convert hs.hasSum using 1
  rw [h]
  exact tsum_congr fun n ↦ (hasSum_tTM3_J H z τ n).tsum_eq.symm

/-! ## Strip domination and measurability -/

/-- **The majorant, absorbed**: `Σ majTM3 ≤ K v² e^{−πv/4}` on all of `ℍ`. -/
theorem exists_majorantM3_le (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    ∃ K, 0 ≤ K ∧ ∀ τ : ℍ, (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
      kerBM3 lam z τ.im * (Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) *
        (1 - Real.exp (-(π * z.im ^ 2 / (4 * τ.im))))⁻¹) ≤
      K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im))) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_hMu_sum_le H hk
  have hy := z.im_pos
  have hc : 0 < 11 * π * z.im ^ 2 / 48 := by positivity
  set K₀ := A * (lam.factorial * Real.sqrt 3 * (3 + 8 / (3 * π)) * (1 + 4 / (π * z.im ^ 2)) /
    (π * z.im ^ 2 / 12) ^ lam) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set M := 2 * lam + 4 with hM
  refine ⟨K₀ * ((M + 2).factorial / min (π / 4) (11 * π * z.im ^ 2 / 48) ^ (M + 2)),
    by have := lt_min (by positivity : 0 < π / 4) hc; positivity, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set w := v + v⁻¹ with hw
  have hw1 : 1 ≤ w := one_le_add_inv hv
  have hvw : v ≤ w := by have := inv_pos.mpr hv; linarith
  have hiw : v⁻¹ ≤ w := by linarith
  set q := Real.exp (-(π * z.im ^ 2 / (4 * v))) with hqdef
  have hx : 0 < π * z.im ^ 2 / (4 * v) := by positivity
  have hq1 : q < 1 := exp_neg_lt_one hx
  set Θ := ∑' J : ℤ, Real.exp (-(π * (J : ℝ) ^ 2 * (3 * v / 4))) with hΘdef
  have hΘ0 : 0 ≤ Θ := tsum_nonneg fun J ↦ (Real.exp_pos _).le
  have hh := hA τ
  have hV : v ^ ((lam : ℝ) + 1 / 2) ≤ w ^ (lam + 1) := by
    calc v ^ ((lam : ℝ) + 1 / 2) ≤ w ^ ((lam : ℝ) + 1 / 2) :=
          Real.rpow_le_rpow hv.le hvw (by positivity)
      _ ≤ w ^ (((lam + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hw1 (by push_cast; linarith)
      _ = w ^ (lam + 1) := Real.rpow_natCast _ _
  have hΘ : Θ ≤ (3 + 8 / (3 * π)) * w := by
    have h := tsum_exp_sq_int_le (v := 3 * v / 4) (by positivity)
    have e : 2 / (π * (3 * v / 4)) = 8 / (3 * π) * v⁻¹ := by field_simp; ring
    have h2 : 8 / (3 * π) * v⁻¹ ≤ 8 / (3 * π) * w :=
      mul_le_mul_of_nonneg_left hiw (by positivity)
    nlinarith
  have hq : (1 - q)⁻¹ ≤ (1 + 4 / (π * z.im ^ 2)) * w := by
    have h := inv_one_sub_exp_neg_le hx
    have e : 1 / (π * z.im ^ 2 / (4 * v)) = 4 / (π * z.im ^ 2) * v := by field_simp
    have h2 : 4 / (π * z.im ^ 2) * v ≤ 4 / (π * z.im ^ 2) * w :=
      mul_le_mul_of_nonneg_left hvw (by positivity)
    rw [e] at h
    nlinarith
  have hexp : Real.exp (π * z.im ^ 2 / (48 * v)) * q =
      Real.exp (-(11 * π * z.im ^ 2 / 48 / v)) := by
    rw [hqdef, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hq0 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  have hL1 : (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) :=
    mul_le_mul hh hV (Real.rpow_nonneg hv.le _) (by positivity)
  have hL2 : (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * Θ ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) * ((3 + 8 / (3 * π)) * w) :=
    mul_le_mul hL1 hΘ hΘ0 (by positivity)
  have hL3 : (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) * ((3 + 8 / (3 * π)) * w) *
        ((1 + 4 / (π * z.im ^ 2)) * w) :=
    mul_le_mul hL2 hq hq0 (by positivity)
  have hE0 : 0 ≤ lam.factorial * Real.sqrt 3 / (π * z.im ^ 2 / 12) ^ lam *
      Real.exp (-(11 * π * z.im ^ 2 / 48 / v)) := by positivity
  calc (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * kerBM3 lam z v * (q * (1 - q)⁻¹)
      = (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ *
          (lam.factorial * Real.sqrt 3 / (π * z.im ^ 2 / 12) ^ lam *
            (Real.exp (π * z.im ^ 2 / (48 * v)) * q)) := by
        unfold kerBM3; ring
    _ = (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ *
          (lam.factorial * Real.sqrt 3 / (π * z.im ^ 2 / 12) ^ lam *
            Real.exp (-(11 * π * z.im ^ 2 / 48 / v))) := by rw [hexp]
    _ ≤ (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) * ((3 + 8 / (3 * π)) * w) *
          ((1 + 4 / (π * z.im ^ 2)) * w) *
          (lam.factorial * Real.sqrt 3 / (π * z.im ^ 2 / 12) ^ lam *
            Real.exp (-(11 * π * z.im ^ 2 / 48 / v))) :=
        mul_le_mul_of_nonneg_right hL3 hE0
    _ = K₀ * (w ^ M * Real.exp (-(π * v / 2)) * Real.exp (-(11 * π * z.im ^ 2 / 48 / v))) := by
        rw [hK₀, hM]; ring
    _ ≤ K₀ * ((M + 2).factorial / min (π / 4) (11 * π * z.im ^ 2 / 48) ^ (M + 2) *
          (v ^ 2 * Real.exp (-(π / 4 * v)))) :=
        mul_le_mul_of_nonneg_left (absorb_le hv hc M) hK₀0
    _ = _ := by ring

theorem measurable_majTM3 (z : ℍ) (p : ℕ+ × ℤ) : Measurable (majTM3 H z p) := by
  have h0 : Measurable fun τ : ℍ ↦ H.hMu0 τ := (continuous_hMu0 H).measurable
  have h1 : Measurable fun τ : ℍ ↦ H.hMu1 τ := (continuous_hMu1 H).measurable
  have h2 : Measurable fun τ : ℍ ↦ τ.im := UpperHalfPlane.continuous_im.measurable
  unfold majTM3
  fun_prop

/-- **The `(n, J)`-family is absolutely integrable on the strip**:
`Σ_{n, J} ∫_{strip} |F_z(·; n, J)| dμ < ∞`. -/
theorem tsum_lintegral_tTM3_ne_top (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    ∑' p, ∫⁻ τ in strip, ‖tTM3 H z p τ‖ₑ ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_majorantM3_le H hk z
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 (by positivity : 0 < π / 4)) ?_
  calc ∑' p, ∫⁻ τ in strip, ‖tTM3 H z p τ‖ₑ
      ≤ ∑' p, ∫⁻ τ in strip, ENNReal.ofReal (majTM3 H z p τ) :=
        tsum_le_tsum fun p ↦ lintegral_mono fun τ ↦ by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_tTM3_le H z p τ)
    _ = ∫⁻ τ in strip, ∑' p, ENNReal.ofReal (majTM3 H z p τ) :=
        (lintegral_tsum fun p ↦ (measurable_majTM3 H z p).ennreal_ofReal.aemeasurable).symm
    _ = ∫⁻ τ in strip, ENNReal.ofReal (∑' p, majTM3 H z p τ) := by
        refine lintegral_congr fun τ ↦ ?_
        exact (ENNReal.ofReal_tsum_of_nonneg (majTM3_nonneg H z · τ)
          (hasSum_majTM3 H z τ).summable).symm
    _ ≤ ∫⁻ τ in strip, ENNReal.ofReal (K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im)))) :=
        lintegral_mono fun τ ↦ ENNReal.ofReal_le_ofReal ((hasSum_majTM3 H z τ).tsum_eq ▸ hK τ)

theorem tTM3_eq (z : ℍ) (p : ℕ+ × ℤ) (τ : ℍ) : tTM3 H z p τ = hMuOf H p.2 τ *
    conj (r3 * I * leg3 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
      cexp (2 * π * I * (3 * (p.2 : ℂ) ^ 2 / 4) * τ) * (r3 / 2) ^ lam *
      dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt 3) (Real.sqrt 3 * p.2 / 2) τ.im) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  unfold tTM3
  rw [iteratedDeriv_tjF3]
  rfl

theorem measurable_hMuOf (J : ℤ) : Measurable (hMuOf H J) := by
  unfold hMuOf
  split_ifs
  · exact (continuous_hMu0 H).measurable
  · exact (continuous_hMu1 H).measurable

theorem measurable_tTM3 (z : ℍ) (p : ℕ+ × ℤ) : Measurable (tTM3 H z p) := by
  have h1 : Measurable (hMuOf H p.2) := measurable_hMuOf H p.2
  have h2 : Measurable fun τ : ℍ ↦ τ.im := UpperHalfPlane.continuous_im.measurable
  have h3 : Measurable fun τ : ℍ ↦ (τ : ℂ) := UpperHalfPlane.continuous_coe.measurable
  have h4 : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have h5 : Measurable fun τ : ℍ ↦
      dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt 3) (Real.sqrt 3 * p.2 / 2) τ.im :=
    (measurable_dKer _ _ _ _).comp h2
  have e : tTM3 H z p = fun τ : ℍ ↦ hMuOf H p.2 τ *
      conj (r3 * I * leg3 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        cexp (2 * π * I * (3 * (p.2 : ℂ) ^ 2 / 4) * τ) * (r3 / 2) ^ lam *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt 3) (Real.sqrt 3 * p.2 / 2) τ.im) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := funext (tTM3_eq H z p)
  rw [e]
  fun_prop

theorem measurable_unfoldG_M3 (z : ℍ) : Measurable (kdM3.unfoldG H z) := by
  let e : ℕ ≃ ℕ+ × ℤ := (Denumerable.eqv (ℕ+ × ℤ)).symm
  refine measurable_of_tendsto_metrizable
    (f := fun N τ ↦ ∑ k ∈ Finset.range N, tTM3 H z (e k) τ)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦ measurable_tTM3 H z (e k))
    (tendsto_pi_nhds.mpr fun τ ↦ ?_)
  exact ((e.hasSum_iff).mpr (hasSum_tTM3 H z τ)).tendsto_sum_nat

theorem lintegral_strip_unfoldG_M3_ne_top (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    ∫⁻ τ in strip, ‖kdM3.unfoldG H z τ‖ₑ ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_majorantM3_le H hk z
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 (by positivity : 0 < π / 4)) ?_
  refine lintegral_mono fun τ ↦ ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : ‖kdM3.unfoldG H z τ‖ ≤ (‖H.hMu0 τ‖ + ‖H.hMu1 τ‖) * τ.im ^ ((lam : ℝ) + 1 / 2) *
      kerBM3 lam z τ.im * (Real.exp (-(π * z.im ^ 2 / (4 * τ.im))) *
        (1 - Real.exp (-(π * z.im ^ 2 / (4 * τ.im))))⁻¹) := by
    rw [← (hasSum_tTM3 H z τ).tsum_eq]
    exact tsum_of_norm_bounded (hasSum_majTM3 H z τ) (fun p ↦ norm_tTM3_le H z p τ)
  exact hle.trans (hK τ)

/-- **Unconditional unfolding at `D = −3`**:
`Φ_{-3}(z) = (2y/√3) ∫_{strip} G_z dμ`. -/
theorem shkLiftM3_eq_strip (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    kdM3.shkLift H z =
      ((2 * z.im / Real.sqrt 3 : ℝ) : ℂ) * ∫ τ in strip, kdM3.unfoldG H z τ :=
  kdM3.shkLift_eq_strip H hk z (measurable_unfoldG_M3 H z)
    (lintegral_strip_unfoldG_M3_ne_top H hk z)

/-! ## The `u`-integral: orthogonality picks `c(3J²)` for both parities of `J` -/

theorem hMu1_eq_cexp_mul_qser (τ : ℂ) :
    H.hMu1 τ = cexp (2 * π * I * (3 / 4) * τ) * qser (fun m ↦ H.coeff (4 * m + 3)) τ := by
  unfold PlusCuspForm.hMu1 qser
  rw [← tsum_mul_left]
  symm
  have hinj : Function.Injective (fun m : ℤ ↦ 4 * m + 3) := fun a b h ↦ by
    dsimp only at h; omega
  have hsupp : Function.support (fun N : ℤ ↦ resPart H.coeff 3 N *
      cexp (2 * π * I * (N * (τ / 4)))) ⊆ Set.range (fun m : ℤ ↦ 4 * m + 3) := by
    intro N hN
    simp only [Function.mem_support, resPart] at hN
    split_ifs at hN with h
    · exact ⟨N / 4, by simp only; omega⟩
    · exact absurd (zero_mul _) hN
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun m ↦ ?_
  simp only [resPart, show (4 * m + 3) % 4 = 3 by omega, ↓reduceIte]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem qsummable_coeff_four_add_three (H : PlusCuspForm ((lam : ℤ) + 1)) :
    QSummable fun m ↦ H.coeff (4 * m + 3) := by
  intro y hy
  have hinj : Function.Injective (fun m : ℤ ↦ 4 * m + 3) := fun a b h ↦ by
    dsimp only at h; omega
  refine (((H.qsummable (y / 4) (by positivity)).comp_injective hinj).mul_left
    (Real.exp (3 * π * y / 2))).congr fun m ↦ ?_
  simp only [Function.comp]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem integral_Ico_hMu1_mul {v : ℝ} (hv : 0 < v) (m : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, H.hMu1 ((x : ℂ) + v * I) *
        cexp (-(2 * π * I * ((m : ℂ) + 3 / 4) * x)) =
      H.coeff (4 * m + 3) * Real.exp (-(2 * π * ((m : ℝ) + 3 / 4) * v)) := by
  have hpt : ∀ x : ℝ, H.hMu1 ((x : ℂ) + v * I) * cexp (-(2 * π * I * ((m : ℂ) + 3 / 4) * x)) =
      ((Real.exp (-(2 * π * (3 / 4) * v)) : ℝ) : ℂ) *
        (qser (fun n ↦ H.coeff (4 * n + 3)) ((x : ℂ) + v * I) *
          cexp (-(2 * π * I * m * x))) := by
    intro x
    rw [hMu1_eq_cexp_mul_qser, Complex.ofReal_exp]
    have hsplit : cexp (2 * π * I * (3 / 4) * ((x : ℂ) + v * I)) =
        cexp (-(2 * π * (3 / 4) * v)) * cexp (2 * π * I * (3 / 4) * x) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination (2 * π * (3 / 4 : ℂ) * v) * I_sq
    rw [hsplit]
    have hcancel : cexp (2 * π * I * (3 / 4) * x) * cexp (-(2 * π * I * ((m : ℂ) + 3 / 4) * x)) =
        cexp (-(2 * π * I * m * x)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc cexp (-(2 * π * (3 / 4) * v)) * cexp (2 * π * I * (3 / 4) * x) *
          qser (fun n ↦ H.coeff (4 * n + 3)) ((x : ℂ) + v * I) *
          cexp (-(2 * π * I * ((m : ℂ) + 3 / 4) * x))
        = cexp (-(2 * π * (3 / 4) * v)) *
            (qser (fun n ↦ H.coeff (4 * n + 3)) ((x : ℂ) + v * I) *
              (cexp (2 * π * I * (3 / 4) * x) *
                cexp (-(2 * π * I * ((m : ℂ) + 3 / 4) * x)))) := by ring
      _ = _ := by rw [hcancel]; push_cast; rfl
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ hpt x), integral_const_mul,
    integral_Ico_qser_mul (qsummable_coeff_four_add_three H) hv m]
  have hE : Real.exp (-(2 * π * (3 / 4) * v)) * Real.exp (-(2 * π * (m : ℝ) * v)) =
      Real.exp (-(2 * π * ((m : ℝ) + 3 / 4) * v)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← hE]
  push_cast
  ring

/-- **Unified `u`-integral for both parities of `J`**:
`∫₀¹ h_{J mod 2}(x + iv) e(−3J²x/4) dx = c(3J²) e^{−3πJ²v/2}`. -/
theorem integral_Ico_hMuOf_mul {v : ℝ} (hv : 0 < v) (J : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, hMuOf H J (pt x hv) *
        cexp (-(2 * π * I * (3 * (J : ℂ) ^ 2 / 4) * x)) =
      H.coeff (3 * J ^ 2) * Real.exp (-(2 * π * (3 * (J : ℝ) ^ 2 / 4) * v)) := by
  rcases Int.even_or_odd J with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hJ : k + k = 2 * k := by ring
    rw [hJ]
    have hcoeff : 3 * (2 * k) ^ 2 = 4 * (3 * k ^ 2) := by ring
    have hexpC : (3 * ((2 * k : ℤ) : ℂ) ^ 2 / 4 : ℂ) = ((3 * k ^ 2 : ℤ) : ℂ) := by
      push_cast; ring
    have hexpR : (3 * ((2 * k : ℤ) : ℝ) ^ 2 / 4 : ℝ) = ((3 * k ^ 2 : ℤ) : ℝ) := by
      push_cast; ring
    simp only [hMuOf_two_mul, coe_pt, hexpC, hexpR, hcoeff]
    exact integral_Ico_hMu0_mul H hv (3 * k ^ 2)
  · have hcoeff : 3 * (2 * k + 1) ^ 2 = 4 * (3 * k ^ 2 + 3 * k) + 3 := by ring
    have hexpC : (3 * ((2 * k + 1 : ℤ) : ℂ) ^ 2 / 4 : ℂ) =
        (((3 * k ^ 2 + 3 * k : ℤ) : ℂ) + 3 / 4) := by push_cast; ring
    have hexpR : (3 * ((2 * k + 1 : ℤ) : ℝ) ^ 2 / 4 : ℝ) =
        (((3 * k ^ 2 + 3 * k : ℤ) : ℝ) + 3 / 4) := by push_cast; ring
    simp only [hMuOf_two_mul_add_one, coe_pt, hexpC, hexpR, hcoeff]
    exact integral_Ico_hMu1_mul H hv (3 * k ^ 2 + 3 * k)

theorem conj_cexp_three_sq_mul (J : ℤ) (x v : ℝ) :
    conj (cexp (2 * π * I * (3 * (J : ℂ) ^ 2 / 4) * ((x : ℂ) + v * I))) =
      cexp (-(2 * π * I * (3 * (J : ℂ) ^ 2 / 4) * x)) *
        ((Real.exp (-(2 * π * (3 * (J : ℝ) ^ 2 / 4) * v)) : ℝ) : ℂ) := by
  rw [← Complex.exp_conj, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_add, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_pow,
    map_intCast, map_ofNat]
  push_cast
  linear_combination (2 * π * (3 * (J : ℂ) ^ 2 / 4) * v) * I_sq

/-- **The `u`-integral of the `(n, J)`-term at `D = −3`**. -/
theorem integral_Ico_tTM3 (z : ℍ) (p : ℕ+ × ℤ) {v : ℝ} (hv : 0 < v) :
    ∫ x in Set.Ico (0 : ℝ) 1, tTM3 H z p (pt x hv) = H.coeff (3 * p.2 ^ 2) *
      conj (r3 * I * leg3 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        (r3 / 2) ^ lam *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt 3) (Real.sqrt 3 * p.2 / 2) v) *
      ((Real.exp (-(4 * π * (Real.sqrt 3 * (p.2 : ℝ) / 2) ^ 2 * v)) *
        v ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  set A := r3 * I * (leg3 ((p.1 : ℕ) : ℤ) : ℂ) *
    cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) * (r3 / 2) ^ lam *
    dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt 3) (Real.sqrt 3 * p.2 / 2) v with hA
  have hpt : ∀ x : ℝ, tTM3 H z p (pt x hv) =
      (hMuOf H p.2 (pt x hv) * cexp (-(2 * π * I * (3 * (p.2 : ℂ) ^ 2 / 4) * x))) *
      (conj A * ((Real.exp (-(2 * π * (3 * (p.2 : ℝ) ^ 2 / 4) * v)) *
        v ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    intro x
    rw [tTM3_eq, im_pt, coe_pt]
    have e : r3 * I * (leg3 ((p.1 : ℕ) : ℤ) : ℂ) *
        cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        cexp (2 * π * I * (3 * (p.2 : ℂ) ^ 2 / 4) * ((x : ℂ) + v * I)) * (r3 / 2) ^ lam *
        dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt 3) (Real.sqrt 3 * p.2 / 2) v =
        A * cexp (2 * π * I * (3 * (p.2 : ℂ) ^ 2 / 4) * ((x : ℂ) + v * I)) := by
      rw [hA]; ring
    rw [e, map_mul, conj_cexp_three_sq_mul]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ hpt x), integral_mul_const,
    integral_Ico_hMuOf_mul H hv]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hE : Real.exp (-(2 * π * (3 * (p.2 : ℝ) ^ 2 / 4) * v)) *
      Real.exp (-(2 * π * (3 * (p.2 : ℝ) ^ 2 / 4) * v)) =
      Real.exp (-(4 * π * (Real.sqrt 3 * (p.2 : ℝ) / 2) ^ 2 * v)) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, mul_pow, hsq]
    ring
  rw [← hE]
  push_cast
  ring

/-! ## The strip integral of each `(n, J)`-term -/

theorem integrableOn_tTM3 (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ) :
    IntegrableOn (tTM3 H z p) strip :=
  ⟨(measurable_tTM3 H z p).aestronglyMeasurable,
    lt_of_le_of_lt (le_tsum (fun p ↦ ∫⁻ τ in strip, ‖tTM3 H z p τ‖ₑ) p)
      (lt_top_iff_ne_top.mpr (tsum_lintegral_tTM3_ne_top H hk z))⟩

/-- **The strip integral of the `(n, J)`-term at `D = −3`**:
`∫_{strip} F_z(·; n, J) dμ = c(3J²) \overline{i√3 χ₋₃(n) e(Jxn) (√3/2)^λ}` times
`\overline{V_λ(y, yn/√3, √3J/2)}`. -/
theorem integral_strip_tTM3 (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (p : ℕ+ × ℤ) :
    ∫ τ in strip, tTM3 H z p τ = H.coeff (3 * p.2 ^ 2) *
      conj (r3 * I * leg3 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
        (r3 / 2) ^ lam) *
      conj (vKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt 3) (Real.sqrt 3 * p.2 / 2)) := by
  rw [integral_strip_iterated _ (integrableOn_tTM3 H hk z p)]
  have hin : ∀ y ∈ Set.Ioi (0 : ℝ), ∫ x in Set.Ico (0 : ℝ) 1, planeIntegrand (tTM3 H z p) (x, y) =
      H.coeff (3 * p.2 ^ 2) *
        conj (r3 * I * leg3 ((p.1 : ℕ) : ℤ) * cexp (2 * π * I * p.2 * (z.re * ((p.1 : ℕ) : ℤ))) *
          (r3 / 2) ^ lam) *
        conj (((y ^ ((lam : ℝ) - 3 / 2) *
          Real.exp (-(4 * π * (Real.sqrt 3 * (p.2 : ℝ) / 2) ^ 2 * y)) : ℝ) : ℂ) *
          dKer lam z.im (z.im * ((p.1 : ℕ) : ℤ) / Real.sqrt 3) (Real.sqrt 3 * p.2 / 2) y) := by
    intro y hy
    have hy' : (0 : ℝ) < y := hy
    rw [setIntegral_congr_fun measurableSet_Ico (fun x _ ↦ planeIntegrand_pt _ x hy'),
      integral_const_mul, integral_Ico_tTM3 H z p hy']
    have hr : y ^ ((lam : ℝ) + 1 / 2) = y ^ ((lam : ℝ) - 3 / 2) * y ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hy']
      norm_num
      ring_nf
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy'.ne'
    rw [hr]
    simp only [map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_const_mul, integral_conj]
  rfl

end TauTrack.ShimuraKohnen.MinusThree
