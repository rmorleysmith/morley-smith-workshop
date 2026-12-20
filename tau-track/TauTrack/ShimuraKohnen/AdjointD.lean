module

public import TauTrack.ShimuraKohnen.LiftIntegralD
public import TauTrack.ShimuraKohnen.AdjointFourier
public import TauTrack.ShimuraKohnen.AdjointDecay
public import TauTrack.ShimuraKohnen.PoincarePairing

/-!
# Generic adjoint, decay at `i∞`, and `PlusPair` for any `KDatum`

Ports `LiftAdjoint.lean`, `AdjointDecay.lean`, and the `PlusPair` part of `PoincareAdjoint.lean`
uniformly to any `T : KDatum`, reusing `kerCv`, `kerCv_le`, `kerCv_mul_norm_le`, `tsum_gauss3_le`,
`exists_norm_cuspForm_le_exp`, `one_le_majorant`, `fdo_diff_eq`, `integral_upper_iterated`,
`integral_Ioo_cuspForm_eq_zero`, and `integrableOn_pow_exp`.

* **Kernel bounds & joint continuity.** `T.norm_twKerD_le_kerCv`, `T.continuous_kerTerm`,
  `T.continuous_twKerD_prod`, `T.continuous_twKerVD_prod`, `T.continuous_liftDensity_prod`.
* **Adjointness.** `T.adjMu`, `T.integrableOn_adjMu`, and **`T.lift_adjoint`**:
  `∫_{𝒟ᵒ} T.shkLift H z \overline{f z} y^{2λ} dμ =
    ∫_{𝒟ᵒ} (h₀ \overline{(T.adjMu)_0} + h₁ \overline{(T.adjMu)_1}) v^{λ+½} dμ`.
* **Decay at `i∞`.** `T.kTerm`, `T.kerZero`, `T.norm_twKerD_sub_kerZero_le`,
  `T.norm_twKerD_le_decay`, and **`T.exists_norm_adjMu_le_exp`**:
  `|(T.adjMu λ μ f)(τ)| ≤ D √v e^{−π(v − 1)/(2 T.t)}` on `v ≥ 1`.
* **The `PlusPair` at `λ = 9`, `f = ΔE₆`.** `T.adjC`, `T.adjC_T`, `T.adjC_S`,
  `T.plusLaws_adjC`, `T.continuous_adjC`, `T.isBigO_nY_adjC`, and **`T.adjPair : PlusPair`**.

No named inputs. No novelty is claimed.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen.KDatum

open TauTrack.Siegel (csqrt_sq')
open TauTrack.Siegel.PlusSpace
open TauTrack.RankinSelberg (pt im_pt)
open TauTrack.Haberland (planeIntegrand)

variable (T : KDatum)

/-! ## Uniform kernel bounds and joint continuity -/

theorem norm_twKerD_le_kerCv (lam : ℕ) (μ : ℤ) {v₀ : ℝ} (hv₀ : 0 < v₀) {τ : ℂ} {z : ℍ}
    (hτ : v₀ ≤ (τ / T.t).im) (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) :
    ‖T.twKerD lam μ τ z‖ ≤ kerCv v₀ lam z.im := by
  set M := 14 + 5 * z.im ^ 2 with hMdef
  have hM : 0 < M := by positivity
  have h := T.norm_twKerD_le (v₀ := v₀) (y₀ := 1 / 2) (M := M) (τ := τ) (z := z) hv₀
    (by norm_num) hM hτ hy (majK_le hx hy) lam μ
  refine h.trans ?_
  unfold kerCv
  have hδ : 0 < π * v₀ / (4 * M) := by positivity
  have hg := tsum_gauss3_le hδ
  have e1 : 1 / (π * v₀ * (1 / 2) ^ 2) = 4 / (π * v₀) := by field_simp; norm_num
  have e2 : 2 / (π * v₀ / (4 * M)) = 8 * M / (π * v₀) := by field_simp; ring
  rw [e1]
  rw [e2] at hg
  gcongr

theorem continuous_kerTerm (lam : ℕ) (μ : ℤ) (Q : BQF) :
    Continuous fun p : ℍ × ℍ ↦ (T.W μ Q.a Q.b Q.c : ℂ) *
      (qz p.2.re p.2.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp ((p.1 : ℂ) / T.t).re ((p.1 : ℂ) / T.t).im p.2.re p.2.im 0 Q.a Q.b Q.c)) := by
  have hy : ∀ p : ℍ × ℍ, ((p.2.im : ℝ) : ℂ) ≠ 0 := fun p ↦ by exact_mod_cast p.2.im_pos.ne'
  have cx : Continuous fun p : ℍ × ℍ ↦ ((p.2.re : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_re.comp continuous_snd)
  have cy : Continuous fun p : ℍ × ℍ ↦ ((p.2.im : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp continuous_snd)
  have ct : Continuous fun p : ℍ × ℍ ↦ (p.1 : ℂ) / (T.t : ℂ) :=
    (UpperHalfPlane.continuous_coe.comp continuous_fst).div_const _
  have cu : Continuous fun p : ℍ × ℍ ↦ ((((p.1 : ℂ) / T.t).re : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp ct)
  have cv : Continuous fun p : ℍ × ℍ ↦ ((((p.1 : ℂ) / T.t).im : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp ct)
  have cz : Continuous fun p : ℍ × ℍ ↦ ((p.2.re : ℝ) : ℂ) + ((p.2.im : ℝ) : ℂ) * I :=
    cx.add (cy.mul continuous_const)
  have hq : Continuous fun p : ℍ × ℍ ↦ qz p.2.re p.2.im Q.a Q.b Q.c := by
    have hnum : Continuous fun p : ℍ × ℍ ↦ (Q.a : ℂ) * (((p.2.re : ℝ) : ℂ) +
        ((p.2.im : ℝ) : ℂ) * I) ^ 2 + (Q.b : ℂ) * (((p.2.re : ℝ) : ℂ) + ((p.2.im : ℝ) : ℂ) * I) +
        (Q.c : ℂ) :=
      ((continuous_const.mul (cz.pow 2)).add (continuous_const.mul cz)).add continuous_const
    exact hnum.div (cy.pow 2) fun p ↦ pow_ne_zero 2 (hy p)
  have hr : Continuous fun p : ℍ × ℍ ↦ ((Q.a : ℂ) * (((p.2.re : ℝ) : ℂ) ^ 2 +
      ((p.2.im : ℝ) : ℂ) ^ 2) + (Q.b : ℂ) * ((p.2.re : ℝ) : ℂ) + (Q.c : ℂ)) /
      ((p.2.im : ℝ) : ℂ) :=
    (((continuous_const.mul ((cx.pow 2).add (cy.pow 2))).add (continuous_const.mul cx)).add
      continuous_const).div cy hy
  have hs : Continuous fun p : ℍ × ℍ ↦
      sgExp ((p.1 : ℂ) / T.t).re ((p.1 : ℂ) / T.t).im p.2.re p.2.im 0 Q.a Q.b Q.c := by
    have e : (fun p : ℍ × ℍ ↦
        sgExp ((p.1 : ℂ) / T.t).re ((p.1 : ℂ) / T.t).im p.2.re p.2.im 0 Q.a Q.b Q.c) =
        fun p ↦ 0 * qz p.2.re p.2.im Q.a Q.b Q.c +
          π * I * ((((p.1 : ℂ) / T.t).re : ℝ) : ℂ) * ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / 2 -
          π * ((((p.1 : ℂ) / T.t).im : ℝ) : ℂ) * (((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) +
            2 * (((Q.a : ℂ) * (((p.2.re : ℝ) : ℂ) ^ 2 + ((p.2.im : ℝ) : ℂ) ^ 2) +
              (Q.b : ℂ) * ((p.2.re : ℝ) : ℂ) + (Q.c : ℂ)) / ((p.2.im : ℝ) : ℂ)) ^ 2) / 2 := by
      funext p
      unfold sgExp qz
      ring
    rw [e]
    exact ((continuous_const.mul hq).add ((((continuous_const.mul cu).mul
      continuous_const)).div_const 2)).sub (((continuous_const.mul cv).mul
      (continuous_const.add (continuous_const.mul (hr.pow 2)))).div_const 2)
  exact continuous_const.mul ((hq.pow lam).mul hs.cexp)

theorem continuous_twKerD_prod (lam : ℕ) (μ : ℤ) :
    Continuous fun p : ℍ × ℍ ↦ T.twKerD lam μ p.1 p.2 := by
  have heq : (fun p : ℍ × ℍ ↦ T.twKerD lam μ p.1 p.2) = fun p : ℍ × ℍ ↦
      ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) * (qz p.2.re p.2.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp ((p.1 : ℂ) / T.t).re ((p.1 : ℂ) / T.t).im p.2.re p.2.im 0 Q.a Q.b Q.c)) :=
    funext fun p ↦ T.twKerD_eq_tsum p.1.im_pos p.2 lam μ
  rw [heq, continuous_iff_continuousAt]
  intro p₀
  have ct : Continuous fun p : ℍ × ℍ ↦ (p.1 : ℂ) / (T.t : ℂ) :=
    (UpperHalfPlane.continuous_coe.comp continuous_fst).div_const _
  have cK : Continuous fun p : ℍ × ℍ ↦ majK p.2 := by
    have hy : ∀ p : ℍ × ℍ, 2 * p.2.im ^ 2 ≠ 0 := fun p ↦ by have := p.2.im_pos; positivity
    have cx : Continuous fun p : ℍ × ℍ ↦ p.2.re :=
      UpperHalfPlane.continuous_re.comp continuous_snd
    have cy : Continuous fun p : ℍ × ℍ ↦ p.2.im :=
      UpperHalfPlane.continuous_im.comp continuous_snd
    have ci : Continuous fun p : ℍ × ℍ ↦ 1 / (2 * p.2.im ^ 2) :=
      continuous_const.div (continuous_const.mul (cy.pow 2)) hy
    have c2 : Continuous fun p : ℍ × ℍ ↦ 2 + 8 * p.2.re ^ 2 * (1 / (2 * p.2.im ^ 2)) :=
      continuous_const.add ((continuous_const.mul (cx.pow 2)).mul ci)
    exact (ci.add c2).add (continuous_const.mul (((cy.pow 2).add
      ((((cx.pow 2).add (cy.pow 2)).pow 2).mul ci)).add ((cx.pow 2).mul c2)))
  set v₀ := ((p₀.1 : ℂ) / T.t).im / 2 with hv₀def
  set y₀ := p₀.2.im / 2 with hy₀def
  set M := majK p₀.2 + 1 with hMdef
  have hpos : 0 < ((p₀.1 : ℂ) / T.t).im := T.im_div_t_pos p₀.1.im_pos
  have hv₀ : 0 < v₀ := by rw [hv₀def]; positivity
  have hy₀ : 0 < y₀ := by rw [hy₀def]; exact half_pos p₀.2.im_pos
  have hM : 0 < M := by have := majK_pos p₀.2; rw [hMdef]; linarith
  set U : Set (ℍ × ℍ) := {p | v₀ < ((p.1 : ℂ) / T.t).im ∧ y₀ < p.2.im ∧ majK p.2 < M}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp ct)).inter
      ((isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp continuous_snd)).inter
        (isOpen_lt cK continuous_const))
  have hp₀ : p₀ ∈ U := by
    refine ⟨by rw [hv₀def]; linarith, by rw [hy₀def]; linarith [p₀.2.im_pos],
      by rw [hMdef]; linarith⟩
  have hδ : 0 < π * v₀ / (4 * M) := by positivity
  refine (continuousOn_tsum (u := fun Q : BQF ↦ (lam.factorial : ℝ) *
      (Real.exp ((0 + 1) ^ 2 / (π * v₀ * y₀ ^ 2)) *
        Real.exp (-(π * v₀ / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))))
    (fun Q ↦ (T.continuous_kerTerm lam μ Q).continuousOn)
    (((summable_gauss3 hδ).mul_left _).mul_left _) ?_).continuousAt (hU.mem_nhds hp₀)
  intro Q p hp
  rw [norm_mul]
  have hb := norm_qz_pow_mul_le (τ := (p.1 : ℂ) / T.t) (z := p.2) (w := 0) (S := 0) hv₀ hy₀
    ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2, by simp⟩ lam Q
  exact (mul_le_mul (T.norm_W_le _ _ _ _) hb (norm_nonneg _) zero_le_one).trans
    (le_of_eq (one_mul _))

theorem continuous_twKerVD_prod (lam : ℕ) (μ : ℤ) :
    Continuous fun p : ℍ × ℍ ↦ T.twKerVD lam μ p.1 p.2 :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp continuous_fst)))).mul
    (T.continuous_twKerD_prod lam μ)

/-! ## The adjoint `T.adjMu` and Fubini on `𝒟ᵒ × 𝒟ᵒ` -/

theorem half_div_t_pos : (0 : ℝ) < 1 / (2 * (T.t : ℝ)) := by
  have : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  positivity

theorem half_div_t_le_im {τ : ℂ} (hτ : 1 / 2 ≤ τ.im) :
    1 / (2 * (T.t : ℝ)) ≤ (τ / T.t).im := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  rw [div_natCast_im, le_div_iff₀ ht, show 1 / (2 * (T.t : ℝ)) * T.t = 1 / 2 by field_simp]
  exact hτ

theorem norm_liftDensity_le_kerCv {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ τ : ℂ, 1 / 2 ≤ τ.im → ‖H.hMu0 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) ∧
      ‖H.hMu1 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)))
    {z τ : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (hτ : 1 / 2 ≤ τ.im) :
    ‖T.liftDensity H z τ‖ ≤
      2 * C * kerCv (1 / (2 * (T.t : ℝ))) lam z.im *
        ((lam + 1).factorial * (2 / π) ^ (lam + 1)) := by
  have hv := τ.im_pos
  have hv' : 1 / 2 ≤ (τ : ℂ).im := hτ
  obtain ⟨e0, e1⟩ := hC τ hv'
  replace e0 : ‖H.hMu0 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) := e0
  replace e1 : ‖H.hMu1 τ‖ ≤ C * Real.exp (-(π * τ.im / 2)) := e1
  set L := kerCv (1 / (2 * (T.t : ℝ))) lam z.im
  have hK : ∀ μ : ℤ, ‖T.twKerD lam μ τ z‖ ≤ L := fun μ ↦
    T.norm_twKerD_le_kerCv lam μ T.half_div_t_pos (T.half_div_t_le_im hv') hx hy
  have hL : 0 ≤ L := (norm_nonneg _).trans (hK 0)
  have hV : ∀ μ : ℤ, ‖T.twKerVD lam μ τ z‖ ≤ Real.sqrt τ.im * L := fun μ ↦ by
    unfold KDatum.twKerVD
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK μ) (Real.sqrt_nonneg _)
  have hpow : Real.sqrt τ.im * τ.im ^ ((lam : ℝ) + 1 / 2) = τ.im ^ (lam + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv, show (1 / 2 : ℝ) + ((lam : ℝ) + 1 / 2) =
      ((lam + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hR : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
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
    _ ≤ 2 * C * L * ((lam + 1).factorial * (2 / π) ^ (lam + 1)) := by gcongr

theorem continuous_liftDensity_prod {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) :
    Continuous fun p : ℍ × ℍ ↦ T.liftDensity H p.1 p.2 := by
  have k0 : Continuous fun p : ℍ × ℍ ↦ T.twKerVD lam 0 p.2 p.1 := by
    have := (T.continuous_twKerVD_prod lam 0).comp
      ((continuous_snd (X := ℍ) (Y := ℍ)).prodMk continuous_fst)
    exact this
  have k1 : Continuous fun p : ℍ × ℍ ↦ T.twKerVD lam 1 p.2 p.1 := by
    have := (T.continuous_twKerVD_prod lam 1).comp
      ((continuous_snd (X := ℍ) (Y := ℍ)).prodMk continuous_fst)
    exact this
  unfold KDatum.liftDensity
  exact ((((continuous_hMu0 H).comp continuous_snd).mul (Complex.continuous_conj.comp k0)).add
    (((continuous_hMu1 H).comp continuous_snd).mul (Complex.continuous_conj.comp k1))).mul
    (Complex.continuous_ofReal.comp ((UpperHalfPlane.continuous_im.comp continuous_snd).rpow_const
      fun p ↦ .inl p.2.im_ne_zero))

/-- **The adjoint of the lift for a `KDatum`**, component `μ`:
`(Φ*_T f)_μ(τ) = ∫_{𝒟ᵒ} √v K_μ(τ, z) f(z) y^{2λ} dμ(z)`. -/
noncomputable def adjMu (lam : ℕ) (μ : ℤ) (f : ℍ → ℂ) (τ : ℍ) : ℂ :=
  ∫ z in ModularGroup.fdo, T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)

theorem integrableOn_adjMu {lam : ℕ} {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) (μ : ℤ) {τ : ℍ}
    (hτ : 1 / 2 ≤ τ.im) :
    IntegrableOn (fun z ↦ T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))
      ModularGroup.fdo volume := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cuspForm_le_exp hk f
  set v₀ := 1 / (2 * (T.t : ℝ))
  have hv₀ : 0 < v₀ := T.half_div_t_pos
  have hcont : Continuous fun z : ℍ ↦ T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
    (((T.continuous_twKerVD_prod lam μ).comp (continuous_const.prodMk continuous_id)).mul
      (continuous_cuspForm f)).mul
      (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _))
  refine Measure.integrableOn_of_bounded
    (M := Real.sqrt τ.im * ((lam.factorial : ℝ) * Real.exp (4 / (π * v₀)) *
      (12 + 488 / (π * v₀)) ^ 3 * C * ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))))
    volume_fdo_ne_top hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
    (Filter.Eventually.of_forall fun z hz ↦ ?_)
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hK := T.norm_twKerD_le_kerCv lam μ hv₀ (T.half_div_t_le_im hτ) hx hy
  have hb := kerCv_mul_norm_le f lam hv₀ hC0 hC hy
  have hy0 := z.im_pos
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold KDatum.twKerVD
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hs := Real.sqrt_nonneg τ.im
  calc Real.sqrt τ.im * ‖T.twKerD lam μ (↑τ) z‖ * ‖f z‖ * z.im ^ (2 * lam)
      ≤ Real.sqrt τ.im * kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
    _ = Real.sqrt τ.im * (kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
    _ ≤ _ := by gcongr

/-- **Adjointness of the lift for any `KDatum`**: Fubini on `𝒟ᵒ × 𝒟ᵒ`. -/
theorem lift_adjoint {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) :
    ∫ z in ModularGroup.fdo, T.shkLift H z * (conj (f z) * ((z.im ^ (2 * lam) : ℝ) : ℂ)) =
      ∫ τ in ModularGroup.fdo, (H.hMu0 τ * conj (T.adjMu lam 0 f τ) +
        H.hMu1 τ * conj (T.adjMu lam 1 f τ)) * ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  have hmeas := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  obtain ⟨C, hC0, hC⟩ := exists_norm_hMu_le_exp H (v₀ := 1 / 2) (by norm_num)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk f
  set v₀ := 1 / (2 * (T.t : ℝ))
  have hv₀ : 0 < v₀ := T.half_div_t_pos
  set F : ℍ → ℍ → ℂ := fun z τ ↦
    T.liftDensity H z τ * (conj (f z) * ((z.im ^ (2 * lam) : ℝ) : ℂ)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hw' : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
    exact (T.continuous_liftDensity_prod H).mul ((Complex.continuous_conj.comp
      ((continuous_cuspForm f).comp continuous_fst)).mul (hw'.comp continuous_fst))
  set B := 2 * C * ((lam + 1).factorial * (2 / π) ^ (lam + 1)) * ((lam.factorial : ℝ) *
    Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * Cf *
      ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6)))
  have hFb : ∀ z ∈ ModularGroup.fdo, ∀ τ ∈ ModularGroup.fdo, ‖F z τ‖ ≤ B := by
    intro z hz τ hτ
    obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
    have hτ2 := (mem_fdo_bounds hτ).2
    have h1 := T.norm_liftDensity_le_kerCv H hC0 hC hx hy hτ2
    have h2 := kerCv_mul_norm_le f lam hv₀ hCf0 hCf hy
    have hy0 := z.im_pos
    simp only [hF]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    set P := 2 * C * ((lam + 1).factorial * (2 / π) ^ (lam + 1))
    have hP : 0 ≤ P := by positivity
    calc ‖T.liftDensity H z τ‖ * (‖f z‖ * z.im ^ (2 * lam))
        ≤ (P * kerCv v₀ lam z.im) * (‖f z‖ * z.im ^ (2 * lam)) := by
          gcongr
          calc ‖T.liftDensity H z τ‖ ≤ _ := h1
            _ = P * kerCv v₀ lam z.im := by ring
      _ = P * (kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left h2 hP
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict ModularGroup.fdo).prod (volume.restrict ModularGroup.fdo)) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable B ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hmeas.prod hmeas)] with p hp
    exact hFb p.1 hp.1 p.2 hp.2
  have hL : ∀ z, T.shkLift H z * (conj (f z) * ((z.im ^ (2 * lam) : ℝ) : ℂ)) =
      ∫ τ in ModularGroup.fdo, F z τ :=
    fun z ↦ (integral_mul_const _ _).symm
  simp only [hL]
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun hmeas fun τ hτ ↦ ?_
  have hτ2 := (mem_fdo_bounds hτ).2
  set R : ℂ := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  set g : ℤ → ℍ → ℂ := fun μ z ↦ T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) with hg
  have e : ∀ z, F z τ = R * (H.hMu0 τ * conj (g 0 z)) + R * (H.hMu1 τ * conj (g 1 z)) := by
    intro z
    simp only [hF, hg, KDatum.liftDensity, map_mul, Complex.conj_ofReal, R]
    ring
  have i0 : Integrable (fun z ↦ R * (H.hMu0 τ * conj (g 0 z)))
      (volume.restrict ModularGroup.fdo) :=
    ((integrable_conj (T.integrableOn_adjMu hk f 0 hτ2)).const_mul _).const_mul _
  have i1 : Integrable (fun z ↦ R * (H.hMu1 τ * conj (g 1 z)))
      (volume.restrict ModularGroup.fdo) :=
    ((integrable_conj (T.integrableOn_adjMu hk f 1 hτ2)).const_mul _).const_mul _
  simp only [e]
  rw [integral_add i0 i1, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_conj, integral_conj]
  simp only [KDatum.adjMu, hg]
  ring

/-! ## Exponential decay of `T.adjMu` at `i∞` -/

/-- The `Q`-term of `T.twKerD_eq_tsum`. -/
noncomputable def kTerm (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) (Q : BQF) : ℂ :=
  (T.W μ Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c))

theorem norm_cexp_sgExp_le_decay {τ : ℂ} (hτ : 1 ≤ τ.im) (z : ℍ) (Q : BQF)
    (hS : 1 ≤ (Q.discrim : ℝ) + 2 * hypR Q z ^ 2) :
    ‖cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖ ≤
      Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
        ‖cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖ := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  rw [norm_cexp_sgExp_zero, norm_cexp_sgExp_zero, ← Real.exp_add, Real.exp_le_exp]
  simp only [div_natCast_im, Complex.I_im]
  have h := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hτ)) (sub_nonneg.2 hS)
  have hd : 0 ≤ π * (τ.im - 1) * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2 - 1) / (2 * (T.t : ℝ)) :=
    div_nonneg h (by positivity)
  have e : -(π * (τ.im - 1) / (2 * (T.t : ℝ))) +
      -(π * (1 / (T.t : ℝ)) * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2) / 2) -
      -(π * (τ.im / (T.t : ℝ)) * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2) / 2) =
      π * (τ.im - 1) * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2 - 1) / (2 * (T.t : ℝ)) := by
    field_simp; ring
  linarith

theorem norm_cexp_sgExp_le_one {τ : ℂ} (hτ : 1 ≤ τ.im) (z : ℍ) (Q : BQF) :
    ‖cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖ ≤
      ‖cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖ := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  rw [norm_cexp_sgExp_zero, norm_cexp_sgExp_zero, Real.exp_le_exp]
  simp only [div_natCast_im, Complex.I_im]
  have h := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hτ)) (majorant_nonneg Q z)
  have hd : 0 ≤ π * (τ.im - 1) * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2) / (2 * (T.t : ℝ)) :=
    div_nonneg h (by positivity)
  have e : -(π * (1 / (T.t : ℝ)) * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2) / 2) -
      -(π * (τ.im / (T.t : ℝ)) * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2) / 2) =
      π * (τ.im - 1) * ((Q.discrim : ℝ) + 2 * hypR Q z ^ 2) / (2 * (T.t : ℝ)) := by
    field_simp; ring
  linarith

/-- The Gaussian majorant of the `Q`-term at `τ = i` (`v₀ = 1 / (2t)`). -/
noncomputable def bQD (lam : ℕ) (y : ℝ) (Q : BQF) : ℝ :=
  lam.factorial * (Real.exp (4 / (π * (1 / (2 * (T.t : ℝ))))) *
    Real.exp (-(π * (1 / (2 * (T.t : ℝ))) / (4 * (14 + 5 * y ^ 2))) *
      ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)))

theorem bQD_nonneg (lam : ℕ) (y : ℝ) (Q : BQF) : 0 ≤ T.bQD lam y Q := by
  unfold bQD; positivity

theorem norm_qz_pow_mul_I_le (lam : ℕ) {z : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im)
    (Q : BQF) :
    ‖qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖ ≤
      T.bQD lam z.im Q := by
  set v₀ := 1 / (2 * (T.t : ℝ))
  have hv₀ : 0 < v₀ := T.half_div_t_pos
  have hI : v₀ ≤ ((I : ℂ) / T.t).im := T.half_div_t_le_im (by simp; norm_num)
  have hb := norm_qz_pow_mul_le (τ := (I : ℂ) / T.t) (w := 0) (S := 0) (v₀ := v₀)
    (y₀ := 1 / 2) (M := 14 + 5 * z.im ^ 2) hv₀ (by norm_num)
    ⟨hI, hy, majK_le hx hy, by simp⟩ lam Q
  rw [zero_add, one_pow] at hb
  have e1 : 1 / (π * v₀ * (1 / 2) ^ 2) = 4 / (π * v₀) := by field_simp; norm_num
  rw [e1] at hb
  exact hb

theorem summable_bQD (lam : ℕ) (y : ℝ) : Summable (T.bQD lam y) := by
  have hv₀ := T.half_div_t_pos
  have hδ : 0 < π * (1 / (2 * (T.t : ℝ))) / (4 * (14 + 5 * y ^ 2)) := by positivity
  exact ((summable_gauss3 hδ).mul_left _).mul_left _

theorem tsum_bQD_le (lam : ℕ) (y : ℝ) :
    ∑' Q, T.bQD lam y Q ≤ kerCv (1 / (2 * (T.t : ℝ))) lam y := by
  set v₀ := 1 / (2 * (T.t : ℝ))
  have hv₀ : 0 < v₀ := T.half_div_t_pos
  set M := 14 + 5 * y ^ 2
  have hM : 0 < M := by positivity
  have hδ : 0 < π * v₀ / (4 * M) := by positivity
  have hg := tsum_gauss3_le hδ
  have e2 : 2 / (π * v₀ / (4 * M)) = 8 * M / (π * v₀) := by field_simp; ring
  rw [e2] at hg
  unfold bQD kerCv
  rw [tsum_mul_left, tsum_mul_left]
  gcongr

theorem norm_kTerm_le (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ} (hx : |z.re| ≤ 1 / 2)
    (hy : 1 / 2 ≤ z.im) (Q : BQF) : ‖T.kTerm lam μ τ z Q‖ ≤ T.bQD lam z.im Q := by
  have h2 := T.norm_qz_pow_mul_I_le lam hx hy Q
  rw [norm_mul] at h2
  unfold kTerm
  rw [norm_mul, norm_mul]
  calc ‖(T.W μ Q.a Q.b Q.c : ℂ)‖ * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖)
      ≤ 1 * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖) := by
        gcongr
        · exact T.norm_W_le _ _ _ _
        · exact T.norm_cexp_sgExp_le_one hτ z Q
    _ ≤ T.bQD lam z.im Q := by rw [one_mul]; exact h2

theorem norm_kTerm_le_decay (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ}
    (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) {Q : BQF}
    (hS : 1 ≤ (Q.discrim : ℝ) + 2 * hypR Q z ^ 2) :
    ‖T.kTerm lam μ τ z Q‖ ≤ Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * T.bQD lam z.im Q := by
  have h2 := T.norm_qz_pow_mul_I_le lam hx hy Q
  rw [norm_mul] at h2
  have hE := Real.exp_pos (-(π * (τ.im - 1) / (2 * (T.t : ℝ))))
  unfold kTerm
  rw [norm_mul, norm_mul]
  calc ‖(T.W μ Q.a Q.b Q.c : ℂ)‖ * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖)
      ≤ 1 * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ * (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
        ‖cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖)) := by
        gcongr
        · exact T.norm_W_le _ _ _ _
        · exact T.norm_cexp_sgExp_le_decay hτ z Q hS
    _ = Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖) := by ring
    _ ≤ _ := by gcongr

theorem hasSum_kTerm (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ} (hx : |z.re| ≤ 1 / 2)
    (hy : 1 / 2 ≤ z.im) : HasSum (T.kTerm lam μ τ z) (T.twKerD lam μ τ z) := by
  have hs : Summable (T.kTerm lam μ τ z) :=
    Summable.of_norm_bounded (T.summable_bQD lam z.im) (T.norm_kTerm_le lam μ hτ hx hy)
  rw [T.twKerD_eq_tsum (by linarith) z lam μ]
  exact hs.hasSum

/-- The `a = b = 0` part of `T.twKerD`. -/
noncomputable def kerZero (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : ℂ :=
  ∑' c : ℤ, T.kTerm lam μ τ z (mk0 c)

theorem kerZero_congr (lam : ℕ) (μ : ℤ) (τ : ℂ) {z z' : ℍ} (h : z.im = z'.im) :
    T.kerZero lam μ τ z = T.kerZero lam μ τ z' := by
  unfold kerZero
  refine tsum_congr fun c ↦ ?_
  simp [kTerm, mk0, qz, sgExp, h]

theorem kTerm_zero (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) (τ : ℂ) (z : ℍ) :
    T.kTerm lam μ τ z 0 = 0 := by
  simp [kTerm, qz, zero_pow hlam]

theorem norm_twKerD_sub_kerZero_le (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ}
    (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (hy2 : 1 / 2 ≤ z.im ^ 2) :
    ‖T.twKerD lam μ τ z - T.kerZero lam μ τ z‖ ≤
      Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
        kerCv (1 / (2 * (T.t : ℝ))) lam z.im := by
  have hK := T.hasSum_kTerm lam μ hτ hx hy
  have hs : Summable (T.kTerm lam μ τ z) := hK.summable
  have h0 : HasSum (T.kTerm lam μ τ z ∘ mk0) (T.kerZero lam μ τ z) :=
    (hs.comp_injective mk0_injective).hasSum
  have hind : HasSum ((Set.range mk0).indicator (T.kTerm lam μ τ z)) (T.kerZero lam μ τ z) := by
    refine (mk0_injective.hasSum_iff fun Q hQ ↦
      Set.indicator_of_notMem hQ (T.kTerm lam μ τ z)).mp ?_
    convert h0 using 1
    funext c
    exact Set.indicator_of_mem (Set.mem_range_self c) _
  have hd := hK.sub hind
  have hb : HasSum (fun Q ↦ Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * T.bQD lam z.im Q)
      (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * ∑' Q, T.bQD lam z.im Q) :=
    (T.summable_bQD lam z.im).hasSum.mul_left _
  refine (hd.norm_le_of_bounded hb fun Q ↦ ?_).trans ?_
  · by_cases hQ : Q ∈ Set.range mk0
    · rw [Set.indicator_of_mem hQ, sub_self, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (T.bQD_nonneg _ _ _)
    · rw [Set.indicator_of_notMem hQ, sub_zero]
      have hab : Q.a ≠ 0 ∨ Q.b ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hQ (mem_range_mk0 hc.1 hc.2)
      exact T.norm_kTerm_le_decay lam μ hτ hx hy (one_le_majorant hy2 (Or.inl hab))
  · exact mul_le_mul_of_nonneg_left (T.tsum_bQD_le lam z.im) (Real.exp_pos _).le

theorem norm_twKerD_le_decay (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im)
    {z : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (hy2 : 1 / 2 ≤ z.im ^ 2)
    (hy1 : z.im ≤ 1) :
    ‖T.twKerD lam μ τ z‖ ≤
      Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
        kerCv (1 / (2 * (T.t : ℝ))) lam z.im := by
  have hK := T.hasSum_kTerm lam μ hτ hx hy
  have hb : HasSum (fun Q ↦ Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * T.bQD lam z.im Q)
      (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * ∑' Q, T.bQD lam z.im Q) :=
    (T.summable_bQD lam z.im).hasSum.mul_left _
  refine (hK.norm_le_of_bounded hb fun Q ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (T.tsum_bQD_le lam z.im) (Real.exp_pos _).le)
  by_cases hQ : Q = 0
  · rw [hQ, T.kTerm_zero lam hlam, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (T.bQD_nonneg _ _ _)
  · have h : (Q.a ≠ 0 ∨ Q.b ≠ 0) ∨ (Q.c ≠ 0 ∧ z.im ≤ 1) := by
      by_contra hc
      push Not at hc
      have hc0 : Q.c = 0 := by
        by_contra h'
        exact absurd hy1 (not_le.2 (hc.2 h'))
      exact hQ (by ext <;> simp [hc.1.1, hc.1.2, hc0])
    exact T.norm_kTerm_le_decay lam μ hτ hx hy (one_le_majorant hy2 h)

theorem continuous_twKerVD_pt (lam : ℕ) (μ : ℤ) (τ : ℍ) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ ↦ T.twKerVD lam μ τ (pt x hy) := by
  have h := (T.continuous_twKerVD_prod lam μ).comp
    (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ ↦ τ) (continuous_pt hy))
  exact h

theorem planeIntegrand_adj (lam : ℕ) (μ : ℤ) {k : ℤ} (f : CuspForm 𝒮ℒ k) (τ : ℍ) (x : ℝ)
    {y : ℝ} (hy : 0 < y) (s : ℂ) :
    planeIntegrand (fun z ↦ T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) (x, y) =
      (((y ^ 2)⁻¹ * y ^ (2 * lam) : ℝ) : ℂ) *
        ((T.twKerVD lam μ τ (pt x hy) - s) * f (pt x hy) + s * f (pt x hy)) := by
  rw [planeIntegrand_pt _ x hy]
  simp only [im_pt]
  push_cast
  ring

theorem norm_adj_sub_le (lam : ℕ) (μ : ℤ) {k : ℤ} (f : CuspForm 𝒮ℒ k) {τ : ℍ}
    (hτ : 1 ≤ τ.im) {C : ℝ}
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-(2 * π * z.im))) {y : ℝ} (hy : 1 < y)
    {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ‖(T.twKerVD lam μ τ (pt x (one_pos.trans hy)) -
        (Real.sqrt τ.im : ℂ) * T.kerZero lam μ τ (pt 0 (one_pos.trans hy))) *
        f (pt x (one_pos.trans hy))‖ ≤
      Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
        kerCv (1 / (2 * (T.t : ℝ))) lam y) * (C * Real.exp (-(2 * π * y))) := by
  have hy0 : 0 < y := one_pos.trans hy
  obtain ⟨hx0, hx1⟩ := hx
  have hxr : |(pt x hy0).re| ≤ 1 / 2 := by rw [re_pt]; exact abs_le.mpr ⟨hx0.le, hx1.le⟩
  have hyp : 1 / 2 ≤ (pt x hy0).im := by rw [im_pt]; linarith
  have hy2 : 1 / 2 ≤ (pt x hy0).im ^ 2 := by rw [im_pt]; nlinarith
  have hz : T.kerZero lam μ τ (pt 0 hy0) = T.kerZero lam μ τ (pt x hy0) :=
    T.kerZero_congr lam μ τ (by rw [im_pt, im_pt])
  have hD := T.norm_twKerD_sub_kerZero_le lam μ (τ := τ) hτ hxr hyp hy2
  have hf := hC (pt x hy0) hyp
  rw [im_pt] at hD hf
  have e : T.twKerVD lam μ τ (pt x hy0) - (Real.sqrt τ.im : ℂ) * T.kerZero lam μ τ (pt 0 hy0) =
      (Real.sqrt τ.im : ℂ) * (T.twKerD lam μ τ (pt x hy0) - T.kerZero lam μ τ (pt x hy0)) := by
    rw [hz, KDatum.twKerVD, UpperHalfPlane.coe_im]
    ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h0 : 0 ≤ Real.sqrt τ.im := Real.sqrt_nonneg _
  have h1 : 0 ≤ ‖T.twKerD lam μ τ (pt x hy0) - T.kerZero lam μ τ (pt x hy0)‖ := norm_nonneg _
  calc Real.sqrt τ.im * ‖T.twKerD lam μ τ (pt x hy0) - T.kerZero lam μ τ (pt x hy0)‖ *
        ‖f (pt x hy0)‖
      ≤ Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
          kerCv (1 / (2 * (T.t : ℝ))) lam y) * (C * Real.exp (-(2 * π * y))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hD h0) hf (norm_nonneg _)
        exact mul_nonneg h0 (h1.trans hD)

theorem norm_integral_Ioo_le (lam : ℕ) (μ : ℤ) {k : ℤ} (f : CuspForm 𝒮ℒ k) {τ : ℍ}
    (hτ : 1 ≤ τ.im) {C : ℝ}
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-(2 * π * z.im))) {y : ℝ} (hy : 1 < y) :
    ‖∫ x in Ioo (-(1 / 2) : ℝ) (1 / 2), planeIntegrand
        (fun z ↦ T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) (x, y)‖ ≤
      (y ^ 2)⁻¹ * y ^ (2 * lam) * (Real.sqrt τ.im *
        (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
          kerCv (1 / (2 * (T.t : ℝ))) lam y) * (C * Real.exp (-(2 * π * y)))) := by
  have hy0 : 0 < y := one_pos.trans hy
  have hFc : Continuous fun x : ℝ ↦ f (pt x hy0) := (continuous_cuspForm f).comp (continuous_pt hy0)
  have hiK : IntegrableOn (fun x : ℝ ↦ (T.twKerVD lam μ τ (pt x hy0) -
      (Real.sqrt τ.im : ℂ) * T.kerZero lam μ τ (pt 0 hy0)) * f (pt x hy0))
      (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    (((T.continuous_twKerVD_pt lam μ τ hy0).sub continuous_const).mul hFc).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hiF : IntegrableOn (fun x : ℝ ↦ (Real.sqrt τ.im : ℂ) * T.kerZero lam μ τ (pt 0 hy0) *
      f (pt x hy0)) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    (continuous_const.mul hFc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x _ ↦ T.planeIntegrand_adj lam μ f τ x hy0
    ((Real.sqrt τ.im : ℂ) * T.kerZero lam μ τ (pt 0 hy0))), integral_const_mul,
    integral_add hiK hiF, integral_const_mul, integral_Ioo_cuspForm_eq_zero f hy0, mul_zero,
    add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Ioo (-(1 / 2) : ℝ) (1 / 2)) measure_Ioo_lt_top
    (fun x hx ↦ T.norm_adj_sub_le lam μ f hτ hC hy hx)
  rwa [Real.volume_real_Ioo_of_le (by norm_num), show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num,
    mul_one] at h

theorem adj_upper_le (lam : ℕ) {v₀ : ℝ} (hv₀ : 0 < v₀) {C : ℝ} (hC0 : 0 ≤ C) {y : ℝ}
    (hy : 1 < y) (E : ℝ) (hE : 0 ≤ E) :
    (y ^ 2)⁻¹ * y ^ (2 * lam) * (E * kerCv v₀ lam y * (C * Real.exp (-(2 * π * y)))) ≤
      E * (lam.factorial * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * C *
        (y ^ (((2 * lam + 4 : ℕ) : ℝ)) * Real.exp (-(2 * π) * y ^ (1 : ℝ)))) := by
  have hy0 : 0 < y := one_pos.trans hy
  have hK := kerCv_le lam hv₀ (y := y) (by linarith)
  rw [Real.rpow_natCast, Real.rpow_one]
  have e : (y ^ 2)⁻¹ * y ^ (2 * lam) * y ^ 6 = y ^ (2 * lam + 4) := by field_simp; ring
  have hexp : Real.exp (-(2 * π * y)) = Real.exp (-(2 * π) * y) := by ring_nf
  rw [← hexp]
  calc (y ^ 2)⁻¹ * y ^ (2 * lam) * (E * kerCv v₀ lam y * (C * Real.exp (-(2 * π * y))))
      ≤ (y ^ 2)⁻¹ * y ^ (2 * lam) * (E * (lam.factorial * Real.exp (4 / (π * v₀)) *
          (12 + 488 / (π * v₀)) ^ 3 * y ^ 6) * (C * Real.exp (-(2 * π * y)))) := by gcongr
    _ = E * (lam.factorial * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * C *
        (((y ^ 2)⁻¹ * y ^ (2 * lam) * y ^ 6) * Real.exp (-(2 * π * y)))) := by ring
    _ = _ := by rw [e]

/-- **Exponential decay of `T.adjMu` at `i∞`**: for `λ ≥ 1` and `f ∈ S_k(SL₂(ℤ))`, `k ≥ 0`,
`|(Φ*_T f)_μ(τ)| ≤ D √v e^{−π(v − 1)/(2 T.t)}` on `v ≥ 1`. -/
theorem exists_norm_adjMu_le_exp (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) :
    ∃ D, 0 ≤ D ∧ ∀ τ : ℍ, 1 ≤ τ.im →
      ‖T.adjMu lam μ f τ‖ ≤
        D * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ))))) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cuspForm_le_exp hk f
  set v₀ := 1 / (2 * (T.t : ℝ))
  have hv₀ : 0 < v₀ := T.half_div_t_pos
  set Kf := lam.factorial * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * C *
    ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6)) with hKf
  set V := volume.real ModularGroup.fdo with hV
  set K₁ := lam.factorial * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * C with hK₁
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
  have hint := T.integrableOn_adjMu (lam := lam) hk f μ hτ'
  set E := Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) with hE
  have hE0 : 0 ≤ E := by positivity
  have hLo : MeasurableSet {z : ℍ | z.im ≤ 1} :=
    measurableSet_le UpperHalfPlane.continuous_im.measurable measurable_const
  unfold KDatum.adjMu
  rw [← integral_inter_add_sdiff hLo hint]
  have h1 : ‖∫ z in ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1},
      T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ E * Kf * V := by
    have hvol : volume (ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1}) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr volume_fdo_ne_top)
    have hb : ∀ z ∈ ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1},
        ‖T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ E * Kf := by
      rintro z ⟨hz, hz1⟩
      obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
      have h3 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
      have hy2 : 1 / 2 ≤ z.im ^ 2 := by linarith
      have hK := T.norm_twKerD_le_decay lam hlam μ (τ := τ) hτ hx hy hy2 hz1
      rw [UpperHalfPlane.coe_im] at hK
      have hb := kerCv_mul_norm_le f lam hv₀ hC0 hC hy
      have hy0 := z.im_pos
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        KDatum.twKerVD, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        UpperHalfPlane.coe_im]
      calc Real.sqrt τ.im * ‖T.twKerD lam μ τ z‖ * ‖f z‖ * z.im ^ (2 * lam)
          ≤ Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
              kerCv v₀ lam z.im) * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
        _ = E * (kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by rw [hE]; ring
        _ ≤ E * Kf := by gcongr
    refine (norm_setIntegral_le_of_norm_le_const hvol hb).trans ?_
    have hm : volume.real (ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1}) ≤ V :=
      measureReal_mono inter_subset_left volume_fdo_ne_top
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have h2 : ‖∫ z in ModularGroup.fdo \ {z : ℍ | z.im ≤ 1},
      T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ E * J := by
    have hint' := hint.mono_set (sdiff_subset (t := {z : ℍ | z.im ≤ 1}))
    rw [fdo_diff_eq] at hint' ⊢
    rw [integral_upper_iterated _ hint']
    have hg : IntegrableOn (fun y : ℝ ↦ E * (K₁ * (y ^ (((2 * lam + 4 : ℕ) : ℝ)) *
        Real.exp (-(2 * π) * y ^ (1 : ℝ))))) (Ioi 1) :=
      ((integrableOn_pow_exp lam).const_mul K₁).const_mul E
    refine (norm_integral_le_of_norm_le hg ?_).trans (le_of_eq ?_)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦ ?_)
      refine (T.norm_integral_Ioo_le lam μ f hτ hC hy).trans ?_
      have h := adj_upper_le lam hv₀ hC0 hy E hE0
      rw [hE] at h ⊢
      calc (y ^ 2)⁻¹ * y ^ (2 * lam) * (Real.sqrt τ.im *
            (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * kerCv v₀ lam y) *
              (C * Real.exp (-(2 * π * y))))
          = (y ^ 2)⁻¹ * y ^ (2 * lam) * (Real.sqrt τ.im *
              Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * kerCv v₀ lam y *
                (C * Real.exp (-(2 * π * y)))) := by ring
        _ ≤ _ := h
        _ = _ := by rw [hK₁]
    · rw [integral_const_mul]
  calc ‖(∫ z in ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1},
        T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) +
      ∫ z in ModularGroup.fdo \ {z : ℍ | z.im ≤ 1},
        T.twKerVD lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖
      ≤ E * Kf * V + E * J := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (Kf * V + J) * E := by ring

/-! ## `Φ*_T(ΔE₆)` as a `PlusPair` at weight `19/2` (`λ = 9`) -/

/-- `∫_{𝒟ᵒ} √v K_μ(τ, z) ΔE₆(z) y^{18} dμ(z)` on `ℂ`; on `ℍ` it is `(Φ*_T ΔE₆)_μ`. -/
noncomputable def adjC (μ : ℤ) (τ : ℂ) : ℂ :=
  ∫ z in ModularGroup.fdo, T.twKerVD 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ)

theorem adjC_coe (μ : ℤ) (τ : ℍ) : T.adjC μ τ = T.adjMu 9 μ deltaE6 τ := rfl

theorem exists_adjC_integrand_bound {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ B, 0 ≤ B ∧ ∀ (μ : ℤ) (τ : ℂ), v₀ ≤ (τ / T.t).im → ∀ z ∈ ModularGroup.fdo,
      ‖T.twKerD 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ)‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cuspForm_le_exp (by norm_num) deltaE6
  refine ⟨(Nat.factorial 9 : ℝ) * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * C *
    ((Nat.factorial (2 * 9 + 6) : ℝ) / (2 * π) ^ (2 * 9 + 6)), by positivity,
    fun μ τ hτ z hz ↦ ?_⟩
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hK := T.norm_twKerD_le_kerCv 9 μ hv₀ hτ hx hy
  have hb := kerCv_mul_norm_le deltaE6 9 hv₀ hC0 hC hy
  have hy0 := z.im_pos
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖T.twKerD 9 μ τ z‖ * ‖deltaE6 z‖ * z.im ^ (2 * 9)
      ≤ kerCv v₀ 9 z.im * ‖deltaE6 z‖ * z.im ^ (2 * 9) := by gcongr
    _ ≤ _ := hb

theorem twKerVD_eq_sqrt_mul (μ : ℤ) (τ : ℂ) (z : ℍ) :
    T.twKerVD 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ) =
      (Real.sqrt τ.im : ℂ) * (T.twKerD 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ)) := by
  unfold KDatum.twKerVD; ring

theorem continuous_twKerVD_left (μ : ℤ) (z : ℍ) : Continuous fun τ : ℍ ↦ T.twKerVD 9 μ τ z := by
  have h := (T.continuous_twKerVD_prod 9 μ).comp
    ((continuous_id (X := ℍ)).prodMk (continuous_const (X := ℍ) (y := z)))
  exact h

theorem integrableOn_adjC (μ : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    IntegrableOn (fun z ↦ T.twKerVD 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ))
      ModularGroup.fdo volume := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  obtain ⟨B, hB0, hB⟩ := T.exists_adjC_integrand_bound (v₀ := τ.im / T.t) (by positivity)
  have hcont : Continuous fun z : ℍ ↦
      T.twKerVD 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ) :=
    (((T.continuous_twKerVD_prod 9 μ).comp
      ((continuous_const (y := (⟨τ, hτ⟩ : ℍ))).prodMk continuous_id)).mul
      (continuous_cuspForm deltaE6)).mul
      (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _))
  refine Measure.integrableOn_of_bounded (M := Real.sqrt τ.im * B) volume_fdo_ne_top
    hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
    (Eventually.of_forall fun z hz ↦ ?_)
  have h := hB μ τ (by rw [div_natCast_im]) z hz
  rw [T.twKerVD_eq_sqrt_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

theorem adjC_T (μ : ℤ) (τ : ℂ) : T.adjC μ (τ + 1) = cexp (-(π * I * μ / 2)) * T.adjC μ τ := by
  unfold adjC
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [T.twKerVD_T]
  ring

theorem adjC_S (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    T.adjC μ (-1 / τ) = Complex.sqrt τ ^ (19 : ℤ) * ((1 + I) / 2) *
      (T.adjC 0 τ + (1 - 2 * (μ : ℂ)) * T.adjC 1 τ) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hs0 : Complex.sqrt τ ≠ 0 := fun h ↦ hτ0 (by rw [← csqrt_sq' hτ0, h]; ring)
  have hpow : Complex.sqrt τ ^ (19 : ℤ) = τ ^ 9 * Complex.sqrt τ := by
    rw [show (19 : ℤ) = ((18 : ℕ) : ℤ) + 1 by norm_num, zpow_add₀ hs0, zpow_natCast, zpow_one,
      show 18 = 2 * 9 by norm_num, pow_mul, csqrt_sq' hτ0]
  have i0 := T.integrableOn_adjC 0 hτ
  have i1 := T.integrableOn_adjC 1 hτ
  have e : ∀ z : ℍ, T.twKerVD 9 μ (-1 / τ) z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ) =
      Complex.sqrt τ ^ (19 : ℤ) * ((1 + I) / 2) *
        (T.twKerVD 9 0 τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ) +
          (1 - 2 * (μ : ℂ)) * (T.twKerVD 9 1 τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ))) := by
    intro z
    rw [T.twKerVD_S hτ z 9 μ hμ, hpow]
    ring
  unfold adjC
  simp only [e]
  rw [integral_const_mul, integral_add i0 (i1.const_mul _), integral_const_mul]

theorem plusLaws_adjC : PlusLaws (T.adjC 0) (T.adjC 1) where
  S0 τ hτ := by rw [T.adjC_S 0 (.inl rfl) hτ]; push_cast; ring
  S1 τ hτ := by rw [T.adjC_S 1 (.inr rfl) hτ]; push_cast; ring
  T0 τ := by rw [T.adjC_T]; simp
  T1 τ := by
    rw [T.adjC_T, show -(π * I * ((1 : ℤ) : ℂ) / 2) = -π / 2 * I by push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I]

theorem continuous_adjC (μ : ℤ) : Continuous fun τ : ℍ ↦ T.adjC μ τ := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  have hv := τ₀.im_pos
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  obtain ⟨B, hB0, hB⟩ := T.exists_adjC_integrand_bound (v₀ := τ₀.im / (2 * T.t)) (by positivity)
  have hU : {τ : ℍ | τ₀.im / 2 < τ.im ∧ τ.im < 2 * τ₀.im} ∈ 𝓝 τ₀ :=
    ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
      (isOpen_lt UpperHalfPlane.continuous_im continuous_const)).mem_nhds
      ⟨show τ₀.im / 2 < τ₀.im by linarith, show τ₀.im < 2 * τ₀.im by linarith⟩
  have hmeas : MeasurableSet ModularGroup.fdo := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  show ContinuousAt (fun τ : ℍ ↦ ∫ z in ModularGroup.fdo,
    T.twKerVD 9 μ τ z * deltaE6 z * ((z.im ^ (2 * 9) : ℝ) : ℂ)) τ₀
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.sqrt (2 * τ₀.im) * B) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun τ ↦ (T.integrableOn_adjC μ τ.im_pos).aestronglyMeasurable
  · filter_upwards [hU] with τ hτ
    refine (ae_restrict_iff' hmeas).mpr (Eventually.of_forall fun z hz ↦ ?_)
    have hτ' : τ₀.im / (2 * (T.t : ℝ)) ≤ ((τ : ℂ) / T.t).im := by
      rw [div_natCast_im, UpperHalfPlane.coe_im, div_le_div_iff₀ (by positivity) ht]
      nlinarith [hτ.1]
    have h := hB μ τ hτ' z hz
    rw [T.twKerVD_eq_sqrt_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (by rw [UpperHalfPlane.coe_im]; linarith [hτ.2])) h
      (norm_nonneg _) (Real.sqrt_nonneg _)
  · exact Eventually.of_forall fun z ↦
      (((T.continuous_twKerVD_left μ z).mul continuous_const).mul continuous_const).continuousAt

theorem continuous_nY_adjC : Continuous (nY (T.adjC 0) (T.adjC 1)) := by
  unfold nY
  exact (((T.continuous_adjC 0).norm.pow 2).add ((T.continuous_adjC 1).norm.pow 2)).mul
    (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ .inl τ.im_ne_zero)

theorem isBigO_nY_adjC :
    nY (T.adjC 0) (T.adjC 1) =O[UpperHalfPlane.atImInfty] fun τ ↦ τ.im ^ (0 : ℝ) := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  obtain ⟨D0, hD0, h0⟩ := T.exists_norm_adjMu_le_exp 9 (by norm_num) 0 (by norm_num) deltaE6
  obtain ⟨D1, hD1, h1⟩ := T.exists_norm_adjMu_le_exp 9 (by norm_num) 1 (by norm_num) deltaE6
  refine Asymptotics.IsBigO.of_bound
    ((D0 ^ 2 + D1 ^ 2) * Real.exp (π / T.t) * ((Nat.factorial 11 : ℝ) / (π / T.t) ^ 11)) ?_
  have hev : ∀ᶠ τ : ℍ in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨1, fun z hz ↦ hz⟩
  filter_upwards [hev] with τ hτ
  have hv0 : 0 < τ.im := τ.im_pos
  have a0 : ‖T.adjC 0 τ‖ ≤ D0 * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * T.t)))) :=
    h0 τ hτ
  have a1 : ‖T.adjC 1 τ‖ ≤ D1 * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * T.t)))) :=
    h1 τ hτ
  have hsq : (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * T.t)))) ^ 2 =
      τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im))) := by
    rw [mul_pow, Real.sq_sqrt hv0.le, sq, ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hE : 0 ≤ τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im))) := by positivity
  have b0 : ‖T.adjC 0 τ‖ ^ 2 ≤ D0 ^ 2 * (τ.im * (Real.exp (π / T.t) *
      Real.exp (-(π / T.t * τ.im)))) := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) a0 2
  have b1 : ‖T.adjC 1 τ‖ ^ 2 ≤ D1 ^ 2 * (τ.im * (Real.exp (π / T.t) *
      Real.exp (-(π / T.t * τ.im)))) := by
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) a1 2
  have hr : τ.im ^ ((19 : ℝ) / 2) ≤ τ.im ^ 10 := by
    have := Real.rpow_le_rpow_of_exponent_le hτ (show (19 : ℝ) / 2 ≤ ((10 : ℕ) : ℝ) by norm_num)
    rwa [Real.rpow_natCast] at this
  have hs0 : 0 ≤ τ.im ^ ((19 : ℝ) / 2) := Real.rpow_nonneg hv0.le _
  have hp := pow_mul_exp_neg_le 11 (ε := π / T.t) (x := τ.im) (by positivity) hv0.le
  rw [Real.rpow_zero, norm_one, mul_one, Real.norm_of_nonneg (nY_nonneg _ _ τ)]
  unfold nY
  calc (‖T.adjC 0 τ‖ ^ 2 + ‖T.adjC 1 τ‖ ^ 2) * τ.im ^ ((19 : ℝ) / 2)
      ≤ (D0 ^ 2 * (τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im)))) +
          D1 ^ 2 * (τ.im * (Real.exp (π / T.t) * Real.exp (-(π / T.t * τ.im))))) * τ.im ^ 10 :=
        mul_le_mul (add_le_add b0 b1) hr hs0
          (add_nonneg (mul_nonneg (sq_nonneg _) hE) (mul_nonneg (sq_nonneg _) hE))
    _ = (D0 ^ 2 + D1 ^ 2) * Real.exp (π / T.t) * (τ.im ^ 11 * Real.exp (-(π / T.t * τ.im))) := by
        ring
    _ ≤ (D0 ^ 2 + D1 ^ 2) * Real.exp (π / T.t) * ((Nat.factorial 11 : ℝ) / (π / T.t) ^ 11) :=
        mul_le_mul_of_nonneg_left hp (by positivity)

/-- **`Φ*_T(ΔE₆)` as a `PlusPair`**, for any `KDatum T`. -/
noncomputable def adjPair : PlusPair where
  Y0 := T.adjC 0
  Y1 := T.adjC 1
  laws := T.plusLaws_adjC
  cont0 := T.continuous_adjC 0
  bdd := T.plusLaws_adjC.exists_bound T.continuous_nY_adjC T.isBigO_nY_adjC

end TauTrack.ShimuraKohnen.KDatum
