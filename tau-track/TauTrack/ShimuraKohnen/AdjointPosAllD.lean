module

public import TauTrack.ShimuraKohnen.TwistPosAllD
public import TauTrack.ShimuraKohnen.AdjointD
public import TauTrack.ShimuraKohnen.AdjointAllD
public import TauTrack.ShimuraKohnen.TwistCentral
import all TauCeti.NumberTheory.BinaryQuadraticForm.Split.Classes

/-!
# Generic positive adjoint, cusp decay, and `D`-th Fourier coefficient for all fundamental `D > 0`

Positive-discriminant twin of `AdjointD.lean` and `AdjointAllD.lean`, working uniformly for
**every** positive fundamental discriminant `D > 0` — **including `D = 1`** — and every weight
`2λ` (`λ = n + 1`, in particular even `λ = 2j`, `j ≥ 1`) and every level-one cusp form `f`.

## Main exports

### Generic `KDatumPos` adjoint, `S`/`T` laws, cusp decay, and adjointness
* `KDatumPos.liftDensityPos`, `KDatumPos.shkLiftPos`, `KDatumPos.adjMuPos`:
  `(Φ*_T f)_μ(τ) = ∫_{𝒟ᵒ} √v K_μ(τ, z) f(z) y^{2λ} dμ(z)` on `ℂ` (coercing `τ : ℍ`).
* `KDatumPos.integrableOn_adjMuPos`, `KDatumPos.continuous_adjMuPos`, `KDatumPos.adjMuPos_T`
  (`I^μ`), `KDatumPos.adjMuPos_S` (`τ^λ √τ (1 − i)/2`), `KDatumPos.adjMuPos_S_pow`,
  `KDatumPos.adjMuPos_odd_eq_zero`.
* `KDatumPos.shkLiftPos_T`, `KDatumPos.shkLiftPos_S`, `KDatumPos.shkLiftPos_smul`,
  `KDatumPos.integrableOn_liftDensityPos`.
* `KDatumPos.lift_adjoint_pos`, `KDatumPos.lift_adjoint_pos_conj_left`: Fubini adjointness on
  `𝒟ᵒ × 𝒟ᵒ` for any continuous pair `(h₀, h₁)` with exponential cusp decay.
* `KDatumPos.exists_norm_adjMuPos_le_exp` (`O(√v e^{−π(v−1)/(2t)})` on `v ≥ 1`) and
  `KDatumPos.exists_adjMuPos_decay` (`∃ C > 0, ∃ c > 0, ∀ τ, ½ ≤ Im τ → ‖adjMuPos‖ ≤ C e^{−c v}`),
  using `kerZeroPos` against `∫_{−½}^{½} f(x + iy) dx = 0` (no `zero_sum` needed, valid at `D = 1`).

### `D`-th Fourier coefficient for all fundamental `D > 0` (including `D = 1`)
* `orbitPosAllDEquiv`: `PSL₂(ℤ) × Fin D.natAbs ≃ {Q : Δ(Q) = D²}` (valid for every `D ≥ 1`,
  including `D = 1`).
* `chiD_neg_one_of_pos`, `twistOne_chiD_fricke_pos`, `rayFD_eq_pos`: ray integral for `f ⊗ χ_D`.
* `twistOne_chiD_one_apply` and **`L_twistOne_chiD_one`**: at `D = 1`, `twistOne (chiD hD1) f = f`
  pointwise on `ℍ`, hence `ModularForm.L hk (twistOne (chiD hD1) f) s = ModularForm.L hk f s`.
* `sum_chiD_cuspForm_pos` and `sum_zmod_chiD_cuspForm_pos`: Birch twist identity for `D > 0`
  (`∑_{c mod D} χ_D(c) f(w − c/D) = +√D · (f ⊗ χ_D)(w)`).
* `bAdjPos`, `bAdjPos_one`, `bAdjPos_three_one`, `adjFourierPosAllD_cuspForm_nat`,
  `adjFourierPosAllD_cuspForm_gen`, `adjFourierPosAllD_cuspForm_Ico`,
  **`adjFourierPosAllD_cuspForm`**, and `adjFourierPosAllD_cuspForm_one`.
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

/-! ## Part 1: Generic `KDatumPos` adjoint, `S`/`T` laws, adjointness, and cusp decay -/

namespace TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos

open TauTrack.ShimuraKohnen
open TauTrack.Siegel (csqrt_sq')
open TauTrack.Siegel.PlusSpace
open TauTrack.RankinSelberg (pt im_pt)
open TauTrack.Haberland (planeIntegrand)

variable (T : KDatumPos)

/-! ### Uniform kernel bounds and joint continuity -/

private theorem norm_twKerDPos_le_kerCv (lam : ℕ) (μ : ℤ) {v₀ : ℝ} (hv₀ : 0 < v₀) {τ : ℂ} {z : ℍ}
    (hτ : v₀ ≤ (τ / T.t).im) (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) :
    ‖T.twKerDPos lam μ τ z‖ ≤ kerCv v₀ lam z.im := by
  set M := 14 + 5 * z.im ^ 2 with hMdef
  have hM : 0 < M := by positivity
  have h := T.norm_twKerDPos_le (v₀ := v₀) (y₀ := 1 / 2) (M := M) (τ := τ) (z := z) hv₀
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

private theorem continuous_kerTermPos (lam : ℕ) (μ : ℤ) (Q : BQF) :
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

theorem continuous_twKerDPos_prod (lam : ℕ) (μ : ℤ) :
    Continuous fun p : ℍ × ℍ ↦ T.twKerDPos lam μ p.1 p.2 := by
  have heq : (fun p : ℍ × ℍ ↦ T.twKerDPos lam μ p.1 p.2) = fun p : ℍ × ℍ ↦
      ∑' Q : BQF, (T.W μ Q.a Q.b Q.c : ℂ) * (qz p.2.re p.2.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp ((p.1 : ℂ) / T.t).re ((p.1 : ℂ) / T.t).im p.2.re p.2.im 0 Q.a Q.b Q.c)) :=
    funext fun p ↦ T.twKerDPos_eq_tsum p.1.im_pos p.2 lam μ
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
    (fun Q ↦ (T.continuous_kerTermPos lam μ Q).continuousOn)
    (((summable_gauss3 hδ).mul_left _).mul_left _) ?_).continuousAt (hU.mem_nhds hp₀)
  intro Q p hp
  rw [norm_mul]
  have hb := norm_qz_pow_mul_le (τ := (p.1 : ℂ) / T.t) (z := p.2) (w := 0) (S := 0) hv₀ hy₀
    ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2, by simp⟩ lam Q
  exact (mul_le_mul (T.norm_W_le _ _ _ _) hb (norm_nonneg _) zero_le_one).trans
    (le_of_eq (one_mul _))

theorem continuous_twKerVDPos_prod (lam : ℕ) (μ : ℤ) :
    Continuous fun p : ℍ × ℍ ↦ T.twKerVDPos lam μ p.1 p.2 :=
  (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (Complex.continuous_im.comp (UpperHalfPlane.continuous_coe.comp continuous_fst)))).mul
    (T.continuous_twKerDPos_prod lam μ)

private theorem half_div_t_pos : (0 : ℝ) < 1 / (2 * (T.t : ℝ)) := by
  have : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  positivity

private theorem half_div_t_le_im {τ : ℂ} (hτ : 1 / 2 ≤ τ.im) :
    1 / (2 * (T.t : ℝ)) ≤ (τ / T.t).im := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  rw [div_natCast_im, le_div_iff₀ ht, show 1 / (2 * (T.t : ℝ)) * T.t = 1 / 2 by field_simp]
  exact hτ

/-! ### The positive theta lift, adjoint `adjMuPos`, and `S`/`T` laws -/

/-- **The positive lift density** `(h₀ \overline{√v K₀} + h₁ \overline{√v K₁}) v^{λ + ½}` for any
pair of functions `(h₀, h₁)` on `ℂ`. -/
noncomputable def liftDensityPos (h0 h1 : ℂ → ℂ) (lam : ℕ) (z τ : ℍ) : ℂ :=
  (h0 τ * conj (T.twKerVDPos lam 0 τ z) + h1 τ * conj (T.twKerVDPos lam 1 τ z)) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

/-- **The positive theta lift** `Φ_T(h₀, h₁)(z) = ∫_{𝒟ᵒ} liftDensityPos h₀ h₁ λ z τ dμ(τ)`. -/
noncomputable def shkLiftPos (h0 h1 : ℂ → ℂ) (lam : ℕ) (z : ℍ) : ℂ :=
  ∫ τ in ModularGroup.fdo, T.liftDensityPos h0 h1 lam z τ

/-- **The adjoint of the positive lift for any `KDatumPos`**, component `μ`:
`(Φ*_T f)_μ(τ) = ∫_{𝒟ᵒ} √v K_μ^{(λ)}(τ, z) f(z) y^{2λ} dμ(z)`.
Takes `τ : ℂ` (so `τ : ℍ` coerces automatically, and `τ + 1`, `−1/τ` apply directly). -/
noncomputable def adjMuPos (lam : ℕ) (μ : ℤ) (f : ℍ → ℂ) (τ : ℂ) : ℂ :=
  ∫ z in ModularGroup.fdo, T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)

private theorem exists_adjMuPos_integrand_bound (lam : ℕ) {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ B, 0 ≤ B ∧ ∀ (μ : ℤ) (τ : ℂ), v₀ ≤ (τ / T.t).im → ∀ z ∈ ModularGroup.fdo,
      ‖T.twKerDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cuspForm_le_exp hk f
  refine ⟨(lam.factorial : ℝ) * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * C *
    ((Nat.factorial (2 * lam + 6) : ℝ) / (2 * π) ^ (2 * lam + 6)), by positivity,
    fun μ τ hτ z hz ↦ ?_⟩
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hK := T.norm_twKerDPos_le_kerCv lam μ hv₀ hτ hx hy
  have hb := kerCv_mul_norm_le f lam hv₀ hC0 hC hy
  have hy0 := z.im_pos
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖T.twKerDPos lam μ τ z‖ * ‖f z‖ * z.im ^ (2 * lam)
      ≤ kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
    _ ≤ _ := hb

theorem integrableOn_adjMuPos {lam : ℕ} {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) (μ : ℤ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    IntegrableOn (fun z ↦ T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))
      ModularGroup.fdo volume := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  obtain ⟨B, _, hB⟩ := T.exists_adjMuPos_integrand_bound lam hk f (v₀ := τ.im / T.t) (by positivity)
  have hcont : Continuous fun z : ℍ ↦
      T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
    (((T.continuous_twKerVDPos_prod lam μ).comp
      ((continuous_const (y := (⟨τ, hτ⟩ : ℍ))).prodMk continuous_id)).mul
      (continuous_cuspForm f)).mul
      (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _))
  refine Measure.integrableOn_of_bounded (M := Real.sqrt τ.im * B) volume_fdo_ne_top
    hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
    (Eventually.of_forall fun z hz ↦ ?_)
  have h := hB μ τ (by rw [div_natCast_im]) z hz
  have e : T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
      (Real.sqrt τ.im : ℂ) * (T.twKerDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
    unfold twKerVDPos; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

private theorem continuous_twKerVDPos_left (lam : ℕ) (μ : ℤ) (z : ℍ) :
    Continuous fun τ : ℍ ↦ T.twKerVDPos lam μ τ z := by
  have h := (T.continuous_twKerVDPos_prod lam μ).comp
    ((continuous_id (X := ℍ)).prodMk (continuous_const (X := ℍ) (y := z)))
  exact h

/-- `τ ↦ T.adjMuPos lam μ f τ` is continuous on `ℍ`. -/
theorem continuous_adjMuPos (lam : ℕ) {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) (μ : ℤ) :
    Continuous fun τ : ℍ ↦ T.adjMuPos lam μ f τ := by
  refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
  have hv := τ₀.im_pos
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  obtain ⟨B, _, hB⟩ := T.exists_adjMuPos_integrand_bound lam hk f (v₀ := τ₀.im / (2 * T.t))
    (by positivity)
  have hU : {τ : ℍ | τ₀.im / 2 < τ.im ∧ τ.im < 2 * τ₀.im} ∈ 𝓝 τ₀ :=
    ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).inter
      (isOpen_lt UpperHalfPlane.continuous_im continuous_const)).mem_nhds
      ⟨show τ₀.im / 2 < τ₀.im by linarith, show τ₀.im < 2 * τ₀.im by linarith⟩
  have hmeas : MeasurableSet ModularGroup.fdo := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  show ContinuousAt (fun τ : ℍ ↦ ∫ z in ModularGroup.fdo,
    T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) τ₀
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.sqrt (2 * τ₀.im) * B) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun τ ↦
      (T.integrableOn_adjMuPos (lam := lam) hk f μ τ.im_pos).aestronglyMeasurable
  · filter_upwards [hU] with τ hτ
    refine (ae_restrict_iff' hmeas).mpr (Eventually.of_forall fun z hz ↦ ?_)
    have hτ' : τ₀.im / (2 * (T.t : ℝ)) ≤ ((τ : ℂ) / T.t).im := by
      rw [div_natCast_im, UpperHalfPlane.coe_im, div_le_div_iff₀ (by positivity) ht]
      nlinarith [hτ.1]
    have h := hB μ τ hτ' z hz
    have e : T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
        (Real.sqrt τ.im : ℂ) * (T.twKerDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
      unfold twKerVDPos; simp; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (by linarith [hτ.2])) h (norm_nonneg _) (Real.sqrt_nonneg _)
  · exact Eventually.of_forall fun z ↦
      (((T.continuous_twKerVDPos_left lam μ z).mul continuous_const).mul
        continuous_const).continuousAt

/-- **The `T`-law of `adjMuPos`** (`posRep 1`: `T = diag(1, +i)`):
`(Φ*_T f)_μ(τ + 1) = i^μ (Φ*_T f)_μ(τ)`. -/
theorem adjMuPos_T (lam : ℕ) (μ : ℤ) (f : ℍ → ℂ) (τ : ℂ) :
    T.adjMuPos lam μ f (τ + 1) = I ^ μ * T.adjMuPos lam μ f τ := by
  unfold adjMuPos
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [T.twKerVDPos_T]
  ring

/-- **The `S`-law of `adjMuPos`** (`posRep 1`, phase `(1 − i)/2`):
`(Φ*_T f)_μ(−1/τ) = τ^λ √τ ((1 − i)/2) ((Φ*_T f)_0(τ) + (1 − 2μ)(Φ*_T f)_1(τ))`. -/
theorem adjMuPos_S (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) {τ : ℂ} (hτ : 0 < τ.im) :
    T.adjMuPos lam μ f (-1 / τ) = τ ^ lam * (Complex.sqrt τ * ((1 - I) / 2)) *
      (T.adjMuPos lam 0 f τ + (1 - 2 * (μ : ℂ)) * T.adjMuPos lam 1 f τ) := by
  have i0 := T.integrableOn_adjMuPos (lam := lam) hk f 0 hτ
  have i1 := T.integrableOn_adjMuPos (lam := lam) hk f 1 hτ
  have e : ∀ z : ℍ, T.twKerVDPos lam μ (-1 / τ) z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
      τ ^ lam * (Complex.sqrt τ * ((1 - I) / 2)) *
        (T.twKerVDPos lam 0 τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) +
          (1 - 2 * (μ : ℂ)) *
            (T.twKerVDPos lam 1 τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))) := by
    intro z
    rw [T.twKerVDPos_S hτ z lam μ hμ]
    ring
  unfold adjMuPos
  simp only [e]
  rw [integral_const_mul, integral_add i0 (i1.const_mul _), integral_const_mul]

/-- The `S`-law of `adjMuPos` written with `Complex.sqrt τ ^ (2 * lam + 1)`. -/
theorem adjMuPos_S_pow (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) {τ : ℂ} (hτ : 0 < τ.im) :
    T.adjMuPos lam μ f (-1 / τ) = Complex.sqrt τ ^ (2 * lam + 1) * ((1 - I) / 2) *
      (T.adjMuPos lam 0 f τ + (1 - 2 * (μ : ℂ)) * T.adjMuPos lam 1 f τ) := by
  rw [T.adjMuPos_S lam μ hμ hk f hτ, pow_succ, pow_mul, Complex.sq_sqrt]
  ring

/-- Odd `λ` gives zero for `adjMuPos`. -/
theorem adjMuPos_odd_eq_zero {lam : ℕ} (hl : Odd lam) (μ : ℤ) (f : ℍ → ℂ)
    {τ : ℂ} (hτ : 0 < τ.im) : T.adjMuPos lam μ f τ = 0 := by
  unfold adjMuPos
  simp [T.twKerVDPos_odd_eq_zero hτ _ μ hl]

/-- `T`-invariance of `shkLiftPos` in `z`. -/
theorem shkLiftPos_T (h0 h1 : ℂ → ℂ) (lam : ℕ) (z : ℍ) :
    T.shkLiftPos h0 h1 lam (ModularGroup.T • z) = T.shkLiftPos h0 h1 lam z := by
  unfold shkLiftPos liftDensityPos
  simp_rw [T.twKerVDPos_smulT lam 0 (Or.inl rfl), T.twKerVDPos_smulT lam 1 (Or.inr rfl)]

/-- `S`-law of `shkLiftPos` in `z`: weight `2λ`. -/
theorem shkLiftPos_S (h0 h1 : ℂ → ℂ) (lam : ℕ) (z : ℍ) :
    T.shkLiftPos h0 h1 lam (ModularGroup.S • z) =
      (z : ℂ) ^ (2 * lam) * T.shkLiftPos h0 h1 lam z := by
  have hz : ((z.re : ℝ) : ℂ) + (z.im : ℂ) * I = (z : ℂ) := by
    rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, Complex.re_add_im]
  have hc : conj (((z.re : ℂ) - z.im * I) ^ (2 * lam)) = (z : ℂ) ^ (2 * lam) := by
    rw [map_pow, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, ← hz]
    ring
  unfold shkLiftPos liftDensityPos
  have he : ∀ τ : ℍ,
      (h0 τ * conj (T.twKerVDPos lam 0 τ (ModularGroup.S • z)) +
          h1 τ * conj (T.twKerVDPos lam 1 τ (ModularGroup.S • z))) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) =
      (z : ℂ) ^ (2 * lam) * ((h0 τ * conj (T.twKerVDPos lam 0 τ z) +
          h1 τ * conj (T.twKerVDPos lam 1 τ z)) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := fun τ ↦ by
    rw [T.twKerVDPos_smulS τ.im_pos lam 0 (Or.inl rfl),
      T.twKerVDPos_smulS τ.im_pos lam 1 (Or.inr rfl), map_mul, map_mul, hc]
    ring
  simp_rw [he]
  exact integral_const_mul _ _

/-- Full `SL₂(ℤ)`-transformation law of `shkLiftPos` in `z`: weight `2λ`. -/
theorem shkLiftPos_smul (h0 h1 : ℂ → ℂ) (lam : ℕ) (γ : SL(2, ℤ)) (z : ℍ) :
    T.shkLiftPos h0 h1 lam (γ • z) =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z ^ (2 * lam) *
        T.shkLiftPos h0 h1 lam z := by
  unfold shkLiftPos liftDensityPos
  have he : ∀ τ : ℍ,
      (h0 τ * conj (T.twKerVDPos lam 0 τ (γ • z)) +
          h1 τ * conj (T.twKerVDPos lam 1 τ (γ • z))) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z ^ (2 * lam) *
        ((h0 τ * conj (T.twKerVDPos lam 0 τ z) + h1 τ * conj (T.twKerVDPos lam 1 τ z)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := fun τ ↦ by
    rw [T.twKerVDPos_smul_z τ.im_pos lam 0 (Or.inl rfl) γ z,
      T.twKerVDPos_smul_z τ.im_pos lam 1 (Or.inr rfl) γ z, map_mul, map_mul, map_pow, conj_conj]
    ring
  simp_rw [he]
  exact integral_const_mul _ _

/-! ### Adjointness of the positive lift (Fubini on `𝒟ᵒ × 𝒟ᵒ`) -/

private theorem norm_liftDensityPos_le_kerCv {lam : ℕ} {h0 h1 : ℂ → ℂ} {C c : ℝ}
    (hC0 : 0 ≤ C) (hc0 : 0 < c)
    (hC : ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖h0 τ‖ ≤ C * Real.exp (-(c * τ.im)) ∧ ‖h1 τ‖ ≤ C * Real.exp (-(c * τ.im)))
    {z τ : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (hτ : 1 / 2 ≤ τ.im) :
    ‖T.liftDensityPos h0 h1 lam z τ‖ ≤
      2 * C * kerCv (1 / (2 * (T.t : ℝ))) lam z.im *
        (((lam + 1).factorial : ℝ) / c ^ (lam + 1)) := by
  have hv := τ.im_pos
  obtain ⟨e0, e1⟩ := hC τ hτ
  set L := kerCv (1 / (2 * (T.t : ℝ))) lam z.im
  have hK : ∀ μ : ℤ, ‖T.twKerDPos lam μ τ z‖ ≤ L := fun μ ↦
    T.norm_twKerDPos_le_kerCv lam μ T.half_div_t_pos (T.half_div_t_le_im hτ) hx hy
  have hL : 0 ≤ L := (norm_nonneg _).trans (hK 0)
  have hV : ∀ μ : ℤ, ‖T.twKerVDPos lam μ τ z‖ ≤ Real.sqrt τ.im * L := fun μ ↦ by
    unfold twKerVDPos
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK μ) (Real.sqrt_nonneg _)
  have hpow : Real.sqrt τ.im * τ.im ^ ((lam : ℝ) + 1 / 2) = τ.im ^ (lam + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv, show (1 / 2 : ℝ) + ((lam : ℝ) + 1 / 2) =
      ((lam + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hR : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  have hfin := pow_mul_exp_neg_le (lam + 1) hc0 hv.le
  unfold liftDensityPos
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  have hsum : ‖h0 τ * conj (T.twKerVDPos lam 0 τ z) + h1 τ * conj (T.twKerVDPos lam 1 τ z)‖ ≤
      2 * (C * Real.exp (-(c * τ.im))) * (Real.sqrt τ.im * L) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have a0 := mul_le_mul e0 (hV 0) (norm_nonneg _) (by positivity)
    have a1 := mul_le_mul e1 (hV 1) (norm_nonneg _) (by positivity)
    linarith
  calc ‖h0 τ * conj (T.twKerVDPos lam 0 τ z) + h1 τ * conj (T.twKerVDPos lam 1 τ z)‖ *
        τ.im ^ ((lam : ℝ) + 1 / 2)
      ≤ 2 * (C * Real.exp (-(c * τ.im))) * (Real.sqrt τ.im * L) *
          τ.im ^ ((lam : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_right hsum hR
    _ = 2 * C * L * (τ.im ^ (lam + 1) * Real.exp (-(c * τ.im))) := by
        rw [← hpow]; ring
    _ ≤ 2 * C * L * (((lam + 1).factorial : ℝ) / c ^ (lam + 1)) := by gcongr

private theorem continuous_liftDensityPos_prod {lam : ℕ} {h0 h1 : ℂ → ℂ}
    (hc0 : Continuous fun τ : ℍ ↦ h0 τ) (hc1 : Continuous fun τ : ℍ ↦ h1 τ) :
    Continuous fun p : ℍ × ℍ ↦ T.liftDensityPos h0 h1 lam p.1 p.2 := by
  have k0 : Continuous fun p : ℍ × ℍ ↦ T.twKerVDPos lam 0 p.2 p.1 := by
    have := (T.continuous_twKerVDPos_prod lam 0).comp
      ((continuous_snd (X := ℍ) (Y := ℍ)).prodMk continuous_fst)
    exact this
  have k1 : Continuous fun p : ℍ × ℍ ↦ T.twKerVDPos lam 1 p.2 p.1 := by
    have := (T.continuous_twKerVDPos_prod lam 1).comp
      ((continuous_snd (X := ℍ) (Y := ℍ)).prodMk continuous_fst)
    exact this
  unfold liftDensityPos
  exact (((hc0.comp continuous_snd).mul (Complex.continuous_conj.comp k0)).add
    ((hc1.comp continuous_snd).mul (Complex.continuous_conj.comp k1))).mul
    (Complex.continuous_ofReal.comp ((UpperHalfPlane.continuous_im.comp continuous_snd).rpow_const
      fun p ↦ .inl p.2.im_ne_zero))

/-- **Integrability of `T.liftDensityPos h₀ h₁ λ z` on `𝒟ᵒ`** for any continuous pair `(h₀, h₁)`
with exponential cusp decay on `Im τ ≥ ½`. -/
theorem integrableOn_liftDensityPos {lam : ℕ} {h0 h1 : ℂ → ℂ}
    (hc0 : Continuous fun τ : ℍ ↦ h0 τ) (hc1 : Continuous fun τ : ℍ ↦ h1 τ)
    (hdec : ∃ C, 0 ≤ C ∧ ∃ c, 0 < c ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖h0 τ‖ ≤ C * Real.exp (-(c * τ.im)) ∧ ‖h1 τ‖ ≤ C * Real.exp (-(c * τ.im)))
    (z : ℍ) :
    IntegrableOn (T.liftDensityPos h0 h1 lam z) ModularGroup.fdo volume := by
  obtain ⟨C, hC0, c, hcpos, hC⟩ := hdec
  have hcont : Continuous (T.liftDensityPos h0 h1 lam z) := by
    have := (T.continuous_liftDensityPos_prod (lam := lam) hc0 hc1).comp
      ((continuous_const (y := z)).prodMk continuous_id)
    exact this
  set v₀ := 1 / (2 * (T.t : ℝ))
  have hv₀ : 0 < v₀ := T.half_div_t_pos
  set L := (lam.factorial : ℝ) * (Real.exp (1 / (π * v₀ * z.im ^ 2)) *
    ∑' Q : BQF, Real.exp (-(π * v₀ / (4 * majK z)) *
      ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)))
  refine Measure.integrableOn_of_bounded
    (M := 2 * C * L * (((lam + 1).factorial : ℝ) / c ^ (lam + 1)))
    volume_fdo_ne_top hcont.aestronglyMeasurable ?_
  refine (ae_restrict_iff' ModularGroup.isOpen_fdo.measurableSet).mpr
    (Eventually.of_forall fun τ hτ ↦ ?_)
  have hτ2 : 1 / 2 ≤ τ.im := (mem_fdo_bounds hτ).2
  have hv := τ.im_pos
  obtain ⟨e0, e1⟩ := hC τ hτ2
  have hK : ∀ μ : ℤ, ‖T.twKerDPos lam μ τ z‖ ≤ L := fun μ ↦
    T.norm_twKerDPos_le hv₀ z.im_pos (majK_pos z) (T.half_div_t_le_im hτ2) le_rfl le_rfl lam μ
  have hL : 0 ≤ L := (norm_nonneg _).trans (hK 0)
  have hV : ∀ μ : ℤ, ‖T.twKerVDPos lam μ τ z‖ ≤ Real.sqrt τ.im * L := fun μ ↦ by
    unfold twKerVDPos
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK μ) (Real.sqrt_nonneg _)
  have hpow : Real.sqrt τ.im * τ.im ^ ((lam : ℝ) + 1 / 2) = τ.im ^ (lam + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv, show (1 / 2 : ℝ) + ((lam : ℝ) + 1 / 2) =
      ((lam + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hR : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  have hfin := pow_mul_exp_neg_le (lam + 1) hcpos hv.le
  unfold liftDensityPos
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
  have hsum : ‖h0 τ * conj (T.twKerVDPos lam 0 τ z) + h1 τ * conj (T.twKerVDPos lam 1 τ z)‖ ≤
      2 * (C * Real.exp (-(c * τ.im))) * (Real.sqrt τ.im * L) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have a0 := mul_le_mul e0 (hV 0) (norm_nonneg _) (by positivity)
    have a1 := mul_le_mul e1 (hV 1) (norm_nonneg _) (by positivity)
    linarith
  calc ‖h0 τ * conj (T.twKerVDPos lam 0 τ z) + h1 τ * conj (T.twKerVDPos lam 1 τ z)‖ *
        τ.im ^ ((lam : ℝ) + 1 / 2)
      ≤ 2 * (C * Real.exp (-(c * τ.im))) * (Real.sqrt τ.im * L) *
          τ.im ^ ((lam : ℝ) + 1 / 2) := mul_le_mul_of_nonneg_right hsum hR
    _ = 2 * C * L * (τ.im ^ (lam + 1) * Real.exp (-(c * τ.im))) := by rw [← hpow]; ring
    _ ≤ 2 * C * L * (((lam + 1).factorial : ℝ) / c ^ (lam + 1)) := by gcongr

/-- **Adjointness of the positive lift for any `KDatumPos`**: Fubini on `𝒟ᵒ × 𝒟ᵒ` for any
continuous pair `(h₀, h₁)` with exponential cusp decay on `Im τ ≥ ½`. -/
theorem lift_adjoint_pos {lam : ℕ} {h0 h1 : ℂ → ℂ}
    (hc0 : Continuous fun τ : ℍ ↦ h0 τ) (hc1 : Continuous fun τ : ℍ ↦ h1 τ)
    (hdec : ∃ C, 0 ≤ C ∧ ∃ c, 0 < c ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖h0 τ‖ ≤ C * Real.exp (-(c * τ.im)) ∧ ‖h1 τ‖ ≤ C * Real.exp (-(c * τ.im)))
    {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) :
    ∫ z in ModularGroup.fdo,
        T.shkLiftPos h0 h1 lam z * (conj (f z) * ((z.im ^ (2 * lam) : ℝ) : ℂ)) =
      ∫ τ in ModularGroup.fdo,
        (h0 τ * conj (T.adjMuPos lam 0 f τ) + h1 τ * conj (T.adjMuPos lam 1 f τ)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  have hmeas := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  obtain ⟨C, hC0, c, hcpos, hC⟩ := hdec
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk f
  set v₀ := 1 / (2 * (T.t : ℝ))
  have hv₀ : 0 < v₀ := T.half_div_t_pos
  set F : ℍ → ℍ → ℂ := fun z τ ↦
    T.liftDensityPos h0 h1 lam z τ * (conj (f z) * ((z.im ^ (2 * lam) : ℝ) : ℂ)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hw' : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
    exact (T.continuous_liftDensityPos_prod hc0 hc1).mul ((Complex.continuous_conj.comp
      ((continuous_cuspForm f).comp continuous_fst)).mul (hw'.comp continuous_fst))
  set P := 2 * C * (((lam + 1).factorial : ℝ) / c ^ (lam + 1))
  have hP : 0 ≤ P := by positivity
  set B := P * ((lam.factorial : ℝ) * Real.exp (4 / (π * v₀)) * (12 + 488 / (π * v₀)) ^ 3 * Cf *
      ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6)))
  have hFb : ∀ z ∈ ModularGroup.fdo, ∀ τ ∈ ModularGroup.fdo, ‖F z τ‖ ≤ B := by
    intro z hz τ hτ
    obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
    have hτ2 := (mem_fdo_bounds hτ).2
    have hb1 := T.norm_liftDensityPos_le_kerCv (lam := lam) hC0 hcpos hC hx hy hτ2
    have hb2 := kerCv_mul_norm_le f lam hv₀ hCf0 hCf hy
    have hy0 := z.im_pos
    simp only [hF]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc ‖T.liftDensityPos h0 h1 lam z τ‖ * (‖f z‖ * z.im ^ (2 * lam))
        ≤ (P * kerCv v₀ lam z.im) * (‖f z‖ * z.im ^ (2 * lam)) := by
          gcongr
          calc ‖T.liftDensityPos h0 h1 lam z τ‖ ≤ _ := hb1
            _ = P * kerCv v₀ lam z.im := by ring
      _ = P * (kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left hb2 hP
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict ModularGroup.fdo).prod (volume.restrict ModularGroup.fdo)) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable B ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hmeas.prod hmeas)] with p hp
    exact hFb p.1 hp.1 p.2 hp.2
  have hL : ∀ z, T.shkLiftPos h0 h1 lam z * (conj (f z) * ((z.im ^ (2 * lam) : ℝ) : ℂ)) =
      ∫ τ in ModularGroup.fdo, F z τ :=
    fun z ↦ (integral_mul_const _ _).symm
  simp only [hL]
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun hmeas fun τ _ ↦ ?_
  set R : ℂ := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  set g : ℤ → ℍ → ℂ := fun μ z ↦ T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)
    with hg
  have e : ∀ z, F z τ = R * (h0 τ * conj (g 0 z)) + R * (h1 τ * conj (g 1 z)) := by
    intro z
    simp only [hF, hg, liftDensityPos, map_mul, Complex.conj_ofReal, R]
    ring
  have i0 : Integrable (fun z ↦ R * (h0 τ * conj (g 0 z)))
      (volume.restrict ModularGroup.fdo) :=
    ((integrable_conj (T.integrableOn_adjMuPos (lam := lam) hk f 0 τ.im_pos)).const_mul _).const_mul
      _
  have i1 : Integrable (fun z ↦ R * (h1 τ * conj (g 1 z)))
      (volume.restrict ModularGroup.fdo) :=
    ((integrable_conj (T.integrableOn_adjMuPos (lam := lam) hk f 1 τ.im_pos)).const_mul _).const_mul
      _
  simp only [e]
  rw [integral_add i0 i1, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_conj, integral_conj]
  simp only [adjMuPos, hg]
  ring

/-- Expanded form of `lift_adjoint_pos` with `conj (f z)` on the left. -/
theorem lift_adjoint_pos_conj_left {lam : ℕ} {h0 h1 : ℂ → ℂ}
    (hc0 : Continuous fun τ : ℍ ↦ h0 τ) (hc1 : Continuous fun τ : ℍ ↦ h1 τ)
    (hdec : ∃ C, 0 ≤ C ∧ ∃ c, 0 < c ∧ ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖h0 τ‖ ≤ C * Real.exp (-(c * τ.im)) ∧ ‖h1 τ‖ ≤ C * Real.exp (-(c * τ.im)))
    {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) :
    ∫ z in ModularGroup.fdo,
        conj (f z) * (∫ τ in ModularGroup.fdo,
          (h0 τ * conj (T.twKerVDPos lam 0 τ z) + h1 τ * conj (T.twKerVDPos lam 1 τ z)) *
            ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
      ∫ τ in ModularGroup.fdo,
        (h0 τ * conj (T.adjMuPos lam 0 f τ) + h1 τ * conj (T.adjMuPos lam 1 f τ)) *
          ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  rw [← T.lift_adjoint_pos hc0 hc1 hdec hk f]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ ?_
  unfold shkLiftPos liftDensityPos
  ring

/-! ### Exponential decay of `T.adjMuPos` at `i∞` (valid for ALL `KDatumPos`, including `D = 1`) -/

private noncomputable def kTermPos (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) (Q : BQF) : ℂ :=
  (T.W μ Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c))

private theorem norm_cexp_sgExp_le_decay_pos {τ : ℂ} (hτ : 1 ≤ τ.im) (z : ℍ) (Q : BQF)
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

private theorem norm_cexp_sgExp_le_one_pos {τ : ℂ} (hτ : 1 ≤ τ.im) (z : ℍ) (Q : BQF) :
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

private noncomputable def bQDPos (lam : ℕ) (y : ℝ) (Q : BQF) : ℝ :=
  lam.factorial * (Real.exp (4 / (π * (1 / (2 * (T.t : ℝ))))) *
    Real.exp (-(π * (1 / (2 * (T.t : ℝ))) / (4 * (14 + 5 * y ^ 2))) *
      ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2)))

private theorem bQDPos_nonneg (lam : ℕ) (y : ℝ) (Q : BQF) : 0 ≤ T.bQDPos lam y Q := by
  unfold bQDPos; positivity

private theorem norm_qz_pow_mul_I_le_pos (lam : ℕ) {z : ℍ} (hx : |z.re| ≤ 1 / 2)
    (hy : 1 / 2 ≤ z.im) (Q : BQF) :
    ‖qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖ ≤
      T.bQDPos lam z.im Q := by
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

private theorem summable_bQDPos (lam : ℕ) (y : ℝ) : Summable (T.bQDPos lam y) := by
  have hv₀ := T.half_div_t_pos
  have hδ : 0 < π * (1 / (2 * (T.t : ℝ))) / (4 * (14 + 5 * y ^ 2)) := by positivity
  exact ((summable_gauss3 hδ).mul_left _).mul_left _

private theorem tsum_bQDPos_le (lam : ℕ) (y : ℝ) :
    ∑' Q, T.bQDPos lam y Q ≤ kerCv (1 / (2 * (T.t : ℝ))) lam y := by
  set v₀ := 1 / (2 * (T.t : ℝ))
  have hv₀ : 0 < v₀ := T.half_div_t_pos
  set M := 14 + 5 * y ^ 2
  have hM : 0 < M := by positivity
  have hδ : 0 < π * v₀ / (4 * M) := by positivity
  have hg := tsum_gauss3_le hδ
  have e2 : 2 / (π * v₀ / (4 * M)) = 8 * M / (π * v₀) := by field_simp; ring
  rw [e2] at hg
  unfold bQDPos kerCv
  rw [tsum_mul_left, tsum_mul_left]
  gcongr

private theorem norm_kTermPos_le (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ}
    (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (Q : BQF) :
    ‖T.kTermPos lam μ τ z Q‖ ≤ T.bQDPos lam z.im Q := by
  have h2 := T.norm_qz_pow_mul_I_le_pos lam hx hy Q
  rw [norm_mul] at h2
  unfold kTermPos
  rw [norm_mul, norm_mul]
  calc ‖(T.W μ Q.a Q.b Q.c : ℂ)‖ * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖)
      ≤ 1 * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖) := by
        gcongr
        · exact T.norm_W_le _ _ _ _
        · exact T.norm_cexp_sgExp_le_one_pos hτ z Q
    _ ≤ T.bQDPos lam z.im Q := by rw [one_mul]; exact h2

private theorem norm_kTermPos_le_decay (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ}
    (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) {Q : BQF}
    (hS : 1 ≤ (Q.discrim : ℝ) + 2 * hypR Q z ^ 2) :
    ‖T.kTermPos lam μ τ z Q‖ ≤
      Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * T.bQDPos lam z.im Q := by
  have h2 := T.norm_qz_pow_mul_I_le_pos lam hx hy Q
  rw [norm_mul] at h2
  have hE := Real.exp_pos (-(π * (τ.im - 1) / (2 * (T.t : ℝ))))
  unfold kTermPos
  rw [norm_mul, norm_mul]
  calc ‖(T.W μ Q.a Q.b Q.c : ℂ)‖ * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp (τ / T.t).re (τ / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖)
      ≤ 1 * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ * (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
        ‖cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖)) := by
        gcongr
        · exact T.norm_W_le _ _ _ _
        · exact T.norm_cexp_sgExp_le_decay_pos hτ z Q hS
    _ = Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * (‖qz z.re z.im Q.a Q.b Q.c ^ lam‖ *
        ‖cexp (sgExp ((I : ℂ) / T.t).re ((I : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)‖) := by ring
    _ ≤ _ := by gcongr

private theorem hasSum_kTermPos (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ}
    (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) :
    HasSum (T.kTermPos lam μ τ z) (T.twKerDPos lam μ τ z) := by
  have hs : Summable (T.kTermPos lam μ τ z) :=
    Summable.of_norm_bounded (T.summable_bQDPos lam z.im) (T.norm_kTermPos_le lam μ hτ hx hy)
  rw [T.twKerDPos_eq_tsum (by linarith) z lam μ]
  exact hs.hasSum

private noncomputable def kerZeroPos (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : ℂ :=
  ∑' c : ℤ, T.kTermPos lam μ τ z (mk0 c)

private theorem kerZeroPos_congr (lam : ℕ) (μ : ℤ) (τ : ℂ) {z z' : ℍ} (h : z.im = z'.im) :
    T.kerZeroPos lam μ τ z = T.kerZeroPos lam μ τ z' := by
  unfold kerZeroPos
  refine tsum_congr fun c ↦ ?_
  simp [kTermPos, mk0, qz, sgExp, h]

private theorem kTermPos_zero (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) (τ : ℂ) (z : ℍ) :
    T.kTermPos lam μ τ z 0 = 0 := by
  simp [kTermPos, qz, zero_pow hlam]

private theorem norm_twKerDPos_sub_kerZeroPos_le (lam : ℕ) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im) {z : ℍ}
    (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (hy2 : 1 / 2 ≤ z.im ^ 2) :
    ‖T.twKerDPos lam μ τ z - T.kerZeroPos lam μ τ z‖ ≤
      Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
        kerCv (1 / (2 * (T.t : ℝ))) lam z.im := by
  have hK := T.hasSum_kTermPos lam μ hτ hx hy
  have hs : Summable (T.kTermPos lam μ τ z) := hK.summable
  have h0 : HasSum (T.kTermPos lam μ τ z ∘ mk0) (T.kerZeroPos lam μ τ z) :=
    (hs.comp_injective mk0_injective).hasSum
  have hind : HasSum ((Set.range mk0).indicator (T.kTermPos lam μ τ z))
      (T.kerZeroPos lam μ τ z) := by
    refine (mk0_injective.hasSum_iff fun Q hQ ↦
      Set.indicator_of_notMem hQ (T.kTermPos lam μ τ z)).mp ?_
    convert h0 using 1
    funext c
    exact Set.indicator_of_mem (Set.mem_range_self c) _
  have hd := hK.sub hind
  have hb : HasSum (fun Q ↦ Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * T.bQDPos lam z.im Q)
      (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * ∑' Q, T.bQDPos lam z.im Q) :=
    (T.summable_bQDPos lam z.im).hasSum.mul_left _
  refine (hd.norm_le_of_bounded hb fun Q ↦ ?_).trans ?_
  · by_cases hQ : Q ∈ Set.range mk0
    · rw [Set.indicator_of_mem hQ, sub_self, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (T.bQDPos_nonneg _ _ _)
    · rw [Set.indicator_of_notMem hQ, sub_zero]
      have hab : Q.a ≠ 0 ∨ Q.b ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hQ (mem_range_mk0 hc.1 hc.2)
      exact T.norm_kTermPos_le_decay lam μ hτ hx hy (one_le_majorant hy2 (Or.inl hab))
  · exact mul_le_mul_of_nonneg_left (T.tsum_bQDPos_le lam z.im) (Real.exp_pos _).le

private theorem norm_twKerDPos_le_decay (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) {τ : ℂ} (hτ : 1 ≤ τ.im)
    {z : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) (hy2 : 1 / 2 ≤ z.im ^ 2)
    (hy1 : z.im ≤ 1) :
    ‖T.twKerDPos lam μ τ z‖ ≤
      Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
        kerCv (1 / (2 * (T.t : ℝ))) lam z.im := by
  have hK := T.hasSum_kTermPos lam μ hτ hx hy
  have hb : HasSum (fun Q ↦ Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * T.bQDPos lam z.im Q)
      (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) * ∑' Q, T.bQDPos lam z.im Q) :=
    (T.summable_bQDPos lam z.im).hasSum.mul_left _
  refine (hK.norm_le_of_bounded hb fun Q ↦ ?_).trans
    (mul_le_mul_of_nonneg_left (T.tsum_bQDPos_le lam z.im) (Real.exp_pos _).le)
  by_cases hQ : Q = 0
  · rw [hQ, T.kTermPos_zero lam hlam, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (T.bQDPos_nonneg _ _ _)
  · have h : (Q.a ≠ 0 ∨ Q.b ≠ 0) ∨ (Q.c ≠ 0 ∧ z.im ≤ 1) := by
      by_contra hc
      push Not at hc
      have hc0 : Q.c = 0 := by
        by_contra h'
        exact absurd hy1 (not_le.2 (hc.2 h'))
      exact hQ (by ext <;> simp [hc.1.1, hc.1.2, hc0])
    exact T.norm_kTermPos_le_decay lam μ hτ hx hy (one_le_majorant hy2 h)

private theorem continuous_twKerVDPos_pt (lam : ℕ) (μ : ℤ) (τ : ℍ) {y : ℝ} (hy : 0 < y) :
    Continuous fun x : ℝ ↦ T.twKerVDPos lam μ τ (pt x hy) := by
  have h := (T.continuous_twKerVDPos_prod lam μ).comp
    (Continuous.prodMk (continuous_const : Continuous fun _ : ℝ ↦ τ) (continuous_pt hy))
  exact h

private theorem planeIntegrand_adjPos (lam : ℕ) (μ : ℤ) {k : ℤ} (f : CuspForm 𝒮ℒ k) (τ : ℍ)
    (x : ℝ) {y : ℝ} (hy : 0 < y) (s : ℂ) :
    planeIntegrand (fun z ↦ T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) (x, y) =
      (((y ^ 2)⁻¹ * y ^ (2 * lam) : ℝ) : ℂ) *
        ((T.twKerVDPos lam μ τ (pt x hy) - s) * f (pt x hy) + s * f (pt x hy)) := by
  rw [planeIntegrand_pt _ x hy]
  simp only [im_pt]
  push_cast
  ring

private theorem norm_adjPos_sub_le (lam : ℕ) (μ : ℤ) {k : ℤ} (f : CuspForm 𝒮ℒ k) {τ : ℍ}
    (hτ : 1 ≤ τ.im) {C : ℝ}
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-(2 * π * z.im))) {y : ℝ} (hy : 1 < y)
    {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ‖(T.twKerVDPos lam μ τ (pt x (one_pos.trans hy)) -
        (Real.sqrt τ.im : ℂ) * T.kerZeroPos lam μ τ (pt 0 (one_pos.trans hy))) *
        f (pt x (one_pos.trans hy))‖ ≤
      Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
        kerCv (1 / (2 * (T.t : ℝ))) lam y) * (C * Real.exp (-(2 * π * y))) := by
  have hy0 : 0 < y := one_pos.trans hy
  obtain ⟨hx0, hx1⟩ := hx
  have hxr : |(pt x hy0).re| ≤ 1 / 2 := by rw [re_pt]; exact abs_le.mpr ⟨hx0.le, hx1.le⟩
  have hyp : 1 / 2 ≤ (pt x hy0).im := by rw [im_pt]; linarith
  have hy2 : 1 / 2 ≤ (pt x hy0).im ^ 2 := by rw [im_pt]; nlinarith
  have hz : T.kerZeroPos lam μ τ (pt 0 hy0) = T.kerZeroPos lam μ τ (pt x hy0) :=
    T.kerZeroPos_congr lam μ τ (by rw [im_pt, im_pt])
  have hD := T.norm_twKerDPos_sub_kerZeroPos_le lam μ (τ := τ) hτ hxr hyp hy2
  have hf := hC (pt x hy0) hyp
  rw [im_pt] at hD hf
  have e : T.twKerVDPos lam μ τ (pt x hy0) -
        (Real.sqrt τ.im : ℂ) * T.kerZeroPos lam μ τ (pt 0 hy0) =
      (Real.sqrt τ.im : ℂ) *
        (T.twKerDPos lam μ τ (pt x hy0) - T.kerZeroPos lam μ τ (pt x hy0)) := by
    rw [hz, twKerVDPos, UpperHalfPlane.coe_im]
    ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h0 : 0 ≤ Real.sqrt τ.im := Real.sqrt_nonneg _
  have h1 : 0 ≤ ‖T.twKerDPos lam μ τ (pt x hy0) - T.kerZeroPos lam μ τ (pt x hy0)‖ := norm_nonneg _
  calc Real.sqrt τ.im * ‖T.twKerDPos lam μ τ (pt x hy0) - T.kerZeroPos lam μ τ (pt x hy0)‖ *
        ‖f (pt x hy0)‖
      ≤ Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
          kerCv (1 / (2 * (T.t : ℝ))) lam y) * (C * Real.exp (-(2 * π * y))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hD h0) hf (norm_nonneg _)
        exact mul_nonneg h0 (h1.trans hD)

private theorem norm_integral_Ioo_pos_le (lam : ℕ) (μ : ℤ) {k : ℤ} (f : CuspForm 𝒮ℒ k) {τ : ℍ}
    (hτ : 1 ≤ τ.im) {C : ℝ}
    (hC : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ C * Real.exp (-(2 * π * z.im))) {y : ℝ} (hy : 1 < y) :
    ‖∫ x in Ioo (-(1 / 2) : ℝ) (1 / 2), planeIntegrand
        (fun z ↦ T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) (x, y)‖ ≤
      (y ^ 2)⁻¹ * y ^ (2 * lam) * (Real.sqrt τ.im *
        (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
          kerCv (1 / (2 * (T.t : ℝ))) lam y) * (C * Real.exp (-(2 * π * y)))) := by
  have hy0 : 0 < y := one_pos.trans hy
  have hFc : Continuous fun x : ℝ ↦ f (pt x hy0) := (continuous_cuspForm f).comp (continuous_pt hy0)
  have hiK : IntegrableOn (fun x : ℝ ↦ (T.twKerVDPos lam μ τ (pt x hy0) -
      (Real.sqrt τ.im : ℂ) * T.kerZeroPos lam μ τ (pt 0 hy0)) * f (pt x hy0))
      (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    (((T.continuous_twKerVDPos_pt lam μ τ hy0).sub
      continuous_const).mul hFc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hiF : IntegrableOn (fun x : ℝ ↦ (Real.sqrt τ.im : ℂ) * T.kerZeroPos lam μ τ (pt 0 hy0) *
      f (pt x hy0)) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    (continuous_const.mul hFc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x _ ↦ T.planeIntegrand_adjPos lam μ f τ x hy0
    ((Real.sqrt τ.im : ℂ) * T.kerZeroPos lam μ τ (pt 0 hy0))), integral_const_mul,
    integral_add hiK hiF, integral_const_mul, integral_Ioo_cuspForm_eq_zero f hy0, mul_zero,
    add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := Ioo (-(1 / 2) : ℝ) (1 / 2)) measure_Ioo_lt_top
    (fun x hx ↦ T.norm_adjPos_sub_le lam μ f hτ hC hy hx)
  rwa [Real.volume_real_Ioo_of_le (by norm_num), show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num,
    mul_one] at h

/-- **Sharp exponential decay of `T.adjMuPos` at `i∞`** (for ALL `KDatumPos`, including `D = 1`):
for `λ ≥ 1` and `f ∈ S_k(SL₂(ℤ))`, `k ≥ 0`, `|(Φ*_T f)_μ(τ)| ≤ D √v e^{−π(v − 1)/(2 T.t)}` on
`v ≥ 1`. -/
theorem exists_norm_adjMuPos_le_exp (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) :
    ∃ D, 0 ≤ D ∧ ∀ τ : ℍ, 1 ≤ τ.im →
      ‖T.adjMuPos lam μ f τ‖ ≤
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
  have hint := T.integrableOn_adjMuPos (lam := lam) hk f μ τ.im_pos
  set E := Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) with hE
  have hE0 : 0 ≤ E := by positivity
  have hLo : MeasurableSet {z : ℍ | z.im ≤ 1} :=
    measurableSet_le UpperHalfPlane.continuous_im.measurable measurable_const
  unfold adjMuPos
  rw [← integral_inter_add_sdiff hLo hint]
  have h1 : ‖∫ z in ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1},
      T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ E * Kf * V := by
    have hvol : volume (ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1}) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr volume_fdo_ne_top)
    have hb : ∀ z ∈ ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1},
        ‖T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ E * Kf := by
      rintro z ⟨hz, hz1⟩
      obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
      have h3 := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
      have hy2 : 1 / 2 ≤ z.im ^ 2 := by linarith
      have hK := T.norm_twKerDPos_le_decay lam hlam μ (τ := τ) hτ hx hy hy2 hz1
      rw [UpperHalfPlane.coe_im] at hK
      have hb := kerCv_mul_norm_le f lam hv₀ hC0 hC hy
      have hy0 := z.im_pos
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        twKerVDPos, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        UpperHalfPlane.coe_im]
      calc Real.sqrt τ.im * ‖T.twKerDPos lam μ τ z‖ * ‖f z‖ * z.im ^ (2 * lam)
          ≤ Real.sqrt τ.im * (Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) *
              kerCv v₀ lam z.im) * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
        _ = E * (kerCv v₀ lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by rw [hE]; ring
        _ ≤ E * Kf := by gcongr
    refine (norm_setIntegral_le_of_norm_le_const hvol hb).trans ?_
    have hm : volume.real (ModularGroup.fdo ∩ {z : ℍ | z.im ≤ 1}) ≤ V :=
      measureReal_mono inter_subset_left volume_fdo_ne_top
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have h2 : ‖∫ z in ModularGroup.fdo \ {z : ℍ | z.im ≤ 1},
      T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ E * J := by
    have hint' := hint.mono_set (sdiff_subset (t := {z : ℍ | z.im ≤ 1}))
    rw [fdo_diff_eq] at hint' ⊢
    rw [integral_upper_iterated _ hint']
    have hg : IntegrableOn (fun y : ℝ ↦ E * (K₁ * (y ^ (((2 * lam + 4 : ℕ) : ℝ)) *
        Real.exp (-(2 * π) * y ^ (1 : ℝ))))) (Ioi 1) :=
      ((integrableOn_pow_exp lam).const_mul K₁).const_mul E
    refine (norm_integral_le_of_norm_le hg ?_).trans (le_of_eq ?_)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy ↦ ?_)
      refine (T.norm_integral_Ioo_pos_le lam μ f hτ hC hy).trans ?_
      have h := KDatum.adj_upper_le lam hv₀ hC0 hy E hE0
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
        T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) +
      ∫ z in ModularGroup.fdo \ {z : ℍ | z.im ≤ 1},
        T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖
      ≤ E * Kf * V + E * J := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (Kf * V + J) * E := by ring

/-- **Pure exponential cusp decay on `Im τ ≥ ½`** (for ALL `KDatumPos`, including `D = 1`):
`∃ C > 0, ∃ c > 0, ∀ τ : ℍ, ½ ≤ τ.im → ‖T.adjMuPos lam μ f τ‖ ≤ C * exp (−c * τ.im)`. -/
theorem exists_adjMuPos_decay (lam : ℕ) (hlam : lam ≠ 0) (μ : ℤ) {k : ℤ} (hk : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) :
    ∃ C > 0, ∃ c > 0, ∀ τ : ℍ, 1 / 2 ≤ τ.im →
      ‖T.adjMuPos lam μ f τ‖ ≤ C * Real.exp (-(c * τ.im)) := by
  have ht : (0 : ℝ) < T.t := Nat.cast_pos.mpr T.t_pos
  obtain ⟨D, hD0, hD⟩ := T.exists_norm_adjMuPos_le_exp lam hlam μ hk f
  obtain ⟨B, hB0, hB⟩ := T.exists_adjMuPos_integrand_bound lam hk f T.half_div_t_pos
  set c : ℝ := π / (4 * (T.t : ℝ)) with hcdef
  have hc : 0 < c := by positivity
  set V : ℝ := volume.real ModularGroup.fdo with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set C₁ : ℝ := D * Real.exp (π / (2 * (T.t : ℝ))) / c
  set C₂ : ℝ := B * V * Real.exp c
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨max C₁ C₂ + 1, by positivity, c, hc, fun τ hτ ↦ ?_⟩
  have hEpos : 0 ≤ Real.exp (-(c * τ.im)) := (Real.exp_pos _).le
  rcases le_or_gt 1 τ.im with h1 | hlt
  · have hstep := hD τ h1
    have hsq_le : Real.sqrt τ.im ≤ τ.im := by
      have hsq : Real.sqrt τ.im ^ 2 ≤ τ.im ^ 2 := by
        rw [Real.sq_sqrt τ.im_pos.le]
        nlinarith
      nlinarith [Real.sqrt_nonneg τ.im, τ.im_pos]
    have hpow := pow_mul_exp_neg_le 1 hc τ.im_pos.le
    rw [pow_one, Nat.factorial_one, Nat.cast_one, pow_one] at hpow
    have hexp : Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ)))) =
        Real.exp (π / (2 * (T.t : ℝ))) * Real.exp (-(c * τ.im)) * Real.exp (-(c * τ.im)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hcdef]
      field_simp
      ring
    have hC₁le : C₁ ≤ max C₁ C₂ + 1 := by linarith [le_max_left C₁ C₂]
    calc ‖T.adjMuPos lam μ f τ‖
        ≤ D * (Real.sqrt τ.im * Real.exp (-(π * (τ.im - 1) / (2 * (T.t : ℝ))))) := hstep
      _ = D * Real.exp (π / (2 * (T.t : ℝ))) *
            (Real.sqrt τ.im * Real.exp (-(c * τ.im))) * Real.exp (-(c * τ.im)) := by
          rw [hexp]; ring
      _ ≤ D * Real.exp (π / (2 * (T.t : ℝ))) *
            (τ.im * Real.exp (-(c * τ.im))) * Real.exp (-(c * τ.im)) := by gcongr
      _ ≤ D * Real.exp (π / (2 * (T.t : ℝ))) * (1 / c) * Real.exp (-(c * τ.im)) := by gcongr
      _ = C₁ * Real.exp (-(c * τ.im)) := by ring
      _ ≤ (max C₁ C₂ + 1) * Real.exp (-(c * τ.im)) := by gcongr
  · have hvol : volume ModularGroup.fdo < ⊤ := lt_top_iff_ne_top.mpr volume_fdo_ne_top
    have hb : ∀ z ∈ ModularGroup.fdo,
        ‖T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖ ≤ B := by
      intro z hz
      have hτ' : 1 / (2 * (T.t : ℝ)) ≤ ((τ : ℂ) / T.t).im := T.half_div_t_le_im hτ
      have hbz := hB μ τ hτ' z hz
      have e : T.twKerVDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
          (Real.sqrt τ.im : ℂ) *
            (T.twKerDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
        unfold twKerVDPos; simp; ring
      have hsq1 : Real.sqrt τ.im ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hlt.le
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt τ.im * ‖T.twKerDPos lam μ τ z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)‖
          ≤ 1 * B := mul_le_mul hsq1 hbz (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    have hnorm : ‖T.adjMuPos lam μ f τ‖ ≤ B * V :=
      norm_setIntegral_le_of_norm_le_const hvol hb
    have hone : (1 : ℝ) ≤ Real.exp c * Real.exp (-(c * τ.im)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    have hC₂le : C₂ ≤ max C₁ C₂ + 1 := by linarith [le_max_right C₁ C₂]
    calc ‖T.adjMuPos lam μ f τ‖
        ≤ B * V * 1 := by rw [mul_one]; exact hnorm
      _ ≤ B * V * (Real.exp c * Real.exp (-(c * τ.im))) := by gcongr
      _ = C₂ * Real.exp (-(c * τ.im)) := by ring
      _ ≤ (max C₁ C₂ + 1) * Real.exp (-(c * τ.im)) := by gcongr

end TauTrack.ShimuraKohnen.TwistPosAllD.KDatumPos

/-! ## Part 2: `D`-th Fourier coefficient for every fundamental `D > 0` (including `D = 1`) -/

namespace TauTrack.ShimuraKohnen.AdjointPosAllD

open UpperHalfPlane hiding I
open TauCeti TauCeti.Multiquadratic CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm
open TauCeti.BinaryQuadraticForm (smul_a smul_b smul_c discrim_smul splitTriangularForm
  discrim_splitTriangularForm)
open TauTrack.S75.TwistFricke (chiD coe_frickeGL_smul)
open TauTrack.Siegel TauTrack.Siegel.PlusSpace
open TauTrack.Haberland (toC toC_apply planeIntegrand setIntegral_upperHalfPlane
  integrableOn_upperHalfPlane_iff)

export TwistPosAllD.KDatumPos (continuous_twKerDPos_prod continuous_twKerVDPos_prod
  liftDensityPos shkLiftPos adjMuPos integrableOn_adjMuPos continuous_adjMuPos
  adjMuPos_T adjMuPos_S adjMuPos_S_pow adjMuPos_odd_eq_zero
  shkLiftPos_T shkLiftPos_S shkLiftPos_smul integrableOn_liftDensityPos
  lift_adjoint_pos lift_adjoint_pos_conj_left
  exists_norm_adjMuPos_le_exp exists_adjMuPos_decay)

open TauTrack.ShimuraKohnen.TwistPosAllD

/-! ### Basic positivity helpers for `D > 0` (including `D = 1`) -/

private theorem natAbs_pos_of_pos {D : ℤ} (hDpos : 0 < D) : 0 < D.natAbs := by omega

theorem neZero_natAbs_of_pos {D : ℤ} (hDpos : 0 < D) : NeZero D.natAbs :=
  ⟨(natAbs_pos_of_pos hDpos).ne'⟩

private theorem int_natAbs_eq_of_pos {D : ℤ} (hDpos : 0 < D) : (D.natAbs : ℤ) = D :=
  Int.natAbs_of_nonneg hDpos.le

private theorem real_natAbs_eq_of_pos {D : ℤ} (hDpos : 0 < D) : (D.natAbs : ℝ) = (D : ℝ) := by
  rw [← Int.cast_natCast, int_natAbs_eq_of_pos hDpos]

private theorem complex_natAbs_eq_of_pos {D : ℤ} (hDpos : 0 < D) : (D.natAbs : ℂ) = (D : ℂ) := by
  rw [← Int.cast_natCast, int_natAbs_eq_of_pos hDpos]

/-! ### Stage (d1): the `u`-integral keeps the forms of discriminant `D²` -/

private noncomputable def termPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) : ℂ :=
  ((kdDPos D hD hDpos).W (muDPos D.natAbs) Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
    cexp (sgExp 0 (v / D.natAbs) z.re z.im 0 Q.a Q.b Q.c))

private theorem discrim_mod_four_natAbs_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {a b c : ℤ} (h : (kdDPos D hD hDpos).W (muDPos D.natAbs) a b c ≠ 0) :
    ∃ m : ℤ, b ^ 2 - 4 * a * c = 4 * (D.natAbs : ℤ) * m + (D.natAbs : ℤ) ^ 2 := by
  obtain ⟨m₁, hm₁⟩ := (kdDPos D hD hDpos).supp (muDPos D.natAbs) a b c h
  rw [kdDPos_t] at hm₁
  have hDt : (D.natAbs : ℤ) = D := int_natAbs_eq_of_pos hDpos
  have hdvd₁ : 4 * (D.natAbs : ℤ) ∣
      (b ^ 2 - 4 * a * c) - (D.natAbs : ℤ) * muDPos D.natAbs := by
    refine ⟨m₁, ?_⟩
    linear_combination hm₁
  have hdvd₂ : 4 * (D.natAbs : ℤ) ∣
      (D.natAbs : ℤ) ^ 2 - (D.natAbs : ℤ) * muDPos D.natAbs := by
    rw [hDt]
    exact dvd_four_D_sq_sub_muDPos hD hDpos
  obtain ⟨m, hm⟩ := dvd_sub hdvd₁ hdvd₂
  exact ⟨m, by linear_combination hm⟩

private theorem integral_kerTermPosAllD_u {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) (z : ℍ) (Q : BQF) :
    ∫ u in Ico (0 : ℝ) 1,
        ((kdDPos D hD hDpos).W (muDPos D.natAbs) Q.a Q.b Q.c : ℂ) *
          (qz z.re z.im Q.a Q.b Q.c ^ lam *
            cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / D.natAbs).re
              (((ptUV u hv : ℍ) : ℂ) / D.natAbs).im z.re z.im 0 Q.a Q.b Q.c)) *
          cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) =
      if Q.discrim = D ^ 2 then termPosAllD hD hDpos lam v Q z else 0 := by
  have htpos : 0 < D.natAbs := natAbs_pos_of_pos hDpos
  have htne : D.natAbs ≠ 0 := htpos.ne'
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr htne
  have hDt : (D.natAbs : ℤ) = D := int_natAbs_eq_of_pos hDpos
  have hDc : (D : ℂ) = (D.natAbs : ℂ) := (complex_natAbs_eq_of_pos hDpos).symm
  simp only [ptUV_div_natCast_re, ptUV_div_natCast_im, hDc]
  by_cases hW : (kdDPos D hD hDpos).W (muDPos D.natAbs) Q.a Q.b Q.c = 0
  · simp [hW, termPosAllD]
  obtain ⟨m, hm⟩ := discrim_mod_four_natAbs_pos hD hDpos hW
  have hmc : ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) =
      4 * (D.natAbs : ℂ) * m + (D.natAbs : ℂ) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ℂ) hm
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_add,
      Int.cast_natCast] using h
  have hpt : ∀ u : ℝ,
      ((kdDPos D hD hDpos).W (muDPos D.natAbs) Q.a Q.b Q.c : ℂ) *
        (qz z.re z.im Q.a Q.b Q.c ^ lam *
          cexp (sgExp (u / D.natAbs) (v / D.natAbs) z.re z.im 0 Q.a Q.b Q.c)) *
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) =
      termPosAllD hD hDpos lam v Q z * cexp (2 * π * I * (m : ℂ) * u) := by
    intro u
    rw [sgExp_u_div htne, termPosAllD, Complex.exp_add]
    have e : cexp (2 * π * I * u * (((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / (4 * (D.natAbs : ℂ)))) *
        cexp (-(2 * π * I * ((D.natAbs : ℂ) * (u : ℂ) / 4))) =
        cexp (2 * π * I * (m : ℂ) * u) := by
      rw [← Complex.exp_add, hmc]
      congr 1
      field_simp
      ring
    rw [← e]
    ring
  simp only [hpt]
  rw [integral_const_mul, TauTrack.Siegel.integral_Ico_exp_int]
  have hd : Q.discrim = D ^ 2 ↔ m = 0 := by
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim, ← hDt]
    have htZ : (0 : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast htpos
    constructor <;> intro h <;> nlinarith [h, hm, htZ]
  by_cases hDsq : Q.discrim = D ^ 2
  · rw [ite_eq_left hDsq, ite_eq_left (hd.mp hDsq), mul_one]
  · rw [ite_eq_right hDsq, ite_eq_right (fun h ↦ hDsq (hd.mpr h)), mul_zero]

private theorem continuous_twKerVDPos_ptUV (T : KDatumPos) (lam : ℕ) (μ : ℤ) {v : ℝ}
    (hv : 0 < v) :
    Continuous fun p : ℝ × ℍ ↦ T.twKerVDPos lam μ (ptUV p.1 hv) p.2 := by
  have h := (T.continuous_twKerVDPos_prod lam μ).comp
    (((continuous_ptUV hv).comp continuous_fst).prodMk (continuous_snd (X := ℝ) (Y := ℍ)))
  exact h

private theorem continuous_kerTermPos_ptUV (T : KDatumPos) (lam : ℕ) (μ : ℤ) {v : ℝ}
    (hv : 0 < v) (z : ℍ) (Q : BQF) :
    Continuous fun u : ℝ ↦ (T.W μ Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / T.t).re
        (((ptUV u hv : ℍ) : ℂ) / T.t).im z.re z.im 0 Q.a Q.b Q.c)) := by
  have h := (T.continuous_kerTermPos lam μ Q).comp
    ((continuous_ptUV hv).prodMk (continuous_const (y := z)))
  exact h

/-- **Stage (d1) for every fundamental `D > 0` (including `D = 1`)**: for `v > 0`,
`∫₀¹ (Φ*_D f)_{μ_D}(u + iv) e(−Du/4) du = √v ∫_{𝒟ᵒ} (Σ_{Δ(Q) = D²} termPosAllD) f(z) y^{2λ} dμ`. -/
private theorem adjFourierPosAllD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} {k : ℤ} (hk : 0 ≤ k) (f : CuspForm 𝒮ℒ k) {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1,
        (kdDPos D hD hDpos).adjMuPos lam (muDPos D.natAbs) f (ptUV u hv) *
          cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) =
      (Real.sqrt v : ℂ) * ∫ z in ModularGroup.fdo,
        (∑' Q : BQF, if Q.discrim = D ^ 2 then termPosAllD hD hDpos lam v Q z else 0) *
          f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hmeas := ModularGroup.isOpen_fdo.measurableSet
  have : IsFiniteMeasure (volume.restrict ModularGroup.fdo) :=
    isFiniteMeasure_restrict.mpr volume_fdo_ne_top
  have : IsFiniteMeasure (volume.restrict (Ico (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk f
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have hvt : 0 < v / D.natAbs := div_pos hv htpos
  have hτt : ∀ u : ℝ, v / D.natAbs ≤ (((ptUV u hv : ℍ) : ℂ) / (kdDPos D hD hDpos).t).im :=
    fun u ↦ by rw [kdDPos_t, ptUV_div_natCast_im]
  have hnE : ∀ u : ℝ,
      ‖cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4)))‖ = 1 := fun u ↦ by
    rw [Complex.norm_exp]
    have : (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))).re = 0 := by
      have e : -(2 * π * I * ((D : ℂ) * (u : ℂ) / 4)) =
          (((-(π * (D : ℝ) * u / 2) : ℝ) : ℂ)) * I := by
        push_cast; ring
      rw [e]; simp
    rw [this, Real.exp_zero]
  set F : ℝ → ℍ → ℂ := fun u z ↦
    (kdDPos D hD hDpos).twKerVDPos lam (muDPos D.natAbs) (ptUV u hv) z * f z *
      ((z.im ^ (2 * lam) : ℝ) : ℂ) * cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have hK := continuous_twKerVDPos_ptUV (kdDPos D hD hDpos) lam (muDPos D.natAbs) hv
    have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
    have he : Continuous fun u : ℝ ↦
        cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) := by fun_prop
    exact ((hK.mul ((continuous_cuspForm f).comp continuous_snd)).mul
      (hw.comp continuous_snd)).mul (he.comp continuous_fst)
  set K₁ := (lam.factorial : ℝ) * Real.exp (4 / (π * (v / D.natAbs))) *
    (12 + 488 / (π * (v / D.natAbs))) ^ 3 * Cf *
    ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))
  have hFb : ∀ u : ℝ, ∀ z ∈ ModularGroup.fdo, ‖F u z‖ ≤ Real.sqrt v * K₁ := by
    intro u z hz
    obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
    have hK := (kdDPos D hD hDpos).norm_twKerDPos_le_kerCv lam (muDPos D.natAbs) hvt (hτt u) hx hy
    have hb := kerCv_mul_norm_le f lam hvt hCf0 hCf hy
    have hy0 := z.im_pos
    simp only [hF]
    rw [norm_mul, norm_mul, norm_mul, hnE, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    unfold KDatumPos.twKerVDPos
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), coe_ptUV_im]
    have hs := Real.sqrt_nonneg v
    calc Real.sqrt v * ‖(kdDPos D hD hDpos).twKerDPos lam (muDPos D.natAbs) (↑(ptUV u hv)) z‖ *
          ‖f z‖ * z.im ^ (2 * lam)
        ≤ Real.sqrt v * kerCv (v / D.natAbs) lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by gcongr
      _ = Real.sqrt v * (kerCv (v / D.natAbs) lam z.im * ‖f z‖ * z.im ^ (2 * lam)) := by ring
      _ ≤ Real.sqrt v * K₁ := by gcongr
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict ModularGroup.fdo)) := by
    refine Integrable.of_bound hFc.aestronglyMeasurable (Real.sqrt v * K₁) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod hmeas)] with p hp
    exact hFb p.1 p.2 hp.2
  have hL : ∀ u : ℝ, (kdDPos D hD hDpos).adjMuPos lam (muDPos D.natAbs) f (ptUV u hv) *
      cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) =
      ∫ z in ModularGroup.fdo, F u z :=
    fun u ↦ (integral_mul_const _ _).symm
  simp only [hL]
  rw [integral_integral_swap hint, ← integral_const_mul]
  refine setIntegral_congr_fun hmeas fun z hz ↦ ?_
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  set T : BQF → ℝ → ℂ := fun Q u ↦
    ((kdDPos D hD hDpos).W (muDPos D.natAbs) Q.a Q.b Q.c : ℂ) * (qz z.re z.im Q.a Q.b Q.c ^ lam *
      cexp (sgExp (((ptUV u hv : ℍ) : ℂ) / D.natAbs).re
        (((ptUV u hv : ℍ) : ℂ) / D.natAbs).im z.re z.im 0 Q.a Q.b Q.c)) *
      cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) with hT
  have hFT : ∀ u, F u z = ((Real.sqrt v : ℂ) * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ))) *
      ∑' Q : BQF, T Q u := by
    intro u
    simp only [hF, hT]
    rw [tsum_mul_right]
    have ht := (kdDPos D hD hDpos).twKerDPos_eq_tsum (ptUV u hv).im_pos z lam (muDPos D.natAbs)
    rw [kdDPos_t] at ht
    rw [← ht]
    unfold KDatumPos.twKerVDPos
    rw [coe_ptUV_im]
    ring
  set M := 14 + 5 * z.im ^ 2
  have hMK : majK z ≤ M := majK_le hx hy
  have hδ : 0 < π * (v / D.natAbs) / (4 * M) := by positivity
  set maj : BQF → ℝ := fun Q ↦ (lam.factorial : ℝ) *
    (Real.exp ((0 + 1) ^ 2 / (π * (v / D.natAbs) * (1 / 2) ^ 2)) *
      Real.exp (-(π * (v / D.natAbs) / (4 * M)) *
        ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) with hmaj
  have hmajs : Summable maj := ((summable_gauss3 hδ).mul_left _).mul_left _
  have hTb : ∀ Q u, ‖T Q u‖ ≤ maj Q := by
    intro Q u
    simp only [hT]
    rw [norm_mul, hnE, mul_one, norm_mul]
    have hW : ‖((kdDPos D hD hDpos).W (muDPos D.natAbs) Q.a Q.b Q.c : ℂ)‖ ≤ 1 :=
      (kdDPos D hD hDpos).norm_W_le _ _ _ _
    have hb := norm_qz_pow_mul_le (τ := ((ptUV u hv : ℍ) : ℂ) / D.natAbs) (z := z) (w := 0)
      (S := 0) hvt (by norm_num : (0 : ℝ) < 1 / 2)
      ⟨by rw [ptUV_div_natCast_im], hy, hMK, by simp⟩ lam Q
    exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  have hTc : ∀ Q, Continuous (T Q) := by
    intro Q
    have h1 := continuous_kerTermPos_ptUV (kdDPos D hD hDpos) lam (muDPos D.natAbs) hv z Q
    rw [kdDPos_t] at h1
    have he : Continuous fun u : ℝ ↦
        cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) := by fun_prop
    exact h1.mul he
  have hTi : ∀ Q, Integrable (T Q) (volume.restrict (Ico (0 : ℝ) 1)) := fun Q ↦
    ((hTc Q).integrableOn_Icc (a := 0) (b := 1)).mono_set Ico_subset_Icc_self
  have hTs : Summable fun Q ↦ ∫ u in Ico (0 : ℝ) 1, ‖T Q u‖ := by
    refine Summable.of_nonneg_of_le (fun Q ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun Q ↦ ?_) hmajs
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico (0 : ℝ) 1)
      (f := fun u ↦ ‖T Q u‖) (C := maj Q) (by simp) fun u _ ↦ by
        rw [norm_norm]; exact hTb Q u
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h
    simpa using h
  simp only [hFT]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hTi hTs]
  simp only [hT, integral_kerTermPosAllD_u]
  ring

/-! ### Stage (d2): the forms of discriminant `D²` and the unfolding (including `D = 1`) -/

private theorem wPosAllD_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (μ : ℤ) (γ : SL(2, ℤ)) (Q : BQF) :
    (kdDPos D hD hDpos).W μ (γ • Q).a (γ • Q).b (γ • Q).c =
      (kdDPos D hD hDpos).W μ Q.a Q.b Q.c := by
  change (posFundData hD hDpos).wOfData μ (γ • Q).a (γ • Q).b (γ • Q).c =
    (posFundData hD hDpos).wOfData μ Q.a Q.b Q.c
  unfold PosFundData.wOfData
  have hdisc : (γ • Q).b ^ 2 - 4 * (γ • Q).a * (γ • Q).c = Q.b ^ 2 - 4 * Q.a * Q.c := by
    have h := discrim_smul γ Q
    simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using h
  rw [hdisc]
  split_ifs
  · exact binaryFormGenusChar_smul (posFundData hD hDpos).s γ Q
  · rfl

private theorem termPosAllD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) (v : ℝ) (Q : BQF) (z : ℍ) :
    termPosAllD hD hDpos lam v Q z =
      ((kdDPos D hD hDpos).W (muDPos D.natAbs) Q.a Q.b Q.c : ℂ) *
        ((evalC Q z / (z.im : ℂ) ^ 2) ^ lam *
          cexp (((-(π * (v / D.natAbs) * (Q.discrim + 2 * hypR Q z ^ 2) / 2)) : ℝ) : ℂ)) := by
  rw [termPosAllD, qz_eq_evalC]
  congr 3
  rw [sgExp, hypR, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  push_cast
  field_simp
  ring

private theorem termPosAllD_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) (v : ℝ) (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) :
    termPosAllD hD hDpos lam v (γ • Q) (γ • z) =
      conj (jF γ z) ^ (2 * lam) * termPosAllD hD hDpos lam v Q z := by
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have he : evalC (γ • Q) (γ • z : ℍ) = evalC Q z / jF γ z ^ 2 := by
    rw [← evalC_smul γ z Q, mul_div_cancel_right₀ _ (pow_ne_zero 2 hj)]
  have hq : evalC (γ • Q) (γ • z : ℍ) / (((γ • z : ℍ).im : ℝ) : ℂ) ^ 2 =
      conj (jF γ z) ^ 2 * (evalC Q z / (z.im : ℂ) ^ 2) := by
    rw [he, im_smul_eq]
    field_simp
  rw [termPosAllD_eq, termPosAllD_eq, wPosAllD_smul, discrim_smul, hypR_smul, hq, mul_pow,
    ← pow_mul, mul_comm 2 lam]
  ring

private noncomputable def integrandPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (Q : BQF) (z : ℍ) : ℂ :=
  termPosAllD hD hDpos lam v Q z * f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)

private theorem integrandPosAllD_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (v : ℝ)
    (γ : SL(2, ℤ)) (Q : BQF) (z : ℍ) :
    integrandPosAllD hD hDpos lam v f (γ • Q) (γ • z) =
      integrandPosAllD hD hDpos lam v f Q z := by
  subst hk
  have hj := jF_ne_zero γ z
  have hjc : conj (jF γ z) ≠ 0 := (map_ne_zero _).mpr hj
  have hp : jF γ z ^ ((2 : ℤ) * lam) = jF γ z ^ (2 * lam) := by
    rw [show ((2 : ℤ) * lam) = ((2 * lam : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [integrandPosAllD, integrandPosAllD, termPosAllD_smul, cuspForm_smul, hp]
  have hI : ((((γ • z : ℍ).im ^ (2 * lam) : ℝ)) : ℂ) =
      ((z.im ^ (2 * lam) : ℝ) : ℂ) / (jF γ z * conj (jF γ z)) ^ (2 * lam) := by
    push_cast
    rw [im_smul_eq, div_pow]
  rw [hI]
  field_simp
  rw [mul_pow]
  ring

theorem orbitAllD_injective_pos {D : ℤ} (hDpos : 0 < D) :
    Function.Injective (orbitAllD D) := by
  have htpos : (0 : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  rintro ⟨g, c⟩ ⟨g', c'⟩ h
  simp only [orbitAllD] at h
  have h1 : (g'.out * g.out⁻¹) • splitTriangularForm (D.natAbs : ℤ) (c : ℕ) =
      splitTriangularForm (D.natAbs : ℤ) (c' : ℕ) := by
    rw [mul_smul, h, smul_inv_smul]
  have hdvd := (TauCeti.BinaryQuadraticForm.exists_smul_splitTriangularForm_eq_iff
    (D.natAbs : ℤ) _ _).mp ⟨_, h1⟩
  have hcc : c = c' := by
    obtain ⟨m, hm⟩ := hdvd
    have hc : ((c : ℕ) : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast c.isLt
    have hc' : ((c' : ℕ) : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast c'.isLt
    have hm1 : m < 1 := by nlinarith
    have hm2 : -1 < m := by nlinarith
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    apply Fin.ext
    omega
  subst hcc
  have h2 := (TauCeti.BinaryQuadraticForm.smul_splitTriangularForm_eq_self_iff
    htpos.ne' _).mp h1
  have hc : g.out⁻¹ * g'.out ∈ Subgroup.center SL(2, ℤ) := by
    rw [Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    rcases h2 with h2 | h2
    · left
      rw [mul_inv_eq_one] at h2
      rw [h2, inv_mul_cancel]
    · right
      have : g'.out = -g.out := by
        rw [mul_inv_eq_iff_eq_mul] at h2
        rw [h2, neg_mul, one_mul]
      rw [this, mul_neg, inv_mul_cancel]
  have hgg : g = g' := by
    rw [← QuotientGroup.out_eq' g, ← QuotientGroup.out_eq' g']
    exact QuotientGroup.eq.mpr hc
  rw [hgg]

theorem orbitAllD_surjective_pos {D : ℤ} (hDpos : 0 < D)
    {Q : BQF} (hQ : Q.discrim = D ^ 2) :
    ∃ p, orbitAllD D p = Q := by
  have hDt : (D.natAbs : ℤ) = D := int_natAbs_eq_of_pos hDpos
  have htpos : (0 : ℤ) < (D.natAbs : ℤ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have hQ' : Q.discrim = (D.natAbs : ℤ) ^ 2 := by rw [hDt]; exact hQ
  obtain ⟨γ, c, hc0, hcD, hγ⟩ :=
    TauCeti.BinaryQuadraticForm.exists_smul_eq_splitTriangularForm_of_discrim_eq_sq Q
      (s := (D.natAbs : ℤ)) htpos.ne' hQ'
  have hcD' : c < (D.natAbs : ℤ) := by simpa [abs_of_pos htpos] using hcD
  refine ⟨((γ : PSL(2, ℤ)), ⟨c.toNat, by omega⟩), ?_⟩
  obtain ⟨z, hz, hout⟩ : ∃ z ∈ Subgroup.center SL(2, ℤ),
      ((γ : PSL(2, ℤ)).out : SL(2, ℤ)) = γ * z := by
    have h := QuotientGroup.mk_out_eq_mul (Subgroup.center SL(2, ℤ)) γ
    obtain ⟨⟨z, hz⟩, hz'⟩ := h
    exact ⟨z, hz, hz'⟩
  simp only [orbitAllD]
  have hcn : (((c.toNat : ℕ) : ℤ)) = c := Int.toNat_of_nonneg hc0
  rw [hout, hcn, ← hγ,
    mul_inv_rev, mul_smul, inv_smul_smul, center_smul_form (Subgroup.inv_mem _ hz)]

/-- **The classes of discriminant `D²`** for every `D > 0` (including `D = 1`):
`PSL₂(ℤ) × Fin D.natAbs ≃ {Q : Δ(Q) = D²}`. -/
noncomputable def orbitPosAllDEquiv {D : ℤ} (hDpos : 0 < D) :
    PSL(2, ℤ) × Fin D.natAbs ≃ {Q : BQF // Q.discrim = D ^ 2} :=
  Equiv.ofBijective
    (fun p ↦ ⟨orbitAllD D p, by rw [discrim_orbitAllD, int_natAbs_eq_of_pos hDpos]⟩)
    ⟨fun _ _ h ↦ orbitAllD_injective_pos hDpos (congrArg Subtype.val h),
      fun Q ↦ (orbitAllD_surjective_pos hDpos Q.2).imp fun _ hp ↦ Subtype.ext hp⟩

private theorem tsum_discrim_sq_eq_pos {D : ℤ} (hDpos : 0 < D) (φ : BQF → ℂ) :
    ∑' Q : BQF, (if Q.discrim = D ^ 2 then φ Q else 0) =
      ∑' p : PSL(2, ℤ) × Fin D.natAbs, φ (orbitAllD D p) := by
  have h1 : ∑' Q : BQF, (if Q.discrim = D ^ 2 then φ Q else 0) =
      ∑' Q : {Q : BQF // Q.discrim = D ^ 2}, φ Q := by
    rw [show (∑' Q : {Q : BQF // Q.discrim = D ^ 2}, φ Q) =
      ∑' Q : ({Q : BQF | Q.discrim = D ^ 2} : Set BQF), φ Q from rfl, tsum_subtype]
    exact tsum_congr fun Q ↦ by simp [Set.indicator_apply]
  rw [h1, ← (orbitPosAllDEquiv hDpos).tsum_eq]
  rfl

private theorem tsum_orbitAllD_le_pos {D : ℤ} (hDpos : 0 < D) (φ : BQF → ENNReal) :
    ∑' p : PSL(2, ℤ) × Fin D.natAbs, φ (orbitAllD D p) ≤ ∑' Q : BQF, φ Q :=
  tsum_comp_le_tsum_of_injective (orbitAllD_injective_pos hDpos) φ

private theorem norm_termPosAllD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) {z : ℍ} {y₀ M : ℝ} (hy₀ : 0 < y₀)
    (hy : y₀ ≤ z.im) (hM : majK z ≤ M) (Q : BQF) :
    ‖termPosAllD hD hDpos lam v Q z‖ ≤ lam.factorial *
      (Real.exp ((0 + 1) ^ 2 / (π * (v / D.natAbs) * y₀ ^ 2)) *
        Real.exp (-(π * (v / D.natAbs) / (4 * M)) *
          ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have hvt : 0 < v / D.natAbs := div_pos hv htpos
  have hb := norm_qz_pow_mul_le (τ := ((v / D.natAbs : ℝ) : ℂ) * I) (z := z) (w := 0) (S := 0)
    hvt hy₀ ⟨by simp, hy, hM, by simp⟩ lam Q
  have hre : (((v / D.natAbs : ℝ) : ℂ) * I).re = 0 := by simp
  have him : (((v / D.natAbs : ℝ) : ℂ) * I).im = v / D.natAbs := by simp
  rw [hre, him] at hb
  have hW : ‖((kdDPos D hD hDpos).W (muDPos D.natAbs) Q.a Q.b Q.c : ℂ)‖ ≤ 1 :=
    (kdDPos D hD hDpos).norm_W_le _ _ _ _
  rw [termPosAllD, norm_mul]
  exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

private theorem summable_norm_termPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) (z : ℍ) :
    Summable fun Q : BQF ↦ ‖termPosAllD hD hDpos lam v Q z‖ := by
  have hM := majK_pos z
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have hδ : 0 < π * (v / D.natAbs) / (4 * majK z) := by positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_termPosAllD_le hD hDpos lam hv z.im_pos le_rfl le_rfl)
    (((summable_gauss3 hδ).mul_left _).mul_left _)

private theorem tsum_norm_termPosAllD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) {z : ℍ} (hx : |z.re| ≤ 1 / 2) (hy : 1 / 2 ≤ z.im) :
    ∑' Q : BQF, ‖termPosAllD hD hDpos lam v Q z‖ ≤ kerCv (v / D.natAbs) lam z.im := by
  set M := 14 + 5 * z.im ^ 2
  have hM : 0 < M := by positivity
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have hvt : 0 < v / D.natAbs := div_pos hv htpos
  have hδ : 0 < π * (v / D.natAbs) / (4 * M) := by positivity
  have hmaj := norm_termPosAllD_le hD hDpos lam hv (by norm_num : (0 : ℝ) < 1 / 2) hy
    (majK_le hx hy) (M := M)
  refine (Summable.tsum_le_tsum hmaj (summable_norm_termPosAllD hD hDpos lam hv z)
    (((summable_gauss3 hδ).mul_left _).mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_mul_left]
  have hg := tsum_gauss3_le hδ
  unfold kerCv
  have e1 : (0 + 1) ^ 2 / (π * (v / D.natAbs) * (1 / 2) ^ 2) = 4 / (π * (v / D.natAbs)) := by
    field_simp; norm_num
  have e2 : 2 / (π * (v / D.natAbs) / (4 * M)) = 8 * M / (π * (v / D.natAbs)) := by
    field_simp; ring
  rw [e1]
  rw [e2] at hg
  gcongr

private theorem continuous_termPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) (Q : BQF) :
    Continuous fun z : ℍ ↦ termPosAllD hD hDpos lam v Q z := by
  have h := ((kdDPos D hD hDpos).continuous_kerTermPos lam (muDPos D.natAbs) Q).comp
    ((continuous_const (y := ptUV 0 hv)).prodMk (continuous_id (X := ℍ)))
  convert h using 1
  funext z
  simp only [Function.comp_apply, termPosAllD, kdDPos_t, ptUV_div_natCast_re, ptUV_div_natCast_im,
    zero_div, id_eq]

private theorem continuous_integrandPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) {v : ℝ} (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k) (Q : BQF) :
    Continuous fun z : ℍ ↦ integrandPosAllD hD hDpos lam v f Q z := by
  have hw : Continuous fun z : ℍ ↦ ((z.im ^ (2 * lam) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow _)
  exact ((continuous_termPosAllD hD hDpos lam hv Q).mul (continuous_cuspForm f)).mul hw

private noncomputable def unfoldPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (lam : ℕ) (v : ℝ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ c : Fin D.natAbs,
    integrandPosAllD hD hDpos lam v f (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)) z

private theorem integrandPosAllD_psl_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k)
    (g : PSL(2, ℤ)) (c : Fin D.natAbs) (z : ℍ) :
    integrandPosAllD hD hDpos lam v f (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)) (g • z) =
      integrandPosAllD hD hDpos lam v f (orbitAllD D (g, c)) z := by
  rw [psl_smul_eq_out, orbitAllD]
  conv_lhs =>
    rw [← smul_inv_smul (g.out : SL(2, ℤ)) (splitTriangularForm (D.natAbs : ℤ) (c : ℕ))]
  exact integrandPosAllD_smul hD hDpos hk f v _ _ z

private theorem integrandPosAllD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} {v : ℝ} (f : ℍ → ℂ) (Q : BQF) (z : ℍ) :
    integrandPosAllD hD hDpos lam v f Q z =
      termPosAllD hD hDpos lam v Q z * (f z * ((z.im ^ (2 * lam) : ℝ) : ℂ)) := by
  rw [integrandPosAllD, mul_assoc]

private theorem tsum_unfoldPosAllD_smul {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (f : CuspForm 𝒮ℒ k) (hv : 0 < v)
    (z : ℍ) :
    ∑' g : PSL(2, ℤ), unfoldPosAllD hD hDpos lam v f (g • z) =
      (∑' Q : BQF, if Q.discrim = D ^ 2 then termPosAllD hD hDpos lam v Q z else 0) *
        f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) := by
  have hs : Summable fun p : PSL(2, ℤ) × Fin D.natAbs ↦
      integrandPosAllD hD hDpos lam v f (orbitAllD D p) z := by
    simp only [integrandPosAllD_eq]
    exact (((summable_norm_termPosAllD hD hDpos lam hv z).of_norm).comp_injective
      (orbitAllD_injective_pos hDpos)).mul_right _
  simp only [unfoldPosAllD, integrandPosAllD_psl_smul hD hDpos hk f]
  have h1 : ∑' g : PSL(2, ℤ), ∑ c : Fin D.natAbs,
        integrandPosAllD hD hDpos lam v f (orbitAllD D (g, c)) z =
      ∑' p : PSL(2, ℤ) × Fin D.natAbs,
        integrandPosAllD hD hDpos lam v f (orbitAllD D p) z := by
    rw [hs.tsum_prod' fun g ↦ (hs.comp_injective (Prod.mk_right_injective g))]
    exact tsum_congr fun g ↦ (tsum_fintype _).symm
  rw [h1, mul_assoc, tsum_discrim_sq_eq_pos hDpos]
  simp only [integrandPosAllD_eq]
  rw [tsum_mul_right]

private theorem tsum_enorm_integrandPosAllD_le {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) {lam : ℕ} {v : ℝ} {k : ℤ} (f : CuspForm 𝒮ℒ k) (hv : 0 < v)
    {Cf : ℝ} (hCf0 : 0 ≤ Cf)
    (hCf : ∀ z : ℍ, 1 / 2 ≤ z.im → ‖f z‖ ≤ Cf * Real.exp (-(2 * π * z.im)))
    {z : ℍ} (hz : z ∈ ModularGroup.fdo) :
    ∑' Q : BQF, ‖integrandPosAllD hD hDpos lam v f Q z‖ₑ ≤ ENNReal.ofReal
      (lam.factorial * Real.exp (4 / (π * (v / D.natAbs))) *
        (12 + 488 / (π * (v / D.natAbs))) ^ 3 * Cf *
        ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
  obtain ⟨hx, hy⟩ := mem_fdo_bounds hz
  have hy0 := z.im_pos
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have hvt : 0 < v / D.natAbs := div_pos hv htpos
  have hs := summable_norm_termPosAllD hD hDpos lam hv z
  have hnorm : ∀ Q, ‖integrandPosAllD hD hDpos lam v f Q z‖ =
      ‖termPosAllD hD hDpos lam v Q z‖ * (‖f z‖ * z.im ^ (2 * lam)) := fun Q ↦ by
    rw [integrandPosAllD_eq, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hs' : Summable fun Q ↦ ‖integrandPosAllD hD hDpos lam v f Q z‖ := by
    simp only [hnorm]; exact hs.mul_right _
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs']
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [hnorm]
  rw [tsum_mul_right]
  have h1 := tsum_norm_termPosAllD_le hD hDpos lam hv hx hy
  have h2 := kerCv_mul_norm_le f lam hvt hCf0 hCf hy
  calc (∑' Q : BQF, ‖termPosAllD hD hDpos lam v Q z‖) * (‖f z‖ * z.im ^ (2 * lam))
      ≤ kerCv (v / D.natAbs) lam z.im * (‖f z‖ * z.im ^ (2 * lam)) := by gcongr
    _ = kerCv (v / D.natAbs) lam z.im * ‖f z‖ * z.im ^ (2 * lam) := by ring
    _ ≤ _ := h2

private theorem lintegral_unfoldPosAllD_lt_top {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    ∫⁻ z, ∑ c : Fin D.natAbs,
      ‖integrandPosAllD hD hDpos lam v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)) z‖ₑ < ⊤ := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_norm_cuspForm_le_exp hk0 f
  have hmeas : ∀ Q, Measurable fun z ↦ ‖integrandPosAllD hD hDpos lam v f Q z‖ₑ := fun Q ↦
    (continuous_integrandPosAllD hD hDpos lam hv f Q).measurable.eNorm
  rw [ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum'']
  simp only [integrandPosAllD_psl_smul hD hDpos hk f]
  rw [← lintegral_tsum fun g ↦ (Finset.measurable_sum _ fun c _ ↦
    (hmeas (orbitAllD D (g, c)))).aemeasurable]
  have hpt : ∀ z ∈ ModularGroup.fdo, ∑' g : PSL(2, ℤ), ∑ c : Fin D.natAbs,
      ‖integrandPosAllD hD hDpos lam v f (orbitAllD D (g, c)) z‖ₑ ≤ ENNReal.ofReal
        (lam.factorial * Real.exp (4 / (π * (v / D.natAbs))) *
          (12 + 488 / (π * (v / D.natAbs))) ^ 3 * Cf *
          ((2 * lam + 6).factorial / (2 * π) ^ (2 * lam + 6))) := by
    intro z hz
    have e : ∑' g : PSL(2, ℤ), ∑ c : Fin D.natAbs,
          ‖integrandPosAllD hD hDpos lam v f (orbitAllD D (g, c)) z‖ₑ =
        ∑' p : PSL(2, ℤ) × Fin D.natAbs,
          ‖integrandPosAllD hD hDpos lam v f (orbitAllD D p) z‖ₑ := by
      rw [tsum_prod']
      exact tsum_congr fun g ↦ (tsum_fintype _).symm
    rw [e]
    exact (tsum_orbitAllD_le_pos hDpos fun Q ↦ ‖integrandPosAllD hD hDpos lam v f Q z‖ₑ).trans
      (tsum_enorm_integrandPosAllD_le hD hDpos f hv hCf0 hCf hz)
  refine (setLIntegral_mono' ModularGroup.isOpen_fdo.measurableSet hpt).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_fdo_ne_top.lt_top

private theorem continuous_unfoldPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} {v : ℝ} (hv : 0 < v) {k : ℤ} (f : CuspForm 𝒮ℒ k) :
    Continuous (unfoldPosAllD hD hDpos lam v f) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_integrandPosAllD hD hDpos lam hv f _

private theorem integrable_integrandPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) (c : Fin D.natAbs) :
    Integrable (integrandPosAllD hD hDpos lam v f
      (splitTriangularForm (D.natAbs : ℤ) (c : ℕ))) := by
  refine ⟨(continuous_integrandPosAllD hD hDpos lam hv f _).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_)
    (lintegral_unfoldPosAllD_lt_top hD hDpos hk hk0 f hv)
  exact Finset.single_le_sum
    (f := fun c : Fin D.natAbs ↦
      ‖integrandPosAllD hD hDpos lam v f (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)) z‖ₑ)
    (fun _ _ ↦ zero_le) (Finset.mem_univ c)

private theorem integrable_unfoldPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    Integrable (unfoldPosAllD hD hDpos lam v f) :=
  integrable_finsetSum _ fun c _ ↦ integrable_integrandPosAllD hD hDpos hk hk0 f hv c

/-- **Stage (d2) for every fundamental `D > 0` (including `D = 1`)**:
`∫_{𝒟ᵒ} Σ_{Δ(Q) = D²} termPosAllD f y^{2λ} = ∫_ℍ unfoldPosAllD`. -/
private theorem integral_fdo_discrim_sq_eq_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D)
    {lam : ℕ} {v : ℝ} {k : ℤ} (hk : k = 2 * lam) (hk0 : 0 ≤ k)
    (f : CuspForm 𝒮ℒ k) (hv : 0 < v) :
    ∫ z in ModularGroup.fdo,
        (∑' Q : BQF, if Q.discrim = D ^ 2 then termPosAllD hD hDpos lam v Q z else 0) *
          f z * ((z.im ^ (2 * lam) : ℝ) : ℂ) =
      ∫ z, unfoldPosAllD hD hDpos lam v f z := by
  have hint := integrable_unfoldPosAllD hD hDpos hk hk0 f hv
  have hcont := continuous_unfoldPosAllD hD hDpos (lam := lam) hv f
  rw [ModularGroup.isFundamentalDomain_fdo.integral_eq_tsum'' _ hint]
  have hfin : ∑' g : PSL(2, ℤ),
      ∫⁻ z in ModularGroup.fdo, ‖unfoldPosAllD hD hDpos lam v f (g • z)‖ₑ ≠ ⊤ := by
    rw [← ModularGroup.isFundamentalDomain_fdo.lintegral_eq_tsum''
      fun z ↦ ‖unfoldPosAllD hD hDpos lam v f z‖ₑ]
    exact hint.2.ne
  rw [← integral_tsum (f := fun g z ↦ unfoldPosAllD hD hDpos lam v f (g • z))
    (fun g ↦ (hcont.measurable.comp (measurable_const_smul g)).aestronglyMeasurable) hfin]
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun z _ ↦ ?_
  exact (tsum_unfoldPosAllD_smul hD hDpos hk f hv z).symm

/-! ### Stage (d3a): the ray integral of `f ⊗ χ_D` at level `D²` (including `D = 1`) -/

/-- For every fundamental `D > 0` (including `D = 1`), `χ_D(−1) = +1`. -/
theorem chiD_neg_one_of_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] : chiD hD (-1) = 1 := by
  rw [chiD_neg_one, Int.sign_eq_one_of_pos hDpos, Int.cast_one]

/-- Fricke transformation of `f ⊗ χ_D` for `D > 0` (including `D = 1`): eigenvalue `+1`. -/
theorem twistOne_chiD_fricke_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    twistOne (chiD hD) f (frickeGL ℝ (D.natAbs ^ 2) • z) =
      ((D.natAbs : ℂ) * z) ^ k * twistOne (chiD hD) f z := by
  have h := twistOne_fricke_apply (ψ := chiD hD) (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) f z
  rw [chiD_neg_one_of_pos hD hDpos, one_mul] at h
  exact h

private theorem norm_twistOne_chiD_eq_fricke_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) [NeZero D.natAbs] {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) (w : ℍ) :
    ‖twistOne (chiD hD) f w‖ = ((D.natAbs : ℝ) * ‖(w : ℂ)‖)⁻¹ ^ k *
      ‖twistOne (chiD hD) f (frickeGL ℝ (D.natAbs ^ 2) • w)‖ := by
  have hw : w = frickeGL ℝ (D.natAbs ^ 2) • (frickeGL ℝ (D.natAbs ^ 2) • w) :=
    (frickeGL_smul_frickeGL_smul _ w).symm
  have hw0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  have hn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  have ht0 : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  conv_lhs => rw [hw, twistOne_chiD_fricke_pos hD hDpos f]
  rw [norm_mul, norm_pow, norm_mul, coe_fricke_Dsq, norm_div, norm_neg, norm_one,
    norm_mul, norm_pow, Complex.norm_natCast]
  congr 1
  congr 1
  field_simp

private theorem im_frickeGL_Dsq_smul_pos {D : ℤ} (hDpos : 0 < D) [NeZero D.natAbs] (w : ℍ) :
    (frickeGL ℝ (D.natAbs ^ 2) • w).im =
      w.im / ((D.natAbs : ℝ) ^ 2 * ‖(w : ℂ)‖ ^ 2) := by
  rw [← UpperHalfPlane.coe_im, coe_fricke_Dsq]
  have hw0 : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
  have hn : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw0
  have ht0 : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have hD2 : ((D.natAbs : ℂ) ^ 2) = ((((D.natAbs : ℝ) ^ 2 : ℝ)) : ℂ) := by push_cast; ring
  rw [hD2, div_im, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  simp only [neg_re, neg_im, one_re, one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp
  simp only [zero_mul, neg_zero, zero_sub, neg_neg, UpperHalfPlane.coe_im]

private theorem exists_rayFD_bound_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Ioi 0) ∧ ∀ y ∈ Ioi (0 : ℝ),
      ∀ w ∈ Metric.ball w₀ (w₀.im / 2),
        ‖(y : ℂ) ^ n * w ^ (n + 1) * twistFCAllD hD f (y * w)‖ ≤ bound y := by
  set t : ℝ := (D.natAbs : ℝ) with ht
  have ht0 : 0 < t := Nat.cast_pos.mpr (natAbs_pos_of_pos hDpos)
  set δ := w₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set R := ‖w₀‖ + δ with hR
  have hR0 : 0 < R := by positivity
  set A := δ / (t * R) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_exp_of_le_im (twistOne (chiD hD) f) (n := n)
    (by push_cast; ring) hA0
  set ε := 2 * π * δ / (t ^ 2 * R ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  set Y := 1 / (t * R) with hY
  set K := (t * δ)⁻¹ ^ (2 * n + 2) * ((n + 2).factorial / ε ^ (n + 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun y ↦ R ^ (n + 1) * C * (y ^ n * Real.exp (-(2 * π * δ * y)) +
      K * (Iic Y).indicator (fun _ : ℝ ↦ (1 : ℝ)) y), ?_, ?_⟩
  · have h1 := integrableOn_pow_mul_exp_neg_nat n (c := 2 * π * δ) (by positivity)
    have hI : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 Y) :=
      continuous_const.integrableOn_Icc
    have h2 : IntegrableOn ((Iic Y).indicator fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic]
      exact hI.mono_set fun y hy ↦ ⟨hy.2.le, hy.1⟩
    exact (h1.add (h2.const_mul K)).const_mul (R ^ (n + 1) * C)
  · intro y hy w hw
    dsimp only
    have hy0 : 0 < y := hy
    have hd : ‖w - w₀‖ < δ := by rwa [Metric.mem_ball, Complex.dist_eq] at hw
    have hwim : δ < w.im := by
      have h1 := (abs_le.mp (Complex.abs_im_le_norm (w - w₀))).1
      rw [sub_im] at h1
      linarith
    have hwR : ‖w‖ < R := by
      have := norm_sub_norm_le w w₀
      linarith
    have hwn : δ < ‖w‖ := hwim.trans_le (Complex.im_le_norm w)
    have hwim' : δ ≤ w.im := hwim.le
    have hwR' : ‖w‖ ≤ R := hwR.le
    have hwn0 : 0 < ‖w‖ := hδ0.trans hwn
    have him : 0 < ((y : ℂ) * w).im := im_ofReal_mul_pos hy0 (hδ0.trans hwim)
    have hFC : twistFCAllD hD f ((y : ℂ) * w) =
        twistOne (chiD hD) f ⟨(y : ℂ) * w, him⟩ := by
      rw [twistFCAllD, ofComplex_apply_of_im_pos him]
    set τ : ℍ := ⟨(y : ℂ) * w, him⟩ with hτ
    have hτim : τ.im = y * w.im := by
      rw [hτ, ← UpperHalfPlane.coe_im]
      exact Complex.im_ofReal_mul y w
    have hτn : ‖(τ : ℂ)‖ = y * ‖w‖ := by
      rw [hτ, UpperHalfPlane.coe_mk, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0.le]
    rw [hFC, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hy0.le]
    have hind0 : 0 ≤ (Iic Y).indicator (fun _ : ℝ ↦ (1 : ℝ)) y :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
    rcases le_or_gt Y y with hYy | hyY
    · have hAτ : A ≤ τ.im := by
        rw [hτim]
        calc A = Y * δ := by rw [hA, hY]; field_simp
          _ ≤ y * w.im := mul_le_mul hYy hwim' hδ0.le hy0.le
      have hF := hC τ hAτ
      have he : Real.exp (-(2 * π * τ.im)) ≤ Real.exp (-(2 * π * δ * y)) := by
        rw [Real.exp_le_exp, hτim]
        have := mul_le_mul_of_nonneg_left hwim' hy0.le
        nlinarith [Real.pi_pos]
      calc y ^ n * ‖w‖ ^ (n + 1) * ‖twistOne (chiD hD) f τ‖
          ≤ y ^ n * R ^ (n + 1) * (C * Real.exp (-(2 * π * δ * y))) := by
            gcongr
            exact hF.trans (by gcongr)
        _ = R ^ (n + 1) * C * (y ^ n * Real.exp (-(2 * π * δ * y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hK0 hind0))
            (by positivity)
    · have hyR : y * (t * R) < 1 := by
        have h := hyY
        rw [hY, lt_div_iff₀ (by positivity)] at h
        exact h
      have hz : δ / (t ^ 2 * y * R ^ 2) ≤ (frickeGL ℝ (D.natAbs ^ 2) • τ).im := by
        rw [im_frickeGL_Dsq_smul_pos hDpos, ← ht, hτim, hτn,
          show y * w.im / (t ^ 2 * (y * ‖w‖) ^ 2) = w.im / (t ^ 2 * y * ‖w‖ ^ 2) by
            field_simp]
        have hwim0 : 0 ≤ w.im := hδ0.le.trans hwim'
        gcongr
      have hAz : A ≤ (frickeGL ℝ (D.natAbs ^ 2) • τ).im := by
        refine le_trans ?_ hz
        have ht2 : t ^ 2 * y * R ^ 2 ≤ t * R := by
          have := mul_lt_mul_of_pos_left hyR (by positivity : (0 : ℝ) < t * R)
          nlinarith
        exact div_le_div_of_nonneg_left hδ0.le (by positivity) ht2
      have hF' := hC _ hAz
      have ht_le : (t * ‖(τ : ℂ)‖)⁻¹ ≤ (t * (y * δ))⁻¹ := by
        refine inv_anti₀ (by positivity) ?_
        rw [hτn]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn.le hy0.le) ht0.le
      have hFτ : ‖twistOne (chiD hD) f τ‖ ≤
          (t * (y * δ))⁻¹ ^ (2 * n + 2) * (C * Real.exp (-(ε * y⁻¹))) := by
        rw [norm_twistOne_chiD_eq_fricke_pos hD hDpos f τ, ← ht]
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) ht_le (2 * n + 2)) (hF'.trans ?_)
          (norm_nonneg _) (by positivity)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC0
        calc ε * y⁻¹ = 2 * π * (δ / (t ^ 2 * y * R ^ 2)) := by
              rw [hε]
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hz (by positivity)
      have hE : Real.exp (-(ε * y⁻¹)) ≤
          ((n + 2).factorial / ε ^ (n + 2)) * y ^ (n + 2) := by
        have h := pow_mul_exp_neg_le (n + 2) hε0 (inv_nonneg.mpr hy0.le)
        calc Real.exp (-(ε * y⁻¹)) =
              (y⁻¹ ^ (n + 2) * Real.exp (-(ε * y⁻¹))) * y ^ (n + 2) := by
              rw [inv_pow]
              field_simp
          _ ≤ _ := by gcongr
      have hind : (Iic Y).indicator (fun _ : ℝ ↦ (1 : ℝ)) y = 1 :=
        Set.indicator_of_mem (mem_Iic.mpr hyY.le) _
      have hycancel : y ^ n * (t * (y * δ))⁻¹ ^ (2 * n + 2) * y ^ (n + 2) =
          (t * δ)⁻¹ ^ (2 * n + 2) := by
        have hinv : (t * (y * δ))⁻¹ ^ (2 * n + 2) =
            (t * δ)⁻¹ ^ (2 * n + 2) * y⁻¹ ^ (2 * n + 2) := by
          rw [show t * (y * δ) = (t * δ) * y by ring, mul_inv, mul_pow]
        rw [hinv]
        have hy2 : y ^ n * y ^ (n + 2) = y ^ (2 * n + 2) := by
          rw [← pow_add, show n + (n + 2) = 2 * n + 2 by ring]
        calc y ^ n * ((t * δ)⁻¹ ^ (2 * n + 2) * y⁻¹ ^ (2 * n + 2)) * y ^ (n + 2)
            = (t * δ)⁻¹ ^ (2 * n + 2) *
                ((y ^ n * y ^ (n + 2)) * y⁻¹ ^ (2 * n + 2)) := by ring
          _ = (t * δ)⁻¹ ^ (2 * n + 2) * ((y * y⁻¹) ^ (2 * n + 2)) := by rw [hy2, ← mul_pow]
          _ = (t * δ)⁻¹ ^ (2 * n + 2) := by rw [mul_inv_cancel₀ hy0.ne', one_pow, mul_one]
      calc y ^ n * ‖w‖ ^ (n + 1) * ‖twistOne (chiD hD) f τ‖
          ≤ y ^ n * R ^ (n + 1) * ((t * (y * δ))⁻¹ ^ (2 * n + 2) *
              (C * (((n + 2).factorial / ε ^ (n + 2)) * y ^ (n + 2)))) := by
            gcongr
            exact hFτ.trans (by gcongr)
        _ = R ^ (n + 1) * C * ((y ^ n * (t * (y * δ))⁻¹ ^ (2 * n + 2) * y ^ (n + 2)) *
              ((n + 2).factorial / ε ^ (n + 2))) := by ring
        _ = R ^ (n + 1) * C * (K * 1) := by rw [hycancel, hK, mul_one]
        _ ≤ _ := by
            rw [hind]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
              (by positivity)

private theorem analyticOnNhd_rayFD_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) :
    AnalyticOnNhd ℂ (rayFD hD f) {w : ℂ | 0 < w.im} := by
  have hs : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  exact TauCeti.analyticOnNhd_integral_of_dominated (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun w (y : ℝ) ↦ (y : ℂ) ^ n * w ^ (n + 1) * twistFCAllD hD f (y * w)) hs
    (fun w hw ↦ (continuousOn_rayFD hD f hw).aestronglyMeasurable measurableSet_Ioi)
    (fun w₀ hw₀ ↦ by
      obtain ⟨b, hbi, hb⟩ := exists_rayFD_bound_pos hD hDpos f hw₀
      refine ⟨Metric.ball w₀ (w₀.im / 2), Metric.ball_mem_nhds _ (by
        have : 0 < w₀.im := hw₀; positivity), b, hbi, ?_⟩
      exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun y hy w hw ↦ hb y hy w hw))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ by
      have h1 : DifferentiableOn ℂ (fun w : ℂ ↦ twistFCAllD hD f ((y : ℂ) * w))
          {w : ℂ | 0 < w.im} :=
        DifferentiableOn.comp (g := twistFCAllD hD f) (f := fun w : ℂ ↦ (y : ℂ) * w)
          (differentiableOn_twistFCAllD hD f) ((differentiable_id.const_mul _).differentiableOn)
          fun w hw ↦ im_ofReal_mul_pos hy hw
      have h2 : Differentiable ℂ fun w : ℂ ↦ (y : ℂ) ^ n * w ^ (n + 1) :=
        (differentiable_const _).mul (differentiable_pow (n + 1))
      exact h2.differentiableOn.mul h1))

private theorem rayFD_eq_rayFD_I_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {w : ℂ} (hw : 0 < w.im) : rayFD hD f w = rayFD hD f I := by
  have hU : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hI : I ∈ {w : ℂ | 0 < w.im} := by simp
  have hT : Tendsto (fun s : ℝ ↦ (s : ℂ) * I) (𝓝[≠] 1) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun s : ℝ ↦ (s : ℂ) * I) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * I)) :=
        ((continuous_ofReal.mul continuous_const).tendsto 1)
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs h
      apply hs
      have h' : (s : ℂ) * I = 1 * I := by simpa using h
      exact_mod_cast mul_right_cancel₀ I_ne_zero h'
  have hfreq : ∃ᶠ z in 𝓝[≠] I, rayFD hD f z = (fun _ ↦ rayFD hD f I) z :=
    hT.frequently ((eventually_nhdsWithin_of_eventually_nhds
      ((lt_mem_nhds one_pos).mono fun s hs ↦ rayFD_ofReal_mul_I hD f hs)).frequently)
  exact (analyticOnNhd_rayFD_pos hD hDpos f).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hU hI hfreq hw

private theorem mellin_axisN_twistOne_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) :
    mellin (axisN (twistOne (chiD hD) f)) ((n : ℂ) + 1) =
      (D.natAbs : ℂ) ^ (n + 1) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ n * twistFCAllD hD f (u * I) := by
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (natAbs_pos_of_pos hDpos).ne'
  have h := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (u : ℂ) ^ n * twistFCAllD hD f (u * I)) 0 (b := (D.natAbs : ℝ)⁻¹)
    (inv_pos.mpr htpos)
  rw [mul_zero, inv_inv] at h
  have he : ∀ t ∈ Ioi (0 : ℝ),
      (t : ℂ) ^ (((n : ℂ) + 1) - 1) • axisN (twistOne (chiD hD) f) t =
      (D.natAbs : ℂ) ^ n * ((((D.natAbs : ℝ)⁻¹ * t : ℝ) : ℂ) ^ n *
        twistFCAllD hD f ((((D.natAbs : ℝ)⁻¹ * t : ℝ) : ℂ) * I)) := by
    intro t ht
    have ht' : (0 : ℝ) < t / D.natAbs := div_pos ht htpos
    rw [add_sub_cancel_right, Complex.cpow_natCast, smul_eq_mul, axisN, sqrt_natAbs_sq,
      resToImagAxis_twistOne hD f ht', div_eq_inv_mul]
    push_cast
    rw [mul_pow, inv_pow]
    field_simp
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, h,
    Complex.real_smul]
  push_cast
  rw [pow_succ]
  ring

private theorem integral_rayFD_I_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ)) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ n * twistFCAllD hD f (u * I) =
      (n.factorial : ℂ) / (2 * π) ^ (n + 1) *
        ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((n : ℂ) + 1) := by
  have hk : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ) := by positivity
  have hL := L_center_eq (twistOne (chiD hD) f) hk n
  rw [natCast_sq_cpow_half, frickeCompletedL_eq_mellin_axisN,
    mellin_axisN_twistOne_pos hD hDpos f] at hL
  generalize (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ n * twistFCAllD hD f (u * I)) = X at hL ⊢
  rw [hL]
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (natAbs_pos_of_pos hDpos).ne'
  field_simp

/-- **`rayFD hD f w = i^{n+1} · n!/(2π)^{n+1} · L(f ⊗ χ_D, n + 1)` for every `w ∈ ℍ` and every
fundamental `D > 0` (including `D = 1`).** -/
theorem rayFD_eq_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {w : ℂ} (hw : 0 < w.im) :
    rayFD hD f w = I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) *
      ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
        (twistOne (chiD hD) f) ((n : ℂ) + 1)) := by
  rw [rayFD_eq_rayFD_I_pos hD hDpos f hw, ← integral_rayFD_I_pos hD hDpos f, rayFD,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by ring)

/-! ### Special `D = 1` equality: `f ⊗ χ₁ = f` on `ℍ` and `L(f ⊗ χ₁, s) = L(f, s)` -/

/-- At `D = 1`, `twistOne (chiD Int.isFundamentalDiscr_one) f` agrees pointwise with `f` on `ℍ`. -/
theorem twistOne_chiD_one_apply {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) (τ : ℍ) :
    twistOne (chiD Int.isFundamentalDiscr_one) f τ = f τ := by
  rw [twistOne_apply (ψ := chiD Int.isFundamentalDiscr_one)
    (isPrimitive_fundamentalDiscriminantCharCast Int.isFundamentalDiscr_one)
    (fundamentalDiscriminantCharCast_isQuadratic Int.isFundamentalDiscr_one) f τ,
    gaussSum_chiD_pos_eq Int.isFundamentalDiscr_one zero_lt_one,
    chiD_neg_one_of_pos Int.isFundamentalDiscr_one zero_lt_one]
  have hbirch : birchOne (chiD Int.isFundamentalDiscr_one) f τ = f τ := by
    unfold birchOne
    have hcard : (Finset.univ : Finset (ZMod (1 : ℤ).natAbs)) = {1} := by decide
    rw [hcard, Finset.sum_singleton, map_one, one_mul]
    have hv : ((1 : ZMod (1 : ℤ).natAbs).val : ℝ) = 0 := by
      have : (1 : ZMod (1 : ℤ).natAbs).val = 0 := by decide
      rw [this, Nat.cast_zero]
    rw [hv, zero_div, zero_vadd]
  rw [hbirch]
  simp

/-- At `D = 1`, `qExpansion` coefficients of `f ⊗ χ₁` equal those of `f`. -/
theorem coeff_twistOne_chiD_one {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) (n : ℕ) :
    (qExpansion 1 (twistOne (chiD Int.isFundamentalDiscr_one) f)).coeff n =
      (qExpansion 1 f).coeff n := by
  rw [coeff_twistOne]
  have h1 : (n : ZMod (1 : ℤ).natAbs) = 1 := by
    change (n : ZMod 1) = 1
    exact Subsingleton.elim _ _
  rw [h1, map_one, one_mul]

/-- **At `D = 1`, `L(f ⊗ χ₁, s) = L(f, s)` for EVERY `s : ℂ`** (in particular at `s = 2j`). -/
theorem L_twistOne_chiD_one {k : ℕ} (hk : (0 : ℤ) < (k : ℤ)) (f : CuspForm 𝒮ℒ (k : ℤ)) (s : ℂ) :
    ModularForm.L hk (twistOne (chiD Int.isFundamentalDiscr_one) f) s = ModularForm.L hk f s := by
  by_cases hs : s = 0
  · subst hs
    rw [ModularForm.L_apply_zero, ModularForm.L_apply_zero,
      (CuspFormClass.zero_at_infty _).valueAtInfty_eq_zero,
      (CuspFormClass.zero_at_infty _).valueAtInfty_eq_zero]
  · rw [ModularForm.L_apply_of_ne_zero hk _ hs, ModularForm.L_apply_of_ne_zero hk _ hs]
    have hΛ : ModularForm.Λ hk (twistOne (chiD Int.isFundamentalDiscr_one) f) =
        ModularForm.Λ hk f := by
      rw [CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
      congr 1
      funext t
      exact twistOne_chiD_one_apply f (ofComplex (I * t))
    exact congrArg (· * (2 / Gammaℂ s)) (congrFun hΛ s)

/-! ### Stage (d3b): shear, Birch for all `D > 0`, Gaussian, and headline theorems -/

private theorem shear_integrandPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (n : ℕ) (f : ℍ → ℂ) (v : ℝ) {s y : ℝ} (hy : 0 < y) (c : ℤ) :
    (y : ℂ) * planeIntegrand
        (integrandPosAllD hD hDpos (n + 1) v f (splitTriangularForm (D.natAbs : ℤ) c))
        (shearY (-((c : ℝ) / D.natAbs)) (s, y)) =
      ((D.natAbs : ℂ) ^ (n + 1) * (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) *
        (Real.exp (-(π * (D.natAbs : ℝ) * v) * s ^ 2) : ℂ) *
        ((y : ℂ) ^ n * ((s : ℂ) + I) ^ (n + 1))) *
      ((fundamentalDiscriminantChar D hD c : ℂ) *
        f (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs))) := by
  have htne : D.natAbs ≠ 0 := (natAbs_pos_of_pos hDpos).ne'
  have hDt : (D.natAbs : ℤ) = D := int_natAbs_eq_of_pos hDpos
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hwim : 0 < ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs).im := by
    rw [coe_sub_div]
    simpa using hy
  have hre : (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs)).re =
      y * s - c / D.natAbs := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs).re = _
    rw [coe_sub_div]
    simp
  have him : (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs)).im = y := by
    rw [ofComplex_apply_of_im_pos hwim]
    change ((y : ℂ) * ((s : ℂ) + I) - (c : ℂ) / D.natAbs).im = _
    rw [coe_sub_div]
    simp
  have hW : (kdDPos D hD hDpos).W (muDPos D.natAbs) 0 (D.natAbs : ℤ) c =
      fundamentalDiscriminantChar D hD c := by
    rw [hDt]
    exact kdDPos_W_splitTriangularForm hD hDpos c
  rw [planeIntegrand, toC_shearY_div, integrandPosAllD, termPosAllD,
    show (splitTriangularForm (D.natAbs : ℤ) c).a = 0 from rfl,
    show (splitTriangularForm (D.natAbs : ℤ) c).b = (D.natAbs : ℤ) from rfl,
    show (splitTriangularForm (D.natAbs : ℤ) c).c = c from rfl,
    hW, hre, him, qz_split htne s y hy c,
    sgExp_split htne v s y hy c, ← ofReal_exp, Real.exp_add]
  simp only [shearY]
  push_cast
  rw [div_pow, mul_pow]
  have hypow : (y : ℂ) ^ (2 * (n + 1)) = (y : ℂ) ^ (n + 1) * ((y : ℂ) ^ n * (y : ℂ)) := by
    rw [← pow_succ, ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by ring]
  rw [hypow]
  field_simp

/-- For every fundamental `D > 0` (including `D = 1`),
`(f ⊗ χ_D)(τ) = (√D / D) · birchOne χ_D f τ`. -/
theorem twistOne_chiD_eq_birchOne_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) (τ : ℍ) :
    twistOne (chiD hD) f τ =
      ((Real.sqrt D.natAbs : ℝ) : ℂ) / (D.natAbs : ℂ) * birchOne (chiD hD) f τ := by
  rw [twistOne_apply (ψ := chiD hD) (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) f τ,
    gaussSum_chiD_pos_eq hD hDpos, chiD_neg_one_of_pos hD hDpos, ← real_natAbs_eq_of_pos hDpos]
  ring

/-- **Birch's twist identity for every positive fundamental discriminant `D > 0` (including
`D = 1`)**: `∑_{c : Fin D.natAbs} χ_D(c) f(w − c/D) = +√D · (f ⊗ χ_D)(w)`. -/
theorem sum_chiD_cuspForm_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ∑ c : Fin D.natAbs, (fundamentalDiscriminantChar D hD (c : ℕ) : ℂ) *
        f (ofComplex (w - ((c : ℕ) : ℂ) / D.natAbs)) =
      (Real.sqrt (D : ℝ) : ℂ) * twistOne (chiD hD) f ⟨w, hw⟩ := by
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (natAbs_pos_of_pos hDpos).ne'
  have hsq : ((Real.sqrt D.natAbs : ℝ) : ℂ) ^ 2 = (D.natAbs : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt htpos.le, ofReal_natCast]
  have hbirch : ∑ c : Fin D.natAbs, (fundamentalDiscriminantChar D hD (c : ℕ) : ℂ) *
      f (ofComplex (w - ((c : ℕ) : ℂ) / D.natAbs)) = birchOne (chiD hD) f ⟨w, hw⟩ := by
    rw [birchOne]
    refine Finset.sum_bij (fun (c : Fin D.natAbs) _ ↦ -((c : ℕ) : ZMod D.natAbs))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ _ c₂ _ h ↦ by
        have h' : ((c₁ : ℕ) : ZMod D.natAbs) = ((c₂ : ℕ) : ZMod D.natAbs) := neg_inj.mp h
        have hv := congrArg ZMod.val h'
        rw [ZMod.val_natCast_of_lt c₁.isLt, ZMod.val_natCast_of_lt c₂.isLt] at hv
        exact Fin.ext hv)
      (fun a _ ↦ ⟨⟨(-a).val, ZMod.val_lt (-a)⟩, Finset.mem_univ _, by
        simp only [ZMod.natCast_zmod_val, neg_neg]⟩)
      (fun c _ ↦ ?_)
    rw [cuspForm_ofComplex_sub_div_eq_vadd f hw c]
    have hchi : (fundamentalDiscriminantChar D hD (c : ℕ) : ℂ) =
        chiD hD (-((c : ℕ) : ZMod D.natAbs)) := by
      have h1 : (fundamentalDiscriminantChar D hD (c : ℕ) : ℂ) =
          chiD hD ((c : ℕ) : ZMod D.natAbs) := by
        simp [chiD, fundamentalDiscriminantCharCast_apply]
      have h2 : chiD hD (-((c : ℕ) : ZMod D.natAbs)) =
          chiD hD ((c : ℕ) : ZMod D.natAbs) := by
        rw [neg_eq_neg_one_mul, map_mul, chiD_neg_one_of_pos hD hDpos, one_mul]
      rw [h1, h2]
    rw [hchi]
  rw [hbirch, twistOne_chiD_eq_birchOne_pos hD hDpos f, ← real_natAbs_eq_of_pos hDpos]
  set B := birchOne (chiD hD) f ⟨w, hw⟩
  calc B = ((D.natAbs : ℂ) / (D.natAbs : ℂ)) * B := by rw [div_self htC, one_mul]
    _ = ((Real.sqrt D.natAbs : ℝ) : ℂ) ^ 2 / (D.natAbs : ℂ) * B := by rw [hsq]
    _ = ((Real.sqrt D.natAbs : ℝ) : ℂ) *
        (((Real.sqrt D.natAbs : ℝ) : ℂ) / (D.natAbs : ℂ) * B) := by ring

/-- `ZMod`-indexed form of Birch's twist identity for every fundamental `D > 0` (including
`D = 1`): `∑_{c : ZMod D.natAbs} χ_D(c) f(w − c/D) = +√D · (f ⊗ χ_D)(w)`. -/
theorem sum_zmod_chiD_cuspForm_pos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {k : ℕ} (f : CuspForm 𝒮ℒ (k : ℤ)) {w : ℂ} (hw : 0 < w.im) :
    ∑ c : ZMod D.natAbs, (chiD hD c : ℂ) *
        f (ofComplex (w - ((c.val : ℕ) : ℂ) / (D : ℂ))) =
      (Real.sqrt (D : ℝ) : ℂ) * twistOne (chiD hD) f ⟨w, hw⟩ := by
  rw [← sum_chiD_cuspForm_pos hD hDpos f hw, ← complex_natAbs_eq_of_pos hDpos]
  refine Finset.sum_bij (fun (c : ZMod D.natAbs) _ ↦ (⟨c.val, ZMod.val_lt c⟩ : Fin D.natAbs))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun c₁ _ c₂ _ h ↦ by
      have hv : c₁.val = c₂.val := congrArg Fin.val h
      rw [← ZMod.natCast_zmod_val c₁, ← ZMod.natCast_zmod_val c₂, hv])
    (fun r _ ↦ ⟨(r.val : ZMod D.natAbs), Finset.mem_univ _, Fin.ext (by
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt])⟩)
    (fun c _ ↦ ?_)
  have hchi : chiD hD c = (fundamentalDiscriminantChar D hD (c.val : ℕ) : ℂ) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    simp [chiD, fundamentalDiscriminantCharCast_apply]
  rw [hchi]

private theorem sum_shearPosAllD_eq {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    (v : ℝ) {s y : ℝ} (hy : 0 < y) :
    ∑ c : Fin D.natAbs, (y : ℂ) * planeIntegrand
        (integrandPosAllD hD hDpos (n + 1) v f (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) (s, y)) =
      ((D.natAbs : ℂ) ^ (n + 1) * (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) *
        ((Real.sqrt D.natAbs : ℝ) : ℂ)) * gaussRayAllD hD f v (s, y) := by
  have hwim : 0 < ((y : ℂ) * ((s : ℂ) + I)).im := by simpa using hy
  rw [Finset.sum_congr rfl fun (c : Fin D.natAbs) _ ↦
      shear_integrandPosAllD hD hDpos n f v (s := s) hy ((c : ℕ) : ℤ),
    ← Finset.mul_sum]
  have hsum : ∑ c : Fin D.natAbs, (fundamentalDiscriminantChar D hD (((c : ℕ) : ℤ)) : ℂ) *
      f (ofComplex ((y : ℂ) * ((s : ℂ) + I) - (((c : ℕ) : ℤ) : ℂ) / D.natAbs)) =
      ((Real.sqrt D.natAbs : ℝ) : ℂ) * twistFCAllD hD f ((y : ℂ) * ((s : ℂ) + I)) := by
    have h := sum_chiD_cuspForm_pos hD hDpos f hwim
    rw [twistFCAllD, ofComplex_apply_of_im_pos hwim, real_natAbs_eq_of_pos hDpos]
    simpa only [Int.cast_natCast] using h
  rw [hsum, gaussRayAllD]
  ring

private theorem integral_unfoldPosAllD_cuspForm {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {v : ℝ} (hv : 0 < v) :
    ∫ z, unfoldPosAllD hD hDpos (n + 1) v f z =
      ((D.natAbs : ℂ) ^ (n + 1) * (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) *
        ((Real.sqrt D.natAbs : ℝ) : ℂ)) *
      ((Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ) *
        (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) *
          ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
            (twistOne (chiD hD) f) ((n : ℂ) + 1)))) := by
  have hk : (((2 * n + 2 : ℕ) : ℤ)) = 2 * ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hk0 : (0 : ℤ) ≤ ((2 * n + 2 : ℕ) : ℤ) := by positivity
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have htC : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (natAbs_pos_of_pos hDpos).ne'
  have hsq0 : ((Real.sqrt D.natAbs : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr htpos).ne'
  set K : ℂ := (D.natAbs : ℂ) ^ (n + 1) * (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) *
    ((Real.sqrt D.natAbs : ℝ) : ℂ) with hK
  have hK0 : K ≠ 0 := by
    rw [hK]
    have : (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ htC) this) hsq0
  have hP : ∀ c : Fin D.natAbs, IntegrableOn
      (planeIntegrand (integrandPosAllD hD hDpos (n + 1) v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))) upperPlane := by
    intro c
    have h := (integrable_integrandPosAllD hD hDpos hk hk0 f hv c).integrableOn (s := univ)
    rw [integrableOn_upperHalfPlane_iff _ MeasurableSet.univ, toC_preimage_univ] at h
    exact h
  have hS : ∀ c : Fin D.natAbs, IntegrableOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) *
      planeIntegrand (integrandPosAllD hD hDpos (n + 1) v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) p)) upperPlane :=
    fun c ↦ (integrableOn_shearY_iff _ _).1 (hP c)
  have h1 : ∫ z, unfoldPosAllD hD hDpos (n + 1) v f z =
      ∑ c : Fin D.natAbs, ∫ p in upperPlane, (p.2 : ℂ) *
        planeIntegrand (integrandPosAllD hD hDpos (n + 1) v f
          (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
          (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) p) := by
    rw [← setIntegral_univ, setIntegral_upperHalfPlane _ MeasurableSet.univ, toC_preimage_univ]
    have hfun : planeIntegrand (unfoldPosAllD hD hDpos (n + 1) v f) = fun p ↦
        ∑ c : Fin D.natAbs, planeIntegrand (integrandPosAllD hD hDpos (n + 1) v f
          (splitTriangularForm (D.natAbs : ℤ) (c : ℕ))) p := by
      funext p
      simp only [planeIntegrand, unfoldPosAllD, Finset.mul_sum]
    rw [hfun, integral_finsetSum _ fun c _ ↦ hP c]
    exact Finset.sum_congr rfl fun c _ ↦ integral_shearY _ _
  have hsum : IntegrableOn (fun p : ℝ × ℝ ↦ ∑ c : Fin D.natAbs, (p.2 : ℂ) *
      planeIntegrand (integrandPosAllD hD hDpos (n + 1) v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) p)) upperPlane :=
    integrable_finsetSum _ fun c _ ↦ hS c
  have heq : ∀ p ∈ upperPlane, (∑ c : Fin D.natAbs, (p.2 : ℂ) *
      planeIntegrand (integrandPosAllD hD hDpos (n + 1) v f
        (splitTriangularForm (D.natAbs : ℤ) (c : ℕ)))
        (shearY (-((((c : ℕ) : ℤ) : ℝ) / D.natAbs)) p)) = K * gaussRayAllD hD f v p := by
    rintro ⟨s, y⟩ hp
    exact sum_shearPosAllD_eq hD hDpos f v hp.2
  have hG : IntegrableOn (gaussRayAllD hD f v) upperPlane := by
    refine IntegrableOn.congr_fun (Integrable.const_mul hsum K⁻¹) (fun p hp ↦ ?_)
      measurableSet_upperPlane
    rw [heq p hp, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
  rw [h1, ← integral_finsetSum _ fun c _ ↦ hS c,
    setIntegral_congr_fun measurableSet_upperPlane heq, integral_const_mul]
  congr 1
  have hμ : (volume : Measure (ℝ × ℝ)).restrict upperPlane =
      (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hG' : Integrable (gaussRayAllD hD f v)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    rw [← hμ]
    exact hG
  have hin : ∀ s : ℝ, ∫ y in Ioi (0 : ℝ), gaussRayAllD hD f v (s, y) =
      (Real.exp (-(π * (D.natAbs : ℝ) * v) * s ^ 2) : ℂ) *
        (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) *
          ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
            (twistOne (chiD hD) f) ((n : ℂ) + 1))) := by
    intro s
    simp only [gaussRayAllD]
    rw [integral_const_mul]
    change _ * rayFD hD f ((s : ℂ) + I) = _
    rw [rayFD_eq_pos hD hDpos f (by simp)]
  rw [show ∫ p in upperPlane, gaussRayAllD hD f v p =
      ∫ p, gaussRayAllD hD f v p ∂((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) by
        rw [← hμ],
    integral_prod _ hG']
  simp_rw [hin]
  rw [integral_mul_const, integral_complex_ofReal, integral_gaussian]

private theorem sqrt_mul_integral_unfoldPosAllD {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {v : ℝ} (hv : 0 < v) :
    (Real.sqrt v : ℂ) * ∫ z, unfoldPosAllD hD hDpos (n + 1) v f z =
      I ^ (n + 1) * ((D : ℂ) / 2) ^ (n + 1) * (n.factorial : ℂ) / (π : ℂ) ^ (n + 1) *
        ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((n : ℂ) + 1) *
        Real.exp (-(π * (D : ℝ) * v / 2)) := by
  rw [integral_unfoldPosAllD_cuspForm hD hDpos f hv]
  have htpos : (0 : ℝ) < (D.natAbs : ℝ) := by exact_mod_cast natAbs_pos_of_pos hDpos
  have hsqpos : (0 : ℝ) < Real.sqrt D.natAbs := Real.sqrt_pos.mpr htpos
  have hsq : Real.sqrt v * Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) =
      1 / Real.sqrt D.natAbs := by
    rw [← Real.sqrt_mul hv.le,
      show v * (π / (π * (D.natAbs : ℝ) * v)) = (1 / Real.sqrt D.natAbs) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt htpos.le]
        have hpi : π ≠ 0 := Real.pi_ne_zero
        field_simp,
      Real.sqrt_sq (by positivity)]
  have hsqC : (Real.sqrt v : ℂ) * (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ) =
      1 / ((Real.sqrt D.natAbs : ℝ) : ℂ) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) hsq
    push_cast at h
    exact h
  have hsqC0 : ((Real.sqrt D.natAbs : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsqpos.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hDr : (D.natAbs : ℝ) = (D : ℝ) := real_natAbs_eq_of_pos hDpos
  have hDc : (D.natAbs : ℂ) = (D : ℂ) := complex_natAbs_eq_of_pos hDpos
  set E : ℂ := (Real.exp (-(π * (D.natAbs : ℝ) * v / 2)) : ℂ)
  set L : ℂ := ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
    (twistOne (chiD hD) f) ((n : ℂ) + 1)
  have hcancel : (Real.sqrt v : ℂ) * ((Real.sqrt D.natAbs : ℝ) : ℂ) *
      (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ) = 1 := by
    calc (Real.sqrt v : ℂ) * ((Real.sqrt D.natAbs : ℝ) : ℂ) *
          (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ)
        = ((Real.sqrt D.natAbs : ℝ) : ℂ) *
            ((Real.sqrt v : ℂ) * (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ)) := by ring
      _ = ((Real.sqrt D.natAbs : ℝ) : ℂ) * (1 / ((Real.sqrt D.natAbs : ℝ) : ℂ)) := by rw [hsqC]
      _ = 1 := by field_simp
  calc (Real.sqrt v : ℂ) * (((D.natAbs : ℂ) ^ (n + 1) * E * ((Real.sqrt D.natAbs : ℝ) : ℂ)) *
        ((Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ) *
          (I ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1) * L))))
      = ((Real.sqrt v : ℂ) * ((Real.sqrt D.natAbs : ℝ) : ℂ) *
          (Real.sqrt (π / (π * (D.natAbs : ℝ) * v)) : ℂ)) *
          (I ^ (n + 1) * ((D.natAbs : ℂ) ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1))) *
            L * E) := by ring
    _ = I ^ (n + 1) * ((D.natAbs : ℂ) ^ (n + 1) * ((n.factorial : ℂ) / (2 * π) ^ (n + 1))) *
          L * E := by rw [hcancel, one_mul]
    _ = I ^ (n + 1) * ((D : ℂ) / 2) ^ (n + 1) * (n.factorial : ℂ) / (π : ℂ) ^ (n + 1) *
          L * Real.exp (-(π * (D : ℝ) * v / 2)) := by
        dsimp only [E]
        rw [hDc, hDr, div_pow, mul_pow]
        field_simp

/-- **Stage (d) for every positive fundamental discriminant `D > 0` (including `D = 1`) and every
level-one cusp form `f ∈ S_{2n+2}(SL₂(ℤ))`**:
`∫₀¹ (Φ*_D f)_{μ_D}(u + iv) e(−Du/4) du =
  i^{n+1} (D/2)^{n+1} (n!/π^{n+1}) L(f ⊗ χ_D, n + 1) e^{−πDv/2}`. -/
theorem adjFourierPosAllD_cuspForm_nat {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n : ℕ} (f : CuspForm 𝒮ℒ ((2 * n + 2 : ℕ) : ℤ))
    {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1,
        (kdDPos D hD hDpos).adjMuPos (n + 1) (muDPos D.natAbs) f (ptUV u hv) *
          cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) =
      I ^ (n + 1) * ((D : ℂ) / 2) ^ (n + 1) * (n.factorial : ℂ) / (π : ℂ) ^ (n + 1) *
        ModularForm.L (by positivity : (0 : ℤ) < ((2 * n + 2 : ℕ) : ℤ))
          (twistOne (chiD hD) f) ((n : ℂ) + 1) *
        Real.exp (-(π * (D : ℝ) * v / 2)) := by
  rw [adjFourierPosAllD_eq hD hDpos (lam := n + 1) (by positivity) f hv,
    integral_fdo_discrim_sq_eq_pos hD hDpos (lam := n + 1) (by push_cast; ring)
      (by positivity) f hv,
    sqrt_mul_integral_unfoldPosAllD hD hDpos f hv]

/-- Weight-flexible form of `adjFourierPosAllD_cuspForm_nat` (`k = 2n + 2`). -/
theorem adjFourierPosAllD_cuspForm_gen {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    [NeZero D.natAbs] {n k : ℕ} (hk : k = 2 * n + 2) (f : CuspForm 𝒮ℒ (k : ℤ))
    {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1,
        (kdDPos D hD hDpos).adjMuPos (n + 1) (muDPos D.natAbs) f (ptUV u hv) *
          cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) =
      I ^ (n + 1) * ((D : ℂ) / 2) ^ (n + 1) * (n.factorial : ℂ) / (π : ℂ) ^ (n + 1) *
        ModularForm.L (by omega : (0 : ℤ) < (k : ℤ))
          (twistOne (chiD hD) f) ((n : ℂ) + 1) *
        Real.exp (-(π * (D : ℝ) * v / 2)) := by
  subst hk
  exact adjFourierPosAllD_cuspForm_nat hD hDpos f hv

/-- **The `D`-th Fourier coefficient of `(Φ*_D f)_{μ_D}` at even `λ = 2j` (`j ≥ 1`, weight `4j`)**:
`bAdjPos j hj D hD hDpos f = (−1)^j (D/2)^{2j} ((2j−1)!/π^{2j}) L(f ⊗ χ_D, 2j)`. -/
noncomputable def bAdjPos (j : ℕ) (hj : 1 ≤ j) (D : ℤ) (hD : Int.IsFundamentalDiscr D)
    (hDpos : 0 < D) (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) : ℂ :=
  letI : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  (-1 : ℂ) ^ j * ((D : ℂ) / 2) ^ (2 * j) *
    (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
    ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ))
      (twistOne (chiD hD) f) ((2 * j : ℕ) : ℂ)

/-- At `D = 1`, `bAdjPos` involves the untwisted central `L`-value `L(f, 2j)`. -/
theorem bAdjPos_one (j : ℕ) (hj : 1 ≤ j) (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) :
    bAdjPos j hj 1 Int.isFundamentalDiscr_one zero_lt_one f =
      (-1 : ℂ) ^ j * (1 / 2 : ℂ) ^ (2 * j) *
        (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ)) f ((2 * j : ℕ) : ℂ) := by
  unfold bAdjPos
  rw [L_twistOne_chiD_one]
  norm_num

/-- Explicit check at `j = 3, D = 1` (weight `12`, e.g. `f = Δ`):
`bAdjPos 3 _ 1 _ _ f = −(1/2)⁶ · (5!/π⁶) · L(f, 6)`. -/
theorem bAdjPos_three_one (f : CuspForm 𝒮ℒ (12 : ℤ)) :
    bAdjPos 3 (by norm_num) 1 Int.isFundamentalDiscr_one zero_lt_one f =
      -((1 / 2 : ℂ) ^ 6 * ((Nat.factorial 5 : ℂ) / (π : ℂ) ^ 6) *
        ModularForm.L (by norm_num : (0 : ℤ) < 12) f 6) := by
  rw [bAdjPos_one 3 (by norm_num) f]
  norm_num

/-- **`Ico` form of `adjFourierPosAllD_cuspForm`**: for every `j ≥ 1`, every fundamental `D > 0`
(including `D = 1`), every `f : CuspForm 𝒮ℒ (4j)`, and every `v > 0`. -/
theorem adjFourierPosAllD_cuspForm_Ico {j : ℕ} (hj : 1 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) {v : ℝ} (hv : 0 < v) :
    ∫ u in Ico (0 : ℝ) 1,
        (kdDPos D hD hDpos).adjMuPos (2 * j) (muDPos D.natAbs) f (ptUV u hv) *
          cexp (-2 * π * I * (D : ℂ) * (u : ℂ) / 4) =
      bAdjPos j hj D hD hDpos f * Real.exp (-π * (D : ℝ) * v / 2) := by
  have : NeZero D.natAbs := neZero_natAbs_of_pos hDpos
  have h := adjFourierPosAllD_cuspForm_gen hD hDpos (n := 2 * j - 1) (k := 2 * (2 * j))
    (by omega) f hv
  have h2j : 2 * j - 1 + 1 = 2 * j := by omega
  have h2jC : ((2 * j - 1 : ℕ) : ℂ) + 1 = ((2 * j : ℕ) : ℂ) := by
    exact_mod_cast h2j
  have hI : I ^ (2 * j) = (-1 : ℂ) ^ j := by
    rw [pow_mul, I_sq]
  rw [h2j, h2jC, hI] at h
  have hlhs : (fun u : ℝ ↦
        (kdDPos D hD hDpos).adjMuPos (2 * j) (muDPos D.natAbs) f (ptUV u hv) *
          cexp (-2 * π * I * (D : ℂ) * (u : ℂ) / 4)) =
      fun u : ℝ ↦
        (kdDPos D hD hDpos).adjMuPos (2 * j) (muDPos D.natAbs) f (ptUV u hv) *
          cexp (-(2 * π * I * ((D : ℂ) * (u : ℂ) / 4))) := by
    funext u
    congr 2
    ring
  rw [hlhs, h, bAdjPos, show -(π * (D : ℝ) * v / 2) = -π * (D : ℝ) * v / 2 by ring]
  ring

/-- **Headline Theorem (`adjFourierPosAllD_cuspForm`)**: for every `j ≥ 1` (`λ = 2j`), every
positive fundamental discriminant `D > 0` (**including `D = 1`**), every level-one cusp form
`f : CuspForm 𝒮ℒ (2 * (2 * j))`, and every `v > 0`:
`∫_{0}^{1} (Φ*_D f)_{μ_D}(u + iv) e(−Du/4) du = bAdjPos j D f · e^{−πDv/2}`. -/
theorem adjFourierPosAllD_cuspForm {j : ℕ} (hj : 1 ≤ j)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) {v : ℝ} (hv : 0 < v) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
        (kdDPos D hD hDpos).adjMuPos (2 * j) (muDPos D.natAbs) f
          (⟨(u : ℂ) + (v : ℂ) * I, by simpa using hv⟩ : ℍ) *
          cexp (-2 * π * I * (D : ℂ) * (u : ℂ) / 4) =
      bAdjPos j hj D hD hDpos f * Real.exp (-π * (D : ℝ) * v / 2) := by
  rw [← MeasureTheory.integral_Ico_eq_integral_Ioo]
  exact adjFourierPosAllD_cuspForm_Ico hj hD hDpos f hv

/-- Specialization of `adjFourierPosAllD_cuspForm` to `D = 1`, directly expressing the first
Fourier coefficient of `(Φ*₁ f)_1` in terms of the untwisted central `L`-value `L(f, 2j)`. -/
theorem adjFourierPosAllD_cuspForm_one {j : ℕ} (hj : 1 ≤ j)
    (f : CuspForm 𝒮ℒ ((2 * (2 * j) : ℕ) : ℤ)) {v : ℝ} (hv : 0 < v) :
    ∫ u in Set.Ioo (0 : ℝ) 1,
        (kdDPos 1 Int.isFundamentalDiscr_one zero_lt_one).adjMuPos (2 * j) 1 f
          (⟨(u : ℂ) + (v : ℂ) * I, by simpa using hv⟩ : ℍ) *
          cexp (-2 * π * I * (u : ℂ) / 4) =
      (-1 : ℂ) ^ j * (1 / 2 : ℂ) ^ (2 * j) *
        (((2 * j - 1).factorial : ℂ) / (π : ℂ) ^ (2 * j)) *
        ModularForm.L (by omega : (0 : ℤ) < ((2 * (2 * j) : ℕ) : ℤ)) f ((2 * j : ℕ) : ℂ) *
        Real.exp (-π * v / 2) := by
  have h := adjFourierPosAllD_cuspForm hj Int.isFundamentalDiscr_one zero_lt_one f hv
  rw [bAdjPos_one] at h
  simpa [muDPos] using h

end TauTrack.ShimuraKohnen.AdjointPosAllD
