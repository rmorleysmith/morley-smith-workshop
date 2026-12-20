module

public import TauTrack.ShimuraKohnen.LiftUnfold
public import TauTrack.RankinSelberg.StripLIntegral

/-!
# Domination of the unfolded `D = −4` theta lift (round 7: CS-4, step 3′)

`LiftUnfold.shkLift_eq_strip` proved `Φ(z) = y ∫_{strip} G_z dμ` under two hypotheses on
`G_z(τ) = Σ_{n ≥ 1} F_z(τ; 0, n)`: measurability and `∫_{strip} |G_z| dμ < ∞`. Both are proved
here, so **`shkLift_eq_strip'`** holds for every `z ∈ ℍ` with no hypotheses.

**Elementary bounds.** `hasSum_pow_pnat` (`Σ_{n ≥ 1} rⁿ = r(1 − r)⁻¹`), `inv_one_sub_exp_neg_le`
(`(1 − e^{−x})⁻¹ ≤ 1 + 1/x`, from `x + 1 ≤ eˣ`), `exp_neg_mul_sq_le_pow` (`e^{−bn²} ≤ (e^{−b})ⁿ`),
`summable_exp_sq_int`, `tsum_exp_sq_int_le` (`Σ_j e^{−πj²v} ≤ 3 + 2/(πv)`), `pow_mul_exp_neg_le`
(`xᴺ e^{−εx} ≤ N!/εᴺ`), and `absorb_le`: with `w = v + v⁻¹` and `ε = min(π/4, c)`,
`wᴹ e^{−πv/2} e^{−c/v} ≤ ((M + 2)!/ε^{M+2}) v² e^{−πv/4}`.

**The bound on `h₀`.** `exists_norm_hMu0_le`: `|h₀(τ)| ≤ A (v + v⁻¹)^k e^{−πv/2}` on all of `ℍ`
(the `e^{−πv/2}` decay for `v ≥ 1`, and for `v < 1` the bounded Petersson density
`|h₀|² v^{k−½} ≤ P` of `PlusCuspBound`, with `|h₀| ≤ 1 + |h₀|²`).

**The majorant of `G_z`.** `kerB` (the `n`-free factor of `norm_twKerTerm_zero_n_le`),
`norm_termDensity_zero_n_le` (`|F_z(τ; 0, n)| ≤ |h₀| v^{k−½} B(v) qⁿ`, `q = e^{−πy²/(8v)}`),
`summable_termDensity_zero_n`, `norm_unfoldG_le`, and **`exists_norm_unfoldG_le`**:
`|G_z(τ)| ≤ K v² e^{−πv/4}` on `ℍ` (near `v = 0` the factor `e^{−7πy²/(64v)}` absorbs every power
of `1/v`). `lintegral_strip_majorant_ne_top` (`∫_{strip} K v² e^{−rv} du dv/v² < ∞` through
`RankinSelberg.lintegral_upperHalfPlane` and `lintegral_rpow_mul_exp`) and
**`lintegral_strip_unfoldG_ne_top`**.

**Measurability.** `twKerTerm_eq_circleIntegral` (Cauchy's formula for the Taylor coefficient on
`|s| = 1`), `continuousAt_thetaMu0`, `twTermZN` and `continuous_twTermZN` (the closed form of
`twTerm_zero_n` is jointly continuous on `ℍ × ℂ`), `continuous_twTerm_zero_n`,
**`continuous_twKerTerm_zero_n`** (continuity of parametric interval integrals),
`continuous_termDensity_zero_n`, and **`measurable_unfoldG`** (a pointwise limit of continuous
partial sums).

The remaining steps of CS-4 (the `u`- and `v`-integrals and the match with `shimuraLift_eq`) are
in the construction sheet of `HalfBessel.lean`, which proves the closed form of the `v`-integral.

No named inputs. No novelty is claimed.

Classical: Rankin (1939) and Selberg (1940) for the unfolding; Cauchy's integral formula; the
domination is the standard one for theta lifts (Niwa, *Nagoya Math. J.* 56 (1975); Shintani,
*Nagoya Math. J.* 58 (1975); Borcherds, *Invent. Math.* 132 (1998), §7) `[memory]`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Elementary series bounds -/

/-- `Σ_{n ≥ 1} rⁿ = r (1 − r)⁻¹` over `ℕ+`. -/
theorem hasSum_pow_pnat {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ+ ↦ r ^ (n : ℕ)) (r * (1 - r)⁻¹) := by
  refine (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ r ^ n)).mpr ?_
  convert (hasSum_geometric_of_lt_one h0 h1).mul_left r using 1
  funext n
  ring

/-- `(1 − e^{−x})⁻¹ ≤ 1 + 1/x` for `x > 0` (from `x + 1 ≤ eˣ`). -/
theorem inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + 1 / x := by
  have hlt : Real.exp (-x) < 1 := by
    have := Real.exp_lt_exp.mpr (by linarith : -x < 0)
    rwa [Real.exp_zero] at this
  have hpos : 0 < 1 - Real.exp (-x) := by linarith
  have he : (x + 1) * Real.exp (-x) ≤ 1 := by
    have h1 := Real.add_one_le_exp x
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    calc (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := h2
  rw [inv_le_iff_one_le_mul₀ hpos]
  have key : (1 + 1 / x) * (1 - Real.exp (-x)) = 1 + (1 - (x + 1) * Real.exp (-x)) / x := by
    field_simp
    ring
  rw [key]
  have : 0 ≤ (1 - (x + 1) * Real.exp (-x)) / x := div_nonneg (by linarith) hx.le
  linarith

/-- `e^{−b n²} ≤ (e^{−b})ⁿ` for `b ≥ 0`, `n ≥ 1`. -/
theorem exp_neg_mul_sq_le_pow {b : ℝ} (hb : 0 ≤ b) (n : ℕ+) :
    Real.exp (-(b * ((n : ℕ) : ℝ) ^ 2)) ≤ Real.exp (-b) ^ (n : ℕ) := by
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have h2 : ((n : ℕ) : ℝ) ≤ ((n : ℕ) : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hb]

theorem summable_exp_sq_int {v : ℝ} (hv : 0 < v) :
    Summable fun j : ℤ ↦ Real.exp (-(π * (j : ℝ) ^ 2 * v)) := by
  have hI : 0 < (I * (v : ℂ)).im := by simpa using hv
  have := ((summable_jacobiTheta₂_term_iff 0 (I * (v : ℂ))).mpr hI).norm
  refine this.congr fun j ↦ ?_
  rw [norm_jacobiTheta₂_term]
  simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add, zero_im]
  ring_nf

/-- **The theta constant, bounded**: `Σ_{j ∈ ℤ} e^{−πj²v} ≤ 3 + 2/(πv)`. -/
theorem tsum_exp_sq_int_le {v : ℝ} (hv : 0 < v) :
    ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * v)) ≤ 3 + 2 / (π * v) := by
  set f : ℤ → ℝ := fun j ↦ Real.exp (-(π * (j : ℝ) ^ 2 * v)) with hf
  have hs : Summable f := summable_exp_sq_int hv
  have hev : Function.Even f := fun j ↦ by simp [hf]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hev hs]
  have hx : 0 < π * v := by positivity
  set r := Real.exp (-(π * v)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.mpr (by linarith : -(π * v) < 0)
    rwa [Real.exp_zero] at this
  have hle : ∀ n : ℕ+, f ((n : ℕ) : ℤ) ≤ r ^ (n : ℕ) := by
    intro n
    have := exp_neg_mul_sq_le_pow hx.le n
    simp only [hf, hr]
    convert this using 2
    push_cast
    ring
  have hsp : Summable fun n : ℕ+ ↦ f ((n : ℕ) : ℤ) := by
    refine hs.comp_injective fun a b h ↦ ?_
    exact PNat.coe_injective (by exact_mod_cast h)
  have h1 : ∑' n : ℕ+, f ((n : ℕ) : ℤ) ≤ r * (1 - r)⁻¹ :=
    hasSum_le hle hsp.hasSum (hasSum_pow_pnat hr0 hr1)
  have h2 : r * (1 - r)⁻¹ ≤ 1 + 1 / (π * v) := by
    have := inv_one_sub_exp_neg_le hx
    have hi : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
    calc r * (1 - r)⁻¹ ≤ 1 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_right hr1.le hi
      _ ≤ 1 + 1 / (π * v) := by rw [one_mul]; exact this
  have hf0 : f 0 = 1 := by simp [hf]
  rw [hf0, nsmul_eq_mul]
  have e : 2 / (π * v) = 2 * (1 / (π * v)) := by ring
  push_cast
  linarith

/-- `xᴺ e^{−εx} ≤ N!/εᴺ` for `x ≥ 0` (from `(εx)ᴺ/N! ≤ e^{εx}`). -/
theorem pow_mul_exp_neg_le (N : ℕ) {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    x ^ N * Real.exp (-(ε * x)) ≤ N.factorial / ε ^ N := by
  have h := Real.pow_div_factorial_le_exp (x := ε * x) (by positivity) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hεN : 0 < ε ^ N := pow_pos hε N
  rw [div_le_iff₀ hf] at h
  have he : Real.exp (ε * x) * Real.exp (-(ε * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_div_iff₀ hεN]
  have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(ε * x))).le
  rw [mul_pow] at h2
  calc x ^ N * Real.exp (-(ε * x)) * ε ^ N = ε ^ N * x ^ N * Real.exp (-(ε * x)) := by ring
    _ ≤ Real.exp (ε * x) * N.factorial * Real.exp (-(ε * x)) := h2
    _ = N.factorial := by rw [mul_right_comm, he, one_mul]

/-- **The absorption**: with `w = v + v⁻¹` and `ε = min(π/4, c)`,
`wᴹ e^{−πv/2} e^{−c/v} ≤ ((M + 2)!/ε^{M+2}) v² e^{−πv/4}`
(`e^{−πv/4 − c/v} ≤ e^{−εw}` and `1 ≤ v²w²`). -/
theorem absorb_le {v c : ℝ} (hv : 0 < v) (hc : 0 < c) (M : ℕ) :
    (v + v⁻¹) ^ M * Real.exp (-(π * v / 2)) * Real.exp (-(c / v)) ≤
      (M + 2).factorial / min (π / 4) c ^ (M + 2) * (v ^ 2 * Real.exp (-(π / 4 * v))) := by
  set ε := min (π / 4) c with hεdef
  set w := v + v⁻¹ with hw
  have hε : 0 < ε := lt_min (by positivity) hc
  have hw0 : 0 ≤ w := by positivity
  have hεw : Real.exp (-(π * v / 2)) * Real.exp (-(c / v)) ≤
      Real.exp (-(π / 4 * v)) * Real.exp (-(ε * w)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h1 : ε ≤ π / 4 := min_le_left _ _
    have h2 : ε ≤ c := min_le_right _ _
    have h3 : ε * v ≤ π / 4 * v := mul_le_mul_of_nonneg_right h1 hv.le
    have h4 : ε * v⁻¹ ≤ c / v := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hv.le)
    have e : ε * w = ε * v + ε * v⁻¹ := by rw [hw]; ring
    rw [e]
    linarith
  have hvw : 1 ≤ v ^ 2 * w ^ 2 := by
    have : v * w = v ^ 2 + 1 := by rw [hw]; field_simp
    nlinarith [sq_nonneg v]
  have hpow := pow_mul_exp_neg_le (M + 2) hε hw0
  have hA : 0 ≤ w ^ M * (Real.exp (-(π / 4 * v)) * Real.exp (-(ε * w))) := by positivity
  calc w ^ M * Real.exp (-(π * v / 2)) * Real.exp (-(c / v))
      = w ^ M * (Real.exp (-(π * v / 2)) * Real.exp (-(c / v))) := by ring
    _ ≤ w ^ M * (Real.exp (-(π / 4 * v)) * Real.exp (-(ε * w))) :=
        mul_le_mul_of_nonneg_left hεw (by positivity)
    _ ≤ (v ^ 2 * w ^ 2) * (w ^ M * (Real.exp (-(π / 4 * v)) * Real.exp (-(ε * w)))) :=
        le_mul_of_one_le_left hA hvw
    _ = v ^ 2 * Real.exp (-(π / 4 * v)) * (w ^ (M + 2) * Real.exp (-(ε * w))) := by ring
    _ ≤ v ^ 2 * Real.exp (-(π / 4 * v)) * ((M + 2).factorial / ε ^ (M + 2)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-! ## The bound on `h₀` -/

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

/-- **`h₀` on all of `ℍ`**: `|h₀(τ)| ≤ A (v + v⁻¹)^{k} e^{−πv/2}`, `k = λ + 1`
(`e^{−πv/2}` decay for `v ≥ 1` from `exists_norm_hMu_le_exp`; for `v < 1` the bounded
Petersson density `|h₀|² v^{k−½} ≤ P` of `PlusCuspBound`, and `|h₀| ≤ 1 + |h₀|²`). -/
theorem exists_norm_hMu0_le (hk : Even ((lam : ℤ) + 1)) :
    ∃ A, 0 ≤ A ∧ ∀ τ : ℍ,
      ‖H.hMu0 τ‖ ≤ A * (τ.im + τ.im⁻¹) ^ (lam + 1) * Real.exp (-(π * τ.im / 2)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hMu_le_exp H one_pos
  obtain ⟨P, hP⟩ := exists_bound_petNorm H hk
  have hP0 : 0 ≤ P := (petNorm_nonneg H UpperHalfPlane.I).trans (hP _)
  refine ⟨C + (1 + P) * Real.exp (π / 2), by positivity, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set w := v + v⁻¹ with hw
  have hvi : 0 < v⁻¹ := inv_pos.mpr hv
  have hw1 : 1 ≤ w := by
    rcases le_or_gt 1 v with h | h
    · linarith
    · have : 1 < v⁻¹ := (one_lt_inv₀ hv).mpr h
      linarith
  have hW : 1 ≤ w ^ (lam + 1) := one_le_pow₀ hw1
  have hE : 0 < Real.exp (-(π * v / 2)) := Real.exp_pos _
  rcases le_or_gt 1 v with h1 | h1
  · have h := (hC τ (by simpa using h1)).1
    simp only [UpperHalfPlane.coe_im] at h
    calc ‖H.hMu0 τ‖ ≤ C * Real.exp (-(π * v / 2)) := h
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
    have h2 : ‖H.hMu0 τ‖ ^ 2 * v ^ ((lam : ℝ) + 1 / 2) ≤ P := by
      have : 0 ≤ ‖H.hMu1 τ‖ ^ 2 * v ^ ((lam : ℝ) + 1 / 2) := by positivity
      nlinarith
    have hinv1 : 1 ≤ v⁻¹ := ((one_lt_inv₀ hv).mpr h1).le
    have h3 : (v ^ ((lam : ℝ) + 1 / 2))⁻¹ ≤ w ^ (lam + 1) := by
      rw [← Real.inv_rpow hv.le]
      calc v⁻¹ ^ ((lam : ℝ) + 1 / 2) ≤ v⁻¹ ^ (((lam + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hinv1 (by push_cast; linarith)
        _ = v⁻¹ ^ (lam + 1) := Real.rpow_natCast _ _
        _ ≤ w ^ (lam + 1) := pow_le_pow_left₀ hvi.le (by linarith) _
    have h4 : ‖H.hMu0 τ‖ ^ 2 ≤ P * w ^ (lam + 1) := by
      have : ‖H.hMu0 τ‖ ^ 2 ≤ P * (v ^ ((lam : ℝ) + 1 / 2))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hV]; exact h2
      exact this.trans (mul_le_mul_of_nonneg_left h3 hP0)
    have h5 : ‖H.hMu0 τ‖ ≤ 1 + ‖H.hMu0 τ‖ ^ 2 := by nlinarith [norm_nonneg (H.hMu0 τ)]
    have h6 : 1 ≤ Real.exp (π / 2) * Real.exp (-(π * v / 2)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    calc ‖H.hMu0 τ‖ ≤ (1 + P) * w ^ (lam + 1) := by nlinarith
      _ ≤ (1 + P) * w ^ (lam + 1) * (Real.exp (π / 2) * Real.exp (-(π * v / 2))) :=
          le_mul_of_one_le_right (by positivity) h6
      _ ≤ (C + (1 + P) * Real.exp (π / 2)) * w ^ (lam + 1) * Real.exp (-(π * v / 2)) := by
          have : 0 ≤ C * w ^ (lam + 1) * Real.exp (-(π * v / 2)) := by positivity
          nlinarith

/-! ## The `(0, n)`-terms and `G_z`, bounded -/

/-- The `n`-free factor of the bound `norm_twKerTerm_zero_n_le`:
`λ! · 2 e^{πy²/(64v)} Σ_j e^{−πj²v} / (πy²/16)^λ`. -/
noncomputable def kerB (lam : ℕ) (z : ℍ) (v : ℝ) : ℝ :=
  lam.factorial * (2 * Real.exp (π * z.im ^ 2 / (64 * v)) *
    ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * v))) / (π * z.im ^ 2 / 16) ^ lam

theorem kerB_nonneg (lam : ℕ) (z : ℍ) (v : ℝ) : 0 ≤ kerB lam z v := by
  have hy := z.im_pos
  have : 0 ≤ ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * v)) :=
    tsum_nonneg fun j ↦ (Real.exp_pos _).le
  unfold kerB
  positivity

/-- `|F_z(τ; 0, n)| ≤ |h₀(τ)| v^{k−½} B(v) qⁿ` with `q = e^{−πy²/(8v)}`. -/
theorem norm_termDensity_zero_n_le (z τ : ℍ) (n : ℕ+) :
    ‖termDensity H z τ (0, ((n : ℕ) : ℤ))‖ ≤
      ‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) * kerB lam z τ.im *
        Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (n : ℕ) := by
  have hv := τ.im_pos
  have hy := z.im_pos
  have hV : 0 ≤ τ.im ^ ((lam : ℝ) + 1 / 2) := Real.rpow_nonneg hv.le _
  rw [termDensity_zero_n, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hV]
  have hK := norm_twKerTerm_zero_n_le τ.im_pos z lam (n := ((n : ℕ) : ℤ))
    (by exact_mod_cast n.pos)
  simp only [UpperHalfPlane.coe_im] at hK
  have hq : Real.exp (-(π * z.im ^ 2 * (((n : ℕ) : ℤ) : ℝ) ^ 2 / (8 * τ.im))) ≤
      Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (n : ℕ) := by
    have := exp_neg_mul_sq_le_pow (b := π * z.im ^ 2 / (8 * τ.im)) (by positivity) n
    convert this using 3
    push_cast
    ring
  have hΘ : 0 ≤ ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * τ.im)) :=
    tsum_nonneg fun j ↦ (Real.exp_pos _).le
  have hK' : ‖twKerTerm lam 0 (τ : ℂ) z (0, ((n : ℕ) : ℤ))‖ ≤
      kerB lam z τ.im * Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (n : ℕ) := by
    refine hK.trans ?_
    unfold kerB
    rw [Real.exp_add]
    have hR : 0 < (π * z.im ^ 2 / 16) ^ lam := by positivity
    set A := Real.exp (-(π * z.im ^ 2 * (((n : ℕ) : ℤ) : ℝ) ^ 2 / (8 * τ.im)))
    set B := Real.exp (π * z.im ^ 2 / (64 * τ.im))
    set Θ := ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * τ.im))
    have hB : 0 ≤ lam.factorial * (2 * B * Θ) / (π * z.im ^ 2 / 16) ^ lam := by positivity
    calc lam.factorial * (2 * (A * B) * Θ) / (π * z.im ^ 2 / 16) ^ lam =
          lam.factorial * (2 * B * Θ) / (π * z.im ^ 2 / 16) ^ lam * A := by ring
      _ ≤ lam.factorial * (2 * B * Θ) / (π * z.im ^ 2 / 16) ^ lam *
          Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (n : ℕ) :=
        mul_le_mul_of_nonneg_left hq hB
  calc ‖H.hMu0 τ‖ * ‖twKerTerm lam 0 (τ : ℂ) z (0, ((n : ℕ) : ℤ))‖ * τ.im ^ ((lam : ℝ) + 1 / 2)
      = ‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
          ‖twKerTerm lam 0 (τ : ℂ) z (0, ((n : ℕ) : ℤ))‖ := by ring
    _ ≤ ‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) *
          (kerB lam z τ.im * Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) ^ (n : ℕ)) :=
        mul_le_mul_of_nonneg_left hK' (by positivity)
    _ = _ := by ring

theorem exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by
  have := Real.exp_lt_exp.mpr (by linarith : -x < 0)
  rwa [Real.exp_zero] at this

theorem summable_termDensity_zero_n (z τ : ℍ) :
    Summable fun n : ℕ+ ↦ termDensity H z τ (0, ((n : ℕ) : ℤ)) := by
  have hq1 := exp_neg_lt_one (x := π * z.im ^ 2 / (8 * τ.im))
    (by have := z.im_pos; have := τ.im_pos; positivity)
  exact Summable.of_norm_bounded
    ((hasSum_pow_pnat (Real.exp_pos _).le hq1).mul_left _).summable
    (norm_termDensity_zero_n_le H z τ)

/-- `|G_z(τ)| ≤ |h₀(τ)| v^{k−½} B(v) q (1 − q)⁻¹`. -/
theorem norm_unfoldG_le (z τ : ℍ) :
    ‖unfoldG H z τ‖ ≤ ‖H.hMu0 τ‖ * τ.im ^ ((lam : ℝ) + 1 / 2) * kerB lam z τ.im *
      (Real.exp (-(π * z.im ^ 2 / (8 * τ.im))) *
        (1 - Real.exp (-(π * z.im ^ 2 / (8 * τ.im))))⁻¹) := by
  have hq1 := exp_neg_lt_one (x := π * z.im ^ 2 / (8 * τ.im))
    (by have := z.im_pos; have := τ.im_pos; positivity)
  exact tsum_of_norm_bounded ((hasSum_pow_pnat (Real.exp_pos _).le hq1).mul_left _)
    (norm_termDensity_zero_n_le H z τ)

theorem one_le_add_inv {v : ℝ} (hv : 0 < v) : 1 ≤ v + v⁻¹ := by
  rcases le_or_gt 1 v with h | h
  · have := inv_pos.mpr hv; linarith
  · have : 1 < v⁻¹ := (one_lt_inv₀ hv).mpr h
    linarith

/-- **The pointwise majorant of `G_z`**: `|G_z(τ)| ≤ K v² e^{−πv/4}` on all of `ℍ`. -/
theorem exists_norm_unfoldG_le (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    ∃ K, 0 ≤ K ∧ ∀ τ : ℍ, ‖unfoldG H z τ‖ ≤ K * (τ.im ^ 2 * Real.exp (-(π / 4 * τ.im))) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_hMu0_le H hk
  have hy := z.im_pos
  have hc : 0 < 7 * π * z.im ^ 2 / 64 := by positivity
  set K₀ := A * (lam.factorial * 2 * (3 + 2 / π) * (1 + 8 / (π * z.im ^ 2)) /
    (π * z.im ^ 2 / 16) ^ lam) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set M := 2 * lam + 4 with hM
  refine ⟨K₀ * ((M + 2).factorial / min (π / 4) (7 * π * z.im ^ 2 / 64) ^ (M + 2)),
    by have := lt_min (by positivity : 0 < π / 4) hc; positivity, fun τ ↦ ?_⟩
  have hv := τ.im_pos
  set v := τ.im with hvdef
  set w := v + v⁻¹ with hw
  have hw1 : 1 ≤ w := one_le_add_inv hv
  have hvw : v ≤ w := by have := inv_pos.mpr hv; linarith
  have hiw : v⁻¹ ≤ w := by linarith
  set q := Real.exp (-(π * z.im ^ 2 / (8 * v))) with hqdef
  have hx : 0 < π * z.im ^ 2 / (8 * v) := by positivity
  have hq1 : q < 1 := exp_neg_lt_one hx
  set Θ := ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * v)) with hΘdef
  have hΘ0 : 0 ≤ Θ := tsum_nonneg fun j ↦ (Real.exp_pos _).le
  -- the four factor bounds
  have hh := hA τ
  have hV : v ^ ((lam : ℝ) + 1 / 2) ≤ w ^ (lam + 1) := by
    calc v ^ ((lam : ℝ) + 1 / 2) ≤ w ^ ((lam : ℝ) + 1 / 2) :=
          Real.rpow_le_rpow hv.le hvw (by positivity)
      _ ≤ w ^ (((lam + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hw1 (by push_cast; linarith)
      _ = w ^ (lam + 1) := Real.rpow_natCast _ _
  have hΘ : Θ ≤ (3 + 2 / π) * w := by
    have h := tsum_exp_sq_int_le hv
    have e : 2 / (π * v) = 2 / π * v⁻¹ := by field_simp
    have h2 : 2 / π * v⁻¹ ≤ 2 / π * w := mul_le_mul_of_nonneg_left hiw (by positivity)
    nlinarith
  have hq : (1 - q)⁻¹ ≤ (1 + 8 / (π * z.im ^ 2)) * w := by
    have h := inv_one_sub_exp_neg_le hx
    have e : 1 / (π * z.im ^ 2 / (8 * v)) = 8 / (π * z.im ^ 2) * v := by field_simp
    have h2 : 8 / (π * z.im ^ 2) * v ≤ 8 / (π * z.im ^ 2) * w :=
      mul_le_mul_of_nonneg_left hvw (by positivity)
    rw [e] at h
    nlinarith
  have hexp : Real.exp (π * z.im ^ 2 / (64 * v)) * q = Real.exp (-(7 * π * z.im ^ 2 / 64 / v)) := by
    rw [hqdef, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hq0 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  have hL1 : ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) :=
    mul_le_mul hh hV (Real.rpow_nonneg hv.le _) (by positivity)
  have hL2 : ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * Θ ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) * ((3 + 2 / π) * w) :=
    mul_le_mul hL1 hΘ hΘ0 (by positivity)
  have hL3 : ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ ≤
      (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) * ((3 + 2 / π) * w) *
        ((1 + 8 / (π * z.im ^ 2)) * w) :=
    mul_le_mul hL2 hq hq0 (by positivity)
  have hE0 : 0 ≤ lam.factorial * 2 / (π * z.im ^ 2 / 16) ^ lam *
      Real.exp (-(7 * π * z.im ^ 2 / 64 / v)) := by positivity
  calc ‖unfoldG H z τ‖ ≤ ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * kerB lam z v * (q * (1 - q)⁻¹) :=
        norm_unfoldG_le H z τ
    _ = ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ *
          (lam.factorial * 2 / (π * z.im ^ 2 / 16) ^ lam *
            (Real.exp (π * z.im ^ 2 / (64 * v)) * q)) := by
        unfold kerB; ring
    _ = ‖H.hMu0 τ‖ * v ^ ((lam : ℝ) + 1 / 2) * Θ * (1 - q)⁻¹ *
          (lam.factorial * 2 / (π * z.im ^ 2 / 16) ^ lam *
            Real.exp (-(7 * π * z.im ^ 2 / 64 / v))) := by rw [hexp]
    _ ≤ (A * w ^ (lam + 1) * Real.exp (-(π * v / 2))) * w ^ (lam + 1) * ((3 + 2 / π) * w) *
          ((1 + 8 / (π * z.im ^ 2)) * w) *
          (lam.factorial * 2 / (π * z.im ^ 2 / 16) ^ lam *
            Real.exp (-(7 * π * z.im ^ 2 / 64 / v))) :=
        mul_le_mul_of_nonneg_right hL3 hE0
    _ = K₀ * (w ^ M * Real.exp (-(π * v / 2)) * Real.exp (-(7 * π * z.im ^ 2 / 64 / v))) := by
        rw [hK₀, hM]; ring
    _ ≤ K₀ * ((M + 2).factorial / min (π / 4) (7 * π * z.im ^ 2 / 64) ^ (M + 2) *
          (v ^ 2 * Real.exp (-(π / 4 * v)))) :=
        mul_le_mul_of_nonneg_left (absorb_le hv hc M) hK₀0
    _ = _ := by ring

/-! ## The strip integral of the majorant -/

section Strip

open TauTrack.RankinSelberg TauTrack.Haberland Set

/-- `∫_{strip} K v² e^{−rv} dμ = ∫_0^1 ∫_0^∞ K e^{−rv} dv du < ∞`. -/
theorem lintegral_strip_majorant_ne_top {K r : ℝ} (hK : 0 ≤ K) (hr : 0 < r) :
    ∫⁻ τ in strip, ENNReal.ofReal (K * (τ.im ^ 2 * Real.exp (-(r * τ.im)))) ≠ ⊤ := by
  have hG : Measurable fun τ : ℍ ↦ ENNReal.ofReal (K * (τ.im ^ 2 * Real.exp (-(r * τ.im)))) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    have := UpperHalfPlane.continuous_im
    fun_prop
  rw [lintegral_upperHalfPlane _ hG measurableSet_strip, toC_preimage_strip]
  have hint : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ),
      ENNReal.ofReal ((p.2 ^ 2)⁻¹) * ENNReal.ofReal (K *
        ((UpperHalfPlane.ofComplex (toC p)).im ^ 2 *
          Real.exp (-(r * (UpperHalfPlane.ofComplex (toC p)).im)))) =
        ENNReal.ofReal (K * Real.exp (-(r * p.2))) := by
    rintro p ⟨-, hp⟩
    have hp' : (0 : ℝ) < p.2 := hp
    rw [ofComplex_toC hp', im_pt, ← ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg _))]
    congr 1
    field_simp
  rw [setLIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioi) hint]
  have hΦ : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (K * Real.exp (-(r * p.2))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hΦ.aemeasurable]
  have hin : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (K * Real.exp (-(r * y))) =
      ENNReal.ofReal (K * ((1 / r) ^ (1 : ℝ) * Real.Gamma 1)) := by
    rw [← lintegral_rpow_mul_exp one_pos hr hK]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp
  simp only [hin, setLIntegral_const, Real.volume_Ico]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end Strip

/-- **CS-4(3′b)**: `∫_{strip} |G_z| dμ < ∞`. -/
theorem lintegral_strip_unfoldG_ne_top (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    ∫⁻ τ in TauTrack.RankinSelberg.strip, ‖unfoldG H z τ‖ₑ ≠ ⊤ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_unfoldG_le H hk z
  refine ne_top_of_le_ne_top (lintegral_strip_majorant_ne_top hK0 (by positivity : 0 < π / 4))
    (lintegral_mono fun τ ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK τ)

/-! ## Measurability: Cauchy's formula for the `(0, n)`-terms -/

/-- **Cauchy's formula** for the Taylor coefficient:
`∂_s^λ T|₀ = (λ!/(2πi)) ∮_{|s| = 1} s^{−λ−1} T(s) ds`. -/
theorem twKerTerm_eq_circleIntegral {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ)
    (p : ℤ × ℤ) :
    twKerTerm lam μ τ z p = (lam.factorial / (2 * π * I)) *
      ∮ s in C(0, 1), (1 / s ^ (lam + 1)) • twTerm μ τ z s p := by
  have hd := differentiable_twTerm hτ z μ p
  have h := hd.differentiableOn.circleIntegral_one_div_sub_center_pow_smul (c := 0) (R := 1)
    one_pos lam
  simp only [sub_zero] at h
  rw [h]
  unfold twKerTerm
  have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hf : (lam.factorial : ℂ) ≠ 0 := by exact_mod_cast lam.factorial_ne_zero
  have e : (lam.factorial : ℂ) / (2 * π * I) * (2 * π * I / lam.factorial) = 1 := by
    field_simp
  rw [smul_eq_mul, ← mul_assoc, e, one_mul]

/-- `(τ, w) ↦ θ_{1,0}(τ, w)` is continuous at every point with `Im τ > 0`. -/
theorem continuousAt_thetaMu0 {p : ℂ × ℂ} (hp : 0 < p.1.im) :
    ContinuousAt (fun p : ℂ × ℂ ↦ thetaMu0 p.1 p.2) p := by
  have h2 : 0 < (2 * p.1).im := by simp; linarith
  have hJ : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ jacobiTheta₂ q.1 q.2) (2 * p.2, 2 * p.1) :=
    (hasFDerivAt_jacobiTheta₂ _ h2).differentiableAt
  have hmap : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (2 * p.2, 2 * p.1)) p := by fun_prop
  exact (hJ.comp p hmap).continuousAt

/-- The `(0, n)`-term in the closed form `twTerm_zero_n`, as a function on `ℍ × ℂ`. -/
noncomputable def twTermZN (z : ℍ) (n : ℤ) (q : ℍ × ℂ) : ℂ :=
  2 * I * chiM4 n * cexp (-(π * (z.im * n / 2 + I * q.2 / (π * z.im)) ^ 2 / (q.1 : ℂ).im)) *
    thetaMu0 (q.1 : ℂ) (z.re * n / 2 + q.2 / (π * z.im))

theorem continuous_twTermZN (z : ℍ) (n : ℤ) : Continuous (twTermZN z n) := by
  have hc : Continuous fun q : ℍ × ℂ ↦ (q.1 : ℂ) :=
    UpperHalfPlane.continuous_coe.comp continuous_fst
  have hw : Continuous fun q : ℍ × ℂ ↦ (z.re : ℂ) * n / 2 + q.2 / (π * z.im) := by
    fun_prop
  have hθ : Continuous fun q : ℍ × ℂ ↦
      thetaMu0 (q.1 : ℂ) ((z.re : ℂ) * n / 2 + q.2 / (π * z.im)) := by
    refine continuous_iff_continuousAt.mpr fun q ↦ ?_
    have h1 := continuousAt_thetaMu0 (p := ((q.1 : ℂ), (z.re : ℂ) * n / 2 + q.2 / (π * z.im)))
      (by simpa using q.1.im_pos)
    exact h1.comp (f := fun q : ℍ × ℂ ↦ ((q.1 : ℂ), (z.re : ℂ) * n / 2 + q.2 / (π * z.im)))
      (hc.prodMk hw).continuousAt
  have hv : Continuous fun q : ℍ × ℂ ↦ (((q.1 : ℂ).im : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_im.comp hc)
  have hv0 : ∀ q : ℍ × ℂ, (((q.1 : ℂ).im : ℝ) : ℂ) ≠ 0 := fun q ↦ by
    have := q.1.im_pos
    exact_mod_cast this.ne'
  have hnum : Continuous fun q : ℍ × ℂ ↦
      (π : ℂ) * ((z.im : ℂ) * n / 2 + I * q.2 / (π * z.im)) ^ 2 := by fun_prop
  exact (continuous_const.mul ((hnum.div hv hv0).neg.cexp)).mul hθ

/-- Joint continuity of `(τ, s) ↦ T⁰_{(0,n)}(τ, z; s)` on `ℍ × ℂ`. -/
theorem continuous_twTerm_zero_n (z : ℍ) (n : ℤ) :
    Continuous fun q : ℍ × ℂ ↦ twTerm 0 (q.1 : ℂ) z q.2 (0, n) :=
  (continuous_twTermZN z n).congr fun q ↦ (twTerm_zero_n q.1.im_pos z q.2 n).symm

/-- **CS-4(3′e)**: `τ ↦ ∂_s^λ T⁰_{(0,n)}(τ, z)|₀` is continuous on `ℍ` (Cauchy's formula and
continuity of parametric integrals). -/
theorem continuous_twKerTerm_zero_n (z : ℍ) (lam : ℕ) (n : ℤ) :
    Continuous fun τ : ℍ ↦ twKerTerm lam 0 (τ : ℂ) z (0, n) := by
  refine Continuous.congr ?_ fun τ ↦ (twKerTerm_eq_circleIntegral τ.im_pos z lam 0 (0, n)).symm
  refine continuous_const.mul ?_
  unfold circleIntegral
  have hcm : Continuous fun q : ℍ × ℝ ↦ circleMap 0 1 q.2 :=
    (continuous_circleMap 0 1).comp continuous_snd
  have hne : ∀ q : ℍ × ℝ, circleMap 0 1 q.2 ^ (lam + 1) ≠ 0 := fun q ↦
    pow_ne_zero _ (circleMap_ne_center one_ne_zero)
  have ht : Continuous fun q : ℍ × ℝ ↦ twTerm 0 (q.1 : ℂ) z (circleMap 0 1 q.2) (0, n) := by
    have h := (continuous_twTerm_zero_n z n).comp (continuous_fst.prodMk hcm)
    exact h
  have hd : Continuous fun q : ℍ × ℝ ↦ deriv (circleMap 0 1) q.2 := by
    simp only [deriv_circleMap]
    exact hcm.mul continuous_const
  have hF : Continuous fun q : ℍ × ℝ ↦ deriv (circleMap 0 1) q.2 •
      ((1 / circleMap 0 1 q.2 ^ (lam + 1)) • twTerm 0 (q.1 : ℂ) z (circleMap 0 1 q.2) (0, n)) :=
    hd.smul ((continuous_const.div (hcm.pow _) hne).smul ht)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (τ : ℍ) (θ : ℝ) ↦ deriv (circleMap 0 1) θ •
      ((1 / circleMap 0 1 θ ^ (lam + 1)) • twTerm 0 (τ : ℂ) z (circleMap 0 1 θ) (0, n)))
    hF 0 (2 * π)

/-- Continuity of the `(0, n)`-term of the density on `ℍ`. -/
theorem continuous_termDensity_zero_n (z : ℍ) (n : ℤ) :
    Continuous fun τ : ℍ ↦ termDensity H z τ (0, n) := by
  simp only [termDensity_zero_n]
  refine ((continuous_hMu0 H).mul
    (continuous_conj.comp (continuous_twKerTerm_zero_n z lam n))).mul ?_
  exact continuous_ofReal.comp
    (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ Or.inr (by positivity))

/-- **CS-4(3′a)**: `G_z` is measurable (a pointwise limit of continuous partial sums). -/
theorem measurable_unfoldG (z : ℍ) : Measurable (unfoldG H z) := by
  refine measurable_of_tendsto_metrizable (f := fun N τ ↦
    ∑ i ∈ Finset.range N, termDensity H z τ (0, (((i + 1 : ℕ)) : ℤ)))
    (fun N ↦ Finset.measurable_sum _ fun i _ ↦
      (continuous_termDensity_zero_n H z _).measurable) ?_
  refine tendsto_pi_nhds.mpr fun τ ↦ ?_
  have hs := (summable_termDensity_zero_n H z τ).hasSum
  have h2 := (hasSum_pnat_iff_hasSum_succ
    (f := fun m : ℕ ↦ termDensity H z τ (0, (m : ℤ)))).mp hs
  exact h2.tendsto_sum_nat

/-- **CS-4(3), unconditional**: `Φ(z) = y ∫_{strip} G_z dμ` for every `z ∈ ℍ`. -/
theorem shkLift_eq_strip' (hk : Even ((lam : ℤ) + 1)) (z : ℍ) :
    shkLift H z = (z.im : ℂ) * ∫ τ in TauTrack.RankinSelberg.strip, unfoldG H z τ :=
  shkLift_eq_strip H hk z (measurable_unfoldG H z) (lintegral_strip_unfoldG_ne_top H hk z)

end TauTrack.ShimuraKohnen
