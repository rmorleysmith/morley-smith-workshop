import TauTrack.S73.BolzaThetaNull
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Jacobi's `θ₃(τ)² = 2K/π` by the AGM, at `τ = √−2`

S73 (`docs/S73-PLAN.md` §8.26). On the imaginary axis the squares `θ₃(iy)²` and `θ₄(iy)²` are
positive reals, and Landen's formulas (`BolzaThetaNull`, from the split at `diag(τ, τ)`) say that
doubling `y` replaces them by their arithmetic and geometric means:

  `θ₃(2τ)² = (θ₃(τ)² + θ₄(τ)²)/2`,  `θ₄(2τ)² = θ₃(τ)θ₄(τ)`  (`landen_three_four`).

Both tend to `1` at the cusp (TauCeti's `tendsto_jacobiTheta_comap_im_atTop`), so the
arithmetic-geometric mean is `1`: **`agm θ₃(iy)² θ₄(iy)² = 1`** (`agm_theta_sq`, Mathlib's
`NNReal.agm`). With Gauss's `K(k) = π/(2 agm(1, k'))` (TauCeti's `legendreK_eq_pi_div_two_mul_agm`)
and `k' = θ₄²/θ₃²` this is Jacobi's `θ₃(iy)² = 2K(k)/π`.

At `y = √2` the complementary modulus is `θ₄(√−2)²/θ₃(√−2)² = √(2√2 − 2) = √(1 − (√2 − 1)²)`
(`Θ_zero_half_ω_pow_four`: inversion and Landen give `θ₄⁴ = 2θ₂²θ₃²`, and §8.26's singular modulus
gives `θ₂² = (√2 − 1)θ₃²`). So

* **`Θ_ω_sq_eq_legendreK`**: `θ₃(√−2)² = (2/π) K(√2 − 1)`.

Positivity: `θ₄(iy) = θ(1 + iy) > 0` (TauCeti's `jacobiTheta_one_add_I_mul_pos`), and
`θ₃(iy) = θ₄(2iy)²/θ₄(iy) > 0` by Landen.
-/

open Complex Filter Topology
open scoped Real NNReal ComplexOrder

namespace TauTrack.S73.ThetaAGM

open BolzaTheta BolzaThetaTransform BolzaThetaRatio BolzaThetaValues BolzaThetaNull

/-! ## `θ[½; ½] = 0` and the fourth Landen formula -/

theorem neg_cexp (w : ℂ) : -cexp w = cexp (π * I + w) := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- `Θ[½; ½] = 0`: the terms at `s` and `−1 − s` cancel. -/
theorem Θ_half_half (τ : ℂ) : Θ (1 / 2) (1 / 2) τ = 0 := by
  have h : ∑' s : ℤ, thTerm (1 / 2) (1 / 2) τ s = ∑' s : ℤ, -thTerm (1 / 2) (1 / 2) τ s := by
    rw [← (Equiv.subLeft (-1 : ℤ)).tsum_eq (thTerm (1 / 2) (1 / 2) τ)]
    refine tsum_congr fun s => ?_
    simp only [Equiv.subLeft_apply, thTerm]
    rw [neg_cexp]
    exact cexp_eq_of_eq_add (-s - 1) (by push_cast; ring)
  rw [tsum_neg] at h
  have h' : Θ (1 / 2) (1 / 2) τ = -Θ (1 / 2) (1 / 2) τ := h
  linear_combination h' / 2

/-- **Landen**: `θ₄(τ)θ₃(τ) = θ₄(2τ)²`. -/
theorem landen_three_four {τ : ℂ} (hτ : 0 < τ.im) :
    Θ 0 (1 / 2) τ * Θ 0 0 τ = Θ 0 (1 / 2) (2 * τ) ^ 2 := by
  have h := landen_gen 0 0 1 0 hτ
  rw [show ((0 : ℝ) + 0) / 4 = 0 by norm_num, show ((1 : ℝ) + 0) / 2 = 1 / 2 by norm_num,
    show ((0 : ℝ) - 0) / 4 = 0 by norm_num, show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num,
    show (0 : ℝ) / 2 = 0 by norm_num, zero_add, Θ_half_half] at h
  linear_combination h

/-- `θ₄(τ) = θ₃(τ + 1)`. -/
theorem Θ_zero_half_eq (τ : ℂ) : Θ 0 (1 / 2) τ = Θ 0 0 (τ + 1) := by
  rw [Θ, Θ]
  refine tsum_congr fun s => ?_
  rw [thTerm, thTerm]
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self s
  have hm' : (s : ℂ) * ((s : ℂ) - 1) = (m : ℂ) + m := by exact_mod_cast hm
  exact cexp_eq_of_eq_add (-m) (by push_cast; linear_combination (-π * I) * hm')

/-! ## Positivity on the imaginary axis -/

theorem im_I_mul (y : ℝ) : (I * (y : ℂ)).im = y := by simp

theorem im_I_mul_add_one (y : ℝ) : (I * (y : ℂ) + 1).im = y := by simp

/-- A positive element of `ℂ` (in the `ComplexOrder`) is a positive real. -/
theorem eq_re_of_pos {z : ℂ} (h : 0 < z) : z = (z.re : ℂ) ∧ 0 < z.re := by
  obtain ⟨h1, h2⟩ := Complex.lt_def.1 h
  exact ⟨Complex.ext (by simp) (by simp [← h2]), h1⟩

/-- `θ₄(iy)` is a positive real. -/
theorem Θ_zero_half_pos {y : ℝ} (hy : 0 < y) :
    Θ 0 (1 / 2) (I * y) = ((Θ 0 (1 / 2) (I * y)).re : ℂ) ∧ 0 < (Θ 0 (1 / 2) (I * y)).re := by
  have h1 : 0 < (I * y + 1).im := by simpa using hy
  have h := TauCeti.jacobiTheta_one_add_I_mul_pos hy
  rw [add_comm, ← Θ_zero_zero_eq_jacobiTheta h1, ← Θ_zero_half_eq] at h
  exact eq_re_of_pos h

/-- `θ₃(iy)` is a positive real: `θ₃(iy) = θ₄(2iy)²/θ₄(iy)`. -/
theorem Θ_zero_zero_pos {y : ℝ} (hy : 0 < y) :
    Θ 0 0 (I * y) = ((Θ 0 0 (I * y)).re : ℂ) ∧ 0 < (Θ 0 0 (I * y)).re := by
  obtain ⟨e1, p1⟩ := Θ_zero_half_pos hy
  obtain ⟨e2, p2⟩ := Θ_zero_half_pos (by positivity : 0 < 2 * y)
  have hL := landen_three_four (τ := I * y) (by simpa using hy)
  rw [show 2 * (I * y) = I * ((2 * y : ℝ) : ℂ) by push_cast; ring] at hL
  have hne : Θ 0 (1 / 2) (I * y) ≠ 0 := by
    rw [e1]
    exact_mod_cast p1.ne'
  have e : Θ 0 0 (I * y) =
      (((Θ 0 (1 / 2) (I * ((2 * y : ℝ) : ℂ))).re ^ 2 / (Θ 0 (1 / 2) (I * y)).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_pow, ← e2, ← e1, eq_div_iff hne, mul_comm, hL]
  rw [e, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

/-! ## The AGM -/

/-- `θ₃(iy)` as a real number. -/
noncomputable def t3 (y : ℝ) : ℝ := (Θ 0 0 (I * y)).re

/-- `θ₄(iy)` as a real number. -/
noncomputable def t4 (y : ℝ) : ℝ := (Θ 0 (1 / 2) (I * y)).re

theorem Θ_zero_zero_eq_t3 {y : ℝ} (hy : 0 < y) : Θ 0 0 (I * y) = (t3 y : ℂ) :=
  (Θ_zero_zero_pos hy).1

theorem Θ_zero_half_eq_t4 {y : ℝ} (hy : 0 < y) : Θ 0 (1 / 2) (I * y) = (t4 y : ℂ) :=
  (Θ_zero_half_pos hy).1

theorem t3_pos {y : ℝ} (hy : 0 < y) : 0 < t3 y := (Θ_zero_zero_pos hy).2

theorem t4_pos {y : ℝ} (hy : 0 < y) : 0 < t4 y := (Θ_zero_half_pos hy).2

theorem landen_real {y : ℝ} (hy : 0 < y) :
    t3 (2 * y) ^ 2 = (t3 y ^ 2 + t4 y ^ 2) / 2 ∧ t4 (2 * y) ^ 2 = t3 y * t4 y := by
  have hτ : 0 < (I * (y : ℂ)).im := by simpa using hy
  have h2 : 2 * (I * (y : ℂ)) = I * ((2 * y : ℝ) : ℂ) := by push_cast; ring
  have hy2 : 0 < 2 * y := by positivity
  have a := landen_three hτ
  have b := landen_four hτ
  have c := landen_three_four hτ
  rw [h2] at a b c
  simp only [Θ_zero_zero_eq_t3 hy, Θ_zero_half_eq_t4 hy, Θ_zero_zero_eq_t3 hy2,
    Θ_zero_half_eq_t4 hy2] at a b c
  constructor
  · have : ((t3 (2 * y) ^ 2 : ℝ) : ℂ) = (((t3 y ^ 2 + t4 y ^ 2) / 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-1 / 2 : ℂ) * a + (-1 / 2 : ℂ) * b
    exact_mod_cast this
  · have : ((t4 (2 * y) ^ 2 : ℝ) : ℂ) = ((t3 y * t4 y : ℝ) : ℂ) := by
      push_cast
      linear_combination -c
    exact_mod_cast this

/-- The squares along the doubling sequence, in `ℝ≥0`. -/
noncomputable def aS (y : ℝ) (n : ℕ) : ℝ≥0 := ⟨t3 (2 ^ n * y) ^ 2, sq_nonneg _⟩

noncomputable def bS (y : ℝ) (n : ℕ) : ℝ≥0 := ⟨t4 (2 ^ n * y) ^ 2, sq_nonneg _⟩

theorem coe_aS (y : ℝ) (n : ℕ) : (aS y n : ℝ) = t3 (2 ^ n * y) ^ 2 := rfl

theorem coe_bS (y : ℝ) (n : ℕ) : (bS y n : ℝ) = t4 (2 ^ n * y) ^ 2 := rfl

theorem agm_succ {y : ℝ} (hy : 0 < y) (n : ℕ) :
    NNReal.agm (aS y n) (bS y n) = NNReal.agm (aS y (n + 1)) (bS y (n + 1)) := by
  have hyn : 0 < 2 ^ n * y := by positivity
  obtain ⟨l1, l2⟩ := landen_real hyn
  rw [show 2 * (2 ^ n * y) = 2 ^ (n + 1) * y by ring] at l1 l2
  have p3 := t3_pos hyn
  have p4 := t4_pos hyn
  rw [NNReal.agm_eq_agm_gm_am, NNReal.agm_comm]
  congr 1
  · apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_add, coe_aS, coe_bS, coe_aS, l1, NNReal.coe_ofNat]
  · apply NNReal.eq
    rw [Real.coe_sqrt, NNReal.coe_mul, coe_aS, coe_bS, coe_bS, l2,
      show t3 (2 ^ n * y) ^ 2 * t4 (2 ^ n * y) ^ 2 = (t3 (2 ^ n * y) * t4 (2 ^ n * y)) ^ 2
        by ring, Real.sqrt_sq (by positivity)]

theorem tendsto_im_two_pow {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n * y) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hy

theorem tendsto_t3 {y : ℝ} (hy : 0 < y) : Tendsto (fun n : ℕ => t3 (2 ^ n * y)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => I * ((2 ^ n * y : ℝ) : ℂ)) atTop (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simpa only [Function.comp_def, im_I_mul] using tendsto_im_two_pow hy
  have h2 := (Complex.continuous_re.tendsto 1).comp
    (TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp h)
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, t3]
  rw [Θ_zero_zero_eq_jacobiTheta (by rw [im_I_mul]; positivity)]

theorem tendsto_t4 {y : ℝ} (hy : 0 < y) : Tendsto (fun n : ℕ => t4 (2 ^ n * y)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => I * ((2 ^ n * y : ℝ) : ℂ) + 1) atTop
      (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simpa only [Function.comp_def, im_I_mul_add_one] using tendsto_im_two_pow hy
  have h2 := (Complex.continuous_re.tendsto 1).comp
    (TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp h)
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, t4]
  rw [Θ_zero_half_eq, Θ_zero_zero_eq_jacobiTheta (by rw [im_I_mul_add_one]; positivity)]

/-- **The theta AGM**: `agm θ₃(iy)² θ₄(iy)² = 1`. -/
theorem agm_theta_sq {y : ℝ} (hy : 0 < y) : NNReal.agm (aS y 0) (bS y 0) = 1 := by
  have hconst : ∀ n, NNReal.agm (aS y 0) (bS y 0) = NNReal.agm (aS y n) (bS y n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [ih, agm_succ hy n]
  have ha : Tendsto (aS y) atTop (𝓝 1) := NNReal.tendsto_coe.1 (by
    simpa only [coe_aS, NNReal.coe_one, one_pow] using (tendsto_t3 hy).pow 2)
  have hb : Tendsto (bS y) atTop (𝓝 1) := NNReal.tendsto_coe.1 (by
    simpa only [coe_bS, NNReal.coe_one, one_pow] using (tendsto_t4 hy).pow 2)
  have hmin := ha.min hb
  have hmax := ha.max hb
  rw [min_self] at hmin
  rw [max_self] at hmax
  have hc : Tendsto (fun _ : ℕ => NNReal.agm (aS y 0) (bS y 0)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hmax
      (fun n => (hconst n).symm ▸ NNReal.min_le_agm)
      (fun n => (hconst n).symm ▸ NNReal.agm_le_max)
  exact tendsto_nhds_unique tendsto_const_nhds hc

/-! ## At `√−2` -/

theorem I_mul_sqrt_two : I * ((Real.sqrt 2 : ℝ) : ℂ) = BolzaPeriod.ω := by
  rw [BolzaPeriod.ω, mul_comm]

/-- `θ₄(√−2)⁴ = 2(√2 − 1) θ₃(√−2)⁴`. -/
theorem Θ_zero_half_ω_pow_four :
    Θ 0 (1 / 2) BolzaPeriod.ω ^ 4 = 2 * (Real.sqrt 2 - 1) * Θ 0 0 BolzaPeriod.ω ^ 4 := by
  have hω0 : BolzaPeriod.ω ≠ 0 := fun h => by simpa [h] using ω_im_pos
  have hS : -1 / BolzaPeriod.ω = BolzaPeriod.ω / 2 := by
    field_simp
    linear_combination -BolzaPeriod.ω_sq
  have hτ : 0 < (BolzaPeriod.ω / 2).im := by
    have : (BolzaPeriod.ω / 2).im = BolzaPeriod.ω.im / 2 := by simp
    rw [this]
    linarith [ω_im_pos]
  have h1 := Θ_half_zero_S ω_im_pos
  rw [hS] at h1
  have hr : ((-I * BolzaPeriod.ω) ^ (1 / 2 : ℂ)) ^ 2 = (Real.sqrt 2 : ℂ) := by
    rw [← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by push_cast; norm_num,
      Complex.cpow_one, BolzaPeriod.ω]
    linear_combination (-(Real.sqrt 2 : ℂ)) * Complex.I_sq
  have h2 := landen_two hτ
  rw [show 2 * (BolzaPeriod.ω / 2) = BolzaPeriod.ω by ring, h1, mul_pow, hr] at h2
  -- `√2 θ₄² = 2 θ₂ θ₃`, so `2 θ₄⁴ = 4 θ₂² θ₃²`
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  have hk := Θ_half_zero_ω_sq
  have e : 2 * Θ 0 (1 / 2) BolzaPeriod.ω ^ 4 =
      4 * (Θ (1 / 2) 0 BolzaPeriod.ω ^ 2 * Θ 0 0 BolzaPeriod.ω ^ 2) := by
    linear_combination (Real.sqrt 2 * Θ 0 (1 / 2) BolzaPeriod.ω ^ 2 +
      2 * (Θ (1 / 2) 0 BolzaPeriod.ω * Θ 0 0 BolzaPeriod.ω)) * h2 -
      Θ 0 (1 / 2) BolzaPeriod.ω ^ 4 * hsq
  rw [hk] at e
  linear_combination e / 2

/-- **Jacobi at `√−2`**: `θ₃(√−2)² = (2/π) K(√2 − 1)`. -/
theorem Θ_ω_sq_eq_legendreK :
    Θ 0 0 BolzaPeriod.ω ^ 2 = 2 * TauCeti.Real.legendreK (Real.sqrt 2 - 1) / π := by
  have hy : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hagm := agm_theta_sq hy
  -- the reals `A = θ₃(√−2)²`, `B = θ₄(√−2)²`
  set A := t3 (Real.sqrt 2) with hA
  set B := t4 (Real.sqrt 2) with hB
  have e3 : Θ 0 0 BolzaPeriod.ω = (A : ℂ) := by
    rw [hA, t3, ← I_mul_sqrt_two]
    exact (Θ_zero_zero_pos hy).1
  have e4 : Θ 0 (1 / 2) BolzaPeriod.ω = (B : ℂ) := by
    rw [hB, t4, ← I_mul_sqrt_two]
    exact (Θ_zero_half_pos hy).1
  have pA : 0 < A := (Θ_zero_zero_pos hy).2
  have pB : 0 < B := (Θ_zero_half_pos hy).2
  have hs2 : (0 : ℝ) ≤ 2 * Real.sqrt 2 - 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  -- `B² = √(2√2 − 2) A²`
  have h4 : B ^ 4 = (2 * Real.sqrt 2 - 2) * A ^ 4 := by
    have := Θ_zero_half_ω_pow_four
    rw [e3, e4] at this
    have : ((B ^ 4 : ℝ) : ℂ) = (((2 * Real.sqrt 2 - 2) * A ^ 4 : ℝ) : ℂ) := by
      push_cast
      linear_combination this
    exact_mod_cast this
  have hc : B ^ 2 = Real.sqrt (2 * Real.sqrt 2 - 2) * A ^ 2 := by
    have hx : 0 ≤ Real.sqrt (2 * Real.sqrt 2 - 2) * A ^ 2 := by positivity
    rw [← Real.sqrt_sq (sq_nonneg B), ← Real.sqrt_sq hx, mul_pow, Real.sq_sqrt hs2, ← pow_mul,
      ← pow_mul]
    exact congrArg Real.sqrt h4
  -- Gauss: `K = π/(2 agm(1, k'))`
  have hk : (Real.sqrt 2 - 1) ^ 2 < 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2,
      show (1 : ℝ) < Real.sqrt 2 by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]
  have hK := TauCeti.Real.legendreK_eq_pi_div_two_mul_agm hk
  have hk' : 1 - (Real.sqrt 2 - 1) ^ 2 = 2 * Real.sqrt 2 - 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hk'] at hK
  -- `agm(A², B²) = A² agm(1, k')`
  have hmul : NNReal.agm (aS (Real.sqrt 2) 0) (bS (Real.sqrt 2) 0) =
      aS (Real.sqrt 2) 0 * NNReal.agm 1 (Real.sqrt (2 * Real.sqrt 2 - 2)).toNNReal := by
    rw [← NNReal.agm_mul_distrib, mul_one]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul, coe_aS, coe_bS, Real.coe_toNNReal _ (Real.sqrt_nonneg _), pow_zero,
      one_mul, ← hA, ← hB, hc]
    ring
  rw [hagm] at hmul
  have hagm1 : (NNReal.agm 1 (Real.sqrt (2 * Real.sqrt 2 - 2)).toNNReal : ℝ) = 1 / A ^ 2 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hmul
    rw [NNReal.coe_one, NNReal.coe_mul, coe_aS, pow_zero, one_mul, ← hA] at this
    rw [eq_div_iff (by positivity)]
    linear_combination -this
  rw [hagm1] at hK
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [e3, hK]
  push_cast
  field_simp

end TauTrack.S73.ThetaAGM
