module

public import TauTrack.ShimuraKohnen.LiftIntegral
public import TauTrack.S69.CosetPairs

/-!
# The unfolding of the `D = −4` theta lift (round 6: CS-4, steps 1–3)

Let `Φ = shkLift H` (`LiftIntegral`), `Φ(z) = ∫_{𝒟ᵒ} F_z dμ` with the lift density
`F_z(τ) = Σ_μ h_μ(τ) \overline{√v K_μ(τ, z)} v^{k−½}`, `k = λ + 1`.

**CS-4(1), the kernel at the `s^λ` level.** `hasSum_iteratedDeriv_of_bound`: termwise iterated
derivatives of a series of entire functions with summable majorants on every disc (induction on
the order; `Complex.hasSum_deriv_of_summable_norm` and Cauchy's estimate on circles of radius 1).
`sq_coeffs_le`, `re_bExpC_le_unif` (the Gaussian bound of `re_bExpC_le`, uniform on `‖s‖ ≤ S`),
`differentiable_thetaMu0`, `differentiable_thetaMu1`, `differentiable_twTerm`, the majorant
`exists_twTerm_bound` (through `twBsum`), the termwise Taylor coefficient
`twKerTerm λ μ τ z (a, d) = ∂_s^λ T^μ_{(a,d)}(τ, z; s)|₀`, and **`hasSum_twKerV`**:
`√v K_μ(τ, z) = (y/2) Σ_{(a, d) ∈ ℤ²} twKerTerm λ μ τ z (a, d)`.

**CS-4(2), the termwise law for every `γ`.** `twKerTerm_S` (index `(a, d) ↦ (−d, a)`, factor
`τ^λ √τ (1 + i)/2` and the matrix `[[1, 1], [1, −1]]`), `twKerTerm_T`; the termwise density
`termDensity` (`F_z(τ; a, d)`), `hasSum_termDensity` (`F_z = (y/2) Σ_p F_z(·; p)`),
`termDensity_S`, `termDensity_T`, the row action `rowAct` (`p ↦ pγ`), and
**`termDensity_smul`**: `F_z(γτ; p) = F_z(τ; pγ)` for all `γ ∈ SL₂(ℤ)` (induction over
`closure {S, T} = SL₂(ℤ)`). Orbits: `mulPair`, `mulPair_injective`, `mem_range_mulPair`,
**`tsum_eq_tsum_pairs`**: `Σ_p f(p) = Σ_{v primitive} Σ_{n ≥ 1} f(n v)` for summable `f` with
`f(0) = 0`.

**CS-4(3), the unfolding.** `out_inv_smul_cosetOfPair`, `tsum_cosetOfPair_complex` (each coset
of `Γ∞` comes from `±v`), **`integral_strip_eq_fdo_tsum`** (complex unfolding at level one, the
argument of `S69/UnfoldGamma0.integral_strip_eq_fd_tsum`); `unfoldG` (`G_z(τ) = Σ_{n ≥ 1}
F_z(τ; 0, n)`), `unfoldG_periodic`, **`liftDensity_eq_tsum_unfoldG`**:
`F_z(τ) = y Σ_{q ∈ PSL₂(ℤ)/Γ∞} G_z(q⁻¹ τ)`, and **`shkLift_eq_strip`**:
`Φ(z) = y ∫_{strip} G_z dμ`, under two hypotheses on the explicit `G_z` (measurability and
`∫_{strip} |G_z| dμ < ∞`), which are the domination still to be proved (below).

**The `(0, n)`-terms.** `wh_zero_gauss`, `whatC_zero_gauss` (at `a = 0`: `Ŵ_0(0, 0, n) = 2iχ₋₄(n)`,
the other weights vanish), `pExpC_zero` (the exponent is the perfect square
`−π(yn/2 + is/(πy))²/v`), `xiC_zero`, `twTerm_zero_n`, `twTerm_one_zero_n`, `twKerTerm_one_zero_n`,
`termDensity_zero_n` (only `h₀` and `θ_{1,0}` survive), `norm_thetaMu0_le`,
**`norm_twKerTerm_zero_n_le`** (Cauchy's estimate on `|s| = πy²/16`:
`|∂_s^λ T⁰_{(0,n)}| ≤ λ! (16/(πy²))^λ · 2 e^{−πy²n²/(8v) + πy²/(64v)} Σ_j e^{−πj²v}`), and
`twTerm_zero_n_tsum` (the `j`-series of the `(0, n)`-term, the seed of the `u`-integral).

No named inputs (`shkLift_eq_strip` states its two hypotheses). No novelty is claimed.

## Construction sheet: what is still missing

3′. **Domination** (the two hypotheses of `shkLift_eq_strip`). From `termDensity_zero_n` and
   `norm_twKerTerm_zero_n_le`, with `c = 7πy²/64`:
   (a) `Σ_{n ≥ 1} e^{−cn²/v} ≤ e^{−c/v}(1 + v/c)` (`n² ≥ n`, geometric series);
   (b) `Σ_{j ∈ ℤ} e^{−πj²v} ≤ 1 + 2/(πv)` (`tsum_of_nat_of_neg_add_one`, geometric series);
   (c) `|h₀(τ)| ≤ √C v^{−(k−½)/2}` from `PlusCuspBound.exists_bound_petNorm`, and
   `|h₀(τ)| ≤ C e^{−πv/2}` on `v ≥ 1` from `exists_norm_hMu_le_exp`;
   (d) the resulting `B(v)` against `du dv/v²` on `[0, 1) × (0, ∞)`
   (`RankinSelberg.lintegral_upperHalfPlane`, `toC_preimage_strip`, `lintegral_rpow_mul_exp`;
   near `v = 0` the factor `e^{−c/v}` beats every power of `1/v`);
   (e) measurability of `G_z`: continuity of `τ ↦ twKerTerm λ 0 τ z (0, n)` from Cauchy's formula
   (`circleIntegral_one_div_sub_pow_smul_of_differentiable_on_off_countable`,
   `continuous_parametric_intervalIntegral_of_continuous'`, joint continuity of `jacobiTheta₂`),
   then `continuousOn_tsum` with the locally uniform majorant of `norm_twKerTerm_zero_n_le`.
4. **The `u`-integral.** `twTerm_zero_n_tsum` and `h₀ = Σ_m c(4m) e(mτ)`: exchange sums and
   `∫_0^1` (dominated as in 3′), and `∫_0^1 e((m − j²)u) du = δ_{m, j²}` picks `c(4j²)`.
5. **The `v`-integral.** At the generating level the `j`-term is
   `∫_0^∞ v^{k−5/2} e^{−πw²/v − 4πj²v} dv` with `w = yn/2 + is/(πy)`, i.e.
   `2 (w/(2|j|))^{k−3/2} K_{k−3/2}(4π|j|w)` (`Zeros/BesselK.mellin_exp_neg_add_div`), and the
   exponential `e^{−4π|j|w}` meets the factor `e^{±4ijs/y}` of the `j`-series: for one sign of `j`
   the `s`-dependence is a polynomial of degree `≤ λ − 1` and its `s^λ` coefficient vanishes
   (observed by hand, not checked in Lean). Either order needs the closed form of `K_{m+½}`,
   i.e. the recurrence `K_{ν+1} − K_{ν−1} = (2ν/x) K_ν`: not found in `Zeros/BesselK.lean` or
   Tau Ceti's `Bessel/PositiveAxisK.lean` (declaration lists, 8 Dec 2026).
6. **The match** with `ShimuraPlus.shimuraLift_eq` at `t = 4`, then `MDifferentiable` and the
   cusp condition from the `q`-expansion (template `CuspForm.discriminant`).

Classical: Borcherds, *Invent. Math.* 132 (1998), Thms 5.2, 7.1 (Borcherds' form of the theta
kernel and the unfolding against it); Niwa, *Nagoya Math. J.* 56 (1975); Shintani, *Nagoya Math.
J.* 58 (1975); Kohnen, *Math. Ann.* 271 (1985); Zagier, *Modular forms whose Fourier coefficients
involve zeta-functions of quadratic fields*, LNM 627 (1977) `[memory]` (the unfolding of such
lifts); Rankin (1939) and Selberg (1940) for the unfolding of `Γ∞ \ SL₂(ℤ)`; Cauchy's estimate.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## Termwise iterated derivatives of a series of entire functions -/

/-- **Termwise iterated derivatives**: if each `F i` is entire and on every disc `‖w‖ ≤ S` the
`F i` are bounded by a summable `u_S`, then `∂^n Σ F i = Σ ∂^n F i` (induction on `n`, with
`Complex.hasSum_deriv_of_summable_norm` and the Cauchy estimate on circles of radius `1`). -/
theorem hasSum_iteratedDeriv_of_bound {ι : Type*} {F : ι → ℂ → ℂ}
    (hF : ∀ i, Differentiable ℂ (F i))
    (hB : ∀ S : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i w, ‖w‖ ≤ S → ‖F i w‖ ≤ u i) (n : ℕ) (s : ℂ) :
    HasSum (fun i ↦ iteratedDeriv n (F i) s) (iteratedDeriv n (fun w ↦ ∑' i, F i w) s) := by
  induction n generalizing s with
  | zero =>
    simp only [iteratedDeriv_zero]
    obtain ⟨u, hu, hb⟩ := hB ‖s‖
    exact (hu.of_norm_bounded (fun i ↦ hb i s le_rfl)).hasSum
  | succ n ih =>
    have hfun : iteratedDeriv n (fun w ↦ ∑' i, F i w) = fun w ↦ ∑' i, iteratedDeriv n (F i) w :=
      funext fun w ↦ (ih w).tsum_eq.symm
    rw [iteratedDeriv_succ, hfun]
    obtain ⟨u, hu, hb⟩ := hB (‖s‖ + 2)
    have hd : ∀ i, Differentiable ℂ (iteratedDeriv n (F i)) := fun i ↦
      ((hF i).contDiff (n := ((n + 1 : ℕ) : WithTop ℕ∞))).differentiable_iteratedDeriv n
        (by exact_mod_cast Nat.lt_succ_self n)
    have h := Complex.hasSum_deriv_of_summable_norm (U := Metric.ball 0 (‖s‖ + 1)) (z := s)
      (F := fun i ↦ iteratedDeriv n (F i)) (u := fun i ↦ n.factorial * u i / 1 ^ n)
      ((hu.mul_left _).div_const _) (fun i ↦ (hd i).differentiableOn) Metric.isOpen_ball
      (fun i w hw ↦ ?_) (mem_ball_zero_iff.mpr (lt_add_one _))
    · simpa only [iteratedDeriv_succ] using h
    · refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos
        (hF i).diffContOnCl fun ζ hζ ↦ hb i ζ ?_
      have h1 : ‖ζ - w‖ = 1 := mem_sphere_iff_norm.mp hζ
      have h2 : ‖w‖ < ‖s‖ + 1 := mem_ball_zero_iff.mp hw
      have h3 : ‖ζ‖ ≤ ‖w‖ + ‖ζ - w‖ := by simpa using norm_add_le w (ζ - w)
      linarith

/-! ## The `(0, n)`-terms: Gauss weights and a perfect square -/

/-- **The Gauss weights at `a = 0`** (a table mod 4): `Ŵ_0(0, 0, n) = 2i χ₋₄(n)` and the other
three weights vanish (`D' = −β²` must be `≡ μ (mod 4)`). -/
theorem wh_zero_gauss (n : ℤ) :
    (whRe 0 0 0 n = 0 ∧ whIm 0 0 0 n = 2 * chiM4 n) ∧
    (whRe 0 0 2 n = 0 ∧ whIm 0 0 2 n = 0) ∧
    (whRe 1 0 0 n = 0 ∧ whIm 1 0 0 n = 0) ∧
    (whRe 1 0 2 n = 0 ∧ whIm 1 0 2 n = 0) := by
  have hc : chiM4 n = chiM4 (n % 4) := by
    unfold chiM4; rw [Int.emod_emod_of_dvd n (by norm_num : (4 : ℤ) ∣ 4)]
  rw [whRe_emod 0 0 0 n, whIm_emod 0 0 0 n, whRe_emod 0 0 2 n, whIm_emod 0 0 2 n,
    whRe_emod 1 0 0 n, whIm_emod 1 0 0 n, whRe_emod 1 0 2 n, whIm_emod 1 0 2 n, hc]
  obtain ⟨D, hD, hD0, hD4⟩ : ∃ D, n % 4 = D ∧ 0 ≤ D ∧ D < 4 := ⟨_, rfl, by omega, by omega⟩
  rw [hD]
  interval_cases D <;> decide

theorem whatC_zero_gauss (n : ℤ) :
    whatC 0 0 0 n = 2 * I * chiM4 n ∧ whatC 0 0 2 n = 0 ∧ whatC 1 0 0 n = 0 ∧
      whatC 1 0 2 n = 0 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩ := wh_zero_gauss n
  simp only [whatC_eq, h1, h2, h3, h4, h5, h6, h7, h8]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- At `a = 0` the exponent is a perfect square: `P(0, n/2; τ, 2s) = −π(yn/2 + is/(πy))²/v`. -/
theorem pExpC_zero (u v x y : ℝ) (hv : v ≠ 0) (hy : y ≠ 0) (s : ℂ) (n : ℤ) :
    pExpC u v x y (2 * s) (((0 : ℤ) : ℂ) / 2) ((n : ℂ) / 2) =
      -(π * (y * n / 2 + I * s / (π * y)) ^ 2 / v) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold pExpC
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem xiC_zero (u v x y : ℝ) (hy : y ≠ 0) (s : ℂ) (n : ℤ) :
    xiC u v x y (2 * s) (((0 : ℤ) : ℂ) / 2) ((n : ℂ) / 2) = x * n / 2 + s / (π * y) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold xiC
  push_cast
  field_simp
  ring

/-- **The `(0, n)`-term of the twisted Borcherds form**: only `μ = 0` and `θ_{1,0}` survive,
`2i χ₋₄(n) exp(−π(yn/2 + is/(πy))²/v) θ_{1,0}(τ, xn/2 + s/(πy))`. -/
theorem twTerm_zero_n {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (n : ℤ) :
    twTerm 0 τ z s (0, n) = 2 * I * chiM4 n *
      cexp (-(π * (z.im * n / 2 + I * s / (π * z.im)) ^ 2 / τ.im)) *
        thetaMu0 τ (z.re * n / 2 + s / (π * z.im)) := by
  obtain ⟨h1, h2, -, -⟩ := whatC_zero_gauss n
  unfold twTerm
  dsimp only
  rw [pExpC_zero _ _ _ _ hτ.ne' z.im_pos.ne', xiC_zero _ _ _ _ z.im_pos.ne', h1, h2]
  ring

theorem twTerm_one_zero_n (τ : ℂ) (z : ℍ) (s : ℂ) (n : ℤ) : twTerm 1 τ z s (0, n) = 0 := by
  obtain ⟨-, -, h3, h4⟩ := whatC_zero_gauss n
  unfold twTerm
  dsimp only
  rw [h3, h4]
  ring

/-! ## CS-4(1): the kernel in Borcherds' form at the `s^λ` level -/

/-- The coefficients of the `s`-linear part of `Re bExpC` are `O(‖s‖)`. -/
theorem sq_coeffs_le {u v x y S : ℝ} (hv : 0 < v) (hy : 0 < y) {s : ℂ} (hs : ‖s‖ ≤ S) :
    (-s.re + s.im * (u / v) - s.im * (2 * x / y)) ^ 2 + (s.im / v) ^ 2 + (-s.im / y) ^ 2 ≤
      (3 * (1 + (u / v) ^ 2 + (2 * x / y) ^ 2) + 1 / v ^ 2 + 1 / y ^ 2) * S ^ 2 := by
  have hn : s.re ^ 2 + s.im ^ 2 ≤ S ^ 2 := by
    have h1 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← h1]
    exact pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hre : s.re ^ 2 ≤ S ^ 2 := by have := sq_nonneg s.im; linarith
  have him : s.im ^ 2 ≤ S ^ 2 := by have := sq_nonneg s.re; linarith
  set a := s.re
  set b := s.im
  set p := u / v
  set q := 2 * x / y
  have h3 : (-a + b * p - b * q) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 * p ^ 2 + b ^ 2 * q ^ 2) := by
    nlinarith [sq_nonneg (a + b * p), sq_nonneg (b * p + b * q), sq_nonneg (a - b * q)]
  have h4 := mul_le_mul_of_nonneg_right him (sq_nonneg p)
  have h5 := mul_le_mul_of_nonneg_right him (sq_nonneg q)
  have hβ : (b / v) ^ 2 = 1 / v ^ 2 * b ^ 2 := by field_simp
  have hγ : (-b / y) ^ 2 = 1 / y ^ 2 * b ^ 2 := by field_simp
  have h6 := mul_le_mul_of_nonneg_left him (by positivity : (0 : ℝ) ≤ 1 / v ^ 2)
  have h7 := mul_le_mul_of_nonneg_left him (by positivity : (0 : ℝ) ≤ 1 / y ^ 2)
  rw [hβ, hγ]
  nlinarith

/-- **The Gaussian bound of `re_bExpC_le`, uniform on `‖s‖ ≤ S`**: the `s`-dependence of
`Re bExpC` is a linear form in `(a, b, d)` plus `(s₁² − s₂²)/(4πvy²)`, absorbed by half the
Gaussian at `s = 0`. -/
theorem re_bExpC_le_unif {u v x y : ℝ} (hv : 0 < v) (hy : 0 < y) (S : ℝ) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ s : ℂ, ‖s‖ ≤ S → ∀ a b d : ℝ,
      (bExpC u v x y s a b d).re ≤ K - δ * (a ^ 2 + b ^ 2 + d ^ 2) := by
  obtain ⟨K₀, δ₀, hδ₀, h₀⟩ := re_bExpC_le (u := u) (x := x) hv hy 0
  set C : ℝ := 3 * (1 + (u / v) ^ 2 + (2 * x / y) ^ 2) + 1 / v ^ 2 + 1 / y ^ 2 with hC
  refine ⟨K₀ + C * S ^ 2 / (2 * δ₀) + S ^ 2 / (4 * π * v * y ^ 2), δ₀ / 2, by positivity,
    fun s hs A B D ↦ ?_⟩
  have e := re_bExpC u v x y hv.ne' hy.ne' s A B D
  have e0 := re_bExpC u v x y hv.ne' hy.ne' 0 A B D
  simp only [zero_re, zero_im, mul_zero, zero_mul, add_zero, zero_div, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at e0
  have h0 := h₀ A B D
  have hsum := sq_coeffs_le (u := u) (x := x) hv hy hs
  set α : ℝ := -s.re + s.im * (u / v) - s.im * (2 * x / y)
  set β : ℝ := s.im / v
  set γ : ℝ := -s.im / y
  have hℓ : (s.re * A * v + s.im * (A * u + D)) / v -
      (2 * s.re * A * y + s.im * (2 * A * x + B)) / y = α * A + β * D + γ * B := by
    simp only [α, β, γ]
    field_simp
    ring
  have hc0 : s.re ^ 2 - s.im ^ 2 ≤ S ^ 2 := by
    have h1 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
    have := sq_nonneg s.im
    linarith
  have hc := div_le_div_of_nonneg_right hc0 (by positivity : (0 : ℝ) ≤ 4 * π * v * y ^ 2)
  have h1 := mul_le_sq_add α A (ε := δ₀ / 2) (by positivity)
  have h2 := mul_le_sq_add β D (ε := δ₀ / 2) (by positivity)
  have h3 := mul_le_sq_add γ B (ε := δ₀ / 2) (by positivity)
  have h6 := div_le_div_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ 2 * δ₀)
  have e4 : α ^ 2 / (4 * (δ₀ / 2)) + β ^ 2 / (4 * (δ₀ / 2)) + γ ^ 2 / (4 * (δ₀ / 2)) =
      (α ^ 2 + β ^ 2 + γ ^ 2) / (2 * δ₀) := by ring
  rw [← hC] at h6
  rw [e]
  linarith

/-- `θ_{1,0}(τ, ·)` is entire. -/
theorem differentiable_thetaMu0 {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (thetaMu0 τ) := by
  have h2 : 0 < (2 * τ).im := by
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; positivity
  intro w
  exact (differentiableAt_jacobiTheta₂_fst (2 * w) h2).comp w (differentiableAt_id.const_mul 2)

/-- `θ_{1,1}(τ, ·)` is entire. -/
theorem differentiable_thetaMu1 {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (thetaMu1 τ) := by
  have h2 : 0 < (2 * τ).im := by
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; positivity
  have hJ : Differentiable ℂ (fun w : ℂ ↦ jacobiTheta₂ (2 * w + τ) (2 * τ)) := by
    intro w
    have h1 : DifferentiableAt ℂ (fun z ↦ jacobiTheta₂ z (2 * τ)) (2 * w + τ) :=
      differentiableAt_jacobiTheta₂_fst (2 * w + τ) h2
    have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * w + τ) w := by fun_prop
    exact h1.comp w h3
  have hE : Differentiable ℂ (fun w : ℂ ↦ cexp (2 * π * I * (τ / 4 + w))) := by fun_prop
  have h := hE.mul hJ
  exact h

/-- **Each `(a, d)`-term is entire in `s`.** -/
theorem differentiable_twTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) (p : ℤ × ℤ) :
    Differentiable ℂ fun s ↦ twTerm μ τ z s p := by
  have hP : Differentiable ℂ fun s : ℂ ↦
      pExpC τ.re τ.im z.re z.im (2 * s) ((p.1 : ℂ) / 2) ((p.2 : ℂ) / 2) := by
    unfold pExpC; fun_prop
  have hξ : Differentiable ℂ fun s : ℂ ↦
      xiC τ.re τ.im z.re z.im (2 * s) ((p.1 : ℂ) / 2) ((p.2 : ℂ) / 2) := by
    unfold xiC; fun_prop
  unfold twTerm
  exact hP.cexp.mul (((differentiable_const _).mul ((differentiable_thetaMu0 hτ).comp hξ)).add
    ((differentiable_const _).mul ((differentiable_thetaMu1 hτ).comp hξ)))

/-- **A summable majorant of the `(a, d)`-terms, uniform on `‖s‖ ≤ S`**: through `twBsum`,
`|T_{a,d}(s)| ≤ Σ_b 4 e^{K − δ(a² + d² + b²)/16}`. -/
theorem exists_twTerm_bound {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) (S : ℝ) :
    ∃ u : ℤ × ℤ → ℝ, Summable u ∧ ∀ p w, ‖w‖ ≤ S → ‖twTerm μ τ z w p‖ ≤ u p := by
  have hτ4 := im_div_four_pos hτ
  obtain ⟨K, δ, hδ, h⟩ := re_bExpC_le_unif (u := (τ / 4).re) (x := z.re) hτ4 z.im_pos S
  set g : ℤ × ℤ × ℤ → ℝ := fun q ↦
    4 * Real.exp (K - δ / 16 * ((q.1 : ℝ) ^ 2 + (q.2.1 : ℝ) ^ 2 + (q.2.2 : ℝ) ^ 2)) with hg
  have hgs : Summable g := by
    have := (summable_int3_of_re_le (E := fun q : ℤ × ℤ × ℤ ↦
      (((K - δ / 16 * ((q.1 : ℝ) ^ 2 + (q.2.1 : ℝ) ^ 2 + (q.2.2 : ℝ) ^ 2)) : ℝ) : ℂ))
      (K := K) (δ := δ / 16) (by positivity) (fun q ↦ by rw [ofReal_re])).norm.mul_left 4
    refine this.congr fun q ↦ ?_
    simp only [hg, Complex.norm_exp, ofReal_re]
  have hslice : ∀ a d : ℤ, Summable fun b : ℤ ↦ g (a, d, b) := fun a d ↦
    hgs.comp_injective (fun b b' hb ↦ by simpa using hb)
  refine ⟨fun p ↦ ∑' b : ℤ, g (p.1, p.2, b),
    ((Equiv.prodAssoc ℤ ℤ ℤ).summable_iff.mpr hgs).prod, fun p w hw ↦ ?_⟩
  have e : twTerm μ τ z w p = ∑' b : ℤ, whatC μ p.1 b p.2 *
      cexp (bExpC (τ / 4).re (τ / 4).im z.re z.im w p.1 b ((p.2 : ℂ) / 4)) :=
    (twBsum hτ z w μ p.1 p.2).symm
  rw [e]
  refine tsum_of_norm_bounded (hslice p.1 p.2).hasSum fun b ↦ ?_
  rw [norm_mul, Complex.norm_exp, bExpC_intCast]
  have h1 := h w hw p.1 b (p.2 / 4)
  have h2 := norm_whatC_le μ p.1 b p.2
  have h3 : δ / 16 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤
      δ * ((p.1 : ℝ) ^ 2 + (b : ℝ) ^ 2 + ((p.2 : ℝ) / 4) ^ 2) := by
    nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (b : ℝ), sq_nonneg (p.2 : ℝ)]
  calc ‖whatC μ p.1 b p.2‖ * Real.exp (bExpC (τ / 4).re (τ / 4).im z.re z.im w
        ((p.1 : ℝ) : ℂ) ((b : ℝ) : ℂ) (((p.2 : ℝ) / 4 : ℝ) : ℂ)).re
      ≤ 4 * Real.exp (K - δ / 16 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 + (b : ℝ) ^ 2)) := by
        refine mul_le_mul h2 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (by norm_num)
    _ = g (p.1, p.2, b) := rfl

/-- `∂_s^λ` of the `(a, d)`-term at `s = 0`. -/
noncomputable def twKerTerm (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) (p : ℤ × ℤ) : ℂ :=
  iteratedDeriv lam (fun s ↦ twTerm μ τ z s p) 0

theorem hasSum_twKerTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    HasSum (twKerTerm lam μ τ z) (iteratedDeriv lam (fun s ↦ ∑' p, twTerm μ τ z s p) 0) :=
  hasSum_iteratedDeriv_of_bound (F := fun p s ↦ twTerm μ τ z s p)
    (fun p ↦ differentiable_twTerm hτ z μ p) (fun S ↦ exists_twTerm_bound hτ z μ S) lam 0

/-- **CS-4(1): the kernel in Borcherds' form**: `√v K_μ(τ, z) = (y/2) Σ_{(a, d)} ∂_s^λ T_{a,d}|₀`
(the prefactor `y/(2√v)` of `twTheta_eq` times `√v`). -/
theorem hasSum_twKerV {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    HasSum (fun p ↦ ((z.im / 2 : ℝ) : ℂ) * twKerTerm lam μ τ z p) (twKerV lam μ τ z) := by
  have h := (hasSum_twKerTerm hτ z lam μ).mul_left ((z.im / 2 : ℝ) : ℂ)
  convert h using 1
  unfold twKerV twKer
  have hfun : twTheta μ τ z = fun s ↦
      (((z.im / 2) / Real.sqrt τ.im : ℝ) : ℂ) * ∑' p, twTerm μ τ z s p :=
    funext fun s ↦ twTheta_eq hτ z s μ
  have hv : (Real.sqrt τ.im : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hτ).ne'
  rw [hfun, iteratedDeriv_const_mul_field]
  push_cast
  field_simp

/-! ## CS-4(2): the termwise law for every `γ ∈ SL₂(ℤ)` -/

theorem I_mul_cpow_half {τ : ℂ} (hτ : 0 < τ.im) :
    I * (-I * (τ / 2)) ^ (1 / 2 : ℂ) = Complex.sqrt τ * ((1 + I) / 2) := by
  rw [← cpow_half_mul_one_add_I hτ]
  ring_nf
  rw [I_sq]
  ring

/-- **The termwise `S`-law at the `s^λ` level**: `∂^λ T^μ_{(−d, a)}(−1/τ) =
τ^λ √τ (1 + i)/2 (∂^λ T⁰_{(a, d)} + (1 − 2μ) ∂^λ T¹_{(a, d)})(τ)`. -/
theorem twKerTerm_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1)
    (p : ℤ × ℤ) :
    twKerTerm lam μ (-1 / τ) z (-p.2, p.1) = τ ^ lam * (Complex.sqrt τ * ((1 + I) / 2)) *
      (twKerTerm lam 0 τ z p + (1 - 2 * (μ : ℂ)) * twKerTerm lam 1 τ z p) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ' : 0 < (-1 / τ).im := by rw [neg_one_div_im]; positivity
  set C := I * (-I * (τ / 2)) ^ (1 / 2 : ℂ)
  set σ := 1 - 2 * (μ : ℂ)
  have hfun : (fun s ↦ twTerm μ (-1 / τ) z (τ⁻¹ * s) (-p.2, p.1)) =
      fun s ↦ C * (twTerm 0 τ z s p + σ * twTerm 1 τ z s p) := by
    funext s
    rw [show τ⁻¹ * s = s / τ by field_simp, twTerm_S hτ z s μ hμ p]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((differentiable_twTerm hτ' z μ (-p.2, p.1)).contDiff (n := lam)) τ⁻¹) 0
  have hc0 := (differentiable_twTerm hτ z 0 p).contDiff (n := lam)
  have hc1 := (differentiable_twTerm hτ z 1 p).contDiff (n := lam)
  rw [hfun, mul_zero, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add hc0.contDiffAt (contDiffAt_const.mul hc1.contDiffAt),
    iteratedDeriv_const_mul_field] at h1
  have hp : τ ^ lam * τ⁻¹ ^ lam = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ0, one_pow]
  rw [← I_mul_cpow_half hτ]
  unfold twKerTerm
  linear_combination (-τ ^ lam) * h1 -
    iteratedDeriv lam (fun s ↦ twTerm μ (-1 / τ) z s (-p.2, p.1)) 0 * hp

/-- **The termwise `T`-law at the `s^λ` level.** -/
theorem twKerTerm_T (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) (p : ℤ × ℤ) :
    twKerTerm lam μ (τ + 1) z p =
      cexp (-(π * I * μ / 2)) * twKerTerm lam μ τ z (p.1, p.2 + p.1) := by
  unfold twKerTerm
  have h : (fun s ↦ twTerm μ (τ + 1) z s p) =
      fun s ↦ cexp (-(π * I * μ / 2)) * twTerm μ τ z s (p.1, p.2 + p.1) :=
    funext fun s ↦ twTerm_T μ hμ τ z s p
  rw [h, iteratedDeriv_const_mul_field]

/-! ### The termwise density -/

variable {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))

/-- **The termwise lift density** `F_z(τ; a, d) = Σ_μ h_μ(τ) \overline{∂^λ T^μ_{(a,d)}(τ)} v^{k−½}`;
`liftDensity = (y/2) Σ_{(a, d)} F_z(·; a, d)` (`hasSum_termDensity`). -/
noncomputable def termDensity (z τ : ℍ) (p : ℤ × ℤ) : ℂ :=
  (H.hMu0 τ * conj (twKerTerm lam 0 τ z p) + H.hMu1 τ * conj (twKerTerm lam 1 τ z p)) *
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)

theorem hasSum_termDensity (z τ : ℍ) :
    HasSum (fun p ↦ ((z.im / 2 : ℝ) : ℂ) * termDensity H z τ p) (liftDensity H z τ) := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have h0 := Complex.hasSum_conj'.mpr (hasSum_twKerV hτ z lam 0)
  have h1 := Complex.hasSum_conj'.mpr (hasSum_twKerV hτ z lam 1)
  have h := ((h0.mul_left (H.hMu0 τ)).add (h1.mul_left (H.hMu1 τ))).mul_right
    ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  convert h using 1
  · funext p
    unfold termDensity
    simp only [map_mul, Complex.conj_ofReal]
    ring
  · rfl

theorem termDensity_T (z τ : ℍ) (p : ℤ × ℤ) :
    termDensity H z (ModularGroup.T • τ) p = termDensity H z τ (p.1, p.2 + p.1) := by
  have hc : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]; push_cast; ring
  have hi : (ModularGroup.T • τ).im = τ.im := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]
  have e0 : cexp (-(π * I * ((0 : ℤ) : ℂ) / 2)) = 1 := by simp
  have e1 : cexp (-(π * I * ((1 : ℤ) : ℂ) / 2)) = -I := by
    rw [show -(π * I * ((1 : ℤ) : ℂ) / 2) = -π / 2 * I by push_cast; ring,
      Complex.exp_neg_pi_div_two_mul_I]
  unfold termDensity
  rw [hc, hi, H.hMu0_T, H.hMu1_T, twKerTerm_T lam 0 (Or.inl rfl), twKerTerm_T lam 1 (Or.inr rfl),
    e0, e1]
  simp only [one_mul, map_mul, map_neg, Complex.conj_I, neg_neg]
  set R := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  linear_combination (-(H.hMu1 τ * conj (twKerTerm lam 1 τ z (p.1, p.2 + p.1)) * R)) * I_sq

theorem termDensity_S (hk : Even ((lam : ℤ) + 1)) (z τ : ℍ) (p : ℤ × ℤ) :
    termDensity H z (ModularGroup.S • τ) (-p.2, p.1) = termDensity H z τ p := by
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
  have hV0 : twKerTerm lam 0 (-1 / (τ : ℂ)) z (-p.2, p.1) =
      B * (twKerTerm lam 0 τ z p + twKerTerm lam 1 τ z p) := by
    rw [twKerTerm_S hτ z lam 0 (Or.inl rfl), hA]; push_cast; ring
  have hV1 : twKerTerm lam 1 (-1 / (τ : ℂ)) z (-p.2, p.1) =
      B * (twKerTerm lam 0 τ z p - twKerTerm lam 1 τ z p) := by
    rw [twKerTerm_S hτ z lam 1 (Or.inr rfl), hA]; push_cast; ring
  have hh0 : H.hMu0 (-1 / (τ : ℂ)) = B * (H.hMu0 τ + H.hMu1 τ) := by
    rw [H.hMu0_S hk hτ, hB, hm]
  have hh1 : H.hMu1 (-1 / (τ : ℂ)) = B * (H.hMu0 τ - H.hMu1 τ) := by
    rw [H.hMu1_S hk hτ, hB, hm]
  have hinv : (N : ℂ) ^ m * ((N : ℂ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ hNm
  unfold termDensity
  rw [hc, hi, hh0, hh1, hV0, hV1, hr]
  simp only [map_mul, map_add, map_sub]
  push_cast
  set X := ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
  set P := H.hMu0 τ * conj (twKerTerm lam 0 τ z p) + H.hMu1 τ * conj (twKerTerm lam 1 τ z p)
  linear_combination (2 * P * X * ((N : ℂ) ^ m)⁻¹) * hBB + (P * X) * hinv

/-- The right action of `SL₂(ℤ)` on index vectors: `(a, d) ↦ (a, d) γ`. -/
def rowAct (p : ℤ × ℤ) (g : SL(2, ℤ)) : ℤ × ℤ :=
  (p.1 * g 0 0 + p.2 * g 1 0, p.1 * g 0 1 + p.2 * g 1 1)

theorem rowAct_one (p : ℤ × ℤ) : rowAct p 1 = p := by
  simp [rowAct]

theorem rowAct_mul (p : ℤ × ℤ) (g h : SL(2, ℤ)) : rowAct p (g * h) = rowAct (rowAct p g) h := by
  simp only [rowAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> simp only <;> ring

theorem rowAct_S (p : ℤ × ℤ) : rowAct p ModularGroup.S = (p.2, -p.1) := by
  simp [rowAct, ModularGroup.coe_S]

theorem rowAct_T (p : ℤ × ℤ) : rowAct p ModularGroup.T = (p.1, p.2 + p.1) := by
  simp [rowAct, ModularGroup.coe_T]
  ring

/-- **CS-4(2): the termwise law for every `γ ∈ SL₂(ℤ)`**: `F_z(γτ; p) = F_z(τ; p γ)`. By
induction over `closure {S, T} = SL₂(ℤ)` from `termDensity_S` and `termDensity_T`. -/
theorem termDensity_smul (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (g : SL(2, ℤ)) (τ : ℍ)
    (p : ℤ × ℤ) : termDensity H z (g • τ) p = termDensity H z τ (rowAct p g) := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction generalizing τ p with
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [rowAct_S]
      have := termDensity_S H hk z τ (p.2, -p.1)
      simp only [neg_neg] at this
      exact this
    · rw [rowAct_T]
      exact termDensity_T H z τ p
  | one => rw [one_smul, rowAct_one]
  | mul g h _ _ ihg ihh => rw [mul_smul, ihg, ihh, rowAct_mul]
  | inv g _ ihg =>
    have := ihg (g⁻¹ • τ) (rowAct p g⁻¹)
    rw [smul_inv_smul, ← rowAct_mul, inv_mul_cancel, rowAct_one] at this
    exact this.symm

/-! ### `ℤ² ∖ {0} = ⊔_{n ≥ 1} n · (primitive)` -/

section Orbits

open TauTrack.RankinSelberg EisensteinSeries
open scoped Pointwise Function

/-- `(v, n) ↦ n v`, a primitive vector times a positive integer. -/
def mulPair (q : Pairs × ℕ+) : ℤ × ℤ :=
  (((q.2 : ℕ) : ℤ) * (q.1 : Fin 2 → ℤ) 0, ((q.2 : ℕ) : ℤ) * (q.1 : Fin 2 → ℤ) 1)

theorem mulPair_injective : Function.Injective mulPair := by
  rintro ⟨v, n⟩ ⟨w, m⟩ h
  simp only [mulPair, Prod.mk.injEq] at h
  obtain ⟨h0, h1⟩ := h
  have hv := (gammaSet_one_mem_iff 1 _).mp v.2
  have hw := (gammaSet_one_mem_iff 1 _).mp w.2
  have hg : (((n : ℕ) : ℤ)).natAbs * Int.gcd ((v : Fin 2 → ℤ) 0) ((v : Fin 2 → ℤ) 1) =
      (((m : ℕ) : ℤ)).natAbs * Int.gcd ((w : Fin 2 → ℤ) 0) ((w : Fin 2 → ℤ) 1) := by
    rw [← Int.gcd_mul_left, ← Int.gcd_mul_left, h0, h1]
  rw [hv, hw, Int.natAbs_natCast, Int.natAbs_natCast, mul_one, mul_one] at hg
  have hnm : n = m := PNat.eq hg
  subst hnm
  have hn0 : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) rfl
  fin_cases i
  · exact mul_left_cancel₀ hn0 h0
  · exact mul_left_cancel₀ hn0 h1

theorem mem_range_mulPair {p : ℤ × ℤ} (hp : p ≠ 0) : p ∈ Set.range mulPair := by
  have hr0 : 0 < Int.gcd p.1 p.2 := by
    rw [Int.gcd_pos_iff]
    by_contra h
    simp only [not_or, ne_eq, not_not] at h
    exact hp (Prod.ext h.1 h.2)
  have hc := Int.gcd_div_gcd_div_gcd hr0
  have hv : ![p.1 / (Int.gcd p.1 p.2 : ℤ), p.2 / (Int.gcd p.1 p.2 : ℤ)] ∈ gammaSet 1 1 0 :=
    (gammaSet_one_mem_iff 1 _).mpr (by simpa using hc)
  refine ⟨(⟨_, hv⟩, ⟨_, hr0⟩), ?_⟩
  simp only [mulPair, PNat.mk_coe, Matrix.cons_val_zero, Matrix.cons_val_one]
  ext
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

/-- **Sorting `ℤ² ∖ {0}` by the greatest common divisor**, for a summable `f` with `f 0 = 0`:
`Σ_p f(p) = Σ_{v primitive} Σ_{n ≥ 1} f(n v)`. -/
theorem tsum_eq_tsum_pairs {f : ℤ × ℤ → ℂ} (hf : Summable f) (h0 : f 0 = 0) :
    Summable (f ∘ mulPair) ∧ ∑' p, f p = ∑' v : Pairs, ∑' n : ℕ+, f (mulPair (v, n)) := by
  have hs := hf.comp_injective mulPair_injective
  refine ⟨hs, ?_⟩
  rw [← mulPair_injective.tsum_eq (f := f) fun p hp ↦ mem_range_mulPair fun h ↦ hp (by rw [h, h0])]
  exact hs.tsum_prod

/-! ### Complex coset sums and the complex unfolding at level one -/

theorem out_inv_smul_cosetOfPair {α : Type*} {G : ℍ → α}
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) (v : Pairs) (z : ℍ) :
    G ((((cosetOfPair v).out : PSL(2, ℤ)))⁻¹ • z) = G (pairLift v • z) := by
  obtain ⟨⟨t, ht⟩, hout⟩ :=
    QuotientGroup.mk_out_eq_mul GammaInf (((pairLift v : PSL(2, ℤ)))⁻¹)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
  rw [cosetOfPair, hout, mul_inv_rev, inv_inv, mul_smul, ← zpow_neg, Tpsl_zpow_smul, hG]
  rfl

/-- Each coset of `Γ∞` comes from two pairs: complex form, for a summable pair series. -/
theorem tsum_cosetOfPair_complex (f : PSL(2, ℤ) ⧸ GammaInf → ℂ)
    (hf : Summable fun v : Pairs ↦ f (cosetOfPair v)) :
    ∑' v : Pairs, f (cosetOfPair v) = 2 * ∑' q, f q := by
  classical
  rw [← (hf.hasSum.tsum_fiberwise cosetOfPair).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  obtain ⟨v, rfl⟩ := exists_cosetOfPair_eq q
  have hneg : cosetOfPair (negPair v) = cosetOfPair v := (cosetOfPair_eq_iff _ _).mpr (Or.inr rfl)
  rw [cosetOfPair_preimage, ← Finset.coe_pair, Finset.tsum_subtype' _ (fun x ↦ f (cosetOfPair x)),
    Finset.sum_pair (negPair_ne v).symm, hneg, two_mul]

/-- **Unfolding at level one, complex form**: for a measurable `1`-periodic `G` with
`∫_{strip} ‖G‖ < ∞`, `∫_{strip} G dμ = ∫_{𝒟ᵒ} Σ_{q ∈ PSL₂(ℤ)/Γ∞} G(q⁻¹ τ) dμ`. (The argument of
`S69/UnfoldGamma0.integral_strip_eq_fd_tsum`, on Tau Ceti's tiling of a fundamental domain for
`Γ∞` by the translates of `𝒟ᵒ`.) -/
theorem integral_strip_eq_fdo_tsum {G : ℍ → ℂ} (hGm : Measurable G)
    (hG : ∀ (n : ℤ) (z : ℍ), G ((n : ℝ) +ᵥ z) = G z) (hfin : ∫⁻ z in strip, ‖G z‖ₑ ≠ ⊤) :
    ∫ z in strip, G z =
      ∫ z in ModularGroup.fdo, ∑' q : PSL(2, ℤ) ⧸ GammaInf, G (((q.out : PSL(2, ℤ)))⁻¹ • z) := by
  have hU := ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo GammaInf
  have hd : Pairwise (AEDisjoint volume on fun q : PSL(2, ℤ) ⧸ GammaInf ↦
      ((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) := fun q q' hqq' ↦ by
    have hne : ((q.out : PSL(2, ℤ)))⁻¹ ≠ ((q'.out : PSL(2, ℤ)))⁻¹ := fun h ↦
      hqq' (by rw [← Quotient.out_eq q, ← Quotient.out_eq q', inv_inj.mp h])
    exact ModularGroup.isFundamentalDomain_fdo.aedisjoint hne
  have hm : ∀ q : PSL(2, ℤ) ⧸ GammaInf, NullMeasurableSet
      (((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) volume := fun q ↦
    (ModularGroup.isOpen_fdo.measurableSet.const_smul _).nullMeasurableSet
  have hsm : ∀ g : PSL(2, ℤ), ∫ z in g • (ModularGroup.fdo : Set ℍ), G z =
      ∫ z in ModularGroup.fdo, G (g • z) := fun g ↦ by
    rw [← Set.image_smul, ← (measurePreserving_smul g volume).setIntegral_image_emb
      (measurableEmbedding_const_smul g) G _]
  have hsl : ∀ g : PSL(2, ℤ), ∫⁻ z in g • (ModularGroup.fdo : Set ℍ), ‖G z‖ₑ =
      ∫⁻ z in ModularGroup.fdo, ‖G (g • z)‖ₑ := fun g ↦ by
    rw [← Set.image_smul, ← (measurePreserving_smul g volume).setLIntegral_comp_emb
      (measurableEmbedding_const_smul g) (fun z ↦ ‖G z‖ₑ) _]
  have hinv := TauTrack.S69.UnfoldGamma0.GammaInf_invariant hG
  have hL : ∫⁻ z in strip, ‖G z‖ₑ = ∑' q : PSL(2, ℤ) ⧸ GammaInf,
      ∫⁻ z in ModularGroup.fdo, ‖G (((q.out : PSL(2, ℤ)))⁻¹ • z)‖ₑ := by
    rw [isFundamentalDomain_strip.setLIntegral_eq hU _ (fun g z ↦ by simp only [hinv]),
      lintegral_iUnion₀ hm hd]
    simp only [hsl]
  have hint : IntegrableOn G (⋃ q : PSL(2, ℤ) ⧸ GammaInf,
      ((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) volume := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← isFundamentalDomain_strip.setLIntegral_eq hU _
      (fun g z ↦ by simp only [hinv])]
    exact hfin.lt_top
  rw [setIntegral_strip_eq_iUnion G hG, integral_iUnion_ae hm hd hint]
  simp only [hsm]
  refine (integral_tsum (f := fun (q : PSL(2, ℤ) ⧸ GammaInf) z ↦ G (((q.out : PSL(2, ℤ)))⁻¹ • z))
    (fun q ↦ (hGm.comp (measurable_const_smul _)).aestronglyMeasurable) ?_).symm
  rw [← hL]
  exact hfin

end Orbits

/-! ### The unfolded function and the strip integral -/

section Assembly

open TauTrack.RankinSelberg
open scoped Pointwise

theorem twKerTerm_zero (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : twKerTerm lam μ τ z 0 = 0 := by
  unfold twKerTerm
  have h : (fun s ↦ twTerm μ τ z s 0) = fun _ ↦ 0 := funext fun s ↦ twTerm_zero_zero μ τ z s
  rw [h, iteratedDeriv_const]
  simp

theorem termDensity_zero (z τ : ℍ) : termDensity H z τ 0 = 0 := by
  simp [termDensity, twKerTerm_zero]

/-- **The unfolded function** `G_z(τ) = Σ_{n ≥ 1} F_z(τ; 0, n)`. -/
noncomputable def unfoldG (z τ : ℍ) : ℂ := ∑' n : ℕ+, termDensity H z τ (0, ((n : ℕ) : ℤ))

theorem rowAct_zero_left (n : ℤ) (g : SL(2, ℤ)) : rowAct (0, n) g = (n * g 1 0, n * g 1 1) := by
  simp [rowAct]

theorem unfoldG_periodic (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (m : ℤ) (τ : ℍ) :
    unfoldG H z ((m : ℝ) +ᵥ τ) = unfoldG H z τ := by
  unfold unfoldG
  refine tsum_congr fun n ↦ ?_
  rw [← UpperHalfPlane.modular_T_zpow_smul, termDensity_smul H hk, rowAct_zero_left,
    ModularGroup.coe_T_zpow]
  simp

/-- **The lift density, unfolded**: `F_z(τ) = y Σ_{q ∈ PSL₂(ℤ)/Γ∞} G_z(q⁻¹ τ)` (sort
`(a, d) ≠ 0` as `n v` with `v` primitive, move `v` to `(0, 1)` by `γ_v` (`termDensity_smul`),
and count each coset twice through `±v`). -/
theorem liftDensity_eq_tsum_unfoldG (hk : Even ((lam : ℤ) + 1)) (z τ : ℍ) :
    liftDensity H z τ = (z.im : ℂ) *
      ∑' q : PSL(2, ℤ) ⧸ GammaInf, unfoldG H z (((q.out : PSL(2, ℤ)))⁻¹ • τ) := by
  have hc : ((z.im / 2 : ℝ) : ℂ) ≠ 0 := by
    have := z.im_pos
    exact_mod_cast (by positivity : z.im / 2 ≠ 0)
  have hS := hasSum_termDensity H z τ
  have hsum : Summable (termDensity H z τ) := (summable_mul_left_iff hc).mp hS.summable
  obtain ⟨hs, hdec⟩ := tsum_eq_tsum_pairs hsum (termDensity_zero H z τ)
  have hrow : ∀ (v : Pairs) (n : ℕ+), termDensity H z τ (mulPair (v, n)) =
      termDensity H z (pairLift v • τ) (0, ((n : ℕ) : ℤ)) := by
    intro v n
    rw [termDensity_smul H hk, rowAct_zero_left]
    have h0 := congrFun (pairLift_row v) 0
    have h1 := congrFun (pairLift_row v) 1
    simp only [mulPair]
    rw [h0, h1]
  have hpair : ∀ v : Pairs, ∑' n : ℕ+, termDensity H z τ (mulPair (v, n)) =
      unfoldG H z (pairLift v • τ) := fun v ↦ by
    unfold unfoldG
    exact tsum_congr fun n ↦ hrow v n
  have hper := unfoldG_periodic H hk z
  have hsv : Summable fun v : Pairs ↦
      unfoldG H z ((((cosetOfPair v).out : PSL(2, ℤ)))⁻¹ • τ) := by
    simp only [out_inv_smul_cosetOfPair hper]
    exact hs.prod.congr fun v ↦ hpair v
  have hcos := tsum_cosetOfPair_complex (fun q ↦ unfoldG H z (((q.out : PSL(2, ℤ)))⁻¹ • τ)) hsv
  simp only [out_inv_smul_cosetOfPair hper] at hcos
  rw [← hS.tsum_eq, tsum_mul_left, hdec]
  simp only [hpair]
  rw [hcos]
  push_cast
  ring

/-- **CS-4(3), the unfolding**: if `G_z` is measurable with `∫_{strip} |G_z| dμ < ∞`, then
`Φ(z) = y ∫_{strip} G_z dμ`. -/
theorem shkLift_eq_strip (hk : Even ((lam : ℤ) + 1)) (z : ℍ) (hGm : Measurable (unfoldG H z))
    (hfin : ∫⁻ τ in strip, ‖unfoldG H z τ‖ₑ ≠ ⊤) :
    shkLift H z = (z.im : ℂ) * ∫ τ in strip, unfoldG H z τ := by
  rw [integral_strip_eq_fdo_tsum hGm (unfoldG_periodic H hk z) hfin, ← integral_const_mul]
  unfold shkLift
  refine setIntegral_congr_fun ModularGroup.isOpen_fdo.measurableSet fun τ _ ↦ ?_
  exact liftDensity_eq_tsum_unfoldG H hk z τ

end Assembly

/-! ## CS-4(3), domination: the `(0, n)`-terms -/

theorem twKerTerm_one_zero_n (lam : ℕ) (τ : ℂ) (z : ℍ) (n : ℤ) :
    twKerTerm lam 1 τ z (0, n) = 0 := by
  unfold twKerTerm
  have h : (fun s ↦ twTerm 1 τ z s (0, n)) = fun _ ↦ 0 :=
    funext fun s ↦ twTerm_one_zero_n τ z s n
  rw [h, iteratedDeriv_const]
  simp

/-- At `a = 0` only `μ = 0` survives: `F_z(τ; 0, n) = h₀(τ) \overline{∂^λ T⁰_{(0,n)}} v^{k−½}`. -/
theorem termDensity_zero_n (z τ : ℍ) (n : ℤ) : termDensity H z τ (0, n) =
    H.hMu0 τ * conj (twKerTerm lam 0 τ z (0, n)) * ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ) := by
  simp [termDensity, twKerTerm_one_zero_n]

/-- `|θ_{1,0}(τ, w)| ≤ e^{4πρ²/v} Σ_j e^{−πj²v}` when `|Im w| ≤ ρ` (`4|j|ρ ≤ j²v + 4ρ²/v`). -/
theorem norm_thetaMu0_le {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ} {ρ : ℝ} (hw : |w.im| ≤ ρ) :
    ‖thetaMu0 τ w‖ ≤
      Real.exp (4 * π * ρ ^ 2 / τ.im) * ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * τ.im)) := by
  have h2 : 0 < (2 * τ).im := by
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; positivity
  have hs := ((summable_jacobiTheta₂_term_iff (2 * w) (2 * τ)).mpr h2).norm
  have hg : Summable fun j : ℤ ↦ Real.exp (-(π * (j : ℝ) ^ 2 * τ.im)) := by
    have hI : 0 < (I * (τ.im : ℂ)).im := by simpa using hτ
    have := ((summable_jacobiTheta₂_term_iff 0 (I * (τ.im : ℂ))).mpr hI).norm
    refine this.congr fun j ↦ ?_
    rw [norm_jacobiTheta₂_term]
    simp only [mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add, zero_im]
    ring_nf
  unfold thetaMu0 jacobiTheta₂
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  rw [← tsum_mul_left]
  refine hs.tsum_le_tsum (fun j ↦ ?_) (hg.mul_left _)
  rw [norm_jacobiTheta₂_term, ← Real.exp_add, Real.exp_le_exp]
  have him : (2 * w).im = 2 * w.im := by simp
  have him2 : (2 * τ).im = 2 * τ.im := by simp
  rw [him, him2]
  have hj : -((j : ℝ) * w.im) ≤ |(j : ℝ)| * ρ := by
    have := neg_abs_le ((j : ℝ) * w.im)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (j : ℝ)]
  have hamgm : 4 * π * |(j : ℝ)| * ρ ≤ π * (j : ℝ) ^ 2 * τ.im + 4 * π * ρ ^ 2 / τ.im := by
    have h1 := div_nonneg (sq_nonneg (|(j : ℝ)| * τ.im - 2 * ρ)) hτ.le
    have e : (|(j : ℝ)| * τ.im - 2 * ρ) ^ 2 / τ.im =
        (j : ℝ) ^ 2 * τ.im + 4 * ρ ^ 2 / τ.im - 4 * |(j : ℝ)| * ρ := by
      have hj2 : |(j : ℝ)| ^ 2 = (j : ℝ) ^ 2 := sq_abs _
      field_simp
      linear_combination τ.im ^ 2 * hj2
    rw [e] at h1
    have h3 := mul_nonneg Real.pi_pos.le h1
    have e2 : π * ((j : ℝ) ^ 2 * τ.im + 4 * ρ ^ 2 / τ.im - 4 * |(j : ℝ)| * ρ) =
        π * (j : ℝ) ^ 2 * τ.im + 4 * π * ρ ^ 2 / τ.im - 4 * π * |(j : ℝ)| * ρ := by ring
    linarith
  have hpj : 0 ≤ π := Real.pi_pos.le
  have hj' := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ 4 * π)
  linarith

/-- **The `(0, n)`-term at `s = 0`, bounded** (Cauchy's estimate on `|s| = πy²/16`):
`|∂_s^λ T⁰_{(0,n)}(τ)| ≤ λ! (16/(πy²))^λ · 2 e^{−πy²n²/(8v) + πy²/(64v)} Σ_j e^{−πj²v}`. -/
theorem norm_twKerTerm_zero_n_le {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) {n : ℤ}
    (hn : 1 ≤ n) :
    ‖twKerTerm lam 0 τ z (0, n)‖ ≤ lam.factorial *
      (2 * Real.exp (-(π * z.im ^ 2 * (n : ℝ) ^ 2 / (8 * τ.im)) + π * z.im ^ 2 / (64 * τ.im)) *
        ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * τ.im))) / (π * z.im ^ 2 / 16) ^ lam := by
  have hy := z.im_pos
  have hpi := Real.pi_pos
  have hR : 0 < π * z.im ^ 2 / 16 := by positivity
  unfold twKerTerm
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le lam hR
    (differentiable_twTerm hτ z 0 (0, n)).diffContOnCl fun s hs ↦ ?_
  have hsR : ‖s‖ = π * z.im ^ 2 / 16 := mem_sphere_zero_iff_norm.mp hs
  rw [twTerm_zero_n hτ z s n]
  have ha : |s.re| ≤ π * z.im ^ 2 / 16 := hsR ▸ Complex.abs_re_le_norm s
  have hb : |s.im| ≤ π * z.im ^ 2 / 16 := hsR ▸ Complex.abs_im_le_norm s
  set X : ℝ := z.im * n / 2 - s.im / (π * z.im) with hX
  set Y : ℝ := s.re / (π * z.im) with hY
  have hw : ((z.im : ℂ) * n / 2 + I * s / (π * z.im)) = (X : ℂ) + (Y : ℂ) * I := by
    have hs' : s = (s.re : ℂ) + (s.im : ℂ) * I := (re_add_im s).symm
    rw [hs']
    simp only [hX, hY]
    push_cast
    linear_combination ((s.im : ℂ) / (π * z.im)) * I_sq
  have hE : (-(π * ((z.im : ℂ) * n / 2 + I * s / (π * z.im)) ^ 2 / τ.im)).re =
      -(π * (X ^ 2 - Y ^ 2) / τ.im) := by
    rw [hw]
    have e : -(π * ((X : ℂ) + (Y : ℂ) * I) ^ 2 / τ.im) =
        ((-(π * (X ^ 2 - Y ^ 2) / τ.im) : ℝ) : ℂ) + ((-(2 * π * X * Y / τ.im) : ℝ) : ℂ) * I := by
      push_cast
      linear_combination (-(π * (Y : ℂ) ^ 2 / τ.im)) * I_sq
    rw [e]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
      add_zero]
  have hXY : z.im ^ 2 * (n : ℝ) ^ 2 / 8 ≤ X ^ 2 - Y ^ 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb' : |s.im / (π * z.im)| ≤ z.im / 16 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < π * z.im), div_le_iff₀ (by positivity)]
      nlinarith
    have ha' : |s.re / (π * z.im)| ≤ z.im / 16 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < π * z.im), div_le_iff₀ (by positivity)]
      nlinarith
    have hX1 : 7 * z.im * n / 16 ≤ X := by
      have h1 := le_abs_self (s.im / (π * z.im))
      have hyn : z.im ≤ z.im * n := by nlinarith
      simp only [hX]
      linarith
    have hY1 : Y ^ 2 ≤ (z.im / 16) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha' 2
    have hX2 : (7 * z.im * n / 16) ^ 2 ≤ X ^ 2 :=
      pow_le_pow_left₀ (by positivity) hX1 2
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hy2 : (z.im / 16) ^ 2 ≤ z.im ^ 2 * (n : ℝ) ^ 2 / 256 := by
      have := mul_le_mul_of_nonneg_left hn2 (sq_nonneg z.im)
      nlinarith
    have e : (7 * z.im * n / 16) ^ 2 = 49 * (z.im ^ 2 * (n : ℝ) ^ 2) / 256 := by ring
    have hpos : 0 ≤ z.im ^ 2 * (n : ℝ) ^ 2 := by positivity
    linarith
  have hθ := norm_thetaMu0_le hτ (w := (z.re : ℂ) * n / 2 + s / (π * z.im)) (ρ := z.im / 16)
    (by
      have e : ((z.re : ℂ) * n / 2 + s / (π * z.im)).im = s.im / (π * z.im) := by
        have e1 : ((z.re : ℂ) * n / 2 + s / (π * z.im)) =
            ((z.re * n / 2 : ℝ) : ℂ) + s * (((π * z.im)⁻¹ : ℝ) : ℂ) := by
          push_cast; ring
        rw [e1, add_im, ofReal_im, Complex.mul_im, ofReal_re, ofReal_im, div_eq_mul_inv]
        ring
      rw [e, abs_div, abs_of_pos (by positivity : 0 < π * z.im), div_le_iff₀ (by positivity)]
      nlinarith)
  have hχ : ‖2 * I * ((chiM4 n : ℤ) : ℂ)‖ ≤ 2 := by
    rw [norm_mul, norm_mul, norm_I, Complex.norm_intCast]
    have := abs_chiM4_le n
    norm_num
    exact_mod_cast this
  rw [norm_mul, norm_mul, Complex.norm_exp, hE]
  have hexp : Real.exp (-(π * (X ^ 2 - Y ^ 2) / τ.im)) ≤
      Real.exp (-(π * z.im ^ 2 * (n : ℝ) ^ 2 / (8 * τ.im))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hτ]
    have h8 := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ 8 * π * τ.im)
    have e1 : 8 * π * τ.im * (z.im ^ 2 * (n : ℝ) ^ 2 / 8) = π * z.im ^ 2 * (n : ℝ) ^ 2 * τ.im := by
      ring
    have e2 : 8 * π * τ.im * (X ^ 2 - Y ^ 2) = π * (X ^ 2 - Y ^ 2) * (8 * τ.im) := by ring
    linarith
  have e4 : 4 * π * (z.im / 16) ^ 2 / τ.im = π * z.im ^ 2 / (64 * τ.im) := by
    field_simp; ring
  rw [e4] at hθ
  rw [Real.exp_add]
  have hS : 0 ≤ ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * τ.im)) :=
    tsum_nonneg fun j ↦ (Real.exp_pos _).le
  calc ‖2 * I * ((chiM4 n : ℤ) : ℂ)‖ * Real.exp (-(π * (X ^ 2 - Y ^ 2) / τ.im)) *
        ‖thetaMu0 τ ((z.re : ℂ) * n / 2 + s / (π * z.im))‖
      ≤ 2 * Real.exp (-(π * z.im ^ 2 * (n : ℝ) ^ 2 / (8 * τ.im))) *
          (Real.exp (π * z.im ^ 2 / (64 * τ.im)) *
            ∑' j : ℤ, Real.exp (-(π * (j : ℝ) ^ 2 * τ.im))) := by
        gcongr
    _ = _ := by ring

/-- **The `j`-series of the `(0, n)`-term** (the seed of the `u`-integral):
`T⁰_{(0,n)}(τ; s) = Σ_j 2i χ₋₄(n) exp(−π(yn/2 + is/(πy))²/v + 2πi j (2ξ) + πi j² (2τ))`,
`ξ = xn/2 + s/(πy)`. -/
theorem twTerm_zero_n_tsum {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (n : ℤ) :
    twTerm 0 τ z s (0, n) = ∑' j : ℤ, 2 * I * chiM4 n *
      cexp (-(π * (z.im * n / 2 + I * s / (π * z.im)) ^ 2 / τ.im) +
        (2 * π * I * j * (2 * (z.re * n / 2 + s / (π * z.im))) + π * I * j ^ 2 * (2 * τ))) := by
  rw [twTerm_zero_n hτ z s n]
  unfold thetaMu0 jacobiTheta₂
  rw [← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [jacobiTheta₂_term, mul_assoc (2 * I * ((chiM4 n : ℤ) : ℂ)), ← Complex.exp_add]

end TauTrack.ShimuraKohnen
