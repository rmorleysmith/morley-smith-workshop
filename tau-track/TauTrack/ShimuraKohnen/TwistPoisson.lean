module

public import TauTrack.ShimuraKohnen.KernelPoisson

/-!
# The `D = −4` twisted generating theta and its kernel (round 4: CS-1, CS-2)

**The twist.** For `μ ∈ {0, 1}` the weight `W_μ(Q)` (`wM4`) of a form `Q = [a, b, c]` is
`χ₋₄(Q)` on the forms with `b = 2β` even and `D' = ac − β² ≡ μ (mod 4)`, where `χ₋₄(Q) = χ₋₄(a)`
for `a` odd and `χ₋₄(c)` otherwise (`chiM4`; the explicit formula for `D = −4` in place of Tau
Ceti's `genusChar`). The **twisted generating theta** (`twTheta`) is the Siegel theta of
`round 3` at `τ/4`, weighted by `W_μ`:

`T_μ(τ, z; s) = Σ_Q W_μ(Q) exp(s Q(z,1)/y²) e(uΔ/16) exp(−πv(Δ + 2Q_z²)/8)`.

**CS-1: Poisson and the twisted laws.**
* `row_poisson4`, `twRow`: Poisson summation in `c` along `c ≡ c₀ (mod 4)`, then the finite
  Fourier transform `Ŵ_μ(a, b, d) = Σ_{c₀ mod 4} W_μ(a, b, c₀) e(c₀d/4)` (`whatC`).
* `bExpC_quarter`, `twBsum`, **`twTheta_eq`** (Borcherds' form): with the rescaling
  `P(a, d/4; τ/4, s) = P(a/2, d/2; τ, 2s)`,
  `T_μ = (y/(2√v)) Σ_{(a,d) ∈ ℤ²} e^{P(a/2, d/2; τ, 2s)} (Ŵ_μ(a, 0, d) θ_{1,0} +
  Ŵ_μ(a, 2, d) θ_{1,1})(τ, ξ(a/2, d/2; τ, 2s))`.
* **`finite_identity`** (a table over `a, d mod 4`, by `decide`): the Gauss sum
  `Σ_{c mod 4} χ₋₄(c) e(cd/4) = 2i χ₋₄(d)` and its companions in the form
  `Ŵ_μ(−d, 0, a) ± Ŵ_μ(−d, 2, a) = i (Ŵ_0(a, b, d) + (1 − 2μ) Ŵ_1(a, b, d))`, `b = 0, 2`.
* With `rotZ2 : (a, d) ↦ (−d, a)`, `pExpC_S`, `xiC_S` and the `A₁`-theta inversion
  (`twTerm_S`): **`twTheta_S`**, **`twTheta_S_sqrt`**:
  `T_μ(−1/τ, z; s/τ) = |τ| · √τ (1 + i)/2 · (T_0 + (1 − 2μ) T_1)(τ, z; s)`; and
  **`twTheta_T`**: `T_μ(τ + 1) = e(−μ/4) T_μ(τ)` (`twTheta_zero_T`, `twTheta_one_T`). The
  untwisted laws (`sgTheta_zero_S`, `sgTheta_zero_T`) are of type `ρ_{A₁}`:
  `S ↦ e(−1/8)/√2 · [[1, 1], [1, −1]]`, `T ↦ diag(1, i)`. These are of the conjugate type `ρ*`
  (`S ↦ e(1/8)/√2 · [[1, 1], [1, −1]]`, `T ↦ diag(1, −i)`) with constant `1`, as check C of
  round 3 predicted.
* `whatC_zero_zero`, `twTerm_zero_zero`: the `(a, d) = (0, 0)` term vanishes
  (`Σ_{c₀ mod 4} χ₋₄(c₀) = 0`).

**CS-2: the Taylor coefficients in `s`.**
* `twTheta_neg_s` (from `wM4_neg`): `T_μ` is **odd** in `s`, so `twKer_even_eq_zero`: only odd
  `λ = k − 1`, i.e. even `k`, survive (the reverse of `sgTheta_neg_s`).
* `differentiable_twTheta`: `s ↦ T_μ(τ, z; s)` is entire
  (`Complex.differentiableOn_tsum_of_summable_norm` with the majorant `norm_sgTerm_le`).
* `twKer λ μ τ z = ∂_s^λ T_μ(τ, z; 0)` (`λ!` times the kernel). **`twKer_S`**, **`twKer_T`**
  (by `iteratedDeriv_comp_const_mul`): `K_μ(−1/τ) = τ^λ |τ| i (−iτ/2)^{1/2} (K_0 ± K_1)(τ)`,
  `K_μ(τ + 1) = e(−μ/4) K_μ(τ)`; **`twKerV_S`**: `√v K_μ` has **weight `λ + ½`**, type `ρ*`,
  multiplier `τ^λ √τ (1 + i)/2`.
* **`iteratedDeriv_twTheta`**, **`twKer_eq_tsum`**: termwise differentiation (majorant
  `norm_qz_pow_mul_le`: `|q|^n ≤ n! e^{|q|}` and a shift of `s` by `q̄/|q|`), so
  `K_μ^{(λ)}(τ, z) = Σ_Q W_μ(Q) (Q(z,1)/y²)^λ e(uΔ/16) e^{−πv(Δ + 2Q_z²)/8}`: the kernel of
  `scripts/numerics/shk_twist_poisson.py`; conjugated, it is the shape of the round-2 kernel
  `kernel λ (twistG 4 τ) (twistW 4 …)` (that identification is not formalised here).
* `norm_twKer_le`: `K_μ^{(λ)}` is bounded on `Im τ ≥ 4v₀`, `Im z ≥ y₀`, `majK z ≤ M`, uniformly
  in `Re τ` (the theta side of CS-3).
* **The `z`-side.** `wM4_formT`, `wM4_formS` (tables mod 4): `W_μ` is invariant under `Q ↦ Q ∘ T`,
  `Q ↦ Q ∘ S` (`χ₋₄` is a genus character on the support `D' ≡ 0, 1 (mod 4)`). With
  `sgExp_z_T`, `sgExp_z_S` (`Q(−1/z, 1)/Im(−1/z)² = z̄² (Q ∘ S)(z, 1)/y²`): `twTheta_smulT`,
  `twTheta_smulS` (`T_μ(τ, −1/z; s) = T_μ(τ, z; s z̄²)`), hence **`twKer_smulT`**,
  **`twKer_smulS`**: `K_μ^{(λ)}(τ, −1/z) = z̄^{2λ} K_μ^{(λ)}(τ, z)`, `K_μ^{(λ)}(τ, z + 1) =
  K_μ^{(λ)}(τ, z)`: weight `(0, 2λ)` in `z`.

So `√v K^{(k−1)}_μ(τ, z)` is a kernel of weight `k − ½` (type `ρ*`) in `τ` and weight `2k − 2`
(antiholomorphic factor `(c z̄ + d)^{2k−2}`) in `z`, for even `k`. No named inputs.

Numerics (`scripts/numerics/shk_twist_poisson.py`, floats bounded only): F (Borcherds' form),
G (the finite identity), H (the `S`- and `T`-laws) all pass.

## Construction sheet: what is still missing

**CS-3, integrability over `F₁`.** The pairing is `Φ(z) = ∫_{F₁} Σ_μ h_μ(τ) \overline{√v K_μ(τ, z)}
v^{k−½} dμ(τ)` with `(h_0, h_1)` the vector-valued form of `H ∈ S⁺_{k−½}` (type `ρ`, paired
with `\overline{ρ*} = ρ`, so the integrand is `SL₂(ℤ)`-invariant and the domain is `F₁`).
Theta side: `norm_twKer_le` (bounded for `v ≥ √3/2`). Missing: (a) **exponential decay** of
`h_μ` at the cusp, `|h_μ(τ)| ≤ C e^{−2πv/4}` for `v ≥ v₀` (from `c(0) = 0` and the `q`-series;
`PlusCuspBound` has only `|h|² v^{k−½} ≤ C`, which is not enough against a bounded kernel:
`∫^∞ v^{k/2 − 7/4} dv` diverges); (b) the dictionary `H ↦ (h_0, h_1)` with its `ρ`-laws (Eichler–
Zagier Thm 5.4, as in `Siegel/PlusSpaceConverse`); (c) measurability, and `∫_{F₁} v^{−2} < ∞`
(to reuse from `RankinSelberg/Unfolding`).

**CS-4, unfolding.** Seeds here: `twTheta_eq` (the sum over `(a, d)`), `twTerm_S` (the
termwise `S`-law), `twTerm_zero_zero` (no `(0, 0)` term). Missing: (a) the termwise `T`-law of
`twTerm` and, by composition, the law of the `(a, d)`-term under every `γ ∈ SL₂(ℤ)`, so that
`Σ_{(a,d) ≠ 0} = Σ_{n ≥ 1} Σ_{γ ∈ Γ_∞\SL₂(ℤ)} (term at (0, n)) | γ` (Borcherds, Thm 7.1); (b)
Fubini/dominated convergence on the strip `[0, 1] × (0, ∞)`; (c) the `u`-integral of the `(0, n)`
term against `h_μ`, picking `c(|D| n²/d²)` through the `θ_{1,ν}` expansion and the Gauss-sum
weights `Ŵ`; (d) the `v`-integral, a `Γ`-integral; (e) the result
`Σ_{n ≥ 1} Σ_{d ∣ n} (D/d) d^{k−1} c(|D| n²/d²) qⁿ` with `D = −4`, which is `A_4(n)` of
`ShimuraPlus.shimuraLift_eq` at `t = 4` (check E of round 3), and then, with `twKer_smulS`,
`twKer_smulT` passed through the integral, `Φ ∈ S_{2k−2}(SL₂(ℤ))`.

Classical: Borcherds, *Invent. Math.* 132 (1998), Thms 4.1, 5.2, 7.1; Bruinier–Ono, *Ann. of
Math.* 172 (2010), §4 (twisted Siegel theta); Niwa, *Nagoya Math. J.* 56 (1975); Shintani,
*Nagoya Math. J.* 58 (1975); Kohnen, *Math. Ann.* 271 (1985); Eichler–Zagier, *The Theory of
Jacobi Forms* (1985), §5 `[memory]`; Gauss sums: Ireland–Rosen, Ch. 6. No novelty is claimed.
-/

@[expose] public section

open Complex TauCeti TauCeti.BinaryQuadraticForm
open scoped Real UpperHalfPlane

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel.PlusSpace (thetaMu0 thetaMu1 thetaMu0_S thetaMu1_S
  jacobiTheta₂_term_two_mul jacobiTheta₂_term_two_mul_add_one cpow_half_mul_one_add_I)

/-! ## Exponents with complex atoms -/

/-- `bExp` with complex `a, b, d`. -/
noncomputable def bExpC (u v x y : ℝ) (s a b d : ℂ) : ℂ :=
  -(π * y ^ 2 * ((a * u + d) ^ 2 + a ^ 2 * v ^ 2) / v) +
    2 * π * I * d * x * (a * x + b) +
    π * I * ((u : ℂ) + v * I) / 2 * (b + 2 * a * x) ^ 2 -
    I * s * (a * ((u : ℂ) + v * I) + d) / v +
    I * s * (2 * a * ((x : ℂ) + y * I) + b) / y + s ^ 2 / (4 * π * v * y ^ 2)

/-- `pExp` with complex `a, d`. -/
noncomputable def pExpC (u v x y : ℝ) (s a d : ℂ) : ℂ :=
  -(π * y ^ 2 * ((a * u + d) ^ 2 + a ^ 2 * v ^ 2) / v) +
    2 * π * I * a * x ^ 2 * (a * ((u : ℂ) + v * I) + d) -
    I * s * (a * ((u : ℂ) + v * I) + d) / v +
    2 * I * s * a * ((x : ℂ) + y * I) / y + s ^ 2 / (4 * π * v * y ^ 2)

/-- `xiB` with complex `a, d`. -/
noncomputable def xiC (u v x y : ℝ) (s a d : ℂ) : ℂ :=
  x * (a * ((u : ℂ) + v * I) + d) + s / (2 * π * y)

/-! ## Poisson summation along `c ≡ c₀ (mod 4)` -/

/-- The quadratic coefficient of `m` in `sgExp` at `c = c₀ + 4m`. -/
theorem sgExp_shift4 (u v x y : ℝ) (hy : y ≠ 0) (s : ℂ) (a b c₀ m : ℤ) :
    sgExp u v x y s a b (c₀ + 4 * m) = sgExp u v x y s a b c₀ +
      (-π * ((v : ℂ) / ((y / 4 : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ 2 + 2 * π *
        (4 * (s / (2 * π * y ^ 2) - I * u * a + v * a - v * (a * (x ^ 2 + y ^ 2) + b * x) / y ^ 2)
          - 4 * v * c₀ / y ^ 2) * m) := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold sgExp
  push_cast
  field_simp
  ring

/-- The dual exponent of `sgExp_shift4`: `bExpC` at `n/4`, with the phase `e(c₀n/4)`. -/
theorem dual_shift4 (u v x y : ℝ) (hv : v ≠ 0) (hy : y ≠ 0) (s : ℂ) (a b c₀ : ℤ) (n : ℤ) :
    sgExp u v x y s a b c₀ +
      -π / ((v : ℂ) / ((y / 4 : ℝ) : ℂ) ^ 2) * ((n : ℂ) + I *
        (4 * (s / (2 * π * y ^ 2) - I * u * a + v * a - v * (a * (x ^ 2 + y ^ 2) + b * x) / y ^ 2)
          - 4 * v * c₀ / y ^ 2)) ^ 2 =
    bExpC u v x y s a b ((n : ℂ) / 4) + 2 * π * I * c₀ * n / 4 := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold sgExp bExpC
  push_cast
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four]
  ring_nf

/-- **Poisson summation along `c ≡ c₀ (mod 4)`**. -/
theorem row_poisson4 {u v x y : ℝ} (hv : 0 < v) (hy : 0 < y) (s : ℂ) (a b c₀ : ℤ) :
    ∑' m : ℤ, cexp (sgExp u v x y s a b (c₀ + 4 * m)) =
      (((y / 4) / Real.sqrt v : ℝ) : ℂ) *
        ∑' n : ℤ, cexp (bExpC u v x y s a b ((n : ℂ) / 4) + 2 * π * I * c₀ * n / 4) := by
  have hy4 : 0 < y / 4 := by positivity
  have hA : 0 < ((v : ℂ) / ((y / 4 : ℝ) : ℂ) ^ 2).re := by
    rw [show (v : ℂ) / ((y / 4 : ℝ) : ℂ) ^ 2 = ((v / (y / 4) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ofReal_re]
    positivity
  have h1 : ∀ m : ℤ, cexp (sgExp u v x y s a b (c₀ + 4 * m)) = cexp (sgExp u v x y s a b c₀) *
      cexp (-π * ((v : ℂ) / ((y / 4 : ℝ) : ℂ) ^ 2) * (m : ℂ) ^ 2 + 2 * π *
        (4 * (s / (2 * π * y ^ 2) - I * u * a + v * a - v * (a * (x ^ 2 + y ^ 2) + b * x) / y ^ 2)
          - 4 * v * c₀ / y ^ 2) * m) := fun m ↦ by
    rw [sgExp_shift4 u v x y hy.ne' s a b c₀, Complex.exp_add]
  rw [tsum_congr h1, tsum_mul_left, Complex.tsum_exp_neg_quadratic hA, one_div_cpow_half hv hy4,
    ← mul_assoc, mul_comm (cexp _), mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.exp_add, dual_shift4 u v x y hv.ne' hy.ne' s a b c₀ n]

/-! ## The Gaussian bound with real atoms -/

/-- The real part of `bExpC` at real atoms. -/
theorem re_bExpC (u v x y : ℝ) (hv : v ≠ 0) (hy : y ≠ 0) (s : ℂ) (a b d : ℝ) :
    (bExpC u v x y s a b d).re =
      -(π * y ^ 2 / v * ((a * u + d) ^ 2 + a ^ 2 * v ^ 2) + π * v / 2 * (b + 2 * a * x) ^ 2) +
      (s.re * a * v + s.im * (a * u + d)) / v - (2 * s.re * a * y + s.im * (2 * a * x + b)) / y +
      (s.re ^ 2 - s.im ^ 2) / (4 * π * v * y ^ 2) := by
  have e1 : ∀ w : ℂ, w / (v : ℂ) = w * ((v⁻¹ : ℝ) : ℂ) := fun w ↦ by push_cast; ring
  have e2 : ∀ w : ℂ, w / (y : ℂ) = w * ((y⁻¹ : ℝ) : ℂ) := fun w ↦ by push_cast; ring
  have e3 : ∀ w : ℂ, w / (4 * π * v * y ^ 2 : ℂ) = w * (((4 * π * v * y ^ 2)⁻¹ : ℝ) : ℂ) :=
    fun w ↦ by push_cast; ring
  have e4 : ∀ w : ℂ, w / (2 : ℂ) = w * ((1 / 2 : ℝ) : ℂ) := fun w ↦ by push_cast; ring
  rw [bExpC, e1, e1, e2, e3, e4]
  simp only [add_re, sub_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    add_im, pow_two, re_ofNat, im_ofNat]
  field_simp
  ring

/-- **The Gaussian bound on the dual side, real atoms**: `Re bExpC ≤ K − δ(a² + b² + d²)`. -/
theorem re_bExpC_le {u v x y : ℝ} (hv : 0 < v) (hy : 0 < y) (s : ℂ) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ a b d : ℝ,
      (bExpC u v x y s a b d).re ≤ K - δ * (a ^ 2 + b ^ 2 + d ^ 2) := by
  set m : ℝ := min (min (π * y ^ 2 / v) (π * y ^ 2 * v)) (π * v / 2) with hmdef
  have hm : 0 < m := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hm1 : m ≤ π * y ^ 2 / v := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ π * y ^ 2 * v := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ π * v / 2 := min_le_right _ _
  set K' : ℝ := 3 + 2 * u ^ 2 + 8 * x ^ 2 with hK'
  have hK : 0 < K' := by positivity
  set δ₀ : ℝ := m / K' with hδ₀
  have hδ : 0 < δ₀ := by positivity
  set α : ℝ := -s.re + s.im * u / v - 2 * s.im * x / y
  set β : ℝ := s.im / v
  set γ : ℝ := -s.im / y
  refine ⟨(s.re ^ 2 - s.im ^ 2) / (4 * π * v * y ^ 2) + (α ^ 2 + β ^ 2 + γ ^ 2) / (2 * δ₀),
    δ₀ / 2, by positivity, fun A B D ↦ ?_⟩
  rw [re_bExpC u v x y hv.ne' hy.ne']
  have hℓ : (s.re * A * v + s.im * (A * u + D)) / v -
      (2 * s.re * A * y + s.im * (2 * A * x + B)) / y
      = α * A + β * D + γ * B := by
    simp only [α, β, γ]
    field_simp
    ring
  set X := A * u + D
  set Y := B + 2 * A * x
  have hQf : π * y ^ 2 / v * (X ^ 2 + A ^ 2 * v ^ 2) + π * v / 2 * Y ^ 2 =
      π * y ^ 2 / v * X ^ 2 + π * y ^ 2 * v * A ^ 2 + π * v / 2 * Y ^ 2 := by
    field_simp
  have hlow : m * (A ^ 2 + X ^ 2 + Y ^ 2) ≤
      π * y ^ 2 / v * X ^ 2 + π * y ^ 2 * v * A ^ 2 + π * v / 2 * Y ^ 2 := by
    have := mul_le_mul_of_nonneg_right hm1 (sq_nonneg X)
    have := mul_le_mul_of_nonneg_right hm2 (sq_nonneg A)
    have := mul_le_mul_of_nonneg_right hm3 (sq_nonneg Y)
    nlinarith
  have hcoord : A ^ 2 + B ^ 2 + D ^ 2 ≤ K' * (A ^ 2 + X ^ 2 + Y ^ 2) := by
    have hD : D = X - A * u := by simp only [X]; ring
    have hB : B = Y - 2 * A * x := by simp only [Y]; ring
    rw [hD, hB, hK']
    nlinarith [sq_nonneg (X + A * u), sq_nonneg (Y + 2 * A * x), sq_nonneg A, sq_nonneg X,
      sq_nonneg Y, sq_nonneg (A * u), sq_nonneg (A * x)]
  have hQ : δ₀ * (A ^ 2 + B ^ 2 + D ^ 2) ≤
      π * y ^ 2 / v * (X ^ 2 + A ^ 2 * v ^ 2) + π * v / 2 * Y ^ 2 := by
    rw [hQf]
    calc δ₀ * (A ^ 2 + B ^ 2 + D ^ 2) ≤ δ₀ * (K' * (A ^ 2 + X ^ 2 + Y ^ 2)) :=
          mul_le_mul_of_nonneg_left hcoord hδ.le
      _ = m * (A ^ 2 + X ^ 2 + Y ^ 2) := by rw [hδ₀]; field_simp
      _ ≤ _ := hlow
  have h1 := mul_le_sq_add α A (ε := δ₀ / 2) (by positivity)
  have h2 := mul_le_sq_add β D (ε := δ₀ / 2) (by positivity)
  have h3 := mul_le_sq_add γ B (ε := δ₀ / 2) (by positivity)
  have e : ∀ w : ℝ, w ^ 2 / (4 * (δ₀ / 2)) = w ^ 2 / (2 * δ₀) := fun w ↦ by ring
  rw [e] at h1 h2 h3
  have e2 : (α ^ 2 + β ^ 2 + γ ^ 2) / (2 * δ₀) =
      α ^ 2 / (2 * δ₀) + β ^ 2 / (2 * δ₀) + γ ^ 2 / (2 * δ₀) := by ring
  linarith

/-- The cast of an integer atom through `ℝ`. -/
theorem bExpC_intCast (u v x y : ℝ) (s : ℂ) (a b d : ℤ) :
    bExpC u v x y s a b ((d : ℂ) / 4) =
      bExpC u v x y s ((a : ℝ) : ℂ) ((b : ℝ) : ℂ) (((d / 4 : ℝ)) : ℂ) := by
  push_cast; rfl

/-- **Absolute convergence of the quarter-dual sum** over `(a, b, d) ∈ ℤ³`. -/
theorem summable_bExpC4 {u v x y : ℝ} (hv : 0 < v) (hy : 0 < y) (s : ℂ) :
    Summable fun p : ℤ × ℤ × ℤ ↦ cexp (bExpC u v x y s p.1 p.2.1 ((p.2.2 : ℂ) / 4)) := by
  obtain ⟨K, δ, hδ, h⟩ := re_bExpC_le (u := u) (x := x) hv hy s
  refine summable_int3_of_re_le (K := K) (δ := δ / 16) (by positivity) fun p ↦ ?_
  rw [bExpC_intCast]
  have := h p.1 p.2.1 (p.2.2 / 4)
  have hsq : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 := by positivity
  nlinarith

/-! ## The weight of `D = −4` and its finite Fourier transform in `c` -/

/-- `χ₋₄(n)`, as an integer. -/
def chiM4 (n : ℤ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- `Re e(n/4)`, as an integer. -/
def phRe (n : ℤ) : ℤ := if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0

/-- **The weight of component `μ` for `D = −4`**: on the forms `[a, 2β, c]` with
`D' = ac − β² ≡ μ (mod 4)`, the genus character `χ₋₄(a)` (`a` odd) or `χ₋₄(c)` (`a` even);
`0` elsewhere (in particular when `a` and `c` are both even). -/
def wM4 (μ a b c : ℤ) : ℤ :=
  if b % 2 = 0 ∧ (a * c - (b / 2) ^ 2) % 4 = μ then
    (if a % 2 = 1 then chiM4 a else chiM4 c) else 0

theorem chiM4_add_four_mul (n m : ℤ) : chiM4 (n + 4 * m) = chiM4 n := by
  unfold chiM4
  rw [show (n + 4 * m) % 4 = n % 4 by omega]

theorem phRe_add_four_mul (n m : ℤ) : phRe (n + 4 * m) = phRe n := by
  unfold phRe
  rw [show (n + 4 * m) % 4 = n % 4 by omega]

/-- The weight is `4`-periodic in `c`. -/
theorem wM4_add_four_mul (μ a b c m : ℤ) : wM4 μ a b (c + 4 * m) = wM4 μ a b c := by
  unfold wM4
  rw [show a * (c + 4 * m) - (b / 2) ^ 2 = a * c - (b / 2) ^ 2 + 4 * (a * m) by ring,
    show (a * c - (b / 2) ^ 2 + 4 * (a * m)) % 4 = (a * c - (b / 2) ^ 2) % 4 by omega,
    chiM4_add_four_mul]

theorem abs_chiM4_le (n : ℤ) : |chiM4 n| ≤ 1 := by
  unfold chiM4; split_ifs <;> norm_num

theorem abs_wM4_le (μ a b c : ℤ) : |wM4 μ a b c| ≤ 1 := by
  unfold wM4; split_ifs <;> simp [abs_chiM4_le]

/-- `e(n/4) = Re + i Im`, with `Im e(n/4) = χ₋₄(n)`. -/
theorem cexp_quarter (n : ℤ) : cexp (2 * π * I * n / 4) = phRe n + chiM4 n * I := by
  have key : ∀ r : ℤ, n % 4 = r → cexp (2 * π * I * n / 4) = cexp (r * (π / 2 * I)) := by
    intro r hr
    have h : (n : ℂ) = ((n / 4 : ℤ) : ℂ) * 4 + r := by
      have : n = n / 4 * 4 + r := by omega
      exact_mod_cast this
    rw [h, show 2 * π * I * (((n / 4 : ℤ) : ℂ) * 4 + r) / 4 =
        ((n / 4 : ℤ) : ℂ) * (2 * π * I) + r * (π / 2 * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · rw [key 0 h]; simp [phRe, chiM4, h]
  · rw [key 1 h]; simp [phRe, chiM4, h, Complex.exp_pi_div_two_mul_I]
  · rw [key 2 h, show ((2 : ℤ) : ℂ) * (π / 2 * I) = π * I by push_cast; ring,
      Complex.exp_pi_mul_I]
    simp [phRe, chiM4, h]
  · rw [key 3 h, show ((3 : ℤ) : ℂ) * (π / 2 * I) = π * I + π / 2 * I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    simp [phRe, chiM4, h]

theorem norm_cexp_quarter (n : ℤ) : ‖cexp (2 * π * I * n / 4)‖ = 1 := by
  rw [show 2 * π * I * n / 4 = ((2 * π * n / 4 : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- **The finite Fourier transform in `c`**:
`Ŵ_μ(a, b, d) = Σ_{c₀ mod 4} W_μ(a, b, c₀) e(c₀d/4)`. -/
noncomputable def whatC (μ a b d : ℤ) : ℂ :=
  ∑ r : Fin 4, (wM4 μ a b r : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d / 4)

theorem norm_whatC_le (μ a b d : ℤ) : ‖whatC μ a b d‖ ≤ 4 := by
  unfold whatC
  refine (norm_sum_le _ _).trans ?_
  have : ∀ r : Fin 4, ‖(wM4 μ a b r : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d / 4)‖ ≤ 1 := by
    intro r
    rw [norm_mul, show (2 * π * I * (((r : ℕ) : ℤ) : ℂ) * d / 4) =
      2 * π * I * ((((r : ℕ) : ℤ) * d : ℤ) : ℂ) / 4 by push_cast; ring, norm_cexp_quarter,
      mul_one, Complex.norm_intCast]
    exact_mod_cast abs_wM4_le μ a b r
  calc ∑ r : Fin 4, ‖(wM4 μ a b r : ℂ) * cexp (2 * π * I * ((r : ℕ) : ℤ) * d / 4)‖
      ≤ ∑ _r : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ this r
    _ = 4 := by simp

/-! ## Residue classes mod 4 and the twisted row -/

/-- The parametrisation `(r, m) ↦ 4m + r` of `ℤ`. -/
def res4 : Fin 4 × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv 4).symm

theorem res4_apply (r : Fin 4) (m : ℤ) : res4 (r, m) = ((r : ℕ) : ℤ) + 4 * m := by
  simp [res4]; ring

/-- `Σ_c g(c) = Σ_{r mod 4} Σ_m g(r + 4m)`. -/
theorem tsum_res4 {g : ℤ → ℂ} (hg : Summable g) :
    ∑' c, g c = ∑ r : Fin 4, ∑' m : ℤ, g (((r : ℕ) : ℤ) + 4 * m) := by
  rw [← res4.tsum_eq]
  rw [show (∑' c : Fin 4 × ℤ, g (res4 c)) = ∑' c : Fin 4 × ℤ, (g ∘ res4) c from rfl,
    ((Equiv.summable_iff res4).mpr hg).tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ ?_
  rw [Function.comp_apply, res4_apply]

/-- **The twisted row**: Poisson summation in `c` with the `4`-periodic weight `W_μ`. -/
theorem twRow {u v x y : ℝ} (hv : 0 < v) (hy : 0 < y) (s : ℂ) (μ a b : ℤ)
    (hc : Summable fun c : ℤ ↦ cexp (sgExp u v x y s a b c))
    (hd : Summable fun n : ℤ ↦ cexp (bExpC u v x y s a b ((n : ℂ) / 4))) :
    ∑' c : ℤ, (wM4 μ a b c : ℂ) * cexp (sgExp u v x y s a b c) =
      (((y / 4) / Real.sqrt v : ℝ) : ℂ) *
        ∑' n : ℤ, whatC μ a b n * cexp (bExpC u v x y s a b ((n : ℂ) / 4)) := by
  have hw : ∀ c : ℤ, ‖(wM4 μ a b c : ℂ)‖ ≤ 1 := fun c ↦ by
    rw [Complex.norm_intCast]; exact_mod_cast abs_wM4_le μ a b c
  have hg : Summable fun c : ℤ ↦ (wM4 μ a b c : ℂ) * cexp (sgExp u v x y s a b c) :=
    hc.norm.of_norm_bounded fun c ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw c)
  rw [tsum_res4 hg]
  set pre : ℂ := (((y / 4) / Real.sqrt v : ℝ) : ℂ)
  set f : Fin 4 → ℤ → ℂ := fun r n ↦ (wM4 μ a b ((r : ℕ) : ℤ) : ℂ) *
    cexp (bExpC u v x y s a b ((n : ℂ) / 4) + 2 * π * I * (((r : ℕ) : ℤ) : ℂ) * n / 4) with hf
  have hrow : ∀ r : Fin 4, ∑' m : ℤ, (wM4 μ a b (((r : ℕ) : ℤ) + 4 * m) : ℂ) *
      cexp (sgExp u v x y s a b (((r : ℕ) : ℤ) + 4 * m)) = pre * ∑' n : ℤ, f r n := by
    intro r
    simp_rw [wM4_add_four_mul]
    rw [tsum_mul_left, row_poisson4 hv hy, hf, tsum_mul_left]
    ring
  have hs : ∀ r ∈ (Finset.univ : Finset (Fin 4)), Summable (f r) := by
    intro r _
    refine hd.norm.of_norm_bounded fun n ↦ ?_
    simp only [hf]
    rw [norm_mul, Complex.exp_add, norm_mul, show (2 * π * I * (((r : ℕ) : ℤ) : ℂ) * n / 4) =
      2 * π * I * ((((r : ℕ) : ℤ) * n : ℤ) : ℂ) / 4 by push_cast; ring, norm_cexp_quarter,
      mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw _)
  rw [Finset.sum_congr rfl fun r _ ↦ hrow r, ← Finset.mul_sum, ← Summable.tsum_finsetSum hs]
  congr 1
  refine tsum_congr fun n ↦ ?_
  simp only [hf, whatC]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.exp_add]
  ring

/-! ## The twisted generating theta and its Borcherds form -/

/-- **The `D = −4` twisted generating theta**, component `μ ∈ {0, 1}`:
`T_μ(τ, z; s) = Σ_Q W_μ(Q) exp(s Q(z,1)/y² + πi(u/4)Δ/2 − π(v/4)(Δ + 2Q_z²)/2)`.
Its coefficient of `s^λ/λ!` is the twisted kernel of `KernelParity` (`twistW 4`, profile of
the rescaled lattice) with the polynomial `Q(z,1)^λ y^{−2λ}`. -/
noncomputable def twTheta (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) : ℂ :=
  ∑' Q : BQF, (wM4 μ Q.a Q.b Q.c : ℂ) * cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im s Q.a Q.b Q.c)

theorem im_div_four_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ / 4).im := by
  rw [Complex.div_ofNat_im]; positivity

/-- **Poisson summation in `c`, twisted**: `T_μ` as a sum over `(a, d)` of `b`-sums. -/
theorem twTheta_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    twTheta μ τ z s = (((z.im / 4) / Real.sqrt (τ / 4).im : ℝ) : ℂ) * ∑' p : ℤ × ℤ, ∑' b : ℤ,
      whatC μ p.1 b p.2 *
        cexp (bExpC (τ / 4).re (τ / 4).im z.re z.im s p.1 b ((p.2 : ℂ) / 4)) := by
  have hτ4 := im_div_four_pos hτ
  have hy := z.im_pos
  set F : ℤ × ℤ × ℤ → ℂ := fun p ↦ (wM4 μ p.1 p.2.1 p.2.2 : ℂ) *
    cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im s p.1 p.2.1 p.2.2) with hFdef
  set G : (ℤ × ℤ) × ℤ → ℂ := fun q ↦ whatC μ q.1.1 q.1.2 q.2 *
    cexp (bExpC (τ / 4).re (τ / 4).im z.re z.im s q.1.1 q.1.2 ((q.2 : ℂ) / 4)) with hGdef
  have hS := summable_sgExp hτ4 z s
  have hS' := (Equiv.summable_iff (Equiv.prodAssoc ℤ ℤ ℤ)).mpr hS
  have hB := summable_bExpC4 (u := (τ / 4).re) (x := z.re) hτ4 hy s
  have hB' := (Equiv.summable_iff (Equiv.prodAssoc ℤ ℤ ℤ)).mpr hB
  have hF : Summable F := hS.norm.of_norm_bounded fun p ↦ by
    simp only [hFdef]
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast abs_wM4_le _ _ _ _)
  have hF' : Summable (F ∘ Equiv.prodAssoc ℤ ℤ ℤ) := (Equiv.summable_iff _).mpr hF
  have hG : Summable G := (hB'.norm.mul_left 4).of_norm_bounded fun q ↦ by
    simp only [hGdef, Function.comp_apply, Equiv.prodAssoc_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_whatC_le _ _ _ _) (norm_nonneg _)
  have hG' : Summable (G ∘ swapAB) := (Equiv.summable_iff _).mpr hG
  have h1 : twTheta μ τ z s = ∑' p, F p :=
    (TauCeti.BinaryQuadraticForm.equivProd (R := ℤ)).tsum_eq F
  have h2 : ∑' p, F p = ∑' ab : ℤ × ℤ, ∑' c : ℤ, F (ab.1, ab.2, c) := by
    rw [← (Equiv.prodAssoc ℤ ℤ ℤ).tsum_eq F]
    exact hF'.tsum_prod
  have h3 : ∀ ab : ℤ × ℤ, ∑' c : ℤ, F (ab.1, ab.2, c) =
      (((z.im / 4) / Real.sqrt (τ / 4).im : ℝ) : ℂ) * ∑' d : ℤ, G (ab, d) := fun ab ↦
    twRow hτ4 hy s μ ab.1 ab.2 (hS'.prod_factor ab) (hB'.prod_factor ab)
  have h4 : ∑' ab : ℤ × ℤ, ∑' d : ℤ, G (ab, d) =
      ∑' p : ℤ × ℤ, ∑' b : ℤ, G ((p.1, b), p.2) := by
    rw [← hG.tsum_prod, ← swapAB.tsum_eq G]
    exact hG'.tsum_prod
  rw [h1, h2, tsum_congr h3, tsum_mul_left, h4]

/-! ## The `b`-sum: `A₁`-thetas at the half-integral point `(a/2, d/2)` -/

/-- **Rescaling**: `bExpC` at `τ/4` and `(a, 2β, d/4)` is `pExpC` at `τ`, `(a/2, d/2)` and `2s`,
plus the exponent of a term of `ϑ(ξ, τ/2)`. -/
theorem bExpC_quarter (u v x y : ℝ) (hv : v ≠ 0) (hy : y ≠ 0) (s a d β : ℂ) :
    bExpC (u / 4) (v / 4) x y s a (2 * β) (d / 4) =
      pExpC u v x y (2 * s) (a / 2) (d / 2) +
        (2 * π * I * β * xiC u v x y (2 * s) (a / 2) (d / 2) +
          π * I * β ^ 2 * (((u : ℂ) + v * I) / 2)) := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold bExpC pExpC xiC
  push_cast
  field_simp
  ring

theorem whatC_odd (μ a b d : ℤ) (hb : b % 2 = 1) : whatC μ a b d = 0 := by
  unfold whatC wM4
  simp [hb]

/-- `W_μ(a, 2β, c)` depends on `β` only through `β mod 2`. -/
theorem wM4_two_mul (μ a β c : ℤ) : wM4 μ a (2 * β) c = wM4 μ a (2 * (β % 2)) c := by
  unfold wM4
  have h3 : 2 * β / 2 = β := by omega
  have h4 : 2 * (β % 2) / 2 = β % 2 := by omega
  have h5 : (a * c - β ^ 2) % 4 = (a * c - (β % 2) ^ 2) % 4 := by
    have hb : β = 2 * (β / 2) + β % 2 := by omega
    have : a * c - β ^ 2 = a * c - (β % 2) ^ 2 + 4 * (-((β / 2) ^ 2 + (β / 2) * (β % 2))) := by
      conv_lhs => rw [hb]
      ring
    rw [this]
    omega
  rw [h3, h4, h5]
  simp only [show (2 * β) % 2 = 0 by omega, show (2 * (β % 2)) % 2 = 0 by omega]

theorem whatC_two_mul (μ a β d : ℤ) : whatC μ a (2 * β) d = whatC μ a (2 * (β % 2)) d := by
  unfold whatC
  simp_rw [wM4_two_mul μ a β]

theorem tsum_term_even (ξ τ : ℂ) :
    ∑' n : ℤ, jacobiTheta₂_term (2 * n) ξ (τ / 2) = thetaMu0 τ ξ := by
  simp_rw [jacobiTheta₂_term_two_mul]
  rfl

theorem tsum_term_odd (ξ τ : ℂ) :
    ∑' n : ℤ, jacobiTheta₂_term (2 * n + 1) ξ (τ / 2) = thetaMu1 τ ξ := by
  simp_rw [jacobiTheta₂_term_two_mul_add_one]
  rw [tsum_mul_left]
  rfl

theorem summable_ite_term {τ : ℂ} (hτ : 0 < τ.im) (ξ C : ℂ) (ν : ℤ) :
    Summable fun n : ℤ ↦ if n % 2 = ν then C * jacobiTheta₂_term n ξ (τ / 2) else 0 := by
  have h := ((summable_jacobiTheta₂_term_iff ξ (τ / 2)).mpr
    (by rw [Complex.div_ofNat_im]; positivity)).norm.mul_left ‖C‖
  refine h.of_norm_bounded fun n ↦ ?_
  split_ifs
  · rw [norm_mul]
  · simp only [norm_zero]; positivity

/-- **The twisted `b`-sum**: `Σ_b Ŵ_μ(a, b, d) e^{bExpC} = e^{P(a/2, d/2)} (Ŵ_μ(a, 0, d) θ_{1,0}
+ Ŵ_μ(a, 2, d) θ_{1,1})(τ, ξ(a/2, d/2))`, at `2s`. -/
theorem twBsum {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ a d : ℤ) :
    ∑' b : ℤ, whatC μ a b d * cexp (bExpC (τ / 4).re (τ / 4).im z.re z.im s a b ((d : ℂ) / 4)) =
      cexp (pExpC τ.re τ.im z.re z.im (2 * s) ((a : ℂ) / 2) ((d : ℂ) / 2)) *
        (whatC μ a 0 d * thetaMu0 τ (xiC τ.re τ.im z.re z.im (2 * s) ((a : ℂ) / 2) ((d : ℂ) / 2)) +
          whatC μ a 2 d *
            thetaMu1 τ (xiC τ.re τ.im z.re z.im (2 * s) ((a : ℂ) / 2) ((d : ℂ) / 2))) := by
  set ξ := xiC τ.re τ.im z.re z.im (2 * s) ((a : ℂ) / 2) ((d : ℂ) / 2)
  set P := pExpC τ.re τ.im z.re z.im (2 * s) ((a : ℂ) / 2) ((d : ℂ) / 2)
  have hre : (τ / 4).re = τ.re / 4 := Complex.div_ofNat_re τ 4
  have him : (τ / 4).im = τ.im / 4 := Complex.div_ofNat_im τ 4
  have hterm : ∀ β : ℤ, cexp (bExpC (τ / 4).re (τ / 4).im z.re z.im s a ((2 * β : ℤ) : ℂ)
      ((d : ℂ) / 4)) = cexp P * jacobiTheta₂_term β ξ (τ / 2) := by
    intro β
    rw [hre, him, show (((2 * β : ℤ)) : ℂ) = 2 * (β : ℂ) by push_cast; ring,
      bExpC_quarter _ _ _ _ hτ.ne' z.im_pos.ne', re_add_im_I, jacobiTheta₂_term,
      ← Complex.exp_add]
  have hf : ∀ b : ℤ, whatC μ a b d * cexp (bExpC (τ / 4).re (τ / 4).im z.re z.im s a b
      ((d : ℂ) / 4)) = if b % 2 = 0 then whatC μ a b d * cexp (bExpC (τ / 4).re (τ / 4).im
        z.re z.im s a b ((d : ℂ) / 4)) else 0 := by
    intro b
    split_ifs with h
    · rfl
    · rw [whatC_odd μ a b d (by omega), zero_mul]
  have hsplit : ∀ n : ℤ, whatC μ a (2 * n) d * cexp (bExpC (τ / 4).re (τ / 4).im z.re z.im s a
      ((2 * n : ℤ) : ℂ) ((d : ℂ) / 4)) =
      (if n % 2 = 0 then whatC μ a 0 d * cexp P * jacobiTheta₂_term n ξ (τ / 2) else 0) +
      (if n % 2 = 1 then whatC μ a 2 d * cexp P * jacobiTheta₂_term n ξ (τ / 2) else 0) := by
    intro n
    rw [whatC_two_mul, hterm n]
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> simp [h] <;> ring
  rw [tsum_congr hf, tsum_ite_even, tsum_congr hsplit,
    (summable_ite_term hτ ξ (whatC μ a 0 d * cexp P) 0).tsum_add
      (summable_ite_term hτ ξ (whatC μ a 2 d * cexp P) 1),
    tsum_ite_even, tsum_ite_odd, tsum_mul_left, tsum_mul_left, tsum_term_even, tsum_term_odd]
  ring

/-- The `(a, d)`-term of the twisted Borcherds form. -/
noncomputable def twTerm (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) (p : ℤ × ℤ) : ℂ :=
  cexp (pExpC τ.re τ.im z.re z.im (2 * s) ((p.1 : ℂ) / 2) ((p.2 : ℂ) / 2)) *
    (whatC μ p.1 0 p.2 *
        thetaMu0 τ (xiC τ.re τ.im z.re z.im (2 * s) ((p.1 : ℂ) / 2) ((p.2 : ℂ) / 2)) +
      whatC μ p.1 2 p.2 *
        thetaMu1 τ (xiC τ.re τ.im z.re z.im (2 * s) ((p.1 : ℂ) / 2) ((p.2 : ℂ) / 2)))

theorem sqrt_div_four (v : ℝ) : Real.sqrt (v / 4) = Real.sqrt v / 2 := by
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Borcherds' form of the twisted theta**: `T_μ(τ, z; s) = (y/(2√v)) Σ_{(a, d) ∈ ℤ²}
e^{P(a/2, d/2; τ, 2s)} (Ŵ_μ(a, 0, d) θ_{1,0} + Ŵ_μ(a, 2, d) θ_{1,1})(τ, ξ(a/2, d/2; τ, 2s))`. -/
theorem twTheta_eq {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    twTheta μ τ z s = (((z.im / 2) / Real.sqrt τ.im : ℝ) : ℂ) * ∑' p : ℤ × ℤ, twTerm μ τ z s p := by
  have hpre : (((z.im / 4) / Real.sqrt (τ / 4).im : ℝ) : ℂ) =
      (((z.im / 2) / Real.sqrt τ.im : ℝ) : ℂ) := by
    rw [Complex.div_ofNat_im, sqrt_div_four]
    congr 1
    field_simp
    ring
  rw [twTheta_eq_tsum hτ z s μ, hpre]
  congr 1
  exact tsum_congr fun p ↦ twBsum hτ z s μ p.1 p.2

/-- The terms of the twisted Borcherds form are summable over `(a, d)`. -/
theorem summable_twTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) :
    Summable (twTerm μ τ z s) := by
  have hτ4 := im_div_four_pos hτ
  have hB := summable_bExpC4 (u := (τ / 4).re) (x := z.re) hτ4 z.im_pos s
  have hB' := (Equiv.summable_iff (Equiv.prodAssoc ℤ ℤ ℤ)).mpr hB
  set G : (ℤ × ℤ) × ℤ → ℂ := fun q ↦ whatC μ q.1.1 q.1.2 q.2 *
    cexp (bExpC (τ / 4).re (τ / 4).im z.re z.im s q.1.1 q.1.2 ((q.2 : ℂ) / 4)) with hGdef
  have hG : Summable G := (hB'.norm.mul_left 4).of_norm_bounded fun q ↦ by
    simp only [hGdef, Function.comp_apply, Equiv.prodAssoc_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_whatC_le _ _ _ _) (norm_nonneg _)
  refine ((Equiv.summable_iff swapAB).mpr hG).prod.congr fun p ↦ ?_
  exact twBsum hτ z s μ p.1 p.2

/-! ## The `S`-law with complex atoms -/

/-- The exponent identity of the `S`-law, complex atoms `A, D`. -/
theorem pExpC_S_alg (u v x y : ℝ) (hv : v ≠ 0) (hy : y ≠ 0) (hN : u ^ 2 + v ^ 2 ≠ 0)
    (s A D : ℂ) :
    pExpC (-u / (u ^ 2 + v ^ 2)) (v / (u ^ 2 + v ^ 2)) x y (s / (u + v * I)) (-D) A +
      2 * π * I * (x * (A * (u + v * I) + D) + s / (2 * π * y)) ^ 2 / (u + v * I) =
    pExpC u v x y s A D := by
  have hτ : (u : ℂ) + v * I ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    exact hN (by rw [h1, h2]; ring)
  have hN' : ((u : ℂ) ^ 2 + v ^ 2) ≠ 0 := by exact_mod_cast hN
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfac : ((u : ℂ) ^ 2 + v ^ 2) = (u + v * I) * (u - v * I) := by
    ring_nf; rw [I_sq]; ring
  unfold pExpC
  push_cast
  rw [hfac]
  have hτ2 : (u : ℂ) - v * I ≠ 0 := by
    intro h; apply hN'; rw [hfac, h, mul_zero]
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four]
  ring_nf

theorem pExpC_S {τ : ℂ} (hτ : 0 < τ.im) (x y : ℝ) (hy : y ≠ 0) (s A D : ℂ) :
    pExpC (-1 / τ).re (-1 / τ).im x y (s / τ) (-D) A =
      pExpC τ.re τ.im x y s A D - 2 * π * I * (xiC τ.re τ.im x y s A D ^ 2 / τ) := by
  have hN : τ.re ^ 2 + τ.im ^ 2 ≠ 0 := by positivity
  have h := pExpC_S_alg τ.re τ.im x y hτ.ne' hy hN s A D
  rw [re_add_im_I] at h
  rw [neg_one_div_re, neg_one_div_im]
  unfold xiC
  rw [re_add_im_I]
  linear_combination h

theorem xiC_S {τ : ℂ} (hτ : τ ≠ 0) (x y : ℝ) (s A D : ℂ) :
    xiC (-1 / τ).re (-1 / τ).im x y (s / τ) (-D) A = xiC τ.re τ.im x y s A D / τ := by
  unfold xiC
  rw [re_add_im_I, re_add_im_I]
  field_simp
  ring

/-! ## The finite identity: `Ŵ` under `(a, d) ↦ (−d, a)` -/

/-- `Re Ŵ_μ(a, b, d)`, an integer. -/
def whRe (μ a b d : ℤ) : ℤ := ∑ r : Fin 4, wM4 μ a b r * phRe (((r : ℕ) : ℤ) * d)

/-- `Im Ŵ_μ(a, b, d)`, an integer. -/
def whIm (μ a b d : ℤ) : ℤ := ∑ r : Fin 4, wM4 μ a b r * chiM4 (((r : ℕ) : ℤ) * d)

theorem whatC_eq (μ a b d : ℤ) : whatC μ a b d = whRe μ a b d + whIm μ a b d * I := by
  unfold whatC whRe whIm
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h := cexp_quarter (((r : ℕ) : ℤ) * d)
  push_cast at h
  have e : (2 * π * I * ((r : ℕ) : ℂ) * d / 4) = 2 * π * I * (((r : ℕ) : ℂ) * d) / 4 := by
    ring
  rw [e, h]
  ring

theorem wM4_emod (μ a b c : ℤ) : wM4 μ a b c = wM4 μ (a % 4) b c := by
  have hac : a * c = (a % 4) * c + 4 * ((a / 4) * c) := by
    have ha : a = a % 4 + 4 * (a / 4) := by omega
    nth_rewrite 1 [ha]
    ring
  unfold wM4 chiM4
  rw [show (a % 4) % 2 = a % 2 by omega, show (a % 4) % 4 = a % 4 by omega,
    show ((a % 4) * c - (b / 2) ^ 2) % 4 = (a * c - (b / 2) ^ 2) % 4 by omega]

theorem phRe_mul_emod (r d : ℤ) : phRe (r * d) = phRe (r * (d % 4)) := by
  have h : r * d = r * (d % 4) + 4 * (r * (d / 4)) := by
    have hd : d = d % 4 + 4 * (d / 4) := by omega
    nth_rewrite 1 [hd]
    ring
  rw [h, phRe_add_four_mul]

theorem chiM4_mul_emod (r d : ℤ) : chiM4 (r * d) = chiM4 (r * (d % 4)) := by
  have h : r * d = r * (d % 4) + 4 * (r * (d / 4)) := by
    have hd : d = d % 4 + 4 * (d / 4) := by omega
    nth_rewrite 1 [hd]
    ring
  rw [h, chiM4_add_four_mul]

theorem whRe_emod (μ a b d : ℤ) : whRe μ a b d = whRe μ (a % 4) b (d % 4) := by
  unfold whRe
  simp_rw [← wM4_emod, ← phRe_mul_emod]

theorem whIm_emod (μ a b d : ℤ) : whIm μ a b d = whIm μ (a % 4) b (d % 4) := by
  unfold whIm
  simp_rw [← wM4_emod, ← chiM4_mul_emod]

/-- **The finite identity behind the twisted `S`-law** (the Gauss sum `Σ χ₋₄(c) e(cd/4) = 2i
χ₋₄(d)` and its companions, as a table over `a, d mod 4`), real and imaginary parts:
`Ŵ_μ(−d, 0, a) ± Ŵ_μ(−d, 2, a) = i (Ŵ_0(a, b, d) + (1 − 2μ) Ŵ_1(a, b, d))` for `b = 0, 2`. -/
theorem finite_identity (μ a d : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    whRe μ (-d) 0 a + whRe μ (-d) 2 a = -(whIm 0 a 0 d + (1 - 2 * μ) * whIm 1 a 0 d) ∧
    whIm μ (-d) 0 a + whIm μ (-d) 2 a = whRe 0 a 0 d + (1 - 2 * μ) * whRe 1 a 0 d ∧
    whRe μ (-d) 0 a - whRe μ (-d) 2 a = -(whIm 0 a 2 d + (1 - 2 * μ) * whIm 1 a 2 d) ∧
    whIm μ (-d) 0 a - whIm μ (-d) 2 a = whRe 0 a 2 d + (1 - 2 * μ) * whRe 1 a 2 d := by
  rw [whRe_emod μ (-d) 0 a,
    whRe_emod μ (-d) 2 a,
    whRe_emod 0 a 0 d,
    whRe_emod 1 a 0 d,
    whRe_emod 0 a 2 d,
    whRe_emod 1 a 2 d,
    whIm_emod μ (-d) 0 a,
    whIm_emod μ (-d) 2 a,
    whIm_emod 0 a 0 d,
    whIm_emod 1 a 0 d,
    whIm_emod 0 a 2 d,
    whIm_emod 1 a 2 d]
  rw [show (-d) % 4 = (4 - d % 4) % 4 by omega]
  obtain ⟨A, hA, hA0, hA4⟩ : ∃ A, a % 4 = A ∧ 0 ≤ A ∧ A < 4 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨D, hD, hD0, hD4⟩ : ∃ D, d % 4 = D ∧ 0 ≤ D ∧ D < 4 := ⟨_, rfl, by omega, by omega⟩
  rw [hA, hD]
  rcases hμ with rfl | rfl <;> interval_cases A <;> interval_cases D <;> decide

theorem finite_identity_C (μ a d : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    whatC μ (-d) 0 a + whatC μ (-d) 2 a =
      I * (whatC 0 a 0 d + (1 - 2 * (μ : ℂ)) * whatC 1 a 0 d) ∧
    whatC μ (-d) 0 a - whatC μ (-d) 2 a =
      I * (whatC 0 a 2 d + (1 - 2 * (μ : ℂ)) * whatC 1 a 2 d) := by
  obtain ⟨h1, h2, h3, h4⟩ := finite_identity μ a d hμ
  have c1 : ((whRe μ (-d) 0 a + whRe μ (-d) 2 a : ℤ) : ℂ) =
      ((-(whIm 0 a 0 d + (1 - 2 * μ) * whIm 1 a 0 d) : ℤ) : ℂ) := by rw [h1]
  have c2 : ((whIm μ (-d) 0 a + whIm μ (-d) 2 a : ℤ) : ℂ) =
      ((whRe 0 a 0 d + (1 - 2 * μ) * whRe 1 a 0 d : ℤ) : ℂ) := by rw [h2]
  have c3 : ((whRe μ (-d) 0 a - whRe μ (-d) 2 a : ℤ) : ℂ) =
      ((-(whIm 0 a 2 d + (1 - 2 * μ) * whIm 1 a 2 d) : ℤ) : ℂ) := by rw [h3]
  have c4 : ((whIm μ (-d) 0 a - whIm μ (-d) 2 a : ℤ) : ℂ) =
      ((whRe 0 a 2 d + (1 - 2 * μ) * whRe 1 a 2 d : ℤ) : ℂ) := by rw [h4]
  push_cast at c1 c2 c3 c4
  simp only [whatC_eq]
  constructor
  · linear_combination c1 + I * c2 +
      (-(whIm 0 a 0 d : ℂ) - (1 - 2 * (μ : ℂ)) * whIm 1 a 0 d) * I_sq
  · linear_combination c3 + I * c4 +
      (-(whIm 0 a 2 d : ℂ) - (1 - 2 * (μ : ℂ)) * whIm 1 a 2 d) * I_sq

/-! ## The `S`- and `T`-laws of the twisted theta -/

/-- The `(a, d)`-term under `S`, at the rotated index `(−d, a)`. -/
theorem twTerm_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1)
    (p : ℤ × ℤ) :
    twTerm μ (-1 / τ) z (s / τ) (-p.2, p.1) =
      I * (-I * (τ / 2)) ^ (1 / 2 : ℂ) *
        (twTerm 0 τ z s p + (1 - 2 * (μ : ℂ)) * twTerm 1 τ z s p) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hy := z.im_pos.ne'
  obtain ⟨a, d⟩ := p
  obtain ⟨h1, h2⟩ := finite_identity_C μ a d hμ
  unfold twTerm
  dsimp only
  have e1 : 2 * (s / τ) = (2 * s) / τ := by ring
  have e2 : (((-d : ℤ) : ℂ) / 2) = -((d : ℂ) / 2) := by push_cast; ring
  rw [e1, e2, xiC_S hτ0, pExpC_S hτ z.re z.im hy, thetaMu0_S hτ, thetaMu1_S hτ, sub_eq_add_neg,
    Complex.exp_add]
  set ξ := xiC τ.re τ.im z.re z.im (2 * s) ((a : ℂ) / 2) ((d : ℂ) / 2)
  set P := pExpC τ.re τ.im z.re z.im (2 * s) ((a : ℂ) / 2) ((d : ℂ) / 2)
  set c := (-I * (τ / 2)) ^ (1 / 2 : ℂ)
  set θ0 := thetaMu0 τ ξ
  set θ1 := thetaMu1 τ ξ
  have he : cexp (-(2 * π * I * (ξ ^ 2 / τ))) * cexp (2 * π * I * (ξ ^ 2 / τ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (cexp P * c * ((whatC μ (-d) 0 a + whatC μ (-d) 2 a) * θ0 +
      (whatC μ (-d) 0 a - whatC μ (-d) 2 a) * θ1)) * he +
    (cexp P * c * θ0) * h1 + (cexp P * c * θ1) * h2

/-- **The `S`-law of the `D = −4` twisted theta** (Borcherds, Thm 5.2, twisted as in
Bruinier–Ono §4): `T_μ(−1/τ, z; s/τ) = |τ| i (−iτ/2)^{1/2} (T_0 + (1 − 2μ) T_1)(τ, z; s)`,
for `μ ∈ {0, 1}`: the matrix `[[1, 1], [1, −1]]` of `ρ_{A₁}(S)` up to the constant. -/
theorem twTheta_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    twTheta μ (-1 / τ) z (s / τ) =
      ‖τ‖ * (I * (-I * (τ / 2)) ^ (1 / 2 : ℂ)) *
        (twTheta 0 τ z s + (1 - 2 * (μ : ℂ)) * twTheta 1 τ z s) := by
  have hτ' : 0 < (-1 / τ).im := by rw [neg_one_div_im]; positivity
  rw [twTheta_eq hτ' z, twTheta_eq hτ z, twTheta_eq hτ z, ← rotZ2.tsum_eq]
  simp only [rotZ2, Equiv.coe_fn_mk]
  simp_rw [twTerm_S hτ z s μ hμ]
  rw [tsum_mul_left, (summable_twTerm hτ z s 0).tsum_add
      ((summable_twTerm hτ z s 1).mul_left _), tsum_mul_left, prefactor_S hτ]
  push_cast
  ring

/-- The `S`-law with the square root: the constant is `√τ (1 + i)/2`. -/
theorem twTheta_S_sqrt {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) :
    twTheta μ (-1 / τ) z (s / τ) =
      ‖τ‖ * (Complex.sqrt τ * ((1 + I) / 2)) *
        (twTheta 0 τ z s + (1 - 2 * (μ : ℂ)) * twTheta 1 τ z s) := by
  rw [twTheta_S hτ z s μ hμ, ← cpow_half_mul_one_add_I hτ]
  set c := (-I * (τ / 2)) ^ (1 / 2 : ℂ)
  set X := twTheta 0 τ z s + (1 - 2 * (μ : ℂ)) * twTheta 1 τ z s
  linear_combination (-(‖τ‖ : ℂ) * c * X / 2) * I_sq

theorem sgExp_add_real (u t v x y : ℝ) (s : ℂ) (a b c : ℤ) :
    sgExp (u + t) v x y s a b c =
      sgExp u v x y s a b c + t * (π * I * ((b : ℂ) ^ 2 - 4 * a * c) / 2) := by
  unfold sgExp; push_cast; ring

/-- **The `T`-law of the twisted theta**: `T_μ(τ + 1) = e(−μ/4) T_μ(τ)`, since
`(b² − 4ac)/8 = −D'/2` with `D' ≡ μ (mod 4)` on the support. -/
theorem twTheta_T (τ : ℂ) (z : ℍ) (s : ℂ) (μ : ℤ) :
    twTheta μ (τ + 1) z s = cexp (-(π * I * μ / 2)) * twTheta μ τ z s := by
  unfold twTheta
  rw [← tsum_mul_left]
  refine tsum_congr fun Q ↦ ?_
  have hre : ((τ + 1) / 4).re = (τ / 4).re + 1 / 4 := by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]
    ring
  have him : ((τ + 1) / 4).im = (τ / 4).im := by simp
  rw [hre, him, sgExp_add_real, Complex.exp_add]
  by_cases h : Q.b % 2 = 0 ∧ (Q.a * Q.c - (Q.b / 2) ^ 2) % 4 = μ
  · obtain ⟨m, hm⟩ : ∃ m, Q.a * Q.c - (Q.b / 2) ^ 2 = μ + 4 * m :=
      ⟨(Q.a * Q.c - (Q.b / 2) ^ 2) / 4, by omega⟩
    obtain ⟨β, hβ⟩ : ∃ β, Q.b = 2 * β := ⟨Q.b / 2, by omega⟩
    have hβ2 : Q.b / 2 = β := by omega
    have hac' : Q.a * Q.c = β ^ 2 + μ + 4 * m := by rw [hβ2] at hm; linarith
    have hac : (Q.a : ℂ) * Q.c = (β : ℂ) ^ 2 + μ + 4 * m := by exact_mod_cast hac'
    have hX : (((1 / 4 : ℝ)) : ℂ) * (π * I * ((Q.b : ℂ) ^ 2 - 4 * Q.a * Q.c) / 2) =
        -(π * I * μ / 2) + ((-m : ℤ) : ℂ) * (2 * π * I) := by
      rw [hβ]
      push_cast
      linear_combination (-(π * I) / 2) * hac
    rw [hX, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    ring
  · have h0 : wM4 μ Q.a Q.b Q.c = 0 := by unfold wM4; simp only [h, ↓reduceIte]
    rw [h0]
    push_cast
    ring

theorem twTheta_zero_T (τ : ℂ) (z : ℍ) (s : ℂ) : twTheta 0 (τ + 1) z s = twTheta 0 τ z s := by
  rw [twTheta_T]
  simp

theorem twTheta_one_T (τ : ℂ) (z : ℍ) (s : ℂ) :
    twTheta 1 (τ + 1) z s = -I * twTheta 1 τ z s := by
  rw [twTheta_T, show -(π * I * ((1 : ℤ) : ℂ) / 2) = -π / 2 * I by push_cast; ring,
    Complex.exp_neg_pi_div_two_mul_I]

/-! ## Parity: the twisted theta is odd in `s` -/

theorem chiM4_neg (n : ℤ) : chiM4 (-n) = -chiM4 n := by
  unfold chiM4; split_ifs <;> omega

/-- `χ₋₄` on forms is odd: `W(−Q) = −W(Q)`. -/
theorem wM4_neg (μ a b c : ℤ) : wM4 μ (-a) (-b) (-c) = -wM4 μ a b c := by
  unfold wM4
  by_cases hb : b % 2 = 0
  · obtain ⟨β, rfl⟩ : ∃ β, b = 2 * β := ⟨b / 2, by omega⟩
    have h1 : (-(2 * β)) % 2 = 0 := by omega
    have hD : (-a) * (-c) - ((-(2 * β)) / 2) ^ 2 = a * c - ((2 * β) / 2) ^ 2 := by
      rw [show (-(2 * β)) / 2 = -β by omega, show (2 * β) / 2 = β by omega]; ring
    rw [hD]
    simp only [hb, h1, true_and]
    by_cases hm : (a * c - (2 * β / 2) ^ 2) % 4 = μ
    · simp only [hm, ↓reduceIte]
      by_cases ha : a % 2 = 1
      · have ha' : (-a) % 2 = 1 := by omega
        simp only [ha, ha', ↓reduceIte, chiM4_neg]
      · have ha' : ¬ (-a) % 2 = 1 := by omega
        simp only [ha, ha', ↓reduceIte, chiM4_neg]
    · simp only [hm, ↓reduceIte, neg_zero]
  · have h1 : ¬ (-b) % 2 = 0 := by omega
    simp only [hb, h1, false_and, ↓reduceIte, neg_zero]

/-- **The twisted theta is odd in `s`** (`Q ↦ −Q`, `χ₋₄(−1) = −1`), so only odd `λ` survive:
for the twist the parity of `sgTheta_neg_s` is reversed, as the lift to even `k` needs. -/
theorem twTheta_neg_s (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) :
    twTheta μ τ z (-s) = -twTheta μ τ z s := by
  unfold twTheta
  rw [← (Equiv.neg BQF).tsum_eq, ← tsum_neg]
  refine tsum_congr fun Q ↦ ?_
  simp only [Equiv.neg_apply, neg_a, neg_b, neg_c]
  rw [wM4_neg, sgExp_neg]
  push_cast
  ring

/-! ## CS-2: entireness in `s` and the Taylor coefficients -/

theorem differentiable_sgExp (u v x y : ℝ) (a b c : ℤ) :
    Differentiable ℂ fun s ↦ sgExp u v x y s a b c := by
  unfold sgExp; fun_prop

/-- **`s ↦ T_μ(τ, z; s)` is entire**: on each disc `‖s‖ < S` the terms are bounded by the
summable Gaussian majorant of `norm_sgTerm_le` (at `τ/4`), so
`Complex.differentiableOn_tsum_of_summable_norm` applies. -/
theorem differentiable_twTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) :
    Differentiable ℂ (twTheta μ τ z) := by
  intro s₀
  have hτ4 := im_div_four_pos hτ
  set S := ‖s₀‖ + 1
  have hδ : 0 < π * (τ / 4).im / (4 * majK z) := by have := majK_pos z; positivity
  have hD : DifferentiableOn ℂ (twTheta μ τ z) (Metric.ball 0 S) := by
    show DifferentiableOn ℂ (fun s ↦ ∑' Q : BQF, (wM4 μ Q.a Q.b Q.c : ℂ) *
      cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im s Q.a Q.b Q.c)) _
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_gauss3 hδ).mul_left (Real.exp (S ^ 2 / (π * (τ / 4).im * z.im ^ 2))))
      (fun Q ↦ ((differentiable_const _).mul
        (differentiable_sgExp _ _ _ _ _ _ _).cexp).differentiableOn) Metric.isOpen_ball ?_
    intro Q w hw
    rw [norm_mul]
    have hW : ‖(wM4 μ Q.a Q.b Q.c : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_wM4_le μ Q.a Q.b Q.c
    have hb := norm_sgTerm_le (w := (τ / 4, z, w)) hτ4 z.im_pos
      ⟨le_rfl, le_rfl, le_rfl, (mem_ball_zero_iff.mp hw).le⟩ Q
    exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
  exact hD.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [S]))

/-- The `λ`-th `s`-derivative at `s = 0` of `T_μ(τ, z; s)`: `λ!` times the twisted kernel
(the coefficient of `s^λ`). -/
noncomputable def twKer (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : ℂ :=
  iteratedDeriv lam (twTheta μ τ z) 0

/-- **The `S`-law of the twisted kernel**, from `twTheta_S` by `s ↦ s/τ`:
`K_μ(−1/τ) = τ^λ |τ| i (−iτ/2)^{1/2} (K_0 + (1 − 2μ) K_1)(τ)`. -/
theorem twKer_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    twKer lam μ (-1 / τ) z = τ ^ lam * (‖τ‖ * (I * (-I * (τ / 2)) ^ (1 / 2 : ℂ))) *
      (twKer lam 0 τ z + (1 - 2 * (μ : ℂ)) * twKer lam 1 τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hτ' : 0 < (-1 / τ).im := by rw [neg_one_div_im]; positivity
  set C := (‖τ‖ : ℂ) * (I * (-I * (τ / 2)) ^ (1 / 2 : ℂ))
  set σ := 1 - 2 * (μ : ℂ)
  have hfun : (fun s ↦ twTheta μ (-1 / τ) z (τ⁻¹ * s)) =
      fun s ↦ C * (twTheta 0 τ z s + σ * twTheta 1 τ z s) := by
    funext s
    rw [show τ⁻¹ * s = s / τ by field_simp, twTheta_S hτ z s μ hμ]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((differentiable_twTheta hτ' z μ).contDiff (n := lam)) τ⁻¹) 0
  have hc0 := (differentiable_twTheta hτ z 0).contDiff (n := lam)
  have hc1 := (differentiable_twTheta hτ z 1).contDiff (n := lam)
  rw [hfun, mul_zero, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add hc0.contDiffAt (contDiffAt_const.mul hc1.contDiffAt),
    iteratedDeriv_const_mul_field] at h1
  have hp : τ ^ lam * τ⁻¹ ^ lam = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ0, one_pow]
  unfold twKer
  linear_combination (-τ ^ lam) * h1 - iteratedDeriv lam (twTheta μ (-1 / τ) z) 0 * hp

/-- **The `T`-law of the twisted kernel**: `K_μ(τ + 1) = e(−μ/4) K_μ(τ)`. -/
theorem twKer_T (τ : ℂ) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    twKer lam μ (τ + 1) z = cexp (-(π * I * μ / 2)) * twKer lam μ τ z := by
  unfold twKer
  have h : twTheta μ (τ + 1) z = fun s ↦ cexp (-(π * I * μ / 2)) * twTheta μ τ z s :=
    funext fun s ↦ twTheta_T τ z s μ
  rw [h, iteratedDeriv_const_mul_field]

/-- **Only odd `λ`**: the even Taylor coefficients of the twisted theta vanish. -/
theorem twKer_even_eq_zero {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) {lam : ℕ} (hl : Even lam) :
    twKer lam μ τ z = 0 := by
  have hc := (differentiable_twTheta hτ z μ).contDiff (n := lam)
  have h1 := congrFun (iteratedDeriv_comp_const_mul hc (-1)) 0
  have hfun : (fun s ↦ twTheta μ τ z (-1 * s)) = fun s ↦ (-1 : ℂ) * twTheta μ τ z s := by
    funext s; rw [neg_one_mul, twTheta_neg_s, neg_one_mul]
  rw [hfun, iteratedDeriv_const_mul_field, mul_zero, hl.neg_one_pow, one_mul] at h1
  unfold twKer
  linear_combination (-1 / 2 : ℂ) * h1

/-- The weight-`(λ + ½)` normalisation `√v K_μ(τ, z)`. -/
noncomputable def twKerV (lam : ℕ) (μ : ℤ) (τ : ℂ) (z : ℍ) : ℂ :=
  (Real.sqrt τ.im : ℂ) * twKer lam μ τ z

/-- **The kernel `√v K_μ` has weight `λ + ½` and type `ρ*`**: the factor `|τ|` of the Siegel theta
is absorbed by `√v`, leaving `τ^λ · √τ (1 + i)/2` and the matrix `[[1, 1], [1, −1]]`. -/
theorem twKerV_S {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    twKerV lam μ (-1 / τ) z = τ ^ lam * (Complex.sqrt τ * ((1 + I) / 2)) *
      (twKerV lam 0 τ z + (1 - 2 * (μ : ℂ)) * twKerV lam 1 τ z) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hn : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hτ0)
  have hpre := prefactor_S hτ 1
  have hsq : Real.sqrt (-1 / τ).im = Real.sqrt τ.im / ‖τ‖ := by
    have h1 : 0 < Real.sqrt (-1 / τ).im := Real.sqrt_pos.mpr (by rw [neg_one_div_im]; positivity)
    have h2 : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr hτ
    have h3 : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
    set A := Real.sqrt (-1 / τ).im
    set B := Real.sqrt τ.im
    set n := ‖τ‖
    rw [eq_div_iff h3.ne']
    rw [div_eq_iff h1.ne', one_div, mul_assoc, inv_mul_eq_div, eq_comm,
      mul_div_assoc', div_eq_one_iff_eq h2.ne'] at hpre
    linarith
  unfold twKerV
  rw [twKer_S hτ z lam μ hμ, hsq, ← cpow_half_mul_one_add_I hτ]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-! ## The Taylor coefficients as series -/

/-- `Q(z, 1)/y²`, the coefficient of `s` in `sgExp`. -/
noncomputable def qz (x y : ℝ) (a b c : ℤ) : ℂ :=
  ((a : ℂ) * ((x : ℂ) + y * I) ^ 2 + b * ((x : ℂ) + y * I) + c) / (y : ℂ) ^ 2

theorem sgExp_add_s (u v x y : ℝ) (s t : ℂ) (a b c : ℤ) :
    sgExp u v x y (s + t) a b c = sgExp u v x y s a b c + t * qz x y a b c := by
  unfold sgExp qz; ring

theorem hasDerivAt_sgExp (u v x y : ℝ) (a b c : ℤ) (s : ℂ) :
    HasDerivAt (fun s ↦ sgExp u v x y s a b c) (qz x y a b c) s := by
  have h : (fun s ↦ sgExp u v x y s a b c) =
      fun s ↦ s * qz x y a b c + sgExp u v x y 0 a b c := by
    funext s
    have := sgExp_add_s u v x y 0 s a b c
    rw [zero_add] at this
    rw [this]; ring
  rw [h]
  simpa using ((hasDerivAt_id s).mul_const (qz x y a b c)).add_const (sgExp u v x y 0 a b c)

/-- **The majorant of the `s`-derivatives**: for `(τ, z, w)` in `unifSet v₀ y₀ M S`,
`‖q^n e^{sgExp(w)}‖ ≤ n! B_{S+1}(Q)` (shift `w` by `q̄/|q|`, then `|q|^n ≤ n! e^{|q|}`). -/
theorem norm_qz_pow_mul_le {v₀ y₀ M S : ℝ} (hv₀ : 0 < v₀) (hy₀ : 0 < y₀) {τ : ℂ} {z : ℍ}
    {w : ℂ} (hw : (τ, z, w) ∈ unifSet v₀ y₀ M S) (n : ℕ) (Q : BQF) :
    ‖qz z.re z.im Q.a Q.b Q.c ^ n * cexp (sgExp τ.re τ.im z.re z.im w Q.a Q.b Q.c)‖ ≤
      n.factorial * (Real.exp ((S + 1) ^ 2 / (π * v₀ * y₀ ^ 2)) *
        Real.exp (-(π * v₀ / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
  set q := qz z.re z.im Q.a Q.b Q.c
  obtain ⟨hv, hy, hM, hS⟩ := hw
  set t : ℂ := if q = 0 then 0 else (starRingEnd ℂ q) / (‖q‖ : ℂ) with ht_def
  have ht : ‖t‖ ≤ 1 := by
    by_cases hq : q = 0
    · simp [t, hq]
    · simp only [t, hq, ↓reduceIte]
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hq)]
  have htq : t * q = (‖q‖ : ℂ) := by
    by_cases hq : q = 0
    · simp [t, hq]
    · simp only [t, hq, ↓reduceIte]
      have hq' : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hq
      rw [div_mul_eq_mul_div, Complex.conj_mul']
      field_simp
  have hS' : ‖(τ, z, w + t).2.2‖ ≤ S + 1 := (norm_add_le _ _).trans (by linarith)
  have hb := norm_sgTerm_le (w := (τ, z, w + t)) hv₀ hy₀ ⟨hv, hy, hM, hS'⟩ Q
  simp only at hb
  rw [sgExp_add_s, htq] at hb
  have hpow : ‖q‖ ^ n ≤ n.factorial * Real.exp ‖q‖ := by
    have := Real.pow_div_factorial_le_exp (x := ‖q‖) (hx := norm_nonneg q) (n := n)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hE : ‖cexp (sgExp τ.re τ.im z.re z.im w Q.a Q.b Q.c)‖ * Real.exp ‖q‖ =
      ‖cexp (sgExp τ.re τ.im z.re z.im w Q.a Q.b Q.c + (‖q‖ : ℂ))‖ := by
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, Complex.add_re, Complex.ofReal_re]
  rw [norm_mul, norm_pow]
  calc ‖q‖ ^ n * ‖cexp (sgExp τ.re τ.im z.re z.im w Q.a Q.b Q.c)‖
      ≤ (n.factorial * Real.exp ‖q‖) * ‖cexp (sgExp τ.re τ.im z.re z.im w Q.a Q.b Q.c)‖ := by
        gcongr
    _ = n.factorial * ‖cexp (sgExp τ.re τ.im z.re z.im w Q.a Q.b Q.c + (‖q‖ : ℂ))‖ := by
        rw [← hE]; ring
    _ ≤ _ := by gcongr

/-- **The `s`-derivatives of the twisted theta, termwise**:
`∂_s^n T_μ(τ, z; s) = Σ_Q W_μ(Q) q_Q^n e^{sgExp(s)}` (`Complex.hasSum_deriv_of_summable_norm`,
by induction, with the majorant `norm_qz_pow_mul_le`). -/
theorem iteratedDeriv_twTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (μ : ℤ) (n : ℕ) :
    iteratedDeriv n (twTheta μ τ z) = fun s ↦ ∑' Q : BQF, (wM4 μ Q.a Q.b Q.c : ℂ) *
      (qz z.re z.im Q.a Q.b Q.c ^ n *
        cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im s Q.a Q.b Q.c)) := by
  induction n with
  | zero =>
    funext s
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    have hτ4 := im_div_four_pos hτ
    set S := ‖s‖ + 1
    have hδ : 0 < π * (τ / 4).im / (4 * majK z) := by have := majK_pos z; positivity
    have hsum := Complex.hasSum_deriv_of_summable_norm (U := Metric.ball 0 S) (z := s)
      (F := fun (Q : BQF) (w : ℂ) ↦ (wM4 μ Q.a Q.b Q.c : ℂ) *
        (qz z.re z.im Q.a Q.b Q.c ^ n *
          cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im w Q.a Q.b Q.c)))
      (((summable_gauss3 hδ).mul_left
        (Real.exp ((S + 1) ^ 2 / (π * (τ / 4).im * z.im ^ 2)))).mul_left (n.factorial : ℝ))
      (fun Q ↦ ((differentiable_const _).mul ((differentiable_const _).mul
        (differentiable_sgExp _ _ _ _ _ _ _).cexp)).differentiableOn)
      Metric.isOpen_ball (fun Q w hw ↦ ?_) (mem_ball_zero_iff.mpr (lt_add_one _))
    · beta_reduce at hsum
      rw [← hsum.tsum_eq]
      refine tsum_congr fun Q ↦ ?_
      have hd := (((hasDerivAt_sgExp (τ / 4).re (τ / 4).im z.re z.im Q.a Q.b Q.c s).cexp).const_mul
        (qz z.re z.im Q.a Q.b Q.c ^ n)).const_mul (wM4 μ Q.a Q.b Q.c : ℂ)
      rw [hd.deriv]
      ring
    · rw [norm_mul]
      have hW : ‖(wM4 μ Q.a Q.b Q.c : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast abs_wM4_le μ Q.a Q.b Q.c
      have hb := norm_qz_pow_mul_le (τ := τ / 4) (w := w) hτ4 z.im_pos
        ⟨le_rfl, le_rfl, le_rfl, (mem_ball_zero_iff.mp hw).le⟩ n Q
      exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

/-- **The twisted kernel as a series**: `K_μ^{(λ)}(τ, z) = Σ_Q W_μ(Q) (Q(z,1)/y²)^λ e(uΔ/16)
e^{−πv(Δ + 2Q_z²)/8}`, the `sgExp` at `τ/4` and `s = 0`: the kernel of
`scripts/numerics/shk_twist_poisson.py` (and, conjugated, `kernel λ (twistG 4 τ) (twistW 4 …)`
of rounds 2–3 with `χ = χ₋₄`). -/
theorem twKer_eq_tsum {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ) :
    twKer lam μ τ z = ∑' Q : BQF, (wM4 μ Q.a Q.b Q.c : ℂ) *
      (qz z.re z.im Q.a Q.b Q.c ^ lam *
        cexp (sgExp (τ / 4).re (τ / 4).im z.re z.im 0 Q.a Q.b Q.c)) := by
  unfold twKer
  rw [iteratedDeriv_twTheta hτ z μ lam]

/-- **The theta side of CS-3**: `K_μ^{(λ)}` is bounded on `Im τ ≥ 4v₀`, `Im z ≥ y₀`,
`majK z ≤ M`, uniformly in `Re τ`. -/
theorem norm_twKer_le {v₀ y₀ M : ℝ} (hv₀ : 0 < v₀) (hy₀ : 0 < y₀) (hM : 0 < M) {τ : ℂ}
    {z : ℍ} (hτ : v₀ ≤ (τ / 4).im) (hz : y₀ ≤ z.im) (hK : majK z ≤ M) (lam : ℕ) (μ : ℤ) :
    ‖twKer lam μ τ z‖ ≤ lam.factorial * (Real.exp (1 / (π * v₀ * y₀ ^ 2)) *
      ∑' Q : BQF,
        Real.exp (-(π * v₀ / (4 * M)) * ((Q.a : ℝ) ^ 2 + (Q.b : ℝ) ^ 2 + (Q.c : ℝ) ^ 2))) := by
  have hτ' : 0 < τ.im := by
    have := hv₀.trans_le hτ
    rw [Complex.div_ofNat_im] at this
    linarith
  have hδ : 0 < π * v₀ / (4 * M) := by positivity
  have hs := ((summable_gauss3 hδ).mul_left
    (Real.exp (1 / (π * v₀ * y₀ ^ 2)))).mul_left (lam.factorial : ℝ)
  rw [twKer_eq_tsum hτ' z lam μ, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_of_norm_bounded hs.hasSum fun Q ↦ ?_
  rw [norm_mul]
  have hW : ‖(wM4 μ Q.a Q.b Q.c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast abs_wM4_le μ Q.a Q.b Q.c
  have hb := norm_qz_pow_mul_le (τ := τ / 4) (w := 0) (S := 0) hv₀ hy₀
    ⟨hτ, hz, hK, by simp⟩ lam Q
  rw [zero_add, one_pow] at hb
  exact (mul_le_mul hW hb (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

/-! ## The `z`-side: `χ₋₄` is a genus character, the kernel has weight `(0, 2λ)` in `z` -/

theorem wM4_emod_b (μ a b c : ℤ) : wM4 μ a b c = wM4 μ a (b % 4) c := by
  have hb : b / 2 = (b % 4) / 2 + 2 * (b / 4) := by omega
  have h : (b / 2) ^ 2 = ((b % 4) / 2) ^ 2 + 4 * (((b % 4) / 2) * (b / 4) + (b / 4) ^ 2) := by
    rw [hb]; ring
  unfold wM4
  rw [show b % 2 = (b % 4) % 2 by omega, h,
    show (a * c - (((b % 4) / 2) ^ 2 + 4 * (((b % 4) / 2) * (b / 4) + (b / 4) ^ 2))) % 4 =
      (a * c - ((b % 4) / 2) ^ 2) % 4 by omega]

theorem wM4_emod_c (μ a b c : ℤ) : wM4 μ a b c = wM4 μ a b (c % 4) := by
  conv_lhs => rw [show c = c % 4 + 4 * (c / 4) by omega]
  exact wM4_add_four_mul μ a b (c % 4) (c / 4)

theorem wM4_emod_all (μ a b c : ℤ) : wM4 μ a b c = wM4 μ (a % 4) (b % 4) (c % 4) := by
  rw [wM4_emod μ a b c, wM4_emod_b μ (a % 4) b c, wM4_emod_c μ (a % 4) (b % 4) c]

/-- **`W_μ` is invariant under `T = (1 1; 0 1)` on forms** (`μ ∈ {0, 1}`): a table mod 4. -/
theorem wM4_formT (μ a b c : ℤ) (hμ : μ = 0 ∨ μ = 1) :
    wM4 μ a (2 * a + b) (a + b + c) = wM4 μ a b c := by
  rw [wM4_emod_all μ a (2 * a + b) (a + b + c), wM4_emod_all μ a b c,
    show (2 * a + b) % 4 = (2 * (a % 4) + b % 4) % 4 by omega,
    show (a + b + c) % 4 = (a % 4 + b % 4 + c % 4) % 4 by omega]
  obtain ⟨A, hA, hA0, hA4⟩ : ∃ A, a % 4 = A ∧ 0 ≤ A ∧ A < 4 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨B, hB, hB0, hB4⟩ : ∃ B, b % 4 = B ∧ 0 ≤ B ∧ B < 4 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨C, hC, hC0, hC4⟩ : ∃ C, c % 4 = C ∧ 0 ≤ C ∧ C < 4 := ⟨_, rfl, by omega, by omega⟩
  rw [hA, hB, hC]
  rcases hμ with rfl | rfl <;> interval_cases A <;> interval_cases B <;> interval_cases C <;>
    decide

/-- **`W_μ` is invariant under `S = (0 −1; 1 0)` on forms** (`μ ∈ {0, 1}`): on the support
`ac − (b/2)² ≡ 0, 1 (mod 4)`, so `a ≡ c (mod 4)` when both are odd. -/
theorem wM4_formS (μ a b c : ℤ) (hμ : μ = 0 ∨ μ = 1) : wM4 μ c (-b) a = wM4 μ a b c := by
  rw [wM4_emod_all μ c (-b) a, wM4_emod_all μ a b c, show (-b) % 4 = (4 - b % 4) % 4 by omega]
  obtain ⟨A, hA, hA0, hA4⟩ : ∃ A, a % 4 = A ∧ 0 ≤ A ∧ A < 4 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨B, hB, hB0, hB4⟩ : ∃ B, b % 4 = B ∧ 0 ≤ B ∧ B < 4 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨C, hC, hC0, hC4⟩ : ∃ C, c % 4 = C ∧ 0 ≤ C ∧ C < 4 := ⟨_, rfl, by omega, by omega⟩
  rw [hA, hB, hC]
  rcases hμ with rfl | rfl <;> interval_cases A <;> interval_cases B <;> interval_cases C <;>
    decide

/-- `Q ↦ Q ∘ T`: `[a, b, c] ↦ [a, 2a + b, a + b + c]`. -/
def formT : BQF ≃ BQF where
  toFun Q := ⟨Q.a, 2 * Q.a + Q.b, Q.a + Q.b + Q.c⟩
  invFun Q := ⟨Q.a, Q.b - 2 * Q.a, Q.a - Q.b + Q.c⟩
  left_inv Q := by obtain ⟨a, b, c⟩ := Q; dsimp only; congr 1 <;> omega
  right_inv Q := by obtain ⟨a, b, c⟩ := Q; dsimp only; congr 1 <;> omega

/-- `Q ↦ Q ∘ S`: `[a, b, c] ↦ [c, −b, a]`. -/
def formS : BQF ≃ BQF where
  toFun Q := ⟨Q.c, -Q.b, Q.a⟩
  invFun Q := ⟨Q.c, -Q.b, Q.a⟩
  left_inv Q := by obtain ⟨a, b, c⟩ := Q; dsimp only; congr 1; omega
  right_inv Q := by obtain ⟨a, b, c⟩ := Q; dsimp only; congr 1; omega

theorem sgExp_z_T (u v x y : ℝ) (s : ℂ) (a b c : ℤ) :
    sgExp u v (x + 1) y s a b c = sgExp u v x y s a (2 * a + b) (a + b + c) := by
  unfold sgExp; push_cast; ring

/-- `z ↦ −1/z` on the exponent: `Q(−1/z, 1)/Im(−1/z)² = z̄² (Q ∘ S)(z, 1)/y²`, and `Q_z`, `Δ`
are carried to those of `Q ∘ S`. -/
theorem sgExp_z_S (u v x y : ℝ) (hy : y ≠ 0) (s : ℂ) (a b c : ℤ) :
    sgExp u v (-x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)) s a b c =
      sgExp u v x y (s * ((x : ℂ) - y * I) ^ 2) c (-b) a := by
  have hN : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hN' : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hN
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hfac : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = (x + y * I) * (x - y * I) := by
    ring_nf; rw [I_sq]; ring
  unfold sgExp
  push_cast
  field_simp
  ring_nf
  simp only [I_sq, I_pow_three, I_pow_four]
  ring_nf

theorem smulS_re (z : ℍ) :
    (ModularGroup.S • z).re = -z.re / (z.re ^ 2 + z.im ^ 2) := by
  rw [UpperHalfPlane.modular_S_smul]
  change ((-(z : ℂ))⁻¹).re = _
  rw [Complex.inv_re, Complex.normSq_neg, Complex.normSq_apply, Complex.neg_re]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

theorem smulS_im (z : ℍ) :
    (ModularGroup.S • z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
  rw [UpperHalfPlane.modular_S_smul]
  change ((-(z : ℂ))⁻¹).im = _
  rw [Complex.inv_im, Complex.normSq_neg, Complex.normSq_apply, Complex.neg_im]
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

theorem smulT_re (z : ℍ) : (ModularGroup.T • z).re = z.re + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_re, add_comm]

theorem smulT_im (z : ℍ) : (ModularGroup.T • z).im = z.im := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.vadd_im]

/-- **`T` in `z`**: `T_μ(τ, z + 1; s) = T_μ(τ, z; s)`. -/
theorem twTheta_smulT (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) (s : ℂ) :
    twTheta μ τ (ModularGroup.T • z) s = twTheta μ τ z s := by
  unfold twTheta
  rw [smulT_re, smulT_im]
  simp_rw [sgExp_z_T]
  conv_rhs => rw [← formT.tsum_eq]
  refine tsum_congr fun Q ↦ ?_
  simp only [formT, Equiv.coe_fn_mk]
  rw [wM4_formT μ Q.a Q.b Q.c hμ]

/-- **`S` in `z`**: `T_μ(τ, −1/z; s) = T_μ(τ, z; s z̄²)`. -/
theorem twTheta_smulS (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) (s : ℂ) :
    twTheta μ τ (ModularGroup.S • z) s =
      twTheta μ τ z (s * ((z.re : ℂ) - z.im * I) ^ 2) := by
  unfold twTheta
  rw [smulS_re, smulS_im]
  simp_rw [sgExp_z_S _ _ z.re z.im z.im_pos.ne']
  conv_rhs => rw [← formS.tsum_eq]
  refine tsum_congr fun Q ↦ ?_
  simp only [formS, Equiv.coe_fn_mk]
  rw [wM4_formS μ Q.a Q.b Q.c hμ]

theorem twKer_smulT (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (τ : ℂ) (z : ℍ) :
    twKer lam μ τ (ModularGroup.T • z) = twKer lam μ τ z := by
  unfold twKer
  rw [show twTheta μ τ (ModularGroup.T • z) = twTheta μ τ z from
    funext fun s ↦ twTheta_smulT μ hμ τ z s]

/-- **The kernel has weight `(0, 2λ)` in `z`**: `K_μ(τ, −1/z) = z̄^{2λ} K_μ(τ, z)`; with
`twKer_smulT`, `K_μ(τ, γz) = (c z̄ + d)^{2λ} K_μ(τ, z)` on the generators of `SL₂(ℤ)`. -/
theorem twKer_smulS {τ : ℂ} (hτ : 0 < τ.im) (lam : ℕ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (z : ℍ) :
    twKer lam μ τ (ModularGroup.S • z) =
      ((z.re : ℂ) - z.im * I) ^ (2 * lam) * twKer lam μ τ z := by
  unfold twKer
  have h : twTheta μ τ (ModularGroup.S • z) =
      fun s ↦ twTheta μ τ z (((z.re : ℂ) - z.im * I) ^ 2 * s) :=
    funext fun s ↦ by rw [twTheta_smulS μ hμ τ z s, mul_comm]
  have h1 := congrFun (iteratedDeriv_comp_const_mul
    ((differentiable_twTheta hτ z μ).contDiff (n := lam)) (((z.re : ℂ) - z.im * I) ^ 2)) 0
  rw [h, h1, mul_zero, ← pow_mul]

/-! ## CS-4 seed: the twisted theta has no `(a, d) = (0, 0)` term -/

/-- **`Ŵ_μ(0, b, 0) = Σ_{c₀ mod 4} χ₋₄(c₀) = 0`**: the weight at `a = 0` is `χ₋₄(c₀)` on a
condition independent of `c₀`. So the twisted Borcherds form has no `(0, 0)` term (the term
which, untwisted, is constant in `τ` up to `θ_{1,μ}` and obstructs cuspidality). -/
theorem whatC_zero_zero (μ b : ℤ) : whatC μ 0 b 0 = 0 := by
  unfold whatC
  simp only [Fin.sum_univ_four]
  unfold wM4
  simp only [zero_mul, zero_sub, Int.zero_emod]
  by_cases h : b % 2 = 0 ∧ (-(b / 2) ^ 2) % 4 = μ
  · simp only [h, and_self, ↓reduceIte, show ¬ (0 : ℤ) = 1 by norm_num]
    simp [chiM4]
  · simp only [h, ↓reduceIte]
    push_cast
    ring

theorem twTerm_zero_zero (μ : ℤ) (τ : ℂ) (z : ℍ) (s : ℂ) : twTerm μ τ z s (0, 0) = 0 := by
  unfold twTerm
  simp only [Int.cast_zero, zero_div]
  rw [whatC_zero_zero, whatC_zero_zero]
  ring

end TauTrack.ShimuraKohnen
