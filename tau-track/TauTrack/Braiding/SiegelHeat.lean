import TauTrack.Braiding.HeatFourteen

/-!
# The heat ladder on the Siegel side: `Δ = 4∂_τ∂_τ' − ∂_z²` and the Maass lift (S76)

On `Z = (τ z; z τ')` in the Siegel upper half space of degree two, the operator
`Δ = 4∂_τ∂_{τ'} − ∂_z²` multiplies `e^{2πi(nτ + rz + mτ')}` by `−4π²(4nm − r²)`. On the first
Fourier–Jacobi coefficient (`m = 1`) it is the heat operator `8πi∂_τ − ∂_z²` of §1t–§1u.

* **`maassA_heatCoef`, `maassG_heatCoef`**: the Maass lift intertwines the heat part:
  `𝒱_{k+2}(−4π²D·c(D)) = −4π²(4nm − r²)·𝒱_k(c)` on coefficients, every weight and seed.
* **`hasSum_detOp`**: for a series `Σ A(t) e^{2πi(nτ + rz + mτ')}` converging on the Siegel domain
  with `A` supported on `n, m ≥ 0`, `Δ` acts termwise (`detOp`, iterated complex derivatives).
* **`hasSum_detOp_siegel`**: so for every Siegel modular form `F` of degree two,
  `ΔF = Σ −4π²(4nm − r²) A(n, r, m) e^{2πi(nτ + rz + mτ')}`.
* **`hasSum_detOp_maass`**: for a Maass lift `F = 𝒱_k(c)`, `ΔF` has coefficients
  `𝒱_{k+2}(heat part of c)`: `Δ ∘ 𝒱_k = 𝒱_{k+2} ∘ (8πi∂_τ − ∂_z²)` on seeds.
* **`coeff₂_chiTwelve_det`**, **`chiTwelve_eq_detOp`**:
  `A₁₂(n, r, m) = −6(4nm − r²)·A₁₀(n, r, m) + 19·𝒱₁₂(E₂φ_{10,1})(n, r, m)` and
  `χ₁₂ = (3/(2π²))·Δχ₁₀ + 19·𝒱₁₂(E₂φ_{10,1})`, the last term the Maass lift (coefficientwise) of
  the quasi-Jacobi form `E₂φ_{10,1}`.
* **`coeff₂_chiFourteen_det`**, **`chiFourteen_eq_detOp`**: the next rung,
  `χ₁₄ = (3/(10π²))·Δχ₁₂ + (23/5)·𝒱₁₄(E₂φ_{12,1})`.

There is no Siegel modular form of weight 2 in degree two to correct `Δ` holomorphically, so the
`E₂` term stays on the seed side. Classical: the operator `det(∂)` and Maass's lift (Maass 1979;
Eichler–Zagier §6 `[memory]`). No novelty is claimed.
-/

open Complex
open scoped Real

namespace TauTrack.Braiding.SiegelHeat

open Siegel

/-! ## Coefficients -/

/-- **The Maass coefficients intertwine the heat part**:
`Σ_{d ∣ t} d^{k+1}·(−4π²D/d²)·c(D/d²) = −4π²D·Σ_{d ∣ t} d^{k−1}c(D/d²)`. -/
theorem maassA_heatCoef (k : ℤ) (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) :
    maassA (k + 2) (HeatOperator.heatCoef c) t = -(4 * π ^ 2 * disc3 t) * maassA k c t := by
  unfold maassA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨e, he⟩⟩ := dvd_cont3_iff.mp (Nat.dvd_of_mem_divisors hd)
  have hq : disc3 t = (d : ℤ) ^ 2 * (4 * a * e - b ^ 2) := by
    simp only [disc3, ha, hb, he]
    ring
  have hdiv : disc3 t / (d : ℤ) ^ 2 = 4 * a * e - b ^ 2 := by
    rw [hq, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by exact_mod_cast hdpos.ne'))]
  rw [hdiv, HeatOperator.heatCoef, show k + 2 - 1 = (k - 1) + 2 by ring, zpow_add₀ hd0, hq]
  push_cast
  rw [zpow_two]
  ring

theorem maassG_heatCoef (k : ℤ) (c : ℤ → ℂ) (t : ℤ × ℤ × ℤ) :
    maassG (k + 2) (HeatOperator.heatCoef c) t = -(4 * π ^ 2 * disc3 t) * maassG k c t := by
  unfold maassG
  split_ifs
  · exact maassA_heatCoef k c t
  · ring

theorem discPart_heatCoef (c : ℤ → ℂ) :
    discPart (HeatOperator.heatCoef c) = HeatOperator.heatCoef (discPart c) := by
  funext N
  unfold discPart HeatOperator.heatCoef
  by_cases h : N % 4 = 0 ∨ N % 4 = 3 <;> simp only [h, ↓reduceIte, mul_zero]

theorem discPart_add_smul (a b : ℂ) (c c' : ℤ → ℂ) :
    discPart (a • c + b • c') = a • discPart c + b • discPart c' := by
  funext N
  unfold discPart
  by_cases h : N % 4 = 0 ∨ N % 4 = 3 <;>
    simp only [h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]

theorem maassG_add_smul (k : ℤ) (a b : ℂ) (c c' : ℤ → ℂ) (t : ℤ × ℤ × ℤ) :
    maassG k (a • c + b • c') t = a * maassG k c t + b * maassG k c' t := by
  unfold maassG maassA
  split_ifs
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  · ring

/-! ## The operator `4∂_τ∂_τ' − ∂_z²` on series in `(τ, z, τ')` -/

/-- The points `(τ, z, τ')` with `(τ z; z τ')` in the Siegel upper half space. -/
def Dom : Set (ℂ × ℂ × ℂ) := {p | 0 < p.1.im ∧ p.2.1.im ^ 2 < p.1.im * p.2.2.im}

theorem isOpen_Dom : IsOpen Dom := by
  have h1 : IsOpen {p : ℂ × ℂ × ℂ | 0 < p.1.im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)
  have h2 : IsOpen {p : ℂ × ℂ × ℂ | p.2.1.im ^ 2 < p.1.im * p.2.2.im} :=
    isOpen_lt ((Complex.continuous_im.comp (continuous_fst.comp continuous_snd)).pow 2)
      ((Complex.continuous_im.comp continuous_fst).mul
        (Complex.continuous_im.comp (continuous_snd.comp continuous_snd)))
  exact h1.inter h2

/-- `nτ + rz + mτ'`. -/
def lin (t : ℤ × ℤ × ℤ) (p : ℂ × ℂ × ℂ) : ℂ := t.1 * p.1 + t.2.1 * p.2.1 + t.2.2 * p.2.2

/-- `e^{2πi(nτ + rz + mτ')}`. -/
noncomputable def e3 (t : ℤ × ℤ × ℤ) (p : ℂ × ℂ × ℂ) : ℂ := cexp (2 * π * I * lin t p)

/-- `Σ_t A(t) e^{2πi(nτ + rz + mτ')}`. -/
noncomputable def ser3 (A : ℤ × ℤ × ℤ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := ∑' t, A t * e3 t p

/-- The series converges on the Siegel domain. -/
def Conv (A : ℤ × ℤ × ℤ → ℂ) : Prop := ∀ p ∈ Dom, Summable fun t ↦ A t * e3 t p

/-- `A(n, r, m) = 0` unless `n, m ≥ 0`. -/
def Supp (A : ℤ × ℤ × ℤ → ℂ) : Prop := ∀ t, A t ≠ 0 → 0 ≤ t.1 ∧ 0 ≤ t.2.2

/-- **The operator `Δ = 4∂_τ∂_{τ'} − ∂_z²`**, by iterated complex derivatives. -/
noncomputable def detOp (f : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  4 * deriv (fun a ↦ deriv (fun b ↦ f (a, p.2.1, b)) p.2.2) p.1 -
    deriv (fun w ↦ deriv (fun w' ↦ f (p.1, w', p.2.2)) w) p.2.1

theorem lin_add_smul (t : ℤ × ℤ × ℤ) (p v : ℂ × ℂ × ℂ) (s : ℂ) :
    lin t (p + s • v) = lin t p + s * lin t v := by
  simp only [lin, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem e3_line (t : ℤ × ℤ × ℤ) (p v : ℂ × ℂ × ℂ) (s : ℂ) :
    e3 t (p + s • v) = e3 t p * cexp (2 * π * I * lin t v * s) := by
  rw [e3, e3, ← Complex.exp_add, lin_add_smul]
  congr 1
  ring

/-- Imaginary shifts of a point. -/
def shift (p : ℂ × ℂ × ℂ) (a b c : ℝ) : ℂ × ℂ × ℂ := (p.1 + a * I, p.2.1 + b * I, p.2.2 + c * I)

theorem norm_e3_shift (t : ℤ × ℤ × ℤ) (p : ℂ × ℂ × ℂ) (a b c : ℝ) :
    ‖e3 t (shift p a b c)‖ =
      ‖e3 t p‖ * Real.exp (-(2 * π * (t.1 * a + t.2.1 * b + t.2.2 * c))) := by
  have h : e3 t (shift p a b c) =
      e3 t p * cexp ((-(2 * π * (t.1 * a + t.2.1 * b + t.2.2 * c)) : ℝ) : ℂ) := by
    rw [e3, e3, ← Complex.exp_add]
    congr 1
    simp only [shift, lin]
    push_cast
    linear_combination (2 * π * (t.1 * a + t.2.1 * b + t.2.2 * c) : ℂ) * I_sq
  rw [h, norm_mul, Complex.norm_exp_ofReal]

theorem exists_shift_mem {p : ℂ × ℂ × ℂ} (hp : p ∈ Dom) :
    ∃ R > 0, ∀ a b c : ℝ, |a| ≤ R → |b| ≤ R → |c| ≤ R → shift p a b c ∈ Dom := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_Dom p hp
  refine ⟨ε / 2, by positivity, fun a b c ha hb hc ↦ hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
  simp only [shift, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs]
  exact max_lt (by linarith) (max_lt (by linarith) (by linarith))

theorem norm_lin_le (t : ℤ × ℤ × ℤ) (v : ℂ × ℂ × ℂ) :
    ‖lin t v‖ ≤ |(t.1 : ℝ)| * ‖v.1‖ + |(t.2.1 : ℝ)| * ‖v.2.1‖ + |(t.2.2 : ℝ)| * ‖v.2.2‖ := by
  unfold lin
  refine (norm_add₃_le).trans ?_
  simp only [norm_mul, Complex.norm_intCast]
  rfl

/-- **Domination**: on the Siegel domain, `‖A(t)e(t, q)‖·e^{R‖2πi⟨t, v⟩‖}` is summable for small
`R`, by comparison with the series at two shifted points. -/
theorem dom_summable {A : ℤ × ℤ × ℤ → ℂ} (hA : Conv A) (hS : Supp A) {q : ℂ × ℂ × ℂ}
    (hq : q ∈ Dom) (v : ℂ × ℂ × ℂ) :
    ∃ R > 0, Summable fun t ↦ ‖A t * e3 t q‖ * Real.exp (R * ‖2 * π * I * lin t v‖) := by
  obtain ⟨R₀, hR₀, hsh⟩ := exists_shift_mem hq
  set M := ‖v.1‖ + ‖v.2.1‖ + ‖v.2.2‖ + 1 with hMdef
  have hM : 0 < M := by positivity
  set R := R₀ / M with hRdef
  have hR : 0 < R := div_pos hR₀ hM
  have hb : ∀ x : ℝ, 0 ≤ x → x ≤ M → |R * x| ≤ R₀ := by
    intro x hx hxM
    rw [abs_of_nonneg (by positivity)]
    calc R * x ≤ R * M := by gcongr
      _ = R₀ := div_mul_cancel₀ R₀ hM.ne'
  have hb' : ∀ x : ℝ, 0 ≤ x → x ≤ M → |-(R * x)| ≤ R₀ := fun x hx hxM ↦ by
    rw [abs_neg]; exact hb x hx hxM
  have h1 : ‖v.1‖ ≤ M := by rw [hMdef]; linarith [norm_nonneg v.2.1, norm_nonneg v.2.2]
  have h2 : ‖v.2.1‖ ≤ M := by rw [hMdef]; linarith [norm_nonneg v.1, norm_nonneg v.2.2]
  have h3 : ‖v.2.2‖ ≤ M := by rw [hMdef]; linarith [norm_nonneg v.1, norm_nonneg v.2.1]
  set qp := shift q (-(R * ‖v.1‖)) (-(R * ‖v.2.1‖)) (-(R * ‖v.2.2‖))
  set qm := shift q (-(R * ‖v.1‖)) (R * ‖v.2.1‖) (-(R * ‖v.2.2‖))
  have hqp : qp ∈ Dom := hsh _ _ _ (hb' _ (norm_nonneg _) h1) (hb' _ (norm_nonneg _) h2)
    (hb' _ (norm_nonneg _) h3)
  have hqm : qm ∈ Dom := hsh _ _ _ (hb' _ (norm_nonneg _) h1) (hb _ (norm_nonneg _) h2)
    (hb' _ (norm_nonneg _) h3)
  have sp := (summable_norm_iff (E := ℂ)).mpr (hA qp hqp)
  have sm := (summable_norm_iff (E := ℂ)).mpr (hA qm hqm)
  refine ⟨R, hR, Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_) (sp.add sm)⟩
  by_cases hAt : A t = 0
  · simp [hAt]
  obtain ⟨hn, hm⟩ := hS t hAt
  have hn' : (0 : ℝ) ≤ t.1 := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ t.2.2 := by exact_mod_cast hm
  rw [norm_mul, norm_mul (A t), norm_mul (A t), norm_e3_shift, norm_e3_shift]
  have hw : ‖2 * π * I * lin t v‖ = 2 * π * ‖lin t v‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  have hl := norm_lin_le t v
  rw [abs_of_nonneg hn', abs_of_nonneg hm'] at hl
  have hP : 0 ≤ ‖A t‖ * ‖e3 t q‖ := by positivity
  have key : Real.exp (R * ‖2 * π * I * lin t v‖) ≤
      Real.exp (-(2 * π * (t.1 * -(R * ‖v.1‖) + t.2.1 * -(R * ‖v.2.1‖) +
        t.2.2 * -(R * ‖v.2.2‖)))) +
      Real.exp (-(2 * π * (t.1 * -(R * ‖v.1‖) + t.2.1 * (R * ‖v.2.1‖) +
        t.2.2 * -(R * ‖v.2.2‖)))) := by
    rw [hw]
    have hπ := Real.pi_pos
    rcases le_or_gt 0 (t.2.1 : ℝ) with hr | hr
    · rw [abs_of_nonneg hr] at hl
      have : R * (2 * π * ‖lin t v‖) ≤ -(2 * π * (t.1 * -(R * ‖v.1‖) + t.2.1 * -(R * ‖v.2.1‖) +
          t.2.2 * -(R * ‖v.2.2‖))) := by nlinarith [mul_le_mul_of_nonneg_left hl hR.le]
      linarith [Real.exp_le_exp.mpr this, Real.exp_pos (-(2 * π * (t.1 * -(R * ‖v.1‖) +
        t.2.1 * (R * ‖v.2.1‖) + t.2.2 * -(R * ‖v.2.2‖))))]
    · rw [abs_of_neg hr] at hl
      have : R * (2 * π * ‖lin t v‖) ≤ -(2 * π * (t.1 * -(R * ‖v.1‖) + t.2.1 * (R * ‖v.2.1‖) +
          t.2.2 * -(R * ‖v.2.2‖))) := by nlinarith [mul_le_mul_of_nonneg_left hl hR.le]
      linarith [Real.exp_le_exp.mpr this, Real.exp_pos (-(2 * π * (t.1 * -(R * ‖v.1‖) +
        t.2.1 * -(R * ‖v.2.1‖) + t.2.2 * -(R * ‖v.2.2‖))))]
  calc ‖A t‖ * ‖e3 t q‖ * Real.exp (R * ‖2 * π * I * lin t v‖)
      ≤ ‖A t‖ * ‖e3 t q‖ * (_ + _) := mul_le_mul_of_nonneg_left key hP
    _ = _ := by ring

/-- **Termwise derivative along a complex line** `s ↦ p + s•v` inside the Siegel domain. -/
theorem hasDerivAt_line {A : ℤ × ℤ × ℤ → ℂ} (hA : Conv A) (hS : Supp A) (p v : ℂ × ℂ × ℂ)
    {s₀ : ℂ} (hq : p + s₀ • v ∈ Dom) :
    HasDerivAt (fun s ↦ ser3 A (p + s • v))
      (ser3 (fun t ↦ A t * (2 * π * I * lin t v)) (p + s₀ • v)) s₀ ∧
    Summable fun t ↦ A t * (2 * π * I * lin t v) * e3 t (p + s₀ • v) := by
  obtain ⟨R, hR, hsum⟩ := dom_summable hA hS hq v
  have h := HeatIndex.hasDerivAt_tsum_exp_local (a := fun t ↦ A t * e3 t p)
    (w := fun t ↦ 2 * π * I * lin t v) (t₀ := s₀) hR (by
      refine hsum.congr fun t ↦ ?_
      simp only [e3_line, Real.exp_add, norm_mul, Complex.norm_exp]
      ring)
  obtain ⟨hd, hs⟩ := h
  refine ⟨?_, ?_⟩
  · convert hd using 1
    · funext s
      unfold ser3
      exact tsum_congr fun t ↦ by rw [e3_line]; ring
    · unfold ser3
      exact tsum_congr fun t ↦ by rw [e3_line]; ring
  · convert hs using 1
    funext t
    rw [e3_line]
    ring

theorem conv_mul {A : ℤ × ℤ × ℤ → ℂ} (hA : Conv A) (hS : Supp A) (v : ℂ × ℂ × ℂ) :
    Conv fun t ↦ A t * (2 * π * I * lin t v) := fun q hq ↦ by
  have h := (hasDerivAt_line hA hS q v (s₀ := 0) (by simpa using hq)).2
  simpa using h

theorem supp_mul {A : ℤ × ℤ × ℤ → ℂ} (hS : Supp A) (f : ℤ × ℤ × ℤ → ℂ) :
    Supp fun t ↦ A t * f t := fun t h ↦ hS t (left_ne_zero_of_mul h)

/-- The coordinate directions. -/
theorem lin_e1 (t : ℤ × ℤ × ℤ) : lin t (1, 0, 0) = t.1 := by simp [lin]
theorem lin_e2 (t : ℤ × ℤ × ℤ) : lin t (0, 1, 0) = t.2.1 := by simp [lin]
theorem lin_e3 (t : ℤ × ℤ × ℤ) : lin t (0, 0, 1) = t.2.2 := by simp [lin]

theorem deriv_tau' {A : ℤ × ℤ × ℤ → ℂ} (hA : Conv A) (hS : Supp A) {a z b : ℂ}
    (h : (a, z, b) ∈ Dom) :
    deriv (fun s ↦ ser3 A (a, z, s)) b =
      ser3 (fun t ↦ A t * (2 * π * I * lin t (0, 0, 1))) (a, z, b) := by
  have hq : ((a, z, 0) : ℂ × ℂ × ℂ) + b • ((0, 0, 1) : ℂ × ℂ × ℂ) = (a, z, b) := by simp
  have hd := (hasDerivAt_line hA hS (a, z, 0) (0, 0, 1) (s₀ := b) (by rwa [hq])).1
  rw [hq] at hd
  have e : (fun s ↦ ser3 A ((a, z, 0) + s • ((0, 0, 1) : ℂ × ℂ × ℂ))) =
      fun s ↦ ser3 A (a, z, s) := by
    funext s; congr 1; simp
  rw [e] at hd
  exact hd.deriv

theorem deriv_tau {A : ℤ × ℤ × ℤ → ℂ} (hA : Conv A) (hS : Supp A) {a z b : ℂ}
    (h : (a, z, b) ∈ Dom) :
    deriv (fun s ↦ ser3 A (s, z, b)) a =
      ser3 (fun t ↦ A t * (2 * π * I * lin t (1, 0, 0))) (a, z, b) := by
  have hq : ((0, z, b) : ℂ × ℂ × ℂ) + a • ((1, 0, 0) : ℂ × ℂ × ℂ) = (a, z, b) := by simp
  have hd := (hasDerivAt_line hA hS (0, z, b) (1, 0, 0) (s₀ := a) (by rwa [hq])).1
  rw [hq] at hd
  have e : (fun s ↦ ser3 A ((0, z, b) + s • ((1, 0, 0) : ℂ × ℂ × ℂ))) =
      fun s ↦ ser3 A (s, z, b) := by
    funext s; congr 1; simp
  rw [e] at hd
  exact hd.deriv

theorem deriv_z {A : ℤ × ℤ × ℤ → ℂ} (hA : Conv A) (hS : Supp A) {a z b : ℂ}
    (h : (a, z, b) ∈ Dom) :
    deriv (fun s ↦ ser3 A (a, s, b)) z =
      ser3 (fun t ↦ A t * (2 * π * I * lin t (0, 1, 0))) (a, z, b) := by
  have hq : ((a, 0, b) : ℂ × ℂ × ℂ) + z • ((0, 1, 0) : ℂ × ℂ × ℂ) = (a, z, b) := by simp
  have hd := (hasDerivAt_line hA hS (a, 0, b) (0, 1, 0) (s₀ := z) (by rwa [hq])).1
  rw [hq] at hd
  have e : (fun s ↦ ser3 A ((a, 0, b) + s • ((0, 1, 0) : ℂ × ℂ × ℂ))) =
      fun s ↦ ser3 A (a, s, b) := by
    funext s; congr 1; simp
  rw [e] at hd
  exact hd.deriv

theorem eventually_dom_tau {a z b : ℂ} (h : (a, z, b) ∈ Dom) :
    ∀ᶠ s in nhds a, (s, z, b) ∈ Dom := by
  have hc : Continuous fun s : ℂ ↦ ((s, z, b) : ℂ × ℂ × ℂ) :=
    continuous_id.prodMk continuous_const
  exact hc.continuousAt.preimage_mem_nhds (isOpen_Dom.mem_nhds h)

theorem eventually_dom_z {a z b : ℂ} (h : (a, z, b) ∈ Dom) :
    ∀ᶠ s in nhds z, (a, s, b) ∈ Dom := by
  have hc : Continuous fun s : ℂ ↦ ((a, s, b) : ℂ × ℂ × ℂ) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  exact hc.continuousAt.preimage_mem_nhds (isOpen_Dom.mem_nhds h)

/-- **`Δ` acts termwise**: `Δ Σ A(t)e(t, p) = Σ −4π²(4nm − r²)A(t)e(t, p)`. -/
theorem hasSum_detOp {A : ℤ × ℤ × ℤ → ℂ} (hA : Conv A) (hS : Supp A) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ Dom) :
    HasSum (fun t ↦ -(4 * π ^ 2 * disc3 t) * A t * e3 t p) (detOp (ser3 A) p) := by
  obtain ⟨a, z, b⟩ := p
  set A3 := fun t ↦ A t * (2 * π * I * lin t (0, 0, 1)) with hA3
  set A2 := fun t ↦ A t * (2 * π * I * lin t (0, 1, 0)) with hA2
  have cA3 : Conv A3 := conv_mul hA hS _
  have sA3 : Supp A3 := supp_mul hS _
  have cA2 : Conv A2 := conv_mul hA hS _
  have sA2 : Supp A2 := supp_mul hS _
  have h13 : deriv (fun s ↦ deriv (fun s' ↦ ser3 A (s, z, s')) b) a =
      ser3 (fun t ↦ A3 t * (2 * π * I * lin t (1, 0, 0))) (a, z, b) := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun s ↦ ser3 A3 (s, z, b)) ?_]
    · exact deriv_tau cA3 sA3 hp
    · filter_upwards [eventually_dom_tau hp] with s hs
      exact deriv_tau' hA hS hs
  have h22 : deriv (fun s ↦ deriv (fun s' ↦ ser3 A (a, s', b)) s) z =
      ser3 (fun t ↦ A2 t * (2 * π * I * lin t (0, 1, 0))) (a, z, b) := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun s ↦ ser3 A2 (a, s, b)) ?_]
    · exact deriv_z cA2 sA2 hp
    · filter_upwards [eventually_dom_z hp] with s hs
      exact deriv_z hA hS hs
  have s13 := (conv_mul cA3 sA3 (1, 0, 0)) _ hp
  have s22 := (conv_mul cA2 sA2 (0, 1, 0)) _ hp
  have hsum := (s13.hasSum.mul_left 4).sub s22.hasSum
  unfold detOp
  simp only
  rw [h13, h22]
  convert hsum using 1
  · funext t
    simp only [hA3, hA2, lin_e1, lin_e2, lin_e3, disc3]
    push_cast
    linear_combination (-(4 * π ^ 2 * (4 * t.1 * t.2.2 - t.2.1 ^ 2)) * A t * e3 t (a, z, b) : ℂ) *
      I_sq
  · rfl

/-! ## Siegel modular forms of degree two -/

theorem e3_eq_qexp (t : ℤ × ℤ × ℤ) (τ z τ' : ℂ) : e3 t (τ, z, τ') = qexp t !![τ, z; z, τ'] := by
  simp [e3, qexp, lin]

theorem conv_coeff₂ {k : ℤ} (F : SiegelModularForm (Fin 2) k) : Conv F.coeff₂ := fun p hp ↦ by
  obtain ⟨τ, z, τ'⟩ := p
  have hZ := isSiegel_two hp.1 hp.2
  have h := (F.hasSum_coeff₂ ⟨_, hZ⟩).summable
  convert h using 2 with t
  rw [e3_eq_qexp]

theorem supp_coeff₂ {k : ℤ} (F : SiegelModularForm (Fin 2) k) : Supp F.coeff₂ := fun t h ↦ by
  have hP := F.posSemidef_of_coeff_ne_zero h
  have h0 := hP.diag_nonneg (i := 0)
  have h1 := hP.diag_nonneg (i := 1)
  simp [triMatrix] at h0 h1
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

theorem ser3_coeff₂ {k : ℤ} (F : SiegelModularForm (Fin 2) k) {τ z τ' : ℂ}
    (hZ : IsSiegel (!![τ, z; z, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    ser3 F.coeff₂ (τ, z, τ') = F ⟨_, hZ⟩ := by
  rw [← (F.hasSum_coeff₂ ⟨_, hZ⟩).tsum_eq]
  exact tsum_congr fun t ↦ by rw [e3_eq_qexp]

/-- **`Δ` on a Siegel modular form of degree two**:
`ΔF = Σ −4π²(4nm − r²)·A(n, r, m)·e^{2πi(nτ + rz + mτ')}`. -/
theorem hasSum_detOp_siegel {k : ℤ} (F : SiegelModularForm (Fin 2) k) {τ z τ' : ℂ}
    (hp : ((τ, z, τ') : ℂ × ℂ × ℂ) ∈ Dom) :
    HasSum (fun t ↦ -(4 * π ^ 2 * disc3 t) * F.coeff₂ t * qexp t !![τ, z; z, τ'])
      (detOp (ser3 F.coeff₂) (τ, z, τ')) := by
  convert hasSum_detOp (conv_coeff₂ F) (supp_coeff₂ F) hp using 1
  funext t
  rw [e3_eq_qexp]

/-- **`Δ ∘ 𝒱_k = 𝒱_{k+2} ∘ (heat part)`**: if the coefficients of `F` are the Maass coefficients
of a seed `c`, those of `ΔF` are the Maass coefficients in weight `k + 2` of `−4π²D·c(D)`. -/
theorem hasSum_detOp_maass {k : ℤ} (F : SiegelModularForm (Fin 2) k) {c : ℤ → ℂ}
    (hF : ∀ t, F.coeff₂ t = maassG k (discPart c) t) {τ z τ' : ℂ}
    (hp : ((τ, z, τ') : ℂ × ℂ × ℂ) ∈ Dom) :
    HasSum (fun t ↦ maassG (k + 2) (discPart (HeatOperator.heatCoef c)) t *
      qexp t !![τ, z; z, τ']) (detOp (ser3 F.coeff₂) (τ, z, τ')) := by
  convert hasSum_detOp_siegel F hp using 1
  funext t
  rw [discPart_heatCoef, maassG_heatCoef, hF]

/-! ## `χ₁₀ → χ₁₂ → χ₁₄` -/

/-- The seed of `χ₁₂` through that of `χ₁₀`: `c₁₂ = (3/(2π²))·(−4π²D)c₁₀ + 19·E₂c₁₀`. -/
theorem phiTwelveC0_eq_smul :
    phiTwelveC0 = (3 / (2 * π ^ 2) : ℂ) • HeatOperator.heatCoef phiC0 +
      (19 : ℂ) • HeatOperator.jmul S56.cE2 phiC0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  funext N
  rw [HeatTenTwelve.phiTwelveC0_eq N]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, HeatOperator.heatCoef]
  field_simp
  ring

/-- **The coefficients of `χ₁₂` through those of `χ₁₀`**:
`A₁₂(n, r, m) = −6(4nm − r²)·A₁₀(n, r, m) + 19·𝒱₁₂(E₂φ_{10,1})(n, r, m)`. -/
theorem coeff₂_chiTwelve_det (t : ℤ × ℤ × ℤ) :
    chiTwelveLift.coeff₂ t = -(6 * disc3 t) * chiTen.coeff₂ t +
      19 * maassG 12 (discPart (HeatOperator.jmul S56.cE2 phiC0)) t := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [coeff₂_chiTwelveLift, phiTwelveC0_eq_smul, discPart_add_smul, maassG_add_smul,
    discPart_heatCoef, show (12 : ℤ) = 10 + 2 by norm_num, maassG_heatCoef, ← coeff₂_chiTen]
  field_simp
  ring

/-- **`χ₁₂ = (3/(2π²))·Δχ₁₀ + 19·𝒱₁₂(E₂φ_{10,1})`**: the series of the last term converges on
the Siegel domain, with sum `𝒱`. -/
theorem chiTwelve_eq_detOp {τ z τ' : ℂ} (hp : ((τ, z, τ') : ℂ × ℂ × ℂ) ∈ Dom) :
    ∃ 𝒱 : ℂ, HasSum (fun t ↦ maassG 12 (discPart (HeatOperator.jmul S56.cE2 phiC0)) t *
        qexp t !![τ, z; z, τ']) 𝒱 ∧
      chiTwelveLift ⟨_, isSiegel_two hp.1 hp.2⟩ =
        (3 / (2 * π ^ 2) : ℂ) * detOp (ser3 chiTen.coeff₂) (τ, z, τ') + 19 * 𝒱 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h12 := chiTwelveLift.hasSum_coeff₂ ⟨_, isSiegel_two hp.1 hp.2⟩
  have hD := hasSum_detOp_siegel chiTen hp
  refine ⟨(chiTwelveLift ⟨_, isSiegel_two hp.1 hp.2⟩ -
    (3 / (2 * π ^ 2) : ℂ) * detOp (ser3 chiTen.coeff₂) (τ, z, τ')) / 19, ?_, by ring⟩
  convert (h12.sub (hD.mul_left (3 / (2 * π ^ 2) : ℂ))).div_const 19 using 1
  funext t
  simp only [coeff₂_chiTwelve_det]
  field_simp
  ring

/-- The seed of `χ₁₄` through that of `χ₁₂`: `c₁₄ = (3/(10π²))·(−4π²D)c₁₂ + (23/5)·E₂c₁₂`. -/
theorem phiC14_eq_smul :
    phiC14 = (3 / (10 * π ^ 2) : ℂ) • HeatOperator.heatCoef phiTwelveC0 +
      (23 / 5 : ℂ) • HeatOperator.jmul S56.cE2 phiTwelveC0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  funext N
  rw [HeatFourteen.phiC14_eq N]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, HeatOperator.heatCoef]
  field_simp
  ring

/-- **The coefficients of `χ₁₄` through those of `χ₁₂`**:
`A₁₄(n, r, m) = −(6/5)(4nm − r²)·A₁₂(n, r, m) + (23/5)·𝒱₁₄(E₂φ_{12,1})(n, r, m)`. -/
theorem coeff₂_chiFourteen_det (t : ℤ × ℤ × ℤ) :
    chiFourteen.coeff₂ t = -(6 / 5 * disc3 t) * chiTwelveLift.coeff₂ t +
      23 / 5 * maassG 14 (discPart (HeatOperator.jmul S56.cE2 phiTwelveC0)) t := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [coeff₂_chiFourteen, phiC14_eq_smul, discPart_add_smul, maassG_add_smul,
    discPart_heatCoef, show (14 : ℤ) = 12 + 2 by norm_num, maassG_heatCoef,
    ← coeff₂_chiTwelveLift]
  field_simp
  ring

/-- **`χ₁₄ = (3/(10π²))·Δχ₁₂ + (23/5)·𝒱₁₄(E₂φ_{12,1})`.** -/
theorem chiFourteen_eq_detOp {τ z τ' : ℂ} (hp : ((τ, z, τ') : ℂ × ℂ × ℂ) ∈ Dom) :
    ∃ 𝒱 : ℂ, HasSum (fun t ↦ maassG 14 (discPart (HeatOperator.jmul S56.cE2 phiTwelveC0)) t *
        qexp t !![τ, z; z, τ']) 𝒱 ∧
      chiFourteen ⟨_, isSiegel_two hp.1 hp.2⟩ =
        (3 / (10 * π ^ 2) : ℂ) * detOp (ser3 chiTwelveLift.coeff₂) (τ, z, τ') + 23 / 5 * 𝒱 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h14 := chiFourteen.hasSum_coeff₂ ⟨_, isSiegel_two hp.1 hp.2⟩
  have hD := hasSum_detOp_siegel chiTwelveLift hp
  refine ⟨(chiFourteen ⟨_, isSiegel_two hp.1 hp.2⟩ -
    (3 / (10 * π ^ 2) : ℂ) * detOp (ser3 chiTwelveLift.coeff₂) (τ, z, τ')) / (23 / 5), ?_, by
      field_simp; ring⟩
  convert (h14.sub (hD.mul_left (3 / (10 * π ^ 2) : ℂ))).div_const (23 / 5) using 1
  funext t
  simp only [coeff₂_chiFourteen_det]
  field_simp
  ring

end TauTrack.Braiding.SiegelHeat
