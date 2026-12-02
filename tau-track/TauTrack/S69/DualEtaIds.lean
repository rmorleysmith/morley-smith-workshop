import TauTrack.S69.DualOrbits

/-!
# The two averages of `f₂` as eta quotients

S69 stage 5(c), piece (d) (`docs/S69-RANKIN-SELBERG-P.md`). Piece (c) (`DualOrbits`) left the dual
integral as two integrals against the averages

* `A₁f₂ = Σ_{j < 4} e(j/4) f₂(z − j/4)` (`shiftAvg 3 4`), four times the part of `f₂` on
  `n ≡ 1 (4)`, and
* `A₀f₂ = Σ_{k < 12} e(k/12) f₂(z − k/12)` (`shiftAvg 1 12`), twelve times the part on
  `n ≡ 1 (12)`.

Here they become eta quotients, which the Fricke involution and `σ = (1, 0; 36, 1)` move.

* **`η(τ + 1/2) η(τ) η(4τ) = e^{πi/24} η(2τ)³`** (`eta_add_half`): the products
  `∏(1 + qⁿ)`, `∏(1 + q^{2n+1})`, `∏(1 + q^{2n})` of TauCeti's `eta_two_mul` and
  `eta_add_one_div_two` (Euler's even/odd split, `tprod_one_add_split`).
* **`f₂(z + 1/2) = −f₂(z)`** and **`f₂(z + 1/4) = i Q(z)`** with
  `Q = η(4z)⁹η(12z)⁹ / (η(2z)η(8z)η(6z)η(24z))³` (`qEta`), so **`A₁f₂ = 2(f₂ + Q)`**
  (`shiftAvg_three_four`).
-/

open Complex
open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup ModularForm
open scoped Real ModularForm

namespace TauTrack.S69.DualEtaIds

open TauTrack TauTrack.S69 Eta26Form EtaFricke DualOrbits

/-! ### `η(τ + 1/2)` -/

/-- **Euler's even/odd split**: `∏(1 + qⁿ⁺¹) = ∏(1 + q^{2n+1}) ∏(1 + (q²)ⁿ⁺¹)` for `‖q‖ < 1`. -/
theorem tprod_one_add_split {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 + q ^ (n + 1)) =
      (∏' n : ℕ, (1 + q ^ (2 * n + 1))) * ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg q]
  have h1 : Summable fun n : ℕ ↦ q ^ (2 * n + 1) :=
    ((summable_geometric_of_norm_lt_one hq2).mul_left q).congr fun n ↦ by
      rw [← pow_mul, ← pow_succ']
  have h2 : Summable fun n : ℕ ↦ (q ^ 2) ^ (n + 1) :=
    ((summable_geometric_of_norm_lt_one hq2).mul_left (q ^ 2)).congr fun n ↦ by
      rw [← pow_succ']
  have he : (fun k : ℕ ↦ 1 + q ^ (2 * k + 1 + 1)) = fun k ↦ 1 + (q ^ 2) ^ (k + 1) := by
    funext k
    rw [← pow_mul]
    ring_nf
  have hmo : Multipliable fun k : ℕ ↦ 1 + q ^ (2 * k + 1 + 1) := by
    rw [he]
    exact Complex.multipliable_one_add_of_summable h2
  rw [← tprod_even_mul_odd (f := fun n : ℕ ↦ 1 + q ^ (n + 1))
    (Complex.multipliable_one_add_of_summable h1) hmo]
  rw [he]

/-- **`η(τ + 1/2) η(τ) η(4τ) = e^{πi/24} η(2τ)³`** on the upper half-plane. -/
theorem eta_add_half {τ : ℂ} (hτ : 0 < τ.im) :
    η (τ + 1 / 2) * η τ * η (4 * τ) = cexp (π * I / 24) * η (2 * τ) ^ 3 := by
  have h2τ : 0 < (2 * τ).im := by
    rw [show (2 * τ).im = 2 * τ.im by simp]
    positivity
  have hA := eta_two_mul hτ
  have hC := eta_two_mul h2τ
  have hB := eta_add_one_div_two h2τ
  have hq2 : cexp (2 * π * I * (2 * τ)) = cexp (2 * π * I * τ) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hq1 : cexp (π * I * (2 * τ)) = cexp (2 * π * I * τ) := by
    congr 1
    ring
  have hnorm : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  rw [hq2, show 2 * (2 * τ) = 4 * τ by ring] at hC
  rw [hq1, show (2 * τ + 1) / 2 = τ + 1 / 2 by ring] at hB
  rw [tprod_one_add_split hnorm] at hA
  have he : cexp (-(π * I * (2 * τ) / 24)) * cexp (π * I * (2 * τ) / 12) = cexp (π * I * τ / 12) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hB, hC]
  linear_combination (cexp (π * I / 24) * η (2 * τ) ^ 2 * η τ *
    (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (2 * n + 1))) *
    ∏' n : ℕ, (1 + (cexp (2 * π * I * τ) ^ 2) ^ (n + 1))) * he -
    (cexp (π * I / 24) * η (2 * τ) ^ 2) * hA

/-! ### `f₂` and `Q` on `ℂ` -/

/-- `f₂ = η(2w)³η(6w)³` as a function on `ℂ`. -/
noncomputable def f2C (w : ℂ) : ℂ := η (2 * w) ^ 3 * η (6 * w) ^ 3

theorem eta26Form_eq_f2C (z : ℍ) : eta26Form z = f2C z := eta26Form_apply z

theorem eta26Form_vadd_eq (x : ℝ) (z : ℍ) : eta26Form (x +ᵥ z) = f2C ((z : ℂ) + x) := by
  rw [eta26Form_apply, UpperHalfPlane.coe_vadd, f2C, add_comm (x : ℂ)]

/-- The exponents of `Q = η(4z)⁹η(12z)⁹ / (η(2z)η(8z)η(6z)η(24z))³`. -/
def rQ : ℕ → ℤ := fun d ↦ if d = 4 ∨ d = 12 then 9 else if d = 2 ∨ d = 6 ∨ d = 8 ∨ d = 24 then -3 else 0

theorem divisors_24 : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide

/-- **`Q = η(4z)⁹η(12z)⁹ / (η(2z)η(8z)η(6z)η(24z))³`**, an eta quotient of level 24. -/
noncomputable def qEta (w : ℂ) : ℂ := etaQuotient 24 rQ w

theorem qEta_apply (w : ℂ) :
    qEta w = η (4 * w) ^ 9 * η (12 * w) ^ 9 *
      ((η (2 * w) * η (8 * w) * η (6 * w) * η (24 * w)) ^ 3)⁻¹ := by
  rw [qEta, etaQuotient_apply, divisors_24]
  simp only [rQ]
  norm_num [zpow_neg, Finset.prod_insert]
  ring

theorem cexp_pi_I_twelve_mul (n : ℤ) (w : ℂ) : η (w + n) = cexp (π * I * n / 12) * η w :=
  TauCeti.ModularForm.eta_add_intCast w n

/-- **`f₂(w + 1) = f₂(w)`.** -/
theorem f2C_add_one (w : ℂ) : f2C (w + 1) = f2C w := by
  have h2 := cexp_pi_I_twelve_mul 2 (2 * w)
  have h6 := cexp_pi_I_twelve_mul 6 (6 * w)
  rw [f2C, f2C, show 2 * (w + 1) = 2 * w + ((2 : ℤ) : ℂ) by push_cast; ring,
    show 6 * (w + 1) = 6 * w + ((6 : ℤ) : ℂ) by push_cast; ring, h2, h6]
  have hc : cexp (π * I * ((2 : ℤ) : ℂ) / 12) ^ 3 * cexp (π * I * ((6 : ℤ) : ℂ) / 12) ^ 3 = 1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast
    ring
  linear_combination (η (2 * w) ^ 3 * η (6 * w) ^ 3) * hc

/-- **`f₂(w + 1/2) = −f₂(w)`.** -/
theorem f2C_add_half (w : ℂ) : f2C (w + 1 / 2) = -f2C w := by
  have h2 := cexp_pi_I_twelve_mul 1 (2 * w)
  have h6 := cexp_pi_I_twelve_mul 3 (6 * w)
  rw [f2C, f2C, show 2 * (w + 1 / 2) = 2 * w + ((1 : ℤ) : ℂ) by push_cast; ring,
    show 6 * (w + 1 / 2) = 6 * w + ((3 : ℤ) : ℂ) by push_cast; ring, h2, h6]
  have hc : cexp (π * I * ((1 : ℤ) : ℂ) / 12) ^ 3 * cexp (π * I * ((3 : ℤ) : ℂ) / 12) ^ 3 = -1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  linear_combination (η (2 * w) ^ 3 * η (6 * w) ^ 3) * hc

theorem im_mul_pos {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) : 0 < ((a : ℂ) * w).im := by
  simpa [Complex.im_ofReal_mul] using mul_pos ha hw

theorem eta_ne_zero_of_im {w : ℂ} (hw : 0 < w.im) : η w ≠ 0 := ModularForm.eta_ne_zero hw

/-- **`f₂(w + 1/4) = i Q(w)`**: the quarter shift of `f₂` is the eta quotient `Q`, whose
coefficients are `χ₋₄(n) bₙ`. -/
theorem f2C_add_quarter {w : ℂ} (hw : 0 < w.im) : f2C (w + 1 / 4) = I * qEta w := by
  have hpos : ∀ a : ℕ, 0 < a → η ((a : ℂ) * w) ≠ 0 := fun a ha ↦
    eta_ne_zero_of_im (by exact_mod_cast im_mul_pos (a := a) (by exact_mod_cast ha) hw)
  have hD : η (2 * w) * η (8 * w) * η (6 * w) * η (24 * w) ≠ 0 := by
    have := hpos 2 (by norm_num); have := hpos 8 (by norm_num)
    have := hpos 6 (by norm_num); have := hpos 24 (by norm_num)
    push_cast at *
    positivity
  have hA := eta_add_half (τ := 2 * w) (by exact_mod_cast im_mul_pos (a := 2) (by norm_num) hw)
  have hB := eta_add_half (τ := 6 * w) (by exact_mod_cast im_mul_pos (a := 6) (by norm_num) hw)
  rw [show (4 : ℂ) * (2 * w) = 8 * w by ring, show (2 : ℂ) * (2 * w) = 4 * w by ring] at hA
  rw [show (4 : ℂ) * (6 * w) = 24 * w by ring, show (2 : ℂ) * (6 * w) = 12 * w by ring] at hB
  have hc : cexp (π * I / 12) ^ 3 * cexp (π * I / 24) ^ 6 = I := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have key : (η (2 * w + 1 / 2) ^ 3 * (cexp (π * I / 12) * η (6 * w + 1 / 2)) ^ 3) *
      (η (2 * w) * η (8 * w) * η (6 * w) * η (24 * w)) ^ 3 =
      I * (η (4 * w) ^ 9 * η (12 * w) ^ 9) := by
    set P := η (2 * w + 1 / 2) * η (2 * w) * η (8 * w)
    set R := η (6 * w + 1 / 2) * η (6 * w) * η (24 * w)
    set A := cexp (π * I / 24) * η (4 * w) ^ 3
    set B := cexp (π * I / 24) * η (12 * w) ^ 3
    linear_combination cexp (π * I / 12) ^ 3 * (P ^ 2 + P * A + A ^ 2) * R ^ 3 * hA +
      cexp (π * I / 12) ^ 3 * A ^ 3 * (R ^ 2 + R * B + B ^ 2) * hB +
      η (4 * w) ^ 9 * η (12 * w) ^ 9 * hc
  rw [qEta_apply, f2C, show 2 * (w + 1 / 4) = 2 * w + 1 / 2 by ring,
    show 6 * (w + 1 / 4) = (6 * w + 1 / 2) + 1 by ring, TauCeti.ModularForm.eta_add_one,
    ← mul_assoc, ← key, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hD), mul_one]

/-- `f₂(w − 1/4) = −i Q(w)`. -/
theorem f2C_sub_quarter {w : ℂ} (hw : 0 < w.im) : f2C (w - 1 / 4) = -(I * qEta w) := by
  have h := f2C_add_half (w - 1 / 4)
  rw [show w - 1 / 4 + 1 / 2 = w + 1 / 4 by ring, f2C_add_quarter hw] at h
  linear_combination h

/-- `f₂(w − 1/2) = −f₂(w)`. -/
theorem f2C_sub_half (w : ℂ) : f2C (w - 1 / 2) = -f2C w := by
  have h := f2C_add_half (w - 1 / 2)
  rw [show w - 1 / 2 + 1 / 2 = w by ring] at h
  linear_combination h

/-- `f₂(w − 3/4) = i Q(w)`. -/
theorem f2C_sub_three_quarters {w : ℂ} (hw : 0 < w.im) : f2C (w - 3 / 4) = I * qEta w := by
  have h := f2C_add_one (w - 3 / 4)
  rw [show w - 3 / 4 + 1 = w + 1 / 4 by ring, f2C_add_quarter hw] at h
  exact h.symm

/-! ### `A₁f₂ = 2(f₂ + Q)` -/

theorem shiftAvg_three_term (f : ℍ → ℂ) (hf : ∀ (x : ℝ) (z : ℍ), f (x +ᵥ z) = f2C ((z : ℂ) + x))
    (j : ℕ) (z : ℍ) :
    cexp (2 * π * I * ((3 * j : ℕ) : ℂ) / 12) * f ((((-((3 * j : ℕ) : ℤ) : ℤ) : ℝ) / 12) +ᵥ z) =
      I ^ j * f2C ((z : ℂ) - (j : ℂ) / 4) := by
  have h1 : cexp (2 * π * I * ((3 * j : ℕ) : ℂ) / 12) = I ^ j := by
    rw [show I ^ j = cexp (π / 2 * I) ^ j by rw [Complex.exp_pi_div_two_mul_I],
      ← Complex.exp_natCast_mul]
    exact congrArg cexp (by push_cast; ring)
  have h2 : (z : ℂ) + ((((-((3 * j : ℕ) : ℤ) : ℤ) : ℝ) / 12 : ℝ) : ℂ) = (z : ℂ) - (j : ℂ) / 4 := by
    push_cast
    ring
  rw [hf, h1, h2]

/-- **`A₁f₂ = Σ_{j < 4} e(j/4) f₂(z − j/4) = 2(f₂ + Q)`.** -/
theorem shiftAvg_three_four (z : ℍ) :
    shiftAvg 3 4 eta26Form z = 2 * (f2C z + qEta z) := by
  simp only [shiftAvg, shiftAvg_three_term eta26Form eta26Form_vadd_eq, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num
  rw [f2C_sub_quarter z.im_pos, f2C_sub_half, f2C_sub_three_quarters z.im_pos]
  ring_nf
  rw [I_sq]
  ring

/-! ### The coefficients of `f₂` at even `n`, at `n ≡ 2 (3)` and at `3m` -/

/-- `f₂ = q·S(q²)`: `eta26Series = X · expand₂(P³ · expand₃(P)³)`. -/
theorem eta26Series_eq_expand :
    eta26Series = PowerSeries.X * PowerSeries.expand 2 two_ne_zero
      ((PowerSeries.pentagonalSeries ℤ) ^ 3 * (PowerSeries.expand 3 three_ne_zero (PowerSeries.pentagonalSeries ℤ)) ^ 3) := by
  have h6 : PowerSeries.expand 6 (by norm_num) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.expand 2 two_ne_zero (PowerSeries.expand 3 three_ne_zero (PowerSeries.pentagonalSeries ℤ)) :=
    PowerSeries.expand_mul 2 two_ne_zero 3 three_ne_zero _
  rw [eta26Series, h6, map_mul, map_pow, map_pow]

/-- **`f₂` lives on odd `n`.** -/
theorem coeff_eta26Series_of_even {n : ℕ} (hn : n % 2 = 0) : PowerSeries.coeff n eta26Series = 0 := by
  rw [eta26Series_eq_expand]
  rcases n with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega)]

/-- **`f₂` has no coefficient on `n ≡ 2 (3)`**: `a² + 3b² ≢ 2 (3)`. -/
theorem coeff_eta26Series_of_mod_three {n : ℕ} (hn : n % 3 = 2) :
    PowerSeries.coeff n eta26Series = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · exact coeff_eta26Series_of_even (Nat.even_iff.mp he)
  have hodd := Nat.odd_iff.mp ho
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h := two_mul_coeff_eta26_sq N (by omega)
  have hempty : ∑ v ∈ normBox3 (N + 1), (v.1 ^ 2 - 3 * v.2 ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [mem_normBox3] at hv
    exfalso
    have h3 := congrArg (Int.cast : ℤ → ZMod 3) hv
    push_cast at h3
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, add_zero] at h3
    have hN : ((N + 1 : ℕ) : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod, show (N + 1) % 3 = 2 by omega]
      rfl
    exact DualDropH.sq_mod_three_ne_two _ (h3.trans (by exact_mod_cast hN))
  rw [hempty] at h
  linarith

theorem three_dvd_fst_of_mem {m : ℕ} {v : ℤ × ℤ} (hv : v ∈ normBox3 (3 * m)) : (3 : ℤ) ∣ v.1 := by
  rw [mem_normBox3] at hv
  have h : (3 : ℤ) ∣ v.1 ^ 2 := ⟨m - v.2 ^ 2, by push_cast at hv; linarith⟩
  exact Int.prime_three.dvd_of_dvd_pow h

/-- Multiplication by `√−3`: `(a, b) ↦ (3b, a)` carries the points of norm `m` onto those of
norm `3m`, and multiplies `a² − 3b²` by `−3`. -/
theorem sum_normBox3_three_mul (m : ℕ) :
    ∑ v ∈ normBox3 (3 * m), (v.1 ^ 2 - 3 * v.2 ^ 2) =
      -3 * ∑ v ∈ normBox3 m, (v.1 ^ 2 - 3 * v.2 ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun v ↦ (v.2, v.1 / 3)) (fun v ↦ (3 * v.2, v.1)) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨k, hk⟩ := three_dvd_fst_of_mem hv
    have hv' := mem_normBox3.mp hv
    rw [hk] at hv'
    rw [mem_normBox3, hk, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast at hv'
    linarith
  · intro v hv
    have hv' := mem_normBox3.mp hv
    rw [mem_normBox3]
    push_cast
    linear_combination 3 * hv'
  · intro v hv
    obtain ⟨k, hk⟩ := three_dvd_fst_of_mem hv
    refine Prod.ext ?_ rfl
    simp only
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
  · intro v _
    refine Prod.ext rfl ?_
    simp only
    rw [Int.mul_ediv_cancel_left _ (by norm_num)]
  · intro v hv
    obtain ⟨k, hk⟩ := three_dvd_fst_of_mem hv
    simp only
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
    ring

/-- **`b_{3m} = −3 bₘ`**: `3` is ramified in `ℚ(√−3)` and `b₃ = −3`. -/
theorem coeff_eta26Series_three_mul (m : ℕ) :
    PowerSeries.coeff (3 * m) eta26Series = -3 * PowerSeries.coeff m eta26Series := by
  rcases Nat.even_or_odd m with he | ho
  · have hm := Nat.even_iff.mp he
    rw [coeff_eta26Series_of_even hm, coeff_eta26Series_of_even (n := 3 * m) (by omega)]
    ring
  have hm := Nat.odd_iff.mp ho
  obtain ⟨N, hN⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, 3 * m = M + 1 := ⟨3 * m - 1, by omega⟩
  have h1 := two_mul_coeff_eta26_sq N (by omega)
  have h2 := two_mul_coeff_eta26_sq M (by omega)
  rw [← hN] at h1
  rw [← hM, sum_normBox3_three_mul, ← h1] at h2
  linarith

/-! ### `q`-expansions of `f₂(dz + x)` -/

/-- The coefficients `bₙ` of `f₂`, in `ℂ`. -/
noncomputable def bC (n : ℕ) : ℂ := ((PowerSeries.coeff n eta26Series : ℤ) : ℂ)

theorem bC_of_even {n : ℕ} (hn : n % 2 = 0) : bC n = 0 := by
  rw [bC, coeff_eta26Series_of_even hn, Int.cast_zero]

theorem bC_of_mod_three {n : ℕ} (hn : n % 3 = 2) : bC n = 0 := by
  rw [bC, coeff_eta26Series_of_mod_three hn, Int.cast_zero]

theorem bC_three_mul (m : ℕ) : bC (3 * m) = -3 * bC m := by
  rw [bC, bC, coeff_eta26Series_three_mul]
  push_cast
  ring

/-- **`f₂(dz + x) = Σ_m b_m e(mx) q^{dm}`**, as a sum over `n = dm`. -/
theorem hasSum_f2C (d : ℕ) (hd : 0 < d) (x : ℝ) (z : ℍ) :
    HasSum (fun n : ℕ ↦ if d ∣ n then bC (n / d) * cexp (2 * π * I * x * ((n / d : ℕ) : ℂ)) *
      cexp (2 * π * I * z) ^ n else 0) (f2C (d * z + x)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let w : ℍ := ⟨d * z + x, by simpa [Complex.im_ofReal_mul] using mul_pos hdR z.im_pos⟩
  have hper := one_mem_strictPeriods_Gamma1_map 12
  have : Fact (IsCusp OnePoint.infty ((Gamma1 12).map (Matrix.SpecialLinearGroup.mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hper⟩
  have h := ModularForm.hasSum_qExpansion (f := eta26Form) one_pos hper w
  rw [eta26Form_eq_f2C] at h
  have hg : Function.Injective (fun m : ℕ ↦ d * m) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_left hd hab
  refine (hg.hasSum_iff fun n hn ↦ ?_).mp ?_
  · have hnd : ¬d ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    simp only [hnd, ↓reduceIte]
  · convert h using 1
    funext m
    simp only [Function.comp, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hd]
    rw [qExpansion_eta26Form_coeff, Function.Periodic.qParam, bC, mul_assoc]
    congr 1
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    change _ = (m : ℂ) * (2 * π * I * ((d : ℂ) * z + x) / ((1 : ℝ) : ℂ))
    push_cast
    ring

/-- `f₂(z + x) = Σ bₙ e(nx) qⁿ`. -/
theorem hasSum_f2C_add (x : ℝ) (z : ℍ) :
    HasSum (fun n : ℕ ↦ bC n * cexp (2 * π * I * x * (n : ℂ)) * cexp (2 * π * I * z) ^ n)
      (f2C (z + x)) := by
  have h := hasSum_f2C 1 one_pos x z
  simp only [one_dvd, ↓reduceIte, Nat.div_one, Nat.cast_one, one_mul] at h
  exact h

theorem exp_quarter_mul (n : ℕ) : cexp (2 * π * I * ((1 / 4 : ℝ) : ℂ) * (n : ℂ)) = I ^ n := by
  rw [show I ^ n = cexp (π / 2 * I) ^ n by rw [Complex.exp_pi_div_two_mul_I],
    ← Complex.exp_natCast_mul]
  exact congrArg cexp (by push_cast; ring)

theorem qEta_eq {w : ℂ} (hw : 0 < w.im) : qEta w = -I * f2C (w + 1 / 4) := by
  rw [f2C_add_quarter hw]
  linear_combination qEta w * I_sq

/-- **`Q = Σ χ₋₄(n) bₙ qⁿ`**, in the form `Q = −i Σ iⁿ bₙ qⁿ`. -/
theorem hasSum_qEta (z : ℍ) :
    HasSum (fun n : ℕ ↦ -I * (I ^ n * bC n) * cexp (2 * π * I * z) ^ n) (qEta z) := by
  rw [qEta_eq z.im_pos]
  have h := (hasSum_f2C_add (1 / 4) z).mul_left (-I)
  push_cast at h
  convert h using 1
  · funext n
    rw [← exp_quarter_mul n]
    push_cast
    ring

/-- `f₂(3z) = Σ b_m q^{3m}`. -/
theorem hasSum_f2C_three (z : ℍ) :
    HasSum (fun n : ℕ ↦ if 3 ∣ n then bC (n / 3) * cexp (2 * π * I * z) ^ n else 0)
      (f2C (3 * z)) := by
  have h := hasSum_f2C 3 (by norm_num) 0 z
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at h
  push_cast at h
  exact h

/-- `Q(3z) = −i Σ i^m b_m q^{3m}`. -/
theorem hasSum_qEta_three (z : ℍ) :
    HasSum (fun n : ℕ ↦ if 3 ∣ n then -I * (I ^ (n / 3) * bC (n / 3)) * cexp (2 * π * I * z) ^ n
      else 0) (qEta (3 * z)) := by
  have him : 0 < (3 * (z : ℂ)).im := by
    simpa using mul_pos (by norm_num : (0 : ℝ) < 3) z.im_pos
  rw [qEta_eq him]
  have h := (hasSum_f2C 3 (by norm_num) (1 / 4) z).mul_left (-I)
  push_cast at h
  convert h using 1
  funext n
  split_ifs
  · rw [← exp_quarter_mul (n / 3)]
    push_cast
    ring
  · ring

/-! ### `A₀f₂ = 6(f₂ + Q) + 18(f₂(3z) − Q(3z))` -/

/-- **The average `A₀f₂` is twelve times the part of `f₂` on `n ≡ 1 (12)`.** -/
theorem hasSum_shiftAvg_one_twelve (z : ℍ) :
    HasSum (fun n : ℕ ↦ (if n % 12 = 1 then 12 * bC n else 0) * cexp (2 * π * I * z) ^ n)
      (shiftAvg 1 12 eta26Form z) := by
  have hs := hasSum_sum (s := Finset.range 12) fun k _ ↦
    (hasSum_f2C_add (((-((1 * k : ℕ) : ℤ) : ℤ) : ℝ) / 12) z).mul_left
      (cexp (2 * π * I * ((1 * k : ℕ) : ℂ) / 12))
  simp only [shiftAvg, eta26Form_vadd_eq]
  convert hs using 1
  funext n
  have hterm : ∀ k ∈ Finset.range 12, cexp (2 * π * I * ((1 * k : ℕ) : ℂ) / 12) *
      (bC n * cexp (2 * π * I * ((((((-((1 * k : ℕ) : ℤ) : ℤ) : ℝ) / 12 : ℝ)) : ℂ)) * (n : ℂ)) *
        cexp (2 * π * I * z) ^ n) =
      bC n * cexp (2 * π * I * z) ^ n * cexp (2 * π * I * (k : ℂ) * ((1 - (n : ℤ) : ℤ) : ℂ) / 12) := by
    intro k _
    rw [show ∀ a b c d : ℂ, a * (b * c * d) = b * d * (a * c) by intros; ring, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, DualWeight.sum_exp_twelve]
  by_cases h : n % 12 = 1
  · have h' : (12 : ℤ) ∣ (1 - (n : ℤ)) := by omega
    simp only [h, h', ↓reduceIte]
    ring
  · have h' : ¬(12 : ℤ) ∣ (1 - (n : ℤ)) := by omega
    simp only [h, h', ↓reduceIte]
    ring

theorem I_pow_four_mul_add (k r : ℕ) : I ^ (4 * k + r) = I ^ r := by
  rw [pow_add, pow_mul, show I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num,
    one_pow, one_mul]

/-- The coefficient identity behind `A₀f₂ = 6(f₂ + Q) + 18(f₂(3z) − Q(3z))`. -/
theorem coeff_shiftAvg_one_twelve (n : ℕ) :
    (if n % 12 = 1 then 12 * bC n else 0) =
      6 * (bC n + -I * (I ^ n * bC n)) +
        18 * ((if 3 ∣ n then bC (n / 3) else 0) -
          (if 3 ∣ n then -I * (I ^ (n / 3) * bC (n / 3)) else 0)) := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨m, rfl⟩ := h3
    have h1 : ¬(3 * m) % 12 = 1 := by omega
    simp only [h1, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m (show 0 < 3 by norm_num),
      bC_three_mul]
    rcases Nat.even_or_odd m with he | ho
    · rw [bC_of_even (Nat.even_iff.mp he)]
      ring
    · have hI : I ^ (3 * m) = -I ^ m := by
        rw [show 3 * m = m + 2 * m by ring, pow_add, pow_mul, I_sq, Odd.neg_one_pow ho]
        ring
      rw [hI]
      ring
  · simp only [h3, ↓reduceIte]
    rcases Nat.even_or_odd n with he | ho
    · have h1 : ¬n % 12 = 1 := by have := Nat.even_iff.mp he; omega
      simp only [h1, ↓reduceIte, bC_of_even (Nat.even_iff.mp he)]
      ring
    have hodd := Nat.odd_iff.mp ho
    by_cases h32 : n % 3 = 2
    · have h1 : ¬n % 12 = 1 := by omega
      simp only [h1, ↓reduceIte, bC_of_mod_three h32]
      ring
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 4 * k + 1 ∨ n = 4 * k + 3 := ⟨n / 4, by omega⟩
    · have h1 : (4 * k + 1) % 12 = 1 := by omega
      simp only [h1, ↓reduceIte, I_pow_four_mul_add, pow_one]
      linear_combination (6 * bC (4 * k + 1)) * I_sq
    · have h1 : ¬(4 * k + 3) % 12 = 1 := by omega
      simp only [h1, ↓reduceIte, I_pow_four_mul_add]
      rw [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
      linear_combination (-6 * bC (4 * k + 3)) * I_sq

/-- **`A₀f₂ = Σ_{k < 12} e(k/12) f₂(z − k/12) = 6(f₂ + Q) + 18(f₂(3z) − Q(3z))`**: twelve times
the part of `f₂` on `n ≡ 1 (12)`, which is `(f₂ + Q)/2 − (b₃/2)(f₂(3z) − Q(3z))`, `b₃ = −3`. -/
theorem shiftAvg_one_twelve (z : ℍ) :
    shiftAvg 1 12 eta26Form z =
      6 * (f2C z + qEta z) + 18 * (f2C (3 * z) - qEta (3 * z)) := by
  have hF : HasSum (fun n : ℕ ↦ bC n * cexp (2 * π * I * z) ^ n) (f2C z) := by
    have h := hasSum_f2C_add 0 z
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero] at h
    exact h
  have h := ((hF.add (hasSum_qEta z)).mul_left 6).add
    (((hasSum_f2C_three z).sub (hasSum_qEta_three z)).mul_left 18)
  refine (hasSum_shiftAvg_one_twelve z).unique ?_
  convert h using 1
  funext n
  rw [coeff_shiftAvg_one_twelve n]
  split_ifs <;> ring

end TauTrack.S69.DualEtaIds
