module

public import Mathlib
public import TauTrack.CauchyDirichlet.IsogenyCycles

/-!
# The Hopf map on Gaussian pairs and the count of Pythagorean quadruples (S76 §1k)

A quaternion `γ = z + wj` with `z, w ∈ ℤ[i]` sends `i` to `γiγ̄ = h(z, w)`, a point of `ℤ³` with
`|h(z, w)| = N(z) + N(w) = N(γ)`. This file counts the fibres of `h`.

* `hopf z w = (N z − N w, 2 Im(zw), −2 Re(zw))`; `sumsq_hopf`: `|h(z, w)|² = (N z + N w)²`.
* `hopf_mul_star`: `h(zα, wᾱ) = N(α) h(z, w)`: the right action of `ℤ[i]`.
* `exists_coprime_hopf`: **every primitive `x` with `|x|² = m²` and `x₁` odd is `h(z₀, w₀)` with
  `z₀, w̄₀` coprime** (Pythagorean quadruples come from quaternions). The proof starts from the
  scaled solution `(m + x₁, −x₃ + x₂ i)`, which gives `2(m + x₁)x`, removes the Gaussian gcd of
  `z` and `w̄`, and bounds the leftover scale by Bézout: it divides `2`, and parity excludes `2`.
* `hopf_eq_smul_iff`: **the fibre over `c·h(z₀, w₀)` is `{(z₀α, w₀ᾱ) : N(α) = c}`** for coprime
  `z₀, w̄₀`.
* `card_fibre_lip`: **for `|x|² = n²` with `x₁` odd, exactly `r₂(c)` Lipschitz quaternions `γ`
  have `γiγ̄ = x`**, where `c` is the content of `x`.
* `card_hfib`: **the same count over the Hurwitz quaternions, for every `x` with `|x|² = n²`**.
  Over a point with `x₁` odd every Hurwitz quaternion is Lipschitz (`card_hfib_of_odd`, a count
  mod `8`); left multiplication by `ω = (1 + i + j + k)/2` cycles the coordinates
  (`card_hfib_cyc`); for even points, `γ ↦ (1 − i)γ/2` halves the norm (`card_hfib_even`) and
  `r₂(2c) = r₂(c)` (`r₂_two_mul`).
* `sum_hur_hopf`: **`∑_{N(γ) = n} F(γiγ̄) = ∑_{|x|² = n²} r₂(c(x)) F(x)`** for every `F`.

Hurwitz quaternions are kept in doubled coordinates `V = 2γ ∈ ℤ⁴`, all of one parity (`hur n`).

Classical: Euler and Lebesgue for the parametrisation of `a² + b² + c² = d²`; Hurwitz (1919) and
Pall (1940) for counting quaternions by `γiγ̄`; Venkov (1929). No novelty is claimed.
-/

@[expose] public section

open Finset Zsqrtd

namespace TauTrack.Braiding.HopfCount

/-! ### The Hopf map -/

/-- **The Hopf map** `ℤ[i]² → ℤ³`: for `γ = z + wj`,
`γiγ̄ = (N z − N w) i + 2 Im(zw) j − 2 Re(zw) k`. -/
def hopf (z w : GaussianInt) : Fin 3 → ℤ :=
  ![z.norm - w.norm, 2 * (z * w).im, -2 * (z * w).re]

theorem norm_gauss (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [norm_def]; ring

theorem hopf_zero (z w : GaussianInt) : hopf z w 0 = z.norm - w.norm := rfl
theorem hopf_one (z w : GaussianInt) : hopf z w 1 = 2 * (z * w).im := rfl
theorem hopf_two (z w : GaussianInt) : hopf z w 2 = -2 * (z * w).re := rfl

/-- `|h(z, w)|² = (N z + N w)²`. -/
theorem sumsq_hopf (z w : GaussianInt) :
    hopf z w 0 ^ 2 + hopf z w 1 ^ 2 + hopf z w 2 ^ 2 = (z.norm + w.norm) ^ 2 := by
  simp only [hopf_zero, hopf_one, hopf_two, norm_gauss, re_mul, im_mul]
  ring

/-- **The right action of `ℤ[i]`**: `h(zα, wᾱ) = N(α)·h(z, w)`. -/
theorem hopf_mul_star (z w α : GaussianInt) :
    hopf (z * α) (w * star α) = α.norm • hopf z w := by
  funext i
  fin_cases i <;>
    simp [hopf, norm_gauss, re_mul, im_mul, re_star, im_star] <;> ring

theorem norm_nonneg' (z : GaussianInt) : 0 ≤ z.norm := by rw [norm_gauss]; positivity

theorem norm_star' (z : GaussianInt) : (star z).norm = z.norm := by
  simp [norm_gauss, re_star, im_star]

theorem norm_ne_zero' {z : GaussianInt} (hz : z ≠ 0) : z.norm ≠ 0 :=
  fun h ↦ hz ((norm_eq_zero_iff (by norm_num : (-1 : ℤ) < 0) z).mp h)

/-! ### Primitive points: existence -/

/-- If `a` is odd and `a² + b² + c² = m²` then `m` is odd. -/
theorem odd_of_sumsq {a b c m : ℤ} (ha : Odd a) (h : a ^ 2 + b ^ 2 + c ^ 2 = m ^ 2) : Odd m := by
  rcases Int.even_or_odd m with ⟨t, rfl⟩ | hm
  · exfalso
    obtain ⟨s, rfl⟩ := ha
    have h4 := congrArg (Int.cast : ℤ → ZMod 4) h
    push_cast at h4
    generalize (s : ZMod 4) = S at h4
    generalize (b : ZMod 4) = B at h4
    generalize (c : ZMod 4) = C at h4
    generalize (t : ZMod 4) = T at h4
    revert S B C T
    decide
  · exact hm

/-- If `N y = C x` with `N > 0` and `x` primitive, then `N ∣ C`. -/
theorem dvd_of_smul_eq {N C : ℤ} (hN : 0 < N) {x y : Fin 3 → ℤ}
    (hprim : ∀ k : ℤ, k ∣ x 0 → k ∣ x 1 → k ∣ x 2 → IsUnit k) (h : N • y = C • x) : N ∣ C := by
  set g := GCDMonoid.gcd C N with hgdef
  have hcop : IsCoprime (C / g) (N / g) := isCoprime_div_gcd_div_gcd hN.ne'
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hN.ne'
  have hgnn : 0 ≤ g := by rw [hgdef, ← Int.coe_gcd]; positivity
  have hNd : N = g * (N / g) := (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right C N)).symm
  have hCd : C = g * (C / g) := (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left C N)).symm
  have hx : ∀ i, N / g ∣ x i := fun i ↦ by
    have hi := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    have e : N / g * y i = C / g * x i := by
      apply mul_left_cancel₀ hg0
      rw [← mul_assoc, ← mul_assoc, ← hNd, ← hCd, hi]
    exact hcop.symm.dvd_of_dvd_mul_left ⟨y i, e.symm⟩
  rcases Int.isUnit_iff.mp (hprim _ (hx 0) (hx 1) (hx 2)) with h1 | h1
  · rw [hNd, h1, mul_one]
    exact gcd_dvd_left C N
  · exfalso
    rw [h1] at hNd
    linarith

/-- **Pythagorean quadruples come from quaternions.** A primitive `x ∈ ℤ³` with `|x|² = m²` and
`x₁` odd is `h(z₀, w₀)` with `z₀` and `w̄₀` coprime. -/
theorem exists_coprime_hopf {x : Fin 3 → ℤ} {m : ℤ} (hm : 0 ≤ m)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = m ^ 2) (hodd : Odd (x 0))
    (hprim : ∀ k : ℤ, k ∣ x 0 → k ∣ x 1 → k ∣ x 2 → IsUnit k) :
    ∃ z w : GaussianInt, IsCoprime z (star w) ∧ hopf z w = x := by
  have hmodd : Odd m := odd_of_sumsq hodd hx
  have hsq : x 0 ^ 2 ≤ m ^ 2 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hle := abs_le_of_sq_le_sq' hsq hm
  rcases eq_or_ne (m + x 0) 0 with h0 | h0
  · have h12 : x 1 = 0 ∧ x 2 = 0 := by
      constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have hm1 : m = 1 := by
      have hu := hprim m ⟨-1, by linarith⟩ ⟨0, by rw [h12.1]; ring⟩ ⟨0, by rw [h12.2]; ring⟩
      rcases Int.isUnit_iff.mp hu with h | h
      · exact h
      · omega
    refine ⟨0, 1, by simpa using isCoprime_one_right, ?_⟩
    funext i
    fin_cases i <;> simp [hopf, norm_gauss] <;> omega
  have hpos : 0 < m + x 0 := lt_of_le_of_ne (by linarith [hle.1]) h0.symm
  set z₁ : GaussianInt := ⟨m + x 0, 0⟩ with hz₁
  set w₁ : GaussianInt := ⟨-x 2, x 1⟩ with hw₁
  have h₁ : hopf z₁ w₁ = (2 * (m + x 0)) • x := by
    funext i
    fin_cases i <;> simp [hopf, norm_gauss, re_mul, im_mul, z₁, w₁]
    · linear_combination -hx
    · ring
    · ring
  set d := EuclideanDomain.gcd z₁ (star w₁) with hd
  have hd0 : d ≠ 0 := by
    rw [hd, Ne, EuclideanDomain.gcd_eq_zero_iff]
    rintro ⟨h, -⟩
    have := congrArg Zsqrtd.re h
    simp [z₁] at this
    omega
  obtain ⟨z₀, hz⟩ := EuclideanDomain.gcd_dvd_left z₁ (star w₁)
  obtain ⟨w₀', hw⟩ := EuclideanDomain.gcd_dvd_right z₁ (star w₁)
  have hcop : IsCoprime z₀ w₀' := by
    have hb := EuclideanDomain.gcd_eq_gcd_ab z₁ (star w₁)
    refine ⟨EuclideanDomain.gcdA z₁ (star w₁), EuclideanDomain.gcdB z₁ (star w₁), ?_⟩
    apply mul_left_cancel₀ hd0
    rw [← hd] at hb hz hw
    linear_combination (-1 : GaussianInt) * hb - EuclideanDomain.gcdA z₁ (star w₁) * hz -
      EuclideanDomain.gcdB z₁ (star w₁) * hw
  set w₀ := star w₀' with hw₀
  have hw1 : w₁ = w₀ * star d := by
    have := congrArg star hw
    rw [star_star, star_mul] at this
    rw [this, hw₀]
  have hz1 : z₁ = z₀ * d := by rw [← hd] at hz; rw [hz, mul_comm]
  set y := hopf z₀ w₀ with hy
  set N := d.norm with hNdef
  have hN : 0 < N := lt_of_le_of_ne (norm_nonneg' d) (norm_ne_zero' hd0).symm
  have hNy : N • y = (2 * (m + x 0)) • x := by
    rw [← h₁, hz1, hw1, hopf_mul_star]
  obtain ⟨r, hr⟩ := dvd_of_smul_eq hN hprim hNy
  have hyr : y = r • x := by
    funext i
    have hi := congrFun hNy i
    simp only [Pi.smul_apply, smul_eq_mul, hr] at hi ⊢
    exact mul_left_cancel₀ hN.ne' (by linear_combination hi)
  have hr0 : 0 < r := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hy0 : z₀.norm - w₀.norm = r * x 0 := by
    have := congrFun hyr 0; simpa [y, hopf] using this
  have hy1 : 2 * (z₀ * w₀).im = r * x 1 := by
    have := congrFun hyr 1; simpa [y, hopf] using this
  have hy2 : -2 * (z₀ * w₀).re = r * x 2 := by
    have := congrFun hyr 2; simpa [y, hopf] using this
  have hsum : z₀.norm + w₀.norm = r * m := by
    have hs := sumsq_hopf z₀ w₀
    rw [show hopf z₀ w₀ 0 = r * x 0 from hy0, show hopf z₀ w₀ 1 = r * x 1 from hy1,
      show hopf z₀ w₀ 2 = r * x 2 from hy2] at hs
    have hs' : (z₀.norm + w₀.norm) ^ 2 = (r * m) ^ 2 := by linear_combination -hs + r ^ 2 * hx
    exact (pow_left_inj₀ (by linarith [norm_nonneg' z₀, norm_nonneg' w₀]) (by positivity)
      two_ne_zero).mp hs'
  obtain ⟨u, v, huv⟩ := hcop
  have key : (u * z₀ + v * star w₀).norm = u.norm * z₀.norm +
      2 * ((u * star v).re * (z₀ * w₀).re - (u * star v).im * (z₀ * w₀).im) +
        v.norm * w₀.norm := by
    simp only [norm_gauss, re_add, im_add, re_mul, im_mul, re_star, im_star]
    ring
  have key1 : (1 : ℤ) = u.norm * z₀.norm +
      2 * ((u * star v).re * (z₀ * w₀).re - (u * star v).im * (z₀ * w₀).im) +
        v.norm * w₀.norm := by
    have e : u * z₀ + v * star w₀ = 1 := by rw [hw₀, star_star]; exact huv
    rw [← key, e, Zsqrtd.norm_one]
  have h2 : 2 = r * (u.norm * (m + x 0) + v.norm * (m - x 0) -
      2 * (u * star v).re * x 2 - 2 * (u * star v).im * x 1) := by
    linear_combination 2 * key1 + u.norm * (hy0 + hsum) + v.norm * (hsum - hy0) +
      -(2 * (u * star v).re) * hy2 - (2 * (u * star v).im) * hy1
  have hr2 : r ≤ 2 := Int.le_of_dvd two_pos ⟨_, h2⟩
  have hr1 : r = 1 := by
    rcases (show r = 1 ∨ r = 2 by omega) with h | h
    · exact h
    · exfalso
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hmodd
      have : 2 * (2 * (u.norm * (a + b + 1) + v.norm * (b - a) -
          (u * star v).re * x 2 - (u * star v).im * x 1)) = 2 := by
        rw [h] at h2
        linear_combination -h2 - (2 * u.norm + 2 * v.norm) * hb - (2 * u.norm - 2 * v.norm) * ha
      generalize (u.norm * (a + b + 1) + v.norm * (b - a) - (u * star v).re * x 2 -
        (u * star v).im * x 1) = t at this
      omega
  refine ⟨z₀, w₀, by rw [hw₀, star_star]; exact ⟨u, v, huv⟩, ?_⟩
  rw [← hy, hyr, hr1, one_smul]

/-! ### The fibres -/

/-- **The fibre over `c·h(z₀, w₀)`** for coprime `z₀, w̄₀` is `{(z₀α, w₀ᾱ) : N(α) = c}`. -/
theorem hopf_eq_smul_iff {z₀ w₀ : GaussianInt} (hcop : IsCoprime z₀ (star w₀))
    (hne : 0 < z₀.norm + w₀.norm) {c : ℤ} (hc : 0 ≤ c) {z w : GaussianInt} :
    hopf z w = c • hopf z₀ w₀ ↔ ∃ α : GaussianInt, α.norm = c ∧ z = z₀ * α ∧ w = w₀ * star α := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [hopf, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
    have hzw : z * w = (c : GaussianInt) * (z₀ * w₀) := by
      ext
      · simp only [re_mul, im_mul, re_intCast, im_intCast] at h2 ⊢; linarith
      · simp only [re_mul, im_mul, re_intCast, im_intCast] at h1 ⊢; linarith
    have hs : z.norm + w.norm = c * (z₀.norm + w₀.norm) := by
      have e1 := sumsq_hopf z w
      have e2 := sumsq_hopf z₀ w₀
      rw [h] at e1
      simp only [Pi.smul_apply, smul_eq_mul] at e1
      have e3 : (z.norm + w.norm) ^ 2 = (c * (z₀.norm + w₀.norm)) ^ 2 := by
        linear_combination -e1 + c ^ 2 * e2
      exact (pow_left_inj₀ (by linarith [norm_nonneg' z, norm_nonneg' w])
        (by nlinarith [norm_nonneg' z₀, norm_nonneg' w₀]) two_ne_zero).mp e3
    have hNz : z.norm = c * z₀.norm := by linarith
    have hNw : w.norm = c * w₀.norm := by linarith
    have hNz' : z * star z = c * (z₀ * star z₀) := by
      rw [← norm_eq_mul_conj, ← norm_eq_mul_conj, hNz]; push_cast; ring
    have hNw' : w * star w = c * (w₀ * star w₀) := by
      rw [← norm_eq_mul_conj, ← norm_eq_mul_conj, hNw]; push_cast; ring
    have hzw' : star z * star w = c * (star z₀ * star w₀) := by
      have := congrArg star hzw
      simp only [star_mul, star_intCast] at this
      linear_combination this
    have hD : z₀ * star w = star w₀ * z := by
      have hsq : (z₀ * star w - star w₀ * z) * star (z₀ * star w - star w₀ * z) = 0 := by
        simp only [star_sub, star_mul, star_star]
        linear_combination (z₀ * star z₀) * hNw' - (z₀ * w₀) * hzw' -
          (star w₀ * star z₀) * hzw + (star w₀ * w₀) * hNz'
      rw [← norm_eq_mul_conj] at hsq
      have h0' : (z₀ * star w - star w₀ * z).norm = 0 := by exact_mod_cast hsq
      exact sub_eq_zero.mp ((norm_eq_zero_iff (by norm_num : (-1 : ℤ) < 0) _).mp h0')
    obtain ⟨u, v, huv⟩ := hcop
    set α := u * z + v * star w
    have hz : z = z₀ * α := by linear_combination (-z) * huv - v * hD
    have hw' : star w = star w₀ * α := by linear_combination (-star w) * huv + u * hD
    have hw : w = w₀ * star α := by
      have := congrArg star hw'
      rw [star_star, star_mul, star_star, mul_comm] at this
      exact this
    refine ⟨α, ?_, hz, hw⟩
    have e1 : z.norm = z₀.norm * α.norm := by rw [hz, Zsqrtd.norm_mul]
    have e2 : w.norm = w₀.norm * α.norm := by rw [hw, Zsqrtd.norm_mul, norm_star']
    have : (z₀.norm + w₀.norm) * (α.norm - c) = 0 := by linear_combination -e1 - e2 + hNz + hNw
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne.ne'
    · linarith
  · rintro ⟨α, hα, rfl, rfl⟩
    rw [hopf_mul_star, hα]

/-! ### Counting Lipschitz quaternions -/

/-- The Lipschitz quaternions `(a, b, c, d) = a + bi + cj + dk` of norm `n`. -/
def lip (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ ↦ Icc (-(n : ℤ)) n).filter fun v ↦ ∑ i, v i ^ 2 = n

/-- `z = a + bi` of `γ = z + wj`. -/
def gz (v : Fin 4 → ℤ) : GaussianInt := ⟨v 0, v 1⟩

/-- `w = c + di` of `γ = z + wj`. -/
def gw (v : Fin 4 → ℤ) : GaussianInt := ⟨v 2, v 3⟩

/-- The quaternion `z + wj` as a vector. -/
def vec (z w : GaussianInt) : Fin 4 → ℤ := ![z.re, z.im, w.re, w.im]

/-- `γiγ̄` of a Lipschitz quaternion. -/
def hopfV (v : Fin 4 → ℤ) : Fin 3 → ℤ := hopf (gz v) (gw v)

@[simp] theorem gz_vec (z w : GaussianInt) : gz (vec z w) = z := by ext <;> rfl
@[simp] theorem gw_vec (z w : GaussianInt) : gw (vec z w) = w := by ext <;> rfl
theorem vec_gz_gw (v : Fin 4 → ℤ) : vec (gz v) (gw v) = v := by
  funext i; fin_cases i <;> rfl

theorem sum_sq_vec (z w : GaussianInt) : ∑ i, vec z w i ^ 2 = z.norm + w.norm := by
  simp [vec, Fin.sum_univ_four, norm_gauss]; ring

theorem sq_le_of_sum_sq {ι : Type*} [Fintype ι] {v : ι → ℤ} {n : ℤ}
    (h : ∑ i, v i ^ 2 = n) (i : ι) : -n ≤ v i ∧ v i ≤ n := by
  have hi : v i ^ 2 ≤ n := h ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (mem_univ i)
  constructor <;> nlinarith [Int.le_self_sq (v i), Int.le_self_sq (-v i), sq_nonneg (v i)]

theorem mem_lip {n : ℕ} {v : Fin 4 → ℤ} : v ∈ lip n ↔ ∑ i, v i ^ 2 = n := by
  simp only [lip, mem_filter, Fintype.mem_piFinset, mem_Icc, and_iff_right_iff_imp]
  exact fun h i ↦ sq_le_of_sum_sq h i

/-- The points `x ∈ ℤ³` with `|x|² = m`. -/
def shell3 (m : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ ↦ Icc (-(m : ℤ)) m).filter fun x ↦ ∑ i, x i ^ 2 = m

theorem mem_shell3 {m : ℕ} {x : Fin 3 → ℤ} : x ∈ shell3 m ↔ ∑ i, x i ^ 2 = m := by
  simp only [shell3, mem_filter, Fintype.mem_piFinset, mem_Icc, and_iff_right_iff_imp]
  exact fun h i ↦ sq_le_of_sum_sq h i

/-- The content `gcd(x₁, x₂, x₃)` of `x ∈ ℤ³`. -/
def content (x : Fin 3 → ℤ) : ℕ := Int.gcd (x 0) (Int.gcd (x 1) (x 2))

theorem content_dvd (x : Fin 3 → ℤ) (i : Fin 3) : (content x : ℤ) ∣ x i := by
  fin_cases i
  · exact Int.gcd_dvd_left _ _
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)

theorem dvd_content {x : Fin 3 → ℤ} {k : ℤ} (h : ∀ i, k ∣ x i) : k ∣ (content x : ℤ) := by
  unfold content
  exact Int.dvd_coe_gcd (h 0) (Int.dvd_coe_gcd (h 1) (h 2))

/-- **The Lipschitz quaternions over a point.** For `x ∈ ℤ³` with `|x|² = n²` and `x₁` odd,
exactly `r₂(c)` Lipschitz quaternions `γ` of norm `n` have `γiγ̄ = x`, `c` the content of `x`. -/
theorem card_fibre_lip {n : ℕ} {x : Fin 3 → ℤ} (hx : ∑ i, x i ^ 2 = (n : ℤ) ^ 2)
    (hodd : Odd (x 0)) : ((lip n).filter fun v ↦ hopfV v = x).card = S48.r₂ (content x) := by
  set c := content x with hcdef
  have hc : 0 < c := Int.gcd_pos_of_ne_zero_left _ (fun h ↦ by rw [h] at hodd; simp at hodd)
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  set x₀ : Fin 3 → ℤ := fun i ↦ x i / c with hx₀
  have hxx : x = (c : ℤ) • x₀ := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, x₀]
    exact (Int.mul_ediv_cancel' (content_dvd x i)).symm
  have hprim : ∀ k : ℤ, k ∣ x₀ 0 → k ∣ x₀ 1 → k ∣ x₀ 2 → IsUnit k := by
    intro k h0 h1 h2
    have hk : k * c ∣ (c : ℤ) := by
      refine dvd_content fun i ↦ ?_
      rw [hxx]
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm (c : ℤ)]
      fin_cases i
      · exact mul_dvd_mul_right h0 _
      · exact mul_dvd_mul_right h1 _
      · exact mul_dvd_mul_right h2 _
    obtain ⟨t, ht⟩ := hk
    have : k * t = 1 := mul_left_cancel₀ hc0 (by linear_combination -ht)
    exact IsUnit.of_mul_eq_one t this
  have hsx : ∑ i, x i ^ 2 = (c : ℤ) ^ 2 * ∑ i, x₀ i ^ 2 := by
    rw [hxx, Finset.mul_sum]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  have hcn : (c : ℤ) ∣ n := by
    have : (c : ℤ) ^ 2 ∣ (n : ℤ) ^ 2 := ⟨_, hx ▸ hsx⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
  obtain ⟨m, hm⟩ := hcn
  have hm0 : 0 ≤ m := by
    rcases lt_or_ge m 0 with h | h
    · nlinarith [show (0 : ℤ) < c by exact_mod_cast hc, show (0 : ℤ) ≤ n by positivity]
    · exact h
  have hx₀m : x₀ 0 ^ 2 + x₀ 1 ^ 2 + x₀ 2 ^ 2 = m ^ 2 := by
    have : (c : ℤ) ^ 2 * ∑ i, x₀ i ^ 2 = (c : ℤ) ^ 2 * m ^ 2 := by
      rw [← hsx, hx, hm]; ring
    rw [← Fin.sum_univ_three (fun i ↦ x₀ i ^ 2)]
    exact mul_left_cancel₀ (pow_ne_zero 2 hc0) this
  have hodd₀ : Odd (x₀ 0) := by
    have : x 0 = c * x₀ 0 := by simpa using congrFun hxx 0
    rw [this] at hodd
    exact (Int.odd_mul.mp hodd).2
  obtain ⟨z₀, w₀, hcop, hh⟩ := exists_coprime_hopf hm0 hx₀m hodd₀ hprim
  have hne : z₀.norm + w₀.norm = m := by
    have e := sumsq_hopf z₀ w₀
    rw [hh, hx₀m] at e
    exact (pow_left_inj₀ (by linarith [norm_nonneg' z₀, norm_nonneg' w₀]) hm0
      two_ne_zero).mp e.symm
  have hmpos : 0 < m := by
    rcases eq_or_lt_of_le hm0 with h | h
    · exfalso
      rw [← h] at hx₀m
      have : x₀ 0 = 0 := by nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1), sq_nonneg (x₀ 2)]
      rw [this] at hodd₀
      simp at hodd₀
    · exact h
  have hfib : ∀ z w, hopf z w = x ↔ ∃ α : GaussianInt, α.norm = c ∧ z = z₀ * α ∧
      w = w₀ * star α := by
    intro z w
    rw [hxx, ← hh]
    exact hopf_eq_smul_iff hcop (by linarith) (by positivity)
  symm
  refine Finset.card_bij (fun p _ ↦ vec (z₀ * ⟨p.1, p.2⟩) (w₀ * star ⟨p.1, p.2⟩)) ?_ ?_ ?_
  · intro p hp
    rw [S48.mem_gaussNorm] at hp
    have hα : (⟨p.1, p.2⟩ : GaussianInt).norm = c := by rw [norm_gauss]; exact hp
    rw [mem_filter, mem_lip, sum_sq_vec, Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_star', hα]
    refine ⟨?_, ?_⟩
    · rw [hm]; linear_combination (c : ℤ) * hne
    · simp only [hopfV, gz_vec, gw_vec]
      exact (hfib _ _).mpr ⟨_, hα, rfl, rfl⟩
  · intro p hp q hq hpq
    have h1 := congrArg gz hpq
    have h2 := congrArg gw hpq
    simp only [gz_vec, gw_vec] at h1 h2
    have hα : (⟨p.1, p.2⟩ : GaussianInt) = ⟨q.1, q.2⟩ := by
      rcases eq_or_ne z₀ 0 with hz | hz
      · have hw : w₀ ≠ 0 := by
          rintro rfl; rw [hz] at hne; simp at hne; omega
        exact star_injective (mul_left_cancel₀ hw h2)
      · exact mul_left_cancel₀ hz h1
    have := congrArg (fun α : GaussianInt ↦ (α.re, α.im)) hα
    simpa using this
  · intro v hv
    rw [mem_filter, mem_lip] at hv
    obtain ⟨α, hα, hz, hw⟩ := (hfib _ _).mp hv.2
    refine ⟨(α.re, α.im), ?_, ?_⟩
    · rw [S48.mem_gaussNorm, ← norm_gauss, hα]
    · simp only
      rw [← vec_gz_gw v, hz, hw]

/-! ### Hurwitz quaternions -/

theorem sq_emod_two' (a : ℤ) : a ^ 2 % 2 = a % 2 := by
  rw [pow_two, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one a with h | h <;> rw [h] <;> norm_num

theorem sq_emod_eight_of_odd {a : ℤ} (h : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  have : (2 * k + 1) ^ 2 = 8 * m + 1 := by linear_combination 4 * hm
  omega

theorem hopfV_apply (v : Fin 4 → ℤ) : hopfV v = ![v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2,
    2 * (v 0 * v 3 + v 1 * v 2), -2 * (v 0 * v 2 - v 1 * v 3)] := by
  funext i
  fin_cases i <;> simp [hopfV, hopf, gz, gw, norm_gauss, re_mul, im_mul] <;> ring

theorem hopfV_two_smul (v : Fin 4 → ℤ) : hopfV ((2 : ℤ) • v) = (4 : ℤ) • hopfV v := by
  rw [hopfV_apply, hopfV_apply]
  funext i
  fin_cases i <;> simp <;> ring

/-- Doubled coordinates `2γ` of the Hurwitz quaternions `γ` of norm `n`: integer vectors whose
coordinates all have one parity. -/
def hur (n : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun _ ↦ Icc (-(4 * n : ℤ)) (4 * n)).filter fun V ↦
    V 0 % 2 = V 1 % 2 ∧ V 1 % 2 = V 2 % 2 ∧ V 2 % 2 = V 3 % 2 ∧ ∑ i, V i ^ 2 = 4 * (n : ℤ)

theorem mem_hur {n : ℕ} {V : Fin 4 → ℤ} : V ∈ hur n ↔
    (V 0 % 2 = V 1 % 2 ∧ V 1 % 2 = V 2 % 2 ∧ V 2 % 2 = V 3 % 2) ∧
      ∑ i, V i ^ 2 = 4 * (n : ℤ) := by
  simp only [hur, mem_filter, Fintype.mem_piFinset, mem_Icc, and_assoc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ sq_le_of_sum_sq h.2.2.2 i, h⟩⟩

/-- The Hurwitz quaternions `γ` of norm `n` with `γiγ̄ = x`, in doubled coordinates. -/
def hfib (n : ℕ) (x : Fin 3 → ℤ) : Finset (Fin 4 → ℤ) :=
  (hur n).filter fun V ↦ hopfV V = (4 : ℤ) • x

theorem mem_hfib {n : ℕ} {x : Fin 3 → ℤ} {V : Fin 4 → ℤ} : V ∈ hfib n x ↔
    (V 0 % 2 = V 1 % 2 ∧ V 1 % 2 = V 2 % 2 ∧ V 2 % 2 = V 3 % 2) ∧
      ∑ i, V i ^ 2 = 4 * (n : ℤ) ∧ hopfV V = (4 : ℤ) • x := by
  rw [hfib, mem_filter, mem_hur, and_assoc]

/-- The cyclic permutation `i → j → k → i` (conjugation by `ω = (1 + i + j + k)/2`). -/
def cyc (x : Fin 3 → ℤ) : Fin 3 → ℤ := ![x 2, x 0, x 1]

/-- Its inverse. -/
def cycInv (x : Fin 3 → ℤ) : Fin 3 → ℤ := ![x 1, x 2, x 0]

/-- Left multiplication by `1 + i + j + k`. -/
def qOmega (V : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![V 0 - V 1 - V 2 - V 3, V 0 + V 1 - V 2 + V 3, V 0 + V 1 + V 2 - V 3, V 0 - V 1 + V 2 + V 3]

/-- Left multiplication by `1 − i − j − k`. -/
def qOmegaBar (V : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![V 0 + V 1 + V 2 + V 3, -V 0 + V 1 + V 2 - V 3, -V 0 - V 1 + V 2 + V 3, -V 0 + V 1 - V 2 + V 3]

/-- Left multiplication by `ω`, in doubled coordinates. -/
def hOmega (V : Fin 4 → ℤ) : Fin 4 → ℤ := fun i ↦ qOmega V i / 2

/-- Left multiplication by `ω̄`, in doubled coordinates. -/
def hOmegaBar (V : Fin 4 → ℤ) : Fin 4 → ℤ := fun i ↦ qOmegaBar V i / 2

theorem hopfV_qOmega (V : Fin 4 → ℤ) : hopfV (qOmega V) = (4 : ℤ) • cyc (hopfV V) := by
  rw [hopfV_apply, hopfV_apply]
  funext i
  fin_cases i <;> simp [qOmega, cyc] <;> ring

theorem hopfV_qOmegaBar (V : Fin 4 → ℤ) : hopfV (qOmegaBar V) = (4 : ℤ) • cycInv (hopfV V) := by
  rw [hopfV_apply, hopfV_apply]
  funext i
  fin_cases i <;> simp [qOmegaBar, cycInv] <;> ring

theorem sumsq_qOmega (V : Fin 4 → ℤ) : ∑ i, qOmega V i ^ 2 = 4 * ∑ i, V i ^ 2 := by
  simp [qOmega, Fin.sum_univ_four]; ring

theorem sumsq_qOmegaBar (V : Fin 4 → ℤ) : ∑ i, qOmegaBar V i ^ 2 = 4 * ∑ i, V i ^ 2 := by
  simp [qOmegaBar, Fin.sum_univ_four]; ring

/-- If `2W = U` then `hopfV W = hopfV U / 4` and `|W|² = |U|²/4`. -/
theorem hopfV_of_two_smul {U W : Fin 4 → ℤ} (h : (2 : ℤ) • W = U) {y : Fin 3 → ℤ}
    (hU : hopfV U = (4 : ℤ) • y) : hopfV W = y := by
  rw [← h, hopfV_two_smul] at hU
  funext i
  have := congrFun hU i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  omega

theorem sumsq_of_two_smul {U W : Fin 4 → ℤ} (h : (2 : ℤ) • W = U) :
    4 * ∑ i, W i ^ 2 = ∑ i, U i ^ 2 := by
  rw [← h]; simp [Fin.sum_univ_four]; ring

theorem two_smul_hOmega {V : Fin 4 → ℤ}
    (hp : V 0 % 2 = V 1 % 2 ∧ V 1 % 2 = V 2 % 2 ∧ V 2 % 2 = V 3 % 2) :
    (2 : ℤ) • hOmega V = qOmega V := by
  funext i
  fin_cases i <;> simp [hOmega, qOmega] <;> omega

theorem two_smul_hOmegaBar {V : Fin 4 → ℤ}
    (hp : V 0 % 2 = V 1 % 2 ∧ V 1 % 2 = V 2 % 2 ∧ V 2 % 2 = V 3 % 2) :
    (2 : ℤ) • hOmegaBar V = qOmegaBar V := by
  funext i
  fin_cases i <;> simp [hOmegaBar, qOmegaBar] <;> omega

/-- **Left multiplication by `ω` permutes the Hurwitz quaternions over the cyclic image.** -/
theorem card_hfib_cyc (n : ℕ) (x : Fin 3 → ℤ) : (hfib n (cyc x)).card = (hfib n x).card := by
  symm
  refine card_nbij' hOmega hOmegaBar (fun V hV ↦ ?_) (fun W hW ↦ ?_) (fun V hV ↦ ?_)
    (fun W hW ↦ ?_)
  · rw [mem_coe, mem_hfib] at hV ⊢
    obtain ⟨hp, hs, hh⟩ := hV
    have h2 := two_smul_hOmega hp
    refine ⟨?_, ?_, ?_⟩
    · simp only [hOmega, qOmega, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      omega
    · have := sumsq_of_two_smul h2
      rw [sumsq_qOmega, hs] at this
      linarith
    · refine hopfV_of_two_smul h2 ?_
      rw [hopfV_qOmega, hh]
      funext i; fin_cases i <;> simp [cyc]
  · rw [mem_coe, mem_hfib] at hW ⊢
    obtain ⟨hp, hs, hh⟩ := hW
    have h2 := two_smul_hOmegaBar hp
    refine ⟨?_, ?_, ?_⟩
    · simp only [hOmegaBar, qOmegaBar, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      omega
    · have := sumsq_of_two_smul h2
      rw [sumsq_qOmegaBar, hs] at this
      linarith
    · refine hopfV_of_two_smul h2 ?_
      rw [hopfV_qOmegaBar, hh]
      funext i; fin_cases i <;> simp [cyc, cycInv]
  · rw [mem_coe, mem_hfib] at hV
    obtain ⟨hp, -, -⟩ := hV
    funext i; fin_cases i <;> simp [hOmega, hOmegaBar, qOmega, qOmegaBar] <;> omega
  · rw [mem_coe, mem_hfib] at hW
    obtain ⟨hp, -, -⟩ := hW
    funext i; fin_cases i <;> simp [hOmega, hOmegaBar, qOmega, qOmegaBar] <;> omega

/-- If every coordinate is odd then `|V|² ≡ 4 (mod 8)` and the first coordinate of `hopfV V` is
`0 (mod 8)`. -/
theorem odd_mod_eight {V : Fin 4 → ℤ} (h : V 0 % 2 = 1 ∧ V 1 % 2 = 1 ∧ V 2 % 2 = 1 ∧ V 3 % 2 = 1) :
    (∑ i, V i ^ 2) % 8 = 4 ∧ hopfV V 0 % 8 = 0 := by
  have h0 := sq_emod_eight_of_odd h.1
  have h1 := sq_emod_eight_of_odd h.2.1
  have h2 := sq_emod_eight_of_odd h.2.2.1
  have h3 := sq_emod_eight_of_odd h.2.2.2
  rw [hopfV_apply, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero]
  omega

/-- **Over a point with odd first coordinate every Hurwitz quaternion is Lipschitz.** -/
theorem card_hfib_of_odd {n : ℕ} {x : Fin 3 → ℤ} (hodd : x 0 % 2 = 1) :
    (hfib n x).card = ((lip n).filter fun v ↦ hopfV v = x).card := by
  have heven : ∀ V ∈ hfib n x, ∀ i, V i % 2 = 0 := by
    intro V hV
    rw [mem_hfib] at hV
    obtain ⟨hp, -, hh⟩ := hV
    by_contra hne
    push Not at hne
    have hodd4 : V 0 % 2 = 1 ∧ V 1 % 2 = 1 ∧ V 2 % 2 = 1 ∧ V 3 % 2 = 1 := by
      obtain ⟨i, hi⟩ := hne
      fin_cases i <;> simp at hi <;> omega
    have := (odd_mod_eight hodd4).2
    rw [hh] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    omega
  symm
  refine card_nbij' (fun v ↦ (2 : ℤ) • v) (fun V i ↦ V i / 2) (fun v hv ↦ ?_) (fun V hV ↦ ?_)
    (fun v _ ↦ ?_) (fun V hV ↦ ?_)
  · rw [mem_coe, mem_filter, mem_lip] at hv
    rw [mem_coe, mem_hfib]
    refine ⟨by simp, ?_, by rw [hopfV_two_smul, hv.2]⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hv.1]
    ring
  · have he := heven V hV
    rw [mem_coe, mem_hfib] at hV
    obtain ⟨-, hs, hh⟩ := hV
    have h2 : (2 : ℤ) • (fun i ↦ V i / 2) = V := by
      funext i; have := he i; simp only [Pi.smul_apply, smul_eq_mul]; omega
    rw [mem_coe, mem_filter, mem_lip]
    refine ⟨?_, hopfV_of_two_smul h2 hh⟩
    have := sumsq_of_two_smul h2
    rw [hs] at this
    linarith
  · funext i; simp
  · have he := heven V hV
    funext i; have := he i; simp only [Pi.smul_apply, smul_eq_mul]; omega

/-- `r₂(2c) = r₂(c)`: `(a, b) ↦ (a + b, a − b)`. -/
theorem r₂_two_mul (c : ℕ) : S48.r₂ (2 * c) = S48.r₂ c := by
  simp only [S48.r₂]
  refine card_nbij' (fun p ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) (fun p ↦ (p.1 + p.2, p.1 - p.2))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ ?_)
  · rw [mem_coe, S48.mem_gaussNorm] at hp ⊢
    have hpar : (p.1 + p.2) % 2 = 0 := by
      have h1 := sq_emod_two' p.1
      have h2 := sq_emod_two' p.2
      push_cast at hp
      omega
    obtain ⟨k, hk⟩ : ∃ k, p.1 + p.2 = 2 * k := ⟨(p.1 + p.2) / 2, by omega⟩
    have hl : (p.1 - p.2) = 2 * (k - p.2) := by omega
    simp only [hk, hl, Int.mul_ediv_cancel_left _ two_ne_zero]
    push_cast at hp ⊢
    have hp1 : p.1 = 2 * k - p.2 := by omega
    rw [hp1] at hp
    have : 2 * (k ^ 2 + (k - p.2) ^ 2) = 2 * (c : ℤ) := by linear_combination hp
    linarith
  · rw [mem_coe, S48.mem_gaussNorm] at hp ⊢
    push_cast
    nlinarith
  · rw [mem_coe, S48.mem_gaussNorm] at hp
    have h1 := sq_emod_two' p.1
    have h2 := sq_emod_two' p.2
    push_cast at hp
    ext <;> simp <;> omega
  · ext <;> simp <;> omega

theorem content_eq {x y : Fin 3 → ℤ} (h : ∀ k : ℤ, (∀ i, k ∣ x i) ↔ (∀ i, k ∣ y i)) :
    content x = content y := by
  apply Nat.dvd_antisymm
  · exact Int.natCast_dvd_natCast.mp (dvd_content ((h _).mp (content_dvd x)))
  · exact Int.natCast_dvd_natCast.mp (dvd_content ((h _).mpr (content_dvd y)))

theorem content_cyc (x : Fin 3 → ℤ) : content (cyc x) = content x := by
  refine content_eq fun k ↦ ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · fin_cases i
    · exact h 1
    · exact h 2
    · exact h 0
  · fin_cases i
    · exact h 2
    · exact h 0
    · exact h 1

/-- **The Hurwitz quaternions over a point with even coordinates**: `γ ↦ (1 − i)γ/2` matches
the fibre over `2x′` at norm `2n` with the fibre over `(x′₁, x′₃, −x′₂)` at norm `n`. -/
theorem card_hfib_even (n : ℕ) (x' : Fin 3 → ℤ) :
    (hfib (2 * n) ((2 : ℤ) • x')).card = (hfib n ![x' 0, x' 2, -x' 1]).card := by
  have heven : ∀ V ∈ hfib (2 * n) ((2 : ℤ) • x'), ∀ i, V i % 2 = 0 := by
    intro V hV
    rw [mem_hfib] at hV
    obtain ⟨hp, hs, -⟩ := hV
    by_contra hne
    push Not at hne
    have hodd4 : V 0 % 2 = 1 ∧ V 1 % 2 = 1 ∧ V 2 % 2 = 1 ∧ V 3 % 2 = 1 := by
      obtain ⟨i, hi⟩ := hne
      fin_cases i <;> simp at hi <;> omega
    have := (odd_mod_eight hodd4).1
    rw [hs] at this
    push_cast at this
    omega
  refine card_nbij' (fun V ↦ ![(V 0 + V 1) / 2, (V 1 - V 0) / 2, (V 2 + V 3) / 2, (V 3 - V 2) / 2])
    (fun W ↦ ![W 0 - W 1, W 0 + W 1, W 2 - W 3, W 2 + W 3]) (fun V hV ↦ ?_) (fun W hW ↦ ?_)
    (fun V hV ↦ ?_) (fun W hW ↦ ?_)
  · have he := heven V hV
    rw [mem_coe, mem_hfib] at hV ⊢
    obtain ⟨-, hs, hh⟩ := hV
    have e0 := he 0
    have e1 := he 1
    have e2 := he 2
    have e3 := he 3
    obtain ⟨v0, hv0⟩ : ∃ v, V 0 = 2 * v := ⟨V 0 / 2, by omega⟩
    obtain ⟨v1, hv1⟩ : ∃ v, V 1 = 2 * v := ⟨V 1 / 2, by omega⟩
    obtain ⟨v2, hv2⟩ : ∃ v, V 2 = 2 * v := ⟨V 2 / 2, by omega⟩
    obtain ⟨v3, hv3⟩ : ∃ v, V 3 = 2 * v := ⟨V 3 / 2, by omega⟩
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3] at hs
    rw [hopfV_apply, hv0, hv1, hv2, hv3] at hh
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hv0, hv1, hv2, hv3]
    have hq : ∀ a b : ℤ, (2 * a + 2 * b) / 2 = a + b := fun a b ↦ by omega
    have hq' : ∀ a b : ℤ, (2 * a - 2 * b) / 2 = a - b := fun a b ↦ by omega
    simp only [hq, hq']
    have par : (v0 + v1 + v2 + v3) % 2 = 0 := by
      have h0 := sq_emod_two' v0
      have h1 := sq_emod_two' v1
      have h2 := sq_emod_two' v2
      have h3 := sq_emod_two' v3
      have : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 = 2 * n := by push_cast at hs; nlinarith
      omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      push_cast at hs ⊢
      nlinarith
    · rw [hopfV_apply]
      funext i
      have h0 := congrFun hh 0
      have h1 := congrFun hh 1
      have h2 := congrFun hh 2
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      fin_cases i <;> simp <;> nlinarith
  · rw [mem_coe, mem_hfib] at hW ⊢
    obtain ⟨hp, hs, hh⟩ := hW
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨by omega, ?_, ?_⟩
    · rw [Fin.sum_univ_four] at hs ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      push_cast at hs ⊢
      nlinarith
    · rw [hopfV_apply] at hh ⊢
      funext i
      have h0 := congrFun hh 0
      have h1 := congrFun hh 1
      have h2 := congrFun hh 2
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      fin_cases i <;> simp <;> nlinarith
  · have he := heven V hV
    have e0 := he 0
    have e1 := he 1
    have e2 := he 2
    have e3 := he 3
    funext i; fin_cases i <;> simp <;> omega
  · funext i; fin_cases i <;> simp <;> omega

theorem content_two_smul (x : Fin 3 → ℤ) : content ((2 : ℤ) • x) = 2 * content x := by
  unfold content
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Int.gcd_mul_left, Nat.cast_mul, show ((Int.natAbs 2 : ℕ) : ℤ) = 2 from rfl,
    Int.gcd_mul_left]
  rfl

theorem content_rot (x : Fin 3 → ℤ) : content ![x 0, x 2, -x 1] = content x := by
  refine content_eq fun k ↦ ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · fin_cases i
    · simpa using h 0
    · simpa using h 2
    · simpa using (h 1).neg_right
  · fin_cases i
    · simpa using h 0
    · simpa using (h 2).neg_right
    · simpa using h 1

/-- **The count over Hurwitz quaternions**: for `|x|² = n²`, `n ≥ 1`, exactly `r₂(c)` Hurwitz
quaternions `γ` of norm `n` have `γiγ̄ = x`, `c` the content of `x`. -/
theorem card_hfib : ∀ n : ℕ, 0 < n → ∀ x : Fin 3 → ℤ, ∑ i, x i ^ 2 = (n : ℤ) ^ 2 →
    (hfib n x).card = S48.r₂ (content x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn x hx
  by_cases h0 : x 0 % 2 = 1
  · rw [card_hfib_of_odd h0]
    exact card_fibre_lip hx (Int.odd_iff.mpr h0)
  by_cases h1 : x 1 % 2 = 1
  · set x' : Fin 3 → ℤ := ![x 1, x 2, x 0] with hx'
    have hxc : x = cyc x' := by funext i; fin_cases i <;> rfl
    have hs : ∑ i, x' i ^ 2 = (n : ℤ) ^ 2 := by
      rw [← hx, Fin.sum_univ_three, Fin.sum_univ_three]; simp [x']; ring
    rw [hxc, card_hfib_cyc, content_cyc, card_hfib_of_odd (by simpa [x'] using h1)]
    exact card_fibre_lip hs (Int.odd_iff.mpr (by simpa [x'] using h1))
  by_cases h2 : x 2 % 2 = 1
  · set x' : Fin 3 → ℤ := ![x 2, x 0, x 1] with hx'
    have hxc : x = cyc (cyc x') := by funext i; fin_cases i <;> rfl
    have hs : ∑ i, x' i ^ 2 = (n : ℤ) ^ 2 := by
      rw [← hx, Fin.sum_univ_three, Fin.sum_univ_three]; simp [x']; ring
    rw [hxc, card_hfib_cyc, card_hfib_cyc, content_cyc, content_cyc,
      card_hfib_of_odd (by simpa [x'] using h2)]
    exact card_fibre_lip hs (Int.odd_iff.mpr (by simpa [x'] using h2))
  have e0 : x 0 % 2 = 0 := by omega
  have e1 : x 1 % 2 = 0 := by omega
  have e2 : x 2 % 2 = 0 := by omega
  set x' : Fin 3 → ℤ := fun i ↦ x i / 2 with hx'
  have hxx : x = (2 : ℤ) • x' := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, x']
    fin_cases i <;> simp <;> omega
  have hs4 : 4 * ∑ i, x' i ^ 2 = (n : ℤ) ^ 2 := by
    rw [← hx, hxx, Finset.mul_sum]; simp only [Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hne : (n : ℤ) % 2 = 0 := by
    rw [← sq_emod_two']; omega
  obtain ⟨n', rfl⟩ : ∃ n', n = 2 * n' := ⟨n / 2, by omega⟩
  have hn' : 0 < n' := by omega
  have hs : ∑ i, ![x' 0, x' 2, -x' 1] i ^ 2 = (n' : ℤ) ^ 2 := by
    have : 4 * ∑ i, x' i ^ 2 = 4 * (n' : ℤ) ^ 2 := by rw [hs4]; push_cast; ring
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_three] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, neg_sq]
    linarith
  rw [hxx, card_hfib_even, ih n' (by omega) hn' _ hs, content_two_smul, r₂_two_mul,
    content_rot]

/-- `4` divides `γiγ̄` in doubled coordinates. -/
theorem four_dvd_hopfV {V : Fin 4 → ℤ}
    (hp : V 0 % 2 = V 1 % 2 ∧ V 1 % 2 = V 2 % 2 ∧ V 2 % 2 = V 3 % 2) (i : Fin 3) :
    4 ∣ hopfV V i := by
  rcases Int.emod_two_eq_zero_or_one (V 0) with h | h
  · obtain ⟨v, hv⟩ : ∃ v : Fin 4 → ℤ, V = (2 : ℤ) • v :=
      ⟨fun j ↦ V j / 2, by funext j; simp only [Pi.smul_apply, smul_eq_mul]; fin_cases j <;>
        simp <;> omega⟩
    rw [hv, hopfV_two_smul]
    exact ⟨hopfV v i, by simp⟩
  · have h4 : V 0 % 2 = 1 ∧ V 1 % 2 = 1 ∧ V 2 % 2 = 1 ∧ V 3 % 2 = 1 := by omega
    obtain ⟨a, ha⟩ : ∃ a, V 0 = 2 * a + 1 := ⟨V 0 / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, V 1 = 2 * b + 1 := ⟨V 1 / 2, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, V 2 = 2 * c + 1 := ⟨V 2 / 2, by omega⟩
    obtain ⟨d, hd⟩ : ∃ d, V 3 = 2 * d + 1 := ⟨V 3 / 2, by omega⟩
    have hm := (odd_mod_eight h4).2
    rw [hopfV_apply] at hm
    simp only [Matrix.cons_val_zero] at hm
    have d0 : 4 ∣ V 0 ^ 2 + V 1 ^ 2 - V 2 ^ 2 - V 3 ^ 2 := by omega
    have d1 : 4 ∣ 2 * (V 0 * V 3 + V 1 * V 2) := by
      rw [ha, hb, hc, hd]; exact ⟨a + d + b + c + 2 * a * d + 2 * b * c + 1, by ring⟩
    have d2 : 4 ∣ 2 * (V 0 * V 2 - V 1 * V 3) := by
      rw [ha, hb, hc, hd]; exact ⟨a + c - b - d + 2 * a * c - 2 * b * d, by ring⟩
    rw [hopfV_apply]
    fin_cases i <;> simpa

/-- `γiγ̄` of a Hurwitz quaternion given in doubled coordinates. -/
def hopfH (V : Fin 4 → ℤ) : Fin 3 → ℤ := fun i ↦ hopfV V i / 4

theorem hopfV_eq_four_smul {V : Fin 4 → ℤ}
    (hp : V 0 % 2 = V 1 % 2 ∧ V 1 % 2 = V 2 % 2 ∧ V 2 % 2 = V 3 % 2) :
    hopfV V = (4 : ℤ) • hopfH V := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, hopfH]
  exact (Int.mul_ediv_cancel' (four_dvd_hopfV hp i)).symm

/-- **Summing over the Hurwitz quaternions of norm `n`**:
`∑_{N(γ) = n} F(γiγ̄) = ∑_{|x|² = n²} r₂(c(x)) F(x)`. -/
theorem sum_hur_hopf {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (F : (Fin 3 → ℤ) → M) :
    ∑ V ∈ hur n, F (hopfH V) = ∑ x ∈ shell3 (n ^ 2), S48.r₂ (content x) • F x := by
  rw [← sum_fiberwise_of_maps_to (g := hopfH) (t := shell3 (n ^ 2))]
  · refine sum_congr rfl fun x hx ↦ ?_
    rw [mem_shell3] at hx
    have e : (hur n).filter (fun V ↦ hopfH V = x) = hfib n x := by
      ext V
      simp only [mem_filter, hfib, mem_hur]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨h, hopfV_eq_four_smul h.1⟩
      · rintro ⟨h, h'⟩
        refine ⟨h, ?_⟩
        funext i
        simp only [hopfH, h', Pi.smul_apply, smul_eq_mul]
        omega
    rw [sum_congr rfl fun V hV ↦ by rw [(mem_filter.mp hV).2], sum_const, e,
      card_hfib n hn x (by push_cast at hx; exact hx)]
  · intro V hV
    rw [mem_hur] at hV
    rw [mem_shell3]
    have h4 := hopfV_eq_four_smul hV.1
    have e := sumsq_hopf (gz V) (gw V)
    have hs : (gz V).norm + (gw V).norm = 4 * n := by
      rw [← hV.2, Fin.sum_univ_four]; simp [gz, gw, norm_gauss]; ring
    change hopfV V 0 ^ 2 + hopfV V 1 ^ 2 + hopfV V 2 ^ 2 = _ at e
    rw [h4, hs] at e
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [Fin.sum_univ_three]
    push_cast
    nlinarith

end TauTrack.Braiding.HopfCount
