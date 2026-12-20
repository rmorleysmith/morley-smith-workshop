module

public import TauTrack.ShimuraKohnen.LiftUnfoldD
public import TauTrack.ShimuraKohnen.KDatumMinusThree
public import TauTrack.ShimuraKohnen.LiftFourier

/-!
# Round 15: the `(0, n)`-terms of the `D = −3` lift

After the unfolding (`LiftUnfoldD`), `Φ(z) = (2y/√t) ∫_{strip} G_z dμ` with
`G_z = Σ_{n ≥ 1} F_z(·; 0, n)`. Here the `(0, n)`-terms are made explicit, first for any datum,
then at `D = −3`, where **both** components of `h` survive (at `D = −4` only `h₀` did).

**Any datum.** `pExpC_zero_n` (at `a = 0` the exponent is the perfect square
`−π(yn/κ + iκs/(2πy))²/v`), `xiC_zero_n`, **`TwistDatum.twTermD_zero_n`**
(`T^μ_{(0,n)} = e^{−π(yn/κ + iκs/(2πy))²/v} Σ_ρ Ŵ_μ(0, ρ, n) θ_{t,ρ}(τ, xn/t + s/(2πy))`),
`norm_thetaIndexTerm_le` (`|e(r²τ/4N + rw)| ≤ e^{4πNρ²/v} e^{−πr²v/4N}` for `|Im w| ≤ ρ`),
`re_gaussD`, `hasSum_int_even_odd`.

**The Gauss weights at `D = −3`.** `whatV_zero` (a `decide` table in `ℤ[ω]`):
`Ŵ_0(0, b, n) = [b ≡ 0 (6)] χ₋₃(n) g` and `Ŵ_1(0, b, n) = [b ≡ 3 (6)] χ₋₃(n) g` with
`g = ω − ω² = i√3` (`what_zero`), so **`twTermM3_zero_n`**:
`T^μ_{(0,n)} = i√3 χ₋₃(n) e^{−π(yn/√3 + i√3s/(2πy))²/v} θ_{3,3μ}(τ, xn/3 + s/(2πy))`.

**The `J`-terms.** Writing `θ_{3,3μ} = Σ_{J ≡ μ (2)} e(3J²τ/4 + 3Jw)`: `tjF3`,
`hasSum_tjF3` (`T^μ_{(0,n)} = Σ_j T_{μ+2j}`), **`iteratedDeriv_tjF3`**
(`∂_s^λ T_J|₀ = i√3 χ₋₃(n) e(Jxn) e(3J²τ/4) (√3/2)^λ D_λ(y, yn/√3, √3J/2; v)`, with round 8's
`VIntegral.dKer`), `norm_tjF3_le`, **`hasSum_iteratedDeriv_tjF3`**, the Cauchy estimate
**`norm_iteratedDeriv_tjF3_le`** on `|s| = πy²/12`
(`|∂_s^λ T_J|₀| ≤ λ! (12/(πy²))^λ √3 e^{−πy²n²/(4v)} e^{πy²/(48v)} e^{−3πJ²v/4}`), and
**`hasSum_termDensity_zero_n`** (`F_z(τ; 0, n) = Σ_{J ∈ ℤ} h_{J mod 2}(τ) \overline{∂_s^λ T_J|₀}
v^{λ+½}`, pairing even `J` with `h₀` and odd `J` with `h₁`).

No named inputs. No novelty is claimed.

**Links reached.** The pairing of `h_μ` with `θ_{3,3μ}`: `J` even meets `h₀` and `J` odd meets
`h₁`, and in both cases the exponent `3J²/4` lies in the support of `h_{J mod 2}`; this is the
mechanism behind the `D`-th Shimura lift `Σ_{d | N} χ_D(d) d^{λ−1} c(|D| N²/d²)` (Kohnen, *Math.
Ann.* 271 (1985) `[memory]`), with `c(3J²)` for all `J`.

Classical: Gauss sums `Σ_r (r/3) e(rn/3) = (n/3) i√3` `[memory]`; Cauchy's estimate.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real MatrixGroups UpperHalfPlane ComplexConjugate ModularForm

namespace TauTrack.ShimuraKohnen

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-- `Σ_{k ∈ ℤ} f(k) = Σ_j f(2j) + Σ_j f(2j + 1)`. -/
theorem hasSum_int_even_odd {f : ℤ → ℂ} {a b : ℂ} (he : HasSum (fun k ↦ f (2 * k)) a)
    (ho : HasSum (fun k ↦ f (2 * k + 1)) b) : HasSum f (a + b) := by
  have := mul_right_injective₀ (two_ne_zero' ℤ)
  replace ho := ((add_left_injective 1).comp this).hasSum_range_iff.2 ho
  refine (this.hasSum_range_iff.2 he).add_isCompl ?_ ho
  simpa [Function.comp_def] using Int.isCompl_even_odd

/-- `|e(r²τ/4N + rw)| ≤ e^{4πNρ²/v} e^{−πr²v/4N}` when `|Im w| ≤ ρ`
(`2|r|ρ ≤ r²v/4N + 4Nρ²/v`). -/
theorem norm_thetaIndexTerm_le (N : ℕ) [NeZero N] {τ : ℂ} (hτ : 0 < τ.im) {w : ℂ} {ρ : ℝ}
    (hw : |w.im| ≤ ρ) (r : ℤ) :
    ‖thetaIndexTerm N r τ w‖ ≤
      Real.exp (4 * π * N * ρ ^ 2 / τ.im) * Real.exp (-(π * (r : ℝ) ^ 2 * τ.im / (4 * N))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  unfold thetaIndexTerm
  have e : 2 * π * I * ((r : ℂ) ^ 2 * τ / (4 * N) + r * w) =
      ((2 * π * ((r : ℝ) ^ 2 / (4 * N)) : ℝ) : ℂ) * (I * τ) + ((2 * π * r : ℝ) : ℂ) * (I * w) := by
    push_cast; ring
  rw [Complex.norm_exp, e, add_re, re_ofReal_mul, re_ofReal_mul, I_mul_re, I_mul_re,
    ← Real.exp_add, Real.exp_le_exp]
  have hj : -((r : ℝ) * w.im) ≤ |(r : ℝ)| * ρ := by
    have := neg_abs_le ((r : ℝ) * w.im)
    rw [abs_mul] at this
    nlinarith [abs_nonneg (r : ℝ)]
  have key : 2 * |(r : ℝ)| * ρ * (4 * N * τ.im) ≤
      ((r : ℝ) ^ 2 * τ.im / (4 * N) + 4 * N * ρ ^ 2 / τ.im) * (4 * N * τ.im) := by
    have e2 : ((r : ℝ) ^ 2 * τ.im / (4 * N) + 4 * N * ρ ^ 2 / τ.im) * (4 * N * τ.im) =
        (r : ℝ) ^ 2 * τ.im ^ 2 + 16 * N ^ 2 * ρ ^ 2 := by
      field_simp; ring
    rw [e2]
    nlinarith [sq_nonneg (|(r : ℝ)| * τ.im - 4 * N * ρ), sq_abs (r : ℝ)]
  have hamgm := le_of_mul_le_mul_right key (by positivity)
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ 2 * π)
  have h2 := mul_le_mul_of_nonneg_left hamgm (by positivity : (0 : ℝ) ≤ π)
  have e3 : 2 * π * ((r : ℝ) ^ 2 / (4 * N)) * -τ.im =
      -(π * (r : ℝ) ^ 2 * τ.im / (4 * N)) - π * ((r : ℝ) ^ 2 * τ.im / (4 * N)) := by ring
  have e4 : 2 * π * (r : ℝ) * -w.im = 2 * π * -((r : ℝ) * w.im) := by ring
  have e5 : 4 * π * N * ρ ^ 2 / τ.im = π * (4 * N * ρ ^ 2 / τ.im) := by ring
  rw [e3, e4, e5]
  nlinarith

/-- The real part of the Gaussian exponent at `a = 0`: with `X = yn/κ − κ Im s/(2πy)` and
`Y = κ Re s/(2πy)`, `Re(−π(yn/κ + iκs/(2πy))²/v) = −π(X² − Y²)/v`. -/
theorem re_gaussD (κ y v : ℝ) (hκ : κ ≠ 0) (hy : y ≠ 0) (n : ℤ) (s : ℂ) :
    (-(π * ((y : ℂ) * n / κ + I * κ * s / (2 * π * y)) ^ 2 / v)).re =
      -(π * ((y * n / κ - κ * s.im / (2 * π * y)) ^ 2 - (κ * s.re / (2 * π * y)) ^ 2) / v) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ
  set X : ℝ := y * n / κ - κ * s.im / (2 * π * y) with hX
  set Y : ℝ := κ * s.re / (2 * π * y) with hY
  have hw : ((y : ℂ) * n / κ + I * κ * s / (2 * π * y)) = (X : ℂ) + (Y : ℂ) * I := by
    have hs' : s = (s.re : ℂ) + (s.im : ℂ) * I := (re_add_im s).symm
    rw [hs']
    simp only [hX, hY]
    push_cast
    linear_combination ((κ : ℂ) * (s.im : ℂ) / (2 * π * y)) * I_sq
  rw [hw]
  have e : -(π * ((X : ℂ) + (Y : ℂ) * I) ^ 2 / v) =
      ((-(π * (X ^ 2 - Y ^ 2) / v) : ℝ) : ℂ) + ((-(2 * π * X * Y / v) : ℝ) : ℂ) * I := by
    push_cast
    linear_combination (-(π * (Y : ℂ) ^ 2 / v)) * I_sq
  rw [e]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
    add_zero]

/-! ## The `(0, n)`-terms of any datum -/

namespace TwistDatum

variable (T : TwistDatum)

/-- At `a = 0` the exponent is a perfect square:
`P(0, n/κ; τ, κs) = −π(yn/κ + iκs/(2πy))²/v`. -/
theorem pExpC_zero_n (u v x y : ℝ) (hv : v ≠ 0) (hy : y ≠ 0) (s : ℂ) (n : ℤ) :
    pExpC u v x y (T.kap * s) (((0 : ℤ) : ℂ) / T.kap) ((n : ℂ) / T.kap) =
      -(π * (y * n / T.kap + I * T.kap * s / (2 * π * y)) ^ 2 / v) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk := T.kap_ne_zero
  unfold pExpC
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem xiC_zero_n (u v x y : ℝ) (hy : y ≠ 0) (s : ℂ) (n : ℤ) :
    xiC u v x y (T.kap * s) (((0 : ℤ) : ℂ) / T.kap) ((n : ℂ) / T.kap) / T.kap =
      x * n / T.t + s / (2 * π * y) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk := T.kap_ne_zero
  have ht : (T.t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.t_pos.ne'
  rw [← T.kap_sq]
  unfold xiC
  push_cast
  field_simp
  ring

/-- **The `(0, n)`-term of any datum**:
`T^μ_{(0,n)} = e^{−π(yn/κ + iκs/(2πy))²/v} Σ_ρ Ŵ_μ(0, ρ, n) θ_{t,ρ}(τ, xn/t + s/(2πy))`. -/
theorem twTermD_zero_n {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ n : ℤ) :
    T.twTermD μ τ z s (0, n) =
      cexp (-(π * (z.im * n / T.kap + I * T.kap * s / (2 * π * z.im)) ^ 2 / τ.im)) *
        ∑ ρ : ZMod (2 * T.t), T.what μ 0 ρ.val n *
          thetaIndex T.t ρ.val τ (z.re * n / T.t + s / (2 * π * z.im)) := by
  unfold twTermD
  dsimp only
  rw [T.pExpC_zero_n _ _ _ _ hτ.ne' z.im_pos.ne', T.xiC_zero_n _ _ _ _ z.im_pos.ne']

end TwistDatum

/-- A sum over `ZMod N` with a single nonzero term. -/
theorem sum_zmod_single {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (r : ℕ)
    (hf : ∀ ρ : ZMod N, ρ.val ≠ r → f ρ = 0) : ∑ ρ, f ρ = f (r : ZMod N) := by
  refine Finset.sum_eq_single (r : ZMod N) (fun ρ _ hρ ↦ hf ρ fun h ↦ hρ ?_) (by simp)
  rw [← h, ZMod.natCast_zmod_val]

namespace MinusThree

/-! ## The Gauss weights at `D = −3` -/

theorem whatV_bmod (μ a b d : ℤ) : whatV μ a b d = whatV μ a (b % 6) d := by
  unfold whatV
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [wM3_emod μ a b, wM3_emod μ a (b % 6), Int.emod_emod_of_dvd _ (by norm_num : (6 : ℤ) ∣ 6)]

/-- **The Gauss weights at `a = 0`** (a `decide` table):
`Ŵ_μ(0, b, n) = [b ≡ 3μ (6)] χ₋₃(n)(1 + 2ω)`. -/
theorem whatV_zero (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (b n : ℤ) :
    whatV μ 0 b n = if b % 6 = 3 * μ then leg3 n • ((1, 2) : ℤ × ℤ) else 0 := by
  rw [whatV_bmod, whatV_congr (a' := 0) (d' := n % 3) rfl (by omega), ← leg3_emod n]
  obtain ⟨B, hB, hB0, hB6⟩ : ∃ B, b % 6 = B ∧ 0 ≤ B ∧ B < 6 := ⟨_, rfl, by omega, by omega⟩
  obtain ⟨M, hM, hM0, hM3⟩ : ∃ M, n % 3 = M ∧ 0 ≤ M ∧ M < 3 := ⟨_, rfl, by omega, by omega⟩
  rw [hB, hM]
  rcases hμ with rfl | rfl <;> interval_cases B <;> interval_cases M <;> decide

theorem ev_one_two : ev (1, 2) = ((Real.sqrt 3 : ℝ) : ℂ) * I := by
  simp only [ev, om_eq]
  push_cast
  ring

/-- `Ŵ_μ(0, b, n) = [b ≡ 3μ (6)] χ₋₃(n) i√3`. -/
theorem what_zero (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (b n : ℤ) :
    twistM3.what μ 0 b n =
      if b % 6 = 3 * μ then (leg3 n : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ) * I) else 0 := by
  rw [what_eq, whatV_zero μ hμ]
  split_ifs
  · rw [ev_smul, ev_one_two]
  · exact ev_zero

/-- `√3` in `ℂ`. -/
noncomputable abbrev r3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

theorem r3_ne_zero : r3 ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  show ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0
  exact_mod_cast this.ne'

/-- **The `(0, n)`-term at `D = −3`**:
`T^μ_{(0,n)} = i√3 χ₋₃(n) e^{−π(yn/√3 + i√3s/(2πy))²/v} θ_{3,3μ}(τ, xn/3 + s/(2πy))`. -/
theorem twTermM3_zero_n {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1)
    (n : ℤ) :
    kdM3.twTermD μ τ z s (0, n) = r3 * I * leg3 n *
      cexp (-(π * (z.im * n / r3 + I * r3 * s / (2 * π * z.im)) ^ 2 / τ.im)) *
        thetaIndex 3 (3 * μ) τ (z.re * n / 3 + s / (2 * π * z.im)) := by
  have hk : kdM3.kap = r3 := kap_eq
  have ht : ((kdM3.t : ℕ) : ℂ) = 3 := by norm_num [kdM3, twistM3]
  rw [kdM3.twTermD_zero_n hτ z s μ n, hk]
  set w := z.re * n / (kdM3.t : ℂ) + s / (2 * π * z.im)
  have hr : 3 * μ.toNat < 2 * kdM3.t := by
    show 3 * μ.toNat < 6
    rcases hμ with rfl | rfl <;> norm_num
  rw [sum_zmod_single _ (3 * μ.toNat)]
  · rw [ZMod.val_cast_of_lt hr, show kdM3.what = twistM3.what from rfl, what_zero μ hμ]
    have hμ' : (((3 * μ.toNat : ℕ) : ℤ)) = 3 * μ := by rcases hμ with rfl | rfl <;> norm_num
    rw [hμ', ite_eq_left_iff.2 (fun hc => absurd (by rcases hμ with rfl | rfl <;> norm_num) hc)]
    have hw : w = z.re * n / 3 + s / (2 * π * z.im) := by simp only [w, ht]
    rw [hw, show thetaIndex kdM3.t = thetaIndex 3 from rfl]
    ring
  · intro ρ hρ
    rw [show kdM3.what = twistM3.what from rfl, what_zero μ hμ, ite_eq_right_iff.2 ?_, zero_mul]
    intro h
    exfalso
    apply hρ
    have h6 : ρ.val < 6 := ZMod.val_lt ρ
    rcases hμ with rfl | rfl
    · show ρ.val = 0
      omega
    · show ρ.val = 3
      omega

end MinusThree

end TauTrack.ShimuraKohnen

namespace TauTrack.ShimuraKohnen.MinusThree

open TauTrack.Siegel TauTrack.Siegel.PlusSpace

/-! ## The `J`-terms at `D = −3` -/

/-- The `J`-th term of `T^{J mod 2}_{(0,n)}` at `D = −3`:
`i√3 χ₋₃(n) e^{−π(yn/√3 + i√3s/(2πy))²/v} e(3J²τ/4 + 3J(xn/3 + s/(2πy)))`. -/
noncomputable def tjF3 (τ : ℂ) (z : ℍ) (n J : ℤ) (s : ℂ) : ℂ :=
  r3 * I * leg3 n * (cexp (-(π * (z.im * n / r3 + I * r3 * s / (2 * π * z.im)) ^ 2 / τ.im)) *
    thetaIndexTerm 3 (3 * J) τ (z.re * n / 3 + s / (2 * π * z.im)))

/-- The `s`-part of the `J`-th term, in the shape of `VIntegral.dKer`. -/
noncomputable def gJ (z : ℍ) (v : ℝ) (n J : ℤ) (s : ℂ) : ℂ :=
  cexp (-(π * (((z.im * n / Real.sqrt 3 : ℝ) : ℂ) + I * s / (π * z.im)) ^ 2 / v) +
    4 * I * ((Real.sqrt 3 * J / 2 : ℝ) : ℂ) * s / z.im)

theorem tjF3_eq (τ : ℂ) (z : ℍ) (n J : ℤ) (s : ℂ) :
    tjF3 τ z n J s = r3 * I * leg3 n * cexp (2 * π * I * J * (z.re * n)) *
      cexp (2 * π * I * (3 * J ^ 2 / 4) * τ) * gJ z τ.im n J (r3 / 2 * s) := by
  have hy : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr z.im_pos.ne'
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h3 := r3_ne_zero
  have hsq : r3 ^ 2 = 3 := sqrt3_sq
  have key : cexp (-(π * (z.im * n / r3 + I * r3 * s / (2 * π * z.im)) ^ 2 / τ.im)) *
      cexp (2 * π * I * (((3 * J : ℤ) : ℂ) ^ 2 * τ / (4 * ((3 : ℕ) : ℂ)) +
        ((3 * J : ℤ) : ℂ) * (z.re * n / 3 + s / (2 * π * z.im)))) =
      cexp (2 * π * I * J * (z.re * n)) * cexp (2 * π * I * (3 * J ^ 2 / 4) * τ) *
        gJ z τ.im n J (r3 / 2 * s) := by
    unfold gJ
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    linear_combination (-(16 : ℂ) * π * z.im * r3 ^ 2 * I * s * J) * hsq
  unfold tjF3 thetaIndexTerm
  rw [key]
  ring

theorem hasSum_tjF3 {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (s : ℂ) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1)
    (n : ℤ) : HasSum (fun j : ℤ ↦ tjF3 τ z n (μ + 2 * j) s) (kdM3.twTermD μ τ z s (0, n)) := by
  rw [twTermM3_zero_n hτ z s μ hμ n]
  have h := (hasSum_thetaIndex 3 (3 * μ) hτ (z.re * n / 3 + s / (2 * π * z.im))).mul_left
    (r3 * I * leg3 n * cexp (-(π * (z.im * n / r3 + I * r3 * s / (2 * π * z.im)) ^ 2 / τ.im)))
  convert h using 1
  funext j
  unfold tjF3
  rw [show 3 * (μ + 2 * j) = 3 * μ + 2 * ((3 : ℕ) : ℤ) * j by push_cast; ring]
  ring

theorem differentiable_gJ (z : ℍ) (v : ℝ) (n J : ℤ) : Differentiable ℂ (gJ z v n J) := by
  unfold gJ; fun_prop

theorem differentiable_tjF3 (τ : ℂ) (z : ℍ) (n J : ℤ) : Differentiable ℂ (tjF3 τ z n J) := by
  unfold tjF3 thetaIndexTerm; fun_prop

/-- **The `s^λ`-coefficient of the `J`-th term**:
`∂_s^λ T_J|₀ = i√3 χ₋₃(n) e(Jxn) e(3J²τ/4) (√3/2)^λ D_λ(y, yn/√3, √3J/2; v)`. -/
theorem iteratedDeriv_tjF3 (τ : ℂ) (z : ℍ) (lam : ℕ) (n J : ℤ) :
    iteratedDeriv lam (tjF3 τ z n J) 0 = r3 * I * leg3 n * cexp (2 * π * I * J * (z.re * n)) *
      cexp (2 * π * I * (3 * J ^ 2 / 4) * τ) * (r3 / 2) ^ lam *
        dKer lam z.im (z.im * n / Real.sqrt 3) (Real.sqrt 3 * J / 2) τ.im := by
  have hfun : tjF3 τ z n J = fun s ↦ (r3 * I * leg3 n * cexp (2 * π * I * J * (z.re * n)) *
      cexp (2 * π * I * (3 * J ^ 2 / 4) * τ)) * gJ z τ.im n J (r3 / 2 * s) :=
    funext fun s ↦ tjF3_eq τ z n J s
  have hc : ContDiff ℂ lam (gJ z τ.im n J) := (differentiable_gJ z τ.im n J).contDiff
  have h1 := congrFun (iteratedDeriv_comp_const_mul hc (r3 / 2)) 0
  rw [mul_zero] at h1
  have hd : dKer lam z.im (z.im * n / Real.sqrt 3) (Real.sqrt 3 * J / 2) τ.im =
      iteratedDeriv lam (gJ z τ.im n J) 0 := rfl
  rw [hfun, iteratedDeriv_const_mul_field, h1, hd]
  ring

theorem abs_leg3_le (n : ℤ) : |leg3 n| ≤ 1 := by
  unfold leg3; split_ifs <;> norm_num

theorem norm_r3_I_leg3_le (n : ℤ) : ‖r3 * I * ((leg3 n : ℤ) : ℂ)‖ ≤ Real.sqrt 3 := by
  rw [norm_mul, norm_mul, norm_I, Complex.norm_intCast, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have h := abs_leg3_le n
  have h' : |((leg3 n : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
  nlinarith [Real.sqrt_nonneg 3, abs_nonneg ((leg3 n : ℤ) : ℝ)]

theorem im_w3 (x y : ℝ) (n : ℤ) (s : ℂ) :
    ((x : ℂ) * n / 3 + s / (2 * π * y)).im = s.im / (2 * π * y) := by
  have e1 : ((x : ℂ) * n / 3 + s / (2 * π * y)) =
      ((x * n / 3 : ℝ) : ℂ) + s * (((2 * π * y)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, add_im, ofReal_im, Complex.mul_im, ofReal_re, ofReal_im, div_eq_mul_inv]
  ring

theorem exp_theta3 (J : ℤ) (v : ℝ) :
    Real.exp (-(π * (((3 * J : ℤ) : ℤ) : ℝ) ^ 2 * v / (4 * ((3 : ℕ) : ℝ)))) =
      Real.exp (-(π * (J : ℝ) ^ 2 * (3 * v / 4))) := by
  congr 1; push_cast; ring

theorem summable_exp_theta3 {v : ℝ} (hv : 0 < v) :
    Summable fun J : ℤ ↦ Real.exp (-(π * (J : ℝ) ^ 2 * (3 * v / 4))) :=
  summable_exp_sq_int (by positivity)

theorem re_gauss3_le (z : ℍ) (v : ℝ) (hv : 0 < v) (n : ℤ) {S : ℝ} {s : ℂ} (hs : ‖s‖ ≤ S) :
    (-(π * ((z.im : ℂ) * n / r3 + I * r3 * s / (2 * π * z.im)) ^ 2 / v)).re ≤
      π * (Real.sqrt 3 * S / (2 * π * z.im)) ^ 2 / v := by
  have hy := z.im_pos
  have hκ : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [re_gaussD (Real.sqrt 3) z.im v hκ.ne' hy.ne']
  have h1 : (Real.sqrt 3 * s.re / (2 * π * z.im)) ^ 2 ≤
      (Real.sqrt 3 * S / (2 * π * z.im)) ^ 2 := by
    rw [div_pow, div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm s).trans hs) 2
  have h2 := sq_nonneg (z.im * n / Real.sqrt 3 - Real.sqrt 3 * s.im / (2 * π * z.im))
  rw [neg_le_iff_add_nonneg', ← add_div]
  refine div_nonneg ?_ hv.le
  have hpi := Real.pi_pos
  linarith [mul_nonneg hpi.le (sub_nonneg.mpr h1), mul_nonneg hpi.le h2]

theorem norm_theta3_le {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (n J : ℤ) {S : ℝ} {s : ℂ}
    (hs : ‖s‖ ≤ S) :
    ‖thetaIndexTerm 3 (3 * J) τ ((z.re : ℂ) * n / 3 + s / (2 * π * z.im))‖ ≤
      Real.exp (4 * π * 3 * (S / (2 * π * z.im)) ^ 2 / τ.im) *
        Real.exp (-(π * (J : ℝ) ^ 2 * (3 * τ.im / 4))) := by
  have hpy : 0 < 2 * π * z.im := by have := z.im_pos; positivity
  have hθ := norm_thetaIndexTerm_le 3 hτ (w := (z.re : ℂ) * n / 3 + s / (2 * π * z.im))
    (ρ := S / (2 * π * z.im)) (by
      rw [im_w3, abs_div, abs_of_pos hpy]
      exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm s).trans hs) hpy.le) (3 * J)
  refine hθ.trans_eq ?_
  congr 1
  · push_cast; ring_nf

/-- **The `J`-terms on a disc `‖s‖ ≤ S`**:
`|T_J(s)| ≤ √3 e^{π(√3 S / (2πy))²/v} (e^{12π(S / (2πy))²/v} e^{−3πJ²v/4})`. -/
theorem norm_tjF3_le {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (n J : ℤ) {S : ℝ} {s : ℂ}
    (hs : ‖s‖ ≤ S) :
    ‖tjF3 τ z n J s‖ ≤
      Real.sqrt 3 * Real.exp (π * (Real.sqrt 3 * S / (2 * π * z.im)) ^ 2 / τ.im) *
        (Real.exp (4 * π * 3 * (S / (2 * π * z.im)) ^ 2 / τ.im) *
          Real.exp (-(π * (J : ℝ) ^ 2 * (3 * τ.im / 4)))) := by
  unfold tjF3
  rw [norm_mul, norm_mul (cexp _), Complex.norm_exp, mul_assoc (Real.sqrt 3)]
  exact mul_le_mul (norm_r3_I_leg3_le n)
    (mul_le_mul (Real.exp_le_exp.mpr (re_gauss3_le z τ.im hτ n hs))
      (norm_theta3_le hτ z n J hs) (norm_nonneg _) (Real.exp_pos _).le)
    (by positivity) (Real.sqrt_nonneg _)

/-- **Termwise `s^λ`-coefficients of the `(0, n)`-kernel at `D = −3`**:
`∂_s^λ T^μ_{(0,n)}|₀ = Σ_j ∂_s^λ T_{μ + 2j}|₀`. -/
theorem hasSum_iteratedDeriv_tjF3 {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) (μ : ℤ)
    (hμ : μ = 0 ∨ μ = 1) (n : ℤ) :
    HasSum (fun j : ℤ ↦ iteratedDeriv lam (tjF3 τ z n (μ + 2 * j)) 0)
      (kdM3.twKerTerm lam μ τ z (0, n)) := by
  have hinj : Function.Injective (fun j : ℤ ↦ μ + 2 * j) := fun a b hab ↦ by
    dsimp only at hab
    omega
  have h := hasSum_iteratedDeriv_of_bound (F := fun j s ↦ tjF3 τ z n (μ + 2 * j) s)
    (fun j ↦ differentiable_tjF3 τ z n (μ + 2 * j))
    (fun S ↦ ⟨fun j ↦
      Real.sqrt 3 * Real.exp (π * (Real.sqrt 3 * S / (2 * π * z.im)) ^ 2 / τ.im) *
        (Real.exp (4 * π * 3 * (S / (2 * π * z.im)) ^ 2 / τ.im) *
          Real.exp (-(π * ((μ + 2 * j : ℤ) : ℝ) ^ 2 * (3 * τ.im / 4)))),
      (((summable_exp_theta3 hτ).comp_injective hinj).mul_left _).mul_left _,
      fun j s hs ↦ norm_tjF3_le hτ z n (μ + 2 * j) hs⟩) lam 0
  unfold KDatum.twKerTerm
  have hfun : (fun s ↦ kdM3.twTermD μ τ z s (0, n)) =
      fun s ↦ ∑' j : ℤ, tjF3 τ z n (μ + 2 * j) s :=
    funext fun s ↦ (hasSum_tjF3 hτ z s μ hμ n).tsum_eq.symm
  rw [hfun]
  exact h

/-- **The `J`-terms at `s = 0`, bounded** (Cauchy's estimate on `|s| = πy²/12`):
`|∂_s^λ T_J|₀| ≤ λ! (12/(πy²))^λ √3 e^{−πy²n²/(4v)} e^{πy²/(48v)} e^{−3πJ²v/4}`. -/
theorem norm_iteratedDeriv_tjF3_le {τ : ℂ} (hτ : 0 < τ.im) (z : ℍ) (lam : ℕ) {n : ℤ}
    (hn : 1 ≤ n) (J : ℤ) :
    ‖iteratedDeriv lam (tjF3 τ z n J) 0‖ ≤ lam.factorial *
      (Real.sqrt 3 * Real.exp (-(π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * τ.im))) *
        (Real.exp (π * z.im ^ 2 / (48 * τ.im)) *
          Real.exp (-(π * (J : ℝ) ^ 2 * (3 * τ.im / 4))))) /
      (π * z.im ^ 2 / 12) ^ lam := by
  have hy := z.im_pos
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR : 0 < π * z.im ^ 2 / 12 := by positivity
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le lam hR
    (differentiable_tjF3 τ z n J).diffContOnCl fun s hs ↦ ?_
  have hsR : ‖s‖ = π * z.im ^ 2 / 12 := mem_sphere_zero_iff_norm.mp hs
  have ha : |s.re| ≤ π * z.im ^ 2 / 12 := hsR ▸ Complex.abs_re_le_norm s
  have hb : |s.im| ≤ π * z.im ^ 2 / 12 := hsR ▸ Complex.abs_im_le_norm s
  unfold tjF3
  rw [norm_mul, norm_mul (cexp _), Complex.norm_exp]
  have hre_eq : (-(π * ((z.im : ℂ) * n / r3 + I * r3 * s / (2 * π * z.im)) ^ 2 / τ.im)).re =
      -(π * ((z.im * n / Real.sqrt 3 - Real.sqrt 3 * s.im / (2 * π * z.im)) ^ 2 -
        (Real.sqrt 3 * s.re / (2 * π * z.im)) ^ 2) / τ.im) :=
    re_gaussD (Real.sqrt 3) z.im τ.im h3.ne' hy.ne' n s
  rw [hre_eq]
  set X : ℝ := z.im * n / Real.sqrt 3 - Real.sqrt 3 * s.im / (2 * π * z.im) with hX
  set Y : ℝ := Real.sqrt 3 * s.re / (2 * π * z.im) with hY
  have hXY : z.im ^ 2 * (n : ℝ) ^ 2 / 4 ≤ X ^ 2 - Y ^ 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2py : 0 < 2 * π * z.im := by positivity
    have hb' : |Real.sqrt 3 * s.im / (2 * π * z.im)| ≤ Real.sqrt 3 * z.im / 24 := by
      rw [abs_div, abs_mul, abs_of_pos h3, abs_of_pos h2py, div_le_iff₀ h2py]
      have := mul_le_mul_of_nonneg_left hb h3.le
      nlinarith
    have ha' : |Real.sqrt 3 * s.re / (2 * π * z.im)| ≤ Real.sqrt 3 * z.im / 24 := by
      rw [abs_div, abs_mul, abs_of_pos h3, abs_of_pos h2py, div_le_iff₀ h2py]
      have := mul_le_mul_of_nonneg_left ha h3.le
      nlinarith
    have h18 : Real.sqrt 3 * z.im / 24 = z.im / (8 * Real.sqrt 3) := by
      rw [div_eq_div_iff (by norm_num) (by positivity)]
      linear_combination 8 * z.im * h3sq
    have hX1 : 7 * z.im * n / (8 * Real.sqrt 3) ≤ X := by
      have h1 := le_abs_self (Real.sqrt 3 * s.im / (2 * π * z.im))
      have h2 : Real.sqrt 3 * s.im / (2 * π * z.im) ≤ z.im / (8 * Real.sqrt 3) :=
        h1.trans (h18 ▸ hb')
      have hyn : z.im / (8 * Real.sqrt 3) ≤ z.im * n / (8 * Real.sqrt 3) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have eX : z.im * n / Real.sqrt 3 - z.im * n / (8 * Real.sqrt 3) =
          7 * z.im * n / (8 * Real.sqrt 3) := by ring
      simp only [hX]
      linarith
    have hY1 : Y ^ 2 ≤ (z.im / (8 * Real.sqrt 3)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h18 ▸ ha') 2
    have hX2 : (7 * z.im * n / (8 * Real.sqrt 3)) ^ 2 ≤ X ^ 2 :=
      pow_le_pow_left₀ (by positivity) hX1 2
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hX2' : (7 * z.im * n / (8 * Real.sqrt 3)) ^ 2 =
        49 * (z.im ^ 2 * (n : ℝ) ^ 2) / 192 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, h3sq]
      ring
    have hY2' : (z.im / (8 * Real.sqrt 3)) ^ 2 = z.im ^ 2 / 192 := by
      rw [div_pow, mul_pow, h3sq]
      ring
    have hY2n : z.im ^ 2 / 192 ≤ z.im ^ 2 * (n : ℝ) ^ 2 / 192 := by
      have := mul_le_mul_of_nonneg_left hn2 (sq_nonneg z.im)
      nlinarith
    linarith
  have hθ := norm_theta3_le hτ z n J hsR.le
  have hθ_eq : 4 * π * 3 * (π * z.im ^ 2 / 12 / (2 * π * z.im)) ^ 2 / τ.im =
      π * z.im ^ 2 / (48 * τ.im) := by
    field_simp; ring
  rw [hθ_eq] at hθ
  have hexp : Real.exp (-(π * (X ^ 2 - Y ^ 2) / τ.im)) ≤
      Real.exp (-(π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * τ.im))) := by
    rw [Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left hXY hpi.le
    have h2 := div_le_div_of_nonneg_right h1 hτ.le
    have e : π * (z.im ^ 2 * (n : ℝ) ^ 2 / 4) / τ.im =
        π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * τ.im) := by ring
    linarith
  calc ‖r3 * I * ((leg3 n : ℤ) : ℂ)‖ *
        (Real.exp (-(π * (X ^ 2 - Y ^ 2) / τ.im)) *
          ‖thetaIndexTerm 3 (3 * J) τ ((z.re : ℂ) * n / 3 + s / (2 * π * z.im))‖)
      ≤ Real.sqrt 3 * (Real.exp (-(π * z.im ^ 2 * (n : ℝ) ^ 2 / (4 * τ.im))) *
        (Real.exp (π * z.im ^ 2 / (48 * τ.im)) *
          Real.exp (-(π * (J : ℝ) ^ 2 * (3 * τ.im / 4))))) := by
        have h1 := norm_r3_I_leg3_le n
        gcongr
    _ = _ := by ring

/-- The component `h_{J mod 2}(τ)` of a plus-space cusp form `H`, pairing even `J` with `h₀`
and odd `J` with `h₁`. -/
noncomputable def hMuOf {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (J : ℤ) (τ : ℍ) : ℂ :=
  if Even J then H.hMu0 τ else H.hMu1 τ

@[simp]
theorem hMuOf_two_mul {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (k : ℤ) (τ : ℍ) :
    hMuOf H (2 * k) τ = H.hMu0 τ := by
  unfold hMuOf
  exact ite_eq_left_iff.2 fun h ↦ absurd ⟨k, by ring⟩ h

@[simp]
theorem hMuOf_two_mul_add_one {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1)) (k : ℤ) (τ : ℍ) :
    hMuOf H (2 * k + 1) τ = H.hMu1 τ := by
  unfold hMuOf
  exact ite_eq_right_iff.2 fun h ↦ by
    obtain ⟨m, hm⟩ := h
    omega

/-- **The `(0, n)`-term density at `D = −3` as a sum over all `J ∈ ℤ`**:
`F_z(τ; 0, n) = Σ_{J ∈ ℤ} h_{J mod 2}(τ) \overline{∂_s^λ T_J|₀} v^{λ+½}`. -/
theorem hasSum_termDensity_zero_n {lam : ℕ} (H : PlusCuspForm ((lam : ℤ) + 1))
    (z τ : ℍ) (n : ℤ) :
    HasSum (fun J : ℤ ↦ hMuOf H J τ * conj (iteratedDeriv lam (tjF3 τ z n J) 0) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
      (kdM3.termDensity H z τ (0, n)) := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have h0 : HasSum (fun k : ℤ ↦ hMuOf H (2 * k) τ *
      conj (iteratedDeriv lam (tjF3 τ z n (2 * k)) 0) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
      (H.hMu0 τ * conj (kdM3.twKerTerm lam 0 τ z (0, n)) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    have h := ((Complex.hasSum_conj'.mpr
      (hasSum_iteratedDeriv_tjF3 hτ z lam 0 (Or.inl rfl) n)).mul_left
      (H.hMu0 τ)).mul_right ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
    exact h.congr_fun fun k ↦ by rw [hMuOf_two_mul, zero_add]
  have h1 : HasSum (fun k : ℤ ↦ hMuOf H (2 * k + 1) τ *
      conj (iteratedDeriv lam (tjF3 τ z n (2 * k + 1)) 0) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ))
      (H.hMu1 τ * conj (kdM3.twKerTerm lam 1 τ z (0, n)) *
        ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
    have h := ((Complex.hasSum_conj'.mpr
      (hasSum_iteratedDeriv_tjF3 hτ z lam 1 (Or.inr rfl) n)).mul_left
      (H.hMu1 τ)).mul_right ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)
    exact h.congr_fun fun k ↦ by rw [hMuOf_two_mul_add_one, add_comm 1 (2 * k)]
  have hsum := hasSum_int_even_odd
    (f := fun J : ℤ ↦ hMuOf H J τ * conj (iteratedDeriv lam (tjF3 τ z n J) 0) *
      ((τ.im ^ ((lam : ℝ) + 1 / 2) : ℝ) : ℂ)) h0 h1
  unfold KDatum.termDensity
  rwa [← add_mul] at hsum

end TauTrack.ShimuraKohnen.MinusThree
