import TauTrack.S73.BolzaThetaTransform

/-!
# The two theta moduli at Bolza's `Ω`: `θ[00; 00]⁴ = 2i θ[00; 11]⁴`

S73 (`docs/S73-PLAN.md` §8.24). `BolzaThetaTransform.lean` (§8.23) proved the theta
transformation law in modulus form and the `6 + 4` pattern of `|θ_m(Ω)|`. Here the law for `θ⁴`
with its signs, and from it the exact relation between the two orbits.

## The law for `θ⁴`

For integer characteristics, `θ[m]⁴` depends only on `m mod 2` (`th4_congr`), and each of the
three kinds of generator acts by `θ[m]⁴(M · Ω) = ε(m) det(CΩ + D)² θ[σ m]⁴(Ω)` with `ε(m) = ±1`
(`Cov4`):
* translations: `ε = (−1)^{pa₁² + 2ra₁a₂ + sa₂² + 2pa₁ + 2sa₂}` and `det = 1` (`cov4_transl`);
* rotations: `ε = 1` and `det = ±1` (`cov4_rot`);
* the partial inversion: `((−iτ)^{1/2})⁴ = −τ²`, so `ε = −1` and `det = τ` (`cov4_J1`).

The fourth power removes the square root and the eighth root of unity. The signs compose along a
word (`Cov4.mul`, `εmul`), and `det(CΩ + D)²` as a cocycle (TauCeti's
`siegelFactor_mul_of_isUnit`).

## At Bolza's point

`det(CΩ + D) = −1` for `bolzaSymp` at `Ω` (`det_siegelFactor_bolzaSymp`), so
`θ_i(Ω)⁴ = ε_i θ_{pB i}(Ω)⁴` with the signs `εtab` (`θv_pB`; the signs by `decide`). By the split
of `BolzaTheta.lean`, `θ[00; 00] = P + Q`, `θ[00; 11] = P − Q`, `θ[11; 00] = R + S` and
`θ[11; 11] = S − R`, where `P = A₃B₃`, `Q = A₂B₂`, `R = A₂B₃`, `S = A₃B₂` and `A`, `B` are
genus-one thetas at `τ₁ = 2√−2` and `τ₂ = (4 + 2√−2)/3` (`θv_split`); so `PQ = RS`. The two
relations `θ[11; 00]⁴ = −θ[00; 00]⁴` and `θ[11; 11]⁴ = θ[00; 11]⁴` leave two cases,
`2θ[00; 11]² = (1 ∓ i) θ[00; 00]²` (`quartic_two_cases`). `Im(P Q̄) < 0` (`im_mul_conj_neg`) rules
out the lower sign (`sq_ne_of_im_neg`).

* **`θv_zero_pow_four`: `θ[00; 00](Ω)⁴ = 2i θ[00; 11](Ω)⁴`.**
* **`thetaAbs_six_four`**: `|θ_m(Ω)|⁴` on the six characteristics is twice its value on the
  four; the moduli are in ratio `2^{1/4}`.
* **`θv_pow_four_table`**: `θ_m(Ω)⁴ / θ[00; 00](Ω)⁴` is `1` at `[00; 10], [00; 01], [10; 01],
  [01; 10]`, `−1` at `[11; 00]`, `i/2` at `[10; 00], [01; 00]` and `−i/2` at `[00; 11], [11; 11]`.
* `thetaChi10_sq`: `(−2⁻¹⁴ ∏ θ_m(Ω)²)² = −2⁻³² θ[00; 00](Ω)⁴⁰`.

## Reading

By Thomae's formula [memory], `θ[η_S]⁴` is a constant times the products of the differences of
the branch points within each triple of the splitting `S`. For Bolza's octahedron
`0, ∞, ±1, ±i` the pairs of opposite faces give `2` and the other splittings `4` [hand]: the
ratio `1/2` proved here. Here it comes from the symmetry and the split alone: the stabiliser
fixes the fourth powers up to sign, and the split supplies the one quadratic relation `PQ = RS`.
-/

open Complex Matrix
open scoped Real ComplexConjugate

namespace TauTrack.S73.BolzaThetaRatio

open BolzaTheta BolzaThetaTransform

/-! ## Signs -/

/-- `(−1)ⁿ` as an integer. -/
def sgn (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

theorem cexp_int_mul_pi_I (n : ℤ) : cexp (n * (π * I)) = (sgn n : ℂ) := by
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h : 2 * k % 2 = 0 := by omega
    rw [cexp_eq_of_eq_add k (y := 0) (by push_cast; ring), Complex.exp_zero]
    simp [sgn, h]
  · rw [cexp_eq_of_eq_add k (y := π * I) (by push_cast; ring), Complex.exp_pi_mul_I]
    simp [sgn]

/-! ## The fourth power of a theta constant -/

/-- `θ[m]⁴` for an integer characteristic `m`. -/
noncomputable def th4 (m : Chr) (Ω : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  θ₂ (castR m.1) (castR m.2) Ω ^ 4

/-- **`θ[m]⁴` depends on `m mod 2` only.** -/
theorem th4_congr {m m' : Chr} (ha : ∀ i, 2 ∣ m'.1 i - m.1 i) (hb : ∀ i, 2 ∣ m'.2 i - m.2 i)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) : th4 m' Ω = th4 m Ω := by
  choose k hk using ha
  choose l hl using hb
  have ea : castR m'.1 = fun i => castR m.1 i + 2 * k i := by
    funext i
    have := congrArg (fun z : ℤ => (z : ℝ)) (hk i)
    simp only [castR] at this ⊢
    push_cast at this
    linarith
  have eb : castR m'.2 = fun i => castR m.2 i + 2 * l i := by
    funext i
    have := congrArg (fun z : ℤ => (z : ℝ)) (hl i)
    simp only [castR] at this ⊢
    push_cast at this
    linarith
  have hph : cexp (((π * (castR m.1 0 * l 0 + castR m.1 1 * l 1) : ℝ) : ℂ) * I) ^ 4 = 1 := by
    rw [← Complex.exp_natCast_mul, cexp_eq_of_eq_add (2 * (m.1 0 * l 0 + m.1 1 * l 1)) (y := 0)
      (by simp only [castR]; push_cast; ring), Complex.exp_zero]
  rw [th4, th4, ea, eb, θ₂_add_two_left, θ₂_add_two_right, mul_pow, hph, one_mul]

/-- **Covariance of `θ⁴`**: `M` is symplectic and
`θ[m]⁴(M · Ω) = ε(m) det(CΩ + D)² θ[σ m]⁴(Ω)` on the Siegel space. -/
def Cov4 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (ε : Chr → ℤ) (σ : Chr → Chr) : Prop :=
  M ∈ symplecticGroup (Fin 2) ℤ ∧ ∀ Ω ∈ TauCeti.SiegelUpperHalfSpace 2, ∀ m : Chr,
    th4 m (TauCeti.siegelAction M Ω) =
      (ε m : ℂ) * (TauCeti.siegelFactor M Ω).det ^ 2 * th4 (σ m) Ω

/-- The sign of a product: `m ↦ ε(m) ε'(σ m)`. -/
def εmul (ε : Chr → ℤ) (σ : Chr → Chr) (ε' : Chr → ℤ) (m : Chr) : ℤ := ε m * ε' (σ m)

theorem Cov4.mul {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ} {ε ε' : Chr → ℤ}
    {σ τ : Chr → Chr} (hM : Cov4 M ε σ) (hN : Cov4 N ε' τ) :
    Cov4 (M * N) (εmul ε σ ε') (τ ∘ σ) :=
  ⟨(symplecticGroup (Fin 2) ℤ).mul_mem hM.1 hN.1, fun Ω hΩ m => by
    rw [TauCeti.siegelAction_mul hN.1 hΩ, hM.2 _ (TauCeti.siegelAction_mem hN.1 hΩ), hN.2 _ hΩ,
      TauCeti.siegelFactor_mul_of_isUnit (TauCeti.isUnit_det_siegelFactor hN.1 hΩ), det_mul,
      εmul, Function.comp_apply]
    push_cast
    ring⟩

/-! ## The three kinds of generator -/

def εJ : Chr → ℤ := fun _ => -1

def εR : Chr → ℤ := fun _ => 1

/-- The sign of a translation: `(−1)^{pa₁² + 2ra₁a₂ + sa₂² + 2pa₁ + 2sa₂}`. -/
def εT (p r s : ℤ) (m : Chr) : ℤ :=
  sgn (-(p * m.1 0 ^ 2 + 2 * r * m.1 0 * m.1 1 + s * m.1 1 ^ 2 + 2 * p * m.1 0 + 2 * s * m.1 1))

theorem cov4_transl (p r s : ℤ) : Cov4 (transl p r s) (εT p r s) (σT p r s) := by
  refine ⟨transl_mem p r s, fun Ω _ m => ?_⟩
  have e : castR (σT p r s m).2 = ![castR m.2 0 + p * castR m.1 0 + r * castR m.1 1 + p,
      castR m.2 1 + r * castR m.1 0 + s * castR m.1 1 + s] := by
    funext i
    fin_cases i <;> simp [castR, σT]
  have hph : cexp (((-π * ((p * castR m.1 0 ^ 2 + 2 * r * castR m.1 0 * castR m.1 1 +
      s * castR m.1 1 ^ 2) / 4 + (p * castR m.1 0 + s * castR m.1 1) / 2) : ℝ) : ℂ) * I) ^ 4 =
      (εT p r s m : ℂ) := by
    rw [εT, ← cexp_int_mul_pi_I, ← Complex.exp_natCast_mul]
    congr 1
    simp only [castR]
    push_cast
    ring
  rw [th4, th4, transl, TauCeti.siegelAction_translation, θ₂_transl, mul_pow, hph,
    TauCeti.siegelFactor_translation, det_one, one_pow, mul_one, e]
  rfl

theorem cov4_rot {U V : Matrix (Fin 2) (Fin 2) ℤ} (h : U * V = 1) :
    Cov4 (rot U V) εR (σR U V) := by
  refine ⟨rot_mem h, fun Ω _ m => ?_⟩
  have hdet : V.det * U.det = 1 := by rw [← det_mul, mul_eq_one_comm.1 h, det_one]
  have hn : (TauCeti.siegelFactor (rot U V) Ω).det ^ 2 = 1 := by
    rw [siegelFactor_rot, det_transpose, det_fin_two]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with hv | hv <;>
      · rw [det_fin_two] at hv
        simp only [Matrix.map_apply]
        rw [show ((V 0 0 : ℂ) * V 1 1 - V 0 1 * V 1 0) = ((V 0 0 * V 1 1 - V 0 1 * V 1 0 : ℤ) : ℂ)
          by push_cast; ring, hv]
        simp
  have e1 : castR (σR U V m).1 = ![U 0 0 * castR m.1 0 + U 1 0 * castR m.1 1,
      U 0 1 * castR m.1 0 + U 1 1 * castR m.1 1] := by
    funext i
    fin_cases i <;> simp [castR, σR]
  have e2 : castR (σR U V m).2 = ![V 0 0 * castR m.2 0 + V 0 1 * castR m.2 1,
      V 1 0 * castR m.2 0 + V 1 1 * castR m.2 1] := by
    funext i
    fin_cases i <;> simp [castR, σR]
  simp only [th4, εR, Int.cast_one, one_mul]
  rw [siegelAction_rot h, θ₂_rot h, hn, one_mul, e1, e2]

theorem cov4_J1 : Cov4 J1 εJ σJ := by
  refine ⟨J1_mem, fun Ω hΩ m => ?_⟩
  have e1 : castR (σJ m).1 = ![castR m.2 0, castR m.1 1] := by
    funext i
    fin_cases i <;> simp [castR, σJ]
  have e2 : castR (σJ m).2 = ![-castR m.1 0, castR m.2 1] := by
    funext i
    fin_cases i <;> simp [castR, σJ]
  have hs : ((-I * Ω 0 0) ^ (1 / 2 : ℂ)) ^ 4 = -Ω 0 0 ^ 2 := by
    rw [← Complex.cpow_nat_mul, show ((4 : ℕ) : ℂ) * (1 / 2) = ((2 : ℕ) : ℂ) by push_cast; norm_num,
      Complex.cpow_natCast]
    linear_combination Ω 0 0 ^ 2 * I_sq
  have hph : cexp (π * I * (castR m.1 0 : ℂ) * (castR m.2 0 : ℂ) / 2) ^ 4 = 1 := by
    rw [← Complex.exp_natCast_mul, cexp_eq_of_eq_add (m.1 0 * m.2 0) (y := 0)
      (by simp only [castR]; push_cast; ring), Complex.exp_zero]
  simp only [th4, εJ]
  rw [θ₂_J1 _ _ hΩ, mul_pow, mul_pow, hs, hph, siegelFactor_J1, det_fin_two_of, e1, e2]
  push_cast
  ring

/-! ## Bolza's point -/

/-- The sign of `bolzaSymp`, read off the word `bolzaSymp_word`. -/
def εB : Chr → ℤ :=
  εmul (εmul (εmul (εmul (εmul (εmul (εmul εJ σJ εR) (σR Uu Vu ∘ σJ) εJ)
    (σJ ∘ σR Uu Vu ∘ σJ) εR) (σR Un Un ∘ σJ ∘ σR Uu Vu ∘ σJ) (εT 0 0 1))
    (σT 0 0 1 ∘ σR Un Un ∘ σJ ∘ σR Uu Vu ∘ σJ) εR)
    (σR Ul Vl ∘ σT 0 0 1 ∘ σR Un Un ∘ σJ ∘ σR Uu Vu ∘ σJ) (εT 0 1 0))
    (σT 0 1 0 ∘ σR Ul Vl ∘ σT 0 0 1 ∘ σR Un Un ∘ σJ ∘ σR Uu Vu ∘ σJ) εR

theorem cov4_bolza : Cov4 BolzaPeriod.bolzaSymp εB σB := by
  rw [bolzaSymp_word]
  exact ((((((cov4_J1.mul (cov4_rot Uu_mul)).mul cov4_J1).mul (cov4_rot Un_mul)).mul
    (cov4_transl 0 0 1)).mul (cov4_rot Ul_mul)).mul (cov4_transl 0 1 0)).mul (cov4_rot Us_mul)

/-- The signs on the ten even characteristics (indices of `evenChar`). -/
def εtab : Fin 10 → ℤ := ![1, -1, 1, -1, 1, 1, -1, 1, -1, 1]

theorem εB_evenZ (i : Fin 10) : εB (evenZ i) = εtab i := by
  revert i
  decide

/-- `det(CΩ + D) = −1` for `bolzaSymp` at `Ω`. -/
theorem det_siegelFactor_bolzaSymp :
    (TauCeti.siegelFactor BolzaPeriod.bolzaSymp BolzaPeriod.Ω).det = -1 := by
  rw [BolzaPeriod.siegelFactor_bolzaSymp, det_fin_two_of]
  linear_combination (1 / 3 : ℂ) * BolzaPeriod.ω_sq

/-- The ten even theta constants at `Ω`. -/
noncomputable def θv (i : Fin 10) : ℂ :=
  θ₂ (toR (evenChar i).1) (toR (evenChar i).2) BolzaPeriod.Ω

theorem th4_evenZ (i : Fin 10) : th4 (evenZ i) BolzaPeriod.Ω = θv i ^ 4 := by
  rw [th4, (castR_evenZ i).1, (castR_evenZ i).2, θv]

/-- **`θ_i(Ω)⁴ = ε_i θ_{pB i}(Ω)⁴`.** -/
theorem θv_pB (i : Fin 10) : θv i ^ 4 = εtab i * θv (pB i) ^ 4 := by
  have h := cov4_bolza.2 _ BolzaPeriod.Ω_mem (evenZ i)
  rw [BolzaPeriod.siegelAction_bolzaSymp, det_siegelFactor_bolzaSymp, εB_evenZ,
    th4_congr (σB_evenZ i).1 (σB_evenZ i).2, th4_evenZ, th4_evenZ] at h
  rw [h]
  ring

/-- The swap `x₁ ↔ x₂`: `θ_{pS i}(Ω) = θ_i(Ω)`. -/
theorem θv_pS (i : Fin 10) : θv (pS i) = θv i := by
  rw [θv, θv, (evenChar_pS i).1, (evenChar_pS i).2, toR_vec, toR_vec, Ω_eq]
  exact θ₂_swap (toR (evenChar i).1) (toR (evenChar i).2) _ _

/-! ## The split at four characteristics -/

/-- `Θ₀₀(τ₁)`, `τ₁ = 2√−2`. -/
noncomputable def A3 : ℂ := Θ 0 0 (2 * (α₀ + β₀))

/-- `Θ[½; 0](τ₁)`. -/
noncomputable def A2 : ℂ := Θ (1 / 2) 0 (2 * (α₀ + β₀))

/-- `Θ₀₀(τ₂)`, `τ₂ = (4 + 2√−2)/3`. -/
noncomputable def B3 : ℂ := Θ 0 0 (2 * (α₀ - β₀))

/-- `Θ[½; 0](τ₂)`. -/
noncomputable def B2 : ℂ := Θ (1 / 2) 0 (2 * (α₀ - β₀))

theorem Θ_one_zero (d : ℝ) (τ : ℂ) : Θ 1 d τ = Θ 0 d τ := by
  simpa using Θ_add_one 0 d τ

/-- **The split at `[00; 00]`, `[00; 11]`, `[11; 00]`, `[11; 11]`.** -/
theorem θv_split : θv 0 = A3 * B3 + A2 * B2 ∧ θv 3 = A3 * B3 - A2 * B2 ∧
    θv 8 = A2 * B3 + A3 * B2 ∧ θv 9 = A3 * B2 - A2 * B3 := by
  have hc₁ : ((0 : ℝ) + 0) / 4 = 0 := by norm_num
  have hc₂ : ((0 : ℝ) - 0) / 4 = 0 := by norm_num
  have hd₁ : ((0 : ℝ) + 0) / 2 = 0 := by norm_num
  have hd₂ : ((0 : ℝ) - 0) / 2 = 0 := by norm_num
  have he₁ : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  have he₂ : ((1 : ℝ) - 1) / 2 = 0 := by norm_num
  have hf₁ : ((1 : ℝ) + 1) / 4 = 1 / 2 := by norm_num
  have hf₂ : ((1 : ℝ) - 1) / 4 = 0 := by norm_num
  have hm : cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
    rw [show 2 * π * I * ((1 / 2 : ℝ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  have hp : cexp (2 * π * I * ((1 : ℝ) : ℂ)) = 1 := by
    rw [show 2 * π * I * ((1 : ℝ) : ℂ) = 2 * π * I by push_cast; ring, Complex.exp_two_pi_mul_I]
  have h0 : cexp (2 * π * I * ((0 : ℝ) : ℂ)) = 1 := by simp
  simp only [θv, A3, A2, B3, B2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show toR (evenChar 0).1 = ![0, 0] by funext j; fin_cases j <;> simp [toR, evenChar],
      show toR (evenChar 0).2 = ![0, 0] by funext j; fin_cases j <;> simp [toR, evenChar],
      Ω_eq, θ₂_split _ _ α₀ β₀ im_τ₁_pos im_τ₂_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hc₁, hc₂, hd₁, hd₂, zero_add]
  · rw [show toR (evenChar 3).1 = ![0, 0] by funext j; fin_cases j <;> simp [toR, evenChar],
      show toR (evenChar 3).2 = ![1, 1] by funext j; fin_cases j <;> simp [toR, evenChar],
      Ω_eq, θ₂_split _ _ α₀ β₀ im_τ₁_pos im_τ₂_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hc₁, hc₂, he₁, he₂, zero_add, Θ_one_right, Θ_one_right, h0, hm]
    ring
  · rw [show toR (evenChar 8).1 = ![1, 1] by funext j; fin_cases j <;> simp [toR, evenChar],
      show toR (evenChar 8).2 = ![0, 0] by funext j; fin_cases j <;> simp [toR, evenChar],
      Ω_eq, θ₂_split _ _ α₀ β₀ im_τ₁_pos im_τ₂_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hf₁, hf₂, hd₁, hd₂, add_halves, zero_add, Θ_one_zero]
  · rw [show toR (evenChar 9).1 = ![1, 1] by funext j; fin_cases j <;> simp [toR, evenChar],
      show toR (evenChar 9).2 = ![1, 1] by funext j; fin_cases j <;> simp [toR, evenChar],
      Ω_eq, θ₂_split _ _ α₀ β₀ im_τ₁_pos im_τ₂_pos]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hf₁, hf₂, he₁, he₂, add_halves, zero_add, Θ_one_right, Θ_one_right, hm, hp,
      Θ_one_zero]
    ring

/-! ## The algebra: two cases -/

/-- From `U⁴ = −X⁴`, `V⁴ = Y⁴` and `U² − V² = X² − Y²`, with `X ≠ 0`:
`2Y² = (1 ∓ i) X²`. -/
theorem quartic_two_cases {X Y U V : ℂ} (hX : X ≠ 0) (hs : U ^ 2 - V ^ 2 = X ^ 2 - Y ^ 2)
    (hU : U ^ 4 = -X ^ 4) (hV : V ^ 4 = Y ^ 4) :
    2 * Y ^ 2 = (1 - I) * X ^ 2 ∨ 2 * Y ^ 2 = (1 + I) * X ^ 2 := by
  have h1 : (U ^ 2 - I * X ^ 2) * (U ^ 2 + I * X ^ 2) = 0 := by
    linear_combination hU - X ^ 4 * I_sq
  have h2 : (V ^ 2 - Y ^ 2) * (V ^ 2 + Y ^ 2) = 0 := by
    linear_combination hV
  rcases mul_eq_zero.1 h2 with hv | hv
  · exfalso
    have hu : U ^ 2 = X ^ 2 := by linear_combination hs + hv
    have h4 : X ^ 4 = 0 := by linear_combination (1 / 2 : ℂ) * hU - (U ^ 2 + X ^ 2) / 2 * hu
    exact hX ((pow_eq_zero_iff (by norm_num)).1 h4)
  · rcases mul_eq_zero.1 h1 with hu | hu
    · left
      linear_combination hs + hv - hu
    · right
      linear_combination hs + hv - hu

/-- With `X = P + Q` and `Y = P − Q`, `2Y² = (1 + i)X²` forces `Im(PQ̄) ≥ 0` when `|Q| < |P|`. -/
theorem sq_ne_of_im_neg {P Q : ℂ} (hX : P + Q ≠ 0) (hre : normSq Q < normSq P)
    (him : (P * conj Q).im < 0) : 2 * (P - Q) ^ 2 ≠ (1 + I) * (P + Q) ^ 2 := by
  intro h
  have e1 : (P - Q) * conj (P + Q) =
      ((normSq P - normSq Q : ℝ) : ℂ) + ((2 * (P * conj Q).im : ℝ) : ℂ) * I := by
    apply Complex.ext <;>
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  have h3 : 2 * ((P - Q) * conj (P + Q)) ^ 2 = (1 + I) * ((P + Q) * conj (P + Q)) ^ 2 := by
    linear_combination (conj (P + Q)) ^ 2 * h
  rw [e1, Complex.mul_conj] at h3
  generalize (P * conj Q).im = y at h3 him
  have h4 := congrArg Complex.im h3
  simp [pow_two, Complex.mul_im, Complex.mul_re] at h4
  have hs : 0 < normSq (P + Q) := Complex.normSq_pos.2 hX
  nlinarith [mul_pos (sub_pos.2 hre) (neg_pos.2 him), mul_pos hs hs]

/-! ## The sign: `Im(P Q̄) < 0` -/

/-- `Im(4 e^{πi(τ₁ + τ₂)/4}) = 2√3 e^{−πy}`. -/
theorem im_lead :
    ((2 * thTerm (1 / 2) 0 (2 * (α₀ + β₀)) 0) * (2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0)).im =
      2 * Real.sqrt 3 * Real.exp (-π * yB) := by
  rw [thTerm_half_zero, thTerm_half_zero, show 2 * cexp (π * I * (2 * (α₀ + β₀)) / 4) *
    (2 * cexp (π * I * (2 * (α₀ - β₀)) / 4)) = 4 * cexp (π * I * (2 * (α₀ + β₀)) / 4 +
    π * I * (2 * (α₀ - β₀)) / 4) by rw [Complex.exp_add]; ring]
  have h : π * I * (2 * (α₀ + β₀)) / 4 + π * I * (2 * (α₀ - β₀)) / 4 =
      ((-π * yB : ℝ) : ℂ) + ((π / 3 : ℝ) : ℂ) * I := by
    simp only [α₀, β₀, BolzaPeriod.ω, yB]
    push_cast
    linear_combination (2 * π * Real.sqrt 2 / 3 : ℂ) * Complex.I_sq
  rw [h]
  simp only [Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]
  norm_num [Real.sin_pi_div_three]
  ring

/-- **`Im(P Q̄) < 0`** for `P = A₃B₃`, `Q = A₂B₂`. -/
theorem im_mul_conj_neg : (A3 * B3 * conj (A2 * B2)).im < 0 := by
  set A := A3 * B3
  set B := A2 * B2
  set L := (2 * thTerm (1 / 2) 0 (2 * (α₀ + β₀)) 0) * (2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0)
  have hA : ‖A - 1‖ ≤ 0.1654 := by
    have h := norm_mul_sub_mul_le (bd₁_zero 0) (by simp : ‖(1 : ℂ)‖ ≤ 1) (bd₂_zero 0)
      (by simp : ‖(1 : ℂ)‖ ≤ 1)
    rw [mul_one] at h
    exact h.trans (by norm_num)
  have hL1 : ‖2 * thTerm (1 / 2) 0 (2 * (α₀ + β₀)) 0‖ ≤ 0.222 := by
    rw [norm_mul, norm_thTerm_τ₁ (1 / 2) 0 0 12 (by norm_num)]
    have := (qB_pow_le 12).trans (by norm_num : (0.832 : ℝ) ^ 12 ≤ 0.111)
    simp only [Complex.norm_ofNat]
    linarith
  have hL2 : ‖2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0‖ ≤ 0.96 := by
    rw [norm_mul, norm_thTerm_τ₂ (1 / 2) 0 0 4 (by norm_num)]
    have := (qB_pow_le 4).trans (by norm_num : (0.832 : ℝ) ^ 4 ≤ 0.48)
    simp only [Complex.norm_ofNat]
    linarith
  have hB : ‖B - L‖ ≤ 0.0252 :=
    (norm_mul_sub_mul_le bd₁_half_zero hL1 bd₂_half_zero hL2).trans (by norm_num)
  have hBn : ‖B‖ ≤ 0.2384 := by
    rw [norm_mul]
    exact (mul_le_mul (bd₁_half 0) (bd₂_half 0) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have h3 : (1.732 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hLim : 0.1721 ≤ L.im := by
    rw [im_lead]
    nlinarith [exp_neg_pi_yB_ge]
  have e : (A * conj B).im = -L.im - (B - L).im + ((A - 1) * conj B).im := by
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  have r1 := (abs_le.1 (Complex.abs_im_le_norm ((A - 1) * conj B))).2
  have r2 := (abs_le.1 (Complex.abs_im_le_norm (B - L))).1
  rw [norm_mul, Complex.norm_conj] at r1
  have hp : ‖A - 1‖ * ‖B‖ ≤ 0.1654 * 0.2384 :=
    mul_le_mul hA hBn (norm_nonneg _) (by norm_num)
  rw [e]
  nlinarith

theorem normSq_lt : normSq (A2 * B2) < normSq (A3 * B3) := by
  have hA : ‖A3 * B3 - 1‖ ≤ 0.1654 := by
    have h := norm_mul_sub_mul_le (bd₁_zero 0) (by simp : ‖(1 : ℂ)‖ ≤ 1) (bd₂_zero 0)
      (by simp : ‖(1 : ℂ)‖ ≤ 1)
    rw [mul_one] at h
    exact h.trans (by norm_num)
  have hBn : ‖A2 * B2‖ ≤ 0.2384 := by
    rw [norm_mul]
    exact (mul_le_mul (bd₁_half 0) (bd₂_half 0) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hAn : 0.8346 ≤ ‖A3 * B3‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - A3 * B3)
    rw [sub_sub_cancel, norm_sub_rev] at this
    simp only [norm_one] at this
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg (A2 * B2)]

/-! ## The ratio -/

/-- **`θ[00; 00](Ω)⁴ = 2i θ[00; 11](Ω)⁴`.** -/
theorem θv_zero_pow_four : θv 0 ^ 4 = 2 * I * θv 3 ^ 4 := by
  obtain ⟨h0, h3, h8, h9⟩ := θv_split
  have hX : θv 0 ≠ 0 := θ₂_evenChar_ne_zero 0
  have r01 := θv_pB 0
  have r18 := θv_pB 1
  have r93 := θv_pB 9
  rw [show pB 0 = 1 by decide, show εtab 0 = 1 by decide] at r01
  rw [show pB 1 = 8 by decide, show εtab 1 = -1 by decide] at r18
  rw [show pB 9 = 3 by decide, show εtab 9 = 1 by decide] at r93
  push_cast at r01 r18 r93
  have hU : θv 8 ^ 4 = -θv 0 ^ 4 := by linear_combination r01 + r18
  have hV : θv 9 ^ 4 = θv 3 ^ 4 := by linear_combination r93
  have hs : θv 8 ^ 2 - θv 9 ^ 2 = θv 0 ^ 2 - θv 3 ^ 2 := by
    rw [h0, h3, h8, h9]
    ring
  rcases quartic_two_cases hX hs hU hV with h | h
  · linear_combination (-I / 2) * (2 * θv 3 ^ 2 + (1 - I) * θv 0 ^ 2) * h +
      θv 0 ^ 4 * (1 - I / 2) * I_sq
  · exfalso
    rw [h0, h3] at h
    rw [h0] at hX
    exact sq_ne_of_im_neg hX normSq_lt im_mul_conj_neg h

/-- **The fourth powers of the ten theta constants at `Ω`**, relative to `θ[00; 00](Ω)⁴`. -/
theorem θv_pow_four_table :
    θv 1 ^ 4 = θv 0 ^ 4 ∧ θv 2 ^ 4 = θv 0 ^ 4 ∧ θv 3 ^ 4 = -(I / 2) * θv 0 ^ 4 ∧
      θv 4 ^ 4 = I / 2 * θv 0 ^ 4 ∧ θv 5 ^ 4 = θv 0 ^ 4 ∧ θv 6 ^ 4 = I / 2 * θv 0 ^ 4 ∧
      θv 7 ^ 4 = θv 0 ^ 4 ∧ θv 8 ^ 4 = -θv 0 ^ 4 ∧ θv 9 ^ 4 = -(I / 2) * θv 0 ^ 4 := by
  have r01 := θv_pB 0
  have r18 := θv_pB 1
  have r85 := θv_pB 8
  have r93 := θv_pB 9
  have r69 := θv_pB 6
  rw [show pB 0 = 1 by decide, show εtab 0 = 1 by decide] at r01
  rw [show pB 1 = 8 by decide, show εtab 1 = -1 by decide] at r18
  rw [show pB 8 = 5 by decide, show εtab 8 = -1 by decide] at r85
  rw [show pB 9 = 3 by decide, show εtab 9 = 1 by decide] at r93
  rw [show pB 6 = 9 by decide, show εtab 6 = -1 by decide] at r69
  push_cast at r01 r18 r85 r93 r69
  have s12 := θv_pS 1
  have s64 := θv_pS 6
  have s57 := θv_pS 5
  rw [show pS 1 = 2 by decide] at s12
  rw [show pS 6 = 4 by decide] at s64
  rw [show pS 5 = 7 by decide] at s57
  have m := θv_zero_pow_four
  have c3 : θv 3 ^ 4 = -(I / 2) * θv 0 ^ 4 := by
    linear_combination (I / 2) * m + θv 3 ^ 4 * I_sq
  refine ⟨by linear_combination -r01, by rw [s12]; linear_combination -r01, c3, ?_,
    by linear_combination r85 - r01 - r18, ?_, by rw [s57]; linear_combination r85 - r01 - r18,
    by linear_combination r01 + r18, by linear_combination r93 + c3⟩
  · rw [s64]
    linear_combination r69 - r93 - c3
  · linear_combination r69 - r93 - c3

/-- **The two moduli**: `|θ[00; 00](Ω)|⁴ = 2 |θ[00; 11](Ω)|⁴`. -/
theorem thetaAbs_zero_pow_four : thetaAbs 0 ^ 4 = 2 * thetaAbs 3 ^ 4 := by
  have h := congrArg norm θv_zero_pow_four
  simp only [norm_pow, norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_one] at h
  exact h

/-- **On the six characteristics `|θ_m(Ω)|⁴` is twice its value on the four.** -/
theorem thetaAbs_six_four {i j : Fin 10} (hi : i ∈ ({0, 1, 2, 5, 7, 8} : Finset (Fin 10)))
    (hj : j ∈ ({3, 4, 6, 9} : Finset (Fin 10))) : thetaAbs i ^ 4 = 2 * thetaAbs j ^ 4 := by
  rw [thetaAbs_orbit_six i hi, thetaAbs_orbit_four j hj]
  exact thetaAbs_zero_pow_four

/-- The table as a function of the index. -/
noncomputable def ctab : Fin 10 → ℂ := ![1, 1, 1, -(I / 2), I / 2, 1, I / 2, 1, -1, -(I / 2)]

theorem θv_pow_four_eq (i : Fin 10) : θv i ^ 4 = ctab i * θv 0 ^ 4 := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := θv_pow_four_table
  fin_cases i <;> simp [ctab, t1, t2, t3, t4, t5, t6, t7, t8, t9]

/-- **Igusa's theta form of `χ₁₀` at `Ω`**: `(−2⁻¹⁴ ∏ θ_m(Ω)²)² = −2⁻³² θ[00; 00](Ω)⁴⁰`. -/
theorem thetaChi10_sq :
    (-(1 / 2 ^ 14 : ℂ) * ∏ i : Fin 10, θv i ^ 2) ^ 2 = -(1 / 2 ^ 32) * θv 0 ^ 40 := by
  have hp : (∏ i : Fin 10, θv i ^ 2) ^ 2 = ∏ i : Fin 10, θv i ^ 4 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by ring
  have hq : ∏ i : Fin 10, θv i ^ 4 = (∏ i : Fin 10, ctab i) * (θv 0 ^ 4) ^ 10 := by
    rw [Finset.prod_congr rfl (fun i _ => θv_pow_four_eq i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc : ∏ i : Fin 10, ctab i = -1 / 16 := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, ctab, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    linear_combination (-(I ^ 2 - 1) / 16) * I_sq
  rw [mul_pow, hp, hq, hc]
  ring

end TauTrack.S73.BolzaThetaRatio
