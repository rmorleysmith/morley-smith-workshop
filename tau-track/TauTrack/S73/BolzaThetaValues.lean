import TauTrack.S73.BolzaThetaRatio

/-!
# The ten theta values at Bolza's `Ω`: five equal, and the rest by eighth roots of unity

S73 (`docs/S73-PLAN.md` §8.25). `BolzaThetaRatio.lean` (§8.24) proved the law for `θ⁴` and
`θ[00; 00]⁴ = 2i θ[00; 11]⁴`. Here the law for `θ²`, which keeps a fourth root of unity, and from
it the values themselves.

## The law for `θ²`

For integer characteristics `θ[m]²` depends only on `m mod 2` (`th2_congr`), and each kind of
generator acts by `θ[m]²(M · Ω) = i^{k(m)} det(CΩ + D) θ[σ m]²(Ω)` (`Cov2`):
* translations: `k = −(pa₁² + 2ra₁a₂ + sa₂² + 2pa₁ + 2sa₂)`, `det = 1` (`cov2_transl`);
* rotations with `det V = d = ±1`: `k = 1 − d`, `det = d` (`cov2_rot`);
* the partial inversion: `((−iτ)^{1/2})² = −iτ`, so `k = 3 + 2a₁b₁` and `det = τ` (`cov2_J1`).

Squaring removes the branch of the square root but keeps `i^k`. The exponents add along a word
(`Cov2.mul`, `kmul`), and `det(CΩ + D)` is TauCeti's cocycle.

## At Bolza's point

With `det(CΩ + D) = −1`, `θ_i(Ω)² = i^{e_i} θ_{pB i}(Ω)²`, where
`e = (0, 3, 0, 3, 0, 0, 3, 0, 1, 2)` (`θv_sq_pB`; the exponents by `decide`). Each relation
`x² = y²` leaves `x = ±y`, and the sign is read off a leading term: if `‖x − ℓ‖ < ‖ℓ‖` and
`Re(y ℓ̄) ≥ 0` then `x ≠ −y` (`ne_neg_of_near`). The leading terms are `1`,
`2e^{−πy/4} e^{πi/12}` (`a = (1, 0)`) and `2e^{−πy/4} e^{πi/3}` (`a = (1, 1)`) (`ℓ10_eq`,
`ℓ11_eq`).

* **`θv_values`**, with `ζ = e^{πi/4}`:
  `θ[00; 10] = θ[00; 01] = θ[10; 01] = θ[01; 10] = θ[00; 00]`, `θ[11; 00] = ζ θ[00; 00]`,
  `θ[10; 00] = θ[01; 00] = ζ θ[00; 11]`, `θ[11; 11] = i θ[00; 11]` and
  `2 θ[00; 11]² = (1 − i) θ[00; 00]²`.
* **`θv_three`**: `θ[00; 11](Ω) = κ θ[00; 00](Ω)` with `κ = 2^{−1/4} e^{−πi/8}`.

So every even theta constant at `Ω` is `θ[00; 00](Ω)` times an explicit constant: `1` (five
times), `e^{πi/4}`, and `2^{−1/4}` times `e^{−πi/8}`, `e^{πi/8}` (twice) and `e^{3πi/8}`.
-/

open Complex Matrix
open scoped Real ComplexConjugate

namespace TauTrack.S73.BolzaThetaValues

open BolzaTheta BolzaThetaTransform BolzaThetaRatio

/-! ## Powers of `i` -/

theorem cexp_int_mul (z : ℂ) (n : ℤ) : cexp (n * z) = cexp z ^ n := by
  rcases n with k | k
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, Complex.exp_natCast_mul]
  · have h : ((Int.negSucc k : ℤ) : ℂ) * z = -(((k + 1 : ℕ) : ℂ) * z) := by
      rw [Int.cast_negSucc]
      push_cast
      ring
    rw [h, Complex.exp_neg, Complex.exp_natCast_mul, zpow_negSucc]

theorem cexp_half_pi_I : cexp (π / 2 * I) = I := by
  rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  ring

theorem cexp_int_mul_half_pi_I (n : ℤ) : cexp (n * (π / 2 * I)) = I ^ n := by
  rw [cexp_int_mul, cexp_half_pi_I]

theorem I_zpow_emod (n : ℤ) : I ^ n = I ^ (n % 4) := by
  have h4 : I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]
    norm_num
  obtain ⟨q, hq⟩ : ∃ q : ℤ, n = n % 4 + 4 * q := ⟨n / 4, by omega⟩
  conv_lhs => rw [hq]
  rw [zpow_add₀ Complex.I_ne_zero, _root_.zpow_mul, h4, _root_.one_zpow, mul_one]

/-! ## The square of a theta constant -/

/-- `θ[m]²` for an integer characteristic `m`. -/
noncomputable def th2 (m : Chr) (Ω : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  θ₂ (castR m.1) (castR m.2) Ω ^ 2

/-- **`θ[m]²` depends on `m mod 2` only.** -/
theorem th2_congr {m m' : Chr} (ha : ∀ i, 2 ∣ m'.1 i - m.1 i) (hb : ∀ i, 2 ∣ m'.2 i - m.2 i)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) : th2 m' Ω = th2 m Ω := by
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
  have hph : cexp (((π * (castR m.1 0 * l 0 + castR m.1 1 * l 1) : ℝ) : ℂ) * I) ^ 2 = 1 := by
    rw [← Complex.exp_natCast_mul, cexp_eq_of_eq_add (m.1 0 * l 0 + m.1 1 * l 1) (y := 0)
      (by simp only [castR]; push_cast; ring), Complex.exp_zero]
  rw [th2, th2, ea, eb, θ₂_add_two_left, θ₂_add_two_right, mul_pow, hph, one_mul]

/-- **Covariance of `θ²`**: `θ[m]²(M · Ω) = i^{k(m)} det(CΩ + D) θ[σ m]²(Ω)`. -/
def Cov2 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) (k : Chr → ℤ) (σ : Chr → Chr) : Prop :=
  M ∈ symplecticGroup (Fin 2) ℤ ∧ ∀ Ω ∈ TauCeti.SiegelUpperHalfSpace 2, ∀ m : Chr,
    th2 m (TauCeti.siegelAction M Ω) = I ^ (k m) * (TauCeti.siegelFactor M Ω).det * th2 (σ m) Ω

/-- The exponent of a product: `m ↦ k(m) + k'(σ m)`. -/
def kmul (k : Chr → ℤ) (σ : Chr → Chr) (k' : Chr → ℤ) (m : Chr) : ℤ := k m + k' (σ m)

theorem Cov2.mul {M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ} {k k' : Chr → ℤ}
    {σ τ : Chr → Chr} (hM : Cov2 M k σ) (hN : Cov2 N k' τ) :
    Cov2 (M * N) (kmul k σ k') (τ ∘ σ) :=
  ⟨(symplecticGroup (Fin 2) ℤ).mul_mem hM.1 hN.1, fun Ω hΩ m => by
    rw [TauCeti.siegelAction_mul hN.1 hΩ, hM.2 _ (TauCeti.siegelAction_mem hN.1 hΩ), hN.2 _ hΩ,
      TauCeti.siegelFactor_mul_of_isUnit (TauCeti.isUnit_det_siegelFactor hN.1 hΩ), det_mul,
      kmul, Function.comp_apply, zpow_add₀ Complex.I_ne_zero]
    ring⟩

/-! ## The three kinds of generator -/

/-- The exponent of a translation. -/
def kT (p r s : ℤ) (m : Chr) : ℤ :=
  -(p * m.1 0 ^ 2 + 2 * r * m.1 0 * m.1 1 + s * m.1 1 ^ 2 + 2 * p * m.1 0 + 2 * s * m.1 1)

/-- The exponent of a rotation with `det V = d`. -/
def kR (d : ℤ) : Chr → ℤ := fun _ => 1 - d

/-- The exponent of the partial inversion. -/
def kJ (m : Chr) : ℤ := 3 + 2 * (m.1 0 * m.2 0)

theorem cov2_transl (p r s : ℤ) : Cov2 (transl p r s) (kT p r s) (σT p r s) := by
  refine ⟨transl_mem p r s, fun Ω _ m => ?_⟩
  have e : castR (σT p r s m).2 = ![castR m.2 0 + p * castR m.1 0 + r * castR m.1 1 + p,
      castR m.2 1 + r * castR m.1 0 + s * castR m.1 1 + s] := by
    funext i
    fin_cases i <;> simp [castR, σT]
  have hph : cexp (((-π * ((p * castR m.1 0 ^ 2 + 2 * r * castR m.1 0 * castR m.1 1 +
      s * castR m.1 1 ^ 2) / 4 + (p * castR m.1 0 + s * castR m.1 1) / 2) : ℝ) : ℂ) * I) ^ 2 =
      I ^ (kT p r s m) := by
    rw [kT, ← cexp_int_mul_half_pi_I, ← Complex.exp_natCast_mul]
    congr 1
    simp only [castR]
    push_cast
    ring
  rw [th2, th2, transl, TauCeti.siegelAction_translation, θ₂_transl, mul_pow, hph,
    TauCeti.siegelFactor_translation, det_one, mul_one, e]
  rfl

theorem cov2_rot {U V : Matrix (Fin 2) (Fin 2) ℤ} (h : U * V = 1) (d : ℤ) (hd : V.det = d) :
    Cov2 (rot U V) (kR d) (σR U V) := by
  refine ⟨rot_mem h, fun Ω _ m => ?_⟩
  have hdet : V.det * U.det = 1 := by rw [← det_mul, mul_eq_one_comm.1 h, det_one]
  have hQ : (TauCeti.siegelFactor (rot U V) Ω).det = (d : ℂ) := by
    rw [siegelFactor_rot, det_transpose, det_fin_two, ← hd, det_fin_two]
    simp only [Matrix.map_apply]
    push_cast
    ring
  have hk : I ^ (kR d m) * (d : ℂ) = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with hv | hv <;> rw [hd] at hv <;>
      simp [kR, hv]
  have e1 : castR (σR U V m).1 = ![U 0 0 * castR m.1 0 + U 1 0 * castR m.1 1,
      U 0 1 * castR m.1 0 + U 1 1 * castR m.1 1] := by
    funext i
    fin_cases i <;> simp [castR, σR]
  have e2 : castR (σR U V m).2 = ![V 0 0 * castR m.2 0 + V 0 1 * castR m.2 1,
      V 1 0 * castR m.2 0 + V 1 1 * castR m.2 1] := by
    funext i
    fin_cases i <;> simp [castR, σR]
  rw [th2, th2, siegelAction_rot h, θ₂_rot h, hQ, hk, one_mul, e1, e2]

theorem cov2_J1 : Cov2 J1 kJ σJ := by
  refine ⟨J1_mem, fun Ω hΩ m => ?_⟩
  have e1 : castR (σJ m).1 = ![castR m.2 0, castR m.1 1] := by
    funext i
    fin_cases i <;> simp [castR, σJ]
  have e2 : castR (σJ m).2 = ![-castR m.1 0, castR m.2 1] := by
    funext i
    fin_cases i <;> simp [castR, σJ]
  have hs : ((-I * Ω 0 0) ^ (1 / 2 : ℂ)) ^ 2 = -I * Ω 0 0 := by
    rw [← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by push_cast; norm_num,
      Complex.cpow_one]
  have hph : cexp (π * I * (castR m.1 0 : ℂ) * (castR m.2 0 : ℂ) / 2) ^ 2 =
      I ^ (2 * (m.1 0 * m.2 0)) := by
    rw [← cexp_int_mul_half_pi_I, ← Complex.exp_natCast_mul]
    congr 1
    simp only [castR]
    push_cast
    ring
  have h3 : I ^ (3 : ℤ) = -I := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ, Complex.I_sq]
    ring
  rw [th2, th2, θ₂_J1 _ _ hΩ, mul_pow, mul_pow, hs, hph, siegelFactor_J1, det_fin_two_of, e1, e2,
    kJ, zpow_add₀ Complex.I_ne_zero, h3]
  ring

/-! ## Bolza's point -/

theorem det_Vu : Vu.det = 1 := by rw [Vu, det_fin_two_of]; norm_num
theorem det_Un : Un.det = -1 := by rw [Un, det_fin_two_of]; norm_num
theorem det_Vl : Vl.det = 1 := by rw [Vl, det_fin_two_of]; norm_num
theorem det_Us : Us.det = -1 := by rw [Us, det_fin_two_of]; norm_num

/-- The exponent of `bolzaSymp`, read off the word `bolzaSymp_word`. -/
def kB : Chr → ℤ :=
  kmul (kmul (kmul (kmul (kmul (kmul (kmul kJ σJ (kR 1)) (σR Uu Vu ∘ σJ) kJ)
    (σJ ∘ σR Uu Vu ∘ σJ) (kR (-1))) (σR Un Un ∘ σJ ∘ σR Uu Vu ∘ σJ) (kT 0 0 1))
    (σT 0 0 1 ∘ σR Un Un ∘ σJ ∘ σR Uu Vu ∘ σJ) (kR 1))
    (σR Ul Vl ∘ σT 0 0 1 ∘ σR Un Un ∘ σJ ∘ σR Uu Vu ∘ σJ) (kT 0 1 0))
    (σT 0 1 0 ∘ σR Ul Vl ∘ σT 0 0 1 ∘ σR Un Un ∘ σJ ∘ σR Uu Vu ∘ σJ) (kR (-1))

theorem cov2_bolza : Cov2 BolzaPeriod.bolzaSymp kB σB := by
  rw [bolzaSymp_word]
  exact ((((((cov2_J1.mul (cov2_rot Uu_mul 1 det_Vu)).mul cov2_J1).mul
    (cov2_rot Un_mul (-1) det_Un)).mul (cov2_transl 0 0 1)).mul (cov2_rot Ul_mul 1 det_Vl)).mul
    (cov2_transl 0 1 0)).mul (cov2_rot Us_mul (-1) det_Us)

/-- The exponents `e_i` on the ten even characteristics (indices of `evenChar`). -/
def e2tab : Fin 10 → ℤ := ![0, 3, 0, 3, 0, 0, 3, 0, 1, 2]

theorem kB_evenZ (i : Fin 10) : (kB (evenZ i) + 2) % 4 = e2tab i := by
  revert i
  decide

theorem th2_evenZ (i : Fin 10) : th2 (evenZ i) BolzaPeriod.Ω = θv i ^ 2 := by
  rw [th2, (castR_evenZ i).1, (castR_evenZ i).2, θv]

/-- **`θ_i(Ω)² = i^{e_i} θ_{pB i}(Ω)²`.** -/
theorem θv_sq_pB (i : Fin 10) : θv i ^ 2 = I ^ (e2tab i) * θv (pB i) ^ 2 := by
  have h := cov2_bolza.2 _ BolzaPeriod.Ω_mem (evenZ i)
  rw [BolzaPeriod.siegelAction_bolzaSymp, det_siegelFactor_bolzaSymp,
    th2_congr (σB_evenZ i).1 (σB_evenZ i).2, th2_evenZ, th2_evenZ] at h
  rw [h, ← kB_evenZ i, ← I_zpow_emod, zpow_add₀ Complex.I_ne_zero,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_sq]

/-! ## Leading terms in polar form -/

/-- The leading term for `a = (1, 0)`, from `case₁₀`. -/
noncomputable def ℓ10 (d : ℝ) : ℂ :=
  2 * (thTerm (1 / 4) d (2 * (α₀ + β₀)) 0 * thTerm (1 / 4) (-d) (2 * (α₀ - β₀)) 0)

/-- The leading term for `a = (1, 1)`, from `case₁₁`. -/
noncomputable def ℓ11 : ℂ := 2 * thTerm (1 / 2) 0 (2 * (α₀ - β₀)) 0

theorem ℓ10_eq (d : ℝ) :
    ℓ10 d = ((2 * Real.exp (-π * yB / 4) : ℝ) : ℂ) * cexp (((π / 12 : ℝ) : ℂ) * I) := by
  have h : π * I * (2 * (α₀ + β₀)) * (((0 : ℤ) : ℂ) + ((1 / 4 : ℝ) : ℂ)) ^ 2 +
      2 * π * I * (((0 : ℤ) : ℂ) + ((1 / 4 : ℝ) : ℂ)) * (d : ℂ) +
      (π * I * (2 * (α₀ - β₀)) * (((0 : ℤ) : ℂ) + ((1 / 4 : ℝ) : ℂ)) ^ 2 +
        2 * π * I * (((0 : ℤ) : ℂ) + ((1 / 4 : ℝ) : ℂ)) * ((-d : ℝ) : ℂ)) =
      ((-π * yB / 4 : ℝ) : ℂ) + ((π / 12 : ℝ) : ℂ) * I := by
    simp only [α₀, β₀, BolzaPeriod.ω, yB]
    push_cast
    linear_combination (π * Real.sqrt 2 / 6 : ℂ) * Complex.I_sq
  rw [ℓ10, thTerm, thTerm, ← Complex.exp_add, h, Complex.exp_add, ← Complex.ofReal_exp]
  push_cast
  ring

theorem ℓ11_eq :
    ℓ11 = ((2 * Real.exp (-π * yB / 4) : ℝ) : ℂ) * cexp (((π / 3 : ℝ) : ℂ) * I) := by
  have h : π * I * (2 * (α₀ - β₀)) / 4 = ((-π * yB / 4 : ℝ) : ℂ) + ((π / 3 : ℝ) : ℂ) * I := by
    simp only [α₀, β₀, BolzaPeriod.ω, yB]
    push_cast
    linear_combination (π * Real.sqrt 2 / 6 : ℂ) * Complex.I_sq
  rw [ℓ11, thTerm_half_zero, h, Complex.exp_add, ← Complex.ofReal_exp]
  push_cast
  ring

/-- `ζ = e^{πi/4}`. -/
noncomputable def ζ8 : ℂ := cexp (((π / 4 : ℝ) : ℂ) * I)

theorem ζ8_sq : ζ8 ^ 2 = I := by
  rw [ζ8, ← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (((π / 4 : ℝ) : ℂ) * I) = π / 2 * I by
    push_cast; ring, cexp_half_pi_I]

theorem conj_polar (r φ : ℝ) :
    conj ((r : ℂ) * cexp ((φ : ℂ) * I)) = (r : ℂ) * cexp (((-φ : ℝ) : ℂ) * I) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring_nf

theorem mul_polar (r φ ψ : ℝ) :
    cexp ((φ : ℂ) * I) * ((r : ℂ) * cexp ((ψ : ℂ) * I)) =
      (r : ℂ) * cexp (((φ + ψ : ℝ) : ℂ) * I) := by
  rw [mul_left_comm, ← Complex.exp_add]
  push_cast
  ring_nf

theorem I_mul_polar (r ψ : ℝ) :
    I * ((r : ℂ) * cexp ((ψ : ℂ) * I)) = (r : ℂ) * cexp (((π / 2 + ψ : ℝ) : ℂ) * I) := by
  rw [mul_left_comm, show (((π / 2 + ψ : ℝ) : ℂ) * I) = π / 2 * I + ψ * I by push_cast; ring,
    Complex.exp_add, cexp_half_pi_I]

/-! ## Signs -/

/-- If `w = r e^{iφ}` with `r ≥ 0` and `ρ ≤ cos φ`, then `ρ ‖w‖ ≤ Re w`. -/
theorem re_ge_of_polar {w : ℂ} {r φ ρ : ℝ} (hw : w = r * cexp (φ * I)) (hr : 0 ≤ r)
    (hρ : ρ ≤ Real.cos φ) : ρ * ‖w‖ ≤ w.re := by
  rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  nlinarith [mul_le_mul_of_nonneg_left hρ hr]

/-- If `‖y − 1‖ ≤ ρ` and `ρ ‖w‖ ≤ Re w`, then `Re(y w) ≥ 0`. -/
theorem re_mul_nonneg {y w : ℂ} {ρ : ℝ} (hy : ‖y - 1‖ ≤ ρ) (hw : ρ * ‖w‖ ≤ w.re) :
    0 ≤ (y * w).re := by
  have e : (y * w).re = w.re + ((y - 1) * w).re := by
    rw [show y * w = w + (y - 1) * w by ring, Complex.add_re]
  have h1 := (abs_le.1 (Complex.abs_re_le_norm ((y - 1) * w))).1
  rw [norm_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right hy (norm_nonneg w)
  rw [e]
  linarith

/-- **The sign test**: if `‖x − ℓ‖ < ‖ℓ‖` and `Re(y ℓ̄) ≥ 0`, then `x ≠ −y`. -/
theorem ne_neg_of_near {x y ℓ : ℂ} (hx : ‖x - ℓ‖ < ‖ℓ‖) (hy : 0 ≤ (y * conj ℓ).re) :
    x ≠ -y := by
  rintro rfl
  have h1 : ‖ℓ‖ ^ 2 ≤ ‖-y - ℓ‖ ^ 2 := by
    rw [show -y - ℓ = -(y + ℓ) by ring, norm_neg, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    nlinarith [Complex.normSq_nonneg y]
  have h2 := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
  linarith

/-- From `x² = y²`, `‖x − ℓ‖ < ‖ℓ‖` and `Re(y ℓ̄) ≥ 0`: `x = y`. -/
theorem eq_of_sq_eq_of_near {x y ℓ : ℂ} (h : x ^ 2 = y ^ 2) (hx : ‖x - ℓ‖ < ‖ℓ‖)
    (hy : 0 ≤ (y * conj ℓ).re) : x = y :=
  (sq_eq_sq_iff_eq_or_eq_neg.1 h).resolve_right (ne_neg_of_near hx hy)

theorem cos_pi_div_twelve_ge : (1 / 2 : ℝ) ≤ Real.cos (π / 12) := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])

theorem cos_pi_div_six_ge : (0.4038 : ℝ) ≤ Real.cos (π / 6) := by
  rw [Real.cos_pi_div_six]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-! ## Where the values lie -/

theorem near₁₀ {a b : Fin 2 → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 0) (hb : b 0 = 0) :
    ‖θ₂ a b BolzaPeriod.Ω - ℓ10 ((b 0 + b 1) / 2)‖ < ‖ℓ10 ((b 0 + b 1) / 2)‖ := by
  rw [Ω_eq, θ₂_split a b α₀ β₀ im_τ₁_pos im_τ₂_pos]
  have h₁ : (a 0 + a 1) / 4 = 1 / 4 := by rw [ha0, ha1]; norm_num
  have h₂ : (a 0 - a 1) / 4 = 1 / 4 := by rw [ha0, ha1]; norm_num
  have h₃ : (b 0 - b 1) / 2 = -((b 0 + b 1) / 2) := by rw [hb]; ring
  rw [h₁, h₂, h₃, show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num]
  exact case₁₀ _

theorem near₁₁ {a b : Fin 2 → ℝ} (ha0 : a 0 = 1) (ha1 : a 1 = 1) (hb : b 0 = b 1) :
    ‖θ₂ a b BolzaPeriod.Ω - ℓ11‖ < ‖ℓ11‖ := by
  rw [Ω_eq, θ₂_split a b α₀ β₀ im_τ₁_pos im_τ₂_pos]
  have h₁ : (a 0 + a 1) / 4 = 1 / 2 := by rw [ha0, ha1]; norm_num
  have h₂ : (a 0 - a 1) / 4 = 0 := by rw [ha0, ha1]; norm_num
  have h₃ : (b 0 - b 1) / 2 = 0 := by rw [hb]; ring
  rw [h₁, h₂, h₃, add_halves, zero_add]
  exact case₁₁ _

theorem near_zero_one (i : Fin 10) (h0 : (evenChar i).1 0 = 0) (h1 : (evenChar i).1 1 = 0) :
    ‖θv i - 1‖ < 1 / 2 :=
  norm_θ₂_sub_one_lt _ (by simp [toR, h0]) (by simp [toR, h1])

/-- `‖θ[00; 11](Ω) − 1‖ ≤ 0.4038`. -/
theorem near_three : ‖θv 3 - 1‖ ≤ 0.4038 := by
  have hA : ‖A3 * B3 - 1‖ ≤ 0.1654 := by
    have h := norm_mul_sub_mul_le (bd₁_zero 0) (by simp : ‖(1 : ℂ)‖ ≤ 1) (bd₂_zero 0)
      (by simp : ‖(1 : ℂ)‖ ≤ 1)
    rw [mul_one] at h
    exact h.trans (by norm_num)
  have hBn : ‖A2 * B2‖ ≤ 0.2384 := by
    rw [norm_mul]
    exact (mul_le_mul (bd₁_half 0) (bd₂_half 0) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  rw [θv_split.2.1, show A3 * B3 - A2 * B2 - 1 = (A3 * B3 - 1) - A2 * B2 by ring]
  exact (norm_sub_le _ _).trans (by linarith)

/-! ## The values -/

/-- **The ten even theta constants at `Ω`**, with `ζ = e^{πi/4}`. -/
theorem θv_values :
    θv 1 = θv 0 ∧ θv 2 = θv 0 ∧ θv 5 = θv 0 ∧ θv 7 = θv 0 ∧ θv 8 = ζ8 * θv 0 ∧
      θv 4 = ζ8 * θv 3 ∧ θv 6 = ζ8 * θv 3 ∧ θv 9 = I * θv 3 ∧
      2 * θv 3 ^ 2 = (1 - I) * θv 0 ^ 2 := by
  have q0 := θv_sq_pB 0
  have q1 := θv_sq_pB 1
  have q3 := θv_sq_pB 3
  have q5 := θv_sq_pB 5
  have q9 := θv_sq_pB 9
  rw [show pB 0 = 1 by decide, show e2tab 0 = 0 by decide] at q0
  rw [show pB 1 = 8 by decide, show e2tab 1 = 3 by decide] at q1
  rw [show pB 3 = 4 by decide, show e2tab 3 = 3 by decide] at q3
  rw [show pB 5 = 0 by decide, show e2tab 5 = 0 by decide] at q5
  rw [show pB 9 = 3 by decide, show e2tab 9 = 2 by decide] at q9
  have i3 : I ^ (3 : ℤ) = -I := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ, Complex.I_sq]
    ring
  have i2 : I ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_sq]
  rw [zpow_zero, one_mul] at q0 q5
  rw [i3] at q1 q3
  rw [i2] at q9
  have s12 := θv_pS 1
  have s64 := θv_pS 6
  have s57 := θv_pS 5
  rw [show pS 1 = 2 by decide] at s12
  rw [show pS 6 = 4 by decide] at s64
  rw [show pS 5 = 7 by decide] at s57
  obtain ⟨h0, h3, h8, h9⟩ := θv_split
  have n0 : ‖θv 0 - 1‖ < 1 / 2 := near_zero_one 0 (by decide) (by decide)
  have n1 : ‖θv 1 - 1‖ < 1 / 2 := near_zero_one 1 (by decide) (by decide)
  have n3 := near_three
  have hr : 0 ≤ 2 * Real.exp (-π * yB / 4) := by positivity
  -- `θ[00; 10] = θ[00; 00]`: both are near `1`
  have v1 : θv 1 = θv 0 := by
    refine eq_of_sq_eq_of_near q0.symm (ℓ := 1) (by rw [norm_one]; linarith) ?_
    refine re_mul_nonneg n0.le (re_ge_of_polar (r := 1) (φ := 0) (by simp) zero_le_one ?_)
    norm_num
  -- `θ[10; 01] = θ[00; 00]`: the leading term `ℓ10(1/2)` points along `e^{πi/12}`
  have v5 : θv 5 = θv 0 := by
    have hx : ‖θv 5 - ℓ10 (1 / 2)‖ < ‖ℓ10 (1 / 2)‖ := by
      have := near₁₀ (a := toR (evenChar 5).1) (b := toR (evenChar 5).2)
        (by simp [toR, evenChar]) (by simp [toR, evenChar]) (by simp [toR, evenChar])
      rwa [show (toR (evenChar 5).2 0 + toR (evenChar 5).2 1) / 2 = 1 / 2 by
        simp [toR, evenChar]] at this
    refine eq_of_sq_eq_of_near q5 hx
      (re_mul_nonneg n0.le (re_ge_of_polar (φ := -(π / 12)) ?_ hr ?_))
    · rw [ℓ10_eq, conj_polar]
    · rw [Real.cos_neg]
      exact cos_pi_div_twelve_ge
  -- `θ[11; 00] = ζ θ[00; 00]`: the leading term `ℓ11` points along `e^{πi/3}`
  have v8 : θv 8 = ζ8 * θv 0 := by
    have hx : ‖θv 8 - ℓ11‖ < ‖ℓ11‖ :=
      near₁₁ (by simp [toR, evenChar]) (by simp [toR, evenChar]) (by simp [toR, evenChar])
    have hsq : θv 8 ^ 2 = (ζ8 * θv 0) ^ 2 := by
      rw [mul_pow, ζ8_sq, ← v1]
      linear_combination (-I) * q1 + θv 8 ^ 2 * Complex.I_sq
    refine eq_of_sq_eq_of_near hsq hx ?_
    rw [mul_comm ζ8, mul_assoc]
    refine re_mul_nonneg n0.le (re_ge_of_polar (φ := π / 4 + -(π / 3)) ?_ hr ?_)
    · rw [ℓ11_eq, conj_polar, ζ8, mul_polar]
    · rw [show π / 4 + -(π / 3) = -(π / 12) by ring, Real.cos_neg]
      exact cos_pi_div_twelve_ge
  -- `θ[10; 00] = ζ θ[00; 11]`: the leading term `ℓ10(0)` points along `e^{πi/12}`
  have v4 : θv 4 = ζ8 * θv 3 := by
    have hx : ‖θv 4 - ℓ10 0‖ < ‖ℓ10 0‖ := by
      have := near₁₀ (a := toR (evenChar 4).1) (b := toR (evenChar 4).2)
        (by simp [toR, evenChar]) (by simp [toR, evenChar]) (by simp [toR, evenChar])
      rwa [show (toR (evenChar 4).2 0 + toR (evenChar 4).2 1) / 2 = 0 by
        simp [toR, evenChar]] at this
    have hsq : θv 4 ^ 2 = (ζ8 * θv 3) ^ 2 := by
      rw [mul_pow, ζ8_sq]
      linear_combination (-I) * q3 + θv 4 ^ 2 * Complex.I_sq
    refine eq_of_sq_eq_of_near hsq hx ?_
    rw [mul_comm ζ8, mul_assoc]
    refine re_mul_nonneg n3 (re_ge_of_polar (φ := π / 4 + -(π / 12)) ?_ hr ?_)
    · rw [ℓ10_eq, conj_polar, ζ8, mul_polar]
    · rw [show π / 4 + -(π / 12) = π / 6 by ring]
      exact cos_pi_div_six_ge
  -- `θ[11; 11] = i θ[00; 11]`: the leading term `ℓ11` again
  have v9 : θv 9 = I * θv 3 := by
    have hx : ‖θv 9 - ℓ11‖ < ‖ℓ11‖ :=
      near₁₁ (by simp [toR, evenChar]) (by simp [toR, evenChar]) (by simp [toR, evenChar])
    have hsq : θv 9 ^ 2 = (I * θv 3) ^ 2 := by
      rw [mul_pow, Complex.I_sq]
      linear_combination q9
    refine eq_of_sq_eq_of_near hsq hx ?_
    rw [mul_comm I, mul_assoc]
    refine re_mul_nonneg n3 (re_ge_of_polar (φ := π / 2 + -(π / 3)) ?_ hr ?_)
    · rw [ℓ11_eq, conj_polar, I_mul_polar]
    · rw [show π / 2 + -(π / 3) = π / 6 by ring]
      exact cos_pi_div_six_ge
  refine ⟨v1, by rw [s12, v1], v5, by rw [s57, v5], v8, v4, by rw [← s64, v4], v9, ?_⟩
  have hs : θv 8 ^ 2 - θv 9 ^ 2 = θv 0 ^ 2 - θv 3 ^ 2 := by
    rw [h0, h3, h8, h9]
    ring
  rw [v8, v9, mul_pow, mul_pow, ζ8_sq, Complex.I_sq] at hs
  linear_combination hs

/-- `κ = 2^{−1/4} e^{−πi/8}`, the square root of `(1 − i)/2` near `1`. -/
noncomputable def κ : ℂ := cexp (((-(π / 8) : ℝ) : ℂ) * I) / (Real.sqrt (Real.sqrt 2) : ℂ)

theorem κ_sq : 2 * κ ^ 2 = 1 - I := by
  have h1 : cexp (((-(π / 8) : ℝ) : ℂ) * I) ^ 2 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - I) := by
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (((-(π / 8) : ℝ) : ℂ) * I) =
      ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast
    ring
  have h2 : ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ) ^ 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Real.sqrt_nonneg 2)]
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  rw [κ, div_pow, h1, h2]
  push_cast
  field_simp

/-- **`θ[00; 11](Ω) = 2^{−1/4} e^{−πi/8} θ[00; 00](Ω)`.** -/
theorem θv_three : θv 3 = κ * θv 0 := by
  have h := θv_values.2.2.2.2.2.2.2.2
  have hsq : θv 3 ^ 2 = (κ * θv 0) ^ 2 := by
    rw [mul_pow]
    linear_combination (1 / 2 : ℂ) * h - (1 / 2 : ℂ) * θv 0 ^ 2 * κ_sq
  have n0 : ‖θv 0 - 1‖ < 1 / 2 := near_zero_one 0 (by decide) (by decide)
  refine eq_of_sq_eq_of_near hsq (ℓ := 1) (by rw [norm_one]; linarith [near_three]) ?_
  rw [map_one, mul_one, mul_comm]
  refine re_mul_nonneg n0.le
    (re_ge_of_polar (r := (Real.sqrt (Real.sqrt 2))⁻¹) (φ := -(π / 8)) ?_ ?_ ?_)
  · rw [κ, div_eq_inv_mul, Complex.ofReal_inv]
  · exact inv_nonneg.2 (Real.sqrt_nonneg _)
  · rw [Real.cos_neg, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])

end TauTrack.S73.BolzaThetaValues
