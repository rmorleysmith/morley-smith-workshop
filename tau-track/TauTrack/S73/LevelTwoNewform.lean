module

public import TauTrack.S73.JointHecke
public import TauTrack.S73.FiveFourFricke
public import TauTrack.S56.EulerCoeffLocal

/-!
# The level-`2` newform of weight `10`: `f₂ = η⁸(z)η⁸(2z)Θ_{D₄}(z)` (S73 §13, round 9)

S73-PLAN §13, joint with S76 (`TauTrack/Braiding/HurwitzGammaZero.lean`, the scalar `Γ₀(2)` form
`thetaQ = Θ_Q(0) + Θ_Q(h)`).

* `delta2`: `η⁸(z)η⁸(2z)` in `S₈(Γ₀(2))` (S52's `etaPairCuspForm 2 8`; the character is trivial
  since `(ℤ/2)ˣ = 1`).
* `theta4`: `Θ_{D₄} = 2E₂(2z) − E₂(z)` in `M₂(Γ₀(2))` (Tau Ceti's `correctedE2 2`, negated).
* `f2 = delta2 · theta4 ∈ S₁₀(Γ₀(2))`, with `q`-expansion `q + 16q² − 156q³ + ⋯`
  (`coeff_f2_one`, `coeff_f2_two`, `coeff_f2_three`).
* **The Fricke sign.** `η⁸(z)η⁸(2z)` picks up `16z⁸` under `z ↦ −1/(2z)`
  (from `η(−1/u)² = −iuη(u)²`), and `Θ_{D₄}` picks up `−2z²` (from the transformation of `E₂`,
  whose correction terms cancel between `E₂(z)` and `E₂(2z)`): `f₂(−1/(2z)) = −32z¹⁰ f₂(z)`
  (`f2_fricke`). So the normalized Fricke operator acts by `−1`
  (`normalizedFrickeOperatorCusp_f2`), and `Λ₂(10 − s) = Λ₂(s)`, root number `i¹⁰·(−1) = +1`
  (`frickeCompletedL_f2_ten_sub`).
* **The newform's eigenvalues.** Given a cusp form `F` of weight `10` on `Γ₀(2)` whose values are
  `Θ_Q(0) + Θ_Q(h)` (S76's `thetaQ`), Sturm's bound (`10 · 3/12 < 3`) gives `F = 768 f₂`, so the
  coefficients of `f₂` are the Euler product of S73's eigenvalues: `a_p(f₂) = λ_p` at every odd
  prime (`coeff_f2_prime`, `newform_eigenvalues`).

Classical: Dedekind for `η`, Hecke and Schoeneberg for theta series of quadratic forms; Fricke and
Atkin–Lehner (1970) for the involution; Hecke for the functional equation; Sturm (1987) for the
bound; Shimura (1973) for the correspondence. `f₂` is the newform `2.10.a.a` `[memory]`. The
Fricke functional equation, the Sturm bound, `Θ_{D₄} = −E₂*` and the eta quotients are Tau Ceti's;
the level-`5` template is S73's `FiveFourFricke`. No novelty is claimed.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm TauCeti.EisensteinSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup Complex
open scoped MatrixGroups Real ArithmeticFunction.sigma

set_option linter.unusedSimpArgs false

namespace TauTrack.S73.LevelTwo

open TauTrack TauTrack.S52

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## The group and the forms -/

/-- `Γ₀(2)` inside `GL(2, ℝ)`. -/
abbrev Γ₂ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 2).map (mapGL ℝ)

theorem card_quotient_Γ₂ : Nat.card (𝒮ℒ ⧸ Γ₂.subgroupOf 𝒮ℒ) = 3 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, Gamma0_prime_index 2 Nat.prime_two]

theorem one_mem_strictPeriods_Γ₂ : (1 : ℝ) ∈ Γ₂.strictPeriods := by
  have h := Subgroup.strictWidthInfty_mem_strictPeriods (𝒢 := Γ₂)
  rwa [show Γ₂.strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma0 2] at h

theorem h28 : 8 * (2 + 1) = 24 := by norm_num

/-- **The character of `η⁸(z)η⁸(2z)` is trivial**: `(ℤ/2)ˣ` is trivial. -/
theorem etaPairChar_two : etaPairChar 2 8 h28 = 1 := Subsingleton.elim _ _

theorem mem_two : etaPairCuspForm 2 8 h28 ∈
    cuspFormCharSpace (N := 2) ((8 : ℕ) : ℤ) (1 : (ZMod 2)ˣ →* ℂˣ) := by
  have h := etaPairCuspForm_mem_cuspFormCharSpace 2 8 h28
  rwa [etaPairChar_two] at h

/-- **`η⁸(z)η⁸(2z)` in `S₈(Γ₀(2))`**. -/
noncomputable def delta2 : CuspForm Γ₂ 8 :=
  cuspFormCharSpaceOneEquiv 2 ((8 : ℕ) : ℤ) ⟨etaPairCuspForm 2 8 h28, mem_two⟩

theorem coe_delta2 : ⇑delta2 = ⇑(etaPairCuspForm 2 8 h28) :=
  coe_cuspFormCharSpaceOneEquiv_apply _

/-- **`Θ_{D₄} = 2E₂(2z) − E₂(z)` in `M₂(Γ₀(2))`**. -/
noncomputable def theta4 : ModularForm Γ₂ 2 := -correctedE2 2

/-- **`f₂ = η⁸(z)η⁸(2z)·Θ_{D₄}(z)` in `S₁₀(Γ₀(2))`**. -/
noncomputable def f2 : CuspForm Γ₂ 10 := delta2.mulModularForm theta4

theorem coe_f2 : ⇑f2 = ⇑delta2 * ⇑theta4 := CuspForm.coe_mulModularForm _ _

/-! ## Coefficients -/

/-- The coefficients of `η⁸(z)η⁸(2z)`. -/
noncomputable def eta2 (n : ℕ) : ℤ := (etaPairSeries 2 8 (by norm_num)).coeff n

/-- The coefficients of `Θ_{D₄}`: `1`, and `24(σ(n) − 2σ(n/2))`. -/
def th4 (n : ℕ) : ℤ := if n = 0 then 1 else 24 * (σ 1 n - if 2 ∣ n then 2 * σ 1 (n / 2) else 0)

/-- The coefficients of `f₂`: the convolution of `eta2` and `th4`. -/
abbrev f2c : (ℕ → ℤ) → (ℕ → ℤ) → ℕ → ℤ := ElevenFour.conv

theorem coeff_delta2 (n : ℕ) : (qExpansion 1 delta2).coeff n = (eta2 n : ℂ) := by
  rw [coe_delta2]
  exact qExpansion_etaPairCuspForm_coeff 2 8 h28 n

theorem coeff_theta4 (n : ℕ) : (qExpansion 1 theta4).coeff n = (th4 n : ℂ) := by
  rw [theta4, FunLike.coe_neg, ModularForm.qExpansion_neg one_pos one_mem_strictPeriods_Γ₂,
    map_neg, qExpansion_coeff_correctedE2]
  by_cases hn : n = 0
  · subst hn
    norm_num [th4]
  · simp only [hn, ite_false, th4]
    split_ifs <;> push_cast <;> ring

theorem coeff_f2 (n : ℕ) : (qExpansion 1 f2).coeff n = (f2c eta2 th4 n : ℂ) := by
  have h : ⇑f2 = ⇑((CuspForm.toModularFormₗ delta2).mul theta4) := by
    rw [coe_f2]
    rfl
  rw [h, ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_Γ₂, PowerSeries.coeff_mul,
    f2c, ElevenFour.conv]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_theta4, ← coeff_delta2]
  rfl

open PowerSeries in
/-- `η⁸(z)η⁸(2z) = q − 8q² + 12q³ + ⋯`. -/
theorem eta2_vals : eta2 0 = 0 ∧ eta2 1 = 1 ∧ eta2 2 = -8 ∧ eta2 3 = 12 := by
  obtain ⟨p0, p1, p2, -⟩ := ElevenFour.pent_vals
  have hq : ∀ n, (expand 2 (by norm_num) (pentagonalSeries ℤ)).coeff n =
      if 2 ∣ n then (pentagonalSeries ℤ).coeff (n / 2) else 0 := fun n ↦ coeff_expand ..
  have q0 : (expand 2 (by norm_num) (pentagonalSeries ℤ)).coeff 0 = 1 := by rw [hq]; simpa using p0
  have q1 : (expand 2 (by norm_num) (pentagonalSeries ℤ)).coeff 1 = 0 := by rw [hq]; simp
  have q2 : (expand 2 (by norm_num) (pentagonalSeries ℤ)).coeff 2 = -1 := by
    rw [hq]; simpa using p1
  have hx : ∀ m, eta2 (m + 1) =
      ((pentagonalSeries ℤ) ^ 8 * (expand 2 (by norm_num) (pentagonalSeries ℤ)) ^ 8).coeff m := by
    intro m
    rw [eta2, etaPairSeries, mul_assoc, coeff_succ_X_mul]
  refine ⟨by simp [eta2, etaPairSeries], ?_⟩
  rw [show (1 : ℕ) = 0 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl,
    show (3 : ℕ) = 2 + 1 from rfl, hx, hx, hx]
  generalize expand 2 _ (pentagonalSeries ℤ) = Q at q0 q1 q2 ⊢
  generalize pentagonalSeries ℤ = P at p0 p1 p2 ⊢
  have e : P ^ 8 * Q ^ 8 = (P * P) * (P * P) * ((P * P) * (P * P)) *
      ((Q * Q) * (Q * Q) * ((Q * Q) * (Q * Q))) := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coeff_mul, Finset.Nat.antidiagonal_succ, p0, p1, p2, q0, q1, q2]

theorem th4_vals : th4 0 = 1 ∧ th4 1 = 24 ∧ th4 2 = 24 := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-- `f₂ = q + 16q² − 156q³ + ⋯`. -/
theorem f2c_vals : f2c eta2 th4 0 = 0 ∧ f2c eta2 th4 1 = 1 ∧ f2c eta2 th4 2 = 16 ∧
    f2c eta2 th4 3 = -156 := by
  obtain ⟨e0, e1, e2, e3⟩ := eta2_vals
  obtain ⟨t0, t1, t2⟩ := th4_vals
  have t3 : th4 3 = 96 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [f2c, ElevenFour.conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, e0, e1, e2, e3, t0, t1, t2, t3]

theorem coeff_f2_one : (qExpansion 1 f2).coeff 1 = 1 := by
  rw [coeff_f2, f2c_vals.2.1]; norm_num

theorem coeff_f2_two : (qExpansion 1 f2).coeff 2 = 16 := by
  rw [coeff_f2, f2c_vals.2.2.1]; norm_num

/-- **`a₃(f₂) = −156 = λ₃`**, unconditionally. -/
theorem coeff_f2_three : (qExpansion 1 f2).coeff 3 = (RotationAverage.lam 3 : ℂ) := by
  rw [coeff_f2, f2c_vals.2.2.2, RotationAverage.lam_three]

/-! ## The Fricke involution -/

/-- `w ↦ w/2` on `ℍ`. -/
noncomputable def div2 (w : ℍ) : ℍ := (scaleGL 2)⁻¹ • w

theorem coe_div2 (w : ℍ) : (div2 w : ℂ) = w / 2 := by
  have h := coe_scaleGL_smul (d := 2) (div2 w)
  rw [div2, smul_inv_smul] at h
  rw [div2]
  conv_rhs => rw [h]
  push_cast
  ring

theorem scaleGL_smul_S_smul2 (w : ℍ) : scaleGL 2 • (S • w) = S • div2 w := by
  apply UpperHalfPlane.ext
  simp only [coe_scaleGL_smul, modular_S_smul, UpperHalfPlane.coe_mk]
  rw [coe_div2]
  have := w.ne_zero
  push_cast
  field_simp

theorem scaleGL_smul_div2 (w : ℍ) : scaleGL 2 • div2 w = w := smul_inv_smul _ _

/-- `G(z) = η(z)²η(2z)²`. -/
noncomputable def g2 (z : ℍ) : ℂ := etaSq z * etaSq (scaleGL 2 • z)

theorem delta2_eq_pow (z : ℍ) : delta2 z = g2 z ^ 4 := by
  rw [show delta2 z = etaPairCuspForm 2 8 h28 z from congrFun coe_delta2 z, etaPairCuspForm_apply,
    g2, etaSq, etaSq, coe_scaleGL_smul]
  push_cast
  ring

theorem g2_S_smul (w : ℍ) : g2 (S • w) = -((w : ℂ) ^ 2 / 2) * g2 (div2 w) := by
  rw [g2, g2, scaleGL_smul_S_smul2, scaleGL_smul_div2, etaSq_S_smul, etaSq_S_smul, coe_div2]
  linear_combination ((w : ℂ) ^ 2 / 2 * etaSq w * etaSq (div2 w)) * Complex.I_sq

/-- `w = 2z` as a point of `ℍ`, for the Fricke matrix. -/
theorem frickeGL_two_smul (z : ℍ) : ∃ w : ℍ, (w : ℂ) = 2 * z ∧ div2 w = z ∧
    frickeGL ℝ 2 • z = S • w := by
  refine ⟨(⟨((2 : ℕ) : ℝ), Nat.cast_pos.mpr (NeZero.pos 2)⟩ : {r : ℝ // 0 < r}) • z, ?_, ?_, ?_⟩
  · simp only [coe_pos_real_smul, Complex.real_smul]
    push_cast
    ring
  · apply UpperHalfPlane.ext
    rw [coe_div2]
    simp only [coe_pos_real_smul, Complex.real_smul]
    push_cast
    ring
  · exact frickeGL_smul_eq_S_smul z

/-- `G(−1/(2z)) = −2z²·G(z)`. -/
theorem g2_frickeGL_smul (z : ℍ) : g2 (frickeGL ℝ 2 • z) = -(2 * (z : ℂ) ^ 2) * g2 z := by
  obtain ⟨w, hw, hd, hf⟩ := frickeGL_two_smul z
  rw [hf, g2_S_smul, hd, hw]
  ring

/-- `η⁸(z)η⁸(2z)` under `W₂`: the factor `16z⁸`. -/
theorem delta2_fricke (z : ℍ) : delta2 (frickeGL ℝ 2 • z) = 16 * (z : ℂ) ^ 8 * delta2 z := by
  rw [delta2_eq_pow, delta2_eq_pow, g2_frickeGL_smul]
  ring

/-- `E₂(−1/w) = w²E₂(w) − c·w` with `c = 2πi/(2ζ(2))`. -/
theorem E2_S_smul (w : ℍ) :
    _root_.EisensteinSeries.E2 (S • w) =
      (w : ℂ) ^ 2 * _root_.EisensteinSeries.E2 w -
        (1 / (2 * riemannZeta 2)) * (2 * π * I) * w := by
  have h := _root_.EisensteinSeries.G2_S_transform w
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  simp only [_root_.EisensteinSeries.E2, Pi.smul_apply, smul_eq_mul]
  rw [h]
  field_simp
  ring

theorem theta4_apply (z : ℍ) :
    theta4 z = 2 * _root_.EisensteinSeries.E2 (scaleGL 2 • z) - _root_.EisensteinSeries.E2 z := by
  rw [theta4, FunLike.coe_neg, Pi.neg_apply, correctedE2_apply]
  push_cast
  ring

/-- **`Θ_{D₄}` under `W₂`: the factor `−2z²`**. The correction terms of `E₂(z)` and `E₂(2z)`
cancel. -/
theorem theta4_fricke (z : ℍ) : theta4 (frickeGL ℝ 2 • z) = -(2 * (z : ℂ) ^ 2) * theta4 z := by
  obtain ⟨w, hw, hd, hf⟩ := frickeGL_two_smul z
  have h2 : scaleGL 2 • (S • w) = S • z := by rw [scaleGL_smul_S_smul2, hd]
  have hz2 : scaleGL 2 • z = w := by rw [← hd, scaleGL_smul_div2]
  rw [theta4_apply, theta4_apply, hf, h2, E2_S_smul, E2_S_smul, hz2, hw]
  ring

/-- **`f₂(−1/(2z)) = −32z¹⁰·f₂(z)`**. -/
theorem f2_fricke (z : ℍ) : f2 (frickeGL ℝ 2 • z) = -(32 * (z : ℂ) ^ 10) * f2 z := by
  rw [coe_f2, Pi.mul_apply, Pi.mul_apply, delta2_fricke, theta4_fricke]
  ring

/-- `f₂` on `Γ₁(2)`. -/
noncomputable def f2₁ : CuspForm ((Gamma1 2).map (mapGL ℝ)) 10 :=
  CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 2)) f2

/-- **The Fricke eigenvalue of `f₂` is `−1`**: `W₂ f₂ = −f₂`. -/
theorem normalizedFrickeOperatorCusp_f2 :
    normalizedFrickeOperatorCusp 10 f2₁ = (-1 : ℂ) • f2₁ := by
  apply DFunLike.ext
  intro z
  rw [coe_normalizedFrickeOperatorCusp]
  have hdet : (0 : ℝ) < ((frickeGL ℝ 2).det : ℝ) := val_det_frickeGL_pos
  have hcoe : ⇑f2₁ = ⇑f2 := rfl
  have hσ : UpperHalfPlane.σ (frickeGL ℝ 2) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ 2) z = 2 * z := by simp [denom]
  have hN : atkinLehnerNormalizer 2 10 = 1 / 16 := by
    have hs : ((√((2 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
      norm_num
    rw [atkinLehnerNormalizer_def, show (2 - 10 : ℤ) = -8 by norm_num, zpow_neg,
      show (8 : ℤ) = ((8 : ℕ) : ℤ) by norm_num, zpow_natCast, show 8 = 2 * 4 by norm_num,
      pow_mul, hs]
    norm_num
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [Pi.smul_apply, hN, FunLike.coe_smul, Pi.smul_apply, hcoe, ModularForm.slash_apply,
    f2_fricke, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  norm_num
  field_simp
  ring

/-- **The functional equation of `f₂`, root number `+1`**: `Λ₂(10 − s) = Λ₂(s)` for
`Λ₂(s) = 2^{s/2}(2π)^{−s}Γ(s)L(f₂, s)`. -/
theorem frickeCompletedL_f2_ten_sub (s : ℂ) :
    CuspForm.frickeCompletedL f2₁ ((2 : ℕ).toPNat (NeZero.pos 2)) (10 - s) =
      CuspForm.frickeCompletedL f2₁ ((2 : ℕ).toPNat (NeZero.pos 2)) s := by
  have h := CuspForm.frickeCompletedL_sub_eq_of_normalizedFrickeOperatorCusp_eq_smul
    f2₁ normalizedFrickeOperatorCusp_f2 s
  rw [show ((10 : ℤ) : ℂ) = 10 by norm_num] at h
  rw [h]
  have : I ^ 10 = -1 := by
    rw [show 10 = 2 * 5 by norm_num, pow_mul, I_sq]
    norm_num
  simp [this]

/-! ## The newform's eigenvalues -/

open TauTrack.Braiding

/-- **The Euler product of round 8**: `∑ a(n)n^{−s} = (1 − 2^{4−s})⁻¹ ∏_{p odd}
(1 − λ_p p^{−s} + p^{9−2s})⁻¹`, the `q`-coefficients of `Θ_Q(0) + Θ_Q(h)` divided by `768`
(`JointHecke.joint_weight_ten`). -/
noncomputable def aLift : ArithmeticFunction ℤ :=
  ArithmeticFunction.eulerProduct (fun q : Nat.Primes ↦ ArithmeticFunction.ofPowerSeries q
    (PowerSeries.invOfUnit
      (TauTrack.heckePoly (ShimuraLift.lamLift RotationAverage.lam q) (ShimuraLift.cLift q)) 1))

theorem coeff_invOfUnit_heckePoly (a c : ℤ) :
    (PowerSeries.invOfUnit (TauTrack.heckePoly a c) 1).coeff 0 = 1 ∧
      (PowerSeries.invOfUnit (TauTrack.heckePoly a c) 1).coeff 1 = a := by
  have h0 : (PowerSeries.invOfUnit (TauTrack.heckePoly a c) 1).coeff 0 = 1 := by
    rw [PowerSeries.coeff_invOfUnit]; simp
  refine ⟨h0, ?_⟩
  rw [PowerSeries.coeff_invOfUnit]
  simp [Finset.Nat.antidiagonal_succ, TauTrack.heckePoly, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, PowerSeries.coeff_one]

theorem aLift_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    aLift (p ^ e) = (PowerSeries.invOfUnit (TauTrack.heckePoly
      (ShimuraLift.lamLift RotationAverage.lam p) (ShimuraLift.cLift p)) 1).coeff e := by
  have h := ArithmeticFunction.eulerProduct_ofPowerSeries_apply_prime_pow
    (fun q : Nat.Primes ↦ (q : ℕ))
    (fun q : Nat.Primes ↦ PowerSeries.invOfUnit
      (TauTrack.heckePoly (ShimuraLift.lamLift RotationAverage.lam q) (ShimuraLift.cLift q)) 1)
    (fun q ↦ by simp) (fun q ↦ q.prop) Subtype.val_injective ⟨p, hp⟩ e
  exact h

theorem aLift_one : aLift 1 = 1 := by
  have h := aLift_prime_pow Nat.prime_two 0
  rw [pow_zero] at h
  rw [h, (coeff_invOfUnit_heckePoly _ _).1]

theorem aLift_prime {p : ℕ} (hp : p.Prime) :
    aLift p = ShimuraLift.lamLift RotationAverage.lam p := by
  have h := aLift_prime_pow hp 1
  rw [pow_one] at h
  rw [h, (coeff_invOfUnit_heckePoly _ _).2]

theorem aLift_two : aLift 2 = 16 := by
  rw [aLift_prime Nat.prime_two]
  rfl

theorem aLift_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    aLift p = RotationAverage.lam p := by
  rw [aLift_prime hp]
  simp [ShimuraLift.lamLift, hp2]

theorem qParam_one_pow (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 (τ : ℂ) ^ n = cexp (2 * π * I * n * τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- **The `q`-expansion of a weight-`10` form with values `Θ_Q(0) + Θ_Q(h)`**: `768 a(n)`. -/
theorem coeff_of_hurwitz (F : CuspForm Γ₂ 10)
    (hF : ∀ τ, F τ = HurwitzTheta.hurThetaVec τ 0 + HurwitzTheta.hurThetaVec τ HurwitzTheta.hClass)
    (n : ℕ) : (qExpansion 1 F).coeff n = 768 * (aLift n : ℂ) := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique (f := F)
    (c := fun n ↦ 768 * (aLift n : ℂ)) one_pos one_mem_strictPeriods_Γ₂ (fun τ ↦ ?_) n
  have h := JointHecke.joint_weight_ten.2 τ
  rw [← hF] at h
  refine h.congr_fun fun m ↦ ?_
  rw [smul_eq_mul, qParam_one_pow]
  rfl

/-- The coefficient functional `F ↦ a_n(F)` on `M₁₀(Γ₀(2))`. -/
noncomputable def c10 (n : ℕ) : ModularForm Γ₂ 10 →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp (qExpansionAt 1)

theorem c10_apply (n : ℕ) (f : ModularForm Γ₂ 10) : c10 n f = (qExpansion 1 f).coeff n := by
  rw [c10, LinearMap.comp_apply, qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

/-- **`Θ_Q(0) + Θ_Q(h) = 768 f₂`**, by Sturm's bound for `M₁₀(Γ₀(2))` (`10 · 3/12 = 2`: compare
`q⁰, q¹, q²`), for any cusp form `F` of weight `10` on `Γ₀(2)` with these values (S76's
`thetaQ`). -/
theorem eq_768_f2 (F : CuspForm Γ₂ 10)
    (hF : ∀ τ, F τ = HurwitzTheta.hurThetaVec τ 0 +
      HurwitzTheta.hurThetaVec τ HurwitzTheta.hClass) :
    F = (768 : ℂ) • f2 := by
  have hM : CuspForm.toModularFormₗ F = (768 : ℂ) • CuspForm.toModularFormₗ f2 := by
    have hw : Γ₂.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 2
    refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
    rw [card_quotient_Γ₂] at hi
    have hi2 : i ≤ 2 := by simpa using hi
    rw [hw, ← c10_apply, ← c10_apply, map_smul, smul_eq_mul, c10_apply, c10_apply]
    change (qExpansion 1 F).coeff i = 768 * (qExpansion 1 f2).coeff i
    rw [coeff_of_hurwitz F hF]
    interval_cases i
    · rw [ArithmeticFunction.map_zero, coeff_f2, f2c_vals.1]
    · rw [aLift_one, coeff_f2_one]; norm_num
    · rw [aLift_two, coeff_f2_two]; norm_num
  ext τ
  have := congrArg (fun G : ModularForm Γ₂ 10 ↦ G τ) hM
  simpa using this

/-- **The newform's eigenvalues.** If `Θ_Q(0) + Θ_Q(h)` is a cusp form of weight `10` on `Γ₀(2)`
(S76's `thetaQ`), then the `n`-th coefficient of `f₂ = η⁸(z)η⁸(2z)Θ_{D₄}` is `a(n)`, the Euler
product of the rotation averages; in particular `a_p(f₂) = λ_p` at every odd prime and
`a₂(f₂) = 16`. -/
theorem newform_eigenvalues (F : CuspForm Γ₂ 10)
    (hF : ∀ τ, F τ = HurwitzTheta.hurThetaVec τ 0 +
      HurwitzTheta.hurThetaVec τ HurwitzTheta.hClass) :
    F = (768 : ℂ) • f2 ∧ (∀ n, (qExpansion 1 f2).coeff n = aLift n) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → (qExpansion 1 f2).coeff p = RotationAverage.lam p := by
  have hEq := eq_768_f2 F hF
  have hc : ∀ n, (qExpansion 1 f2).coeff n = aLift n := by
    intro n
    have h := coeff_of_hurwitz F hF n
    have hf : (⇑F : ℍ → ℂ) = (768 : ℂ) • ⇑f2 := by rw [hEq]; rfl
    rw [hf, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_Γ₂, map_smul,
      smul_eq_mul] at h
    exact mul_left_cancel₀ (by norm_num) h
  refine ⟨hEq, hc, fun p hp hp2 ↦ ?_⟩
  rw [hc, aLift_odd_prime hp hp2]

/-- **`a_p(f₂) = λ_p`** at every odd prime, given S76's `thetaQ` (`newform_eigenvalues`). -/
theorem coeff_f2_prime (F : CuspForm Γ₂ 10)
    (hF : ∀ τ, F τ = HurwitzTheta.hurThetaVec τ 0 +
      HurwitzTheta.hurThetaVec τ HurwitzTheta.hClass)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (qExpansion 1 f2).coeff p = RotationAverage.lam p :=
  (newform_eigenvalues F hF).2.2 p hp hp2

end TauTrack.S73.LevelTwo
