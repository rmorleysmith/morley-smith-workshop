module

public import TauTrack.Corners.ShaAmplitude.TwistPeriod
public import TauTrack.Szpiro.ManinLattice11
public import TauTrack.Linkups.GrossPeriods
public import TauTrack.GrossPrime.Q11GrossPrimeD

/-!
# The twisted central values of `11a1` in units of the real periods of the twists

For every negative fundamental discriminant `D` with `χ_D(11) = −1` and every model
`E^D = E.quadraticTwistOf t n` (`t² − 4n = D`) of the twist of `E = 11a1`, with `C` a change of
variables to a global minimal equation (scaling factor `u_D`),

  `4 · |u_D| · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²`        (`four_mul_L_twist_eta11`)

where `m₁₁(D) = e₁(D) − e₂(D)` is the amplitude of Gross's point (the `t_D` of
`sha_amplitude.py`) and `Ω(E^D)` is TauTrack's `minimalRealPeriod`. With `s_D = m₁₁(D)/2`:
`L(E^D, 1)/Ω(E^D) = s_D²/|u_D|`, the formula `#Ш·∏c/#tors² = κ_E t_D² λ(D)` of
`docs/CORNERS-SHA-AMPLITUDE.md` at `κ_E = 1/2`, `λ(D) = 1/(2|u_D|)`.

The ingredients, all proved:

* `Linkups.GrossPeriods.sqrt_mul_L_twist_eta11`: `√|D| · L(f₁₁ ⊗ χ_D, 1) = π · Re w · m₁₁(D)²`
  (Gross's formula with the Riemann bilinear relation `⟨f, f⟩ = 5κ Re w`).
* `negOnePeriod_E11Q`: `Ω⁻(11a1) = 4π · Re w`, the positive generator of the purely imaginary
  periods `ℤ · 4πi Re w` of the lattice `2πi Λ_f` (Manin's lattice, `Szpiro.ManinLattice11`).
* `sqrt_mul_minimalRealPeriod_quadraticTwistOf`: `√|D| · Ω(E^D) = |u_D| · Ω⁻(E)`.

Instances with the global minimal model proved: `D = −3` (`E^{−3} = E.quadraticTwistOf 1 1`,
`L(f₁₁ ⊗ χ₋₃, 1) = Ω(E^{−3})`) and `D = −67` (`E^{−67} = E.quadraticTwistOf 1 17`,
`L(f₁₁ ⊗ χ₋₆₇, 1) = 9 · Ω(E^{−67})`). For both the twisted model is integral and globally minimal:
`gcd(Δ, c₄) = D²` with `|D|` prime and `v_{|D|}(Δ) = 6 < 12` (`isGlobalMinimal_of_bezout`).
The value `9 = 3²` at `D = −67` is the square of the weight `w_c = 3` of the hexagonal class of
level `11` carrying Gross's point (`docs/RANK-LADDER.md` §4); PARI gives `#Ш(E^{−67}) = 9`,
`c(E^{−67}) = 1`, `E^{−67}(ℚ)_tors = 0`.

Classical links (recalled): B. Gross (1987), Prop. 11.2; Yu. Manin (1972) and B. Edixhoven (1991)
for the Manin constant `1` of `11a1`; B. Birch (1971) for twisted modular symbols.
-/

@[expose] public section

open Complex WeierstrassCurve IsDedekindDomain TauCeti TauCeti.WorkedExamples
open TauTrack.Manin TauTrack.S48 TauTrack.S51
open TauTrack.GrossZagier TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.S75.TwistFricke (chiD)
open scoped Real

namespace TauTrack.Corners.ShaAmplitude

/-- **Global minimality from one common prime.** If `a Δ + b c₄ = q^k` for a prime `q` and
`q¹² ∤ Δ`, the equation `W` over `ℤ` is globally minimal: at primes other than `q`, `Δ` or `c₄` is
a unit; at `q`, the valuation of `Δ` is below `12`. -/
theorem isGlobalMinimal_of_bezout (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic] {q : ℤ} (hq : Prime q) {k : ℕ}
    {a b : ℤ} (hab : a * W.Δ + b * W.c₄ = q ^ k) (h12 : ¬ q ^ 12 ∣ W.Δ) :
    IsGlobalMinimal ℤ (W.baseChange ℚ) := by
  refine IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
  by_cases hqv : q ∈ v.asIdeal
  · have hv : v.asIdeal = Ideal.span {q} :=
      (((Ideal.span_singleton_prime hq.ne_zero).2 hq).isMaximal
          (by simpa using hq.ne_zero)).eq_of_le v.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).2 hqv) |>.symm
    refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ _ ?_
    rwa [hv, Ideal.span_singleton_pow, Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  · refine isMinimal_baseChange_of_Δ_notMem_or_c₄_notMem _ ?_
    rw [← not_and_or]
    rintro ⟨hΔ, hc⟩
    have hk : q ^ k ∈ v.asIdeal :=
      hab ▸ add_mem (Ideal.mul_mem_left _ a hΔ) (Ideal.mul_mem_left _ b hc)
    exact hqv (v.isPrime.mem_of_pow_mem k hk)

namespace Level11

/-- **`Ω⁻(11a1) = 4π · Re w`**, `w = ∫_{−1/3}^0 f₁₁`: the purely imaginary periods of
`2πi Λ_f = 2πi(ℤ · 5κi + ℤ · w)` are `ℤ · 4πi Re w`. -/
theorem negOnePeriod_E11Q : negOnePeriod (E11Q.baseChange ℝ) = 4 * π * (x 3).re := by
  have hre := re_x_three_pos
  have hw : x 3 = ((x 3).re : ℂ) - ((5 * κ / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [im_x_three]
  refine negOnePeriod_baseChange_eq E11Q (by rw [Szpiro.Δ_E11Q]; norm_num) (by positivity) ?_ ?_
  · refine Szpiro.mem_periodLattice_E11C_iff.mpr (mem_omegaLattice11_iff.mpr ?_)
    refine ⟨5 * (κ * I) + 2 * x 3,
      add_mem five_mul_kappa_I_mem (by simpa [two_mul] using add_mem x_three_mem x_three_mem), ?_⟩
    push_cast at hw ⊢
    linear_combination (4 * (π : ℂ) * I) * hw
  · intro z hz hz0
    obtain ⟨l, hl, rfl⟩ := mem_omegaLattice11_iff.mp (Szpiro.mem_periodLattice_E11C_iff.mp hz)
    have him : l.im = 0 := by
      have h : (2 * π * I * l).re = -(2 * π * l.im) := by simp [mul_re, mul_im]
      rw [h] at hz0
      have : 2 * π * l.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    obtain ⟨n, rfl⟩ := exists_eq_of_mem_of_im_eq_zero hl him
    refine ⟨n, ?_⟩
    rw [cuspIntegral_zero_infty_eq]
    push_cast at hw ⊢
    linear_combination (4 * (π : ℂ) * I * n) * hw

/-- **The twisted central values of `11a1` in units of `Ω(E^D)`.** For every negative fundamental
`D` with `χ_D(11) = −1`, every twist model `E^D = E.quadraticTwistOf t n` with `t² − 4n = D`,
and every change of variables `C` to a global minimal equation of `E^D`:
`4 |u_C| · L(f₁₁ ⊗ χ_D, 1) = Ω(E^D) · m₁₁(D)²`. -/
theorem four_mul_L_twist_eta11 {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1)
    {t n : ℚ} (htn : t ^ 2 - 4 * n = D) [(E11Q.quadraticTwistOf t n).IsElliptic]
    {C : VariableChange ℚ} (hC : IsGlobalMinimal ℤ (C • E11Q.quadraticTwistOf t n)) :
    4 * ((|((C.u : ℚ) : ℝ)| : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      ((E11Q.quadraticTwistOf t n).minimalRealPeriod : ℂ) * (grossM11 D : ℂ) ^ 2 := by
  have hDℚ : t ^ 2 - 4 * n < 0 := by rw [htn]; exact_mod_cast hD_neg
  have h2 := sqrt_mul_minimalRealPeriod_quadraticTwistOf E11Q hDℚ hC
  rw [negOnePeriod_E11Q] at h2
  have harg : -((t : ℝ) ^ 2 - 4 * n) = (D.natAbs : ℝ) := by
    have : ((t : ℝ) ^ 2 - 4 * n) = (D : ℝ) := by exact_mod_cast htn
    rw [this, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hD_neg)]
  rw [harg] at h2
  have h2c : ((Real.sqrt (D.natAbs : ℝ) : ℝ) : ℂ) *
      ((E11Q.quadraticTwistOf t n).minimalRealPeriod : ℂ) =
      ((|((C.u : ℚ) : ℝ)| : ℝ) : ℂ) * (4 * (π : ℂ) * ((x 3).re : ℂ)) := by
    exact_mod_cast h2
  have h1 := Linkups.GrossPeriods.sqrt_mul_L_twist_eta11 hD_neg hD_fund hχ11
  have hs : ((Real.sqrt (D.natAbs : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (D.natAbs : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr hD_neg.ne)
    exact_mod_cast this.ne'
  apply mul_left_cancel₀ hs
  linear_combination (4 * ((|((C.u : ℚ) : ℝ)| : ℝ) : ℂ)) * h1 - (grossM11 D : ℂ) ^ 2 * h2c

/-! ### `D = −3` and `D = −67`: the twist models and their global minimality -/

/-- The twist of `11a1` by `−3` over `ℤ`: `curve11a2.quadraticTwistOf 1 1` (`1 − 4 = −3`). -/
abbrev curveM3 : WeierstrassCurve ℤ := curve11a2.quadraticTwistOf 1 1

/-- The twist of `11a1` by `−67` over `ℤ`: `curve11a2.quadraticTwistOf 1 17` (`1 − 68 = −67`). -/
abbrev curveM67 : WeierstrassCurve ℤ := curve11a2.quadraticTwistOf 1 17

theorem baseChange_curveM3 : curveM3.baseChange ℚ = E11Q.quadraticTwistOf 1 1 := by
  rw [baseChange_quadraticTwistOf]; simp

theorem baseChange_curveM67 : curveM67.baseChange ℚ = E11Q.quadraticTwistOf 1 17 := by
  rw [baseChange_quadraticTwistOf]; simp

instance isElliptic_twist_m3 : (E11Q.quadraticTwistOf 1 1).IsElliptic :=
  isElliptic_quadraticTwistOf _ _ _ (by norm_num)

instance isElliptic_twist_m67 : (E11Q.quadraticTwistOf 1 17).IsElliptic :=
  isElliptic_quadraticTwistOf _ _ _ (by norm_num)

instance isElliptic_curveM3 : (curveM3.baseChange ℚ).IsElliptic := by
  rw [baseChange_curveM3]; infer_instance

instance isElliptic_curveM67 : (curveM67.baseChange ℚ).IsElliptic := by
  rw [baseChange_curveM67]; infer_instance

/-- `E^{−3}` is globally minimal: `Δ = −3⁶ · 11⁵`, `c₄ = 3² · 496`, `gcd = 3²`. -/
theorem isGlobalMinimal_twist_m3 :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E11Q.quadraticTwistOf 1 1) := by
  have h := isGlobalMinimal_of_bezout curveM3 Int.prime_three (k := 2) (a := -3) (b := -78902)
    (by rw [Δ_quadraticTwistOf, c₄_quadraticTwistOf, Δ_curve11a2, c₄_curve11a2]; norm_num)
    (by rw [Δ_quadraticTwistOf, Δ_curve11a2]; norm_num)
  convert h using 1
  rw [one_smul, baseChange_curveM3]

/-- `E^{−67}` is globally minimal: `Δ = −67⁶ · 11⁵`, `c₄ = 67² · 496`, `gcd = 67²`. -/
theorem isGlobalMinimal_twist_m67 :
    IsGlobalMinimal ℤ ((1 : VariableChange ℚ) • E11Q.quadraticTwistOf 1 17) := by
  have h67 : Prime (67 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h := isGlobalMinimal_of_bezout curveM67 h67 (k := 2) (a := 125) (b := 817882607906)
    (by rw [Δ_quadraticTwistOf, c₄_quadraticTwistOf, Δ_curve11a2, c₄_curve11a2]; norm_num)
    (by rw [Δ_quadraticTwistOf, Δ_curve11a2]; norm_num)
  convert h using 1
  rw [one_smul, baseChange_curveM67]

/-! ### The two instances -/

instance instNeZero_neg_three : NeZero (-(3 : ℤ)).natAbs := ⟨by decide⟩

/-- `m₁₁(−67) = e₁(−67) − e₂(−67) = −6`. -/
theorem grossM11_m67 : grossM11 (-67) = -6 := by
  change grossM11 (-((67 : ℕ) : ℤ)) = -6
  rw [grossM11, emb1_eq (by decide) (by decide), emb2_eq (by decide) (by decide)]
  decide

/-- **`L(f₁₁ ⊗ χ₋₃, 1) = Ω(E^{−3})`**: `s₋₃ = m₁₁(−3)/2 = −1`, `u = 1`. With PARI's
`c(E^{−3}) = 1`, `E^{−3}(ℚ)_tors = 0`, the BSD quotient `#Ш(E^{−3})` is `1`. -/
theorem L_twist_eta11_neg_three :
    ModularForm.L two_pos (twistChiD 11 isFundamentalDiscr_neg_three TauTrack.eta11Form) 1 =
      ((E11Q.quadraticTwistOf 1 1).minimalRealPeriod : ℂ) := by
  have h := four_mul_L_twist_eta11 (D := -(3 : ℤ)) (by norm_num) isFundamentalDiscr_neg_three
    chiD_11_neg_three (t := 1) (n := 1) (by norm_num) isGlobalMinimal_twist_m3
  rw [grossM11_neg_three] at h
  simp only [VariableChange.one_def, Units.val_one, Rat.cast_one, abs_one] at h
  push_cast at h
  linear_combination h / 4

/-- **`L(f₁₁ ⊗ χ₋₆₇, 1) = 9 · Ω(E^{−67})`**: `s₋₆₇ = m₁₁(−67)/2 = −3`, `u = 1`. With PARI's
`c(E^{−67}) = 1`, `E^{−67}(ℚ)_tors = 0`, the BSD quotient is `#Ш(E^{−67}) = 9 = 3²`, the square of
the weight of the hexagonal class. -/
theorem L_twist_eta11_m67 :
    ModularForm.L two_pos (twistChiD 11 GrossPrime.Q11.fund_m67 TauTrack.eta11Form) 1 =
      9 * ((E11Q.quadraticTwistOf 1 17).minimalRealPeriod : ℂ) := by
  have hχ : chiD GrossPrime.Q11.fund_m67 (11 : ZMod (-67 : ℤ).natAbs) = -1 := by
    simpa using GrossPrime.Q11.chi11_m67
  have h := four_mul_L_twist_eta11 (D := -67) (by norm_num) GrossPrime.Q11.fund_m67 hχ
    (t := 1) (n := 17) (by norm_num) isGlobalMinimal_twist_m67
  rw [grossM11_m67] at h
  simp only [VariableChange.one_def, Units.val_one, Rat.cast_one, abs_one] at h
  push_cast at h
  linear_combination h / 4

end Level11

end TauTrack.Corners.ShaAmplitude
