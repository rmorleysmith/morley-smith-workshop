/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.ShaAmplitude.TwistPeriod
public import TauTrack.PeriodBridge.GenusOne
public import TauTrack.Heegner.BirchManin
public import TauTrack.Linkups.GrossPeriods
public import TauTrack.CentralValue32.ThetaTrace
public import TauTrack.GrossZagier.TunnellClassesOddCoeff
public import TauTrack.GrossZagier.GrossProjections
public import TauTrack.GrossPrime.Q17GrossSmall
public import TauTrack.GrossPrime.Q19GrossSmall
public import TauTrack.ShimuraKohnen.GaussAllD

/-!
# Twisted central values in the minus lattice, and the Petersson identity at 17 and 19

Let `B : PeriodBridge N W` be a period bridge (a modular parametrisation `ℍ → W(ℂ)` through the
Eichler integral of `f`), with `Δ(W) < 0`, so that the purely imaginary periods of `W` are
`ℤ · iΩ⁻(W)`.

* `negOnePeriod_spec`: **the purely imaginary periods of `W_ℂ` are `ℤ · iΩ⁻`**, with
  `Ω⁻ = negOnePeriod (W_ℝ)` the real period of the twist by `−1` (the lattice of the twist is
  `i·Λ_W`, whose real points are cyclic: `Szpiro.RealPeriod.exists_real_period`).
* `I_mul_sqrt_mul_L_twist_mem`: **`i√|D| · L(f ⊗ χ_D, 1) ∈ Λ_W`** for every negative
  fundamental `D` prime to `N`: the Birch–Manin formula (`Heegner.BirchManin`) with
  `g(χ_D) = i√|D|` (`ShimuraKohnen.gaussSum_chiD`) writes it as `2πi Σ_a χ_D(a) ∫₀^{a/|D|} f`;
  each `∫₀^{a/|D|} f` is a period of `f` (`Manin.LevelN.cuspIntegral_zero_div_mem`), and
  `2πi Λ_f ⊆ Λ_W` (`PeriodBridge.period_mem_periodLattice`).
* `exists_int_sqrt_mul_L_twist_eq`: so **`√|D| · L(f ⊗ χ_D, 1) = k · Ω⁻` with `k ∈ ℤ`** when the
  value is real.

At `17a1` and `19a1` (`PeriodBridge.bridge17`, `bridge19`, `X₀(N)` of genus one), Gross's formula
at one discriminant (`D₀ = −3` at 17, `D₀ = −4` at 19; `GrossPrime.Q17`, `Q19`) with
`L(f, 1) = Ω/4`, resp. `Ω/3` (`GenusOneBSD.CentralValuePeriod`) makes `L(f ⊗ χ_{D₀}, 1)` real and
positive, so `k ≥ 1`, and turns `k = 1` into the Petersson identity

  `8π² ⟨f, f⟩ = Ω(E) · Ω⁻(E)`

(Zagier 1985 with `deg φ = 1` and Manin constant `1`). The integer `k` is pinned to `1` by the
single inequality `√|D₀| · L(f ⊗ χ_{D₀}, 1) < 2Ω⁻(E)` (numerically the ratio is `1/2`):

* `sqrt_mul_L_twist17_m3_eq_of_lt`, `petersson17_of_lt`: at `17a1`, from
  `√3 · L(f₁₇ ⊗ χ₋₃, 1) < 2Ω⁻`.
* `sqrt_mul_L_twist19_m4_eq_of_lt`, `petersson19_of_lt`: at `19a1`, from
  `2 · L(f₁₉ ⊗ χ₋₄, 1) < 2Ω⁻`.

The inequality is the only analytic input left in the lattice comparison at these levels; it is a
crude bound on one twisted central value (`√3 L = 2.74574`, `Ω⁻ = 2.74574` at 17;
`2L = 4.12709`, `Ω⁻ = 4.12709` at 19).
-/

@[expose] public section

open Complex WeierstrassCurve TauCeti TauCeti.Multiquadratic OnePoint
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD peterssonInnerCosetsMF)
open scoped Real

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

namespace TauTrack.Corners.ShaAmplitude

/-! ### The minus lattice -/

/-- **The purely imaginary periods of `W_ℂ` are `ℤ · iΩ⁻`** for `W/ℚ` with `Δ < 0`. -/
theorem negOnePeriod_spec (W : WeierstrassCurve ℚ) [W.IsElliptic] (hΔ : W.Δ < 0) :
    0 < negOnePeriod (W.baseChange ℝ) ∧
      ((negOnePeriod (W.baseChange ℝ) : ℂ) * I) ∈ (W.baseChange ℂ).periodLattice ∧
      ∀ z ∈ (W.baseChange ℂ).periodLattice, z.re = 0 →
        ∃ n : ℤ, z = n * ((negOnePeriod (W.baseChange ℝ) : ℂ) * I) := by
  obtain ⟨L₀, hL, h₂, h₃⟩ := Szpiro.RealPeriod.exists_periodPair_baseChange W
  set c : ℂˣ := Units.mk0 I I_ne_zero
  have hc : (c : ℂ) = I := rfl
  have h₂' : (c • L₀).g₂ =
      ((((W.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).c₄ / 12 : ℝ) : ℂ) := by
    rw [PeriodPair.g₂_smul, h₂, hc, c₄_quadraticTwistOf]
    push_cast
    simp
  have h₃' : (c • L₀).g₃ =
      ((((W.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).c₆ / 216 : ℝ) : ℂ) := by
    have h6 : I ^ 6 = -1 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, I_sq]; norm_num
    rw [PeriodPair.g₃_smul, h₃, hc, h6, c₆_quadraticTwistOf]
    push_cast
    ring
  obtain ⟨ω, hω, hωL, hreal⟩ := Szpiro.RealPeriod.exists_real_period (c • L₀) h₂' h₃'
  have hΔ' : ((W.baseChange ℝ).quadraticTwistOf 0 (1 / 4)).Δ < 0 := by
    rw [Δ_quadraticTwistOf]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_ratCast]
    have : ((W.Δ : ℚ) : ℝ) < 0 := by exact_mod_cast hΔ
    nlinarith
  have hneg : negOnePeriod (W.baseChange ℝ) = ω :=
    Szpiro.RealPeriod.realPeriod_eq_of_lattice _ hΔ' h₂' h₃' hω hωL hreal
  rw [hneg]
  refine ⟨hω, ?_, ?_⟩
  · have h : (c : ℂ) * (-((ω : ℂ) * I)) ∈ (c • L₀).lattice := by
      convert hωL using 1
      rw [hc]
      linear_combination (-(ω : ℂ)) * I_sq
    rw [PeriodPair.mul_mem_lattice_smul_iff, hL] at h
    simpa using neg_mem h
  · intro z hz hre
    have h1 : (c : ℂ) * z ∈ (c • L₀).lattice :=
      (PeriodPair.mul_mem_lattice_smul_iff (L := L₀) (c := c) (x := z)).mpr (by rw [hL]; exact hz)
    obtain ⟨n, hn⟩ := hreal _ h1 (by rw [hc]; simp [hre])
    refine ⟨-n, ?_⟩
    rw [hc] at hn
    push_cast
    linear_combination (-I) * hn + z * I_sq

/-! ### Twisted central values are minus periods -/

section Bridge

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- **`i√|D| · L(f ⊗ χ_D, 1)` is a period of `W`**, for a period bridge `B` and a negative
fundamental discriminant `D` prime to `N`. -/
theorem I_mul_sqrt_mul_L_twist_mem (B : PeriodBridge N W) {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0) (hcop : Nat.Coprime D.natAbs N) :
    I * ((Real.sqrt D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD N hD B.f) 1 ∈
      (W.baseChange ℂ).periodLattice := by
  have h := Heegner.BirchManin.gaussSum_mul_L_twistForm B.f
    (GrossZagier.TunnellClasses.chiD_isPrimitive hD) (CentralValue32.chiD_ne_one hDneg hD)
  rw [CentralValue32.chiD_inv_eq_self hD, ShimuraKohnen.gaussSum_chiD hD hDneg,
    Linkups.GrossPeriods.L_twistForm_chiD_eq] at h
  have hmem : ∑ a : ZMod D.natAbs, chiD hD a *
      cuspIntegral B.f 𝟎 ((Manin.cuspOf a : ℚ) : OnePoint ℚ) ∈ Manin.LevelN.periodLattice B.f := by
    refine AddSubgroup.sum_mem _ fun a _ ↦ ?_
    by_cases ha : IsUnit a
    · have hn : chiD hD a = ((fundamentalDiscriminantChar D hD a : ℤ) : ℂ) := by
        rw [chiD, fundamentalDiscriminantCharCast_apply]
      rw [hn, ← zsmul_eq_mul]
      refine AddSubgroup.zsmul_mem _ (Manin.LevelN.cuspIntegral_zero_div_mem B.f ?_) _
      refine Nat.Coprime.mul_right hcop ?_
      have := ZMod.val_coe_unit_coprime ha.unit
      rw [IsUnit.unit_spec] at this
      exact this.symm
    · rw [MulChar.map_nonunit _ ha, zero_mul]
      exact zero_mem _
  obtain ⟨γ, hγ, hγeq⟩ : ∃ γ ∈ CongruenceSubgroup.Gamma0 N,
      Manin.LevelN.period B.f γ = ∑ a : ZMod D.natAbs, chiD hD a *
        cuspIntegral B.f 𝟎 ((Manin.cuspOf a : ℚ) : OnePoint ℚ) := hmem
  have hp := B.period_mem_periodLattice hγ
  rw [hγeq, ← h] at hp
  convert hp using 1
  ring

/-- **`√|D| · L(f ⊗ χ_D, 1) = k · Ω⁻(W)` with `k ∈ ℤ`**, for `Δ(W) < 0` and a real value. -/
theorem exists_int_sqrt_mul_L_twist_eq (B : PeriodBridge N W) (hΔ : W.Δ < 0) {D : ℤ}
    [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hDneg : D < 0)
    (hcop : Nat.Coprime D.natAbs N)
    (hreal : (ModularForm.L two_pos (twistChiD N hD B.f) 1).im = 0) :
    ∃ k : ℤ, ((Real.sqrt D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD N hD B.f) 1 =
      k * (negOnePeriod (W.baseChange ℝ) : ℂ) := by
  obtain ⟨-, -, himag⟩ := negOnePeriod_spec W hΔ
  obtain ⟨k, hk⟩ := himag _ (I_mul_sqrt_mul_L_twist_mem B hD hDneg hcop) (by simp [hreal])
  refine ⟨k, ?_⟩
  have h0 : I * (((Real.sqrt D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos (twistChiD N hD B.f) 1 -
      k * (negOnePeriod (W.baseChange ℝ) : ℂ)) = 0 := by
    linear_combination hk
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h I_ne_zero
  · linear_combination h

/-- **`k = 1` from one inequality**: if `√|D| · L = k · Ω⁻` with `0 < √|D| · L < 2Ω⁻`, then
`√|D| · L = Ω⁻`. -/
theorem eq_of_int_mul {x Ωm : ℝ} {k : ℤ} (hx : (x : ℂ) = k * (Ωm : ℂ)) (hΩ : 0 < Ωm)
    (hpos : 0 < x) (hlt : x < 2 * Ωm) : x = Ωm := by
  have hx' : x = k * Ωm := by exact_mod_cast hx
  have hk0 : (0 : ℝ) < k := by
    by_contra h
    push Not at h
    nlinarith
  have hk2 : (k : ℝ) < 2 := by
    by_contra h
    push Not at h
    nlinarith
  have hk1 : k = 1 := by
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < 2 := by exact_mod_cast hk2
    omega
  rw [hx', hk1]
  simp

end Bridge

/-! ### `17a1` -/

section Level17

open TauTrack.BSDLadder.Level17 TauTrack.GrossPrime TauTrack.GrossPrime.Q17

/-- `Δ(17a1) < 0`. -/
theorem Δ_E17Q_neg : E17Q.Δ < 0 := by
  rw [show E17Q = curve17a1.baseChange ℚ from rfl]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
  have : curve17a1.Δ < 0 := by decide
  exact_mod_cast this

/-- `L(f₁₇ ⊗ χ₋₃, 1)` is a positive real number: Gross's formula at `D = −3` with
`L(f₁₇, 1) = Ω/4 > 0` and `⟨f₁₇, f₁₇⟩ > 0`. -/
theorem L_twist17_m3_pos :
    ∃ x : ℝ, 0 < x ∧
      ModularForm.L two_pos (twistChiD 17 isFundamentalDiscr_neg_three cusp17) 1 = x := by
  have hG := gross_formula_17_neg_three
  have hLf := GenusOneBSD.L_cusp17_one_eq_period_div_four
  obtain ⟨-, hpre, hpim⟩ := GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos
    (ne_zero_of_heckeSeq isWeightTwoHeckeSeq17)
  have hpre' : 0 < (peterssonInnerCosetsMF cusp17 (CuspForm.toModularFormₗ cusp17)).re := hpre
  set pet := peterssonInnerCosetsMF cusp17 (CuspForm.toModularFormₗ cusp17)
  have hΩ := E17Q.minimalRealPeriod_pos
  have hs : (0 : ℝ) < Real.sqrt ((-3 : ℤ).natAbs : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  set c : ℝ := Real.sqrt ((-3 : ℤ).natAbs : ℝ) * (E17Q.minimalRealPeriod / 4)
  have hc : 0 < c := by positivity
  have hpim' : pet.im = 0 := hpim
  have hpet : pet = (pet.re : ℂ) := Complex.ext (by simp) (by simp [hpim'])
  refine ⟨2 * π ^ 2 * pet.re / c, by positivity, ?_⟩
  have hLf' : ModularForm.L two_pos cusp17 1 = ((E17Q.minimalRealPeriod / 4 : ℝ) : ℂ) := hLf
  rw [hLf', hpet] at hG
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcC : (c : ℂ) = ((Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℝ) : ℂ) *
      ((E17Q.minimalRealPeriod / 4 : ℝ) : ℂ) := by simp [c]
  push_cast at hG ⊢
  field_simp
  rw [hcC]
  push_cast
  linear_combination hG

/-- **`√3 · L(f₁₇ ⊗ χ₋₃, 1) = Ω⁻(17a1)`**, given `√3 · L(f₁₇ ⊗ χ₋₃, 1) < 2Ω⁻(17a1)`. -/
theorem sqrt_mul_L_twist17_m3_eq_of_lt
    (hlt : (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ).re *
        (ModularForm.L two_pos (twistChiD 17 isFundamentalDiscr_neg_three cusp17) 1).re <
      2 * negOnePeriod (E17Q.baseChange ℝ)) :
    (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ) *
        ModularForm.L two_pos (twistChiD 17 isFundamentalDiscr_neg_three cusp17) 1 =
      (negOnePeriod (E17Q.baseChange ℝ) : ℂ) := by
  obtain ⟨x, hx, hxL⟩ := L_twist17_m3_pos
  have hf : PeriodBridge.bridge17.f = cusp17 := rfl
  have hreal : (ModularForm.L two_pos (twistChiD 17 isFundamentalDiscr_neg_three PeriodBridge.bridge17.f) 1).im = 0 := by
    rw [hf, hxL]; simp
  obtain ⟨k, hk⟩ := exists_int_sqrt_mul_L_twist_eq PeriodBridge.bridge17 Δ_E17Q_neg
    isFundamentalDiscr_neg_three (by norm_num) (by norm_num) hreal
  rw [hf, hxL] at hk
  rw [hxL] at hlt ⊢
  simp only [ofReal_re] at hlt
  have hs : (0 : ℝ) < Real.sqrt ((-3 : ℤ).natAbs : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h := eq_of_int_mul (x := Real.sqrt ((-3 : ℤ).natAbs : ℝ) * x) (by push_cast; exact hk)
    (negOnePeriod_spec E17Q Δ_E17Q_neg).1 (by positivity) hlt
  rw [← h]
  push_cast
  ring

/-- **The Petersson identity at `17a1`**: `8π² ⟨f₁₇, f₁₇⟩ = Ω(17a1) · Ω⁻(17a1)`, given the
inequality `√3 · L(f₁₇ ⊗ χ₋₃, 1) < 2Ω⁻(17a1)`. -/
theorem petersson17_of_lt
    (hlt : (Real.sqrt ((-3 : ℤ).natAbs : ℝ) : ℂ).re *
        (ModularForm.L two_pos (twistChiD 17 isFundamentalDiscr_neg_three cusp17) 1).re <
      2 * negOnePeriod (E17Q.baseChange ℝ)) :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp17 (CuspForm.toModularFormₗ cusp17) =
      ((1 * E17Q.minimalRealPeriod * negOnePeriod (E17Q.baseChange ℝ) : ℝ) : ℂ) := by
  have hG := gross_formula_17_neg_three
  have hLf : ModularForm.L two_pos cusp17 1 = ((E17Q.minimalRealPeriod / 4 : ℝ) : ℂ) :=
    GenusOneBSD.L_cusp17_one_eq_period_div_four
  have h := sqrt_mul_L_twist17_m3_eq_of_lt hlt
  rw [hLf] at hG
  push_cast at hG h ⊢
  linear_combination (-4 : ℂ) * hG + (E17Q.minimalRealPeriod : ℂ) * h

end Level17

/-! ### `19a1` -/

section Level19

open TauTrack.BSDLadder.Level19 TauTrack.GrossPrime TauTrack.GrossPrime.Q19

/-- `Δ(19a1) < 0`. -/
theorem Δ_E19Q_neg : E19Q.Δ < 0 := by
  rw [show E19Q = curve19a1.baseChange ℚ from rfl]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
  have : curve19a1.Δ < 0 := by decide
  exact_mod_cast this

/-- `L(f₁₉ ⊗ χ₋₄, 1)` is a positive real number. -/
theorem L_twist19_m4_pos :
    ∃ x : ℝ, 0 < x ∧ ModularForm.L two_pos
      (twistChiD 19 TauTrack.CentralValue32.isFundamentalDiscr_neg_four cusp19) 1 = x := by
  have hG := gross_formula_19_neg_four
  have hLf := GenusOneBSD.L_cusp19_one_eq_period_div_three
  obtain ⟨-, hpre, hpim⟩ := GrossZagier.GrossProjections.peterssonInnerCosetsMF_self_pos
    (ne_zero_of_heckeSeq isWeightTwoHeckeSeq19)
  have hpre' : 0 < (peterssonInnerCosetsMF cusp19 (CuspForm.toModularFormₗ cusp19)).re := hpre
  set pet := peterssonInnerCosetsMF cusp19 (CuspForm.toModularFormₗ cusp19)
  have hΩ := E19Q.minimalRealPeriod_pos
  have hs : (0 : ℝ) < Real.sqrt ((-4 : ℤ).natAbs : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  set c : ℝ := Real.sqrt ((-4 : ℤ).natAbs : ℝ) * (E19Q.minimalRealPeriod / 3)
  have hc : 0 < c := by positivity
  have hpim' : pet.im = 0 := hpim
  have hpet : pet = (pet.re : ℂ) := Complex.ext (by simp) (by simp [hpim'])
  refine ⟨2 * π ^ 2 * pet.re * (4 / 3) / c, by positivity, ?_⟩
  have hLf' : ModularForm.L two_pos cusp19 1 = ((E19Q.minimalRealPeriod / 3 : ℝ) : ℂ) := hLf
  rw [hLf', hpet] at hG
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcC : (c : ℂ) = ((Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℝ) : ℂ) *
      ((E19Q.minimalRealPeriod / 3 : ℝ) : ℂ) := by simp [c]
  push_cast at hG ⊢
  field_simp
  rw [hcC]
  push_cast
  linear_combination 3 * hG

/-- **`2 · L(f₁₉ ⊗ χ₋₄, 1) = Ω⁻(19a1)`**, given `2 · L(f₁₉ ⊗ χ₋₄, 1) < 2Ω⁻(19a1)`. -/
theorem sqrt_mul_L_twist19_m4_eq_of_lt
    (hlt : (Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℂ).re * (ModularForm.L two_pos
        (twistChiD 19 TauTrack.CentralValue32.isFundamentalDiscr_neg_four cusp19) 1).re <
      2 * negOnePeriod (E19Q.baseChange ℝ)) :
    (Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℂ) * ModularForm.L two_pos
        (twistChiD 19 TauTrack.CentralValue32.isFundamentalDiscr_neg_four cusp19) 1 =
      (negOnePeriod (E19Q.baseChange ℝ) : ℂ) := by
  obtain ⟨x, hx, hxL⟩ := L_twist19_m4_pos
  have hf : PeriodBridge.bridge19.f = cusp19 := rfl
  have hreal : (ModularForm.L two_pos (twistChiD 19 TauTrack.CentralValue32.isFundamentalDiscr_neg_four PeriodBridge.bridge19.f) 1).im = 0 := by
    rw [hf, hxL]; simp
  obtain ⟨k, hk⟩ := exists_int_sqrt_mul_L_twist_eq PeriodBridge.bridge19 Δ_E19Q_neg
    TauTrack.CentralValue32.isFundamentalDiscr_neg_four (by norm_num) (by norm_num) hreal
  rw [hf, hxL] at hk
  rw [hxL] at hlt ⊢
  simp only [ofReal_re] at hlt
  have hs : (0 : ℝ) < Real.sqrt ((-4 : ℤ).natAbs : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have h := eq_of_int_mul (x := Real.sqrt ((-4 : ℤ).natAbs : ℝ) * x) (by push_cast; exact hk)
    (negOnePeriod_spec E19Q Δ_E19Q_neg).1 (by positivity) hlt
  rw [← h]
  push_cast
  ring

/-- **The Petersson identity at `19a1`**: `8π² ⟨f₁₉, f₁₉⟩ = Ω(19a1) · Ω⁻(19a1)`, given the
inequality `2 · L(f₁₉ ⊗ χ₋₄, 1) < 2Ω⁻(19a1)`. -/
theorem petersson19_of_lt
    (hlt : (Real.sqrt ((-4 : ℤ).natAbs : ℝ) : ℂ).re * (ModularForm.L two_pos
        (twistChiD 19 TauTrack.CentralValue32.isFundamentalDiscr_neg_four cusp19) 1).re <
      2 * negOnePeriod (E19Q.baseChange ℝ)) :
    8 * (π : ℂ) ^ 2 * peterssonInnerCosetsMF cusp19 (CuspForm.toModularFormₗ cusp19) =
      ((1 * E19Q.minimalRealPeriod * negOnePeriod (E19Q.baseChange ℝ) : ℝ) : ℂ) := by
  have hG := gross_formula_19_neg_four
  have hLf : ModularForm.L two_pos cusp19 1 = ((E19Q.minimalRealPeriod / 3 : ℝ) : ℂ) :=
    GenusOneBSD.L_cusp19_one_eq_period_div_three
  have h := sqrt_mul_L_twist19_m4_eq_of_lt hlt
  rw [hLf] at hG
  push_cast at hG h ⊢
  linear_combination (-3 : ℂ) * hG + (E19Q.minimalRealPeriod : ℂ) * h

end Level19

end TauTrack.Corners.ShaAmplitude
