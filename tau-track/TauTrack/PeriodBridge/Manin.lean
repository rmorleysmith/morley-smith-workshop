/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.PeriodBridge.CentralValue

/-!
# `L(f, 1)/Ω_f ∈ ℚ` from Manin's relation, and the link between `Ω_f` and the real period of `W`

Let `f` be a cusp form of weight 2 on `Γ₀(N)`, `Λ_f` its group of periods `∫_{i∞}^{γ i∞} f(z) dz`,
`γ ∈ Γ₀(N)` (`Manin.LevelN.periodLattice`), and `2πi·Λ_f` the periods of `2πi f(z) dz`
(`omegaLattice f`).

## Bridge-free part

* `L_one_eq_cuspIntegral`: `L(f, 1) = −2πi ∫₀^{i∞} f(z) dz` (TauCeti's
  `cuspIntegral_mul_pow_zero_infty_eq_L` at `n = 0`).
* `manin_L_one_mem_omegaLattice`: **if `T_p f = λ f` for a prime `p ∤ N`, then
  `(1 + p − λ)·L(f, 1) ∈ 2πi·Λ_f`** (Manin's relation, `Manin.LevelN.manin_mem_periodLattice`).
* `exists_int_mul_L_one_eq_of_isRealPeriod`, `exists_rat_L_one_eq_mul_of_isRealPeriod`: with
  `λ = n ∈ ℤ`, `L(f, 1)` real and `Ω_f` the least positive real period of `2πi·Λ_f`,
  **`(1 + p − n)·L(f, 1) = k·Ω_f` with `k ∈ ℤ`**: `L(f, 1)/Ω_f ∈ ℚ`, with denominator dividing
  `1 + p − n` when `1 + p − n ≠ 0`.

## The link with the curve, through a period bridge

For `B : PeriodBridge N W` let `ω` be the least positive real period of `Λ_W`. TauCeti's
`minimalRealPeriod` of a global minimal model is `Ω = ω` when `Δ < 0` and `Ω = 2ω` when `Δ > 0`
(`Szpiro.RealPeriod.realPeriod_baseChange_eq`, `realPeriod_baseChange_eq_two_mul`).

* `exists_isRealPeriod_omegaLattice`: `2πi·Λ_f ⊆ Λ_W` (`omegaLattice_le`), so if `2πi·Λ_f` has a
  nonzero real point, **its least positive real period is `Ω_f = d·ω` for an integer `d ≥ 1`**,
  the index of `2πi·Λ_f ∩ ℝ` in `Λ_W ∩ ℝ = ℤω`.
* `isRealPeriod_omegaLattice_of_mem`: `d = 1` when `ω ∈ 2πi·Λ_f`, for instance when
  `2πi·Λ_f = Λ_W` (an optimal curve with Manin constant 1).
* `exists_isRealPeriod_omegaLattice_of_hecke`: with a Hecke eigenvalue as above, `1 + p − n ≠ 0`
  and `L(f, 1) ≠ 0`, the nonzero real point `(1 + p − n)·L(f, 1)` exists, so `Ω_f = d·ω`.
* `exists_eq_mul_minimalRealPeriod_of_isRealPeriod`,
  `exists_two_mul_eq_mul_minimalRealPeriod_of_isRealPeriod`: for a global minimal model,
  **`Ω_f = d·Ω` (`Δ < 0`) and `2Ω_f = d·Ω` (`Δ > 0`)**, `Ω = minimalRealPeriod`, `d ≥ 1`.
* `FrickeRelation.addOrderOf_dvd_of_hecke`: **`ord(T₀)` divides `1 + p − a_p`** (Manin–Drinfeld
  for the cusp `0`, through the bridge: the order of `φ(0)` divides `#W(𝔽_p)` when
  `a_p = 1 + p − #W(𝔽_p)`).

The bridge gives `ord(T₀)·L(f, 1) ∈ ℤω` (`CentralValue.lean`); Manin's relation gives
`(1 + p − a_p)·L(f, 1) ∈ ℤΩ_f` without a bridge, and `Ω_f = d·ω` compares the two.

Classical sources: Yu. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv.
Akad. Nauk SSSR 36 (1972); V. G. Drinfeld, Funct. Anal. Appl. 7 (1973); J. Cremona, *Algorithms
for modular elliptic curves*, §2.8 (recalled).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open TauCeti TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.EichlerFricke
open TauTrack.Manin.LevelN HeckeRing.GL2 HeckeRing.GLn
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.PeriodBridge

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ### Bridge-free part -/

section Bridgeless

variable {N : ℕ} [NeZero N] (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)

/-- **`L(f, 1) = −2πi ∫₀^{i∞} f(z) dz`.** -/
theorem L_one_eq_cuspIntegral :
    ModularForm.L two_pos f 1 = -(2 * π * I) * cuspIntegral f 𝟎 OnePoint.infty := by
  have h := cuspIntegral_mul_pow_zero_infty_eq_L two_pos f 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
    pow_one] at h
  have hfun : (fun τ : ℍ ↦ f τ) = ⇑f := rfl
  rw [hfun] at h
  rw [h]
  have h2pi : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

/-- **Manin's relation for `L(f, 1)`**: if `T_p f = λ f` for a prime `p ∤ N`, then
`(1 + p − λ)·L(f, 1) ∈ 2πi·Λ_f`. -/
theorem manin_L_one_mem_omegaLattice {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {ev : ℂ}
    (hT : heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res f) = ev • res f) :
    (1 + p - ev) * ModularForm.L two_pos f 1 ∈ omegaLattice f := by
  rw [omegaLattice, AddSubgroup.mem_map]
  refine ⟨-((1 + p - ev) * cuspIntegral f 𝟎 OnePoint.infty),
    neg_mem (manin_mem_periodLattice f hp hpN hT), ?_⟩
  rw [AddMonoidHom.coe_mulLeft, L_one_eq_cuspIntegral]
  ring

/-- **`(1 + p − n)·L(f, 1) = k·Ω_f`** for the least positive real period `Ω_f` of `2πi·Λ_f`, when
`T_p f = n f` with `n ∈ ℤ` and `L(f, 1)` is real. -/
theorem exists_int_mul_L_one_eq_of_isRealPeriod {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {n : ℤ}
    (hT : heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res f) = (n : ℂ) • res f)
    (hreal : (ModularForm.L two_pos f 1).im = 0) {Ω_f : ℝ}
    (hΩ : S51.IsRealPeriod (omegaLattice f) Ω_f) :
    ∃ k : ℤ, ((1 + p - n : ℤ) : ℝ) * (ModularForm.L two_pos f 1).re = k * Ω_f := by
  have hmem := manin_L_one_mem_omegaLattice f hp hpN hT
  have hL : ModularForm.L two_pos f 1 = (((ModularForm.L two_pos f 1).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hreal])
  have hcast : (1 + p - (n : ℂ)) * ModularForm.L two_pos f 1 =
      ((((1 + p - n : ℤ) : ℝ) * (ModularForm.L two_pos f 1).re : ℝ) : ℂ) := by
    conv_lhs => rw [hL]
    push_cast
    ring
  rw [hcast] at hmem
  obtain ⟨k, hk⟩ := hΩ.2.2 _ hmem (Complex.ofReal_im _)
  exact ⟨k, by exact_mod_cast hk⟩

/-- **`L(f, 1)/Ω_f ∈ ℚ` with denominator dividing `1 + p − n`.** -/
theorem exists_rat_L_one_eq_mul_of_isRealPeriod {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {n : ℤ}
    (hT : heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res f) = (n : ℂ) • res f)
    (hn : 1 + (p : ℤ) - n ≠ 0)
    (hreal : (ModularForm.L two_pos f 1).im = 0) {Ω_f : ℝ}
    (hΩ : S51.IsRealPeriod (omegaLattice f) Ω_f) :
    ∃ k : ℤ, (ModularForm.L two_pos f 1).re = ((k / (1 + p - n) : ℚ) : ℝ) * Ω_f := by
  obtain ⟨k, hk⟩ := exists_int_mul_L_one_eq_of_isRealPeriod f hp hpN hT hreal hΩ
  refine ⟨k, ?_⟩
  have hnR : ((1 + p - n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hn
  push_cast at hnR ⊢
  rw [div_mul_eq_mul_div, eq_div_iff hnR]
  push_cast at hk
  linear_combination hk

end Bridgeless

/-! ### The link with the curve -/

section Link

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic] (B : PeriodBridge N W)

/-- **`Ω_f = d·ω`**: if `2πi·Λ_f` has a nonzero real point, its least positive real period is a
positive integer multiple `d·ω` of the least positive real period `ω` of `Λ_W`. -/
theorem exists_isRealPeriod_omegaLattice {ω : ℝ}
    (hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω) {r : ℝ} (hr0 : r ≠ 0)
    (hr : (r : ℂ) ∈ omegaLattice B.f) :
    ∃ d : ℕ, 0 < d ∧ S51.IsRealPeriod (omegaLattice B.f) (d * ω) := by
  obtain ⟨hω_pos, -, hω_real⟩ := hω
  have hle := B.omegaLattice_le
  -- the integers `k` with `k ω ∈ 2πi·Λ_f`, a subgroup `dℤ` with `d ≥ 0`
  set S : AddSubgroup ℤ := (omegaLattice B.f).comap (zmultiplesHom ℂ (ω : ℂ))
  have hS : ∀ k : ℤ, k ∈ S ↔ ((k * ω : ℝ) : ℂ) ∈ omegaLattice B.f := fun k ↦ by
    simp only [S, AddSubgroup.mem_comap, zmultiplesHom_apply, zsmul_eq_mul]
    push_cast
    rfl
  obtain ⟨a, ha⟩ :=
    (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq S).mp (AddSubgroup.isAddCyclic S)
  set d : ℕ := a.natAbs
  have hd : AddSubgroup.zmultiples (d : ℤ) = S := by rw [Int.zmultiples_natAbs, ha]
  have hmemS : ∀ k : ℤ, k ∈ S ↔ ∃ j : ℤ, j * d = k := fun k ↦ by
    rw [← hd, Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, by rw [hj, mul_comm]⟩
    · rintro ⟨j, hj⟩; exact ⟨j, by rw [← hj, mul_comm]⟩
  -- `r = k₀ ω` with `k₀ ≠ 0` in `S`
  obtain ⟨k₀, hk₀⟩ := hω_real _ (hle hr) (Complex.ofReal_im _)
  have hk₀S : k₀ ∈ S := by
    rw [hS]
    have : ((k₀ * ω : ℝ) : ℂ) = (r : ℂ) := by rw [hk₀]; push_cast; ring
    rw [this]
    exact hr
  have hd0 : d ≠ 0 := by
    intro hd0
    obtain ⟨j, hj⟩ := (hmemS k₀).mp hk₀S
    rw [hd0, Nat.cast_zero, mul_zero] at hj
    rw [← hj] at hk₀
    exact hr0 (by exact_mod_cast (show (r : ℂ) = 0 by rw [hk₀]; simp))
  refine ⟨d, Nat.pos_of_ne_zero hd0, by positivity, ?_, ?_⟩
  · -- `d ω ∈ 2πi·Λ_f`
    have hdS : (d : ℤ) ∈ S := (hmemS d).mpr ⟨1, one_mul _⟩
    rw [hS] at hdS
    exact_mod_cast hdS
  · -- every real point of `2πi·Λ_f` is a multiple of `d ω`
    intro z hz hzi
    obtain ⟨k, hk⟩ := hω_real z (hle hz) hzi
    have hkS : k ∈ S := by
      rw [hS]
      have : ((k * ω : ℝ) : ℂ) = z := by rw [hk]; push_cast; ring
      rw [this]
      exact hz
    obtain ⟨j, hj⟩ := (hmemS k).mp hkS
    refine ⟨j, ?_⟩
    rw [hk, ← hj]
    push_cast
    ring

/-- **`d = 1` when `ω ∈ 2πi·Λ_f`**: then `ω` is also the least positive real period of `2πi·Λ_f`. -/
theorem isRealPeriod_omegaLattice_of_mem {ω : ℝ}
    (hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω)
    (hωf : (ω : ℂ) ∈ omegaLattice B.f) : S51.IsRealPeriod (omegaLattice B.f) ω :=
  ⟨hω.1, hωf, fun z hz hzi ↦ hω.2.2 z (B.omegaLattice_le hz) hzi⟩

/-- **`Ω_f = d·ω` from a Hecke eigenvalue**: if `T_p f = n f` for a prime `p ∤ N`, `1 + p − n ≠ 0`
and `L(f, 1) ≠ 0`, then the least positive real period of `2πi·Λ_f` exists and is `d·ω`, `d ≥ 1`. -/
theorem exists_isRealPeriod_omegaLattice_of_hecke (F : B.FrickeRelation (-1)) {ω : ℝ}
    (hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {n : ℤ}
    (hT : heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res B.f) = (n : ℂ) • res B.f)
    (hn : 1 + (p : ℤ) - n ≠ 0) (hL : ModularForm.L two_pos B.f 1 ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ S51.IsRealPeriod (omegaLattice B.f) (d * ω) := by
  have hmem := manin_L_one_mem_omegaLattice B.f hp hpN hT
  have hcast : (1 + p - (n : ℂ)) * ModularForm.L two_pos B.f 1 =
      ((((1 + p - n : ℤ) : ℝ) * (ModularForm.L two_pos B.f 1).re : ℝ) : ℂ) := by
    conv_lhs => rw [F.L_one_eq_re]
    push_cast
    ring
  rw [hcast] at hmem
  refine B.exists_isRealPeriod_omegaLattice hω ?_ hmem
  have hre : (ModularForm.L two_pos B.f 1).re ≠ 0 := fun h ↦
    hL (by rw [F.L_one_eq_re, h, Complex.ofReal_zero])
  exact mul_ne_zero (by exact_mod_cast hn) hre

/-- **`Ω_f = d·Ω` for a global minimal model with `Δ < 0`**: the least positive real period of
`2πi·Λ_f`, if it exists, is a positive integer multiple of TauCeti's `minimalRealPeriod`. -/
theorem exists_eq_mul_minimalRealPeriod_of_isRealPeriod (hmin : W.IsGlobalMinimal ℤ)
    (hΔ : W.Δ < 0) {Ω_f : ℝ} (hΩf : S51.IsRealPeriod (omegaLattice B.f) Ω_f) :
    ∃ d : ℕ, 0 < d ∧ Ω_f = d * W.minimalRealPeriod := by
  obtain ⟨ω, hω⟩ := Szpiro.RealPeriod.exists_isRealPeriod_periodLattice W
  have hΩ : W.minimalRealPeriod = ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact Szpiro.RealPeriod.realPeriod_baseChange_eq W hΔ hω.1 hω.2.1 hω.2.2
  obtain ⟨d, hd, hdω⟩ := B.exists_isRealPeriod_omegaLattice hω hΩf.1.ne' hΩf.2.1
  exact ⟨d, hd, by rw [hΩ]; exact hΩf.unique hdω⟩

/-- **`2Ω_f = d·Ω` for a global minimal model with `Δ > 0`** (two real components, `Ω = 2ω`). -/
theorem exists_two_mul_eq_mul_minimalRealPeriod_of_isRealPeriod (hmin : W.IsGlobalMinimal ℤ)
    (hΔ : 0 < W.Δ) {Ω_f : ℝ} (hΩf : S51.IsRealPeriod (omegaLattice B.f) Ω_f) :
    ∃ d : ℕ, 0 < d ∧ 2 * Ω_f = d * W.minimalRealPeriod := by
  obtain ⟨ω, hω⟩ := Szpiro.RealPeriod.exists_isRealPeriod_periodLattice W
  have hΩ : W.minimalRealPeriod = 2 * ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact Szpiro.RealPeriod.realPeriod_baseChange_eq_two_mul W hΔ hω.1 hω.2.1 hω.2.2
  obtain ⟨d, hd, hdω⟩ := B.exists_isRealPeriod_omegaLattice hω hΩf.1.ne' hΩf.2.1
  refine ⟨d, hd, ?_⟩
  rw [hΩ, hΩf.unique hdω]
  ring

variable {B}

/-- `exp_W(k·L(f, 1)) = k • T₀` for `k ∈ ℤ`. -/
theorem FrickeRelation.expCurve_zsmul_L_one (F : B.FrickeRelation (-1)) (k : ℤ) :
    expCurve W (((k * (ModularForm.L two_pos B.f 1).re : ℝ) : ℂ)) = ratPointCHom W (k • F.T₀) := by
  have h1 : ((k * (ModularForm.L two_pos B.f 1).re : ℝ) : ℂ) =
      k • ModularForm.L two_pos B.f 1 := by
    rw [zsmul_eq_mul, F.L_one_eq_re]
    push_cast
    rfl
  rw [h1, map_zsmul, F.expCurve_L_one, map_zsmul, ratPointCHom_apply]

/-- **The order of `T₀` divides `1 + p − a_p`**: Manin–Drinfeld for the cusp `0`, through the
bridge. -/
theorem FrickeRelation.addOrderOf_dvd_of_hecke (F : B.FrickeRelation (-1)) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) {n : ℤ}
    (hT : heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res B.f) = (n : ℂ) • res B.f) :
    (addOrderOf F.T₀ : ℤ) ∣ 1 + p - n := by
  have hmem := B.omegaLattice_le (manin_L_one_mem_omegaLattice B.f hp hpN hT)
  have hcast : (1 + p - (n : ℂ)) * ModularForm.L two_pos B.f 1 =
      ((((1 + p - n : ℤ) : ℝ) * (ModularForm.L two_pos B.f 1).re : ℝ) : ℂ) := by
    conv_lhs => rw [F.L_one_eq_re]
    push_cast
    ring
  rw [hcast] at hmem
  have h0 : expCurve W ((((1 + p - n : ℤ) : ℝ) * (ModularForm.L two_pos B.f 1).re : ℝ) : ℂ) = 0 :=
    (GenusOneBSD.expCurve_eq_zero_iff W _).mpr hmem
  rw [F.expCurve_zsmul_L_one, ← map_zero (ratPointCHom W),
    (ratPointCHom_injective W).eq_iff] at h0
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr h0

end Link

end TauTrack.PeriodBridge
