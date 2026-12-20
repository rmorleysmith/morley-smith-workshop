/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.GenusOneBSD.PrimeLevelInvariants
public import TauTrack.GenusOneBSD.WeakBSD
public import TauTrack.Szpiro.RealPeriodPositive
public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# General prime-level central `L`-value, minimal real period, and BSD quotient for `19a1` and `17a1`

This module proves the general prime-level central-value / period identity directly from the
modular bridge `ModularBridge` and its Fricke relation (`GenusOneBridge`, `GenusOneFricke`) plus
TauCeti's real period (`Szpiro/RealPeriodLattice.lean`), bypassing any `ManinLattice` construction,
and instantiates it for `19a1` and `17a1`:

## 1. General central-value and period theorems
* `L_cusp_one_eq_two_mul_eich`: for any `D : HalfDiffData N` with `HalfDiffPositive D`,
  `L(f, 1) = 2 · eich D (i / √N)`.
* `expCurve_L_cusp_one`: evaluating `FrickeRelation (-1)` at the Fricke fixed point `τ₀ = i / √N`
  gives `expCurve (WZ⁄ℚ) (L(f, 1)) = ratPointC (WZ⁄ℚ) fricke.T₀`.
* `exists_mul_L_one_eq_mul_minimalRealPeriod`: when `WZ.Δ < 0` and `IsCoprime WZ.c₄ WZ.Δ`, with
  `m = addOrderOf fricke.T₀`, there exists `k > 0` coprime to `m` such that
  `m · L(f, 1).re = k · Ω(WZ⁄ℚ)`.
* `L_cusp_one_eq_minimalRealPeriod_div_of_lt`: if `m · L(f, 1).re < r · Ω` where every `k > 1`
  coprime to `m` satisfies `r ≤ k`, then `L(f, 1) = Ω(WZ⁄ℚ) / m`.

## 2. Numerical bounds and exact central `L`-values for `19a1` and `17a1`
* `realPeriod_ge_of_cubic_bounds`: general lower bound `4 / √(C a) ≤ Ω(W)` when
  `0 < Ψ₂Sq(x) ≤ C x³` for `x > a > 0`.
* `minimalRealPeriod_E19Q_gt`: `99 / 100 < Ω(19a1)` (`C = 5, a = 13/4`, `8 / √65 > 99/100`).
* `minimalRealPeriod_E17Q_gt`: `12 / 10 < Ω(17a1)` (`C = 4, a = 11/4`, `4 / √11 > 12/10`).
* `L_cusp_one_re_lt_six_tenths`: general upper bound `L(f, 1).re < 6 / 10` for any
  `HalfDiffPositive D` with `N ≤ 19`.
* `L_cusp19_one_re_lt`, `L_cusp17_one_re_lt`: `L(f₁₉, 1).re < 6 / 10` and `L(f₁₇, 1).re < 6 / 10`.
* `continuation_E19Q_one_eq_period_div_three`: `F(1) = Ω(19a1) / 3` for every continuation `F`.
* `continuation_E17Q_one_eq_period_div_four`: `F(1) = Ω(17a1) / 4` for every continuation `F`.

## 3. BSD quotient and `BirchSwinnertonDyer ↔ (Finite Ш → #Ш = 1)`
* `bsdQuotient_of_rank_zero`, `birchSwinnertonDyer_iff_of_rank_zero`: general rank-0 BSD quotient
  and equivalence.
* `bsdQuotient_E19Q`, `birchSwinnertonDyer_E19Q_iff`.
* `bsdQuotient_E17Q`, `birchSwinnertonDyer_E17Q_iff`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real MeasureTheory Set Filter Topology WeierstrassCurve Matrix
open TauCeti TauTrack.BSDLadder TauTrack.BSDLadder.GenusOne
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances
open TauTrack.Szpiro.RealPeriod
open scoped PeriodPair ModularForm

noncomputable section

namespace TauTrack.GenusOneBSD

/-! ### Section 1: General central `L`-value / period theorem -/

section GeneralCentralValue

/-- The Fricke fixed point `τ₀ = i / √N ∈ ℍ` for `N > 0`. -/
def frickeFixedPoint (N : ℕ) : ℍ :=
  UpperHalfPlane.ofComplex (Complex.I / Real.sqrt (N : ℕ))

theorem im_I_div_sqrt_pos {N : ℕ} [NeZero N] :
    0 < (Complex.I / (Real.sqrt (N : ℕ) : ℂ)).im := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 0 < Real.sqrt (N : ℕ) := Real.sqrt_pos.mpr hN
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  simpa using inv_pos.mpr hs

theorem coe_frickeFixedPoint {N : ℕ} [NeZero N] :
    ((frickeFixedPoint N : ℍ) : ℂ) = Complex.I / Real.sqrt (N : ℕ) :=
  coe_ofComplex_of_im_pos im_I_div_sqrt_pos

/-- The Fricke involution `w_N` fixes `τ₀ = i / √N`. -/
theorem fricke_frickeFixedPoint (N : ℕ) [NeZero N] :
    fricke N (frickeFixedPoint N) = frickeFixedPoint N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 0 < Real.sqrt (N : ℕ) := Real.sqrt_pos.mpr hN
  have hsC : (Real.sqrt (N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsq : (Real.sqrt (N : ℕ) : ℂ) ^ 2 = (N : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hN.le]
    norm_cast
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_frickeFixedPoint]
  field_simp [hNC, hsC, Complex.I_ne_zero]
  rw [← hsq]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `eich D (i / √N) = 2π ∫_{1/√N}^∞ f(iu) du` for any `HalfDiffPositive D`. -/
theorem eich_frickeFixedPoint_eq_two_pi_integral {N : ℕ} [NeZero N] {D : HalfDiffData N}
    (Hpos : HalfDiffPositive D) :
    eich D (frickeFixedPoint N) =
      ((2 * Real.pi * ∫ u in Set.Ioi (1 / Real.sqrt (N : ℕ)), (D.phi u).re : ℝ) : ℂ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 0 < Real.sqrt (N : ℕ) := Real.sqrt_pos.mpr hN
  set a : ℝ := 1 / Real.sqrt (N : ℕ)
  have ha : 0 < a := by positivity
  have heq := TauCeti.CuspFormClass.eichlerIntegral_eq_integral D.cusp one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map N) 0 (frickeFixedPoint N)
  change eich D (frickeFixedPoint N) = _ at heq
  rw [heq]
  simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
  rw [MeasureTheory.integral_mul_const]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), D.cusp (ofComplex ((frickeFixedPoint N : ℂ) + t * Complex.I)) =
      ∫ t in Set.Ioi (0 : ℝ), (((D.phi (t + a)).re : ℝ) : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hz : (frickeFixedPoint N : ℂ) + (t : ℂ) * Complex.I = Complex.I * ((t + a : ℝ) : ℂ) := by
      rw [coe_frickeFixedPoint]
      push_cast [a]
      ring
    rw [hz, HalfDiffData.cusp_ofComplex_I_mul Hpos (by linarith)]
  rw [hcongr, integral_complex_ofReal]
  have hshift : ∫ t in Set.Ioi (0 : ℝ), (D.phi (t + a)).re =
      ∫ u in Set.Ioi a, (D.phi u).re := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hind : (fun t : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun x ↦ (D.phi (x + a)).re) t) =
        fun t : ℝ ↦ (Set.Ioi a).indicator (fun u ↦ (D.phi u).re) (t + a) := by
      funext t
      simp only [Set.indicator, Set.mem_Ioi]
      split_ifs <;> first | rfl | (exfalso; linarith)
    rw [hind]
    exact MeasureTheory.integral_add_right_eq_self
      ((Set.Ioi a).indicator fun u ↦ (D.phi u).re) a
  rw [hshift]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Central value as twice the Eichler integral at `i / √N`**:
`L(f, 1) = 2 · eich D (i / √N)` for any `HalfDiffPositive D`. -/
theorem L_cusp_one_eq_two_mul_eich {N : ℕ} [NeZero N] {D : HalfDiffData N}
    (Hpos : HalfDiffPositive D) :
    ModularForm.L two_pos D.cusp 1 =
      2 * eich D (UpperHalfPlane.ofComplex (Complex.I / Real.sqrt (N : ℕ))) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs : 0 < Real.sqrt (N : ℕ) := Real.sqrt_pos.mpr hN
  set a : ℝ := 1 / Real.sqrt (N : ℕ)
  have ha : 0 < a := by positivity
  have hNa : (N : ℝ) * a = Real.sqrt (N : ℕ) := by
    simp only [a, mul_one_div]
    rw [div_eq_iff hs.ne', Real.mul_self_sqrt hN.le]
  -- Fold `∫_{0}^{a} (D.phi t).re dt = ∫_{a}^{∞} (D.phi u).re du` via `u = 1 / (N * t)`.
  let g : ℝ → ℝ := fun t ↦ ((N : ℝ) * t)⁻¹
  let g' : ℝ → ℝ := fun t ↦ -((N : ℝ) * t ^ 2)⁻¹
  have hg_deriv : ∀ t ∈ Set.Ioo 0 a, HasDerivWithinAt g (g' t) (Set.Ioo 0 a) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hNt : (N : ℝ) * t ≠ 0 := mul_ne_zero hN.ne' ht0
    have hmul : HasDerivAt (fun x : ℝ ↦ (N : ℝ) * x) (N : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (N : ℝ)
    have hinv : HasDerivAt g (-(N : ℝ) / ((N : ℝ) * t) ^ 2) t := hmul.inv hNt
    refine (hinv.congr_deriv ?_).hasDerivWithinAt
    simp only [g']
    field_simp [hN.ne', ht0]
  have hg_inj : Set.InjOn g (Set.Ioo 0 a) := by
    intro s hs' t ht' hst
    have h1 : (N : ℝ) * s = (N : ℝ) * t := inv_injective hst
    exact mul_left_cancel₀ hN.ne' h1
  have hg_img : g '' Set.Ioo 0 a = Set.Ioi a := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [Set.mem_Ioi, g]
      have h1 : (N : ℝ) * t < Real.sqrt (N : ℕ) := by
        rw [← hNa]
        exact mul_lt_mul_of_pos_left ht.2 hN
      rw [show a = (Real.sqrt (N : ℕ))⁻¹ by simp [a]]
      exact inv_strictAnti₀ (mul_pos hN ht.1) h1
    · intro hu
      simp only [Set.mem_Ioi] at hu
      have hu0 : 0 < u := ha.trans hu
      refine ⟨((N : ℝ) * u)⁻¹, ⟨inv_pos.mpr (mul_pos hN hu0), ?_⟩, ?_⟩
      · have h1 : Real.sqrt (N : ℕ) < (N : ℝ) * u := by
          rw [← hNa]
          exact mul_lt_mul_of_pos_left hu hN
        rw [show a = (Real.sqrt (N : ℕ))⁻¹ by simp [a]]
        exact inv_strictAnti₀ hs h1
      · simp only [g]
        field_simp [hN.ne', hu0.ne']
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv
    hg_inj (fun u ↦ (D.phi u).re)
  rw [hg_img] at hcv
  have hintegrand : ∀ t ∈ Set.Ioo 0 a, |g' t| • (D.phi (g t)).re = (D.phi t).re := by
    intro t ht
    have hinv := D.phi_inv ht.1
    rw [HalfDiffData.phi_eq_re Hpos ht.1,
      HalfDiffData.phi_eq_re Hpos (div_pos one_pos (mul_pos hN ht.1))] at hinv
    have hre : (D.phi (1 / ((N : ℝ) * t))).re = (N : ℝ) * t ^ 2 * (D.phi t).re := by
      have := congrArg Complex.re hinv
      simpa [← Complex.ofReal_pow] using this
    have hg_eq : g t = 1 / ((N : ℝ) * t) := by simp [g]
    have habs : |g' t| = ((N : ℝ) * t ^ 2)⁻¹ := by
      simp only [g', abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hN (sq_pos_of_pos ht.1)))]
    rw [smul_eq_mul, habs, hg_eq, hre, ← mul_assoc,
      inv_mul_cancel₀ (mul_pos hN (sq_pos_of_pos ht.1)).ne', one_mul]
  have hfold : ∫ u in Set.Ioi a, (D.phi u).re = ∫ t in Set.Ioo 0 a, (D.phi t).re := by
    rw [hcv]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hintegrand
  have hint : MeasureTheory.IntegrableOn (fun t ↦ (D.phi t).re) (Set.Ioi 0) :=
    D.integrableOn_phi.re
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha.le).symm
  have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioi a) := Set.Ioc_disjoint_Ioi_same
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), (D.phi t).re =
      (∫ t in Set.Ioc 0 a, (D.phi t).re) + ∫ u in Set.Ioi a, (D.phi u).re := by
    rw [hunion]
    exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi ha.le))
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, ← hfold] at hsplit
  rw [HalfDiffData.L_one_eq_two_pi_integral Hpos, hsplit]
  change _ = 2 * eich D (frickeFixedPoint N)
  rw [eich_frickeFixedPoint_eq_two_pi_integral Hpos]
  push_cast
  ring

/-- **Evaluation of the Fricke relation at `i / √N`**:
`expCurve (WZ⁄ℚ) (L(f, 1)) = ratPointC (WZ⁄ℚ) fricke.T₀`. -/
theorem expCurve_L_cusp_one {N : ℕ} [NeZero N] [Fact N.Prime]
    {D : HalfDiffData N} {P : Params} {WZ : WeierstrassCurve ℤ}
    (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] (Hpos : HalfDiffPositive D)
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (frickeRel : (modularBridge H hPQ hQP hiso).FrickeRelation (-1)) :
    expCurve (curveQ WZ) (ModularForm.L two_pos D.cusp 1) =
      ratPointC (curveQ WZ) frickeRel.T₀ := by
  classical
  set τ₀ := frickeFixedPoint N
  have hfr := frickeRel.pointC_fricke τ₀
  rw [fricke_frickeFixedPoint N, neg_one_zsmul] at hfr
  have h2 : (2 : ℕ) • (modularBridge H hPQ hQP hiso).pointC τ₀ =
      ratPointC (curveQ WZ) frickeRel.T₀ := by
    rw [two_nsmul]
    have hfr' : (modularBridge H hPQ hQP hiso).pointC τ₀ =
        -(modularBridge H hPQ hQP hiso).pointC τ₀ + ratPointC (curveQ WZ) frickeRel.T₀ := hfr
    exact eq_of_sub_eq_zero (by nth_rewrite 1 [hfr']; abel)
  rw [pointC_eq_expCurve H hPQ hQP hiso τ₀, ← map_nsmul, two_nsmul] at h2
  rw [← h2, L_cusp_one_eq_two_mul_eich Hpos, two_mul]
  rfl

/-- `expCurve W z = 0 ↔ z ∈ (W⁄ℂ).periodLattice`. -/
theorem expCurve_eq_zero_iff (W : WeierstrassCurve ℚ) [W.IsElliptic] (z : ℂ) :
    expCurve W z = 0 ↔ z ∈ (W.baseChange ℂ).periodLattice := by
  classical
  have hlat : (periodPair W).lattice = (W.baseChange ℂ).periodLattice :=
    (exists_periodPair_baseChange W).choose_spec.1
  rw [← hlat]
  simp only [expCurve, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
    PeriodPair.weierstrassPointHom_apply, EmbeddingLike.map_eq_zero_iff]
  by_cases hz : z ∈ (periodPair W).lattice
  · rw [(periodPair W).weierstrassPoint_of_mem hz]
    exact iff_of_true rfl hz
  · rw [(periodPair W).weierstrassPoint_of_notMem hz]
    exact iff_of_false (Affine.Point.some_ne_zero _) hz

/-- `ratPointC W` as an injective `AddMonoidHom`. -/
private def ratPointCHom (W : WeierstrassCurve ℚ) :
    W.toAffine.Point →+ (W.baseChange ℂ).toAffine.Point :=
  letI := Classical.decEq ℂ
  AddMonoidHom.mk' (ratPointC W) (Affine.Point.mapAlong_add _ _)

private theorem ratPointCHom_injective (W : WeierstrassCurve ℚ) :
    Function.Injective (ratPointCHom W) := by
  classical
  intro P Q h
  change Affine.Point.mapAlong (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective P =
    Affine.Point.mapAlong (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective Q at h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hns =>
      change Affine.Point.mapAlong (algebraMap ℚ ℂ) _ 0 =
        Affine.Point.mapAlong (algebraMap ℚ ℂ) _ (.some x y hns) at h
      rw [Affine.Point.mapAlong_zero, Affine.Point.mapAlong_some] at h
      exact absurd h.symm (Affine.Point.some_ne_zero _)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change Affine.Point.mapAlong (algebraMap ℚ ℂ) _ (.some x₁ y₁ h₁) =
        Affine.Point.mapAlong (algebraMap ℚ ℂ) _ 0 at h
      rw [Affine.Point.mapAlong_some, Affine.Point.mapAlong_zero] at h
      exact absurd h (Affine.Point.some_ne_zero _)
    | some x₂ y₂ h₂ =>
      rw [Affine.Point.mapAlong_some, Affine.Point.mapAlong_some, Affine.Point.some.injEq] at h
      have hx : x₁ = x₂ := (algebraMap ℚ ℂ).injective h.1
      have hy : y₁ = y₂ := (algebraMap ℚ ℂ).injective h.2
      subst hx; subst hy; rfl

/-- **Exact rationality of `L(f, 1) / Ω`**: if `WZ.Δ < 0` and `IsCoprime WZ.c₄ WZ.Δ`, then with
`m = addOrderOf fricke.T₀` there exists `k > 0` coprime to `m` such that
`m · L(f, 1).re = k · Ω(WZ⁄ℚ)`. -/
theorem exists_mul_L_one_eq_mul_minimalRealPeriod {N : ℕ} [NeZero N] [Fact N.Prime]
    {D : HalfDiffData N} {P : Params} {WZ : WeierstrassCurve ℤ}
    (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] (Hpos : HalfDiffPositive D)
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (frickeRel : (modularBridge H hPQ hQP hiso).FrickeRelation (-1))
    (hΔ : WZ.Δ < 0) (hcop : IsCoprime WZ.c₄ WZ.Δ) :
    ∃ k : ℕ, 0 < k ∧ Nat.Coprime k (addOrderOf frickeRel.T₀) ∧
      (addOrderOf frickeRel.T₀ : ℝ) * (ModularForm.L two_pos D.cusp 1).re =
        (k : ℝ) * (WZ.baseChange ℚ).minimalRealPeriod := by
  classical
  set W := curveQ WZ
  set m := addOrderOf frickeRel.T₀
  set L := (ModularForm.L two_pos D.cusp 1).re
  have hm_pos : 0 < m := addOrderOf_pos_iff.mpr frickeRel.isOfFinAddOrder_T₀
  have hL_re : ModularForm.L two_pos D.cusp 1 = (L : ℂ) := HalfDiffData.L_one_eq_re Hpos
  have hL_pos : 0 < L := HalfDiffData.L_one_re_pos Hpos
  have hexp : expCurve W (L : ℂ) = ratPointC W frickeRel.T₀ := by
    rw [← hL_re]
    exact expCurve_L_cusp_one H Hpos hPQ hQP hiso frickeRel
  -- `W` is globally minimal with `Δ < 0`, so `W.minimalRealPeriod = ω`, the least positive real period.
  have hΔQ : W.Δ < 0 := by
    change (WZ.baseChange ℚ).Δ < 0
    rw [show (WZ.baseChange ℚ).Δ = (WZ.map (algebraMap ℤ ℚ)).Δ from rfl, map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have hmin : WeierstrassCurve.IsGlobalMinimal ℤ W :=
    WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) WZ hcop.symm
  obtain ⟨ω, hω_pos, hω_mem, hω_real⟩ := exists_isRealPeriod_periodLattice W
  have hΩ : W.minimalRealPeriod = ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq W hΔQ hω_pos hω_mem hω_real
  -- `m • L ∈ (W⁄ℂ).periodLattice`, hence `m * L = n * ω` for some `n : ℤ`, `n > 0`.
  have hmL_mem : ((m * L : ℝ) : ℂ) ∈ (W.baseChange ℂ).periodLattice := by
    rw [← expCurve_eq_zero_iff W]
    have h1 : ((m * L : ℝ) : ℂ) = m • (L : ℂ) := by
      rw [nsmul_eq_mul]; push_cast; rfl
    rw [h1, map_nsmul, hexp]
    change m • ratPointCHom W frickeRel.T₀ = 0
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨n, hn⟩ := hω_real _ hmL_mem (Complex.ofReal_im _)
  have hn_real : (m : ℝ) * L = (n : ℝ) * ω := by exact_mod_cast hn
  have hn_pos : 0 < n := by
    have h1 : (0 : ℝ) < (n : ℝ) * ω := by rw [← hn_real]; positivity
    have h2 : (0 : ℝ) < n := (mul_pos_iff_of_pos_right hω_pos).mp h1
    exact_mod_cast h2
  set k : ℕ := n.toNat
  have hk_cast : (k : ℤ) = n := Int.toNat_of_nonneg hn_pos.le
  have hk_pos : 0 < k := by omega
  have hk_eq : (m : ℝ) * L = (k : ℝ) * W.minimalRealPeriod := by
    rw [hΩ, hn_real, ← hk_cast]
    norm_cast
  -- `gcd(k, m) = 1`: dividing by `g = gcd(k, m)` puts `(m / g) • L` in the period lattice.
  have hcop_km : Nat.Coprime k m := by
    set g := Nat.gcd k m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hm_pos
    obtain ⟨k', hk'⟩ := Nat.gcd_dvd_left k m
    obtain ⟨m', hm'⟩ := Nat.gcd_dvd_right k m
    have hm'_pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with rfl | h
      · simp at hm'; omega
      · exact h
    have hdiv_real : (m' : ℝ) * L = (k' : ℝ) * ω := by
      have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      apply mul_left_cancel₀ hgR
      calc (g : ℝ) * ((m' : ℝ) * L) = (m : ℝ) * L := by rw [hm']; push_cast; ring
        _ = (k : ℝ) * ω := by rw [← hΩ, hk_eq]
        _ = (g : ℝ) * ((k' : ℝ) * ω) := by rw [hk']; push_cast; ring
    have hm'L_mem : ((m' * L : ℝ) : ℂ) ∈ (W.baseChange ℂ).periodLattice := by
      have hcast : ((m' * L : ℝ) : ℂ) = k' • (ω : ℂ) := by
        rw [hdiv_real, nsmul_eq_mul]; push_cast; rfl
      rw [hcast]
      exact (W.baseChange ℂ).periodLattice.toAddSubgroup.nsmul_mem hω_mem k'
    have hm'T : m' • frickeRel.T₀ = 0 := by
      apply ratPointCHom_injective W
      rw [map_nsmul, map_zero]
      change m' • ratPointC W frickeRel.T₀ = 0
      rw [← hexp, ← map_nsmul, expCurve_eq_zero_iff]
      simpa [nsmul_eq_mul] using hm'L_mem
    have hmdvd : m ∣ m' := addOrderOf_dvd_of_nsmul_eq_zero hm'T
    have hmle : m ≤ m' := Nat.le_of_dvd hm'_pos hmdvd
    rw [hm'] at hmle
    have hg1 : g ≤ 1 := by nlinarith
    exact Nat.le_antisymm hg1 hg_pos
  exact ⟨k, hk_pos, hcop_km, hk_eq⟩

/-- **Exact central `L`-value from a numerical upper bound**: under the hypotheses of
`exists_mul_L_one_eq_mul_minimalRealPeriod`, if `m · L(f, 1).re < r · Ω` and every `k > 1`
coprime to `m` satisfies `r ≤ k`, then `L(f, 1) = Ω(WZ⁄ℚ) / m`. -/
theorem L_cusp_one_eq_minimalRealPeriod_div_of_lt {N : ℕ} [NeZero N] [Fact N.Prime]
    {D : HalfDiffData N} {P : Params} {WZ : WeierstrassCurve ℤ}
    (H : GenusOneCurve D P WZ) [(curveQ WZ).IsElliptic] (Hpos : HalfDiffPositive D)
    {Pmat Qmat : Matrix (Fin 4) (Fin 4) ℤ} (hPQ : Pmat * Qmat = 1) (hQP : Qmat * Pmat = 1)
    (hiso : Pmatᵀ * D.b.G * Pmat = D.b.A)
    (frickeRel : (modularBridge H hPQ hQP hiso).FrickeRelation (-1))
    (hΔ : WZ.Δ < 0) (hcop : IsCoprime WZ.c₄ WZ.Δ)
    {m r : ℕ} (hm : addOrderOf frickeRel.T₀ = m)
    (hr : ∀ k : ℕ, 1 < k → Nat.Coprime k m → r ≤ k)
    (hlt : (m : ℝ) * (ModularForm.L two_pos D.cusp 1).re <
      (r : ℝ) * (WZ.baseChange ℚ).minimalRealPeriod) :
    ModularForm.L two_pos D.cusp 1 =
      (((WZ.baseChange ℚ).minimalRealPeriod / (m : ℝ) : ℝ) : ℂ) := by
  obtain ⟨k, hk_pos, hcop_km, hk_eq⟩ :=
    exists_mul_L_one_eq_mul_minimalRealPeriod H Hpos hPQ hQP hiso frickeRel hΔ hcop
  rw [hm] at hcop_km hk_eq
  have hm_pos : 0 < m := by rw [← hm]; exact addOrderOf_pos_iff.mpr frickeRel.isOfFinAddOrder_T₀
  have hΩ_pos : 0 < (WZ.baseChange ℚ).minimalRealPeriod :=
    (WZ.baseChange ℚ).minimalRealPeriod_pos
  have hkr : k < r := by
    have h1 : (k : ℝ) * (WZ.baseChange ℚ).minimalRealPeriod <
        (r : ℝ) * (WZ.baseChange ℚ).minimalRealPeriod := by rwa [← hk_eq]
    have h2 : (k : ℝ) < (r : ℝ) := lt_of_mul_lt_mul_right h1 hΩ_pos.le
    exact_mod_cast h2
  have hk1 : k = 1 := by
    by_contra hk_ne
    have hk_gt : 1 < k := by omega
    have := hr k hk_gt hcop_km
    omega
  rw [hk1, Nat.cast_one, one_mul] at hk_eq
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hLre : (ModularForm.L two_pos D.cusp 1).re =
      (WZ.baseChange ℚ).minimalRealPeriod / (m : ℝ) :=
    eq_div_of_mul_eq hmR (by rw [mul_comm]; exact hk_eq)
  rw [HalfDiffData.L_one_eq_re Hpos, hLre]

end GeneralCentralValue

/-! ### Section 2: Numerical bounds on `minimalRealPeriod` and `L(f, 1).re` -/

section RealPeriodBounds

/-- **General lower bound on `W.realPeriod`**: if `0 < Ψ₂Sq(x) ≤ C x³` for all `x > a` (`a, C > 0`),
then `4 / √(C a) ≤ W.realPeriod`. -/
theorem realPeriod_ge_of_cubic_bounds (W : WeierstrassCurve ℝ) [W.IsElliptic]
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hpos : ∀ x, a < x → 0 < W.Ψ₂Sq.eval x)
    (hle : ∀ x, a < x → W.Ψ₂Sq.eval x ≤ C * x ^ 3) :
    4 / Real.sqrt (C * a) ≤ W.realPeriod := by
  have hfn_eq : ∀ x ∈ Set.Ioi a,
      (Real.sqrt (C * x ^ 3))⁻¹ = (Real.sqrt C)⁻¹ * x ^ (-3 / 2 : ℝ) := by
    intro x (hx : a < x)
    have hx0 : 0 < x := ha.trans hx
    rw [Real.sqrt_mul hC.le, mul_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3, ← Real.rpow_mul hx0.le,
      ← Real.rpow_neg hx0.le]
    congr 1
    norm_num
  have hint_rpow : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (Real.sqrt C)⁻¹ * x ^ (-3 / 2 : ℝ)) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) ha).const_mul _
  have hint_sqrt : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (Real.sqrt (C * x ^ 3))⁻¹) (Set.Ioi a) :=
    hint_rpow.congr_fun (fun x hx ↦ (hfn_eq x hx).symm) measurableSet_Ioi
  have hboch : ∫ x in Set.Ioi a, (Real.sqrt (C * x ^ 3))⁻¹ = 2 / Real.sqrt (C * a) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hfn_eq,
      MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) ha]
    have ha_pow : a ^ (-3 / 2 + 1 : ℝ) = (Real.sqrt a)⁻¹ := by
      rw [show (-3 / 2 + 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ha.le,
        ← Real.sqrt_eq_rpow]
    rw [ha_pow, Real.sqrt_mul hC.le]
    have hsqC : Real.sqrt C ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    field_simp [hsqC, hsqa]
    norm_num
  have hlint_eq : ENNReal.ofReal (2 / Real.sqrt (C * a)) =
      ∫⁻ x in Set.Ioi a, ENNReal.ofReal (Real.sqrt (C * x ^ 3))⁻¹ := by
    rw [← hboch]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_sqrt
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
        inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hlint_le : ENNReal.ofReal (2 / Real.sqrt (C * a)) ≤ W.realPeriodLIntegral := by
    rw [hlint_eq, W.realPeriodLIntegral_eq_lintegral]
    refine le_trans ?_ (MeasureTheory.setLIntegral_le_lintegral (Set.Ioi a) _)
    refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ioi
      (Filter.Eventually.of_forall fun x (hx : a < x) ↦ ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    exact inv_anti₀ (Real.sqrt_pos.mpr (hpos x hx)) (Real.sqrt_le_sqrt (hle x hx))
  have htoReal : 2 / Real.sqrt (C * a) ≤ W.realPeriodLIntegral.toReal := by
    have h1 := ENNReal.toReal_mono W.realPeriodLIntegral_lt_top.ne hlint_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  rw [W.realPeriod_def]
  calc 4 / Real.sqrt (C * a) = 2 * (2 / Real.sqrt (C * a)) := by ring
    _ ≤ 2 * W.realPeriodLIntegral.toReal := by linarith

/-- `19a1` is globally minimal (`IsCoprime c₄ Δ`). -/
theorem isGlobalMinimal_E19Q : WeierstrassCurve.IsGlobalMinimal ℤ Level19.E19Q :=
  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) Level19.curve19a1
    isCoprime_c₄_Δ_curve19a1.symm

/-- `17a1` is globally minimal (`IsCoprime c₄ Δ`). -/
theorem isGlobalMinimal_E17Q : WeierstrassCurve.IsGlobalMinimal ℤ Level17.E17Q :=
  WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) Level17.curve17a1
    isCoprime_c₄_Δ_curve17a1.symm

/-- **`99 / 100 < Ω(19a1)`**: `Ψ₂Sq(x) = 4x³ + 4x² − 36x − 59` satisfies `0 < Ψ₂Sq(x) ≤ 5x³`
for `x > 13/4`, giving `Ω(19a1) ≥ 8 / √65 > 99 / 100`. -/
theorem minimalRealPeriod_E19Q_gt : (99 / 100 : ℝ) < Level19.E19Q.minimalRealPeriod := by
  rw [isGlobalMinimal_E19Q.minimalRealPeriod_eq]
  have hΨ : ∀ x : ℝ, (Level19.E19Q.baseChange ℝ).Ψ₂Sq.eval x =
      4 * x ^ 3 + 4 * x ^ 2 - 36 * x - 59 := fun x ↦ by
    simp only [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, Level19.E19Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, eq_intCast, eq_ratCast]
    norm_num
    ring
  have hge := realPeriod_ge_of_cubic_bounds (Level19.E19Q.baseChange ℝ)
    (a := 13 / 4) (C := 5) (by norm_num) (by norm_num)
    (fun x hx ↦ by
      rw [hΨ]
      have hu : 0 < x - 13 / 4 := by linarith
      have hid : 4 * x ^ 3 + 4 * x ^ 2 - 36 * x - 59 =
          4 * (x - 13 / 4) ^ 3 + 43 * (x - 13 / 4) ^ 2 + (467 / 4) * (x - 13 / 4) + 57 / 16 := by
        ring
      rw [hid]
      positivity)
    (fun x hx ↦ by
      rw [hΨ]
      have hx0 : 0 ≤ x := by linarith
      have hid : 5 * x ^ 3 - (4 * x ^ 3 + 4 * x ^ 2 - 36 * x - 59) =
          x * (x - 2) ^ 2 + 32 * x + 59 := by ring
      nlinarith [sq_nonneg (x - 2)])
  have hnum : (99 / 100 : ℝ) < 4 / Real.sqrt (5 * (13 / 4)) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : Real.sqrt (5 * (13 / 4)) < 400 / 99 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  exact lt_of_lt_of_le hnum hge

/-- **`12 / 10 < Ω(17a1)`**: `Ψ₂Sq(x) = 4x³ − 3x² − 2x − 55 = (x − 11/4)(4x² + 8x + 20)`
satisfies `0 < Ψ₂Sq(x) ≤ 4x³` for `x > 11/4`, giving `Ω(17a1) ≥ 4 / √11 > 12 / 10`. -/
theorem minimalRealPeriod_E17Q_gt : (12 / 10 : ℝ) < Level17.E17Q.minimalRealPeriod := by
  rw [isGlobalMinimal_E17Q.minimalRealPeriod_eq]
  have hΨ : ∀ x : ℝ, (Level17.E17Q.baseChange ℝ).Ψ₂Sq.eval x =
      4 * x ^ 3 - 3 * x ^ 2 - 2 * x - 55 := fun x ↦ by
    simp only [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, Level17.E17Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, eq_intCast, eq_ratCast]
    norm_num
    ring
  have hge := realPeriod_ge_of_cubic_bounds (Level17.E17Q.baseChange ℝ)
    (a := 11 / 4) (C := 4) (by norm_num) (by norm_num)
    (fun x hx ↦ by
      rw [hΨ]
      have hid : 4 * x ^ 3 - 3 * x ^ 2 - 2 * x - 55 =
          (x - 11 / 4) * (4 * (x + 1) ^ 2 + 16) := by ring
      rw [hid]
      have hu : 0 < x - 11 / 4 := by linarith
      have hq : 0 < 4 * (x + 1) ^ 2 + 16 := by positivity
      exact mul_pos hu hq)
    (fun x hx ↦ by
      rw [hΨ]
      nlinarith)
  have hnum : (12 / 10 : ℝ) < 4 / Real.sqrt (4 * (11 / 4)) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : Real.sqrt (4 * (11 / 4)) < 40 / 12 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  exact lt_of_lt_of_le hnum hge

end RealPeriodBounds

section LValueBounds

/-- `HasSum` expansion of `(eich D (i / √N)).re = ∑_{m ≥ 1} (a_m / m) e^{−2πm / √N}`. -/
theorem hasSum_eich_re_frickeFixedPoint {N : ℕ} [NeZero N] (D : HalfDiffData N) :
    HasSum (fun m : ℕ ↦ (D.cR m / (m : ℝ)) *
      Real.exp (-(2 * Real.pi / Real.sqrt (N : ℕ))) ^ m)
      (eich D (frickeFixedPoint N)).re := by
  have hsum := TauCeti.hasSum_eichlerIntegral (f := D.cusp) one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex D.cusp
      (TauCeti.one_mem_strictPeriods_Gamma0_map N))
    (ModularFormClass.holo D.cusp) (ModularFormClass.bdd_at_infty D.cusp) 1 (frickeFixedPoint N)
  have hre := ((Complex.hasSum_iff _ _).mp hsum).1
  refine hre.congr_fun fun m ↦ ?_
  have hq : Function.Periodic.qParam 1 (frickeFixedPoint N : ℂ) ^ m =
      ((Real.exp (-(2 * Real.pi / Real.sqrt (N : ℕ))) ^ m : ℝ) : ℂ) := by
    have h1 : (frickeFixedPoint N : ℂ) = Complex.I * ((1 / Real.sqrt (N : ℕ) : ℝ) : ℂ) := by
      rw [coe_frickeFixedPoint]
      push_cast
      ring
    rw [h1, HalfDiffData.qParam_pow_eq]
    congr 3
    ring
  symm
  change (((1 : ℂ) / (m : ℂ)) ^ 1 * (qExpansion 1 D.cusp).coeff m *
    Function.Periodic.qParam 1 (frickeFixedPoint N : ℂ) ^ m).re = _
  rw [pow_one, D.coeff_eq_cR m, hq]
  have hterm : (1 : ℂ) / (m : ℂ) * (D.cR m : ℂ) *
      ((Real.exp (-(2 * Real.pi / Real.sqrt (N : ℕ))) ^ m : ℝ) : ℂ) =
      (((D.cR m / (m : ℝ)) * Real.exp (-(2 * Real.pi / Real.sqrt (N : ℕ))) ^ m : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

/-- For `1 ≤ N ≤ 19`, `e^{−2π / √N} ≤ 1 / 4`. -/
theorem exp_neg_two_pi_div_sqrt_le_quarter {N : ℕ} [NeZero N] (hN19 : N ≤ 19) :
    Real.exp (-(2 * Real.pi / Real.sqrt (N : ℕ))) ≤ 1 / 4 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs_pos : 0 < Real.sqrt (N : ℕ) := Real.sqrt_pos.mpr hNpos
  have hs_le : Real.sqrt (N : ℕ) ≤ 436 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have hN' : (N : ℝ) ≤ 19 := by exact_mod_cast hN19
    linarith
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have harg : (36 / 25 : ℝ) ≤ 2 * Real.pi / Real.sqrt (N : ℕ) := by
    rw [le_div_iff₀ hs_pos]
    nlinarith
  have hexp4 : (4 : ℝ) ≤ Real.exp (36 / 25 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (36 / 25 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp_ge : (4 : ℝ) ≤ Real.exp (2 * Real.pi / Real.sqrt (N : ℕ)) :=
    hexp4.trans (Real.exp_le_exp.mpr harg)
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hexp_ge)

/-- **General upper bound `L(f, 1).re < 6 / 10`** for any `HalfDiffPositive D` of level `N ≤ 19`:
uses `Hpos.finBound` directly for `2 ≤ m ≤ 40` (with `q ≤ 1/4` giving a factor `(1/2)·(125/184)`)
and `HalfDiffData.abs_cR_mul_pow_le` for `m ≥ 41`. -/
theorem L_cusp_one_re_lt_six_tenths {N : ℕ} [NeZero N] {D : HalfDiffData N}
    (Hpos : HalfDiffPositive D) (hN19 : N ≤ 19) :
    (ModularForm.L two_pos D.cusp 1).re < 6 / 10 := by
  set q : ℝ := Real.exp (-(2 * Real.pi / Real.sqrt (N : ℕ)))
  have hq0 : 0 < q := Real.exp_pos _
  have hq4 : q ≤ 1 / 4 := exp_neg_two_pi_div_sqrt_le_quarter hN19
  have hq_exp : q ≤ Real.exp (-1) := by
    refine hq4.trans ?_
    rw [Real.exp_neg]
    have he1 : Real.exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr he1 |> (by simpa using ·)
  have hsum := hasSum_eich_re_frickeFixedPoint D
  have hs := hsum.summable
  have hL : (ModularForm.L two_pos D.cusp 1).re = 2 * (eich D (frickeFixedPoint N)).re := by
    have h := congrArg Complex.re (L_cusp_one_eq_two_mul_eich Hpos)
    simpa [frickeFixedPoint] using h
  rw [hL, ← hsum.tsum_eq, ← hs.sum_add_tsum_nat_add 41, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have h0 : D.cR 0 / (0 : ℕ) * q ^ 0 = 0 := by simp
  have h1 : D.cR (0 + 1) / ((0 + 1 : ℕ) : ℝ) * q ^ (0 + 1) = q := by
    rw [zero_add, D.cR_one, Nat.cast_one, div_one, pow_one, one_mul]
  rw [h0, h1]
  -- Finite part `2 ≤ m ≤ 40` bounded via `Hpos.finBound`.
  have hfin : ∑ i ∈ Finset.range 39, D.cR (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ) *
      q ^ (i + 1 + 1) ≤ q * (125 / 736) := by
    have hterm : ∀ i ∈ Finset.range 39,
        D.cR (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ) * q ^ (i + 1 + 1) ≤
          q * (125 / 368) * (((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) *
            (46 / 125 : ℝ) ^ (i + 1)) := fun i hi ↦ by
      have hi' : i + 1 + 1 ≤ D.K := by
        rw [Finset.mem_range] at hi
        have := Hpos.forty_le
        omega
      have hc : |D.cR (i + 1 + 1)| = ((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) := by
        rw [D.cR_eq _ hi', Nat.cast_natAbs, Int.cast_abs]
      have hm2 : (2 : ℝ) ≤ ((i + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ i + 1 + 1)
      have hdiv : |D.cR (i + 1 + 1)| / ((i + 1 + 1 : ℕ) : ℝ) ≤ |D.cR (i + 1 + 1)| / 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hm2
      have hq_pow : q ^ (i + 1 + 1) ≤ q * (125 / 184) * (46 / 125 : ℝ) ^ (i + 1) := by
        have hqi : q ^ i ≤ (46 / 125 : ℝ) ^ i :=
          pow_le_pow_left₀ hq0.le (hq4.trans (by norm_num)) i
        have h1' : q ^ (i + 1 + 1) = q * (q * q ^ i) := by ring
        rw [h1']
        have h2' : q * q ^ i ≤ (1 / 4 : ℝ) * (46 / 125 : ℝ) ^ i :=
          mul_le_mul hq4 hqi (pow_nonneg hq0.le i) (by norm_num)
        have h3' : (1 / 4 : ℝ) * (46 / 125 : ℝ) ^ i =
            (125 / 184 : ℝ) * (46 / 125 : ℝ) ^ (i + 1) := by ring
        rw [h3'] at h2'
        calc q * (q * q ^ i) ≤ q * ((125 / 184 : ℝ) * (46 / 125 : ℝ) ^ (i + 1)) :=
              mul_le_mul_of_nonneg_left h2' hq0.le
          _ = q * (125 / 184) * (46 / 125 : ℝ) ^ (i + 1) := by ring
      have hle_abs : D.cR (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ) * q ^ (i + 1 + 1) ≤
          (|D.cR (i + 1 + 1)| / ((i + 1 + 1 : ℕ) : ℝ)) * q ^ (i + 1 + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le _)
        exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      calc D.cR (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ) * q ^ (i + 1 + 1)
          ≤ (|D.cR (i + 1 + 1)| / ((i + 1 + 1 : ℕ) : ℝ)) * q ^ (i + 1 + 1) := hle_abs
        _ ≤ (|D.cR (i + 1 + 1)| / 2) * (q * (125 / 184) * (46 / 125 : ℝ) ^ (i + 1)) :=
            mul_le_mul hdiv hq_pow (pow_nonneg hq0.le _) (by positivity)
        _ = q * (125 / 368) * (((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) *
              (46 / 125 : ℝ) ^ (i + 1)) := by rw [hc]; ring
    calc ∑ i ∈ Finset.range 39, D.cR (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ) * q ^ (i + 1 + 1)
        ≤ ∑ i ∈ Finset.range 39, q * (125 / 368) *
            (((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) * (46 / 125 : ℝ) ^ (i + 1)) :=
          Finset.sum_le_sum hterm
      _ = q * (125 / 368) * ∑ i ∈ Finset.range 39,
            ((D.an.getD (i + 1 + 1) 0).natAbs : ℝ) * (46 / 125 : ℝ) ^ (i + 1) := by
          rw [← Finset.mul_sum]
      _ ≤ q * (125 / 368) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (HalfDiffData.finBoundR Hpos) (by positivity)
      _ = q * (125 / 736) := by ring
  -- Tail `m ≥ 41` bounded via `HalfDiffData.abs_cR_mul_pow_le`.
  have htail : ∑' i : ℕ, D.cR (i + 41) / ((i + 41 : ℕ) : ℝ) * q ^ (i + 41) ≤
      q * (1492992 * (1 / 2 : ℝ) ^ 40) := by
    have hgeom : Summable fun i : ℕ ↦ (q * (1492992 * (1 / 2 : ℝ) ^ 41)) * (1 / 2 : ℝ) ^ i :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have e : (fun i : ℕ ↦ q * (1492992 * (1 / 2 : ℝ) ^ (i + 41))) =
        fun i : ℕ ↦ (q * (1492992 * (1 / 2 : ℝ) ^ 41)) * (1 / 2 : ℝ) ^ i := by
      funext i; ring
    have hg : Summable fun i : ℕ ↦ q * (1492992 * (1 / 2 : ℝ) ^ (i + 41)) := by
      rw [e]; exact hgeom
    have hb : Summable fun i : ℕ ↦ D.cR (i + 41) / ((i + 41 : ℕ) : ℝ) * q ^ (i + 41) :=
      (summable_nat_add_iff (f := fun m : ℕ ↦ D.cR m / (m : ℝ) * q ^ m) 41).2 hs
    have hle : ∀ i : ℕ, D.cR (i + 41) / ((i + 41 : ℕ) : ℝ) * q ^ (i + 41) ≤
        q * (1492992 * (1 / 2 : ℝ) ^ (i + 41)) := fun i ↦ by
      have h1' := HalfDiffData.abs_cR_mul_pow_le Hpos hq0 hq_exp (i + 40)
      have hm1 : (1 : ℝ) ≤ ((i + 41 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 41)
      have h2' : D.cR (i + 41) / ((i + 41 : ℕ) : ℝ) ≤ |D.cR (i + 41)| :=
        (div_le_self (abs_nonneg _) hm1).trans' (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
      exact (mul_le_mul_of_nonneg_right h2' (pow_nonneg hq0.le _)).trans h1'
    have hsum_g : ∑' i : ℕ, q * (1492992 * (1 / 2 : ℝ) ^ (i + 41)) =
        q * (1492992 * (1 / 2 : ℝ) ^ 40) := by
      rw [e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
      ring
    rw [← hsum_g]
    exact hb.tsum_le_tsum hle hg
  have hnum : (1492992 : ℝ) * (1 / 2) ^ 40 < 1 / 1000 := by norm_num
  have htail' : ∑' i : ℕ, D.cR (i + 41) / ((i + 41 : ℕ) : ℝ) * q ^ (i + 41) < q * (1 / 1000) :=
    lt_of_le_of_lt htail (mul_lt_mul_of_pos_left hnum hq0)
  generalize ∑ i ∈ Finset.range 39, D.cR (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ) * q ^ (i + 1 + 1) = A
    at hfin ⊢
  generalize ∑' i : ℕ, D.cR (i + 41) / ((i + 41 : ℕ) : ℝ) * q ^ (i + 41) = B at htail' ⊢
  linarith

/-- **`L(f₁₉, 1).re < 6 / 10`**. -/
theorem L_cusp19_one_re_lt : (ModularForm.L two_pos Level19.data19.cusp 1).re < 6 / 10 :=
  L_cusp_one_re_lt_six_tenths Level19.positive19 (by norm_num)

/-- **`L(f₁₇, 1).re < 6 / 10`**. -/
theorem L_cusp17_one_re_lt : (ModularForm.L two_pos Level17.data17.cusp 1).re < 6 / 10 :=
  L_cusp_one_re_lt_six_tenths Level17.positive17 (by norm_num)

/-! #### Exact central `L`-values for `19a1` and `17a1` -/

/-- **`L(f₁₉, 1) = Ω(19a1) / 3`**. -/
theorem L_cusp19_one_eq_period_div_three :
    ModularForm.L two_pos Level19.data19.cusp 1 =
      ((Level19.E19Q.minimalRealPeriod / 3 : ℝ) : ℂ) := by
  have hm : addOrderOf fricke19.T₀ = 3 := addOrderOf_T19
  have hlt : (3 : ℝ) * (ModularForm.L two_pos Level19.data19.cusp 1).re <
      (2 : ℝ) * Level19.E19Q.minimalRealPeriod := by
    have hL := L_cusp19_one_re_lt
    have hΩ := minimalRealPeriod_E19Q_gt
    linarith
  have h := L_cusp_one_eq_minimalRealPeriod_div_of_lt Level19.genusOne19 Level19.positive19
    frickeMat_mul_neg neg_frickeMat_mul frickeIso19 fricke19
    (by rw [Level19.Δ_curve19a1]; norm_num) isCoprime_c₄_Δ_curve19a1 (m := 3) (r := 2) hm
    (fun k hk _ ↦ by omega) hlt
  simpa using h

/-- **Exact central `L`-value for `19a1`**: every analytic continuation `F` of `L(19a1, s)` to an
open set containing `1` satisfies `F(1) = Ω(19a1) / 3`. -/
theorem continuation_E19Q_one_eq_period_div_three ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ Level19.E19Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((Level19.E19Q.minimalRealPeriod / 3 : ℝ) : ℂ) := by
  rw [Level19.continuation_E19Q_eq_L hF h₁, L_cusp19_one_eq_period_div_three]

/-- **`L(f₁₇, 1) = Ω(17a1) / 4`**. -/
theorem L_cusp17_one_eq_period_div_four :
    ModularForm.L two_pos Level17.data17.cusp 1 =
      ((Level17.E17Q.minimalRealPeriod / 4 : ℝ) : ℂ) := by
  have hm : addOrderOf fricke17.T₀ = 4 := addOrderOf_T17
  have hlt : (4 : ℝ) * (ModularForm.L two_pos Level17.data17.cusp 1).re <
      (3 : ℝ) * Level17.E17Q.minimalRealPeriod := by
    have hL := L_cusp17_one_re_lt
    have hΩ := minimalRealPeriod_E17Q_gt
    linarith
  have h := L_cusp_one_eq_minimalRealPeriod_div_of_lt Level17.genusOne17 Level17.positive17
    frickeMat_mul_neg neg_frickeMat_mul frickeIso17 fricke17
    (by rw [Level17.Δ_curve17a1]; norm_num) isCoprime_c₄_Δ_curve17a1 (m := 4) (r := 3) hm
    (fun k hk hcop ↦ by
      by_contra hlt3
      have hk2 : k = 2 := by omega
      subst hk2
      norm_num at hcop) hlt
  simpa using h

/-- **Exact central `L`-value for `17a1`**: every analytic continuation `F` of `L(17a1, s)` to an
open set containing `1` satisfies `F(1) = Ω(17a1) / 4`. -/
theorem continuation_E17Q_one_eq_period_div_four ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ Level17.E17Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((Level17.E17Q.minimalRealPeriod / 4 : ℝ) : ℂ) := by
  rw [Level17.continuation_E17Q_eq_L hF h₁, L_cusp17_one_eq_period_div_four]

end LValueBounds

/-! ### Section 3: General BSD quotient and `BirchSwinnertonDyer ↔` -/

section BSDQuotient

/-- **General rank-0 BSD quotient**: if `rank E(ℚ) = 0`, `#E(ℚ)_tors = m > 0`, and
`∏_v c_v = m`, then `E.bsdQuotient = Ω(E) · #Ш(E/ℚ) / m`. -/
theorem bsdQuotient_of_rank_zero (E : WeierstrassCurve ℚ) [E.IsElliptic] [Finite E.sha]
    {m : ℕ} (hm : 0 < m)
    (hrank : Module.finrank ℤ E.toAffine.Point = 0)
    (htors : Nat.card (AddCommGroup.torsion E.toAffine.Point) = m)
    (htam : E.tamagawaProduct (R := ℤ) = m) :
    E.bsdQuotient = E.minimalRealPeriod * Nat.card E.sha / (m : ℝ) := by
  have hreg : E.toAffine.regulator = 1 := by
    refine Affine.regulator_eq_one_of_finrank_eq_zero (W := E.toAffine) ?_
    have hle := Submodule.finrank_quotient_le (Submodule.torsion ℤ E.toAffine.Point)
    rw [hrank] at hle
    exact Nat.le_zero.1 hle
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [bsdQuotient_def, hreg, htam, htors]
  field_simp [hmR]

/-- **General rank-0 exact BSD equivalence**: when `rank E(ℚ) = 0`, `#E(ℚ)_tors = ∏ c_v = m > 0`,
`L(E, s)` continues to `ℂ`, and every continuation satisfies `F(1) = Ω(E) / m`, TauCeti's
`E.BirchSwinnertonDyer` is equivalent to `Finite E.sha → Nat.card E.sha = 1`. -/
theorem birchSwinnertonDyer_iff_of_rank_zero (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {m : ℕ} (hm : 0 < m)
    (hrank : Module.finrank ℤ E.toAffine.Point = 0)
    (htors : Nat.card (AddCommGroup.torsion E.toAffine.Point) = m)
    (htam : E.tamagawaProduct (R := ℤ) = m)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ)
    (hval : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
        F 1 = ((E.minimalRealPeriod / (m : ℝ) : ℝ) : ℂ)) :
    E.BirchSwinnertonDyer ↔ (Finite E.sha → Nat.card E.sha = 1) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hΩ_pos : 0 < E.minimalRealPeriod := E.minimalRealPeriod_pos
  constructor
  · intro h hfin
    obtain ⟨F, hF⟩ := hcont
    have h1 := h.apply_one_eq_bsdQuotient hF (Set.mem_univ 1) hrank
    rw [hval hF (Set.mem_univ 1), bsdQuotient_of_rank_zero E hm hrank htors htam] at h1
    have h2 : E.minimalRealPeriod / (m : ℝ) =
        E.minimalRealPeriod * Nat.card E.sha / (m : ℝ) := by exact_mod_cast h1
    have h3 : E.minimalRealPeriod * 1 = E.minimalRealPeriod * (Nat.card E.sha : ℝ) := by
      have hmul := congrArg (· * (m : ℝ)) h2
      simpa [div_mul_cancel₀ _ hmR] using hmul
    exact_mod_cast (mul_left_cancel₀ hΩ_pos.ne' h3).symm
  · intro h
    refine ⟨?_, ?_⟩
    · intro F U hF h₁
      rw [hrank, Nat.cast_zero, (hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero, hval hF h₁]
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero hΩ_pos.ne' hmR)
    · intro hfin F U hF h₁
      have h0 : analyticOrderAt F 1 = 0 := by
        rw [(hF.analyticOnNhd 1 h₁).analyticOrderAt_eq_zero, hval hF h₁]
        exact Complex.ofReal_ne_zero.mpr (div_ne_zero hΩ_pos.ne' hmR)
      have h0' : analyticOrderNatAt F 1 = 0 := by
        rw [analyticOrderNatAt, h0]; rfl
      rw [h0', iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        hval hF h₁, bsdQuotient_of_rank_zero E hm hrank htors htam, h hfin, Nat.cast_one, mul_one]

set_option linter.concreteInstances false in
/-- **The BSD quotient of `19a1` is `Ω(19a1) · #Ш / 3`**. -/
theorem bsdQuotient_E19Q [Finite Level19.E19Q.sha] :
    Level19.E19Q.bsdQuotient =
      Level19.E19Q.minimalRealPeriod * Nat.card Level19.E19Q.sha / 3 :=
  bsdQuotient_of_rank_zero Level19.E19Q (m := 3) (by norm_num) finrank_point_E19Q
    card_torsion_E19Q tamagawaProduct_E19Q

/-- **Exact BSD equivalence for `19a1`**: `E19Q.BirchSwinnertonDyer ↔ (Finite Ш → #Ш = 1)`. -/
theorem birchSwinnertonDyer_E19Q_iff :
    Level19.E19Q.BirchSwinnertonDyer ↔
      (Finite Level19.E19Q.sha → Nat.card Level19.E19Q.sha = 1) :=
  birchSwinnertonDyer_iff_of_rank_zero Level19.E19Q (m := 3) (by norm_num) finrank_point_E19Q
    card_torsion_E19Q tamagawaProduct_E19Q Level19.exists_isContinuationOn_univ_E19Q
    continuation_E19Q_one_eq_period_div_three

set_option linter.concreteInstances false in
/-- **The BSD quotient of `17a1` is `Ω(17a1) · #Ш / 4`**. -/
theorem bsdQuotient_E17Q [Finite Level17.E17Q.sha] :
    Level17.E17Q.bsdQuotient =
      Level17.E17Q.minimalRealPeriod * Nat.card Level17.E17Q.sha / 4 :=
  bsdQuotient_of_rank_zero Level17.E17Q (m := 4) (by norm_num) finrank_point_E17Q
    card_torsion_E17Q tamagawaProduct_E17Q

/-- **Exact BSD equivalence for `17a1`**: `E17Q.BirchSwinnertonDyer ↔ (Finite Ш → #Ш = 1)`. -/
theorem birchSwinnertonDyer_E17Q_iff :
    Level17.E17Q.BirchSwinnertonDyer ↔
      (Finite Level17.E17Q.sha → Nat.card Level17.E17Q.sha = 1) :=
  birchSwinnertonDyer_iff_of_rank_zero Level17.E17Q (m := 4) (by norm_num) finrank_point_E17Q
    card_torsion_E17Q tamagawaProduct_E17Q Level17.exists_isContinuationOn_univ_E17Q
    continuation_E17Q_one_eq_period_div_four

end BSDQuotient

end TauTrack.GenusOneBSD
