/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
public import TauTrack.HeegnerBridge.Bridge
public import TauTrack.HeegnerBridge.Congruence.AwayInt
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Laurent
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.NumberTheory.Supernatural
import all TauCeti.RingTheory.HahnSeries.Map
import all TauCeti.RingTheory.LaurentSeries.Ramified
import all TauCeti.Topology.PathComponent
import all TauTrack.Heegner.CMPoints
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.HeegnerBridge.Bridge
import all TauTrack.HeegnerBridge.CMValues
import all TauTrack.HeegnerBridge.Congruence.AwayInt
import all TauTrack.HeegnerBridge.Roots
import all TauTrack.HeegnerBridge.Trace
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Tactic.Basify.Attr
import Mathlib.Tactic.Determinant.Bird.Cert
import Mathlib.Tactic.Determinant.Bird.Meta
import Mathlib.Tactic.Echelon.Cert
import Mathlib.Tactic.Echelon.Core
import Mathlib.Tactic.Echelon.Reflection
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Bounded denominators for rational functions on `X₀(N)`

Every function `F ∈ IsGamma0Fn N ℚ` at a prime level `N` automatically has `q`-expansions at both
cusps with coefficients in `AwayInt M = ℤ[1/M]` for some nonzero integer `M`.

The proof uses `IsGamma0Fn.ratExpr`: clearing denominators in the polynomials `D, G₀, …, G_N ∈ ℚ[X]`
of `F · D(j) = ∑ₐ Gₐ(j) · j(N·)ᵃ` yields integer polynomials `D₀, G₀` with `D₀ ≠ 0` (since `j(N·)`
separates the fibre above `2Ni`). Because `j` has `q`-expansion `q⁻¹ + ⋯` and `j(N·)` has
`q`-expansion `q⁻ᴺ + ⋯`, both `D₀(j)` and `D₀(j(N·))` have leading coefficient `D₀.leadingCoeff` in
`LaurentSeries ℤ`, hence are units in `LaurentSeries (AwayInt D₀.leadingCoeff)`. Dividing the
`q`-expansion identities at `∞` and `w_N(∞)` inside `LaurentSeries (AwayInt D₀.leadingCoeff)` shows
`IsGamma0Fn N (AwayInt D₀.leadingCoeff) F`.

## Main results

* `exists_tau_injective_orbitVal_jN`: at prime level `N`, `j(N·)` separates the fibre above `2Ni`.
* `RatExpr.D_ne_zero`: the denominator polynomial `E.D` is nonzero.
* `exists_awayInt_of_isGamma0Fn_rat`: every `F ∈ IsGamma0Fn N ℚ` lies in `IsGamma0Fn N (AwayInt M)`
  for some nonzero `M : ℤ`.
* `ModularBridge.denomInt`, `ModularBridge.denomInt_ne_zero`, `ModularBridge.isGamma0Fn_away_x`,
  `ModularBridge.isGamma0Fn_away_y`: a single nonzero integer denominator bound for both
  coordinates of any `ModularBridge N W`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup
open TauCeti TauCeti.ModularForm FixedDetMatrices
open scoped MatrixGroups Manifold LaurentSeries

noncomputable section

namespace TauTrack.HeegnerBridge.Congruence

/-! ## Non-vanishing of the fibre discriminant `D` -/

/-- At a prime level `N`, `j(N·)` takes `N + 1` distinct values on the fibre above `τ = 2Ni`. -/
theorem exists_tau_injective_orbitVal_jN {N : ℕ} [NeZero N] (hN : N.Prime) :
    ∃ τ : ℍ, Function.Injective (orbitVal N (jN N) τ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN.two_le
  let τ : ℍ := ⟨⟨0, 2 * (N : ℝ)⟩, by dsimp; linarith⟩
  have hshift_coe : ∀ b : Fin N,
      ((toGLReal (natCast_int_ne_zero N) (shiftMat N b) • τ : ℍ) : ℂ) =
        ((τ : ℂ) + (b : ℂ)) / (N : ℂ) := fun b ↦ by
    have hdet : 0 < ((toGLReal (natCast_int_ne_zero N) (shiftMat N b)).det : ℝ) := by
      rw [det_toGLReal]; exact_mod_cast hN.pos
    have hmat : ∀ r c : Fin 2,
        ((toGLReal (natCast_int_ne_zero N) (shiftMat N b) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) r c = ((shiftMat N b).val r c : ℝ) := fun _ _ ↦ rfl
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hmat]
    change ((((1 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + ((((b : ℤ) : ℝ) : ℂ))) /
      ((((0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + ((((N : ℤ) : ℝ) : ℂ))) = _
    simp
  have him_eval : ∀ r : Fin (N + 1),
      (toGLReal (natCast_int_ne_zero N) (orbitMat N r) • τ).im =
        if r = 0 then 2 * (N : ℝ) ^ 2 else 2 := fun r ↦ by
    refine Fin.cases ?_ (fun b ↦ ?_) r
    · simp only [↓reduceIte, orbitMat, Fin.cons_zero, toGLReal_infMat_smul, scaleGL_smul_eq,
        UpperHalfPlane.im, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
      change ((N : ℂ) * (⟨0, 2 * (N : ℝ)⟩ : ℂ)).im = 2 * (N : ℝ) ^ 2
      simp [Complex.mul_im]
      ring
    · simp only [Fin.succ_ne_zero, ↓reduceIte, orbitMat, Fin.cons_succ]
      rw [UpperHalfPlane.im, hshift_coe b, ← Complex.ofReal_natCast N, Complex.div_ofReal_im,
        Complex.add_im, Complex.natCast_im, add_zero]
      change (2 * (N : ℝ)) / (N : ℝ) = 2
      field_simp [hNpos.ne']
  have hre_succ : ∀ b : Fin N,
      (toGLReal (natCast_int_ne_zero N) (orbitMat N b.succ) • τ).re = (b : ℝ) / (N : ℝ) := fun b ↦ by
    simp only [orbitMat, Fin.cons_succ]
    rw [UpperHalfPlane.re, hshift_coe b, ← Complex.ofReal_natCast N, Complex.div_ofReal_re,
      Complex.add_re, Complex.natCast_re]
    change (0 + (b : ℝ)) / (N : ℝ) = (b : ℝ) / (N : ℝ)
    rw [zero_add]
  refine ⟨τ, fun i k hik ↦ ?_⟩
  rw [orbitVal_jN_eq, orbitVal_jN_eq] at hik
  set z₁ := toGLReal (natCast_int_ne_zero N) (orbitMat N i) • τ
  set z₂ := toGLReal (natCast_int_ne_zero N) (orbitMat N k) • τ
  have hz₁_ge : 2 ≤ z₁.im := by
    rw [him_eval i]; split_ifs <;> nlinarith
  have hz₂_ge : 2 ≤ z₂.im := by
    rw [him_eval k]; split_ifs <;> nlinarith
  obtain ⟨γ, hγ⟩ := TauCeti.ModularGroup.j_eq_j_iff.mp hik
  have hSL : γ • z₁ = SpecialLinearGroup.mapGL ℝ γ • z₁ := MulAction.compHom_smul_def _ _ _
  have hmapGL : ∀ r c : Fin 2,
      ((SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) r c =
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) r c : ℝ) := fun r c ↦ by
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    simp
  have hc0 : γ 1 0 = 0 := by
    by_contra hc
    have hcR : (1 : ℝ) ≤ |(γ 1 0 : ℝ)| := by
      have : (1 : ℤ) ≤ |γ 1 0| := Int.one_le_abs hc
      exact_mod_cast this
    have hdenom_im : (UpperHalfPlane.denom (SpecialLinearGroup.mapGL ℝ γ) z₁).im =
        (γ 1 0 : ℝ) * z₁.im := by
      simp [UpperHalfPlane.denom, hmapGL]
    have hnormSq_ge : z₁.im ^ 2 ≤
        Complex.normSq (UpperHalfPlane.denom (SpecialLinearGroup.mapGL ℝ γ) z₁) := by
      have h1 := Complex.im_sq_le_normSq (UpperHalfPlane.denom (SpecialLinearGroup.mapGL ℝ γ) z₁)
      rw [hdenom_im] at h1
      have hsq : (1 : ℝ) ≤ (γ 1 0 : ℝ) ^ 2 := by nlinarith [sq_abs (γ 1 0 : ℝ)]
      nlinarith [sq_nonneg z₁.im]
    have him_eq : z₂.im =
        z₁.im / Complex.normSq (UpperHalfPlane.denom (SpecialLinearGroup.mapGL ℝ γ) z₁) := by
      rw [← hγ, hSL]
      have h := UpperHalfPlane.im_smul_eq_div_normSq (SpecialLinearGroup.mapGL ℝ γ) z₁
      simpa using h
    have hpos_ns : 0 < Complex.normSq (UpperHalfPlane.denom (SpecialLinearGroup.mapGL ℝ γ) z₁) := by
      nlinarith
    have hle : z₂.im ≤ 1 / z₁.im := by
      rw [him_eq, div_le_div_iff₀ hpos_ns (by linarith)]
      nlinarith
    have hlt : 1 / z₁.im < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  have hdet1 : γ 0 0 * γ 1 1 = 1 := by
    have := γ.prop
    rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at this
    exact this
  have hdiag : γ 0 0 = γ 1 1 ∧ (γ 1 1 = 1 ∨ γ 1 1 = -1) := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.trans h2.symm, Or.inl h2⟩
    · exact ⟨h1.trans h2.symm, Or.inr h2⟩
  have hγ_coe : (z₂ : ℂ) = (z₁ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ) := by
    rw [← hγ, hSL]
    have hdet : 0 < ((SpecialLinearGroup.mapGL ℝ γ).det : ℝ) := by simp
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hmapGL, hc0, Int.cast_zero,
      Complex.ofReal_zero, zero_mul, zero_add]
    rcases hdiag.2 with hd | hd
    · have ha : γ 0 0 = 1 := hdiag.1.trans hd
      simp [ha, hd]
    · have ha : γ 0 0 = -1 := hdiag.1.trans hd
      simp only [ha, hd, Int.cast_neg, Int.cast_one, Complex.ofReal_neg, Complex.ofReal_one,
        neg_mul, one_mul, mul_neg, mul_one, Complex.ofReal_intCast]
      ring
  have him_eq : z₂.im = z₁.im := by
    rw [UpperHalfPlane.im, UpperHalfPlane.im, hγ_coe, Complex.add_im, Complex.intCast_im, add_zero]
  have hre_eq : z₂.re = z₁.re + (γ 0 1 * γ 1 1 : ℤ) := by
    rw [UpperHalfPlane.re, UpperHalfPlane.re, hγ_coe, Complex.add_re, Complex.intCast_re]
  induction i using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => rfl
    | succ b =>
      rw [him_eval 0, him_eval b.succ] at him_eq
      simp only [↓reduceIte, Fin.succ_ne_zero] at him_eq
      nlinarith
  | succ a =>
    induction k using Fin.cases with
    | zero =>
      rw [him_eval a.succ, him_eval 0] at him_eq
      simp only [↓reduceIte, Fin.succ_ne_zero] at him_eq
      nlinarith
    | succ b =>
      rw [hre_succ a, hre_succ b] at hre_eq
      set m : ℤ := γ 0 1 * γ 1 1
      have hmul : (b : ℝ) = (a : ℝ) + (m : ℝ) * (N : ℝ) := by
        have h1 := congrArg (· * (N : ℝ)) hre_eq
        rw [div_mul_cancel₀ _ hNpos.ne', add_mul, div_mul_cancel₀ _ hNpos.ne'] at h1
        exact h1
      have hmulZ : (b : ℤ) = (a : ℤ) + m * (N : ℤ) := by exact_mod_cast hmul
      have ha_lt : (a : ℤ) < (N : ℤ) := by exact_mod_cast a.2
      have hb_lt : (b : ℤ) < (N : ℤ) := by exact_mod_cast b.2
      have ha_nn : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg _
      have hb_nn : (0 : ℤ) ≤ (b : ℤ) := Int.natCast_nonneg _
      have hm0 : m = 0 := by nlinarith
      rw [hm0, zero_mul, add_zero] at hmulZ
      exact congrArg Fin.succ (Fin.ext (by exact_mod_cast hmulZ.symm))

/-- The denominator polynomial `E.D` of any `RatExpr` at prime level `N` is nonzero. -/
theorem ratExpr_D_ne_zero {N : ℕ} [NeZero N] (hN : N.Prime) {F : ℍ → ℂ} (E : RatExpr N F) :
    E.D ≠ 0 := by
  obtain ⟨τ, hτ⟩ := exists_tau_injective_orbitVal_jN hN
  intro h0
  have hne := E.D_ne_zero_of_injective hτ
  rw [h0, map_zero] at hne
  exact hne rfl

/-! ## Leading coefficient of `P(L)` via direct coefficient bounds -/

/-- If `L.coeff n₀ ≠ 0` and `L.coeff n = 0` for all `n < n₀`, then `L.leadingCoeff = L.coeff n₀`. -/
theorem leadingCoeff_eq_of_coeff_zero_lt {R : Type*} [CommRing R] {L : LaurentSeries R}
    {n₀ : ℤ} (hne : L.coeff n₀ ≠ 0) (hlt : ∀ n : ℤ, n < n₀ → L.coeff n = 0) :
    L.leadingCoeff = L.coeff n₀ := by
  have hL : L ≠ 0 := fun h0 ↦ hne (by rw [h0, HahnSeries.coeff_zero])
  have hle : L.order ≤ n₀ := HahnSeries.order_le_of_coeff_ne_zero hne
  have hge : n₀ ≤ L.order := by
    by_contra hlt'
    push Not at hlt'
    have hne' : L.coeff L.order ≠ 0 := by
      rw [← HahnSeries.leadingCoeff_eq]
      exact HahnSeries.leadingCoeff_ne_zero.mpr hL
    exact hne' (hlt L.order hlt')
  rw [HahnSeries.leadingCoeff_eq, le_antisymm hle hge]

/-- If `L` has lowest term `1 * X^(-m)` (`m > 0`), then `L^k` has lowest term `1 * X^(-m*k)`. -/
theorem coeff_pow_of_lowest_one {R : Type*} [CommRing R] [Nontrivial R] {L : LaurentSeries R}
    {m : ℕ} (hlt : ∀ n : ℤ, n < -(m : ℤ) → L.coeff n = 0) (h1 : L.coeff (-(m : ℤ)) = 1) (k : ℕ) :
    (∀ n : ℤ, n < -((m * k : ℕ) : ℤ) → (L ^ k).coeff n = 0) ∧
      (L ^ k).coeff (-((m * k : ℕ) : ℤ)) = 1 := by
  induction k with
  | zero =>
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · simp only [pow_zero, mul_zero, Nat.cast_zero, neg_zero] at hn ⊢
      rw [HahnSeries.coeff_one]
      split_ifs with h0
      · exact absurd h0 hn.ne
      · rfl
    · simp
  | succ k ih =>
    have hmk : -((m * (k + 1) : ℕ) : ℤ) = -((m * k : ℕ) : ℤ) + -(m : ℤ) := by push_cast; ring
    have hmul_coeff : ∀ n : ℤ, n ≤ -((m * (k + 1) : ℕ) : ℤ) →
        (L ^ (k + 1)).coeff n =
          if n = -((m * (k + 1) : ℕ) : ℤ) then 1 else 0 := fun n hn ↦ by
      rw [pow_succ, HahnSeries.coeff_mul]
      split_ifs with heq
      · rw [heq, Finset.sum_eq_single (-((m * k : ℕ) : ℤ), -(m : ℤ))]
        · rw [ih.2, h1, mul_one]
        · intro p hp hne
          have hp_add : p.1 + p.2 = -((m * k : ℕ) : ℤ) + -(m : ℤ) := by
            rw [← hmk]
            exact (Finset.mem_antidiagonal.mp hp).2.2
          by_cases h1lt : p.1 < -((m * k : ℕ) : ℤ)
          · rw [ih.1 p.1 h1lt, zero_mul]
          · by_cases h2lt : p.2 < -(m : ℤ)
            · rw [hlt p.2 h2lt, mul_zero]
            · exfalso
              apply hne
              ext <;> omega
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_antidiagonal]
          refine ⟨?_, ?_, hmk.symm⟩
          · rw [HahnSeries.mem_support, ih.2]; exact one_ne_zero
          · rw [HahnSeries.mem_support, h1]; exact one_ne_zero
      · refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp_add : p.1 + p.2 = n := (Finset.mem_antidiagonal.mp hp).2.2
        by_cases h1lt : p.1 < -((m * k : ℕ) : ℤ)
        · rw [ih.1 p.1 h1lt, zero_mul]
        · have h2lt : p.2 < -(m : ℤ) := by omega
          rw [hlt p.2 h2lt, mul_zero]
    exact ⟨fun n hn ↦ by rw [hmul_coeff n hn.le, ite_eq_right_iff]; exact fun h ↦ absurd h hn.ne,
      by rw [hmul_coeff _ le_rfl, ite_eq_left_iff]; exact fun h ↦ absurd rfl h⟩

/-- For `L` with lowest term `1 * X^(-m)` (`m > 0`) and any nonzero `P ∈ R[X]`,
`P.eval₂ HahnSeries.C L` has lowest term `P.leadingCoeff * X^(-m * P.natDegree)`. -/
theorem eval₂_lowest_term {R : Type*} [CommRing R] [Nontrivial R] {L : LaurentSeries R} {m : ℕ}
    (hm : 0 < m) (hlt : ∀ n : ℤ, n < -(m : ℤ) → L.coeff n = 0) (h1 : L.coeff (-(m : ℤ)) = 1)
    (P : R[X]) :
    (∀ n : ℤ, n < -((m * P.natDegree : ℕ) : ℤ) → (P.eval₂ HahnSeries.C L).coeff n = 0) ∧
      (P.eval₂ HahnSeries.C L).coeff (-((m * P.natDegree : ℕ) : ℤ)) = P.leadingCoeff := by
  set d := P.natDegree
  have hcoeff_sum : ∀ n : ℤ, (P.eval₂ HahnSeries.C L).coeff n =
      ∑ i ∈ Finset.range (d + 1), P.coeff i * (L ^ i).coeff n := fun n ↦ by
    rw [Polynomial.eval₂_eq_sum_range]
    have hlin : (∑ i ∈ Finset.range (d + 1), HahnSeries.C (P.coeff i) * L ^ i).coeff n =
        ∑ i ∈ Finset.range (d + 1), (HahnSeries.C (P.coeff i) * L ^ i).coeff n := by
      induction (Finset.range (d + 1)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [hcoeff_sum n]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlt_i : n < -((m * i : ℕ) : ℤ) := by
      have : (m * i : ℕ) ≤ m * d := Nat.mul_le_mul_left m hi_le
      have : ((m * i : ℕ) : ℤ) ≤ ((m * d : ℕ) : ℤ) := Int.ofNat_le.mpr this
      omega
    rw [(coeff_pow_of_lowest_one hlt h1 i).1 n hlt_i, mul_zero]
  · rw [hcoeff_sum (-((m * d : ℕ) : ℤ)), Finset.sum_range_succ,
      (coeff_pow_of_lowest_one hlt h1 d).2, mul_one, Polynomial.leadingCoeff]
    have hzero : ∑ i ∈ Finset.range d, P.coeff i * (L ^ i).coeff (-((m * d : ℕ) : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      have hlt_i : -((m * d : ℕ) : ℤ) < -((m * i : ℕ) : ℤ) := by
        have : m * i < m * d := Nat.mul_lt_mul_of_pos_left hi_lt hm
        have : ((m * i : ℕ) : ℤ) < ((m * d : ℕ) : ℤ) := Int.ofNat_lt.mpr this
        omega
      rw [(coeff_pow_of_lowest_one hlt h1 i).1 _ hlt_i, mul_zero]
    rw [hzero, zero_add]

/-! ## Clearing rational denominators in `RatExpr` -/

/-- Clear denominators across finitely many rational polynomials into integer polynomials. -/
private theorem exists_int_poly_clear_denom {ι : Type*} [Fintype ι] (f : ι → ℚ[X]) :
    ∃ (K : ℕ) (_ : K ≠ 0) (g : ι → ℤ[X]),
      ∀ i, (g i).map (Int.castRingHom ℚ) = Polynomial.C (K : ℚ) * f i := by
  classical
  let S : Finset (ι × ℕ) := Finset.univ.biUnion fun i ↦ (f i).support.image fun k ↦ (i, k)
  let K : ℕ := ∏ p ∈ S, ((f p.1).coeff p.2).den
  have hK : K ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ ↦ ((f p.1).coeff p.2).den_nz
  have hdvd : ∀ (i : ι) (k : ℕ), ((f i).coeff k).den ∣ K := fun i k ↦ by
    by_cases hk : k ∈ (f i).support
    · have hmem : (i, k) ∈ S :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩
      exact Finset.dvd_prod_of_mem (fun p : ι × ℕ ↦ ((f p.1).coeff p.2).den) hmem
    · have h0 : (f i).coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      rw [h0, Rat.zero_den]
      exact one_dvd K
  have hint : ∀ (i : ι) (k : ℕ), ∃ z : ℤ, ((K : ℚ) * (f i).coeff k) = (z : ℚ) := fun i k ↦ by
    obtain ⟨q, hq⟩ := hdvd i k
    set r : ℚ := (f i).coeff k
    refine ⟨r.num * (q : ℤ), ?_⟩
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hr : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    calc (K : ℚ) * r
        = ((r.den : ℚ) * (q : ℚ)) * ((r.num : ℚ) / (r.den : ℚ)) := by
            rw [hq, Nat.cast_mul, ← hr]
      _ = (q : ℚ) * ((r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ))) := by ring
      _ = (q : ℚ) * (r.num : ℚ) := by rw [mul_div_cancel₀ _ hden]
      _ = ((r.num * (q : ℤ) : ℤ) : ℚ) := by push_cast; ring
  choose z_fn hz_fn using hint
  refine ⟨K, hK, fun i ↦ ∑ k ∈ (f i).support, Polynomial.monomial k (z_fn i k), fun i ↦ ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hsum_coeff : (∑ m ∈ (f i).support, Polynomial.monomial m (z_fn i m)).coeff k =
      ∑ m ∈ (f i).support, (Polynomial.monomial m (z_fn i m)).coeff k := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    rfl
  rw [hsum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Int.coe_castRingHom]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · exact (hz_fn i k).symm
  · have h0 : (f i).coeff k = 0 := Polynomial.notMem_support_iff.mp hk
    rw [h0, mul_zero, Int.cast_zero]

/-! ## `IsGamma0Fn` over `AwayInt M` from `IsGamma0Fn` over `ℚ` -/

/-- Mapping the coefficient ring of an `IsGamma0Fn` along any compatible ring homomorphism. -/
theorem isGamma0Fn_of_ringHom {N : ℕ} [NeZero N] {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R ℂ] [Algebra S ℂ] (φ : R →+* S)
    (hφ : (algebraMap S ℂ).comp φ = algebraMap R ℂ) {F : ℍ → ℂ} (hF : IsGamma0Fn N R F) :
    IsGamma0Fn N S F := by
  have hmono : coeffSeries R ≤ coeffSeries S := fun x hx ↦ by
    rw [mem_coeffSeries] at hx ⊢
    intro n
    obtain ⟨r, hr⟩ := hx n
    refine ⟨φ r, ?_⟩
    rw [← hr]
    exact RingHom.congr_fun hφ r
  exact ⟨hF.mdiff, hF.inv, hF.mer, hmono hF.coeff, hF.mer_fricke, hmono hF.coeff_fricke⟩

/-- The `ℤ`-Laurent series of `j`. -/
private def jIntSeries : LaurentSeries ℤ :=
  (laurentQExpansion_j_mem).choose

private theorem map_jIntSeries :
    HahnSeries.mapRingHom (Int.castRingHom ℂ) jIntSeries =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 j :=
  (laurentQExpansion_j_mem).choose_spec

private theorem jIntSeries_coeff_lt (n : ℤ) (hn : n < -1) : jIntSeries.coeff n = 0 := by
  apply Int.cast_injective (α := ℂ)
  have h1 : (jIntSeries.coeff n : ℂ) = (TauCeti.UpperHalfPlane.laurentQExpansion 1 j).coeff n := by
    rw [← map_jIntSeries]; rfl
  rw [h1, Int.cast_zero]
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop
    (by rw [orderTop_laurentQExpansion_j]; exact WithTop.coe_lt_coe.mpr hn)

private theorem jIntSeries_coeff_neg_one : jIntSeries.coeff (-1) = 1 := by
  apply Int.cast_injective (α := ℂ)
  have h1 : (jIntSeries.coeff (-1) : ℂ) =
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 j).coeff (-1) := by
    rw [← map_jIntSeries]; rfl
  rw [h1, Int.cast_one, laurentQExpansion_j_coeff_neg_one]

private theorem expand_jIntSeries_coeff_lt (N : ℕ) [NeZero N] (n : ℤ) (hn : n < -(N : ℤ)) :
    (LaurentSeries.expand ℤ ⟨N, NeZero.pos N⟩ jIntSeries).coeff n = 0 := by
  set d : ℕ+ := ⟨N, NeZero.pos N⟩
  by_cases hd : (d : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hd
    rw [LaurentSeries.coeff_expand_mul]
    have hk : k < -1 := by
      have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
      have : (d : ℤ) * k < (d : ℤ) * (-1) := by simpa [d] using hn
      nlinarith
    exact jIntSeries_coeff_lt k hk
  · exact LaurentSeries.coeff_expand_of_not_dvd d jIntSeries hd

private theorem expand_jIntSeries_coeff_neg (N : ℕ) [NeZero N] :
    (LaurentSeries.expand ℤ ⟨N, NeZero.pos N⟩ jIntSeries).coeff (-(N : ℤ)) = 1 := by
  set d : ℕ+ := ⟨N, NeZero.pos N⟩
  have h1 := LaurentSeries.coeff_expand_mul d jIntSeries (-1)
  have hmul : (d : ℤ) * (-1) = -(N : ℤ) := by simp [d]
  rw [hmul] at h1
  rw [h1, jIntSeries_coeff_neg_one]

/-- `laurentQExpansion` distributes over finite sums of meromorphic functions. -/
private theorem laurentQExpansion_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, MeromorphicAt (cuspFunction 1 (f i)) 0) :
    MeromorphicAt (cuspFunction 1 (∑ i ∈ s, f i)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (∑ i ∈ s, f i) =
        ∑ i ∈ s, TauCeti.UpperHalfPlane.laurentQExpansion 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 0,
      TauCeti.UpperHalfPlane.laurentQExpansion_zero 1⟩
  | insert a s ha ih =>
    have ha_mer := hf a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add ha_mer hs.1,
      (TauCeti.UpperHalfPlane.laurentQExpansion_add ha_mer hs.1).trans (by rw [hs.2])⟩

/-- Helper: if `L_F * map(Den) = map(Num)` in `LaurentSeries ℂ` where `Den` is a unit in
`LaurentSeries R` and `R → ℂ` is injective, then `L_F ∈ coeffSeries R`. -/
private theorem mem_coeffSeries_of_mul_map_eq_map {R : Type*} [CommRing R] [Algebra R ℂ]
    (hR : Function.Injective (algebraMap R ℂ)) {L_F : LaurentSeries ℂ} {Den Num : LaurentSeries R}
    (hDen_unit : IsUnit Den) (hDen_ne : Den ≠ 0)
    (heq : L_F * HahnSeries.mapRingHom (algebraMap R ℂ) Den =
      HahnSeries.mapRingHom (algebraMap R ℂ) Num) :
    L_F ∈ coeffSeries R := by
  obtain ⟨u, rfl⟩ := hDen_unit
  refine ⟨Num * (u⁻¹ : (LaurentSeries R)ˣ).val, ?_⟩
  have hDenC_ne : HahnSeries.mapRingHom (algebraMap R ℂ) (u : LaurentSeries R) ≠ 0 := by
    intro h0
    apply hDen_ne
    ext n
    have := congrArg (fun s : LaurentSeries ℂ ↦ s.coeff n) h0
    exact hR (by simpa using this)
  apply mul_right_cancel₀ hDenC_ne
  rw [heq, ← map_mul, mul_assoc, Units.inv_mul, mul_one]

/-- `laurentQExpansion 1 (fun τ ↦ aeval (g τ) P)` equals `P.eval₂ C (laurentQExpansion 1 g)`
for any meromorphic `g` (used for both `g = j` and `g = jN N`). -/
private theorem laurentQExpansion_aeval_int {g : ℍ → ℂ}
    (hg : MeromorphicAt (cuspFunction 1 g) 0) (P : ℤ[X]) :
    MeromorphicAt (cuspFunction 1 fun τ ↦ aeval (g τ) P) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (g τ) P) =
        P.eval₂ (HahnSeries.C.comp (Int.castRingHom ℂ))
          (TauCeti.UpperHalfPlane.laurentQExpansion 1 g) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun τ ↦ aeval (g τ) (p + q)) =
        (fun τ ↦ aeval (g τ) p) + (fun τ ↦ aeval (g τ) q) := by ext τ; simp
    rw [hfun]
    refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add hp.1 hq.1, ?_⟩
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_add hp.1 hq.1, hp.2, hq.2, Polynomial.eval₂_add]
  | monomial n a =>
    have hfun : (fun τ ↦ aeval (g τ) (Polynomial.monomial n a)) =
        (fun _ ↦ (a : ℂ)) * g ^ n := by ext τ; simp [Polynomial.aeval_monomial]
    rw [hfun]
    refine ⟨TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _)
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hg n), ?_⟩
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const _)
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hg n),
      TauCeti.UpperHalfPlane.laurentQExpansion_const,
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hg,
      Polynomial.eval₂_monomial]
    rfl

/-- Shared cusp step: given `H * D₀(g₁) = ∑ G₀_a(g₁) * g₂^a` where `g₁, g₂` have integer
`q`-expansions `L₁, L₂` and `L₁` has lowest term `1 * X^(-m)` (`m > 0`), `H` has `q`-expansion
in `AwayInt D₀.leadingCoeff`. -/
private theorem mem_coeffSeries_away_of_poly_rel {N m : ℕ} (hm : 0 < m)
    {H g₁ g₂ : ℍ → ℂ} (hH : MeromorphicAt (cuspFunction 1 H) 0)
    (hg₁ : MeromorphicAt (cuspFunction 1 g₁) 0) (hg₂ : MeromorphicAt (cuspFunction 1 g₂) 0)
    {L₁ L₂ : LaurentSeries ℤ}
    (hL₁ : HahnSeries.mapRingHom (Int.castRingHom ℂ) L₁ =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 g₁)
    (hL₂ : HahnSeries.mapRingHom (Int.castRingHom ℂ) L₂ =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 g₂)
    (hL₁_lt : ∀ n : ℤ, n < -(m : ℤ) → L₁.coeff n = 0)
    (hL₁_one : L₁.coeff (-(m : ℤ)) = 1)
    {D₀ : ℤ[X]} (hD₀ : D₀ ≠ 0) (G₀ : Fin (N + 1) → ℤ[X])
    (hrel : ∀ τ : ℍ, H τ * aeval (g₁ τ) D₀ =
      ∑ a : Fin (N + 1), aeval (g₁ τ) (G₀ a) * g₂ τ ^ (a : ℕ)) :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 H ∈ coeffSeries (AwayInt D₀.leadingCoeff) := by
  set M : ℤ := D₀.leadingCoeff
  have hM : M ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD₀
  let toAway : LaurentSeries ℤ →+* LaurentSeries (AwayInt M) :=
    HahnSeries.mapRingHom (Int.castRingHom (AwayInt M))
  let DenZ : LaurentSeries ℤ := D₀.eval₂ HahnSeries.C L₁
  let Den : LaurentSeries (AwayInt M) := toAway DenZ
  let Num : LaurentSeries (AwayInt M) :=
    toAway (∑ a : Fin (N + 1), (G₀ a).eval₂ HahnSeries.C L₁ * L₂ ^ (a : ℕ))
  have hDenZ_lowest := eval₂_lowest_term hm hL₁_lt hL₁_one D₀
  have hM_away_ne : (M : AwayInt M) ≠ 0 := fun h0 ↦
    hM (Int.cast_injective (α := ℚ) (by simpa using congrArg AwayInt.val h0))
  have hDen_coeff_lt : ∀ n : ℤ, n < -((m * D₀.natDegree : ℕ) : ℤ) → Den.coeff n = 0 := fun n hn ↦ by
    change (DenZ.coeff n : AwayInt M) = 0
    rw [hDenZ_lowest.1 n hn, Int.cast_zero]
  have hDen_coeff_d : Den.coeff (-((m * D₀.natDegree : ℕ) : ℤ)) = (M : AwayInt M) := by
    change (DenZ.coeff (-((m * D₀.natDegree : ℕ) : ℤ)) : AwayInt M) = (M : AwayInt M)
    rw [hDenZ_lowest.2]
  have hDen_lead : Den.leadingCoeff = (M : AwayInt M) := by
    rw [leadingCoeff_eq_of_coeff_zero_lt (by rw [hDen_coeff_d]; exact hM_away_ne) hDen_coeff_lt,
      hDen_coeff_d]
  have hDen_ne : Den ≠ 0 := fun h0 ↦ hM_away_ne (by rw [← hDen_coeff_d, h0, HahnSeries.coeff_zero])
  have hDen_unit : IsUnit Den :=
    laurentSeries_isUnit_of_isUnit_leadingCoeff (hDen_lead ▸ AwayInt.isUnit_intCast hM)
  have hmap_toAway : ∀ s : LaurentSeries ℤ,
      HahnSeries.mapRingHom (algebraMap (AwayInt M) ℂ) (toAway s) =
        HahnSeries.mapRingHom (Int.castRingHom ℂ) s := fun s ↦ by
    ext n; simp [toAway]
  have hmap_eval₂ : ∀ P : ℤ[X],
      HahnSeries.mapRingHom (Int.castRingHom ℂ) (P.eval₂ HahnSeries.C L₁) =
        TauCeti.UpperHalfPlane.laurentQExpansion 1 (fun τ ↦ aeval (g₁ τ) P) := fun P ↦ by
    rw [(laurentQExpansion_aeval_int hg₁ P).2, ← hL₁, Polynomial.hom_eval₂]
    congr 1
    ext n; simp
  have hfun_eq : H * (fun τ ↦ aeval (g₁ τ) D₀) =
      ∑ a : Fin (N + 1), (fun τ ↦ aeval (g₁ τ) (G₀ a)) * g₂ ^ (a : ℕ) := by
    funext τ; simpa [Finset.sum_apply] using hrel τ
  have hmer_term : ∀ a : Fin (N + 1),
      MeromorphicAt (cuspFunction 1 ((fun τ ↦ aeval (g₁ τ) (G₀ a)) * g₂ ^ (a : ℕ))) 0 := fun a ↦
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (laurentQExpansion_aeval_int hg₁ (G₀ a)).1
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hg₂ _)
  have hL_eq : TauCeti.UpperHalfPlane.laurentQExpansion 1 H *
      HahnSeries.mapRingHom (algebraMap (AwayInt M) ℂ) Den =
      HahnSeries.mapRingHom (algebraMap (AwayInt M) ℂ) Num := by
    rw [hmap_toAway, hmap_toAway, hmap_eval₂,
      ← TauCeti.UpperHalfPlane.laurentQExpansion_mul hH (laurentQExpansion_aeval_int hg₁ D₀).1,
      hfun_eq, (laurentQExpansion_sum Finset.univ _ (fun a _ ↦ hmer_term a)).2, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul (laurentQExpansion_aeval_int hg₁ (G₀ a)).1
      (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hg₂ _),
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hg₂,
      map_mul, map_pow, hmap_eval₂, hL₂]
  exact mem_coeffSeries_of_mul_map_eq_map AwayInt.algebraMap_complex_injective
    hDen_unit hDen_ne hL_eq

/-- **Bounded denominators for every `F ∈ IsGamma0Fn N ℚ`** at prime level `N`: there exists a
nonzero integer `M` such that both `q`-expansions of `F` (at `∞` and at `w_N(∞)`) have
coefficients in `AwayInt M = ℤ[1/M]`. -/
theorem exists_awayInt_of_isGamma0Fn_rat {N : ℕ} [NeZero N] (hN : N.Prime)
    {F : ℍ → ℂ} (hF : IsGamma0Fn N ℚ F) :
    ∃ (M : ℤ) (_ : M ≠ 0), IsGamma0Fn N (AwayInt M) F := by
  let E : RatExpr N F := hF.ratExpr hN
  have hD_ne : E.D ≠ 0 := ratExpr_D_ne_zero hN E
  let polys : Option (Fin (N + 1)) → ℚ[X]
    | none => E.D
    | some a => E.G a
  obtain ⟨K, hK, g, hg⟩ := exists_int_poly_clear_denom polys
  let D₀ : ℤ[X] := g none
  let G₀ : Fin (N + 1) → ℤ[X] := fun a ↦ g (some a)
  have hD₀_map : D₀.map (Int.castRingHom ℚ) = Polynomial.C (K : ℚ) * E.D := hg none
  have hG₀_map : ∀ a, (G₀ a).map (Int.castRingHom ℚ) = Polynomial.C (K : ℚ) * E.G a :=
    fun a ↦ hg (some a)
  have hD₀_ne : D₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hD₀_map
    have hK_ne : Polynomial.C (K : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hK)
    exact (mul_ne_zero hK_ne hD_ne) hD₀_map.symm
  have hrel : ∀ τ : ℍ,
      F τ * aeval (j τ) D₀ = ∑ a : Fin (N + 1), aeval (j τ) (G₀ a) * jN N τ ^ (a : ℕ) := fun τ ↦ by
    have hK_eq : ∀ (P : ℤ[X]) (Q : ℚ[X]),
        P.map (Int.castRingHom ℚ) = Polynomial.C (K : ℚ) * Q →
        aeval (j τ) P = (K : ℂ) * aeval (j τ) Q := fun P Q hPQ ↦ by
      have h1 := congrArg (aeval (j τ)) hPQ
      simp only [map_mul, Polynomial.aeval_C] at h1
      have h2 : aeval (j τ) (P.map (Int.castRingHom ℚ)) = aeval (j τ) P := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
        rfl
      rw [h2] at h1
      simpa using h1
    rw [hK_eq D₀ E.D hD₀_map]
    calc F τ * ((K : ℂ) * aeval (j τ) E.D)
        = (K : ℂ) * (F τ * aeval (j τ) E.D) := by ring
      _ = (K : ℂ) * ∑ a : Fin (N + 1), aeval (j τ) (E.G a) * jN N τ ^ (a : ℕ) := by rw [E.hG τ]
      _ = ∑ a : Fin (N + 1), ((K : ℂ) * aeval (j τ) (E.G a)) * jN N τ ^ (a : ℕ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a : Fin (N + 1), aeval (j τ) (G₀ a) * jN N τ ^ (a : ℕ) := by
            refine Finset.sum_congr rfl fun a _ ↦ by rw [← hK_eq (G₀ a) (E.G a) (hG₀_map a)]
  have hrel_fr : ∀ τ : ℍ,
      (F ∘ fricke N) τ * aeval (jN N τ) D₀ =
        ∑ a : Fin (N + 1), aeval (jN N τ) (G₀ a) * j τ ^ (a : ℕ) := fun τ ↦ by
    have h := hrel (fricke N τ)
    have hj1 : j (fricke N τ) = jN N τ := congrFun (j_comp_fricke N) τ
    have hj2 : jN N (fricke N τ) = j τ := congrFun (jN_comp_fricke N) τ
    simpa only [Function.comp_apply, hj1, hj2] using h
  let jNInt : LaurentSeries ℤ := LaurentSeries.expand ℤ ⟨N, NeZero.pos N⟩ jIntSeries
  have hmap_jNInt : HahnSeries.mapRingHom (Int.castRingHom ℂ) jNInt =
      TauCeti.UpperHalfPlane.laurentQExpansion 1 (jN N) := by
    rw [laurentQExpansion_jN, ← map_jIntSeries]
    exact LaurentSeries.mapRingHom_expand (Int.castRingHom ℂ) ⟨N, NeZero.pos N⟩ jIntSeries
  refine ⟨D₀.leadingCoeff, Polynomial.leadingCoeff_ne_zero.mpr hD₀_ne,
    hF.mdiff, hF.inv, hF.mer, ?_, hF.mer_fricke, ?_⟩
  · exact mem_coeffSeries_away_of_poly_rel one_pos hF.mer meromorphicAt_cuspFunction_j
      (meromorphicAt_cuspFunction_jN N) map_jIntSeries hmap_jNInt
      jIntSeries_coeff_lt jIntSeries_coeff_neg_one hD₀_ne G₀ hrel
  · exact mem_coeffSeries_away_of_poly_rel hN.pos hF.mer_fricke (meromorphicAt_cuspFunction_jN N)
      meromorphicAt_cuspFunction_j hmap_jNInt map_jIntSeries
      (expand_jIntSeries_coeff_lt N) (expand_jIntSeries_coeff_neg N) hD₀_ne G₀ hrel_fr

/-! ## Packaging a denominator bound for any `ModularBridge` -/

/-- A nonzero integer `M` such that both `B.x` and `B.y` lie in `IsGamma0Fn N (AwayInt M)`. -/
def bridgeDenomInt {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
    (B : ModularBridge N W) : ℤ :=
  (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) B.hx).choose *
    (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) B.hy).choose

theorem bridgeDenomInt_ne_zero {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
    (B : ModularBridge N W) : bridgeDenomInt B ≠ 0 :=
  mul_ne_zero
    (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) B.hx).choose_spec.choose
    (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) B.hy).choose_spec.choose

theorem bridge_isGamma0Fn_away_x {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
    (B : ModularBridge N W) : IsGamma0Fn N (AwayInt (bridgeDenomInt B)) B.x := by
  have hx_spec := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) B.hx).choose_spec
  have hy_spec := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) B.hy).choose_spec
  refine isGamma0Fn_of_ringHom (AwayInt.mulLeftHom hx_spec.choose hy_spec.choose) ?_
    hx_spec.choose_spec
  ext z
  simp [AwayInt.algebraMap_complex_apply, AwayInt.mulLeftHom_val]

theorem bridge_isGamma0Fn_away_y {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ}
    (B : ModularBridge N W) : IsGamma0Fn N (AwayInt (bridgeDenomInt B)) B.y := by
  have hx_spec := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) B.hx).choose_spec
  have hy_spec := (exists_awayInt_of_isGamma0Fn_rat (Fact.out : N.Prime) B.hy).choose_spec
  refine isGamma0Fn_of_ringHom (AwayInt.mulRightHom hx_spec.choose hy_spec.choose) ?_
    hy_spec.choose_spec
  ext z
  simp [AwayInt.algebraMap_complex_apply, AwayInt.mulRightHom_val]

end TauTrack.HeegnerBridge.Congruence
