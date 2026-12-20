module

public import TauTrack.Heegner.Level37Tables
public import TauTrack.BSDLadder.X0ThirtySevenCurve
public import TauTrack.S52.EtaPairForm
public import TauTrack.S48.EtaCongruence
public import TauTrack.S51.EtaQuotientPrime
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import all Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import all Mathlib.Order.Interval.Finset.Defs
import all TauTrack.Heegner.Level37Tables
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Basic
import TauCeti.NumberTheory.Supernatural
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

/-!
# Eta products, `E₄(z)`, `E₄(37z)` and `θ_A − θ_B` as modular forms on `Γ₀(37)`

The forms entering the identities of `Level37Identities.lean`, with their `q`-expansions:

* `etaForm a b`: **`η(z)^{2a}η(37z)^{2b}` for `a + b = 12`, a modular form of weight 12 on
  `Γ₀(37)`** with trivial character. TauCeti's transformation law of eta quotients
  (`etaQuotient_slash_eq_smul`, Newman–Ligozat) gives the character
  `(−1/d)¹²(37/d)^{2b} = 1`; the orders at both cusps are `≥ 0`.
* `etaForm_eq_prod`, `qExpansion_etaForm_coeff`: `η(z)^{2a}η(37z)^{2b} = q^{37−3a}∏(1 − qⁿ)^{2a}
  ∏(1 − q^{37n})^{2b}`, an integral power series (`etaSeries`); `agree_eta0`, `agree_eta1`,
  `agree_eta2`: its coefficients up to `q⁶³` for `a = 0, 1, 2`. Only `∏(1 − qⁿ)^{2a}` up to
  `q³²` enters, from Euler's pentagonal theorem (`agree_pent`).
* `e4F`, `e4bF`: `E₄(z)` and `E₄(37z)` on `Γ₀(37)` (`levelRaise`), with integral
  `q`-expansions `e4Z`, `e4bZ`.
* `phibF = θ_A − θ_B = 2f_b`, twice the newform of 37b (`S52/Cusp37.lean`), with
  `q`-expansion `tA − tB`.
* `AgreeN`, `AgreeN.mul`, `AgreeN.mul_shift`: coefficient tables up to `q^N`, and the Cauchy
  product of a table vanishing below `q^m` with one known only up to `q^{N−m}`.

Classical sources: Euler's pentagonal number theorem; the eta-quotient criterion of
M. Newman (1957–59) and G. Ligozat (1975) as in K. Ono, *The web of modularity*, Thm. 1.64.
Lane D, S79 (8 Dec 2026).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open Complex Function PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma Pointwise

namespace TauTrack.Heegner.Level37

open TauTrack TauTrack.S52 TauTrack.BSDLadder.X0ThirtySeven

local notation "P" => pentagonalSeries ℤ

/-! ## Tables -/

/-- `A` has the coefficients `a` up to `q^N`. -/
def AgreeN (N : ℕ) (A : ℤ⟦X⟧) (a : ℕ → ℤ) : Prop := ∀ n ≤ N, coeff n A = a n

theorem AgreeN.mul {N : ℕ} {A B : ℤ⟦X⟧} {a b c : ℕ → ℤ} (hA : AgreeN N A a)
    (hB : AgreeN N B b) (hc : ∀ n ≤ N, cv a b n = c n) : AgreeN N (A * B) c := by
  intro n hn
  rw [← hc n hn, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hA i (hi'.trans hn), hB (n - i) ((Nat.sub_le n i).trans hn)]

/-- **The shifted Cauchy product.** If `a` vanishes below `q^m` and `B` is known up to `q^M`
with `N ≤ m + M`, the product is known up to `q^N`. -/
theorem AgreeN.mul_shift {N M m : ℕ} {A B : ℤ⟦X⟧} {a b c : ℕ → ℤ} (hA : AgreeN N A a)
    (ha : ∀ i < m, a i = 0) (hB : AgreeN M B b) (hNM : N ≤ m + M)
    (hc : ∀ n ≤ N, cv a b n = c n) : AgreeN N (A * B) c := by
  intro n hn
  rw [← hc n hn, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hA i (hi'.trans hn)]
  by_cases him : i < m
  · rw [ha i him, zero_mul, zero_mul]
  · rw [hB (n - i) (by omega)]

theorem AgreeN.mono {N M : ℕ} {A : ℤ⟦X⟧} {a : ℕ → ℤ} (hA : AgreeN N A a) (h : M ≤ N) :
    AgreeN M A a := fun n hn ↦ hA n (hn.trans h)

theorem agreeN_of_agree {A : ℤ⟦X⟧} {a : ℕ → ℤ} (hA : Agree A a) : AgreeN 50 A a := hA

/-! ## Euler's product up to `q³²` -/

theorem pent_bound {k : ℤ} (h : pentagonal k ≤ 32) : -4 ≤ k ∧ k ≤ 4 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h70 : 70 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have h35 : 35 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

theorem pent_table_nonzero : ∀ m ≤ 32, zT pentL m ≠ 0 →
    ∃ k ∈ Finset.Icc (-4 : ℤ) 4, pentagonal k = m := by
  decide +kernel

theorem pent_table_val : ∀ k ∈ Finset.Icc (-4 : ℤ) 4,
    ((Int.negOnePow k : ℤˣ) : ℤ) = zT pentL (pentagonal k) := by
  decide +kernel

/-- **Euler's product `∏(1 − qⁿ)` up to `q³²`**, from the pentagonal number theorem. -/
theorem agree_pent : AgreeN 32 P (zT pentL) := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pent_table_val k (Finset.mem_Icc.mpr hk)
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pent_table_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

theorem agree_pe2 : AgreeN 32 (P ^ 2) (zT pe2L) := by
  rw [sq]
  exact agree_pent.mul agree_pent pe2_spec

theorem agree_pe4 : AgreeN 32 (P ^ 4) (zT pe4L) := by
  rw [show P ^ 4 = P ^ 2 * P ^ 2 by ring]
  exact agree_pe2.mul agree_pe2 pe4_spec

/-! ## `η(z)^{2a}η(37z)^{2b}` -/

/-- The exponents `2a` at `δ = 1` and `2b` at `δ = 37`. -/
def etaExp (a b : ℕ) : ℕ → ℤ := fun δ ↦ if δ = 1 then 2 * a else if δ = 37 then 2 * b else 0

theorem divisors_37 : Nat.divisors 37 = {1, 37} := by decide

theorem sum_etaExp (a b : ℕ) (hab : a + b = 12) :
    ∑ δ ∈ Nat.divisors 37, etaExp a b δ = 2 * 12 := by
  rw [divisors_37, Finset.sum_pair (by norm_num)]
  simp only [etaExp]
  norm_num
  omega

theorem sum_mul_etaExp (a b : ℕ) (hab : a + b = 12) :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 37, (δ : ℤ) * etaExp a b δ := by
  rw [divisors_37, Finset.sum_pair (by norm_num)]
  simp only [etaExp]
  norm_num
  exact ⟨37 - 3 * a, by omega⟩

theorem sum_div_mul_etaExp (a b : ℕ) (hab : a + b = 12) :
    (24 : ℤ) ∣ ∑ δ ∈ Nat.divisors 37, ((37 / δ : ℕ) : ℤ) * etaExp a b δ := by
  rw [divisors_37, Finset.sum_pair (by norm_num)]
  simp only [etaExp]
  norm_num
  exact ⟨1 + 3 * a, by omega⟩

theorem etaQuotientOrder_etaExp_nonneg (a b : ℕ) (d : ℤ) :
    0 ≤ etaQuotientOrder 37 (etaExp a b) d := by
  rw [etaQuotientOrder_def]
  refine Finset.sum_nonneg fun δ _ ↦ div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
  simp only [etaExp]
  split_ifs <;> positivity

theorem sq_kroneckerSym_neg_one (d : ℤ) : ((kroneckerSym (-1) d : ℤ) : ℂ) ^ 2 = 1 :=
  sq_intCast_kroneckerSym_eq_one (by simp)

/-- **`η(z)^{2a}η(37z)^{2b}`, `a + b = 12`, is invariant under `Γ₀(37)` in weight 12.** -/
theorem etaQuotient_etaExp_slash (a b : ℕ) (hab : a + b = 12) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 37) :
    (fun τ : ℍ ↦ etaQuotient 37 (etaExp a b) τ) ∣[(12 : ℤ)] γ =
      fun τ : ℍ ↦ etaQuotient 37 (etaExp a b) τ := by
  rw [etaQuotient_slash_eq_smul (sum_etaExp a b hab) (sum_mul_etaExp a b hab)
    (sum_div_mul_etaExp a b hab) hγ, divisors_37, Finset.prod_pair (by norm_num)]
  have h37 : ((kroneckerSym ((37 : ℕ) : ℤ) (γ 1 1) : ℤ) : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one (gcd_natCast_of_mem_Gamma0 hγ)
  have hm1 := sq_kroneckerSym_neg_one (γ 1 1)
  have hone : ((kroneckerSym ((1 : ℕ) : ℤ) (γ 1 1) : ℤ) : ℂ) = 1 := by
    simp [kroneckerSym_one_left]
  have e1 : etaExp a b 1 = 2 * a := by simp [etaExp]
  have e37 : etaExp a b 37 = 2 * b := by simp [etaExp]
  convert one_smul ℂ (fun τ : ℍ ↦ etaQuotient 37 (etaExp a b) τ) using 2
  rw [e1, e37, hone, one_zpow, one_mul, zpow_mul, show (12 : ℤ) = 2 * 6 by norm_num, zpow_mul]
  simp only [zpow_ofNat, zpow_natCast]
  rw [hm1, h37, one_pow, one_pow, one_mul]

/-- **`η(z)^{2a}η(37z)^{2b}` as a modular form of weight 12 on `Γ₀(37)`**, `a + b = 12`. -/
noncomputable def etaForm (a b : ℕ) (hab : a + b = 12) : ModularForm Γ₃₇ 12 where
  toFun τ := etaQuotient 37 (etaExp a b) τ
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
    exact etaQuotient_etaExp_slash a b hab hγ
  holo' := mdifferentiable_etaQuotient 37 (etaExp a b)
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ (isBoundedAtImInfty_etaQuotient_slash_iff 37 _ (sum_etaExp a b hab) γ).mpr
      ((forall_etaQuotientOrder_iff 37 _).mpr (fun d _ ↦ etaQuotientOrder_etaExp_nonneg a b d) _)

theorem etaForm_apply (a b : ℕ) (hab : a + b = 12) (τ : ℍ) :
    etaForm a b hab τ = η τ ^ (2 * a) * η (37 * (τ : ℂ)) ^ (2 * b) := by
  change etaQuotient 37 (etaExp a b) τ = _
  rw [etaQuotient_apply, divisors_37, Finset.prod_pair (by norm_num)]
  simp only [etaExp, show (37 : ℕ) ≠ 1 by norm_num, ite_false]
  push_cast
  rw [one_mul, ← zpow_natCast, ← zpow_natCast]
  push_cast
  rfl

theorem etaForm_ne_zero (a b : ℕ) (hab : a + b = 12) (τ : ℍ) : etaForm a b hab τ ≠ 0 :=
  etaQuotient_ne_zero 37 _ τ.coe_im_pos

/-! ## The `q`-expansion of `η(z)^{2a}η(37z)^{2b}` -/

theorem eta_natCast_mul' (d : ℕ) (τ : ℂ) :
    η ((d : ℂ) * τ) = Periodic.qParam 24 ((d : ℂ) * τ) *
      ∏' n : ℕ, (1 - (Periodic.qParam 1 τ ^ d) ^ (n + 1)) := by
  have h3 : ∀ n : ℕ, eta_q n ((d : ℂ) * τ) = (Periodic.qParam 1 τ ^ d) ^ (n + 1) := by
    intro n
    simp only [eta_q, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  simp only [ModularForm.eta, h3]

theorem rep_one : Rep (1 : ℤ⟦X⟧) (fun _ ↦ 1) := by
  intro q hq
  have h : ∀ n, (((1 : ℤ⟦X⟧).coeff n : ℤ) : ℂ) * q ^ n = if n = 0 then 1 else 0 := by
    intro n
    rw [PowerSeries.coeff_one]
    split_ifs with h <;> simp [h]
  simp only [h]
  refine ⟨?_, by simp⟩
  exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    rw [Finset.mem_singleton] at hn
    simp [hn]

theorem rep_npow {A : ℤ⟦X⟧} {F : ℂ → ℂ} (hA : Rep A F) (k : ℕ) :
    Rep (A ^ k) (fun q ↦ F q ^ k) := by
  rcases k with _ | k
  · simpa using rep_one
  · exact hA.pow_add_one k

/-- The integral series `q^{37−3a}∏(1 − qⁿ)^{2a}∏(1 − q^{37n})^{2b}`. -/
noncomputable def etaSeries (a b : ℕ) : ℤ⟦X⟧ :=
  X ^ (37 - 3 * a) * P ^ (2 * a) * (PowerSeries.expand 37 (by norm_num) P) ^ (2 * b)

theorem rep_etaSeries (a b : ℕ) :
    Rep (etaSeries a b) (fun q ↦ q ^ (37 - 3 * a) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ (2 * a) *
      (∏' n : ℕ, (1 - (q ^ 37) ^ (n + 1))) ^ (2 * b)) :=
  ((rep_npow Rep.var _).mul (rep_npow Rep.euler _)).mul
    (rep_npow (rep_expand Rep.euler 37 (by norm_num)) _)

theorem etaForm_eq_prod (a b : ℕ) (hab : a + b = 12) (τ : ℍ) :
    etaForm a b hab τ = Periodic.qParam 1 (τ : ℂ) ^ (37 - 3 * a) *
      (∏' n : ℕ, (1 - Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ (2 * a) *
      (∏' n : ℕ, (1 - (Periodic.qParam 1 (τ : ℂ) ^ 37) ^ (n + 1))) ^ (2 * b) := by
  have h1 := eta_natCast_mul' 1 (τ : ℂ)
  have h37 := eta_natCast_mul' 37 (τ : ℂ)
  push_cast at h1 h37
  rw [one_mul, pow_one] at h1
  rw [etaForm_apply, h1, h37, mul_pow, mul_pow]
  have hq : Periodic.qParam 24 (τ : ℂ) ^ (2 * a) * Periodic.qParam 24 (37 * (τ : ℂ)) ^ (2 * b) =
      Periodic.qParam 1 (τ : ℂ) ^ (37 - 3 * a) := by
    simp only [Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    have ha : a ≤ 12 := by omega
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hb : (b : ℂ) = 12 - a := by
      have := congrArg (Nat.cast (R := ℂ)) hab
      push_cast at this
      linear_combination this
    rw [hb]
    ring
  rw [← hq]
  ring

/-- A series is the `q`-expansion of a form on `Γ₀(37)` once it sums to the form. -/
theorem qExpansion_coeff_of_rep37 {k : ℤ} (f : ModularForm Γ₃₇ k) (A : ℤ⟦X⟧) {F : ℂ → ℂ}
    (hA : Rep A F) (hF : ∀ τ : ℍ, f τ = F (Periodic.qParam 1 (τ : ℂ))) (n : ℕ) :
    (qExpansion 1 f).coeff n = ((A.coeff n : ℤ) : ℂ) := by
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (f := f)
    (c := fun n ↦ ((A.coeff n : ℤ) : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero f zero_lt_one
      (one_mem_strictPeriods_Gamma0_map 37)) (fun τ ↦ ?_) n
  have hq : ‖Periodic.qParam 1 (τ : ℂ)‖ < 1 := Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := hA _ hq
  rw [hF, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

/-- **The `q`-expansion of `η(z)^{2a}η(37z)^{2b}` is `etaSeries a b`.** -/
theorem map_etaSeries (a b : ℕ) (hab : a + b = 12) :
    PowerSeries.map (Int.castRingHom ℂ) (etaSeries a b) = qExpansion 1 (etaForm a b hab) := by
  ext n
  rw [coeff_map, qExpansion_coeff_of_rep37 _ _ (rep_etaSeries a b) (etaForm_eq_prod a b hab)]
  rfl

theorem expand_pent_pow (k : ℕ) :
    ∃ R : ℤ⟦X⟧, (PowerSeries.expand 37 (by norm_num) P) ^ k = 1 + X ^ 37 * R := by
  obtain ⟨S, hS⟩ : ∃ S : ℤ⟦X⟧, P = 1 + X * S := by
    refine ⟨PowerSeries.mk fun n ↦ coeff (n + 1) P, ?_⟩
    have h0 : constantCoeff P = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact agree_pent 0 (by norm_num)
    conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const P]
    rw [h0, map_one, add_comm]
  have hE : PowerSeries.expand 37 (by norm_num) P = 1 + X ^ 37 * PowerSeries.expand 37
      (by norm_num) S := by
    rw [hS, map_add, map_one, map_mul, PowerSeries.expand_X]
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R + PowerSeries.expand 37 (by norm_num) S +
      X ^ 37 * R * PowerSeries.expand 37 (by norm_num) S, ?_⟩
    rw [pow_succ, hR, hE]
    ring

theorem coeff_mul_one_add_X37 (A R : ℤ⟦X⟧) {j : ℕ} (hj : j < 37) :
    coeff j (A * (1 + X ^ 37 * R)) = coeff j A := by
  rw [mul_add, mul_one, map_add, show A * (X ^ 37 * R) = X ^ 37 * (A * R) by ring,
    PowerSeries.coeff_X_pow_mul']
  simp [show ¬ 37 ≤ j by omega]

/-- The coefficients of the eta series up to `q⁶³`, from those of `∏(1 − qⁿ)^{2a}`. -/
theorem coeff_etaSeries (a b : ℕ) (ha : a ≤ 2) {n : ℕ} (hn : n ≤ 63) :
    coeff n (etaSeries a b) = if 37 - 3 * a ≤ n then coeff (n - (37 - 3 * a)) (P ^ (2 * a))
      else 0 := by
  obtain ⟨R, hR⟩ := expand_pent_pow (2 * b)
  rw [etaSeries, mul_assoc, PowerSeries.coeff_X_pow_mul', hR]
  split_ifs with h
  · exact coeff_mul_one_add_X37 _ _ (by omega)
  · rfl

theorem agree_eta0 : AgreeN 63 (etaSeries 0 12) eta0T := by
  intro n hn
  rw [coeff_etaSeries 0 12 (by norm_num) hn, eta0T]
  simp only [mul_zero, Nat.sub_zero, pow_zero, coeff_one]
  split_ifs <;> first | rfl | omega

theorem agree_eta1 : AgreeN 63 (etaSeries 1 11) eta1T := by
  intro n hn
  rw [coeff_etaSeries 1 11 (by norm_num) hn, eta1T]
  norm_num only
  split_ifs with h
  · exact agree_pe2 _ (by omega)
  · rfl

theorem agree_eta2 : AgreeN 63 (etaSeries 2 10) eta2T := by
  intro n hn
  rw [coeff_etaSeries 2 10 (by norm_num) hn, eta2T]
  norm_num only
  split_ifs with h
  · exact agree_pe4 _ (by omega)
  · rfl

theorem eta0T_eq_zero : ∀ i < 37, eta0T i = 0 := fun i hi ↦ by
  simp [eta0T, show i ≠ 37 by omega]

theorem eta1T_eq_zero : ∀ i < 34, eta1T i = 0 := fun i hi ↦ by
  simp [eta1T, show ¬ 34 ≤ i by omega]

theorem eta2T_eq_zero : ∀ i < 31, eta2T i = 0 := fun i hi ↦ by
  simp [eta2T, show ¬ 31 ≤ i by omega]

/-! ## `E₄(z)` and `E₄(37z)` on `Γ₀(37)` -/

theorem Γ₃₇_le_scale : Γ₃₇ ≤ ConjAct.toConjAct (scaleGL 37)⁻¹ • 𝒮ℒ := by
  simpa [Gamma0_one_top, ← MonoidHom.range_eq_map] using Gamma0_map_le_conjAct_scaleGL 1 37

/-- `E₄(z)` on `Γ₀(37)`. -/
noncomputable def e4F : ModularForm Γ₃₇ 4 := _root_.ModularForm.restrict Γ₃₇_le E₄

/-- `E₄(37z)` on `Γ₀(37)`. -/
noncomputable def e4bF : ModularForm Γ₃₇ 4 := TauCeti.ModularForm.levelRaise 37 Γ₃₇_le_scale E₄

theorem e4F_apply (τ : ℍ) : e4F τ = E₄ τ := by simp [e4F, _root_.ModularForm.coe_restrict]

theorem e4bF_apply (τ : ℍ) : e4bF τ = E₄ (scaleGL 37 • τ) :=
  TauCeti.ModularForm.levelRaise_apply _ _ τ

theorem coeff_E₄' (m : ℕ) :
    (qExpansion 1 E₄).coeff m = if m = 0 then 1 else 240 * ((σ 3 m : ℕ) : ℂ) := by
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩ m]
  split_ifs
  · rfl
  · norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

/-- The integral `q`-expansion of `E₄`. -/
noncomputable def e4Z : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (σ 3 n : ℤ)

/-- The integral `q`-expansion of `E₄(37z)`. -/
noncomputable def e4bZ : ℤ⟦X⟧ := PowerSeries.mk fun n ↦
  if 37 ∣ n then (if n / 37 = 0 then 1 else 240 * (σ 3 (n / 37) : ℤ)) else 0

theorem map_e4Z : PowerSeries.map (Int.castRingHom ℂ) e4Z = qExpansion 1 e4F := by
  ext n
  rw [coeff_map, e4Z, coeff_mk, e4F, _root_.ModularForm.coe_restrict, coeff_E₄']
  split_ifs <;> simp

theorem map_e4bZ : PowerSeries.map (Int.castRingHom ℂ) e4bZ = qExpansion 1 e4bF := by
  ext n
  rw [coeff_map, e4bZ, coeff_mk, e4bF,
    TauCeti.ModularForm.qExpansion_levelRaise_coeff one_mem_strictPeriods_SL, coeff_E₄']
  split_ifs <;> simp

theorem agree_e4Z : AgreeN 50 e4Z (zT e4L) := fun n hn ↦ by
  rw [e4Z, coeff_mk, e4L_spec n hn]

theorem e4bT_spec : ∀ n ≤ 50,
    (if 37 ∣ n then (if n / 37 = 0 then 1 else 240 * (σ 3 (n / 37) : ℤ)) else 0) = e4bT n := by
  decide +kernel

theorem agree_e4bZ : AgreeN 50 e4bZ e4bT := fun n hn ↦ by
  rw [e4bZ, coeff_mk, e4bT_spec n hn]

/-! ## `φ_b = θ_A − θ_B` -/

/-- `φ_b = θ_A − θ_B = 2f_b`, twice the newform of 37b. -/
noncomputable def phibF : ModularForm Γ₃₇ 2 := gramA.thetaForm - gramB.thetaForm

/-- The integral `q`-expansion of `φ_b`. -/
noncomputable def phib2 : ℤ⟦X⟧ := tA - tB

theorem map_phib2 : PowerSeries.map (Int.castRingHom ℂ) phib2 = qExpansion 1 phibF := by
  rw [phib2, tA, tB, map_sub, map_thetaZ, map_thetaZ, phibF,
    qExpansion_eq_qExpansionAt (gramA.thetaForm - gramB.thetaForm), map_sub,
    ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt]

theorem agree_phib2 : AgreeN 50 phib2 pbT := fun n hn ↦ by
  rw [phib2, map_sub, agree_tA n hn, agree_tB n hn, pbT]

end TauTrack.Heegner.Level37
