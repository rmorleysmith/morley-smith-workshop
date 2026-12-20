module

public import TauTrack.TernarySplit.BrandtTheta

/-!
# The mass as the constant term of an Eisenstein series

This file is the modular-forms step of Eichler's proof of the mass formula (Route A, step 3), in a
form that does not mention quaternions: **any** finite family of even positive-definite quaternary
lattices `L_k` of determinant `N²` and level dividing `N` (`EvenQuatGram N`), with weights `e_k`,
whose weighted representation numbers are the divisor sums `σ₁⁽ᴺ⁾(m) = Σ_{d ∣ m, N ∤ d} d` for every
`m ≥ 1`, has weighted mass `Σ_k 1/e_k = (N − 1)/24`.

* `modularForm_eq_const`: a modular form whose `q`-expansion has no terms of positive index is the
  constant function with value its constant term (Mathlib's `ModularForm.hasSum_qExpansion`);
* `modularForm_eq_zero_of_coeff_pos`: **a weight-2 modular form on `Γ₀(N)` whose coefficients of
  positive index vanish is `0`** (a nonzero constant is not of weight 2: Tau Ceti's
  `ModularForm.eq_zero_of_eq_const`, through the automorphy factor of a matrix of `Γ₀(N)` with nonzero
  lower-left entry);
* `mass_eq_of_count`: **the mass formula from the coefficients**. With
  `f = Σ_k θ_{L_k}/e_k + (1/24)(E₂(z) − N E₂(Nz))`, every coefficient of positive index of `f` is
  `Σ_k r_{L_k}(2m)/e_k − σ₁⁽ᴺ⁾(m) = 0`, so `f = 0`; **the constant term of `f` is
  `Σ_k 1/e_k − (N − 1)/24`**, and this is where the mass is read off. No positivity of the weights
  and no primality of `N` are used.
* `mass_eq_zero_of_count_le_add`: a family whose counts, added to those of a family of mass
  `(N − 1)/24`, still equal `σ₁⁽ᴺ⁾(m)` has mass `0`; with positive weights it is empty
  (`isEmpty_of_count_add`). This is how completeness of a class list follows from the mass formula.
* `isEmpty_of_count_le`: **the same without modular forms**: if the counts of the listed lattices
  are already `σ₁⁽ᴺ⁾(m)` for every `m ≥ 1` and the counts of all the lattices are at most that, the
  other lattices have no vectors of positive norm, which is impossible for a positive-definite form.

**The link recorded.** `(N − 1)/24` is the constant term of `−(1/24)(E₂(z) − N E₂(Nz))`, the
Eisenstein series whose coefficients of positive index are `σ₁⁽ᴺ⁾(m)`; the identity of the genus
average of theta series with this Eisenstein series is the Siegel–Weil formula for the norm forms of
the ideal classes, and the equality of constant terms is the statement that the Tamagawa number of
the norm-one group of the quaternion algebra is `1`. Bloch (1980) recast the Birch and
Swinnerton-Dyer conjecture as a Tamagawa-number statement of the same shape. Only the identity of
constant terms above is proved here.

Classical (recalled): M. Eichler, *Über die Idealklassenzahl total definiter Quaternionenalgebren*
(1937) and *Über die Darstellbarkeit von Modulformen durch Thetareihen* (1955); M. Deuring (1950);
A. Pizer (1980); B. Gross, *Heights and the special values of L-series* (1987), §1; J. Voight,
*Quaternion Algebras*, ch. 25 (mass formulas) and ch. 41 (Brandt matrices); S. Bloch, *A note on
height pairings, Tamagawa numbers, and the Birch and Swinnerton-Dyer conjecture* (1980). No
novelty is claimed.
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.TernarySplit.ThetaBrandt

/-! ## Constant modular forms -/

/-- **A modular form with no terms of positive index is constant**, equal to its constant term. -/
theorem modularForm_eq_const {N : ℕ} [NeZero N] (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (h : ∀ m, 0 < m → (qExpansion 1 f).coeff m = 0) :
    ⇑f = Function.const ℍ ((qExpansion 1 f).coeff 0) := by
  funext τ
  have hs := ModularForm.hasSum_qExpansion f one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map N) τ
  have e : (fun m ↦ (qExpansion 1 f).coeff m * Function.Periodic.qParam 1 τ ^ m) =
      fun m ↦ if m = 0 then (qExpansion 1 f).coeff 0 else 0 := by
    funext m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [h m hm, hm.ne']
  rw [e] at hs
  exact hs.unique (hasSum_ite_eq 0 _)

/-- **A weight-2 modular form on `Γ₀(N)` whose coefficients of positive index vanish is `0`.** -/
theorem modularForm_eq_zero_of_coeff_pos {N : ℕ} [NeZero N]
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (h : ∀ m, 0 < m → (qExpansion 1 f).coeff m = 0) : f = 0 := by
  have hc := modularForm_eq_const f h
  have h0 : (qExpansion 1 f).coeff 0 = 0 :=
    TauCeti.ModularForm.eq_zero_of_eq_const hc (by norm_num)
  ext τ
  rw [hc, h0]
  rfl

/-! ## The mass from the coefficients -/

section Mass

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ]

/-- **Route A, step 3: the mass formula from a theta–Eisenstein identity.** If the weighted
representation numbers of `L_k` (weights `e_k`) are the divisor sums `σ₁⁽ᴺ⁾(m)` for every `m ≥ 1`,
then `Σ_k 1/e_k = (N − 1)/24`. The form `Σ_k θ_{L_k}/e_k + (1/24)(E₂(z) − N E₂(Nz))` has no terms of
positive index, so it is `0`; its constant term `Σ_k 1/e_k − (N − 1)/24` is the mass formula. -/
theorem mass_eq_of_count (L : κ → EvenQuatGram N) (e : κ → ℚ)
    (hcount : ∀ m, 0 < m → ∑ k, (r2 (L k) m : ℚ) / e k = sigmaN N m) :
    ∑ k, 1 / e k = ((N : ℚ) - 1) / 24 := by
  set f := thetaSum L (fun k ↦ 1 / e k) +
    ((1 / 24 : ℚ) : ℂ) • TauCeti.EisensteinSeries.correctedE2 N with hf
  have hcoeff : ∀ m, coeffN N m f =
      ((∑ k, 1 / e k * (r2 (L k) m : ℚ) + 1 / 24 * eisCoeffN N m : ℚ) : ℂ) := by
    intro m
    rw [hf, map_add, map_smul, coeffN_thetaSum, coeffN_correctedE2, smul_eq_mul]
    push_cast
    ring
  have hzero : f = 0 := by
    apply modularForm_eq_zero_of_coeff_pos
    intro m hm
    rw [← coeffN_apply, hcoeff, eisCoeffN, ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne')]
    have e1 : ∑ k, 1 / e k * (r2 (L k) m : ℚ) = sigmaN N m := by
      rw [← hcount m hm]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e1]
    push_cast
    ring
  -- The constant term of `f` is `Σ 1/e_k − (N − 1)/24`.
  have h0 := hcoeff 0
  rw [hzero, map_zero, eisCoeffN, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h0
  have h0' : ∑ k, 1 / e k * (r2 (L k) 0 : ℚ) + 1 / 24 * (1 - (N : ℚ)) = 0 := by
    exact_mod_cast h0.symm
  simp only [r2_zero, Nat.cast_one, mul_one] at h0'
  linarith

/-- **The weighted counts of a theta family.** -/
noncomputable def countQ (L : κ → EvenQuatGram N) (e : κ → ℚ) (m : ℕ) : ℚ :=
  ∑ k, (r2 (L k) m : ℚ) / e k

/-- **No room beyond a family of full mass.** If a family `(L, e)` has mass `(N − 1)/24` and the
counts of `(L, e)` and `(L', e')` together are `σ₁⁽ᴺ⁾(m)` for every `m ≥ 1`, the mass of `(L', e')`
is `0`. -/
theorem mass_eq_zero_of_count_add {κ' : Type*} [Fintype κ'] (L : κ → EvenQuatGram N) (e : κ → ℚ)
    (L' : κ' → EvenQuatGram N) (e' : κ' → ℚ) (hmass : ∑ k, 1 / e k = ((N : ℚ) - 1) / 24)
    (hcount : ∀ m, 0 < m → countQ L e m + countQ L' e' m = sigmaN N m) :
    ∑ k, 1 / e' k = 0 := by
  have h := mass_eq_of_count (κ := κ ⊕ κ') (Sum.elim L L') (Sum.elim e e') fun m hm ↦ by
    rw [Fintype.sum_sum_type]
    exact hcount m hm
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, hmass] at h
  linarith

/-- **With positive weights, a family of mass `0` is empty.** -/
theorem isEmpty_of_count_add {κ' : Type*} [Fintype κ'] (L : κ → EvenQuatGram N) (e : κ → ℚ)
    (L' : κ' → EvenQuatGram N) (e' : κ' → ℚ) (he' : ∀ k, 0 < e' k)
    (hmass : ∑ k, 1 / e k = ((N : ℚ) - 1) / 24)
    (hcount : ∀ m, 0 < m → countQ L e m + countQ L' e' m = sigmaN N m) : IsEmpty κ' := by
  have h := mass_eq_zero_of_count_add L e L' e' hmass hcount
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (one_div_pos.mpr (he' k)).le] at h
  exact ⟨fun k ↦ (one_div_pos.mpr (he' k)).ne' (h k (Finset.mem_univ k))⟩

end Mass

/-! ## Completeness from an upper bound on the counts -/

/-- **A theta series is not constant**: an even positive-definite lattice has vectors of some
positive norm (otherwise its theta series would be the constant `1`, a weight-2 modular form). -/
theorem exists_r2_pos {N : ℕ} [NeZero N] (L : EvenQuatGram N) :
    ∃ m, 0 < m ∧ 0 < r2 L m := by
  by_contra hcon
  push Not at hcon
  have h0 : L.thetaForm = 0 := by
    apply modularForm_eq_zero_of_coeff_pos
    intro m hm
    rw [L.qExpansion_thetaForm_coeff]
    have := hcon m hm
    have : r2 L m = 0 := by omega
    rw [r2] at this
    simp [this]
  have h1 := L.qExpansion_thetaForm_coeff 0
  rw [h0] at h1
  simp [L.representationNumber_lattice_zero, UpperHalfPlane.qExpansion_zero] at h1

/-- **Completeness from an upper bound.** If the listed lattices `(L, e)` already have counts
`σ₁⁽ᴺ⁾(m)` for every `m ≥ 1`, and the counts of the listed and the further lattices `(L', e')`
together are at most `σ₁⁽ᴺ⁾(m)`, there are no further lattices (weights positive). -/
theorem isEmpty_of_count_le {N : ℕ} [NeZero N] {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (L : κ → EvenQuatGram N) (e : κ → ℚ) (L' : κ' → EvenQuatGram N) (e' : κ' → ℚ)
    (he' : ∀ k, 0 < e' k) (hlist : ∀ m, 0 < m → countQ L e m = sigmaN N m)
    (hall : ∀ m, 0 < m → countQ L e m + countQ L' e' m ≤ sigmaN N m) : IsEmpty κ' := by
  refine ⟨fun k ↦ ?_⟩
  obtain ⟨m, hm, hr⟩ := exists_r2_pos (L' k)
  have h := hall m hm
  rw [hlist m hm] at h
  have hle : countQ L' e' m ≤ 0 := by linarith
  have hk : (0 : ℚ) < (r2 (L' k) m : ℚ) / e' k := div_pos (by exact_mod_cast hr) (he' k)
  have hsum : (r2 (L' k) m : ℚ) / e' k ≤ countQ L' e' m :=
    Finset.single_le_sum (f := fun k ↦ (r2 (L' k) m : ℚ) / e' k)
      (fun k _ ↦ div_nonneg (Nat.cast_nonneg _) (he' k).le) (Finset.mem_univ k)
  linarith

end TauTrack.MassFormula
