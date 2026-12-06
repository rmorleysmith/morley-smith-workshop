import TauTrack.S73.HopfEInvariant
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.ModularForms.ThetaSeries.E8

/-!
# The e-invariant orders as ζ-values: `2, 12, 240`

S73 (`docs/S73-PLAN.md` §8.12 P5, §8.17). `HopfEInvariant.lean` finds the ψ-module extension
group of `ℤ(r)` by `ℤ(2r)` to be `ℤ/m(r)` for `r ∈ {1, 2, 4}`, with `m(r) = 2ʳ(2ʳ − 1)`, so
`ℤ/2`, `ℤ/12`, `ℤ/240`. Here these three orders are read as values of the Riemann zeta function
at negative integers, and the last one as the first Eisenstein coefficient and the root count of
`E₈`.

* **The three orders** (`m_one_mul_zeta`, `m_two_mul_zeta`, `m_four_mul_zeta`):
  `m(1) ζ(0) = −1`, `m(2) ζ(−1) = −1`, `m(4) ζ(−3) = 2`; also `m(4) ζ(−7) = 1`
  (`m_four_mul_zeta_neg_seven`). So `m(1) = −1/ζ(0)`, `m(2) = −1/ζ(−1)`, `m(4) = 2/ζ(−3)`.
* **Every Eisenstein coefficient is a ζ-value** (`E_coeff_eq_two_div_zeta`): for even `k ≥ 4`
  and `n ≥ 1`, the `qⁿ`-coefficient of `E_k` is `(2/ζ(1 − k)) σ_{k−1}(n)`. This is Mathlib's
  `−(2k/B_k) σ_{k−1}(n)` with `ζ(1 − k) = −B_k/k`. The case `k = 4, n = 1` is `m(4)`
  (`m_four_eq_E₄_coeff_one`).
* **Roots of `E₈`** (`m_four_eq_roots_E₈`): `m(4) = r_{E₈}(2) = 240`, by TauCeti's
  `Θ_{E₈} = E₄` (`representationNumber_typeE₈RootLattice_two_mul`).

So the top case of Hopf invariant one, `r = 4` (the octonions, `σ ∈ π₇ˢ`), has extension group
`ℤ/240` with `240 = 2/ζ(−3)`, the same `240` as the `q`-coefficient of `E₄ = Θ_{E₈}`.

Classical: the values `ζ(1 − k) = −B_k/k` (Euler); Adams, *On the groups J(X) IV* (1966): the
image of `J` in `π₄ₛ₋₁ˢ` is cyclic of order the denominator of `B₂ₛ/4s`, `24` for `s = 1` and
`240` for `s = 2`, and the e-invariant detects it `[memory]`. Our `m(2) = 12` is half of `24`:
the two-cell complex sees the complex e-invariant `[memory]`. `Θ_{E₈} = E₄` is Hecke and Witt
(Serre, *A Course in Arithmetic*, VII §6), in Lean in TauCeti.
-/

open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma

namespace TauTrack.S73.ZetaBridge

open TauTrack.S73.HopfEInvariant

/-! ## The orders `m(r)` -/

theorem m_one : m 1 = 2 := by norm_num [m]

theorem m_two : m 2 = 12 := by norm_num [m]

theorem m_three : m 3 = 56 := by norm_num [m]

theorem m_four : m 4 = 240 := by norm_num [m]

/-! ## Values of `ζ` at `0, −1, −3, −7` -/

/-- `ζ(−1) = −1/12`, from `B₂ = 1/6`. -/
theorem zeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  rw [bernoulli_two] at h
  push_cast at h
  rw [h]
  norm_num

/-- `ζ(−7) = 1/240`, from `B₈ = −1/30`. -/
theorem zeta_neg_seven : riemannZeta (-7) = 1 / 240 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 7
  rw [show (7 + 1 : ℕ) = 8 from rfl, TauCeti.bernoulli_eight] at h
  push_cast at h
  rw [h]
  norm_num

/-! ## The bridge -/

/-- **`m(1) ζ(0) = −1`**: `2 · (−1/2)`. -/
theorem m_one_mul_zeta : (m 1 : ℂ) * riemannZeta 0 = -1 := by
  rw [m_one, riemannZeta_zero]
  norm_num

/-- **`m(2) ζ(−1) = −1`**: `12 · (−1/12)`. -/
theorem m_two_mul_zeta : (m 2 : ℂ) * riemannZeta (-1) = -1 := by
  rw [m_two, zeta_neg_one]
  norm_num

/-- **`m(4) ζ(−3) = 2`**: `240 · (1/120)`. -/
theorem m_four_mul_zeta : (m 4 : ℂ) * riemannZeta (-3) = 2 := by
  rw [m_four, riemannZeta_neg_three]
  norm_num

/-- `m(4) ζ(−7) = 1`: `240 · (1/240)`. -/
theorem m_four_mul_zeta_neg_seven : (m 4 : ℂ) * riemannZeta (-7) = 1 := by
  rw [m_four, zeta_neg_seven]
  norm_num

theorem m_one_eq : (m 1 : ℂ) = -1 / riemannZeta 0 := by
  rw [m_one, riemannZeta_zero]
  norm_num

theorem m_two_eq : (m 2 : ℂ) = -1 / riemannZeta (-1) := by
  rw [m_two, zeta_neg_one]
  norm_num

theorem m_four_eq : (m 4 : ℂ) = 2 / riemannZeta (-3) := by
  rw [m_four, riemannZeta_neg_three]
  norm_num

/-! ## Eisenstein coefficients as ζ-values -/

/-- `ζ(1 − k) = −B_k/k` for even `k ≥ 2`. -/
theorem zeta_one_sub_of_even {k : ℕ} (hk : 2 ≤ k) (hk2 : Even k) :
    riemannZeta (1 - k) = -(bernoulli k : ℂ) / k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : Odd j := by
    rcases hk2 with ⟨a, ha⟩
    exact ⟨a - 1, by omega⟩
  have h := riemannZeta_neg_nat_eq_bernoulli j
  rw [hj.neg_one_pow] at h
  have e : (1 : ℂ) - ((j + 1 : ℕ) : ℂ) = -(j : ℂ) := by push_cast; ring
  rw [e, h]
  push_cast
  ring

/-- **Every Eisenstein coefficient is a ζ-value**: for even `k ≥ 4` and `n ≥ 1`, the
`qⁿ`-coefficient of `E_k` is `(2/ζ(1 − k)) σ_{k−1}(n)`. -/
theorem E_coeff_eq_two_div_zeta {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (E hk)).coeff n = 2 / riemannZeta (1 - k) * (σ (k - 1) n : ℂ) := by
  rw [E_qExpansion_coeff hk hk2]
  simp only [hn, ↓reduceIte]
  rw [zeta_one_sub_of_even (by omega) hk2, div_div_eq_mul_div, div_neg]

/-- The first coefficient: `2/ζ(1 − k)`. -/
theorem E_coeff_one_eq_two_div_zeta {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    (qExpansion 1 (E hk)).coeff 1 = 2 / riemannZeta (1 - k) := by
  rw [E_coeff_eq_two_div_zeta hk hk2 one_ne_zero, ArithmeticFunction.sigma_one, Nat.cast_one,
    mul_one]

/-- **`m(4)` is the first coefficient of `E₄`**: `240 = 2/ζ(−3)`. -/
theorem m_four_eq_E₄_coeff_one : (m 4 : ℂ) = (qExpansion 1 E₄).coeff 1 := by
  rw [E₄, E_coeff_one_eq_two_div_zeta _ ⟨2, rfl⟩, m_four_eq]
  norm_num

/-- **`m(4)` counts the roots of `E₈`**: `r_{E₈}(2) = 240`. -/
theorem m_four_eq_roots_E₈ :
    m 4 = (TauCeti.IntegralLattice.typeE₈RootLattice.representationNumber 2 : ℤ) := by
  have h := TauCeti.IntegralLattice.representationNumber_typeE₈RootLattice_two_mul
    (m := 1) one_ne_zero
  rw [Nat.cast_one, mul_one] at h
  rw [h, ArithmeticFunction.sigma_one, m_four]
  norm_num

end TauTrack.S73.ZetaBridge
