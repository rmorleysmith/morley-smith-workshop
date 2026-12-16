import TauTrack.CentralValue32.Eta32Fricke
import TauTrack.CentralValue32.TunnellConstant
import TauTrack.GrossZagier.TunnellClassesHurwitzGlue
import TauTrack.GrossZagier.TunnellClassesWitness

/-!
# Tunnell's theorem for every squarefree `n`: `L(E_n, 1) = c(n)² ϖ / (κ(n) √n)`

For a squarefree `n ≥ 1`, let `E_n : y² = x³ − n²x` (`congruentCurve n`), `ϖ` the lemniscate
constant, and

* `c(n) = (tunnellSeries 1).coeff n`, `κ(n) = 4` for odd `n`: `η(8z)η(16z)θ(2z) = Σ a(n) qⁿ`,
  `2a(n) = 2#{x² + 2y² + 32z² = n} − #{x² + 2y² + 8z² = n}`;
* `c(n) = (tunnellSeries 2).coeff (n/2)`, `κ(n) = 2` for even `n`: `η(8z)η(16z)θ(4z) = Σ b(m) qᵐ`,
  `2b(m) = 2#{x² + 4y² + 32z² = m} − #{x² + 4y² + 8z² = m}`.

**`L_congruentCurve_one_eq_tunnellCoeff`**: every analytic continuation `F` of `L(E_n, s)` to a set
containing `1` has `F 1 = c(n)² ϖ / (κ(n) √n)`. This is Tunnell's theorem (1983) with its constant,
class by class:

| `n mod 8` | twist | `c(n)` | `L(E_n, 1)` |
|---|---|---|---|
| `1` | `f₃₂ ⊗ χ_{−4n}` | `a(n)` | `a(n)² ϖ/(4√n)` (Hurwitz glue, `TunnellClassesHurwitzGlue`) |
| `2` | `f₃₂ ⊗ χ_{−8m}`, `n = 2m` | `b(m)` | `b(m)² ϖ/(2√n)` (Hurwitz glue) |
| `3` | `f₃₂ ⊗ χ_{−n}` | `a(n)` | `a(n)² ϖ/(4√n)` (`TunnellConstant`) |
| `5` | `f₃₂ ⊗ χ_n` | `0` | `0`: root number `χ_n(−32) = −1` |
| `6` | `g ⊗ χ_{−m}`, `g = f₃₂ ⊗ χ₈` | `0` | `0`: root number `χ_{−m}(−64) = −1` |
| `7` | `f₃₂ ⊗ χ_{−n}` | `0` | `0`: root number `χ_{−n}(−32) = −1` |

In the classes `5, 6, 7` both sides vanish for separate reasons: `c(n) = 0` by a congruence
(`x² + 2y²` misses `5, 7 (mod 8)` and `x² + 4y²` misses `3 (mod 4)`), and `L(E_n, 1) = 0` by the sign
of the functional equation (Birch's twisting lemma, `TwistFrickeLevel.lean`).

* **Goal A** (`L_congruentCurve_one_mod8_eq_1`, `L_congruentCurve_two_mul_one`): the curve form of
  the classes `1` and `2`.
* **Goal B** (`L_congruentCurve_one_eq_tunnellCoeff`): the formula for every squarefree `n`;
  `L_congruentCurve_one_eq_zero_of_mod8` for the classes `5, 6, 7`.
* **Goal C** (`tunnell_congruent_number_iff_of_rankClause_all`, `..._ternary_odd`,
  `..._ternary_even`): Tunnell's criterion for every squarefree `n`, from the rank clause of BSD;
  `isCongruentNumber_of_rankClause_of_mod8` (every squarefree `n ≡ 5, 6, 7 (mod 8)` is congruent
  under the rank clause); `L_congruentCurve_one_ne_zero_of_tunnellCoeff_ne_zero` (unconditional).
* **Goal D** (`L_congruentCurve_one_one`, `L_congruentCurve_two_one`, `L_congruentCurve_ten_one`,
  `L_congruentCurve_17_one`, `L_congruentCurve_41_one_eq_zero`,
  `L_congruentCurve_five_six_seven_one_eq_zero`): `L(E₁, 1) = ϖ/4`, `L(E₂, 1) = ϖ/(2√2)`,
  `L(E₁₀, 1) = 2ϖ/√10`, `L(E₁₇, 1) = 4ϖ/√17`, `L(E₄₁, 1) = 0`, `L(E₅, 1) = L(E₆, 1) = L(E₇, 1) = 0`,
  all unconditional.
-/

open Complex ModularForm UpperHalfPlane CongruenceSubgroup WeierstrassCurve TauCeti PowerSeries
  Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauTrack.CentralValue32

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.GrossZagier.TunnellQuaternions (eta32FormGamma0 coe_eta32FormGamma0)
open TauTrack.GrossZagier.TunnellClasses (tunnell_central_value_mod8_eq_1
  tunnell_central_value_even L_twistChiD_neg_four_one coeff_tunnellSeries_one_one
  coeff_tunnellSeries_two_one)
open TauTrack.S75.TwistFricke (chiD chiD_neg_two chiD_neg_two_of_neg coprime_two_natAbs
  isFundamentalDiscr_neg apply_mul_self_of_isQuadratic)
open TauTrack.S54 (eta32Series)
open TauTrack.S56 (E32Q modularity_32a)
open TauTrack.Siegel.Tunnell (tunnellSeries two_mul_coeff_tunnellSeries
  coeff_tunnellSeries_eq_zero_iff)
open TauCeti.Multiquadratic
open TauCeti.Real

/-! ### Fundamental discriminants -/

/-- `−4n` is a fundamental discriminant for squarefree `n ≡ 1, 2 (mod 4)`. -/
theorem isFundamentalDiscr_neg_four_mul {n : ℕ} (hsq : Squarefree n)
    (hn : n % 4 = 1 ∨ n % 4 = 2) : Int.IsFundamentalDiscr (-4 * (n : ℤ)) := by
  rw [Int.isFundamentalDiscr_iff_squarefree]
  refine Or.inr ⟨by omega, ?_, by omega⟩
  rw [show -4 * (n : ℤ) / 4 = -(n : ℤ) by omega]
  exact (Int.squarefree_natCast.mpr hsq).neg

/-- `n` is a fundamental discriminant for squarefree `n ≡ 1 (mod 4)`. -/
theorem isFundamentalDiscr_natCast {n : ℕ} (hsq : Squarefree n) (hn : n % 4 = 1) :
    Int.IsFundamentalDiscr (n : ℤ) :=
  Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨by omega, Int.squarefree_natCast.mpr hsq⟩)

theorem not_four_dvd_of_squarefree {n : ℕ} (hsq : Squarefree n) : n % 4 ≠ 0 := by
  intro h
  have h22 : 2 * 2 ∣ n := Nat.dvd_of_mod_eq_zero h
  exact Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hsq 2 h22))

/-- Every squarefree `n ≥ 1` has a fundamental discriminant `D ∈ {−n, −4n}` attached to `E_n`. -/
theorem exists_isFundamentalDiscr_congruentCurve {n : ℕ} (hsq : Squarefree n) :
    ∃ D : ℤ, Int.IsFundamentalDiscr D ∧ (D = -n ∨ D = n ∨ D = -4 * n) := by
  have h4 := not_four_dvd_of_squarefree hsq
  by_cases h3 : n % 4 = 3
  · exact ⟨_, isFundamentalDiscr_neg h3 hsq, Or.inl rfl⟩
  · exact ⟨_, isFundamentalDiscr_neg_four_mul hsq (by omega), Or.inr (Or.inr rfl)⟩

/-- **`L(E_n, s)` is entire**, for every squarefree `n ≥ 1`. -/
theorem exists_isContinuationOn_univ_congruentCurve_of_squarefree {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F Set.univ := by
  obtain ⟨D, hD, hDn⟩ := exists_isFundamentalDiscr_congruentCurve hsq
  exact exists_isContinuationOn_univ_congruentCurve_of_chiD hn hsq hD hDn

/-! ### Goal A: the classes `n ≡ 1 (mod 8)` and `n = 2m`, `m ≡ 1 (mod 4)` -/

/-- **Tunnell's formula for `E_n`, `n ≡ 1 (mod 8)`**: every continuation `F` of `L(E_n, s)` to a set
containing `1` has `F 1 = a(n)² ϖ/(4√n)`. -/
theorem L_congruentCurve_one_mod8_eq_1 {n : ℕ} (hsq : Squarefree n) (hn8 : n % 8 = 1)
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
      ((lemniscateConstant / (4 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
  have hn : 0 < n := by omega
  have hD : Int.IsFundamentalDiscr (-(4 * n : ℤ)) := by
    rw [show -(4 * (n : ℤ)) = -4 * n by ring]
    exact isFundamentalDiscr_neg_four_mul hsq (Or.inl (by omega))
  have : NeZero (-(4 * n : ℤ)).natAbs := hD.neZero_natAbs
  rw [eqOn_L_twistChiD_congruentCurve hn hsq hD (Or.inr (Or.inr (by ring))) hF h₁]
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · exact tunnell_central_value_mod8_eq_1 hn8 h1 hD
  · obtain rfl : n = 1 := by omega
    rw [L_twistChiD_neg_four_one rfl hD, coeff_tunnellSeries_one_one]
    norm_num

/-- **Tunnell's formula for `E_{2m}`, `m ≡ 1 (mod 4)`**: every continuation `F` of `L(E_{2m}, s)` to a
set containing `1` has `F 1 = b(m)² ϖ/(2√(2m))`. -/
theorem L_congruentCurve_two_mul_one {m : ℕ} (hsq : Squarefree (2 * m)) (hm : m % 4 = 1)
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve (2 * m)).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = (((tunnellSeries 2).coeff m : ℤ) : ℂ) ^ 2 *
      ((lemniscateConstant / (2 * Real.sqrt (2 * m : ℝ)) : ℝ) : ℂ) := by
  have hn : 0 < 2 * m := by omega
  have hD : Int.IsFundamentalDiscr (-(8 * m : ℤ)) := by
    rw [show -(8 * (m : ℤ)) = -4 * ((2 * m : ℕ) : ℤ) by push_cast; ring]
    exact isFundamentalDiscr_neg_four_mul hsq (Or.inr (by omega))
  have : NeZero (-(8 * m : ℤ)).natAbs := hD.neZero_natAbs
  rw [eqOn_L_twistChiD_congruentCurve hn hsq hD (Or.inr (Or.inr (by push_cast; ring))) hF h₁]
  exact tunnell_central_value_even hm hD

/-! ### The root numbers of the classes `5, 6, 7` -/

theorem twistChiD_eq_twistForm {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    twistChiD N hD f = FrickeLevel.twistForm f (chiD hD) := rfl

/-- `χ_D(2)² = 1` for odd `D`. -/
theorem chiD_two_mul_self {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : Odd D) :
    chiD hD 2 * chiD hD 2 = 1 := by
  have h := apply_mul_self_of_isQuadratic (fundamentalDiscriminantCharCast_isQuadratic hD)
    (ZMod.unitOfCoprime 2 (coprime_two_natAbs hodd))
  simpa using h

/-- **The classes `5` and `7`**: for odd fundamental `D` with `χ_D(−2) = −1`, the twist `f₃₂ ⊗ χ_D`
has root number `χ_D(−32) = −1`, so `L(f₃₂ ⊗ χ_D, 1) = 0`. -/
theorem L_twistChiD_eta32_one_eq_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : Odd D)
    [NeZero D.natAbs] (h : chiD hD (-2) = -1) :
    ModularForm.L two_pos (twistChiD 32 hD eta32FormGamma0) 1 = 0 := by
  have hcop : Nat.Coprime 32 D.natAbs := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
    exact Nat.Coprime.pow_left 5 (coprime_two_natAbs hodd)
  rw [twistChiD_eq_twistForm]
  refine FrickeLevel.L_twistForm_one_eq_zero eta32FormGamma0 (c₀ := -32)
    (fun z ↦ by simp only [coe_eta32FormGamma0]; exact eta32Form_frickeGL_smul z)
    (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) hcop ?_
  have h2 := chiD_two_mul_self hD hodd
  have e : (-((32 : ℕ) : ZMod D.natAbs)) = (-2) * (2 * 2) * (2 * 2) := by push_cast; ring
  simp only [e, map_mul, h2, h]
  norm_num

/-- **The class `6`**: for odd negative fundamental `D`, the twist `g ⊗ χ_D` of `g = f₃₂ ⊗ χ₈` has
root number `χ_D(−64) = χ_D(−1) = −1`, so `L(g ⊗ χ_D, 1) = 0`. -/
theorem L_twist_gForm_one_eq_zero {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hodd : Odd D)
    (hneg : D < 0) [NeZero D.natAbs] :
    ModularForm.L two_pos (FrickeLevel.twistForm gForm (chiD hD)) 1 = 0 := by
  have hcop : Nat.Coprime 64 D.natAbs := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
    exact Nat.Coprime.pow_left 6 (coprime_two_natAbs hodd)
  refine FrickeLevel.L_twistForm_one_eq_zero gForm (c₀ := -64) gForm_frickeGL_smul
    (isPrimitive_fundamentalDiscriminantCharCast hD)
    (fundamentalDiscriminantCharCast_isQuadratic hD) hcop ?_
  have h2 := chiD_two_mul_self hD hodd
  have hm1 : chiD hD (-1) = -1 := by
    simp only [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one,
      Int.sign_eq_neg_one_of_neg hneg]
    norm_num
  have e : (-((64 : ℕ) : ZMod D.natAbs)) = (-1) * (2 * 2) * (2 * 2) * (2 * 2) := by
    push_cast; ring
  simp only [e, map_mul, h2, hm1]
  norm_num

/-! ### The class `6`: `E_{2m}` is the twist of `g` by `χ_{−m}` -/

theorem chi8_natCast_sq_of_odd {p : ℕ} (hp : p % 2 = 1) : ZMod.χ₈ (p : ZMod 8) ^ 2 = 1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> omega

/-- **`a_k(E_{2m}) = χ_{−m}(k) χ₈(k) a_k(E₁)`** for squarefree `2m`, `−m` fundamental. -/
theorem congruentCurve_two_mul_LFunction_eq {m : ℕ} (hsq : Squarefree (2 * m))
    (hD : Int.IsFundamentalDiscr (-(m : ℤ))) (k : ℕ) :
    (congruentCurve (2 * m)).LFunction k =
      fundamentalDiscriminantChar (-(m : ℤ)) hD (k : ZMod (-(m : ℤ)).natAbs) *
        ZMod.χ₈ (k : ZMod 8) * E32Q.LFunction k := by
  have hn : 0 < 2 * m := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hsq; exact not_squarefree_zero hsq
  have hnotdvd : ∀ p, p.Prime → p ≠ 2 → ¬ p ∣ 2 * m → ¬ p ∣ m := fun p _ _ hpn h ↦
    hpn (Dvd.dvd.mul_left h 2)
  have hleg : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      fundamentalDiscriminantChar (-(m : ℤ)) hD (p : ZMod (-(m : ℤ)).natAbs) =
        legendreSym p (-(m : ℤ)) := fun p _ hp2 ↦ by
    simpa using fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp2
  refine congruentCurve_LFunction_eq_of_twist hn hsq
    (fun k ↦ fundamentalDiscriminantChar (-(m : ℤ)) hD (k : ZMod (-(m : ℤ)).natAbs) *
      ZMod.χ₈ (k : ZMod 8)) (by simp) (fun a b ↦ by simp only [Nat.cast_mul, map_mul]; ring)
    ?_ ?_ ?_ k
  · intro p hp hp2 hpn
    have hpm : p ∣ m :=
      ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left hpn
    have h0 : fundamentalDiscriminantChar (-(m : ℤ)) hD (p : ZMod (-(m : ℤ)).natAbs) = 0 := by
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      have hpD : p ∣ (-(m : ℤ)).natAbs := by simpa using hpm
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hpD)
    simp only [h0, zero_mul]
  · intro p hp hp2 hpn
    have : Fact p.Prime := ⟨hp⟩
    have hm0 : ((-(m : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      exact neg_ne_zero.mpr (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnotdvd p hp hp2 hpn)
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    rw [mul_pow, hleg p hp2, legendreSym.sq_one p hm0, chi8_natCast_sq_of_odd hodd, one_mul]
  · intro p hpF hp4 hpn
    have hp2 : p ≠ 2 := by omega
    rw [hleg p hp2, show -(((2 * m : ℕ) : ℤ)) = 2 * (-(m : ℤ)) by push_cast; ring,
      legendreSym.mul, legendreSym.at_two hp2]
    ring

/-- **The `q`-expansion of `g ⊗ χ_{−m}` is the `L`-series of `E_{2m}`.** -/
theorem qExpansion_twist_gForm_eq_congruentCurve {m : ℕ} (hsq : Squarefree (2 * m))
    (hD : Int.IsFundamentalDiscr (-(m : ℤ))) [NeZero (-(m : ℤ)).natAbs] (k : ℕ) :
    (qExpansion 1 (FrickeLevel.twistForm gForm (chiD hD))).coeff k =
      ((congruentCurve (2 * m)).LFunction k : ℂ) := by
  rw [FrickeLevel.qExpansion_twistForm_coeff, qExpansion_gForm_coeff,
    congruentCurve_two_mul_LFunction_eq hsq hD k, modularity_32a]
  simp only [chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  ring

/-! ### Goal B: the classes `5, 6, 7` and the formula for every squarefree `n` -/

/-- **`L(E_n, 1) = 0` for squarefree `n ≡ 5, 6, 7 (mod 8)`**: every continuation `F` of `L(E_n, s)` to
a set containing `1` has `F 1 = 0`, by the sign of the functional equation. -/
theorem L_congruentCurve_one_eq_zero_of_mod8 {n : ℕ} (hsq : Squarefree n)
    (hn8 : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 = 0 := by
  have hn : 0 < n := by omega
  rcases hn8 with h5 | h6 | h7
  · have hD := isFundamentalDiscr_natCast hsq (by omega)
    have : NeZero (n : ℤ).natAbs := hD.neZero_natAbs
    have hodd : Odd (n : ℤ) := by rw [Int.odd_natCast, Nat.odd_iff]; omega
    rw [eqOn_L_twistChiD_congruentCurve hn hsq hD (Or.inr (Or.inl rfl)) hF h₁]
    refine L_twistChiD_eta32_one_eq_zero hD hodd ?_
    rw [chiD_neg_two, Int.sign_eq_one_of_pos (by omega), ZMod.χ₈_int_eq_if_mod_eight]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hm4 : m % 4 = 3 := by omega
    have hD := isFundamentalDiscr_neg hm4 hsq.of_mul_right
    have : NeZero (-(m : ℤ)).natAbs := hD.neZero_natAbs
    have hodd : Odd (-(m : ℤ)) := by rw [odd_neg, Int.odd_natCast, Nat.odd_iff]; omega
    rw [eqOn_L_of_qExpansion (FrickeLevel.twistForm gForm (chiD hD)) _
      (qExpansion_twist_gForm_eq_congruentCurve hsq hD) hF h₁]
    exact L_twist_gForm_one_eq_zero hD hodd (by omega)
  · have hD := isFundamentalDiscr_neg (t := n) (by omega) hsq
    have : NeZero (-(n : ℤ)).natAbs := hD.neZero_natAbs
    have hodd : Odd (-(n : ℤ)) := by rw [odd_neg, Int.odd_natCast, Nat.odd_iff]; omega
    rw [eqOn_L_twistChiD_congruentCurve hn hsq hD (Or.inl rfl) hF h₁]
    refine L_twistChiD_eta32_one_eq_zero hD hodd ?_
    rw [chiD_neg_two_of_neg hD (by omega), ite_eq_left h7]

theorem finsum_mem_one_eq_zero {S : Set (ℤ × ℤ × ℤ)} (h : ∀ v ∈ S, False) :
    ∑ᶠ v ∈ S, (1 : ℤ) = 0 := by
  rw [Set.eq_empty_of_forall_notMem h, finsum_mem_empty]

/-- **`a(n) = 0` for `n ≡ 5, 7 (mod 8)`**: `x² + 2y²` misses `5` and `7` modulo `8`. -/
theorem coeff_tunnellSeries_one_eq_zero_of_mod8 {n : ℕ} (hn8 : n % 8 = 5 ∨ n % 8 = 7) :
    (tunnellSeries 1).coeff n = 0 := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have hn : (n : ZMod 8) = 5 ∨ (n : ZMod 8) = 7 := by
    rw [← ZMod.natCast_mod n 8]
    rcases hn8 with h | h <;> rw [h] <;> [left; right] <;> rfl
  have key : ∀ x y z : ZMod 8, x ^ 2 + 2 * 1 * y ^ 2 + 8 * z ^ 2 ≠ 5 ∧
      x ^ 2 + 2 * 1 * y ^ 2 + 8 * z ^ 2 ≠ 7 ∧ x ^ 2 + 2 * 1 * y ^ 2 + 32 * z ^ 2 ≠ 5 ∧
      x ^ 2 + 2 * 1 * y ^ 2 + 32 * z ^ 2 ≠ 7 := by decide
  rw [coeff_tunnellSeries_eq_zero_iff 1 hodd, finsum_mem_one_eq_zero, finsum_mem_one_eq_zero,
    mul_zero]
  all_goals
    rintro ⟨x, y, z⟩ h
    simp only [Set.mem_ofPred_eq] at h
    have h' := congrArg (Int.cast : ℤ → ZMod 8) h
    push_cast at h'
    have k := key x y z
    rcases hn with h5 | h7
    · rw [h5] at h'
      tauto
    · rw [h7] at h'
      tauto

/-- **`b(m) = 0` for `m ≡ 3 (mod 4)`**: `x² + 4y²` misses `3` modulo `4`. -/
theorem coeff_tunnellSeries_two_eq_zero_of_mod4 {m : ℕ} (hm : m % 4 = 3) :
    (tunnellSeries 2).coeff m = 0 := by
  have hodd : Odd m := ⟨m / 2, by omega⟩
  have hm' : (m : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod m 4, hm]
    rfl
  have key : ∀ x y z : ZMod 4, x ^ 2 + 2 * 2 * y ^ 2 + 8 * z ^ 2 ≠ 3 ∧
      x ^ 2 + 2 * 2 * y ^ 2 + 32 * z ^ 2 ≠ 3 := by decide
  rw [coeff_tunnellSeries_eq_zero_iff 2 hodd, finsum_mem_one_eq_zero, finsum_mem_one_eq_zero,
    mul_zero]
  all_goals
    rintro ⟨x, y, z⟩ h
    simp only [Set.mem_ofPred_eq] at h
    have h' := congrArg (Int.cast : ℤ → ZMod 4) h
    push_cast at h'
    rw [hm'] at h'
    have k := key x y z
    tauto

/-- **Tunnell's coefficient of `n`**: `a(n)` for odd `n`, `b(n/2)` for even `n`. -/
noncomputable def tunnellCoeff (n : ℕ) : ℤ :=
  if n % 2 = 1 then (tunnellSeries 1).coeff n else (tunnellSeries 2).coeff (n / 2)

/-- `κ(n) = 4` for odd `n`, `2` for even `n`. -/
noncomputable def tunnellKappa (n : ℕ) : ℝ := if n % 2 = 1 then 4 else 2

theorem tunnellKappa_pos (n : ℕ) : 0 < tunnellKappa n := by
  unfold tunnellKappa
  split_ifs <;> norm_num

/-- **`c(n) = 0` for squarefree `n ≡ 5, 6, 7 (mod 8)`.** -/
theorem tunnellCoeff_eq_zero_of_mod8 {n : ℕ} (hn8 : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) :
    tunnellCoeff n = 0 := by
  unfold tunnellCoeff
  rcases hn8 with h | h | h
  · rw [ite_eq_left (by omega)]
    exact coeff_tunnellSeries_one_eq_zero_of_mod8 (Or.inl h)
  · rw [ite_eq_right (by omega)]
    exact coeff_tunnellSeries_two_eq_zero_of_mod4 (by omega)
  · rw [ite_eq_left (by omega)]
    exact coeff_tunnellSeries_one_eq_zero_of_mod8 (Or.inr h)

/-- **Tunnell's theorem with its constant, for every squarefree `n ≥ 1`**: every continuation `F` of
`L(E_n, s)` to a set containing `1` has `F 1 = c(n)² ϖ / (κ(n) √n)`. -/
theorem L_congruentCurve_one_eq_tunnellCoeff {n : ℕ} (hn : 0 < n) (hsq : Squarefree n)
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((tunnellCoeff n : ℤ) : ℂ) ^ 2 *
      ((lemniscateConstant / (tunnellKappa n * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
  have h4 := not_four_dvd_of_squarefree hsq
  have hcases : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
    omega
  rcases hcases with h | h | h | h | h | h
  · rw [tunnellCoeff, tunnellKappa, ite_eq_left (by omega), ite_eq_left (by omega)]
    exact L_congruentCurve_one_mod8_eq_1 hsq h hF h₁
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [tunnellCoeff, tunnellKappa, ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.mul_div_cancel_left m two_pos, L_congruentCurve_two_mul_one hsq (by omega) hF h₁]
    push_cast
    rfl
  · rw [tunnellCoeff, tunnellKappa, ite_eq_left (by omega), ite_eq_left (by omega)]
    exact L_congruentCurve_one hsq h hF h₁
  all_goals
    rw [L_congruentCurve_one_eq_zero_of_mod8 hsq (by omega) hF h₁,
      tunnellCoeff_eq_zero_of_mod8 (by omega)]
    simp

/-! ### Goal C: Tunnell's criterion for every squarefree `n` -/

/-- **`L(E_n, 1) = 0 ↔ c(n) = 0`** for every squarefree `n ≥ 1`, unconditionally. -/
theorem L_congruentCurve_one_eq_zero_iff_tunnellCoeff {n : ℕ} (hn : 0 < n) (hsq : Squarefree n)
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 = 0 ↔ tunnellCoeff n = 0 := by
  rw [L_congruentCurve_one_eq_tunnellCoeff hn hsq hF h₁]
  have hpos : 0 < lemniscateConstant / (tunnellKappa n * Real.sqrt (n : ℝ)) :=
    div_pos lemniscateConstant_pos
      (mul_pos (tunnellKappa_pos n) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)))
  have hne : (((lemniscateConstant / (tunnellKappa n * Real.sqrt (n : ℝ)) : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [mul_eq_zero, or_iff_left hne, pow_eq_zero_iff two_ne_zero, Int.cast_eq_zero]

/-- **Unconditional half**: `c(n) ≠ 0 → L(E_n, 1) ≠ 0`. -/
theorem L_congruentCurve_one_ne_zero_of_tunnellCoeff_ne_zero {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) (hc : tunnellCoeff n ≠ 0) {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 ≠ 0 :=
  fun h ↦ hc ((L_congruentCurve_one_eq_zero_iff_tunnellCoeff hn hsq hF h₁).mp h)

/-- **Tunnell's theorem (1983) for every squarefree `n`, from the rank clause of BSD**:
`n` is congruent iff `c(n) = 0`. -/
theorem tunnell_congruent_number_iff_of_rankClause_all {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n)
    (hrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point) :
    IsCongruentNumber n ↔ tunnellCoeff n = 0 := by
  obtain ⟨F, hF⟩ := exists_isContinuationOn_univ_congruentCurve_of_squarefree hn hsq
  have h1 : (1 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ 1
  have hrank0_iff : Module.finrank ℤ (congruentCurve n).toAffine.Point = 0 ↔ F 1 ≠ 0 := by
    rw [← Nat.cast_eq_zero (R := ℕ∞), ← hrank hF h1,
      (hF.analyticOnNhd 1 h1).analyticOrderAt_eq_zero]
  rw [isCongruentNumber_iff_finrank_ne_zero hn, ne_eq, hrank0_iff, not_not,
    L_congruentCurve_one_eq_zero_iff_tunnellCoeff hn hsq hF h1]

/-- **Every squarefree `n ≡ 5, 6, 7 (mod 8)` is congruent, under the rank clause of BSD.** -/
theorem isCongruentNumber_of_rankClause_of_mod8 {n : ℕ} (hsq : Squarefree n)
    (hn8 : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)
    (hrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point) :
    IsCongruentNumber n :=
  (tunnell_congruent_number_iff_of_rankClause_all (by omega) hsq hrank).mpr
    (tunnellCoeff_eq_zero_of_mod8 hn8)

/-- **Tunnell's ternary criterion, odd `n`**: under the rank clause, a squarefree odd `n` is congruent
iff `#{x² + 2y² + 8z² = n} = 2 #{x² + 2y² + 32z² = n}`. -/
theorem tunnell_congruent_number_iff_ternary_odd {n : ℕ} (hsq : Squarefree n) (hodd : Odd n)
    (hrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point) :
    IsCongruentNumber n ↔
      (∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * (1 : ℕ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n},
        (1 : ℤ)) =
        2 * ∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * (1 : ℕ) * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n},
          (1 : ℤ) := by
  have hn : 0 < n := hodd.pos
  have hc : tunnellCoeff n = (tunnellSeries 1).coeff n := by
    rw [tunnellCoeff, ite_eq_left (Nat.odd_iff.mp hodd)]
  rw [tunnell_congruent_number_iff_of_rankClause_all hn hsq hrank, hc,
    coeff_tunnellSeries_eq_zero_iff 1 hodd]

/-- **Tunnell's ternary criterion, even `n = 2m`**: under the rank clause, a squarefree `2m` is
congruent iff `#{x² + 4y² + 8z² = m} = 2 #{x² + 4y² + 32z² = m}`. -/
theorem tunnell_congruent_number_iff_ternary_even {m : ℕ} (hsq : Squarefree (2 * m))
    (hrank : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve (2 * m)).LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve (2 * m)).toAffine.Point) :
    IsCongruentNumber (2 * m) ↔
      (∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * (2 : ℕ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = m},
        (1 : ℤ)) =
        2 * ∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * (2 : ℕ) * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = m},
          (1 : ℤ) := by
  have hm : Odd m := odd_of_squarefree_two_mul hsq
  have hn : 0 < 2 * m := by have := hm.pos; omega
  have hc : tunnellCoeff (2 * m) = (tunnellSeries 2).coeff m := by
    rw [tunnellCoeff, ite_eq_right (by omega), Nat.mul_div_cancel_left m two_pos]
  rw [tunnell_congruent_number_iff_of_rankClause_all hn hsq hrank, hc,
    coeff_tunnellSeries_eq_zero_iff 2 hm]

/-! ### Goal D: unconditional values in the classes `1` and `2` -/

/-- The representation count `Σᶠ_{v ∈ S} 1` of `x² + b y² + c z² = n` as the card of a filtered box. -/
theorem finsum_ternary_eq_card {b c : ℤ} {n Bx By Bz : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hx : (n : ℤ) < ((Bx : ℤ) + 1) ^ 2) (hy : (n : ℤ) < b * ((By : ℤ) + 1) ^ 2)
    (hz : (n : ℤ) < c * ((Bz : ℤ) + 1) ^ 2) :
    (∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}, (1 : ℤ)) =
      (((Finset.Icc (-(Bx : ℤ)) Bx ×ˢ Finset.Icc (-(By : ℤ)) By ×ˢ
        Finset.Icc (-(Bz : ℤ)) Bz).filter
          (fun v : ℤ × ℤ × ℤ ↦ v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n)).card : ℤ) := by
  have hset : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n} =
      ↑((Finset.Icc (-(Bx : ℤ)) Bx ×ˢ Finset.Icc (-(By : ℤ)) By ×ˢ
        Finset.Icc (-(Bz : ℤ)) Bz).filter
          (fun v : ℤ × ℤ × ℤ ↦ v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n)) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun hsum ↦ ⟨?_, hsum⟩, fun h ↦ h.2⟩
    have hx2 : x ^ 2 < ((Bx : ℤ) + 1) ^ 2 := by
      nlinarith [sq_nonneg y, sq_nonneg z, mul_nonneg hb.le (sq_nonneg y),
        mul_nonneg hc.le (sq_nonneg z)]
    have hy2 : y ^ 2 < ((By : ℤ) + 1) ^ 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith [sq_nonneg x, mul_nonneg hc.le (sq_nonneg z), mul_le_mul_of_nonneg_left hcon hb.le]
    have hz2 : z ^ 2 < ((Bz : ℤ) + 1) ^ 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith [sq_nonneg x, mul_nonneg hb.le (sq_nonneg y), mul_le_mul_of_nonneg_left hcon hc.le]
    exact ⟨⟨by nlinarith [sq_nonneg (x + Bx + 1)], by nlinarith [sq_nonneg (x - Bx - 1)]⟩,
      ⟨by nlinarith [sq_nonneg (y + By + 1)], by nlinarith [sq_nonneg (y - By - 1)]⟩,
      ⟨by nlinarith [sq_nonneg (z + Bz + 1)], by nlinarith [sq_nonneg (z - Bz - 1)]⟩⟩
  rw [hset, finsum_mem_coe_finset, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `b(5) = 2`: `#{x² + 4y² + 8z² = 5} = 4`, `#{x² + 4y² + 32z² = 5} = 4`. -/
theorem coeff_tunnellSeries_two_five : (tunnellSeries 2).coeff 5 = 2 := by
  have h := two_mul_coeff_tunnellSeries 2 (n := 5) ⟨2, rfl⟩
  rw [finsum_ternary_eq_card (Bx := 2) (By := 1) (Bz := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    finsum_ternary_eq_card (Bx := 2) (By := 1) (Bz := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)] at h
  have h32 : ((Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) ×ˢ Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) ×ˢ
      Finset.Icc (-((0 : ℕ) : ℤ)) (0 : ℕ)).filter (fun v : ℤ × ℤ × ℤ ↦
        v.1 ^ 2 + 2 * ((2 : ℕ) : ℤ) * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = ((5 : ℕ) : ℤ))).card = 4 := by
    decide
  have h8 : ((Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) ×ˢ Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) ×ˢ
      Finset.Icc (-((0 : ℕ) : ℤ)) (0 : ℕ)).filter (fun v : ℤ × ℤ × ℤ ↦
        v.1 ^ 2 + 2 * ((2 : ℕ) : ℤ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = ((5 : ℕ) : ℤ))).card = 4 := by
    decide
  rw [h32, h8] at h
  push_cast at h
  linarith

/-- `a(17) = −4`: `#{x² + 2y² + 8z² = 17} = 16`, `#{x² + 2y² + 32z² = 17} = 4`. -/
theorem coeff_tunnellSeries_one_seventeen : (tunnellSeries 1).coeff 17 = -4 := by
  have h := two_mul_coeff_tunnellSeries 1 (n := 17) ⟨8, rfl⟩
  rw [finsum_ternary_eq_card (Bx := 4) (By := 2) (Bz := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    finsum_ternary_eq_card (Bx := 4) (By := 2) (Bz := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)] at h
  have h32 : ((Finset.Icc (-((4 : ℕ) : ℤ)) (4 : ℕ) ×ˢ Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) ×ˢ
      Finset.Icc (-((0 : ℕ) : ℤ)) (0 : ℕ)).filter (fun v : ℤ × ℤ × ℤ ↦
        v.1 ^ 2 + 2 * ((1 : ℕ) : ℤ) * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = ((17 : ℕ) : ℤ))).card = 4 := by
    decide
  have h8 : ((Finset.Icc (-((4 : ℕ) : ℤ)) (4 : ℕ) ×ˢ Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) ×ˢ
      Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).filter (fun v : ℤ × ℤ × ℤ ↦
        v.1 ^ 2 + 2 * ((1 : ℕ) : ℤ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = ((17 : ℕ) : ℤ))).card = 16 := by
    decide
  rw [h32, h8] at h
  push_cast at h
  linarith

theorem squarefree_ten : Squarefree (10 : ℕ) := by
  rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.squarefree_mul (by decide)]
  exact ⟨Nat.prime_two.squarefree, Nat.prime_five.squarefree⟩

/-- **`L(E₂, 1) = ϖ/(2√2)`** for `E₂ : y² = x³ − 4x` (conductor `64`), unconditionally. -/
theorem L_congruentCurve_two_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 2).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((lemniscateConstant / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
  rw [L_congruentCurve_one_eq_tunnellCoeff two_pos Nat.prime_two.squarefree hF h₁, tunnellCoeff,
    tunnellKappa, ite_eq_right (by norm_num), ite_eq_right (by norm_num), show (2 : ℕ) / 2 = 1 from rfl,
    coeff_tunnellSeries_two_one]
  push_cast
  ring

/-- **`L(E₁₀, 1) = 2ϖ/√10`** (`b(5) = 2`), unconditionally. -/
theorem L_congruentCurve_ten_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 10).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((2 * lemniscateConstant / Real.sqrt 10) : ℝ) := by
  rw [L_congruentCurve_one_eq_tunnellCoeff (by norm_num) squarefree_ten hF h₁, tunnellCoeff,
    tunnellKappa, ite_eq_right (by norm_num), ite_eq_right (by norm_num), show (10 : ℕ) / 2 = 5 from rfl,
    coeff_tunnellSeries_two_five]
  have h10 : (Real.sqrt 10 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  push_cast
  field_simp

/-- **`L(E₁₇, 1) = 4ϖ/√17`** (`a(17) = −4`), unconditionally: `E₁₇(ℚ)` has analytic rank `0`. -/
theorem L_congruentCurve_17_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 17).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((4 * lemniscateConstant / Real.sqrt 17) : ℝ) := by
  rw [L_congruentCurve_one_eq_tunnellCoeff (by norm_num) (by decide : Nat.Prime 17).squarefree hF
    h₁, tunnellCoeff, tunnellKappa, ite_eq_left (by norm_num), ite_eq_left (by norm_num),
    coeff_tunnellSeries_one_seventeen]
  have h17 : (Real.sqrt 17 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  push_cast
  field_simp

/-- **`L(E₁, 1) = ϖ/4`** for `E₁ : y² = x³ − x` (`a(1) = 1`). -/
theorem L_congruentCurve_one_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 1).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ((lemniscateConstant / 4 : ℝ) : ℂ) := by
  rw [L_congruentCurve_one_eq_tunnellCoeff one_pos squarefree_one hF h₁, tunnellCoeff,
    tunnellKappa, ite_eq_left (by norm_num), ite_eq_left (by norm_num),
    coeff_tunnellSeries_one_one]
  norm_num

/-- `a(41) = 0`: `#{x² + 2y² + 8z² = 41} = 32 = 2 · 16 = 2 #{x² + 2y² + 32z² = 41}`. -/
theorem coeff_tunnellSeries_one_41 : (tunnellSeries 1).coeff 41 = 0 := by
  have h := two_mul_coeff_tunnellSeries 1 (n := 41) ⟨20, rfl⟩
  rw [finsum_ternary_eq_card (Bx := 6) (By := 4) (Bz := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    finsum_ternary_eq_card (Bx := 6) (By := 4) (Bz := 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)] at h
  have h32 : ((Finset.Icc (-((6 : ℕ) : ℤ)) (6 : ℕ) ×ˢ Finset.Icc (-((4 : ℕ) : ℤ)) (4 : ℕ) ×ˢ
      Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ)).filter (fun v : ℤ × ℤ × ℤ ↦
        v.1 ^ 2 + 2 * ((1 : ℕ) : ℤ) * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = ((41 : ℕ) : ℤ))).card = 16 := by
    decide
  have h8 : ((Finset.Icc (-((6 : ℕ) : ℤ)) (6 : ℕ) ×ˢ Finset.Icc (-((4 : ℕ) : ℤ)) (4 : ℕ) ×ˢ
      Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ)).filter (fun v : ℤ × ℤ × ℤ ↦
        v.1 ^ 2 + 2 * ((1 : ℕ) : ℤ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = ((41 : ℕ) : ℤ))).card = 32 := by
    decide
  rw [h32, h8] at h
  push_cast at h
  linarith

/-- **`L(E₄₁, 1) = 0`**, unconditionally (`a(41) = 0`); `41` is congruent, with the right triangle
`(40/3, 123/20, 881/60)`. -/
theorem L_congruentCurve_41_one_eq_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 41).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 = 0 :=
  (L_congruentCurve_one_eq_zero_iff_tunnellCoeff (by norm_num)
    (by decide : Nat.Prime 41).squarefree hF h₁).mpr (by
      rw [tunnellCoeff, ite_eq_left (by norm_num)]
      exact coeff_tunnellSeries_one_41)

theorem isCongruentNumber_41 : IsCongruentNumber 41 :=
  ⟨40 / 3, 123 / 20, 881 / 60, by norm_num, by norm_num⟩

/-- **`L(E₅, 1) = L(E₆, 1) = L(E₇, 1) = 0`**, unconditionally, by the root numbers. -/
theorem L_congruentCurve_five_six_seven_one_eq_zero {n : ℕ} (hn : n = 5 ∨ n = 6 ∨ n = 7)
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 = 0 := by
  have hsq : Squarefree n := by
    rcases hn with rfl | rfl | rfl
    · exact Nat.prime_five.squarefree
    · rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.squarefree_mul (by decide)]
      exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
    · exact (by decide : Nat.Prime 7).squarefree
  exact L_congruentCurve_one_eq_zero_of_mod8 hsq (by omega) hF h₁

end TauTrack.CentralValue32
