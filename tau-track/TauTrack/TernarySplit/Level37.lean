import TauTrack.TernarySplit.Glue37

/-!
# Level 37: genus-2 orbital sums from Gross's ternary counts

Applying `TernaryGlue.orbitalSum_eq` to the gluings of `TernarySplit/Glue37.lean` gives, for
every `D = −m < 0` (no restriction on `D`; `ε(n) = 1` if `37 ∣ n`, else `1/2`):

* `orbitalSum_gramA` … `orbitalSum_gramD`: **`S_X(−m) = ∑_{h² ∣ m} h·ε·R₁·R₂(m/h²)`** with
  `(R₁, R₂) = (R_SA, R_SA), (R_SA, R_SC), (R_SC, R_SC), (R_SC, R_SC)`.
* `orbitalSum_gramC_eq_gramD_of_ternary`: the corpus identity `orbitalRepSum_gramC_eq_gramD`
  (proved there by an explicit Klein-quadric isometry) **re-proved from the ternary data**: `gramC`
  and `gramD` glue to the same ternary pair `(S(R₂), S(R₃))`, `S(R₃) ≅ S(R₂)`.
* `orbitalBochererSum37a_eq_zero_of_ternary`: the corpus theorem `orbitalBochererSum37a_eq_zero`
  **re-proved as an instance of the bilinear vanishing principle**
  (`TernaryGlue.sum_sum_orbitalSum_eq_zero`): the `37a` Yoshida combination over the classes
  `{2, 3}` with weights `(1, −1)` is `∑ hε·(R_{S(R₂)} − R_{S(R₃)})²`, and Gross's ternary
  combination `R_{S(R₂)} − R_{S(R₃)}` vanishes because `R₃` is the conjugate of `R₂`.
* `orbitalBochererSum37b_eq`: **the `37b` orbital sum factors**:
  `∑_T y_{37b}(T)/ε(T) = ½·∑_{h² ∣ m} h·ε·(R_SA − R_SC)·(R_SA + 2R_SC)(m/h²)`,
  Gross's cusp combination for `37b` times the Eisenstein (genus) combination.
* `orbitalBochererSum37b_eq_of_fundamental`: at a fundamental discriminant `D`,
  **`∑_T y_{37b}(T)/ε(T) = ½·ε(|D|)·grossM(D)·(embA(D) + 2·embC(D))`**, with the corpus's
  embedding numbers `embA`, `embC` and Gross's `grossM = embA − embC`.

Classical links (recalled, no novelty claimed): Böcherer–Schulze-Pillot (Fourier coefficients of
Yoshida lifts as products of ternary theta coefficients), Gross 1987 (`grossM` and
`L(f_{37b} ⊗ χ_D, 1)`), Waldspurger.
-/

open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit

open TauTrack.Siegel TauTrack.Siegel.KleinQuadric TauTrack.GrossZagier TauTrack.S52
open TauTrack.S52.Gram37
open TauTrack.GrossZagier.KleinOrbitalBocherer TauTrack.GrossZagier.PrimeLevelDuality
open TauTrack.GrossZagier.BochererBridge

/-- The divisors `h` of `m` with `h² ∣ m`. -/
abbrev sqDivisors (m : ℕ) : Finset ℕ := (Nat.divisors m).filter (fun h ↦ h ^ 2 ∣ m)

/-! ## The four orbital sums -/

/-- **`S_{R₁}(−m) = ∑_{h² ∣ m} h·ε·R_SA²(m/h²)`.** -/
theorem orbitalSum_gramA {m : ℕ} (hm : 0 < m) :
    orbitalSum gramA.G (-(m : ℤ)) = ∑ h ∈ sqDivisors m,
      (h : ℚ) * (eps 37 (m / h ^ 2) * R SA (m / h ^ 2) * R SA (m / h ^ 2)) :=
  glueA.orbitalSum_eq hm

/-- **`S_{I₁₂}(−m) = ∑_{h² ∣ m} h·ε·R_SA·R_SC(m/h²)`.** -/
theorem orbitalSum_gramB {m : ℕ} (hm : 0 < m) :
    orbitalSum gramB.G (-(m : ℤ)) = ∑ h ∈ sqDivisors m,
      (h : ℚ) * (eps 37 (m / h ^ 2) * R SA (m / h ^ 2) * R SC (m / h ^ 2)) :=
  glueB.orbitalSum_eq hm

/-- **`S_{R₂}(−m) = ∑_{h² ∣ m} h·ε·R_SC²(m/h²)`.** -/
theorem orbitalSum_gramC {m : ℕ} (hm : 0 < m) :
    orbitalSum gramC.G (-(m : ℤ)) = ∑ h ∈ sqDivisors m,
      (h : ℚ) * (eps 37 (m / h ^ 2) * R SC (m / h ^ 2) * R SC (m / h ^ 2)) :=
  glueC.orbitalSum_eq hm

/-- **`S_{I₂₃}(−m) = ∑_{h² ∣ m} h·ε·R_SC²(m/h²)`.** -/
theorem orbitalSum_gramD {m : ℕ} (hm : 0 < m) :
    orbitalSum gramD.G (-(m : ℤ)) = ∑ h ∈ sqDivisors m,
      (h : ℚ) * (eps 37 (m / h ^ 2) * R SC (m / h ^ 2) * R SC (m / h ^ 2)) :=
  glueD.orbitalSum_eq hm

theorem exists_eq_neg_natCast {D : ℤ} (hD : D < 0) : ∃ m : ℕ, 0 < m ∧ D = -(m : ℤ) :=
  ⟨D.natAbs, by omega, by omega⟩

/-- **`S_{R₂}(D) = S_{I₂₃}(D)` for every `D < 0`, from the ternary gluings** (the corpus proves
this as `OrbitalBocherer37.orbitalRepSum_gramC_eq_gramD` by an explicit Klein isometry). -/
theorem orbitalSum_gramC_eq_gramD_of_ternary {D : ℤ} (hD : D < 0) :
    orbitalSum gramC.G D = orbitalSum gramD.G D := by
  obtain ⟨m, hm, rfl⟩ := exists_eq_neg_natCast hD
  exact glueC.orbitalSum_eq_of_R_eq glueD rfl (fun _ ↦ rfl) (fun _ ↦ rfl) hm

/-! ## `37a`: the Yoshida combination is a square of Gross's vanishing combination -/

/-- The gluings of `I_i⁻¹ I_j` for the classes `i, j ∈ {2, 3}`: `R₂ = gramC`, `I₂₃ = gramD`,
`I₃₂ ≅ I₂₃` and `R₃ ≅ R₂` (`R₃` is the conjugate of `R₂`, so the lattices and their ternary pair
`(S(R₃), S(R₂)) ≅ (SC, SC)` are those of `gramD` and `gramC`). -/
def glue23 : Fin 2 → Fin 2 → TernaryGlue 37 := ![![glueC, glueD], ![glueD, glueC]]

/-- Gross's ternary counts of the classes `2, 3`: `S(R₂)` and `S(R₃)` both have Gram `SC`. -/
noncomputable def R23 : Fin 2 → ℕ → ℕ := ![R SC, R SC]

/-- Gross's weights of `37a` on the classes `2, 3`. -/
def a37a : Fin 2 → ℚ := ![1, -1]

/-- **Gross's ternary combination for `37a` vanishes**: `R_{S(R₂)} − R_{S(R₃)} = 0`. -/
theorem gross37a_ternary_eq_zero (n : ℕ) : ∑ i, a37a i * R23 i n = 0 := by
  simp [a37a, R23, Fin.sum_univ_two]

/-- **The `37a` Yoshida combination as a bilinear form**:
`∑ᵢⱼ aᵢ aⱼ S_{I_i⁻¹I_j}(−m) = 2·(S_{R₂}(−m) − S_{I₂₃}(−m))`. -/
theorem sum_glue23_eq {m : ℕ} :
    ∑ i, ∑ j, a37a i * a37a j * orbitalSum (glue23 i j).L.G (-(m : ℤ)) =
      2 * (orbitalSum gramC.G (-(m : ℤ)) - orbitalSum gramD.G (-(m : ℤ))) := by
  simp only [Fin.sum_univ_two, a37a, glue23]
  simp [glueC, glueD]
  ring

/-- **Universal `37a` orbital Böcherer vanishing, as an instance of the bilinear vanishing
principle** (the corpus theorem `OrbitalBocherer37.orbitalBochererSum37a_eq_zero`). -/
theorem orbitalBochererSum37a_eq_zero_of_ternary {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, yoshidaCoeff37a T / (autSL2Card T : ℚ) = 0 := by
  obtain ⟨m, hm, rfl⟩ := exists_eq_neg_natCast hD
  have hsplit : ∑ T ∈ reducedEvenForms (-(m : ℤ)), yoshidaCoeff37a T / (autSL2Card T : ℚ) =
      (1 / 4) * ∑ i, ∑ j, a37a i * a37a j * orbitalSum (glue23 i j).L.G (-(m : ℤ)) := by
    rw [sum_glue23_eq, orbitalSum, orbitalSum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [yoshidaCoeff37a]
    push_cast
    ring
  have hzero := TernaryGlue.sum_sum_orbitalSum_eq_zero glue23 (q := 37)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl) R23 R23
    (fun i j n ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j n ↦ by fin_cases i <;> fin_cases j <;> rfl) a37a a37a gross37a_ternary_eq_zero hm
  rw [hsplit, hzero, mul_zero]

/-! ## `37b`: the orbital sum factors through Gross's combination -/

/-- **The `37b` orbital Böcherer sum factors**, for every `D = −m < 0`:
`∑_T y_{37b}(T)/#Aut(T) = ½·∑_{h² ∣ m} h·ε·(R_SA − R_SC)·(R_SA + 2·R_SC)` at `m/h²`. -/
theorem orbitalBochererSum37b_eq {m : ℕ} (hm : 0 < m) :
    ∑ T ∈ reducedEvenForms (-(m : ℤ)), yoshidaCoeff37b T / (autSL2Card T : ℚ) =
      (1 / 2) * ∑ h ∈ sqDivisors m, (h : ℚ) * eps 37 (m / h ^ 2) *
        ((R SA (m / h ^ 2) : ℚ) - R SC (m / h ^ 2)) *
          ((R SA (m / h ^ 2) : ℚ) + 2 * R SC (m / h ^ 2)) := by
  have hsplit : ∑ T ∈ reducedEvenForms (-(m : ℤ)), yoshidaCoeff37b T / (autSL2Card T : ℚ) =
      (1 / 2) * (orbitalSum gramA.G (-(m : ℤ)) + orbitalSum gramB.G (-(m : ℤ)) -
        orbitalSum gramC.G (-(m : ℤ)) - orbitalSum gramD.G (-(m : ℤ))) := by
    rw [orbitalSum, orbitalSum, orbitalSum, orbitalSum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [yoshidaCoeff37b]
    push_cast
    ring
  rw [hsplit, orbitalSum_gramA hm, orbitalSum_gramB hm, orbitalSum_gramC hm, orbitalSum_gramD hm,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  ring

theorem R_SA_eq_embA {m : ℕ} (hm : 0 < m) : R SA m = embA (-(m : ℤ)) := by
  rw [embA, ncard_embSet_R1 (by omega), neg_neg, R]

theorem R_SC_eq_embC {m : ℕ} (hm : 0 < m) : R SC m = embC (-(m : ℤ)) := by
  rw [embC, ncard_embSet_R2 (by omega), neg_neg, R]

/-- **The four orbital sums at a fundamental discriminant**: `S_X(D) = ε(|D|)·R₁·R₂(|D|)`. -/
theorem orbitalSum_gramA_of_fundamental {m : ℕ} (hm : 0 < m)
    (hD : Int.IsFundamentalDiscr (-(m : ℤ))) :
    orbitalSum gramA.G (-(m : ℤ)) = eps 37 m * embA (-(m : ℤ)) * embA (-(m : ℤ)) := by
  rw [← R_SA_eq_embA hm]
  exact glueA.orbitalSum_eq_of_fundamental tf_SA_emod_four hm hD

theorem orbitalSum_gramB_of_fundamental {m : ℕ} (hm : 0 < m)
    (hD : Int.IsFundamentalDiscr (-(m : ℤ))) :
    orbitalSum gramB.G (-(m : ℤ)) = eps 37 m * embA (-(m : ℤ)) * embC (-(m : ℤ)) := by
  rw [← R_SA_eq_embA hm, ← R_SC_eq_embC hm]
  exact glueB.orbitalSum_eq_of_fundamental tf_SA_emod_four hm hD

theorem orbitalSum_gramC_of_fundamental {m : ℕ} (hm : 0 < m)
    (hD : Int.IsFundamentalDiscr (-(m : ℤ))) :
    orbitalSum gramC.G (-(m : ℤ)) = eps 37 m * embC (-(m : ℤ)) * embC (-(m : ℤ)) := by
  rw [← R_SC_eq_embC hm]
  exact glueC.orbitalSum_eq_of_fundamental tf_SC_emod_four hm hD

theorem orbitalSum_gramD_of_fundamental {m : ℕ} (hm : 0 < m)
    (hD : Int.IsFundamentalDiscr (-(m : ℤ))) :
    orbitalSum gramD.G (-(m : ℤ)) = eps 37 m * embC (-(m : ℤ)) * embC (-(m : ℤ)) := by
  rw [← R_SC_eq_embC hm]
  exact glueD.orbitalSum_eq_of_fundamental tf_SC_emod_four hm hD

/-- **At a fundamental discriminant `D`, the `37b` orbital Böcherer sum is
`½·ε(|D|)·grossM(D)·(embA(D) + 2·embC(D))`**: Gross's cusp coefficient for `37b` times the
total number of optimal embeddings of `O_D` into the three maximal orders. -/
theorem orbitalBochererSum37b_eq_of_fundamental {m : ℕ} (hm : 0 < m)
    (hD : Int.IsFundamentalDiscr (-(m : ℤ))) :
    ∑ T ∈ reducedEvenForms (-(m : ℤ)), yoshidaCoeff37b T / (autSL2Card T : ℚ) =
      (1 / 2) * eps 37 m * (grossM (-(m : ℤ)) : ℚ) *
        ((embA (-(m : ℤ)) : ℚ) + 2 * embC (-(m : ℤ))) := by
  have hsplit : ∑ T ∈ reducedEvenForms (-(m : ℤ)), yoshidaCoeff37b T / (autSL2Card T : ℚ) =
      (1 / 2) * (orbitalSum gramA.G (-(m : ℤ)) + orbitalSum gramB.G (-(m : ℤ)) -
        orbitalSum gramC.G (-(m : ℤ)) - orbitalSum gramD.G (-(m : ℤ))) := by
    rw [orbitalSum, orbitalSum, orbitalSum, orbitalSum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [yoshidaCoeff37b]
    push_cast
    ring
  rw [hsplit, orbitalSum_gramA_of_fundamental hm hD, orbitalSum_gramB_of_fundamental hm hD,
    orbitalSum_gramC_of_fundamental hm hD, orbitalSum_gramD_of_fundamental hm hD, grossM]
  push_cast
  ring

/-- **Vanishing criterion for `37b`** at a fundamental discriminant `D`: the orbital Böcherer
sum vanishes iff `grossM(D) = 0` or `O_D` embeds in none of the three maximal orders. -/
theorem orbitalBochererSum37b_eq_zero_iff {m : ℕ} (hm : 0 < m)
    (hD : Int.IsFundamentalDiscr (-(m : ℤ))) :
    ∑ T ∈ reducedEvenForms (-(m : ℤ)), yoshidaCoeff37b T / (autSL2Card T : ℚ) = 0 ↔
      grossM (-(m : ℤ)) = 0 ∨ (embA (-(m : ℤ)) = 0 ∧ embC (-(m : ℤ)) = 0) := by
  rw [orbitalBochererSum37b_eq_of_fundamental hm hD]
  have heps : eps 37 m ≠ 0 := by unfold eps; split_ifs <;> norm_num
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · exact absurd h heps
      · left
        exact_mod_cast h
    · right
      have h0 : (0 : ℚ) ≤ embA (-(m : ℤ)) := Nat.cast_nonneg _
      have h1 : (0 : ℚ) ≤ embC (-(m : ℤ)) := Nat.cast_nonneg _
      constructor
      · exact_mod_cast (by linarith : (embA (-(m : ℤ)) : ℚ) = 0)
      · exact_mod_cast (by linarith : (embC (-(m : ℤ)) : ℚ) = 0)
  · rintro (h | ⟨hA, hC⟩)
    · rw [h]
      simp
    · rw [hA, hC]
      simp

end TauTrack.TernarySplit
