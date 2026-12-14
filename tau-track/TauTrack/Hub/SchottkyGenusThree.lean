import TauTrack.Hub.SchottkyGenusThreeRelation

/-!
# `J⁽³⁾ = 0` with no hypothesis, and Schottky's form in degree four as a non-zero cusp form

`Hub/SchottkyGenusTwo.lean` proves `4ⁿ J⁽ⁿ⁾(Z) = (Σ Q⁴)² − 2ⁿ Σ Q⁸` in every degree, with
`Q_{e,s} = Σ_α (−1)^{s·α} Θ[α](Z) Θ[α + e](Z)` in the second order theta constants. In degree three:

1. `Hub/SchottkyGenusThreePoly.lean`: as polynomials in the eight constants,
   `(Σ Q⁴)² − 8 Σ Q⁸ = −336 (A² + B² + C² − 2AB − 2AC − 2BC)`, where `A`, `B`, `C` are three
   products of four `Q`'s (`powerSum_schottky_fin_three`).
2. `Hub/SchottkyGenusThreeTheta.lean`: the addition formula `θ[a; b]² = Q_{a,b}` (`thetaChar_sq`),
   so `A = r₁²`, `B = r₂²`, `C = r₃²` for three products `r_i` of four thetanulls.
3. `Hub/SchottkyGenusThreeRelation.lean`: the three-term relation `r₁ = r₂ + r₃`
   (`riemann_three_term`), a case of Riemann's theta formula.

Hence `A² + B² + C² − 2AB − 2AC − 2BC = (r₁ + r₂ + r₃)(r₁ + r₂ − r₃)(r₁ − r₂ + r₃)(r₁ − r₂ − r₃) = 0`
and

* `schottkyVanishes_three`, `schottky_fin_three_eq_zero`, `schottky_three_eq_zero`,
  `schottky_eq_zero_of_card_eq_three`: **`J⁽³⁾ = 0`**, with no hypothesis;
  `thetaAgree_three`: `Θ⁽³⁾_{E₈⊕E₈} = Θ⁽³⁾_{D₁₆⁺}` (Witt's conjecture in degree three; Igusa, Kneser);
* `isCusp_schottky_four`, `exists_cusp_ne_zero_four`: **`J⁽⁴⁾` is a non-zero cusp form of weight 8
  in degree 4**, with no hypothesis; `not_noCuspForms_four`: `S₈(Γ₄) ≠ 0`;
* `schottky_deg_eq_zero_iff`, `schottky_fin_eq_zero_iff`: **`J⁽ⁿ⁾ = 0` exactly for `n ≤ 3`**;
  `isCusp_schottky_deg_iff`, `isCusp_and_ne_zero_schottky_deg_iff`: `J⁽ⁿ⁾` is a cusp form exactly
  for `n ≤ 4`, and a non-zero cusp form exactly for `n = 4`;
* `schottkyForm_E8_D16_one_three`: `S44`'s product statement in genus 4 at `diag(Z₁, Z₃)` with no
  hypothesis.

These are the statements of `S44/ProductPrinciple.lean`, `S46/Schottky.lean`,
`S47/SchottkyCusp.lean`, `Hub/SchottkyAllDegrees.lean` and `Hub/SchottkyGenusTwo.lean` that carried
the hypothesis `SchottkyVanishes … (Fin 3)` or `NoCuspForms (Deg 2) 8`, with that hypothesis
removed. (The converse, `S₈(Γ₃) = 0`, is not proved here: it is a dimension fact.)

Classical: Witt (1941) conjectured the identity in degree three; Igusa (1967) and Kneser (1967)
proved it; Igusa (1981) identified `J⁽⁴⁾` with Schottky's relation. Citations from memory. The
route here (joint weight enumerators of `d₈⁺`, `d₁₆⁺`, Hadamard quadruples, one three-term relation
by the triality of `D₄`) is our own arrangement of classical facts. No novelty claimed.
-/

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SchottkyGenusThree

open Complex Matrix TauTrack.Siegel TauTrack.S44 TauTrack.S46 TauTrack.S47 TauCeti
  TauCeti.IntegralLattice TauTrack.Hub.CodeTheta TauTrack.Hub.SchottkyGenusTwo
  TauTrack.Hub.SchottkyAllDegrees

local notation "ΛE₈" => typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice
local notation "ΛD₁₆" => TauCeti.IntegralLattice.realModel
  (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) (isPosDef_checkerboardPlusLattice _ _)

/-! ## The three products are squares -/

theorem red_vec (x y z : ℤ) :
    red (![x, y, z] : Fin 3 → ℤ) = ![(x : ZMod 2), (y : ZMod 2), (z : ZMod 2)] := by
  funext i
  fin_cases i <;> rfl

section Squares

variable {Z : Matrix (Fin 3) (Fin 3) ℂ} (hZ : (Z.map Complex.im).PosDef)

include hZ in
theorem thetaChar_sq_vec (x y z x' y' z' : ℤ) :
    thetaChar Z ![x, y, z] ![x', y', z'] ^ 2 =
      qForm (theta2 Z) ![(x : ZMod 2), (y : ZMod 2), (z : ZMod 2)]
        ![(x' : ZMod 2), (y' : ZMod 2), (z' : ZMod 2)] := by
  rw [thetaChar_sq hZ, red_vec, red_vec]

include hZ in
/-- `A = r₁²`. -/
theorem prodA_theta2 : prodA (theta2 Z) = rOne Z ^ 2 := by
  rw [rOne, mul_pow, mul_pow, mul_pow, thetaChar_sq_vec hZ, thetaChar_sq_vec hZ,
    thetaChar_sq_vec hZ, thetaChar_sq_vec hZ, prodA]
  simp only [Int.cast_zero, Int.cast_one]

include hZ in
/-- `B = r₂²`. -/
theorem prodB_theta2 : prodB (theta2 Z) = rTwo Z ^ 2 := by
  rw [rTwo, mul_pow, mul_pow, mul_pow, thetaChar_sq_vec hZ, thetaChar_sq_vec hZ,
    thetaChar_sq_vec hZ, thetaChar_sq_vec hZ, prodB]
  simp only [Int.cast_zero, Int.cast_one]

include hZ in
/-- `C = r₃²`. -/
theorem prodC_theta2 : prodC (theta2 Z) = rThree Z ^ 2 := by
  rw [rThree, mul_pow, mul_pow, mul_pow, thetaChar_sq_vec hZ, thetaChar_sq_vec hZ,
    thetaChar_sq_vec hZ, thetaChar_sq_vec hZ, prodC]
  simp only [Int.cast_zero, Int.cast_one]

include hZ in
/-- **The relation of degree 16 among the second order theta constants of genus three**:
`(Σ Q⁴)² = 8 Σ Q⁸` at `X_α = Θ[α](Z)`. -/
theorem powerSum_theta2_fin_three :
    powerSum 4 (theta2 Z) ^ 2 = 8 * powerSum 8 (theta2 Z) := by
  have h := powerSum_schottky_fin_three (theta2 Z)
  rw [rationalised_eq_zero (prodA_theta2 hZ) (prodB_theta2 hZ) (prodC_theta2 hZ)
    (riemann_three_term hZ), mul_zero] at h
  exact sub_eq_zero.mp h

end Squares

/-! ## `J⁽³⁾ = 0` -/

/-- **`Θ⁽³⁾_{E₈}² = Θ⁽³⁾_{D₁₆⁺}` on the Siegel upper half-space of degree three**, with no
hypothesis: S44's `SchottkyVanishes` in degree 3. -/
theorem schottkyVanishes_three : SchottkyVanishes ΛE₈ ΛD₁₆ (Fin 3) := by
  intro Z hZ
  have h := four_pow_mul_schottkyForm hZ.2
  rw [Fintype.card_fin, powerSum_theta2_fin_three hZ.2] at h
  have h4 : (4 : ℂ) ^ 3 ≠ 0 := by norm_num
  refine (mul_eq_zero.mp ?_).resolve_left h4
  rw [h]
  ring

/-- **`J⁽³⁾ = 0`**, with no hypothesis (index type `Fin 3`). -/
theorem schottky_fin_three_eq_zero : schottky (Fin 3) = 0 :=
  schottky_eq_zero_iff.2 schottkyVanishes_three

/-- **`J⁽³⁾ = 0`**, with no hypothesis (index type `Deg 2` of `S47/SchottkyCusp.lean`):
`S47.schottky_three_eq_zero` without `S₈(Γ₂) = S₈(Γ₃) = 0`. -/
theorem schottky_three_eq_zero : schottky (Deg 2) = 0 :=
  (schottky_eq_zero_congr (degEquivFin 2)).mpr schottky_fin_three_eq_zero

/-- **`J⁽³⁾ = 0` on every index type with three elements.** -/
theorem schottky_eq_zero_of_card_eq_three {n : Type*} [Fintype n] [DecidableEq n]
    (hn : Fintype.card n = 3) : schottky n = 0 :=
  (schottky_eq_zero_congr ((Fintype.equivFin n).trans (finCongr hn))).mpr
    schottky_fin_three_eq_zero

/-- **Witt's identity in degree three** (Igusa, Kneser): `Θ⁽³⁾_{E₈ ⊕ E₈} = Θ⁽³⁾_{D₁₆⁺}`. -/
theorem thetaAgree_three : ThetaAgree (ZLattice.orthSum ΛE₈ ΛE₈) ΛD₁₆ (Fin 3) := by
  intro Z hZ
  have h := schottkyVanishes_three Z hZ
  rw [schottkyForm_eq_orthSum _ _ hZ] at h
  exact sub_eq_zero.mp h

/-! ## Schottky's form in degree four -/

/-- **`J⁽⁴⁾` is a cusp form**, with no hypothesis. -/
theorem isCusp_schottky_four : (schottky (Deg 3)).IsCusp :=
  isCusp_schottky_birth schottky_three_eq_zero

/-- **Schottky's form in degree four is a non-zero cusp form of weight 8**, with no hypothesis:
a non-zero element of the kernel of the Siegel `Φ` operator. -/
theorem exists_cusp_ne_zero_four : (schottky (Deg 3)).IsCusp ∧ schottky (Deg 3) ≠ 0 :=
  ⟨isCusp_schottky_four, schottky_deg_ne_zero 3 le_rfl⟩

/-- The same on the index type `Fin 3 ⊕ Fin 1` of `S46.isCusp_schottky_four`. -/
theorem isCusp_and_ne_zero_schottky_four :
    (schottky (Fin 3 ⊕ Fin 1)).IsCusp ∧ schottky (Fin 3 ⊕ Fin 1) ≠ 0 :=
  TauTrack.Hub.SchottkyAllDegrees.isCusp_and_ne_zero_schottky_four schottkyVanishes_three

/-- **`Φ J⁽⁴⁾ = 0` and `J⁽⁴⁾ ≠ 0`**: the Siegel `Φ` operator of weight 8 in degree 4 has a
non-zero kernel. -/
theorem phi_schottky_four_eq_zero :
    (schottky (Fin 3 ⊕ Fin 1)).phi = 0 ∧ schottky (Fin 3 ⊕ Fin 1) ≠ 0 :=
  ⟨phi_schottky.trans schottky_fin_three_eq_zero, schottky_three_sum_one_ne_zero⟩

/-- **`S₈(Γ₄) ≠ 0`**: there is a non-zero cusp form of weight 8 in degree 4. -/
theorem not_noCuspForms_four : ¬ NoCuspForms (Deg 3) ((8 : ℕ) : ℤ) :=
  not_noCuspForms_four_of_three schottky_three_eq_zero

/-- **`J` vanishes in degree `m + 1` exactly when `m + 1 ≤ 3`**, with no hypothesis. -/
theorem schottky_deg_eq_zero_iff (m : ℕ) : schottky (Deg m) = 0 ↔ m ≤ 2 := by
  constructor
  · intro h
    by_contra hm
    exact schottky_deg_ne_zero m (by omega) h
  · intro hm
    interval_cases m
    · exact schottky_one
    · exact schottky_two_eq_zero
    · exact schottky_three_eq_zero

/-- **`J⁽ᵍ⁾ = 0` exactly when `g ≤ 3`** (`g ≥ 1`, index type `Fin g`). -/
theorem schottky_fin_eq_zero_iff (g : ℕ) (hg : 1 ≤ g) : schottky (Fin g) = 0 ↔ g ≤ 3 := by
  constructor
  · intro h
    by_contra hm
    exact schottky_fin_ne_zero g (by omega) h
  · intro hm
    interval_cases g
    · exact schottky_one
    · exact schottky_fin_two_eq_zero
    · exact schottky_fin_three_eq_zero

/-- **`J⁽ⁿ⁾` is a cusp form exactly when `n ≤ 4`** (index types `Deg m`, degree `m + 1`). -/
theorem isCusp_schottky_deg_iff (m : ℕ) : (schottky (Deg (m + 1))).IsCusp ↔ m ≤ 2 :=
  isCusp_schottky_iff.trans (schottky_deg_eq_zero_iff m)

/-- **`J⁽ⁿ⁾` is a non-zero cusp form exactly when `n = 4`.** -/
theorem isCusp_and_ne_zero_schottky_deg_iff (m : ℕ) :
    ((schottky (Deg (m + 1))).IsCusp ∧ schottky (Deg (m + 1)) ≠ 0) ↔ m = 2 := by
  rw [isCusp_schottky_deg_iff, Ne, schottky_deg_eq_zero_iff]
  omega

/-- **Genus 4, `diag(Z₁, Z₃)`**, with no hypothesis: the Schottky form vanishes at every product of
an elliptic curve and a principally polarised abelian threefold
(`S44.schottkyForm_E8_D16_one_three` without its degree-3 hypothesis). -/
theorem schottkyForm_E8_D16_one_three {Z₁ : Matrix (Fin 1) (Fin 1) ℂ}
    {Z₃ : Matrix (Fin 3) (Fin 3) ℂ} (h₁ : IsSiegel Z₁) (h₃ : IsSiegel Z₃) :
    schottkyForm ΛE₈ ΛD₁₆ (fromBlocks Z₁ 0 0 Z₃) = 0 :=
  TauTrack.S44.schottkyForm_E8_D16_one_three schottkyVanishes_three h₁ h₃

end TauTrack.Hub.SchottkyGenusThree
