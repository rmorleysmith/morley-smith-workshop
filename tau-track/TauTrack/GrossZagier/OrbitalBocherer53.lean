import TauTrack.GrossZagier.PrimeLevelDuality.Level53
import TauTrack.GrossZagier.OrbitalBocherer37

/-!
# The orbital sums of the genus-2 theta series attached to 53a1 vanish for every `D < 0`

At level 53 the quaternion algebra ramified at `53` and `∞` has five left ideal classes
`I_0, …, I_4`; the two-sided prime above 53 exchanges `I_1` and `I_2` (`Level53.fam53`). The
newform of 53a1 is `f₅₃ = (θ_{1,1} − θ_{1,2})/2` for the lattices `g 1 j = I_1⁻¹ I_j`
(`BSDLadder/Newform53.lean`: `newform53`, `qExpansion_newform53_coeff`;
`BSDLadder/Modularity53.lean`: `modularity_E53Q`; it is the eigenvector `e = (0, 1, −1, 0, 0)` of
the Brandt matrices, with `e ∘ w = −e`). Its genus-2 companion has the Fourier coefficients

  `A₅₃(T) = (r⁽²⁾_{1,1}(T) − r⁽²⁾_{1,2}(T))/2` (`yoshidaCoeff53a`),

`r⁽²⁾_{i,j}(T)` the number of pairs of vectors of `I_i⁻¹ I_j` with Gram matrix `T`.

* `orbitalRepSum_g11_eq_g12`: for every `D < 0` the class-weighted sums
  `∑_T r⁽²⁾(T)/#Aut⁺(T)` over the reduced even binary forms of discriminant `D` agree for
  `I_1⁻¹ I_1` and `I_1⁻¹ I_2`.
* `orbitalBochererSum53a_eq_zero`: **`∑_{T ∈ reducedEvenForms D} A₅₃(T)/#Aut⁺(T) = 0` for every
  `D < 0`**, the statement of `OrbitalBocherer37.orbitalBochererSum37a_eq_zero` at level 53.
* `orbitalSum_antiInvariant_eq_zero`, `orbitalSum_bilinear_eq_zero`: the same for every row
  `I_i⁻¹ I_j` and for the bilinear sums `∑_{i,j} a_i e_j S_{g i j}(D)` with
  `e = (0, 1, −1, 0, 0)` (`DualFamily.sum_eq_zero`, `DualFamily.sum_sum_eq_zero`).

The mechanism is the duality `G ↔ 53·G⁻¹` of `KleinDuality.lean` along `fam53`: the sign `−1`
of `e` under `w` is the eigenvalue of `T₅₃`, the sign of the functional equation of `L(f₅₃, s)`.

Classical sources: S. Böcherer, *Bemerkungen über die Dirichletreihen von Koecher und Maaß*
(1986); H. Yoshida, Invent. Math. 60 (1980); S. Böcherer and R. Schulze-Pillot, Nagoya Math. J.
121 (1991) (`[memory]`). Templates: `OrbitalBocherer37.lean`, `OrbitalBocherer43.lean`.
-/

open Finset
open scoped BigOperators Matrix

namespace TauTrack.GrossZagier.OrbitalBocherer53

open TauTrack.GrossZagier.PrimeLevelDuality TauTrack.GrossZagier.PrimeLevelDuality.Level53
  TauTrack.GrossZagier.BochererBridge TauTrack.GrossZagier.KleinOrbitalBocherer

/-- The genus-2 Fourier coefficient attached to 53a1:
`A₅₃(T) = (r⁽²⁾_{1,1}(T) − r⁽²⁾_{1,2}(T))/2`. -/
noncomputable def yoshidaCoeff53a (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 g_1_1.G T : ℤ) - (quatRep2 g_1_2.G T : ℤ) : ℤ) : ℚ) / 2

/-- **The orbital sums of `I_1⁻¹ I_1` and `I_1⁻¹ I_2` agree for every `D < 0`.** -/
theorem orbitalRepSum_g11_eq_g12 {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 g_1_1.G T : ℚ) / (autSL2Card T : ℚ) =
      ∑ T ∈ reducedEvenForms D, (quatRep2 g_1_2.G T : ℚ) / (autSL2Card T : ℚ) :=
  orbitalSum_eq_1_2 1 hD

/-- **The orbital sum of the genus-2 coefficients attached to 53a1 vanishes for every `D < 0`**:
`∑ T ∈ reducedEvenForms D, yoshidaCoeff53a T / (autSL2Card T : ℚ) = 0`. -/
theorem orbitalBochererSum53a_eq_zero {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, yoshidaCoeff53a T / (autSL2Card T : ℚ) = 0 := by
  have hsplit :
      ∑ T ∈ reducedEvenForms D, yoshidaCoeff53a T / (autSL2Card T : ℚ) =
        ((1 : ℚ) / 2) *
          ((∑ T ∈ reducedEvenForms D, (quatRep2 g_1_1.G T : ℚ) / (autSL2Card T : ℚ)) -
            ∑ T ∈ reducedEvenForms D, (quatRep2 g_1_2.G T : ℚ) / (autSL2Card T : ℚ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [yoshidaCoeff53a]
    push_cast
    ring
  rw [hsplit, orbitalRepSum_g11_eq_g12 hD, sub_self, mul_zero]

/-- The eigenvector of `f₅₃` on the five classes: `e = (0, 1, −1, 0, 0)`. -/
def e53 : Fin 5 → ℚ := ![0, 1, -1, 0, 0]

theorem e53_swap (j : Fin 5) : e53 (fam53.w j) = -e53 j := by
  fin_cases j <;> simp [e53, fam53, Equiv.swap_apply_def]

/-- **Every row**: `S_{g i 1}(D) − S_{g i 2}(D) = 0`, as the sum against
`e = (0, 1, −1, 0, 0)`. -/
theorem orbitalSum_antiInvariant_eq_zero (i : Fin 5) {D : ℤ} (hD : D < 0) :
    ∑ j, e53 j * orbitalSum (g i j).G D = 0 := by
  have h := fam53.sum_eq_zero (by norm_num) e53 (fun _ ↦ 1) e53_swap (fun _ ↦ rfl) i hD
  simp only [mul_one] at h
  exact h

/-- **The bilinear orbital sums against `e = (0, 1, −1, 0, 0)` vanish**: for every `a` and every
`D < 0`, `∑_{i,j} a_i e_j S_{g i j}(D) = 0`; with `a = e` this is the orbital sum of the full
genus-2 theta lift `∑ e_i e_j θ⁽²⁾_{I_i⁻¹ I_j}` of `(f₅₃, f₅₃)`. -/
theorem orbitalSum_bilinear_eq_zero (a : Fin 5 → ℚ) {D : ℤ} (hD : D < 0) :
    ∑ i, ∑ j, a i * (e53 j * orbitalSum (g i j).G D) = 0 := by
  have h := fam53.sum_sum_eq_zero (by norm_num) a e53 (fun _ ↦ 1) e53_swap (fun _ ↦ rfl) hD
  simp only [mul_one] at h
  exact h

end TauTrack.GrossZagier.OrbitalBocherer53
