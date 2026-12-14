import TauTrack.GrossZagier.PrimeLevelDuality.Level43
import TauTrack.GrossZagier.OrbitalBocherer37

/-!
# The orbital sums of the genus-2 theta series attached to 43a1 vanish for every `D < 0`

At level 43 the quaternion algebra ramified at `43` and `∞` has four left ideal classes
`I_0, …, I_3`; the two-sided prime above 43 exchanges `I_2` and `I_3` (`Level43.fam43`). The
newform of 43a1 is `f₄₃ = (θ_{2,2} − θ_{2,3})/2` for the lattices `g 2 j = I_2⁻¹ I_j`
(`BSDLadder/Newform43.lean`: `newform43`, `qExpansion_newform43_coeff`; it is the eigenvector
`e = (0, 0, 1, −1)` of the Brandt matrices, with `e ∘ w = −e`). Its genus-2 companion has the
Fourier coefficients

  `A₄₃(T) = (r⁽²⁾_{2,2}(T) − r⁽²⁾_{2,3}(T))/2` (`yoshidaCoeff43a`),

`r⁽²⁾_{i,j}(T)` the number of pairs of vectors of `I_i⁻¹ I_j` with Gram matrix `T`.

* `orbitalRepSum_g22_eq_g23`: for every `D < 0` the class-weighted sums
  `∑_T r⁽²⁾(T)/#Aut⁺(T)` over the reduced even binary forms of discriminant `D` agree for
  `I_2⁻¹ I_2` and `I_2⁻¹ I_3`.
* `orbitalBochererSum43a_eq_zero`: **`∑_{T ∈ reducedEvenForms D} A₄₃(T)/#Aut⁺(T) = 0` for every
  `D < 0`**, the statement of `OrbitalBocherer37.orbitalBochererSum37a_eq_zero` at level 43.
* `orbitalSum_antiInvariant_eq_zero`, `orbitalSum_bilinear_eq_zero`: the same for every row
  `I_i⁻¹ I_j` and for the bilinear sums `∑_{i,j} a_i e_j S_{g i j}(D)` with `e = (0, 0, 1, −1)`
  (`DualFamily.sum_eq_zero`, `DualFamily.sum_sum_eq_zero`).

The mechanism is the duality `G ↔ 43·G⁻¹` of `KleinDuality.lean` along `fam43`: the sign `−1`
of `e` under `w` is the eigenvalue of `T₄₃`, the sign of the functional equation of `L(f₄₃, s)`.

Classical sources: S. Böcherer, *Bemerkungen über die Dirichletreihen von Koecher und Maaß*
(1986); H. Yoshida, Invent. Math. 60 (1980); S. Böcherer and R. Schulze-Pillot, Nagoya Math. J.
121 (1991) (`[memory]`). Template: `OrbitalBocherer37.lean`.
-/

open Finset
open scoped BigOperators Matrix

namespace TauTrack.GrossZagier.OrbitalBocherer43

open TauTrack.GrossZagier.PrimeLevelDuality TauTrack.GrossZagier.PrimeLevelDuality.Level43
  TauTrack.GrossZagier.BochererBridge TauTrack.GrossZagier.KleinOrbitalBocherer

/-- The genus-2 Fourier coefficient attached to 43a1:
`A₄₃(T) = (r⁽²⁾_{2,2}(T) − r⁽²⁾_{2,3}(T))/2`. -/
noncomputable def yoshidaCoeff43a (T : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (((quatRep2 g_2_2.G T : ℤ) - (quatRep2 g_2_3.G T : ℤ) : ℤ) : ℚ) / 2

/-- **The orbital sums of `I_2⁻¹ I_2` and `I_2⁻¹ I_3` agree for every `D < 0`.** -/
theorem orbitalRepSum_g22_eq_g23 {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, (quatRep2 g_2_2.G T : ℚ) / (autSL2Card T : ℚ) =
      ∑ T ∈ reducedEvenForms D, (quatRep2 g_2_3.G T : ℚ) / (autSL2Card T : ℚ) :=
  orbitalSum_eq_2_3 2 hD

/-- **The orbital sum of the genus-2 coefficients attached to 43a1 vanishes for every `D < 0`**:
`∑ T ∈ reducedEvenForms D, yoshidaCoeff43a T / (autSL2Card T : ℚ) = 0`. -/
theorem orbitalBochererSum43a_eq_zero {D : ℤ} (hD : D < 0) :
    ∑ T ∈ reducedEvenForms D, yoshidaCoeff43a T / (autSL2Card T : ℚ) = 0 := by
  have hsplit :
      ∑ T ∈ reducedEvenForms D, yoshidaCoeff43a T / (autSL2Card T : ℚ) =
        ((1 : ℚ) / 2) *
          ((∑ T ∈ reducedEvenForms D, (quatRep2 g_2_2.G T : ℚ) / (autSL2Card T : ℚ)) -
            ∑ T ∈ reducedEvenForms D, (quatRep2 g_2_3.G T : ℚ) / (autSL2Card T : ℚ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp only [yoshidaCoeff43a]
    push_cast
    ring
  rw [hsplit, orbitalRepSum_g22_eq_g23 hD, sub_self, mul_zero]

/-- The eigenvector of `f₄₃` on the four classes: `e = (0, 0, 1, −1)`. -/
def e43 : Fin 4 → ℚ := ![0, 0, 1, -1]

theorem e43_swap (j : Fin 4) : e43 (fam43.w j) = -e43 j := by
  fin_cases j <;> simp [e43, fam43, Equiv.swap_apply_def]

/-- **Every row**: `S_{g i 2}(D) − S_{g i 3}(D) = 0`, as the sum against `e = (0, 0, 1, −1)`. -/
theorem orbitalSum_antiInvariant_eq_zero (i : Fin 4) {D : ℤ} (hD : D < 0) :
    ∑ j, e43 j * orbitalSum (g i j).G D = 0 := by
  have h := fam43.sum_eq_zero (by norm_num) e43 (fun _ ↦ 1) e43_swap (fun _ ↦ rfl) i hD
  simp only [mul_one] at h
  exact h

/-- **The bilinear orbital sums against `e = (0, 0, 1, −1)` vanish**: for every `a` and every
`D < 0`, `∑_{i,j} a_i e_j S_{g i j}(D) = 0`; with `a = e` this is the orbital sum of the full
genus-2 theta lift `∑ e_i e_j θ⁽²⁾_{I_i⁻¹ I_j}` of `(f₄₃, f₄₃)`. -/
theorem orbitalSum_bilinear_eq_zero (a : Fin 4 → ℚ) {D : ℤ} (hD : D < 0) :
    ∑ i, ∑ j, a i * (e43 j * orbitalSum (g i j).G D) = 0 := by
  have h := fam43.sum_sum_eq_zero (by norm_num) a e43 (fun _ ↦ 1) e43_swap (fun _ ↦ rfl) hD
  simp only [mul_one] at h
  exact h

end TauTrack.GrossZagier.OrbitalBocherer43
