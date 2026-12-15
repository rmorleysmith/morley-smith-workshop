import TauTrack.TernarySplit.Gross389Relation
import TauTrack.TernarySplit.Level389Row0a
import TauTrack.TernarySplit.Level389Row0b
import TauTrack.TernarySplit.Level389Row0c

/-!
# 389a1: the genus-2 theta series of the ideal classes has vanishing Böcherer sums

Let `I_0 = O, I_1, …, I_32` be the left ideal classes of a maximal order `O` of the quaternion
algebra ramified at `389` and `∞`, `L389_0_j : EvenQuatGram 389` the lattice `I_j = O⁻¹ I_j` with
the form `2 nrd / nrd(I_j)`, and `φ` the 389a1 vector (`phi389`, the kernel of `B(2) + 2`), with
weights `w_j = |O_j^×|/2`. For `D < 0` let `S_L(D) = Σ_{T} r⁽²⁾_L(T)/#Aut⁺(T)`, the sum over the
reduced even binary forms `T` of discriminant `D` (`PrimeLevelDuality.orbitalSum`): the
class-weighted sum of the genus-2 Fourier coefficients of `θ⁽²⁾_L` (Böcherer's sum).

* `bocherer389_ideals`: **`Σ_j (φ_j/w_j)·S_{I_j}(D) = 0` for every `D < 0`**: the genus-2 theta
  series `Σ_j (φ_j/w_j) θ⁽²⁾_{I_j}` of the ideal classes, weighted by the 389a1 vector, has
  vanishing Böcherer sums at every negative discriminant.

Proof. Each `I_j` is glued to Gross's lattices `(S_0, S_j)` (`glue389_0_j`,
`TernarySplit/Level389Row0*.lean`), so `S_{I_j}(−m) = Σ_{h² ∣ m} h·ε·R_{S_0}(m/h²)·R_{S_j}(m/h²)`
(`TernaryGlue.orbitalSum_eq`); the combination over `j` vanishes term by term because
`Σ_j (φ_j/w_j)·R_{S_j}(n) = 0` for every `n` (`Gross389.grossRelation389_classes`, proved through
weight 2 and Sturm's bound), by `TernaryGlue.sum_orbitalSum_eq_zero`.

**The vanishing here is arithmetic, not a symmetry.** At the levels 37, 43, 53 and 61 of
`TernarySplit/Level*.lean` the analogous genus-2 sums vanish because the vector is anti-invariant
under the involution `w` of the classes (`I ↦ I𝔓`), whose eigenvalue is the sign of the functional
equation; there the sign is `−1` and the cancellation is between `S_L` and `S_{L𝔓}` (Klein/Hodge
duality). For 389a1 the sign is `+1` (the rank is 2), `φ` is `w`-invariant, and no pairing of terms
cancels: the vanishing comes from Gross's relation, i.e. from `L(f, 1) = 0`. Among the cases
treated in this folder it is the first of this kind.

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987);
S. Böcherer and R. Schulze-Pillot, *Siegel modular forms and theta series attached to quaternion
algebras* (Nagoya Math. J. 1991) and the sequel (1997), where the Böcherer sums of such theta
series are related to `L(f, 1)·L(f ⊗ χ_D, 1)`; J. Sturm (1987) for the bound used in the relation.
-/

open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.Gross389
open TauTrack.GrossZagier.PrimeLevelDuality

/-- **The lattices `I_j` of the 33 left ideal classes** of the maximal order, with the form
`2 nrd / nrd(I_j)`. -/
def idealLattice389 : Fin 33 → EvenQuatGram 389 :=
  ![L389_0_0, L389_0_1, L389_0_2, L389_0_3, L389_0_4, L389_0_5, L389_0_6, L389_0_7, L389_0_8,
    L389_0_9, L389_0_10, L389_0_11, L389_0_12, L389_0_13, L389_0_14, L389_0_15, L389_0_16,
    L389_0_17, L389_0_18, L389_0_19, L389_0_20, L389_0_21, L389_0_22, L389_0_23, L389_0_24,
    L389_0_25, L389_0_26, L389_0_27, L389_0_28, L389_0_29, L389_0_30, L389_0_31, L389_0_32]

/-- Their gluings to `(S_0, S_j)`. -/
def idealGlue389 : Fin 33 → TernaryGlue 389 :=
  ![glue389_0_0, glue389_0_1, glue389_0_2, glue389_0_3, glue389_0_4, glue389_0_5, glue389_0_6,
    glue389_0_7, glue389_0_8, glue389_0_9, glue389_0_10, glue389_0_11, glue389_0_12,
    glue389_0_13, glue389_0_14, glue389_0_15, glue389_0_16, glue389_0_17, glue389_0_18,
    glue389_0_19, glue389_0_20, glue389_0_21, glue389_0_22, glue389_0_23, glue389_0_24,
    glue389_0_25, glue389_0_26, glue389_0_27, glue389_0_28, glue389_0_29, glue389_0_30,
    glue389_0_31, glue389_0_32]

theorem idealGlue389_spec (j : Fin 33) :
    (idealGlue389 j).q = 389 ∧ (idealGlue389 j).S₁ = S389_0 ∧ (idealGlue389 j).S₂ = S389 j ∧
      (idealGlue389 j).L = idealLattice389 j := by
  fin_cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The genus-2 theta series of the ideal classes, weighted by the 389a1 vector, has vanishing
Böcherer sums**: `Σ_j (φ_j/w_j)·S_{I_j}(D) = 0` for every `D < 0`. -/
theorem bocherer389_ideals {D : ℤ} (hD : D < 0) :
    ∑ j : Fin 33, (phi389 j : ℚ) / w389 j * orbitalSum (idealLattice389 j).G D = 0 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ D = -(m : ℤ) := ⟨D.natAbs, by omega, by omega⟩
  have h := TernaryGlue.sum_orbitalSum_eq_zero idealGlue389 (fun j ↦ (phi389 j : ℚ) / w389 j)
    (q := 389) (fun j ↦ (idealGlue389_spec j).1) (R S389_0)
    (fun j n ↦ by rw [(idealGlue389_spec j).2.1])
    (fun n ↦ by simp_rw [fun j ↦ (idealGlue389_spec j).2.2.1]; exact grossRelation389_classes n) hm
  simpa only [fun j ↦ (idealGlue389_spec j).2.2.2] using h

end TauTrack.TernarySplit.Level389
