import TauTrack.TernarySplit.Gross389Relation
import TauTrack.TernarySplit.Level389Pair00
import TauTrack.TernarySplit.Level389Pair01
import TauTrack.TernarySplit.Level389Pair02
import TauTrack.TernarySplit.Level389Pair03
import TauTrack.TernarySplit.Level389Pair04
import TauTrack.TernarySplit.Level389Pair05
import TauTrack.TernarySplit.Level389Pair06
import TauTrack.TernarySplit.Level389Pair07
import TauTrack.TernarySplit.Level389Pair08
import TauTrack.TernarySplit.Level389Pair09
import TauTrack.TernarySplit.Level389Pair10
import TauTrack.TernarySplit.Level389Pair11
import TauTrack.TernarySplit.Level389Pair12
import TauTrack.TernarySplit.Level389Pair13
import TauTrack.TernarySplit.Level389Pair14
import TauTrack.TernarySplit.Level389Pair15
import TauTrack.TernarySplit.Level389Pair16
import TauTrack.TernarySplit.Level389Pair17
import TauTrack.TernarySplit.Level389Pair18
import TauTrack.TernarySplit.Level389Pair19
import TauTrack.TernarySplit.Level389Pair20
import TauTrack.TernarySplit.Level389Pair21
import TauTrack.TernarySplit.Level389Pair22

/-!
# 389a1: the Böcherer sums of the genus-2 theta lift vanish

Let `I_0, …, I_32` be the left ideal classes of a maximal order of the quaternion algebra ramified
at `389` and `∞`, `φ` the 389a1 vector (`phi389`, the kernel of `B(2) + 2`), `w_i = |O_i^×|/2`,
and for an even quaternary lattice `L` and `D < 0` let
`S_L(D) = Σ_T r⁽²⁾_L(T)/#Aut⁺(T)` (`PrimeLevelDuality.orbitalSum`), the sum over the reduced even
binary forms of discriminant `D` (Böcherer's class-weighted sum of genus-2 Fourier coefficients).
Indices `s, t : Fin 22` run over the 22 classes `i = supp389 s` with `φ_i ≠ 0`, and
`a_s = φ_i/w_i` (`a389`).

* `bocherer389_row`: **for every class `i` with `φ_i ≠ 0` and every `D < 0`,
  `Σ_j (φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0`**: each row `Σ_j (φ_j/w_j) θ⁽²⁾_{I_i⁻¹ I_j}` has vanishing
  Böcherer sums.
* `bocherer389_bilinear`: `Σ_{i,j} x_i (φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0` for every vector `x`.
* `bocherer389`: **`Σ_{i,j} (φ_i/w_i)(φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0` for every `D < 0`**: the
  Böcherer sums of the genus-2 theta series `Σ_{i,j} (φ_i φ_j / w_i w_j) θ⁽²⁾_{I_i⁻¹ I_j}`
  attached to `(f, f)`, `f` the newform of 389a1, vanish at every negative discriminant.

Proof. The 253 lattices `I_i⁻¹ I_j`, `i ≤ j` in the support, are glued to `(S_i, S_j)`
(`TernarySplit/Level389Pair*.lean`, by `TernaryGlue.ofCert`); for `i > j` the gluing is the swap
of that of `I_j⁻¹ I_i` (`TernaryGlue.swap`, conjugation `x ↦ x̄`). For a fixed row the first
factor `S_i` is shared, and `Σ_j (φ_j/w_j) R_{S_j}(n) = 0` for every `n` (Gross's relation,
`Gross389.grossRelation389_classes`), so `TernaryGlue.sum_orbitalSum_eq_zero` gives the row. The
row form is used rather than `TernaryGlue.sum_sum_orbitalSum_eq_zero` because it is stronger (it
holds for each row separately) and needs the same gluings; the bilinear sums follow by summing.

**The vanishing is arithmetic, not a symmetry.** At the levels 37, 43, 53 and 61 of
`TernarySplit/Level*.lean` the corresponding genus-2 sums vanish because the vector is
anti-invariant under the involution `w : I ↦ I𝔓` of the classes, whose eigenvalue is the sign of
the functional equation (there `−1`), so the terms cancel in pairs `S_L = S_{L𝔓}` (Klein/Hodge
duality). For 389a1 the sign is `+1` and the rank is 2: `φ` is `w`-invariant and no pairing of
terms cancels. The vanishing comes from Gross's relation, i.e. from `L(f, 1) = 0`. Among the cases
treated in this folder it is the first of this kind (sign `+1`, rank 2).

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987);
S. Böcherer and R. Schulze-Pillot, *Siegel modular forms and theta series attached to quaternion
algebras* (Nagoya Math. J. 121, 1991; part II, 1997), where the Böcherer sums of the genus-2 theta
series attached to pairs of eigenvectors are related to central `L`-values; J. Sturm (1987) for the
bound used in Gross's relation.
-/

open Matrix
open scoped BigOperators

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.Gross389
open TauTrack.GrossZagier.PrimeLevelDuality

/-! ## The support of `φ` -/

/-- The 22 classes with `φ_i ≠ 0`. -/
def supp389 : Fin 22 → Fin 33 := ![3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 18, 19, 22, 23, 24, 25, 27, 29, 30, 31]

/-- A left inverse of `supp389`. -/
def suppIdx389 : Fin 33 → Fin 22 := ![0, 0, 0, 0, 1, 2, 3, 0, 4, 5, 6, 7, 8, 9, 10, 11, 0, 0, 12, 13, 0, 0, 14, 15, 16, 17, 0, 18, 0, 19, 20, 21, 0]

theorem supp389_injective : Function.Injective supp389 :=
  Function.LeftInverse.injective (g := suppIdx389) (by decide)

theorem phi389_eq_zero_of_not_mem (i : Fin 33) (hi : i ∉ Finset.univ.image supp389) :
    phi389 i = 0 := by
  revert i
  decide +kernel

/-- Sums over the classes of functions vanishing off the support of `φ`. -/
theorem sum_supp389 (f : Fin 33 → ℚ) (hf : ∀ i, phi389 i = 0 → f i = 0) :
    ∑ s, f (supp389 s) = ∑ i, f i := by
  rw [← Finset.sum_image fun x _ y _ h ↦ supp389_injective h]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hf i (phi389_eq_zero_of_not_mem i hi)

/-- The weights `a_s = φ_i/w_i`, `i = supp389 s`. -/
def a389 (s : Fin 22) : ℚ := (phi389 (supp389 s) : ℚ) / w389 (supp389 s)

/-- **Gross's relation on the support**: `Σ_s a_s·R_{S_(supp s)}(n) = 0` for every `n`. -/
theorem grossRelation389_supp (n : ℕ) : ∑ s, a389 s * R (S389 (supp389 s)) n = 0 := by
  have h := grossRelation389_classes n
  rwa [← sum_supp389 (fun i ↦ (phi389 i : ℚ) / w389 i * R (S389 i) n) (fun i hi ↦ by simp [hi])] at h

/-! ## The lattices `I_i⁻¹ I_j` and their gluings -/

/-- **The lattices `I_i⁻¹ I_j`** for `i = supp s`, `j = supp t`, with the form
`2 nrd / nrd(I_i⁻¹ I_j)`. For `s > t` the entry is `L389_j_i`: the conjugation `x ↦ x̄` carries
`I_j⁻¹ I_i` onto a rational multiple of `I_i⁻¹ I_j` and preserves the normalised form, so in the
conjugate basis the two Gram matrices are equal (checked in the generator). -/
def pairLattice389 : Fin 22 → Fin 22 → EvenQuatGram 389 :=
  ![![L389_3_3, L389_3_4, L389_3_5, L389_3_6, L389_3_8, L389_3_9, L389_3_10, L389_3_11,
      L389_3_12, L389_3_13, L389_3_14, L389_3_15, L389_3_18, L389_3_19, L389_3_22, L389_3_23,
      L389_3_24, L389_3_25, L389_3_27, L389_3_29, L389_3_30, L389_3_31],
    ![L389_3_4, L389_4_4, L389_4_5, L389_4_6, L389_4_8, L389_4_9, L389_4_10, L389_4_11,
      L389_4_12, L389_4_13, L389_4_14, L389_4_15, L389_4_18, L389_4_19, L389_4_22, L389_4_23,
      L389_4_24, L389_4_25, L389_4_27, L389_4_29, L389_4_30, L389_4_31],
    ![L389_3_5, L389_4_5, L389_5_5, L389_5_6, L389_5_8, L389_5_9, L389_5_10, L389_5_11,
      L389_5_12, L389_5_13, L389_5_14, L389_5_15, L389_5_18, L389_5_19, L389_5_22, L389_5_23,
      L389_5_24, L389_5_25, L389_5_27, L389_5_29, L389_5_30, L389_5_31],
    ![L389_3_6, L389_4_6, L389_5_6, L389_6_6, L389_6_8, L389_6_9, L389_6_10, L389_6_11,
      L389_6_12, L389_6_13, L389_6_14, L389_6_15, L389_6_18, L389_6_19, L389_6_22, L389_6_23,
      L389_6_24, L389_6_25, L389_6_27, L389_6_29, L389_6_30, L389_6_31],
    ![L389_3_8, L389_4_8, L389_5_8, L389_6_8, L389_8_8, L389_8_9, L389_8_10, L389_8_11,
      L389_8_12, L389_8_13, L389_8_14, L389_8_15, L389_8_18, L389_8_19, L389_8_22, L389_8_23,
      L389_8_24, L389_8_25, L389_8_27, L389_8_29, L389_8_30, L389_8_31],
    ![L389_3_9, L389_4_9, L389_5_9, L389_6_9, L389_8_9, L389_9_9, L389_9_10, L389_9_11,
      L389_9_12, L389_9_13, L389_9_14, L389_9_15, L389_9_18, L389_9_19, L389_9_22, L389_9_23,
      L389_9_24, L389_9_25, L389_9_27, L389_9_29, L389_9_30, L389_9_31],
    ![L389_3_10, L389_4_10, L389_5_10, L389_6_10, L389_8_10, L389_9_10, L389_10_10, L389_10_11,
      L389_10_12, L389_10_13, L389_10_14, L389_10_15, L389_10_18, L389_10_19, L389_10_22,
      L389_10_23, L389_10_24, L389_10_25, L389_10_27, L389_10_29, L389_10_30, L389_10_31],
    ![L389_3_11, L389_4_11, L389_5_11, L389_6_11, L389_8_11, L389_9_11, L389_10_11, L389_11_11,
      L389_11_12, L389_11_13, L389_11_14, L389_11_15, L389_11_18, L389_11_19, L389_11_22,
      L389_11_23, L389_11_24, L389_11_25, L389_11_27, L389_11_29, L389_11_30, L389_11_31],
    ![L389_3_12, L389_4_12, L389_5_12, L389_6_12, L389_8_12, L389_9_12, L389_10_12, L389_11_12,
      L389_12_12, L389_12_13, L389_12_14, L389_12_15, L389_12_18, L389_12_19, L389_12_22,
      L389_12_23, L389_12_24, L389_12_25, L389_12_27, L389_12_29, L389_12_30, L389_12_31],
    ![L389_3_13, L389_4_13, L389_5_13, L389_6_13, L389_8_13, L389_9_13, L389_10_13, L389_11_13,
      L389_12_13, L389_13_13, L389_13_14, L389_13_15, L389_13_18, L389_13_19, L389_13_22,
      L389_13_23, L389_13_24, L389_13_25, L389_13_27, L389_13_29, L389_13_30, L389_13_31],
    ![L389_3_14, L389_4_14, L389_5_14, L389_6_14, L389_8_14, L389_9_14, L389_10_14, L389_11_14,
      L389_12_14, L389_13_14, L389_14_14, L389_14_15, L389_14_18, L389_14_19, L389_14_22,
      L389_14_23, L389_14_24, L389_14_25, L389_14_27, L389_14_29, L389_14_30, L389_14_31],
    ![L389_3_15, L389_4_15, L389_5_15, L389_6_15, L389_8_15, L389_9_15, L389_10_15, L389_11_15,
      L389_12_15, L389_13_15, L389_14_15, L389_15_15, L389_15_18, L389_15_19, L389_15_22,
      L389_15_23, L389_15_24, L389_15_25, L389_15_27, L389_15_29, L389_15_30, L389_15_31],
    ![L389_3_18, L389_4_18, L389_5_18, L389_6_18, L389_8_18, L389_9_18, L389_10_18, L389_11_18,
      L389_12_18, L389_13_18, L389_14_18, L389_15_18, L389_18_18, L389_18_19, L389_18_22,
      L389_18_23, L389_18_24, L389_18_25, L389_18_27, L389_18_29, L389_18_30, L389_18_31],
    ![L389_3_19, L389_4_19, L389_5_19, L389_6_19, L389_8_19, L389_9_19, L389_10_19, L389_11_19,
      L389_12_19, L389_13_19, L389_14_19, L389_15_19, L389_18_19, L389_19_19, L389_19_22,
      L389_19_23, L389_19_24, L389_19_25, L389_19_27, L389_19_29, L389_19_30, L389_19_31],
    ![L389_3_22, L389_4_22, L389_5_22, L389_6_22, L389_8_22, L389_9_22, L389_10_22, L389_11_22,
      L389_12_22, L389_13_22, L389_14_22, L389_15_22, L389_18_22, L389_19_22, L389_22_22,
      L389_22_23, L389_22_24, L389_22_25, L389_22_27, L389_22_29, L389_22_30, L389_22_31],
    ![L389_3_23, L389_4_23, L389_5_23, L389_6_23, L389_8_23, L389_9_23, L389_10_23, L389_11_23,
      L389_12_23, L389_13_23, L389_14_23, L389_15_23, L389_18_23, L389_19_23, L389_22_23,
      L389_23_23, L389_23_24, L389_23_25, L389_23_27, L389_23_29, L389_23_30, L389_23_31],
    ![L389_3_24, L389_4_24, L389_5_24, L389_6_24, L389_8_24, L389_9_24, L389_10_24, L389_11_24,
      L389_12_24, L389_13_24, L389_14_24, L389_15_24, L389_18_24, L389_19_24, L389_22_24,
      L389_23_24, L389_24_24, L389_24_25, L389_24_27, L389_24_29, L389_24_30, L389_24_31],
    ![L389_3_25, L389_4_25, L389_5_25, L389_6_25, L389_8_25, L389_9_25, L389_10_25, L389_11_25,
      L389_12_25, L389_13_25, L389_14_25, L389_15_25, L389_18_25, L389_19_25, L389_22_25,
      L389_23_25, L389_24_25, L389_25_25, L389_25_27, L389_25_29, L389_25_30, L389_25_31],
    ![L389_3_27, L389_4_27, L389_5_27, L389_6_27, L389_8_27, L389_9_27, L389_10_27, L389_11_27,
      L389_12_27, L389_13_27, L389_14_27, L389_15_27, L389_18_27, L389_19_27, L389_22_27,
      L389_23_27, L389_24_27, L389_25_27, L389_27_27, L389_27_29, L389_27_30, L389_27_31],
    ![L389_3_29, L389_4_29, L389_5_29, L389_6_29, L389_8_29, L389_9_29, L389_10_29, L389_11_29,
      L389_12_29, L389_13_29, L389_14_29, L389_15_29, L389_18_29, L389_19_29, L389_22_29,
      L389_23_29, L389_24_29, L389_25_29, L389_27_29, L389_29_29, L389_29_30, L389_29_31],
    ![L389_3_30, L389_4_30, L389_5_30, L389_6_30, L389_8_30, L389_9_30, L389_10_30, L389_11_30,
      L389_12_30, L389_13_30, L389_14_30, L389_15_30, L389_18_30, L389_19_30, L389_22_30,
      L389_23_30, L389_24_30, L389_25_30, L389_27_30, L389_29_30, L389_30_30, L389_30_31],
    ![L389_3_31, L389_4_31, L389_5_31, L389_6_31, L389_8_31, L389_9_31, L389_10_31, L389_11_31,
      L389_12_31, L389_13_31, L389_14_31, L389_15_31, L389_18_31, L389_19_31, L389_22_31,
      L389_23_31, L389_24_31, L389_25_31, L389_27_31, L389_29_31, L389_30_31, L389_31_31]]

/-- Their gluings into `(S_i, S_j)`; for `s > t` the swap (`TernaryGlue.swap`) of the gluing of
`I_j⁻¹ I_i`, which is the gluing in the conjugate basis. -/
def pairGlue389 : Fin 22 → Fin 22 → TernaryGlue 389 :=
  ![![glue389_3_3, glue389_3_4, glue389_3_5, glue389_3_6, glue389_3_8, glue389_3_9, glue389_3_10,
      glue389_3_11, glue389_3_12, glue389_3_13, glue389_3_14, glue389_3_15, glue389_3_18,
      glue389_3_19, glue389_3_22, glue389_3_23, glue389_3_24, glue389_3_25, glue389_3_27,
      glue389_3_29, glue389_3_30, glue389_3_31],
    ![(glue389_3_4).swap, glue389_4_4, glue389_4_5, glue389_4_6, glue389_4_8, glue389_4_9,
      glue389_4_10, glue389_4_11, glue389_4_12, glue389_4_13, glue389_4_14, glue389_4_15,
      glue389_4_18, glue389_4_19, glue389_4_22, glue389_4_23, glue389_4_24, glue389_4_25,
      glue389_4_27, glue389_4_29, glue389_4_30, glue389_4_31],
    ![(glue389_3_5).swap, (glue389_4_5).swap, glue389_5_5, glue389_5_6, glue389_5_8, glue389_5_9,
      glue389_5_10, glue389_5_11, glue389_5_12, glue389_5_13, glue389_5_14, glue389_5_15,
      glue389_5_18, glue389_5_19, glue389_5_22, glue389_5_23, glue389_5_24, glue389_5_25,
      glue389_5_27, glue389_5_29, glue389_5_30, glue389_5_31],
    ![(glue389_3_6).swap, (glue389_4_6).swap, (glue389_5_6).swap, glue389_6_6, glue389_6_8,
      glue389_6_9, glue389_6_10, glue389_6_11, glue389_6_12, glue389_6_13, glue389_6_14,
      glue389_6_15, glue389_6_18, glue389_6_19, glue389_6_22, glue389_6_23, glue389_6_24,
      glue389_6_25, glue389_6_27, glue389_6_29, glue389_6_30, glue389_6_31],
    ![(glue389_3_8).swap, (glue389_4_8).swap, (glue389_5_8).swap, (glue389_6_8).swap,
      glue389_8_8, glue389_8_9, glue389_8_10, glue389_8_11, glue389_8_12, glue389_8_13,
      glue389_8_14, glue389_8_15, glue389_8_18, glue389_8_19, glue389_8_22, glue389_8_23,
      glue389_8_24, glue389_8_25, glue389_8_27, glue389_8_29, glue389_8_30, glue389_8_31],
    ![(glue389_3_9).swap, (glue389_4_9).swap, (glue389_5_9).swap, (glue389_6_9).swap,
      (glue389_8_9).swap, glue389_9_9, glue389_9_10, glue389_9_11, glue389_9_12, glue389_9_13,
      glue389_9_14, glue389_9_15, glue389_9_18, glue389_9_19, glue389_9_22, glue389_9_23,
      glue389_9_24, glue389_9_25, glue389_9_27, glue389_9_29, glue389_9_30, glue389_9_31],
    ![(glue389_3_10).swap, (glue389_4_10).swap, (glue389_5_10).swap, (glue389_6_10).swap,
      (glue389_8_10).swap, (glue389_9_10).swap, glue389_10_10, glue389_10_11, glue389_10_12,
      glue389_10_13, glue389_10_14, glue389_10_15, glue389_10_18, glue389_10_19, glue389_10_22,
      glue389_10_23, glue389_10_24, glue389_10_25, glue389_10_27, glue389_10_29, glue389_10_30,
      glue389_10_31],
    ![(glue389_3_11).swap, (glue389_4_11).swap, (glue389_5_11).swap, (glue389_6_11).swap,
      (glue389_8_11).swap, (glue389_9_11).swap, (glue389_10_11).swap, glue389_11_11,
      glue389_11_12, glue389_11_13, glue389_11_14, glue389_11_15, glue389_11_18, glue389_11_19,
      glue389_11_22, glue389_11_23, glue389_11_24, glue389_11_25, glue389_11_27, glue389_11_29,
      glue389_11_30, glue389_11_31],
    ![(glue389_3_12).swap, (glue389_4_12).swap, (glue389_5_12).swap, (glue389_6_12).swap,
      (glue389_8_12).swap, (glue389_9_12).swap, (glue389_10_12).swap, (glue389_11_12).swap,
      glue389_12_12, glue389_12_13, glue389_12_14, glue389_12_15, glue389_12_18, glue389_12_19,
      glue389_12_22, glue389_12_23, glue389_12_24, glue389_12_25, glue389_12_27, glue389_12_29,
      glue389_12_30, glue389_12_31],
    ![(glue389_3_13).swap, (glue389_4_13).swap, (glue389_5_13).swap, (glue389_6_13).swap,
      (glue389_8_13).swap, (glue389_9_13).swap, (glue389_10_13).swap, (glue389_11_13).swap,
      (glue389_12_13).swap, glue389_13_13, glue389_13_14, glue389_13_15, glue389_13_18,
      glue389_13_19, glue389_13_22, glue389_13_23, glue389_13_24, glue389_13_25, glue389_13_27,
      glue389_13_29, glue389_13_30, glue389_13_31],
    ![(glue389_3_14).swap, (glue389_4_14).swap, (glue389_5_14).swap, (glue389_6_14).swap,
      (glue389_8_14).swap, (glue389_9_14).swap, (glue389_10_14).swap, (glue389_11_14).swap,
      (glue389_12_14).swap, (glue389_13_14).swap, glue389_14_14, glue389_14_15, glue389_14_18,
      glue389_14_19, glue389_14_22, glue389_14_23, glue389_14_24, glue389_14_25, glue389_14_27,
      glue389_14_29, glue389_14_30, glue389_14_31],
    ![(glue389_3_15).swap, (glue389_4_15).swap, (glue389_5_15).swap, (glue389_6_15).swap,
      (glue389_8_15).swap, (glue389_9_15).swap, (glue389_10_15).swap, (glue389_11_15).swap,
      (glue389_12_15).swap, (glue389_13_15).swap, (glue389_14_15).swap, glue389_15_15,
      glue389_15_18, glue389_15_19, glue389_15_22, glue389_15_23, glue389_15_24, glue389_15_25,
      glue389_15_27, glue389_15_29, glue389_15_30, glue389_15_31],
    ![(glue389_3_18).swap, (glue389_4_18).swap, (glue389_5_18).swap, (glue389_6_18).swap,
      (glue389_8_18).swap, (glue389_9_18).swap, (glue389_10_18).swap, (glue389_11_18).swap,
      (glue389_12_18).swap, (glue389_13_18).swap, (glue389_14_18).swap, (glue389_15_18).swap,
      glue389_18_18, glue389_18_19, glue389_18_22, glue389_18_23, glue389_18_24, glue389_18_25,
      glue389_18_27, glue389_18_29, glue389_18_30, glue389_18_31],
    ![(glue389_3_19).swap, (glue389_4_19).swap, (glue389_5_19).swap, (glue389_6_19).swap,
      (glue389_8_19).swap, (glue389_9_19).swap, (glue389_10_19).swap, (glue389_11_19).swap,
      (glue389_12_19).swap, (glue389_13_19).swap, (glue389_14_19).swap, (glue389_15_19).swap,
      (glue389_18_19).swap, glue389_19_19, glue389_19_22, glue389_19_23, glue389_19_24,
      glue389_19_25, glue389_19_27, glue389_19_29, glue389_19_30, glue389_19_31],
    ![(glue389_3_22).swap, (glue389_4_22).swap, (glue389_5_22).swap, (glue389_6_22).swap,
      (glue389_8_22).swap, (glue389_9_22).swap, (glue389_10_22).swap, (glue389_11_22).swap,
      (glue389_12_22).swap, (glue389_13_22).swap, (glue389_14_22).swap, (glue389_15_22).swap,
      (glue389_18_22).swap, (glue389_19_22).swap, glue389_22_22, glue389_22_23, glue389_22_24,
      glue389_22_25, glue389_22_27, glue389_22_29, glue389_22_30, glue389_22_31],
    ![(glue389_3_23).swap, (glue389_4_23).swap, (glue389_5_23).swap, (glue389_6_23).swap,
      (glue389_8_23).swap, (glue389_9_23).swap, (glue389_10_23).swap, (glue389_11_23).swap,
      (glue389_12_23).swap, (glue389_13_23).swap, (glue389_14_23).swap, (glue389_15_23).swap,
      (glue389_18_23).swap, (glue389_19_23).swap, (glue389_22_23).swap, glue389_23_23,
      glue389_23_24, glue389_23_25, glue389_23_27, glue389_23_29, glue389_23_30, glue389_23_31],
    ![(glue389_3_24).swap, (glue389_4_24).swap, (glue389_5_24).swap, (glue389_6_24).swap,
      (glue389_8_24).swap, (glue389_9_24).swap, (glue389_10_24).swap, (glue389_11_24).swap,
      (glue389_12_24).swap, (glue389_13_24).swap, (glue389_14_24).swap, (glue389_15_24).swap,
      (glue389_18_24).swap, (glue389_19_24).swap, (glue389_22_24).swap, (glue389_23_24).swap,
      glue389_24_24, glue389_24_25, glue389_24_27, glue389_24_29, glue389_24_30, glue389_24_31],
    ![(glue389_3_25).swap, (glue389_4_25).swap, (glue389_5_25).swap, (glue389_6_25).swap,
      (glue389_8_25).swap, (glue389_9_25).swap, (glue389_10_25).swap, (glue389_11_25).swap,
      (glue389_12_25).swap, (glue389_13_25).swap, (glue389_14_25).swap, (glue389_15_25).swap,
      (glue389_18_25).swap, (glue389_19_25).swap, (glue389_22_25).swap, (glue389_23_25).swap,
      (glue389_24_25).swap, glue389_25_25, glue389_25_27, glue389_25_29, glue389_25_30,
      glue389_25_31],
    ![(glue389_3_27).swap, (glue389_4_27).swap, (glue389_5_27).swap, (glue389_6_27).swap,
      (glue389_8_27).swap, (glue389_9_27).swap, (glue389_10_27).swap, (glue389_11_27).swap,
      (glue389_12_27).swap, (glue389_13_27).swap, (glue389_14_27).swap, (glue389_15_27).swap,
      (glue389_18_27).swap, (glue389_19_27).swap, (glue389_22_27).swap, (glue389_23_27).swap,
      (glue389_24_27).swap, (glue389_25_27).swap, glue389_27_27, glue389_27_29, glue389_27_30,
      glue389_27_31],
    ![(glue389_3_29).swap, (glue389_4_29).swap, (glue389_5_29).swap, (glue389_6_29).swap,
      (glue389_8_29).swap, (glue389_9_29).swap, (glue389_10_29).swap, (glue389_11_29).swap,
      (glue389_12_29).swap, (glue389_13_29).swap, (glue389_14_29).swap, (glue389_15_29).swap,
      (glue389_18_29).swap, (glue389_19_29).swap, (glue389_22_29).swap, (glue389_23_29).swap,
      (glue389_24_29).swap, (glue389_25_29).swap, (glue389_27_29).swap, glue389_29_29,
      glue389_29_30, glue389_29_31],
    ![(glue389_3_30).swap, (glue389_4_30).swap, (glue389_5_30).swap, (glue389_6_30).swap,
      (glue389_8_30).swap, (glue389_9_30).swap, (glue389_10_30).swap, (glue389_11_30).swap,
      (glue389_12_30).swap, (glue389_13_30).swap, (glue389_14_30).swap, (glue389_15_30).swap,
      (glue389_18_30).swap, (glue389_19_30).swap, (glue389_22_30).swap, (glue389_23_30).swap,
      (glue389_24_30).swap, (glue389_25_30).swap, (glue389_27_30).swap, (glue389_29_30).swap,
      glue389_30_30, glue389_30_31],
    ![(glue389_3_31).swap, (glue389_4_31).swap, (glue389_5_31).swap, (glue389_6_31).swap,
      (glue389_8_31).swap, (glue389_9_31).swap, (glue389_10_31).swap, (glue389_11_31).swap,
      (glue389_12_31).swap, (glue389_13_31).swap, (glue389_14_31).swap, (glue389_15_31).swap,
      (glue389_18_31).swap, (glue389_19_31).swap, (glue389_22_31).swap, (glue389_23_31).swap,
      (glue389_24_31).swap, (glue389_25_31).swap, (glue389_27_31).swap, (glue389_29_31).swap,
      (glue389_30_31).swap, glue389_31_31]]

theorem pairGlue389_spec (s t : Fin 22) :
    (pairGlue389 s t).q = 389 ∧ (pairGlue389 s t).S₁ = S389 (supp389 s) ∧
      (pairGlue389 s t).S₂ = S389 (supp389 t) ∧ (pairGlue389 s t).L = pairLattice389 s t := by
  fin_cases s <;> fin_cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Vanishing -/

/-- **Every row vanishes**: for every class `i` with `φ_i ≠ 0` and every `D < 0`,
`Σ_j (φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0`. -/
theorem bocherer389_row (s : Fin 22) {D : ℤ} (hD : D < 0) :
    ∑ t, a389 t * orbitalSum (pairLattice389 s t).G D = 0 := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ D = -(m : ℤ) := ⟨D.natAbs, by omega, by omega⟩
  have h := TernaryGlue.sum_orbitalSum_eq_zero (pairGlue389 s) a389 (q := 389)
    (fun t ↦ (pairGlue389_spec s t).1) (R (S389 (supp389 s)))
    (fun t n ↦ by rw [(pairGlue389_spec s t).2.1])
    (fun n ↦ by simp_rw [fun t ↦ (pairGlue389_spec s t).2.2.1]; exact grossRelation389_supp n) hm
  simpa only [fun t ↦ (pairGlue389_spec s t).2.2.2] using h

/-- **The bilinear sums vanish**: `Σ_{s,t} x_s·a_t·S_{I_i⁻¹ I_j}(D) = 0` for every `x` and
every `D < 0`. -/
theorem bocherer389_bilinear (x : Fin 22 → ℚ) {D : ℤ} (hD : D < 0) :
    ∑ s, ∑ t, x s * a389 t * orbitalSum (pairLattice389 s t).G D = 0 := by
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, bocherer389_row s hD, mul_zero]

/-- **The Böcherer sums of the genus-2 theta lift of 389a1 vanish**: for every `D < 0`,
`Σ_{i,j} (φ_i/w_i)(φ_j/w_j)·S_{I_i⁻¹ I_j}(D) = 0`, the sum over the classes with `φ ≠ 0` (the
others contribute nothing). -/
theorem bocherer389 {D : ℤ} (hD : D < 0) :
    ∑ s, ∑ t, a389 s * a389 t * orbitalSum (pairLattice389 s t).G D = 0 :=
  bocherer389_bilinear a389 hD

end TauTrack.TernarySplit.Level389
