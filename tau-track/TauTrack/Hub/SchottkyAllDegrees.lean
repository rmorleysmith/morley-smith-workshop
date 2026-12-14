import TauTrack.Hub.SchottkyCount
import TauTrack.S47.SchottkyCusp
import TauTrack.Siegel.SiegelPhiBridge
import TauTrack.Siegel.SiegelPhiNHom
import TauTrack.GrossZagier.YoshidaGenusTwo

/-!
# `J⁽ⁿ⁾ ≠ 0` in every degree `n ≥ 4`

`Hub/SchottkyCount.lean` proves `J⁽⁴⁾ ≠ 0` on the index type `Fin 4`, and `S46/Schottky.lean`
proves `Φ J⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾` on index types `n ⊕ Fin 1`. This file joins them.

* `schottky_reindex`: the Schottky form does not depend on the index type:
  `(schottky n).reindex e = schottky m` for `e : m ≃ n` (from `siegelTheta_submatrix_equiv`);
  `schottky_eq_zero_congr`, `schottky_ne_zero_congr`.
* `schottky_sum_ne_zero`: `J⁽ⁿ⁾ ≠ 0 ⟹ J⁽ⁿ⁺¹⁾ ≠ 0` (`Φ` is linear and `Φ J⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾`).
* `degEquivFin m : Deg m ≃ Fin (m + 1)`: the index types of `S47/SchottkyCusp.lean` against the
  standard ones.
* `schottky_deg_ne_zero`: **`schottky (Deg m) ≠ 0` for every `m ≥ 3`** (degree `m + 1 ≥ 4`);
  `schottky_fin_ne_zero`: **`schottky (Fin g) ≠ 0` for every `g ≥ 4`**;
  `schottky_ne_zero_of_card`: on every finite index type with at least four elements;
  `not_schottkyVanishes_of_card`: the same as a statement on theta series, `Θ⁽ⁿ⁾_{E₈}² ≠ Θ⁽ⁿ⁾_{D₁₆⁺}`
  somewhere on `ℍ_n`.

Statements of `S46/Schottky.lean` and `S47/SchottkyCusp.lean` with the non-vanishing hypothesis
discharged (the dimension facts `NoCuspForms (Deg 1) 8`, `NoCuspForms (Deg 2) 8` and the degree-3
theta identity `SchottkyVanishes … (Fin 3)` remain hypotheses; they are Igusa's):

* `not_noCuspForms_four`: `S₈(Γ₂) = S₈(Γ₃) = 0 ⟹ S₈(Γ₄) ≠ 0`;
* `not_noCuspForms_four_of_three`: `J⁽³⁾ = 0 ⟹ S₈(Γ₄) ≠ 0`;
* `exists_cusp_ne_zero_four`: under the two dimension facts, `J⁽⁴⁾` is a non-zero cusp form;
* `isCusp_and_ne_zero_schottky_four`: under the degree-3 theta identity, `J⁽⁴⁾` on
  `Fin 3 ⊕ Fin 1` is a non-zero cusp form;
* `schottky_deg_eq_zero_iff`: under the two dimension facts, `J` vanishes in degree `m + 1`
  exactly when `m + 1 ≤ 3`;
* `not_isCusp_schottky_deg`: `J⁽ⁿ⁾` is not a cusp form in any degree `n ≥ 5`;
* `not_forall_noCuspForms`: weight-8 cusp forms cannot vanish in all of the degrees `2, 3, 4`.

Classical (Igusa 1981; Kneser 1967). No novelty claimed.
-/

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SchottkyAllDegrees

open Matrix TauTrack.Siegel TauTrack.S44 TauTrack.S46 TauTrack.S47 TauCeti.IntegralLattice Module
  TauTrack.Hub.SchottkyCount

local notation "ΛE₈" => typeE₈RootLattice.realModel isPosDef_typeE₈RootLattice
local notation "ΛD₁₆" => TauCeti.IntegralLattice.realModel
  (checkerboardPlusLattice (8 * 2) (dvd_mul_right 8 2)) (isPosDef_checkerboardPlusLattice _ _)

/-! ## Independence of the index type -/

section Reindex

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The Schottky form does not depend on the index type.** -/
theorem schottky_reindex (e : m ≃ n) : (schottky n).reindex e = schottky m := by
  ext Z
  rw [SiegelModularForm.reindex_apply, schottky_apply, schottky_apply, reindexPoint_val,
    schottkyForm, schottkyForm, Matrix.reindex_apply,
    TauTrack.GrossZagier.YoshidaGenusTwo.siegelTheta_submatrix_equiv,
    TauTrack.GrossZagier.YoshidaGenusTwo.siegelTheta_submatrix_equiv]

theorem schottky_eq_zero_congr (e : m ≃ n) : schottky m = 0 ↔ schottky n = 0 := by
  constructor
  · intro h
    have h1 := schottky_reindex e.symm
    rw [h] at h1
    rw [← h1]
    ext Z
    rfl
  · intro h
    have h1 := schottky_reindex e
    rw [h] at h1
    rw [← h1]
    ext Z
    rfl

theorem schottky_ne_zero_congr (e : m ≃ n) : schottky m ≠ 0 ↔ schottky n ≠ 0 :=
  (schottky_eq_zero_congr e).not

/-- **`J⁽ⁿ⁾ ≠ 0 ⟹ J⁽ⁿ⁺¹⁾ ≠ 0`**, since `Φ J⁽ⁿ⁺¹⁾ = J⁽ⁿ⁾` and `Φ 0 = 0`. -/
theorem schottky_sum_ne_zero (h : schottky n ≠ 0) : schottky (n ⊕ Fin 1) ≠ 0 := by
  intro h0
  apply h
  rw [← phi_schottky, h0, SiegelModularForm.phi_zero]

end Reindex

/-! ## The index types `Deg m` and `Fin (m + 1)` -/

/-- `Deg m ≃ Fin (m + 1)`: the tower of `S47/SchottkyCusp.lean` against the standard index type. -/
def degEquivFin : (m : ℕ) → Deg m ≃ Fin (m + 1)
  | 0 => Equiv.refl (Fin 1)
  | m + 1 => (Equiv.sumCongr (degEquivFin m) (Equiv.refl (Fin 1))).trans finSumFinEquiv

/-! ## Non-vanishing in every degree `≥ 4` -/

/-- **`J⁽ᵐ⁺¹⁾ ≠ 0` for every `m ≥ 3`**, on the index types `Deg m`. -/
theorem schottky_deg_ne_zero (m : ℕ) (hm : 3 ≤ m) : schottky (Deg m) ≠ 0 := by
  induction m, hm using Nat.le_induction with
  | base => exact (schottky_ne_zero_congr (degEquivFin 3)).mpr schottky_four_ne_zero
  | succ m _ ih => exact schottky_sum_ne_zero ih

/-- **`J⁽ᵍ⁾ ≠ 0` for every `g ≥ 4`**, on the index types `Fin g`. -/
theorem schottky_fin_ne_zero (g : ℕ) (hg : 4 ≤ g) : schottky (Fin g) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  exact (schottky_ne_zero_congr (degEquivFin m)).mp (schottky_deg_ne_zero m (by omega))

/-- **`J⁽ⁿ⁾ ≠ 0` on every finite index type with at least four elements.** -/
theorem schottky_ne_zero_of_card (n : Type*) [Fintype n] [DecidableEq n]
    (hn : 4 ≤ Fintype.card n) : schottky n ≠ 0 :=
  (schottky_ne_zero_congr (Fintype.equivFin n)).mpr (schottky_fin_ne_zero _ hn)

/-- **`Θ⁽ⁿ⁾_{E₈}² ≠ Θ⁽ⁿ⁾_{D₁₆⁺}` in every degree `n ≥ 4`**: S44's `SchottkyVanishes` fails. -/
theorem not_schottkyVanishes_of_card (n : Type*) [Fintype n] [DecidableEq n]
    (hn : 4 ≤ Fintype.card n) : ¬ SchottkyVanishes ΛE₈ ΛD₁₆ n := fun h ↦
  schottky_ne_zero_of_card n hn (schottky_eq_zero_iff.2 h)

/-- In degree `n ≥ 4` there is a point of `ℍ_n` where the theta series of `E₈ ⊕ E₈` and `D₁₆⁺`
differ. -/
theorem exists_schottkyForm_ne_zero (n : Type*) [Fintype n] [DecidableEq n]
    (hn : 4 ≤ Fintype.card n) :
    ∃ Z : Matrix n n ℂ, IsSiegel Z ∧ schottkyForm ΛE₈ ΛD₁₆ Z ≠ 0 := by
  by_contra h
  push Not at h
  exact not_schottkyVanishes_of_card n hn h

/-- The degree-4 form on the index type `Fin 3 ⊕ Fin 1` of `S46.isCusp_schottky_four`. -/
theorem schottky_three_sum_one_ne_zero : schottky (Fin 3 ⊕ Fin 1) ≠ 0 :=
  schottky_ne_zero_of_card _ (by simp)

/-! ## `S46` and `S47` with the non-vanishing discharged -/

/-- **`J⁽⁴⁾` is a non-zero cusp form**, given that the theta series of `E₈ ⊕ E₈` and `D₁₆⁺` agree
in degree 3 (Igusa, Kneser). `S46.isCusp_schottky_four` with the non-vanishing added. -/
theorem isCusp_and_ne_zero_schottky_four (h3 : SchottkyVanishes ΛE₈ ΛD₁₆ (Fin 3)) :
    (schottky (Fin 3 ⊕ Fin 1)).IsCusp ∧ schottky (Fin 3 ⊕ Fin 1) ≠ 0 :=
  ⟨isCusp_schottky_four h3, schottky_three_sum_one_ne_zero⟩

/-- **`J⁽³⁾ = 0 ⟹ S₈(Γ₄) ≠ 0`**: `S47.not_noCuspForms_of_birth` at `m = 2`, with no
non-vanishing hypothesis. -/
theorem not_noCuspForms_four_of_three (h : schottky (Deg 2) = 0) :
    ¬ NoCuspForms (Deg 3) ((8 : ℕ) : ℤ) :=
  not_noCuspForms_of_birth h (schottky_deg_ne_zero 3 le_rfl)

/-- **`S₈(Γ₂) = S₈(Γ₃) = 0 ⟹ S₈(Γ₄) ≠ 0`**: `S47.not_noCuspForms_four` with the hypothesis
`J⁽⁴⁾ ≠ 0` discharged. -/
theorem not_noCuspForms_four (h2 : NoCuspForms (Deg 1) ((8 : ℕ) : ℤ))
    (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) : ¬ NoCuspForms (Deg 3) ((8 : ℕ) : ℤ) :=
  TauTrack.S47.not_noCuspForms_four h2 h3 (schottky_deg_ne_zero 3 le_rfl)

/-- **Under the two dimension facts, `J⁽⁴⁾` is a non-zero cusp form of weight 8.** -/
theorem exists_cusp_ne_zero_four (h2 : NoCuspForms (Deg 1) ((8 : ℕ) : ℤ))
    (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) :
    (schottky (Deg 3)).IsCusp ∧ schottky (Deg 3) ≠ 0 :=
  ⟨isCusp_schottky_four_of_noCusp h2 h3, schottky_deg_ne_zero 3 le_rfl⟩

/-- **Weight-8 cusp forms cannot vanish in all of the degrees 2, 3 and 4.** -/
theorem not_forall_noCuspForms :
    ¬ (NoCuspForms (Deg 1) ((8 : ℕ) : ℤ) ∧ NoCuspForms (Deg 2) ((8 : ℕ) : ℤ) ∧
      NoCuspForms (Deg 3) ((8 : ℕ) : ℤ)) := fun h ↦
  not_noCuspForms_four h.1 h.2.1 h.2.2

/-- **Under the two dimension facts, `J` vanishes in degree `m + 1` exactly when `m + 1 ≤ 3`.** -/
theorem schottky_deg_eq_zero_iff (h2 : NoCuspForms (Deg 1) ((8 : ℕ) : ℤ))
    (h3 : NoCuspForms (Deg 2) ((8 : ℕ) : ℤ)) (m : ℕ) : schottky (Deg m) = 0 ↔ m ≤ 2 := by
  constructor
  · intro h
    by_contra hm
    exact schottky_deg_ne_zero m (by omega) h
  · intro hm
    interval_cases m
    · exact schottky_one
    · exact schottky_two_eq_zero h2
    · exact schottky_three_eq_zero h2 h3

/-- **`J⁽ⁿ⁾` is not a cusp form in any degree `n ≥ 5`**: `Φ J⁽ⁿ⁾ = J⁽ⁿ⁻¹⁾ ≠ 0`. -/
theorem not_isCusp_schottky_deg (m : ℕ) (hm : 3 ≤ m) : ¬ (schottky (Deg (m + 1))).IsCusp :=
  fun h ↦ schottky_deg_ne_zero m hm (isCusp_schottky_iff.1 h)

/-- The same on a general index type: if `n` has at least four elements, `J` on `n ⊕ Fin 1` is
not a cusp form. -/
theorem not_isCusp_schottky_sum (n : Type*) [Fintype n] [DecidableEq n]
    (hn : 4 ≤ Fintype.card n) : ¬ (schottky (n ⊕ Fin 1)).IsCusp :=
  fun h ↦ schottky_ne_zero_of_card n hn (isCusp_schottky_iff.1 h)

/-- **If `J⁽ⁿ⁾` is a cusp form, then `n ≤ 4`** (index types `Deg m`, degree `m + 1`). -/
theorem le_of_isCusp_schottky_deg {m : ℕ} (h : (schottky (Deg (m + 1))).IsCusp) : m ≤ 2 := by
  by_contra hm
  exact not_isCusp_schottky_deg m (by omega) h


end TauTrack.Hub.SchottkyAllDegrees
