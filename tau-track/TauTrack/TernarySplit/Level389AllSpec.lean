import TauTrack.TernarySplit.Level389AllRows0
import TauTrack.TernarySplit.Level389AllRows1
import TauTrack.TernarySplit.Level389AllRows2
import TauTrack.TernarySplit.Quat389Lemmas

/-!
# Level 389: all 33 × 33 lattices `I_i⁻¹ I_j` as quaternion lattices

The full tables, for all `i, j : Fin 33`:

* `latAll389 i j : EvenQuatGram 389`: `L389_i_j` for `i ≤ j` and `L389_j_i` for `i > j`;
* `qglueAll389 i j : QuatGlue 389 (-2) (-389)`: `qglue389_i_j`, or the conjugate gluing
  `(qglue389_j_i).conj` for `i > j`;
* `glueAll389 i j : TernaryGlue 389`: `glue389_i_j`, or the swap `(glue389_j_i).swap`.

Theorems:

* `latt_qglueAll389`: **the lattice of `qglueAll389 i j` is `Ī_i I_j / nrd(I_min(i,j))`**, a rational
  multiple of `I_i⁻¹ I_j = Ī_i I_j / nrd(I_i)`;
* `leftOrder_qglueAll389`, `rightOrder_qglueAll389`: **its left order is `O_i` and its right
  order is `O_j`**;
* `qf_latAll389`: **`latAll389 i j` is the Gram matrix of `2 nrd / n` on the basis of
  `qglueAll389 i j`**;
* `glueAll389_spec`: `glueAll389 i j` glues `latAll389 i j` into `(S389 i, S389 j)` at `q = 389`;
* `qglueAll389_toTernaryGlue`: **`glueAll389 i j` has the lattice, the ternary forms and the
  gluing matrix of the quaternionic gluing `qglueAll389 i j`** (`General.QuatGlue`);
* `latAll389_comm`: `latAll389 i j = latAll389 j i`.

Classical links (recalled): Eichler's and Brandt's ideal classes of a definite quaternion algebra;
the lattices `I_i⁻¹ I_j` with the form `nrd / nrd(I_i⁻¹ I_j)` are those of Gross, *Heights and the
special values of L-series* (1987), §1–§5, and of Pizer's algorithm (1980).
-/

open Quaternion Matrix

namespace TauTrack.TernarySplit.Level389

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.Siegel.KleinQuadric
open TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.General
open TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.Gross389 TauTrack.TernarySplit.Quat389

set_option maxRecDepth 20000 in
/-- The upper table: the nine statements of `upRow389_k` for every `i ≤ j`. -/
theorem upRow389 (i j : Fin 33) (h : i ≤ j) :
    (glueUp389 i j).q = 389 ∧ (glueUp389 i j).S₁ = S389 i ∧ (glueUp389 i j).S₂ = S389 j ∧
      (glueUp389 i j).L = latUp389 i j ∧ (qglueUp389 i j).L = latUp389 i j ∧
      (qglueUp389 i j).toTernaryGlue.S₁ = (glueUp389 i j).S₁ ∧
      (qglueUp389 i j).toTernaryGlue.S₂ = (glueUp389 i j).S₂ ∧
      (qglueUp389 i j).toTernaryGlue.ι = (glueUp389 i j).ι ∧
      latt (qglueUp389 i j).b = prodLatt (sI389 i) (ideal389 i) (ideal389 j) := by
  fin_cases i
  · exact upRow389_0 j h
  · exact upRow389_1 j h
  · exact upRow389_2 j h
  · exact upRow389_3 j h
  · exact upRow389_4 j h
  · exact upRow389_5 j h
  · exact upRow389_6 j h
  · exact upRow389_7 j h
  · exact upRow389_8 j h
  · exact upRow389_9 j h
  · exact upRow389_10 j h
  · exact upRow389_11 j h
  · exact upRow389_12 j h
  · exact upRow389_13 j h
  · exact upRow389_14 j h
  · exact upRow389_15 j h
  · exact upRow389_16 j h
  · exact upRow389_17 j h
  · exact upRow389_18 j h
  · exact upRow389_19 j h
  · exact upRow389_20 j h
  · exact upRow389_21 j h
  · exact upRow389_22 j h
  · exact upRow389_23 j h
  · exact upRow389_24 j h
  · exact upRow389_25 j h
  · exact upRow389_26 j h
  · exact upRow389_27 j h
  · exact upRow389_28 j h
  · exact upRow389_29 j h
  · exact upRow389_30 j h
  · exact upRow389_31 j h
  · exact upRow389_32 j h

/-- **The lattices `I_i⁻¹ I_j`**, `i, j : Fin 33`, with the form `2 nrd / n`. -/
def latAll389 (i j : Fin 33) : EvenQuatGram 389 :=
  if i ≤ j then latUp389 i j else latUp389 j i

/-- **The quaternionic gluings** (`General.QuatGlue`) of the lattices `I_i⁻¹ I_j`. -/
noncomputable def qglueAll389 (i j : Fin 33) : QuatGlue 389 (-2) (-389) :=
  if i ≤ j then qglueUp389 i j else (qglueUp389 j i).conj

/-- **The ternary gluings** of the lattices `I_i⁻¹ I_j` into `(S389 i, S389 j)`. -/
noncomputable def glueAll389 (i j : Fin 33) : TernaryGlue 389 :=
  if i ≤ j then glueUp389 i j else (glueUp389 j i).swap

theorem latAll389_comm (i j : Fin 33) : latAll389 i j = latAll389 j i := by
  unfold latAll389
  split_ifs with h₁ h₂ h₂
  · rw [le_antisymm h₁ h₂]
  · rfl
  · rfl
  · exact absurd (le_total i j) (by tauto)

theorem latAll389_of_le {i j : Fin 33} (h : i ≤ j) : latAll389 i j = latUp389 i j := by
  simp [latAll389, h]

/-- **The lattice of `qglueAll389 i j` is `Ī_i I_j / nrd(I_min(i,j))`.** -/
theorem latt_qglueAll389 (i j : Fin 33) :
    latt (qglueAll389 i j).b = prodLatt (sI389 (min i j)) (ideal389 i) (ideal389 j) := by
  unfold qglueAll389
  split_ifs with h
  · rw [min_eq_left h]
    exact (upRow389 i j h).2.2.2.2.2.2.2.2
  · have h' : j ≤ i := le_of_lt (not_le.mp h)
    rw [min_eq_right h']
    exact latt_star_eq_prodLatt (upRow389 j i h').2.2.2.2.2.2.2.2

/-- **The left order of `I_i⁻¹ I_j` is `O_i`.** -/
theorem leftOrder_qglueAll389 (i j : Fin 33) :
    {x | ∀ y ∈ latt (qglueAll389 i j).b, x * y ∈ latt (qglueAll389 i j).b} =
      (order389 i : Set B389) := by
  unfold qglueAll389
  split_ifs with h
  · exact leftOrder_pair389 i j (upRow389 i j h).2.2.2.2.2.2.2.2
  · have h' : j ≤ i := le_of_lt (not_le.mp h)
    exact leftOrder_star (fun x hx ↦ star_mem_order389 i hx)
      (rightOrder_pair389 j i (upRow389 j i h').2.2.2.2.2.2.2.2)

/-- **The right order of `I_i⁻¹ I_j` is `O_j`.** -/
theorem rightOrder_qglueAll389 (i j : Fin 33) :
    {x | ∀ y ∈ latt (qglueAll389 i j).b, y * x ∈ latt (qglueAll389 i j).b} =
      (order389 j : Set B389) := by
  unfold qglueAll389
  split_ifs with h
  · exact rightOrder_pair389 i j (upRow389 i j h).2.2.2.2.2.2.2.2
  · have h' : j ≤ i := le_of_lt (not_le.mp h)
    exact rightOrder_star (fun x hx ↦ star_mem_order389 j hx)
      (leftOrder_pair389 j i (upRow389 j i h').2.2.2.2.2.2.2.2)

theorem qglueAll389_L (i j : Fin 33) : (qglueAll389 i j).L = latAll389 i j := by
  unfold qglueAll389 latAll389
  split_ifs with h
  · exact (upRow389 i j h).2.2.2.2.1
  · exact (upRow389 j i (le_of_lt (not_le.mp h))).2.2.2.2.1

/-- **`latAll389 i j` is the Gram matrix of `2 nrd / n` on the basis of `qglueAll389 i j`.** -/
theorem qf_latAll389 (i j : Fin 33) (x : Fin 4 → ℤ) :
    (qf (latAll389 i j).G (x 0) (x 1) (x 2) (x 3) : ℚ) =
      2 * qnrd (ofCoord (qglueAll389 i j).b x) / (qglueAll389 i j).n := by
  rw [← qglueAll389_L]
  exact (qglueAll389 i j).two_qnrd x

/-- `glueAll389 i j` glues `latAll389 i j` into `(S389 i, S389 j)` at `q = 389`. -/
theorem glueAll389_spec (i j : Fin 33) :
    (glueAll389 i j).q = 389 ∧ (glueAll389 i j).S₁ = S389 i ∧ (glueAll389 i j).S₂ = S389 j ∧
      (glueAll389 i j).L = latAll389 i j := by
  unfold glueAll389 latAll389
  split_ifs with h
  · obtain ⟨hq, h₁, h₂, hL, -⟩ := upRow389 i j h
    exact ⟨hq, h₁, h₂, hL⟩
  · obtain ⟨hq, h₁, h₂, hL, -⟩ := upRow389 j i (le_of_lt (not_le.mp h))
    exact ⟨hq, h₂, h₁, hL⟩

/-- **The gluings of `Level389*` are the quaternionic gluings**: `glueAll389 i j` has the lattice,
the two ternary forms and the gluing matrix of `(qglueAll389 i j).toTernaryGlue`. -/
theorem qglueAll389_toTernaryGlue (i j : Fin 33) :
    (qglueAll389 i j).toTernaryGlue.L = (glueAll389 i j).L ∧
      (qglueAll389 i j).toTernaryGlue.S₁ = (glueAll389 i j).S₁ ∧
      (qglueAll389 i j).toTernaryGlue.S₂ = (glueAll389 i j).S₂ ∧
      (qglueAll389 i j).toTernaryGlue.ι = (glueAll389 i j).ι := by
  unfold qglueAll389 glueAll389
  split_ifs with h
  · obtain ⟨-, -, -, hL, hQL, h₁, h₂, hι, -⟩ := upRow389 i j h
    exact ⟨hQL.trans hL.symm, h₁, h₂, hι⟩
  · obtain ⟨-, -, -, hL, hQL, h₁, h₂, hι, -⟩ := upRow389 j i (le_of_lt (not_le.mp h))
    obtain ⟨cL, c₁, c₂, cι⟩ := conj_toTernaryGlue (qglueUp389 j i)
    refine ⟨cL.trans ((hQL.trans hL.symm)), c₁.trans h₂, c₂.trans h₁, cι.trans ?_⟩
    show swapMat * (qglueUp389 j i).toTernaryGlue.ι = swapMat * (glueUp389 j i).ι
    rw [hι]

end TauTrack.TernarySplit.Level389
