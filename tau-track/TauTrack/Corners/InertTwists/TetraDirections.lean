/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import TauCeti.GroupTheory.TriangleGroup.Polyhedral
public import Mathlib.Tactic.FinCases

/-!
# The four directions and the tetrahedral action

Use the numbering of Tau Ceti's tetrahedral triangle representation.
The square corner exchanges 0 with 1 and 2 with 3. The hexagonal
corner cycles 0, 1, 2. The two matrices below are the reductions of
S and ST used in `Corners/Integers/Platonic`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists

open Equiv Matrix TauCeti
open scoped MatrixGroups LinearAlgebra.Projectivization

local notation "V₃" => Fin 2 → ZMod 3
local notation "P₃" => ℙ (ZMod 3) (Fin 2 → ZMod 3)

/-- The ordered directions are ∞, 0, −1, 1. -/
def tetraVector : Fin 4 → (V₃) := ![![1,0], ![0,1], ![-1,1], ![1,1]]

private theorem tetra_ne : ∀ i, tetraVector i ≠ 0 := by decide

def tetraPoint (i : Fin 4) : P₃ := Projectivization.mk (ZMod 3) (tetraVector i) (tetra_ne i)

theorem tetraPoint_bijective : Function.Bijective tetraPoint := by
  have inj : Function.Injective tetraPoint := by
    intro i j h
    obtain ⟨a,e⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp h
    exact (by decide : ∀ i j (a : ZMod 3), a • tetraVector j = tetraVector i → i = j) i j a e
  apply inj.bijective_of_nat_card_le
  rw [Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod,Nat.card_fin]

/-- The square and hexagonal corner matrices modulo 3. -/
def tetraS : SL(2, ZMod 3) := ⟨!![0,-1;1,0], by decide⟩
def tetraST : SL(2, ZMod 3) := ⟨!![0,-1;1,1], by decide⟩

theorem tetraPoint_S (i : Fin 4) :
    tetraS • tetraPoint i = tetraPoint ((swap 0 1 * swap 2 3 : Perm (Fin 4)) i) := by
  rw [tetraPoint,tetraPoint,Projectivization.smul_mk,Projectivization.mk_eq_mk_iff']
  exact (by decide : ∀ i, ∃ a : ZMod 3,
    a • tetraVector ((swap 0 1 * swap 2 3 : Perm (Fin 4)) i) = tetraS • tetraVector i) i

theorem tetraPoint_ST (i : Fin 4) :
    tetraST • tetraPoint i = tetraPoint (([0,1,2] : List (Fin 4)).formPerm i) := by
  rw [tetraPoint,tetraPoint,Projectivization.smul_mk,Projectivization.mk_eq_mk_iff']
  exact (by decide : ∀ i, ∃ a : ZMod 3,
    a • tetraVector (([0,1,2] : List (Fin 4)).formPerm i) = tetraST • tetraVector i) i

private theorem tetraTriangle (g : TriangleGroup 2 3 3) :
    ∃ M : SL(2, ZMod 3), ∀ i, M • tetraPoint i = tetraPoint (TriangleGroup.tetrahedralRep g i) := by
  have gen : g ∈ Subgroup.closure {TriangleGroup.x 2 3 3,TriangleGroup.y 2 3 3} := by simp
  induction gen using Subgroup.closure_induction with
  | mem a h =>
    rcases h with rfl | h
    · rw [TriangleGroup.tetrahedralRep_x]
      exact ⟨tetraS,tetraPoint_S⟩
    rw [Set.mem_singleton_iff.mp h,TriangleGroup.tetrahedralRep_y]
    exact ⟨tetraST,tetraPoint_ST⟩
  | one => exact ⟨1,fun i => by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨A,hA⟩ := ha
    obtain ⟨B,hB⟩ := hb
    exact ⟨A*B,fun i => by rw [mul_smul,hB,hA,map_mul,Perm.mul_apply]⟩
  | inv a _ ha =>
    obtain ⟨A,hA⟩ := ha
    exact ⟨A⁻¹,fun i => by rw [map_inv,inv_smul_eq_iff,hA,← Perm.mul_apply,mul_inv_cancel,Perm.one_apply]⟩

/-- Every tetrahedral rotation acts by a determinant-one matrix. -/
theorem tetraPoint_action (π : alternatingGroup (Fin 4)) :
    ∃ M : SL(2, ZMod 3), ∀ i, M • tetraPoint i = tetraPoint (π.val i) := by
  obtain ⟨a,rfl⟩ := TriangleGroup.equivTetrahedral.surjective π
  rw [TriangleGroup.coe_equivTetrahedral_apply]
  exact tetraTriangle a

/-- The two nonzero values are well-defined on lines over 𝔽₃. -/
def tetraValue : Fin 4 → ZMod 3 := ![0,0,1,-1]

theorem tetraValue_S : ∀ i, tetraValue ((swap 0 1 * swap 2 3 : Perm (Fin 4)) i) =
    -tetraValue i := by decide

private theorem fixed_edge (π : Perm (Fin 4)) (even : π.sign = 1)
    (e : ∀ i, tetraValue (π i) = 0 ↔ tetraValue i = 0) :
    π = 1 ∨ π = swap 0 1 * swap 2 3 := by
  have h0 := (e 0).mpr rfl
  have h1 := (e 1).mpr rfl
  have h2 := (e 2).not.mpr (by decide)
  have h3 := (e 3).not.mpr (by decide)
  have h01 := π.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  have h23 := π.injective.ne (by decide : (2 : Fin 4) ≠ 3)
  have lo : ∀ i j, tetraValue i = 0 → tetraValue j = 0 → i ≠ j →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
  have hi : ∀ i j, tetraValue i ≠ 0 → tetraValue j ≠ 0 → i ≠ j →
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by decide
  rcases lo _ _ h0 h1 h01 with ⟨a,b⟩ | ⟨a,b⟩ <;>
    rcases hi _ _ h2 h3 h23 with ⟨c,d⟩ | ⟨c,d⟩
  · left
    apply Perm.ext
    intro i
    fin_cases i <;> simp [a,b,c,d]
  · have eq : π = swap 2 3 := by
      apply Perm.ext
      intro i
      fin_cases i <;> simp [a,b,c,d,swap_apply_def]
    rw [eq,Perm.sign_swap (by decide)] at even
    contradiction
  · have eq : π = swap 0 1 := by
      apply Perm.ext
      intro i
      fin_cases i <;> simp [a,b,c,d,swap_apply_def]
    rw [eq,Perm.sign_swap (by decide)] at even
    contradiction
  · right
    apply Perm.ext
    intro i
    fin_cases i <;> simp [a,b,c,d,swap_apply_def]

/-- Only the identity and the square corner preserve the unordered
null pair. The latter reverses the sign of the quadratic value. -/
theorem tetraEdge (π : alternatingGroup (Fin 4)) :
    (∀ i, tetraValue (π.val i) = 0 ↔ tetraValue i = 0) ↔
      π.val = 1 ∨ π.val = swap 0 1 * swap 2 3 := by
  refine ⟨fixed_edge _ (Perm.mem_alternatingGroup.mp π.property),?_⟩
  rintro (h|h) i
  · rw [h,Perm.one_apply]
  rw [h,tetraValue_S,neg_eq_zero]

end TauTrack.Corners.InertTwists
