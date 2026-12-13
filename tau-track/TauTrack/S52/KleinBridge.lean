import TauTrack.Siegel.KleinQuadric
import TauTrack.S52.MaskBridge
import TauTrack.S43.Subtori

/-!
# Klein Quadric Bridge: `Siegel.KleinQuadric` ↔ `S52.MaskBridge` (`⋀² ℚ⁴`) ↔ `S43.Subtori` (`pluckerZ`)

Unifies the three coordinate realizations of `Λ²` of a 4-space across `TauTrack`:

1. **`Siegel.KleinQuadric` ↔ `S52.MaskBridge` (`⋀[ℚ]^2 (Fin 4 → ℚ)`)**:
   - `maskToKleinPerm := Equiv.swap (2 : Fin 6) 3` translates between the bitmask ordering
     `{0,1}, {0,2}, {1,2}, {0,3}, {1,3}, {2,3}` (`masks 4 2 = [3, 5, 6, 9, 10, 12]`) and the
     lexicographic Klein ordering `pI/pJ` (`(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`).
   - `kleinCoordsEquiv : ⋀[ℚ]^2 (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 6 → ℚ)` identifies Mathlib's exterior
     square with `Fin 6 → ℚ`, mapping every basis bivector `pairVec a b hab` to `Pi.single k 1`
     with `(pI k, pJ k) = (a, b)`.

2. **`Siegel.KleinQuadric` ↔ `S43.Subtori` (`pluckerZ` & `S42.wedgeWith`)**:
   - `kleinToWeightTwoIndex : Fin 6 ≃ Fin 3 ⊕ Fin 3` maps `(0,1,2,3,4,5)` to
     `(inl 0, inl 1, inl 2, inr 2, inr 1, inr 0)`.
   - `kleinToLatticeEquiv : (Fin 6 → ℤ) ≃ₗ[ℤ] StandardWeightOne.Lattice (Fin 3)` identifies
     `KleinQuadric.pluckerVec (u ∘ fin4EquivSum2) (v ∘ fin4EquivSum2)` with `S43.pluckerZ u v`
     (`kleinToLatticeEquiv_pluckerVec`).
   - Over `ℂ`, `kleinToComplexEquiv` intertwines `KleinQuadric.pfPair` with `S42.wedgeWith`
     (`wedgeWith_kleinToComplexEquiv`).
-/

open TauTrack.Siegel.KleinQuadric TauTrack.S51.CodimTwo TauTrack.S52 TauTrack.S42 TauTrack.S43
open TauCeti.Hodge TauCeti.Hodge.StandardWeightOne Sum

namespace TauTrack.S52.KleinBridge

/-! ## Part 1: Bridge to `S52.MaskBridge` (`⋀[ℚ]^2 (Fin 4 → ℚ)`) -/

/-- The bitmask list `masks 4 2` has length `6`. -/
theorem masks_four_two_length : (masks 4 2).length = 6 := by decide

/-- Transposition swapping indices `2` (`{1, 2}`) and `3` (`{0, 3}`) between the increasing
bitmask ordering of `S52.MaskBridge` and the lexicographic Klein ordering of `Siegel.KleinQuadric`. -/
def maskToKleinPerm : Equiv.Perm (Fin 6) := Equiv.swap 2 3

/-- Each Klein index `k : Fin 6` corresponds under `maskToKleinPerm` to the 2-subset
`{pI k, pJ k} ⊆ Fin 4` in `S52.MaskBridge`. -/
theorem maskSub_maskToKleinPerm (k : Fin 6) :
    maskSub 4 2 6 (maskToKleinPerm k) = {pI k, pJ k} := by
  fin_cases k <;> decide

/-- Coordinate `ℚ`-linear equivalence `⋀[ℚ]^2 (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 6 → ℚ)` in the canonical
lexicographic Klein ordering `pluckerPair`. -/
noncomputable def kleinCoordsEquiv : ⋀[ℚ]^2 (Fin 4 → ℚ) ≃ₗ[ℚ] (Fin 6 → ℚ) :=
  (maskCoordsEquiv bitFacts_four masks_four_two_length).trans
    (LinearEquiv.funCongrLeft ℚ ℚ maskToKleinPerm)

theorem kleinCoordsEquiv_apply (x : ⋀[ℚ]^2 (Fin 4 → ℚ)) (k : Fin 6) :
    kleinCoordsEquiv x k = maskCoords 4 2 6 x (maskToKleinPerm k) := rfl

/-- `kleinCoordsEquiv` sends the exterior basis bivector `pairVec (pI k) (pJ k)` to the
`k`-th standard Klein coordinate vector `Pi.single k 1`. -/
theorem kleinCoordsEquiv_pairVec (k : Fin 6) (hk : pI k < pJ k) :
    kleinCoordsEquiv (pairVec (pI k) (pJ k) hk) = Pi.single (M := fun _ ↦ ℚ) k 1 := by
  ext j
  rw [kleinCoordsEquiv_apply, maskCoords_apply, pairVec, coe_basis_exteriorPower,
    Module.Basis.repr_self, Finsupp.single_apply, maskSub_maskToKleinPerm, Pi.single_apply]
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [ite_eq_right hjk, ite_eq_right]
    intro hset
    have heq : maskSub 4 2 6 (maskToKleinPerm k) = maskSub 4 2 6 (maskToKleinPerm j) := by
      rw [maskSub_maskToKleinPerm, maskSub_maskToKleinPerm]
      exact hset
    exact hjk (maskToKleinPerm.injective (maskSub_injective masks_four_two_length heq)).symm

/-- Every `k : Fin 6` satisfies `pI k < pJ k`. -/
theorem pI_lt_pJ (k : Fin 6) : pI k < pJ k := by
  fin_cases k <;> decide

/-- The Klein coordinate isomorphism identifies `basisVec2` with `Pi.single` after permuting by
`maskToKleinPerm`. -/
theorem maskCoords_pairVec_maskToKleinPerm (k j : Fin 6) :
    maskCoords 4 2 6 (pairVec (pI k) (pJ k) (pI_lt_pJ k)) (maskToKleinPerm j) =
      Pi.single (M := fun _ ↦ ℚ) k 1 j :=
  congrFun (kleinCoordsEquiv_pairVec k (pI_lt_pJ k)) j

/-! ## Part 2: Bridge to `S43.Subtori` (`pluckerZ`) and `S42.WeightTwoPlucker` (`wedgeWith`) -/

/-- The standard identification `Fin 4 ≃ Fin 2 ⊕ Fin 2` matching `S43.Subtori.pluckerZ`. -/
def fin4EquivSum2 : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![inl 0, inl 1, inr 0, inr 1]
  invFun := Sum.elim ![0, 1] ![2, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

/-- The coordinate index bijection `Fin 6 ≃ Fin 3 ⊕ Fin 3` matching `S42`'s weight-2 Plücker
ordering `(12, 13, 14 | 34, 24, 23)` to `Siegel.KleinQuadric`'s `(12, 13, 14, 23, 24, 34)`. -/
def kleinToWeightTwoIndex : Fin 6 ≃ Fin 3 ⊕ Fin 3 where
  toFun := ![inl 0, inl 1, inl 2, inr 2, inr 1, inr 0]
  invFun := Sum.elim ![0, 1, 2] ![5, 4, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl

/-- `ℤ`-linear equivalence `(Fin 6 → ℤ) ≃ₗ[ℤ] StandardWeightOne.Lattice (Fin 3)` translating
between `KleinQuadric` coordinates and `S43.Subtori` / `S42.WeightTwoPlucker` coordinates. -/
def kleinToLatticeEquiv : (Fin 6 → ℤ) ≃ₗ[ℤ] StandardWeightOne.Lattice (Fin 3) :=
  LinearEquiv.funCongrLeft ℤ ℤ kleinToWeightTwoIndex.symm

/-- **`S43.pluckerZ` agrees with `KleinQuadric.pluckerVec`** under `kleinToLatticeEquiv` and
`fin4EquivSum2`. -/
theorem kleinToLatticeEquiv_pluckerVec (u v : Fin 2 ⊕ Fin 2 → ℤ) :
    kleinToLatticeEquiv (pluckerVec (u ∘ fin4EquivSum2) (v ∘ fin4EquivSum2)) = pluckerZ u v := by
  funext i
  rcases i with j | j <;> fin_cases j <;> rfl

/-- `ℂ`-linear equivalence `(Fin 6 → ℂ) ≃ₗ[ℂ] ComplexSpace (Fin 3)` matching `S42.wedgeWith`. -/
def kleinToComplexEquiv : (Fin 6 → ℂ) ≃ₗ[ℂ] ComplexSpace (Fin 3) :=
  LinearEquiv.funCongrLeft ℂ ℂ kleinToWeightTwoIndex.symm

/-- **`S42.wedgeWith` agrees with `KleinQuadric.pfPair`** under `kleinToComplexEquiv`. -/
theorem wedgeWith_kleinToComplexEquiv (a b : Fin 6 → ℂ) :
    wedgeWith (kleinToComplexEquiv a) (kleinToComplexEquiv b) = pfPair a b := by
  simp only [wedgeWith_apply, dualVec, kleinToComplexEquiv, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Sum.elim_inl, Sum.elim_inr,
    pluckerSign, kleinToWeightTwoIndex, pfPair, Equiv.coe_fn_symm_mk]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end TauTrack.S52.KleinBridge
