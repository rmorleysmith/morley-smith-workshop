/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLattice.RegulatorRankTwo
import TauTrack.S51.Rank389Exact

/-!
# 389a1: the Gram determinant of `(0, 0)` and `(−1, 1)` is `[E(ℚ) : ⟨P₁, P₂⟩]² · Reg`

`E : y² + y = x³ + x² − 2x` (Cremona's 389a1). S51 proves `E(ℚ)_tors = 0`
(`torsion_curve389a1_eq_bot`), that `P₁ = (0, 0)` and `P₂ = (−1, 1)` are independent over `ℤ`
(`linearIndependent_points389`), and that the rank is exactly 2 (`finrank_point_curve389a1`). With
`RankLattice/RegulatorRankTwo.lean` this gives, for Tau Ceti's Néron–Tate pairing and regulator:

* `gram_points389_eq_index_sq_mul_regulator`: **`ĥ(P₁) ĥ(P₂) − ⟨P₁, P₂⟩² =
  [E(ℚ) : ⟨P₁, P₂⟩]² · Reg(389a1)`**, and `gram_classes389_eq_index_sq_mul_regulator`, the same with
  the index of the classes in `E(ℚ)/E(ℚ)_tors` (`index_closure_points389_eq`: the two indices agree).
* `index_closure_points389_ne_zero`: the index is finite; `gram_points389_pos`: the Gram
  determinant is positive.
* `regulator_W389_eq`: for any basis `G₁, G₂` of `E(ℚ)`, `Reg(389a1) = ĥ(G₁) ĥ(G₂) − ⟨G₁, G₂⟩²`.

Saturation, i.e. `[E(ℚ) : ⟨P₁, P₂⟩] = 1` (classically `(0, 0)` and `(−1, 1)` generate `E(ℚ)`; Cremona's
tables, recalled), is not proved here. It needs an explicit upper bound for the index, which comes
from an explicit lower bound for `ĥ` on non-torsion points and an explicit bound for `|ĥ − h|`
(Silverman 1990, Cremona–Prickett–Siksek 2006, recalled; Tau Ceti's constant is inexplicit), and
then `p`-saturation for each prime `p` below the bound by reduction modulo good primes (Siksek's
method, recalled).
-/

open WeierstrassCurve WeierstrassCurve.Affine Height TauTrack.S51

namespace TauTrack.RankLattice.Lattice389

/-- The curve 389a1 over `ℚ`, `y² + y = x³ + x² − 2x`. -/
abbrev W389 : Affine ℚ := (curve389a1.baseChange ℚ).toAffine

/-- The classes of `(0, 0)` and `(−1, 1)` in `E(ℚ)/E(ℚ)_tors`. -/
noncomputable def classes389 (i : Fin 2) : PointModTorsion W389 :=
  Submodule.Quotient.mk (points389 i)

/-- The torsion submodule of `E(ℚ)` is trivial (S51's `torsion_curve389a1_eq_bot`). -/
theorem torsion_point_eq_bot : Submodule.torsion ℤ W389.Point = ⊥ := by
  rw [← Submodule.toAddSubgroup_inj, Submodule.torsion_int, torsion_curve389a1_eq_bot]
  rfl

/-- The classes of `(0, 0)` and `(−1, 1)` are independent in `E(ℚ)/E(ℚ)_tors`. -/
theorem linearIndependent_classes389 : LinearIndependent ℤ classes389 :=
  linearIndependent_points389.map' (Submodule.torsion ℤ W389.Point).mkQ
    (by rw [Submodule.ker_mkQ, torsion_point_eq_bot])

/-- `E(ℚ)/E(ℚ)_tors` has rank 2 (S51's `finrank_point_curve389a1`). -/
theorem finrank_pointModTorsion : Module.finrank ℤ (PointModTorsion W389) = 2 :=
  (finrank_quotient_eq_of_le_torsion le_rfl).trans finrank_point_curve389a1

/-- `ĥ(P₁) ĥ(P₂) − ⟨P₁, P₂⟩² = [E(ℚ)/E(ℚ)_tors : ⟨P₁, P₂⟩]² · Reg(389a1)`, the index taken of the
classes of `P₁, P₂`. -/
theorem gram_classes389_eq_index_sq_mul_regulator :
    (points389 0).canonicalHeight * (points389 1).canonicalHeight -
        neronTatePairing W389 (points389 0) (points389 1) ^ 2 =
      ((AddSubgroup.closure (Set.range classes389)).index : ℝ) ^ 2 * regulator W389 := by
  have h := det_ntGram_eq_index_sq_mul_regulator linearIndependent_classes389
    (by rw [Fintype.card_fin, finrank_pointModTorsion])
  rw [det_ntGram_fin_two] at h
  simp only [classes389, neronTatePairingModTorsion_mk, neronTatePairing_self] at h
  exact h

/-- A basis of `E(ℚ)/E(ℚ)_tors` for 389a1, indexed by `Fin 2`. -/
noncomputable def basis389 : Module.Basis (Fin 2) ℤ (PointModTorsion W389) :=
  Module.finBasisOfFinrankEq ℤ (PointModTorsion W389) finrank_pointModTorsion

/-- The classes of `(0, 0)` and `(−1, 1)` span a subgroup of finite index. -/
theorem index_closure_classes389_ne_zero :
    (AddSubgroup.closure (Set.range classes389)).index ≠ 0 :=
  index_closure_range_ne_zero basis389 linearIndependent_classes389

/-- `E(ℚ) ≃ E(ℚ)/E(ℚ)_tors` for 389a1, the torsion being trivial. -/
noncomputable def pointEquivModTorsion : PointModTorsion W389 ≃ₗ[ℤ] W389.Point :=
  Submodule.quotEquivOfEqBot _ torsion_point_eq_bot

/-- The index of `⟨P₁, P₂⟩` in `E(ℚ)` is the index of their classes in `E(ℚ)/E(ℚ)_tors`. -/
theorem index_closure_points389_eq :
    (AddSubgroup.closure (Set.range points389)).index =
      (AddSubgroup.closure (Set.range classes389)).index := by
  rw [index_closure_range_eq_natAbs_det (basis389.map pointEquivModTorsion)
      linearIndependent_points389,
    index_closure_range_eq_natAbs_det basis389 linearIndependent_classes389,
    Module.Basis.det_map]
  rfl

/-- **389a1: the Gram determinant of `(0, 0)` and `(−1, 1)`.** With `P₁ = (0, 0)` and
`P₂ = (−1, 1)`, `ĥ(P₁) ĥ(P₂) − ⟨P₁, P₂⟩² = [E(ℚ) : ⟨P₁, P₂⟩]² · Reg(389a1)`. -/
theorem gram_points389_eq_index_sq_mul_regulator :
    (points389 0).canonicalHeight * (points389 1).canonicalHeight -
        neronTatePairing W389 (points389 0) (points389 1) ^ 2 =
      ((AddSubgroup.closure (Set.range points389)).index : ℝ) ^ 2 * regulator W389 := by
  rw [index_closure_points389_eq, gram_classes389_eq_index_sq_mul_regulator]

/-- `⟨(0, 0), (−1, 1)⟩` has finite index in `E(ℚ)`. -/
theorem index_closure_points389_ne_zero :
    (AddSubgroup.closure (Set.range points389)).index ≠ 0 := by
  rw [index_closure_points389_eq]
  exact index_closure_classes389_ne_zero

/-- **The Gram determinant of `(0, 0)` and `(−1, 1)` is positive.** -/
theorem gram_points389_pos :
    0 < (points389 0).canonicalHeight * (points389 1).canonicalHeight -
      neronTatePairing W389 (points389 0) (points389 1) ^ 2 := by
  rw [gram_points389_eq_index_sq_mul_regulator]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero index_closure_points389_ne_zero)) 2)
    (regulator_pos W389)

/-- **The regulator of 389a1 in terms of a basis of `E(ℚ)`.** For any basis `G₁, G₂` of
`E(ℚ) ≅ ℤ²`, `Reg(389a1) = ĥ(G₁) ĥ(G₂) − ⟨G₁, G₂⟩²`. -/
theorem regulator_W389_eq (b : Module.Basis (Fin 2) ℤ W389.Point) :
    regulator W389 = (b 0).canonicalHeight * (b 1).canonicalHeight -
      neronTatePairing W389 (b 0) (b 1) ^ 2 :=
  regulator_eq_of_basis_fin_two_mk (b.map pointEquivModTorsion.symm) b fun _ ↦ rfl

end TauTrack.RankLattice.Lattice389
