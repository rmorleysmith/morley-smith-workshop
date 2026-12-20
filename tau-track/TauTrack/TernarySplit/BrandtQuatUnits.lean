module

public import TauTrack.TernarySplit.Quat389Lemmas

/-!
# Unit groups divide representation numbers

For a quaternionic gluing `Q : QuatGlue q c₁ c₃` (`General.lean`: a lattice `I = ⊕ ℤ bᵣ` of a
definite quaternion algebra `ℍ[ℚ, c₁, 0, c₃]` with the form `2 nrd / n`), at no particular level:

* `QuatGlue.n_pos`: the norm `n` is positive (the form is positive definite);
* `QuatGlue.rep_eq_ncard`: `r_L(2m) = #{x ∈ I : nrd x = m n}`;
* `QuatGlue.card_units_dvd_rep`: **if `I O ⊆ I` for an order `O` whose units have reduced norm 1,
  then `#O^×` divides `r_L(2m)` for every `m ≠ 0`**: right multiplication by `O^×` acts freely on
  the shell (`QuaternionBrandtSystem.natCard_units_dvd_rightShell`), since the algebra is a
  division ring.

With `O` the right order of `I = I_i⁻¹ I_j`, `#O^× = 2 w_j`, and this is the integrality of the
Brandt matrix `B(m)_ij = r_ij(2m)/(2 w_j)` (the field `dvd` of `ThetaBrandt.ThetaBrandtData`).

Classical (recalled): Eichler (1955) and Gross (1987, §1) for the free action of the unit groups.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.TernarySplit.General.QuatGlue

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.QuatZ TauTrack.GrossZagier.QuaternionBrandtSystem

variable {c₁ c₃ : ℚ} {q : ℕ} (Q : QuatGlue q c₁ c₃)

/-- **The norm of the lattice is positive.** -/
theorem n_pos : 0 < Q.n := by
  have h := Q.two_qnrd (Pi.single 0 1)
  have hq : qf Q.L.G ((Pi.single 0 1 : Fin 4 → ℤ) 0) ((Pi.single 0 1 : Fin 4 → ℤ) 1)
      ((Pi.single 0 1 : Fin 4 → ℤ) 2) ((Pi.single 0 1 : Fin 4 → ℤ) 3) = Q.L.G 0 0 := by
    simp [qf]
  have hG : (0 : ℚ) < Q.L.G 0 0 := by
    have := Q.L.pos (Pi.single 0 1) (by simp)
    simpa [Fin.sum_univ_four, Pi.single_apply] using this
  rw [hq] at h
  have hnn : 0 ≤ qnrd (ofCoord Q.b (Pi.single 0 1)) := nrd_nonneg_of_neg Q.hc₁ Q.hc₃ _
  rcases lt_or_gt_of_ne Q.hn with hn | hn
  · have : 2 * qnrd (ofCoord Q.b (Pi.single 0 1)) / Q.n ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by linarith) hn.le
    linarith
  · exact hn

/-- **`r_L(2m) = #{x ∈ I : nrd x = m n}`.** -/
theorem rep_eq_ncard (m : ℕ) :
    Q.L.lattice.representationNumber (2 * m) =
      {x : latt Q.b | nrd (x : ℍ[ℚ, c₁, 0, c₃]) = m * Q.n}.ncard := by
  have hn := Q.hn
  have hscale : ∀ x : Fin 4 → ℤ,
      2 / Q.n * nrd (ofCoord Q.b x) = (qf Q.L.G (x 0) (x 1) (x 2) (x 3) : ℚ) := by
    intro x
    rw [Q.two_qnrd x]
    show 2 / Q.n * qnrd (ofCoord Q.b x) = 2 * qnrd (ofCoord Q.b x) / Q.n
    ring
  have h := representationNumber_eq_ncard_quatShell Q.L.G Q.L.symm Q.b Q.ofCoord_injective
    (latt Q.b) (coe_latt Q.b) (2 / Q.n) hscale (2 * m)
  rw [EvenQuatGram.lattice, h]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    field_simp at hx
    linarith
  · intro hx
    rw [hx]
    field_simp

/-- **`#O^×` divides `r_L(2m)` for `m ≠ 0`**, when `I O ⊆ I` and the units of `O` have reduced
norm 1: right multiplication by `O^×` acts freely on `{x ∈ I : nrd x = m n}`. -/
theorem card_units_dvd_rep (O : Subring ℍ[ℚ, c₁, 0, c₃]) [Finite Oˣ]
    (hun : ∀ u : Oˣ, nrd ((u : O) : ℍ[ℚ, c₁, 0, c₃]) = 1)
    (hright : ∀ y ∈ latt Q.b, ∀ x ∈ O, y * x ∈ latt Q.b) {m : ℕ} (hm : m ≠ 0) :
    Nat.card Oˣ ∣ Q.L.lattice.representationNumber (2 * m) := by
  rw [Q.rep_eq_ncard m]
  exact natCard_units_dvd_rightShell Q.hc₁ Q.hc₃ O hun (latt Q.b) hright
    (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) Q.n_pos)

end TauTrack.TernarySplit.General.QuatGlue
