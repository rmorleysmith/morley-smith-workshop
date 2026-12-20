module

public import TauTrack.S52.Cusp37

/-!
# Half-differences of theta series of prime level are cusp forms

For a prime `N`, `Γ₀(N)` has two cusps, `∞` and `0`. Half the difference of the theta series of
two lattices `c, d : EvenQuatGram N` vanishes at both: the constant terms are `1` and `1` at `∞`,
and `−1/N` and `−1/N` at `0` (inversion, `EvenQuatGram.thetaForm_S_smul`). This is
`S52/Cusp37.lean` with `37` replaced by a prime `N`.

* `exists_row_prime`: every `γ ∈ SL₂(ℤ)` outside `Γ₀(N)` is `δ·S·U` with `δ ∈ Γ₀(N)` and `U` a
  translation.
* `EvenQuatGram.isZeroAtImInfty_halfDiff`, `EvenQuatGram.isZeroAtImInfty_halfDiff_slash_S`,
  `EvenQuatGram.isZeroAtImInfty_halfDiff_slash`: the half-difference vanishes at every cusp.
* `EvenQuatGram.halfDiffCusp`: **the half-difference as a `CuspForm` on `Γ₀(N)`**, with
  `EvenQuatGram.qExpansion_halfDiffCusp_coeff`.
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open Filter Topology
open scoped MatrixGroups

namespace TauTrack.Siegel

open TauCeti.IntegralLattice TauTrack.S52

/-- A bottom row `(c, d)` with `N ∤ c` is proportional to `(1, j)` modulo a prime `N`. -/
theorem exists_row_prime {N : ℕ} (hN : N.Prime) (γ : SL(2, ℤ)) (h : ¬ (N : ℤ) ∣ γ 1 0) :
    ∃ j : ℤ, γ * (rowMat j)⁻¹ ∈ Gamma0 N := by
  have : Fact (Nat.Prime N) := ⟨hN⟩
  have hu : ((γ 1 0 : ℤ) : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h
  refine ⟨((((γ 1 1 : ℤ) : ZMod N) / ((γ 1 0 : ℤ) : ZMod N)).val : ℤ), ?_⟩
  rw [Gamma0_mem]
  have h10 : ∀ j : ℤ, (γ * (rowMat j)⁻¹) 1 0 = γ 1 0 * j - γ 1 1 := by
    intro j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    simp [rowMat]
    ring
  rw [h10]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hu, sub_self]

namespace EvenQuatGram

variable {N : ℕ} [NeZero N] (c d : EvenQuatGram N)

/-- The half-difference vanishes at `i∞`. -/
theorem isZeroAtImInfty_halfDiff : IsZeroAtImInfty (c.halfDiff d) := by
  have h := (c.tendsto_thetaForm.sub d.tendsto_thetaForm).const_mul (1 / 2 : ℂ)
  have h0 : (1 / 2 : ℂ) * (1 - 1) = 0 := by norm_num
  rw [h0] at h
  exact h.congr fun τ ↦ rfl

/-- The transform of the half-difference under `S` vanishes at `i∞`: the half-difference vanishes
at the cusp 0. -/
theorem isZeroAtImInfty_halfDiff_slash_S :
    IsZeroAtImInfty ((c.halfDiff d : ℍ → ℂ) ∣[(2 : ℤ)] ModularGroup.S) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := (c.tendsto_dualTheta.sub d.tendsto_dualTheta).const_mul (-(N : ℂ)⁻¹ / 2)
  have h0 : (-(N : ℂ)⁻¹ / 2) * (1 - 1) = 0 := by ring
  rw [h0] at h
  refine h.congr fun τ ↦ ?_
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
  have e : (c.halfDiff d) (ModularGroup.S • τ) =
      (1 / 2 : ℂ) * (c.thetaForm (ModularGroup.S • τ) - d.thetaForm (ModularGroup.S • τ)) := rfl
  rw [e, c.thetaForm_S_smul, d.thetaForm_S_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- The half-difference vanishes at every cusp of `Γ₀(N)`, `N` prime: for every `γ ∈ SL₂(ℤ)`, its
transform under `γ` vanishes at `i∞`. -/
theorem isZeroAtImInfty_halfDiff_slash (hN : N.Prime) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((c.halfDiff d : ℍ → ℂ) ∣[(2 : ℤ)] γ) := by
  have hinv : ∀ δ ∈ Gamma0 N, (c.halfDiff d : ℍ → ℂ) ∣[(2 : ℤ)] δ = c.halfDiff d := by
    intro δ hδ
    rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    exact (c.halfDiff d).slash_action_eq' _ (Subgroup.mem_map_of_mem _ hδ)
  by_cases hdvd : (N : ℤ) ∣ γ 1 0
  · have hγ : γ ∈ Gamma0 N := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    rw [hinv γ hγ]
    exact c.isZeroAtImInfty_halfDiff d
  · obtain ⟨j, hj⟩ := exists_row_prime hN γ hdvd
    have hγ : γ = (γ * (rowMat j)⁻¹) * ModularGroup.S * transMat j := by
      rw [mul_assoc, ← rowMat_eq, inv_mul_cancel_right]
    rw [hγ, SlashAction.slash_mul, SlashAction.slash_mul, hinv _ hj, ModularForm.SL_slash]
    refine IsZeroAtImInfty.slash 2 ?_ (c.isZeroAtImInfty_halfDiff_slash_S d)
    change (Int.castRingHom ℝ) ((transMat j) 1 0) = 0
    simp [transMat]

/-- **The half-difference of two theta series of prime level `N` is a cusp form on `Γ₀(N)`.** -/
noncomputable def halfDiffCusp (hN : N.Prime) : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 where
  toSlashInvariantForm := (c.halfDiff d).toSlashInvariantForm
  holo' := (c.halfDiff d).holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ c.isZeroAtImInfty_halfDiff_slash d hN γ

theorem coe_halfDiffCusp (hN : N.Prime) : ⇑(c.halfDiffCusp d hN) = ⇑(c.halfDiff d) := rfl

/-- The coefficients of the cusp form `(θ_c − θ_d)/2`. -/
theorem qExpansion_halfDiffCusp_coeff (hN : N.Prime) (m : ℕ) :
    (qExpansion 1 (c.halfDiffCusp d hN)).coeff m =
      ((c.lattice.representationNumber (2 * m) : ℂ) -
        d.lattice.representationNumber (2 * m)) / 2 := by
  rw [coe_halfDiffCusp]
  exact c.qExpansion_halfDiff_coeff d m

end EvenQuatGram

end TauTrack.Siegel
