module

public import TauTrack.Siegel.EvenQuatGramCusp
public import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Theta relations at a prime level by Sturm's bound

The analytic half of `Brandt389.lean` with the level `N` a variable prime, so that Eichler's theta
identity at another prime level needs only finite data (theta tables up to Sturm's bound and one
linear check per row).

* `combN L w`: the modular form `½ Σ wₖ θ_{Lₖ}` on `Γ₀(N)`, `Lₖ : EvenQuatGram N`;
  `qExpansion_combN_coeff`: its coefficients `½ Σ wₖ r_{Lₖ}(2m)`.
* `combCuspN hN L w hw`: **if `N` is prime and `Σ wₖ = 0`, it is a cusp form** (it vanishes at the
  two cusps `∞`, `0`; `exists_row_prime`).
* `cuspFormN_eq_zero_of_coeff`: **Sturm's bound** at weight 2 and prime level `N`: a cusp form on
  `Γ₀(N)` whose coefficients vanish below `⌊2(N + 1)/12⌋ + 1` is 0.
* `thetaRelationN`: **a combination `Σ wₖ θ_{Lₖ}` with `Σ wₖ = 0` whose coefficients vanish below
  `⌊2(N + 1)/12⌋ + 1` vanishes**: all its coefficients vanish and it is 0 on `ℍ`.

At `N = 389` this is the proof of `Level389.eichler389` (there written with the
level-389 objects of `BSDLadder/Newform389Lattices.lean`).

Classical links (recalled): Hecke and Schoeneberg for theta series of quaternary forms as modular
forms on `Γ₀(N)`; J. Sturm, *On the congruence of modular forms* (1987).
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open Filter Topology
open scoped MatrixGroups

namespace TauTrack.TernarySplit.PrimeLevel

open TauCeti.IntegralLattice TauTrack.S52 TauTrack.Siegel

variable {N : ℕ} [NeZero N] {n : ℕ} (L : Fin n → EvenQuatGram N) (w : Fin n → ℤ)

/-- The combination `½ Σ wₖ θₖ`. -/
noncomputable def combN : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  (1 / 2 : ℂ) • ∑ k, (w k : ℂ) • (L k).thetaForm

theorem combN_apply (τ : ℍ) :
    combN L w τ = (1 / 2 : ℂ) * ∑ k, (w k : ℂ) * (L k).thetaForm τ := by
  simp [combN]

/-- The coefficients of the combination. -/
theorem qExpansion_combN_coeff (m : ℕ) :
    (qExpansion 1 (combN L w)).coeff m =
      (1 / 2 : ℂ) * ∑ k, (w k : ℂ) * ((L k).lattice.representationNumber (2 * m) : ℂ) := by
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map N
  have e := congrArg (PowerSeries.coeff m)
    (TauCeti.ModularForm.qExpansionLinearMap_apply one_pos h1 (combN L w))
  rw [← e, combN, map_smul, map_sum, PowerSeries.coeff_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, PowerSeries.coeff_smul, TauCeti.ModularForm.qExpansionLinearMap_apply,
    EvenQuatGram.qExpansion_thetaForm_coeff, smul_eq_mul]

variable {L w}

theorem isZeroAtImInfty_combN (hw : ∑ k, w k = 0) : IsZeroAtImInfty (combN L w) := by
  have h := (tendsto_finsetSum Finset.univ fun k _ ↦
    ((L k).tendsto_thetaForm.const_mul (w k : ℂ))).const_mul (1 / 2 : ℂ)
  have h0 : (1 / 2 : ℂ) * ∑ k, (w k : ℂ) * 1 = 0 := by
    simp only [mul_one]
    exact_mod_cast (by rw [hw]; simp : (1 / 2 : ℂ) * ((∑ k, w k : ℤ) : ℂ) = 0)
  rw [h0] at h
  refine h.congr fun τ ↦ ?_
  rw [combN_apply]

theorem isZeroAtImInfty_combN_slash_S (hw : ∑ k, w k = 0) :
    IsZeroAtImInfty ((combN L w : ℍ → ℂ) ∣[(2 : ℤ)] ModularGroup.S) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h := (tendsto_finsetSum Finset.univ fun k _ ↦
    ((L k).tendsto_dualTheta.const_mul (w k : ℂ))).const_mul (-(N : ℂ)⁻¹ / 2)
  have h0 : (-(N : ℂ)⁻¹ / 2) * ∑ k, (w k : ℂ) * 1 = 0 := by
    simp only [mul_one]
    rw [show (∑ k, (w k : ℂ)) = ((∑ k, w k : ℤ) : ℂ) by push_cast; rfl, hw]
    simp
  rw [h0] at h
  refine h.congr fun τ ↦ ?_
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, combN_apply]
  simp only [EvenQuatGram.thetaForm_S_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [zpow_neg, zpow_ofNat, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  field_simp

theorem isZeroAtImInfty_combN_slash (hN : N.Prime) (hw : ∑ k, w k = 0) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((combN L w : ℍ → ℂ) ∣[(2 : ℤ)] γ) := by
  have hinv : ∀ δ ∈ Gamma0 N, (combN L w : ℍ → ℂ) ∣[(2 : ℤ)] δ = combN L w := by
    intro δ hδ
    rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    exact (combN L w).slash_action_eq' _ (Subgroup.mem_map_of_mem _ hδ)
  by_cases hdvd : (N : ℤ) ∣ γ 1 0
  · have hγ : γ ∈ Gamma0 N := by
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    rw [hinv γ hγ]
    exact isZeroAtImInfty_combN hw
  · obtain ⟨j, hj⟩ := exists_row_prime hN γ hdvd
    have hγ : γ = (γ * (rowMat j)⁻¹) * ModularGroup.S * transMat j := by
      rw [mul_assoc, ← rowMat_eq, inv_mul_cancel_right]
    rw [hγ, SlashAction.slash_mul, SlashAction.slash_mul, hinv _ hj, ModularForm.SL_slash]
    refine IsZeroAtImInfty.slash 2 ?_ (isZeroAtImInfty_combN_slash_S hw)
    change (Int.castRingHom ℝ) ((transMat j) 1 0) = 0
    simp [transMat]

variable (L w) in
/-- **A combination of theta series of prime level `N` with weights summing to 0 is a cusp form
on `Γ₀(N)`.** -/
noncomputable def combCuspN (hN : N.Prime) (hw : ∑ k, w k = 0) :
    CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 where
  toSlashInvariantForm := (combN L w).toSlashInvariantForm
  holo' := (combN L w).holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    exact fun γ _ ↦ isZeroAtImInfty_combN_slash hN hw γ

theorem coe_combCuspN (hN : N.Prime) (hw : ∑ k, w k = 0) :
    ⇑(combCuspN L w hN hw) = ⇑(combN L w) := rfl

/-- **Sturm's bound at weight 2 and prime level `N`**: `⌊2(N + 1)/12⌋ + 1` vanishing coefficients
force a cusp form on `Γ₀(N)` to be 0 (the index of `Γ₀(N)` is `N + 1`). -/
theorem cuspFormN_eq_zero_of_coeff (hN : N.Prime) (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (h : ∀ i < 2 * (N + 1) / 12 + 1, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  have hG : CuspForm.toModularFormₗ g = 0 := by
    apply ModularForm.sturm_bound_finiteIndex_SL2Z
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index N hN]
    refine lt_of_lt_of_le (b := ((2 * (N + 1) / 12 + 1 : ℕ) : ℕ∞)) ?_
      (PowerSeries.nat_le_order _ _ fun i hi ↦ h i hi)
    have e : ((2 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat = 2 * (N + 1) := by omega
    rw [e]
    exact_mod_cast Nat.lt_succ_self _
  exact CuspForm.toModularFormₗ_injective (by rw [hG, map_zero])

/-- **Theta relations by Sturm's bound**: if `Σ wₖ = 0` and `Σ wₖ r_{Lₖ}(2m) = 0` for
`m ≤ ⌊2(N + 1)/12⌋`, then `Σ wₖ r_{Lₖ}(2m) = 0` for every `m` and `Σ wₖ θ_{Lₖ} = 0` on `ℍ`. -/
theorem thetaRelationN (hN : N.Prime) (hw : ∑ k, w k = 0)
    (h : ∀ m < 2 * (N + 1) / 12 + 1,
      ∑ k, w k * ((L k).lattice.representationNumber (2 * m) : ℤ) = 0) :
    (∀ m : ℕ, ∑ k, w k * ((L k).lattice.representationNumber (2 * m) : ℤ) = 0) ∧
      ∀ τ : ℍ, ∑ k, (w k : ℂ) * (L k).thetaForm τ = 0 := by
  have hcoeff : ∀ m : ℕ, (qExpansion 1 (combCuspN L w hN hw)).coeff m =
      (1 / 2 : ℂ) * ((∑ k, w k * ((L k).lattice.representationNumber (2 * m) : ℤ) : ℤ) : ℂ) := by
    intro m
    rw [coe_combCuspN, qExpansion_combN_coeff]
    push_cast
    rfl
  have hzero : combCuspN L w hN hw = 0 :=
    cuspFormN_eq_zero_of_coeff hN _ fun m hm ↦ by rw [hcoeff, h m hm]; simp
  refine ⟨fun m ↦ ?_, fun τ ↦ ?_⟩
  · have hm := hcoeff m
    rw [hzero, FunLike.coe_zero, qExpansion_zero, map_zero] at hm
    have : ((∑ k, w k * ((L k).lattice.representationNumber (2 * m) : ℤ) : ℤ) : ℂ) = 0 := by
      linear_combination -2 * hm
    exact_mod_cast this
  · have hτ := congrFun (congrArg (⇑) hzero) τ
    rw [coe_combCuspN, combN_apply, FunLike.coe_zero, Pi.zero_apply] at hτ
    linear_combination 2 * hτ

end TauTrack.TernarySplit.PrimeLevel
