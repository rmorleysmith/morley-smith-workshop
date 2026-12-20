module

public import TauTrack.TernarySplit.Brandt389PrimeLevel
public import TauTrack.TernarySplit.BrandtCyclic
public import TauTrack.CauchyDirichlet.Brandt
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic

/-!
# Brandt systems from theta series at a prime level

For a prime `N` and a family of lattices `L_ij : EvenQuatGram N` (`i, j : ι`, the lattices
`I_i⁻¹ I_j` of the left ideal classes of a maximal order of `B_{N,∞}` with the form `2 nrd / n`),
with weights `w_j = #O_j^× / 2`, this file builds the Brandt system of the theta series from finite
data.

**Theta relations.**
* `sturmN N = ⌊2(N + 1)/12⌋ + 1`, and `modFormN_eq_zero_of_coeff`: **Sturm's bound for modular
  forms** (not only cusp forms) of weight 2 on `Γ₀(N)`, `N` prime.
* `r2 L m = r_L(2m)`; `thetaSum L c = Σ_k c_k θ_{L_k}` (rational coefficients), with coefficients
  `Σ_k c_k r_{L_k}(2m)` (`coeff_thetaSum`).
* `sigmaN N m = σ₁⁽ᴺ⁾(m) = Σ_{d ∣ m, N ∤ d} d`, `eisCoeffN N m` the coefficients of
  `E₂(z) − N E₂(Nz)` (`coeff_correctedE2`).
* `thetaEis`: **if `Σ_k c_k r_{L_k}(2m) = a · eisCoeffN N m` for `m < sturmN N`, it holds for every
  `m`** (the form `Σ c_k θ_k − a (E₂(z) − N E₂(Nz))` is 0 by Sturm's bound).

**The constructor.** `ThetaBrandtData N ι` holds `L`, `w`, the symmetry `r_ij = r_ji` and the
divisibility `2 w_j ∣ r_ij(2m)` (`m ≠ 0`; from the units, `BrandtQuatUnits.lean`). With
`bQ m i j = r_ij(2m)/(2 w_j)`:
* `RowCheck`: `Σ_j bQ m i j = −(1/24) eisCoeffN N m` for `m < sturmN N` (the row is the Eisenstein
  series; at `m = 0` it gives `Σ 1/w_i = (N − 1)/12`, the value of Eichler's mass formula for the listed
  classes, whose completeness is not proved here);
* `CommCheck m₀`: `Σ_k bQ m₀ i k r_kj(2m) = Σ_k bQ m₀ j k r_ki(2m)` for `m < sturmN N` (each entry
  of `B(m₀) Θ − Θ B(m₀)` is a combination of theta series);
* `Cyclic m₀ e v`: the vectors `B(m₀)^{e(k)} v` span `ℚ^ι`.

`toBrandtSystem`: **from these, a `CauchyDirichlet.BrandtSystem ι ℕ`** with `B m = bZ m` (the
integer matrix `r_ij(2m)/(2 w_j)`, `0` at `m = 0`) and degree `σ₁⁽ᴺ⁾(m)`, for every `m`:
* row sums: `rowSum`, from `thetaEis` with `a = −1/24`;
* detailed balance: from `r_ij = r_ji`;
* commutation: `commute_bQ` (`B(m₀) B(m) = B(m) B(m₀)` for every `m`, from `thetaEis` with `a = 0`
  on the `2|ι|` lattices of one entry) and the cyclic vector
  (`BrandtCyclic.commute_of_commute_of_cyclic`).
* `toBrandtSystem_B`: `(B m).map Int.cast = bQ m` for `m ≠ 0`; `toBrandtSystem_mass`:
  `Σ 1/w_i = (N − 1)/12`; `toBrandtSystem_mem_span`: every `B(m)` is a linear combination of the
  powers `B(m₀)^{e(k)}`.

Classical links (recalled): H. Brandt (1943) and M. Eichler, *Über die Darstellbarkeit von
Modulformen durch Thetareihen* (1955), for the Brandt matrices, their theta series and the mass
formula; A. Pizer, *An algorithm for computing modular forms on `Γ₀(N)`* (1980); B. Gross,
*Heights and the special values of L-series* (1987), §1–§2; J. Sturm, *On the congruence of modular
forms* (1987). No novelty is claimed.
-/

@[expose] public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti Matrix
open scoped MatrixGroups ArithmeticFunction.sigma

namespace TauTrack.TernarySplit.ThetaBrandt

open TauCeti.IntegralLattice TauTrack.Siegel TauTrack.TernarySplit.BrandtCyclic

/-! ## Sturm's bound and theta relations -/

/-- Sturm's bound at weight 2 and prime level `N`: `⌊2(N + 1)/12⌋ + 1` coefficients. -/
def sturmN (N : ℕ) : ℕ := 2 * (N + 1) / 12 + 1

/-- **Sturm's bound for modular forms of weight 2 and prime level `N`**: `sturmN N` vanishing
coefficients force the form to be 0. -/
theorem modFormN_eq_zero_of_coeff {N : ℕ} [NeZero N] (hN : N.Prime)
    (g : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (h : ∀ i < sturmN N, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  apply ModularForm.sturm_bound_finiteIndex_SL2Z
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index N hN]
  refine lt_of_lt_of_le (b := ((sturmN N : ℕ) : ℕ∞)) ?_
    (PowerSeries.nat_le_order _ _ fun i hi ↦ h i hi)
  have e : ((2 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat = 2 * (N + 1) := by omega
  rw [e, sturmN]
  exact_mod_cast Nat.lt_succ_self _

/-- `r_L(2m)`: the number of vectors of norm `2m`. -/
noncomputable def r2 {N : ℕ} (L : EvenQuatGram N) (m : ℕ) : ℕ :=
  L.lattice.representationNumber (2 * m)

theorem r2_zero {N : ℕ} (L : EvenQuatGram N) : r2 L 0 = 1 := by
  simp [r2, L.representationNumber_lattice_zero]

/-- `σ₁⁽ᴺ⁾(m) = Σ_{d ∣ m, N ∤ d} d = σ₁(m) − N σ₁(m/N)`. -/
def sigmaN (N m : ℕ) : ℤ := (σ 1 m : ℤ) - if N ∣ m then N * (σ 1 (m / N) : ℤ) else 0

theorem sigmaN_zero (N : ℕ) : sigmaN N 0 = 0 := by simp [sigmaN]

theorem sigmaN_of_lt {N m : ℕ} (hm : m < N) : sigmaN N m = σ 1 m := by
  rcases eq_or_ne m 0 with rfl | h0
  · simp [sigmaN]
  · have : ¬ N ∣ m := fun h ↦ absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h) (not_le.mpr hm)
    simp [sigmaN, this]

/-- The coefficients of `E₂(z) − N E₂(Nz)`: `1 − N` at `m = 0`, `−24 σ₁⁽ᴺ⁾(m)` after. -/
def eisCoeffN (N m : ℕ) : ℚ := if m = 0 then 1 - N else -24 * sigmaN N m

section Forms

variable {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ]

/-- The `m`-th coefficient as a `ℂ`-linear form on `M₂(Γ₀(N))`. -/
noncomputable def coeffN (N : ℕ) [NeZero N] (m : ℕ) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 →ₗ[ℂ] ℂ :=
  PowerSeries.coeff m ∘ₗ
    TauCeti.ModularForm.qExpansionLinearMap one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N) 2

theorem coeffN_apply (m : ℕ) (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    coeffN N m f = (qExpansion 1 f).coeff m := by
  simp [coeffN]

/-- `Σ_k c_k θ_{L_k}`. -/
noncomputable def thetaSum (L : κ → EvenQuatGram N) (c : κ → ℚ) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  ∑ k, ((c k : ℚ) : ℂ) • (L k).thetaForm

theorem coeffN_thetaSum (L : κ → EvenQuatGram N) (c : κ → ℚ) (m : ℕ) :
    coeffN N m (thetaSum L c) = ((∑ k, c k * (r2 (L k) m : ℚ) : ℚ) : ℂ) := by
  rw [thetaSum, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, coeffN_apply, EvenQuatGram.qExpansion_thetaForm_coeff, smul_eq_mul, r2]

theorem coeffN_correctedE2 (m : ℕ) :
    coeffN N m (TauCeti.EisensteinSeries.correctedE2 N) = ((eisCoeffN N m : ℚ) : ℂ) := by
  rw [coeffN_apply, TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2, eisCoeffN, sigmaN]
  by_cases h0 : m = 0
  · simp [h0]
  · by_cases hd : N ∣ m
    · simp [h0, hd]
    · simp [h0, hd]

/-- **Theta relations with an Eisenstein term, by Sturm's bound.** If
`Σ_k c_k r_{L_k}(2m) = a · eisCoeffN N m` for `m < sturmN N`, then it holds for every `m`. -/
theorem thetaEis (hN : N.Prime) (L : κ → EvenQuatGram N) (c : κ → ℚ) (a : ℚ)
    (h : ∀ m < sturmN N, ∑ k, c k * (r2 (L k) m : ℚ) = a * eisCoeffN N m) (m : ℕ) :
    ∑ k, c k * (r2 (L k) m : ℚ) = a * eisCoeffN N m := by
  have hg : thetaSum L c - ((a : ℚ) : ℂ) • TauCeti.EisensteinSeries.correctedE2 N = 0 := by
    apply modFormN_eq_zero_of_coeff hN
    intro i hi
    rw [← coeffN_apply, map_sub, map_smul, coeffN_thetaSum, coeffN_correctedE2, h i hi,
      smul_eq_mul]
    push_cast
    ring
  have hm := congrArg (coeffN N m) hg
  rw [map_sub, map_smul, coeffN_thetaSum, coeffN_correctedE2, map_zero, smul_eq_mul,
    sub_eq_zero] at hm
  exact_mod_cast hm

end Forms

/-! ## The constructor -/

/-- **Theta data for a Brandt system at level `N`**: the lattices `L_ij` (`I_i⁻¹ I_j` with the form
`2 nrd / n`), the weights `w_j = #O_j^× / 2`, the symmetry `r_ij = r_ji` (conjugation is an
isometry `I_i⁻¹ I_j ≅ I_j⁻¹ I_i`) and the divisibility `2 w_j ∣ r_ij(2m)` for `m ≠ 0` (the free
action of `O_j^×` by right multiplication). -/
structure ThetaBrandtData (N : ℕ) (ι : Type*) where
  L : ι → ι → EvenQuatGram N
  w : ι → ℕ
  w_pos : ∀ i, 0 < w i
  r2_symm : ∀ i j m, r2 (L i j) m = r2 (L j i) m
  dvd : ∀ i j m, m ≠ 0 → 2 * w j ∣ r2 (L i j) m

namespace ThetaBrandtData

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ThetaBrandtData N ι)

/-- The rational Brandt matrix `B(m)_ij = r_ij(2m) / (2 w_j)`. -/
noncomputable def bQ (m : ℕ) : Matrix ι ι ℚ := fun i j ↦ (r2 (D.L i j) m : ℚ) / (2 * D.w j)

/-- The integer Brandt matrix `B(m)_ij = r_ij(2m) / (2 w_j)` (natural division; `0` at `m = 0`). -/
noncomputable def bZ (m : ℕ) : Matrix ι ι ℤ := fun i j ↦ ((r2 (D.L i j) m / (2 * D.w j) : ℕ) : ℤ)

omit [Fintype ι] [DecidableEq ι] in
theorem w_cast_ne (j : ι) : (D.w j : ℚ) ≠ 0 := by exact_mod_cast (D.w_pos j).ne'

omit [Fintype ι] [DecidableEq ι] in
theorem bZ_zero : D.bZ 0 = 0 := by
  ext i j
  have := D.w_pos j
  simp only [bZ, r2_zero, Matrix.zero_apply, Nat.cast_eq_zero]
  exact Nat.div_eq_of_lt (by omega)

omit [Fintype ι] [DecidableEq ι] in
theorem bZ_cast {m : ℕ} (hm : m ≠ 0) (i j : ι) : ((D.bZ m i j : ℤ) : ℚ) = D.bQ m i j := by
  obtain ⟨q, hq⟩ := D.dvd i j m hm
  have hw := D.w_pos j
  simp only [bZ, bQ, hq, Nat.mul_div_cancel_left q (by omega : 0 < 2 * D.w j)]
  push_cast
  field_simp [D.w_cast_ne j]

omit [Fintype ι] [DecidableEq ι] in
theorem bZ_map {m : ℕ} (hm : m ≠ 0) : (D.bZ m).map (Int.cast : ℤ → ℚ) = D.bQ m := by
  ext i j
  exact D.bZ_cast hm i j

omit [Fintype ι] [DecidableEq ι] in
theorem bZ_map' (m : ℕ) :
    (D.bZ m).map (Int.cast : ℤ → ℚ) = if m = 0 then 0 else D.bQ m := by
  split_ifs with hm
  · subst hm; rw [bZ_zero]; simp
  · exact D.bZ_map hm

/-- The finite row check: **row `i` of `Θ` is the Eisenstein series** to Sturm's bound. -/
def RowCheck : Prop :=
  ∀ i, ∀ m < sturmN N, ∑ j, D.bQ m i j = (-1 / 24 : ℚ) * eisCoeffN N m

/-- The finite commutation check: **`B(m₀) Θ − Θ B(m₀)` vanishes** to Sturm's bound. -/
def CommCheck (m₀ : ℕ) : Prop :=
  ∀ i j, ∀ m < sturmN N,
    ∑ k, D.bQ m₀ i k * (r2 (D.L k j) m : ℚ) = ∑ k, D.bQ m₀ j k * (r2 (D.L k i) m : ℚ)

/-- The cyclic vector: the vectors `B(m₀)^{e(k)} v` span `ℚ^ι`. -/
def Cyclic {κ : Type*} (m₀ : ℕ) (e : κ → ℕ) (v : ι → ℚ) : Prop :=
  Submodule.span ℚ (Set.range fun k : κ ↦ (D.bQ m₀ ^ e k) *ᵥ v) = ⊤

variable {D}

omit [DecidableEq ι] in
/-- **The row sums of `B(m)` for every `m`**: `Σ_j r_ij(2m)/(2 w_j) = −(1/24) eisCoeffN N m`. -/
theorem rowSum (hN : N.Prime) (hrow : D.RowCheck) (i : ι) (m : ℕ) :
    ∑ j, D.bQ m i j = (-1 / 24 : ℚ) * eisCoeffN N m := by
  have : NeZero N := ⟨hN.ne_zero⟩
  have e : ∀ m, ∑ j, D.bQ m i j = ∑ j, (1 / (2 * D.w j) : ℚ) * (r2 (D.L i j) m : ℚ) :=
    fun m ↦ Finset.sum_congr rfl fun j _ ↦ by simp only [bQ]; ring
  rw [e]
  exact thetaEis hN (D.L i) _ _ (fun m hm ↦ by rw [← e]; exact hrow i m hm) m

omit [DecidableEq ι] in
/-- **`B(m₀) Θ = Θ B(m₀)` coefficientwise, for every `m`.** -/
theorem commCoeff (hN : N.Prime) {m₀ : ℕ} (hcomm : D.CommCheck m₀) (i j : ι) (m : ℕ) :
    ∑ k, D.bQ m₀ i k * (r2 (D.L k j) m : ℚ) = ∑ k, D.bQ m₀ j k * (r2 (D.L k i) m : ℚ) := by
  have : NeZero N := ⟨hN.ne_zero⟩
  let L : ι ⊕ ι → EvenQuatGram N := Sum.elim (fun k ↦ D.L k j) (fun k ↦ D.L k i)
  let c : ι ⊕ ι → ℚ := Sum.elim (fun k ↦ D.bQ m₀ i k) (fun k ↦ -D.bQ m₀ j k)
  have e : ∀ m, ∑ k, c k * (r2 (L k) m : ℚ) =
      ∑ k, D.bQ m₀ i k * (r2 (D.L k j) m : ℚ) - ∑ k, D.bQ m₀ j k * (r2 (D.L k i) m : ℚ) := by
    intro m
    rw [Fintype.sum_sum_type]
    simp only [L, c, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have h := thetaEis hN L c 0 (fun m hm ↦ by rw [e, hcomm i j m hm, sub_self, zero_mul]) m
  rw [e, zero_mul, sub_eq_zero] at h
  exact h

omit [DecidableEq ι] in
/-- **`B(m₀)` commutes with every `B(m)`.** -/
theorem commute_bQ (hN : N.Prime) {m₀ : ℕ} (hcomm : D.CommCheck m₀) (m : ℕ) :
    Commute (D.bQ m₀) (D.bQ m) := by
  ext i j
  simp only [Matrix.mul_apply]
  have h := commCoeff hN hcomm i j m
  have hwj := D.w_cast_ne j
  calc ∑ k, D.bQ m₀ i k * D.bQ m k j
      = (∑ k, D.bQ m₀ i k * (r2 (D.L k j) m : ℚ)) / (2 * D.w j) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [bQ]; ring
    _ = (∑ k, D.bQ m₀ j k * (r2 (D.L k i) m : ℚ)) / (2 * D.w j) := by rw [h]
    _ = ∑ k, D.bQ m i k * D.bQ m₀ k j := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hwk := D.w_cast_ne k
        simp only [bQ]
        rw [D.r2_symm j k m₀, D.r2_symm k i m]
        field_simp

theorem commute_bQ_bZ (hN : N.Prime) {m₀ : ℕ} (hcomm : D.CommCheck m₀) (m : ℕ) :
    Commute (D.bQ m₀) ((D.bZ m).map (Int.cast : ℤ → ℚ)) := by
  rw [bZ_map']
  split_ifs
  · exact Commute.zero_right _
  · exact commute_bQ hN hcomm m

/-- **All the integer Brandt matrices commute**, given a cyclic vector for `B(m₀)`. -/
theorem bZ_comm (hN : N.Prime) {m₀ : ℕ} (hcomm : D.CommCheck m₀) {κ : Type*} [Fintype κ]
    {e : κ → ℕ} {v : ι → ℚ} (hcyc : D.Cyclic m₀ e v) (m n : ℕ) :
    D.bZ m * D.bZ n = D.bZ n * D.bZ m := by
  have h := commute_of_commute_of_cyclic e hcyc (commute_bQ_bZ hN hcomm m)
    (commute_bQ_bZ hN hcomm n)
  have e1 : ∀ M M' : Matrix ι ι ℤ,
      (M * M').map (Int.cast : ℤ → ℚ) = M.map Int.cast * M'.map Int.cast :=
    fun M M' ↦ Matrix.map_mul (f := Int.castRingHom ℚ)
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  show (D.bZ m * D.bZ n).map (Int.cast : ℤ → ℚ) = (D.bZ n * D.bZ m).map (Int.cast : ℤ → ℚ)
  rw [e1, e1]
  exact h.eq

omit [DecidableEq ι] in
theorem bZ_rowSum (hN : N.Prime) (hrow : D.RowCheck) (m : ℕ) (i : ι) :
    ∑ j, D.bZ m i j = sigmaN N m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [bZ_zero, sigmaN_zero]
  have h := rowSum hN hrow i m
  rw [eisCoeffN, ite_eq_right hm] at h
  have : ((∑ j, D.bZ m i j : ℤ) : ℚ) = (sigmaN N m : ℚ) := by
    push_cast
    rw [Finset.sum_congr rfl fun j _ ↦ D.bZ_cast hm i j, h]
    ring
  exact_mod_cast this

omit [Fintype ι] [DecidableEq ι] in
theorem bZ_balance (m : ℕ) (i j : ι) :
    (D.w j : ℤ) * D.bZ m i j = (D.w i : ℤ) * D.bZ m j i := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [bZ_zero]
  have : ((D.w j : ℤ) : ℚ) * D.bZ m i j = ((D.w i : ℤ) : ℚ) * D.bZ m j i := by
    rw [D.bZ_cast hm, D.bZ_cast hm]
    simp only [bQ]
    rw [D.r2_symm j i m]
    have := D.w_cast_ne i
    have := D.w_cast_ne j
    push_cast
    field_simp
  exact_mod_cast this

variable (D)

/-- **The Brandt system of the theta series** at a prime level `N`, from the finite checks and a
cyclic vector: integer matrices `B(m)_ij = r_ij(2m)/(2 w_j)` with degree `σ₁⁽ᴺ⁾(m)`, for every
`m`. -/
noncomputable def toBrandtSystem (hN : N.Prime) (hrow : D.RowCheck) {m₀ : ℕ}
    (hcomm : D.CommCheck m₀) {κ : Type*} [Fintype κ] {e : κ → ℕ} {v : ι → ℚ}
    (hcyc : D.Cyclic m₀ e v) : CauchyDirichlet.BrandtSystem ι ℕ where
  w := D.w
  w_pos := D.w_pos
  deg := sigmaN N
  B := D.bZ
  row_sum m i := bZ_rowSum hN hrow m i
  detailed_balance := D.bZ_balance
  comm := bZ_comm hN hcomm hcyc

variable {hN : N.Prime} {hrow : D.RowCheck} {m₀ : ℕ} {hcomm : D.CommCheck m₀} {κ : Type*}
  [Fintype κ] {e : κ → ℕ} {v : ι → ℚ} {hcyc : D.Cyclic m₀ e v}

theorem toBrandtSystem_B (m : ℕ) : (D.toBrandtSystem hN hrow hcomm hcyc).B m = D.bZ m := rfl

theorem toBrandtSystem_w : (D.toBrandtSystem hN hrow hcomm hcyc).w = D.w := rfl

theorem toBrandtSystem_deg : (D.toBrandtSystem hN hrow hcomm hcyc).deg = sigmaN N := rfl

/-- **The matrices of the system are the theta-series Brandt matrices** for `m ≠ 0`. -/
theorem toBrandtSystem_B_map {m : ℕ} (hm : m ≠ 0) :
    ((D.toBrandtSystem hN hrow hcomm hcyc).B m).map (Int.cast : ℤ → ℚ) = D.bQ m :=
  D.bZ_map hm

theorem toBrandtSystem_B_zero : (D.toBrandtSystem hN hrow hcomm hcyc).B 0 = 0 := D.bZ_zero

/-- **The mass of the listed classes**: `Σ_i 1/w_i = (N − 1)/12`, read from the constant term of one row.
This is the value of Eichler's mass formula; that the classes are all the classes is not proved here. -/
theorem toBrandtSystem_mass (i₀ : ι) :
    (D.toBrandtSystem hN hrow hcomm hcyc).mass = ((N : ℚ) - 1) / 12 := by
  have h := hrow i₀ 0 (by simp [sturmN])
  simp only [bQ, r2_zero, eisCoeffN, ite_true, Nat.cast_one] at h
  rw [CauchyDirichlet.BrandtSystem.mass, toBrandtSystem_w]
  have e : ∑ i, (1 : ℚ) / D.w i = 2 * ∑ j, 1 / (2 * (D.w j : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := D.w_cast_ne j
    field_simp
  rw [e, h]
  ring

/-- **Every `B(m)` is a linear combination of the powers `B(m₀)^{e(k)}`** (the commutant of a
cyclic matrix). -/
theorem toBrandtSystem_mem_span (m : ℕ) :
    ∃ c : κ → ℚ, ((D.toBrandtSystem hN hrow hcomm hcyc).B m).map (Int.cast : ℤ → ℚ) =
      ∑ k, c k • D.bQ m₀ ^ e k := by
  set φ := (Matrix.toLinAlgEquiv' : Matrix ι ι ℚ ≃ₐ[ℚ] Module.End ℚ (ι → ℚ))
  have hspan : Submodule.span ℚ (Set.range fun k ↦ φ (D.bQ m₀ ^ e k) v) = ⊤ := by
    have hfv : (fun k ↦ φ (D.bQ m₀ ^ e k) v) = fun k ↦ (D.bQ m₀ ^ e k) *ᵥ v :=
      funext fun k ↦ Matrix.toLinAlgEquiv'_apply _ _
    rw [hfv]
    exact hcyc
  obtain ⟨c, hc⟩ := Module.End.exists_eq_sum_smul_of_commute hspan
    (fun i j ↦ ((Commute.refl (D.bQ m₀)).pow_pow _ _).map φ)
    (β := φ ((D.bZ m).map (Int.cast : ℤ → ℚ)))
    fun k ↦ ((commute_bQ_bZ hN hcomm m).pow_left (e k)).map φ
  refine ⟨c, φ.injective ?_⟩
  rw [toBrandtSystem_B, hc, map_sum]
  simp [map_smul]

end ThetaBrandtData

end TauTrack.TernarySplit.ThetaBrandt
