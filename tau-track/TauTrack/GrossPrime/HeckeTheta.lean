module

public import TauTrack.GrossPrime.HeightForm
public import TauTrack.GrossZagier.RankinSelbergOne
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-!
# The Hecke operator `T_ℓ` on `M₂(Γ₀(N))` and the theta series of a definite quaternion algebra

For `ℓ` prime, `heckeT0 ℓ` is the Hecke operator `T_ℓ` on `M₂(Γ₀(N))`: the operator `heckeTNat`
of TauCeti on `M₂(Γ₁(N))`, restricted to the trivial-character space and read back on `Γ₀(N)`
through `modFormCharSpaceOneEquiv`.

* `coe_heckeT0`: it is `T_ℓ` of the restriction to `Γ₁(N)`, as a function on `ℍ`.
* `coeff_heckeT0`: **`a_n(T_ℓ g) = a_{ℓn}(g) + ℓ a_{n/ℓ}(g)`** for `ℓ ∤ N` (the second term only
  when `ℓ ∣ n`).
* `petersson_heckeT0`: **if `T_ℓ f = a f` with `a` real, then `⟨f, T_ℓ g⟩ = a ⟨f, g⟩`** for every
  `g ∈ M₂(Γ₀(N))` (self-adjointness of `T_ℓ`, from
  `RankinSelbergOne.peterssonInnerCosetsMF_heckeTCuspNat_left` and the trivial diamond action).

**The theta relation.** For theta data `D` (lattices `L_ij = I_i⁻¹ I_j`, weights `w_j`), with
`B(ℓ)_jk = r_jk(2ℓ) / (2 w_k)` (`ThetaBrandtData.bQ`):
* `HeckeThetaRel D ℓ`: **`T_ℓ θ_ij = Σ_k B(ℓ)_jk θ_ik`** for all `i, j`;
* `HeckeCheck D ℓ`: the same identity on the coefficients `n < sturmN N`, i.e.
  `r_ij(2ℓn) + ℓ r_ij(2n/ℓ) = Σ_k B(ℓ)_jk r_ik(2n)`, a finite check on the theta tables up to
  `q^{ℓ(sturmN N − 1)}`;
* `heckeThetaRel_of_check`: **the check gives the relation**, by Sturm's bound;
* `heckeT0_heightForm`: **`T_ℓ (heightForm L u v) = heightForm L u (B(ℓ)ᵀ v)`**, i.e. the height
  form intertwines the Hecke correspondence `t_ℓ = B(ℓ)ᵀ` on `ℚ^h` with `T_ℓ`.

Classical links (recalled): M. Eichler, *Über die Darstellbarkeit von Modulformen durch
Thetareihen* (1955) (the Brandt matrices give the Hecke action on theta series); B. Gross,
*Heights and the special values of L-series* (1987), Prop. 4.4 and §5; J. Sturm (1987). No
novelty is claimed.
-/

@[expose] public section

open ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.GrossPrime

open TauTrack.Siegel TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossZagier.RankinSelbergOne

/-! ## `T_ℓ` on `M₂(Γ₀(N))` -/

section Hecke

variable {N : ℕ} [NeZero N]

/-- **The Hecke operator `T_ℓ` on `M₂(Γ₀(N))`**, `ℓ` prime: `heckeTNat` on the
trivial-character space, read on `Γ₀(N)`. -/
noncomputable def heckeT0 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Module.End ℂ (ModularForm ((Gamma0 N).map (mapGL ℝ)) 2) :=
  (modFormCharSpaceOneEquiv N 2).conj
    ((heckeTNat (N := N) 2 ℓ (_hn := ⟨hℓ.ne_zero⟩)).restrict
      (p := modFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ))
      (q := modFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ))
      fun _ hf ↦ heckeTNat_mem_modFormCharSpace 2 1 hℓ hf)

/-- `T_ℓ g` is `T_ℓ` of the restriction of `g` to `Γ₁(N)`, as a function. -/
theorem coe_heckeT0 {ℓ : ℕ} (hℓ : ℓ.Prime) (g : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    ⇑(heckeT0 hℓ g) = ⇑(heckeTNat (N := N) 2 ℓ (_hn := ⟨hℓ.ne_zero⟩)
      (ModularForm.restrict (Gamma1_map_le_Gamma0_map N) g)) := by
  simp only [heckeT0, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    coe_modFormCharSpaceOneEquiv_apply, LinearMap.coe_restrict_apply,
    coe_modFormCharSpaceOneEquiv_symm_apply]

/-- The restriction of `T_ℓ g` to `Γ₁(N)` is `T_ℓ` of the restriction. -/
theorem restrict_heckeT0 {ℓ : ℕ} (hℓ : ℓ.Prime) (g : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) (heckeT0 hℓ g) =
      heckeTNat (N := N) 2 ℓ (_hn := ⟨hℓ.ne_zero⟩)
        (ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) g) := by
  ext z
  rw [ModularForm.coe_restrict, coe_heckeT0]

/-- **The coefficients of `T_ℓ g`**: `a_n(T_ℓ g) = a_{ℓn}(g) + ℓ a_{n/ℓ}(g)` (`ℓ ∤ N`). -/
theorem coeff_heckeT0 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ℓ.Coprime N)
    (g : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2) (n : ℕ) :
    (qExpansion 1 (heckeT0 hℓ g)).coeff n =
      (qExpansion 1 g).coeff (ℓ * n) +
        if ℓ ∣ n then (ℓ : ℂ) * (qExpansion 1 g).coeff (n / ℓ) else 0 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hmem := restrict_mem_modFormCharSpace_one (N := N) (k := 2) g
  have hrec := qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
    2 hℓ hℓN (1 : (ZMod N)ˣ →* ℂˣ) hmem n
  have hcoe : (⇑(heckeT0 hℓ g) : ℍ → ℂ) =
      ⇑(heckeSlashGamma1ModularFormEnd 2 (diagCosetGamma1 N ℓ)
        (ModularForm.restrict (Gamma1_map_le_Gamma0_map N) g)) := by
    rw [coe_heckeT0, heckeTNat_def]
  have hcoe' : (⇑(ModularForm.restrict (Gamma1_map_le_Gamma0_map N) g) : ℍ → ℂ) = ⇑g := rfl
  rw [hcoe, hrec, hcoe']
  simp

/-- **Self-adjointness of `T_ℓ` against a real eigenform**: if `T_ℓ f = a f` on `Γ₁(N)` with
`a` real, then `⟨f, T_ℓ g⟩ = a ⟨f, g⟩` for every `g ∈ M₂(Γ₀(N))`. -/
theorem petersson_heckeT0 {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ℓ.Coprime N)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {a : ℂ} (ha : conj a = a)
    (hf : heckeTCuspNat 2 ℓ (_hn := ⟨hℓ.ne_zero⟩)
        (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f) =
      a • CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f)
    (g : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    peterssonInnerCosetsMF f (heckeT0 hℓ g) = a * peterssonInnerCosetsMF f g := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hle : (Gamma1 N).map (mapGL ℝ) ≤ (Gamma0 N).map (mapGL ℝ) :=
    Subgroup.map_mono (Gamma1_le_Gamma0 N)
  have hg1 : ModularForm.restrict hle g ∈ modFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
    restrict_mem_modFormCharSpace_one g
  have hTg1 := heckeTNat_mem_modFormCharSpace 2 1 hℓ hg1
  have hadj := peterssonInnerCosetsMF_heckeTCuspNat_left 2 hℓN
    (CuspForm.restrict hle f) (ModularForm.restrict hle g)
  rw [hf, diamondOp_apply_of_mem_modFormCharSpace 2 1 _ hTg1, peterssonInnerCosetsMF_smul_left,
    ha] at hadj
  simp only [MonoidHom.one_apply, Units.val_one, one_smul] at hadj
  rw [← restrict_heckeT0 hℓ g, peterssonInnerCosetsMF_restrict_restrict,
    peterssonInnerCosetsMF_restrict_restrict] at hadj
  have hwc : (Gamma1 N).withCenter ≤ (Gamma0 N).withCenter :=
    Subgroup.withCenter_le_iff.mpr
      ⟨(Gamma1_le_Gamma0 N).trans (Gamma0 N).le_withCenter, (Gamma0 N).center_le_withCenter⟩
  have : (Gamma1 N).withCenter.IsFiniteRelIndex (Gamma0 N).withCenter :=
    ⟨fun h ↦ Subgroup.FiniteIndex.index_ne_zero
      (by rw [← Subgroup.relIndex_mul_index hwc, h, zero_mul])⟩
  have hidx : ((Gamma1 N).withCenter.relIndex (Gamma0 N).withCenter : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Subgroup.relIndex_ne_zero (H := (Gamma1 N).withCenter)
      (K := (Gamma0 N).withCenter))
  exact mul_left_cancel₀ hidx (by linear_combination hadj.symm)

end Hecke

/-! ## The theta relation -/

section ThetaRel

variable {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`T_ℓ θ_ij = Σ_k B(ℓ)_jk θ_ik`** for all `i, j`. -/
def HeckeThetaRel (D : ThetaBrandtData N ι) {ℓ : ℕ} (hℓ : ℓ.Prime) : Prop :=
  ∀ i j, heckeT0 hℓ (D.L i j).thetaForm = ∑ k, ((D.bQ ℓ j k : ℚ) : ℂ) • (D.L i k).thetaForm

/-- The finite check of the theta relation below Sturm's bound:
`r_ij(2ℓn) + ℓ r_ij(2n/ℓ) = Σ_k B(ℓ)_jk r_ik(2n)` for `n < sturmN N`. -/
def HeckeCheck (D : ThetaBrandtData N ι) (ℓ : ℕ) : Prop :=
  ∀ i j, ∀ n < sturmN N,
    (r2 (D.L i j) (ℓ * n) : ℚ) + (if ℓ ∣ n then (ℓ : ℚ) * r2 (D.L i j) (n / ℓ) else 0) =
      ∑ k, D.bQ ℓ j k * r2 (D.L i k) n

omit [DecidableEq ι] in
/-- **The theta relation from the finite check**, by Sturm's bound. -/
theorem heckeThetaRel_of_check (hN : N.Prime) (D : ThetaBrandtData N ι) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓN : ℓ.Coprime N) (h : HeckeCheck D ℓ) : HeckeThetaRel D hℓ := by
  intro i j
  rw [← sub_eq_zero]
  apply modFormN_eq_zero_of_coeff hN
  intro n hn
  rw [← coeffN_apply, map_sub, coeffN_apply, coeff_heckeT0 hℓ hℓN, map_sum]
  simp only [map_smul, coeffN_apply, EvenQuatGram.qExpansion_thetaForm_coeff, smul_eq_mul]
  have hq := congrArg (fun x : ℚ ↦ (x : ℂ)) (h i j n hn)
  simp only [r2] at hq
  push_cast at hq
  rw [sub_eq_zero, ← hq]
  split_ifs <;> simp

/-- The theta relation as a check on tables `sh i j = [r_ij(0), r_ij(2), …]` with natural division
`B(ℓ)_jk = r_jk(2ℓ) / 2w_k`: decidable, and checked by one kernel evaluation per level. -/
def HeckeTableCheck {n : ℕ} (sh : Fin n → Fin n → List ℕ) (w : Fin n → ℕ) (ℓ S : ℕ) : Prop :=
  ∀ i j, ∀ m < S, (sh i j).getD (ℓ * m) 0 + (if ℓ ∣ m then ℓ * (sh i j).getD (m / ℓ) 0 else 0) =
    ∑ k, (sh j k).getD ℓ 0 / (2 * w k) * (sh i k).getD m 0

instance {n : ℕ} (sh : Fin n → Fin n → List ℕ) (w : Fin n → ℕ) (ℓ S : ℕ) :
    Decidable (HeckeTableCheck sh w ℓ S) := by
  unfold HeckeTableCheck; infer_instance

omit [NeZero N] in
/-- **The theta relation's check from a table** of representation numbers up to
`q^M`, `M ≥ ℓ (sturmN N − 1)`. -/
theorem heckeCheck_of_table {n : ℕ} (D : ThetaBrandtData N (Fin n)) {ℓ M : ℕ} (hℓ0 : ℓ ≠ 0)
    (sh : Fin n → Fin n → List ℕ) (hrep : ∀ i j m, m ≤ M → r2 (D.L i j) m = (sh i j).getD m 0)
    (hM : ℓ * (sturmN N - 1) ≤ M) (hℓM : ℓ ≤ M) (h : HeckeTableCheck sh D.w ℓ (sturmN N)) :
    HeckeCheck D ℓ := by
  intro i j m hm
  have hm1 : m ≤ sturmN N - 1 := by omega
  have hℓm : ℓ * m ≤ M := (Nat.mul_le_mul_left ℓ hm1).trans hM
  have hmM : m ≤ M := (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hℓ0)).trans hℓm
  have hdM : m / ℓ ≤ M := (Nat.div_le_self m ℓ).trans hmM
  have hk : ∀ k, D.bQ ℓ j k = (((sh j k).getD ℓ 0 / (2 * D.w k) : ℕ) : ℚ) := by
    intro k
    have hd := D.dvd j k ℓ hℓ0
    rw [hrep j k ℓ hℓM] at hd
    have hw : ((2 * D.w k : ℕ) : ℚ) ≠ 0 := by
      have := D.w_pos k
      positivity
    rw [ThetaBrandtData.bQ, hrep j k ℓ hℓM, Nat.cast_div hd hw]
    push_cast
    ring
  have hq : ((((sh i j).getD (ℓ * m) 0 +
      (if ℓ ∣ m then ℓ * (sh i j).getD (m / ℓ) 0 else 0) : ℕ) : ℚ)) =
      ((∑ k, (sh j k).getD ℓ 0 / (2 * D.w k) * (sh i k).getD m 0 : ℕ) : ℚ) := by
    rw [h i j m hm]
  push_cast at hq
  rw [hrep i j (ℓ * m) hℓm, hrep i j (m / ℓ) hdM]
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [hk k, hrep i k m hmM]]
  exact hq

omit [DecidableEq ι] in
/-- **The height form intertwines `t_ℓ = B(ℓ)ᵀ` with `T_ℓ`**:
`T_ℓ (heightForm L u v) = heightForm L u (B(ℓ)ᵀ v)`. -/
theorem heckeT0_heightForm (D : ThetaBrandtData N ι) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hT : HeckeThetaRel D hℓ) (u v : ι → ℚ) :
    heckeT0 hℓ (heightForm D.L u v) = heightForm D.L u ((D.bQ ℓ).transpose.mulVec v) := by
  unfold HeckeThetaRel at hT
  simp only [heightForm, map_sum, map_smul, hT, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_div]
  push_cast
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

end ThetaRel

end TauTrack.GrossPrime
