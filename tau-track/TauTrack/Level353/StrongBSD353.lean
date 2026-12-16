/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.PrimeLevel.Certificate
import TauTrack.NeumannSetzer.Family
import TauTrack.Level353.Saturation353

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for `353a1` and `353a2`

Instantiates `PrimeLevel.PrimeLevelCertificate 353 E353a1Q` and derives
`strongBSD_curve353a1 : FormalConjectures.StrongBSD E353a1Q.toAffine` through
`strongBSD_of_primeLevelCertificate`, then transfers across the Neumann–Setzer
2-isogeny (`k = 4`) to `strongBSD_curve353a2 : FormalConjectures.StrongBSD E353a2Q.toAffine`.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauTrack.PrimeLevel TauTrack.NeumannSetzer TauTrack.HeegnerDenom
open TauTrack.BSDBridge TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

namespace TauTrack.Level353

noncomputable section

attribute [local instance] TauTrack.Index11.fact_neg2 TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
private theorem fact_prime_353_bsd : Fact (Nat.Prime 353) := ⟨prime_353⟩
private theorem isElliptic_nsE1_353 : (nsE1 4).IsElliptic := isElliptic_nsE1 4
private theorem isElliptic_nsE2_353 : (nsE2 4).IsElliptic := isElliptic_nsE2 4
attribute [local instance] fact_prime_353_bsd isElliptic_nsE1_353 isElliptic_nsE2_353

/-- LMFDB/Cremona minimal model `353a1 = [1, 1, 1, -2, 16]`. -/
abbrev curve353a1 : WeierstrassCurve ℤ := ⟨1, 1, 1, -2, 16⟩
abbrev E353a1Q : WeierstrassCurve ℚ := curve353a1.baseChange ℚ

/-- LMFDB/Cremona minimal model `353a2 = [1, 1, 1, -7, 4]`. -/
abbrev curve353a2 : WeierstrassCurve ℤ := ⟨1, 1, 1, -7, 4⟩
abbrev E353a2Q : WeierstrassCurve ℚ := curve353a2.baseChange ℚ

instance isElliptic_E353a1Q : E353a1Q.IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact IsUnit.mk0 _ (by norm_num)

instance isElliptic_E353a2Q : E353a2Q.IsElliptic := by
  rw [isElliptic_iff]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  exact IsUnit.mk0 _ (by norm_num)

private theorem vc_353a1 : (⟨1, -1, 0, 1⟩ : VariableChange ℚ) • nsE1 4 = E353a1Q := by
  ext <;> simp [nsE1, nsCurve1, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

private theorem vc_353a2 : (⟨1, -1, 0, 1⟩ : VariableChange ℚ) • nsE2 4 = E353a2Q := by
  ext <;> simp [nsE2, nsCurve2, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

/-- `PrimeLevelCertificate` for `353a1 = [1, 1, 1, -2, 16]`. -/
def cert353a1 : PrimeLevelCertificate 353 E353a1Q where
  W := nsCurve1 4
  vc := ⟨1, -1, 0, 1⟩
  hvc := vc_353a1
  hN2 := by norm_num
  discExp := 2
  hdiscExp_pos := by norm_num
  hΔ := by
    rw [Δ_nsCurve1 (k := 4) (N := 353) (by norm_num)]
    norm_num
  hcop := isCoprime_c₄_Δ_nsCurve1 (k := 4) (N := 353) (by norm_num)
  x₀ := (exists_nsCurve1_split_I2_node (k := 4) (N := 353) (by norm_num)).choose
  y₀ := (exists_nsCurve1_split_I2_node (k := 4) (N := 353) (by norm_num)).choose_spec.choose
  α := (exists_nsCurve1_split_I2_node (k := 4) (N := 353) (by norm_num)).choose_spec.choose_spec.choose
  heq := (exists_nsCurve1_split_I2_node (k := 4) (N := 353) (by norm_num)).choose_spec.choose_spec.choose_spec.1
  hdy := (exists_nsCurve1_split_I2_node (k := 4) (N := 353) (by norm_num)).choose_spec.choose_spec.choose_spec.2.1
  hdx := (exists_nsCurve1_split_I2_node (k := 4) (N := 353) (by norm_num)).choose_spec.choose_spec.choose_spec.2.2.1
  hα_dvd := (exists_nsCurve1_split_I2_node (k := 4) (N := 353) (by norm_num)).choose_spec.choose_spec.choose_spec.2.2.2.1
  tam := 2
  htam_pos := by norm_num
  htam := tamagawaProduct_nsE1 (k := 4) (N := 353) (by norm_num)
  tors := 2
  htors_pos := by norm_num
  htors := card_torsion_nsE1 (k := 4) (N := 353) prime_353 (by norm_num)
  shaCard := 1
  hshaCard_pos := by norm_num
  badPrimes := {2}
  h2_mem := by simp
  hdvd_mem := fun p hp hd ↦ by
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    simp [this]
  hlarge := fun {p} hp hnot ↦ by
    have hp2 : p ≠ 2 := fun h ↦ hnot (by simp [h])
    exact prime_witness_of_two (nsCurve1 4) (by norm_num) hp2
      (frobeniusTrace_nsCurve1_two_ne_three 4 hp hp2)
  D := denom353
  fr := fricke353
  hhecke := fun {_} _ hℓ _ ↦ heckeT_cusp353_prime hℓ
  htraces := fun {ℓ} _ _ ↦ traces353 ℓ
  hL_eq := L_one_eq_of_fricke_torsion_two_neg fricke353
    (isGlobalMinimal_nsE1 (k := 4) (N := 353) (by norm_num))
    (by
      change ((nsCurve1 4).map (algebraMap ℤ ℚ)).Δ < 0
      rw [map_Δ, Δ_nsCurve1 (k := 4) (N := 353) (by norm_num)]
      norm_num)
    (card_torsion_nsE1 (k := 4) (N := 353) prime_353 (by norm_num))
    fricke353_T₀_ne_zero L353_re_pos L353_re_lt_three_halves
  K := Kneg2
  hK := finrank_Kneg2
  hsep := fun {p} hp hnot ↦
    UnifiedChartSeparation.frickeLight bezout353 heckeBaseOne353
      (yK353_not_mem_nsmul hp (fun h ↦ hnot (by simp [h])))
  hsha := ShaSpec.trivial rfl fun p hm _ ↦ by
    have : p = 2 := by simpa using hm
    subst this
    exact sha_torsionBy_two_nsE1 (k := 4) (N := 353) prime_353 (by norm_num)

theorem strongBSD_curve353a1_full :
    Module.finrank ℤ E353a1Q.toAffine.Point = 0 ∧
      Finite E353a1Q.sha ∧
      Nat.card E353a1Q.sha = 1 ∧
      E353a1Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E353a1Q.toAffine :=
  strongBSD_full_of_primeLevelCertificate cert353a1

/-- **Unconditional `FormalConjectures.StrongBSD` for `353a1 = [1, 1, 1, -2, 16]`**. -/
theorem strongBSD_curve353a1 : FormalConjectures.StrongBSD E353a1Q.toAffine :=
  strongBSD_of_primeLevelCertificate cert353a1

private theorem strongBSD_nsE2_353_full :
    Module.finrank ℤ (nsE2 4).toAffine.Point = 0 ∧
      (nsE2 4).sha = ⊥ ∧
      (nsE2 4).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (nsE2 4).toAffine := by
  have h1 := strongBSD_of_variableChange_general (E₁ := E353a1Q) (E₂ := nsE1 4)
    (⟨1, -1, 0, 1⟩ : VariableChange ℚ)⁻¹ (by rw [← vc_353a1, inv_smul_smul])
    strongBSD_curve353a1_full.1 strongBSD_curve353a1_full.2.1
    strongBSD_curve353a1_full.2.2.1 strongBSD_curve353a1_full.2.2.2.1
    ((TauTrack.IsogenyBSD.exists_isContinuationOn_univ_iff_of_isogeny
      (TauCeti.Isogeny.variableChangeIsogeny (⟨1, -1, 0, 1⟩ : VariableChange ℚ)
        (congrArg WeierstrassCurve.toAffine vc_353a1))).mp
      denom353.base.exists_isContinuationOn_univ)
  have hbot : (nsE1 4).sha = ⊥ := by
    have := h1.2.1
    have hcard1 := h1.2.2.1
    refine (AddSubgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
    have : Subsingleton (nsE1 4).sha := (Nat.card_eq_one_iff_unique.mp hcard1).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : (nsE1 4).sha) 0)
  exact strongBSD_nsE2_of_nsE1 (k := 4) (N := 353) (by norm_num)
    h1.1 hbot h1.2.2.2.1 denom353.base.exists_isContinuationOn_univ

theorem strongBSD_curve353a2_full :
    Module.finrank ℤ E353a2Q.toAffine.Point = 0 ∧
      E353a2Q.sha = ⊥ ∧
      E353a2Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD E353a2Q.toAffine :=
  @strongBSD_of_variableChange (nsE2 4) E353a2Q
    (isElliptic_nsE2 4) isElliptic_E353a2Q
    ⟨1, -1, 0, 1⟩ vc_353a2
    strongBSD_nsE2_353_full.1 strongBSD_nsE2_353_full.2.1 strongBSD_nsE2_353_full.2.2.1
    ((TauTrack.IsogenyBSD.exists_isContinuationOn_univ_iff_of_isogeny
      (isogeny_ns 4 (N := 353) (by norm_num))).mp denom353.base.exists_isContinuationOn_univ)

/-- **Unconditional `FormalConjectures.StrongBSD` for `353a2 = [1, 1, 1, -7, 4]`**. -/
theorem strongBSD_curve353a2 : FormalConjectures.StrongBSD E353a2Q.toAffine :=
  strongBSD_curve353a2_full.2.2.2

end

end TauTrack.Level353
