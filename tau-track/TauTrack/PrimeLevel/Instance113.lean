/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PrimeLevel.Certificate
import TauTrack.Level113.StrongBSD113

/-!
# Stage 2 instance: T017 (`113a1`) re-derived through `strongBSD_of_primeLevelCertificate`

Exercises the `.frickeLight` (`FrickeBezout` + light `HeckeBaseOne` over `Kneg7`) branch of
`UnifiedChartSeparation` AND nontrivial `VariableChange ℚ` model transport from `nsE1 (-2)`
to the LMFDB/Cremona minimal model `113a1 = [1, 1, 1, 3, −4]`.
-/

open WeierstrassCurve TauTrack.PrimeLevel TauTrack.Level113 TauTrack.NeumannSetzer
open TauTrack.BSDBridge TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

noncomputable section

namespace TauTrack.PrimeLevel.Examples

attribute [local instance] TauTrack.Index11.fact_neg7
  TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7
private theorem fact_prime_113_inst : Fact (Nat.Prime 113) := ⟨Level113.prime_113⟩
private theorem isElliptic_nsE1_113_inst : (nsE1 (-2)).IsElliptic := isElliptic_nsE1 (-2)
attribute [local instance] fact_prime_113_inst isElliptic_nsE1_113_inst

/-- `PrimeLevelCertificate` for **`113a1 = [1, 1, 1, 3, −4]`** via working model `nsCurve1 (-2)`
and coordinate change `(1, 1, 0, 0)`. -/
def cert113a1 : PrimeLevelCertificate 113 Level113.E113a1Q where
  W := nsCurve1 (-2)
  vc := ⟨1, 1, 0, 0⟩
  hvc := by
    ext <;> (simp only [Level113.E113a1Q,
      variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, WeierstrassCurve.baseChange, WeierstrassCurve.map]; norm_num)
  hN2 := by norm_num
  discExp := 2
  hdiscExp_pos := by norm_num
  hΔ := by
    rw [Δ_nsCurve1 (k := -2) (N := 113) (by norm_num)]
    norm_num
  hcop := isCoprime_c₄_Δ_nsCurve1 (k := -2) (N := 113) (by norm_num)
  x₀ := (exists_nsCurve1_split_I2_node (k := -2) (N := 113) (by norm_num)).choose
  y₀ := (exists_nsCurve1_split_I2_node (k := -2) (N := 113) (by norm_num)).choose_spec.choose
  α := (exists_nsCurve1_split_I2_node (k := -2) (N := 113) (by norm_num)).choose_spec.choose_spec.choose
  heq := (exists_nsCurve1_split_I2_node (k := -2) (N := 113) (by norm_num)).choose_spec.choose_spec.choose_spec.1
  hdy := (exists_nsCurve1_split_I2_node (k := -2) (N := 113) (by norm_num)).choose_spec.choose_spec.choose_spec.2.1
  hdx := (exists_nsCurve1_split_I2_node (k := -2) (N := 113) (by norm_num)).choose_spec.choose_spec.choose_spec.2.2.1
  hα_dvd := (exists_nsCurve1_split_I2_node (k := -2) (N := 113) (by norm_num)).choose_spec.choose_spec.choose_spec.2.2.2.1
  tam := 2
  htam_pos := by norm_num
  htam := tamagawaProduct_nsE1 (k := -2) (N := 113) (by norm_num)
  tors := 2
  htors_pos := by norm_num
  htors := card_torsion_nsE1 (k := -2) (N := 113) Level113.prime_113 (by norm_num)
  shaCard := 1
  hshaCard_pos := by norm_num
  badPrimes := {2}
  h2_mem := by simp
  hdvd_mem := fun p hp hd ↦ by
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    simp [this]
  hlarge := fun {p} hp hnot ↦ by
    have hp2 : p ≠ 2 := fun h ↦ hnot (by simp [h])
    exact prime_witness_of_two (nsCurve1 (-2)) (by norm_num) hp2
      (frobeniusTrace_nsCurve1_two_ne_three (-2) hp hp2)
  D := Level113.denom113
  fr := Level113.fricke113_fd
  hhecke := fun {_} _ hℓ _ ↦ Level113.heckeT_cusp113_prime hℓ
  htraces := fun {ℓ} _ _ ↦ Level113.traces113 ℓ
  hL_eq := L_one_eq_of_fricke_torsion_two_neg Level113.fricke113_fd
    (isGlobalMinimal_nsE1 (k := -2) (N := 113) (by norm_num))
    (by
      change ((nsCurve1 (-2)).map (algebraMap ℤ ℚ)).Δ < 0
      rw [map_Δ, Δ_nsCurve1 (k := -2) (N := 113) (by norm_num)]
      norm_num)
    (card_torsion_nsE1 (k := -2) (N := 113) Level113.prime_113 (by norm_num))
    Level113.fricke113_fd_T₀_ne_zero
    Level113.L113_re_pos Level113.L113_re_lt_three_halves
  K := Kneg7
  hK := finrank_Kneg7
  hsep := fun {p} hp hnot ↦
    UnifiedChartSeparation.frickeLight Level113.bezout113 Level113.heckeBaseOne113
      (Level113.yK113_not_mem_nsmul hp (fun h ↦ hnot (by simp [h])))
  hsha := ShaSpec.trivial rfl fun p hm _ ↦ by
    have : p = 2 := by simpa using hm
    subst this
    exact sha_torsionBy_two_nsE1 (k := -2) (N := 113) Level113.prime_113 (by norm_num)

/-- **T017 `113a1` re-derived via `strongBSD_of_primeLevelCertificate`**. -/
theorem strongBSD_113a1_of_cert : FormalConjectures.StrongBSD Level113.E113a1Q.toAffine :=
  strongBSD_of_primeLevelCertificate cert113a1

end TauTrack.PrimeLevel.Examples
