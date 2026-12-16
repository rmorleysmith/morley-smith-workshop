/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PrimeLevel.Certificate
import TauTrack.Level109.StrongBSD109

/-!
# Stage 2 instance: T014 (`109a1`) re-derived through `strongBSD_of_primeLevelCertificate`

Exercises the `.hecke` (`HeckeBezout 2` + `HeckeBaseOne` over `Kneg7`) branch of
`UnifiedChartSeparation` and `ShaSpec.trivial` with `discExp = tam = tors = 1`.
-/

open WeierstrassCurve TauTrack.PrimeLevel TauTrack.Level109 TauTrack.BSDBridge
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

noncomputable section

namespace TauTrack.PrimeLevel.Examples

attribute [local instance] TauTrack.Index11.fact_neg7
  TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7
private theorem fact_prime_109_inst : Fact (Nat.Prime 109) := ⟨Level109.prime_109⟩
attribute [local instance] fact_prime_109_inst

/-- `PrimeLevelCertificate` for **`109a1 = [1, −1, 0, −8, −7]`**. -/
def cert109a1 : PrimeLevelCertificate 109 Level109.E109Q where
  W := Level109.curve109a1
  vc := 1
  hvc := one_smul _ _
  hN2 := by norm_num
  discExp := 1
  hdiscExp_pos := by norm_num
  hΔ := by rw [Level109.Δ_curve109a1]; norm_num
  hcop := Level109.isCoprime_c₄_Δ_curve109a1
  x₀ := 61
  y₀ := 24
  α := 13
  heq := by norm_num
  hdy := by norm_num
  hdx := by norm_num
  hα_dvd := by norm_num
  tam := 1
  htam_pos := by norm_num
  htam := Level109.tamagawaProduct_E109Q
  tors := 1
  htors_pos := by norm_num
  htors := Level109.card_torsion_E109Q
  shaCard := 1
  hshaCard_pos := by norm_num
  badPrimes := {2}
  h2_mem := by simp
  hdvd_mem := fun _ hp hd ↦ absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one
  hlarge := fun {p} hp hnot ↦ by
    have hp2 : p ≠ 2 := fun h ↦ hnot (by simp [h])
    refine prime_witness_of_two Level109.curve109a1 (by norm_num) hp2 ?_
    have ha2 : (Level109.curve109a1.baseChange (ZMod 2)).frobeniusTrace = 1 :=
      Level109.frobeniusTrace_curve109a1_two
    rw [ha2]
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have h1 : (1 : ZMod p) = 3 := by simpa using h
      have h0 : (2 : ZMod p) = 0 := by linear_combination -h1
      simpa using h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
  D := Level109.denom109
  fr := Level109.fricke109
  hhecke := fun {_} _ hℓ _ ↦ Level109.heckeT_cusp109_prime hℓ
  htraces := fun {ℓ} _ _ ↦ Level109.traces109 ℓ
  hL_eq := by
    have hΔneg : Level109.E109Q.Δ < 0 := by
      change (Level109.curve109a1.map (algebraMap ℤ ℚ)).Δ < 0
      rw [map_Δ, Level109.Δ_curve109a1]; norm_num
    have hmin := TauTrack.IsogenyBSD.isGlobalMinimal_of_coprime_c4_Δ Level109.curve109a1
      Level109.isCoprime_c₄_Δ_curve109a1
    have hord : addOrderOf Level109.fricke109.T₀ = 1 := by
      rw [Level109.fricke109_T₀, addOrderOf_zero]
    have hL := Level109.fricke109.L_one_eq_minimalRealPeriod_div_of_lt hmin hΔneg
      Level109.L109_re_pos hord (r := 2) (fun m hm _ ↦ by omega)
      (by
        change ((1 : ℕ) : ℝ) * Level109.L109.re < 2 * Level109.E109Q.minimalRealPeriod
        simpa using Level109.L109_re_lt_two_minimalRealPeriod)
    change ModularForm.L (by norm_num) Level109.bridge109.f 1 = _
    rw [hL]
    congr 1
    push_cast
    ring
  K := Kneg7
  hK := finrank_Kneg7
  hsep := fun {p} hp hnot ↦
    UnifiedChartSeparation.hecke Level109.heckeBezout109 Level109.heckeBaseOne109
      (by
        have : NeZero p := ⟨hp.ne_zero⟩
        have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
        simp [Level109.heckeBezout109_a2])
      (Level109.yK109_not_mem_nsmul hp (fun h ↦ hnot (by simp [h])))
  hsha := ShaSpec.trivial rfl fun p hm _ ↦ by
    have : p = 2 := by simpa using hm
    subst this
    exact Level109.sha_torsionBy_two_E109Q

/-- **T014 `109a1` re-derived via `strongBSD_of_primeLevelCertificate`**. -/
theorem strongBSD_109a1_of_cert : FormalConjectures.StrongBSD Level109.E109Q.toAffine :=
  strongBSD_of_primeLevelCertificate cert109a1

end TauTrack.PrimeLevel.Examples
