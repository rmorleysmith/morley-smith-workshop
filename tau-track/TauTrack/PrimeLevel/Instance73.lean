/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PrimeLevel.Certificate
import TauTrack.Level73.StrongBSD73

/-!
# Stage 2 instance: T012 (`73a1`) re-derived through `strongBSD_of_primeLevelCertificate`

Exercises the `.fricke` (`FrickeBezout` + `DenomBaseOne`) branch of `UnifiedChartSeparation`
and `ShaSpec.trivial` with `badPrimes = {2}` and `discExp = tam = tors = 2`.
-/

open WeierstrassCurve TauTrack.PrimeLevel TauTrack.Level73 TauTrack.BSDBridge
open TauTrack.HeegnerBridge.Instances TauTrack.Kolyvagin

noncomputable section

namespace TauTrack.PrimeLevel.Examples

attribute [local instance] TauTrack.Index11.fact_neg2
  TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
private theorem fact_prime_73_inst : Fact (Nat.Prime 73) := ⟨Level73.prime_73⟩
attribute [local instance] fact_prime_73_inst

/-- `PrimeLevelCertificate` for **`73a1 = [1, −1, 0, 4, −3]`**. -/
def cert73a1 : PrimeLevelCertificate 73 Level73.E73Q where
  W := Level73.curve73a1
  vc := 1
  hvc := one_smul _ _
  hN2 := by norm_num
  discExp := 2
  hdiscExp_pos := by norm_num
  hΔ := by rw [Level73.Δ_curve73a1]; norm_num
  hcop := Level73.isCoprime_c₄_Δ_curve73a1
  x₀ := 19
  y₀ := 27
  α := 7
  heq := by norm_num
  hdy := by norm_num
  hdx := by norm_num
  hα_dvd := by norm_num
  tam := 2
  htam_pos := by norm_num
  htam := Level73.tamagawaProduct_E73Q
  tors := 2
  htors_pos := by norm_num
  htors := Level73.card_torsion_E73Q
  shaCard := 1
  hshaCard_pos := by norm_num
  badPrimes := {2}
  h2_mem := by simp
  hdvd_mem := fun p hp hd ↦ by
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    simp [this]
  hlarge := fun {p} hp hnot ↦ by
    have hp2 : p ≠ 2 := fun h ↦ hnot (by simp [h])
    refine prime_witness_of_two Level73.curve73a1 (by norm_num) hp2 ?_
    have ha2 : (Level73.curve73a1.baseChange (ZMod 2)).frobeniusTrace = 1 :=
      Level73.frobeniusTrace_curve73a1_two
    rw [ha2]
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have h1 : (1 : ZMod p) = 3 := by simpa using h
      have h0 : (2 : ZMod p) = 0 := by linear_combination -h1
      simpa using h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h2))
  D := Level73.denom73
  fr := Level73.fricke73
  hhecke := fun {_} _ hℓ _ ↦ Level73.heckeT_cusp73_prime hℓ
  htraces := fun {ℓ} _ _ ↦ Level73.traces73 ℓ
  hL_eq := by
    have hΔneg : Level73.E73Q.Δ < 0 := by
      change (Level73.curve73a1.map (algebraMap ℤ ℚ)).Δ < 0
      rw [map_Δ, Level73.Δ_curve73a1]; norm_num
    have hmin := TauTrack.IsogenyBSD.isGlobalMinimal_of_coprime_c4_Δ Level73.curve73a1
      Level73.isCoprime_c₄_Δ_curve73a1
    have hlt : (2 : ℝ) * (ModularForm.L (by norm_num) Level73.bridge73.f 1).re <
        3 * Level73.E73Q.minimalRealPeriod := by
      rw [Level73.minimalRealPeriod_E73Q_eq]
      change (2 : ℝ) * Level73.L73.re < 3 * Level73.ω73
      linarith [Level73.L73_re_lt, Level73.omega73_ge]
    have hord : addOrderOf Level73.fricke73.T₀ = 2 := Level73.addOrderOf_T₀73
    have hL := Level73.fricke73.L_one_eq_minimalRealPeriod_div_of_lt hmin hΔneg
      Level73.L73_re_pos hord (r := 3) (fun k hk hcop ↦ by
        have hne2 : k ≠ 2 := by rintro rfl; rw [Nat.coprime_self] at hcop; omega
        omega) (by simpa using hlt)
    change ModularForm.L (by norm_num) Level73.bridge73.f 1 = _
    rw [hL]
    congr 1
    push_cast
    ring
  K := Kneg2
  hK := finrank_Kneg2
  hsep := fun {p} hp hnot ↦
    UnifiedChartSeparation.fricke Level73.frickeBezout73 Level73.denomBaseOne73
      (Level73.yK73_not_mem_nsmul hp (fun h ↦ hnot (by simp [h])))
  hsha := ShaSpec.trivial rfl fun p hm _ ↦ by
    have : p = 2 := by simpa using hm
    subst this
    exact Level73.sha_torsionBy_two_E73Q

/-- **T012 `73a1` re-derived via `strongBSD_of_primeLevelCertificate`**. -/
theorem strongBSD_73a1_of_cert : FormalConjectures.StrongBSD Level73.E73Q.toAffine :=
  strongBSD_of_primeLevelCertificate cert73a1

end TauTrack.PrimeLevel.Examples
