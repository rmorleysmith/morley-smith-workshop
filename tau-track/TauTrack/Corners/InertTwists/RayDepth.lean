/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
public import TauTrack.Corners.InertTwists.RayKummer

/-!
# Switching off finitely many local Kummer classes by the modulus
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

open ValuativeRel IsLocalRing

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

open IntermediateField

variable {F : Type} [Field F] [NumberField F]

open IsNonarchimedeanLocalField
variable {p : ℕ} [hp : Fact p.Prime] {a : Fˣ} {M : Modulus F}

/-- A sufficient depth even in residue characteristic p. -/
def rayDepth (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  let e := natCastValuation (v.adicCompletion F) p (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  e + 1 + e

theorem deep_ray_modulus (p : ℕ) [Fact p.Prime] (w : HeightOneSpectrum (𝓞 F))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hw : w ∉ S) :
    ∃ M : Modulus F, w ∉ M.support ∧ ∀ v ∈ S, rayDepth p v ≤ M.exponent v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Modulus.one F,by simp,by simp⟩
  | @insert v S hv ih =>
    simp only [Finset.mem_insert,not_or] at hw
    obtain ⟨N,hn,hs⟩ := ih hw.2
    obtain ⟨L,_,eq,off⟩ := N.exists_exponent_eq_and_forall_ne v (rayDepth p v)
    refine ⟨L,?_,?_⟩
    · rwa [L.mem_support_iff_exponent_ne_zero,off w hw.1,
        ← N.mem_support_iff_exponent_ne_zero]
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|h
    · exact eq.ge
    rw [off u (by rintro rfl; contradiction)]
    exact hs u h

theorem local_kummer_of_congr (ha : IsCongrOne M a) (v : HeightOneSpectrum (𝓞 F))
    (hd : rayDepth p v ≤ M.exponent v) :
    kummerMap (v.adicCompletion F) p (Nat.cast_ne_zero.mpr hp.out.ne_zero).isUnit
      (Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a) = 1 := by
  let x := Units.map (algebraMap F (v.adicCompletion F)).toMonoidHom a
  have hn : (p : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let e := natCastValuation (v.adicCompletion F) p hn
  change e + 1 + e ≤ _ at hd
  have hpw : TauCeti.unitFiltration (v.adicCompletion F) (e + 1 + e) ≤
      (powMonoidHom p : (v.adicCompletion F)ˣ →* _).range := by
    apply unitFiltration_le_range_powMonoidHom hn
    intro q hq hqv hqp
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp hqp
    exact lt_of_lt_of_le (Nat.lt_succ_self e)
      (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hq.one_lt))
  apply (kummerMap_eq_one_iff _ _).mpr
  apply hpw
  change x ∈ _
  by_cases hx : x = 1
  · rw [hx]; exact Subgroup.one_mem _
  rw [mem_unitFiltration_iff_le_log_normalizedValuationWithZero_sub_one (by omega) hx,
    HeightOneSpectrum.normalizedValuationWithZero_adicCompletion, WithZero.log_inv]
  refine le_trans (Int.ofNat_le.mpr hd) ?_
  rw [le_neg,WithZero.log_le_iff_le_exp (by
    exact (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr (fun h => hx (Units.ext h))))]
  have hv := ha.1 v ((M.mem_support_iff v).mp
    ((M.mem_support_iff_exponent_ne_zero v).mpr (by omega)))
  rw [← v.valuedAdicCompletion_eq_valuation'] at hv
  change Valued.v (algebraMap F (v.adicCompletion F) ((a : F) - 1)) ≤ _ at hv
  rw [map_sub,map_one] at hv
  exact hv

end TauTrack.Corners.InertTwists
