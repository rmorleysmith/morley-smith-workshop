/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.PairWitness

/-!
# A two-prime decision at exact trace valuation one
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (1+1) D.excluded
local notation "κ" => ringClassKappa (m := 1) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


/-- The two singleton orders decide which rational count occurs
for a primitive pair with one prime detecting the bottom class. -/
theorem ReadySource.visible_pair (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(1+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^1 • Q = D.basePoint)
    {i r : P} (hri : r ≠ i) (hi : locAtPow W p (1+1) i.1 (κ ∅) ≠ 0)
    (hpnt : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) T).derivativePoint
      (insert r {i})) :
    ((ordExp p (κ {i}) = 2 ∨ ordExp p (κ {r}) = 2) ∧
      Nat.card (negSlice σ W p 1 1) = p ∧
      (selmerSize W (p^1) = p^2 ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = p^2 ∧
      PairedLayer p (AddCommGroup.primaryComponent W.sha p))) ∨
    ((ordExp p (κ {i}) ≤ 1 ∧ ordExp p (κ {r}) ≤ 1) ∧
      (Nat.card (negSlice σ W p 1 1) = p^3 ∧
      Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(1+1))) = p^2 ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = 1)) := by
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(1+1)) w :=
    fun w => h.all_places hK hu _ (ho.pow_right (1+1)) w
  obtain ⟨Q,hQ⟩ := hdv
  have hd' : ∃ R, p^1 • R = D.basePoint := ⟨Q,hQ⟩
  have he := bottom_order (m := 1) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    ⟨(2 : ℤ) • Q,by rw [smul_comm,hQ]⟩
  have cases := D.negative_cases hc σ h2 h hu ht hd'
  by_cases full : ordExp p (κ {i}) = 2 ∨ ordExp p (κ {r}) = 2
  · obtain ⟨j,hj⟩ : ∃ j : P, ordExp p (κ {j}) = 1+1 := by
      rcases full with h' | h'
      · exact ⟨i,h'⟩
      exact ⟨r,h'⟩
    have small := small_of_primitive_singleton T h2 hρ D.finite_excluded hv he hj
    have hs := cases.resolve_right (fun h' => small (by rw [h'.1]; exact pow_dvd_pow _ (by decide)))
    exact .inl ⟨full,hs,(D.singleton_of_exact hc σ h2 hρ hu ht hd' j
      ((full_at T h2 hρ).mp hj)).exact_primary h h2⟩
  have ll : ordExp p (κ {i}) ≤ 1 ∧ ordExp p (κ {r}) ≤ 1 := by
    have := ordExp_le_zmod (p := p) (N := 1+1) (κ {i})
    have := ordExp_le_zmod (p := p) (N := 1+1) (κ {r})
    omega
  have pair : PairWitness T h2 hρ i r := by
    refine ⟨hri,hi,?_⟩
    rw [(full_at T h2 hρ).mpr hpnt]
    exact Nat.lt_succ_of_le (max_le ll.1 ll.2)
  have big := large_of_pair T h2 hρ hv he pair
  refine .inr ⟨ll,cases.resolve_left (fun h' => ?_)⟩
  rw [h'] at big
  exact (Nat.not_succ_le_self 1)
    ((Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (show p^2 ∣ p^1 by rwa [pow_one]))

end TauTrack.Corners.InertTwists
