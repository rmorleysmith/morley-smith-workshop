/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FirstRise

/-!
# A depth-one alternative for the twist families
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



/-- At trace valuation one, primitivity on an arbitrary support
gives the exact rational count or one of two negative obstructions.
No exchange criterion enters this implication. -/
theorem ReadySource.exact_or_negative (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(1+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^1 • Q = D.basePoint)
    {u : Finset P}
    (last : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos 1) T).derivativePoint u) :
    (selmerSize W (p^1) = p^2 ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = p^2 ∧
      PairedLayer p (AddCommGroup.primaryComponent W.sha p)) ∨
    p^2 ∣ Nat.card (negSlice σ W p 1 1) ∨
    ∃ w : Finset P, w.card ≤ u.card ∧ Even w.card ∧ ordExp p (κ w) = 2 ∧
      (∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ 1) ∧
      (∀ t : Finset P, t ⊂ w → Odd t.card → κ t = 0) ∧
      κ w ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(1+1)) ∧
      ∀ i ∈ w, locAtPow W p (1+1) i.1 (κ w) = 0 := by
  by_cases small : p^2 ∣ Nat.card (negSlice σ W p 1 1)
  · exact .inr (.inl small)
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
  have hh := (full_at (m := 1) T h2 hρ).mpr last
  rcases first_rise T h2 hρ D.finite_excluded hv he (u := u) (by rw [hh]; decide) small with
      ⟨i,hi⟩ | ⟨w,hw,ew,ow,rest⟩
  · have hf : ordExp p (κ {i}) = 1+1 :=
      le_antisymm (ordExp_le_zmod (N := 1+1) _) hi
    exact .inl ((D.singleton_of_exact hc σ h2 hρ hu ht hd' i
      ((full_at T h2 hρ).mp hf)).exact_primary h h2)
  exact .inr (.inr ⟨w,hw,ew,le_antisymm (ordExp_le_zmod (N := 1+1) _) ow,rest⟩)

end TauTrack.Corners.InertTwists
