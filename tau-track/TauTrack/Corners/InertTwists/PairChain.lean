/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ChainData
public import TauTrack.Corners.InertTwists.DerivativePair

/-!
# Telescoping the successive kernel divisibilities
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)


local notation "P" => KolyvaginPlacePowAway K W p (m+1) B
local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k : ℕ}
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1000000

omit [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] in
theorem kernel_shrinks {s t : Finset P} (h : s ⊆ t) :
    kernelSize σ t ∣ kernelSize σ s :=
  AddSubgroup.card_dvd_of_le (show jointKernel (I := P) (V := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ) t ≤
    jointKernel (I := P) (V := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ) s from fun _ hu i hi => hu i (h hi))

theorem PairChain.terminal
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (C : PairChain pts h2 hρ s k) :
    ∃ t : Finset P, s ⊆ t ∧ Even t.card ∧ ordExp p (κ t) = m+1 ∧
      p^(2*(m-k)) * kernelSize σ t ∣ kernelSize σ s := by
  induction C with
  | @finish k s bound last =>
    refine ⟨s,Finset.Subset.refl _,hs,(full_at pts h2 hρ).mpr last,?_⟩
    rw [(full_at pts h2 hρ).mpr last] at bound
    rw [Nat.sub_eq_zero_of_le (by omega : m ≤ k)]
    simp
  | @step s ℓ r k b hl hr hk hz ho ox oy hx hy _ ih =>
    obtain ⟨t,hsub,het,hot,ht⟩ := ih (next_even hs hl hr)
    have hst : s ⊆ insert r (insert ℓ s) :=
      (Finset.subset_insert ℓ s).trans (Finset.subset_insert r _)
    refine ⟨t,hst.trans hsub,het,hot,?_⟩
    rcases hk.eq_or_lt with rfl | hlt
    · exact ht.trans (kernel_shrinks hst)
    have hb := local_order_le r.1 ho
    have he := (derivative_pair pts h2 hρ hv hs hl hr hlt hz ho ox oy hx hy).1
    rw [show m-k = b-k+(m-b) by omega, mul_add, pow_add, mul_assoc]
    exact (Nat.mul_dvd_mul_left _ ht).trans he


theorem PairChain.lower
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (C : PairChain pts h2 hρ s k) :
    p^(2*(m-k)) ∣ kernelSize σ s := by
  obtain ⟨t,-,-,-,h⟩ := PairChain.terminal pts h2 hρ hv hs C
  exact (dvd_mul_right _ _).trans h

end TauTrack.Corners.InertTwists
