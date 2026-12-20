/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NegativeBudget
public import TauTrack.Corners.InertTwists.NegativeCube

/-!
# The two negative sizes at valuation one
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

include hc h2 in
/-- At trace valuation one, the large negative case exhausts the
quadratic bound and forces trivial rational primary Sha. -/
theorem ReadySource.negative_cases (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(1+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^1 • Q = D.basePoint) :
    Nat.card (negSlice σ W p 1 1) = p ∨
    (Nat.card (negSlice σ W p 1 1) = p^3 ∧
      Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(1+1))) = p^2 ∧
      Nat.card (AddCommGroup.primaryComponent W.sha p) = 1) := by
  have hρ := h.image p h2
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
  let U := D.doubled hc σ p (Set.Subset.refl _)
  by_cases big : p^2 ∣ Nat.card (negSlice σ W p 1 1)
  · have h3 := negative_cube U h2 hρ D.finite_excluded hv he big
    have hbudget := negative_budget U h2 hρ he (Q := (2 : ℤ) • Q) (by rw [smul_comm,hQ])
    obtain ⟨-,hs,hsha⟩ := kolyvagin_deep_over_K_of_vanishing hK hd σ W h2
      (fun w n => h.all_places hK hu _ (ho.pow_right n) w) hρ D.finite_excluded
      (by decide : (-1 : ℤ) * -1 = 1) U (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    rw [hs] at hbudget
    have hb := hbudget.trans (Nat.mul_dvd_mul_left _ (hsha (1+1)))
    rw [← pow_add,show 1+1+2 = 1+3 by decide,pow_add p 1 3] at hb
    have hc3 := Nat.dvd_antisymm ((Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos 1)).mp hb) h3
    rw [hc3,← pow_add,show 1+3 = (1+1)+2 by decide,pow_add p (1+1) 2] at hbudget
    refine .inr ⟨hc3,Nat.dvd_antisymm (hsha _)
      ((Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos (1+1))).mp hbudget),?_⟩
    have flat (i : P) : ordExp p (ringClassKappa U h2 hρ {i}) ≤ 1 := by
      by_contra! hi
      exact small_of_primitive_singleton U h2 hρ D.finite_excluded hv he
        (i := i) (le_antisymm (ordExp_le_zmod (N := 1+1) _) hi) big
    have hx := (D.primary_criterion hc σ h2 hρ h hu ht hd' 0).mp flat
    simp only [pow_zero,one_smul] at hx
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => (hx x).trans (hx y).symm⟩,⟨0⟩⟩
  obtain ⟨hz,nz⟩ := bottom_residual U h2 hρ he
  have kill (x : UpperH K W p 1) (hx : x ∈ negSlice σ W p 1 1) : p • x = 0 := by
    simpa only [pow_one] using hx.2.1
  left
  rw [one_line _ kill big hz nz,Nat.card_zmultiples,addOrderOf_eq_prime (kill _ hz) nz]

end TauTrack.Corners.InertTwists
