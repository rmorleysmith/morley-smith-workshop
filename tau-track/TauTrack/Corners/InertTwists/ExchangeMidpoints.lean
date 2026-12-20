/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.WalkMidpoint

/-!
# Maximal derivatives and intermediate kernel sizes along the same walk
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
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded


set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


/-- Both numerical laws on a single sequence for the twisted source. -/
theorem ReadySource.midpoints_of_exchange (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {u avoid : Finset P}
    (last : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) T).derivativePoint u)
    (rule : ExchangeCriterion T h2 hρ avoid u.card) :
    ∃ f : ℕ → Finset P, f 0 = ∅ ∧ ∀ n, (f n).card = 2*n ∧
      EvenMaximum T h2 hρ avoid (f n) ∧ MaxPair T h2 hρ (f n) (f (n+1)) ∧
      peak (m := m) T h2 hρ (2*n+1) = peak (m := m) T h2 hρ (2*n+2) ∧
      kernelSize σ (f n) = p^(2*(m+1-ordExp p (ringClassKappa T h2 hρ (f n)))) ∧
      MidpointAt T h2 hρ (f n) (f (n+1)) := by
  have sharp := (D.exact_of_exchange hc σ h2 hρ h hu ht hdv last rule).1
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w :=
    fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w
  obtain ⟨Q,hQ⟩ := hdv
  have he := bottom_order T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
    ⟨(2 : ℤ) • Q,by rw [smul_comm,hQ]⟩
  have hh := (full_at T h2 hρ).mpr last
  obtain ⟨f,hf,walk⟩ := max_walk T h2 hρ D.finite_excluded hv hh rule (by rw [he]; decide)
  refine ⟨f,hf,fun n => ⟨(walk n).1,(walk n).2.1,(walk n).2.2,?_,
    walk_midpoints T h2 hρ hv hh f walk hf he sharp n⟩⟩
  obtain ⟨h1,h2'⟩ := pair_peaks T h2 hρ D.finite_excluded (walk n).2.2
  rw [← (walk n).1]
  exact h1.trans h2'.symm

end TauTrack.Corners.InertTwists
