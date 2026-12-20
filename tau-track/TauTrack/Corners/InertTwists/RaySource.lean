/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RaySupport
public import TauTrack.Corners.InertTwists.PrescribedSites

/-!
# Principal rays from the doubled trace in every ready family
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
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000



include hc h2 in
/-- At any admissible target we may impose the modulus and a finite
avoidance set *after* choosing the residual field and the target lift. -/
theorem ReadySource.prescribed_ray (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (i : P) :
    ∃ (F : IntermediateField ℚ (SeparableClosure ℚ)) (_ : NumberField F)
      (w : HeightOneSpectrum (𝓞 F)) (g : AbsoluteGaloisGroup F),
      RayChart σ W i.1 F F.val w g ∧
      ∀ (M : Modulus F), w ∉ M.support →
      ∀ C : Set (HeightOneSpectrum (𝓞 ℚ)), C.Finite →
        ∃ (r s : HeightOneSpectrum (𝓞 F)) (a : Fˣ),
        r.under (𝓞 ℚ) ∉ C ∧ s.under (𝓞 ℚ) ∉ C ∧ SupportedRay W p w M r s a := by
  obtain ⟨F,hF,w,g,chart⟩ := exists_ray_chart σ W i.1
  refine ⟨F,hF,w,g,chart,fun M hw C hC => ?_⟩
  have hρ := h.image p h2
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have non := bottom_ne (m := m) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
  exact supported_ray T h2 hρ D.finite_excluded
    (fun t => h.all_places hK hu _ (ho.pow_right (m+1)) t) non chart M hw hC

end TauTrack.Corners.InertTwists
