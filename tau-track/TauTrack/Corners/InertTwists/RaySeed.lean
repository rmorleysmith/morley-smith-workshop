/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayConductor
public import TauTrack.Corners.InertTwists.RaySource
import all TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# One ramified lift per rational prime, with both auxiliaries witnessed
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
/-- The field, the prescribed prime, and the split coefficient map stay
fixed as the avoidance set varies. All unwanted lifts above the target
and the listed rational primes have zero local class. -/
theorem ReadySource.ray_seed (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (i : P) :
    ∃ (F : IntermediateField ℚ (SeparableClosure ℚ)) (_ : NumberField F)
      (w : HeightOneSpectrum (𝓞 F)) (g : AbsoluteGaloisGroup F) (d : RaySplit (W⁄F) p),
      RayChart σ W i.1 F F.val w g ∧
      ∀ C : Set (HeightOneSpectrum (𝓞 ℚ)), C.Finite →
        ∃ (M : Modulus F) (r s : HeightOneSpectrum (𝓞 F)) (a : Fˣ),
        r.under (𝓞 ℚ) ∉ C ∧ s.under (𝓞 ℚ) ∉ C ∧ SupportedRay W p w M r s a ∧
        (∀ v : HeightOneSpectrum (𝓞 F), v ≠ w →
          v.under (𝓞 ℚ) ∈ insert i.1.v (insert (rayAt p) (D.excluded ∪ C)) →
          (W⁄F).torsionRes (localization v) p (d.seed a) = 0) ∧
        (∀ v : HeightOneSpectrum (𝓞 F),
          (W⁄F).torsionRes (localization v) p (d.seed a) ∈
            unramifiedH1 (v.adicCompletion F) (((W⁄F)⁄(v.adicCompletion F)).TorsionCoeff p) ↔
          v ∉ ({w,r,s} : Finset _)) := by
  obtain ⟨F,hF,w,g,chart,make⟩ := D.prescribed_ray hc σ h2 h hu ht i
  obtain ⟨d⟩ := chart.split h2
  refine ⟨F,hF,w,g,d,chart,fun C hC => ?_⟩
  let B := insert i.1.v (insert (rayAt p) (D.excluded ∪ C))
  have hb : B.Finite := ((D.finite_excluded.union hC).insert _).insert _
  let U := HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 F) B
  have fin : U.Finite := HeightOneSpectrum.primesAbove_finite (𝓞 ℚ) (𝓞 F) hb
  obtain ⟨M,hw,depth⟩ := deep_ray_modulus p w (fin.toFinset.erase w) (Finset.notMem_erase _ _)
  obtain ⟨r,s,a,hr,hs,ray⟩ := make M hw B hb
  have htgt : w.under (𝓞 ℚ) ≠ rayAt p := by
    rw [chart.place.1]
    exact place_ne_rayAt i.1
  have deep (v : HeightOneSpectrum (𝓞 F)) (hv : v ≠ w) (hm : v.under (𝓞 ℚ) ∈ B) :
      rayDepth p v ≤ M.exponent v :=
    depth v (Finset.mem_erase.mpr ⟨hv,fin.mem_toFinset.mpr hm⟩)
  simp only [B,Set.mem_insert_iff,Set.mem_union,not_or] at hr hs
  refine ⟨M,r,s,a,hr.2.2.2,hs.2.2.2,ray,?_,?_⟩
  · intro v hv hm
    exact (d.local_zero a v).mpr (local_kummer_of_congr ray.congr v (deep v hv hm))
  apply ray.ramification h2 d htgt hr.2.1 hs.2.1
  intro v he
  exact deep v (fun hv => htgt (hv ▸ he)) (.inr (.inl he))

end TauTrack.Corners.InertTwists
