/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.DetectingRay
import all TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# A prescribed singularity supported by two detecting primes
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



/-- This refines ray_selmer by retaining the actual auxiliary places.
The nonzero output is measured at the prescribed rational prime. -/
theorem ReadySource.detector_probe (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (i : P) :
    ∃ j l : P, j ≠ l ∧ locAtPow W p (m+1) j.1 (κ ∅) ≠ 0 ∧
      locAtPow W p (m+1) l.1 (κ ∅) ≠ 0 ∧
      ∃ x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff p),
        IsSelmerAway W p ↑({i.1.v,j.1.v,l.1.v} : Finset _) x ∧
        siteLoc W p i.1.v x ∉ siteKummer W p i.1.v := by
  obtain ⟨F,hF,w,g,chart⟩ := exists_ray_chart σ W i.1
  obtain ⟨d⟩ := chart.split h2
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have non := bottom_ne (m := m) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
  let B := insert i.1.v (insert (rayAt p) D.excluded)
  have hb : B.Finite := (D.finite_excluded.insert _).insert _
  let U := HeightOneSpectrum.primesAbove (𝓞 ℚ) (𝓞 F) B
  have fin : U.Finite := HeightOneSpectrum.primesAbove_finite (𝓞 ℚ) (𝓞 F) hb
  obtain ⟨M,hw,depth⟩ := deep_ray_modulus p w (fin.toFinset.erase w) (Finset.notMem_erase _ _)
  obtain ⟨r,s,a,hr,hs,ray,j,l,er,es,ne,dj,dl⟩ := detecting_ray T h2 hρ D.finite_excluded
    (fun t => h.all_places hK hu _ (ho.pow_right (m+1)) t) non chart M hw hb
  have htgt : w.under (𝓞 ℚ) ≠ rayAt p := by rw [chart.place.1]; exact place_ne_rayAt i.1
  have deep (v : HeightOneSpectrum (𝓞 F)) (hv : v ≠ w) (hm : v.under (𝓞 ℚ) ∈ B) :
      rayDepth p v ≤ M.exponent v :=
    depth v (Finset.mem_erase.mpr ⟨hv,fin.mem_toFinset.mpr hm⟩)
  simp only [B,Set.mem_insert_iff,not_or] at hr hs
  have unr := ray.ramification h2 d htgt hr.2.1 hs.2.1
    (fun v he => deep v (fun hv => htgt (hv ▸ he)) (.inr (.inl he)))
  have away : IsSelmerAway (W⁄F) p ↑({w,r,s} : Finset _) (d.seed a) := by
    apply ray_relaxed h2 (D.goodAt D.subset_excluded) _ _ _ (fun v hv => (unr v).mpr hv)
    intro v hv he
    exact (d.local_zero a v).mpr (local_kummer_of_congr ray.congr v
      (deep v (fun e => hv (by simp [e])) (.inr he)))
  have sing : siteLoc (W⁄F) p w (d.seed a) ∉ siteKummer (W⁄F) p w := by
    rw [ray_good_iff w (D.goodAt D.subset_excluded _ (chart.place.1.symm ▸ i.2)) htgt,unr]
    exact not_not.mpr (by simp)
  obtain ⟨ax,nx⟩ := ray.descend chart h2 (d.seed a) away sing
  rw [er,es] at ax
  exact ⟨j,l,ne,dj,dl,_,ax,nx⟩

end TauTrack.Corners.InertTwists
