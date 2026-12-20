/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayChart
public import TauTrack.Corners.InertTwists.RayPair
public import TauTrack.Corners.InertTwists.RayDivisor

/-!
# A prescribed prime and two supported auxiliary primes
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


variable {F : Type} [Field F] [NumberField F] {ψ : F →ₐ[ℚ] SeparableClosure ℚ}
    {w : HeightOneSpectrum (𝓞 F)} {g : AbsoluteGaloisGroup F}

local notation "QPrime" => HeightOneSpectrum (𝓞 ℚ)

/-- Arithmetic information attached to a principal ray relation.
The two exceptional primes each have a global witness. -/
structure SupportedRay (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (M : Modulus F)
    (r s : HeightOneSpectrum (𝓞 F)) (a : Fˣ) : Prop where
  degree : r.asIdeal.inertiaDeg ℤ = 1 ∧ s.asIdeal.inertiaDeg ℤ = 1
  separate : w.under (𝓞 ℚ) ≠ r.under (𝓞 ℚ) ∧ w.under (𝓞 ℚ) ≠ s.under (𝓞 ℚ) ∧
    r.under (𝓞 ℚ) ≠ s.under (𝓞 ℚ)
  helpers : SupportedSites W p {r.under (𝓞 ℚ),s.under (𝓞 ℚ)}
  congr : IsCongrOne M a
  divisor : ∀ u : HeightOneSpectrum (𝓞 F),
    rayOrd u a = (if w = u then 2 else 0) - (if r = u then 1 else 0) -
      (if s = u then 1 else 0)

omit [IsTotallyComplex K] [IsGalois ℚ K] [W.IsElliptic] in
theorem RayChart.lift_kernel {i : KolyvaginPlacePow K W p (m+1)}
    (chart : RayChart σ W i F ψ w g)
    (u : AbsoluteGaloisGroup K) (hu : u ∈ torsionKernel (W⁄K) (p^(m+1))) :
    ∃ a, overRat ψ a = (absoluteGaloisGroupEquivFixingSubgroup ℚ K σ u : AbsoluteGaloisGroup ℚ) := by
  let y : AbsoluteGaloisGroup ℚ := absoluteGaloisGroupEquivFixingSubgroup ℚ K σ u
  have fix := coe_smul_eq_self_of_smul_eq_self σ W (p^(m+1))
    (smul_eq_self_of_mem_torsionKernel hu)
  have hy : y ∈ ψ.fieldRange.fixingSubgroup := by
    apply (chart.action _).mpr
    left
    intro x
    have dv : p ∣ p^(m+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
    apply torsionCoeffCastIncl_injective W dv
    rw [torsionCoeffCastIncl_smul]
    exact fix _
  obtain ⟨a,ha⟩ := (absoluteGaloisGroupEquivFixingSubgroup ℚ F ψ).surjective ⟨y,hy⟩
  exact ⟨a,congrArg Subtype.val ha⟩

/-- The modulus can be chosen after the target prime. The only
condition on it is avoidance of w. The extra exclusion list is free. -/
theorem supported_ray (hB : B.Finite)
    (hv : ∀ t : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) t)
    (nz : κ ∅ ≠ 0) {i : KolyvaginPlacePow K W p (m+1)}
    (chart : RayChart σ W i F ψ w g) (M : Modulus F) (hw : w ∉ M.support)
    {C : Set QPrime} (hc : C.Finite) :
    ∃ (r s : HeightOneSpectrum (𝓞 F)) (a : Fˣ),
      r.under (𝓞 ℚ) ∉ C ∧ s.under (𝓞 ℚ) ∉ C ∧ SupportedRay W p w M r s a := by
  have eig : galoisConj ℚ K σ W (p^(m+1)) (overRat ψ g) (κ ∅) =
      (-1 : ZMod (p^(m+1))) • κ ∅ := by
    rw [neg_one_smul]
    exact even_sign pts h2 hρ chart.outside (by simp)
  obtain ⟨j,l,hj,hl,ne,dj,dl,a,b,⟨r,hr,er,fr,ar⟩,⟨s,hs,es,fs,as'⟩,eq⟩ :=
    ray_pair σ W ψ M hK h2 hρ (Nat.succ_pos m) chart.lift_kernel g
      chart.outside chart.square chart.nonscalar (κ ∅) (by simp : (-1 : ZMod (p^(m+1))) * -1 = 1)
      eig nz ((hB.union hc).insert i.v)
  rw [chart.artin M hw,← ar,← as'] at eq
  obtain ⟨x,hx,div⟩ := ray_generator M eq
  simp only [Set.mem_insert_iff,Set.mem_union,not_or] at hj hl
  refine ⟨r,s,x,by rw [er]; exact hj.2.2,by rw [es]; exact hl.2.2,⟨fr,fs⟩,?_,?_,hx,div⟩
  · rw [er,es,chart.place.1]
    exact ⟨Ne.symm hj.1,Ne.symm hl.1,ne⟩
  rw [er,es]
  intro u hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact ⟨rational_site_plane p j (good _ hj.2.1),
      residual_of_bottom pts h2 hρ hv (r := ⟨j,hj.2.1⟩) dj⟩
  exact ⟨rational_site_plane p l (good _ hl.2.1),
    residual_of_bottom pts h2 hρ hv (r := ⟨l,hl.2.1⟩) dl⟩

end TauTrack.Corners.InertTwists
