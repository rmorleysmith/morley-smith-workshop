/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RayRealize
public import TauTrack.Corners.InertTwists.RayChoice

/-!
# Two independently detecting primes with cancelling ray changes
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

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p N : ℕ} [hp : Fact p.Prime]

local notation "eK" => absoluteGaloisGroupEquivFixingSubgroup ℚ K σ
local notation "GK" => AbsoluteGaloisGroup K
local notation "GQ" => AbsoluteGaloisGroup ℚ
set_option quotPrecheck false
local notation "T" => (W⁄K).TorsionCoeff (p ^ N)

variable {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] SeparableClosure ℚ)
local notation "GF" => AbsoluteGaloisGroup F

/-- A change in the torsion kernel preserves admissibility at this depth. -/
private theorem ray_shift (m : Modulus F) (hK : Module.finrank ℚ K = 2) (hN : 1 ≤ N)
    {τ : GQ} (outside : τ ∉ σ.fieldRange.fixingSubgroup)
    (ht : ∀ P : W.TorsionCoeff (p^N), τ • τ • P = P)
    (ns : ∀ d : ZMod p, d*d = 1 → ∃ P : W.TorsionCoeff p, τ • P ≠ d • P)
    (z : Z1 GK T) {a : GK} (ha : a ∈ torsionKernel (W⁄K) (p^N))
    (read : ∀ h : τ * (eK a : GQ) * (τ * (eK a : GQ)) ∈ σ.fieldRange.fixingSubgroup,
      (z : GK → T) ((eK).symm ⟨τ * (eK a : GQ) * (τ * (eK a : GQ)),h⟩) ≠ 0)
    (g : GF) (hg : overRat ψ g = τ * (eK a : GQ))
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hB : B.Finite) :
    ∃ i : KolyvaginPlacePow K W p N,
      (i.v ∉ B ∧ RayAt m (rayValue m g) i.v) ∧ locAtPow W p N i (z : H1 GK T) ≠ 0 := by
  have real := realize_ray ψ m g B hB
  rw [hg] at real
  have sq : τ * (eK a : GQ) * (τ * (eK a : GQ)) ∈ σ.fieldRange.fixingSubgroup :=
    (Subgroup.mul_mem_iff_of_index_two (index_fixingSubgroup_fieldRange σ hK)).2 Iff.rfl
  have fix := coe_smul_eq_self_of_smul_eq_self σ W (p^N) (smul_eq_self_of_mem_torsionKernel ha)
  apply realize_detection σ W hN hK _ _ _ z sq (read sq) real
  · exact fun h => outside (by simpa using mul_mem h (inv_mem (eK a).2))
  · intro P
    rw [mul_smul,mul_smul,fix,fix,ht]
  intro d hd
  obtain ⟨P,hP⟩ := ns d hd
  have dvd : p ∣ p^N := by simpa using Nat.pow_dvd_pow p hN
  have eq : (eK a : GQ) • P = P := by
    apply torsionCoeffCastIncl_injective W dvd
    rw [torsionCoeffCastIncl_smul,fix]
  exact ⟨P,by rwa [mul_smul,eq]⟩

/-- Independent primes over the rationals. The relation holds in the
full ray group even if it has p-torsion. -/
theorem ray_pair (m : Modulus F) (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hN : 1 ≤ N)
    (lift : ∀ u ∈ torsionKernel (W⁄K) (p^N), ∃ a, overRat ψ a = (eK u : GQ))
    (g : GF) (outside : overRat ψ g ∉ σ.fieldRange.fixingSubgroup)
    (ht : ∀ P : W.TorsionCoeff (p^N), overRat ψ g • overRat ψ g • P = P)
    (ns : ∀ d : ZMod p, d*d = 1 → ∃ P : W.TorsionCoeff p, overRat ψ g • P ≠ d • P)
    (c : H1 GK T) {δ : ZMod (p^N)} (hs : δ*δ = 1)
    (eig : galoisConj ℚ K σ W (p^N) (overRat ψ g) c = δ • c) (nz : c ≠ 0)
    {B : Set (HeightOneSpectrum (𝓞 ℚ))} (hB : B.Finite) :
    ∃ i j : KolyvaginPlacePow K W p N, i.v ∉ B ∧ j.v ∉ B ∧ i.v ≠ j.v ∧
      locAtPow W p N i c ≠ 0 ∧ locAtPow W p N j c ≠ 0 ∧
      ∃ a b : RayClassGroup m, RayAt m a i.v ∧ RayAt m b j.v ∧ rayValue m g ^ 2 = a*b := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨u,hu,test⟩ := opposite_readings σ W hK h2 hρ hN ht ns z hs eig nz
  obtain ⟨a,ha⟩ := lift u hu
  obtain ⟨i,⟨hi,ri⟩,ni⟩ := ray_shift σ W ψ m hK hN outside ht ns z hu
    (test _ (.inl rfl)) (g*a) (by rw [map_mul,ha]) hB
  obtain ⟨j,⟨hj,rj⟩,nj⟩ := ray_shift σ W ψ m hK hN outside ht ns z (inv_mem hu)
    (test _ (.inr rfl)) (g*a⁻¹) (by rw [map_mul,map_inv,ha,map_inv,Subgroup.coe_inv])
    (hB.insert i.v)
  refine ⟨i,j,hi,fun h => hj (.inr h),fun e => hj (.inl e.symm),ni,nj,_,_,ri,rj,?_⟩
  rw [map_mul,map_mul,map_inv,mul_mul_mul_comm,mul_inv_cancel,mul_one,pow_two]

end TauTrack.Corners.InertTwists
