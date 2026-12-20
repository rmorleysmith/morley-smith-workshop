/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.KernelCount
public import TauTrack.Corners.InertTwists.OldPrimes

/-!
# Scaled odd derivatives in the successive rational localization kernels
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

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve ℚ}
    [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m b k : ℕ}
    {B : Set (HeightOneSpectrum (𝓞 ℚ))}

local notation "P" => KolyvaginPlacePowAway K W p (m+1) B

variable [IsGalois ℚ K] {σ : K →ₐ[ℚ] SeparableClosure ℚ} {g : AbsoluteGaloisGroup ℚ}

def localMap (σ : K →ₐ[ℚ] SeparableClosure ℚ) (t : P) :=
  (locAtPow W p (m+1) t.1).toAddMonoidHom.comp (upRestriction σ W p m)

def kernelSize (σ : K →ₐ[ℚ] SeparableClosure ℚ) (s : Finset P) :=
  Nat.card (jointKernel (I := P) (V := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ) s)

omit [W.IsElliptic] [IsGalois ℚ K] in
theorem branch_selmer {s : Finset P}
    (good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v)
    {x : UpperH K W p m} (ax : AwayAt s x) (hx : BoundedAt k s x) :
    p^(k+1) • x ∈ (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1)) := by
  rw [mem_selmerGroup_iff, mem_shafarevichTateGroup_iff]
  intro v
  by_cases hv : v ∈ Sum.inl '' (↑(s.image (fun t => t.1.w)) : Set _)
  · obtain ⟨w,hw,rfl⟩ := hv
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
    apply (condition_iff_unramified t.1 (good _ t.2) _).mpr
    rw [map_nsmul, hx t ht]
    exact Submodule.zero_mem _
  have hz := ax v hv
  unfold toPointH1 at hz
  rw [map_nsmul, map_nsmul, hz, nsmul_zero]

omit [IsGalois ℚ K] in
theorem upRestriction_injective (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (σ : K →ₐ[ℚ] SeparableClosure ℚ) (m : ℕ) :
    Function.Injective (upRestriction σ W p m) := by
  intro a b he
  apply Subtype.ext
  apply torsionRes_sepEquiv_injective_pow hK σ W h2 m
  exact h1PowIncl_injective_of_torsion_eq_zero (W⁄K) (Nat.le_succ m)
    (torsion_over_K_eq_zero hK h2 hρ) he

theorem descend_branch (hK : Module.finrank ℚ K = 2) (h2 : p ≠ 2)
    (hρ : RhoBarSurjective W p) (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v)
    {s : Finset P} {x : UpperH K W p m}
    (fx : galoisConj ℚ K σ W (p^(m+1)) g x = x)
    (ax : AwayAt s x) (hx : BoundedAt k s x)
    (hk : k ≤ b) (ox : ordExp p x ≤ b+1)
    {r : P} (ho : ordExp p (locAtPow W p (m+1) r.1 x) = b+1) :
    ∃ a, (∀ t ∈ s, localMap σ t a = 0) ∧ addOrderOf (localMap σ r a) = p^(b-k) ∧ p^(b-k) • a = 0 := by
  have hf := congrArg (fun v => p^k • v) fx
  have hs := branch_selmer good ax hx
  rw [pow_succ' p k, mul_smul] at hs
  obtain ⟨a,ha⟩ := lift_fixed_multiple hK h2 hρ hg (x := p^k • x)
    (by rw [map_nsmul]; exact hf) hs
  have he (t : P) : localMap σ t a = p^(k+1) • locAtPow W p (m+1) t.1 x := by
    change locAtPow W p (m+1) t.1 (upRestriction σ W p m a) = _
    rw [ha, map_nsmul, map_nsmul, ← mul_smul, ← pow_succ' p k]
  refine ⟨a,fun t ht => (he t).trans (hx t ht),?_,?_⟩
  · rw [he, addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),
      ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),
      ho, Nat.add_sub_add_right]
  apply upRestriction_injective hK h2 hρ σ m
  rw [map_nsmul, ha, map_zero, ← mul_smul p, ← pow_succ', ← mul_smul, ← pow_add,
    show b-k+(k+1) = b+1 by omega]
  exact (pow_nsmul_eq_zero_iff_ordExp_le
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x) _).mpr ox

omit [W.IsElliptic] [IsGalois ℚ K] in
theorem kernel_empty (σ : K →ₐ[ℚ] SeparableClosure ℚ) :
    kernelSize σ (∅ : Finset P) = selmerSize W (p^m) := by
  have he : jointKernel (I := P) (V := fun t : P => LocalH1Pow W p (m+1) t.1) (localMap σ) (∅ : Finset P) = ⊤ := by
    apply top_unique
    intro x _ i hi
    exact (Finset.notMem_empty i hi).elim
  unfold kernelSize
  rw [he, Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  rfl

end TauTrack.Corners.InertTwists
