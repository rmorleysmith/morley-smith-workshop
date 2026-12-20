/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictReadings
public import TauTrack.Corners.InertTwists.PairInformation

/-!
# The residual kernel is the strict group at the enlarged support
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

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


omit [IsTotallyComplex K] in
theorem strict_finite (σ : K →ₐ[ℚ] SeparableClosure ℚ) (s : Finset P) (δ : ℤ) :
    Finite (strictGroup σ s δ) := by
  have : NeZero (p^(m+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hf := (W⁄K).finite_selmerGroup_place (p^(m+1)) (placeEmb (K := K))
  exact Finite.of_injective (AddSubgroup.inclusion (show strictGroup σ s δ ≤
    (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1)) from fun _ hx => hx.1))
    (AddSubgroup.inclusion_injective _)

def strictKernelEquiv (σ : K →ₐ[ℚ] SeparableClosure ℚ) (s : Finset P) (δ : ℤ) (i r : P) :
    strictGroup σ (insert r (insert i s)) δ ≃+
      ↥((strictLoc σ s δ i).ker ⊓ (strictLoc σ s δ r).ker) where
  toFun x := ⟨⟨x.val,x.property.1,x.property.2.1,fun j hj =>
    x.property.2.2 j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))⟩,
    x.property.2.2 i (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    x.property.2.2 r (Finset.mem_insert_self _ _)⟩
  invFun x := ⟨x.val.val,x.val.property.1,x.val.property.2.1,by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact x.property.2
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact x.property.1
    exact x.val.property.2.2 j hj⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end TauTrack.Corners.InertTwists
