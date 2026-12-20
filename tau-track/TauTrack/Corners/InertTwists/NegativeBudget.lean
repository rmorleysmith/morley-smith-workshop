/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NegativeTest

/-!
# The trace contribution to the negative Selmer bound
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


open private natCard_dvd_of_injective_hom from TauTrack.Corners.InertTwists.TraceStructure

/-- The trace accounts for at least p^m elements in the image of
multiplication by p. Count their contribution before bounding the kernel. -/
theorem residual_budget {G : Type*} [AddCommGroup G] {p m : ℕ} [hp : Fact p.Prime]
    [Module (ZMod (p^(m+1))) G] (S A : AddSubgroup G)
    (ha : A ≤ S) (kill : ∀ y ∈ A, p • y = 0)
    {x : G} (hx : x ∈ S) (nx : p^m • x ≠ 0) :
    p^m * Nat.card A ∣ Nat.card S := by
  let f : S →+ G := p • S.subtype
  let g : A →+ f.ker :=
    { toFun := fun y => ⟨⟨y.val,ha y.property⟩,kill y.val y.property⟩
      map_zero' := Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  have hg : Function.Injective g :=
    fun _ _ h => Subtype.ext (congrArg (fun z : f.ker => z.val.val) h)
  have hy := addOrderOf_dvd_natCard (⟨p • x,⟨x,hx⟩,rfl⟩ : f.range)
  rw [← AddSubgroup.addOrderOf_coe] at hy
  change addOrderOf (p • x) ∣ _ at hy
  have hk := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) x
  have ht : ordExp p x = m+1 := le_antisymm (ordExp_le_of_pow_nsmul hk)
    (Nat.lt_of_not_ge ((pow_nsmul_eq_zero_iff_ordExp_le hk m).not.mp nx))
  have ho : ordExp p (p • x) = m := by
    simpa only [ht,pow_one,Nat.add_sub_cancel] using ordExp_nsmul_pow hk 1
  rw [addOrderOf_eq_pow_ordExp (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),ho] at hy
  rw [← AddSubgroup.card_ker_mul_card_range f,mul_comm]
  exact Nat.mul_dvd_mul (natCard_dvd_of_injective_hom g hg) hy

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [hp : Fact p.Prime] {m : ℕ}
    {σ : K →ₐ[ℚ] SeparableClosure ℚ} {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    {good : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B → HasGoodReductionAt W v}
    {Y : (W⁄K).toAffine.Point}
    (pts : RingClassHeegnerPointsDeep hK hd σ W p B good (-1) Y)
    (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "κ" => ringClassKappa (m := m) pts h2 hρ

variable {b k d : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

theorem negative_budget (he : ordExp p (κ ∅) = 1)
    {Q : (W⁄K).toAffine.Point} (hQ : p^m • Q = Y) :
    p^m * Nat.card (negSlice σ W p m 1) ∣ Nat.card S := by
  apply residual_budget (m := m) (p := p) S (negSlice σ W p m 1)
    (fun _ h => h.1)
    (fun _ h => by simpa only [pow_one] using h.2.1) (x := traceClass W p m Q)
  · exact (W⁄K).kummerMap_mem_selmerGroup _ _ _
  rw [trace_bottom pts h2 hρ hQ]
  exact (bottom_residual pts h2 hρ he).2

end TauTrack.Corners.InertTwists
