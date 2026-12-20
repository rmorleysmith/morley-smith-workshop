/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.DepthThreeKernel

/-!
# A singular class with prescribed zero readings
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
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)

local notation "H" => UpperH K W p m
variable {F : Finset (KolyvaginPlacePowAway K W p (m+1) B)}
    {t i j r : KolyvaginPlacePowAway K W p (m+1) B} {x y z : UpperH K W p m}

/-- Conjugation fixes the class at the working depth. -/
def FixedReading (σ : K →ₐ[ℚ] SeparableClosure ℚ) (x : H) : Prop :=
  ∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
    galoisConj ℚ K σ W (p^(m+1)) g x = (1 : ℤ) • x

/-- A fixed class supported on F and a new prime r. The singular part
at r has a representative killed by p. The unramified part can be larger. -/
structure SilentLift (σ : K →ₐ[ℚ] SeparableClosure ℚ) (t : P) (F : Finset P)
    (r : P) (y : H) : Prop where
  fixed : FixedReading σ y
  away : AwayAt (insert r F) y
  zero : L t.1 y = 0
  strict : StrictAt σ F 1 (p • y)
  part : ∃ e : LocalH1Pow W p (m+1) r.1, p • e = 0 ∧
    L r.1 y - e ∈ unramifiedAtPow W p (m+1) r.1
  sing : L r.1 y ∉ unramifiedAtPow W p (m+1) r.1

omit [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] in
theorem AwayAt.enlarge (ax : AwayAt F x) {A : Finset P} (sub : F ⊆ A) : AwayAt A x := by
  simpa only [one_smul] using ax.mono sub 1

omit [IsGalois ℚ K] [IsTotallyComplex K] [W.IsElliptic] in
theorem AwayAt.reduce (ax : AwayAt F x) (ay : AwayAt F y) (a : ℤ) :
    AwayAt F (x - a • y) := by
  intro v hv
  have hx := ax v hv
  have hy := ay v hv
  unfold toPointH1 at hx hy ⊢
  rw [map_sub,map_zsmul,map_sub,map_zsmul,hx,hy,smul_zero,sub_self]

omit [IsTotallyComplex K] [W.IsElliptic] hp in
theorem FixedReading.reduce (fx : FixedReading σ x) (fy : FixedReading σ y) (a : ℤ) :
    FixedReading σ (x - a • y) := by
  intro g hg
  rw [map_sub,map_zsmul,fx g hg,fy g hg,one_zsmul,one_zsmul,one_zsmul]

omit [IsTotallyComplex K] [W.IsElliptic] in
theorem SilentLift.bound (u : SilentLift σ t F r y) : BoundedAt 0 F y := by
  intro i hi
  rw [Nat.zero_add,pow_one,← map_nsmul]
  exact u.strict.2.2 _ hi

end TauTrack.Corners.InertTwists
