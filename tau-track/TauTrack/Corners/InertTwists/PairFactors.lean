/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.LocalPeak

/-!
# The two leading invariant factors of a successful step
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


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1
local notation "c₀" => invFactorExp p G₀

section Factors

variable {A J : Type*} [AddCommGroup A] [AddCommGroup J] [Finite A] [Finite J]

/-- Removing a top pair shifts the entire descending list by two.
Zero steps are allowed. -/
theorem pair_shift (e : (ZMod (p^d) × ZMod (p^d)) × J ≃+ A)
    (kill : ∀ x : A, p^d • x = 0) (j : ℕ) :
    invFactorExp p A (j+2) = invFactorExp p J j := by
  have kj (x : J) : p^d • x = 0 := by
    have h := kill (e (0,x))
    rw [← map_nsmul,← map_zero e] at h
    exact congrArg Prod.snd (e.injective h)
  by_cases hd : d = 0
  · exact (Nat.eq_zero_of_le_zero ((invFactorExp_le_modulus kill _).trans hd.le)).trans
      (Nat.eq_zero_of_le_zero ((invFactorExp_le_modulus kj _).trans hd.le)).symm
  have kx (x : ZMod (p^d) × J) : p^d • x = 0 :=
    Prod.ext (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := d) x.1) (kj x.2)
  have ed := Nat.pos_of_ne_zero hd
  exact (invFactorExp_congr (p := p) (e.symm.trans AddEquiv.prodAssoc) _).trans
    ((invFactorExp_zmod_pow_prod_succ (p := p) ed kx (j+1)).trans
      (invFactorExp_zmod_pow_prod_succ (p := p) ed kj j))

end Factors

omit [IsTotallyComplex K] in
theorem strict_first {s : Finset P} {δ : ℤ} :
    invFactorExp p (strictGroup σ s δ) 0 = expExp p (strictGroup σ s δ) := by
  let _ : Module (ZMod (p^(m+1))) (strictGroup σ s δ) :=
    AddCommGroup.zmodModule (fun x => strict_kill x)
  exact invFactorExp_zero_eq_expExp (N := m+1)

/-- On a prescribed successful pair the jump is forced by the
current strict group. The next kernel has exactly the tail factors. -/
theorem max_pair_factors (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s : Finset P} (hs : Even s.card) (ms : MaxThrough pts h2 hρ s)
    (pos : 0 < ordExp p (κ s))
    {t : Finset P} (pair : MaxPair pts h2 hρ s t) :
    M₀ (s.card+2) = M₀ s.card + invFactorExp p (strictGroup σ s 1) 0 ∧
    ∀ j, invFactorExp p (strictGroup σ s 1) (j+2) = invFactorExp p (strictGroup σ t 1) j := by
  have et := (pair_peaks pts h2 hρ hB pair).2
  have es := peak_eq pts h2 hρ ms
  have le := (max_pair_count pts h2 hρ hB hv hs ms pos pair).1
  obtain ⟨⟨e⟩,kill⟩ := max_pair_split pts h2 hρ hB hv hs ms pos pair (Nat.add_sub_of_le le).symm
  refine ⟨?_,pair_shift e (fun x => Subtype.ext (kill _ x.property))⟩
  rw [strict_first,et,es]
  apply le_antisymm
  · obtain ⟨-, -, bound⟩ := extension_peak pts h2 hρ hB hv (δ := -1)
      (.inl ⟨hs,rfl⟩) ms pos ∅
    rw [neg_neg] at bound
    obtain ⟨i,r,⟨hi,hmax⟩,hr,rfl,-⟩ := pair
    exact (hmax _ (by rw [Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem hi])).trans
      (bound i hi)
  have := strict_exponent.mpr kill
  omega

end TauTrack.Corners.InertTwists
