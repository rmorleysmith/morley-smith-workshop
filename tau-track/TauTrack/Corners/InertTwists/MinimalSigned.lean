/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.QuadraticLower

/-!
# Testing nontrivial quadratic Sha at every maximizing singleton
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

local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))

/-- With no positive part and only the divided trace on the
negative side, the full Selmer order is exactly p^(m+1). -/
theorem minimal_signed_size (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1))
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅) : Nat.card S = p^(m+1) := by
  have count : Nat.card S = Nat.card G₀ * Nat.card G₁ := by
    rw [signed_size (hK := hK) (σ := σ) (B := B) h2,
      natCard_eq_pow_lenExp (p := p) (N := m+1) G₀ (fun x => strict_kill x),
      natCard_eq_pow_lenExp (p := p) (N := m+1) G₁ (fun x => strict_kill x),
      pow_add p (lenExp p G₀) (lenExp p G₁)]
  have hp0 : G₀ = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact fixed_zero_of_flat pts h2 hρ hB hv he flat hx.1
      (fun g hg => by rw [hx.2.1 g hg,one_zsmul])
  obtain ⟨i,mi,-⟩ := peak_singleton pts h2 hρ hB he
  have zo := le_antisymm (ordExp_le_zmod (N := m+1) _)
    ((trace_full pts h2 hρ hB hv he ez mi).ge.trans (local_le_global i z))
  have all (x : UpperH K W p m) (hx : x ∈ G₁) : x ∈ negSlice σ W p m (m+1) :=
    ⟨hx.1,pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _,
      fun g hg => by rw [hx.2.1 g hg,neg_one_zsmul]⟩
  have hn : G₁ = AddSubgroup.zmultiples z := by
    refine le_antisymm ?_ (AddSubgroup.zmultiples_le_of_mem hz)
    intro x hx
    obtain ⟨c,hc⟩ := negative_layer small (all z hz) zo (all x hx) (all x hx).2.1
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨c,hc.symm⟩
  rw [count,hp0,hn,Nat.card_zmultiples,addOrderOf_eq_pow_ordExp
    (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) z),zo]
  simp

/-- At every maximizing singleton, even after any finite exclusions,
failure to rise implies the minimal quadratic Selmer size. -/
theorem minimal_of_flat_pairs (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {i : P} (mi : MaxThrough pts h2 hρ {i}) (avoid : Finset P)
    (flat : ∀ r ∉ insert i avoid, ordExp p (κ (insert r {i})) ≤ 1) :
    Nat.card S = p^(m+1) := by
  obtain ⟨r,hr,er⟩ := detect_fresh pts h2 hρ hB {i} avoid
  have hrs : r ∉ ({i} : Finset P) := fun a => hr (Finset.mem_union_left _ a)
  rw [Finset.singleton_union] at hr
  have le := er.ge.trans (((grow_singular pts h2 hρ hrs).1).trans (flat r hr))
  have ge := (show 1 ≤ ordExp p (κ ∅) from he.ge).trans (mi ∅ (by simp))
  have small := (small_iff_pair_bound pts h2 hρ hB hv he mi avoid).mpr
    (fun j hj => (flat j hj).trans ge)
  exact minimal_signed_size pts h2 hρ hB hv he
    (fun j => (mi {j} (by simp)).trans le) small hz ez

end TauTrack.Corners.InertTwists
