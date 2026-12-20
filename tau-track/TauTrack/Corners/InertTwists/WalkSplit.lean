/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.StrictSplit
public import TauTrack.Corners.InertTwists.MaxWalk

/-!
# Every maximizing step splits before a terminal class is known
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


/-- Both positive and zero gains, on a prescribed pair. -/
theorem max_pair_split (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {s t : Finset P} (hs : Even s.card) (ms : MaxThrough pts h2 hρ s)
    (pos : 0 < ordExp p (κ s)) (pair : MaxPair pts h2 hρ s t)
    (ed : ordExp p (κ t) = ordExp p (κ s) + d) :
    Nonempty ((ZMod (p^d) × ZMod (p^d)) × strictGroup σ t 1 ≃+ strictGroup σ s 1) ∧
      ∀ x, StrictAt σ s 1 x → p^d • x = 0 := by
  obtain ⟨k,es⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have fs : AtSign s (-1) := .inl ⟨hs,rfl⟩
  obtain ⟨i,r,⟨hi,hmax⟩,hr,rfl,er,ei⟩ := pair
  have hrs : r ∉ s := fun h => hr (Finset.mem_insert_of_mem h)
  have he := ei.symm.le.trans (grow_singular pts h2 hρ hr).1
  have ht := hmax (insert r (insert i s))
    (by rw [Finset.card_insert_of_notMem hr,Finset.card_insert_of_notMem hi])
  have oi := (le_antisymm he ht).trans ed
  rw [es] at oi er
  have bound (j : P) (hj : j ∉ s) : ordExp p (κ (insert j s)) ≤ k+1+d :=
    (hmax _ (by rw [Finset.card_insert_of_notMem hj]; omega)).trans oi.le
  have kill := (strict_gain pts h2 hρ hB hv fs es ms ∅ d).mpr
    (fun j hj => bound j (fun h => hj (Finset.mem_union_left _ h)))
  have fi : ordExp p (L r.1 (p^(k+1) • κ (insert i s))) = d := by
    rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),ei,oi,Nat.add_sub_cancel_left]
  have fr : ordExp p (L i.1 (p^(k+1) • κ (insert r s))) = d := by
    cases d with
    | zero =>
      rw [map_nsmul,ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule
        (p := p) (N := m+1) _)]
      exact Nat.sub_eq_zero_of_le ((local_le_global i _).trans (bound r hrs))
    | succ b =>
      exact strict_reverse pts h2 hρ hv fs es ms hi hr er oi.le (bound r hrs) fi
  obtain ⟨e,-⟩ := strict_coordinates pts h2 hρ hv fs es ms hi hrs kill fi fr
  rw [neg_neg] at e kill
  exact ⟨⟨e⟩,kill⟩

end TauTrack.Corners.InertTwists
