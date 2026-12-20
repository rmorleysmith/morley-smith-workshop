/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RiseLine

/-!
# A residual class supported at one exterior prime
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


open private restrict_away from TauTrack.Corners.InertTwists.ExchangeObstruction

/-- Across every prime which sees the bottom, the scaled child
is singular only at that prime and vanishes on the old support. -/
def ResidualChildren (w : Finset P) (b : ℕ) : Prop :=
  ∀ r : P, L r.1 (κ ∅) ≠ 0 → r ∉ w ∧
    let x := p^b • κ (insert r w)
    (∀ i ∈ w, L i.1 x = 0) ∧ AwayAt {r} x ∧
    L r.1 x ∉ unramifiedAtPow W p (m+1) r.1 ∧ p • x = 0 ∧
    (∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x)

theorem residual_children_of_replacement
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    {w : Finset P} (ew : Even w.card) (hz : ∀ i ∈ w, L i.1 (κ ∅) = 0)
    (detect : ∀ r : P, L r.1 (κ ∅) ≠ 0 → ordExp p (L r.1 (κ w)) = b+1)
    (swap : ∀ r : P, L r.1 (κ ∅) ≠ 0 → ∀ i ∈ w, ordExp p (κ (insert r (w.erase i))) ≤ b)
    (kill : ∀ r : P, L r.1 (κ ∅) ≠ 0 → p^(b+1) • κ (insert r w) = 0) :
    ResidualChildren pts h2 hρ w b := by
  intro r hr
  have hrw : r ∉ w := fun h => hr (hz _ h)
  refine ⟨hrw,?_⟩
  intro x
  have fx : (∀ g : AbsoluteGaloisGroup ℚ, g ∉ σ.fieldRange.fixingSubgroup →
      galoisConj ℚ K σ W (p^(m+1)) g x = x) := by
    intro g hg
    have ho : Odd (insert r w).card := by
      rw [Finset.card_insert_of_notMem hrw]
      exact ew.add_odd (by decide : Odd 1)
    unfold x
    rw [map_nsmul,odd_fixed pts h2 hρ hg ho]
  have old (i : P) (hi : i ∈ w) : L i.1 x = 0 := by
    have hir : i ≠ r := by rintro rfl; contradiction
    have hit : i ∈ insert r w := Finset.mem_insert_of_mem hi
    unfold x
    rw [map_nsmul,pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _), (edge_order pts h2 hρ hit).1,Finset.erase_insert_of_ne hir.symm]
    exact (local_le_global i _).trans
      (swap r hr i hi)
  have away : AwayAt {r} x := by
    apply restrict_away good ((ring_away pts h2 hρ hv (insert r w)).mono (Finset.Subset.refl _) (p^b))
    intro i hi h
    exact old i ((Finset.mem_insert.mp hi).resolve_left (fun e => h (by simp [e])))
  have sing : L r.1 x ∉ unramifiedAtPow W p (m+1) r.1 := by
    unfold x
    rw [map_nsmul]
    exact (grow_singular pts h2 hρ hrw).2 b (detect r hr)
  refine ⟨old,away,sing,?_,fx⟩
  unfold x
  rw [← mul_smul,← pow_succ',kill r hr]

/-- A minimal rise has this property at any working depth if the
singletons are flat and the negative residual group is a line. -/
theorem minimal_children (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (flat : ∀ i : P, ordExp p (κ {i}) ≤ 1)
    (small : ¬ p^2 ∣ Nat.card (negSlice σ W p m 1))
    {w : Finset P} (hw : ordExp p (κ w) = b+1) (hb : 0 < b)
    (low : ∀ t ⊂ w, ordExp p (κ t) ≤ 1) : ResidualChildren pts h2 hρ w b := by
  obtain ⟨ew,hz,detect⟩ := rise_line pts h2 hρ hB hv he flat small hw hb low
  have swap (r : P) (hr : L r.1 (κ ∅) ≠ 0) (i : P) (hi : i ∈ w) :=
    (replace_low pts h2 hρ hB hv he flat small low hr hi).trans hb
  apply residual_children_of_replacement pts h2 hρ hv ew hz (fun r => (detect r).mp) swap
  intro r hr
  have hrw : r ∉ w := fun h => hr (hz _ h)
  have bd : BoundedAt b (insert r w) (κ (insert r w)) := by
    intro i hi
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order pts h2 hρ hi).1]
    apply (local_le_global i _).trans
    rcases Finset.mem_insert.mp hi with e | h
    · rw [e,Finset.erase_insert hrw,hw]
    rw [Finset.erase_insert_of_ne (show r ≠ i from fun e => hrw (e.symm ▸ h))]
    exact (swap r hr i h).trans (Nat.le_succ _)
  have ax := branch_selmer good (ring_away pts h2 hρ hv _) bd
  have ho : Odd (insert r w).card := by
    rw [Finset.card_insert_of_notMem hrw]
    exact ew.add_odd (by decide : Odd 1)
  exact fixed_zero_of_flat pts h2 hρ hB hv he flat ax
    (fun g hg => by rw [map_nsmul,odd_fixed pts h2 hρ hg ho])

end TauTrack.Corners.InertTwists
