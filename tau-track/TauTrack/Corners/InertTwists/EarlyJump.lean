/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.EarlyShadow

/-!
# A shortfall repeats the first jump above an even maximum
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


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1

local notation "G₁" => strictGroup σ (∅ : Finset P) (-1)
set_option quotPrecheck false
local notation "S" => (W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))


open private restrict_away from TauTrack.Corners.InertTwists.ExchangeObstruction

/-- The singleton gives a fixed class of order p^d. The scaled child
can pair with it at just one prime. Reciprocity forces the child
order to exceed p^d after scaling. -/
theorem early_jump (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    {z : UpperH K W p m} (hz : StrictAt σ (∅ : Finset P) (-1) z)
    (ez : p^m • z = κ ∅)
    {i : P} (mi : MaxThrough pts h2 hρ {i}) (ei : ordExp p (κ {i}) = d+1)
    (short : ¬ p^(m+1+2*b) ∣ Nat.card S)
    {w : Finset P} (ew : Even w.card) (mw : MaxThrough pts h2 hρ w)
    (hw : ordExp p (κ w) = b+1)
    (prior : ∀ t : Finset P, t.card < w.card → ordExp p (κ t) ≤ d+1)
    (hd' : 0 < d) (avoid : Finset P) :
    ∃ r ∉ w ∪ avoid, b+1+d ≤ ordExp p (κ (insert r w)) := by
  obtain ⟨silent,detect,swap⟩ := early_shadow pts h2 hρ hB hv he hz ez mi ei short ew mw hw prior
  have hm : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t ht
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)]
  have fs : AtSign (∅ : Finset P) (-1) := .inl ⟨by simp,rfl⟩
  let x := p^(0+1) • κ {i}
  have hx : StrictAt σ (∅ : Finset P) (-(-1)) x :=
    child_strict pts h2 hρ hv fs (k := 0) he hm (Finset.notMem_empty i)
  obtain ⟨r,hr,hr0,hrx⟩ := strict_detect pts h2 hρ hB fs hx (w ∪ avoid)
  have hr' : r ∉ w ∪ avoid := fun a => hr (Finset.mem_union_right _ a)
  have hrw : r ∉ w := fun a => hr' (Finset.mem_union_left _ a)
  have h0 : L r.1 (κ ∅) ≠ 0 := (ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _)).not.mp (by rw [hr0,he]; decide)
  let y := p^b • κ (insert r w)
  have ay : AwayAt {r} y := by
    apply restrict_away good ((ring_away pts h2 hρ hv (insert r w)).mono (Finset.Subset.refl _) (p^b))
    intro j hj h
    have hjr : j ≠ r := fun e => h (by simp [e])
    have hjw := (Finset.mem_insert.mp hj).resolve_left hjr
    rw [map_nsmul,pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _),(edge_order pts h2 hρ hj).1,Finset.erase_insert_of_ne hjr.symm]
    exact (local_le_global j _).trans (swap r h0 j hjw)
  refine ⟨r,hr',?_⟩
  by_contra! lt
  obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero hd'.ne'
  have ex : ordExp p x = c+1 := by
    unfold x
    rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _),ei]
    omega
  have oy : ordExp p y ≤ c+1 := by
    unfold y
    rw [ordExp_nsmul_pow (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) _)]
    omega
  have ax : AwayAt (∅ : Finset P) x := by
    have a := hx.1
    rw [mem_selmerGroup_iff,mem_shafarevichTateGroup_iff] at a
    exact fun v _ => a v
  obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
  have fy : galoisConj ℚ K σ W (p^(m+1)) g y = (-(-1 : ℤ)) • y := by
    unfold y
    rw [map_nsmul,signed_derivative pts h2 hρ hg
      ((show AtSign w (-1) from .inl ⟨ew,rfl⟩).insert hrw),smul_comm]
  have sing : p^0 • L r.1 y ∉ unramifiedAtPow W p (m+1) r.1 := by
    unfold y
    rw [pow_zero,one_smul,map_nsmul]
    exact (grow_singular pts h2 hρ hrw).2 b (detect r h0)
  have bx : BoundedAt 0 (∅ : Finset P) x := fun j hj => (Finset.notMem_empty j hj).elim
  obtain ⟨j,hj,-⟩ := rise_local hK h2 hρ hg (local_order_le r.1 (hrx.trans ex))
    (Finset.notMem_empty r) (good _ r.2) (δ := -(-1)) (by decide)
    ex.le oy (hx.2.1 g hg) fy ax ay bx (hrx.trans ex) sing
  exact Finset.notMem_empty j hj

end TauTrack.Corners.InertTwists
