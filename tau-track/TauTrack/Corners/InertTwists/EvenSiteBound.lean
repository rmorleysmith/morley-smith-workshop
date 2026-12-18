/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.PairOrder
import TauTrack.Corners.InertTwists.NegativeDetector

/-!
# An even derivative is bounded by odd readings at its own sites
-/

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauCeti.ContCohomology TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open scoped AdicCompletionExtension

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
    {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}
    {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete)
    (σ : K →ₐ[ℚ] SeparableClosure ℚ) (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)

local notation "T" => D.doubled hc σ p (Set.Subset.refl _)
local notation "P" => KolyvaginPlacePowAway K W p (m+1) D.excluded
local notation "κ" => ringClassKappa (m := m) T h2 hρ

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "M₀" => peak (m := m) T h2 hρ
local notation "L" => locAtPow W p (m+1)

/-- At any nonempty even support, subtracting the first even jump
leaves at most the largest local order exponent of a preceding odd
derivative at one of its sites. The support need not be maximizing. -/
theorem ReadySource.even_site_bound (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {s : Finset P} (es : Even s.card) (ne : s.Nonempty) {d : ℕ}
    (low : ∀ j ∈ s, ∀ v : Finset P, v.card+1 = s.card →
      ordExp p (L j.1 (κ v)) ≤ d+1) :
    ordExp p (κ s) ≤ d+1+(M₀ 2-M₀ 1) := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  have hB := D.finite_excluded
  obtain ⟨i,mi,-⟩ := peak_singleton T h2 hρ hB he
  have kill := (D.pair_exponent hc σ h2 hρ h hu ht hdv mi (M₀ 2-M₀ 1)).mpr le_rfl
  have old {w : Finset P} (cw : w.card = s.card) (j : P) (hj : j ∈ s) (hjw : j ∈ w) :
      p^(d+1) • L j.1 (κ w) = 0 := by
    rw [pow_nsmul_eq_zero_iff_ordExp_le (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _), (edge_order T h2 hρ hjw).1]
    exact low j hj _ ((Finset.card_erase_add_one hjw).trans cw)
  by_contra! high
  obtain ⟨b,eb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ s) ≠ 0)
  have bd : BoundedAt d s (κ s) := fun j hj => old rfl j hj hj
  have detect (r : P) (det : L r.1 (κ ∅) ≠ 0) : ordExp p (L r.1 (κ s)) = b+1 :=
    negative_detected T h2 hρ hB hv he hz ez mi kill es bd (by omega) eb det
  have silent (j : P) (hj : j ∈ s) : L j.1 (κ ∅) = 0 := by
    by_contra nd
    have le := (detect j nd).ge.trans (ordExp_le_of_pow_nsmul (bd j hj))
    omega
  obtain ⟨r,hr,det,j,hj,up⟩ := D.detector_exchange hc σ h2 hρ h hu ht hdv es ne silent detect
  let w := insert r (s.erase j)
  have hrw : r ∈ w := Finset.mem_insert_self _ _
  have cw : w.card = s.card := by
    unfold w
    rw [Finset.card_insert_of_notMem (fun a => hr (Finset.mem_of_mem_erase a)),
      Finset.card_erase_add_one hj]
  have ew : Even w.card := by rwa [cw]
  have others (l : P) (hl : l ∈ w) (nl : l ≠ r) : p^(d+1) • L l.1 (κ w) = 0 :=
    old cw l (Finset.mem_of_mem_erase ((Finset.mem_insert.mp hl).resolve_left nl)) hl
  have last := last_detector T h2 hρ hv hz ez ew hrw det others
  have all : BoundedAt d w (κ w) := by
    intro l hl
    by_cases eq : l = r
    · rwa [eq]
    exact others l hl eq
  change b+1 ≤ ordExp p (κ w) at up
  obtain ⟨c,ec⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ordExp p (κ w) ≠ 0)
  have full := negative_detected T h2 hρ hB hv he hz ez mi kill ew all (by omega) ec det
  have le := full.ge.trans (ordExp_le_of_pow_nsmul last)
  omega

end TauTrack.Corners.InertTwists
