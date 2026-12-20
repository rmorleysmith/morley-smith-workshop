/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.MinimalSigned

/-!
# A two-prime test for nontrivial quadratic Sha at every trace depth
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
set_option quotPrecheck false
local notation "X₀" => Nat.card (AddSubgroup.torsionBy (W⁄K).sha (p^(m+1)))

/-- For any maximizing singleton, every finite exclusion set
gives the same test. No lower divisibility is assumed. -/
theorem ReadySource.quadratic_iff_pair (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint)
    {i : P} (mi : MaxThrough T h2 hρ {i}) (avoid : Finset P) :
    X₀ ≠ 1 ↔ ∃ r ∉ insert i avoid, 1 < ordExp p (κ (insert r {i})) := by
  obtain ⟨hv,he,⟨z,hz,ez⟩,hs,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  constructor
  · intro ne
    by_contra! flat
    have eq := minimal_of_flat_pairs T h2 hρ D.finite_excluded hv he hz ez mi avoid flat
    rw [hs] at eq
    exact ne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (m+1))
      (eq.trans (mul_one _).symm))
  rintro ⟨r,hr,rise⟩
  have det := maximal_detects T h2 hρ D.finite_excluded hv he mi
  have lower := D.quadratic_first_square hc σ h2 hρ h hu ht hdv rise (by
    intro w hw _ cw _ _
    have hi : i ∈ w := by
      by_contra ni
      have sub : w ⊆ ({r} : Finset P) := by
        intro j hj
        rcases Finset.mem_insert.mp (hw hj) with e | e
        · exact Finset.mem_singleton.mpr e
        exact (ni ((Finset.mem_singleton.mp e) ▸ hj)).elim
      have := Finset.card_le_card sub
      rw [Finset.card_singleton] at this
      omega
    exact .inl ⟨i,hi,det⟩)
  intro eq
  rw [eq] at lower
  exact hp.out.not_dvd_one ((dvd_pow_self p (by decide : 2 ≠ 0)).trans lower)

include hc σ h2 hρ in
/-- The first nontrivial quadratic layer already contains a square
in its order. No Cassels–Tate pairing is invoked. -/
theorem ReadySource.quadratic_gap (h : LocalFamily q W A)
    (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ht : ∀ Q, p^(m+1) • Q ≠ D.basePoint) (hdv : ∃ Q, p^m • Q = D.basePoint) :
    X₀ = 1 ∨ p^2 ∣ X₀ := by
  by_cases one : X₀ = 1
  · exact .inl one
  right
  obtain ⟨hv,he,⟨z,hz,ez⟩,hs,-⟩ := D.quadratic_data hc σ h2 hρ h hu ht hdv
  by_contra fail
  have short : ¬ p^(m+1+2*1) ∣ Nat.card ((W⁄K).selmerGroup (placeEmb (K := K)) (p^(m+1))) := by
    rw [hs,pow_add p (m+1) (2*1),mul_one,Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)]
    exact fail
  obtain ⟨flat,small⟩ := first_shortfall T h2 hρ D.finite_excluded hv he hz ez short
  have eq := minimal_signed_size T h2 hρ D.finite_excluded hv he flat small hz ez
  rw [hs] at eq
  exact one (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (m+1))
    (eq.trans (mul_one _).symm))

end TauTrack.Corners.InertTwists
