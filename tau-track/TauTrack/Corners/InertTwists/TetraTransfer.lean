/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TetraVertices

/-!
# Transport between exceptional primes at p = 3

Reciprocity pairs the two non-null vertices. Their readings are
singular, so a witness at either prime suffices to repair the other.
With three exceptions the three values are equal or all distinct.
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists

open WeierstrassCurve TauCeti TauCeti.ContCohomology TauTrack.Kolyvagin
open TauTrack.LocalTamagawa TauTrack.KolyvaginDeep
open NumberField IsDedekindDomain
open scoped NumberField Classical LinearAlgebra.Projectivization

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]

local notation "P" => HeightOneSpectrum (𝓞 ℚ)

/-- Self-pairing of the local reading. -/
def tetraReading (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : P)
    (x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 3)) : ZMod 3 :=
  sitePairing W 3 v (siteLoc W 3 v x) (siteLoc W 3 v x)

variable {v r s : P} {x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 3)}

theorem tetraReading_singular (ne : tetraReading W v x ≠ 0) :
    siteLoc W 3 v x ∉ siteKummer W 3 v :=
  fun h => ne (kummer_isotropic W 3 v _ h _ h)

theorem tetraReading_pair (vr : v ≠ r) (hx : IsSelmerAway W 3 ↑({v,r} : Finset P) x) :
    tetraReading W v x + tetraReading W r x = 0 := by
  have h := sum_localTateWeilPairing_eq_zero_of_isSelmerAway
    (E := W) (p := 3) localization {v,r} hx hx
  rw [Finset.sum_pair vr] at h
  exact h

/-- A non-null reading forces the other exceptional place to be the
opposite non-null vertex, exchanged by the square corner S. -/
theorem tetraReading_opposite (vr : v ≠ r)
    (hx : IsSelmerAway W 3 ↑({v,r} : Finset P) x) (ne : tetraReading W v x ≠ 0)
    {e : Fin 4 ≃ ℙ (ZMod 3) (SiteSpace W 3 v)} (he : TateVertices W v e)
    {f : Fin 4 ≃ ℙ (ZMod 3) (SiteSpace W 3 r)} (hf : TateVertices W r f)
    {i j : Fin 4} {nv : siteLoc W 3 v x ≠ 0} {nr : siteLoc W 3 r x ≠ 0}
    (hi : Projectivization.mk (ZMod 3) _ nv = e i)
    (hj : Projectivization.mk (ZMod 3) _ nr = f j) :
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
  have sum := tetraReading_pair vr hx
  unfold tetraReading at sum ne
  rw [(he i _ nv hi).2,(hf j _ nr hj).2] at sum
  rw [(he i _ nv hi).2] at ne
  exact (by decide : ∀ i j, tetraValue i + tetraValue j = 0 → tetraValue i ≠ 0 →
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) i j sum ne

private theorem tetra_one (pv : SitePlane W 3 v) (pr : SitePlane W 3 r)
    (vr : v ≠ r) (hx : IsSelmerAway W 3 ↑({v,r} : Finset P) x)
    (ne : tetraReading W v x ≠ 0) (hr : RationalRelaxed W 3 {r}) : RationalRelaxed W 3 {v} := by
  have sites : SupportedSites W 3 {r} := by
    intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact ⟨pr,hr⟩
  exact sites.repair (by simpa using vr) pv hx (tetraReading_singular ne)

theorem tetraReading_transfer (pv : SitePlane W 3 v) (pr : SitePlane W 3 r)
    (vr : v ≠ r) (hx : IsSelmerAway W 3 ↑({v,r} : Finset P) x)
    (ne : tetraReading W v x ≠ 0) : RationalRelaxed W 3 {v} ↔ RationalRelaxed W 3 {r} := by
  have nr : tetraReading W r x ≠ 0 := by
    intro zero
    have h := tetraReading_pair vr hx
    rw [zero,add_zero] at h
    exact ne h
  exact ⟨tetra_one pr pv vr.symm (by rwa [Finset.pair_comm]) nr,tetra_one pv pr vr hx ne⟩

theorem tetraReading_duality (pv : SitePlane W 3 v) (pr : SitePlane W 3 r)
    (zero : ∀ y ∈ selmerSpace W 3, y = 0)
    (vr : v ≠ r) (hx : IsSelmerAway W 3 ↑({v,r} : Finset P) x)
    (ne : tetraReading W v x ≠ 0) : SiteDuality W 3 v ↔ SiteDuality W 3 r := by
  have h := tetraReading_transfer pv pr vr hx ne
  have triv : ¬ ∃ y ∈ selmerSpace W 3, y ≠ 0 := by
    rintro ⟨y,hy,ny⟩
    exact ny (zero y hy)
  rwa [pv.residual_iff,pr.residual_iff,or_iff_left triv,or_iff_left triv] at h

private theorem tetra_three (vr : v ≠ r) (vs : v ≠ s) (rs : r ≠ s)
    (hx : IsSelmerAway W 3 ↑({v,r,s} : Finset P) x) :
    tetraReading W v x + (tetraReading W r x + tetraReading W s x) = 0 := by
  have h := sum_localTateWeilPairing_eq_zero_of_isSelmerAway
    (E := W) (p := 3) localization {v,r,s} hx hx
  rw [Finset.sum_insert (by simp [vr,vs]),Finset.sum_pair rs] at h
  exact h

/-- In characteristic three, either all three readings agree or
they are a permutation of 0, 1, −1. -/
theorem tetraReading_triple (vr : v ≠ r) (vs : v ≠ s) (rs : r ≠ s)
    (hx : IsSelmerAway W 3 ↑({v,r,s} : Finset P) x) :
    (tetraReading W v x = tetraReading W r x ∧ tetraReading W r x = tetraReading W s x) ∨
    (tetraReading W v x ≠ tetraReading W r x ∧ tetraReading W r x ≠ tetraReading W s x ∧
      tetraReading W v x ≠ tetraReading W s x) :=
  (by decide : ∀ a b c : ZMod 3, a + (b + c) = 0 →
    (a = b ∧ b = c) ∨ (a ≠ b ∧ b ≠ c ∧ a ≠ c)) _ _ _ (tetra_three vr vs rs hx)

/-- The two auxiliary self-pairings alone suffice if they are equal
and nonzero, or exactly one vanishes. The cancelling case gives no
such conclusion from these two values alone. -/
theorem tetraReading_repair (pv : SitePlane W 3 v) (helpers : SupportedSites W 3 {r,s})
    (vr : v ≠ r) (vs : v ≠ s) (rs : r ≠ s) (hx : IsSelmerAway W 3 ↑({v,r,s} : Finset P) x)
    (test : (tetraReading W r x = tetraReading W s x ∧ tetraReading W r x ≠ 0) ∨
      ¬ (tetraReading W r x = 0 ↔ tetraReading W s x = 0)) :
    RationalRelaxed W 3 {v} := by
  apply helpers.repair (by simp [vr,vs]) pv hx
  apply tetraReading_singular
  exact (by decide : ∀ a b c : ZMod 3, a + (b + c) = 0 →
    ((b = c ∧ b ≠ 0) ∨ ¬ (b = 0 ↔ c = 0)) → a ≠ 0) _ _ _ (tetra_three vr vs rs hx) test

end TauTrack.Corners.InertTwists
