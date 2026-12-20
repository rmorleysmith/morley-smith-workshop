/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.WalkChain

/-!
# Indivisible derivative points at every larger support size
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

variable {b k : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000


/-- At fixed modulus a primitive support begins an infinite nested
sequence of primitive supports. This uses no exchange or plateau test.
The avoidance list can change at each stage. -/
theorem primitive_tower (hB : B.Finite) (u : Finset P)
    (last : ∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint u)
    (avoid : ℕ → Finset P) :
    ∃ f : ℕ → Finset P, f 0 = u ∧ ∀ n,
      (f n).card = u.card+n ∧
      (∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint (f n)) ∧
      ∃ r ∉ f n ∪ avoid n, f (n+1) = insert r (f n) ∧
        ordExp p (locAtPow W p (m+1) r.1 (κ (f (n+1)))) = m+1 := by
  choose prime hprime hloc using fun n (s : Finset P) => detect_fresh pts h2 hρ hB s (avoid n)
  let f : ℕ → Finset P := fun n => Nat.rec u (fun k s => insert (prime k s) s) n
  have hr (n : ℕ) : prime n (f n) ∉ f n :=
    fun h => hprime n (f n) (Finset.mem_union_left _ h)
  have hf (n : ℕ) : (f n).card = u.card+n ∧ ordExp p (κ (f n)) = m+1 := by
    induction n with
    | zero => exact ⟨rfl,(full_at pts h2 hρ).mpr last⟩
    | succ n ih =>
      change (insert (prime n (f n)) (f n)).card = _ ∧ _
      rw [Finset.card_insert_of_notMem (hr n),ih.1]
      exact ⟨rfl,le_antisymm (ordExp_le_zmod (N := m+1) _)
        (((hloc n (f n)).trans ih.2).symm.le.trans (grow_singular pts h2 hρ (hr n)).1)⟩
  refine ⟨f,rfl,fun n => ⟨(hf n).1,(full_at pts h2 hρ).mp (hf n).2,prime n (f n),
    hprime n (f n),rfl,?_⟩⟩
  change ordExp p (locAtPow W p (m+1) (prime n (f n)).1 (κ (insert (prime n (f n)) (f n)))) = _
  rw [(edge_order pts h2 hρ (Finset.mem_insert_self _ _)).1,
    Finset.erase_insert (hr n),hloc,(hf n).2]

end TauTrack.Corners.InertTwists
