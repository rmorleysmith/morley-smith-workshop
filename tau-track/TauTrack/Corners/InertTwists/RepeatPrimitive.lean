/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.RepeatJump

/-!
# Propagation of indivisibility at the level of points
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

include hρ in
/-- With exact bottom depth, a single primitive singleton gives primitive
points at both the new singleton and the doubleton, avoiding any finite list. -/
theorem repeat_primitive (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (ht : ∀ Q, p^(m+1) • Q ≠ Y) (hdv : ∃ Q, p^m • Q = Y) (hm : 0 < m)
    (ℓ : P) (hpnt : ∀ a, p • a ≠
      (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint {ℓ}) (avoid : Finset P) :
    ∃ r : P, r ∉ insert ℓ avoid ∧
      (∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint {r}) ∧
      (∀ a, p • a ≠ (deepHeegnerSystem hK hd h2 (Nat.succ_pos m) pts).derivativePoint {r,ℓ}) := by
  have hmax : MaxThrough (m := m) pts h2 hρ ∅ := by
    intro t h
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
  obtain ⟨r,hr,hrx,-,-,-,hrr⟩ := repeat_jump pts h2 hρ hB hv (by simp) hmax
    (bottom_order pts h2 hρ ht hdv) (Finset.notMem_empty ℓ) ((full_at pts h2 hρ).mpr hpnt)
    hm (fun i _ => ordExp_le_zmod (N := m+1) _) avoid
  have hle : ordExp p (locAtPow W p (m+1) r.1 (κ {r,ℓ})) ≤ ordExp p (κ {r,ℓ}) :=
    ordExp_map_le (locAtPow W p (m+1) r.1).toAddMonoidHom
      (pow_nsmul_eq_zero_of_zmodModule (p := p) (N := m+1) (κ {r,ℓ}))
  exact ⟨r,by simpa using hr,(full_at pts h2 hρ).mp hrx,
    (full_at pts h2 hρ).mp (le_antisymm (ordExp_le_zmod (N := m+1) _) (hrr.symm.le.trans hle))⟩

end TauTrack.Corners.InertTwists
