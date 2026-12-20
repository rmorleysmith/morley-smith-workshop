/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormalizeTrace

/-!
# A mod-p test on the Gross-normalized points

Use a depth-one Kolyvagin place even if the prime occurs with high
multiplicity in the half-amplitude. The final equivalence tests the
joint assertion of strong BSD and the trace inclusion.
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

inductive PrimitivePlace (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    (A : ℤ) (p : ℕ) [Fact p.Prime] (B : Set (HeightOneSpectrum (𝓞 ℚ))) : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (P : (W⁄K).toAffine.Point) (hP : (A/2) • P = D.basePoint)
    (ℓ : KolyvaginPlacePow K W p 1) (hℓ : ℓ.v ∉ B)
    (hdiv : ∀ Q, p • Q ≠ (W⁄K).toAffine.pointMap (ℓ.w.adicCompletion K) P) :
    PrimitivePlace N q E W A p B

variable {B : Set (HeightOneSpectrum (𝓞 ℚ))}

theorem LocalFamily.primitive_iff (h : LocalFamily q W A)
    (hl : predicted A ∣ selmerSize W (A/2).natAbs) (h2 : p ≠ 2) (hB : B.Finite) :
    PrimitivePlace N q E W A p B ↔ TraceWitness N q E W (testOrder (A/2).natAbs p) := by
  constructor
  · rintro ⟨D,hc,hu,P,hP,ℓ,-,hd⟩
    refine .mk D hc hu ?_
    intro Q he
    rw [← hP] at he
    obtain ⟨R,hR⟩ := (h.normalize_division (by assumption) h2 P).mp ⟨Q,he⟩
    apply hd
    rw [← hR, map_nsmul]
  rintro ⟨D,hc,hu,hd⟩
  obtain ⟨P,hP⟩ := D.division_of_lower h hc hu hl
  obtain ⟨ℓ,hℓ,he,-⟩ := h.one_place (by assumption) IsSepClosed.lift h2 (le_refl 1) P 0 hB
  have he1 := he 1 le_rfl
  rw [pow_one] at he1
  refine .mk D hc hu P hP ℓ hℓ ?_
  intro Q hQ
  obtain ⟨R,hR⟩ := (h.normalize_division (by assumption) h2 P).mpr (he1.mpr ⟨Q,hQ⟩)
  exact hd R (hR.trans hP)

open TauTrack.BSDBridge

theorem TraceResult.primitive_test (H : TraceResult N q E W A)
    {z : ℤ} (hz : z ∈ traceLattice N q E W) (hn : z ≠ 0) (hB : B.Finite) :
    (2*(A/2) ∈ traceLattice N q E W ∧ FormalConjectures.StrongBSD W.toAffine) ↔
      predicted A ∣ selmerSize W (A/2).natAbs ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → testOrder (A/2).natAbs p ∣ z.natAbs →
        PrimitivePlace N q E W A p B := by
  constructor
  · rintro ⟨hr,hs⟩
    have hl := (H.gross_level hr).2.2.mp hs
    refine ⟨hl, ?_⟩
    intro p hp h2 _
    exact (H.primitive_iff hl h2 hB).mpr (H.gross_witness hr h2)
  rintro ⟨hl,hw⟩
  have hr : 2*(A/2) ∈ traceLattice N q E W := by
    apply (H.local_test hz hn hB).mpr
    intro p hp h2 hd
    exact (H.local_iff h2 (Nat.succ_pos _) hB).mpr ((H.primitive_iff hl h2 hB).mp (hw p h2 hd))
  exact ⟨hr,(H.gross_level hr).2.2.mpr hl⟩

end TauTrack.Corners.InertTwists
