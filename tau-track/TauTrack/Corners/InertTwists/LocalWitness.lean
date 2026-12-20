/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceDetection

/-!
# Local tests for the missing trace inclusion

At each excess prime exactly one completion suffices, with freedom to
avoid a finite set. The auxiliary field is allowed to depend on the prime.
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

inductive LocalWitness (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (B : Set (HeightOneSpectrum (𝓞 ℚ))) : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (ℓ : KolyvaginPlacePow K W p n) (hℓ : ℓ.v ∉ B)
    (hdiv : ∀ Q, p^n • Q ≠ (W⁄K).toAffine.pointMap (ℓ.w.adicCompletion K) D.basePoint) :
    LocalWitness N q E W p n B

variable {B : Set (HeightOneSpectrum (𝓞 ℚ))}

theorem LocalFamily.local_iff (h : LocalFamily q W A) (h2 : p ≠ 2) (hn : 1 ≤ n) (hB : B.Finite) :
    LocalWitness N q E W p n B ↔ TraceWitness N q E W (p^n) := by
  constructor
  · rintro ⟨D,hc,hu,ℓ,-,hd⟩
    refine .mk D hc hu ?_
    intro Q he
    apply hd
    rw [← he, map_nsmul]
  rintro ⟨D,hc,hu,hd⟩
  obtain ⟨ℓ,hℓ,he,-⟩ := h.one_place (by assumption) IsSepClosed.lift h2 hn D.basePoint 0 hB
  exact .mk D hc hu ℓ hℓ (fun Q hQ => by
    obtain ⟨P,hP⟩ := (he n le_rfl).mpr ⟨Q,hQ⟩
    exact hd P hP)

theorem TraceResult.local_test (H : TraceResult N q E W A)
    {z : ℤ} (hz : z ∈ traceLattice N q E W) (hn : z ≠ 0) (hB : B.Finite) :
    2*(A/2) ∈ traceLattice N q E W ↔
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → testOrder (A/2).natAbs p ∣ z.natAbs →
        LocalWitness N q E W p ((A/2).natAbs.factorization p + 1) B := by
  rw [← H.two_suffices, H.finite_trace_test hz hn]
  constructor
  · intro hw p hp h2 hd
    exact (H.local_iff h2 (Nat.succ_pos _) hB).mpr (hw p hp.out h2 hd)
  intro hw p hp h2 hd
  let : Fact p.Prime := ⟨hp⟩
  exact (H.local_iff h2 (Nat.succ_pos _) hB).mp (hw p h2 hd)

end TauTrack.Corners.InertTwists
