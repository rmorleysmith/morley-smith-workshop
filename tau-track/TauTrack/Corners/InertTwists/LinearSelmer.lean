/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TraceExponent

/-!
# A linear level for the full odd Selmer comparison

The exponent bound replaces b² by |b|. Under the trace relation one
can use the absolute half-amplitude itself and ask only for a lower bound.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open TauTrack.BSDBridge TauTrack.GrossZagier.SiegelMetaplecticBSD

variable {N q : ℕ} [Fact N.Prime] [NeZero N] [Fact q.Prime]
  {E W : WeierstrassCurve ℚ} [E.IsElliptic] [W.IsElliptic] {A : ℤ}

def selmerOfExponent (hc : Nat.card W.toAffine.Point = 2) {m : ℕ} (hm : Odd m)
    (hd : AddMonoid.exponent W.sha ∣ m) :
    W.selmerGroup (placeEmb (K := ℚ)) m ≃+ W.sha :=
  (oddSelmerEquiv hc hm).trans (AddEquiv.ofBijective (AddSubgroup.torsionBy W.sha m).subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x,AddSubgroup.torsionBy.nsmul_iff.mpr
      (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp hd x)⟩,rfl⟩⟩)

theorem TraceResult.linear_level (H : TraceResult N q E W A) :
    ∃ b : ℤ, Odd b ∧ TraceHeight N q E W (4 * (b : ℝ)^2) ∧
      Nat.card W.sha ∣ b.natAbs^2 ∧ AddMonoid.exponent W.sha ∣ b.natAbs ∧
      (∀ m : ℕ, Odd m → b.natAbs ∣ m →
        Nonempty (W.selmerGroup (placeEmb (K := ℚ)) m ≃+ W.sha)) ∧
      (FormalConjectures.StrongBSD W.toAffine ↔ selmerSize W (b.natAbs) = predicted A) ∧
      ∀ d : SiegelMetaplecticBSDDatum W, d.MatchesTateBSD ↔
        selmerSize W (b.natAbs) = predicted A := by
  obtain ⟨_,_,_,K,_,_,_,_,hK,hd,_,D,hD⟩ := H.towers 0
  obtain ⟨b,ho,he,⟨φ,hφ⟩,hb⟩ := hD.index
  have hc : 2*b ∈ traceLattice N q E W :=
    hφ ▸ AddSubgroup.subset_closure (TraceCoordinate.mk D hD.complete hD.unramified φ)
  have hx := H.exponent_dvd_half hc
  have hn : Odd (b.natAbs) := by
    rw [Int.odd_iff] at ho
    rw [Nat.odd_iff]
    omega
  have hs : selmerSize W (b.natAbs) = Nat.card W.sha :=
    Nat.card_congr (selmerOfExponent H.points hn hx).toEquiv
  have hc : FormalConjectures.StrongBSD W.toAffine ↔ selmerSize W (b.natAbs) = predicted A := by
    rw [hs, H.strong_iff_card]
  exact ⟨b,ho,he ▸ TraceHeight.mk D hD.complete hD.unramified,hb,hx,
    fun m hm hdv => ⟨selmerOfExponent H.points hm (hx.trans hdv)⟩,
    hc,fun d => (matches_iff_strong d).trans hc⟩

theorem TraceResult.gross_level (H : TraceResult N q E W A)
    (hr : 2*(A/2) ∈ traceLattice N q E W) :
    Nonempty (W.selmerGroup (placeEmb (K := ℚ)) (A/2).natAbs ≃+ W.sha) ∧
    selmerSize W (A/2).natAbs ∣ predicted A ∧
    (FormalConjectures.StrongBSD W.toAffine ↔ predicted A ∣ selmerSize W (A/2).natAbs) := by
  have ho : Odd (A/2).natAbs := by rw [Nat.odd_iff]; have := H.mod_four; omega
  let e := selmerOfExponent H.points ho (H.exponent_dvd_half hr)
  have hs : selmerSize W (A/2).natAbs = Nat.card W.sha := Nat.card_congr e.toEquiv
  have hd := (H.sha_dvd_coordinate hr (by have := H.mod_four; omega)).2
  rw [Int.natAbs_mul, mul_pow, show (2 : ℤ).natAbs = 2 from rfl] at hd
  have hu : Nat.card W.sha ∣ predicted A :=
    ((Nat.coprime_two_right.mpr (H.odd_of_finite H.finite)).pow_right 2).dvd_of_dvd_mul_left hd
  rw [hs, H.strong_iff_card]
  exact ⟨⟨e⟩,hu,fun he => he.symm.dvd, Nat.dvd_antisymm hu⟩

end TauTrack.Corners.InertTwists
