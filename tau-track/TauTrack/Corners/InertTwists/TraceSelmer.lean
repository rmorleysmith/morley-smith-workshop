/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NonzeroTower

/-!
# A single odd Selmer group captures the whole rational Sha

The normalized height is 4b². Every odd multiple of b² kills Sha, and
the odd Kummer quotient of the rational point group is zero. In particular
the matching test can be made at one level, with no assumed trace relation.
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

def fullOddSelmer (hc : Nat.card W.toAffine.Point = 2) {m : ℕ} (hm : Odd m)
    (_hf : Finite W.sha) (hd : Nat.card W.sha ∣ m) :
    W.selmerGroup (placeEmb (K := ℚ)) m ≃+ W.sha :=
  (oddSelmerEquiv hc hm).trans (AddEquiv.ofBijective (AddSubgroup.torsionBy W.sha m).subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x,AddSubgroup.torsionBy.nsmul_iff.mpr
      (addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_natCard x).trans hd))⟩,rfl⟩⟩)

structure TraceResult (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic] (A : ℤ) : Prop
    extends GrossCentral q W A where
  finite : Finite W.sha
  towers : ∀ X : ℕ, ∃ r > X, r.Prime ∧
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : IsTotallyComplex K) (hK : Module.finrank ℚ K = 2)
      (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3),
      NumberField.discr K = -(r : ℤ) ∧ ∃ D : ReadySource hK hd N q E W, D.Nonvanishing

theorem TraceResult.one_level (H : TraceResult N q E W A) :
    ∃ b : ℤ, Odd b ∧ TraceHeight N q E W (4 * (b : ℝ)^2) ∧
      Nat.card W.sha ∣ b.natAbs^2 ∧
      (∀ m : ℕ, Odd m → b.natAbs^2 ∣ m →
        Nonempty (W.selmerGroup (placeEmb (K := ℚ)) m ≃+ W.sha)) ∧
      (FormalConjectures.StrongBSD W.toAffine ↔ selmerSize W (b.natAbs^2) = predicted A) ∧
      ∀ d : SiegelMetaplecticBSDDatum W, d.MatchesTateBSD ↔
        selmerSize W (b.natAbs^2) = predicted A := by
  obtain ⟨_,_,_,K,_,_,_,_,hK,hd,_,D,hD⟩ := H.towers 0
  obtain ⟨b,ho,he,-,hb⟩ := hD.index
  have hn : Odd (b.natAbs^2) := by
    apply Odd.pow
    rw [Int.odd_iff] at ho
    rw [Nat.odd_iff]
    omega
  have hs : selmerSize W (b.natAbs^2) = Nat.card W.sha :=
    Nat.card_congr (fullOddSelmer H.points hn H.finite hb).toEquiv
  have hc : FormalConjectures.StrongBSD W.toAffine ↔ selmerSize W (b.natAbs^2) = predicted A := by
    rw [hs, H.strong_iff_card]
  exact ⟨b,ho,he ▸ TraceHeight.mk D hD.complete hD.unramified,hb,
    fun m hm hdv => ⟨fullOddSelmer H.points hm H.finite (hb.trans hdv)⟩,
    hc,fun d => (matches_iff_strong d).trans hc⟩

theorem CuspTest.result {V : WeierstrassCurve ℤ} [(V⁄ℚ).IsElliptic]
    {M : PrimeModel N V} (H : CuspTest M q)
    (h4 : q % 4 = 3) (h2 : N ≠ 2) (hi : ¬ IsSquare (N : ZMod q))
    {t n : ℤ} (ht : t^2 - 4*n = -(q : ℤ))
    [((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)).IsElliptic]
    (ha : GrossCentral q ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) A) :
    TraceResult N q (V⁄ℚ) ((V⁄ℚ).quadraticTwistOf (t : ℚ) (n : ℚ)) A := by
  have hs := H.towers h4 h2 hi ht ha.toLocalFamily
  refine ⟨ha,?_,?_⟩
  · obtain ⟨_,_,_,K,_,_,_,_,hK,hd,_,D,-,hD⟩ := hs 0
    exact hD.finite
  intro X
  obtain ⟨r,hr,hp,K,_,_,_,_,hK,hd,he,D,-,hD⟩ := hs X
  exact ⟨r,hr,hp,K,inferInstance,inferInstance,inferInstance,inferInstance,hK,hd,he,D,hD⟩

end TauTrack.Corners.InertTwists
