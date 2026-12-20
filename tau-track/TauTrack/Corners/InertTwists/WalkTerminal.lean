/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.WalkCount
public import TauTrack.Corners.InertTwists.SingletonCriterion

/-!
# Rational Selmer size without assuming a primitive derivative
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
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 80000

local notation "L" => locAtPow W p (m+1)


include hK in
theorem strict_empty_size (σ : K →ₐ[ℚ] SeparableClosure ℚ) (W : WeierstrassCurve ℚ)
    [W.IsElliptic] (h2 : p ≠ 2) (B : Set (HeightOneSpectrum (𝓞 ℚ))) (m : ℕ) :
    selmerSize W (p^(m+1)) = Nat.card (strictGroup σ (∅ : Finset (KolyvaginPlacePowAway K W p (m+1) B)) 1) := by
  let f := W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^(m+1))
  let res : W.selmerGroup (placeEmb (K := ℚ)) (p^(m+1)) →
      strictGroup σ (∅ : Finset (KolyvaginPlacePowAway K W p (m+1) B)) 1 := fun s =>
    ⟨f s.val,torsionRes_sepEquiv_mem_selmerGroup_pow σ W _ s.2,
      fun g _ => by rw [one_zsmul]; exact galoisConj_torsionRes_sepEquiv σ W _ g s.val,
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  have hi : Function.Injective res := fun _ _ h => Subtype.ext
    (torsionRes_sepEquiv_injective_pow hK σ W h2 (m+1) (congrArg Subtype.val h))
  have hs : Function.Surjective res := by
    intro x
    obtain ⟨g,-,hg,-,-⟩ := exists_complexConj_pow_of_isTotallyComplex σ W p h2 (m+1)
    obtain ⟨s,he⟩ := fixed_selmer_lift hK σ W (hp.out.odd_of_ne_two h2).pow hg _
      x.property.1 (by rw [x.property.2.1 g hg,one_zsmul])
    exact ⟨s,Subtype.ext he⟩
  exact Nat.card_congr (Equiv.ofBijective res ⟨hi,hs⟩)

/-- A walk is needed only through m pairs. A flat step already
exhausts the fixed group. With no flat step the modulus is reached. -/
theorem walk_terminal (hB : B.Finite)
    (hv : ∀ w : HeightOneSpectrum (𝓞 K), DescentClassesVanishAt W (p^(m+1)) w)
    (he : ordExp p (κ ∅) = 1)
    (f : ℕ → Finset P)
    (walk : ∀ n < m, Even (f n).card ∧ MaxThrough pts h2 hρ (f n) ∧
      0 < ordExp p (κ (f n)) ∧ MaxPair pts h2 hρ (f n) (f (n+1))) (start : f 0 = ∅) :
    (∀ x, StrictAt σ (f m) 1 x → x = 0) ∧
      selmerSize W (p^(m+1)) = p^(2*(ordExp p (κ (f m)) - 1)) := by
  obtain ⟨-,count,alt⟩ := walk_count pts h2 hρ hB hv f walk m le_rfl
  rw [start,he] at alt count
  have hz : ∀ x, StrictAt σ (f m) 1 x → x = 0 := by
    rcases alt with ge | hz
    · have full : ordExp p (κ (f m)) = m+1 :=
        le_antisymm (ordExp_le_zmod (N := m+1) _) (by omega)
      have ms : MaxThrough pts h2 hρ (f m) :=
        fun _ _ => (ordExp_le_zmod (N := m+1) _).trans full.ge
      have even : Even (f m).card := by
        cases m with
        | zero => simp [start]
        | succ n =>
          obtain ⟨ev,-,-,i,r,⟨hi,-⟩,hr,ht,-⟩ := walk n (Nat.lt_succ_self n)
          rw [ht]
          exact next_even ev hi hr
      have kill := (strict_gain pts h2 hρ hB hv (δ := -1) (.inl ⟨even,rfl⟩) full ms ∅ 0).mpr
        (fun _ _ => ordExp_le_zmod (N := m+1) _)
      simpa only [pow_zero,one_smul,neg_neg] using kill
    exact hz
  have ht : Nat.card (strictGroup σ (f m) 1) = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun x y => Subtype.ext ((hz _ x.property).trans (hz _ y.property).symm)⟩,⟨0⟩⟩
  rw [ht,mul_one] at count
  exact ⟨hz,(strict_empty_size (hK := hK) σ W h2 B m).trans count⟩

end TauTrack.Corners.InertTwists
