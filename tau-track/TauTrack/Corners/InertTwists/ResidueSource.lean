/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ResidueMiss

/-!
# Simultaneous finite witnesses and exact residual comparison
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

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 80000

/-- One rational site and one auxiliary source. The finite test is
on the doubled trace used by the ring class system. -/
inductive ResidueSource (N q : ℕ) [Fact N.Prime] [NeZero N] [Fact q.Prime]
    (E W : WeierstrassCurve ℚ) [E.IsElliptic] [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (m : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) : Prop where
  | mk {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {hK : Module.finrank ℚ K = 2} {hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3}
    (D : ReadySource hK hd N q E W) (hc : D.Complete) (hu : ¬ (q : ℤ) ∣ NumberField.discr K)
    (i : KolyvaginPlacePow K W p (m+1)) (hi : i.v ∉ D.excluded) (eq : i.v = v)
    (miss : ResidueMiss p (m+1) i.w ((2 : ℤ) • D.basePoint)) :
    ResidueSource N q E W p m v

variable {v : HeightOneSpectrum (𝓞 ℚ)}

theorem ResidueSource.trace (src : ResidueSource N q E W p m v) :
    TraceWitness N q E W (p^(m+1)) := by
  obtain ⟨D,hc,hu,i,hi,-,miss⟩ := src
  refine .mk D hc hu (fun Q hQ => ?_)
  apply (residue_miss_iff i (D.goodAt D.subset_excluded _ hi) _).mp miss
    ((W⁄_).toAffine.pointMap _ ((2 : ℤ) • Q))
  rw [← map_nsmul,smul_comm,hQ]

theorem ResidueSource.plane (src : ResidueSource N q E W p m v) : SitePlane W p v := by
  obtain ⟨D,_,_,i,hi,rfl,-⟩ := src
  exact rational_site_plane p i (D.goodAt D.subset_excluded _ hi)

/-- Changing the auxiliary field or the working depth is allowed. -/
theorem ResidueSource.residual (src : ResidueSource N q E W p m v)
    (h : LocalFamily q W A) (h2 : p ≠ 2) : RationalRelaxed W p {v} := by
  obtain @⟨K,_,_,_,_,hK,hd,D,hc,hu,i,hi,rfl,miss⟩ := src
  let T := D.doubled hc IsSepClosed.lift p (Set.Subset.refl _)
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  exact residual_of_bottom T h2 (h.image p h2)
    (fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w)
    ((detects_iff_residue T h2 (h.image p h2) ⟨i,hi⟩).mpr miss)

/-- The residual comparison can be imposed at the very prime testing
the trace, even after any finite exclusion list. -/
theorem TraceWitness.with_duality (hw : TraceWitness N q E W (p^(m+1)))
    (h : LocalFamily q W A) (h2 : p ≠ 2) {B : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB : B.Finite) :
    ∃ v ∉ B, ResidueSource N q E W p m v ∧ SiteDuality W p v := by
  obtain @⟨K,_,_,_,_,hK,hd,D,hc,hu,ht⟩ := hw
  let C := D.excluded ∪ B
  let T := D.doubled hc IsSepClosed.lift p (show D.excluded ⊆ C from Set.subset_union_left)
  have hρ := h.image p h2
  have hk : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun ha => h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp (by exact_mod_cast ha))
  have ho := Nat.coprime_two_left.mpr (hp.out.odd_of_ne_two h2)
  have non := bottom_ne (m := m) T h2 hρ (nsmul_pow_ne_zsmul_of_zmod_ne_zero hk ht)
  obtain ⟨i,eq,dual⟩ := exists_site_duality T h2 hρ (D.finite_excluded.union hB)
    (fun w => h.all_places hK hu _ (ho.pow_right (m+1)) w) non
  refine ⟨i.1.v,fun e => i.2 (.inr e),.mk D hc hu i.1 (fun e => i.2 (.inl e)) rfl
    ((detects_iff_residue T h2 hρ i).mp ?_),dual⟩
  rw [ne_eq,← ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
    (p := p) (N := m+1) _),eq,ordExp_eq_zero_iff (pow_nsmul_eq_zero_of_zmodModule
      (p := p) (N := m+1) _)]
  exact non

end TauTrack.Corners.InertTwists
