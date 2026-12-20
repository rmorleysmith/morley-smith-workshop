/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.FixedDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FixingSubgroup

/-!
# Odd Selmer descent over a quadratic field

At finite places use corestriction on point cohomology. At an infinite
place two already kills the obstruction. This reverses the restriction
in KolyvaginDeep/SelmerConjPow, including every local condition.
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

private theorem zero_of_coprime {G : Type*} [AddCommGroup G] {x : G} {d m : ℕ}
    (hc : d.Coprime m) (hd : d • x = 0) (hm : m • x = 0) : x = 0 := by
  have he := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hd)
    (addOrderOf_dvd_of_nsmul_eq_zero hm)
  rw [hc, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at he
  exact he

private theorem reflect_point {k K : Type*} [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [CharZero k] (E : WeierstrassCurve k)
    (τ : SeparableClosure k →ₐ[k] SeparableClosure K)
    (hd : Module.finrank k K ≤ 2) {m : ℕ} (hm : Odd m)
    {x : H1 (AbsoluteGaloisGroup k) E.PointCoeff} (hx : m • x = 0)
    (he : E.pointRes τ x = 0) : x = 0 := by
  let σ : K →ₐ[k] SeparableClosure k := IsSepClosed.lift
  let U := σ.fieldRange.fixingSubgroup
  have hu : U.index = Module.finrank k K := by
    rw [show U = σ.fieldRange.fixingSubgroup from rfl, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact (AlgEquiv.ofInjectiveField σ).symm.toLinearEquiv.finrank_eq
  have hp := Module.finrank_pos (R := k) (M := K)
  have : U.FiniteIndex := ⟨by omega⟩
  have hc : U.index.Coprime m := by
    rcases show U.index = 1 ∨ U.index = 2 by omega with hi | hi
    · simp [hi]
    rw [hi]
    exact Nat.coprime_two_left.mpr hm
  apply zero_of_coprime hc _ hx
  rw [← explicitCor1_comp_res1 _ _ U (isOpen_fixingSubgroup_fieldRange k K σ) x,
      (E.pointRes_eq_zero_iff τ σ).mp he, map_zero]

theorem reflect_selmer {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsGalois k K] (hK : Module.finrank k K = 2)
    (σ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
    {m : ℕ} (hm : Odd m) {x : H1 (AbsoluteGaloisGroup k) (W.TorsionCoeff m)}
    (hx : W.torsionRes (sepEquiv k K σ).toAlgHom m x ∈
      (W⁄K).selmerGroup (placeEmb (K := K)) m) :
    x ∈ W.selmerGroup (placeEmb (K := k)) m := by
  rw [mem_selmerGroup_iff, mem_shafarevichTateGroup_iff] at hx ⊢
  rw [← W.pointRes_torsionCoeffIncl] at hx
  have hk : m • x = 0 := nsmul_H1_eq_zero (fun y : W.TorsionCoeff m =>
    AddSubgroup.torsionBy.nsmul y) x
  rintro (v|v)
  · obtain ⟨w,hw⟩ := HeightOneSpectrum.under_surjective (𝓞 k) (𝓞 K) v
    have : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hw
    have hd : Module.finrank (v.adicCompletion k) (w.adicCompletion K) ≤ 2 := by
      rw [← HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w, ← hK,
        ← IsGalois.card_aut_eq_finrank]
      exact Subgroup.card_le_card_group _
    let ρ : SeparableClosure (v.adicCompletion k) →ₐ[v.adicCompletion k]
        SeparableClosure (w.adicCompletion K) := IsSepClosed.lift
    let ρ' : SeparableClosure k →ₐ[k] SeparableClosure (w.adicCompletion K) := IsSepClosed.lift
    apply reflect_point (W⁄(v.adicCompletion k)) ρ hd hm
    · rw [← map_nsmul, ← map_nsmul, hk, map_zero, map_zero]
    rw [W.pointRes_pointRes_eq_zero_iff (placeEmb (Sum.inl v)) ρ ρ',
      ← W.pointRes_pointRes_eq_zero_iff (sepEquiv k K σ).toAlgHom (placeEmb (Sum.inl w)) ρ']
    exact hx (Sum.inl w)
  · apply zero_of_coprime (Nat.coprime_two_left.mpr hm) (two_nsmul_H1_eq_zero_completion v _)
    rw [← map_nsmul, ← map_nsmul, hk, map_zero, map_zero]

theorem fixed_selmer_lift {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (hK : Module.finrank ℚ K = 2) (σ : K →ₐ[ℚ] SeparableClosure ℚ)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {m : ℕ} (hm : Odd m)
    {g : AbsoluteGaloisGroup ℚ} (hg : g ∉ σ.fieldRange.fixingSubgroup)
    (x : H1 (AbsoluteGaloisGroup K) ((W⁄K).TorsionCoeff m))
    (hs : x ∈ (W⁄K).selmerGroup (placeEmb (K := K)) m)
    (hx : galoisConj ℚ K σ W m g x = x) :
    ∃ y : W.selmerGroup (placeEmb (K := ℚ)) m,
      W.torsionRes (sepEquiv ℚ K σ).toAlgHom m y.1 = x := by
  obtain ⟨y,hy⟩ := fixed_torsion_lift hK σ W hm hg x hx
  exact ⟨⟨y,reflect_selmer hK σ W hm (hy.symm ▸ hs)⟩,hy⟩

end TauTrack.Corners.InertTwists
