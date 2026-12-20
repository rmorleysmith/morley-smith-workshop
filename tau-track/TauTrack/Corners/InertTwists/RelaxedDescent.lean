/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.ResidualProbe

/-!
# Descent of classes with specified local exceptions

Adapt the restriction and corestriction argument in FixedSelmer, allowing
arbitrary finite places above a prescribed set to fail the Kummer test.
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

open private reflect_point zero_of_coprime from TauTrack.Corners.InertTwists.FixedSelmer

theorem reflect_away {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] [IsGalois k K] (hK : Module.finrank k K = 2)
    (σ : K →ₐ[k] SeparableClosure k) (W : WeierstrassCurve k) [W.IsElliptic]
    {m : ℕ} (hm : Odd m) {x : H1 (AbsoluteGaloisGroup k) (W.TorsionCoeff m)}
    {A : Set (HeightOneSpectrum (𝓞 k))} {C : Set (HeightOneSpectrum (𝓞 K))}
    (sub : ∀ w ∈ C, w.under (𝓞 k) ∈ A)
    (hx : IsSelmerAway (W⁄K) m C (W.torsionRes (sepEquiv k K σ).toAlgHom m x)) :
    IsSelmerAway W m A x := by
  unfold IsSelmerAway toPointH1 at hx ⊢
  rw [← W.pointRes_torsionCoeffIncl] at hx
  have hk : m • x = 0 := nsmul_H1_eq_zero (fun y : W.TorsionCoeff m =>
    AddSubgroup.torsionBy.nsmul y) x
  rintro (v|v) hv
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
    apply hx (Sum.inl w)
    rintro ⟨u,hu,e⟩
    exact hv ⟨u.under (𝓞 k),sub u hu,congrArg Sum.inl (by rw [Sum.inl.inj e,hw])⟩
  · apply zero_of_coprime (Nat.coprime_two_left.mpr hm) (two_nsmul_H1_eq_zero_completion v _)
    rw [← map_nsmul, ← map_nsmul, hk, map_zero, map_zero]


/-- Pass from any positive working depth to a nonzero residual
class, preserving the local conditions outside A. -/
theorem residual_of_relaxed {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {p n : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (hρ : RhoBarSurjective W p)
    {A : Set (HeightOneSpectrum (𝓞 ℚ))}
    {x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff (p^n))}
    (hx : IsSelmerAway W (p^n) A x) (ne : x ≠ 0) : RationalRelaxed W p A := by
  have kill := pow_nsmul_eq_zero_of_zmodModule (p := p) (N := n) x
  obtain ⟨d,ed⟩ := Nat.exists_eq_succ_of_ne_zero ((ordExp_eq_zero_iff kill).not.mpr ne)
  have le := ordExp_le_zmod (p := p) (N := n) x
  have hn : 1 ≤ n := by omega
  have nz := (pow_nsmul_eq_zero_iff_ordExp_le kill d).not.mpr (by omega)
  have hz : p^1 • (p^d • x) = 0 := by
    rw [← mul_smul,← pow_add,pow_nsmul_eq_zero_iff_ordExp_le kill]
    omega
  obtain ⟨y,ey⟩ := h1PowIncl_surj_of_pow_nsmul_eq_zero W hn
    (Nat.cast_ne_zero.mpr (pow_ne_zero 1 hp.out.ne_zero)).isUnit (no_rational_torsion W h2 hρ) hz
  have aux : ∃ a : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff (p^1)),
      a ≠ 0 ∧ IsSelmerAway W (p^1) A a := by
    refine ⟨y,fun e => nz (by rw [← ey,e,map_zero]),fun v hv => ?_⟩
    have h := hx v hv
    unfold toPointH1 at h ⊢
    rw [← toPointH1_h1PowIncl W hn y,ey,map_nsmul,map_nsmul,h,nsmul_zero]
  rw [pow_one] at aux
  exact aux

end TauTrack.Corners.InertTwists
