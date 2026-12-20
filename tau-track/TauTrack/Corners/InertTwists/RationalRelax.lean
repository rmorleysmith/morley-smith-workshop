/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.VisibleSupport

/-!
# Rational classes with finitely many local exceptions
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


attribute [local instance] strict_finite
local notation "M₀" => peak (m := m) pts h2 hρ
local notation "G₀" => strictGroup σ (∅ : Finset P) 1

open ValuativeRel
open scoped Pointwise
open private eq_zero_of_subsingleton_group from TauTrack.KolyvaginDeep.SelmerConjPow

omit [IsTotallyComplex K] [W.IsElliptic] in
/-- Each admissible rational prime has a single lift in the quadratic field. -/
theorem unique_lift (hK : Module.finrank ℚ K = 2) (i : P)
    {u : HeightOneSpectrum (𝓞 K)} (hu : u.under (𝓞 ℚ) = i.1.v) : u = i.1.w := by
  have : u.asIdeal.LiesOver i.1.v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp hu
  have h : MulAction.stabilizer (K ≃ₐ[ℚ] K) i.1.w.asIdeal = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion i.1.v i.1.w,
      IsGalois.card_aut_eq_finrank, hK, ← ramificationIndex_mul_inertiaDegree,
      i.1.isKolyvagin.ramificationIndex_eq, i.1.isKolyvagin.inertiaDegree_eq, one_mul]
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup i.1.v.asIdeal i.1.w.asIdeal
    u.asIdeal (K ≃ₐ[ℚ] K)
  have hg' : g ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) i.1.w.asIdeal := h.symm ▸ Subgroup.mem_top g
  exact HeightOneSpectrum.ext (hg.symm.trans (MulAction.mem_stabilizer_iff.mp hg'))

private theorem restrict_away {k K : Type} [Field k] [NumberField k]
    [Field K] [NumberField K] [Algebra k K] [IsTotallyComplex K]
    {W : WeierstrassCurve k} [W.IsElliptic] {n : ℕ} {ι : Type}
    (σ : K →ₐ[k] SeparableClosure k) (w : Finset ι)
    (a : ι → HeightOneSpectrum (𝓞 k)) (b : ι → HeightOneSpectrum (𝓞 K))
    (unique : ∀ i, ∀ {u : HeightOneSpectrum (𝓞 K)}, u.under (𝓞 k) = a i → u = b i)
    {x : H1 (AbsoluteGaloisGroup k) (W.TorsionCoeff n)}
    (hx : IsSelmerAway W n (w.image a : Finset _) x) :
    IsSelmerAway (W⁄K) n (w.image b : Finset _)
      (W.torsionRes (sepEquiv k K σ).toAlgHom n x) := by
  intro u hu
  unfold toPointH1
  rw [← W.pointRes_torsionCoeffIncl]
  rcases u with u | u
  · let v := u.under (𝓞 k)
    have : u.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.under_eq_iff_liesOver.mp rfl
    have zero := hx (Sum.inl v) (by
      rintro ⟨v',hv',e⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv'
      exact hu ⟨u, Finset.mem_image.mpr ⟨i,hi,(unique i (Sum.inl.inj e).symm).symm⟩, rfl⟩)
    unfold toPointH1 at zero
    let ρ : SeparableClosure (v.adicCompletion k) →ₐ[v.adicCompletion k]
        SeparableClosure (u.adicCompletion K) := IsSepClosed.lift
    let τ : SeparableClosure k →ₐ[k] SeparableClosure (u.adicCompletion K) := IsSepClosed.lift
    rw [W.pointRes_pointRes_eq_zero_iff (sepEquiv k K σ).toAlgHom (placeEmb (Sum.inl u)) τ,
      ← W.pointRes_pointRes_eq_zero_iff (placeEmb (Sum.inl v)) ρ τ, zero, map_zero]
  · have : Subsingleton (AbsoluteGaloisGroup u.Completion) :=
      subsingleton_absoluteGaloisGroup_of_isComplex u (IsTotallyComplex.isComplex u)
    exact eq_zero_of_subsingleton_group _

/-- A nonzero rational class is sufficient. We can omit *all* local
conditions on the proposed support, retaining the others. -/
theorem visible_of_rational {w : Finset P}
    {x : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff (p^(m+1)))}
    (ne : x ≠ 0)
    (hx : IsSelmerAway W (p^(m+1)) (w.image (fun i => i.1.v) : Finset _) x) :
    VisibleSupport pts h2 hρ w := by
  refine .inr (.inr ⟨W.torsionRes (sepEquiv ℚ K σ).toAlgHom (p^(m+1)) x,
    fun e => ne (torsionRes_sepEquiv_injective_pow hK σ W h2 (m+1)
      (e.trans (map_zero _).symm)), ?_, fun g _ =>
      galoisConj_torsionRes_sepEquiv σ W _ g x⟩)
  exact restrict_away σ w (fun i => i.1.v) (fun i => i.1.w) (unique_lift hK) hx

end TauTrack.Corners.InertTwists
