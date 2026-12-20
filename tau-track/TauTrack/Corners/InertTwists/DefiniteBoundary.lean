/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteComparison

/-!
# An oriented generator of the singular quotient at the raising prime

Fix this generator independently of every class and derivative. The
boundary law is equality in the local quotient, with the same generator
at all four conductors. A Tate dual recovers the coefficient exactly.
-/

open WeierstrassCurve TauCeti NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open IsDedekindDomain TauTrack.LocalTamagawa TauCeti.ContCohomology ValuativeRel
open scoped NumberField Classical AdicCompletionExtension

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
local notation "G" => Global K E (p^1)
local notation "F" => ZMod (p^1)
local notation "H" => kummer K E (p^1)
local notation "I" => KolyvaginPlacePow K E p 1
local notation "L" => locAtPow E p 1
local notation "U" => unramifiedAtPow E p 1
local notation "B" => localPairingAtPow E p 1
local notation "T" => localConjAtPow E p 1
local notation "V" => LocalH1Pow E p 1

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4500

namespace Fixed

open private good_over_completion from TauTrack.Corners.InertTwists.TraceInertia
open IsLocalRing

variable {t : KolyvaginPlacePow K E p 1} {δ : ZMod (p^1)}

omit [IsGalois ℚ K] [E.IsElliptic] in
theorem unramified_kummer (good : HasGoodReductionAt E t.v) (v : V t) :
    v ∈ U t ↔ v ∈ siteKummer (E⁄K) (p^1) t.w := by
  have hv := HeightOneSpectrum.under_eq_iff_liesOver.mpr t.liesOver
  obtain ⟨hi,he⟩ := good_over_completion E t.w (by rw [hv]; exact good)
  let := t.w.finitePadicExtension
  let ℓ := Rat.HeightOneSpectrum.primesEquiv (t.w.under (𝓞 ℚ))
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.prop⟩
  have hc := charP_residueField (t.w.adicCompletion K) (ℓ : ℕ)
  have hres := (CharP.cast_eq_zero_iff 𝓀[t.w.adicCompletion K] (ℓ : ℕ) (p^1)).not.mpr
    (by rw [pow_one]; exact t.isKolyvagin.not_dvd)
  rw [unramifiedAtPow,mem_unramified,siteKummer,
    WeierstrassCurve.ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology _ _ hres]

structure Frame (t : I) (δ : F) where
  good : HasGoodReductionAt E t.v
  basis : V t
  eigen : T t basis = δ • basis
  nonzero : (U t).mkQ basis ≠ 0

namespace Frame

variable (e : Frame t δ)

/-- The first reciprocity law in the actual singular quotient. -/
def Reads (c : G) (z : ZMod p) : Prop :=
  (U t).mkQ (L t c) = z.val • (U t).mkQ e.basis

omit [E.IsElliptic] in
theorem zero_iff (c : G) : e.Reads c 0 ↔ c ∈ H (Sum.inl t.w) := by
  rw [Reads,ZMod.val_zero,zero_smul,← good_iff t e.good]
  exact Submodule.Quotient.mk_eq_zero _

omit [E.IsElliptic] in
theorem congruent {c : G} {z : ZMod p} (h : e.Reads c z) :
    L t c - z.val • e.basis ∈ U t := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change (U t).mkQ _ = 0
  rw [map_sub,map_nsmul,sub_eq_zero]
  exact h

theorem dual_exists (h2 : p ≠ 2) :
    ∃ u ∈ U t, B t u e.basis = 1 := by
  let : Fact (p^1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  have hn : ¬ ∀ u ∈ U t, B t u e.basis = 0 := by
    intro h
    have m := (lagrangianInvolutionDeep_at_kolyvaginPlacePow h2 le_rfl le_rfl t).orth_le _ h
    exact e.nonzero ((Submodule.Quotient.mk_eq_zero _).mpr m)
  push Not at hn
  obtain ⟨u,hu,ne⟩ := hn
  refine ⟨(B t u e.basis)⁻¹ • u,(U t).smul_mem _ hu,?_⟩
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ ne]

def dual (h2 : p ≠ 2) := (e.dual_exists h2).choose

/-- Extension of the coordinate on the prescribed line via a normalized
Tate dual. Only values on that line enter the argument. -/
def boundary (h2 : p ≠ 2) : G →+ ZMod p :=
  (ZMod.castHom (show p ∣ p^1 by simp) (ZMod p)).toAddMonoidHom.comp
    (((B t) (e.dual h2)).toAddMonoidHom.comp (L t).toAddMonoidHom)

theorem read_eq (h2 : p ≠ 2) {c : G} {z : ZMod p} (h : e.Reads c z) :
    e.boundary h2 c = z := by
  let : Fact (p^1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  have du : e.dual h2 ∈ U t ∧ B t (e.dual h2) e.basis = 1 := (e.dual_exists h2).choose_spec
  have eq : B t (e.dual h2) (L t c - z.val • e.basis) = 0 :=
    kummer_isotropic (E⁄K) (p^1) t.w _ ((unramified_kummer e.good _).mp (e.congruent h))
      _ ((unramified_kummer e.good _).mp du.1)
  rw [map_sub,map_nsmul,du.2,nsmul_one,sub_eq_zero] at eq
  change ZMod.castHom (show p ∣ p^1 by simp) (ZMod p) (B t (e.dual h2) (L t c)) = _
  rw [eq,map_natCast,ZMod.natCast_zmod_val]

theorem unique (h2 : p ≠ 2) {c : G} {z w : ZMod p} (hz : e.Reads c z) (hw : e.Reads c w) :
    z = w := (e.read_eq h2 hz).symm.trans (e.read_eq h2 hw)

end Frame
end Fixed
end TauTrack.Corners.InertTwists.Definite
