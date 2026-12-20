/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DefiniteSignedLower

/-!
# Fixed finite and singular local maps

At a depth-one Kolyvagin place the local group acts trivially on the
coefficients. Evaluate a cocycle on the whole inertia group and on
Frobenius. The singular map thereby factors through the actual quotient
by unramified classes, with no choice of projection from global classes.
Compare Sweeting (94-page version), Proposition 5.3.3(3).
-/

open WeierstrassCurve TauCeti NumberField TauTrack.Kolyvagin TauTrack.KolyvaginDeep
open IsDedekindDomain TauTrack.LocalTamagawa TauCeti.ContCohomology ValuativeRel
open scoped NumberField Classical AdicCompletionExtension

noncomputable section
namespace TauTrack.Corners.InertTwists.Definite

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : ℕ} [hp : Fact p.Prime]
local notation "G" => Global K E (p^1)
local notation "Res" => ZMod (p^1)
local notation "H" => kummer K E (p^1)
local notation "I" => KolyvaginPlacePow K E p 1
local notation "L" => locAtPow E p 1
local notation "U" => unramifiedAtPow E p 1
local notation "B" => localPairingAtPow E p 1
local notation "V" => LocalH1Pow E p 1

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4500


namespace Fixed

abbrev Inert (t : I) := separableClosureInertiaSubgroup (t.w.adicCompletion K)
abbrev Coeff (t : I) := ((E⁄K)⁄(t.w.adicCompletion K)).TorsionCoeff (p^1)

/-- Restrict to the entire inertia group. -/
def restrict (t : I) : V t →+ (Inert t → Coeff t) :=
  AddMonoidHom.pi fun i => evalH1 i.val (fun a => t.smul_torsionCoeff_base_eq_self a _)

omit [IsGalois ℚ K] [E.IsElliptic] in
theorem restrict_zero (t : I) (u : V t) : restrict t u = 0 ↔ u ∈ U t := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [unramifiedAtPow,mem_unramified,mem_unramifiedTorsionCohomology_iff]
  constructor
  · intro h
    exact explicitRes1_eq_zero_of_apply_eq_zero _ _ fun i hi => congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact apply_eq_zero_of_explicitRes1_eq_zero _ t.isKolyvagin.inertia z h i.property

def singular (t : I) : (V t ⧸ U t) →ₗ[Res] (Inert t → Coeff t) :=
  (U t).liftQ ((restrict t).toZModLinearMap (p^1))
    (fun u hu => (restrict_zero t u).mpr hu)

omit [IsGalois ℚ K] [E.IsElliptic] in
theorem singular_injective (t : I) : Function.Injective (singular t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u
  induction u using Submodule.Quotient.induction_on with
  | _ v =>
    intro h
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((restrict_zero t v).mp h)

omit [IsGalois ℚ K] [E.IsElliptic] in
theorem good_iff (t : I) (good : HasGoodReductionAt E t.v) (c : G) :
    L t c ∈ U t ↔ c ∈ H (Sum.inl t.w) := by
  let : Fact (p^1).Prime := ⟨by rw [pow_one]; exact hp.out⟩
  have hv := HeightOneSpectrum.under_eq_iff_liesOver.mpr t.liesOver
  have away : t.w.under (𝓞 ℚ) ≠ rayAt (p^1) := by
    have hq : rayAt (p^1) = rayAt p := congrArg Rat.HeightOneSpectrum.primesEquiv.symm
      (Subtype.ext (pow_one p))
    rw [hv,hq]
    exact place_ne_rayAt t
  rw [unramifiedAtPow,mem_unramified,unramifiedTorsionCohomology_eq_unramifiedH1]
  exact (ray_good_iff t.w (by rw [hv]; exact good) away c).symm.trans
    (mem_siteKummer_iff _ _ _ _)

/-- Arithmetic Frobenius over the quadratic completion. -/
def readFrob (t : I) : V t →+ Coeff t :=
  evalH1 (frobLift (t.w.adicCompletion K)) (fun a => t.smul_torsionCoeff_base_eq_self a _)

/-- Transport inverse *rational* Frobenius to the same local torsion group. -/
def inversePhi (t : I) : Coeff t ≃+ Coeff t :=
  let k := t.v.adicCompletion ℚ
  let e := torsionEquivOf k (t.w.adicCompletion K) (localEmb t.v t.w)
    (E⁄k) (p^1) (baseChange_square (k := k) (F₀ := K) (F := t.w.adicCompletion K) E)
  e.symm.trans ((DistribMulAction.toAddEquiv _ (frobLift k)⁻¹).trans e)

omit [IsGalois ℚ K] [E.IsElliptic] in
theorem finite_injective (t : I) (u : V t) (hu : u ∈ U t) (h : readFrob t u = 0) : u = 0 :=
  eq_zero_of_mem_unramified_of_evalH1_eq_zero _ _ (mk_frobLift _)
    (fun a => t.smul_torsionCoeff_base_eq_self a _) t.isKolyvagin.inertia hu h

/-- Fix the normalized tame character before taking any derivatives.
Its orientation must match the generator used on this axis. -/
structure Axis (t : I) where
  good : HasGoodReductionAt E t.v
  tame : Inert t →* Multiplicative Res
  continuous : Continuous tame
  generator : Inert t
  normalized : (tame generator).toAdd = 1

variable {t : KolyvaginPlacePow K E p 1}

def Axis.finite (a : Axis t) : V t →+ (Inert t → Coeff t) where
  toFun u i := (a.tame i).toAdd • inversePhi t (readFrob t u)
  map_zero' := by funext i; simp
  map_add' := by intro x y; funext i; simp [smul_add]

/-- The before localization is finite. The singular quotient of the
after localization is specified uniquely by this equation. -/
def Axis.Edge (a : Axis t) (b c : G) : Prop :=
  L t b ∈ U t ∧ singular t ((U t).mkQ (L t c)) = a.finite (L t b)

omit [IsGalois ℚ K] [E.IsElliptic] in
theorem Axis.closed_iff (a : Axis t) {b c : G} (h : a.Edge b c) :
    c ∈ H (Sum.inl t.w) ↔ L t b = 0 := by
  rw [← good_iff t a.good,← restrict_zero]
  have e : restrict t (L t c) = a.finite (L t b) := h.2
  rw [e]
  constructor
  · intro z
    have eq : (a.tame a.generator).toAdd • inversePhi t (readFrob t (L t b)) = 0 :=
      congrFun z a.generator
    rw [a.normalized,one_smul] at eq
    exact finite_injective t _ h.1 ((inversePhi t).injective (eq.trans (map_zero _).symm))
  · intro z
    rw [z,map_zero]

def Axis.comparison (a : Axis t) {b c : G} (h : a.Edge b c) : Comparison (Sum.inl t.w) b c where
  T := Inert t → Coeff t
  singular := (restrict t).comp (L t).toAddMonoidHom
  finite := a.finite.comp (L t).toAddMonoidHom
  kernel := by
    ext d
    exact (restrict_zero t (L t d)).trans (good_iff t a.good d)
  relation := h.2

end Fixed
end TauTrack.Corners.InertTwists.Definite
