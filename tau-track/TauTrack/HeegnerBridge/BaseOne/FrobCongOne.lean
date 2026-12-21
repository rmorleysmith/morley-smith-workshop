/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.BaseOne.HeckeOrbitOne
public import TauTrack.HeegnerBridge.Congruence.FrobCong
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import all TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import all TauCeti.Analysis.Complex.UpperHalfPlane.Triangle
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.Geometry.Symplectic.AlmostComplex
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
import all TauCeti.Topology.PathComponent
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.HeegnerBridge.BaseOne.HeckeOrbitOne
import all TauTrack.HeegnerBridge.Bridge
import all TauTrack.HeegnerBridge.CMValues
import all TauTrack.HeegnerBridge.Congruence.AwayInt
import all TauTrack.HeegnerBridge.Congruence.HeckeKronecker
import all TauTrack.HeegnerBridge.Heegner
import all TauTrack.HeegnerBridge.Points
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.Kolyvagin.KolyvaginPrime
import all TauTrack.Kolyvagin.KolyvaginSystem
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RingClassDihedral
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import all TauTrack.Szpiro.ShaThree11
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.Analysis.Normed.Unbundled.RootBound
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.RingTheory.AdjoinRoot.Idempotent
import TauCeti.RingTheory.Polynomial.FactorDegrees
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.RootEnumeration
import TauCeti.RingTheory.PowerSeries.GaussNorm
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.BSDLadder.Level11BSDConsolidation

/-!
# Level-free Frobenius congruence (S3) for class-number-one base data

This module proves the Eichler–Shimura Frobenius congruence `(S3)` for ANY `B : ModularBridge N W`
at ANY prime level `N` and ANY `base : HeegnerBaseOne B F K hK`, with NO `hnd1` assumption:

* **Nonempty erase (`(s.erase q).Nonempty`)**: both `s` and `s.erase q` are nonempty, hence both
  conductors are non-degenerate (`cls_ne_cls'_of_nonempty`). `heegnerValue_frob_cong_of_hnd` and
  `frob_cong_nonempty_of_away` wrap `Congruence.kronecker_global_rel_one` directly using `hnd`
  instead of `hnd1`.
* **Singleton (`s = {q}`, i.e. `s.erase q = ∅`, `f = 1`, `f_s = ℓ`)**: at conductor `1`, the
  Vandermonde discriminant `D(j(τ₁))` vanishes when `h(K) = 1`, so `kroneckerQuot ℓ G k (τ₁)`
  cannot be evaluated via `heegnerValue`. Instead:
  1. `exists_primitiveRep_isHeegnerPoint_one_base` lifts `base.τ₁` via `A ∈ primitiveReps ℓ` to a
     Heegner point `τ' = A • base.τ₁` of the trivial class `1 ∈ Pic(O_ℓ)` (which IS non-degenerate).
  2. Each `kroneckerQuot ℓ G k (base.τ₁)` (and `G (base.τ₁) = base.ιK x₀`) is a root of a monic
     polynomial over `(AwayInt M)[j(base.τ₁)]` (`HeckeKronecker.exists_monic_poly_j_eval_eq_zero`),
     where `j(base.τ₁) = ψ (jRCF 1 1)` (`j_tau1_eq_jPic_one`).
  3. Since `SeparableClosure K` is separably (= algebraically in char 0) closed, we lift each
     `kroneckerQuot ℓ G k (base.τ₁)` to `g_sep k ∈ SeparableClosure K` satisfying the same monic
     equation over `(AwayInt M)[jRCF 1 1]`, pull the complex Kronecker identity back along
     injective `ψ`, lift `γ : AbelianGal K K[ℓ]` to `γ̃ : AbsoluteGaloisGroup K`, and map into
     `Ω := AlgebraicClosure Kw` equipped with `algebraicExtensionValuativeRel`.
  4. In `Ω`, `valuation Ω (M : Ω) = 1` and `valuation Ω (loc (γ̃ j₁)) ≤ 1` force
     `valuation Ω (loc (γ̃ (g_sep k))) ≤ 1` and `valuation Kw (algebraMap K Kw x₀) ≤ 1` via the
     ultrametric triangle inequality.
  5. Since `valuation Ω (ℓ : Ω) < 1`, the Kronecker product `Δ ∈ F_loc` satisfies
     `valuation Ω (F_loc.val Δ) < 1`, hence `valuation F_loc Δ < 1` by `ValuativeExtension`,
     giving `(F̄₁ - F̄₀ ^ ℓ) * (F̄₁ ^ ℓ - F̄₀) = 0` in `𝓀[F_loc]`.
  6. Combining with `F̄₁ ^ (ℓ ^ 2) = F̄₁` (from `LocalReduction.ringClassToLocal_residue_pow_sq_of_pow_mul_int`
     and `HeckeKronecker.exists_pow_mul_isIntegral_int_heegnerValue` at the non-degenerate
     conductor `ℓ`) yields `F̄₁ = F̄₀ ^ ℓ`, discharging `frob_cong_singleton_of_away` via
     `LocalReduction.ringClassRedAt_eq_ringClassFrobRedAt_of_coords`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField IsDedekindDomain
open IsLocalRing ValuativeRel WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence
open scoped MatrixGroups Manifold NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.HeegnerBridge.BaseOne

/-! ## Algebraic-root lifting in `SeparableClosure` and valuation helpers -/

section Helpers

/-- In characteristic zero, every complex root of a nonzero polynomial over a separably closed
field `L` (mapped along `ψ : L →+* ℂ`) lifts to a root in `L`. -/
private theorem exists_preimage_root_of_ne_zero {L : Type*} [Field L] [CharZero L]
    [IsSepClosed L] (ψ : L →+* ℂ) :
    ∀ (n : ℕ) (Q : L[X]), Q.natDegree ≤ n → Q ≠ 0 → ∀ {z : ℂ}, (Q.map ψ).eval z = 0 →
      ∃ a : L, ψ a = z ∧ Q.eval a = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Q hdeg hQ0 z hz
    by_cases hu : IsUnit Q
    · exfalso
      obtain ⟨c, hc_unit, hc⟩ := Polynomial.isUnit_iff.mp hu
      have hc0 : c ≠ 0 := hc_unit.ne_zero
      rw [← hc, Polynomial.map_C, Polynomial.eval_C] at hz
      exact (map_ne_zero_iff ψ ψ.injective).mpr hc0 hz
    · obtain ⟨R, hR, S, hRS⟩ := WfDvdMonoid.exists_irreducible_factor hu hQ0
      have hR0 : R ≠ 0 := hR.ne_zero
      have hS0 : S ≠ 0 := fun h0 ↦ hQ0 (by rw [hRS, h0, mul_zero])
      rw [hRS, Polynomial.map_mul, Polynomial.eval_mul] at hz
      rcases mul_eq_zero.mp hz with hRz | hSz
      · have hsep : R.Separable := hR.separable
        have hsplits : R.Splits := by
          have h : (R.map (RingHom.id L)).Splits := IsSepClosed.splits_codomain R hsep
          rwa [Polynomial.map_id] at h
        have hprod : R = Polynomial.C R.leadingCoeff *
            (R.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
          hsplits.eq_prod_roots
        have hmap_prod : R.map ψ = Polynomial.C (ψ R.leadingCoeff) *
            (R.roots.map fun a ↦ Polynomial.X - Polynomial.C (ψ a)).prod := by
          conv_lhs => rw [hprod]
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
          congr 1
          exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ ↦ by
            simp [Function.comp_apply])
        rw [hmap_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.map_map] at hRz
        have hlc : ψ R.leadingCoeff ≠ 0 :=
          (map_ne_zero_iff ψ ψ.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr hR0)
        have hprod0 := (mul_eq_zero.mp hRz).resolve_left hlc
        obtain ⟨a, ha_mem, ha_ev⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
        simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero] at ha_ev
        have hRa : R.eval a = 0 := (Polynomial.mem_roots hR0).mp ha_mem
        exact ⟨a, ha_ev.symm, by rw [hRS, Polynomial.eval_mul, hRa, zero_mul]⟩
      · have hR_pos : 0 < R.natDegree := by
          by_contra h0
          push Not at h0
          have hdeg0 : R.natDegree = 0 := Nat.eq_zero_of_le_zero h0
          have hRC : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          have hc0 : R.coeff 0 ≠ 0 := fun h ↦ hR0 (by rw [hRC, h, map_zero])
          exact hR.not_isUnit (hRC ▸ Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
        have hS_lt : S.natDegree < n := by
          have hmul_deg : Q.natDegree = R.natDegree + S.natDegree := by
            rw [hRS, Polynomial.natDegree_mul hR0 hS0]
          omega
        obtain ⟨a, haψ, hSa⟩ := ih S.natDegree hS_lt S le_rfl hS0 hSz
        exact ⟨a, haψ, by rw [hRS, Polynomial.eval_mul, hSa, mul_zero]⟩

private theorem valuation_algebraMap_le_one_iff {A B : Type*} [Field A] [ValuativeRel A]
    [Field B] [ValuativeRel B] [Algebra A B] [ValuativeExtension A B] (x : A) :
    valuation B (algebraMap A B x) ≤ 1 ↔ valuation A x ≤ 1 := by
  rw [← (valuation A).map_one, ← (valuation A).vle_iff_le,
    ← (valuation B).map_one, ← map_one (algebraMap A B), ← (valuation B).vle_iff_le]
  exact ValuativeExtension.vle_iff_vle (A := A) (B := B)

private theorem valuation_algebraMap_lt_one_iff {A B : Type*} [Field A] [ValuativeRel A]
    [Field B] [ValuativeRel B] [Algebra A B] [ValuativeExtension A B] (x : A) :
    valuation B (algebraMap A B x) < 1 ↔ valuation A x < 1 := by
  constructor <;> intro h <;> by_contra hge <;> push Not at hge
  · have hvle : (1 : A) ≤ᵥ x := by rw [(valuation A).vle_iff_le, map_one]; exact hge
    have hvle' := (ValuativeExtension.vle_iff_vle (A := A) (B := B)).mpr hvle
    have hge' := (valuation B).vle_iff_le.mp hvle'
    rw [map_one] at hge'
    exact not_lt_of_ge hge' h
  · have hvle : (algebraMap A B 1) ≤ᵥ algebraMap A B x := by
      rw [(valuation B).vle_iff_le, map_one]; exact hge
    have hvle' := (ValuativeExtension.vle_iff_vle (A := A) (B := B)).mp hvle
    have hge' := (valuation A).vle_iff_le.mp hvle'
    rw [map_one] at hge'
    exact not_lt_of_ge hge' h

/-- Ultrametric integrality: if `v(M) = 1`, `v(j_Ω) ≤ 1`, and `z` satisfies a monic polynomial
relation over `(AwayInt M)[j_Ω]`, then `v(z) ≤ 1`. -/
private theorem valuation_le_one_of_monic_awayInt_j {N : ℕ} {Ω : Type*} [Field Ω] [CharZero Ω]
    [ValuativeRel Ω] {M : ℤ} (hM : M ≠ 0) (hvM : valuation Ω (M : Ω) = 1)
    {j_Ω z : Ω} (hj : valuation Ω j_Ω ≤ 1) (P : Fin (N + 1) → (AwayInt M)[X])
    (hrel : z ^ (N + 1) + ∑ k : Fin (N + 1),
      (P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω * z ^ (k : ℕ) = 0) :
    valuation Ω z ≤ 1 := by
  set v := valuation Ω
  have haway_le : ∀ x : AwayInt M, v (algebraMap ℚ Ω x.val) ≤ 1 := fun x ↦ by
    obtain ⟨a, k, hx⟩ := AwayInt.exists_int_div_pow hM x
    have hMF : (M : Ω) ≠ 0 := Int.cast_ne_zero.mpr hM
    have hmul : (M : Ω) ^ k * algebraMap ℚ Ω x.val = (a : Ω) := by
      rw [hx, map_div₀, map_intCast, map_pow, map_intCast,
        mul_div_cancel₀ _ (pow_ne_zero k hMF)]
    have hval := congrArg v hmul
    rw [map_mul, map_pow, hvM, one_pow, one_mul] at hval
    rw [hval]
    exact valuation_intCast_le_one v a
  have hPk_le : ∀ k : Fin (N + 1),
      v ((P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω) ≤ 1 := fun k ↦ by
    rw [Polynomial.eval₂_eq_sum_range]
    refine Valuation.map_sum_le v fun i _ ↦ ?_
    rw [map_mul, map_pow]
    change v (algebraMap ℚ Ω ((P k).coeff i).val) * v j_Ω ^ i ≤ 1
    calc v (algebraMap ℚ Ω ((P k).coeff i).val) * v j_Ω ^ i
        ≤ 1 * 1 ^ i := mul_le_mul' (haway_le _) (pow_le_pow_left' hj i)
      _ = 1 := by simp
  by_contra hgt
  push Not at hgt
  have hsum_lt :
      v (∑ k : Fin (N + 1),
        (P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω * z ^ (k : ℕ)) <
      v (z ^ (N + 1)) := by
    refine Valuation.map_sum_lt v
      (by rw [map_pow]; exact (pow_pos (zero_lt_one.trans hgt) (N + 1)).ne') fun k _ ↦ ?_
    rw [map_mul, map_pow, map_pow]
    calc v ((P k).eval₂ _ _) * v z ^ (k : ℕ)
        ≤ 1 * v z ^ (k : ℕ) := mul_le_mul_of_nonneg_right (hPk_le k) zero_le
      _ = v z ^ (k : ℕ) := one_mul _
      _ < v z ^ (N + 1) := pow_lt_pow_right₀ hgt k.isLt
  have heq : v (z ^ (N + 1)) =
      v (∑ k : Fin (N + 1),
        (P k).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) j_Ω * z ^ (k : ℕ)) := by
    rw [eq_neg_of_add_eq_zero_left hrel, Valuation.map_neg]
  exact hsum_lt.ne heq.symm

end Helpers

/-! ## Case 1: `(s.erase q).Nonempty` (both conductors non-degenerate, no `hnd1`) -/

section NonemptyErase

open scoped Classical in
set_option maxHeartbeats 1000000 in
/-- Coordinatewise Frobenius congruence when `f = kolyvaginConductor (s.erase q)` is directly
known to be non-degenerate (`hnd : H.cls f ≠ H.cls' f`), without requiring `hnd1`. -/
theorem heegnerValue_frob_cong_of_hnd {N : ℕ} [Fact N.Prime] [NeZero N] {M : ℤ} (hM : M ≠ 0)
    {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M) G)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
    (hnd : H.cls hK (kolyvaginConductor (s.erase q))
        (not_dvd_kolyvaginConductor hK H (s.erase q)) ≠
      H.cls' hK (kolyvaginConductor (s.erase q))
        (not_dvd_kolyvaginConductor hK H (s.erase q)))
    (hℓM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    let ℓ := kolyvaginPrime K W p B₁ q
    let f := kolyvaginConductor (s.erase q)
    let f_s := kolyvaginConductor s
    let hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
      ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
    let hsplit := kolyvagin_localGalois_le_erase hK s q
    let Kw := q.1.w.adicCompletion K
    let F_loc := ringClassLocalField K q.1.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
    let x₁ := γ.val (heegnerValue hK ψ H f_s ((hG.baseChange ℚ).ratExpr Fact.out)
      (not_dvd_kolyvaginConductor hK H s) 1)
    let x₀ := (abelianGalProj hle γ).val (heegnerValue hK ψ H f
      ((hG.baseChange ℚ).ratExpr Fact.out) (not_dvd_kolyvaginConductor hK H (s.erase q)) 1)
    ∃ (hx₁ : valuation F_loc (ringClassToLocal K q.1.w f_s x₁) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K q.1.w f hsplit x₀) ≤ 1),
      residue 𝒪[F_loc] ⟨ringClassToLocal K q.1.w f_s x₁,
          ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F_loc]
          (residue 𝒪[Kw] ⟨ringClassSplitToLocal K q.1.w f hsplit x₀,
            ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ ℓ := by
  dsimp only
  set ℓ := kolyvaginPrime K W p B₁ q
  set f := kolyvaginConductor (s.erase q)
  set f_s := kolyvaginConductor s
  have hN : N.Prime := Fact.out
  have hℓ : ℓ.Prime := kolyvaginPrime_prime q
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓf : ¬ ℓ ∣ f :=
    not_dvd_conductorOf_erase kolyvaginPrime_prime (kolyvaginPrime_injective hK) s q
  have hf_eq : f_s = f * ℓ := by
    have hmul := Finset.mul_prod_erase s (kolyvaginPrime K W p B₁) hq
    exact hmul.symm.trans (mul_comm _ _)
  have hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]
    exact q.1.w.isPrime
  have hℓN : ℓ ≠ N := fun h ↦ H.not_isPrime_span hK (h ▸ hinert)
  have hNf : ¬ N ∣ f := not_dvd_kolyvaginConductor hK H (s.erase q)
  have hNfs : ¬ N ∣ f_s := not_dvd_kolyvaginConductor hK H s
  have hnd_s : H.cls hK f_s hNfs ≠ H.cls' hK f_s hNfs :=
    cls_ne_cls'_of_eq hK H hf_eq.symm hNfs (hf_eq ▸ hNfs)
      (cls_ne_cls'_mul hK H f hNf (hf_eq ▸ hNfs) hnd)
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  let incl : ringClassFieldOf K f →ₐ[K] ringClassFieldOf K f_s := IntermediateField.inclusion hle
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_s
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  let hsplit := kolyvagin_localGalois_le_erase hK s q
  let ιF := ringClassToLocal K q.1.w f_s
  let ιKw := ringClassSplitToLocal K q.1.w f hsplit
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] ℓ := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h
    exact h
  have hchar_F : CharP 𝓀[F_loc] ℓ :=
    (RingHom.charP_iff_charP (algebraMap 𝓀[Kw] 𝓀[F_loc]) ℓ).mp hchar_Kw
  set F₁_base := heegnerValue hK ψ H f_s ((hG.baseChange ℚ).ratExpr Fact.out) hNfs 1
  set F₀_base := heegnerValue hK ψ H f ((hG.baseChange ℚ).ratExpr Fact.out) hNf 1
  set Q_base : ℕ → ringClassFieldOf K f := fun k ↦
    heegnerValue hK ψ H f
      (((isGamma0Fn_kroneckerQuot hN hℓ hℓN hM hℓM hG k).baseChange ℚ).ratExpr Fact.out) hNf 1
  set x₁ := γ.val F₁_base
  set x₀ := (abelianGalProj hle γ).val F₀_base
  have hx₁ : valuation F_loc (ιF x₁) ≤ 1 :=
    valuation_heegnerValue_le_one hM hG hK ψ H f_s hNfs (Or.inr hdiscr) hnd_s 1 hℓM
      (ιF.toRingHom.comp γ.val.toRingHom)
  have hx₀ : valuation Kw (ιKw x₀) ≤ 1 :=
    valuation_heegnerValue_le_one hM hG hK ψ H f hNf (Or.inr hdiscr) hnd 1 hℓM
      (ιKw.toRingHom.comp (abelianGalProj hle γ).val.toRingHom)
  have hQ_val : ∀ k : ℕ,
      valuation F_loc (ιF (incl ((abelianGalProj hle γ).val (Q_base k)))) ≤ 1 := fun k ↦
    valuation_heegnerValue_le_one hM (isGamma0Fn_kroneckerQuot hN hℓ hℓN hM hℓM hG k)
      hK ψ H f hNf (Or.inr hdiscr) hnd 1 hℓM
      ((ιF.toRingHom.comp incl.toRingHom).comp (abelianGalProj hle γ).val.toRingHom)
  have hx₀_F_val : valuation F_loc (ιF (incl x₀)) ≤ 1 :=
    valuation_heegnerValue_le_one hM hG hK ψ H f hNf (Or.inr hdiscr) hnd 1 hℓM
      ((ιF.toRingHom.comp incl.toRingHom).comp (abelianGalProj hle γ).val.toRingHom)
  refine ⟨hx₁, hx₀, ?_⟩
  have hglob := kronecker_global_rel_one hM hℓN hℓM hG hK ψ H f f_s hf_eq hℓf hinert hNf hNfs
    hdiscr hnd
  dsimp only at hglob
  have hγ_incl : ∀ a : ringClassFieldOf K f,
      γ.val (incl a) = incl ((abelianGalProj hle γ).val a) :=
    fun a ↦ (AlgHom.restrictNormalHom_commutes incl γ.val a).symm
  have hglob_γ : (x₁ - incl x₀ ^ ℓ) * (x₁ ^ ℓ - incl x₀) +
      (ℓ : ringClassFieldOf K f_s) *
        ∑ k ∈ Finset.range (ℓ + 1), incl ((abelianGalProj hle γ).val (Q_base k)) * x₁ ^ k = 0 := by
    have h := congrArg γ.val.toRingHom hglob
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum] at h
    change (γ.val F₁_base - γ.val (incl F₀_base) ^ ℓ) * (γ.val F₁_base ^ ℓ - γ.val (incl F₀_base)) +
        (ℓ : ringClassFieldOf K f_s) *
          ∑ k ∈ Finset.range (ℓ + 1), γ.val (incl (Q_base k)) * γ.val F₁_base ^ k = 0 at h
    simpa only [hγ_incl] using h
  let x₁O : 𝒪[F_loc] := ⟨ιF x₁, ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩
  let x₀O_Kw : 𝒪[Kw] := ⟨ιKw x₀, ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩
  let x₀O_F : 𝒪[F_loc] := ⟨ιF (incl x₀), ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₀_F_val⟩
  let QO : ℕ → 𝒪[F_loc] := fun k ↦
    ⟨ιF (incl ((abelianGalProj hle γ).val (Q_base k))),
      ((valuation F_loc).mem_valuationSubring_iff _).mpr (hQ_val k)⟩
  have hrel_O : (x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F) +
      (ℓ : 𝒪[F_loc]) * ∑ k ∈ Finset.range (ℓ + 1), QO k * x₁O ^ k = 0 := by
    apply Subtype.ext
    let inc : 𝒪[F_loc] →+* F_loc := algebraMap 𝒪[F_loc] F_loc
    have hsum_inc : ∀ t : Finset ℕ,
        inc (∑ k ∈ t, QO k * x₁O ^ k) = ∑ k ∈ t, inc (QO k) * inc x₁O ^ k := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact inc.map_zero
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, inc.map_add, inc.map_mul, inc.map_pow, ih]
    change inc ((x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F) +
        (ℓ : 𝒪[F_loc]) * ∑ k ∈ Finset.range (ℓ + 1), QO k * x₁O ^ k) = inc 0
    rw [inc.map_zero, inc.map_add, inc.map_mul, inc.map_mul, inc.map_sub, inc.map_sub,
      inc.map_pow, inc.map_pow, map_natCast, hsum_inc]
    have h := congrArg ιF.toRingHom hglob_γ
    rw [ιF.toRingHom.map_zero, ιF.toRingHom.map_add, ιF.toRingHom.map_mul, ιF.toRingHom.map_mul,
      ιF.toRingHom.map_sub, ιF.toRingHom.map_sub, ιF.toRingHom.map_pow, ιF.toRingHom.map_pow,
      map_natCast, map_sum] at h
    have hsum_ι :
        ∑ k ∈ Finset.range (ℓ + 1), ιF.toRingHom (incl ((abelianGalProj hle γ).val (Q_base k)) * x₁ ^ k) =
        ∑ k ∈ Finset.range (ℓ + 1), inc (QO k) * inc x₁O ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ιF.toRingHom.map_mul, ιF.toRingHom.map_pow]; rfl
    rw [hsum_ι] at h
    exact h
  have hx₀O_eq : x₀O_F = algebraMap 𝒪[Kw] 𝒪[F_loc] x₀O_Kw :=
    Subtype.ext (ringClassToLocal_inclusion K q.1.w f f_s hle hsplit x₀)
  have hx₀_res : residue 𝒪[F_loc] x₀O_F =
      algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) := by
    rw [hx₀O_eq, ← ResidueField.algebraMap_residue]
  have hℓ_res : residue 𝒪[F_loc] (ℓ : 𝒪[F_loc]) = 0 := by
    rw [map_natCast, CharP.cast_eq_zero]
  have hkron : (residue 𝒪[F_loc] x₁O - (algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw)) ^ ℓ) *
      ((residue 𝒪[F_loc] x₁O) ^ ℓ - algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw)) = 0 := by
    let res := residue 𝒪[F_loc]
    have h := congrArg res hrel_O
    rw [res.map_zero, res.map_add, res.map_mul, res.map_mul, res.map_sub, res.map_sub,
      res.map_pow, res.map_pow] at h
    change (residue 𝒪[F_loc] x₁O - residue 𝒪[F_loc] x₀O_F ^ ℓ) *
        (residue 𝒪[F_loc] x₁O ^ ℓ - residue 𝒪[F_loc] x₀O_F) +
      residue 𝒪[F_loc] (ℓ : 𝒪[F_loc]) * residue 𝒪[F_loc] _ = 0 at h
    rw [hℓ_res, zero_mul, add_zero, hx₀_res] at h
    exact h
  obtain ⟨e, he_base⟩ :=
    exists_pow_mul_isIntegral_int_heegnerValue hM hG hK ψ H f_s hNfs (Or.inr hdiscr) hnd_s 1
  have he_x₁ : IsIntegral ℤ ((M : ringClassFieldOf K f_s) ^ e * x₁) := by
    have h := he_base.map γ.val.toRingHom.toIntAlgHom
    have heq : γ.val.toRingHom.toIntAlgHom ((M : ringClassFieldOf K f_s) ^ e * F₁_base) =
        (M : ringClassFieldOf K f_s) ^ e * x₁ := by
      change γ.val ((M : ringClassFieldOf K f_s) ^ e * F₁_base) = _
      rw [map_mul, map_pow, map_intCast]
    exact heq ▸ h
  have hx₁_sq : (residue 𝒪[F_loc] x₁O) ^ (ℓ ^ 2) = residue 𝒪[F_loc] x₁O :=
    ringClassToLocal_residue_pow_sq_of_pow_mul_int hK f ℓ f_s hf_eq hℓ hℓf q.1.w
      (kolyvaginPlace_asIdeal_eq hK q) hℓM he_x₁ hx₁
  have hres_eq : residue 𝒪[F_loc] x₁O =
      algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) ^ ℓ := by
    rcases mul_eq_zero.mp hkron with h1 | h2
    · exact sub_eq_zero.mp h1
    · have hu : algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) = (residue 𝒪[F_loc] x₁O) ^ ℓ :=
        (sub_eq_zero.mp h2).symm
      rw [hu, ← pow_mul, ← sq, hx₁_sq]
  exact hres_eq

end NonemptyErase

/-! ## Case 2: `s = {q}` (`s.erase q = ∅`, conductor `1` to `ℓ`, without `D(j(τ₁)) ≠ 0`) -/

section BaseOneSingleton

/-- Global Kronecker identity and monic `(AwayInt M)[j₁]` equations lifted into
`SeparableClosure K` at conductor `1` (no `D(j(τ₁)) ≠ 0` required). -/
private theorem kronecker_sep_rel_base_one
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {B : ModularBridge N W} {ε : ℤ} {F : B.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {M : ℤ} (hM : M ≠ 0) {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M) G)
    {x₀ : K} (hx₀_eq : base.ιK x₀ = G base.τ₁)
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    (hNℓ : ¬ N ∣ ℓ) (hnd_ℓ : base.H.cls hK ℓ hNℓ ≠ base.H.cls' hK ℓ hNℓ)
    (hℓM : ¬ ((ℓ : ℤ) ∣ M)) :
    ∃ (j₁ : SeparableClosure K) (P_G : Fin (N + 1) → (AwayInt M)[X])
      (P_k : ℕ → Fin (N + 1) → (AwayInt M)[X]) (g_sep : ℕ → SeparableClosure K),
      IsIntegral ℤ j₁ ∧
      let F₁_sep : SeparableClosure K :=
        (ringClassFieldOf K ℓ).val
          (heegnerValue hK ψ base.H ℓ ((hG.baseChange ℚ).ratExpr Fact.out) hNℓ 1)
      let x₀_sep : SeparableClosure K := algebraMap K (SeparableClosure K) x₀
      ((F₁_sep - x₀_sep ^ ℓ) * (F₁_sep ^ ℓ - x₀_sep) +
        (ℓ : SeparableClosure K) * ∑ k ∈ Finset.range (ℓ + 1), g_sep k * F₁_sep ^ k = 0) ∧
      (x₀_sep ^ (N + 1) + ∑ r : Fin (N + 1),
        (P_G r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
          x₀_sep ^ (r : ℕ) = 0) ∧
      (∀ k : ℕ, (g_sep k) ^ (N + 1) + ∑ r : Fin (N + 1),
        (P_k k r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
          (g_sep k) ^ (r : ℕ) = 0) := by
  have hN : N.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hℓN : ℓ ≠ N := fun h ↦ base.H.not_isPrime_span hK (h ▸ hinert)
  obtain ⟨A, hA, hτ'⟩ :=
    exists_primitiveRep_isHeegnerPoint_one_base hK base ψ hψ hinert hNℓ
  set τ' : ℍ := toGLReal (natCast_int_ne_zero ℓ) A • base.τ₁
  set P := cyclicIsogenyPolynomial ℓ G base.τ₁
  set Q := (Polynomial.X - Polynomial.C (G base.τ₁ ^ ℓ)) *
    (Polynomial.X ^ ℓ - Polynomial.C (G base.τ₁))
  have hP_eval : P.eval (G τ') = 0 := by
    simp only [P, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hA (by simp [τ'])
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = ℓ + 1 := by
    dsimp only [P, cyclicIsogenyPolynomial]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp [card_primitiveReps hℓ]
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero)
  have hQ_deg : Q.natDegree = ℓ + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
      (Polynomial.monic_X_pow_sub_C _ hℓ.ne_zero).ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow_sub_C, add_comm]
  have hPQ_coeff_ge : ∀ k : ℕ, ℓ + 1 ≤ k → (P - Q).coeff k = 0 := fun k hk ↦ by
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have h1 : P.coeff (ℓ + 1) = 1 := by rw [← hP_deg]; exact hP_monic.coeff_natDegree
      have h2 : Q.coeff (ℓ + 1) = 1 := by rw [← hQ_deg]; exact hQ_monic.coeff_natDegree
      rw [h1, h2, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt), sub_self]
  have hPQ_eq : P - Q =
      ∑ k ∈ Finset.range (ℓ + 1), Polynomial.C ((ℓ : ℂ) * kroneckerQuot ℓ G k base.τ₁) *
        Polynomial.X ^ k := by
    ext k
    rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hk : k < ℓ + 1
    · simp only [Finset.mem_range, hk, ↓reduceIte, Polynomial.coeff_sub, kroneckerQuot]
      exact (mul_div_cancel₀ _ hℓC).symm
    · simp only [Finset.mem_range, hk, ↓reduceIte]
      exact hPQ_coeff_ge k (not_lt.mp hk)
  have hC_rel : (G τ' - G base.τ₁ ^ ℓ) * (G τ' ^ ℓ - G base.τ₁) +
      (ℓ : ℂ) * ∑ k ∈ Finset.range (ℓ + 1), kroneckerQuot ℓ G k base.τ₁ * G τ' ^ k = 0 := by
    have h1 : Q.eval (G τ') + (P - Q).eval (G τ') = 0 := by
      rw [← Polynomial.eval_add, add_sub_cancel, hP_eval]
    have hQ_ev : Q.eval (G τ') = (G τ' - G base.τ₁ ^ ℓ) * (G τ' ^ ℓ - G base.τ₁) := by
      simp [Q]
    have hPQ_ev : (P - Q).eval (G τ') =
        (ℓ : ℂ) * ∑ k ∈ Finset.range (ℓ + 1), kroneckerQuot ℓ G k base.τ₁ * G τ' ^ k := by
      rw [hPQ_eq]
      change Polynomial.evalRingHom (G τ') _ = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_assoc]
    rwa [hQ_ev, hPQ_ev] at h1
  set j₁ : SeparableClosure K := (ringClassFieldOf K 1).val (jRCF K hK ψ 1 1)
  have hψ_j₁ : ψ j₁ = TauCeti.ModularForm.j base.τ₁ := by
    have h1 : ψ j₁ = jPic K hK ψ 1 1 := RatExpr.psiRCF_jRCF hK ψ 1 1
    exact h1.trans (j_tau1_eq_jPic_one hK base ψ hψ).symm
  have hj₁_int : IsIntegral ℤ j₁ :=
    (isIntegral_jRCF hK ψ 1 1).map (ringClassFieldOf K 1).val.toRingHom.toIntAlgHom
  have hlift : ∀ (h : ℍ → ℂ), IsGamma0Fn N (AwayInt M) h →
      ∃ (P_h : Fin (N + 1) → (AwayInt M)[X]) (a : SeparableClosure K),
        ψ a = h base.τ₁ ∧
        a ^ (N + 1) + ∑ r : Fin (N + 1),
          (P_h r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
            a ^ (r : ℕ) = 0 := fun h hh ↦ by
    obtain ⟨P_h, hP_h⟩ := exists_monic_poly_j_eval_eq_zero hN hh
    let Q_sep : (SeparableClosure K)[X] :=
      Polynomial.X ^ (N + 1) + ∑ r : Fin (N + 1),
        Polynomial.C ((P_h r).eval₂
          ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁) *
          Polynomial.X ^ (r : ℕ)
    have hQ_monic : Q_sep.Monic := by
      have hdeg : (∑ r : Fin (N + 1),
          Polynomial.C ((P_h r).eval₂
            ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁) *
            Polynomial.X ^ (r : ℕ)).degree < ((N + 1 : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_sum_le _ _).trans_lt <|
          (Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun r _ ↦
            (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr r.isLt)
      exact Polynomial.monic_X_pow_add hdeg
    have hQ_evalC : (Q_sep.map ψ).eval (h base.τ₁) = 0 := by
      have hmap : Q_sep.map ψ = Polynomial.X ^ (N + 1) + ∑ r : Fin (N + 1),
          Polynomial.C (aeval (TauCeti.ModularForm.j base.τ₁) (P_h r)) *
            Polynomial.X ^ (r : ℕ) := by
        simp only [Q_sep, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 2
        rw [Polynomial.hom_eval₂, hψ_j₁, Polynomial.aeval_def]
        congr 1
        ext c
        change ψ (algebraMap ℚ (SeparableClosure K) c.val) = algebraMap (AwayInt M) ℂ c
        rw [eq_ratCast, map_ratCast, AwayInt.algebraMap_complex_apply]
      rw [hmap]
      change Polynomial.evalRingHom (h base.τ₁) _ = 0
      simp only [map_add, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom,
        Polynomial.eval_X, Polynomial.eval_C]
      exact hP_h base.τ₁
    obtain ⟨a, haψ, ha_root⟩ := exists_preimage_root_of_ne_zero ψ Q_sep.natDegree Q_sep le_rfl
      hQ_monic.ne_zero hQ_evalC
    refine ⟨P_h, a, haψ, ?_⟩
    change Polynomial.evalRingHom a Q_sep = 0 at ha_root
    simp only [Q_sep, map_add, map_pow, map_sum, map_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C] at ha_root
    exact ha_root
  have hgk_ex : ∀ k : ℕ, ∃ (P_k : Fin (N + 1) → (AwayInt M)[X]) (a : SeparableClosure K),
      ψ a = kroneckerQuot ℓ G k base.τ₁ ∧
      a ^ (N + 1) + ∑ r : Fin (N + 1),
        (P_k r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
          a ^ (r : ℕ) = 0 := fun k ↦
    hlift (kroneckerQuot ℓ G k) (isGamma0Fn_kroneckerQuot hN hℓ hℓN hM hℓM hG k)
  choose P_k g_sep hg_ψ hg_rel using hgk_ex
  obtain ⟨P_G, a₀, ha₀_ψ, ha₀_rel⟩ := hlift G hG
  set x₀_sep : SeparableClosure K := algebraMap K (SeparableClosure K) x₀
  have hx₀_ψ : ψ x₀_sep = G base.τ₁ := by
    have h1 : ψ x₀_sep = base.ιK x₀ := congrArg (fun f : K →+* ℂ ↦ f x₀) hψ
    exact h1.trans hx₀_eq
  have hx₀_eq_a₀ : x₀_sep = a₀ := ψ.injective (hx₀_ψ.trans ha₀_ψ.symm)
  have hx₀_rel : x₀_sep ^ (N + 1) + ∑ r : Fin (N + 1),
      (P_G r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
        x₀_sep ^ (r : ℕ) = 0 := hx₀_eq_a₀ ▸ ha₀_rel
  set F₁_base := heegnerValue hK ψ base.H ℓ ((hG.baseChange ℚ).ratExpr Fact.out) hNℓ 1
  set F₁_sep : SeparableClosure K := (ringClassFieldOf K ℓ).val F₁_base
  have hF₁_ψ : ψ F₁_sep = G τ' :=
    psi_heegnerValue hK ψ base.H ℓ _ hNℓ (Or.inr base.hdiscr) hnd_ℓ 1 hτ'
  have hsep_rel : (F₁_sep - x₀_sep ^ ℓ) * (F₁_sep ^ ℓ - x₀_sep) +
      (ℓ : SeparableClosure K) * ∑ k ∈ Finset.range (ℓ + 1), g_sep k * F₁_sep ^ k = 0 := by
    apply ψ.injective
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum,
      hF₁_ψ, hx₀_ψ, hg_ψ]
    exact hC_rel
  exact ⟨j₁, P_G, P_k, g_sep, hj₁_int, hsep_rel, hx₀_rel, hg_rel⟩

/-- Valuation bounds in `Kw` and `F_loc` transported from the global `SeparableClosure K`
Kronecker relation via `AlgebraicClosure Kw`. -/
private theorem local_bounds_base_one
    {N ℓ : ℕ} [NeZero ℓ] {M : ℤ} (hM : M ≠ 0) (hℓM : ¬ ((ℓ : ℤ) ∣ M))
    {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K))
    [CharP 𝓀[w.adicCompletion K] ℓ]
    {x₀ : K} {x₁ : ringClassFieldOf K ℓ}
    {j₁ : SeparableClosure K} {P_G : Fin (N + 1) → (AwayInt M)[X]}
    {P_k : ℕ → Fin (N + 1) → (AwayInt M)[X]} {g_sep : ℕ → SeparableClosure K}
    (γLift : AbsoluteGaloisGroup K)
    (hj₁_int : IsIntegral ℤ j₁)
    (hx₀_rel : (algebraMap K (SeparableClosure K) x₀) ^ (N + 1) + ∑ r : Fin (N + 1),
      (P_G r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
        (algebraMap K (SeparableClosure K) x₀) ^ (r : ℕ) = 0)
    (hg_rel : ∀ k : ℕ, (g_sep k) ^ (N + 1) + ∑ r : Fin (N + 1),
      (P_k k r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
        (g_sep k) ^ (r : ℕ) = 0)
    (hsep_rel_γ :
      ((ringClassFieldOf K ℓ).val x₁ - (algebraMap K (SeparableClosure K) x₀) ^ ℓ) *
        ((ringClassFieldOf K ℓ).val x₁ ^ ℓ - algebraMap K (SeparableClosure K) x₀) +
      (ℓ : SeparableClosure K) * ∑ k ∈ Finset.range (ℓ + 1),
        γLift (g_sep k) * (ringClassFieldOf K ℓ).val x₁ ^ k = 0) :
    let Kw := w.adicCompletion K
    let F_loc := ringClassLocalField K w ℓ
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
    valuation F_loc (ringClassToLocal K w ℓ x₁) ≤ 1 →
      valuation Kw (algebraMap K Kw x₀) ≤ 1 ∧
      valuation F_loc
        ((ringClassToLocal K w ℓ x₁ - algebraMap Kw F_loc (algebraMap K Kw x₀) ^ ℓ) *
          (ringClassToLocal K w ℓ x₁ ^ ℓ - algebraMap Kw F_loc (algebraMap K Kw x₀))) < 1 := by
  intro Kw F_loc hx₁
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  let Ω := AlgebraicClosure Kw
  let _ := algebraicExtensionValuativeRel Kw Ω
  have _ : ValuativeExtension Kw Ω := algebraicExtension_valuativeExtension Kw Ω
  let ιF := ringClassToLocal K w ℓ
  let iSep : SeparableClosure Kw →ₐ[Kw] Ω := (separableClosure Kw Ω).val
  let loc : SeparableClosure K →ₐ[K] Ω := (iSep.restrictScalars K).comp (localization w)
  have hloc_K : ∀ c : K, loc (algebraMap K (SeparableClosure K) c) =
      algebraMap Kw Ω (algebraMap K Kw c) := fun c ↦ by
    change iSep ((localization w) (algebraMap K (SeparableClosure K) c)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K Kw (SeparableClosure Kw), iSep.commutes]
  have hloc_F : ∀ a : ringClassFieldOf K ℓ, loc ((ringClassFieldOf K ℓ).val a) = F_loc.val (ιF a) :=
    fun a ↦ (ringClassToLocal_val K w ℓ a).symm
  have hℓ_lt_Kw : valuation Kw (ℓ : Kw) < 1 := by
    have hres0 : residue 𝒪[Kw] (ℓ : 𝒪[Kw]) = 0 := by rw [map_natCast, CharP.cast_eq_zero]
    have hnu : ¬ IsUnit (ℓ : 𝒪[Kw]) :=
      (IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hres0)
    have hlt := (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := valuation Kw)
      (x := (ℓ : 𝒪[Kw]))).mp hnu
    simpa using hlt
  have hℓ_lt_Ω : valuation Ω (ℓ : Ω) < 1 := by
    have h := (valuation_algebraMap_lt_one_iff (A := Kw) (B := Ω) (ℓ : Kw)).mpr hℓ_lt_Kw
    simpa only [map_natCast] using h
  have hM_eq_Kw : valuation Kw (M : Kw) = 1 := by
    have hle := valuation_intCast_le_one (valuation Kw) M
    have hnotlt : ¬ valuation Kw (M : Kw) < 1 := by
      intro hlt
      have hnu : ¬ IsUnit (M : 𝒪[Kw]) :=
        (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := valuation Kw)
          (x := (M : 𝒪[Kw]))).mpr (by simpa using hlt)
      have hres0 : residue 𝒪[Kw] (M : 𝒪[Kw]) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      rw [map_intCast] at hres0
      exact hℓM ((CharP.intCast_eq_zero_iff 𝓀[Kw] ℓ M).mp hres0)
    exact le_antisymm hle (not_lt.mp hnotlt)
  have hM_eq_Ω : valuation Ω (M : Ω) = 1 := by
    have hle : valuation Ω (M : Ω) ≤ 1 := valuation_intCast_le_one (valuation Ω) M
    have hnotlt : ¬ valuation Ω (M : Ω) < 1 := by
      intro hlt
      have h : valuation Ω (algebraMap Kw Ω (M : Kw)) < 1 := by simpa only [map_intCast] using hlt
      have hKw := (valuation_algebraMap_lt_one_iff (A := Kw) (B := Ω) (M : Kw)).mp h
      rw [hM_eq_Kw] at hKw
      exact lt_irrefl _ hKw
    exact le_antisymm hle (not_lt.mp hnotlt)
  let φ : SeparableClosure K →+* Ω := loc.toRingHom.comp γLift.toRingHom
  have hj_Ω : valuation Ω (φ j₁) ≤ 1 := by
    obtain ⟨p_int, hpM, hp0⟩ := hj₁_int
    refine (valuation Ω).le_one_of_root_monic (hpM.map (Int.castRingHom Ω)) (fun n _ ↦ ?_) ?_
    · rw [Polynomial.coeff_map]
      exact valuation_intCast_le_one (valuation Ω) (p_int.coeff n)
    · rw [Polynomial.eval_map]
      have h := congrArg φ hp0
      rw [map_zero, Polynomial.hom_eval₂] at h
      have hcomp : φ.comp (algebraMap ℤ (SeparableClosure K)) = Int.castRingHom Ω :=
        RingHom.ext_int _ _
      rwa [hcomp] at h
  have hmonic_Ω : ∀ (P_h : Fin (N + 1) → (AwayInt M)[X]) (a : SeparableClosure K),
      a ^ (N + 1) + ∑ r : Fin (N + 1),
        (P_h r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁ *
          a ^ (r : ℕ) = 0 →
      valuation Ω (φ a) ≤ 1 := fun P_h a hrel ↦ by
    refine valuation_le_one_of_monic_awayInt_j hM hM_eq_Ω hj_Ω P_h ?_
    have h1 := congrArg φ hrel
    simp only [map_zero, map_add, map_pow, map_sum, map_mul] at h1
    have hφ_eq : ∀ r : Fin (N + 1),
        φ ((P_h r).eval₂ ((algebraMap ℚ (SeparableClosure K)).comp (AwayInt.toRatHom M)) j₁) =
          (P_h r).eval₂ ((algebraMap ℚ Ω).comp (AwayInt.toRatHom M)) (φ j₁) := fun r ↦ by
      rw [Polynomial.hom_eval₂]
      congr 1
      ext c
      change loc (γLift (algebraMap ℚ (SeparableClosure K) c.val)) = algebraMap ℚ Ω c.val
      rw [eq_ratCast, map_ratCast, map_ratCast, eq_ratCast]
    simp_rw [hφ_eq] at h1
    exact h1
  have hgk_Ω : ∀ k : ℕ, valuation Ω (loc (γLift (g_sep k))) ≤ 1 :=
    fun k ↦ hmonic_Ω (P_k k) (g_sep k) (hg_rel k)
  have hx₀_Ω : valuation Ω (algebraMap Kw Ω (algebraMap K Kw x₀)) ≤ 1 := by
    have h := hmonic_Ω P_G (algebraMap K (SeparableClosure K) x₀) hx₀_rel
    change valuation Ω (loc (γLift (algebraMap K (SeparableClosure K) x₀))) ≤ 1 at h
    rwa [γLift.commutes x₀, hloc_K x₀] at h
  have hx₀ : valuation Kw (algebraMap K Kw x₀) ≤ 1 :=
    (valuation_algebraMap_le_one_iff (A := Kw) (B := Ω) (algebraMap K Kw x₀)).mp hx₀_Ω
  refine ⟨hx₀, ?_⟩
  have hval_F : letI := F_loc.val.toAlgebra
      ValuativeExtension F_loc Ω := F_loc.val.valuativeExtension
  let _ := F_loc.val.toAlgebra
  have _ := hval_F
  set z₁ : F_loc := ιF x₁
  set Δ : F_loc := (z₁ - algebraMap Kw F_loc (algebraMap K Kw x₀) ^ ℓ) *
    (z₁ ^ ℓ - algebraMap Kw F_loc (algebraMap K Kw x₀))
  have hz₁_Ω : valuation Ω (F_loc.val z₁) ≤ 1 :=
    (valuation_algebraMap_le_one_iff (A := F_loc) (B := Ω) z₁).mpr hx₁
  have hΔ_Ω_eq : F_loc.val Δ =
      -(ℓ : Ω) * ∑ k ∈ Finset.range (ℓ + 1), loc (γLift (g_sep k)) * (F_loc.val z₁) ^ k := by
    have h := congrArg loc hsep_rel_γ
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum,
      hloc_F, hloc_K] at h
    have hF_z₀ : F_loc.val (algebraMap Kw F_loc (algebraMap K Kw x₀)) =
        algebraMap Kw Ω (algebraMap K Kw x₀) := F_loc.val.commutes _
    have hΔ_val : F_loc.val Δ =
        (F_loc.val z₁ - algebraMap Kw Ω (algebraMap K Kw x₀) ^ ℓ) *
          (F_loc.val z₁ ^ ℓ - algebraMap Kw Ω (algebraMap K Kw x₀)) := by
      simp only [Δ, map_mul, map_sub, map_pow, hF_z₀]
    rw [hΔ_val, eq_neg_of_add_eq_zero_left h, neg_mul]
  have hsum_le : valuation Ω
      (∑ k ∈ Finset.range (ℓ + 1), loc (γLift (g_sep k)) * (F_loc.val z₁) ^ k) ≤ 1 := by
    refine Valuation.map_sum_le (valuation Ω) fun k _ ↦ ?_
    rw [map_mul, map_pow]
    calc valuation Ω (loc (γLift (g_sep k))) * valuation Ω (F_loc.val z₁) ^ k
        ≤ 1 * 1 ^ k := mul_le_mul' (hgk_Ω k) (pow_le_pow_left' hz₁_Ω k)
      _ = 1 := by simp
  have hΔ_lt_Ω : valuation Ω (F_loc.val Δ) < 1 := by
    rw [hΔ_Ω_eq, map_mul, Valuation.map_neg]
    calc valuation Ω (ℓ : Ω) *
          valuation Ω (∑ k ∈ Finset.range (ℓ + 1), loc (γLift (g_sep k)) * (F_loc.val z₁) ^ k)
        ≤ valuation Ω (ℓ : Ω) * 1 := mul_le_mul_of_nonneg_left hsum_le zero_le
      _ = valuation Ω (ℓ : Ω) := mul_one _
      _ < 1 := hℓ_lt_Ω
  exact (valuation_algebraMap_lt_one_iff (A := F_loc) (B := Ω) Δ).mp hΔ_lt_Ω

open scoped Classical in
set_option maxHeartbeats 1000000 in
/-- Auxiliary form of the conductor-1 coordinatewise Frobenius congruence specialized to
`f = 1`, `f_s = ℓ`. -/
private theorem heegnerValue_frob_cong_base_one_aux
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {B : ModularBridge N W} {ε : ℤ} {F : B.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {M : ℤ} (hM : M ≠ 0) {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M) G)
    {x₀ : K} (hx₀_eq : base.ιK x₀ = G base.τ₁)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (q : KolyvaginPlaceAway K W p B₁)
    (f f_s : ℕ) [NeZero f] [NeZero f_s]
    (hf1 : f = 1) (hfs_eq : f_s = kolyvaginPrime K W p B₁ q)
    (hNfs : ¬ N ∣ f_s)
    (hnd_s : base.H.cls hK f_s hNfs ≠ base.H.cls' hK f_s hNfs)
    (hℓM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (hsplit : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (ringClassFieldOf K f).fixingSubgroup)
    (γ : AbelianGal K (ringClassFieldOf K f_s)) :
    let ℓ := kolyvaginPrime K W p B₁ q
    let Kw := q.1.w.adicCompletion K
    let F_loc := ringClassLocalField K q.1.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
    let x₁ := γ.val (heegnerValue hK ψ base.H f_s ((hG.baseChange ℚ).ratExpr Fact.out) hNfs 1)
    let x₀_L : ringClassFieldOf K f := algebraMap K (ringClassFieldOf K f) x₀
    ∃ (hx₁ : valuation F_loc (ringClassToLocal K q.1.w f_s x₁) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K q.1.w f hsplit x₀_L) ≤ 1),
      residue 𝒪[F_loc] ⟨ringClassToLocal K q.1.w f_s x₁,
          ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F_loc]
          (residue 𝒪[Kw] ⟨ringClassSplitToLocal K q.1.w f hsplit x₀_L,
            ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ ℓ := by
  subst hf1
  subst hfs_eq
  dsimp only
  set ℓ := kolyvaginPrime K W p B₁ q
  have hℓ : ℓ.Prime := kolyvaginPrime_prime q
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]
    exact q.1.w.isPrime
  obtain ⟨j₁, P_G, P_k, g_sep, hj₁_int, hsep_rel, hx₀_rel, hg_rel⟩ :=
    kronecker_sep_rel_base_one hK base ψ hψ hM hG hx₀_eq hinert hNfs hnd_s hℓM
  set F₁_base := heegnerValue hK ψ base.H ℓ ((hG.baseChange ℚ).ratExpr Fact.out) hNfs 1
  set F₁_sep : SeparableClosure K := (ringClassFieldOf K ℓ).val F₁_base
  obtain ⟨γLift, hγLift⟩ := AlgEquiv.restrictNormalHom_surjective (F := K)
    (K₁ := ringClassFieldOf K ℓ) (E := SeparableClosure K) γ.val
  set x₁ := γ.val F₁_base
  have hγLift_F₁ : γLift F₁_sep = (ringClassFieldOf K ℓ).val x₁ := by
    have h1 := AlgEquiv.restrictNormal_commutes γLift (ringClassFieldOf K ℓ) F₁_base
    change (ringClassFieldOf K ℓ).val ((AlgEquiv.restrictNormalHom (ringClassFieldOf K ℓ) γLift) F₁_base) =
      γLift F₁_sep at h1
    rw [hγLift] at h1
    exact h1.symm
  have hsep_rel_γ :
      ((ringClassFieldOf K ℓ).val x₁ - (algebraMap K (SeparableClosure K) x₀) ^ ℓ) *
        ((ringClassFieldOf K ℓ).val x₁ ^ ℓ - algebraMap K (SeparableClosure K) x₀) +
      (ℓ : SeparableClosure K) * ∑ k ∈ Finset.range (ℓ + 1),
        γLift (g_sep k) * (ringClassFieldOf K ℓ).val x₁ ^ k = 0 := by
    have h := congrArg γLift hsep_rel
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum,
      hγLift_F₁, γLift.commutes x₀] at h
    exact h
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w ℓ
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  let ιF := ringClassToLocal K q.1.w ℓ
  let ιKw := ringClassSplitToLocal K q.1.w 1 hsplit
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] ℓ := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h
    exact h
  have hchar_F : CharP 𝓀[F_loc] ℓ :=
    (RingHom.charP_iff_charP (algebraMap 𝓀[Kw] 𝓀[F_loc]) ℓ).mp hchar_Kw
  have hx₁ : valuation F_loc (ιF x₁) ≤ 1 :=
    valuation_heegnerValue_le_one hM hG hK ψ base.H ℓ hNfs (Or.inr base.hdiscr) hnd_s 1 hℓM
      (ιF.toRingHom.comp γ.val.toRingHom)
  have hιKw_x₀ : ιKw (algebraMap K (ringClassFieldOf K 1) x₀) = algebraMap K Kw x₀ :=
    ιKw.commutes x₀
  set z₁ : F_loc := ιF x₁
  set z₀ : Kw := ιKw (algebraMap K (ringClassFieldOf K 1) x₀)
  set Δ : F_loc := (z₁ - algebraMap Kw F_loc z₀ ^ ℓ) * (z₁ ^ ℓ - algebraMap Kw F_loc z₀)
  obtain ⟨hx₀_raw, hΔ_lt_raw⟩ :=
    local_bounds_base_one hM hℓM q.1.w γLift hj₁_int hx₀_rel hg_rel hsep_rel_γ hx₁
  have hx₀ : valuation Kw z₀ ≤ 1 := by
    rwa [hιKw_x₀]
  have hΔ_lt_F : valuation F_loc Δ < 1 := by
    dsimp only [Δ]; rwa [hιKw_x₀]
  refine ⟨hx₁, hx₀, ?_⟩
  let x₁O : 𝒪[F_loc] := ⟨z₁, ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩
  let x₀O_Kw : 𝒪[Kw] := ⟨z₀, ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩
  let x₀O_F : 𝒪[F_loc] := algebraMap 𝒪[Kw] 𝒪[F_loc] x₀O_Kw
  have hx₀O_F_val : (x₀O_F : F_loc) = algebraMap Kw F_loc z₀ := rfl
  let ΔO : 𝒪[F_loc] := (x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F)
  have hΔO_val : (ΔO : F_loc) = Δ := by
    let inc : 𝒪[F_loc] →+* F_loc := algebraMap 𝒪[F_loc] F_loc
    change inc ((x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F)) = Δ
    rw [inc.map_mul, inc.map_sub, inc.map_sub, inc.map_pow, inc.map_pow]
    rfl
  have hΔO_res0 : residue 𝒪[F_loc] ΔO = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    change valuation F_loc (ΔO : F_loc) < 1
    rw [hΔO_val]
    exact hΔ_lt_F
  have hkron : (residue 𝒪[F_loc] x₁O - (algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw)) ^ ℓ) *
      ((residue 𝒪[F_loc] x₁O) ^ ℓ - algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw)) = 0 := by
    let res := residue 𝒪[F_loc]
    have h : res ((x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F)) = 0 := hΔO_res0
    rw [res.map_mul, res.map_sub, res.map_sub, res.map_pow, res.map_pow] at h
    have hx₀_res : res x₀O_F = algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) :=
      (ResidueField.algebraMap_residue x₀O_Kw).symm
    rwa [hx₀_res] at h
  -- Step 9: Combine with `F̄₁ ^ (ℓ ^ 2) = F̄₁` at the non-degenerate conductor `ℓ = 1 * ℓ`.
  obtain ⟨e, he_base⟩ :=
    exists_pow_mul_isIntegral_int_heegnerValue hM hG hK ψ base.H ℓ hNfs (Or.inr base.hdiscr) hnd_s 1
  have he_x₁ : IsIntegral ℤ ((M : ringClassFieldOf K ℓ) ^ e * x₁) := by
    have h := he_base.map γ.val.toRingHom.toIntAlgHom
    have heq : γ.val.toRingHom.toIntAlgHom ((M : ringClassFieldOf K ℓ) ^ e * F₁_base) =
        (M : ringClassFieldOf K ℓ) ^ e * x₁ := by
      change γ.val ((M : ringClassFieldOf K ℓ) ^ e * F₁_base) = _
      rw [map_mul, map_pow, map_intCast]
    exact heq ▸ h
  have hx₁_sq : (residue 𝒪[F_loc] x₁O) ^ (ℓ ^ 2) = residue 𝒪[F_loc] x₁O :=
    ringClassToLocal_residue_pow_sq_of_pow_mul_int hK 1 ℓ ℓ (one_mul ℓ).symm hℓ hℓ.not_dvd_one
      q.1.w (kolyvaginPlace_asIdeal_eq hK q) hℓM he_x₁ hx₁
  have hres_eq : residue 𝒪[F_loc] x₁O =
      algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) ^ ℓ := by
    rcases mul_eq_zero.mp hkron with h1 | h2
    · exact sub_eq_zero.mp h1
    · have hu : algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) = (residue 𝒪[F_loc] x₁O) ^ ℓ :=
        (sub_eq_zero.mp h2).symm
      rw [hu, ← pow_mul, ← sq, hx₁_sq]
  exact hres_eq

open scoped Classical in
/-- **Coordinatewise Frobenius congruence at `s = {q}` (`s.erase q = ∅`)**, with NO `hnd1` and
NO `D(j(τ₁)) ≠ 0`. -/
theorem heegnerValue_frob_cong_base_one
    {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {B : ModularBridge N W} {ε : ℤ} {F : B.FrickeRelation ε}
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
    (ψ : SeparableClosure K →+* ℂ) (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {M : ℤ} (hM : M ≠ 0) {G : ℍ → ℂ} (hG : IsGamma0Fn N (AwayInt M) G)
    {x₀ : K} (hx₀_eq : base.ιK x₀ = G base.τ₁)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hempty : ¬ (s.erase q).Nonempty)
    (hℓM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    let ℓ := kolyvaginPrime K W p B₁ q
    let f := kolyvaginConductor (s.erase q)
    let f_s := kolyvaginConductor s
    let hsplit := kolyvagin_localGalois_le_erase hK s q
    let Kw := q.1.w.adicCompletion K
    let F_loc := ringClassLocalField K q.1.w f_s
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
    let x₁ := γ.val (heegnerValue hK ψ base.H f_s ((hG.baseChange ℚ).ratExpr Fact.out)
      (not_dvd_kolyvaginConductor hK base.H s) 1)
    let x₀_L : ringClassFieldOf K f := algebraMap K (ringClassFieldOf K f) x₀
    ∃ (hx₁ : valuation F_loc (ringClassToLocal K q.1.w f_s x₁) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K q.1.w f hsplit x₀_L) ≤ 1),
      residue 𝒪[F_loc] ⟨ringClassToLocal K q.1.w f_s x₁,
          ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F_loc]
          (residue 𝒪[Kw] ⟨ringClassSplitToLocal K q.1.w f hsplit x₀_L,
            ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ ℓ := by
  have herase : s.erase q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  have hs_eq : s = {q} := by
    rw [← Finset.insert_erase hq, herase]; rfl
  have hf1 : kolyvaginConductor (s.erase q) = 1 := by
    rw [herase]; simp [kolyvaginConductor, conductorOf]
  have hfs_eq : kolyvaginConductor s = kolyvaginPrime K W p B₁ q := by
    rw [hs_eq]; simp [kolyvaginConductor, conductorOf]
  have hnd_s := cls_ne_cls'_of_nonempty hK base hB₁_small ⟨q, hq⟩
  exact heegnerValue_frob_cong_base_one_aux hK base ψ hψ hM hG hx₀_eq q
    (kolyvaginConductor (s.erase q)) (kolyvaginConductor s) hf1 hfs_eq
    (not_dvd_kolyvaginConductor hK base.H s) hnd_s hℓM (kolyvagin_localGalois_le_erase hK s q) γ

end BaseOneSingleton

/-! ## Curve-level Frobenius congruence `(S3)` for both branches -/

section CurveAssembly

variable {N : ℕ} [Fact N.Prime] [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]
  (B : ModularBridge N W) {ε : ℤ} (F : B.FrickeRelation ε)
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2) (base : HeegnerBaseOne B F K hK)
  (ψ : SeparableClosure K →+* ℂ)

open scoped Classical in
/-- **(S3) when `(s.erase q).Nonempty`**: curve-level Frobenius congruence for `B.point`, using
only `baseOneSmallPrimes N K ⊆ B₁` and `hB₁_M`. -/
theorem frob_cong_nonempty_of_away {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hM : M ≠ 0) (hxM : IsGamma0Fn N (AwayInt M) B.x) (hyM : IsGamma0Fn N (AwayInt M) B.y)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hne : (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • B.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            B.point hK ψ base.H (kolyvaginConductor (s.erase q))
              (not_dvd_kolyvaginConductor hK base.H (s.erase q))
              (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty hK base hB₁_small hne) 1) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd := cls_ne_cls'_of_nonempty hK base hB₁_small hne
  have hnd_s := cls_ne_cls'_of_nonempty hK base hB₁_small ⟨q, hq⟩
  obtain ⟨hx₁, hx₀, hx_eq⟩ :=
    heegnerValue_frob_cong_of_hnd hM hxM hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  obtain ⟨hy₁, hy₀, hy_eq⟩ :=
    heegnerValue_frob_cong_of_hnd hM hyM hK base.hdiscr ψ base.H s q hq hnd hℓM γ
  have hP_smul : γ • B.point hK ψ base.H f_s (not_dvd_kolyvaginConductor hK base.H s)
        (Or.inr base.hdiscr) hnd_s 1 =
      .some (γ.val (B.X hK ψ base.H f_s (not_dvd_kolyvaginConductor hK base.H s) 1))
        (γ.val (B.Y hK ψ base.H f_s (not_dvd_kolyvaginConductor hK base.H s) 1))
        ((((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
          (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _)).mpr
            (Affine.equation_iff_nonsingular.mp
              (B.equation_heegner hK ψ base.H f_s (not_dvd_kolyvaginConductor hK base.H s)
                (Or.inr base.hdiscr) hnd_s 1))) := by
    rw [AbelianGal.smul_def, ModularBridge.point]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ _) = _
    rw [Affine.Point.map_some]
    rfl
  have hQ_smul : abelianGalProj hle γ • B.point hK ψ base.H f
        (not_dvd_kolyvaginConductor hK base.H (s.erase q)) (Or.inr base.hdiscr) hnd 1 =
      .some ((abelianGalProj hle γ).val
          (B.X hK ψ base.H f (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1))
        ((abelianGalProj hle γ).val
          (B.Y hK ψ base.H f (not_dvd_kolyvaginConductor hK base.H (s.erase q)) 1))
        ((((W⁄K).toAffine.baseChange_nonsingular (f := (abelianGalProj hle γ).val.toAlgHom)
          (show Function.Injective (abelianGalProj hle γ).val.toAlgHom from
            (abelianGalProj hle γ).val.injective) _ _)).mpr
            (Affine.equation_iff_nonsingular.mp
              (B.equation_heegner hK ψ base.H f (not_dvd_kolyvaginConductor hK base.H (s.erase q))
                (Or.inr base.hdiscr) hnd 1))) := by
    rw [AbelianGal.smul_def, ModularBridge.point]
    change Affine.Point.map (W' := (W⁄K).toAffine) (abelianGalProj hle γ).val.toAlgHom
      (.some _ _ _) = _
    rw [Affine.Point.map_some]
    rfl
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  exact ringClassRedAt_eq_ringClassFrobRedAt_of_coords W q.1 (hgood q.1.v q.2) f_s f
    (kolyvagin_localGalois_le_erase hK s q) hP_smul hQ_smul ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

/-- Embed a `K`-rational point of `W⁄K` into `(W⁄K)⁄L` along `algebraMap K L`. -/
def mapPointKToBaseChange (W : WeierstrassCurve ℚ) (K L : Type*) [Field K] [Algebra ℚ K]
    [Field L] [Algebra K L] (P : (W⁄K).toAffine.Point) : ((W⁄K)⁄L).toAffine.Point :=
  Affine.Point.mapAlong (algebraMap K L) (algebraMap K L).injective P

open scoped Classical in
/-- **(S3) when `s = {q}` (`s.erase q = ∅`)**: curve-level Frobenius congruence between
`B.point` at `s = {q}` and `base.yK` embedded into `K[1]`, with NO `hnd1` and NO `D(j(τ₁)) ≠ 0`. -/
theorem frob_cong_singleton_of_away (hψ : ψ.comp (algebraMap K (SeparableClosure K)) = base.ιK)
    {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hM : M ≠ 0) (hxM : IsGamma0Fn N (AwayInt M) B.x) (hyM : IsGamma0Fn N (AwayInt M) B.y)
    (hB₁_small : baseOneSmallPrimes N K ⊆ B₁)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s) (hempty : ¬ (s.erase q).Nonempty)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • B.point hK ψ base.H (kolyvaginConductor s) (not_dvd_kolyvaginConductor hK base.H s)
          (Or.inr base.hdiscr) (cls_ne_cls'_of_nonempty hK base hB₁_small ⟨q, hq⟩) 1) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            mapPointKToBaseChange W K (ringClassFieldOf K (kolyvaginConductor (s.erase q)))
              base.yK) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  have hnd_s := cls_ne_cls'_of_nonempty hK base hB₁_small ⟨q, hq⟩
  obtain ⟨x₀, y₀, hns₀, hyK_eq, hx₀_eq, hy₀_eq⟩ := base.exists_yK_some
  obtain ⟨hx₁, hx₀, hx_eq⟩ :=
    heegnerValue_frob_cong_base_one hK base ψ hψ hM hxM hx₀_eq hB₁_small s q hq hempty hℓM γ
  obtain ⟨hy₁, hy₀, hy_eq⟩ :=
    heegnerValue_frob_cong_base_one hK base ψ hψ hM hyM hy₀_eq hB₁_small s q hq hempty hℓM γ
  have hP_smul : γ • B.point hK ψ base.H f_s (not_dvd_kolyvaginConductor hK base.H s)
        (Or.inr base.hdiscr) hnd_s 1 =
      .some (γ.val (B.X hK ψ base.H f_s (not_dvd_kolyvaginConductor hK base.H s) 1))
        (γ.val (B.Y hK ψ base.H f_s (not_dvd_kolyvaginConductor hK base.H s) 1))
        ((((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
          (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _)).mpr
            (Affine.equation_iff_nonsingular.mp
              (B.equation_heegner hK ψ base.H f_s (not_dvd_kolyvaginConductor hK base.H s)
                (Or.inr base.hdiscr) hnd_s 1))) := by
    rw [AbelianGal.smul_def, ModularBridge.point]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ _) = _
    rw [Affine.Point.map_some]
    rfl
  have hQ_ns : ((W⁄K)⁄(ringClassFieldOf K f)).toAffine.Nonsingular
      (algebraMap K (ringClassFieldOf K f) x₀) (algebraMap K (ringClassFieldOf K f) y₀) :=
    (Affine.map_nonsingular (W⁄K).toAffine (algebraMap K (ringClassFieldOf K f)).injective
      x₀ y₀).mpr hns₀
  have hQ_smul : abelianGalProj hle γ •
      mapPointKToBaseChange W K (ringClassFieldOf K f) base.yK =
      .some (algebraMap K (ringClassFieldOf K f) x₀)
        (algebraMap K (ringClassFieldOf K f) y₀) hQ_ns := by
    rw [AbelianGal.smul_def, mapPointKToBaseChange, hyK_eq, Affine.Point.mapAlong_some]
    change Affine.Point.map (W' := (W⁄K).toAffine) (abelianGalProj hle γ).val.toAlgHom
      (.some (algebraMap K (ringClassFieldOf K f) x₀)
        (algebraMap K (ringClassFieldOf K f) y₀) hQ_ns) = _
    rw [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨(abelianGalProj hle γ).val.commutes x₀, (abelianGalProj hle γ).val.commutes y₀⟩
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  exact ringClassRedAt_eq_ringClassFrobRedAt_of_coords W q.1 (hgood q.1.v q.2) f_s f
    (kolyvagin_localGalois_le_erase hK s q) hP_smul hQ_smul ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

end CurveAssembly

end TauTrack.HeegnerBridge.BaseOne
