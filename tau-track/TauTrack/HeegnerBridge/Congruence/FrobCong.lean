/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.SystemConj
public import TauTrack.HeegnerBridge.Congruence.HeckeKronecker
public import TauTrack.HeegnerBridge.Congruence.LocalReduction
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Functoriality
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.RingTheory.MvPowerSeries.Primitive.Basic
import all TauCeti.RingTheory.PowerSeries.Primitive
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist
import all TauCeti.Topology.PathComponent
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.HeegnerBridge.Bridge
import all TauTrack.HeegnerBridge.CMValues
import all TauTrack.HeegnerBridge.Congruence.AwayInt
import all TauTrack.HeegnerBridge.Congruence.BoundedDenom
import all TauTrack.HeegnerBridge.Congruence.HeckeKronecker
import all TauTrack.HeegnerBridge.Heegner
import all TauTrack.HeegnerBridge.Points
import all TauTrack.HeegnerBridge.System
import all TauTrack.HeegnerBridge.SystemConj
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.Kolyvagin.KolyvaginSystem
import all TauTrack.Kolyvagin.Main
import all TauTrack.Kolyvagin.RingClassDihedral
import all TauTrack.Kolyvagin.RingClassTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.S54.Gauss32
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.SpecificDegree
import TauCeti.Analysis.Normed.Unbundled.RootBound
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.RingTheory.Polynomial.FactorDegrees
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.Polynomial.RootEnumeration
import TauCeti.RingTheory.Polynomial.Roots
import TauCeti.RingTheory.PowerSeries.GaussNorm

/-!
# Level-free Frobenius congruence (S3) for `ModularBridge`

This module proves the Eichler–Shimura Frobenius congruence `(S3)` — the `hfrob` argument of
`TauTrack.HeegnerBridge.ringClassHeegnerPointsOfFricke` — for `systemPoint` of ANY
`B : ModularBridge N W` at ANY prime level `N`, with NO changes to `ModularBridge` or
`FrickeRelation` and NO level-specific modular equation.

## Method

1. **Bounded denominators** (`BoundedDenom.lean`): every `F ∈ IsGamma0Fn N ℚ` automatically lies in
   `IsGamma0Fn N (AwayInt M)` for some nonzero `M : ℤ` (`bridgeDenomInt B` handles both `B.x` and
   `B.y` simultaneously; explicit smaller `M` such as `M = 2` can also be supplied via the
   `*_of_away` entry points).
2. **Kronecker quotient** (`HeckeKronecker.lean`): for any prime `ℓ ≠ N` with `ℓ ∤ M`, the divided
   difference `kroneckerQuot ℓ F k` again belongs to `IsGamma0Fn N (AwayInt M)`.
3. **Global Kronecker identity** (`kronecker_global_rel_one`): for a Kolyvagin prime `q ∈ s` of
   prime `ℓ = kolyvaginPrime q` (inert in `K`, hence `ℓ ≠ N`), writing `f_s = f * ℓ` with
   `f = kolyvaginConductor (s.erase q)`, there is a primitive determinant-`ℓ` matrix `A` taking a
   Heegner point `τ₀` of class `1 ∈ Pic(O_f)` to a Heegner point `A • τ₀` of class
   `1 ∈ Pic(O_{fℓ})`. Evaluating `cyclicIsogenyPolynomial ℓ F τ₀` at `F(A • τ₀)` and pulling back
   along injective `RatExpr.psiRCF` yields in `K[f_s]`:
   `(F₁ - incl F₀ ^ ℓ) * (F₁ ^ ℓ - incl F₀) + ℓ * ∑ k < ℓ + 1, incl G_k * F₁ ^ k = 0`.
4. **Universal integrality & local reduction** (`HeckeKronecker.lean`, `LocalReduction.lean`):
   applying `γ : AbelianGal K K[f_s]` and embedding into `F = ringClassLocalField K q.1.w f_s`,
   EVERY term `F₁`, `F₀`, `G_k` has valuation `≤ 1` at `w | ℓ` (via the `SL₂(ℤ)`-invariant monic
   polynomial `orbitPoly`, even when `w` divides the Vandermonde discriminant `D(j(c))`), and
   `M^e * F₁` is `ℤ`-integral. Reducing mod `𝓂[F]` kills the `ℓ * ∑` term, giving
   `(F̄₁ - F̄₀ ^ ℓ) * (F̄₁ ^ ℓ - F̄₀) = 0`; combining with `F̄₁ ^ (ℓ ^ 2) = F̄₁` yields `F̄₁ = F̄₀ ^ ℓ`.
5. Applying this to `B.x` and `B.y` and feeding into `ringClassRedAt_eq_ringClassFrobRedAt_of_coords`
   discharges `hfrob`.

## Main results

* `heegnerValue_frob_cong`: coordinatewise Frobenius congruence `F̄₁ = F̄₀ ^ ℓ` for any
  `F ∈ IsGamma0Fn N (AwayInt M)` with `ℓ ∤ M`.
* `frob_cong_systemPoint_of_away`, `ringClassHeegnerPointsOfBridgeAway`: `(S3)` and full
  `RingClassHeegnerPoints` constructor when an explicit denominator bound `M` is provided.
* `bridgeBadPrimes`, `finite_bridgeBadPrimes`: finite enlarged bad-prime set adding prime divisors
  of `bridgeDenomInt B` to a base bad-prime set `B₀`.
* `frob_cong_systemPoint`, `ringClassHeegnerPointsOfBridge`: fully automatic `(S3)` and full
  `RingClassHeegnerPoints` constructor from ANY `B : ModularBridge N W`, its `FrickeRelation`,
  and its Eichler–Shimura Hecke relation `hHecke`.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField IsDedekindDomain
open IsLocalRing ValuativeRel WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open scoped MatrixGroups Manifold NumberField AdicCompletionExtension ValuativeRel

noncomputable section

namespace TauTrack.HeegnerBridge.Congruence

/-! ## Finding a determinant-`ℓ` matrix lifting the trivial class -/

/-- For an inert prime `ℓ ∤ f`, there exists `A ∈ primitiveReps ℓ` sending the trivial-class
Heegner point `heegnerTau ... f 1` to a Heegner point of the trivial class of conductor `f * ℓ`. -/
theorem exists_primitiveRep_isHeegnerPoint_one {N ℓ : ℕ} [Fact N.Prime] [NeZero N]
    [Fact ℓ.Prime] [NeZero ℓ]
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hℓf : ¬ ℓ ∣ f) (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    (hNf : ¬ N ∣ f) (hNfℓ : ¬ N ∣ f * ℓ)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) :
    ∃ A ∈ primitiveReps (ℓ : ℤ),
      IsHeegnerPoint hK ψ H (f * ℓ) hNfℓ 1
        (toGLReal (natCast_int_ne_zero ℓ) A • heegnerTau hK ψ H f hNf 1) := by
  classical
  let _ : Fintype (Pic (intAddMulOrder K (f * ℓ))) := Fintype.ofFinite _
  have hℓ : ℓ.Prime := Fact.out
  have hℓ0 : (ℓ : ℤ) ≠ 0 := natCast_int_ne_zero ℓ
  set τ₀ := heegnerTau hK ψ H f hNf 1
  have hτ₀ := heegnerTau_spec hK ψ H f hNf 1
  have hker := natCard_ker_mapPic_of_inert hK f hℓf hinert hunit
  have hex : ∀ A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ), A ∈ primitiveReps (ℓ : ℤ) →
      ∃ c' : Pic (intAddMulOrder K (f * ℓ)), (conductorOrderHom hK f ℓ).mapPic c' = 1 ∧
        IsHeegnerPoint hK ψ H (f * ℓ) hNfℓ c' (toGLReal hℓ0 A • τ₀) := fun A hA ↦
    hecke_orbit_isHeegnerPoint hK ψ H f hℓf hinert hNf hNfℓ hunit hnd 1 hτ₀ A
      (mem_primitiveReps.mp hA).1.1
  let g : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ) → Pic (intAddMulOrder K (f * ℓ)) := fun A ↦
    if hA : A ∈ primitiveReps (ℓ : ℤ) then (hex A hA).choose else 1
  have hgspec : ∀ A (hA : A ∈ primitiveReps (ℓ : ℤ)),
      (conductorOrderHom hK f ℓ).mapPic (g A) = 1 ∧
        IsHeegnerPoint hK ψ H (f * ℓ) hNfℓ (g A) (toGLReal hℓ0 A • τ₀) := fun A hA ↦ by
    simp only [g, hA, ↓reduceDIte]
    exact (hex A hA).choose_spec
  have hnodup : ((primitiveReps (ℓ : ℤ)).val.map fun A ↦ j (toGLReal hℓ0 A • τ₀)).Nodup := by
    have h := (nodup_roots_modularPolyAt_jPic hK ψ f (p := ℓ) 1 ∅ (by simp)
      (by rw [hker]; simp)).1
    rw [← hτ₀.1, modularPolyAt_j hℓ, roots_cyclicIsogenyPolynomial] at h
    exact h
  have hinj : Set.InjOn g (primitiveReps (ℓ : ℤ)) := by
    intro A hA B hB hAB
    refine Multiset.inj_on_of_nodup_map hnodup A hA B hB ?_
    rw [(hgspec A hA).2.1, (hgspec B hB).2.1, hAB]
  have himg : (primitiveReps (ℓ : ℤ)).image g =
      Finset.univ.filter fun c' ↦ (conductorOrderHom hK f ℓ).mapPic c' = 1 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c' hc'
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hc'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgspec A hA).1⟩
    · rw [card_fibre_mapPic, hker, Finset.card_image_of_injOn hinj, card_primitiveReps hℓ]
  have h1_mem : (1 : Pic (intAddMulOrder K (f * ℓ))) ∈ (primitiveReps (ℓ : ℤ)).image g := by
    rw [himg]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_one _⟩
  obtain ⟨A, hA, hgA⟩ := Finset.mem_image.mp h1_mem
  exact ⟨A, hA, hgA ▸ (hgspec A hA).2⟩

/-! ## Global Kronecker relation in `K[f_s]` at the trivial class -/

/-- Global polynomial identity in `K[f_s]` (`f_s = f * ℓ`) expressing the Kronecker congruence
for `F ∈ IsGamma0Fn N (AwayInt M)` using the `IsGamma0Fn N (AwayInt M)` Kronecker quotients
`kroneckerQuot ℓ F k`. -/
theorem kronecker_global_rel_one {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [Fact ℓ.Prime] [NeZero ℓ]
    {M : ℤ} (hM : M ≠ 0) (hℓN : ℓ ≠ N) (hℓM : ¬ ((ℓ : ℤ) ∣ M))
    {F : ℍ → ℂ} (hF : IsGamma0Fn N (AwayInt M) F)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f f_s : ℕ) [NeZero f] [NeZero f_s] (hf_eq : f_s = f * ℓ)
    (hℓf : ¬ ℓ ∣ f) (hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime)
    (hNf : ¬ N ∣ f) (hNfs : ¬ N ∣ f_s)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) :
    let hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
      ringClassFieldOf_le hK (hf_eq ▸ dvd_mul_right f ℓ)
    let incl := IntermediateField.inclusion hle
    let F₁ := heegnerValue hK ψ H f_s ((hF.baseChange ℚ).ratExpr Fact.out) hNfs 1
    let F₀ := heegnerValue hK ψ H f ((hF.baseChange ℚ).ratExpr Fact.out) hNf 1
    let G : ℕ → ringClassFieldOf K f := fun k ↦
      heegnerValue hK ψ H f
        (((isGamma0Fn_kroneckerQuot (Fact.out : N.Prime) (Fact.out : ℓ.Prime) hℓN hM hℓM hF k).baseChange ℚ).ratExpr
          Fact.out) hNf 1
    (F₁ - incl F₀ ^ ℓ) * (F₁ ^ ℓ - incl F₀) +
      (ℓ : ringClassFieldOf K f_s) * ∑ k ∈ Finset.range (ℓ + 1), incl (G k) * F₁ ^ k = 0 := by
  subst hf_eq
  dsimp only
  have hN : N.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have hℓC : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hnd' : H.cls hK (f * ℓ) hNfs ≠ H.cls' hK (f * ℓ) hNfs :=
    cls_ne_cls'_mul hK H f hNf hNfs hnd
  obtain ⟨A, hA, hτ₁⟩ :=
    exists_primitiveRep_isHeegnerPoint_one hK ψ H f hℓf hinert hNf hNfs (Or.inr hdiscr) hnd
  set τ₀ := heegnerTau hK ψ H f hNf 1
  have hτ₀ := heegnerTau_spec hK ψ H f hNf 1
  set τ₁ := toGLReal (natCast_int_ne_zero ℓ) A • τ₀
  -- Polynomial identity at `τ₀` evaluated at `F τ₁`.
  set P := cyclicIsogenyPolynomial ℓ F τ₀
  set Q := (Polynomial.X - Polynomial.C (F τ₀ ^ ℓ)) * (Polynomial.X ^ ℓ - Polynomial.C (F τ₀))
  have hP_eval : P.eval (F τ₁) = 0 := by
    simp only [P, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hA (by simp [τ₁])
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
      ∑ k ∈ Finset.range (ℓ + 1), Polynomial.C ((ℓ : ℂ) * kroneckerQuot ℓ F k τ₀) *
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
  have hC_rel : (F τ₁ - F τ₀ ^ ℓ) * (F τ₁ ^ ℓ - F τ₀) +
      (ℓ : ℂ) * ∑ k ∈ Finset.range (ℓ + 1), kroneckerQuot ℓ F k τ₀ * F τ₁ ^ k = 0 := by
    have h1 : Q.eval (F τ₁) + (P - Q).eval (F τ₁) = 0 := by
      rw [← Polynomial.eval_add, add_sub_cancel, hP_eval]
    have hQ_ev : Q.eval (F τ₁) = (F τ₁ - F τ₀ ^ ℓ) * (F τ₁ ^ ℓ - F τ₀) := by
      simp [Q]
    have hPQ_ev : (P - Q).eval (F τ₁) =
        (ℓ : ℂ) * ∑ k ∈ Finset.range (ℓ + 1), kroneckerQuot ℓ F k τ₀ * F τ₁ ^ k := by
      rw [hPQ_eq]
      change Polynomial.evalRingHom (F τ₁) _ = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_assoc]
    rwa [hQ_ev, hPQ_ev] at h1
  -- Pull back along injective `RatExpr.psiRCF ψ (f * ℓ)`.
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K (f * ℓ) :=
    ringClassFieldOf_le hK (dvd_mul_right f ℓ)
  have hpsi_incl : ∀ a : ringClassFieldOf K f,
      RatExpr.psiRCF ψ (f * ℓ) (IntermediateField.inclusion hle a) = RatExpr.psiRCF ψ f a :=
    fun _ ↦ rfl
  have hpsi_F₁ : RatExpr.psiRCF ψ (f * ℓ)
      (heegnerValue hK ψ H (f * ℓ) ((hF.baseChange ℚ).ratExpr Fact.out) hNfs 1) = F τ₁ :=
    psi_heegnerValue hK ψ H (f * ℓ) _ hNfs (Or.inr hdiscr) hnd' 1 hτ₁
  have hpsi_F₀ : RatExpr.psiRCF ψ f
      (heegnerValue hK ψ H f ((hF.baseChange ℚ).ratExpr Fact.out) hNf 1) = F τ₀ :=
    psi_heegnerValue hK ψ H f _ hNf (Or.inr hdiscr) hnd 1 hτ₀
  have hpsi_G : ∀ k : ℕ, RatExpr.psiRCF ψ f
      (heegnerValue hK ψ H f
        (((isGamma0Fn_kroneckerQuot hN hℓ hℓN hM hℓM hF k).baseChange ℚ).ratExpr Fact.out)
        hNf 1) = kroneckerQuot ℓ F k τ₀ := fun k ↦
    psi_heegnerValue hK ψ H f _ hNf (Or.inr hdiscr) hnd 1 hτ₀
  apply RatExpr.psiRCF_injective ψ (f * ℓ)
  simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum,
    hpsi_incl, hpsi_F₁, hpsi_F₀, hpsi_G]
  exact hC_rel

/-! ## Coordinatewise Frobenius congruence for any `F ∈ IsGamma0Fn N (AwayInt M)` -/

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- **Coordinatewise Frobenius congruence**: for ANY `F ∈ IsGamma0Fn N (AwayInt M)` (`M ≠ 0`),
any Kolyvagin place `q ∈ s` whose prime `ℓ` does not divide `M`, and any
`γ : AbelianGal K K[f_s]`, the coordinates `F₁ = γ(heegnerValue F 1)` and
`F₀ = γ₀(heegnerValue F 1)` are integral at `q` and satisfy `F̄₁ = F̄₀ ^ ℓ` in the residue field. -/
theorem heegnerValue_frob_cong {N : ℕ} [Fact N.Prime] [NeZero N] {M : ℤ} (hM : M ≠ 0)
    {F : ℍ → ℂ} (hF : IsGamma0Fn N (AwayInt M) F)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (s : Finset (KolyvaginPlaceAway K W p B₁))
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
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
    let x₁ := γ.val (heegnerValue hK ψ H f_s ((hF.baseChange ℚ).ratExpr Fact.out)
      (not_dvd_kolyvaginConductor hK H s) 1)
    let x₀ := (abelianGalProj hle γ).val (heegnerValue hK ψ H f
      ((hF.baseChange ℚ).ratExpr Fact.out) (not_dvd_kolyvaginConductor hK H (s.erase q)) 1)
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
  have hnd : H.cls hK f hNf ≠ H.cls' hK f hNf := cls_ne_cls'_of_one hK H hN1 hnd1 f hNf
  have hnd_s : H.cls hK f_s hNfs ≠ H.cls' hK f_s hNfs := cls_ne_cls'_of_one hK H hN1 hnd1 f_s hNfs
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
  -- Residue field characteristics.
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] ℓ := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h
    exact h
  have hchar_F : CharP 𝓀[F_loc] ℓ :=
    (RingHom.charP_iff_charP (algebraMap 𝓀[Kw] 𝓀[F_loc]) ℓ).mp hchar_Kw
  -- Valuation bounds via `valuation_heegnerValue_le_one`.
  set F₁_base := heegnerValue hK ψ H f_s ((hF.baseChange ℚ).ratExpr Fact.out) hNfs 1
  set F₀_base := heegnerValue hK ψ H f ((hF.baseChange ℚ).ratExpr Fact.out) hNf 1
  set G_base : ℕ → ringClassFieldOf K f := fun k ↦
    heegnerValue hK ψ H f
      (((isGamma0Fn_kroneckerQuot hN hℓ hℓN hM hℓM hF k).baseChange ℚ).ratExpr Fact.out) hNf 1
  set x₁ := γ.val F₁_base
  set x₀ := (abelianGalProj hle γ).val F₀_base
  have hx₁ : valuation F_loc (ιF x₁) ≤ 1 :=
    valuation_heegnerValue_le_one hM hF hK ψ H f_s hNfs (Or.inr hdiscr) hnd_s 1 hℓM
      (ιF.toRingHom.comp γ.val.toRingHom)
  have hx₀ : valuation Kw (ιKw x₀) ≤ 1 :=
    valuation_heegnerValue_le_one hM hF hK ψ H f hNf (Or.inr hdiscr) hnd 1 hℓM
      (ιKw.toRingHom.comp (abelianGalProj hle γ).val.toRingHom)
  have hG_val : ∀ k : ℕ,
      valuation F_loc (ιF (incl ((abelianGalProj hle γ).val (G_base k)))) ≤ 1 := fun k ↦
    valuation_heegnerValue_le_one hM (isGamma0Fn_kroneckerQuot hN hℓ hℓN hM hℓM hF k)
      hK ψ H f hNf (Or.inr hdiscr) hnd 1 hℓM
      ((ιF.toRingHom.comp incl.toRingHom).comp (abelianGalProj hle γ).val.toRingHom)
  have hx₀_F_val : valuation F_loc (ιF (incl x₀)) ≤ 1 :=
    valuation_heegnerValue_le_one hM hF hK ψ H f hNf (Or.inr hdiscr) hnd 1 hℓM
      ((ιF.toRingHom.comp incl.toRingHom).comp (abelianGalProj hle γ).val.toRingHom)
  refine ⟨hx₁, hx₀, ?_⟩
  -- Transport global Kronecker relation by `γ.val` and `ιF`.
  have hglob := kronecker_global_rel_one hM hℓN hℓM hF hK ψ H f f_s hf_eq hℓf hinert hNf hNfs
    hdiscr hnd
  dsimp only at hglob
  have hγ_incl : ∀ a : ringClassFieldOf K f,
      γ.val (incl a) = incl ((abelianGalProj hle γ).val a) :=
    fun a ↦ (AlgHom.restrictNormalHom_commutes incl γ.val a).symm
  have hglob_γ : (x₁ - incl x₀ ^ ℓ) * (x₁ ^ ℓ - incl x₀) +
      (ℓ : ringClassFieldOf K f_s) *
        ∑ k ∈ Finset.range (ℓ + 1), incl ((abelianGalProj hle γ).val (G_base k)) * x₁ ^ k = 0 := by
    have h := congrArg γ.val.toRingHom hglob
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum] at h
    change (γ.val F₁_base - γ.val (incl F₀_base) ^ ℓ) * (γ.val F₁_base ^ ℓ - γ.val (incl F₀_base)) +
        (ℓ : ringClassFieldOf K f_s) *
          ∑ k ∈ Finset.range (ℓ + 1), γ.val (incl (G_base k)) * γ.val F₁_base ^ k = 0 at h
    simpa only [hγ_incl] using h
  -- Lift the identity to `𝒪[F_loc]` and reduce via `residue 𝒪[F_loc]`.
  let x₁O : 𝒪[F_loc] := ⟨ιF x₁, ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩
  let x₀O_Kw : 𝒪[Kw] := ⟨ιKw x₀, ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩
  let x₀O_F : 𝒪[F_loc] := ⟨ιF (incl x₀), ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₀_F_val⟩
  let GO : ℕ → 𝒪[F_loc] := fun k ↦
    ⟨ιF (incl ((abelianGalProj hle γ).val (G_base k))),
      ((valuation F_loc).mem_valuationSubring_iff _).mpr (hG_val k)⟩
  have hrel_O : (x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F) +
      (ℓ : 𝒪[F_loc]) * ∑ k ∈ Finset.range (ℓ + 1), GO k * x₁O ^ k = 0 := by
    apply Subtype.ext
    let inc : 𝒪[F_loc] →+* F_loc := algebraMap 𝒪[F_loc] F_loc
    have hsum_inc : ∀ s : Finset ℕ,
        inc (∑ k ∈ s, GO k * x₁O ^ k) = ∑ k ∈ s, inc (GO k) * inc x₁O ^ k := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact inc.map_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, inc.map_add, inc.map_mul, inc.map_pow, ih]
    change inc ((x₁O - x₀O_F ^ ℓ) * (x₁O ^ ℓ - x₀O_F) +
        (ℓ : 𝒪[F_loc]) * ∑ k ∈ Finset.range (ℓ + 1), GO k * x₁O ^ k) = inc 0
    rw [inc.map_zero, inc.map_add, inc.map_mul, inc.map_mul, inc.map_sub, inc.map_sub,
      inc.map_pow, inc.map_pow, map_natCast, hsum_inc]
    have h := congrArg ιF.toRingHom hglob_γ
    rw [ιF.toRingHom.map_zero, ιF.toRingHom.map_add, ιF.toRingHom.map_mul, ιF.toRingHom.map_mul,
      ιF.toRingHom.map_sub, ιF.toRingHom.map_sub, ιF.toRingHom.map_pow, ιF.toRingHom.map_pow,
      map_natCast, map_sum] at h
    have hsum_ι :
        ∑ k ∈ Finset.range (ℓ + 1), ιF.toRingHom (incl ((abelianGalProj hle γ).val (G_base k)) * x₁ ^ k) =
        ∑ k ∈ Finset.range (ℓ + 1), inc (GO k) * inc x₁O ^ k :=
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
  -- Cleared-denominator `ℤ`-integrality gives `x₁Ō ^ (ℓ ^ 2) = x₁Ō`.
  obtain ⟨e, he_base⟩ :=
    exists_pow_mul_isIntegral_int_heegnerValue hM hF hK ψ H f_s hNfs (Or.inr hdiscr) hnd_s 1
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
  rcases mul_eq_zero.mp hkron with h1 | h2
  · exact sub_eq_zero.mp h1
  · have hu : algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) = (residue 𝒪[F_loc] x₁O) ^ ℓ :=
      (sub_eq_zero.mp h2).symm
    rw [hu, ← pow_mul, ← sq, hx₁_sq]

/-! ## Level-free Frobenius congruence `(S3)` and full `RingClassHeegnerPoints` constructors -/

section Assembly

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
  (hK : Module.finrank ℚ K = 2)
  (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
  {W : WeierstrassCurve ℚ} [W.IsElliptic] {p : ℕ} [Fact p.Prime]
  {N : ℕ} [Fact N.Prime] [NeZero N] (B : ModularBridge N W)
  (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)

omit [DecidableEq K] in
open scoped Classical in
/-- **(S3) with an explicit denominator bound `M`**: for ANY `B : ModularBridge N W` whose
coordinates lie in `IsGamma0Fn N (AwayInt M)` (`M ≠ 0`), and ANY bad-prime set `B₁` containing all
prime divisors of `M`, `systemPoint` satisfies the Eichler–Shimura Frobenius congruence `(S3)`. -/
theorem frob_cong_systemPoint_of_away {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hM : M ≠ 0) (hxM : IsGamma0Fn N (AwayInt M) B.x) (hyM : IsGamma0Fn N (AwayInt M) B.y)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) (_hs : s.card ≤ 2)
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • systemPoint hK hdiscr B ψ H hN1 hnd1 s) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            systemPoint hK hdiscr B ψ H hN1 hnd1 (s.erase q)) := by
  let ℓ := kolyvaginPrime K W p B₁ q
  let f := kolyvaginConductor (s.erase q)
  let f_s := kolyvaginConductor s
  have hle : ringClassFieldOf K f ≤ ringClassFieldOf K f_s :=
    ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))
  have hℓM : ¬ ((ℓ : ℤ) ∣ M) := hB₁_M q.1.v q.2
  obtain ⟨hx₁, hx₀, hx_eq⟩ :=
    heegnerValue_frob_cong hM hxM hK hdiscr ψ H hN1 hnd1 s q hq hℓM γ
  obtain ⟨hy₁, hy₀, hy_eq⟩ :=
    heegnerValue_frob_cong hM hyM hK hdiscr ψ H hN1 hnd1 s q hq hℓM γ
  have hP_smul : γ • systemPoint hK hdiscr B ψ H hN1 hnd1 s =
      .some (γ.val (B.X hK ψ H f_s (not_dvd_kolyvaginConductor hK H s) 1))
        (γ.val (B.Y hK ψ H f_s (not_dvd_kolyvaginConductor hK H s) 1))
        ((((W⁄K).toAffine.baseChange_nonsingular (f := γ.val.toAlgHom)
          (show Function.Injective γ.val.toAlgHom from γ.val.injective) _ _)).mpr
            (Affine.equation_iff_nonsingular.mp
              (B.equation_heegner hK ψ H f_s (not_dvd_kolyvaginConductor hK H s) (Or.inr hdiscr)
                (cls_ne_cls'_of_one hK H hN1 hnd1 f_s (not_dvd_kolyvaginConductor hK H s)) 1))) := by
    rw [AbelianGal.smul_def, systemPoint, ModularBridge.point]
    change Affine.Point.map (W' := (W⁄K).toAffine) γ.val.toAlgHom (.some _ _ _) = _
    rw [Affine.Point.map_some]
    rfl
  have hQ_smul : abelianGalProj hle γ • systemPoint hK hdiscr B ψ H hN1 hnd1 (s.erase q) =
      .some ((abelianGalProj hle γ).val
          (B.X hK ψ H f (not_dvd_kolyvaginConductor hK H (s.erase q)) 1))
        ((abelianGalProj hle γ).val
          (B.Y hK ψ H f (not_dvd_kolyvaginConductor hK H (s.erase q)) 1))
        ((((W⁄K).toAffine.baseChange_nonsingular (f := (abelianGalProj hle γ).val.toAlgHom)
          (show Function.Injective (abelianGalProj hle γ).val.toAlgHom from
            (abelianGalProj hle γ).val.injective) _ _)).mpr
            (Affine.equation_iff_nonsingular.mp
              (B.equation_heegner hK ψ H f (not_dvd_kolyvaginConductor hK H (s.erase q))
                (Or.inr hdiscr)
                (cls_ne_cls'_of_one hK H hN1 hnd1 f
                  (not_dvd_kolyvaginConductor hK H (s.erase q))) 1))) := by
    rw [AbelianGal.smul_def, systemPoint, ModularBridge.point]
    change Affine.Point.map (W' := (W⁄K).toAffine) (abelianGalProj hle γ).val.toAlgHom
      (.some _ _ _) = _
    rw [Affine.Point.map_some]
    rfl
  have hn : Nat.card 𝓀[q.1.v.adicCompletion ℚ] = ℓ :=
    natCard_residueField_rat_eq_primesEquiv q.1.v
  exact ringClassRedAt_eq_ringClassFrobRedAt_of_coords W q.1 (hgood q.1.v q.2) f_s f
    (kolyvagin_localGalois_le_erase hK s q) hP_smul hQ_smul ℓ hn hx₁ hy₁ hx₀ hy₀ hx_eq hy_eq

open scoped Classical in
/-- **Full `RingClassHeegnerPoints` constructor with explicit denominator bound `M`**: assembles
every axiom `(S1)`–`(S5)` from `B : ModularBridge N W`, `F : B.FrickeRelation ε`, `hHecke`, and
`IsGamma0Fn N (AwayInt M)` witnesses for `B.x` and `B.y`. -/
def ringClassHeegnerPointsOfBridgeAway {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    {M : ℤ} (hM : M ≠ 0) (hxM : IsGamma0Fn N (AwayInt M) B.x) (hyM : IsGamma0Fn N (AwayInt M) B.y)
    (hB₁_M : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ M))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v) (ε : ℤ)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p B₁) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood q.1.v q.2) • B.pointC τ)
    (F : B.FrickeRelation ε) :
    RingClassHeegnerPoints hK hdiscr σ₀ W p B₁ hgood ε
      (heegnerYK hK hdiscr B ψ H p B₁ hN1 hnd1) :=
  ringClassHeegnerPointsOfFricke hK hdiscr B ψ H σ₀ hgood ε hN1 hnd1 hmul hHecke F
    (frob_cong_systemPoint_of_away hK hdiscr B ψ H hM hxM hyM hB₁_M hgood hN1 hnd1)

/-! ## Fully automatic level-free assembly (no extra denominator hypothesis) -/

/-- Enlarge a base bad-prime set `B₀` by the finitely many rational primes dividing
`bridgeDenomInt B`. -/
def bridgeBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  B₀ ∪ {v | (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bridgeDenomInt B)}

omit [W.IsElliptic] in
theorem subset_bridgeBadPrimes (B₀ : Set (HeightOneSpectrum (𝓞 ℚ))) :
    B₀ ⊆ bridgeBadPrimes B B₀ :=
  Set.subset_union_left

omit [W.IsElliptic] in
theorem not_dvd_bridgeDenomInt_of_not_mem (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : v ∉ bridgeBadPrimes B B₀) :
    ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bridgeDenomInt B) :=
  fun hdvd ↦ hv (Or.inr hdvd)

omit [W.IsElliptic] in
/-- `bridgeBadPrimes B B₀` is finite whenever `B₀` is finite. -/
theorem finite_bridgeBadPrimes {B₀ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₀ : B₀.Finite) :
    (bridgeBadPrimes B B₀).Finite := by
  refine hB₀.union ?_
  have hne : (bridgeDenomInt B).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (bridgeDenomInt_ne_zero B)
  have hsub :
      {v : HeightOneSpectrum (𝓞 ℚ) |
        (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bridgeDenomInt B)} ⊆
      (fun v : HeightOneSpectrum (𝓞 ℚ) ↦ (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) ⁻¹'
        ((bridgeDenomInt B).natAbs.divisors : Set ℕ) := by
    intro v hv
    simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, hne⟩
    have hnat : ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ).natAbs ∣
        (bridgeDenomInt B).natAbs := Int.natAbs_dvd_natAbs.mpr hv
    simpa using hnat
  refine Set.Finite.subset (Set.Finite.preimage ?_ (Finset.finite_toSet _)) hsub
  intro a _ b _ hab
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext hab)

omit [DecidableEq K] in
open scoped Classical in
/-- **Automatic level-free `(S3)`** for ANY `B : ModularBridge N W` at ANY prime level `N`, over
any bad-prime set `B₁` avoiding the prime divisors of `bridgeDenomInt B` (in particular
`bridgeBadPrimes B B₀`). -/
theorem frob_cong_systemPoint {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hB₁ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ →
      ¬ (((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ bridgeDenomInt B))
    (hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt W v)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (s : Finset (KolyvaginPlaceAway K W p B₁)) (hs : s.card ≤ 2)
    (q : KolyvaginPlaceAway K W p B₁) (hq : q ∈ s)
    (γ : AbelianGal K (ringClassFieldOf K (kolyvaginConductor s))) :
    ringClassRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (γ • systemPoint hK hdiscr B ψ H hN1 hnd1 s) =
      ringClassFrobRedAt W q.1 (hgood q.1.v q.2) (kolyvaginConductor s)
        (kolyvaginConductor (s.erase q)) (kolyvagin_localGalois_le_erase hK s q)
        (abelianGalProj
          (ringClassFieldOf_le hK (conductorOf_dvd_of_subset _ (Finset.erase_subset q s))) γ •
            systemPoint hK hdiscr B ψ H hN1 hnd1 (s.erase q)) :=
  frob_cong_systemPoint_of_away hK hdiscr B ψ H (bridgeDenomInt_ne_zero B)
    (bridge_isGamma0Fn_away_x B) (bridge_isGamma0Fn_away_y B) hB₁ hgood hN1 hnd1 s hs q hq γ

open scoped Classical in
/-- **Level-free `RingClassHeegnerPoints` from a bridge, a Fricke relation, and Eichler–Shimura
alone**: no `hfrob` argument and no denominator witness required. -/
def ringClassHeegnerPointsOfBridge (B₀ : Set (HeightOneSpectrum (𝓞 ℚ)))
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    (hgood₀ : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₀ → HasGoodReductionAt W v) (ε : ℤ)
    (hN1 : ¬ N ∣ 1) (hnd1 : H.cls hK 1 hN1 ≠ H.cls' hK 1 hN1)
    (hmul : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
    (hHecke : ∀ (q : KolyvaginPlaceAway K W p (bridgeBadPrimes B B₀)) (τ : ℍ),
      ∑ A ∈ primitiveReps ((kolyvaginPrime K W p (bridgeBadPrimes B B₀) q : ℕ) : ℤ),
        B.pointC (toGLReal (Nat.cast_ne_zero.mpr (kolyvaginPrime_prime q).ne_zero) A • τ) =
          frobeniusTraceAt W q.1.v (hgood₀ q.1.v fun h ↦ q.2 (Or.inl h)) • B.pointC τ)
    (F : B.FrickeRelation ε) :
    RingClassHeegnerPoints hK hdiscr σ₀ W p (bridgeBadPrimes B B₀)
      (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl h)) ε
      (heegnerYK hK hdiscr B ψ H p (bridgeBadPrimes B B₀) hN1 hnd1) :=
  ringClassHeegnerPointsOfBridgeAway hK hdiscr B ψ H (bridgeDenomInt_ne_zero B)
    (bridge_isGamma0Fn_away_x B) (bridge_isGamma0Fn_away_y B)
    (fun _ hv ↦ not_dvd_bridgeDenomInt_of_not_mem B B₀ hv) σ₀
    (fun v hv ↦ hgood₀ v fun h ↦ hv (Or.inl h)) ε hN1 hnd1 hmul hHecke F

end Assembly

end TauTrack.HeegnerBridge.Congruence
