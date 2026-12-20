/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.Congruence.FrobCong
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Reduction
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import all TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic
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

/-!
# Arbitrary-class coordinatewise Frobenius congruence inside a ring-class extension

Generalises `HeegnerBridge.Congruence.kronecker_global_rel_one` and `heegnerValue_frob_cong` from
the trivial class `(f, 1) → (f * q, 1)` to ANY Heegner pair `(m, c₀) → (m * q_p, c₁)` inside an
ambient ring-class extension `K[f_bot] ⊆ K[f_top]` with `m ∣ f_bot`, `f_top = f_bot * q_p`, and
`q_p ∤ f_bot` inert in `K`.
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

namespace TauTrack.HeegnerDenom

/-- Global Kronecker identity in `K[m * q_p]` for ANY Heegner point `τ₀` of `(m, c₀)` and ANY
`B ∈ primitiveReps q_p` sending `τ₀` to a Heegner point of `(m * q_p, c₁)`. -/
theorem kronecker_global_rel_at_pair {N q_p : ℕ} [Fact N.Prime] [NeZero N] [Fact q_p.Prime]
    [NeZero q_p] {M : ℤ} (hM : M ≠ 0) (hqN : q_p ≠ N) (hqM : ¬ ((q_p : ℤ) ∣ M))
    {F : ℍ → ℂ} (hF : IsGamma0Fn N (AwayInt M) F)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (m : ℕ) [NeZero m] (hNm : ¬ N ∣ m) (hNmq : ¬ N ∣ m * q_p)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hnd_m : H.cls hK m hNm ≠ H.cls' hK m hNm)
    (c₀ : Pic (intAddMulOrder K m)) (c₁ : Pic (intAddMulOrder K (m * q_p)))
    {τ₀ : ℍ} (hτ₀ : IsHeegnerPoint hK ψ H m hNm c₀ τ₀)
    {B : FixedDetMatrix (Fin 2) ℤ (q_p : ℤ)} (hB : B ∈ primitiveReps (q_p : ℤ))
    (hτ₁ : IsHeegnerPoint hK ψ H (m * q_p) hNmq c₁
      (toGLReal (natCast_int_ne_zero q_p) B • τ₀)) :
    let hle : ringClassFieldOf K m ≤ ringClassFieldOf K (m * q_p) :=
      ringClassFieldOf_le hK (dvd_mul_right m q_p)
    let incl := IntermediateField.inclusion hle
    let F₁ := heegnerValue hK ψ H (m * q_p) ((hF.baseChange ℚ).ratExpr Fact.out) hNmq c₁
    let F₀ := heegnerValue hK ψ H m ((hF.baseChange ℚ).ratExpr Fact.out) hNm c₀
    let G : ℕ → ringClassFieldOf K m := fun k ↦
      heegnerValue hK ψ H m
        (((isGamma0Fn_kroneckerQuot (Fact.out : N.Prime) (Fact.out : q_p.Prime) hqN hM hqM hF k).baseChange ℚ).ratExpr
          Fact.out) hNm c₀
    (F₁ - incl F₀ ^ q_p) * (F₁ ^ q_p - incl F₀) +
      (q_p : ringClassFieldOf K (m * q_p)) *
        ∑ k ∈ Finset.range (q_p + 1), incl (G k) * F₁ ^ k = 0 := by
  dsimp only
  have hN : N.Prime := Fact.out
  have hq : q_p.Prime := Fact.out
  have hqC : (q_p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hnd' : H.cls hK (m * q_p) hNmq ≠ H.cls' hK (m * q_p) hNmq :=
    cls_ne_cls'_mul hK H m hNm hNmq hnd_m
  set τ₁ := toGLReal (natCast_int_ne_zero q_p) B • τ₀
  set P := cyclicIsogenyPolynomial q_p F τ₀
  set Q := (Polynomial.X - Polynomial.C (F τ₀ ^ q_p)) *
    (Polynomial.X ^ q_p - Polynomial.C (F τ₀))
  have hP_eval : P.eval (F τ₁) = 0 := by
    simp only [P, cyclicIsogenyPolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hB (by simp [τ₁])
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = q_p + 1 := by
    dsimp only [P, cyclicIsogenyPolynomial]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp [card_primitiveReps hq]
  have hQ_monic : Q.Monic :=
    (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_pow_sub_C _ hq.ne_zero)
  have hQ_deg : Q.natDegree = q_p + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
      (Polynomial.monic_X_pow_sub_C _ hq.ne_zero).ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_pow_sub_C, add_comm]
  have hPQ_coeff_ge : ∀ k : ℕ, q_p + 1 ≤ k → (P - Q).coeff k = 0 := fun k hk ↦ by
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have h1 : P.coeff (q_p + 1) = 1 := by rw [← hP_deg]; exact hP_monic.coeff_natDegree
      have h2 : Q.coeff (q_p + 1) = 1 := by rw [← hQ_deg]; exact hQ_monic.coeff_natDegree
      rw [h1, h2, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt), sub_self]
  have hPQ_eq : P - Q =
      ∑ k ∈ Finset.range (q_p + 1), Polynomial.C ((q_p : ℂ) * kroneckerQuot q_p F k τ₀) *
        Polynomial.X ^ k := by
    apply AddMonoidAlgebra.ext
    refine Finsupp.ext fun k ↦ ?_
    rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hk : k < q_p + 1
    · simp only [Finset.mem_range, hk, ↓reduceIte, Polynomial.coeff_sub, kroneckerQuot]
      exact (mul_div_cancel₀ _ hqC).symm
    · simp only [Finset.mem_range, hk, ↓reduceIte]
      exact hPQ_coeff_ge k (not_lt.mp hk)
  have hC_rel : (F τ₁ - F τ₀ ^ q_p) * (F τ₁ ^ q_p - F τ₀) +
      (q_p : ℂ) * ∑ k ∈ Finset.range (q_p + 1), kroneckerQuot q_p F k τ₀ * F τ₁ ^ k = 0 := by
    have h1 : Q.eval (F τ₁) + (P - Q).eval (F τ₁) = 0 := by
      rw [← Polynomial.eval_add, add_sub_cancel, hP_eval]
    have hQ_ev : Q.eval (F τ₁) = (F τ₁ - F τ₀ ^ q_p) * (F τ₁ ^ q_p - F τ₀) := by simp [Q]
    have hPQ_ev : (P - Q).eval (F τ₁) =
        (q_p : ℂ) * ∑ k ∈ Finset.range (q_p + 1), kroneckerQuot q_p F k τ₀ * F τ₁ ^ k := by
      rw [hPQ_eq]
      change Polynomial.evalRingHom (F τ₁) _ = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_assoc]
    rwa [hQ_ev, hPQ_ev] at h1
  have hle : ringClassFieldOf K m ≤ ringClassFieldOf K (m * q_p) :=
    ringClassFieldOf_le hK (dvd_mul_right m q_p)
  have hpsi_incl : ∀ a : ringClassFieldOf K m,
      RatExpr.psiRCF ψ (m * q_p) (IntermediateField.inclusion hle a) = RatExpr.psiRCF ψ m a :=
    fun _ ↦ rfl
  have hpsi_F₁ : RatExpr.psiRCF ψ (m * q_p)
      (heegnerValue hK ψ H (m * q_p) ((hF.baseChange ℚ).ratExpr Fact.out) hNmq c₁) = F τ₁ :=
    psi_heegnerValue hK ψ H (m * q_p) _ hNmq (Or.inr hdiscr) hnd' c₁ hτ₁
  have hpsi_F₀ : RatExpr.psiRCF ψ m
      (heegnerValue hK ψ H m ((hF.baseChange ℚ).ratExpr Fact.out) hNm c₀) = F τ₀ :=
    psi_heegnerValue hK ψ H m _ hNm (Or.inr hdiscr) hnd_m c₀ hτ₀
  have hpsi_G : ∀ k : ℕ, RatExpr.psiRCF ψ m
      (heegnerValue hK ψ H m
        (((isGamma0Fn_kroneckerQuot hN hq hqN hM hqM hF k).baseChange ℚ).ratExpr Fact.out)
        hNm c₀) = kroneckerQuot q_p F k τ₀ := fun k ↦
    psi_heegnerValue hK ψ H m _ hNm (Or.inr hdiscr) hnd_m c₀ hτ₀
  apply RatExpr.psiRCF_injective ψ (m * q_p)
  simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum,
    hpsi_incl, hpsi_F₁, hpsi_F₀, hpsi_G]
  exact hC_rel

private theorem eq_pow_of_kron_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} {n : ℕ} (hkron : (a - b ^ n) * (a ^ n - b) = 0) (ha : a ^ (n ^ 2) = a) :
    a = b ^ n := by
  rcases mul_eq_zero.mp hkron with h1 | h2
  · exact sub_eq_zero.mp h1
  · have hu : b = a ^ n := (sub_eq_zero.mp h2).symm
    rw [hu, ← pow_mul, ← sq, ha]

/-- Purely local reduction step from a global Kronecker relation in `K[f_top]` (`f_top = f_bot * q_p`)
to the residue-field Frobenius congruence `x̄₁ = x̄₀^{q_p}`. -/
private theorem residue_frob_cong_of_global_rel
    {K : Type} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2)
    (w : HeightOneSpectrum (𝓞 K))
    (q_p f_bot f_top : ℕ) [NeZero q_p] [NeZero f_bot] [NeZero f_top]
    (hq : q_p.Prime) (htop_eq : f_top = f_bot * q_p) (hq_bot : ¬ q_p ∣ f_bot)
    (hw : w.asIdeal = Ideal.span {(q_p : 𝓞 K)})
    [CharP 𝓀[w.adicCompletion K] q_p]
    (hsplit_bot : ∀ g : AbsoluteGaloisGroup (w.adicCompletion K),
      absoluteGaloisGroupMap (localization w) g ∈ (ringClassFieldOf K f_bot).fixingSubgroup)
    (hle_bt : ringClassFieldOf K f_bot ≤ ringClassFieldOf K f_top)
    {M : ℤ} (hqM : ¬ ((q_p : ℤ) ∣ M)) {e : ℕ}
    {x₁ : ringClassFieldOf K f_top} {x₀ : ringClassFieldOf K f_bot}
    {G : ℕ → ringClassFieldOf K f_bot}
    (hglob : (x₁ - IntermediateField.inclusion hle_bt x₀ ^ q_p) *
        (x₁ ^ q_p - IntermediateField.inclusion hle_bt x₀) +
      (q_p : ringClassFieldOf K f_top) *
        ∑ k ∈ Finset.range (q_p + 1), IntermediateField.inclusion hle_bt (G k) * x₁ ^ k = 0)
    (he_x₁ : IsIntegral ℤ ((M : ringClassFieldOf K f_top) ^ e * x₁)) :
    let Kw := w.adicCompletion K
    let F_loc := ringClassLocalField K w f_top
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
    ∀ (hx₁ : valuation F_loc (ringClassToLocal K w f_top x₁) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K w f_bot hsplit_bot x₀) ≤ 1),
      valuation F_loc (ringClassToLocal K w f_top (IntermediateField.inclusion hle_bt x₀)) ≤ 1 →
      (∀ k : ℕ, valuation F_loc
        (ringClassToLocal K w f_top (IntermediateField.inclusion hle_bt (G k))) ≤ 1) →
      residue 𝒪[F_loc] ⟨ringClassToLocal K w f_top x₁,
          ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F_loc]
          (residue 𝒪[Kw] ⟨ringClassSplitToLocal K w f_bot hsplit_bot x₀,
            ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ q_p := by
  intro Kw F_loc hx₁ hx₀ hx₀_F hG_val
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  have hchar_F : CharP 𝓀[F_loc] q_p :=
    (RingHom.charP_iff_charP (algebraMap 𝓀[Kw] 𝓀[F_loc]) q_p).mp inferInstance
  let ιF := ringClassToLocal K w f_top
  let ιKw := ringClassSplitToLocal K w f_bot hsplit_bot
  let incl_bt := IntermediateField.inclusion hle_bt
  let x₁O : 𝒪[F_loc] := ⟨ιF x₁, ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩
  let x₀O_Kw : 𝒪[Kw] := ⟨ιKw x₀, ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩
  let x₀O_F : 𝒪[F_loc] := ⟨ιF (incl_bt x₀), ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₀_F⟩
  let GO : ℕ → 𝒪[F_loc] := fun k ↦
    ⟨ιF (incl_bt (G k)), ((valuation F_loc).mem_valuationSubring_iff _).mpr (hG_val k)⟩
  have hrel_O : (x₁O - x₀O_F ^ q_p) * (x₁O ^ q_p - x₀O_F) +
      (q_p : 𝒪[F_loc]) * ∑ k ∈ Finset.range (q_p + 1), GO k * x₁O ^ k = 0 := by
    apply Subtype.ext
    let inc : 𝒪[F_loc] →+* F_loc := algebraMap 𝒪[F_loc] F_loc
    have hsum_inc : ∀ s : Finset ℕ,
        inc (∑ k ∈ s, GO k * x₁O ^ k) = ∑ k ∈ s, inc (GO k) * inc x₁O ^ k := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact inc.map_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, inc.map_add, inc.map_mul, inc.map_pow, ih]
    change inc ((x₁O - x₀O_F ^ q_p) * (x₁O ^ q_p - x₀O_F) +
        (q_p : 𝒪[F_loc]) * ∑ k ∈ Finset.range (q_p + 1), GO k * x₁O ^ k) = inc 0
    rw [inc.map_zero, inc.map_add, inc.map_mul, inc.map_mul, inc.map_sub, inc.map_sub,
      inc.map_pow, inc.map_pow, map_natCast, hsum_inc]
    have h := congrArg ιF.toRingHom hglob
    rw [ιF.toRingHom.map_zero, ιF.toRingHom.map_add, ιF.toRingHom.map_mul, ιF.toRingHom.map_mul,
      ιF.toRingHom.map_sub, ιF.toRingHom.map_sub, ιF.toRingHom.map_pow, ιF.toRingHom.map_pow,
      map_natCast, map_sum] at h
    have hsum_ι :
        ∑ k ∈ Finset.range (q_p + 1), ιF.toRingHom (incl_bt (G k) * x₁ ^ k) =
        ∑ k ∈ Finset.range (q_p + 1), inc (GO k) * inc x₁O ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [ιF.toRingHom.map_mul, ιF.toRingHom.map_pow]; rfl
    rw [hsum_ι] at h
    exact h
  have hx₀O_eq : x₀O_F = algebraMap 𝒪[Kw] 𝒪[F_loc] x₀O_Kw :=
    Subtype.ext (ringClassToLocal_inclusion K w f_bot f_top hle_bt hsplit_bot x₀)
  have hx₀_res : residue 𝒪[F_loc] x₀O_F =
      algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) := by
    rw [hx₀O_eq, ← ResidueField.algebraMap_residue]
  have hq_res : residue 𝒪[F_loc] (q_p : 𝒪[F_loc]) = 0 := by
    rw [map_natCast, CharP.cast_eq_zero]
  have hkron : (residue 𝒪[F_loc] x₁O - (algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw)) ^ q_p) *
      ((residue 𝒪[F_loc] x₁O) ^ q_p - algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw)) = 0 := by
    let res := residue 𝒪[F_loc]
    have h := congrArg res hrel_O
    rw [res.map_zero, res.map_add, res.map_mul, res.map_mul, res.map_sub, res.map_sub,
      res.map_pow, res.map_pow] at h
    change (residue 𝒪[F_loc] x₁O - residue 𝒪[F_loc] x₀O_F ^ q_p) *
        (residue 𝒪[F_loc] x₁O ^ q_p - residue 𝒪[F_loc] x₀O_F) +
      residue 𝒪[F_loc] (q_p : 𝒪[F_loc]) * residue 𝒪[F_loc] _ = 0 at h
    rw [hq_res, zero_mul, add_zero, hx₀_res] at h
    exact h
  have hx₁_sq : (residue 𝒪[F_loc] x₁O) ^ (q_p ^ 2) = residue 𝒪[F_loc] x₁O :=
    ringClassToLocal_residue_pow_sq_of_pow_mul_int hK f_bot q_p f_top htop_eq hq hq_bot
      w hw hqM he_x₁ hx₁
  exact eq_pow_of_kron_mul_eq_zero hkron hx₁_sq

open scoped Classical in
/-- **Coordinatewise Frobenius congruence for an arbitrary Heegner pair `(m, c₀) → (m * q_p, c₁)`
inside an extension `K[f_bot] ⊆ K[f_top]` (`f_top = f_bot * q_p`, `m ∣ f_bot`, `q_p ∤ f_bot`)**. -/
theorem heegnerValue_frob_cong_at_pair_in_ext
    {N : ℕ} [Fact N.Prime] [NeZero N] {M : ℤ} (hM : M ≠ 0)
    {F : ℍ → ℂ} (hF : IsGamma0Fn N (AwayInt M) F)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    {W : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime] {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))}
    (q : KolyvaginPlaceAway K W p B₁)
    (m f_bot f_top : ℕ) [NeZero m] [NeZero f_bot] [NeZero f_top]
    (hm_dvd : m ∣ f_bot) (htop_eq : f_top = f_bot * kolyvaginPrime K W p B₁ q)
    (hq_bot : ¬ kolyvaginPrime K W p B₁ q ∣ f_bot)
    (hNm : ¬ N ∣ m) (hNmq : ¬ N ∣ m * kolyvaginPrime K W p B₁ q)
    (hnd_m : H.cls hK m hNm ≠ H.cls' hK m hNm)
    (hqM : ¬ ((kolyvaginPrime K W p B₁ q : ℤ) ∣ M))
    (c₀ : Pic (intAddMulOrder K m))
    (c₁ : Pic (intAddMulOrder K (m * kolyvaginPrime K W p B₁ q)))
    {τ₀ : ℍ} (hτ₀ : IsHeegnerPoint hK ψ H m hNm c₀ τ₀)
    {B : FixedDetMatrix (Fin 2) ℤ ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ)}
    (hB : B ∈ primitiveReps ((kolyvaginPrime K W p B₁ q : ℕ) : ℤ))
    (hτ₁ : IsHeegnerPoint hK ψ H (m * kolyvaginPrime K W p B₁ q) hNmq c₁
      (toGLReal (natCast_int_ne_zero (kolyvaginPrime K W p B₁ q)) B • τ₀))
    (hsplit_bot : ∀ g : AbsoluteGaloisGroup (q.1.w.adicCompletion K),
      absoluteGaloisGroupMap (localization q.1.w) g ∈ (ringClassFieldOf K f_bot).fixingSubgroup)
    (γ_top : AbelianGal K (ringClassFieldOf K f_top)) :
    let q_p := kolyvaginPrime K W p B₁ q
    let hle_bot : ringClassFieldOf K m ≤ ringClassFieldOf K f_bot := ringClassFieldOf_le hK hm_dvd
    let hle_top : ringClassFieldOf K (m * q_p) ≤ ringClassFieldOf K f_top :=
      ringClassFieldOf_le hK (htop_eq ▸ Nat.mul_dvd_mul_right hm_dvd q_p)
    let hle_bt : ringClassFieldOf K f_bot ≤ ringClassFieldOf K f_top :=
      ringClassFieldOf_le hK (htop_eq ▸ dvd_mul_right f_bot q_p)
    let Kw := q.1.w.adicCompletion K
    let F_loc := ringClassLocalField K q.1.w f_top
    letI := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
    haveI := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
    let x₁ := γ_top.val (IntermediateField.inclusion hle_top
      (heegnerValue hK ψ H (m * q_p) ((hF.baseChange ℚ).ratExpr Fact.out) hNmq c₁))
    let x₀ := (abelianGalProj hle_bt γ_top).val (IntermediateField.inclusion hle_bot
      (heegnerValue hK ψ H m ((hF.baseChange ℚ).ratExpr Fact.out) hNm c₀))
    ∃ (hx₁ : valuation F_loc (ringClassToLocal K q.1.w f_top x₁) ≤ 1)
      (hx₀ : valuation Kw (ringClassSplitToLocal K q.1.w f_bot hsplit_bot x₀) ≤ 1),
      residue 𝒪[F_loc] ⟨ringClassToLocal K q.1.w f_top x₁,
          ((valuation F_loc).mem_valuationSubring_iff _).mpr hx₁⟩ =
        algebraMap 𝓀[Kw] 𝓀[F_loc]
          (residue 𝒪[Kw] ⟨ringClassSplitToLocal K q.1.w f_bot hsplit_bot x₀,
            ((valuation Kw).mem_valuationSubring_iff _).mpr hx₀⟩) ^ q_p := by
  dsimp only
  set q_p := kolyvaginPrime K W p B₁ q
  have hN : N.Prime := Fact.out
  have hq : q_p.Prime := kolyvaginPrime_prime q
  have : Fact q_p.Prime := ⟨hq⟩
  have : NeZero q_p := ⟨hq.ne_zero⟩
  have hinert : (Ideal.span {(q_p : 𝓞 K)}).IsPrime := by
    rw [← kolyvaginPlace_asIdeal_eq hK q]; exact q.1.w.isPrime
  have hqN : q_p ≠ N := fun h ↦ H.not_isPrime_span hK (h ▸ hinert)
  have hnd_mq : H.cls hK (m * q_p) hNmq ≠ H.cls' hK (m * q_p) hNmq :=
    cls_ne_cls'_mul hK H m hNm hNmq hnd_m
  have hle_m : ringClassFieldOf K m ≤ ringClassFieldOf K (m * q_p) :=
    ringClassFieldOf_le hK (dvd_mul_right m q_p)
  have hle_bot : ringClassFieldOf K m ≤ ringClassFieldOf K f_bot := ringClassFieldOf_le hK hm_dvd
  have hle_top : ringClassFieldOf K (m * q_p) ≤ ringClassFieldOf K f_top :=
    ringClassFieldOf_le hK (htop_eq ▸ Nat.mul_dvd_mul_right hm_dvd q_p)
  have hle_bt : ringClassFieldOf K f_bot ≤ ringClassFieldOf K f_top :=
    ringClassFieldOf_le hK (htop_eq ▸ dvd_mul_right f_bot q_p)
  let incl_m := IntermediateField.inclusion hle_m
  let incl_bot := IntermediateField.inclusion hle_bot
  let incl_top := IntermediateField.inclusion hle_top
  let incl_bt := IntermediateField.inclusion hle_bt
  let Kw := q.1.w.adicCompletion K
  let F_loc := ringClassLocalField K q.1.w f_top
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  let ιF := ringClassToLocal K q.1.w f_top
  let ιKw := ringClassSplitToLocal K q.1.w f_bot hsplit_bot
  let _ := q.1.w.finitePadicExtension
  have hunder_w : q.1.w.under (𝓞 ℚ) = q.1.v :=
    HeightOneSpectrum.ext (Ideal.LiesOver.over (p := q.1.v.asIdeal) (P := q.1.w.asIdeal)).symm
  have hchar_Kw : CharP 𝓀[Kw] q_p := by
    have h := charP_residueField Kw (Rat.HeightOneSpectrum.primesEquiv (q.1.w.under (𝓞 ℚ)) : ℕ)
    rw [hunder_w] at h; exact h
  have hchar_F : CharP 𝓀[F_loc] q_p :=
    (RingHom.charP_iff_charP (algebraMap 𝓀[Kw] 𝓀[F_loc]) q_p).mp hchar_Kw
  set F₁_base := heegnerValue hK ψ H (m * q_p) ((hF.baseChange ℚ).ratExpr Fact.out) hNmq c₁
  set F₀_base := heegnerValue hK ψ H m ((hF.baseChange ℚ).ratExpr Fact.out) hNm c₀
  set G_base : ℕ → ringClassFieldOf K m := fun k ↦
    heegnerValue hK ψ H m
      (((isGamma0Fn_kroneckerQuot hN hq hqN hM hqM hF k).baseChange ℚ).ratExpr Fact.out) hNm c₀
  set γ_bot := abelianGalProj hle_bt γ_top
  set x₁ := γ_top.val (incl_top F₁_base)
  set x₀ := γ_bot.val (incl_bot F₀_base)
  have hx₁ : valuation F_loc (ιF x₁) ≤ 1 :=
    valuation_heegnerValue_le_one hM hF hK ψ H (m * q_p) hNmq (Or.inr hdiscr) hnd_mq c₁ hqM
      ((ιF.toRingHom.comp γ_top.val.toRingHom).comp incl_top.toRingHom)
  have hx₀ : valuation Kw (ιKw x₀) ≤ 1 :=
    valuation_heegnerValue_le_one hM hF hK ψ H m hNm (Or.inr hdiscr) hnd_m c₀ hqM
      ((ιKw.toRingHom.comp γ_bot.val.toRingHom).comp incl_bot.toRingHom)
  have hG_val : ∀ k : ℕ,
      valuation F_loc (ιF (incl_bt (γ_bot.val (incl_bot (G_base k))))) ≤ 1 := fun k ↦
    valuation_heegnerValue_le_one hM (isGamma0Fn_kroneckerQuot hN hq hqN hM hqM hF k)
      hK ψ H m hNm (Or.inr hdiscr) hnd_m c₀ hqM
      (((ιF.toRingHom.comp incl_bt.toRingHom).comp γ_bot.val.toRingHom).comp incl_bot.toRingHom)
  have hx₀_F_val : valuation F_loc (ιF (incl_bt x₀)) ≤ 1 :=
    valuation_heegnerValue_le_one hM hF hK ψ H m hNm (Or.inr hdiscr) hnd_m c₀ hqM
      (((ιF.toRingHom.comp incl_bt.toRingHom).comp γ_bot.val.toRingHom).comp incl_bot.toRingHom)
  have hglob := kronecker_global_rel_at_pair hM hqN hqM hF hK ψ H m hNm hNmq hdiscr hnd_m
    c₀ c₁ hτ₀ hB hτ₁
  dsimp only at hglob
  have hincl_comm : ∀ a : ringClassFieldOf K m, incl_top (incl_m a) = incl_bt (incl_bot a) :=
    fun _ ↦ rfl
  have hγ_incl : ∀ a : ringClassFieldOf K f_bot,
      γ_top.val (incl_bt a) = incl_bt (γ_bot.val a) :=
    fun a ↦ (AlgHom.restrictNormalHom_commutes incl_bt γ_top.val a).symm
  have hglob_γ : (x₁ - incl_bt x₀ ^ q_p) * (x₁ ^ q_p - incl_bt x₀) +
      (q_p : ringClassFieldOf K f_top) *
        ∑ k ∈ Finset.range (q_p + 1), incl_bt (γ_bot.val (incl_bot (G_base k))) * x₁ ^ k = 0 := by
    have h := congrArg (γ_top.val.toRingHom.comp incl_top.toRingHom) hglob
    simp only [RingHom.comp_apply, map_zero, map_add, map_mul, map_sub, map_pow, map_natCast,
      map_sum] at h
    change (γ_top.val (incl_top F₁_base) - γ_top.val (incl_top (incl_m F₀_base)) ^ q_p) *
        (γ_top.val (incl_top F₁_base) ^ q_p - γ_top.val (incl_top (incl_m F₀_base))) +
      (q_p : ringClassFieldOf K f_top) *
        ∑ k ∈ Finset.range (q_p + 1),
          γ_top.val (incl_top (incl_m (G_base k))) * γ_top.val (incl_top F₁_base) ^ k = 0 at h
    simpa only [hincl_comm, hγ_incl] using h
  obtain ⟨e, he_base⟩ :=
    exists_pow_mul_isIntegral_int_heegnerValue hM hF hK ψ H (m * q_p) hNmq (Or.inr hdiscr) hnd_mq c₁
  have he_x₁ : IsIntegral ℤ ((M : ringClassFieldOf K f_top) ^ e * x₁) := by
    have h := he_base.map (γ_top.val.toRingHom.comp incl_top.toRingHom).toIntAlgHom
    have heq : (γ_top.val.toRingHom.comp incl_top.toRingHom).toIntAlgHom
        ((M : ringClassFieldOf K (m * q_p)) ^ e * F₁_base) =
        (M : ringClassFieldOf K f_top) ^ e * x₁ := by
      change γ_top.val (incl_top ((M : ringClassFieldOf K (m * q_p)) ^ e * F₁_base)) = _
      rw [map_mul, map_mul, map_pow, map_pow, map_intCast, map_intCast]
    exact heq ▸ h
  exact ⟨hx₁, hx₀,
    residue_frob_cong_of_global_rel hK q.1.w q_p f_bot f_top hq htop_eq hq_bot
      (kolyvaginPlace_asIdeal_eq hK q) hsplit_bot hle_bt hqM hglob_γ he_x₁ hx₁ hx₀ hx₀_F_val hG_val⟩

end TauTrack.HeegnerDenom
