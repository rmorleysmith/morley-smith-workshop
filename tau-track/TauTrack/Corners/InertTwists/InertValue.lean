/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.InertStep

/-!
# Kronecker congruence at a fresh inert prime

Adapt HeegnerBridge.Congruence.FrobCong.heegnerValue_frob_cong to
an arbitrary lower conductor. Either root of the Kronecker relation
gives the same residue since the r-power map squares to the identity
on the upper CM value.
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder TauTrack.HeegnerBridge TauTrack.Kolyvagin
open NumberField IsDedekindDomain
open scoped NumberField Classical

noncomputable section

namespace TauTrack.Corners.InertTwists

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open scoped MatrixGroups Manifold
open IsLocalRing ValuativeRel TauTrack.HeegnerBridge.Congruence TauTrack.HeegnerDenom
open scoped AdicCompletionExtension ValuativeRel

namespace InertStep

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {W : WeierstrassCurve ℚ} {p f g : ℕ} [Fact p.Prime] [NeZero f] [NeZero g]
  (a : InertStep K W p f g) (γ : AbelianGal K (ringClassFieldOf K g))
variable [IsTotallyComplex K] {N : ℕ} [Fact N.Prime] [NeZero N]
  (hd : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
  (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
  (hN1 : ¬ N ∣ 1) (hnd1 : H.cls a.hK 1 hN1 ≠ H.cls' a.hK 1 hN1)
  (hf : ¬ N ∣ f) (hg : ¬ N ∣ g)

include hd hnd1 in
theorem value {M : ℤ} (hM : M ≠ 0) {F : ℍ → ℂ} (hF : IsGamma0Fn N (AwayInt M) F)
    (hℓM : ¬ (a.r : ℤ) ∣ M) :
    a.Pair γ (heegnerValue a.hK ψ H g ((hF.baseChange ℚ).ratExpr Fact.out) hg 1)
      (heegnerValue a.hK ψ H f ((hF.baseChange ℚ).ratExpr Fact.out) hf 1) := by
  let ℓ := a.r
  have hN : N.Prime := Fact.out
  have hℓ : ℓ.Prime := (Rat.HeightOneSpectrum.primesEquiv a.u.v).2
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hℓf : ¬ ℓ ∣ f := a.hr
  have hf_eq : g = f * ℓ := a.he
  have hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime := a.hw ▸ a.u.w.isPrime
  have hℓN : ℓ ≠ N := fun h ↦ H.not_isPrime_span a.hK (h ▸ hinert)
  have hNf := hf
  have hNfs := hg
  have hdiscr := hd
  have hnd := cls_ne_cls'_of_one a.hK H hN1 hnd1 f hf
  have hnd_s := cls_ne_cls'_of_one a.hK H hN1 hnd1 g hg
  have hle := a.le
  let incl := IntermediateField.inclusion hle
  let Kw := a.u.w.adicCompletion K
  let F_loc := ringClassLocalField K a.u.w g
  let _ := finiteIntermediateFieldValuativeRel Kw (AlgebraicClosure Kw) F_loc
  have _ := finiteIntermediateField_valuativeExtension Kw (AlgebraicClosure Kw) F_loc
  let hsplit := a.split
  let ιF := ringClassToLocal K a.u.w g
  let ιKw := ringClassSplitToLocal K a.u.w f hsplit
  have hchar_Kw : CharP 𝓀[Kw] ℓ := a.char
  have hchar_F : CharP 𝓀[F_loc] ℓ :=
    (RingHom.charP_iff_charP (algebraMap 𝓀[Kw] 𝓀[F_loc]) ℓ).mp a.char
  -- Valuation bounds via `valuation_heegnerValue_le_one`.
  set F₁_base := heegnerValue a.hK ψ H g ((hF.baseChange ℚ).ratExpr Fact.out) hNfs 1
  set F₀_base := heegnerValue a.hK ψ H f ((hF.baseChange ℚ).ratExpr Fact.out) hNf 1
  set G_base : ℕ → ringClassFieldOf K f := fun k ↦
    heegnerValue a.hK ψ H f
      (((isGamma0Fn_kroneckerQuot hN hℓ hℓN hM hℓM hF k).baseChange ℚ).ratExpr Fact.out) hNf 1
  set x₁ := γ.val F₁_base
  set x₀ := (abelianGalProj hle γ).val F₀_base
  have hx₁ : valuation F_loc (ιF x₁) ≤ 1 :=
    valuation_heegnerValue_le_one hM hF a.hK ψ H g hNfs (Or.inr hdiscr) hnd_s 1 hℓM
      (ιF.toRingHom.comp γ.val.toRingHom)
  have hx₀ : valuation Kw (ιKw x₀) ≤ 1 :=
    valuation_heegnerValue_le_one hM hF a.hK ψ H f hNf (Or.inr hdiscr) hnd 1 hℓM
      (ιKw.toRingHom.comp (abelianGalProj hle γ).val.toRingHom)
  have hG_val : ∀ k : ℕ,
      valuation F_loc (ιF (incl ((abelianGalProj hle γ).val (G_base k)))) ≤ 1 := fun k ↦
    valuation_heegnerValue_le_one hM (isGamma0Fn_kroneckerQuot hN hℓ hℓN hM hℓM hF k)
      a.hK ψ H f hNf (Or.inr hdiscr) hnd 1 hℓM
      ((ιF.toRingHom.comp incl.toRingHom).comp (abelianGalProj hle γ).val.toRingHom)
  have hx₀_F_val : valuation F_loc (ιF (incl x₀)) ≤ 1 :=
    valuation_heegnerValue_le_one hM hF a.hK ψ H f hNf (Or.inr hdiscr) hnd 1 hℓM
      ((ιF.toRingHom.comp incl.toRingHom).comp (abelianGalProj hle γ).val.toRingHom)
  refine FrobPair.of_bounds (i := a.i γ) (j := a.j γ) hx₁ hx₀ ?_
  -- Transport global Kronecker relation by `γ.val` and `ιF`.
  have hglob := kronecker_global_rel_one hM hℓN hℓM hF a.hK ψ H f g hf_eq hℓf hinert hNf hNfs
    hdiscr hnd
  dsimp only at hglob
  have hγ_incl : ∀ a : ringClassFieldOf K f,
      γ.val (incl a) = incl ((abelianGalProj hle γ).val a) :=
    fun a ↦ (AlgHom.restrictNormalHom_commutes incl γ.val a).symm
  have hglob_γ : (x₁ - incl x₀ ^ ℓ) * (x₁ ^ ℓ - incl x₀) +
      (ℓ : ringClassFieldOf K g) *
        ∑ k ∈ Finset.range (ℓ + 1), incl ((abelianGalProj hle γ).val (G_base k)) * x₁ ^ k = 0 := by
    have h := congrArg γ.val.toRingHom hglob
    simp only [map_zero, map_add, map_mul, map_sub, map_pow, map_natCast, map_sum] at h
    change (γ.val F₁_base - γ.val (incl F₀_base) ^ ℓ) * (γ.val F₁_base ^ ℓ - γ.val (incl F₀_base)) +
        (ℓ : ringClassFieldOf K g) *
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
    Subtype.ext (ringClassToLocal_inclusion K a.u.w f g hle hsplit x₀)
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
    exists_pow_mul_isIntegral_int_heegnerValue hM hF a.hK ψ H g hNfs (Or.inr hdiscr) hnd_s 1
  have he_x₁ : IsIntegral ℤ ((M : ringClassFieldOf K g) ^ e * x₁) := by
    have h := he_base.map γ.val.toRingHom.toIntAlgHom
    have heq : γ.val.toRingHom.toIntAlgHom ((M : ringClassFieldOf K g) ^ e * F₁_base) =
        (M : ringClassFieldOf K g) ^ e * x₁ := by
      change γ.val ((M : ringClassFieldOf K g) ^ e * F₁_base) = _
      rw [map_mul, map_pow, map_intCast]
    exact heq ▸ h
  have hx₁_sq : (residue 𝒪[F_loc] x₁O) ^ (ℓ ^ 2) = residue 𝒪[F_loc] x₁O :=
    ringClassToLocal_residue_pow_sq_of_pow_mul_int a.hK f ℓ g hf_eq hℓ hℓf a.u.w
      a.hw hℓM he_x₁ hx₁
  rcases mul_eq_zero.mp hkron with h1 | h2
  · exact sub_eq_zero.mp h1
  · have hu : algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) = (residue 𝒪[F_loc] x₁O) ^ ℓ :=
      (sub_eq_zero.mp h2).symm
    change residue 𝒪[F_loc] x₁O = algebraMap 𝓀[Kw] 𝓀[F_loc] (residue 𝒪[Kw] x₀O_Kw) ^ ℓ
    rw [hu, ← pow_mul, ← sq, hx₁_sq]

end InertStep

end TauTrack.Corners.InertTwists
