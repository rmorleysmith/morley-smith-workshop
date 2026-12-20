/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.HeckeBezout
public import TauTrack.HeegnerBridge.Congruence.HeckeKronecker

/-!
# Global nonvanishing of `D.dVal` at large ring-class conductors

For ANY `DenomBridge N W` admitting a `HeckeBezout ℓ` certificate (or indeed any non-identically-zero
`d ∈ IsGamma0Fn N ℚ`):

1. `exists_nonzero_poly_j_of_d_zero_aux` / `exists_nonzero_poly_j_of_d_zero`: using the monic
   polynomial relation of `d` over `ℚ[j]` (`HeckeKronecker.exists_monic_poly_j_eval_eq_zero`) and
   the identity theorem on the connected open half-plane `{z : ℂ | 0 < z.im}`, there exists a
   nonzero polynomial `P₀ ∈ ℚ[X]` vanishing at `j(τ)` whenever `D.d τ = 0`.
2. `dVal_ne_zero_of_pic_gt`: at every conductor `f` with `P₀.natDegree < |Pic(O_f)|`, the Galois
   conjugates of `j(c)` over `K` yield `|Pic(O_f)|` distinct roots of `P₀` if `D.dVal c = 0`, a
   contradiction. Hence `D.dVal c ≠ 0` globally in characteristic `0` for every class `c ∈ Pic(O_f)`.
-/

@[expose] public section

open Polynomial UpperHalfPlane CongruenceSubgroup NumberField
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence
open scoped MatrixGroups Manifold NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

private theorem analyticAt_aeval_comp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (P : ℚ[X]) :
    AnalyticAt ℂ (fun w ↦ Polynomial.aeval (f w) P) z := by
  have heq : (fun w ↦ Polynomial.aeval (f w) P) =
      fun w ↦ ∑ i ∈ Finset.range (P.natDegree + 1), (algebraMap ℚ ℂ (P.coeff i)) * f w ^ i := by
    funext w
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  rw [heq]
  refine Finset.analyticAt_fun_sum (Finset.range (P.natDegree + 1)) fun i _ ↦ ?_
  exact analyticAt_const.mul (hf.pow i)

private theorem eq_zero_of_analyticOnNhd_uhp {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.im}) {τ₀ : ℍ} (hnhds : g =ᶠ[nhds (τ₀ : ℂ)] 0)
    (τ : ℍ) : g (τ : ℂ) = 0 :=
  hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_halfSpace_im_gt 0).isPreconnected
    τ₀.im_pos hnhds τ.im_pos

/-- Any non-identically-zero `d ∈ IsGamma0Fn N ℚ` admits a nonzero polynomial `P₀ ∈ ℚ[X]`
vanishing at `j(τ)` whenever `d(τ) = 0`. -/
theorem exists_nonzero_poly_j_of_d_zero_aux {N : ℕ} [Fact N.Prime] [NeZero N]
    {d : ℍ → ℂ} (hd : IsGamma0Fn N ℚ d) (hne : ∃ τ : ℍ, d τ ≠ 0) :
    ∃ P₀ : ℚ[X], P₀ ≠ 0 ∧ ∀ τ : ℍ, d τ = 0 → Polynomial.aeval (j τ) P₀ = 0 := by
  obtain ⟨P, hP⟩ := exists_monic_poly_j_eval_eq_zero (Fact.out : N.Prime) hd
  have hex_nz : ∃ k : Fin (N + 1), P k ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨τ₀, hτ₀⟩ := hne
    have h0 := hP τ₀
    simp only [hall, map_zero, zero_mul, Finset.sum_const_zero, add_zero] at h0
    exact hτ₀ (eq_zero_of_pow_eq_zero h0)
  classical
  let S : Finset ℕ := Finset.univ.image (fun k : Fin (N + 1) ↦ (k : ℕ)) |>.filter
    (fun n ↦ ∃ h : n < N + 1, P ⟨n, h⟩ ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hex_nz
    exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, k.2, hk⟩⟩
  let k₀ : ℕ := S.min' hS_ne
  have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨hk₀_lt, hPk₀_ne⟩ := (Finset.mem_filter.mp hk₀_mem).2
  have hP_lt_zero : ∀ r : Fin (N + 1), (r : ℕ) < k₀ → P r = 0 := by
    intro r hr
    by_contra hr_ne
    have hr_mem : (r : ℕ) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩, r.2, hr_ne⟩
    exact absurd (Finset.min'_le S (r : ℕ) hr_mem) (not_le.mpr hr)
  let g : ℂ → ℂ := fun z ↦
    d (ofComplex z) ^ (N + 1 - k₀) +
      ∑ r : Fin (N + 1),
        if h : k₀ ≤ (r : ℕ) then
          Polynomial.aeval (j (ofComplex z)) (P r) * d (ofComplex z) ^ ((r : ℕ) - k₀)
        else 0
  have hmul_eq : ∀ τ : ℍ, d τ ^ k₀ * g (τ : ℂ) = 0 := fun τ ↦ by
    have h1 := hP τ
    have hsum : d τ ^ k₀ * ∑ r : Fin (N + 1),
        (if h : k₀ ≤ (r : ℕ) then Polynomial.aeval (j τ) (P r) * d τ ^ ((r : ℕ) - k₀) else 0) =
        ∑ r : Fin (N + 1), Polynomial.aeval (j τ) (P r) * d τ ^ (r : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hr]
      · rw [mul_zero, hP_lt_zero r (not_le.mp hr), map_zero, zero_mul]
    simp only [g, ofComplex_apply, mul_add, ← pow_add, Nat.add_sub_cancel' (le_of_lt hk₀_lt), hsum]
    exact h1
  have hU_open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd_an : AnalyticOnNhd ℂ (d ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp hd.mdiff).analyticOnNhd hU_open
  have hj_an : AnalyticOnNhd ℂ (j ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp (isGamma0Fn_j N).mdiff).analyticOnNhd hU_open
  have hg_an : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.im} := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun w ↦ d (ofComplex w) ^ (N + 1 - k₀)) z :=
      (hd_an z hz).pow (N + 1 - k₀)
    have h2 : AnalyticAt ℂ (fun w ↦ ∑ r : Fin (N + 1),
        if h : k₀ ≤ (r : ℕ) then
          Polynomial.aeval (j (ofComplex w)) (P r) * d (ofComplex w) ^ ((r : ℕ) - k₀)
        else 0) z := by
      refine Finset.analyticAt_fun_sum Finset.univ fun r _ ↦ ?_
      split_ifs with hr
      · exact (analyticAt_aeval_comp (hj_an z hz) (P r)).mul ((hd_an z hz).pow _)
      · exact analyticAt_const
    exact h1.add h2
  obtain ⟨τ₀, hτ₀⟩ := hne
  have hg_nhds : g =ᶠ[nhds (τ₀ : ℂ)] 0 := by
    have hd_cont : ContinuousAt (d ∘ ofComplex) (τ₀ : ℂ) := (hd_an (τ₀ : ℂ) τ₀.im_pos).continuousAt
    have hU_nhds : ∀ᶠ z in nhds (τ₀ : ℂ), 0 < z.im := hU_open.mem_nhds τ₀.im_pos
    have hd_nhds : ∀ᶠ z in nhds (τ₀ : ℂ), d (ofComplex z) ≠ 0 :=
      hd_cont.eventually_ne (by simpa using hτ₀)
    filter_upwards [hU_nhds, hd_nhds] with z hz hdz
    have h := hmul_eq ⟨z, hz⟩
    have hof : ofComplex z = ⟨z, hz⟩ := ofComplex_apply_of_im_pos hz
    have hdz' : d ⟨z, hz⟩ ≠ 0 := hof ▸ hdz
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero k₀ hdz')
  have hg_zero : ∀ τ : ℍ, g (τ : ℂ) = 0 := eq_zero_of_analyticOnNhd_uhp hg_an hg_nhds
  refine ⟨P ⟨k₀, hk₀_lt⟩, hPk₀_ne, fun τ hd0 ↦ ?_⟩
  have h0 := hg_zero τ
  simp only [g, ofComplex_apply, hd0, zero_pow (Nat.sub_ne_zero_of_lt hk₀_lt), zero_add] at h0
  rw [Finset.sum_eq_single ⟨k₀, hk₀_lt⟩] at h0
  · simpa using h0
  · intro r _ hr
    split_ifs with hle
    · have hgt : 0 < (r : ℕ) - k₀ := by
        have hne_val : (r : ℕ) ≠ k₀ := fun heq ↦ hr (Fin.ext heq)
        omega
      rw [zero_pow hgt.ne', mul_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For ANY `DenomBridge N W` with a `HeckeBezout ℓ` certificate, `D.d` is not identically zero,
so there is a nonzero polynomial `P₀ ∈ ℚ[X]` vanishing at `j(τ)` whenever `D.d τ = 0`. -/
theorem exists_nonzero_poly_j_of_d_zero {N ℓ : ℕ} [Fact N.Prime] [NeZero N] [NeZero ℓ]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : DenomBridge N W} (hb : D.HeckeBezout ℓ) :
    ∃ P₀ : ℚ[X], P₀ ≠ 0 ∧ ∀ τ : ℍ, D.d τ = 0 → Polynomial.aeval (j τ) P₀ = 0 := by
  refine exists_nonzero_poly_j_of_d_zero_aux D.hd ?_
  by_contra hall
  push Not at hall
  have hbez := hb.bezout UpperHalfPlane.I
  have hprod : ∏ A ∈ primitiveReps (ℓ : ℤ),
      D.d (toGLReal (Nat.cast_ne_zero.mpr hb.hℓ.ne_zero) A • UpperHalfPlane.I) = 0 := by
    obtain ⟨A, hA⟩ : (primitiveReps (ℓ : ℤ)).Nonempty := by
      have hcard := card_primitiveReps hb.hℓ
      exact Finset.card_pos.mp (by omega)
    exact Finset.prod_eq_zero hA (hall _)
  rw [hall UpperHalfPlane.I, hprod, mul_zero, mul_zero, add_zero] at hbez
  exact hb.hm (Rat.cast_eq_zero.mp hbez.symm)

/-- **Global nonvanishing of `D.dVal` at large conductors**: if `P₀ ∈ ℚ[X]` is nonzero and vanishes
at `j(τ)` whenever `D.d τ = 0`, then `D.dVal c ≠ 0` for every class `c ∈ Pic(O_f)` whenever
`P₀.natDegree < Nat.card (Pic (intAddMulOrder K f))`. -/
theorem dVal_ne_zero_of_pic_gt {N : ℕ} [Fact N.Prime] [NeZero N]
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (D : DenomBridge N W)
    {P₀ : ℚ[X]} (hP₀ : P₀ ≠ 0) (hP₀_zero : ∀ τ : ℍ, D.d τ = 0 → Polynomial.aeval (j τ) P₀ = 0)
    {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf)
    (hcard : P₀.natDegree < Nat.card (Pic (intAddMulOrder K f)))
    (c : Pic (intAddMulOrder K f)) :
    D.dVal hK ψ H f hNf c ≠ 0 := by
  classical
  intro hd0
  have hτ := heegnerTau_spec hK ψ H f hNf c
  have hdC : D.d (heegnerTau hK ψ H f hNf c) = 0 := by
    rw [← D.psi_dVal hK ψ H f hNf hunit hnd c hτ, hd0, map_zero]
  have hrootC : Polynomial.aeval (jPic K hK ψ f c) P₀ = 0 := by
    rw [← hτ.1]; exact hP₀_zero _ hdC
  have hrootL : (P₀.map (algebraMap ℚ (ringClassFieldOf K f))).eval (jRCF K hK ψ f c) = 0 := by
    apply RatExpr.psiRCF_injective ψ f
    rw [map_zero, Polynomial.eval_map, ← Polynomial.aeval_def, RatExpr.map_aeval, RatExpr.psiRCF_jRCF]
    exact hrootC
  let P_L : (ringClassFieldOf K f)[X] := P₀.map (algebraMap ℚ (ringClassFieldOf K f))
  have hPL_ne : P_L ≠ 0 := by
    intro h0
    exact hP₀ (Polynomial.map_injective _ (algebraMap ℚ (ringClassFieldOf K f)).injective
      (by simpa [P_L] using h0))
  let _ : Fintype (Pic (intAddMulOrder K f)) := Fintype.ofFinite _
  have hall_roots : ∀ g : Pic (intAddMulOrder K f),
      jRCF K hK ψ f (RatExpr.star hK ψ f g c) ∈ P_L.roots.toFinset := fun g ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPL_ne, Polynomial.IsRoot]
    have hmap := congrArg (ringClassArtinEquiv (intAddMulOrder K f) g) hrootL
    rw [map_zero] at hmap
    have hcomm : (ringClassArtinEquiv (intAddMulOrder K f) g)
        (P_L.eval (jRCF K hK ψ f c)) =
        P_L.eval (ringClassArtinEquiv (intAddMulOrder K f) g (jRCF K hK ψ f c)) := by
      have h1 : P_L.eval (jRCF K hK ψ f c) = Polynomial.aeval (jRCF K hK ψ f c) P₀ := by
        simp [P_L, Polynomial.eval_map, Polynomial.aeval_def]
      rw [h1]
      have h2 := RatExpr.map_aeval
        (φ := (ringClassArtinEquiv (intAddMulOrder K f) g).toRingHom) (jRCF K hK ψ f c) P₀
      simpa [P_L, Polynomial.eval_map, Polynomial.aeval_def] using h2
    rw [hcomm, RatExpr.artin_jRCF] at hmap
    exact hmap
  have hstar_inj : Function.Injective (fun g : Pic (intAddMulOrder K f) ↦
      jRCF K hK ψ f (RatExpr.star hK ψ f g c)) := by
    intro g₁ g₂ h
    dsimp only at h
    have hj : jPic K hK ψ f (RatExpr.star hK ψ f g₁ c) =
        jPic K hK ψ f (RatExpr.star hK ψ f g₂ c) := by
      rw [← RatExpr.psiRCF_jRCF, ← RatExpr.psiRCF_jRCF, h]
    have hs := jPic_injective hK ψ f hj
    unfold RatExpr.star at hs
    split_ifs at hs
    · exact mul_right_cancel hs
    · exact inv_injective (mul_right_cancel hs)
  have hsub : (Finset.univ.image fun g : Pic (intAddMulOrder K f) ↦
      jRCF K hK ψ f (RatExpr.star hK ψ f g c)) ⊆ P_L.roots.toFinset := by
    intro x hx
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hx
    exact hall_roots g
  have h1 : Nat.card (Pic (intAddMulOrder K f)) ≤ P_L.roots.toFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_image_of_injective Finset.univ hstar_inj]
    exact Finset.card_le_card hsub
  have h2 : P_L.roots.toFinset.card ≤ Multiset.card P_L.roots := Multiset.toFinset_card_le _
  have h3 : Multiset.card P_L.roots ≤ P_L.natDegree := Polynomial.card_roots' _
  have h4 : P_L.natDegree ≤ P₀.natDegree := Polynomial.natDegree_map_le
  omega

end TauTrack.HeegnerDenom
