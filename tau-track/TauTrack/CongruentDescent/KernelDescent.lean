/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.IsogenyBSD.TwoIsogenyDescent

/-!
# Descent along any 2-isogeny out of `y² = x(x² + ax + b)` that kills `(0, 0)`

`TauTrack.IsogenyBSD.TwoIsogenyDescent` (STRUCTURES 1.293) describes the Selmer group of the dual
of the Vélu isogeny `twoIsogeny a b : E_{a,b} → E_{-2a, a² - 4b}`. The description uses only two
facts about that isogeny: its degree is `2`, and it kills `T₀ = (0, 0)`. This module proves the
description for **every** isogeny `ψ : E_{a,b} → W` over `ℚ` with these two properties. The
generality is what the other half of a 2-isogeny descent needs: for `φ = twoIsogeny a b`, the dual
`φ̂ : E_{-2a, a² - 4b} → E_{a,b}` is again such an isogeny out of a curve `E_{a', b'}`
(`TauTrack.CongruentDescent.RankBound`), and the present results then describe the Selmer group of
`φ̂̂`, whose Kummer image is `E_{a', b'}(ℚ) / φ̂̂(E_{a,b}(ℚ))`.

* `pointMap_baseChange_zero_of_pointMap_T0`: the kernel point persists over every `ℚ`-algebra field.
* `kerKummerEquiv`, `kerKummerEquivQ`: `H¹(G_L, ker ψ̂) ≃+ Additive (Lˣ ⧸ (Lˣ)²)`.
* `kerKummerEquiv_kummerMap`: the Kummer class of `P ∈ E_{a,b}(L)` goes to the square class of
  `x(P)` (`O ↦ 1`, `(0, 0) ↦ b`).
* `kerKummerEquiv_kerRes`: naturality under restriction to a completion.
* `mem_selmerGroup_dual_iff`: `[d] ∈ Sel_{ψ̂}` iff the quartic `N² = dM⁴ + aM²e² + (b/d)e⁴` is
  soluble in every completion of `ℚ`.
* `dvd_of_forall_quartic`: a squarefree `d` whose quartic is soluble at every finite place divides
  `b` (the valuation argument of `dvd_b_of_mem_selmerGroup_twoIsogeny`, isolated from the
  isogeny).
* `natCard_range_kummerMap_dual_le`: **`0 < [E_{a,b}(ℚ) : ψ̂(W(ℚ))] ≤ #S`** for any finite set `S`
  containing every squarefree `d ∣ b` whose quartic is everywhere locally soluble.

This is the classical descent via 2-isogeny (Silverman, *The Arithmetic of Elliptic Curves*,
X.4, Proposition 4.9, recalled).
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open TauCeti TauCeti.Isogeny TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.Szpiro.Places TauTrack.IsogenyBSD
open scoped NumberField WithZero

namespace TauTrack.CongruentDescent

/-! ### Small facts about `ℚ`-algebra fields -/

theorem isUnit_two_natCast_of_ratAlgebra (L : Type*) [Field L] [Algebra ℚ L] :
    IsUnit ((2 : ℕ) : L) := by
  have h2Q : IsUnit ((2 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  simpa only [map_natCast] using h2Q.map (algebraMap ℚ L)

theorem intCast_ne_zero_of_ratAlgebra {L : Type*} [Field L] [Algebra ℚ L] {n : ℤ}
    (hn : n ≠ 0) : (n : L) ≠ 0 := by
  have : (n : L) = algebraMap ℚ L (n : ℚ) := by simp
  rw [this]
  exact (map_ne_zero (algebraMap ℚ L)).mpr (Int.cast_ne_zero.mpr hn)

/-! ### `d ∣ b` from local solubility at the finite places -/

section DvdOfQuartic

private theorem valued_intCast_eq_natAbs' (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    Valued.v (n : v.adicCompletion ℚ) = Valued.v (n.natAbs : v.adicCompletion ℚ) := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h]
    simp
  · have : (n : v.adicCompletion ℚ) = -((n.natAbs : ℕ) : v.adicCompletion ℚ) := by
      exact_mod_cast h
    rw [this, Valuation.map_neg]

private theorem valued_intCast_place_eq_one' {p : ℕ} (hp : p.Prime) {n : ℤ}
    (hndvd : ¬ (p : ℤ) ∣ n) :
    Valued.v (n : (place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ) = 1 := by
  rw [valued_intCast_eq_natAbs', valued_natCast]
  have h2 : (n.natAbs : ℚ) = algebraMap (𝓞 ℚ) ℚ (n.natAbs : 𝓞 ℚ) := by simp
  rw [h2, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  apply hndvd
  have hdvd : p ∣ n.natAbs := (natCast_mem_place_iff (⟨p, hp⟩ : Nat.Primes)).mp hmem
  exact Int.natCast_dvd.mpr hdvd

private theorem valued_intCast_place_of_squarefree_dvd' {p : ℕ} (hp : p.Prime) {d : ℤ}
    (hsq : Squarefree d) (hdvd : (p : ℤ) ∣ d) :
    Valued.v (d : (place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hpk : ¬ (p : ℤ) ∣ k := by
    intro h
    obtain ⟨m, rfl⟩ := h
    have hunit := hsq (p : ℤ) ⟨m, by ring⟩
    exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hunit)
  rw [Int.cast_mul, map_mul, valued_intCast_place_eq_one' hp hpk, mul_one]
  simpa using valued_natCast_place (⟨p, hp⟩ : Nat.Primes)

private theorem dvd_of_squarefree_of_forall_prime_dvd' {d b : ℤ} (hsq : Squarefree d)
    (hd : d ≠ 0) (hprime : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → (p : ℤ) ∣ b) : d ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  rw [← Int.natAbs_dvd_natAbs]
  have hna_d : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hna_b : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  rw [← Nat.factorization_le_iff_dvd hna_d hna_b]
  intro p
  by_cases hpr : p.Prime
  · by_cases hpd : p ∣ d.natAbs
    · have hle1 : d.natAbs.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hdvd2 : p ^ 2 ∣ d.natAbs := (hpr.pow_dvd_iff_le_factorization hna_d).mpr hgt
        exact hpr.not_isUnit ((Int.squarefree_natAbs.mpr hsq) p (by simpa [sq] using hdvd2))
      have hpb : p ∣ b.natAbs := Int.natCast_dvd.mp (hprime p hpr (Int.natCast_dvd.mpr hpd))
      have hge1 : 1 ≤ b.natAbs.factorization p :=
        (hpr.pow_dvd_iff_le_factorization hna_b).mp (by simpa using hpb)
      exact hle1.trans hge1
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; exact Nat.zero_le _

/-- **A squarefree `d` whose quartic is soluble at every finite place divides `b`**: at a prime
`p ∣ d` with `p ∤ b` the quartic would give a point of `E_{a,b}(ℚ_p)` whose descent unit has odd
valuation, against `even_padicVal_twoDescentUnit_of_not_dvd`. -/
theorem dvd_of_forall_quartic {a b d : ℤ} (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hsq : Squarefree d) (hd0 : d ≠ 0)
    (hloc : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      ∃ M e N : v.adicCompletion ℚ, (M ≠ 0 ∨ e ≠ 0) ∧
        N ^ 2 = (d : v.adicCompletion ℚ) * M ^ 4 + (a : v.adicCompletion ℚ) * M ^ 2 * e ^ 2 +
          ((b : v.adicCompletion ℚ) / (d : v.adicCompletion ℚ)) * e ^ 4) :
    d ∣ b := by
  classical
  refine dvd_of_squarefree_of_forall_prime_dvd' hsq hd0 fun p hp hpd ↦ ?_
  by_contra hpb
  let v : HeightOneSpectrum (𝓞 ℚ) := place (⟨p, hp⟩ : Nat.Primes)
  let K := v.adicCompletion ℚ
  have hv_sol := hloc v
  have hdK : (d : K) ≠ 0 := intCast_ne_zero_of_ratAlgebra hd0
  let dKu : Kˣ := Units.mk0 (d : K) hdK
  have hmem := (mem_range_twoDescentUnit_iff_exists_quartic (L := K) a b hb hd dKu).mpr hv_sol
  obtain ⟨P, hP⟩ := hmem
  rw [QuotientGroup.eq] at hP
  obtain ⟨u, hu⟩ := hP
  set uP := ((twoTorsionCurveQ a b).baseChange K).twoDescentUnit
    (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
    (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b) P
  have hmul_val : (d : K) = (uP : K) * (u : K) ^ 2 := by
    have h1 : (u : K) ^ 2 = (uP : K)⁻¹ * (d : K) := by
      simpa [uP, dKu, powMonoidHom_apply] using congrArg Units.val hu
    calc (d : K) = (uP : K) * ((uP : K)⁻¹ * (d : K)) := by
          rw [← mul_assoc, mul_inv_cancel₀ uP.ne_zero, one_mul]
      _ = (uP : K) * (u : K) ^ 2 := by rw [← h1]
  have heven := even_padicVal_twoDescentUnit_of_not_dvd hb hd hp hpb P
  have hvd : Valued.v (d : K) = WithZero.exp (-1 : ℤ) :=
    valued_intCast_place_of_squarefree_dvd' hp hsq hpd
  have hvP0 : Valued.v (uP : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr uP.ne_zero
  have hvu0 : Valued.v (u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr u.ne_zero
  have hlog : WithZero.log (Valued.v (d : K)) =
      WithZero.log (Valued.v (uP : K)) + 2 * WithZero.log (Valued.v (u : K)) := by
    rw [hmul_val, map_mul, map_pow, WithZero.log_mul hvP0 (pow_ne_zero 2 hvu0), WithZero.log_pow]
    simp [two_mul]
  rw [hvd, WithZero.log_exp] at hlog
  obtain ⟨k, hk⟩ := heven
  simp only [padicValAt] at hk
  change -WithZero.log (Valued.v (uP : K)) = k + k at hk
  omega

end DvdOfQuartic

/-! ### The general kernel descent -/

section General

variable {a b : ℤ} {W : WeierstrassCurve ℚ} [W.IsElliptic] [(twoTorsionCurveQ a b).IsElliptic]

/-- **The kernel point persists after base change**: if `ψ` kills `T₀ = (0, 0)` over `ℚ`, then
`ψ_L` kills `(0, 0)` over every `ℚ`-algebra field `L`. -/
theorem pointMap_baseChange_zero_of_pointMap_T0 (hb : b ≠ 0)
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine}
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0)
    (L : Type*) [Field L] [Algebra ℚ L] [DecidableEq L] :
    (Hom.ofIsogeny (ψ.baseChange L)).pointMap
      (.some 0 0 (nonsingular_zero_twoTorsionCurveQ_baseChange a b
        (intCast_ne_zero_of_ratAlgebra (L := L) hb))) = 0 := by
  have h := Hom.pointMap_map (Hom.ofIsogeny ψ) (algebraMap ℚ L) (T0 a b hb)
  rw [Hom.ofIsogeny_map, hker, Point.mapAlong_zero, T0, Point.mapAlong_some] at h
  simp only [map_zero] at h
  exact h

theorem degree_dual_baseChange_of_degree {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine}
    (hdeg : ψ.degree = 2) (L : Type*) [Field L] [Algebra ℚ L] :
    (ψ.dual.baseChange L).degree = 2 :=
  (Isogeny.degree_map ψ.dual (algebraMap ℚ L)).trans (by rw [Isogeny.degree_dual, hdeg])

/-- **Kummer isomorphism for `ψ̂` over `ℚ`**: `H¹(G_ℚ, ker ψ̂) ≃+ Additive (ℚˣ ⧸ (ℚˣ)²)`. -/
noncomputable def kerKummerEquivQ (ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine)
    (hdeg : ψ.degree = 2) :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny ψ.dual).KerCoeff ≃+
      Additive (ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range) :=
  degTwoKummerEquiv (isUnit_iff_ne_zero.mpr (by norm_num)) ψ.dual
    (by rw [Isogeny.degree_dual, hdeg])

/-- **Kummer isomorphism for `ψ̂_L`** over a `ℚ`-algebra field `L`:
`H¹(G_L, ker ψ̂_L) ≃+ Additive (Lˣ ⧸ (Lˣ)²)`. -/
noncomputable def kerKummerEquiv (ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine)
    (hdeg : ψ.degree = 2) (L : Type*) [Field L] [Algebra ℚ L] [DecidableEq L] :
    H1 (AbsoluteGaloisGroup L) (Hom.ofIsogeny (ψ.dual.baseChange L)).KerCoeff ≃+
      Additive (Lˣ ⧸ (powMonoidHom 2 : Lˣ →* Lˣ).range) :=
  degTwoKummerEquiv (isUnit_two_natCast_of_ratAlgebra L) (ψ.dual.baseChange L)
    (degree_dual_baseChange_of_degree hdeg L)

private theorem degTwoKummerEquiv_kummerMap_of_eq' {K : Type*} [Field K] [DecidableEq K]
    (h2 : IsUnit ((2 : ℕ) : K)) {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    {χ₁ χ₂ : Isogeny W₁.toAffine W₂.toAffine} (heq : χ₁ = χ₂) (hdeg₁ : χ₁.degree = 2)
    (hdeg₂ : χ₂.degree = 2)
    [Algebra.IsSeparable χ₁.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    [Algebra.IsSeparable χ₂.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (P : W₂.toAffine.Point) :
    degTwoKummerEquiv h2 χ₁ hdeg₁ (χ₁.kummerMap P) =
      degTwoKummerEquiv h2 χ₂ hdeg₂ (χ₂.kummerMap P) := by
  subst heq
  rfl

/-- **Point formula for `kerKummerEquiv`**: over a `ℚ`-algebra field `L`, the Kummer class of
`P ∈ E_{a,b}(L)` for `ψ̂_L` goes to the square class of `twoDescentUnit P`
(`O ↦ 1`, `(0, 0) ↦ b`, `(x, y) ↦ x`). -/
theorem kerKummerEquiv_kummerMap (hb : b ≠ 0)
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0)
    (L : Type*) [Field L] [Algebra ℚ L] [DecidableEq L]
    (P : ((twoTorsionCurveQ a b).baseChange L).toAffine.Point) :
    letI : Algebra.IsSeparable (ψ.dual.baseChange L).fieldPullback.fieldRange
        (W.baseChange L).toAffine.FunctionField :=
      ((ψ.dual.baseChange L).isSeparable_dual_and_self_iff.mpr (by
        rw [degree_dual_baseChange_of_degree hdeg L]
        exact (isUnit_two_natCast_of_ratAlgebra L).ne_zero)).2
    kerKummerEquiv ψ hdeg L ((ψ.dual.baseChange L).kummerMap P) =
      Additive.ofMul (QuotientGroup.mk (((twoTorsionCurveQ a b).baseChange L).twoDescentUnit
        (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
        (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b) P)) := by
  have h2L : IsUnit ((2 : ℕ) : L) := isUnit_two_natCast_of_ratAlgebra L
  have hdegL : (ψ.baseChange L).degree = 2 :=
    (Isogeny.degree_map ψ (algebraMap ℚ L)).trans hdeg
  have hdegL_dual : ((ψ.baseChange L).dual).degree = 2 := by
    rw [Isogeny.degree_dual, hdegL]
  have _ : Algebra.IsSeparable ((ψ.baseChange L).dual).fieldPullback.fieldRange
      (W.baseChange L).toAffine.FunctionField :=
    ((ψ.baseChange L).isSeparable_dual_and_self_iff.mpr (by rw [hdegL]; exact h2L.ne_zero)).1
  have hdual_eq : ψ.dual.baseChange L = (ψ.baseChange L).dual := Isogeny.dual_map ψ (algebraMap ℚ L)
  rw [kerKummerEquiv,
    degTwoKummerEquiv_kummerMap_of_eq' h2L hdual_eq (degree_dual_baseChange_of_degree hdeg L)
      hdegL_dual]
  exact degTwoKummerEquiv_dual_kummerMap h2L (ψ.baseChange L) hdegL hdegL_dual
    (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
    (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b)
    (pointMap_baseChange_zero_of_pointMap_T0 hb hker L) P

/-- **Naturality of `kerKummerEquiv` under restriction** to a `ℚ`-algebra field `L`. -/
theorem kerKummerEquiv_kerRes
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (L : Type*) [Field L] [Algebra ℚ L] [DecidableEq L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L)
    (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny ψ.dual).KerCoeff) :
    kerKummerEquiv ψ hdeg L (ψ.dual.kerRes τ c) =
      mapModSq (algebraMap ℚ L) (kerKummerEquivQ ψ hdeg c) :=
  degTwoKummerEquiv_kerRes (isUnit_iff_ne_zero.mpr (by norm_num)) ψ.dual
    (by rw [Isogeny.degree_dual, hdeg]) (isUnit_two_natCast_of_ratAlgebra L)
    (degree_dual_baseChange_of_degree hdeg L) τ c

/-- **Selmer membership for `ψ̂` via local quartics**: a class `c ∈ H¹(G_ℚ, ker ψ̂)` with square
class `[d]` lies in `Sel_{ψ̂}` if and only if the quartic `N² = d M⁴ + a M² e² + (b / d) e⁴` has a
nontrivial solution in every completion of `ℚ`. -/
theorem mem_selmerGroup_dual_iff (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny ψ.dual).KerCoeff)
    (d : ℚˣ) (hcd : kerKummerEquivQ ψ hdeg c = Additive.ofMul (QuotientGroup.mk d)) :
    letI : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W.toAffine.FunctionField :=
      (ψ.dual.isSeparable_dual_and_self_iff.mpr (by
        rw [Isogeny.degree_dual, hdeg]; norm_num)).2
    c ∈ ψ.dual.selmerGroup τ ↔
      ∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = algebraMap ℚ v.Completion (d : ℚ) * M ^ 4 +
            (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / algebraMap ℚ v.Completion (d : ℚ)) * e ^ 4 := by
  classical
  rw [ψ.dual.mem_selmerGroup_iff_forall_kerRes_mem_range_kummerMap τ]
  refine forall_congr' fun v ↦ ?_
  have _ : Algebra.IsSeparable (ψ.dual.baseChange v.Completion).fieldPullback.fieldRange
      (W.baseChange v.Completion).toAffine.FunctionField :=
    ((ψ.dual.baseChange v.Completion).isSeparable_dual_and_self_iff.mpr (by
      rw [degree_dual_baseChange_of_degree hdeg v.Completion]
      exact (isUnit_two_natCast_of_ratAlgebra v.Completion).ne_zero)).2
  let eV := kerKummerEquiv ψ hdeg v.Completion
  let dV : v.Completionˣ := Units.map (algebraMap ℚ v.Completion : ℚ →* v.Completion) d
  have hres : eV (ψ.dual.kerRes (τ v) c) = Additive.ofMul (QuotientGroup.mk dV) := by
    rw [kerKummerEquiv_kerRes hdeg v.Completion (τ v) c, hcd, mapModSq_mk]
    rfl
  have hiff : ψ.dual.kerRes (τ v) c ∈ (ψ.dual.baseChange v.Completion).kummerMap.range ↔
      (QuotientGroup.mk dV :
          v.Completionˣ ⧸ (powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range) ∈
        Set.range (fun P : ((twoTorsionCurveQ a b).baseChange v.Completion).toAffine.Point ↦
          (QuotientGroup.mk (((twoTorsionCurveQ a b).baseChange v.Completion).twoDescentUnit
            (nonsingular_zero_twoTorsionCurveQ_baseChange a b (intCast_ne_zero_of_ratAlgebra hb))
            (evalEval_polynomialY_zero_twoTorsionCurveQ_baseChange a b) P) :
            v.Completionˣ ⧸ (powMonoidHom 2 : v.Completionˣ →* v.Completionˣ).range)) := by
    constructor
    · rintro ⟨P, hP⟩
      refine ⟨P, ?_⟩
      have h1 := congrArg eV hP
      rw [hres, kerKummerEquiv_kummerMap hb hdeg hker v.Completion P] at h1
      exact Additive.ofMul.injective h1
    · rintro ⟨P, hP⟩
      refine ⟨P, eV.injective ?_⟩
      dsimp only at hP
      rw [hres, kerKummerEquiv_kummerMap hb hdeg hker v.Completion P, hP]
  rw [hiff, mem_range_twoDescentUnit_iff_exists_quartic (L := v.Completion) a b hb hd dV]
  rfl

/-- **The Kummer image of `ψ̂` is bounded by the locally soluble quartics**: if `S` contains every
nonzero squarefree `d ∣ b` whose quartic `N² = d M⁴ + a M² e² + (b / d) e⁴` is soluble in every
completion of `ℚ`, then `E_{a,b}(ℚ) / ψ̂(W(ℚ))` is finite and `#(E_{a,b}(ℚ) / ψ̂(W(ℚ))) ≤ #S`
(stated for the Kummer image, which is that quotient by `natCard_range_kummerMap`). -/
theorem natCard_range_kummerMap_dual_le (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    {ψ : Isogeny (twoTorsionCurveQ a b).toAffine W.toAffine} (hdeg : ψ.degree = 2)
    (hker : (Hom.ofIsogeny ψ).pointMap (T0 a b hb) = 0)
    (S : Finset ℤ)
    (hS : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b →
      (∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S) :
    letI : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W.toAffine.FunctionField :=
      (ψ.dual.isSeparable_dual_and_self_iff.mpr (by
        rw [Isogeny.degree_dual, hdeg]; norm_num)).2
    0 < Nat.card ψ.dual.kummerMap.range ∧ Nat.card ψ.dual.kummerMap.range ≤ S.card := by
  classical
  let _ : Algebra.IsSeparable ψ.dual.fieldPullback.fieldRange W.toAffine.FunctionField :=
    (ψ.dual.isSeparable_dual_and_self_iff.mpr (by rw [Isogeny.degree_dual, hdeg]; norm_num)).2
  -- the Selmer conditions, with any choice of embeddings `τ`
  let τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion := fun v ↦
    IsSepClosed.lift
  have hmemS : ∀ c ∈ ψ.dual.kummerMap.range,
      squarefreeRep (Additive.toMul (kerKummerEquivQ ψ hdeg c)) ∈ S := by
    rintro c ⟨P, rfl⟩
    have hsel := ψ.dual.kummerMap_mem_selmerGroup τ P
    set x := Additive.toMul (kerKummerEquivQ ψ hdeg (ψ.dual.kummerMap P))
    set d := squarefreeRep x
    have hsq : Squarefree d := squarefree_squarefreeRep x
    have hd0 : d ≠ 0 := squarefreeRep_ne_zero x
    let dQ : ℚˣ := Units.mk0 (d : ℚ) (Int.cast_ne_zero.mpr hd0)
    have hcd : kerKummerEquivQ ψ hdeg (ψ.dual.kummerMap P) =
        Additive.ofMul (QuotientGroup.mk dQ) := by
      rw [mk_squarefreeRep x]; rfl
    have hloc := (mem_selmerGroup_dual_iff hb hd hdeg hker τ _ dQ hcd).mp hsel
    have hloc' : ∀ v : Place ℚ,
        ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4 := by
      intro v
      simpa [dQ] using hloc v
    exact hS d hsq hd0 (dvd_of_forall_quartic hb hd hsq hd0 fun v ↦ hloc' (Sum.inl v)) hloc'
  let f : ψ.dual.kummerMap.range → S := fun c ↦
    ⟨squarefreeRep (Additive.toMul (kerKummerEquivQ ψ hdeg c.1)), hmemS c.1 c.2⟩
  have hf : Function.Injective f := fun c₁ c₂ h ↦ Subtype.ext <|
    (kerKummerEquivQ ψ hdeg).injective <| Additive.toMul.injective <|
      squarefreeRep_injective (congrArg Subtype.val h)
  have _ : Finite ψ.dual.kummerMap.range := Finite.of_injective f hf
  refine ⟨Nat.card_pos (α := ψ.dual.kummerMap.range), ?_⟩
  calc Nat.card ψ.dual.kummerMap.range
      ≤ Nat.card S := Nat.card_le_card_of_injective f hf
    _ = S.card := Nat.card_eq_fintype_card.trans (Fintype.card_coe S)

end General

end TauTrack.CongruentDescent
