/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.TwistModels

/-!
# Rational torsion on the short target and its twists

The short target has a unique nonzero rational point of order two. If this point
were twice a rational point, the tangent at that point would pass through (0,0).
Its slope m and abscissa x would satisfy x² = b and m² = 2x + a. The first
equation excludes the Neumann–Setzer prime case. The second handles u = −15.

The order-two calculation and transport adapt NeumannSetzer/Descent in this
workshop. For the doubling criterion see Silverman, The Arithmetic of Elliptic
Curves, III.2.
-/

@[expose] public section

open WeierstrassCurve TauTrack.IsogenyBSD TauTrack.NeumannSetzer

namespace TauTrack.Corners.InertTwists

/-- The tangent through (0,0) gives both square conditions. -/
theorem half_T0_squares {a b : ℤ} (hb : b ≠ 0)
    (Q : (twoTorsionCurveQ a b).toAffine.Point) (hQ : 2 • Q = T0 a b hb) :
    ∃ x m : ℚ, x^2 = (b : ℚ) ∧ m^2 = 2*x + a := by
  cases Q with
  | zero =>
    exfalso
    apply T0_ne_zero a b hb
    rw [← hQ, ← Affine.Point.zero_def, nsmul_zero]
  | some x y hns =>
    rw [two_nsmul] at hQ
    have hy : y ≠ (twoTorsionCurveQ a b).toAffine.negY x y := by
      intro h
      rw [Affine.Point.add_of_Y_eq rfl h] at hQ
      exact T0_ne_zero a b hb hQ.symm
    rw [Affine.Point.add_self_of_Y_ne hy, T0, Affine.Point.some.injEq] at hQ
    let m := (twoTorsionCurveQ a b).toAffine.slope x x y y
    obtain ⟨hx,hy'⟩ := hQ
    rw [Affine.addY, Affine.negAddY, hx] at hy'
    change m^2 + _ * m - _ - x - x = 0 at hx
    simp only [Affine.negY, twoTorsionCurveQ, WeierstrassCurve.baseChange,
      WeierstrassCurve.map, map_zero, zero_mul, add_zero, sub_zero, eq_intCast] at hx hy' hy
    have hm : m^2 = 2*x + a := by linear_combination hx
    have hmy : y = m*x := by
      rw [zero_sub] at hy'
      change -(m * -x + y) = 0 at hy'
      linear_combination -hy'
    have hx0 : x ≠ 0 := by
      intro hx0
      apply hy
      rw [hmy, hx0]
      simp
    refine ⟨x,m,?_,hm⟩
    have he := (equation_twoTorsionCurveQ_iff a b x y).mp hns.1
    rw [hmy, mul_pow, hm] at he
    apply mul_left_cancel₀ hx0
    linear_combination he

/-- A square discriminant factor at 17 moves the obstruction to the slope. -/
theorem no_half_target {q p : ℕ} [hq : Fact q.Prime] {u : ℤ}
    (hp : p.Prime) (he : u^2 + 64 = (p : ℤ) ∨ u = -15)
    (Q : (twoIsogenyTarget (lhsA u q) (lhsB q)).toAffine.Point) :
    2 • Q ≠ T0 (-2 * lhsA u q) (lhsA u q ^ 2 - 4 * lhsB q) (disc_ne u q) := by
  intro hQ
  obtain ⟨x,m,hx,hm⟩ := half_T0_squares _ Q hQ
  unfold lhsA at hx hm
  unfold lhsB at hx
  push_cast at hx hm
  have hq0 : 0 < (q : ℚ) := by exact_mod_cast hq.out.pos
  rcases he with he|rfl
  · apply not_isSquare_prime_rat hp
    refine ⟨x / q, ?_⟩
    rw [← he]
    push_cast
    field_simp
    linear_combination -hx
  · have hs : x^2 = (17 * (q : ℚ))^2 := by
      norm_num at hx
      linear_combination hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with rfl|rfl
    · apply not_isSquare_prime_rat hq.out
      refine ⟨m / 2, ?_⟩
      norm_num at hm ⊢
      linear_combination -hm / 4
    · norm_num at hm
      nlinarith [sq_nonneg m]

/-- Peel off one prime divisor of an annihilator. For the prime two, use
non-divisibility of T instead of a coprimality argument. -/
private theorem torsion_card {G : Type} [AddCommGroup G]
    (T : G) (hTne : T ≠ 0) (h2T : 2 • T = 0)
    (huniq : ∀ P : G, 2 • P = 0 → P = 0 ∨ P = T)
    (hndiv : ∀ P : G, 2 • P ≠ T)
    (hodd : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ ≠ 2 → ∀ P : G, ℓ • P = 0 → P = 0) :
    Nat.card (AddCommGroup.torsion G) = 2 := by
  have hall : ∀ P : G, IsOfFinAddOrder P → P = 0 ∨ P = T := by
    intro P hP
    obtain ⟨n,hn,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
    clear hP
    induction n using Nat.strongRecOn generalizing P with
    | ind n ih =>
      by_cases h1 : n = 1
      · exact Or.inl (by simpa [h1] using h)
      obtain ⟨ℓ,hℓ,r,hr⟩ := Nat.exists_prime_and_dvd h1
      have hr0 : r < n := by
        rw [hr] at hn ⊢
        have hrp : 0 < r := Nat.pos_of_mul_pos_left hn
        exact lt_mul_of_one_lt_left hrp hℓ.one_lt
      have hrp : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hn : 0 < ℓ * r)
      rw [hr] at h
      by_cases h2 : ℓ = 2
      · rw [h2, mul_nsmul] at h
        rcases ih r hr0 (2 • P) hrp h with hz|ht
        · exact huniq P hz
        · exact (hndiv P ht).elim
      · let : Fact ℓ.Prime := ⟨hℓ⟩
        rw [mul_comm, mul_nsmul] at h
        exact ih r hr0 P hrp (hodd ℓ h2 _ h)
  have hTmem : T ∈ AddCommGroup.torsion G :=
    (AddCommGroup.mem_torsion _).mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, h2T⟩)
  classical
  let e : Bool ≃ AddCommGroup.torsion G :=
    { toFun := fun b ↦ if b then ⟨T, hTmem⟩ else 0
      invFun := fun P ↦ decide (P.1 = T)
      left_inv := fun b ↦ by
        cases b
        · simp [hTne.symm]
        · simp
      right_inv := fun P ↦ by
        rcases hall P.1 ((AddCommGroup.mem_torsion _).mp P.2) with h0 | hT
        · apply Subtype.ext; simp [h0, hTne.symm]
        · apply Subtype.ext; simp [hT] }
  rw [← Nat.card_congr e]
  simp
private theorem unique_two {a b : ℤ}
    (hb : b ≠ 0)
    (hndisc : ¬ IsSquare ((a ^ 2 - 4 * b : ℤ) : ℚ))
    (P : (twoTorsionCurveQ a b).toAffine.Point) (h2P : 2 • P = 0) :
    P = 0 ∨ P = T0 a b hb := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y hns =>
    right
    rw [two_nsmul, Affine.Point.some_add_self_eq_zero_iff] at h2P
    have hy0 : y = 0 := by
      simp only [Affine.evalEval_polynomialY, twoTorsionCurveQ, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, map_zero, zero_mul, add_zero] at h2P
      linarith
    have heq := hns.1
    rw [Affine.equation_iff] at heq
    simp only [twoTorsionCurveQ, WeierstrassCurve.baseChange, WeierstrassCurve.map,
      map_zero, zero_mul, add_zero, hy0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, eq_intCast] at heq
    have hfac : x * (x ^ 2 + (a : ℚ) * x + (b : ℚ)) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hfac with hx0 | hquad
    · subst hx0; subst hy0; rfl
    · exfalso
      apply hndisc
      refine ⟨2 * x + (a : ℚ), ?_⟩
      push_cast
      linear_combination -4 * hquad

theorem card_torsion_twist {q p : ℕ} [hq : Fact q.Prime] {u : ℤ}
    (hp : p.Prime) (he : u^2 + 64 = (p : ℤ) ∨ u = -15)
    {W : WeierstrassCurve ℚ} [W.IsElliptic] (C : VariableChange ℚ)
    (hC : C • W = twoIsogenyTarget (lhsA u q) (lhsB q))
    (hodd : ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], ℓ ≠ 2 → ∀ Q : W.toAffine.Point, ℓ • Q = 0 → Q = 0) :
    Nat.card (AddCommGroup.torsion W.toAffine.Point) = 2 := by
  let e : W.toAffine.Point ≃+ (twoIsogenyTarget (lhsA u q) (lhsB q)).toAffine.Point :=
    (Affine.Point.addEquivVariableChange W C).symm.trans
      (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point) hC)
  let T := T0 (-2 * lhsA u q) (lhsA u q ^ 2 - 4 * lhsB q) (disc_ne u q)
  have hdisc : ¬ IsSquare (((-2 * lhsA u q)^2 - 4 * (lhsA u q^2 - 4 * lhsB q) : ℤ) : ℚ) := by
    rintro ⟨x,hx⟩
    have hq0 : 0 < (q : ℚ) := by exact_mod_cast hq.out.pos
    unfold lhsA lhsB at hx
    push_cast at hx
    nlinarith [sq_nonneg x, sq_pos_of_pos hq0]
  apply torsion_card (e.symm T) _ _ _ _ hodd
  · intro h
    exact T0_ne_zero _ _ _ (e.symm.injective (h.trans (map_zero e.symm).symm))
  · rw [← map_nsmul, show 2 • T = 0 from two_nsmul_T0 _ _ _, map_zero]
  · intro P hP
    have h2e : 2 • e P = 0 := by rw [← map_nsmul, hP, map_zero]
    rcases unique_two (disc_ne u q) hdisc (e P) h2e with h0 | hT
    · left; exact e.injective (by rwa [map_zero])
    · right; exact e.injective (by simpa [T] using hT)
  · intro Q hQ
    apply no_half_target hp he (e Q)
    rw [← map_nsmul, hQ, AddEquiv.apply_symm_apply]

end TauTrack.Corners.InertTwists
