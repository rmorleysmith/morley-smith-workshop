/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.TwistFamily.Twist17

/-!
# `M17(ℚ) = ℤ·(−3, 85) ⊕ ℤ/2·(−20, 0)`

`M17 : y² = x³ − 44x + 7120 = (x + 20)(x² − 20x + 356)`.

* `two_nsmul_eq_zero_iff`: the rational 2-torsion is `{0, T2}` (`x² − 20x + 356 = (x − 10)² + 256`).
* `two_nsmul_ne_T2`: `T2 = (−20, 0)` is not twice a rational point. If `2Q = T2` with
  `Q = (x, y)`, the tangent at `Q` has slope `ℓ` with `y = ℓ(x + 20)` and `ℓ² = 2x − 20`, so
  `(x + 20)(x − 14)(x + 54) = 0`, and `ℓ² ∈ {8, −128}`, neither a rational square.
* `mem_torsion_M17_iff`, `torsion_M17`: **`M17(ℚ)_tors = {0, T2}`** (the corpus gives
  `#M17(ℚ)_tors ∣ 4`, so `4Q = 0`, and the two facts above).
* `sup_torsion_eq_top_of_forall_prime_nsmul_ne`: in a finitely generated abelian group of rank one,
  an element `g` with `qy ≠ g + t` for every prime `q`, every `y` and every torsion `t` generates
  the group modulo torsion.
* `zmultiples_Pm17_sup_zmultiples_T2_eq_top`, `exists_eq_zsmul_Pm17`: **`M17(ℚ) = ℤ·Pm17 + {0, T2}`**,
  with `zmultiples_Pm17_inf_zmultiples_T2_eq_bot` making the sum direct. The inputs at `q = 2` are
  reductions modulo `3` (`#M17(𝔽₃) = 4`, `Pm17 ≡ (0, 1)`, `Pm17 + T2 = (48, −340) ≡ (0, 2)`), and
  at `q ≥ 3` the corpus's height bound `nsmul_ne_Pm17`.
-/

open WeierstrassCurve WeierstrassCurve.Affine Module
open TauTrack.HeegnerBridge.Instances TauTrack.Index11

namespace TauTrack.TwistFamily.Generator17

/-! ### A rank-one generator criterion with torsion -/

section Groups

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

omit [Module.Finite ℤ M] in
theorem isOfFinAddOrder_of_nsmul_mem {q : ℕ} (hq : q ≠ 0) {x : M}
    (h : IsOfFinAddOrder (q • x)) : IsOfFinAddOrder x := by
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨n * q, Nat.mul_pos hn (Nat.pos_of_ne_zero hq), by rw [← smul_smul, hnx]⟩

/-- **A generator modulo torsion in rank one.** If `M` is finitely generated of rank one, `g` has
infinite order, and `qy ≠ g + t` for every prime `q`, every `y` and every torsion `t`, then
`ℤg + M_tors = M`. -/
theorem sup_torsion_eq_top_of_forall_prime_nsmul_ne (hM : finrank ℤ M = 1) {g : M}
    (hgt : ¬ IsOfFinAddOrder g)
    (hg : ∀ q : ℕ, q.Prime → ∀ y t : M, IsOfFinAddOrder t → q • y ≠ g + t) :
    AddSubgroup.zmultiples g ⊔ AddCommGroup.torsion M = ⊤ := by
  set H := AddSubgroup.zmultiples g ⊔ AddCommGroup.torsion M
  have hfi0 := finiteIndex_zmultiples_of_finrank_eq_one hM hgt
  have hfi : H.FiniteIndex := AddSubgroup.finiteIndex_of_le le_sup_left
  by_contra hne
  have h1 : H.index ≠ 1 := fun h ↦ hne (AddSubgroup.index_eq_one.mp h)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨xbar, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := M ⧸ H) q hqd
  induction xbar using QuotientAddGroup.induction_on with
  | H x =>
  have hqx : q • (x : M ⧸ H) = 0 := by
    rw [← hx]; exact addOrderOf_nsmul_eq_zero _
  have hx0 : (x : M ⧸ H) ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hx
    exact hq.one_lt.ne hx
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hqx
  rw [Ne, QuotientAddGroup.eq_zero_iff] at hx0
  obtain ⟨y, hy, t, ht, hyt⟩ := AddSubgroup.mem_sup.mp hqx
  obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  have ht' : IsOfFinAddOrder t := (AddCommGroup.mem_torsion _).mp ht
  by_cases hqa : (q : ℤ) ∣ a
  · obtain ⟨b, rfl⟩ := hqa
    have e : ((q : ℤ) * b) • g = q • (b • g) := by rw [← smul_smul, natCast_zsmul]
    have hzero : q • (x - b • g) = t := by
      rw [nsmul_sub, ← hyt, e]
      abel
    have htor : IsOfFinAddOrder (x - b • g) :=
      isOfFinAddOrder_of_nsmul_mem hq.ne_zero (hzero ▸ ht')
    refine hx0 ?_
    have : x = b • g + (x - b • g) := by abel
    rw [this]
    exact H.add_mem (AddSubgroup.mem_sup_left (AddSubgroup.zsmul_mem_zmultiples g b))
      (AddSubgroup.mem_sup_right ((AddCommGroup.mem_torsion _).mpr htor))
  · have hcop : IsCoprime a (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      have hnd : ¬ q ∣ a.natAbs := fun h ↦ hqa (Int.natCast_dvd.mpr h)
      exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd)).symm
    obtain ⟨u, v, huv⟩ := hcop
    have hut : IsOfFinAddOrder (u • t) := ht'.zsmul
    refine hg q hq (u • x + v • g) (u • t) hut ?_
    calc q • (u • x + v • g) = u • (q • x) + v • ((q : ℤ) • g) := by
          rw [nsmul_add, ← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul, smul_comm (q : ℤ) u,
            smul_comm (q : ℤ) v]
      _ = (u * a + v * q) • g + u • t := by
          rw [← hyt, zsmul_add, add_zsmul, smul_smul, smul_smul]
          abel
      _ = g + u • t := by rw [huv, one_zsmul]

end Groups

/-! ### Two-torsion of `M17` -/

theorem negY_M17 (x y : ℚ) : (M17⁄ℚ).toAffine.negY x y = -y := by
  simp only [Affine.negY, WeierstrassCurve.baseChange, map_a₁, map_a₃]
  simp

theorem equation_M17 {x y : ℚ} (h : (M17⁄ℚ).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - 44 * x + 7120 := by
  have h1 := h.1
  rw [equation_iff] at h1
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h1
  norm_num at h1
  linear_combination h1

/-- **The rational 2-torsion of `M17` is `{0, T2}`.** -/
theorem two_nsmul_eq_zero_iff (Q : (M17⁄ℚ).toAffine.Point) :
    2 • Q = 0 ↔ Q = 0 ∨ Q = T2_M17 := by
  constructor
  · intro hQ
    rcases Q with _ | ⟨x, y, h⟩
    · exact Or.inl rfl
    right
    rw [two_nsmul] at hQ
    by_cases hy : y = (M17⁄ℚ).toAffine.negY x y
    · rw [negY_M17] at hy
      have hy0 : y = 0 := by linarith
      have he := equation_M17 h
      rw [hy0] at he
      have hx : (x + 20) * ((x - 10) ^ 2 + 256) = 0 := by linear_combination -he
      have hx' : x = -20 := by
        rcases mul_eq_zero.mp hx with hx | hx
        · linarith
        · nlinarith [sq_nonneg (x - 10)]
      subst hx' hy0
      simp only [T2_M17, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    · rw [Point.add_self_of_Y_ne hy] at hQ
      exact absurd hQ (Point.some_ne_zero _)
  · rintro (rfl | rfl)
    · exact nsmul_zero 2
    · exact two_nsmul_T2_M17

private theorem not_isSquare_eight : ¬ IsSquare (8 : ℚ) := by
  rw [show (8 : ℚ) = ((8 : ℤ) : ℚ) by norm_num, Rat.isSquare_intCast_iff]
  rintro ⟨r, hr⟩
  have h1 : r ≤ 3 := by nlinarith
  have h2 : -3 ≤ r := by nlinarith
  interval_cases r <;> omega

/-- **`T2 = (−20, 0)` is not twice a rational point.** -/
theorem two_nsmul_ne_T2 (Q : (M17⁄ℚ).toAffine.Point) : 2 • Q ≠ T2_M17 := by
  intro hQ
  rcases Q with _ | ⟨x, y, h⟩
  · rw [show (Point.zero : (M17⁄ℚ).toAffine.Point) = 0 from rfl, nsmul_zero] at hQ
    exact Point.some_ne_zero _ hQ.symm
  rw [two_nsmul] at hQ
  by_cases hy : y = (M17⁄ℚ).toAffine.negY x y
  · rw [Point.add_self_of_Y_eq hy] at hQ
    exact Point.some_ne_zero _ hQ.symm
  rw [Point.add_self_of_Y_ne hy, T2_M17, Point.some.injEq] at hQ
  obtain ⟨hX, hY⟩ := hQ
  set ℓ := (M17⁄ℚ).toAffine.slope x x y y
  have he := equation_M17 h
  rw [negY_M17] at hy
  simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, WeierstrassCurve.baseChange,
    map_a₁, map_a₂, map_a₃] at hX hY
  norm_num at hX hY
  have hℓ2 : ℓ ^ 2 = 2 * x - 20 := by linear_combination hX
  have hyℓ : y = ℓ * (x + 20) := by
    rw [hX] at hY
    linear_combination -hY
  have hcub : (x + 20) * ((x - 14) * (x + 54)) = 0 := by
    linear_combination (-(x + 20) ^ 2) * hℓ2 - (y + ℓ * (x + 20)) * hyℓ + he
  rcases mul_eq_zero.mp hcub with h20 | h
  · have : y = 0 := by rw [hyℓ, h20, mul_zero]
    exact hy (by rw [this]; ring)
  rcases mul_eq_zero.mp h with h14 | h54
  · have h8 : ℓ ^ 2 = 8 := by rw [hℓ2]; linarith
    exact not_isSquare_eight ⟨ℓ, by rw [← h8]; ring⟩
  · have : ℓ ^ 2 = -128 := by rw [hℓ2]; linarith
    nlinarith [sq_nonneg ℓ]

/-! ### The torsion subgroup -/

theorem four_nsmul_eq_zero_of_isOfFinAddOrder {Q : (M17⁄ℚ).toAffine.Point}
    (hQ : IsOfFinAddOrder Q) : 4 • Q = 0 := by
  have hmem : Q ∈ AddCommGroup.torsion (M17⁄ℚ).toAffine.Point :=
    (AddCommGroup.mem_torsion _).mpr hQ
  have hcard := card_nsmul_eq_zero' (x := (⟨Q, hmem⟩ : AddCommGroup.torsion (M17⁄ℚ).toAffine.Point))
  obtain ⟨k, hk⟩ := card_torsion_M17_dvd_four
  have h4sub : 4 • (⟨Q, hmem⟩ : AddCommGroup.torsion (M17⁄ℚ).toAffine.Point) = 0 := by
    rw [hk, mul_nsmul, hcard, smul_zero]
  exact congrArg Subtype.val h4sub

/-- **`M17(ℚ)_tors = {0, (−20, 0)}`.** -/
theorem mem_torsion_M17_iff (Q : (M17⁄ℚ).toAffine.Point) :
    IsOfFinAddOrder Q ↔ Q = 0 ∨ Q = T2_M17 := by
  constructor
  · intro hQ
    have h4 := four_nsmul_eq_zero_of_isOfFinAddOrder hQ
    have h2 : 2 • (2 • Q) = 0 := by rw [smul_smul]; exact h4
    rcases (two_nsmul_eq_zero_iff (2 • Q)).mp h2 with h | h
    · exact (two_nsmul_eq_zero_iff Q).mp h
    · exact absurd h (two_nsmul_ne_T2 Q)
  · rintro (rfl | rfl)
    · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, nsmul_zero 1⟩
    · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by norm_num, two_nsmul_T2_M17⟩

/-- **`M17(ℚ)_tors = ℤ/2 · T2`.** -/
theorem torsion_M17 :
    AddCommGroup.torsion (M17⁄ℚ).toAffine.Point = AddSubgroup.zmultiples T2_M17 := by
  ext Q
  rw [AddCommGroup.mem_torsion, mem_torsion_M17_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, zero_zsmul _⟩
    · exact ⟨1, one_zsmul _⟩
  · rintro ⟨k, rfl⟩
    have h2 : (2 : ℤ) • T2_M17 = 0 := by rw [two_zsmul, ← two_nsmul, two_nsmul_T2_M17]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, mul_comm, ← smul_smul, h2, zsmul_zero]
    · right
      rw [add_zsmul, mul_comm, ← smul_smul, h2, zsmul_zero, zero_add, one_zsmul]

/-! ### The generator -/

theorem T2_ne_zero : T2_M17 ≠ 0 := Point.some_ne_zero _

private theorem negY_Pm17_add_T2_zmod_three :
    ((-340 : ℤ) : ZMod 3) ≠
      (M17.map (Int.castRingHom (ZMod 3))).toAffine.negY ((48 : ℤ) : ZMod 3) ((-340 : ℤ) : ZMod 3) := by
  simp only [Affine.negY, map_a₁, map_a₃]
  decide

private theorem nonsingular_Pm17_add_T2_zmod_three :
    (M17.map (Int.castRingHom (ZMod 3))).toAffine.Nonsingular
      ((48 : ℤ) : ZMod 3) ((-340 : ℤ) : ZMod 3) := by
  rw [nonsingular_iff, equation_iff]
  decide +kernel

/-- **`Pm17 + T2 = (48, −340)` is not divisible by `2`**: `#M17(𝔽₃) = 4` and `(48, −340) ≡ (0, 2)`
has order `4` in `M17(𝔽₃)`. -/
theorem two_nsmul_ne_Pm17_add_T2 (S : (M17⁄ℚ).toAffine.Point) : 2 • S ≠ Pm17 + T2_M17 := by
  rw [Pm17_add_T2]
  exact nsmul_ne_some_of_card M17 3 (by rw [Δ_M17]; norm_num)
    nonsingular_Pm17_add_T2 nonsingular_Pm17_add_T2_zmod_three (p := 2) (m := 2)
    (by rw [card_M17_zmod_three]) (by
      rw [two_nsmul, Point.add_self_of_Y_ne negY_Pm17_add_T2_zmod_three]
      exact Point.some_ne_zero _) S

theorem odd_nsmul_T2 {q : ℕ} (hq : Odd q) : q • T2_M17 = T2_M17 := by
  obtain ⟨k, rfl⟩ := hq
  rw [add_nsmul, mul_comm, ← smul_smul, two_nsmul_T2_M17, nsmul_zero, zero_add, one_nsmul]

theorem three_le_of_prime_of_odd {q : ℕ} (hq : q.Prime) (hodd : Odd q) : 3 ≤ q := by
  have h2 := hq.two_le
  have hne : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_odd_iff_even.2 even_two) hodd
  omega

/-- No prime multiple of a rational point is `Pm17` or `Pm17 + T2`. -/
theorem prime_nsmul_ne_Pm17_add {q : ℕ} (hq : q.Prime) (y t : (M17⁄ℚ).toAffine.Point)
    (ht : IsOfFinAddOrder t) : q • y ≠ Pm17 + t := by
  rcases (mem_torsion_M17_iff t).mp ht with rfl | rfl
  · rw [add_zero]
    rcases hq.eq_two_or_odd' with rfl | hodd
    · exact two_nsmul_ne_Pm17 y
    · exact nsmul_ne_Pm17 (three_le_of_prime_of_odd hq hodd) y
  · rcases hq.eq_two_or_odd' with rfl | hodd
    · exact two_nsmul_ne_Pm17_add_T2 y
    · intro h
      refine nsmul_ne_Pm17 (three_le_of_prime_of_odd hq hodd) (y - T2_M17) ?_
      rw [nsmul_sub, h, odd_nsmul_T2 hodd, add_sub_cancel_right]

/-- **`M17(ℚ) = ℤ·(−3, 85) + ℤ·(−20, 0)`.** -/
theorem zmultiples_Pm17_sup_zmultiples_T2_eq_top :
    AddSubgroup.zmultiples Pm17 ⊔ AddSubgroup.zmultiples T2_M17 = ⊤ := by
  rw [← torsion_M17]
  exact sup_torsion_eq_top_of_forall_prime_nsmul_ne finrank_point_twist17_eq_one
    not_isOfFinAddOrder_Pm17 fun q hq y t ht ↦ prime_nsmul_ne_Pm17_add hq y t ht

/-- **The sum is direct**: `ℤ·Pm17 ∩ {0, T2} = 0`. -/
theorem zmultiples_Pm17_inf_zmultiples_T2_eq_bot :
    AddSubgroup.zmultiples Pm17 ⊓ AddSubgroup.zmultiples T2_M17 = ⊥ := by
  rw [← torsion_M17, eq_bot_iff]
  rintro Q ⟨hQ, ht⟩
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
  have ht' : IsOfFinAddOrder (n • Pm17) := (AddCommGroup.mem_torsion _).mp ht
  obtain ⟨m, hm, hmn⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp ht'
  rw [← mul_zsmul] at hmn
  by_cases hn : n = 0
  · rw [hn, zero_zsmul]; exact AddSubgroup.zero_mem _
  · exact absurd (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨m * n, mul_ne_zero hm hn, hmn⟩)
      not_isOfFinAddOrder_Pm17

/-- **Every rational point of `M17` is `n·(−3, 85)` or `n·(−3, 85) + (−20, 0)`** (existence;
uniqueness is `zsmul_Pm17_add_injective`). -/
theorem exists_eq_zsmul_Pm17 (P : (M17⁄ℚ).toAffine.Point) :
    ∃ n : ℤ, P = n • Pm17 ∨ P = n • Pm17 + T2_M17 := by
  have hP : P ∈ AddSubgroup.zmultiples Pm17 ⊔ AddSubgroup.zmultiples T2_M17 := by
    rw [zmultiples_Pm17_sup_zmultiples_T2_eq_top]; exact AddSubgroup.mem_top P
  obtain ⟨a, ha, t, ht, rfl⟩ := AddSubgroup.mem_sup.mp hP
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  rw [← torsion_M17, AddCommGroup.mem_torsion, mem_torsion_M17_iff] at ht
  rcases ht with rfl | rfl
  · exact ⟨n, Or.inl (add_zero _)⟩
  · exact ⟨n, Or.inr rfl⟩

/-- Uniqueness: `n • Pm17 + ε • T2 = n' • Pm17 + ε' • T2` forces `n = n'` and `ε = ε'`. -/
theorem zsmul_Pm17_add_injective {n n' : ℤ} {ε ε' : Bool}
    (h : n • Pm17 + (if ε then T2_M17 else 0) = n' • Pm17 + (if ε' then T2_M17 else 0)) :
    n = n' ∧ ε = ε' := by
  have hmem : (n - n') • Pm17 ∈ AddSubgroup.zmultiples Pm17 ⊓ AddSubgroup.zmultiples T2_M17 := by
    refine ⟨AddSubgroup.zsmul_mem_zmultiples _ _, ?_⟩
    have : (n - n') • Pm17 = (if ε' then T2_M17 else 0) - (if ε then T2_M17 else 0) := by
      rw [sub_zsmul, eq_sub_of_add_eq h]
      abel
    rw [this]
    refine AddSubgroup.sub_mem _ ?_ ?_ <;> split_ifs <;>
      first | exact AddSubgroup.mem_zmultiples _ | exact AddSubgroup.zero_mem _
  rw [zmultiples_Pm17_inf_zmultiples_T2_eq_bot, AddSubgroup.mem_bot] at hmem
  have hnn : n = n' := by
    by_contra hne
    exact not_isOfFinAddOrder_Pm17 (isOfFinAddOrder_iff_zsmul_eq_zero.mpr
      ⟨n - n', sub_ne_zero.mpr hne, hmem⟩)
  subst hnn
  refine ⟨rfl, ?_⟩
  rw [add_right_inj] at h
  cases ε <;> cases ε' <;> simp_all [T2_ne_zero, T2_ne_zero.symm]

end TauTrack.TwistFamily.Generator17
