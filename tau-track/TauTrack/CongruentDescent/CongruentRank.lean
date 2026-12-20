/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.CongruentDescent.RankBound
public import TauTrack.CongruentDescent.LocalObstructions
public import TauTrack.GrossZagier.TunnellCongruentNumber

/-!
# Rank zero for `E_n : y² = x³ - n²x` from local obstructions

`E_n = E_{0, -n²}` (`congruentCurve_eq_twoTorsionCurveQ`), with 2-isogenous curve
`E_{0, 4n²} : y² = x³ + 4n²x`. Descent via this 2-isogeny (`two_pow_finrank_mul_natCard_le`) gives

  `2^{rank E_n(ℚ)} · #E_n(ℚ)[2]  ≤  #S₁ · #S₂`,

and `#E_n(ℚ)[2] ≥ 4` (`O`, `(0, 0)`, `(±n, 0)`; `four_le_natCard_ker_two_congruentCurve`). The
torsion points contribute `{±1, ±n}` to `S₁` and `{1}` to `S₂`; so if every other squarefree
`d ∣ n` and every other positive squarefree `d ∣ 2n` is locally obstructed, the rank is `0`
(**`finrank_congruentCurve_eq_zero_of_local`**). Negative `d` on the second curve are obstructed
at `∞` (`not_quarticSoluble_real`).

The helpers at the end enumerate the divisors of `p`, `2p`, `pq`, `2pq`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine Module Polynomial
open TauCeti.GlobalNumberFields TauTrack.IsogenyBSD TauTrack.GrossZagier.TunnellCongruentNumber

namespace TauTrack.CongruentDescent

/-- `E_n` is `E_{0, -n²}`. -/
theorem congruentCurve_eq_twoTorsionCurveQ (n : ℕ) :
    congruentCurve n = twoTorsionCurveQ 0 (-(n : ℤ) ^ 2) := rfl

/-- `(x, 0)` with `x³ = n²x` has order dividing 2. -/
theorem mem_ker_two_congruentCurve {n : ℕ} {x : ℚ}
    (h : (congruentCurve n).toAffine.Nonsingular x 0) :
    Point.some x 0 h ∈ (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).ker := by
  rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul]
  exact Point.add_self_of_Y_eq (by simp [negY])

/-- **`#E_n(ℚ)[2] ≥ 4`**: `O`, `(0, 0)`, `(n, 0)`, `(-n, 0)`. -/
theorem four_le_natCard_ker_two_congruentCurve {n : ℕ} (hn : 0 < n)
    [Finite (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).ker] :
    4 ≤ Nat.card (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).ker := by
  have : NeZero n := ⟨hn.ne'⟩
  have hroot : ∀ x : ℚ, x ^ 3 - (n : ℚ) ^ 2 * x = 0 →
      (congruentCurve n).toAffine.f.eval x = 0 := fun x hx ↦ by
    rw [eval_f]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, congruentCurveInt, map_zero,
      map_neg, map_pow, map_natCast]
    linear_combination hx
  have h₀ := (congruentCurve n).toAffine.nonsingular_of_eval_f_eq_zero (hroot 0 (by ring))
  have h₁ := (congruentCurve n).toAffine.nonsingular_of_eval_f_eq_zero (hroot n (by ring))
  have h₂ := (congruentCurve n).toAffine.nonsingular_of_eval_f_eq_zero (hroot (-n) (by ring))
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  let g : Fin 4 → (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).ker :=
    ![0, ⟨_, mem_ker_two_congruentCurve h₀⟩, ⟨_, mem_ker_two_congruentCurve h₁⟩,
      ⟨_, mem_ker_two_congruentCurve h₂⟩]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢ <;>
      first
      | exact absurd (congrArg Subtype.val hij).symm (Point.some_ne_zero _)
      | exact absurd hij.symm hn0
      | (have := hn0; contrapose! this; linarith)
  simpa using Nat.card_le_card_of_injective g hg

/-- **The local conditions of the two descents on `E_n`**: the only squarefree `d ∣ n` with
`N² = dM⁴ - (n²/d)e⁴` locally soluble everywhere are `±1, ±n`, and the only positive squarefree
`d ∣ 2n` with `N² = dM⁴ + (4n²/d)e⁴` locally soluble everywhere is `1`. -/
abbrev CongruentLocal (n : ℕ) : Prop :=
  (∀ d : ℤ, Squarefree d → d ∣ n → QuarticSoluble 0 (-(n : ℤ) ^ 2) d →
      d = 1 ∨ d = -1 ∨ d = n ∨ d = -n) ∧
    (∀ d : ℤ, Squarefree d → 0 < d → d ∣ 2 * n → QuarticSoluble 0 (4 * (n : ℤ) ^ 2) d → d = 1)

/-- **Rank zero from local obstructions on `E_n`.** If the only squarefree `d ∣ n` with
`N² = dM⁴ - (n²/d)e⁴` locally soluble everywhere are `±1, ±n`, and the only positive squarefree
`d ∣ 2n` with `N² = dM⁴ + (4n²/d)e⁴` locally soluble everywhere is `1`, then `E_n(ℚ)` has rank 0. -/
theorem finrank_congruentCurve_eq_zero_of_local {n : ℕ} (hn : 0 < n)
    (h₁ : ∀ d : ℤ, Squarefree d → d ∣ n → QuarticSoluble 0 (-(n : ℤ) ^ 2) d →
      d = 1 ∨ d = -1 ∨ d = n ∨ d = -n)
    (h₂ : ∀ d : ℤ, Squarefree d → 0 < d → d ∣ 2 * n → QuarticSoluble 0 (4 * (n : ℤ) ^ 2) d →
      d = 1) :
    finrank ℤ (congruentCurve n).toAffine.Point = 0 := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hb : -(n : ℤ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hn0)
  have hd : (0 : ℤ) ^ 2 - 4 * -(n : ℤ) ^ 2 ≠ 0 := by
    have : (0 : ℤ) ^ 2 - 4 * -(n : ℤ) ^ 2 = 4 * (n : ℤ) ^ 2 := by ring
    rw [this]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hn0)
  have hnsq : ¬ IsSquare (((-(n : ℤ) ^ 2 : ℤ)) : ℚ) := by
    rintro ⟨r, hr⟩
    have h1 : (0 : ℚ) < (n : ℚ) ^ 2 := by exact_mod_cast pow_pos hn 2
    have h2 := mul_self_nonneg r
    push_cast at hr
    linarith
  obtain ⟨hpos, hle⟩ := two_pow_finrank_mul_natCard_le 0 (-(n : ℤ) ^ 2) hb hd hnsq
    {1, -1, (n : ℤ), -(n : ℤ)} {1}
    (fun d hsq _ hdvd hloc ↦ by
      have hdn : d ∣ (n : ℤ) := (hsq.dvd_pow_iff_dvd two_ne_zero).mp (dvd_neg.mp hdvd)
      rcases h₁ d hsq hdn hloc with h | h | h | h <;> simp [h])
    (fun d hsq hd0 hdvd hloc ↦ by
      have e₁ : (-2 * 0 : ℤ) = 0 := by ring
      have e₂ : (0 : ℤ) ^ 2 - 4 * -(n : ℤ) ^ 2 = 4 * (n : ℤ) ^ 2 := by ring
      rw [e₁, e₂] at hloc
      rw [e₂] at hdvd
      have hdvd' : d ∣ 2 * (n : ℤ) :=
        (hsq.dvd_pow_iff_dvd two_ne_zero).mp (by rw [mul_pow]; norm_num; exact hdvd)
      rcases lt_or_gt_of_ne hd0 with hneg | hpos
      · exact absurd hloc (not_quarticSoluble_real hneg (by positivity))
      · simp [h₂ d hsq hpos hdvd' hloc])
  rw [← congruentCurve_eq_twoTorsionCurveQ] at hpos hle
  have : Finite (nsmulAddMonoidHom (α := (congruentCurve n).toAffine.Point) 2).ker :=
    Nat.finite_of_card_ne_zero hpos.ne'
  have h4 := four_le_natCard_ker_two_congruentCurve hn
  have hS : ({1, -1, (n : ℤ), -(n : ℤ)} : Finset ℤ).card * ({1} : Finset ℤ).card ≤ 4 := by
    rw [Finset.card_singleton, mul_one]; exact Finset.card_le_four
  by_contra hr
  have h2 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  have h5 := Nat.mul_le_mul h2 h4
  omega

/-! ### Divisors -/

/-- The divisors of a prime, up to sign. -/
theorem int_dvd_prime {p : ℕ} (hp : p.Prime) {d : ℤ} (h : d ∣ (p : ℤ)) :
    d = 1 ∨ d = -1 ∨ d = p ∨ d = -p := by
  have h' : d.natAbs ∣ p := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  rcases hp.eq_one_or_self_of_dvd _ h' with h1 | h1 <;> rcases Int.natAbs_eq d with h2 | h2 <;>
    rw [h1] at h2 <;> simp [h2]

/-- The divisors of `m · k` for `m`, `k` positive: products of divisors. -/
theorem int_dvd_mul_of_pos {m k : ℕ} {d : ℤ} (h : d ∣ (m : ℤ) * k) :
    ∃ d₁ d₂ : ℕ, d₁ ∣ m ∧ d₂ ∣ k ∧ (d = d₁ * d₂ ∨ d = -(d₁ * d₂ : ℤ)) := by
  have h' : d.natAbs ∣ m * k := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_mul] using this
  obtain ⟨d₁, d₂, h₁, h₂, he⟩ := Nat.dvd_mul.mp h'
  refine ⟨d₁, d₂, h₁, h₂, ?_⟩
  rcases Int.natAbs_eq d with h3 | h3 <;> rw [← he] at h3 <;> push_cast at h3 <;> simp [h3]

end TauTrack.CongruentDescent
