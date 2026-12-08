import TauTrack.S73.BolzaTheta

/-!
# The six odd theta constants vanish; at Bolza's `Ω` exactly those (S77, 7 Dec 2026)

S73 §8.22 (`docs/S73-PLAN.md`, "the odd theta constants (which vanish) not stated").
`S73/BolzaTheta.lean` defines `θ[a; b](Ω) = ∑_{n ∈ ℤ²} exp(πi xᵀΩx + πi x·b)`, `x = n + a/2`,
and proves the ten even ones non-zero at Bolza's period matrix.

* `thTerm2_neg_sub`: **the symmetry `n ↦ −n − a`** sends `x = n + a/2` to `−x`; the quadratic
  part is unchanged and the linear part changes sign, so for integer `a, b` the term is multiplied
  by `e^{−2πi x·b} = e^{−πi a·b} = (−1)^{a·b}`.
* `θ₂_eq_zero_of_odd`: **for integer characteristics with `a·b` odd, `θ[a; b](Ω) = 0` for every
  `Ω`**: reindexing by the involution `n ↦ −n − a` gives `θ = −θ`. No convergence is needed.
* `oddChar`, `exists_oddChar_iff`, `θ₂_oddChar_eq_zero`: the six odd characteristics in `{0, 1}⁴`
  and their theta constants, at every `Ω`, in particular at Bolza's.
* `θ₂_Ω_eq_zero_iff`: **at Bolza's `Ω`, `θ[m](Ω) = 0` exactly for the six odd `m`**; the ten even
  ones are non-zero by `BolzaTheta.θ₂_evenChar_ne_zero`. By the classical criterion (a principally
  polarised abelian surface is a product of elliptic curves exactly when an even theta constant
  vanishes `[memory]`), this is the theta form of "Bolza's Jacobian is not a product".

Classical: Riemann (1857) and Krazer, *Lehrbuch der Thetafunktionen* (1903), for the parity of
theta with characteristics `[memory]`; Igusa (1962) for the vanishing of an even theta constant on
the products of elliptic curves `[memory]`. No novelty is claimed.
-/

open Complex Matrix
open scoped Real

namespace TauTrack.GenusTwo.BolzaOddTheta

open TauTrack.S73.BolzaTheta

/-- The involution `n ↦ −n − a` of `ℤ²`. -/
def negSub (a : Fin 2 → ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (-n.1 - a 0, -n.2 - a 1)
  invFun n := (-n.1 - a 0, -n.2 - a 1)
  left_inv n := by ext <;> simp
  right_inv n := by ext <;> simp

/-- **The symmetry `n ↦ −n − a`**: for integer `a, b` with `a·b` odd, the terms of `θ[a; b]` at
`n` and `−n − a` are opposite. -/
theorem thTerm2_neg_sub (a b : Fin 2 → ℤ) (hab : Odd (a 0 * b 0 + a 1 * b 1))
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (n : ℤ × ℤ) :
    thTerm2 (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) Ω (negSub a n) =
      -thTerm2 (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) Ω n := by
  obtain ⟨j, hj⟩ := hab
  have hm : ((a 0 : ℂ) * b 0 + a 1 * b 1) = 2 * j + 1 := by exact_mod_cast hj
  have key : π * I * (shiftPt (fun i => (a i : ℝ)) (negSub a n) ⬝ᵥ
        Ω *ᵥ shiftPt (fun i => (a i : ℝ)) (negSub a n)) +
      π * I * (shiftPt (fun i => (a i : ℝ)) (negSub a n) ⬝ᵥ fun i => ((b i : ℝ) : ℂ)) =
      (π * I * (shiftPt (fun i => (a i : ℝ)) n ⬝ᵥ Ω *ᵥ shiftPt (fun i => (a i : ℝ)) n) +
        π * I * (shiftPt (fun i => (a i : ℝ)) n ⬝ᵥ fun i => ((b i : ℝ) : ℂ))) +
      ((-(n.1 * b 0 + n.2 * b 1 + j) : ℤ) : ℂ) * (2 * π * I) + -(π * I) := by
    simp only [shiftPt, negSub, Equiv.coe_fn_mk, dotProduct, mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    linear_combination (-(π * I)) * hm
  rw [thTerm2, thTerm2, key, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_neg_pi_mul_I]
  ring

/-- **The odd theta constants vanish**: for integer `a, b` with `a·b` odd, `θ[a; b](Ω) = 0` for
every `Ω`. -/
theorem θ₂_eq_zero_of_odd (a b : Fin 2 → ℤ) (hab : Odd (a 0 * b 0 + a 1 * b 1))
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    θ₂ (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) Ω = 0 := by
  set f := thTerm2 (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) Ω with hf
  have e1 : θ₂ (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) Ω = ∑' n, f (negSub a n) :=
    ((negSub a).tsum_eq f).symm
  have e2 : ∑' n, f (negSub a n) = ∑' n, -f n :=
    tsum_congr fun n => thTerm2_neg_sub a b hab Ω n
  have e3 : ∑' n, -f n = -θ₂ (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) Ω := tsum_neg
  linear_combination (e1.trans (e2.trans e3)) / 2

/-! ## The six odd characteristics -/

/-- The six odd characteristics `(a, b) ∈ {0, 1}² × {0, 1}²` (`a₁b₁ + a₂b₂` odd). -/
def oddChar : Fin 6 → (Fin 2 → Fin 2) × (Fin 2 → Fin 2) :=
  ![(![1, 0], ![1, 0]), (![1, 0], ![1, 1]), (![0, 1], ![0, 1]), (![0, 1], ![1, 1]),
    (![1, 1], ![1, 0]), (![1, 1], ![0, 1])]

theorem oddChar_injective : Function.Injective oddChar := by decide

/-- `oddChar` lists exactly the odd characteristics. -/
theorem exists_oddChar_iff (m : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    (∃ i, oddChar i = m) ↔
      ((m.1 0).val * (m.2 0).val + (m.1 1).val * (m.2 1).val) % 2 = 1 := by
  revert m
  decide

theorem toR_eq (a : Fin 2 → Fin 2) : toR a = fun i => (((a i).val : ℤ) : ℝ) := by
  funext i
  simp [toR]

/-- **Every odd theta constant vanishes**, at every `Ω`. -/
theorem θ₂_toR_eq_zero_of_odd (m : (Fin 2 → Fin 2) × (Fin 2 → Fin 2))
    (hm : ((m.1 0).val * (m.2 0).val + (m.1 1).val * (m.2 1).val) % 2 = 1)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) : θ₂ (toR m.1) (toR m.2) Ω = 0 := by
  rw [toR_eq, toR_eq]
  refine θ₂_eq_zero_of_odd _ _ ?_ Ω
  rw [Int.odd_iff]
  exact_mod_cast hm

/-- **The six odd theta constants vanish**, at every `Ω`. -/
theorem θ₂_oddChar_eq_zero (i : Fin 6) (Ω : Matrix (Fin 2) (Fin 2) ℂ) :
    θ₂ (toR (oddChar i).1) (toR (oddChar i).2) Ω = 0 :=
  θ₂_toR_eq_zero_of_odd _ ((exists_oddChar_iff _).mp ⟨i, rfl⟩) Ω

/-- **At Bolza's `Ω`, `θ[m](Ω) = 0` exactly for the six odd characteristics.** -/
theorem θ₂_Ω_eq_zero_iff (m : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) :
    θ₂ (toR m.1) (toR m.2) S73.BolzaPeriod.Ω = 0 ↔
      ((m.1 0).val * (m.2 0).val + (m.1 1).val * (m.2 1).val) % 2 = 1 := by
  refine ⟨fun h => ?_, fun hm => θ₂_toR_eq_zero_of_odd m hm _⟩
  by_contra hodd
  have heven : ((m.1 0).val * (m.2 0).val + (m.1 1).val * (m.2 1).val) % 2 = 0 := by omega
  obtain ⟨i, rfl⟩ := (exists_evenChar_iff m).mpr heven
  exact θ₂_evenChar_ne_zero i h

end TauTrack.GenusTwo.BolzaOddTheta
