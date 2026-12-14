import TauTrack.Hub.SchottkyGenusTwo

/-!
# The Schottky polynomial of genus three: `(Σ Q⁴)² − 8 Σ Q⁸ = −336 · (A² + B² + C² − 2AB − 2AC − 2BC)`

`Hub/SchottkyGenusTwo.lean` proves `4ⁿ J⁽ⁿ⁾(Z) = (Σ Q⁴)² − 2ⁿ Σ Q⁸` at the second order theta
constants, `Q_{e,s} = Σ_α (−1)^{s·α} X_α X_{α+e}`, in every degree. In degree 3 the right side is a
non-zero polynomial of degree 16 in the eight variables `X_α`. This file proves, as an identity of
polynomials in the eight variables (`powerSum_schottky_fin_three`),

  `(Σ_{e,s} Q_{e,s}⁴)² − 8 Σ_{e,s} Q_{e,s}⁸ = −336 · (A² + B² + C² − 2AB − 2AC − 2BC)`,

  `A = Π_{s ∈ ⟨e₂, e₃⟩} Q_{0,s}`, `B = Π_{s ∈ e₁ + ⟨e₂, e₃⟩} Q_{0,s}`, `C = Π_{s ∈ ⟨e₂, e₃⟩} Q_{e₁,s}`.

The right side is `−336 (√A + √B + √C)(√A + √B − √C)(√A − √B + √C)(√A − √B − √C)`: it vanishes as
soon as `A = r₁²`, `B = r₂²`, `C = r₃²` with `r₁ = r₂ + r₃` (`rationalised_eq_zero`).

**How the identity is checked without expanding degree 16 in eight variables.** Write
`U_i = X_{0i}`, `V_i = X_{1i}` (`i ∈ (ℤ/2)²`, numbered `0, 1, 2, 3`). The 36 non-zero `Q_{e,s}` fall
into nine quadruples, each the Hadamard transform over `(ℤ/2)²` of a vector `h` of length four
(`quadSum`, `powerSum_fin_three`):

* `e = 0`: `h = a`, `a_i = U_i² + V_i²`, and `h = b`, `b_i = U_i² − V_i²`;
* `e = e₁`: `h = c`, `c_i = 2 U_i V_i`;
* the six other `e`: `h` is twice the four products `X_α X_{α+e}`.

The power sums of a Hadamard quadruple of orders 4 and 8 are polynomials `F4`, `F8` in the squares
`h_i²` and the product `h₀h₁h₂h₃` (`quad4`, `quad8`: four variables). For the seven quadruples with
`e ≠ 0` the product is the same number `ω = 16 Π_α X_α`, and all the squares are polynomials in
`a, b`: `c_i² = a_i² − b_i²`, `(2U_iU_j)² = (a_i + b_i)(a_j + b_j)`, and so on. In the nine
variables `a₀, …, a₃, b₀, …, b₃, ω`, subject to `ω² = Π (a_i² − b_i²)`, both sides are small
(136 and 122 monomials), and the identity is `linear_combination 473088 * hω` (`poly_abw`).

Script: `scripts/numerics/schottky_genus3_relation.py` (assertion B, exact integers, in the eight
variables `X_α`).

Classical: the relation of degree 16 among the second order theta constants of genus three is
Schottky's / Igusa's (Igusa 1981, cited from memory). The organisation by Hadamard quadruples is
ours. No novelty claimed.
-/

set_option linter.unusedSectionVars false

namespace TauTrack.Hub.SchottkyGenusThree

open TauTrack.Hub.SchottkyGenusTwo TauTrack.Hub.CodeTheta

/-! ## Hadamard quadruples -/

/-- The power sum of order `k` of the Hadamard transform over `(ℤ/2)²` of `(h₀, h₁, h₂, h₃)`. -/
noncomputable def quadSum (k : ℕ) (h0 h1 h2 h3 : ℂ) : ℂ :=
  (h0 + h1 + h2 + h3) ^ k + (h0 - h1 + h2 - h3) ^ k + (h0 + h1 - h2 - h3) ^ k +
    (h0 - h1 - h2 + h3) ^ k

/-- The norm form of `(ℤ/2)²`: the product of the Hadamard transform of `(h₀, h₁, h₂, h₃)`. -/
noncomputable def N4 (h0 h1 h2 h3 : ℂ) : ℂ :=
  (h0 + h1 + h2 + h3) * (h0 - h1 + h2 - h3) * (h0 + h1 - h2 - h3) * (h0 - h1 - h2 + h3)

/-- The fourth power sum of a Hadamard quadruple, in the squares `g_i = h_i²` and the product
`π = h₀h₁h₂h₃`. -/
noncomputable def F4 (g0 g1 g2 g3 π : ℂ) : ℂ :=
  4 * (g0 ^ 2 + g1 ^ 2 + g2 ^ 2 + g3 ^ 2 +
    6 * (g0 * g1 + g0 * g2 + g0 * g3 + g1 * g2 + g1 * g3 + g2 * g3) + 24 * π)

/-- The eighth power sum of a Hadamard quadruple, in the squares `g_i = h_i²` and the product
`π = h₀h₁h₂h₃`. -/
noncomputable def F8 (g0 g1 g2 g3 π : ℂ) : ℂ :=
  4 * (g0 ^ 4 + g1 ^ 4 + g2 ^ 4 + g3 ^ 4 +
    28 * (g0 ^ 3 * (g1 + g2 + g3) + g1 ^ 3 * (g0 + g2 + g3) + g2 ^ 3 * (g0 + g1 + g3) +
      g3 ^ 3 * (g0 + g1 + g2)) +
    70 * (g0 ^ 2 * g1 ^ 2 + g0 ^ 2 * g2 ^ 2 + g0 ^ 2 * g3 ^ 2 + g1 ^ 2 * g2 ^ 2 + g1 ^ 2 * g3 ^ 2 +
      g2 ^ 2 * g3 ^ 2) +
    420 * (g0 ^ 2 * (g1 * g2 + g1 * g3 + g2 * g3) + g1 ^ 2 * (g0 * g2 + g0 * g3 + g2 * g3) +
      g2 ^ 2 * (g0 * g1 + g0 * g3 + g1 * g3) + g3 ^ 2 * (g0 * g1 + g0 * g2 + g1 * g2)) +
    2520 * (g0 * g1 * g2 * g3) +
    π * (336 * (g0 ^ 2 + g1 ^ 2 + g2 ^ 2 + g3 ^ 2) +
      1120 * (g0 * g1 + g0 * g2 + g0 * g3 + g1 * g2 + g1 * g3 + g2 * g3)))

theorem quad4 {h0 h1 h2 h3 g0 g1 g2 g3 π : ℂ} (e0 : h0 ^ 2 = g0) (e1 : h1 ^ 2 = g1)
    (e2 : h2 ^ 2 = g2) (e3 : h3 ^ 2 = g3) (eπ : h0 * h1 * h2 * h3 = π) :
    quadSum 4 h0 h1 h2 h3 = F4 g0 g1 g2 g3 π := by
  subst e0 e1 e2 e3 eπ
  rw [quadSum, F4]
  ring

theorem quad8 {h0 h1 h2 h3 g0 g1 g2 g3 π : ℂ} (e0 : h0 ^ 2 = g0) (e1 : h1 ^ 2 = g1)
    (e2 : h2 ^ 2 = g2) (e3 : h3 ^ 2 = g3) (eπ : h0 * h1 * h2 * h3 = π) :
    quadSum 8 h0 h1 h2 h3 = F8 g0 g1 g2 g3 π := by
  subst e0 e1 e2 e3 eπ
  rw [quadSum, F8]
  ring

/-! ## The identity in the nine variables `a, b, ω` -/

/-- The sum of `F` over the nine quadruples, in the variables `a_i = U_i² + V_i²`,
`b_i = U_i² − V_i²`, `ω = 16 Π U_i V_i`. -/
noncomputable def tot (F : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) (a0 a1 a2 a3 b0 b1 b2 b3 ω : ℂ) : ℂ :=
  F (a0 ^ 2) (a1 ^ 2) (a2 ^ 2) (a3 ^ 2) (a0 * a1 * a2 * a3) +
  F (b0 ^ 2) (b1 ^ 2) (b2 ^ 2) (b3 ^ 2) (b0 * b1 * b2 * b3) +
  F (a0 ^ 2 - b0 ^ 2) (a1 ^ 2 - b1 ^ 2) (a2 ^ 2 - b2 ^ 2) (a3 ^ 2 - b3 ^ 2) ω +
  F ((a0 + b0) * (a1 + b1)) ((a2 + b2) * (a3 + b3)) ((a0 - b0) * (a1 - b1))
    ((a2 - b2) * (a3 - b3)) ω +
  F ((a0 + b0) * (a1 - b1)) ((a1 + b1) * (a0 - b0)) ((a2 + b2) * (a3 - b3))
    ((a3 + b3) * (a2 - b2)) ω +
  F ((a0 + b0) * (a2 + b2)) ((a1 + b1) * (a3 + b3)) ((a0 - b0) * (a2 - b2))
    ((a1 - b1) * (a3 - b3)) ω +
  F ((a0 + b0) * (a2 - b2)) ((a2 + b2) * (a0 - b0)) ((a1 + b1) * (a3 - b3))
    ((a3 + b3) * (a1 - b1)) ω +
  F ((a0 + b0) * (a3 + b3)) ((a1 + b1) * (a2 + b2)) ((a0 - b0) * (a3 - b3))
    ((a1 - b1) * (a2 - b2)) ω +
  F ((a0 + b0) * (a3 - b3)) ((a3 + b3) * (a0 - b0)) ((a1 + b1) * (a2 - b2))
    ((a2 + b2) * (a1 - b1)) ω

/-- The norm form of `c`, `c_i² = a_i² − b_i²`, `Π c_i = ω`, in the variables `a, b, ω`. -/
noncomputable def normC (a0 a1 a2 a3 b0 b1 b2 b3 ω : ℂ) : ℂ :=
  (a0 ^ 2 - b0 ^ 2) ^ 2 + (a1 ^ 2 - b1 ^ 2) ^ 2 + (a2 ^ 2 - b2 ^ 2) ^ 2 + (a3 ^ 2 - b3 ^ 2) ^ 2 -
    2 * ((a0 ^ 2 - b0 ^ 2) * (a1 ^ 2 - b1 ^ 2) + (a0 ^ 2 - b0 ^ 2) * (a2 ^ 2 - b2 ^ 2) +
      (a0 ^ 2 - b0 ^ 2) * (a3 ^ 2 - b3 ^ 2) + (a1 ^ 2 - b1 ^ 2) * (a2 ^ 2 - b2 ^ 2) +
      (a1 ^ 2 - b1 ^ 2) * (a3 ^ 2 - b3 ^ 2) + (a2 ^ 2 - b2 ^ 2) * (a3 ^ 2 - b3 ^ 2)) + 8 * ω

set_option maxHeartbeats 1600000 in
-- one normalisation in nine variables (136 monomials on the left, 122 on the right)
/-- **The Schottky polynomial of genus three in the variables `a, b, ω`.** -/
theorem poly_abw (a0 a1 a2 a3 b0 b1 b2 b3 ω : ℂ)
    (hω : ω ^ 2 = (a0 ^ 2 - b0 ^ 2) * (a1 ^ 2 - b1 ^ 2) * (a2 ^ 2 - b2 ^ 2) * (a3 ^ 2 - b3 ^ 2)) :
    tot F4 a0 a1 a2 a3 b0 b1 b2 b3 ω ^ 2 - 8 * tot F8 a0 a1 a2 a3 b0 b1 b2 b3 ω =
      -336 * (N4 a0 a1 a2 a3 ^ 2 + N4 b0 b1 b2 b3 ^ 2 + normC a0 a1 a2 a3 b0 b1 b2 b3 ω ^ 2 -
        2 * N4 a0 a1 a2 a3 * N4 b0 b1 b2 b3 -
        2 * N4 a0 a1 a2 a3 * normC a0 a1 a2 a3 b0 b1 b2 b3 ω -
        2 * N4 b0 b1 b2 b3 * normC a0 a1 a2 a3 b0 b1 b2 b3 ω) := by
  simp only [tot, F4, F8, N4, normC]
  linear_combination 473088 * hω

/-! ## The power sums of genus three as nine quadruples -/

/-- The power sum of order `k` of genus three, in the eight values `U_i = X_{0i}`, `V_i = X_{1i}`:
nine Hadamard quadruples and 28 vanishing terms. -/
noncomputable def cubeSum (k : ℕ) (U0 U1 U2 U3 V0 V1 V2 V3 : ℂ) : ℂ :=
  quadSum k (U0 ^ 2 + V0 ^ 2) (U1 ^ 2 + V1 ^ 2) (U2 ^ 2 + V2 ^ 2) (U3 ^ 2 + V3 ^ 2) +
  quadSum k (U0 ^ 2 - V0 ^ 2) (U1 ^ 2 - V1 ^ 2) (U2 ^ 2 - V2 ^ 2) (U3 ^ 2 - V3 ^ 2) +
  quadSum k (2 * U0 * V0) (2 * U1 * V1) (2 * U2 * V2) (2 * U3 * V3) +
  quadSum k (2 * U0 * U1) (2 * U2 * U3) (2 * V0 * V1) (2 * V2 * V3) +
  quadSum k (2 * U0 * V1) (2 * U1 * V0) (2 * U2 * V3) (2 * U3 * V2) +
  quadSum k (2 * U0 * U2) (2 * U1 * U3) (2 * V0 * V2) (2 * V1 * V3) +
  quadSum k (2 * U0 * V2) (2 * U2 * V0) (2 * U1 * V3) (2 * U3 * V1) +
  quadSum k (2 * U0 * U3) (2 * U1 * U2) (2 * V0 * V3) (2 * V1 * V2) +
  quadSum k (2 * U0 * V3) (2 * U3 * V0) (2 * U1 * V2) (2 * U2 * V1) +
  28 * (0 : ℂ) ^ k

theorem sum_fin_three_zmod2 (F : (Fin 3 → ZMod 2) → ℂ) :
    ∑ a, F a = F ![0, 0, 0] + F ![0, 0, 1] + F ![0, 1, 0] + F ![0, 1, 1] + F ![1, 0, 0] +
      F ![1, 0, 1] + F ![1, 1, 0] + F ![1, 1, 1] := by
  rw [← (Fin.consEquiv fun _ : Fin 3 => ZMod 2).sum_comp F, Fintype.sum_prod_type]
  simp only [sum_zmod2, sum_fin_two_zmod2, Fin.consEquiv_apply]
  simp only [Matrix.vecCons]
  ring

/-- The form `Q_{e,s}(X) = Σ_α (−1)^{s·α} X_α X_{α+e}`: at the second order theta constants, the
square of the thetanull of characteristic `(e, s)`. -/
noncomputable def qForm {n : Type*} [Fintype n] [DecidableEq n] (X : (n → ZMod 2) → ℂ)
    (e s : n → ZMod 2) : ℂ :=
  ∑ α, sgn s α * (X α * X (α + e))

theorem powerSum_eq_sum_qForm {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ)
    (X : (n → ZMod 2) → ℂ) : powerSum k X = ∑ e, ∑ s, qForm X e s ^ k := rfl

theorem powerSum_fin_three (k : ℕ) (X : (Fin 3 → ZMod 2) → ℂ) :
    powerSum k X = cubeSum k (X ![0, 0, 0]) (X ![0, 0, 1]) (X ![0, 1, 0]) (X ![0, 1, 1])
      (X ![1, 0, 0]) (X ![1, 0, 1]) (X ![1, 1, 0]) (X ![1, 1, 1]) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [powerSum, cubeSum, quadSum, sum_fin_three_zmod2, sgn, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_add_cons,
    Matrix.empty_add_empty, mul_zero, mul_one, add_zero, zero_add, h11, bitSgn_zero, bitSgn_one,
    one_mul, neg_mul, Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ## The identity in the eight variables -/

/-- **The Schottky polynomial of genus three in the eight values `U_i`, `V_i`.** -/
theorem cubeSum_schottky (U0 U1 U2 U3 V0 V1 V2 V3 : ℂ) :
    cubeSum 4 U0 U1 U2 U3 V0 V1 V2 V3 ^ 2 - 8 * cubeSum 8 U0 U1 U2 U3 V0 V1 V2 V3 =
      -336 * (N4 (U0 ^ 2 + V0 ^ 2) (U1 ^ 2 + V1 ^ 2) (U2 ^ 2 + V2 ^ 2) (U3 ^ 2 + V3 ^ 2) ^ 2 +
        N4 (U0 ^ 2 - V0 ^ 2) (U1 ^ 2 - V1 ^ 2) (U2 ^ 2 - V2 ^ 2) (U3 ^ 2 - V3 ^ 2) ^ 2 +
        N4 (2 * U0 * V0) (2 * U1 * V1) (2 * U2 * V2) (2 * U3 * V3) ^ 2 -
        2 * N4 (U0 ^ 2 + V0 ^ 2) (U1 ^ 2 + V1 ^ 2) (U2 ^ 2 + V2 ^ 2) (U3 ^ 2 + V3 ^ 2) *
          N4 (U0 ^ 2 - V0 ^ 2) (U1 ^ 2 - V1 ^ 2) (U2 ^ 2 - V2 ^ 2) (U3 ^ 2 - V3 ^ 2) -
        2 * N4 (U0 ^ 2 + V0 ^ 2) (U1 ^ 2 + V1 ^ 2) (U2 ^ 2 + V2 ^ 2) (U3 ^ 2 + V3 ^ 2) *
          N4 (2 * U0 * V0) (2 * U1 * V1) (2 * U2 * V2) (2 * U3 * V3) -
        2 * N4 (U0 ^ 2 - V0 ^ 2) (U1 ^ 2 - V1 ^ 2) (U2 ^ 2 - V2 ^ 2) (U3 ^ 2 - V3 ^ 2) *
          N4 (2 * U0 * V0) (2 * U1 * V1) (2 * U2 * V2) (2 * U3 * V3)) := by
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = U0 ^ 2 + V0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = U1 ^ 2 + V1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = U2 ^ 2 + V2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = U3 ^ 2 + V3 ^ 2 := ⟨_, rfl⟩
  obtain ⟨b0, hb0⟩ : ∃ b0, b0 = U0 ^ 2 - V0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = U1 ^ 2 - V1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = U2 ^ 2 - V2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ b3, b3 = U3 ^ 2 - V3 ^ 2 := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = 16 * (U0 * U1 * U2 * U3 * V0 * V1 * V2 * V3) := ⟨_, rfl⟩
  have hω2 : ω ^ 2 =
      (a0 ^ 2 - b0 ^ 2) * (a1 ^ 2 - b1 ^ 2) * (a2 ^ 2 - b2 ^ 2) * (a3 ^ 2 - b3 ^ 2) := by
    rw [hω, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; ring
  have hC : N4 (2 * U0 * V0) (2 * U1 * V1) (2 * U2 * V2) (2 * U3 * V3) =
      normC a0 a1 a2 a3 b0 b1 b2 b3 ω := by
    rw [N4, normC, hω, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; ring
  have h4 : cubeSum 4 U0 U1 U2 U3 V0 V1 V2 V3 = tot F4 a0 a1 a2 a3 b0 b1 b2 b3 ω := by
    rw [cubeSum, tot, ← ha0, ← ha1, ← ha2, ← ha3, ← hb0, ← hb1, ← hb2, ← hb3,
      quad4 (h0 := a0) rfl rfl rfl rfl rfl, quad4 (h0 := b0) rfl rfl rfl rfl rfl,
      quad4 (h0 := 2 * U0 * V0) (g0 := a0 ^ 2 - b0 ^ 2) (g1 := a1 ^ 2 - b1 ^ 2)
        (g2 := a2 ^ 2 - b2 ^ 2) (g3 := a3 ^ 2 - b3 ^ 2) (π := ω)
        (by rw [ha0, hb0]; ring) (by rw [ha1, hb1]; ring) (by rw [ha2, hb2]; ring)
        (by rw [ha3, hb3]; ring) (by rw [hω]; ring),
      quad4 (h0 := 2 * U0 * U1) (g0 := (a0 + b0) * (a1 + b1)) (g1 := (a2 + b2) * (a3 + b3))
        (g2 := (a0 - b0) * (a1 - b1)) (g3 := (a2 - b2) * (a3 - b3)) (π := ω)
        (by rw [ha0, hb0, ha1, hb1]; ring) (by rw [ha2, hb2, ha3, hb3]; ring)
        (by rw [ha0, hb0, ha1, hb1]; ring) (by rw [ha2, hb2, ha3, hb3]; ring) (by rw [hω]; ring),
      quad4 (h0 := 2 * U0 * V1) (g0 := (a0 + b0) * (a1 - b1)) (g1 := (a1 + b1) * (a0 - b0))
        (g2 := (a2 + b2) * (a3 - b3)) (g3 := (a3 + b3) * (a2 - b2)) (π := ω)
        (by rw [ha0, hb0, ha1, hb1]; ring) (by rw [ha0, hb0, ha1, hb1]; ring)
        (by rw [ha2, hb2, ha3, hb3]; ring) (by rw [ha2, hb2, ha3, hb3]; ring) (by rw [hω]; ring),
      quad4 (h0 := 2 * U0 * U2) (g0 := (a0 + b0) * (a2 + b2)) (g1 := (a1 + b1) * (a3 + b3))
        (g2 := (a0 - b0) * (a2 - b2)) (g3 := (a1 - b1) * (a3 - b3)) (π := ω)
        (by rw [ha0, hb0, ha2, hb2]; ring) (by rw [ha1, hb1, ha3, hb3]; ring)
        (by rw [ha0, hb0, ha2, hb2]; ring) (by rw [ha1, hb1, ha3, hb3]; ring) (by rw [hω]; ring),
      quad4 (h0 := 2 * U0 * V2) (g0 := (a0 + b0) * (a2 - b2)) (g1 := (a2 + b2) * (a0 - b0))
        (g2 := (a1 + b1) * (a3 - b3)) (g3 := (a3 + b3) * (a1 - b1)) (π := ω)
        (by rw [ha0, hb0, ha2, hb2]; ring) (by rw [ha0, hb0, ha2, hb2]; ring)
        (by rw [ha1, hb1, ha3, hb3]; ring) (by rw [ha1, hb1, ha3, hb3]; ring) (by rw [hω]; ring),
      quad4 (h0 := 2 * U0 * U3) (g0 := (a0 + b0) * (a3 + b3)) (g1 := (a1 + b1) * (a2 + b2))
        (g2 := (a0 - b0) * (a3 - b3)) (g3 := (a1 - b1) * (a2 - b2)) (π := ω)
        (by rw [ha0, hb0, ha3, hb3]; ring) (by rw [ha1, hb1, ha2, hb2]; ring)
        (by rw [ha0, hb0, ha3, hb3]; ring) (by rw [ha1, hb1, ha2, hb2]; ring) (by rw [hω]; ring),
      quad4 (h0 := 2 * U0 * V3) (g0 := (a0 + b0) * (a3 - b3)) (g1 := (a3 + b3) * (a0 - b0))
        (g2 := (a1 + b1) * (a2 - b2)) (g3 := (a2 + b2) * (a1 - b1)) (π := ω)
        (by rw [ha0, hb0, ha3, hb3]; ring) (by rw [ha0, hb0, ha3, hb3]; ring)
        (by rw [ha1, hb1, ha2, hb2]; ring) (by rw [ha1, hb1, ha2, hb2]; ring) (by rw [hω]; ring)]
    norm_num
  have h8 : cubeSum 8 U0 U1 U2 U3 V0 V1 V2 V3 = tot F8 a0 a1 a2 a3 b0 b1 b2 b3 ω := by
    rw [cubeSum, tot, ← ha0, ← ha1, ← ha2, ← ha3, ← hb0, ← hb1, ← hb2, ← hb3,
      quad8 (h0 := a0) rfl rfl rfl rfl rfl, quad8 (h0 := b0) rfl rfl rfl rfl rfl,
      quad8 (h0 := 2 * U0 * V0) (g0 := a0 ^ 2 - b0 ^ 2) (g1 := a1 ^ 2 - b1 ^ 2)
        (g2 := a2 ^ 2 - b2 ^ 2) (g3 := a3 ^ 2 - b3 ^ 2) (π := ω)
        (by rw [ha0, hb0]; ring) (by rw [ha1, hb1]; ring) (by rw [ha2, hb2]; ring)
        (by rw [ha3, hb3]; ring) (by rw [hω]; ring),
      quad8 (h0 := 2 * U0 * U1) (g0 := (a0 + b0) * (a1 + b1)) (g1 := (a2 + b2) * (a3 + b3))
        (g2 := (a0 - b0) * (a1 - b1)) (g3 := (a2 - b2) * (a3 - b3)) (π := ω)
        (by rw [ha0, hb0, ha1, hb1]; ring) (by rw [ha2, hb2, ha3, hb3]; ring)
        (by rw [ha0, hb0, ha1, hb1]; ring) (by rw [ha2, hb2, ha3, hb3]; ring) (by rw [hω]; ring),
      quad8 (h0 := 2 * U0 * V1) (g0 := (a0 + b0) * (a1 - b1)) (g1 := (a1 + b1) * (a0 - b0))
        (g2 := (a2 + b2) * (a3 - b3)) (g3 := (a3 + b3) * (a2 - b2)) (π := ω)
        (by rw [ha0, hb0, ha1, hb1]; ring) (by rw [ha0, hb0, ha1, hb1]; ring)
        (by rw [ha2, hb2, ha3, hb3]; ring) (by rw [ha2, hb2, ha3, hb3]; ring) (by rw [hω]; ring),
      quad8 (h0 := 2 * U0 * U2) (g0 := (a0 + b0) * (a2 + b2)) (g1 := (a1 + b1) * (a3 + b3))
        (g2 := (a0 - b0) * (a2 - b2)) (g3 := (a1 - b1) * (a3 - b3)) (π := ω)
        (by rw [ha0, hb0, ha2, hb2]; ring) (by rw [ha1, hb1, ha3, hb3]; ring)
        (by rw [ha0, hb0, ha2, hb2]; ring) (by rw [ha1, hb1, ha3, hb3]; ring) (by rw [hω]; ring),
      quad8 (h0 := 2 * U0 * V2) (g0 := (a0 + b0) * (a2 - b2)) (g1 := (a2 + b2) * (a0 - b0))
        (g2 := (a1 + b1) * (a3 - b3)) (g3 := (a3 + b3) * (a1 - b1)) (π := ω)
        (by rw [ha0, hb0, ha2, hb2]; ring) (by rw [ha0, hb0, ha2, hb2]; ring)
        (by rw [ha1, hb1, ha3, hb3]; ring) (by rw [ha1, hb1, ha3, hb3]; ring) (by rw [hω]; ring),
      quad8 (h0 := 2 * U0 * U3) (g0 := (a0 + b0) * (a3 + b3)) (g1 := (a1 + b1) * (a2 + b2))
        (g2 := (a0 - b0) * (a3 - b3)) (g3 := (a1 - b1) * (a2 - b2)) (π := ω)
        (by rw [ha0, hb0, ha3, hb3]; ring) (by rw [ha1, hb1, ha2, hb2]; ring)
        (by rw [ha0, hb0, ha3, hb3]; ring) (by rw [ha1, hb1, ha2, hb2]; ring) (by rw [hω]; ring),
      quad8 (h0 := 2 * U0 * V3) (g0 := (a0 + b0) * (a3 - b3)) (g1 := (a3 + b3) * (a0 - b0))
        (g2 := (a1 + b1) * (a2 - b2)) (g3 := (a2 + b2) * (a1 - b1)) (π := ω)
        (by rw [ha0, hb0, ha3, hb3]; ring) (by rw [ha0, hb0, ha3, hb3]; ring)
        (by rw [ha1, hb1, ha2, hb2]; ring) (by rw [ha1, hb1, ha2, hb2]; ring) (by rw [hω]; ring)]
    norm_num
  rw [h4, h8, hC, ← ha0, ← ha1, ← ha2, ← ha3, ← hb0, ← hb1, ← hb2, ← hb3]
  exact poly_abw a0 a1 a2 a3 b0 b1 b2 b3 ω hω2

/-! ## The identity for `powerSum`, with `A`, `B`, `C` as products of the forms `Q_{e,s}` -/

/-- The three products of four forms `Q_{e,s}`: over `s ∈ ⟨e₂, e₃⟩` at `e = 0`, over
`s ∈ e₁ + ⟨e₂, e₃⟩` at `e = 0`, and over `s ∈ ⟨e₂, e₃⟩` at `e = e₁`. -/
noncomputable def prodA (X : (Fin 3 → ZMod 2) → ℂ) : ℂ :=
  qForm X ![0, 0, 0] ![0, 0, 0] * qForm X ![0, 0, 0] ![0, 1, 0] * qForm X ![0, 0, 0] ![0, 0, 1] *
    qForm X ![0, 0, 0] ![0, 1, 1]

@[inherit_doc prodA]
noncomputable def prodB (X : (Fin 3 → ZMod 2) → ℂ) : ℂ :=
  qForm X ![0, 0, 0] ![1, 0, 0] * qForm X ![0, 0, 0] ![1, 1, 0] * qForm X ![0, 0, 0] ![1, 0, 1] *
    qForm X ![0, 0, 0] ![1, 1, 1]

@[inherit_doc prodA]
noncomputable def prodC (X : (Fin 3 → ZMod 2) → ℂ) : ℂ :=
  qForm X ![1, 0, 0] ![0, 0, 0] * qForm X ![1, 0, 0] ![0, 1, 0] * qForm X ![1, 0, 0] ![0, 0, 1] *
    qForm X ![1, 0, 0] ![0, 1, 1]

theorem prodA_eq (X : (Fin 3 → ZMod 2) → ℂ) :
    prodA X = N4 (X ![0, 0, 0] ^ 2 + X ![1, 0, 0] ^ 2) (X ![0, 0, 1] ^ 2 + X ![1, 0, 1] ^ 2)
      (X ![0, 1, 0] ^ 2 + X ![1, 1, 0] ^ 2) (X ![0, 1, 1] ^ 2 + X ![1, 1, 1] ^ 2) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [prodA, qForm, N4, sum_fin_three_zmod2, sgn, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_add_cons,
    Matrix.empty_add_empty, mul_zero, mul_one, add_zero, zero_add, h11, bitSgn_zero, bitSgn_one,
    one_mul, neg_mul, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem prodB_eq (X : (Fin 3 → ZMod 2) → ℂ) :
    prodB X = N4 (X ![0, 0, 0] ^ 2 - X ![1, 0, 0] ^ 2) (X ![0, 0, 1] ^ 2 - X ![1, 0, 1] ^ 2)
      (X ![0, 1, 0] ^ 2 - X ![1, 1, 0] ^ 2) (X ![0, 1, 1] ^ 2 - X ![1, 1, 1] ^ 2) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [prodB, qForm, N4, sum_fin_three_zmod2, sgn, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_add_cons,
    Matrix.empty_add_empty, mul_zero, mul_one, add_zero, zero_add, h11, bitSgn_zero, bitSgn_one,
    one_mul, neg_mul, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem prodC_eq (X : (Fin 3 → ZMod 2) → ℂ) :
    prodC X = N4 (2 * X ![0, 0, 0] * X ![1, 0, 0]) (2 * X ![0, 0, 1] * X ![1, 0, 1])
      (2 * X ![0, 1, 0] * X ![1, 1, 0]) (2 * X ![0, 1, 1] * X ![1, 1, 1]) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [prodC, qForm, N4, sum_fin_three_zmod2, sgn, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_add_cons,
    Matrix.empty_add_empty, mul_zero, mul_one, add_zero, zero_add, h11, bitSgn_zero, bitSgn_one,
    one_mul, neg_mul, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The Schottky polynomial of genus three**: as polynomials in the eight variables `X_α`,
`(Σ Q⁴)² − 8 Σ Q⁸ = −336 (A² + B² + C² − 2AB − 2AC − 2BC)`. -/
theorem powerSum_schottky_fin_three (X : (Fin 3 → ZMod 2) → ℂ) :
    powerSum 4 X ^ 2 - 8 * powerSum 8 X =
      -336 * (prodA X ^ 2 + prodB X ^ 2 + prodC X ^ 2 - 2 * prodA X * prodB X -
        2 * prodA X * prodC X - 2 * prodB X * prodC X) := by
  rw [powerSum_fin_three, powerSum_fin_three, prodA_eq, prodB_eq, prodC_eq]
  exact cubeSum_schottky _ _ _ _ _ _ _ _

/-- **The rationalised three-term relation**: if `A = r₁²`, `B = r₂²`, `C = r₃²` and
`r₁ = r₂ + r₃`, then `A² + B² + C² − 2AB − 2AC − 2BC = 0`. -/
theorem rationalised_eq_zero {A B C r1 r2 r3 : ℂ} (hA : A = r1 ^ 2) (hB : B = r2 ^ 2)
    (hC : C = r3 ^ 2) (h : r1 = r2 + r3) :
    A ^ 2 + B ^ 2 + C ^ 2 - 2 * A * B - 2 * A * C - 2 * B * C = 0 := by
  rw [hA, hB, hC, h]
  ring

end TauTrack.Hub.SchottkyGenusThree
