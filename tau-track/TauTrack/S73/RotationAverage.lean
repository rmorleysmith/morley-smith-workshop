module

public import Mathlib
public import TauTrack.S73.PallCount
-- Build order only (scripts/build_lanes.py): compiled after the gated module; imports nothing.
import TauTrack.BuildOrder.After.Index11.IntegralPoints

/-!
# The rotation average for every odd prime (S73 §12, round 8)

S73-PLAN §12. For every `p`, the sum `Q_p(x) = ∑_{N(γ) = p} P₄(γxγ̄)` over the Lipschitz
quaternions of norm `p` is a multiple of the cubic harmonic:
`2 Q_p(x) = Q_p(e₀) P₄(x)` (`two_mul_sum_P4_qact`). For an odd prime `p`, `16 ∣ Q_p(e₀)`, and
`λ_p = Q_p(e₀)/16` gives `Q_p(x) = 8 λ_p P₄(x)` (`sum_P4_qact_prime`), the named input of
`QuaternionNeighbours.heckeB_of_neighbourCount`. With Pall's count (`PallCount`) this proves the
weight-`11/2` Hecke relation for every odd prime and every `n` (`heckeB_all`).

* **Invariance under the tetrahedral group `T`.** `Q_p` is invariant under the half-turns
  `x ↦ uxū` for `u = i, j, k`, since `γ ↦ γu` permutes the quaternions of norm `p` and
  `(γu)x(γu)‾ = γ(uxū)γ̄` (`sum_qact_unit`); and under the cyclic shift `C` of coordinates, since
  `γ(Cx)γ̄ = C(σ(γ)xσ(γ)‾)` for the coordinate permutation `σ(a, b, c, d) = (a, d, b, c)`
  (`qact_cyc`, `sum_cyc`). These generate `T`, of order `12`.
* **The `T`-average of a rotated harmonic** (`tavg`): for each `γ`,
  `∑_{t ∈ T} P₄(γ(tx)γ̄) = 2 (∑ᵢ P₄(γeᵢγ̄)) P₄(x)`, a polynomial identity. The invariant quartics of
  `T` are spanned by `∑ xᵢ⁴` and `(∑ xᵢ²)²`, and the harmonic ones are `ℚ·P₄`; the identity is
  this fact for the harmonic `x ↦ P₄(γxγ̄)`, checked by `ring`.
* Summing over `γ` and using the invariance: `12 Q_p(x) = 6 Q_p(e₀) P₄(x)`.
* **Integrality** (`sixteen_dvd_sum`): for `N(γ)` odd, `γe₀γ̄ = (u, 2v, 2w)` with `u` odd and
  `u² + 4v² + 4w² = N(γ)²`, so `P₄(γe₀γ̄) = 5(u⁴ + 16v⁴ + 16w⁴) − 3N(γ)⁴ ≡ 2 mod 16`; with
  Jacobi's `r₄(p) = 8(p + 1)`, `Q_p(e₀) ≡ 16(p + 1) ≡ 0 mod 16`.
* `lam_three`, …, `lam_thirteen`: the values `−156, 870, −952, −56148, 178094` of
  `QuaternionNeighbours`, recovered from the definition.

Classical: the rotation average of a spherical harmonic over the quaternions of norm `p` is the
Hecke operator on the definite quaternion algebra of discriminant `2` (Eichler, Brandt); for
ternary theta series with harmonic coefficients the `T(p²)` relation is Shimura's (1973) and
Ponomarev's. The invariant theory of the tetrahedral group is classical (Klein). No novelty is
claimed.
-/

@[expose] public section

open Finset

namespace TauTrack.S73.RotationAverage

open QuaternionNeighbours GalerkinEnergy LatticeShells PallCount

/-! ### The tetrahedral group acting on `ℤ³` -/

/-- The unit quaternion `i`. -/
def uI : Quat := (0, 1, 0, 0)

/-- The unit quaternion `j`. -/
def uJ : Quat := (0, 0, 1, 0)

/-- The unit quaternion `k`. -/
def uK : Quat := (0, 0, 0, 1)

theorem qnorm_uI : qnorm uI = 1 := by norm_num [qnorm, uI]
theorem qnorm_uJ : qnorm uJ = 1 := by norm_num [qnorm, uJ]
theorem qnorm_uK : qnorm uK = 1 := by norm_num [qnorm, uK]

/-- `x ↦ ixī` is the half-turn about `e₀`. -/
theorem qact_uI (x : Wave) : qact uI x = ![x 0, -x 1, -x 2] := by
  funext i
  fin_cases i <;> simp only [qact, uI, qx, qy, qz, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

/-- `x ↦ jxj̄` is the half-turn about `e₁`. -/
theorem qact_uJ (x : Wave) : qact uJ x = ![-x 0, x 1, -x 2] := by
  funext i
  fin_cases i <;> simp only [qact, uJ, qx, qy, qz, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

/-- `x ↦ kxk̄` is the half-turn about `e₂`. -/
theorem qact_uK (x : Wave) : qact uK x = ![-x 0, -x 1, x 2] := by
  funext i
  fin_cases i <;> simp only [qact, uK, qx, qy, qz, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

/-- The cyclic shift `C(x₀, x₁, x₂) = (x₁, x₂, x₀)`, the rotation by `2π/3` about `(1, 1, 1)`. -/
def cyc (x : Wave) : Wave := ![x 1, x 2, x 0]

/-- The coordinate permutation `σ(a, b, c, d) = (a, d, b, c)` of `ℤ⁴`. -/
def sig (γ : Quat) : Quat := (γ.1, γ.2.2.2, γ.2.1, γ.2.2.1)

/-- The inverse permutation `(a, b, c, d) ↦ (a, c, d, b)`. -/
def sigInv (γ : Quat) : Quat := (γ.1, γ.2.2.1, γ.2.2.2, γ.2.1)

theorem qnorm_sig (γ : Quat) : qnorm (sig γ) = qnorm γ := by
  simp only [qnorm, sig]; ring

theorem qnorm_sigInv (γ : Quat) : qnorm (sigInv γ) = qnorm γ := by
  simp only [qnorm, sigInv]; ring

/-- **`σ` conjugates the cyclic shift**: `γ(Cx)γ̄ = C(σ(γ) x σ(γ)‾)`. -/
theorem qact_cyc (γ : Quat) (x : Wave) : qact γ (cyc x) = cyc (qact (sig γ) x) := by
  obtain ⟨a, b, c, d⟩ := γ
  funext i
  fin_cases i <;> simp only [qact, cyc, sig, qx, qy, qz, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] <;> ring

theorem P4_cyc (y : Wave) : P4 (cyc y) = P4 y := by
  simp only [P4, P4c, cyc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem qmul_one_right (γ : Quat) : qmul γ (1, 0, 0, 0) = γ := by
  obtain ⟨a, b, c, d⟩ := γ
  simp only [qmul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-! ### Invariance of the rotation average -/

/-- **Right multiplication by a unit** permutes the quaternions of norm `p`, so
`∑_{N(γ) = p} P₄(γ(uxū)γ̄) = ∑_{N(γ) = p} P₄(γxγ̄)`. -/
theorem sum_qact_unit (p : ℕ) {u : Quat} (hu : qnorm u = 1) (x : Wave) :
    ∑ γ ∈ lipschitz p, P4 (qact γ (qact u x)) = ∑ γ ∈ lipschitz p, P4 (qact γ x) := by
  refine Finset.sum_nbij' (fun γ => qmul γ u) (fun γ => qmul γ (qconj u)) ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [mem_lipschitz_iff] at hγ ⊢
    rw [qnorm_qmul, hγ, hu, mul_one]
  · intro γ hγ
    simp only [mem_lipschitz_iff] at hγ ⊢
    rw [qnorm_qmul, hγ, qnorm_qconj, hu, mul_one]
  · intro γ _
    rw [← qmul_assoc, qmul_qconj_self, hu, qmul_one_right]
  · intro γ _
    rw [← qmul_assoc, qconj_qmul_self, hu, qmul_one_right]
  · intro γ _
    rw [qact_qmul]

/-- **The cyclic shift**: `∑_{N(γ) = p} P₄(γ(Cx)γ̄) = ∑_{N(γ) = p} P₄(γxγ̄)`. -/
theorem sum_cyc (p : ℕ) (x : Wave) :
    ∑ γ ∈ lipschitz p, P4 (qact γ (cyc x)) = ∑ γ ∈ lipschitz p, P4 (qact γ x) := by
  simp only [qact_cyc, P4_cyc]
  refine Finset.sum_nbij' sig sigInv ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [mem_lipschitz_iff] at hγ ⊢
    rw [qnorm_sig, hγ]
  · intro γ hγ
    simp only [mem_lipschitz_iff] at hγ ⊢
    rw [qnorm_sigInv, hγ]
  · intro γ _; rfl
  · intro γ _; rfl
  · intro γ _; rfl

/-! ### The `T`-average of a rotated harmonic -/

set_option maxHeartbeats 0 in
/-- **The tetrahedral average.** For every `γ`,
`∑_{t ∈ T} P₄(γ(tx)γ̄) = 2 (P₄(γe₀γ̄) + P₄(γe₁γ̄) + P₄(γe₂γ̄)) P₄(x)`: the harmonic quartics
invariant under `T` are `ℚ·P₄`. -/
theorem tavg (γ : Quat) (x : Wave) :
    (P4 (qact γ x) + P4 (qact γ (qact uI x)) + P4 (qact γ (qact uJ x)) +
        P4 (qact γ (qact uK x))) +
      (P4 (qact γ (cyc x)) + P4 (qact γ (qact uI (cyc x))) + P4 (qact γ (qact uJ (cyc x))) +
        P4 (qact γ (qact uK (cyc x)))) +
      (P4 (qact γ (cyc (cyc x))) + P4 (qact γ (qact uI (cyc (cyc x)))) +
        P4 (qact γ (qact uJ (cyc (cyc x)))) + P4 (qact γ (qact uK (cyc (cyc x))))) =
      2 * (P4 (qact γ (ev 0)) + P4 (qact γ (ev 1)) + P4 (qact γ (ev 2))) * P4 x := by
  obtain ⟨a, b, c, d⟩ := γ
  simp only [qact_uI, qact_uJ, qact_uK, cyc, ev, P4, P4c, qact_zero, qact_one, qact_two, qx, qy,
    qz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem cyc_ev_zero : cyc (ev 0) = ev 2 := by
  funext i; fin_cases i <;> rfl

theorem cyc_ev_two : cyc (ev 2) = ev 1 := by
  funext i; fin_cases i <;> rfl

/-- **The rotation average is a multiple of `P₄`**, for every `p`:
`2 ∑_{N(γ) = p} P₄(γxγ̄) = (∑_{N(γ) = p} P₄(γe₀γ̄)) P₄(x)`. -/
theorem two_mul_sum_P4_qact (p : ℕ) (x : Wave) :
    2 * ∑ γ ∈ lipschitz p, P4 (qact γ x) = (∑ γ ∈ lipschitz p, P4 (qact γ (ev 0))) * P4 x := by
  have h := Finset.sum_congr rfl fun γ (_ : γ ∈ lipschitz p) => tavg γ x
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
  simp only [sum_qact_unit p qnorm_uI, sum_qact_unit p qnorm_uJ, sum_qact_unit p qnorm_uK,
    sum_cyc] at h
  rw [← cyc_ev_two, ← cyc_ev_zero] at h
  simp only [sum_cyc] at h
  linarith

/-! ### Integrality and the eigenvalue `λ_p` -/

/-- For `N(γ)` odd, `P₄(γe₀γ̄) ≡ 2 mod 16`. -/
theorem P4_qact_ev_zero_mod {γ : Quat} {m : ℤ} (hN : qnorm γ = 2 * m + 1) :
    16 ∣ P4 (qact γ (ev 0)) - 2 := by
  obtain ⟨a, b, c, d⟩ := γ
  simp only [qnorm] at hN
  have hcol : qact (a, b, c, d) (ev 0) =
      ![a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c + a * d), 2 * (b * d - a * c)] := by
    funext i
    fin_cases i <;> simp only [qact, ev, qx, qy, qz, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> ring
  have hsq : (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) ^ 2 + (2 * (b * c + a * d)) ^ 2 +
      (2 * (b * d - a * c)) ^ 2 = (2 * m + 1) ^ 2 := by
    rw [← hN]; ring
  have hu : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = 2 * (m - c ^ 2 - d ^ 2) + 1 := by
    linear_combination hN
  rw [hcol]
  simp only [P4, P4c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hsq, hu]
  generalize m - c ^ 2 - d ^ 2 = K
  generalize b * c + a * d = V
  generalize b * d - a * c = W
  have h1 : ∀ k : ZMod 16, (2 * k + 1) ^ 4 = 1 := by decide
  have h0 : ∀ k : ZMod 16, (2 * k) ^ 4 = 0 := by decide
  rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h1, h0, h0, ← pow_mul, show 2 * 2 = 4 by norm_num, h1]
  decide

section Integrality

variable {p : ℕ} [Fact p.Prime]

/-- **Integrality**: `16 ∣ ∑_{N(γ) = p} P₄(γe₀γ̄)` for an odd prime `p`. -/
theorem sixteen_dvd_sum (hp2 : p ≠ 2) : 16 ∣ ∑ γ ∈ lipschitz p, P4 (qact γ (ev 0)) := by
  obtain ⟨m, hm⟩ : Odd (p : ℤ) := by
    exact_mod_cast (Fact.out : p.Prime).odd_of_ne_two hp2
  have hsplit : ∑ γ ∈ lipschitz p, P4 (qact γ (ev 0)) =
      ∑ γ ∈ lipschitz p, (P4 (qact γ (ev 0)) - 2) + 2 * ((lipschitz p).card : ℤ) := by
    rw [Finset.sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul]
    ring
  rw [hsplit, card_lipschitz_prime hp2]
  refine dvd_add (Finset.dvd_sum fun γ hγ => P4_qact_ev_zero_mod (m := m) ?_)
    ⟨p + 1, by push_cast; ring⟩
  rw [qnorm_of_mem hγ, hm]

end Integrality

/-- **The eigenvalue** `λ_p = (1/16) ∑_{N(γ) = p} P₄(γe₀γ̄)` (Lipschitz quaternions). -/
def lam (p : ℕ) : ℤ := (∑ γ ∈ lipschitz p, P4 (qact γ (ev 0))) / 16

/-- **The rotation average for every odd prime**: `∑_{N(γ) = p} P₄(γxγ̄) = 8 λ_p P₄(x)`. -/
theorem sum_P4_qact_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : Wave) :
    ∑ γ ∈ lipschitz p, P4 (qact γ x) = 8 * lam p * P4 x := by
  have h := two_mul_sum_P4_qact p x
  obtain ⟨l, hl⟩ := sixteen_dvd_sum hp2
  have hlam : lam p = l := by rw [lam, hl]; omega
  rw [hl] at h
  rw [hlam]
  linarith

theorem P4_ev_zero : P4 (ev 0) = 2 := by decide

theorem lam_three : lam 3 = -156 := by
  rw [lam, sum_P4_qact_three, P4_ev_zero]; norm_num

theorem lam_five : lam 5 = 870 := by
  rw [lam, sum_P4_qact_five, P4_ev_zero]; norm_num

theorem lam_seven : lam 7 = -952 := by
  rw [lam, sum_P4_qact_seven, P4_ev_zero]; norm_num

theorem lam_eleven : lam 11 = -56148 := by
  rw [lam, sum_P4_qact_eleven, P4_ev_zero]; norm_num

theorem lam_thirteen : lam 13 = 178094 := by
  rw [lam, sum_P4_qact_thirteen, P4_ev_zero]; norm_num

/-! ### The weight-`11/2` Hecke relation for every odd prime -/

/-- **The `T(p²)` relation of `∑ B(n) qⁿ` for every odd prime `p` and every `n`**:
`B(p²n) + (−n/p) p⁴ B(n) + [p² ∣ n] p⁹ B(n/p²) = λ_p B(n)`, with `B(n) = ∑_{|k|² = n} P₄(k)`.
Pall's count (`PallCount.neighbourCount_pall`) with the rotation average. -/
theorem heckeB_all : ∀ p n : ℕ, p.Prime → p ≠ 2 →
    B (p ^ 2 * n) + jacobiSym (-(n : ℤ)) p * (p : ℤ) ^ 4 * B n +
      (if p ^ 2 ∣ n then (p : ℤ) ^ 9 * B (n / p ^ 2) else 0) = lam p * B n := by
  intro p n hp hp2
  have := Fact.mk hp
  exact heckeB_of_neighbourCount hp.pos (neighbourCount_pall hp2 n) (sum_P4_qact_prime hp2)

end TauTrack.S73.RotationAverage
