import TauTrack.Szpiro.AtkinSwinnertonDyer
import TauTrack.Szpiro.EichlerShimura11

/-!
# The Atkin–Swinnerton-Dyer congruences at level 11

**Theorem** (Atkin–Swinnerton-Dyer 1971). Let `f = η(z)²η(11z)² = ∑ a(n)qⁿ`. For every prime
`p ≥ 7` and every `m ≥ 1`,

`a(pm) ≡ a(p)·a(m) (mod p)` (`newform11_mul_modEq`),

and the same holds for the Dirichlet coefficients of `L(E, s)`, `E = 11a1`
(`LFunction_E11Q_mul_modEq`).

## The argument

Fricke's parametrization over `ℤ` (`EichlerShimura.relZ`) gives, modulo `p`, a point
`x = A/q²`, `2y + 1 = B/q³` of `E` over `𝔽_p((q))` with invariant differential `h dq`,
`h = ∑ a(n + 1)qⁿ` (`exists_cartier_data`). The Cartier operator acts on `h dq` as the Hasse
invariant, which is `a_p(E)` (`Cartier.coeff_mul_sub_one_eq`); Eichler–Shimura modulo `p`
(`EichlerShimura.frobeniusTrace_curve11a2_eq_newform11_zmod`) replaces `a_p(E)` by `a(p)`.

## Classical links

* For `p ∤ 11m` the congruence is Hecke's relation `a(pm) = a(p)a(m) − p·a(m/p)` read modulo `p`;
  here it comes from the Cartier operator on `X₀(11)`, not from the Hecke algebra.
* For `p = 11` it is the `U₁₁`-eigenvalue `a(11) = 1` modulo `11`.
-/

open PowerSeries WeierstrassCurve TauCeti.WorkedExamples

namespace TauTrack.Szpiro.EichlerShimura

variable {p : ℕ} [Fact p.Prime]

/-- **Fricke's point over `𝔽_p((q))`**: modulo `p ≥ 7`, `x = A/q²`, `2y + 1 = B/q³` satisfy the
equation of 11a1 and `dx/(2y + 1) = h dq` with `h = ∑ a(n + 1)qⁿ`. -/
theorem exists_cartier_data (hp7 : 7 ≤ p) :
    ∃ A B : (ZMod p)⟦X⟧,
      B ^ 2 = 4 * A ^ 3 + C (curve11a2.map (Int.castRingHom (ZMod p))).b₂ * A ^ 2 * X ^ 2 +
        C (2 * (curve11a2.map (Int.castRingHom (ZMod p))).b₄) * A * X ^ 4 +
        C (curve11a2.map (Int.castRingHom (ZMod p))).b₆ * X ^ 6 ∧
      Cartier.theta A - 2 * A = map (Int.castRingHom (ZMod p)) hZ * B ∧
      constantCoeff A ≠ 0 := by
  set h := map (Int.castRingHom (ZMod p)) hZ with hh
  set F := map (Int.castRingHom (ZMod p)) FZ with hF
  set G' := h * Cartier.theta F - 2 * (F * (h + Cartier.theta h)) with hG'
  have hX : map (Int.castRingHom (ZMod p)) gZ = X * h := by rw [gZ_eq, map_mul, map_X]
  have hθX : Cartier.theta (X : (ZMod p)⟦X⟧) = X := by
    simpa using Cartier.theta_X_pow (R := ZMod p) 1
  have hGX : map (Int.castRingHom (ZMod p)) GZ = X * G' := by
    rw [GZ, map_sub, map_mul, map_mul, map_mul, Cartier.map_theta, Cartier.map_theta, hX,
      Cartier.theta_mul, hθX, map_ofNat, hG']
    ring
  have hrel := congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) relZ
  simp only [map_mul, map_pow, map_sub, map_ofNat, hGX, hX, ← hF] at hrel
  have hrel' : 12000 * G' ^ 2 = h ^ 2 * (4 * F ^ 3 - 4 * 12000 * F ^ 2 * X ^ 2 * h ^ 2 -
      40 * 12000 ^ 2 * F * X ^ 4 * h ^ 4 - 79 * 12000 ^ 3 * X ^ 6 * h ^ 6) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ZMod p)))
    linear_combination hrel
  have h0 : constantCoeff h = 1 := by
    rw [hh, ← coeff_zero_eq_constantCoeff_apply, coeff_map, hZ, coeff_mk, zero_add,
      newform11_one, map_one]
  have F0 : constantCoeff F = 12000 := by
    rw [hF, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_FZ, map_ofNat]
  have hu := twelveThousand_ne_zero hp7
  set c : ZMod p := (12000 : ZMod p)⁻¹ with hc
  have hhi : h * h⁻¹ = 1 := PowerSeries.mul_inv_cancel h (by rw [h0]; exact one_ne_zero)
  have huu : (12000 : (ZMod p)⟦X⟧) * C c = 1 := by
    rw [← map_ofNat C 12000, ← map_mul, mul_inv_cancel₀ hu, map_one]
  have hthi : Cartier.theta h * h⁻¹ + h * Cartier.theta h⁻¹ = 0 := by
    rw [← Cartier.theta_mul, mul_comm, ← mul_comm h, hhi, Cartier.theta_one]
  have hB := sq_B_eq hhi huu hrel'
  have hθA : Cartier.theta (C c * F * h⁻¹ ^ 2) =
      C c * (Cartier.theta F * h⁻¹ ^ 2 + F * (2 * h⁻¹ * Cartier.theta h⁻¹)) := by
    rw [Cartier.theta_mul, Cartier.theta_C_mul, Cartier.theta_pow]
    norm_num
    ring
  have hi0 : constantCoeff h⁻¹ = 1 := by
    have := congrArg constantCoeff hhi
    rwa [map_mul, h0, one_mul, map_one] at this
  obtain ⟨hb₂, hb₄, hb₆⟩ := b_curve11a2_map (p := p)
  refine ⟨C c * F * h⁻¹ ^ 2, C c * G' * h⁻¹ ^ 4, ?_, ?_, ?_⟩
  · rw [hb₂, hb₄, hb₆, hB]
    ring
  · rw [hθA, hG']
    exact theta_A_eq hhi hthi
  · rw [map_mul, map_mul, constantCoeff_C, F0, map_pow, hi0, one_pow, mul_one, hc,
      inv_mul_cancel₀ hu]
    exact one_ne_zero

/-- **Atkin–Swinnerton-Dyer for 11a1 modulo `p`**: `a(pm) ≡ a_p(E)·a(m) (mod p)` for
`p ≥ 7`, `m ≥ 1`, with `a(n)` the coefficients of `η(z)²η(11z)²`. -/
theorem newform11_mul_modEq_frobeniusTrace (hp7 : 7 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    (newform11 (p * m) : ZMod p) =
      (((curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℤ) : ZMod p) *
        (newform11 m : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨A, B, hB, hθ, hA⟩ := exists_cartier_data hp7
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have key := Cartier.coeff_mul_sub_one_eq (by omega) _ hB hθ hA n
  rw [coeff_map, coeff_map, hZ, coeff_mk, coeff_mk, eq_intCast, eq_intCast,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero (by omega)))] at key
  exact key

/-- **The Atkin–Swinnerton-Dyer congruences at level 11**: `a(pm) ≡ a(p)·a(m) (mod p)` for
every prime `p ≥ 7` and `m ≥ 1`, with `a(n)` the coefficients of `η(z)²η(11z)²`. -/
theorem newform11_mul_modEq (hp7 : 7 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    (newform11 (p * m) : ZMod p) = (newform11 p : ZMod p) * (newform11 m : ZMod p) := by
  rw [newform11_mul_modEq_frobeniusTrace hp7 hm, frobeniusTrace_curve11a2_eq_newform11_zmod hp7]

open TauTrack.S48 in
/-- **The Atkin–Swinnerton-Dyer congruences for the traces of 11a1**: the Dirichlet coefficients
`a_n(E)` of `L(E, s)` satisfy `a_{pm}(E) ≡ a_p(E)·a_m(E) (mod p)` for every prime `p ≥ 7` and
`m ≥ 1`. -/
theorem LFunction_E11Q_mul_modEq (hp7 : 7 ≤ p) {m : ℕ} (hm : 1 ≤ m) :
    (E11Q.LFunction (p * m) : ZMod p) = (E11Q.LFunction p : ZMod p) * (E11Q.LFunction m : ZMod p) :=
  by
  simp only [modularity_E11Q]
  exact newform11_mul_modEq hp7 hm

end TauTrack.Szpiro.EichlerShimura
