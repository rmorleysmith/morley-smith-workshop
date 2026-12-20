module

public import TauTrack.Kolyvagin.LocalTorsion
public import TauTrack.Szpiro.Tamagawa11

/-!
# `E(ℚ₃)[3] = 0` and `E(ℚ₁₁)[3] = 0` for 11a1

**Theorem.** Let `E = 11a1 : y² + y = x³ − x² − 10x − 20` (`Δ = −11⁵`, `c₁₁ = 5`). Then

* `E(ℚ₃)` has no point of order 3 (`eq_zero_of_three_nsmul_eq_zero_placeThree`);
* `E(ℚ₁₁)` has no point of order 3 (`eq_zero_of_three_nsmul_eq_zero_placeEleven`).

## The argument

At 3 the reduction is good. Modulo 3 the division polynomial is
`ψ₃ = 3x⁴ − 4x³ − 60x² − 237x − 21 ≡ 2x³`, so a point of order 3 on `E ⊗ 𝔽₃` has `x = 0`, and
then `y² + y = 1` has no root in `𝔽₃`; hence `E(𝔽₃)[3] = 0`. A point of `E(ℚ₃)[3]` therefore
lies in the kernel of reduction, which has no 3-torsion since `v₃(3) = 1 < 3 − 1`.

At 11 the reduction is split multiplicative of type `I₅`. Modulo 11 the only affine point with
`ψ₃ = 0` is the node `(5, 5)`, so the nonsingular points `E_ns(𝔽₁₁) ≅ 𝔽₁₁^×` (of order 10) have
no 3-torsion. For `P ∈ E(ℚ₁₁)[3]`, `5P ∈ E₀(ℚ₁₁)` since `c₁₁ = 5`, so `5P = 0` by injectivity of
reduction on prime-to-11 torsion of `E₀`; with `3P = 0` this gives `P = 0`.

Both are instances of `TauTrack.Kolyvagin.LocalTorsion`, generic in the prime.

## Classical links

* These are the local conditions at the bad prime and at `p = 3` in Kolyvagin's bound on
  `Sel₃(E/K)` (Kolyvagin 1990; Gross, *Kolyvagin's work on modular elliptic curves*, 1991): the
  local cohomology `H⁰(ℚ_v, E[3])` vanishes at `v = 3, 11`.
* `E(ℚ₁₁)[3] = 0` also reads off the Tate parametrisation `E(ℚ̄₁₁) ≅ ℚ̄₁₁^×/q^ℤ` with
  `v₁₁(q) = 5`: the 3-torsion over `ℚ₁₁` would need a cube root of unity in `ℚ₁₁` or a cube root
  of `q`, and `3 ∤ 11 − 1`, `3 ∤ 5`.
-/

@[expose] public section

open WeierstrassCurve TauCeti.WorkedExamples IsDedekindDomain Polynomial
open scoped NumberField

namespace TauTrack.Kolyvagin.LocalTorsion11

open TauTrack.Szpiro.Places TauTrack.Kolyvagin.LocalTorsion TauTrack.Szpiro.Tamagawa

attribute [-instance] DivisionRing.toRatAlgebra

/-- The prime 3. -/
def primeThree : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- The place `place primeThree` is S56's `placeThree`. -/
theorem place_primeThree : place primeThree = TauTrack.S56.Sha27Three.placeThree := rfl

/-- **The 3-division polynomial of 11a1** over any commutative ring:
`ψ₃ = 3x⁴ − 4x³ − 60x² − 237x − 21`. -/
theorem eval_Ψ₃_curve11a2 {R : Type*} [CommRing R] (x : R) :
    (curve11a2.baseChange R).Ψ₃.eval x = 3 * x ^ 4 - 4 * x ^ 3 - 60 * x ^ 2 - 237 * x - 21 := by
  simp only [WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    map_zero, map_one, map_neg, map_ofNat, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    eval_ofNat]
  ring

/-- A point of order dividing 3 on 11a1 over a field is zero when `ψ₃` vanishes at no nonsingular
affine point. -/
theorem eq_zero_of_three_nsmul_eq_zero_of_forall {F : Type*} [Field F] [DecidableEq F]
    (h : ∀ x y : F, y ^ 2 + y = x ^ 3 - x ^ 2 - 10 * x - 20 →
      (3 * x ^ 2 - 2 * x - 10 ≠ 0 ∨ 2 * y + 1 ≠ 0) →
        3 * x ^ 4 - 4 * x ^ 3 - 60 * x ^ 2 - 237 * x - 21 ≠ 0)
    (R : (curve11a2.baseChange F).toAffine.Point) (hR : 3 • R = 0) : R = 0 := by
  refine eq_zero_of_three_nsmul_eq_zero _ (fun x y hns ↦ ?_) R hR
  rw [eval_Ψ₃_curve11a2]
  have hns' := (Affine.nonsingular_iff' _ _).mp hns
  refine h x y ((equation_curve11a2_iff x y).mp hns'.1) ?_
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_zero, map_one,
    map_neg, map_ofNat] at hns'
  rcases hns'.2 with h1 | h1
  · exact Or.inl fun h0 ↦ h1 (by linear_combination -h0)
  · exact Or.inr fun h0 ↦ h1 (by linear_combination h0)

/-- **`E(𝔽₃)[3] = 0`**: `ψ₃ ≡ 2x³ (mod 3)` forces `x = 0`, and `y² + y = 1` has no root in `𝔽₃`. -/
theorem eq_zero_of_three_nsmul_eq_zero_zmod_three
    (R : (curve11a2.baseChange (ZMod 3)).toAffine.Point) (hR : 3 • R = 0) : R = 0 :=
  eq_zero_of_three_nsmul_eq_zero_of_forall (by decide) R hR

/-- **`E_ns(𝔽₁₁)[3] = 0`**: the only affine zero of `ψ₃` on `E ⊗ 𝔽₁₁` is the node `(5, 5)`. -/
theorem eq_zero_of_three_nsmul_eq_zero_zmod_eleven
    (R : (curve11a2.baseChange (ZMod 11)).toAffine.Point) (hR : 3 • R = 0) : R = 0 :=
  eq_zero_of_three_nsmul_eq_zero_of_forall (by decide) R hR

/-- **`E(ℚ₃)[3] = 0`** for 11a1: good reduction at 3, `E(𝔽₃)[3] = 0`, and the kernel of reduction
has no 3-torsion since `v₃(3) = 1 < 2`. -/
theorem eq_zero_of_three_nsmul_eq_zero_placeThree
    [DecidableEq ((place primeThree).adicCompletion ℚ)]
    (P : ((curve11a2.baseChange ℚ).baseChange ((place primeThree).adicCompletion ℚ)).toAffine.Point)
    (hP : 3 • P = 0) : P = 0 :=
  eq_zero_of_nsmul_eq_zero_of_not_dvd primeThree curve11a2
    (by rw [Δ_curve11a2]; norm_num [primeThree]) three_ne_zero
    (fun _ hq _ ↦ natCast_notMem_place_pow primeThree (by decide) hq)
    eq_zero_of_three_nsmul_eq_zero_zmod_three P hP

/-- **`E(ℚ₁₁)[3] = 0`** for 11a1: `c₁₁ = 5` is prime to 3 and `E_ns(𝔽₁₁)[3] = 0`. -/
theorem eq_zero_of_three_nsmul_eq_zero_placeEleven [DecidableEq (placeEleven.adicCompletion ℚ)]
    (P : ((curve11a2.baseChange ℚ).baseChange (placeEleven.adicCompletion ℚ)).toAffine.Point)
    (hP : 3 • P = 0) : P = 0 :=
  eq_zero_of_nsmul_eq_zero_of_coprime primeEleven curve11a2
    (by rw [Δ_curve11a2]; norm_num [primeEleven]) (by norm_num [primeEleven])
    (by rw [tamagawaNumberAt_E11Q_placeEleven]; norm_num)
    eq_zero_of_three_nsmul_eq_zero_zmod_eleven P hP

open scoped Classical in
/-- **`E(ℚ₃)[3] = 0`** for 11a1, as a torsion subgroup. -/
theorem torsionBy_three_placeThree : AddSubgroup.torsionBy
    ((curve11a2.baseChange ℚ).baseChange ((place primeThree).adicCompletion ℚ)).toAffine.Point
      3 = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
  have hP' : ((3 : ℕ) : ℤ) • P = 0 := (Submodule.mem_torsionBy_iff _ _).mp hP
  rw [natCast_zsmul] at hP'
  exact eq_zero_of_three_nsmul_eq_zero_placeThree P hP'

open scoped Classical in
/-- **`E(ℚ₁₁)[3] = 0`** for 11a1, as a torsion subgroup. -/
theorem torsionBy_three_placeEleven : AddSubgroup.torsionBy
    ((curve11a2.baseChange ℚ).baseChange (placeEleven.adicCompletion ℚ)).toAffine.Point
      3 = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
  have hP' : ((3 : ℕ) : ℤ) • P = 0 := (Submodule.mem_torsionBy_iff _ _).mp hP
  rw [natCast_zsmul] at hP'
  exact eq_zero_of_three_nsmul_eq_zero_placeEleven P hP'

end TauTrack.Kolyvagin.LocalTorsion11
