module

public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import TauTrack.S48.BSD11

/-!
# Toward `Ш(11a1)[3] = 0`: the 3-division polynomial and the rational 3-torsion

**Theorem.** For `E = 11a1`, `y² + y = x³ − x² − 10x − 20`, the 3-division polynomial is
`ψ₃ = 3x⁴ − 4x³ − 60x² − 237x − 21` (`eval_Ψ₃_E11Q`), and it has no rational root
(`psi3_ne_zero`): reduced modulo 2, `X = 3x` satisfies `X⁴ + X + 1 ≡ 1`. Consequently

* over every field `K ⊇ ℚ`, a nonzero point of `E(K)[3]` has an irrational abscissa
  (`xCoord_notMem_range_of_three_nsmul_eq_zero`): no line of `E[3]` is stable under `Gal(ℚ̄/ℚ)`,
  that is, `ρ̄_{E,3}` is irreducible and `E` has no rational 3-isogeny;
* `E(ℚ)[3] = 0` (`torsionBy_three_E11Q`).

The point is TauCeti's `eval_Ψ₃_eq_zero_iff_nsmul_eq_zero` (from the `ψₙ` formula for `n • P`).

## The descent this feeds

The mod-3 image of `11a1` is all of `GL₂(𝔽₃)`: `ψ₃` is irreducible with Galois group `S₄`
(`≅ PGL₂(𝔽₃)`), and the determinant is the mod-3 cyclotomic character. The abscissa field
`L = ℚ(x(P))` is quartic (`x⁴ − x³ + 3x² + x − 1`, discriminant `−3³·11²`, signature `(2, 1)`,
class number 1), and the point field `ℚ(P) = L(y(P))` is octic (discriminant `−3⁷·11⁴`,
signature `(2, 3)`, class number 1); both are computed with PARI as calibration. Since
`[L : ℚ] = 4` is prime to 3, restriction to `L` is injective on `Ш[3]`, and over `L` the line
`{0, ±P}` is the kernel of a 3-isogeny, so the 3-descent can be run as an isogeny descent over `L`
(the plan of the S56 descent for `27a3`, over a quartic field). The local inputs are: `c₁₁ = 5`
is prime to 3, and `#Ẽ(𝔽₃) = 5` with `a₃ = −1 ≢ 0 (mod 3)` (ordinary at 3).

## Classical links

* Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques* (Invent. Math.
  15, 1972), treats the curves of conductor 11 and finds `ρ̄_ℓ` surjective for `ℓ ≠ 5`; here the
  case `ℓ = 3` is read off `ψ₃` modulo 2 for the reducibility half.
-/

@[expose] public section

open Polynomial WeierstrassCurve TauCeti.WorkedExamples TauTrack.S48

namespace TauTrack.Szpiro.ShaThree

theorem b₂_E11Q : E11Q.b₂ = -4 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.b₂]

theorem b₄_E11Q : E11Q.b₄ = -20 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.b₄]
  norm_num

theorem b₆_E11Q : E11Q.b₆ = -79 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.b₆]
  norm_num

theorem b₈_E11Q : E11Q.b₈ = -21 := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.b₈]
  norm_num

/-- **The 3-division polynomial of 11a1**: `ψ₃ = 3x⁴ − 4x³ − 60x² − 237x − 21`. -/
theorem eval_Ψ₃_E11Q (x : ℚ) :
    E11Q.Ψ₃.eval x = 3 * x ^ 4 - 4 * x ^ 3 - 60 * x ^ 2 - 237 * x - 21 := by
  simp only [WeierstrassCurve.Ψ₃, b₂_E11Q, b₄_E11Q, b₆_E11Q, b₈_E11Q, eval_add, eval_mul,
    eval_pow, eval_X, eval_C, eval_ofNat]
  ring

/-- **`ψ₃` has no rational root.** If `ψ₃(x) = 0` then `X = 3x` is a root of the monic
`X⁴ − 4X³ − 180X² − 2133X − 567`, hence an integer; but that polynomial is odd at every
integer. -/
theorem psi3_ne_zero (x : ℚ) : 3 * x ^ 4 - 4 * x ^ 3 - 60 * x ^ 2 - 237 * x - 21 ≠ 0 := by
  intro h
  have hmon : (X ^ 4 - 4 * X ^ 3 - 180 * X ^ 2 - 2133 * X - 567 : ℤ[X]).Monic := by
    monicity!
  have hr : aeval (3 * x)
      (X ^ 4 - 4 * X ^ 3 - 180 * X ^ 2 - 2133 * X - 567 : ℤ[X]) = 0 := by
    simp only [map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination 27 * h
  obtain ⟨n, hn⟩ := isInteger_of_is_root_of_monic hmon hr
  have hn' : (n : ℚ) = 3 * x := by rw [← hn, algebraMap_int_eq, eq_intCast]
  have hz : n ^ 4 - 4 * n ^ 3 - 180 * n ^ 2 - 2133 * n - 567 = 0 := by
    have : ((n ^ 4 - 4 * n ^ 3 - 180 * n ^ 2 - 2133 * n - 567 : ℤ) : ℚ) = 0 := by
      push_cast
      rw [hn']
      linear_combination 27 * h
    exact_mod_cast this
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) hz
  push_cast at h2
  generalize (n : ZMod 2) = t at h2
  revert t
  decide

/-- **No rational line in `E[3]`** (`ρ̄_{E,3}` is irreducible): over any field `K ⊇ ℚ`, a nonzero
point of `E(K)` killed by 3 has an abscissa outside `ℚ`. -/
theorem xCoord_notMem_range_of_three_nsmul_eq_zero {K : Type*} [Field K] [Algebra ℚ K]
    [DecidableEq K] {x y : K} (h : (E11Q.baseChange K).toAffine.Nonsingular x y)
    (h3 : 3 • Affine.Point.some x y h = 0) : x ∉ Set.range (algebraMap ℚ K) := by
  rintro ⟨x₀, rfl⟩
  have h0 := (eval_Ψ₃_eq_zero_iff_nsmul_eq_zero (E11Q.baseChange K) h).mpr h3
  rw [WeierstrassCurve.baseChange, map_Ψ₃, eval_map, eval₂_at_apply, eval_Ψ₃_E11Q] at h0
  exact psi3_ne_zero x₀ ((algebraMap ℚ K).injective (by rw [h0, map_zero]))

/-- `E(ℚ)` has no point of order 3. -/
theorem eq_zero_of_three_nsmul_eq_zero {P : E11Q.toAffine.Point} (h3 : 3 • P = 0) : P = 0 := by
  rcases P with _ | ⟨_, _, hP⟩
  · rfl
  · exfalso
    have h0 := (eval_Ψ₃_eq_zero_iff_nsmul_eq_zero E11Q hP).mpr h3
    rw [eval_Ψ₃_E11Q] at h0
    exact psi3_ne_zero _ h0

/-- **`E(ℚ)[3] = 0`** for 11a1. -/
theorem torsionBy_three_E11Q : AddSubgroup.torsionBy E11Q.toAffine.Point 3 = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).mpr fun P hP ↦ ?_
  have hP' : ((3 : ℕ) : ℤ) • P = 0 := (Submodule.mem_torsionBy_iff _ _).mp hP
  rw [natCast_zsmul] at hP'
  exact eq_zero_of_three_nsmul_eq_zero hP'

end TauTrack.Szpiro.ShaThree
