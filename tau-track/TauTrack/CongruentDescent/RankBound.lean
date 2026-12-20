/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.CongruentDescent.KernelDescent
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import all TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-!
# The rank bound from the two Selmer groups of a 2-isogeny

For an isogeny `χ : W₁ → W₂` with dual `χ̂`, `χ ∘ χ̂ = [deg χ]` on `W₂`, so
`deg χ · W₂(K) = χ(χ̂(W₂(K))) ⊆ χ(W₁(K))` and

  `[W₂(K) : deg χ · W₂(K)]  ∣  [W₂(K) : χ(W₁(K))] · [W₁(K) : χ̂(W₂(K))]`

(`index_range_nsmul_dvd`, `index_range_nsmul_degree_dvd`). Over a number field the left side is
`(deg χ)^r · #W₂(K)[deg χ]` by the Mordell–Weil theorem (`AddSubgroup.index_range_nsmul_of_fg`),
and each factor on the right is the order of a Kummer image (`natCard_range_kummerMap`).

For `E = E_{a,b} : y² = x(x² + ax + b)` and `φ = twoIsogeny a b : E → E' = E_{-2a, a² - 4b}`, take
`χ = φ̂ : E' → E`. Both `φ` (out of `E_{a,b}`) and `φ̂` (out of `E' = E_{a', b'}`) are degree-2
isogenies killing `(0, 0)` — the second when `b` is not a square (`pointMap_dual_twoIsogeny_T0`) —
so `natCard_range_kummerMap_dual_le` bounds both factors by sets of locally soluble quartics:

* **`two_pow_finrank_mul_natCard_le`**: `E(ℚ)[2]` is finite and
  `2^{rank E(ℚ)} · #E(ℚ)[2] ≤ #S₁ · #S₂`, where `S₁` contains
  the squarefree `d ∣ b` with `N² = dM⁴ + aM²e² + (b/d)e⁴` everywhere locally soluble and `S₂` the
  squarefree `d ∣ a² - 4b` with `N² = dM⁴ - 2aM²e² + ((a² - 4b)/d)e⁴` everywhere locally soluble.

This is the rank formula of descent via 2-isogeny (Silverman, *The Arithmetic of Elliptic Curves*,
X.6, Remark 6.2 and Proposition 4.9, recalled), as an inequality valid for every `E_{a,b}` with
`b` not a square.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain Module
open TauCeti TauCeti.Isogeny TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.IsogenyBSD

namespace TauTrack.CongruentDescent

/-! ### The index lemma -/

/-- **`[B : nB] ∣ [B : f(A)] · [A : g(B)]`** whenever `f ∘ g = n • id`. -/
theorem index_range_nsmul_dvd {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (g : B →+ A) (n : ℕ) (hfg : ∀ y, f (g y) = n • y) :
    (nsmulAddMonoidHom (α := B) n).range.index ∣ f.range.index * g.range.index := by
  have hrange : (nsmulAddMonoidHom (α := B) n).range = g.range.map f := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g z, ⟨z, rfl⟩, hfg z⟩
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (hfg z).symm⟩
  rw [hrange, AddSubgroup.index_map, mul_comm f.range.index]
  exact mul_dvd_mul_right (AddSubgroup.index_dvd_of_le le_sup_left) _

/-- **`[W₂ : nW₂] ∣ [W₂ : χ(W₁)] · [W₁ : χ̂(W₂)]`** for an isogeny `χ : W₁ → W₂` of degree `n`. -/
theorem index_range_nsmul_degree_dvd {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (χ : Isogeny W₁.toAffine W₂.toAffine) {n : ℕ} (hn : χ.degree = n) :
    (nsmulAddMonoidHom (α := W₂.toAffine.Point) n).range.index ∣
      (Hom.ofIsogeny χ).pointMapHom.range.index *
        (Hom.ofIsogeny χ.dual).pointMapHom.range.index :=
  index_range_nsmul_dvd _ _ n fun Q ↦ by
    rw [Hom.pointMapHom_apply, Hom.pointMapHom_apply, Isogeny.pointMap_pointMap_dual, hn]

/-! ### The kernel of `φ̂` -/

/-- **`φ̂` kills `(0, 0)` on `E'`** when `b` is not a rational square: the rational kernel of `φ̂`
has two points (`natCard_ker_eq_two_of_degree_eq_two`), they are 2-torsion (`φ ∘ φ̂ = [2]`), and
the only rational 2-torsion points of `E' : y² = x((x - a)² - 4b)` are `O` and `(0, 0)`. -/
theorem pointMap_dual_twoIsogeny_T0 (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hnsq : ¬ IsSquare (b : ℚ)) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    (Hom.ofIsogeny (twoIsogeny a b hb hd).dual).pointMap (T0 (-2 * a) (a ^ 2 - 4 * b) hd) = 0 := by
  have := isElliptic_twoTorsionCurveQ hb hd
  have := isElliptic_twoIsogenyTarget hb hd
  set φ := twoIsogeny a b hb hd
  have hcard := natCard_ker_eq_two_of_degree_eq_two (K := ℚ)
    (isUnit_iff_ne_zero.mpr (by norm_num)) φ.dual (by rw [Isogeny.degree_dual, degree_twoIsogeny])
  obtain ⟨Q, hQker, hQ0⟩ : ∃ Q ∈ (Hom.ofIsogeny φ.dual).pointMapHom.ker, Q ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : (Hom.ofIsogeny φ.dual).pointMapHom.ker = ⊥ :=
      (AddSubgroup.eq_bot_iff_forall _).mpr h
    rw [hbot, AddSubgroup.card_bot] at hcard
    norm_num at hcard
  have hQ : (Hom.ofIsogeny φ.dual).pointMap Q = 0 := hQker
  have h2Q : Q + Q = 0 := by
    have h := Isogeny.pointMap_pointMap_dual φ Q
    rw [degree_twoIsogeny, hQ, Hom.pointMap_zero, two_nsmul] at h
    exact h.symm
  rcases Q with _ | ⟨x, y, hxy⟩
  · exact absurd rfl hQ0
  have hneg := (add_eq_zero_iff_eq_neg).mp h2Q
  rw [Point.neg_some, Point.some.injEq] at hneg
  have hy : y = 0 := by
    have h1 := hneg.2
    simp only [Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map, map_zero,
      zero_mul, sub_zero] at h1
    linarith
  have heq := (equation_twoTorsionCurveQ_iff (-2 * a) (a ^ 2 - 4 * b) x y).mp hxy.1
  rw [hy] at heq
  have hx : x = 0 := by
    have hfac : x * ((x - a) ^ 2 - 4 * b) = 0 := by push_cast at heq; linear_combination -heq
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · exact absurd ⟨(x - a) / 2, by linear_combination -h / 4⟩ hnsq
  subst hx hy
  exact hQ

/-! ### The rank bound for `E_{a,b}` -/

/-- **The rank bound of descent via 2-isogeny**: for `E = E_{a,b}` with `b` not a square,
`E(ℚ)[2]` is finite and `2^{rank E(ℚ)} · #E(ℚ)[2] ≤ #S₁ · #S₂` whenever `S₁` contains every squarefree `d ∣ b` whose
quartic `N² = dM⁴ + aM²e² + (b/d)e⁴` is soluble in every completion of `ℚ`, and `S₂` every
squarefree `d ∣ a² - 4b` whose quartic `N² = dM⁴ - 2aM²e² + ((a² - 4b)/d)e⁴` is. -/
theorem two_pow_finrank_mul_natCard_le (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hnsq : ¬ IsSquare (b : ℚ)) (S₁ S₂ : Finset ℤ)
    (hS₁ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b →
      (∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + (a : v.Completion) * M ^ 2 * e ^ 2 +
            ((b : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S₁)
    (hS₂ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ a ^ 2 - 4 * b →
      (∀ v : Place ℚ, ∃ M e N : v.Completion, (M ≠ 0 ∨ e ≠ 0) ∧
          N ^ 2 = (d : v.Completion) * M ^ 4 + ((-2 * a : ℤ) : v.Completion) * M ^ 2 * e ^ 2 +
            (((a ^ 2 - 4 * b : ℤ) : v.Completion) / (d : v.Completion)) * e ^ 4) →
      d ∈ S₂) :
    0 < Nat.card (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker ∧
      2 ^ finrank ℤ (twoTorsionCurveQ a b).toAffine.Point *
          Nat.card (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker ≤
        S₁.card * S₂.card := by
  have := isElliptic_twoTorsionCurveQ hb hd
  have := isElliptic_twoIsogenyTarget hb hd
  set φ := twoIsogeny a b hb hd
  have hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hb
  have hdegφ : φ.degree = 2 := degree_twoIsogeny a b hb hd
  have hdegφ' : φ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdegφ]
  -- the two Kummer images
  have _ : Algebra.IsSeparable φ.dual.fieldPullback.fieldRange
      (twoIsogenyTarget a b).toAffine.FunctionField :=
    (φ.dual.isSeparable_dual_and_self_iff.mpr (by rw [hdegφ']; norm_num)).2
  have _ : Algebra.IsSeparable φ.dual.dual.fieldPullback.fieldRange
      (twoTorsionCurveQ a b).toAffine.FunctionField :=
    (φ.dual.dual.isSeparable_dual_and_self_iff.mpr (by
      rw [Isogeny.degree_dual, hdegφ']; norm_num)).2
  obtain ⟨h₁pos, h₁le⟩ := natCard_range_kummerMap_dual_le hb hd hdegφ
    (pointMap_twoIsogeny_T0 a b hb hd) S₁ hS₁
  obtain ⟨h₂pos, h₂le⟩ := natCard_range_kummerMap_dual_le (a := -2 * a) (b := a ^ 2 - 4 * b)
    (W := twoTorsionCurveQ a b) hd hd' hdegφ'
    (pointMap_dual_twoIsogeny_T0 a b hb hd hnsq) S₂ hS₂
  have hi₁ : (Hom.ofIsogeny φ.dual).pointMapHom.range.index =
      Nat.card φ.dual.kummerMap.range := (Isogeny.natCard_range_kummerMap φ.dual).symm
  have hi₂ : (Hom.ofIsogeny φ.dual.dual).pointMapHom.range.index =
      Nat.card φ.dual.dual.kummerMap.range := (Isogeny.natCard_range_kummerMap φ.dual.dual).symm
  have hdvd := index_range_nsmul_degree_dvd φ.dual hdegφ'
  have := Affine.fg_point_of_numberField (W := (twoTorsionCurveQ a b).toAffine)
  rw [AddSubgroup.index_range_nsmul_of_fg, hi₁, hi₂] at hdvd
  have hprod_pos : 0 < Nat.card φ.dual.kummerMap.range * Nat.card φ.dual.dual.kummerMap.range :=
    Nat.mul_pos h₁pos h₂pos
  refine ⟨Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hdvd hprod_pos), ?_⟩
  calc 2 ^ finrank ℤ (twoTorsionCurveQ a b).toAffine.Point *
        Nat.card (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker
      ≤ Nat.card φ.dual.kummerMap.range * Nat.card φ.dual.dual.kummerMap.range :=
        Nat.le_of_dvd hprod_pos hdvd
    _ ≤ S₁.card * S₂.card := Nat.mul_le_mul h₁le h₂le

end TauTrack.CongruentDescent
