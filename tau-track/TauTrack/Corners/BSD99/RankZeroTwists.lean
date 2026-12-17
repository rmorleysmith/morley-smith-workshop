import TauTrack.CongruentDescent.RankBound
import TauTrack.CongruentDescent.LocalObstructions
import TauTrack.Corners.Twists.TwistRho

/-!
# Rank zero and weak BSD for `89b1 ⊗ χ₋₃` and `113a1 ⊗ χ₋₃`

The corner twists `E₈₀₁ = [1, −4, 0, 36, −135]` and `E₁₀₁₇ = [1, 5, 0, 36, 189]`
(`Twists.TwistRho`) each have one rational 2-torsion point, `(15/4, −15/8)` and `(−21/4, 21/8)`.
Moving it to the origin gives

* `E₈₀₁ ≅ E_{30, 801} : y² = x(x² + 30x + 801)`,
* `E₁₀₁₇ ≅ E_{−42, 1017} : y² = x(x² − 42x + 1017)`,

and in both cases `a² − 4b = −2304 = −48²`. Descent via the 2-isogeny `φ : E_{a,b} → E_{−2a, a²−4b}`
gives the rank.

## The rank formula, sharpened

`CongruentDescent.two_pow_finrank_mul_natCard_le` bounds `2^r · #E(ℚ)[2]` by the product of the two
Selmer bounds. That bound counts the image of the 2-torsion point `T' = (0, 0)` of the isogenous
curve twice; when `a² − 4b` is not a square, `T'` is not in `φ(E(ℚ))` (its preimages are the
irrational 2-torsion points), and the exact sequence

  `0 → E'(ℚ)[φ̂]/φ(E(ℚ)[2]) → E'(ℚ)/φE(ℚ) → E(ℚ)/2E(ℚ) → E(ℚ)/φ̂E'(ℚ) → 0`

gives the extra factor 2 (`index_range_nsmul_mul_two_le`, `two_pow_finrank_mul_natCard_mul_two_le`):

  `2^r · #E(ℚ)[2] · 2 ≤ #S₁ · #S₂`.

This is the rank formula `2^r = #α(E(ℚ)) · #α'(E'(ℚ)) / 4` of Silverman–Tate, *Rational Points on
Elliptic Curves*, Chapter III, §6, read as an inequality through the Selmer bounds (Silverman,
*The Arithmetic of Elliptic Curves*, Proposition X.4.9).

## The local computations

For `E_{30,801}` the squarefree `d ∣ 801` with `N² = dM⁴ + 30M²e² + (801/d)e⁴` everywhere locally
soluble are `1` and `89`; for `E' = E_{−60,−2304}` the squarefree `d ∣ 2304` are `±1`. The others
are obstructed:

* `d < 0` on `E`: at `∞`, since `a² − 4b < 0` (`not_exists_quartic_real_of_neg_of_disc_neg`);
* `d ∈ {3, 267}` on `E`, `d ∈ {±3, ±6}` on `E'`: at 3, all three coefficients are divisible by 3
  exactly once and the reduced quartic has no nontrivial zero mod 3 (`not_exists_quartic₃_padic_of_dvd`);
* `d = ±2` on `E'`: at 2, in the variables `M` and `E = 2e` the quartic reads
  `N² = ±2M⁴ − 15M²E² ∓ 72E⁴`, which has no primitive solution modulo 16
  (`not_exists_quartic₃_padic_two_of_mod16`).

The same holds for `E_{−42,1017}` (middle coefficients `−42` and `84`) with `113` for `89`. So `2^r · 2 · 2 ≤ 2 · 2`: **`r = 0`**
(`finrank_point_E801`, `finrank_point_E1017`), and with the corner rule
(`TwistRho.weakBSD_E801_iff`, `TwistRho.weakBSD_E1017_iff`) **weak BSD holds for both curves**
(`weakBSD_E801`, `weakBSD_E1017`). PARI's `ellrank` gives rank 0 for both
(`scripts/numerics/corners/bsd99/bsd99_invariants.py`).
-/

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain Module NumberField
open TauCeti TauCeti.Isogeny TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.IsogenyBSD TauTrack.CongruentDescent
open TauTrack.BSDBridge.FormalConjectures (WeakBSD)
open Rat.HeightOneSpectrum
open TauTrack.Szpiro.Places (place)

namespace TauTrack.Corners.BSD99

/-! ### 1. The sharpened index bound -/

/-- **`2 · [B : nB] ≤ [B : f(A)] · [A : g(B)]`** whenever `f ∘ g = n • id` and some `x ∈ ker f`
lies outside `g(B)` (with `[A : g(B)]` finite). -/
theorem index_range_nsmul_mul_two_le {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (n : ℕ) (hfg : ∀ y, f (g y) = n • y) {x : A} (hx : f x = 0)
    (hxg : x ∉ g.range) (hg : g.range.index ≠ 0) :
    (nsmulAddMonoidHom (α := B) n).range.index * 2 ≤ f.range.index * g.range.index := by
  have hrange : (nsmulAddMonoidHom (α := B) n).range = g.range.map f := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨g z, ⟨z, rfl⟩, hfg z⟩
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, (hfg z).symm⟩
  have hrel := AddSubgroup.relIndex_mul_index (le_sup_left : g.range ≤ g.range ⊔ f.ker)
  have hrel0 : g.range.relIndex (g.range ⊔ f.ker) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hrel
    exact hg hrel.symm
  have hrel1 : g.range.relIndex (g.range ⊔ f.ker) ≠ 1 := by
    rw [Ne, AddSubgroup.relIndex_eq_one]
    intro h
    exact hxg (h (AddSubgroup.mem_sup_right (AddMonoidHom.mem_ker.mpr hx)))
  rw [hrange, AddSubgroup.index_map, ← hrel]
  have h2 : 2 ≤ g.range.relIndex (g.range ⊔ f.ker) := by omega
  calc (g.range ⊔ f.ker).index * f.range.index * 2
      ≤ (g.range ⊔ f.ker).index * f.range.index * g.range.relIndex (g.range ⊔ f.ker) :=
        Nat.mul_le_mul_left _ h2
    _ = f.range.index * (g.range.relIndex (g.range ⊔ f.ker) * (g.range ⊔ f.ker).index) := by
        ring

/-! ### 2. The sharpened rank bound of descent via 2-isogeny -/

/-- `(0, 0)` on `E_{a',b'}` is not `φ(P)` for a rational `P` when `a² − 4b` is not a square. -/
theorem T0_notMem_range_twoIsogeny (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hnsq : ¬ IsSquare (b : ℚ)) (hnsq' : ¬ IsSquare ((a ^ 2 - 4 * b : ℤ) : ℚ)) :
    letI := isElliptic_twoTorsionCurveQ hb hd
    letI := isElliptic_twoIsogenyTarget hb hd
    T0 (-2 * a) (a ^ 2 - 4 * b) hd ∉
      (Hom.ofIsogeny (twoIsogeny a b hb hd)).pointMapHom.range := by
  let _ := isElliptic_twoTorsionCurveQ hb hd
  let _ := isElliptic_twoIsogenyTarget hb hd
  rintro ⟨P, hP⟩
  rw [Hom.pointMapHom_apply] at hP
  have h2P : 2 • P = 0 := by
    have h := Isogeny.pointMap_dual_pointMap (twoIsogeny a b hb hd) P
    rw [hP, pointMap_dual_twoIsogeny_T0 a b hb hd hnsq, degree_twoIsogeny] at h
    exact h.symm
  rcases P with _ | ⟨x, y, hxy⟩
  · exact T0_ne_zero _ _ hd (hP.symm.trans (Hom.pointMap_zero _))
  · have hy : y = 0 := by
      rw [two_nsmul, Affine.Point.some_add_self_eq_zero_iff] at h2P
      simpa [Affine.evalEval_polynomialY, WeierstrassCurve.baseChange,
        WeierstrassCurve.map] using h2P
    have heq := (equation_twoTorsionCurveQ_iff a b x y).mp hxy.1
    rw [hy] at heq
    have hfac : x * (x ^ 2 + a * x + b) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hfac with hx | hx
    · subst hx hy
      exact T0_ne_zero _ _ hd (hP.symm.trans (pointMap_twoIsogeny_T0 a b hb hd))
    · exact hnsq' ⟨2 * x + a, by push_cast; linear_combination -4 * hx⟩

/-- **The rank bound of descent via 2-isogeny, with the factor 2 of `T'`**: for `E = E_{a,b}` with
`b` and `a² − 4b` not squares, `2^{rank E(ℚ)} · #E(ℚ)[2] · 2 ≤ #S₁ · #S₂` (notation of
`CongruentDescent.two_pow_finrank_mul_natCard_le`). -/
theorem two_pow_finrank_mul_natCard_mul_two_le (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (hnsq : ¬ IsSquare (b : ℚ)) (hnsq' : ¬ IsSquare ((a ^ 2 - 4 * b : ℤ) : ℚ))
    (S₁ S₂ : Finset ℤ)
    (hS₁ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ b → QuarticSoluble a b d → d ∈ S₁)
    (hS₂ : ∀ d : ℤ, Squarefree d → d ≠ 0 → d ∣ a ^ 2 - 4 * b →
      QuarticSoluble (-2 * a) (a ^ 2 - 4 * b) d → d ∈ S₂) :
    0 < Nat.card (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker ∧
      2 ^ finrank ℤ (twoTorsionCurveQ a b).toAffine.Point *
          Nat.card (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker * 2 ≤
        S₁.card * S₂.card := by
  have := isElliptic_twoTorsionCurveQ hb hd
  have := isElliptic_twoIsogenyTarget hb hd
  set φ := twoIsogeny a b hb hd
  have hd' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
    rw [this]; exact mul_ne_zero (by norm_num) hb
  have hdegφ : φ.degree = 2 := degree_twoIsogeny a b hb hd
  have hdegφ' : φ.dual.degree = 2 := by rw [Isogeny.degree_dual, hdegφ]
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
  have hT : (Hom.ofIsogeny φ.dual).pointMapHom (T0 (-2 * a) (a ^ 2 - 4 * b) hd) = 0 :=
    pointMap_dual_twoIsogeny_T0 a b hb hd hnsq
  have hTg : T0 (-2 * a) (a ^ 2 - 4 * b) hd ∉ (Hom.ofIsogeny φ.dual.dual).pointMapHom.range := by
    rw [Isogeny.dual_dual]
    exact T0_notMem_range_twoIsogeny a b hb hd hnsq hnsq'
  have hle := index_range_nsmul_mul_two_le (Hom.ofIsogeny φ.dual).pointMapHom
    (Hom.ofIsogeny φ.dual.dual).pointMapHom 2
    (fun Q ↦ by
      rw [Hom.pointMapHom_apply, Hom.pointMapHom_apply, Isogeny.pointMap_pointMap_dual, hdegφ'])
    hT hTg (by rw [hi₂]; exact h₂pos.ne')
  have := Affine.fg_point_of_numberField (W := (twoTorsionCurveQ a b).toAffine)
  rw [AddSubgroup.index_range_nsmul_of_fg, hi₁, hi₂] at hle
  exact ⟨(two_pow_finrank_mul_natCard_le a b hb hd hnsq S₁ S₂ hS₁ hS₂).1,
    hle.trans (Nat.mul_le_mul h₁le h₂le)⟩

/-- `O` and `(0, 0)` are two distinct points of `E_{a,b}(ℚ)[2]`. -/
theorem two_le_natCard_ker_two (a b : ℤ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)
    (h0 : 0 < Nat.card (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker) :
    2 ≤ Nat.card (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker := by
  have := isElliptic_twoTorsionCurveQ hb hd
  have : Finite (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker :=
    Nat.finite_of_card_ne_zero h0.ne'
  have hT : T0 a b hb ∈ (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker :=
    two_nsmul_T0 a b hb
  have : Nontrivial (nsmulAddMonoidHom (α := (twoTorsionCurveQ a b).toAffine.Point) 2).ker :=
    ⟨⟨⟨T0 a b hb, hT⟩, 0, fun h ↦ T0_ne_zero a b hb (congrArg Subtype.val h)⟩⟩
  exact Finite.one_lt_card

/-! ### 3. Local obstructions for `N² = A M⁴ + B M² e² + C e⁴` -/

section Local

variable {p : ℕ} [Fact p.Prime]

/-- **Primitive solutions**: a nontrivial `ℚ_p`-solution of `N² = A M⁴ + B M²e² + C e⁴` rescales to
a `ℤ_p`-solution with `M` or `e` a unit. -/
theorem exists_primitive_of_quartic₃ {A B C : ℤ} {M e N : ℚ_[p]} (hne : M ≠ 0 ∨ e ≠ 0)
    (h : N ^ 2 = (A : ℚ_[p]) * M ^ 4 + (B : ℚ_[p]) * M ^ 2 * e ^ 2 + (C : ℚ_[p]) * e ^ 4) :
    ∃ M' e' N' : ℤ_[p], (IsUnit M' ∨ IsUnit e') ∧
      N' ^ 2 = (A : ℤ_[p]) * M' ^ 4 + (B : ℤ_[p]) * M' ^ 2 * e' ^ 2 + (C : ℤ_[p]) * e' ^ 4 := by
  have key : ∀ {A B C : ℤ} {M e N : ℚ_[p]}, M ≠ 0 → ‖e‖ ≤ ‖M‖ →
      N ^ 2 = (A : ℚ_[p]) * M ^ 4 + (B : ℚ_[p]) * M ^ 2 * e ^ 2 + (C : ℚ_[p]) * e ^ 4 →
      ∃ e' N' : ℤ_[p], N' ^ 2 = (A : ℤ_[p]) + (B : ℤ_[p]) * e' ^ 2 + (C : ℤ_[p]) * e' ^ 4 := by
    intro A B C M e N hM hle h
    have he' : ‖e / M‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ hle (norm_nonneg _)
    have hN' : (N / M ^ 2) ^ 2 =
        (A : ℚ_[p]) + (B : ℚ_[p]) * (e / M) ^ 2 + (C : ℚ_[p]) * (e / M) ^ 4 := by
      field_simp
      linear_combination h
    have hterm : ∀ (D : ℤ) (k : ℕ), ‖(D : ℚ_[p]) * (e / M) ^ k‖ ≤ 1 := fun D k ↦ by
      rw [norm_mul, norm_pow]
      calc ‖(D : ℚ_[p])‖ * ‖e / M‖ ^ k ≤ 1 * 1 :=
            mul_le_mul (Padic.norm_int_le_one D) (pow_le_one₀ (norm_nonneg _) he')
              (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have hN'norm : ‖N / M ^ 2‖ ≤ 1 := by
      have h2 : ‖(N / M ^ 2) ^ 2‖ ≤ 1 := by
        rw [hN']
        exact (Padic.nonarchimedean _ _).trans (max_le ((Padic.nonarchimedean _ _).trans
          (max_le (Padic.norm_int_le_one A) (hterm B 2))) (hterm C 4))
      rw [norm_pow] at h2
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
    refine ⟨⟨e / M, he'⟩, ⟨N / M ^ 2, hN'norm⟩, ?_⟩
    apply Subtype.ext
    push_cast
    exact hN'
  rcases le_total ‖e‖ ‖M‖ with hle | hle
  · have hM : M ≠ 0 := by
      rintro rfl
      rw [norm_zero, norm_le_zero_iff] at hle
      exact hne.elim (· rfl) (· hle)
    obtain ⟨e', N', h'⟩ := key hM hle h
    exact ⟨1, e', N', Or.inl isUnit_one, by rw [h']; ring⟩
  · have he : e ≠ 0 := by
      rintro rfl
      rw [norm_zero, norm_le_zero_iff] at hle
      exact hne.elim (· hle) (· rfl)
    obtain ⟨M', N', h'⟩ := key (A := C) (B := B) (C := A) he hle (by rw [h]; ring)
    exact ⟨M', 1, N', Or.inr isUnit_one, by rw [h']; ring⟩

/-- **The ramified criterion with a middle term**: if `p` divides `A`, `B`, `C` exactly as
`A = pA₀`, `B = pB₀`, `C = pC₀`, and `A₀x⁴ + B₀x²y² + C₀y⁴ = 0` has only the trivial solution modulo
`p`, then `N² = A M⁴ + B M²e² + C e⁴` has no nontrivial solution in `ℚ_p`. -/
theorem not_exists_quartic₃_padic_of_dvd {A B C A₀ B₀ C₀ : ℤ} (hA : A = p * A₀)
    (hB : B = p * B₀) (hC : C = p * C₀)
    (h : ∀ x y : ZMod p, (A₀ : ZMod p) * x ^ 4 + (B₀ : ZMod p) * x ^ 2 * y ^ 2 +
      (C₀ : ZMod p) * y ^ 4 = 0 → x = 0 ∧ y = 0) :
    ¬ ∃ M e N : ℚ_[p], (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (A : ℚ_[p]) * M ^ 4 + (B : ℚ_[p]) * M ^ 2 * e ^ 2 + (C : ℚ_[p]) * e ^ 4 := by
  rintro ⟨M, e, N, hne, h'⟩
  obtain ⟨M, e, N, hunit, h'⟩ := exists_primitive_of_quartic₃ hne h'
  subst hA hB hC
  push_cast at h'
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have h1 := congrArg PadicInt.toZMod h'
  simp only [map_pow, map_add, map_mul, map_intCast, hp0, zero_mul, add_zero] at h1
  obtain ⟨N₁, rfl⟩ :=
    (toZMod_eq_zero_iff_dvd N).mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)
  have h2 : (p : ℤ_[p]) * N₁ ^ 2 =
      (A₀ : ℤ_[p]) * M ^ 4 + (B₀ : ℤ_[p]) * M ^ 2 * e ^ 2 + (C₀ : ℤ_[p]) * e ^ 4 := by
    apply mul_left_cancel₀ natCast_ne_zero_padicInt
    linear_combination h'
  have h3 := congrArg PadicInt.toZMod h2
  simp only [map_pow, map_add, map_mul, map_intCast, hp0, zero_mul] at h3
  obtain ⟨hM, he⟩ := h _ _ h3.symm
  rcases hunit with hu | hu
  · exact (isUnit_iff_toZMod_ne_zero M).mp hu hM
  · exact (isUnit_iff_toZMod_ne_zero e).mp hu he

end Local

/-- The squares modulo 16. -/
theorem sq_mem_mod16 (r : ZMod 16) : r ^ 2 ∈ ({0, 1, 4, 9} : Finset (ZMod 16)) := by
  revert r; decide

/-- **The 2-adic criterion with a middle term**: if `A M⁴ + B M²e² + C e⁴` is never a square
modulo 16 when `M` or `e` is odd, then `N² = A M⁴ + B M²e² + C e⁴` has no nontrivial solution in
`ℚ₂`. -/
theorem not_exists_quartic₃_padic_two_of_mod16 {A B C : ℤ}
    (h : ∀ M e : ZMod 16, (M ^ 4 = 1 ∨ e ^ 4 = 1) →
      (A : ZMod 16) * M ^ 4 + (B : ZMod 16) * M ^ 2 * e ^ 2 + (C : ZMod 16) * e ^ 4 ∉
        ({0, 1, 4, 9} : Finset (ZMod 16))) :
    ¬ ∃ M e N : ℚ_[2], (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (A : ℚ_[2]) * M ^ 4 + (B : ℚ_[2]) * M ^ 2 * e ^ 2 + (C : ℚ_[2]) * e ^ 4 := by
  rintro ⟨M, e, N, hne, h'⟩
  obtain ⟨M, e, N, hunit, h'⟩ := exists_primitive_of_quartic₃ hne h'
  have h1 := congrArg (PadicInt.toZModPow (p := 2) 4) h'
  simp only [map_pow, map_add, map_mul, map_intCast] at h1
  change (PadicInt.toZModPow 4 N : ZMod 16) ^ 2 = (A : ZMod 16) * (PadicInt.toZModPow 4 M) ^ 4 +
    (B : ZMod 16) * (PadicInt.toZModPow 4 M) ^ 2 * (PadicInt.toZModPow 4 e) ^ 2 +
    (C : ZMod 16) * (PadicInt.toZModPow 4 e) ^ 4 at h1
  refine h (PadicInt.toZModPow 4 M) (PadicInt.toZModPow 4 e)
    (hunit.imp pow_four_toZModPow_of_isUnit pow_four_toZModPow_of_isUnit) ?_
  rw [← h1]
  exact sq_mem_mod16 _

/-! ### 4. From the Selmer conditions to `ℚ_p` and `ℝ` -/

/-- **Transport to `ℚ_[p]`** of a solution of `N² = d M⁴ + a₀ M² e² + (b/d) e⁴` in the completion
at a finite place, with `b = d c`. -/
theorem quartic₃_padic_of_place (v : HeightOneSpectrum (𝓞 ℚ)) {a₀ b d c : ℤ}
    (hbdc : b = d * c) (hd0 : d ≠ 0)
    (h : ∃ M e N : v.adicCompletion ℚ, (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : v.adicCompletion ℚ) * M ^ 4 + (a₀ : v.adicCompletion ℚ) * M ^ 2 * e ^ 2 +
        ((b : v.adicCompletion ℚ) / (d : v.adicCompletion ℚ)) * e ^ 4) :
    haveI : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
    ∃ M e N : ℚ_[(primesEquiv v : ℕ)], (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : ℚ_[(primesEquiv v : ℕ)]) * M ^ 4 +
        (a₀ : ℚ_[(primesEquiv v : ℕ)]) * M ^ 2 * e ^ 2 + (c : ℚ_[(primesEquiv v : ℕ)]) * e ^ 4 := by
  have : Fact (primesEquiv v : ℕ).Prime := ⟨(primesEquiv v).2⟩
  obtain ⟨M, e, N, hne, hq⟩ := h
  subst hbdc
  have hdK : (d : v.adicCompletion ℚ) ≠ 0 := by exact_mod_cast hd0
  have hq' : N ^ 2 = (d : v.adicCompletion ℚ) * M ^ 4 +
      (a₀ : v.adicCompletion ℚ) * M ^ 2 * e ^ 2 + (c : v.adicCompletion ℚ) * e ^ 4 := by
    rw [hq]; push_cast; field_simp
  let σ := adicCompletion.padicEquiv v
  refine ⟨σ M, σ e, σ N, ?_, ?_⟩
  · exact hne.imp (fun h ↦ (map_ne_zero σ).mpr h) (fun h ↦ (map_ne_zero σ).mpr h)
  · have := congrArg σ hq'
    simpa [map_pow, map_add, map_mul, map_intCast] using this

/-- **A `p`-adic obstruction refutes local solubility everywhere.** -/
theorem not_quarticSoluble_of_padic (p : ℕ) [hp : Fact p.Prime] {a₀ b d c : ℤ}
    (hbdc : b = d * c) (hd0 : d ≠ 0)
    (hno : ¬ ∃ M e N : ℚ_[p], (M ≠ 0 ∨ e ≠ 0) ∧
      N ^ 2 = (d : ℚ_[p]) * M ^ 4 + (a₀ : ℚ_[p]) * M ^ 2 * e ^ 2 + (c : ℚ_[p]) * e ^ 4) :
    ¬ QuarticSoluble a₀ b d := by
  intro hall
  have h := quartic₃_padic_of_place (place ⟨p, hp.out⟩) hbdc hd0 (hall (Sum.inl _))
  have hpe : primesEquiv (place ⟨p, hp.out⟩) = ⟨p, hp.out⟩ := primesEquiv_place' _
  revert h
  generalize primesEquiv (place ⟨p, hp.out⟩) = P at hpe
  subst hpe
  exact hno

/-- **A real obstruction refutes local solubility everywhere**: `d < 0` and `a² − 4b < 0`. -/
theorem not_quarticSoluble_real_of_disc_neg {a₀ b d : ℤ} (hd : d < 0)
    (hdisc : a₀ ^ 2 - 4 * b < 0) : ¬ QuarticSoluble a₀ b d := fun hall ↦
  not_exists_quartic_real_of_neg_of_disc_neg hd hdisc
    (exists_quartic_real_of_infinitePlace (hall (Sum.inr Rat.infinitePlace)))

/-- **The 3-adic obstruction**: `3 ∥ d`, `3 ∥ a₀`, `3 ∥ b/d`, with a reduced quartic that has only
the trivial zero modulo 3. -/
theorem not_quarticSoluble_three {a₀ b d A₀ B₀ C₀ : ℤ} (hd : d = 3 * A₀) (ha : a₀ = 3 * B₀)
    (hb : b = d * (3 * C₀)) (hd0 : d ≠ 0)
    (h : ∀ x y : ZMod 3, (A₀ : ZMod 3) * x ^ 4 + (B₀ : ZMod 3) * x ^ 2 * y ^ 2 +
      (C₀ : ZMod 3) * y ^ 4 = 0 → x = 0 ∧ y = 0) :
    ¬ QuarticSoluble a₀ b d :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  not_quarticSoluble_of_padic 3 hb hd0
    (not_exists_quartic₃_padic_of_dvd (A₀ := A₀) (B₀ := B₀) (C₀ := C₀) (by rw [hd]; norm_num)
      (by rw [ha]; norm_num) (by norm_num) (by exact_mod_cast h))

/-- **The 2-adic obstruction in the variables `M`, `E = 2e`**: `a₀ = 4B'`, `b/d = 16C'`, so the
quartic is `N² = d M⁴ + B' M²E² + C' E⁴`, and this is never a square modulo 16 with `M` or `E`
odd. -/
theorem not_quarticSoluble_two_of_scale {a₀ b d B' C' : ℤ} (ha : a₀ = 4 * B')
    (hb : b = d * (16 * C')) (hd0 : d ≠ 0)
    (h : ∀ M e : ZMod 16, (M ^ 4 = 1 ∨ e ^ 4 = 1) →
      (d : ZMod 16) * M ^ 4 + (B' : ZMod 16) * M ^ 2 * e ^ 2 + (C' : ZMod 16) * e ^ 4 ∉
        ({0, 1, 4, 9} : Finset (ZMod 16))) :
    ¬ QuarticSoluble a₀ b d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine not_quarticSoluble_of_padic 2 hb hd0 ?_
  rintro ⟨M, e, N, hne, hq⟩
  refine not_exists_quartic₃_padic_two_of_mod16 h ⟨M, 2 * e, N, ?_, ?_⟩
  · exact hne.imp id fun he ↦ mul_ne_zero two_ne_zero he
  · rw [hq, ha]
    push_cast
    ring

/-! ### 5. Squarefree divisors -/

theorem int_eq_of_natAbs_mem {d : ℤ} {s : Finset ℕ} (h : d.natAbs ∈ s) :
    ∃ n ∈ s, d = n ∨ d = -n := by
  refine ⟨d.natAbs, h, ?_⟩
  rcases Int.natAbs_eq d with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

/-- A squarefree divisor of `b` divides `m` when `b ∣ m^k`, `k ≠ 0`. -/
theorem natAbs_mem_divisors_of_squarefree {d b m : ℤ} {k : ℕ} (hk : k ≠ 0) (hsq : Squarefree d)
    (hdvd : d ∣ b) (hbm : b ∣ m ^ k) (hm : m ≠ 0) :
    d.natAbs ∈ m.natAbs.divisors := by
  have h : d ∣ m := (hsq.dvd_pow_iff_dvd hk).mp (hdvd.trans hbm)
  exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr h, Int.natAbs_ne_zero.mpr hm⟩

/-! ### 6. `89b1 ⊗ χ₋₃` -/

open TauTrack.Corners.Twists.TwistRho

/-- The change of variables carrying `E₈₀₁` to `y² = x(x² + 30x + 801)`: the 2-torsion point
`(15/4, −15/8)` goes to `(0, 0)`. -/
noncomputable def C801 : VariableChange ℚ := ⟨Units.mk0 (1 / 2) (by norm_num), 15 / 4, -1 / 2, -15 / 8⟩

theorem C801_smul : C801 • E801 = twoTorsionCurveQ 30 801 := by
  ext <;> simp [C801, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

theorem not_isSquare_801 : ¬ IsSquare ((801 : ℤ) : ℚ) := by
  rw [Int.cast_ofNat, ← Nat.cast_ofNat, Rat.isSquare_natCast_iff]
  rintro ⟨r, hr⟩
  have : r ≤ 29 := by nlinarith
  interval_cases r <;> omega

theorem not_isSquare_neg_2304 {a b : ℤ} (h : a ^ 2 - 4 * b = -2304) :
    ¬ IsSquare ((a ^ 2 - 4 * b : ℤ) : ℚ) := by
  rw [h]
  rintro ⟨r, hr⟩
  have := mul_self_nonneg r
  push_cast at hr
  linarith

/-- **`rank E_{30,801}(ℚ) = 0`.** -/
theorem finrank_twoTorsionCurveQ_30_801 :
    finrank ℤ (twoTorsionCurveQ 30 801).toAffine.Point = 0 := by
  obtain ⟨hpos, hle⟩ := two_pow_finrank_mul_natCard_mul_two_le 30 801 (by norm_num) (by norm_num)
    not_isSquare_801 (not_isSquare_neg_2304 (by norm_num)) {1, 89} {1, -1}
    (fun d hsq hd0 hdvd hloc ↦ by
      have hm := natAbs_mem_divisors_of_squarefree (m := 267) two_ne_zero hsq hdvd
        ⟨89, by norm_num⟩ (by norm_num)
      have hdiv : (267 : ℤ).natAbs.divisors = {1, 3, 89, 267} := by decide
      rw [hdiv] at hm
      obtain ⟨n, hn, hd | hd⟩ := int_eq_of_natAbs_mem hm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn <;>
        rcases hn with rfl | rfl | rfl | rfl <;> subst hd <;> norm_num at hd0 ⊢
      · exact not_quarticSoluble_three (A₀ := 1) (B₀ := 10) (C₀ := 89) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := 89) (B₀ := 10) (C₀ := 1) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      all_goals exact not_quarticSoluble_real_of_disc_neg (by norm_num) (by norm_num) hloc)
    (fun d hsq hd0 hdvd hloc ↦ by
      have hm := natAbs_mem_divisors_of_squarefree (m := 6) (k := 8) (by norm_num) hsq hdvd
        ⟨-729, by norm_num⟩ (by norm_num)
      have hdiv : (6 : ℤ).natAbs.divisors = {1, 2, 3, 6} := by decide
      rw [hdiv] at hm
      obtain ⟨n, hn, hd | hd⟩ := int_eq_of_natAbs_mem hm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn <;>
        rcases hn with rfl | rfl | rfl | rfl <;> subst hd <;> norm_num at hd0 ⊢
      · exact not_quarticSoluble_two_of_scale (B' := -15) (C' := -72) (by norm_num)
          (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := 1) (B₀ := -20) (C₀ := -256) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := 2) (B₀ := -20) (C₀ := -128) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_two_of_scale (B' := -15) (C' := 72) (by norm_num)
          (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := -1) (B₀ := -20) (C₀ := 256) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := -2) (B₀ := -20) (C₀ := 128) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc)
  have h2 := two_le_natCard_ker_two 30 801 (by norm_num) (by norm_num) hpos
  have hS : ({1, 89} : Finset ℤ).card * ({1, -1} : Finset ℤ).card = 4 := by decide
  rw [hS] at hle
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  have h5 := Nat.mul_le_mul (Nat.mul_le_mul h4 h2) (le_refl 2)
  omega

/-- **`rank E₈₀₁(ℚ) = 0`** for `89b1 ⊗ χ₋₃ : y² + xy = x³ − 4x² + 36x − 135`. -/
theorem finrank_point_E801 : finrank ℤ E801.toAffine.Point = 0 := by
  have e : (C801 • E801).toAffine.Point ≃+ E801.toAffine.Point :=
    Point.addEquivVariableChange E801 C801
  rw [← e.toIntLinearEquiv.finrank_eq]
  have h : ∀ (W : WeierstrassCurve ℚ), W = twoTorsionCurveQ 30 801 →
      finrank ℤ W.toAffine.Point = 0 := by
    rintro W rfl
    exact finrank_twoTorsionCurveQ_30_801
  exact h _ C801_smul

/-- **Weak BSD for `89b1 ⊗ χ₋₃`** (conductor 801). -/
theorem weakBSD_E801 : WeakBSD E801.toAffine :=
  weakBSD_E801_iff.mpr finrank_point_E801

/-! ### 7. `113a1 ⊗ χ₋₃` -/

/-- The change of variables carrying `E₁₀₁₇` to `y² = x(x² − 42x + 1017)`: the 2-torsion point
`(−21/4, 21/8)` goes to `(0, 0)`. -/
noncomputable def C1017 : VariableChange ℚ :=
  ⟨Units.mk0 (1 / 2) (by norm_num), -21 / 4, -1 / 2, 21 / 8⟩

theorem C1017_smul : C1017 • E1017 = twoTorsionCurveQ (-42) 1017 := by
  ext <;> simp [C1017, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange] <;> norm_num

theorem not_isSquare_1017 : ¬ IsSquare ((1017 : ℤ) : ℚ) := by
  rw [Int.cast_ofNat, ← Nat.cast_ofNat, Rat.isSquare_natCast_iff]
  rintro ⟨r, hr⟩
  have : r ≤ 32 := by nlinarith
  interval_cases r <;> omega

/-- **`rank E_{−42,1017}(ℚ) = 0`.** -/
theorem finrank_twoTorsionCurveQ_neg42_1017 :
    finrank ℤ (twoTorsionCurveQ (-42) 1017).toAffine.Point = 0 := by
  obtain ⟨hpos, hle⟩ := two_pow_finrank_mul_natCard_mul_two_le (-42) 1017 (by norm_num)
    (by norm_num) not_isSquare_1017 (not_isSquare_neg_2304 (by norm_num)) {1, 113} {1, -1}
    (fun d hsq hd0 hdvd hloc ↦ by
      have hm := natAbs_mem_divisors_of_squarefree (m := 339) two_ne_zero hsq hdvd
        ⟨113, by norm_num⟩ (by norm_num)
      have hdiv : (339 : ℤ).natAbs.divisors = {1, 3, 113, 339} := by decide
      rw [hdiv] at hm
      obtain ⟨n, hn, hd | hd⟩ := int_eq_of_natAbs_mem hm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn <;>
        rcases hn with rfl | rfl | rfl | rfl <;> subst hd <;> norm_num at hd0 ⊢
      · exact not_quarticSoluble_three (A₀ := 1) (B₀ := -14) (C₀ := 113) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := 113) (B₀ := -14) (C₀ := 1) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      all_goals exact not_quarticSoluble_real_of_disc_neg (by norm_num) (by norm_num) hloc)
    (fun d hsq hd0 hdvd hloc ↦ by
      have hm := natAbs_mem_divisors_of_squarefree (m := 6) (k := 8) (by norm_num) hsq hdvd
        ⟨-729, by norm_num⟩ (by norm_num)
      have hdiv : (6 : ℤ).natAbs.divisors = {1, 2, 3, 6} := by decide
      rw [hdiv] at hm
      obtain ⟨n, hn, hd | hd⟩ := int_eq_of_natAbs_mem hm <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn <;>
        rcases hn with rfl | rfl | rfl | rfl <;> subst hd <;> norm_num at hd0 ⊢
      · exact not_quarticSoluble_two_of_scale (B' := 21) (C' := -72) (by norm_num)
          (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := 1) (B₀ := 28) (C₀ := -256) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := 2) (B₀ := 28) (C₀ := -128) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_two_of_scale (B' := 21) (C' := 72) (by norm_num)
          (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := -1) (B₀ := 28) (C₀ := 256) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc
      · exact not_quarticSoluble_three (A₀ := -2) (B₀ := 28) (C₀ := 128) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by decide) hloc)
  have h2 := two_le_natCard_ker_two (-42) 1017 (by norm_num) (by norm_num) hpos
  have hS : ({1, 113} : Finset ℤ).card * ({1, -1} : Finset ℤ).card = 4 := by decide
  rw [hS] at hle
  by_contra hr
  have h4 := Nat.pow_le_pow_right two_pos (Nat.one_le_iff_ne_zero.mpr hr)
  have h5 := Nat.mul_le_mul (Nat.mul_le_mul h4 h2) (le_refl 2)
  omega

/-- **`rank E₁₀₁₇(ℚ) = 0`** for `113a1 ⊗ χ₋₃ : y² + xy = x³ + 5x² + 36x + 189`. -/
theorem finrank_point_E1017 : finrank ℤ E1017.toAffine.Point = 0 := by
  have e : (C1017 • E1017).toAffine.Point ≃+ E1017.toAffine.Point :=
    Point.addEquivVariableChange E1017 C1017
  rw [← e.toIntLinearEquiv.finrank_eq]
  have h : ∀ (W : WeierstrassCurve ℚ), W = twoTorsionCurveQ (-42) 1017 →
      finrank ℤ W.toAffine.Point = 0 := by
    rintro W rfl
    exact finrank_twoTorsionCurveQ_neg42_1017
  exact h _ C1017_smul

/-- **Weak BSD for `113a1 ⊗ χ₋₃`** (conductor 1017). -/
theorem weakBSD_E1017 : WeakBSD E1017.toAffine :=
  weakBSD_E1017_iff.mpr finrank_point_E1017

end TauTrack.Corners.BSD99
