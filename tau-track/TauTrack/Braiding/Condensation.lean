module

public import TauTrack.Braiding.Weil
import all Mathlib.Algebra.Group.Subgroup.Defs
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import Mathlib.Algebra.Group.Subgroup.Even
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Algebra.Ring.Subgroup
import Mathlib.FieldTheory.Extension
import Mathlib.Geometry.Convex.Cone.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Order.Ideal
import Mathlib.Topology.Sets.Compacts
import TauCeti.Algebra.Ring.Subgroup
import TauCeti.GroupTheory.Index.Basic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Condensation: the Weil operators of `H^⊥/H` from those of `A` (S76)

Let `A` be a finite quadratic module and `H ≤ A` an isotropic subgroup (`q = 0` on `H`). Then
`B = H^⊥/H` is again a finite quadratic module (TauCeti's `orthogonalQuotient`). In anyon
language, `H` is a set of bosons with trivial mutual braiding, `H^⊥` the anyons with trivial
monodromy around them, and `B` the theory after condensing `H`.

The **condensation map** `R : ℂ[A] → ℂ[B]` sums a function over each fibre `x + H` of
`H^⊥ → B` (`isotropicRes`, defined in `WeilOwn.lean` as the fibre sum). This file proves, by our
own argument, that `R` intertwines the Weil operators:

* `isotropicRes_comp_weilT`: `R T_A = T_B R`, since `q` is constant on `x + H` for `x ∈ H^⊥`;
* `isotropicRes_comp_weilS`: `R S_A = S_B R` for nondegenerate `A`. The character
  `h ↦ e(−b(h, y))` of `H` sums to `|H|` for `y ∈ H^⊥` and to `0` otherwise
  (`sum_expCircle_pairing`), and `|A| = |B| |H|²` matches the normalisations.

So the condensed theory's characters `R χ` transform by the condensed modular data. The anomaly is
unchanged: TauCeti's `gaussSign_orthogonalQuotient` says `e(σ/8)` is the same for `A` and `B`
(`condense_modular`, through the braidings of `Weil.lean`).
-/

@[expose] public section

namespace TauTrack.Braiding

open TauCeti FiniteQuadraticModule WeilOwn

section Condensation

variable {A : FiniteQuadraticModule} {H : AddSubgroup A} (hH : A.IsIsotropic H)

include hH in
/-- The quadratic form is constant on `x + H` for `x ∈ H^⊥`. -/
theorem quadratic_add_of_mem_orthogonalComplement {x h : A}
    (hx : x ∈ A.toFiniteBilinearModule.orthogonalComplement H) (hh : h ∈ H) :
    A.quadratic (x + h) = A.quadratic x := by
  have hp := A.polar_eq_pairing x h
  rw [(FiniteBilinearModule.mem_orthogonalComplement_iff _ H x).mp hx h hh, QuadraticMap.polar,
    hH h hh, sub_zero, sub_eq_zero] at hp
  exact hp

variable [Fintype A] [Fintype H]

omit [Fintype A] in
/-- **Condensation commutes with `T`.** -/
theorem isotropicRes_comp_weilT :
    isotropicRes A hH ∘ₗ weilT A = weilT (A.orthogonalQuotient H hH) ∘ₗ isotropicRes A hH := by
  refine LinearMap.ext fun f ↦ funext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := A.orthogonalQuotientMk_surjective H hH q
  rw [LinearMap.comp_apply, LinearMap.comp_apply, isotropicRes_orthogonalQuotientMk_eq_sum,
    weilT_apply, isotropicRes_orthogonalQuotientMk_eq_sum, orthogonalQuotient_quadratic_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [weilT_apply, quadratic_add_of_mem_orthogonalComplement hH x.2 h.2]

omit [Fintype A] in
/-- **Orthogonality on `H`, inside `H^⊥`**: `Σ_{h ∈ H} e(−b(h, y)) = |H|` for `y ∈ H^⊥`. -/
theorem sum_expCircle_pairing_of_mem {y : A}
    (hy : y ∈ A.toFiniteBilinearModule.orthogonalComplement H) :
    ∑ h : H, expCircle (-A.toFiniteBilinearModule.pairing h y) = Fintype.card H := by
  have h0 (h : H) : expCircle (-A.toFiniteBilinearModule.pairing h y) = 1 := by
    rw [A.toFiniteBilinearModule.pairing_comm,
      (FiniteBilinearModule.mem_orthogonalComplement_iff _ H y).mp hy h h.2, neg_zero,
      AddChar.map_zero_eq_one]
  simp [h0]

omit [Fintype A] in
/-- **Orthogonality on `H`, outside `H^⊥`**: `Σ_{h ∈ H} e(−b(h, y)) = 0` for `y ∉ H^⊥`. -/
theorem sum_expCircle_pairing_of_not_mem {y : A}
    (hy : y ∉ A.toFiniteBilinearModule.orthogonalComplement H) :
    ∑ h : H, expCircle (-A.toFiniteBilinearModule.pairing h y) = 0 := by
  rw [FiniteBilinearModule.mem_orthogonalComplement_iff] at hy
  simp only [not_forall, exists_prop] at hy
  obtain ⟨h₀, hh₀, hne⟩ := hy
  set S := ∑ h : H, expCircle (-A.toFiniteBilinearModule.pairing h y)
  have hc : expCircle (-A.toFiniteBilinearModule.pairing h₀ y) ≠ 1 := by
    rw [Ne, expCircle_eq_one_iff, neg_eq_zero, A.toFiniteBilinearModule.pairing_comm]
    exact hne
  have hS : S = expCircle (-A.toFiniteBilinearModule.pairing h₀ y) * S := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (⟨h₀, hh₀⟩ : H)) _ _ fun h ↦ ?_).symm
    rw [Equiv.coe_addRight, AddSubgroup.coe_add, FiniteBilinearModule.pairing_add_left,
      neg_add, AddChar.map_add_eq_mul, mul_comm]
  have : (1 - expCircle (-A.toFiniteBilinearModule.pairing h₀ y)) * S = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc.symm)

omit [Fintype A] in
/-- The sum of `g` over the fibre above `γ` of `H^⊥ → H^⊥/H` is the condensation `R g γ`. -/
theorem sum_fiber_eq_isotropicRes [Fintype (A.toFiniteBilinearModule.orthogonalComplement H)]
    [DecidableEq (A.orthogonalQuotient H hH)] (g : A → ℂ) (γ : A.orthogonalQuotient H hH) :
    ∑ y ∈ Finset.univ.filter (fun y ↦ A.orthogonalQuotientMk H hH y = γ), g y =
      isotropicRes A hH g γ := by
  obtain ⟨y₀, rfl⟩ := A.orthogonalQuotientMk_surjective H hH γ
  rw [isotropicRes_orthogonalQuotientMk_eq_sum]
  have hle := hH.le_orthogonalComplement
  refine Finset.sum_bij' (fun y hy ↦ ⟨(y : A) - y₀, (A.orthogonalQuotientMk_eq_iff H hH y y₀).mp
      (Finset.mem_filter.mp hy).2⟩) (fun h _ ↦ ⟨(y₀ : A) + h, add_mem y₀.2 (hle h.2)⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun h _ ↦ ?_) (fun y _ ↦ ?_) (fun h _ ↦ ?_) (fun y _ ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [A.orthogonalQuotientMk_eq_iff]
    simp
  · ext
    simp
  · ext
    simp
  · simp

/-- **Condensation commutes with `S`** for nondegenerate `A`: `R S_A = S_B R`, `B = H^⊥/H`. -/
theorem isotropicRes_comp_weilS (hA : A.IsNondegenerate) :
    isotropicRes A hH ∘ₗ weilS A = weilS (A.orthogonalQuotient H hH) ∘ₗ isotropicRes A hH := by
  classical
  have : Fintype (A.orthogonalQuotient H hH) := Fintype.ofFinite _
  refine LinearMap.ext fun f ↦ funext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := A.orthogonalQuotientMk_surjective H hH q
  set P := A.toFiniteBilinearModule.pairing
  set X := ∑ y : A.toFiniteBilinearModule.orthogonalComplement H,
    expCircle (-P x y) * f y with hX
  -- the left side: the sum over `h ∈ H` picks out `y ∈ H^⊥`
  have hL : ∑ h : H, weilFourier A f ((x : A) + h) = Fintype.card H * X := by
    simp only [weilFourier_apply_eq_sum]
    rw [Finset.sum_comm]
    have hterm (y : A) : ∑ h : H, expCircle (-P ((x : A) + h) y) * f y =
        (∑ h : H, expCircle (-P h y)) * (expCircle (-P x y) * f y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [FiniteBilinearModule.pairing_add_left, neg_add, AddChar.map_add_eq_mul]
      ring
    refine (Finset.sum_congr rfl fun y _ ↦ hterm y).trans ?_
    rw [← Fintype.sum_subtype_add_sum_subtype
      (· ∈ A.toFiniteBilinearModule.orthogonalComplement H), Finset.mul_sum]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
      (Finset.sum_eq_zero fun y _ ↦ ?_)).trans (add_zero _)
    · rw [sum_expCircle_pairing_of_mem y.2]
    · rw [sum_expCircle_pairing_of_not_mem y.2, zero_mul]
  -- the right side: sum over `γ ∈ B` of the fibre sums
  have hR : ∑ γ : A.orthogonalQuotient H hH,
      expCircle (-(A.orthogonalQuotient H hH).toFiniteBilinearModule.pairing
        (A.orthogonalQuotientMk H hH x) γ) * isotropicRes A hH f γ = X := by
    rw [hX, ← Finset.sum_fiberwise Finset.univ (A.orthogonalQuotientMk H hH)]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← sum_fiber_eq_isotropicRes hH f γ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [← (Finset.mem_filter.mp hy).2, orthogonalQuotient_pairing_mk]
  -- the normalisations: `|A| = |B| |H|²`
  have hcard := FiniteQuadraticModule.IsNondegenerate.card_orthogonalQuotient_mul_card_sq A hA hH
  rw [Nat.card_eq_fintype_card (α := H)] at hcard
  rw [LinearMap.comp_apply, LinearMap.comp_apply, isotropicRes_orthogonalQuotientMk_eq_sum]
  simp only [weilS_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, hL, weilFourier_apply_eq_sum, hR, ← hcard]
  have hB : (0 : ℝ) < Nat.card (A.orthogonalQuotient H hH) := by exact_mod_cast Nat.card_pos
  have hH0 : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [Real.sqrt_mul hB.le, Real.sqrt_sq hH0.le]
  have : (√(Nat.card (A.orthogonalQuotient H hH) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hB).ne'
  have : ((Fintype.card H : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hH0.ne'
  push_cast
  field_simp

end Condensation

section CondensedBraiding

variable {A : FiniteQuadraticModule} [Fintype A] [DecidableEq A] {H : AddSubgroup A} [Fintype H]
  (hH : A.IsIsotropic H) [Fintype (A.orthogonalQuotient H hH)]
  [DecidableEq (A.orthogonalQuotient H hH)]
  {q : QuadForm (Multiplicative A) ℂ} {q' : QuadForm (Multiplicative (A.orthogonalQuotient H hH)) ℂ}

/-- **The condensed T-matrix**: for braidings with twists `e(q_A)` on `A` and `e(q_B)` on
`B = H^⊥/H`, `T_B (R f) = R (T_A f)`. -/
theorem modularT_mulVec_isotropicRes
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a))
    (hq' : ∀ b, (q' (Multiplicative.ofAdd b) : ℂ) =
      expCircle ((A.orthogonalQuotient H hH).quadratic b)) (f : A → ℂ) :
    (modularT q').mulVec (isotropicRes A hH f) = isotropicRes A hH ((modularT q).mulVec f) := by
  rw [← Matrix.toLinAlgEquiv'_apply, ← Matrix.toLinAlgEquiv'_apply, toLinAlgEquiv'_modularT hq,
    toLinAlgEquiv'_modularT hq', ← LinearMap.comp_apply, ← isotropicRes_comp_weilT hH,
    LinearMap.comp_apply]

/-- **The condensed S-matrix**: `S_B (R f) = R (S_A f)` for nondegenerate `A`. -/
theorem modularS_mulVec_isotropicRes (hA : A.IsNondegenerate)
    (hq : ∀ a : A, (q (Multiplicative.ofAdd a) : ℂ) = expCircle (A.quadratic a))
    (hq' : ∀ b, (q' (Multiplicative.ofAdd b) : ℂ) =
      expCircle ((A.orthogonalQuotient H hH).quadratic b)) (f : A → ℂ) :
    (modularS q').mulVec (isotropicRes A hH f) = isotropicRes A hH ((modularS q).mulVec f) := by
  rw [← Matrix.toLinAlgEquiv'_apply, ← Matrix.toLinAlgEquiv'_apply, toLinAlgEquiv'_modularS hq,
    toLinAlgEquiv'_modularS hq', ← LinearMap.comp_apply, ← isotropicRes_comp_weilS hH hA,
    LinearMap.comp_apply]

omit [Fintype A] [DecidableEq A] [Fintype H] in
/-- **Condensation keeps the anomaly**: `(S_B T_B)³ = e(σ_A/8) · C_B`, with the Gauss-sum
invariant `σ_A` of `A` (TauCeti's `gaussSign_orthogonalQuotient`). -/
theorem condensed_modularS_mul_modularT_pow_three (hA : A.IsNondegenerate)
    (hq' : ∀ b, (q' (Multiplicative.ofAdd b) : ℂ) =
      expCircle ((A.orthogonalQuotient H hH).quadratic b)) :
    (modularS q' * modularT q') ^ 3 = expCircle (ZMod.toRatAddCircle 8 A.gaussSign) •
      chargeConjMatrix (A.orthogonalQuotient H hH) := by
  rw [modularS_mul_modularT_pow_three_eq_gaussSign
    (IsNondegenerate.isNondegenerate_orthogonalQuotient A hA hH) hq',
    gaussSign_orthogonalQuotient A hA hH]

end CondensedBraiding

end TauTrack.Braiding
