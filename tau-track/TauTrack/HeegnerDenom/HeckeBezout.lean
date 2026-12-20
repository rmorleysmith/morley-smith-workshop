/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauTrack.HeegnerDenom.HeegnerValues
public import TauTrack.Heegner.ModularPolynomialKronecker

/-!
# Hecke–Bézout certificates for modular parametrisations with denominators

When `T₀ = φ(0) = O`, the Fricke involution `w_N` preserves the pole fibre `φ⁻¹(O)`, so no
Fricke–Bézout certificate `u·d + v·(d ∘ w_N) = m` exists. A prime Hecke operator `T_ℓ` (`ℓ ∤ N`)
whose correspondence moves every zero of `d` off the zero locus of `d` supplies a replacement
Hecke chart (`STRUCTURES 1.300`):

* `modularPolyQ ℓ`: the modular polynomial `Φ_ℓ` viewed in `(ℚ[X])[Y]`.
* `heckeResultant ℓ D`: the polynomial `R_ℓ(D)(X) = Res_Y(Φ_ℓ(X, Y), D(Y)) ∈ ℚ[X]`.
* **`aeval_j_heckeResultant`**: Kronecker factorisation on `ℍ`:
  `R_ℓ(D)(j(τ)) = ∏_{A ∈ primitiveReps ℓ} D(j(A • τ))` for every prime `ℓ` and `D ∈ ℚ[X]`.
* `heckeResultant_X_sub_C`, `heckeResultant_mul`, `heckeResultant_C_mul`: explicit algebraic
  evaluation rules (reducing `R_ℓ(D)` to `∏_r (-1)^{ℓ+1} Φ_ℓ(X, r)` when `D` splits over `ℚ`).
* **`DenomBridge.HeckeBezout`**: general certificate `u · d + v · ∏_A (d ∘ A) = m` (`m ∈ ℚˣ`,
  `u, v ∈ IsGamma0Fn N ℚ`) paired with the Hecke relation `∑_A φ(A • τ) = a_ℓ • φ(τ)`.
* **`DenomBridge.HeckeBezout.ofPolyJ`** and **`ofPolyJCoprime`**: construct `HeckeBezout` from
  a polynomial Bézout identity `U · D + V · heckeResultant ℓ D = C m` (or `IsCoprime D (heckeResultant ℓ D)`).
* **`HeckeBezout.d_ne_zero_or_forall_nbr`**: at every `τ ∈ ℍ`, either `d(τ) ≠ 0` or every
  Hecke neighbour satisfies `d(A • τ) ≠ 0`.
* **`HeckeBezout.valuation_eq_one_or_forall_nbr`**: in any nonarchimedean valued field, if
  `u, v, d, d_A` are local integers and `m` is a local unit, then either `d` is a unit or every
  neighbour `d_A` is a unit.
-/

@[expose] public section

open UpperHalfPlane Polynomial WeierstrassCurve
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauTrack.Heegner.ModularPolynomial TauTrack.HeegnerBridge TauTrack.PeriodBridge
open scoped MatrixGroups

noncomputable section

namespace TauTrack.HeegnerDenom

/-! ## The Hecke resultant `R_ℓ(D) = Res_Y(Φ_ℓ(X, Y), D(Y))` and its Kronecker factorisation -/

/-- The modular polynomial `Φ_ℓ` lifted from `(ℤ[X])[Y]` to `(ℚ[X])[Y]`. -/
def modularPolyQ (ℓ : ℕ) : (ℚ[X])[X] :=
  (modularPoly ℓ).map (Polynomial.mapRingHom (Int.castRingHom ℚ))

/-- The Hecke resultant polynomial `R_ℓ(D)(X) = Res_Y(Φ_ℓ(X, Y), D(Y)) ∈ ℚ[X]`. -/
def heckeResultant (ℓ : ℕ) (D : ℚ[X]) : ℚ[X] :=
  Polynomial.resultant (modularPolyQ ℓ) (D.map Polynomial.C) (ℓ + 1) D.natDegree

theorem natDegree_modularPolyQ {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (modularPolyQ ℓ).natDegree = ℓ + 1 := by
  rw [modularPolyQ, (monic_modularPoly hℓ).natDegree_map, natDegree_modularPoly hℓ]

theorem monic_modularPolyQ {ℓ : ℕ} (hℓ : ℓ.Prime) : (modularPolyQ ℓ).Monic :=
  (monic_modularPoly hℓ).map _

private theorem map_modularPolyQ_aeval_j {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (τ : ℍ) :
    (modularPolyQ ℓ).map (Polynomial.aeval (j τ) : ℚ[X] →ₐ[ℚ] ℂ).toRingHom =
      cyclicIsogenyPolynomial ℓ j τ := by
  rw [modularPolyQ, Polynomial.map_map]
  have hcomp : ((Polynomial.aeval (j τ) : ℚ[X] →ₐ[ℚ] ℂ).toRingHom.comp
      (Polynomial.mapRingHom (Int.castRingHom ℚ))) =
      Polynomial.eval₂RingHom (Int.castRingHom ℂ) (j τ) := by
    apply Polynomial.ringHom_ext
    · intro z
      simp
    · simp
  rw [hcomp]
  exact modularPoly_map_eval_j hℓ τ

private theorem map_map_C_aeval {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : S) (D : R[X]) :
    (D.map Polynomial.C).map (Polynomial.aeval x : R[X] →ₐ[R] S).toRingHom =
      D.map (algebraMap R S) := by
  rw [Polynomial.map_map]
  congr 1
  ext r
  simp

/-- **Kronecker factorisation of the Hecke resultant on `ℍ`**:
for every prime `ℓ`, every `D ∈ ℚ[X]`, and every `τ : ℍ`,
`R_ℓ(D)(j(τ)) = ∏_{A ∈ primitiveReps ℓ} D(j(A • τ))`. -/
theorem aeval_j_heckeResultant {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (D : ℚ[X]) (τ : ℍ) :
    Polynomial.aeval (j τ) (heckeResultant ℓ D) =
      ∏ A ∈ primitiveReps (ℓ : ℤ),
        Polynomial.aeval (j (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ)) D := by
  rw [heckeResultant]
  change (Polynomial.aeval (j τ) : ℚ[X] →ₐ[ℚ] ℂ).toRingHom
      (Polynomial.resultant (modularPolyQ ℓ) (D.map Polynomial.C) (ℓ + 1) D.natDegree) = _
  rw [← Polynomial.resultant_map_map, map_modularPolyQ_aeval_j hℓ τ, map_map_C_aeval]
  have hdeg_cyc : (cyclicIsogenyPolynomial ℓ j τ).natDegree = ℓ + 1 := by
    rw [← map_modularPolyQ_aeval_j hℓ τ, (monic_modularPolyQ hℓ).natDegree_map,
      natDegree_modularPolyQ hℓ]
  have hlead :
      ∏ A ∈ primitiveReps (ℓ : ℤ),
          (X - C (j (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ))).leadingCoeff ≠ 0 := by
    have h1 : ∀ A ∈ primitiveReps (ℓ : ℤ),
        (X - C (j (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ))).leadingCoeff = 1 :=
      fun A _ ↦ Polynomial.monic_X_sub_C _
    rw [Finset.prod_eq_one h1]
    exact one_ne_zero
  have hdeg_D : (D.map (algebraMap ℚ ℂ)).natDegree ≤ D.natDegree := Polynomial.natDegree_map_le
  rw [← hdeg_cyc, cyclicIsogenyPolynomial_def,
    Polynomial.resultant_prod_left _ _ _ _ hlead hdeg_D]
  refine Finset.prod_congr rfl fun A _ ↦ ?_
  have hdeg1 : (X - C (j (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ))).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C _
  rw [hdeg1, Polynomial.resultant_X_sub_C_left _ _ _ hdeg_D, Polynomial.aeval_def,
    Polynomial.eval_map]

/-- Algebraic evaluation of `heckeResultant ℓ` on a linear factor `X - C r`:
`R_ℓ(X - r) = (-1)^{ℓ + 1} · Φ_ℓ(X, r)`. -/
theorem heckeResultant_X_sub_C {ℓ : ℕ} (hℓ : ℓ.Prime) (r : ℚ) :
    heckeResultant ℓ (X - C r) = (-1) ^ (ℓ + 1) * (modularPolyQ ℓ).eval (C r) := by
  rw [heckeResultant, Polynomial.natDegree_X_sub_C, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  exact Polynomial.resultant_X_sub_C_right _ _ _ (natDegree_modularPolyQ hℓ).le

/-- Multiplicativity of `heckeResultant ℓ` in `D` (for nonzero polynomials in `ℚ[X]`):
`R_ℓ(D₁ · D₂) = R_ℓ(D₁) · R_ℓ(D₂)`. -/
theorem heckeResultant_mul {ℓ : ℕ} (hℓ : ℓ.Prime) {D₁ D₂ : ℚ[X]}
    (h₁ : D₁ ≠ 0) (h₂ : D₂ ≠ 0) :
    heckeResultant ℓ (D₁ * D₂) = heckeResultant ℓ D₁ * heckeResultant ℓ D₂ := by
  rw [heckeResultant, heckeResultant, heckeResultant, Polynomial.map_mul,
    Polynomial.natDegree_mul h₁ h₂]
  have h1 : (D₁.map Polynomial.C).natDegree = D₁.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective _
  have h2 : (D₂.map Polynomial.C).natDegree = D₂.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective _
  rw [← h1, ← h2]
  exact Polynomial.resultant_mul_right _ _ _ (ℓ + 1) (natDegree_modularPolyQ hℓ).le

/-- Scaling of `heckeResultant ℓ` by a nonzero constant:
`R_ℓ(c · D) = c^{ℓ + 1} · R_ℓ(D)`. -/
theorem heckeResultant_C_mul {ℓ : ℕ} {c : ℚ} (hc : c ≠ 0) (D : ℚ[X]) :
    heckeResultant ℓ (C c * D) = C (c ^ (ℓ + 1)) * heckeResultant ℓ D := by
  rw [heckeResultant, heckeResultant, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.natDegree_C_mul hc, Polynomial.resultant_C_mul_right, ← map_pow]

/-! ## General `DenomBridge.HeckeBezout` certificate -/

namespace DenomBridge

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- **A Hecke–Bézout certificate at a prime `ℓ ∤ N`** on a `DenomBridge N W`:
* the coordinate-free Hecke identity `∑_{A ∈ primitiveReps ℓ} φ(A • τ) = a_ℓ • φ(τ)`
  (supplied by `PeriodBridge.sum_param_primitiveReps_of_heckeT`);
* rational modular functions `u, v ∈ IsGamma0Fn N ℚ` and a nonzero rational `m` satisfying
  `u τ · d τ + v τ · ∏_{A ∈ primitiveReps ℓ} d (A • τ) = m` on all of `ℍ`.

Consequently, at every `τ ∈ ℍ` (and modulo every prime `w` away from finitely many primes at CM
points), either `d(τ)` avoids `0` or every Hecke neighbour `d(A • τ)` does. -/
structure HeckeBezout (D : DenomBridge N W) (ℓ : ℕ) [NeZero ℓ] where
  hℓ : ℓ.Prime
  hℓN : ¬ ℓ ∣ N
  a_ℓ : ℤ
  hHecke : ∀ τ : ℍ,
    ∑ A ∈ primitiveReps (ℓ : ℤ),
        D.base.param (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ) =
      a_ℓ • D.base.param τ
  u : ℍ → ℂ
  v : ℍ → ℂ
  m : ℚ
  hu : IsGamma0Fn N ℚ u
  hv : IsGamma0Fn N ℚ v
  hm : m ≠ 0
  bezout : ∀ τ : ℍ,
    u τ * D.d τ +
      v τ * (∏ A ∈ primitiveReps (ℓ : ℤ),
        D.d (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ)) = (m : ℂ)

/-- **Polynomial-in-`j` constructor for `HeckeBezout`**:
given `D.d τ = P(j(τ))` for `P ∈ ℚ[X]`, and an explicit Bézout identity
`U · P + V · heckeResultant ℓ P = C m` (`m ≠ 0`), constructs a `HeckeBezout ℓ` certificate
with `u(τ) = U(j(τ))` and `v(τ) = V(j(τ))`. -/
def HeckeBezout.ofPolyJ {D : DenomBridge N W} {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (a_ℓ : ℤ)
    (hHecke : ∀ τ : ℍ,
      ∑ A ∈ primitiveReps (ℓ : ℤ),
          D.base.param (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ) =
        a_ℓ • D.base.param τ)
    (P : ℚ[X]) (hd_eq : ∀ τ : ℍ, D.d τ = Polynomial.aeval (j τ) P)
    (U V : ℚ[X]) (m : ℚ) (hm : m ≠ 0)
    (huv : U * P + V * heckeResultant ℓ P = Polynomial.C m) :
    D.HeckeBezout ℓ where
  hℓ := hℓ
  hℓN := hℓN
  a_ℓ := a_ℓ
  hHecke := hHecke
  u := fun τ ↦ Polynomial.aeval (j τ) U
  v := fun τ ↦ Polynomial.aeval (j τ) V
  m := m
  hu := isGamma0Fn_aeval_j N U
  hv := isGamma0Fn_aeval_j N V
  hm := hm
  bezout τ := by
    have h := congrArg (Polynomial.aeval (j τ)) huv
    simp only [map_add, map_mul, Polynomial.aeval_C, eq_ratCast] at h
    rw [aeval_j_heckeResultant hℓ P τ] at h
    simpa only [hd_eq] using h

/-- **Coprime-polynomial constructor for `HeckeBezout`**:
extracts `(U, V)` with `m = 1` from `IsCoprime P (heckeResultant ℓ P)` in `ℚ[X]`. -/
def HeckeBezout.ofPolyJCoprime {D : DenomBridge N W} {ℓ : ℕ} [NeZero ℓ]
    (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (a_ℓ : ℤ)
    (hHecke : ∀ τ : ℍ,
      ∑ A ∈ primitiveReps (ℓ : ℤ),
          D.base.param (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A • τ) =
        a_ℓ • D.base.param τ)
    (P : ℚ[X]) (hd_eq : ∀ τ : ℍ, D.d τ = Polynomial.aeval (j τ) P)
    (hcop : IsCoprime P (heckeResultant ℓ P)) :
    D.HeckeBezout ℓ :=
  HeckeBezout.ofPolyJ hℓ hℓN a_ℓ hHecke P hd_eq hcop.choose hcop.choose_spec.choose 1 one_ne_zero
    (by simpa [Polynomial.C_1] using hcop.choose_spec.choose_spec)

/-! ## Pointwise nonvanishing and ultrametric Bézout unit dichotomy -/

/-- Under `HeckeBezout`, at every `τ ∈ ℍ`, either `d τ ≠ 0` or every Hecke neighbour
satisfies `d (A • τ) ≠ 0`. -/
theorem HeckeBezout.d_ne_zero_or_forall_nbr {D : DenomBridge N W} {ℓ : ℕ} [NeZero ℓ]
    (hb : D.HeckeBezout ℓ) (τ : ℍ) :
    D.d τ ≠ 0 ∨ ∀ A ∈ primitiveReps (ℓ : ℤ),
      D.d (toGLReal (Nat.cast_ne_zero.mpr hb.hℓ.ne_zero) A • τ) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hd0, A₀, hA₀, hdA₀⟩ := h
  have hprod0 : ∏ A ∈ primitiveReps (ℓ : ℤ),
      D.d (toGLReal (Nat.cast_ne_zero.mpr hb.hℓ.ne_zero) A • τ) = 0 :=
    Finset.prod_eq_zero hA₀ hdA₀
  have hbez := hb.bezout τ
  rw [hd0, hprod0, mul_zero, mul_zero, add_zero] at hbez
  exact hb.hm (Rat.cast_eq_zero.mp hbez.symm)

/-- **Ultrametric Hecke–Bézout unit dichotomy**: in any nonarchimedean valued ring `L`, if
`u · d + v · ∏_{A ∈ s} d_A = m` with `Valued.v` of `u, v, d, d_A` all `≤ 1` and
`Valued.v m = 1`, then either `Valued.v d = 1` or `∀ A ∈ s, Valued.v (d_A) = 1`. -/
theorem HeckeBezout.valuation_eq_one_or_forall_nbr {L : Type*} [CommRing L]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Valued L Γ₀]
    {ι : Type*} {s : Finset ι}
    {u v d m : L} {d_nbr : ι → L}
    (hbez : u * d + v * (∏ i ∈ s, d_nbr i) = m)
    (hu : Valued.v u ≤ 1) (hv : Valued.v v ≤ 1)
    (hd : Valued.v d ≤ 1) (hnbr : ∀ i ∈ s, Valued.v (d_nbr i) ≤ 1)
    (hm : Valued.v m = 1) :
    Valued.v d = 1 ∨ ∀ i ∈ s, Valued.v (d_nbr i) = 1 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hd_ne, i₀, hi₀, hi₀_ne⟩ := h
  have hd_lt : Valued.v d < 1 := lt_of_le_of_ne hd hd_ne
  have hi₀_lt : Valued.v (d_nbr i₀) < 1 := lt_of_le_of_ne (hnbr i₀ hi₀) hi₀_ne
  have hprod_lt : Valued.v (∏ i ∈ s, d_nbr i) < 1 := by
    rw [map_prod, ← Finset.mul_prod_erase s _ hi₀]
    have hrest : ∏ i ∈ s.erase i₀, Valued.v (d_nbr i) ≤ 1 :=
      Finset.prod_le_one (fun i hi ↦ hnbr i (Finset.mem_of_mem_erase hi))
    calc Valued.v (d_nbr i₀) * ∏ i ∈ s.erase i₀, Valued.v (d_nbr i)
        ≤ Valued.v (d_nbr i₀) * 1 := mul_le_mul_of_nonneg_left hrest zero_le
      _ = Valued.v (d_nbr i₀) := mul_one _
      _ < 1 := hi₀_lt
  have h1 : Valued.v (u * d) < 1 := by
    rw [map_mul]
    calc Valued.v u * Valued.v d ≤ 1 * Valued.v d := mul_le_mul_of_nonneg_right hu zero_le
      _ = Valued.v d := one_mul _
      _ < 1 := hd_lt
  have h2 : Valued.v (v * ∏ i ∈ s, d_nbr i) < 1 := by
    rw [map_mul]
    calc Valued.v v * Valued.v (∏ i ∈ s, d_nbr i)
        ≤ 1 * Valued.v (∏ i ∈ s, d_nbr i) := mul_le_mul_of_nonneg_right hv zero_le
      _ = Valued.v (∏ i ∈ s, d_nbr i) := one_mul _
      _ < 1 := hprod_lt
  have hlt : Valued.v m < 1 := by
    rw [← hbez]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
  exact hlt.ne hm

end DenomBridge

end TauTrack.HeegnerDenom
