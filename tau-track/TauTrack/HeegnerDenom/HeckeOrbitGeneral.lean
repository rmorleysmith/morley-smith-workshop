/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.Roots
public import TauTrack.HeegnerBridge.NonDegenerate
public import TauCeti.NumberTheory.NumberField.Quadratic.ResidueUnits
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Tactic.Linarith.Frontend
import all TauTrack.HeegnerBridge.Roots
import Aesop.Search.Queue
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Prime
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.ShrinkingLemma
import TauCeti.Algebra.Prime.Basic
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.Data.ZMod.OrderOf
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.QuotSMulTop

/-!
# General-prime Hecke orbits and upper-triangular Hecke commutation

Provides the two pure Hecke-orbit ingredients needed for Frobenius congruences in a Hecke chart
(`FrobCongHecke.lean`):

1. **Explicit upper-triangular commutation of `T_ℓ` and `T_q`** (`heckePermIdx`, `heckeStepIdx`,
   `heckeTransInt`, `heckePermIdx_bijective`, `orbitMat_mul_commute`, `hecke_commute_Gamma0`):
   for distinct primes `ℓ ≠ q` and any `j : Fin (q + 1)`, every `i : Fin (ℓ + 1)` satisfies
   `orbitMat ℓ i · orbitMat q j = T^k · orbitMat q (heckeStepIdx j i) · orbitMat ℓ (heckePermIdx j i)`
   with `T^k ∈ Γ₀(N)` and `heckePermIdx j` a bijection on `Fin (ℓ + 1)`.
2. **General-prime Hecke orbit of a Heegner point** (`hecke_orbit_isHeegnerPoint_any_prime`):
   for ANY prime `ℓ ≠ N` (split, ramified, OR inert in `K`) with `ℓ ∤ f` and
   `4 (N ℓ)² < f² |discr K|`, every `T_ℓ`-neighbour `A • τ` of a Heegner point `τ` for
   `(f, c)` is a Heegner point of EITHER conductor `f` OR conductor `f * ℓ` (with `mapPic c' = c`).
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField
open TauCeti TauCeti.ModularForm TauCeti.Multiquadratic FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial
open TauTrack.HeegnerBridge
open scoped MatrixGroups Manifold NumberField

noncomputable section

namespace TauTrack.HeegnerDenom

/-! ## 1. Commutation of `primitiveReps ℓ` and `primitiveReps q` modulo `T^k ∈ Γ₀(N)` -/

section HeckeCommutation

def transSL (k : ℤ) : SL(2, ℤ) :=
  ⟨!![1, k; 0, 1], by simp [Matrix.det_fin_two]⟩

private theorem transSL_mem_Gamma0 (N : ℕ) (k : ℤ) : transSL k ∈ Gamma0 N := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  simp [transSL]

private theorem toGLReal_mul_smul {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime)
    (A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)) (B : FixedDetMatrix (Fin 2) ℤ (q : ℤ))
    (B' : FixedDetMatrix (Fin 2) ℤ (q : ℤ)) (A' : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ))
    (k : ℤ)
    (hmat : A.val * B.val = (transSL k : Matrix (Fin 2) (Fin 2) ℤ) * (B'.val * A'.val))
    (τ : ℍ) :
    toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A •
        (toGLReal (Nat.cast_ne_zero.mpr hq.ne_zero) B • τ) =
      transSL k •
        (toGLReal (Nat.cast_ne_zero.mpr hq.ne_zero) B' •
          (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) A' • τ)) := by
  have hℓ0 : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [← mul_smul, ← mul_smul]
  have hSL : ∀ z : ℍ, transSL k • z = Matrix.SpecialLinearGroup.mapGL ℝ (transSL k) • z :=
    fun _ ↦ MulAction.compHom_smul_def _ _ _
  rw [hSL, ← mul_smul]
  congr 1
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hcast := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ ((M i j : ℤ) : ℝ)) hmat
  have hmap : ∀ (M : SL(2, ℤ)) (r s : Fin 2),
      ((Matrix.SpecialLinearGroup.mapGL ℝ M : Matrix (Fin 2) (Fin 2) ℝ) r s) = ((M.1 r s : ℤ) : ℝ) :=
    fun _ _ _ ↦ rfl
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, toGLReal_apply, hmap]
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul] using hcast

/-- Index-level permutation of `Fin (ℓ + 1)` induced by commuting `primitiveReps ℓ` past
`orbitMat q j`. -/
def heckePermIdx {ℓ q : ℕ} (hℓ : ℓ.Prime) (j : Fin (q + 1)) : Fin (ℓ + 1) → Fin (ℓ + 1) :=
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  Fin.cases
    (Fin.cases 0 fun b : Fin ℓ ↦
      Fin.succ ⟨(((q : ZMod ℓ)⁻¹ * (b : ZMod ℓ)).val), ZMod.val_lt _⟩)
    (fun c : Fin q ↦ Fin.cases 0 fun b : Fin ℓ ↦
      Fin.succ ⟨((c : ℕ) + (b : ℕ) * q) % ℓ, Nat.mod_lt _ hℓ.pos⟩)
    j

/-- Index-level step in `Fin (q + 1)` induced by commuting `orbitMat ℓ i` past `orbitMat q j`. -/
def heckeStepIdx {ℓ q : ℕ} (hq : q.Prime) (j : Fin (q + 1)) (i : Fin (ℓ + 1)) : Fin (q + 1) :=
  Fin.cases
    (fun _ : Fin (ℓ + 1) ↦ (0 : Fin (q + 1)))
    (fun c : Fin q ↦ Fin.cases
      (Fin.succ ⟨(ℓ * (c : ℕ)) % q, Nat.mod_lt _ hq.pos⟩)
      (fun b : Fin ℓ ↦ Fin.succ ⟨(((c : ℕ) + (b : ℕ) * q) / ℓ) % q, Nat.mod_lt _ hq.pos⟩))
    j i

/-- Integer translation exponent `k` for `orbitMat ℓ i * orbitMat q j = T^k * B' * A'`. -/
def heckeTransInt {ℓ q : ℕ} (hℓ : ℓ.Prime) (j : Fin (q + 1)) (i : Fin (ℓ + 1)) : ℤ :=
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  Fin.cases
    (Fin.cases (0 : ℤ) fun b : Fin ℓ ↦
      (((b : ℕ) : ℤ) - (q : ℤ) * ((((q : ZMod ℓ)⁻¹ * (b : ZMod ℓ)).val : ℕ) : ℤ)) / (ℓ : ℤ))
    (fun c : Fin q ↦ Fin.cases
      (((ℓ * (c : ℕ)) / q : ℕ) : ℤ)
      (fun b : Fin ℓ ↦ ((((c : ℕ) + (b : ℕ) * q) / ℓ / q : ℕ) : ℤ)))
    j i

theorem heckePermIdx_bijective {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime) (hℓq : ℓ ≠ q)
    (j : Fin (q + 1)) : Function.Bijective (heckePermIdx hℓ j) := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hq_ne : (q : ZMod ℓ) ≠ 0 := by
    intro h0
    have hd : ℓ ∣ q := (ZMod.natCast_eq_zero_iff q ℓ).mp h0
    exact hℓq ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp hd)
  refine Finite.injective_iff_bijective.mp ?_
  refine Fin.cases ?_ (fun c ↦ ?_) j
  · intro i₁ i₂ h
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => rfl
      | succ b₂ => simp [heckePermIdx] at h
    | succ b₁ =>
      induction i₂ using Fin.cases with
      | zero => simp [heckePermIdx] at h
      | succ b₂ =>
        simp only [heckePermIdx, Fin.cases_zero, Fin.cases_succ, Fin.succ_inj, Fin.mk.injEq] at h
        have hz : (q : ZMod ℓ)⁻¹ * (b₁ : ZMod ℓ) = (q : ZMod ℓ)⁻¹ * (b₂ : ZMod ℓ) :=
          ZMod.val_injective ℓ h
        have hb : (b₁ : ZMod ℓ) = (b₂ : ZMod ℓ) := mul_left_cancel₀ (inv_ne_zero hq_ne) hz
        have hval := congrArg ZMod.val hb
        rw [ZMod.val_natCast_of_lt b₁.isLt, ZMod.val_natCast_of_lt b₂.isLt] at hval
        exact congrArg Fin.succ (Fin.ext hval)
  · intro i₁ i₂ h
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => rfl
      | succ b₂ => simp [heckePermIdx] at h
    | succ b₁ =>
      induction i₂ using Fin.cases with
      | zero => simp [heckePermIdx] at h
      | succ b₂ =>
        simp only [heckePermIdx, Fin.cases_succ, Fin.succ_inj, Fin.mk.injEq] at h
        have hz : ((c : ℕ) + (b₁ : ℕ) * q : ZMod ℓ) = ((c : ℕ) + (b₂ : ℕ) * q : ZMod ℓ) := by
          have h1 : (((((c : ℕ) + (b₁ : ℕ) * q) % ℓ : ℕ) : ZMod ℓ)) =
              (((((c : ℕ) + (b₂ : ℕ) * q) % ℓ : ℕ) : ZMod ℓ)) := by rw [h]
          simpa [ZMod.natCast_mod] using h1
        have hmul : (b₁ : ZMod ℓ) * (q : ZMod ℓ) = (b₂ : ZMod ℓ) * (q : ZMod ℓ) := by
          linear_combination hz
        have hb : (b₁ : ZMod ℓ) = (b₂ : ZMod ℓ) := mul_right_cancel₀ hq_ne hmul
        have hval := congrArg ZMod.val hb
        rw [ZMod.val_natCast_of_lt b₁.isLt, ZMod.val_natCast_of_lt b₂.isLt] at hval
        exact congrArg Fin.succ (Fin.ext hval)

private theorem mul_upper2 (a₁ b₁ d₁ a₂ b₂ d₂ k a₃ b₃ d₃ a₄ b₄ d₄ : ℤ)
    (h00 : a₁ * a₂ = a₃ * a₄)
    (h01 : a₁ * b₂ + b₁ * d₂ = a₃ * b₄ + b₃ * d₄ + k * (d₃ * d₄))
    (h11 : d₁ * d₂ = d₃ * d₄) :
    !![a₁, b₁; 0, d₁] * !![a₂, b₂; 0, d₂] =
      !![1, k; 0, 1] * (!![a₃, b₃; 0, d₃] * !![a₄, b₄; 0, d₄]) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

theorem orbitMat_mul_commute {ℓ q : ℕ} [NeZero ℓ] [NeZero q] (hℓ : ℓ.Prime) (hq : q.Prime)
    (hℓq : ℓ ≠ q) (j : Fin (q + 1)) (i : Fin (ℓ + 1)) :
    (orbitMat ℓ i).val * (orbitMat q j).val =
      (transSL (heckeTransInt hℓ j i) : Matrix (Fin 2) (Fin 2) ℤ) *
        ((orbitMat q (heckeStepIdx hq j i)).val *
          (orbitMat ℓ (heckePermIdx hℓ j i)).val) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hq_ne : (q : ZMod ℓ) ≠ 0 := by
    intro h0
    exact hℓq ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp ((ZMod.natCast_eq_zero_iff q ℓ).mp h0))
  have h0 : ∀ n [NeZero n], (orbitMat n 0).val = !![(n : ℤ), 0; 0, 1] := fun _ _ ↦ rfl
  have hs : ∀ n [NeZero n] (b : Fin n),
      (orbitMat n (Fin.succ b)).val = !![1, (b : ℤ); 0, (n : ℤ)] := fun _ _ _ ↦ rfl
  have ht : ∀ k : ℤ, (transSL k : Matrix (Fin 2) (Fin 2) ℤ) = !![1, k; 0, 1] := fun _ ↦ rfl
  refine Fin.cases ?_ (fun c ↦ ?_) j
  · refine Fin.cases ?_ (fun b ↦ ?_) i
    · simp only [heckeTransInt, heckeStepIdx, heckePermIdx, Fin.cases_zero, h0, ht]
      exact mul_upper2 _ _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by ring) (by ring)
    · set b' : ℕ := (((q : ZMod ℓ)⁻¹ * (b : ZMod ℓ)).val)
      have hdvd : (ℓ : ℤ) ∣ (((b : ℕ) : ℤ) - (q : ℤ) * (b' : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        have hb'z : (b' : ZMod ℓ) = (q : ZMod ℓ)⁻¹ * (b : ZMod ℓ) := by
          simp [b']
        rw [hb'z, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul, sub_self]
      have hk : ((((b : ℕ) : ℤ) - (q : ℤ) * (b' : ℤ)) / (ℓ : ℤ)) * (ℓ : ℤ) =
          ((b : ℕ) : ℤ) - (q : ℤ) * (b' : ℤ) := Int.ediv_mul_cancel hdvd
      simp only [heckeTransInt, heckeStepIdx, heckePermIdx, Fin.cases_zero, Fin.cases_succ,
        h0, hs, ht]
      exact mul_upper2 _ _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by linarith) (by ring)
  · refine Fin.cases ?_ (fun b ↦ ?_) i
    · have hdiv : ℓ * (c : ℕ) = (ℓ * (c : ℕ)) % q + q * ((ℓ * (c : ℕ)) / q) :=
        (Nat.mod_add_div (ℓ * (c : ℕ)) q).symm
      have hdivZ : (ℓ : ℤ) * (c : ℕ) =
          ((ℓ * (c : ℕ)) % q : ℕ) + (q : ℤ) * ((ℓ * (c : ℕ)) / q : ℕ) := by
        exact_mod_cast hdiv
      simp only [heckeTransInt, heckeStepIdx, heckePermIdx, Fin.cases_zero, Fin.cases_succ,
        h0, hs, ht]
      exact mul_upper2 _ _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by linarith) (by ring)
    · set m : ℕ := ((c : ℕ) + (b : ℕ) * q) / ℓ
      have h1 : (c : ℕ) + (b : ℕ) * q = ((c : ℕ) + (b : ℕ) * q) % ℓ + ℓ * m :=
        (Nat.mod_add_div _ ℓ).symm
      have h2 : m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
      have h12 : (c : ℕ) + (b : ℕ) * q =
          ((c : ℕ) + (b : ℕ) * q) % ℓ + ℓ * (m % q) + ℓ * q * (m / q) := by
        calc (c : ℕ) + (b : ℕ) * q = ((c : ℕ) + (b : ℕ) * q) % ℓ + ℓ * m := h1
          _ = ((c : ℕ) + (b : ℕ) * q) % ℓ + ℓ * (m % q + q * (m / q)) := by rw [← h2]
          _ = _ := by ring
      have h12Z : ((c : ℕ) : ℤ) + ((b : ℕ) : ℤ) * (q : ℤ) =
          ((((c : ℕ) + (b : ℕ) * q) % ℓ : ℕ) : ℤ) + (ℓ : ℤ) * ((m % q : ℕ) : ℤ) +
          (ℓ : ℤ) * (q : ℤ) * ((m / q : ℕ) : ℤ) := by exact_mod_cast h12
      simp only [heckeTransInt, heckeStepIdx, heckePermIdx, Fin.cases_succ, hs, ht]
      exact mul_upper2 _ _ _ _ _ _ _ _ _ _ _ _ _ (by ring) (by linarith) (by ring)

/-- **Hecke commutation on `Γ₀(N)`-invariant functions**: for distinct primes `ℓ ≠ q` and any
`Γ₀(N)`-invariant function `G : ℍ → α`,
`G (orbitMat ℓ i • (orbitMat q j • τ)) = G (orbitMat q (heckeStepIdx hq j i) • (orbitMat ℓ (heckePermIdx hℓ j i) • τ))`. -/
theorem hecke_commute_Gamma0 {N ℓ q : ℕ} [NeZero ℓ] [NeZero q] (hℓ : ℓ.Prime) (hq : q.Prime)
    (hℓq : ℓ ≠ q) {α : Type*} {G : ℍ → α}
    (hG : ∀ γ ∈ Gamma0 N, ∀ τ : ℍ, G (γ • τ) = G τ)
    (j : Fin (q + 1)) (i : Fin (ℓ + 1)) (τ : ℍ) :
    G (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (orbitMat ℓ i) •
        (toGLReal (Nat.cast_ne_zero.mpr hq.ne_zero) (orbitMat q j) • τ)) =
      G (toGLReal (Nat.cast_ne_zero.mpr hq.ne_zero) (orbitMat q (heckeStepIdx hq j i)) •
        (toGLReal (Nat.cast_ne_zero.mpr hℓ.ne_zero) (orbitMat ℓ (heckePermIdx hℓ j i)) • τ)) := by
  rw [toGLReal_mul_smul hℓ hq _ _ _ _ _ (orbitMat_mul_commute hℓ hq hℓq j i) τ,
    hG _ (transSL_mem_Gamma0 N _)]

end HeckeCommutation

/-! ## 2. General-prime Hecke orbit of a Heegner point (split, ramified, or inert `ℓ`) -/

section GeneralHeckeOrbit

variable {N : ℕ} [Fact N.Prime] [NeZero N]
  {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (H : HeegnerPrime K N)

include hK in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
private theorem absNorm_eq_of_mul_eq_span_prime {ℓ : ℕ} (hℓ : ℓ.Prime)
    {P Q : Ideal (𝓞 K)} (hP : P.IsPrime) (hQ : Q.IsPrime)
    (hPQ : P * Q = Ideal.span {(ℓ : 𝓞 K)}) :
    Ideal.absNorm P = ℓ ∧ Ideal.absNorm Q = ℓ := by
  have hfin : Module.finrank ℤ (𝓞 K) = 2 := by rw [NumberField.RingOfIntegers.rank, hK]
  have hprod : Ideal.absNorm P * Ideal.absNorm Q = ℓ ^ 2 := by
    rw [← map_mul, hPQ, Ideal.absNorm_span_singleton,
      show (ℓ : 𝓞 K) = algebraMap ℤ (𝓞 K) (ℓ : ℤ) from (map_natCast (algebraMap ℤ (𝓞 K)) ℓ).symm,
      Algebra.norm_algebraMap_of_basis (NumberField.RingOfIntegers.basis K),
      ← Module.finrank_eq_card_chooseBasisIndex, hfin]
    simp
  have hP1 : Ideal.absNorm P ≠ 1 := fun h1 ↦ hP.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hQ1 : Ideal.absNorm Q ≠ 1 := fun h1 ↦ hQ.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hPdvd : Ideal.absNorm P ∣ ℓ ^ 2 := ⟨Ideal.absNorm Q, hprod.symm⟩
  obtain ⟨k, hk, hPk⟩ := (Nat.dvd_prime_pow hℓ).mp hPdvd
  have hk1 : k = 1 := by
    interval_cases k
    · exfalso; exact hP1 (by simpa using hPk)
    · rfl
    · exfalso; rw [hPk] at hprod
      have hQeq : Ideal.absNorm Q = 1 := by
        have hpos : 0 < ℓ ^ 2 := pow_pos hℓ.pos 2
        nlinarith
      exact hQ1 hQeq
  have hPeq : Ideal.absNorm P = ℓ := by simpa [hk1] using hPk
  have hQeq : Ideal.absNorm Q = ℓ := by
    rw [hPeq, sq] at hprod
    exact Nat.eq_of_mul_eq_mul_left hℓ.pos hprod
  exact ⟨hPeq, hQeq⟩

omit [NeZero N] in
/-- Non-degeneracy for mixed products `H.cls' * [P] ≠ H.cls * [Q]` when `4 (N ℓ)² < f² |discr K|`
and `N ≠ ℓ`, `P * Q = (ℓ)` with `P ≠ Q`. -/
private theorem cls'_mul_ne_cls_mul_of_lt {ℓ : ℕ} [Fact ℓ.Prime] (hℓN : ℓ ≠ N)
    {P Q : Ideal (𝓞 K)} (hP : P.IsPrime) (hQ : Q.IsPrime) (hPQ_ne : P ≠ Q)
    (hPQ : P * Q = Ideal.span {(ℓ : 𝓞 K)})
    (hmulN : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)})
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f) (hℓf : ¬ ℓ ∣ f)
    (hlt : 4 * ((N : ℤ) * (ℓ : ℤ)) ^ 2 < (f : ℤ) ^ 2 * |NumberField.discr K|) :
    let hP_norm := (absNorm_eq_of_mul_eq_span_prime hK Fact.out hP hQ hPQ).1
    let hQ_norm := (absNorm_eq_of_mul_eq_span_prime hK Fact.out hP hQ hPQ).2
    let pP : Pic (intAddMulOrder K f) :=
      (intAddMulOrder K f).picClass ⟨P, mem_integralIdealsPrimeTo_of_absNorm hK ℓ hP_norm f hℓf⟩
    let pQ : Pic (intAddMulOrder K f) :=
      (intAddMulOrder K f).picClass ⟨Q, mem_integralIdealsPrimeTo_of_absNorm hK ℓ hQ_norm f hℓf⟩
    H.cls' hK f hNf * pP ≠ H.cls hK f hNf * pQ := by
  intro hP_norm hQ_norm pP pQ heq
  have hN : N.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  -- Since `[𝔫] * [𝔫'] = 1` and `[P] * [Q] = 1`, `[𝔫'] * [P] = [𝔫] * [Q]` gives `([𝔫'] * [P])^2 = 1`.
  let L : HeegnerPrime K ℓ := ⟨P, Q, hP_norm, hQ_norm⟩
  have hL_mul : L.cls hK f hℓf * L.cls' hK f hℓf = 1 := L.cls_mul_cls' hK f hPQ hℓf
  have hH_mul : H.cls hK f hNf * H.cls' hK f hNf = 1 := H.cls_mul_cls' hK f hmulN hNf
  have hsq1 : (H.cls' hK f hNf * pP) * (H.cls' hK f hNf * pP) = 1 := by
    calc (H.cls' hK f hNf * pP) * (H.cls' hK f hNf * pP)
        = (H.cls' hK f hNf * pP) * (H.cls hK f hNf * pQ) := by rw [heq]
      _ = (H.cls hK f hNf * H.cls' hK f hNf) * (L.cls hK f hℓf * L.cls' hK f hℓf) := by
            change (H.cls' hK f hNf * L.cls hK f hℓf) * (H.cls hK f hNf * L.cls' hK f hℓf) = _
            ac_rfl
      _ = 1 := by rw [hH_mul, hL_mul, mul_one]
  -- Extract `α ∈ O_f` generating `(𝔫' * P)^2`.
  have hpic1 : (intAddMulOrder K f).picClass
      ((H.primeTo' hK f hNf * L.primeTo hK f hℓf) * (H.primeTo' hK f hNf * L.primeTo hK f hℓf)) = 1 := by
    rw [map_mul, map_mul]
    exact hsq1
  obtain ⟨α, hα, hspan⟩ := ((intAddMulOrder K f).picClass_eq_one_iff _).mp hpic1
  change (H.𝔫' * P) * (H.𝔫' * P) = Ideal.span {α} at hspan
  have hnorm : (Algebra.norm ℤ α).natAbs = (N * ℓ) * (N * ℓ) := by
    rw [← Ideal.absNorm_span_singleton, ← hspan, map_mul, map_mul, H.absNorm_𝔫', hP_norm]
  obtain ⟨a, β, rfl⟩ := mem_toRingOfIntegers_intAddMulOrder.mp hα
  by_cases hβ : β ∈ Set.range ((↑) : ℤ → 𝓞 K)
  · obtain ⟨m, rfl⟩ := hβ
    set k : ℤ := a + f * m
    have hk : ((a : 𝓞 K) + (f : 𝓞 K) * (m : 𝓞 K)) = (k : 𝓞 K) := by push_cast [k]; ring
    rw [hk] at hspan hnorm
    have hnk : Algebra.norm ℤ (k : 𝓞 K) = k ^ 2 := by
      have hcast : (k : 𝓞 K) = algebraMap ℤ (𝓞 K) k := by simp
      rw [hcast, Algebra.norm_algebraMap_of_basis (NumberField.RingOfIntegers.basis K),
        ← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hK]
    rw [hnk, Int.natAbs_pow, sq] at hnorm
    have hk_abs : k.natAbs = N * ℓ := Nat.mul_self_inj.mp hnorm
    have hspan_Nl : Ideal.span {(k : 𝓞 K)} = Ideal.span {((N * ℓ : ℕ) : 𝓞 K)} := by
      rcases Int.natAbs_eq k with h | h
      · rw [h, hk_abs]; simp
      · rw [h, hk_abs]; simp [Ideal.span_singleton_neg]
    rw [hspan_Nl, Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, ← hmulN, ← hPQ] at hspan
    -- `(𝔫' * P) * (𝔫' * P) = (𝔫 * 𝔫') * (P * Q)`, cancel `𝔫' * P` (nonzero).
    have h𝔫'0 : H.𝔫' ≠ 0 := fun h ↦ hN.ne_zero (by rw [← H.absNorm_𝔫', h]; simp)
    have hP0 : P ≠ 0 := fun h ↦ hℓ.ne_zero (by rw [← hP_norm, h]; simp)
    have hcancel : H.𝔫' * P = H.𝔫 * Q := by
      have h1 : (H.𝔫' * P) * (H.𝔫' * P) = (H.𝔫' * P) * (H.𝔫 * Q) := by
        rw [hspan]; ring
      exact mul_left_cancel₀ (mul_ne_zero h𝔫'0 hP0) h1
    -- `P` is prime and divides `H.𝔫 * Q`, hence `H.𝔫 ≤ P` (impossible since `ℓ ∤ N`) or `Q ≤ P` (`Q = P`).
    have hQ0 : Q ≠ 0 := fun h ↦ hℓ.ne_zero (by rw [← hQ_norm, h]; simp)
    have hQ_max : Q.IsMaximal := hQ.isMaximal hQ0
    have hdvd : H.𝔫 * Q ≤ P := hcancel ▸ Ideal.mul_le_right
    rcases hP.mul_le.mp hdvd with hle | hle
    · have hndvd : Ideal.absNorm P ∣ Ideal.absNorm H.𝔫 := Ideal.absNorm_dvd_absNorm_of_le hle
      rw [hP_norm, H.absNorm_𝔫] at hndvd
      exact hℓN ((Nat.prime_dvd_prime_iff_eq hℓ hN).mp hndvd)
    · exact hPQ_ne (hQ_max.eq_of_le hP.ne_top hle).symm
  · -- `β ∉ ℤ`: `|N(a + f β)| ≥ f² |Im β|² ≥ f² |discr K| / 4 > (N ℓ)²`, contradiction.
    let ι : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
    have hbound := abs_discr_le_four_mul_im_sq hK ι hβ
    have hcoe : ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K) = (a : K) + (f : K) * (β : K) := by
      push_cast; rfl
    have him : (ι ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K)).im = f * (ι (β : K)).im := by
      rw [hcoe, map_add, map_mul, map_intCast, map_natCast, Complex.add_im, Complex.mul_im]
      simp
    have hnormR : ((Algebra.norm ℚ ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K) : ℚ) : ℝ) =
        Complex.normSq (ι ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K)) :=
      norm_eq_normSq hK ι _
    have hN2 : |((Algebra.norm ℚ ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K) : ℚ) : ℝ)| =
        ((N : ℝ) * (ℓ : ℝ)) ^ 2 := by
      rw [← Algebra.coe_norm_int]
      have : ((Algebra.norm ℤ ((a : 𝓞 K) + (f : 𝓞 K) * β)).natAbs : ℝ) =
          ((N : ℝ) * (ℓ : ℝ)) ^ 2 := by
        rw [hnorm]; push_cast; ring
      rw [← this, Nat.cast_natAbs]
      push_cast
      rfl
    rw [hnormR, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_apply, him] at hN2
    have hre := mul_self_nonneg (ι ((((a : 𝓞 K) + (f : 𝓞 K) * β : 𝓞 K)) : K)).re
    have hltR : 4 * ((N : ℝ) * (ℓ : ℝ)) ^ 2 < (f : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| := by
      exact_mod_cast hlt
    have hf2 : 0 ≤ (f : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hbound hf2]

/-- **General-prime Hecke orbit of a Heegner point** (split, ramified, OR inert prime `ℓ ≠ N`):
whenever `ℓ ∤ f`, `N ∤ f`, and `4 (N ℓ)² < f² |discr K|`, every upper-triangular `A` of
determinant `ℓ` sends a Heegner point `τ` for `(f, c)` to a Heegner point of EITHER conductor `f`
OR conductor `f * ℓ` (with `mapPic c' = c`). -/
theorem hecke_orbit_isHeegnerPoint_any_prime {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (hℓN : ℓ ≠ N) (hmulN : H.𝔫 * H.𝔫' = Ideal.span {(N : 𝓞 K)}) (hneN : H.𝔫 ≠ H.𝔫')
    (f : ℕ) [NeZero f] (hℓf : ¬ ℓ ∣ f) (hNf : ¬ N ∣ f)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (hlt : 4 * ((N : ℤ) * (ℓ : ℤ)) ^ 2 < (f : ℤ) ^ 2 * |NumberField.discr K|)
    (c : Pic (intAddMulOrder K f)) {τ : ℍ} (hτ : IsHeegnerPoint hK ψ H f hNf c τ)
    (A : FixedDetMatrix (Fin 2) ℤ (ℓ : ℤ)) (hA : A.val 1 0 = 0) :
    have hNfℓ : ¬ N ∣ f * ℓ := fun hd ↦ by
      rcases (Fact.out : N.Prime).dvd_mul.mp hd with h1 | h2
      · exact hNf h1
      · exact hℓN ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h2).symm
    (∃ c' : Pic (intAddMulOrder K f),
      IsHeegnerPoint hK ψ H f hNf c'
        (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) A • τ)) ∨
    (∃ c' : Pic (intAddMulOrder K (f * ℓ)), (conductorOrderHom hK f ℓ).mapPic c' = c ∧
      IsHeegnerPoint hK ψ H (f * ℓ) hNfℓ c'
        (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) A • τ)) := by
  classical
  have hN : N.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have hℓ0 : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hNfℓ : ¬ N ∣ f * ℓ := fun hd ↦ by
    rcases hN.dvd_mul.mp hd with h1 | h2
    · exact hNf h1
    · exact hℓN ((Nat.prime_dvd_prime_iff_eq hN hℓ).mp h2).symm
  have hltN : 4 * (N : ℤ) ^ 2 < (f : ℤ) ^ 2 * |NumberField.discr K| := by
    have h1 : (1 : ℤ) ≤ (ℓ : ℤ) ^ 2 := by nlinarith [hℓ.two_le]
    nlinarith [sq_nonneg (N : ℤ)]
  have hltℓ : 4 * (ℓ : ℤ) ^ 2 < (f : ℤ) ^ 2 * |NumberField.discr K| := by
    have h1 : (1 : ℤ) ≤ (N : ℤ) ^ 2 := by nlinarith [hN.two_le]
    nlinarith [sq_nonneg (ℓ : ℤ)]
  have hnd : H.cls hK f hNf ≠ H.cls' hK f hNf := cls_ne_cls'_of_lt hK H f hmulN hneN hNf hltN
  have hndℓ : H.cls hK (f * ℓ) hNfℓ ≠ H.cls' hK (f * ℓ) hNfℓ :=
    cls_ne_cls'_mul hK H f hNf hNfℓ hnd
  have hfℓ1 : f * ℓ ≠ 1 := fun h ↦ hℓ.ne_one (Nat.eq_one_of_mul_eq_one_left h)
  -- Helper for the descending case `j(A • τ) = jPic (f * ℓ) c'`:
  have hdesc : ∀ (c' : Pic (intAddMulOrder K (f * ℓ))),
      (conductorOrderHom hK f ℓ).mapPic c' = c →
      j (toGLReal hℓ0 A • τ) = jPic K hK ψ (f * ℓ) c' →
      (∀ y : ℂ, evalModularPoly ℓ (jPic K hK ψ f (H.cls hK f hNf * c)) y = 0 →
        (∃ c₀ : Pic (intAddMulOrder K f), y = jPic K hK ψ f c₀) ∨
        ∃ c'' : Pic (intAddMulOrder K (f * ℓ)),
          (conductorOrderHom hK f ℓ).mapPic c'' = H.cls hK f hNf * c ∧
          y = jPic K hK ψ (f * ℓ) c'') →
      IsHeegnerPoint hK ψ H (f * ℓ) hNfℓ c' (toGLReal hℓ0 A • τ) := by
    intro c' hc' hj' hroots2
    obtain ⟨A', hA'⟩ := exists_scaleGL_smul_toGLReal_smul (N := N) hℓ0 A hA τ
    have h2 := modularPoly_eval_j_toGLReal_smul hℓ A' (scaleGL N • τ)
    rw [← hA'] at h2
    change evalModularPoly ℓ (jN N τ) (jN N (toGLReal hℓ0 A • τ)) = 0 at h2
    rw [hτ.2] at h2
    have h3 := modularPoly_eval_j_scaleGL hN (toGLReal hℓ0 A • τ)
    change evalModularPoly N (j (toGLReal hℓ0 A • τ)) (jN N (toGLReal hℓ0 A • τ)) = 0 at h3
    rw [hj'] at h3
    have hne : H.cls hK (f * ℓ) hNfℓ * c' ≠ H.cls' hK (f * ℓ) hNfℓ * c' :=
      fun h ↦ hndℓ (mul_right_cancel h)
    obtain ⟨-, hroots3⟩ := nodup_roots_modularPolyAt_jPic hK ψ (f * ℓ) (p := N) c'
      {H.cls hK (f * ℓ) hNfℓ * c', H.cls' hK (f * ℓ) hNfℓ * c'}
      (fun d hd ↦ by
        rcases Finset.mem_insert.mp hd with rfl | h
        · exact evalModularPoly_jPic_cls hK ψ H (f * ℓ) hNfℓ c'
        · rw [Finset.mem_singleton.mp h]; exact evalModularPoly_jPic_cls' hK ψ H (f * ℓ) hNfℓ c')
      (by
        rw [Finset.card_pair hne]
        have := sub_one_le_natCard_ker_mapPic hK (f * ℓ) hNfℓ (Or.inl hfℓ1)
        omega)
    rcases hroots2 _ h2 with ⟨c₀, hjN'⟩ | ⟨c'', hc'', hjN'⟩
    · exfalso
      rw [hjN'] at h3
      rcases hroots3 _ h3 with ⟨d, -, hjd⟩ | ⟨d, -, hjd⟩
      · exact jPic_ne_jPic_mul hK ψ f hℓ.one_lt c₀ d hjd
      · have heq_f : f = f * ℓ * N := by
          have h1 := isRoot_hilbertClassPolynomial_jPic hK ψ f c₀
          have h2' := isRoot_hilbertClassPolynomial_jPic hK ψ (f * ℓ * N) d
          rw [← hjd] at h2'
          have hd := TauCeti.BinaryQuadraticForm.eq_of_isRoot_hilbertClassPolynomial h1 h2'
          have e1 := neg_orderDiscrNat_eq hK f
          have e2 := neg_orderDiscrNat_eq hK (f * ℓ * N)
          rw [hd] at e1
          have hsq : ((f : ℤ) ^ 2) = ((f * ℓ * N : ℕ) : ℤ) ^ 2 :=
            mul_right_cancel₀ (NumberField.discr_ne_zero K) (e1.symm.trans e2)
          have hsqN : f ^ 2 = (f * ℓ * N) ^ 2 := by exact_mod_cast hsq
          exact (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsqN
        have hgt : f < f * ℓ * N := by
          have hf0 : 0 < f := NeZero.pos f
          have h1 : 1 < ℓ * N := by nlinarith [hℓ.two_le, hN.two_le]
          calc f = f * 1 := (mul_one f).symm
            _ < f * (ℓ * N) := Nat.mul_lt_mul_of_pos_left h1 hf0
            _ = f * ℓ * N := (mul_assoc f ℓ N).symm
        omega
    · refine ⟨hj', ?_⟩
      rw [hjN'] at h3
      rcases hroots3 _ h3 with ⟨d, hd, hjd⟩ | ⟨d, -, hjd⟩
      · have hc''d : c'' = d := jPic_injective hK ψ (f * ℓ) hjd
        rcases Finset.mem_insert.mp hd with rfl | h
        · rw [hjN', hc''d]
        · exfalso
          rw [Finset.mem_singleton.mp h] at hc''d
          have h4 := congrArg (conductorOrderHom hK f ℓ).mapPic hc''d
          rw [hc'', map_mul, mapPic_cls' hK H f hNf hNfℓ, hc'] at h4
          exact hnd (mul_right_cancel h4)
      · exact absurd hjd (jPic_ne_jPic_mul hK ψ (f * ℓ) hN.one_lt c'' d)
  -- Helper for the horizontal case `j(A • τ) = jPic f c'`:
  have hhoriz : ∀ (c' : Pic (intAddMulOrder K f)),
      j (toGLReal hℓ0 A • τ) = jPic K hK ψ f c' →
      (∀ y : ℂ, evalModularPoly ℓ (jPic K hK ψ f (H.cls hK f hNf * c)) y = 0 →
        (∃ c₀ : Pic (intAddMulOrder K f), c₀ ≠ H.cls' hK f hNf * c' ∧ y = jPic K hK ψ f c₀) ∨
        ∃ c'' : Pic (intAddMulOrder K (f * ℓ)), y = jPic K hK ψ (f * ℓ) c'') →
      IsHeegnerPoint hK ψ H f hNf c' (toGLReal hℓ0 A • τ) := by
    intro c' hj' hroots2
    obtain ⟨A', hA'⟩ := exists_scaleGL_smul_toGLReal_smul (N := N) hℓ0 A hA τ
    have h2 := modularPoly_eval_j_toGLReal_smul hℓ A' (scaleGL N • τ)
    rw [← hA'] at h2
    change evalModularPoly ℓ (jN N τ) (jN N (toGLReal hℓ0 A • τ)) = 0 at h2
    rw [hτ.2] at h2
    have h3 := modularPoly_eval_j_scaleGL hN (toGLReal hℓ0 A • τ)
    change evalModularPoly N (j (toGLReal hℓ0 A • τ)) (jN N (toGLReal hℓ0 A • τ)) = 0 at h3
    rw [hj'] at h3
    have hne : H.cls hK f hNf * c' ≠ H.cls' hK f hNf * c' := fun h ↦ hnd (mul_right_cancel h)
    obtain ⟨-, hroots3⟩ := nodup_roots_modularPolyAt_jPic hK ψ f (p := N) c'
      {H.cls hK f hNf * c', H.cls' hK f hNf * c'}
      (fun d hd ↦ by
        rcases Finset.mem_insert.mp hd with rfl | h
        · exact evalModularPoly_jPic_cls hK ψ H f hNf c'
        · rw [Finset.mem_singleton.mp h]; exact evalModularPoly_jPic_cls' hK ψ H f hNf c')
      (by
        rw [Finset.card_pair hne]
        have := sub_one_le_natCard_ker_mapPic hK f hNf (Or.inr hdiscr)
        omega)
    rcases hroots2 _ h2 with ⟨c₀, hc₀_ne, hjN'⟩ | ⟨c'', hjN'⟩
    · refine ⟨hj', ?_⟩
      rw [hjN'] at h3
      rcases hroots3 _ h3 with ⟨d, hd, hjd⟩ | ⟨d, -, hjd⟩
      · have hc₀d : c₀ = d := jPic_injective hK ψ f hjd
        rcases Finset.mem_insert.mp hd with rfl | h
        · rw [hjN', hc₀d]
        · exfalso; exact hc₀_ne (hc₀d.trans (Finset.mem_singleton.mp h))
      · exact absurd hjd (jPic_ne_jPic_mul hK ψ f hN.one_lt c₀ d)
    · exfalso
      rw [hjN'] at h3
      rcases hroots3 _ h3 with ⟨d, -, hjd⟩ | ⟨d, -, hjd⟩
      · exact jPic_ne_jPic_mul hK ψ f hℓ.one_lt d c'' hjd.symm
      · have h1 := isRoot_hilbertClassPolynomial_jPic hK ψ (f * ℓ) c''
        have h2' := isRoot_hilbertClassPolynomial_jPic hK ψ (f * N) d
        rw [← hjd] at h2'
        have hd := TauCeti.BinaryQuadraticForm.eq_of_isRoot_hilbertClassPolynomial h1 h2'
        have e1 := neg_orderDiscrNat_eq hK (f * ℓ)
        have e2 := neg_orderDiscrNat_eq hK (f * N)
        rw [hd] at e1
        have hsq : ((f * ℓ : ℕ) : ℤ) ^ 2 = ((f * N : ℕ) : ℤ) ^ 2 :=
          mul_right_cancel₀ (NumberField.discr_ne_zero K) (e1.symm.trans e2)
        have hsqN : (f * ℓ) ^ 2 = (f * N) ^ 2 := by exact_mod_cast hsq
        have hfℓN : f * ℓ = f * N := (Nat.pow_left_inj (by norm_num : 2 ≠ 0)).mp hsqN
        exact hℓN (Nat.eq_of_mul_eq_mul_left (NeZero.pos f) hfℓN)
  -- Split on the Kronecker character `χ_K(ℓ) ∈ {0, 1, -1}`!
  have hker := natCard_ker_mapPic hK f hℓf (Or.inr hdiscr)
  rcases fundamentalDiscriminantChar_isQuadratic (isFundamentalDiscr_discr hK) ℓ with hχ | hχ | hχ
  · -- Case 1: `ℓ` ramifies (`χ_K(ℓ) = 0`), unique prime `𝔭` above `ℓ` of norm `ℓ`.
    have hmem := (fundamentalDiscriminantChar_discr_eq_zero_iff hK ℓ).mp hχ
    have hncard := NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hK hmem
    obtain ⟨𝔭, h𝔭_set⟩ := Set.ncard_eq_one.mp hncard
    have h𝔭_mem : 𝔭 ∈ Ideal.primesOver (Ideal.span {(ℓ : ℤ)}) (𝓞 K) := by
      rw [h𝔭_set]; exact Set.mem_singleton 𝔭
    have : 𝔭.IsPrime := h𝔭_mem.1
    have : 𝔭.LiesOver (Ideal.span {(ℓ : ℤ)}) := h𝔭_mem.2
    have h𝔭_norm : Ideal.absNorm 𝔭 = ℓ :=
      NumberField.absNorm_eq_of_mem_ramifiedPrimes hK hmem 𝔭
    let L : HeegnerPrime K ℓ := ⟨𝔭, 𝔭, h𝔭_norm, h𝔭_norm⟩
    have hker_eq : Nat.card (conductorOrderHom hK f ℓ).mapPic.ker = ℓ := by
      rw [hχ, sub_zero] at hker; exact_mod_cast hker
    have h1 := modularPoly_eval_j_toGLReal_smul hℓ A τ
    rw [hτ.1] at h1
    obtain ⟨-, hroots1⟩ := nodup_roots_modularPolyAt_jPic hK ψ f (p := ℓ) c {L.cls hK f hℓf * c}
      (fun d hd ↦ by rw [Finset.mem_singleton.mp hd]; exact evalModularPoly_jPic_cls hK ψ L f hℓf c)
      (by rw [Finset.card_singleton, hker_eq]; omega)
    obtain ⟨-, hroots2⟩ := nodup_roots_modularPolyAt_jPic hK ψ f (p := ℓ) (H.cls hK f hNf * c)
      {L.cls hK f hℓf * (H.cls hK f hNf * c)}
      (fun d hd ↦ by
        rw [Finset.mem_singleton.mp hd]
        exact evalModularPoly_jPic_cls hK ψ L f hℓf (H.cls hK f hNf * c))
      (by rw [Finset.card_singleton, hker_eq]; omega)
    rcases hroots1 _ h1 with ⟨c', hc', hj'⟩ | ⟨c', hc', hj'⟩
    · left
      rw [Finset.mem_singleton.mp hc'] at hj'
      refine ⟨L.cls hK f hℓf * c, hhoriz (L.cls hK f hℓf * c) hj' fun y hy ↦ ?_⟩
      rcases hroots2 y hy with ⟨c₀, hc₀, rfl⟩ | ⟨c'', -, rfl⟩
      · left
        refine ⟨c₀, ?_, rfl⟩
        rw [Finset.mem_singleton.mp hc₀]
        intro hbad
        have hbad' : H.cls hK f hNf * (L.cls hK f hℓf * c) =
            H.cls' hK f hNf * (L.cls hK f hℓf * c) := by
          calc H.cls hK f hNf * (L.cls hK f hℓf * c)
              = L.cls hK f hℓf * (H.cls hK f hNf * c) := by ac_rfl
            _ = H.cls' hK f hNf * (L.cls hK f hℓf * c) := hbad
        exact hnd (mul_right_cancel hbad')
      · right; exact ⟨c'', rfl⟩
    · right
      refine ⟨c', hc', hdesc c' hc' hj' fun y hy ↦ ?_⟩
      rcases hroots2 y hy with ⟨c₀, -, rfl⟩ | ⟨c'', hc'', rfl⟩
      · left; exact ⟨c₀, rfl⟩
      · right; exact ⟨c'', hc'', rfl⟩
  · -- Case 2: `ℓ` splits (`χ_K(ℓ) = 1`), two distinct primes `P, Q` with `P * Q = (ℓ)`.
    obtain ⟨P, Q, hP, hQ, hPQ_ne, hPQ⟩ :=
      exists_span_natCast_eq_mul_of_fundamentalDiscriminantChar_discr_eq_one hK ℓ hχ
    have hPQ' : P * Q = Ideal.span {(ℓ : 𝓞 K)} := hPQ.symm
    obtain ⟨hP_norm, hQ_norm⟩ := absNorm_eq_of_mul_eq_span_prime hK hℓ hP hQ hPQ'
    let L : HeegnerPrime K ℓ := ⟨P, Q, hP_norm, hQ_norm⟩
    have hLnd : L.cls hK f hℓf ≠ L.cls' hK f hℓf := cls_ne_cls'_of_lt hK L f hPQ' hPQ_ne hℓf hltℓ
    have hker_eq : Nat.card (conductorOrderHom hK f ℓ).mapPic.ker = ℓ - 1 := by
      rw [hχ] at hker
      have hℓ1 : 1 ≤ ℓ := hℓ.one_lt.le
      omega
    have h1 := modularPoly_eval_j_toGLReal_smul hℓ A τ
    rw [hτ.1] at h1
    have hne1 : L.cls hK f hℓf * c ≠ L.cls' hK f hℓf * c := fun h ↦ hLnd (mul_right_cancel h)
    have hne2 : L.cls hK f hℓf * (H.cls hK f hNf * c) ≠ L.cls' hK f hℓf * (H.cls hK f hNf * c) :=
      fun h ↦ hLnd (mul_right_cancel h)
    obtain ⟨-, hroots1⟩ := nodup_roots_modularPolyAt_jPic hK ψ f (p := ℓ) c
      {L.cls hK f hℓf * c, L.cls' hK f hℓf * c}
      (fun d hd ↦ by
        rcases Finset.mem_insert.mp hd with rfl | h
        · exact evalModularPoly_jPic_cls hK ψ L f hℓf c
        · rw [Finset.mem_singleton.mp h]; exact evalModularPoly_jPic_cls' hK ψ L f hℓf c)
      (by rw [Finset.card_pair hne1, hker_eq]; have := hℓ.two_le; omega)
    obtain ⟨-, hroots2⟩ := nodup_roots_modularPolyAt_jPic hK ψ f (p := ℓ) (H.cls hK f hNf * c)
      {L.cls hK f hℓf * (H.cls hK f hNf * c), L.cls' hK f hℓf * (H.cls hK f hNf * c)}
      (fun d hd ↦ by
        rcases Finset.mem_insert.mp hd with rfl | h
        · exact evalModularPoly_jPic_cls hK ψ L f hℓf (H.cls hK f hNf * c)
        · rw [Finset.mem_singleton.mp h]
          exact evalModularPoly_jPic_cls' hK ψ L f hℓf (H.cls hK f hNf * c))
      (by rw [Finset.card_pair hne2, hker_eq]; have := hℓ.two_le; omega)
    have hmix1 := cls'_mul_ne_cls_mul_of_lt hK H hℓN hP hQ hPQ_ne hPQ' hmulN f hNf hℓf hlt
    have hmix2 := cls'_mul_ne_cls_mul_of_lt hK H hℓN hQ hP hPQ_ne.symm
      (mul_comm P Q ▸ hPQ') hmulN f hNf hℓf hlt
    rcases hroots1 _ h1 with ⟨c', hc', hj'⟩ | ⟨c', hc', hj'⟩
    · left
      refine ⟨c', hhoriz c' hj' fun y hy ↦ ?_⟩
      rcases hroots2 y hy with ⟨c₀, hc₀, rfl⟩ | ⟨c'', -, rfl⟩
      · left
        refine ⟨c₀, ?_, rfl⟩
        intro hbad
        rcases Finset.mem_insert.mp hc' with rfl | hc'2
        · rcases Finset.mem_insert.mp hc₀ with rfl | hc₀2
          · exact hnd (mul_right_cancel (by
              calc H.cls hK f hNf * (L.cls hK f hℓf * c)
                  = L.cls hK f hℓf * (H.cls hK f hNf * c) := by ac_rfl
                _ = H.cls' hK f hNf * (L.cls hK f hℓf * c) := hbad))
          · rw [Finset.mem_singleton.mp hc₀2] at hbad
            have htmp : (H.cls' hK f hNf * L.cls hK f hℓf) * c =
                (H.cls hK f hNf * L.cls' hK f hℓf) * c := by
              calc (H.cls' hK f hNf * L.cls hK f hℓf) * c
                  = H.cls' hK f hNf * (L.cls hK f hℓf * c) := by ac_rfl
                _ = L.cls' hK f hℓf * (H.cls hK f hNf * c) := hbad.symm
                _ = (H.cls hK f hNf * L.cls' hK f hℓf) * c := by ac_rfl
            exact hmix1 (mul_right_cancel htmp)
        · rw [Finset.mem_singleton.mp hc'2] at hbad
          rcases Finset.mem_insert.mp hc₀ with rfl | hc₀2
          · have htmp : (H.cls' hK f hNf * L.cls' hK f hℓf) * c =
                (H.cls hK f hNf * L.cls hK f hℓf) * c := by
              calc (H.cls' hK f hNf * L.cls' hK f hℓf) * c
                  = H.cls' hK f hNf * (L.cls' hK f hℓf * c) := by ac_rfl
                _ = L.cls hK f hℓf * (H.cls hK f hNf * c) := hbad.symm
                _ = (H.cls hK f hNf * L.cls hK f hℓf) * c := by ac_rfl
            exact hmix2 (mul_right_cancel htmp)
          · rw [Finset.mem_singleton.mp hc₀2] at hbad
            exact hnd (mul_right_cancel (by
              calc H.cls hK f hNf * (L.cls' hK f hℓf * c)
                  = L.cls' hK f hℓf * (H.cls hK f hNf * c) := by ac_rfl
                _ = H.cls' hK f hNf * (L.cls' hK f hℓf * c) := hbad))
      · right; exact ⟨c'', rfl⟩
    · right
      refine ⟨c', hc', hdesc c' hc' hj' fun y hy ↦ ?_⟩
      rcases hroots2 y hy with ⟨c₀, -, rfl⟩ | ⟨c'', hc'', rfl⟩
      · left; exact ⟨c₀, rfl⟩
      · right; exact ⟨c'', hc'', rfl⟩
  · -- Case 3: `ℓ` is inert (`χ_K(ℓ) = -1`), handled directly by `hecke_orbit_isHeegnerPoint`.
    right
    have hinert : (Ideal.span {(ℓ : 𝓞 K)}).IsPrime :=
      (fundamentalDiscriminantChar_discr_eq_neg_one_iff_isPrime hK ℓ).mp hχ
    exact hecke_orbit_isHeegnerPoint hK ψ H f hℓf hinert hNf hNfℓ (Or.inr hdiscr) hnd c hτ A hA

end GeneralHeckeOrbit

end TauTrack.HeegnerDenom
