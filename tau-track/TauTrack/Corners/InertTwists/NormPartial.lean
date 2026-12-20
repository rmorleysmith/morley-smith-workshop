/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormBoundary

/-!
# The first exceptional coefficient and its partial derivative
-/

@[expose] public section

noncomputable section

namespace TauTrack.Corners.InertTwists

open Polynomial Finset TauCeti TauTrack.Kolyvagin
open WeierstrassCurve

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N M : ℕ}

set_option maxHeartbeats 1200000

variable (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)
local notation "R" => MonoidAlgebra ℤ (Γ s)
local notation "ρ" => groupRingAct (Γ s) (A s)

local notation "π₀" => pointReduction H s
local notation "z" => fun i => MonoidAlgebra.of ℤ (Γ s) (H.σ s i)


/-- At degree |s|+p−1 the inhomogeneous term involves the partial
derivative at the same level, before any projection to the smaller field. -/
theorem normPoint_boundary (hp : p.Prime) {i : ι} (hi : i ∈ s) {k : ℕ}
    (hk : k+1 = (s.erase i).card+p) :
    (H.σ s i • (normPoint H s (k+1) - normPoint H s k) - normPoint H s (k+1)) -
      (((-1 : ℤ)^p * ((H.m i).choose p : ℕ) * (-1 : ℤ)^(s.erase i).card) •
        H.partialDerivativePoint s i) ∈ nsmulRange (p^N) := by
  let D : R := ∏ j ∈ s.erase i, kolyvaginDerivative ℤ (H.σ s j) (H.m j)
  let a : ℤ := (-1 : ℤ)^p * ((H.m i).choose p : ℕ) * (-1 : ℤ)^(s.erase i).card
  have e : π₀ (normDifference H s i k) = π₀ (a • D) := by
    rw [(normDifference_boundary H s hp hi).2 k hk,zsmul_eq_mul]
    have prod : ∏ j ∈ s.erase i, (reducedNorm H s j).coeff 1 =
        (-1 : R ⧸ pointIdeal H s)^(s.erase i).card * π₀ D := by
      simp only [D,map_prod,reducedNorm_one]
      exact Finset.prod_neg (s := s.erase i) fun j => π₀ (kolyvaginDerivative ℤ (H.σ s j) (H.m j))
    rw [prod]
    simp only [a,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_one,Int.cast_natCast,
      map_mul,map_pow,map_neg,map_one,map_natCast,mul_assoc]
  have h := readOperator_congr H s e
  rw [normDifference_read,map_zsmul] at h
  exact h

/-- A first difference in any auxiliary direction reads the signed
derivative. In particular the difference is independent of the direction. -/
theorem normPoint_difference (hp : p.Prime) (odd : 2 < p) {i : ι} (hi : i ∈ s) :
    normPoint H s (s.card+1) - (H.σ s i)⁻¹ • normPoint H s (s.card+1) -
      (-1 : ℤ)^s.card • H.derivativePoint s ∈ nsmulRange (p^N) := by
  have hc := Finset.card_erase_add_one hi
  have regular := normPoint_step H s hp hi (k := s.card) (by omega)
  simpa only [sub_add_sub_cancel] using add_mem regular (normPoint_leading H s)

theorem normPoint_direction (hp : p.Prime) (odd : 2 < p) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) :
    (H.σ s i)⁻¹ • normPoint H s (s.card+1) - (H.σ s j)⁻¹ • normPoint H s (s.card+1)
      ∈ nsmulRange (p^N) := by
  have h := sub_mem (normPoint_difference H s hp odd hj) (normPoint_difference H s hp odd hi)
  rwa [sub_sub_sub_cancel_right,sub_sub_sub_cancel_left] at h

end TauTrack.Corners.InertTwists
