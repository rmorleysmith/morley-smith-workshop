/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormAction

/-!
# The first possible coefficient is the actual Kolyvagin derivative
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

variable (H : HeegnerSystem E M ι Γ A) (s : Finset ι)
local notation "R" => MonoidAlgebra ℤ (Γ s)
local notation "ρ" => groupRingAct (Γ s) (A s)

local notation "π₀" => pointReduction H s
local notation "z" => fun i => MonoidAlgebra.of ℤ (Γ s) (H.σ s i)


def normProduct : R[X] := ∏ i ∈ s, shiftedNorm (z i) (H.m i)

/-- The point-valued coefficient, including the same transversal
as the derivative of the Heegner system. -/
def normPoint (k : ℕ) : A s := readOperator H s ((normProduct H s).coeff k)

def reducedNorm (i : ι) : (R ⧸ pointIdeal H s)[X] :=
  (shiftedNorm (z i) (H.m i)).map π₀

theorem reducedNorm_zero {i : ι} (hi : i ∈ s) : (reducedNorm H s i).coeff 0 = 0 := by
  rw [reducedNorm,coeff_map,shiftedNorm_coeff]
  have h := pointReduction_norm H s hi
  rw [liftedNorm_of_pow_eq_one (H.pow_m s i hi)] at h
  simpa only [pow_zero,one_mul,Nat.choose_zero_right,one_smul,map_pow] using h

theorem reducedNorm_one (i : ι) :
    (reducedNorm H s i).coeff 1 = -π₀ (kolyvaginDerivative ℤ (H.σ s i) (H.m i)) := by
  rw [reducedNorm,coeff_map,shiftedNorm_coeff,← normMoment_generator,normMoment_sum]
  simp only [pow_one,Nat.choose_one_right,neg_one_mul,map_neg]

theorem normProduct_coeff (k : ℕ) :
    π₀ ((normProduct H s).coeff k) = (∏ i ∈ s, reducedNorm H s i).coeff k := by
  rw [← coeff_map,normProduct,Polynomial.map_prod]
  rfl

theorem normPoint_low {k : ℕ} (hk : k < s.card) :
    normPoint H s k ∈ nsmulRange M := by
  have eq := (product_first s (reducedNorm H s) (fun _ hi => reducedNorm_zero H s hi)).1 k hk
  rw [← normProduct_coeff,← map_zero π₀] at eq
  have h := readOperator_congr H s eq
  rwa [map_zero,sub_zero] at h

/-- No factorial, and the statement includes the empty support. -/
theorem normPoint_leading :
    normPoint H s s.card - (-1 : ℤ)^s.card • H.derivativePoint s ∈ nsmulRange M := by
  let D : R := ∏ i ∈ s, kolyvaginDerivative ℤ (H.σ s i) (H.m i)
  have eq : π₀ ((normProduct H s).coeff s.card) = π₀ ((-1 : ℤ)^s.card • D) := by
    rw [normProduct_coeff,(product_first s (reducedNorm H s)
      (fun _ hi => reducedNorm_zero H s hi)).2,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    simp only [reducedNorm_one,map_mul,map_pow,map_neg,map_one,D,map_prod]
    exact Finset.prod_neg (s := s) fun i => π₀ (kolyvaginDerivative ℤ (H.σ s i) (H.m i))
  have h := readOperator_congr H s eq
  rw [map_zsmul] at h
  exact h

end TauTrack.Corners.InertTwists
