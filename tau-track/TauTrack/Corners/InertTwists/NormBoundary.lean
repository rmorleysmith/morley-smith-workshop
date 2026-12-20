/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.NormLeading
public import TauTrack.Corners.InertTwists.NormRecurrence
public import TauTrack.Kolyvagin.HeegnerSingular

/-!
# The first boundary term is the existing partial derivative point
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


/-- The difference before applying the transversal sum. -/
def normDifference (i : ι) (k : ℕ) : R :=
  z i * ((normProduct H s).coeff (k+1) - (normProduct H s).coeff k) -
    (normProduct H s).coeff (k+1)

theorem normDifference_read (i : ι) (k : ℕ) :
    readOperator H s (normDifference H s i k) =
      H.σ s i • (normPoint H s (k+1) - normPoint H s k) - normPoint H s (k+1) := by
  rw [normDifference,map_sub,readOperator_translate,map_sub]
  rfl

theorem normDifference_boundary (hp : p.Prime) {i : ι} (hi : i ∈ s) :
    (∀ k, k+1 < (s.erase i).card+p → π₀ (normDifference H s i k) = 0) ∧
    ∀ k, k+1 = (s.erase i).card+p →
      π₀ (normDifference H s i k) =
      (-1 : R ⧸ pointIdeal H s)^p * ((H.m i).choose p) *
        ∏ j ∈ s.erase i, (reducedNorm H s j).coeff 1 := by
  have hz : π₀ (z i) ^ H.m i = 1 := by
    rw [← map_pow,← map_pow,H.pow_m s i hi,map_one,map_one]
  have e : reducedNorm H s i = shiftedNorm (π₀ (z i)) (H.m i) := by
    unfold reducedNorm shiftedNorm
    rw [Polynomial.map_sum]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_one,Polynomial.map_X,map_pow]
  obtain ⟨lo,hi'⟩ := product_boundary s hi (reducedNorm H s) (fun _ hj => reducedNorm_zero H s hj)
    _ hz e hp (H.p_dvd_m i) (pointReduction_char H s)
  have E' (k : ℕ) : π₀ (normDifference H s i k) =
      ((C (π₀ (z i)) * (1-X) - 1) * ∏ j ∈ s, reducedNorm H s j).coeff (k+1) := by
    rw [normDifference,map_sub,map_mul,map_sub,normProduct_coeff,normProduct_coeff,boundary_step]
  exact ⟨fun k h => (E' k).trans (lo _ h),fun k h => by rw [E',h,hi']⟩

/-- The regular steps involve no division, even when the support
size itself is divisible by p. -/
theorem normPoint_step (hp : p.Prime) {i : ι} (hi : i ∈ s) {k : ℕ}
    (hk : k+1 < (s.erase i).card+p) :
    normPoint H s (k+1) - (H.σ s i)⁻¹ • normPoint H s (k+1) - normPoint H s k ∈
      nsmulRange (p^N) := by
  have e := (normDifference_boundary H s hp hi).1 k hk
  rw [← map_zero π₀] at e
  have h := readOperator_congr H s e
  rw [map_zero,sub_zero,normDifference_read] at h
  have v := smul_mem_nsmulRange (H.σ s i)⁻¹ h
  rw [smul_sub,inv_smul_smul,sub_right_comm] at v
  exact v

end TauTrack.Corners.InertTwists
