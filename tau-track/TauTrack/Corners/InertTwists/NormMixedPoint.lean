/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.NormMixed

/-!
# Recovering the derivative from every squarefree mixed difference

Finite differences act on the point group after the transversal sum.
The extra window j < p−2 applies to the higher coefficients too.
-/

noncomputable section
namespace TauTrack.Corners.InertTwists
open Polynomial Finset TauCeti TauTrack.Kolyvagin WeierstrassCurve

variable {F : Type*} [Field F] {E : WeierstrassCurve F}
    {ι : Type*} [DecidableEq ι] {Γ : Finset ι → Type*} [∀ s, CommGroup (Γ s)]
    {A : Finset ι → Type*} [∀ s, AddCommGroup (A s)] [∀ s, DistribMulAction (Γ s) (A s)]
    {p N d : ℕ}

variable (H : HeegnerSystem E (p^N) ι Γ A) (s : Finset ι)
local notation "R" => MonoidAlgebra ℤ (Γ s)
local notation "π₀" => pointReduction H s
local notation "z" => MonoidAlgebra.of ℤ (Γ s)

open TauTrack.KolyvaginDeep

def mixedPoint (I : Finset ι) (k : ℕ) : A s :=
  readOperator H s ((∏ i ∈ I, inverseStep H s i) * (normProduct H s).coeff k)

theorem mixedPoint_empty (k : ℕ) : mixedPoint H s ∅ k = normPoint H s k := by
  rw [mixedPoint,prod_empty,one_mul,normPoint]

theorem mixedPoint_insert {I : Finset ι} {i : ι} (hi : i ∉ I) (k : ℕ) :
    mixedPoint H s (insert i I) k =
      mixedPoint H s I k - (H.σ s i)⁻¹ • mixedPoint H s I k := by
  unfold mixedPoint
  rw [prod_insert hi,mul_assoc,inverseStep,sub_mul,one_mul,map_sub,readOperator_translate]

theorem mixedPoint_step (hp : p.Prime) (odd : 2 < p) (I : Finset ι) (hI : I ⊆ s)
    {j : ℕ} (hj : j < p-2) :
    mixedPoint H s I (s.card+j+I.card) - normPoint H s (s.card+j) ∈ nsmulRange (p^N) :=
  readOperator_congr H s (mixed_norm H s hp odd I hI hj)

theorem mixedPoint_leading (hp : p.Prime) (odd : 2 < p) (I : Finset ι) (hI : I ⊆ s) :
    mixedPoint H s I (s.card+I.card) - (-1 : ℤ)^s.card • H.derivativePoint s ∈
      nsmulRange (p^N) := by
  simpa only [Nat.add_zero,sub_add_sub_cancel] using add_mem
    (mixedPoint_step H s hp odd I hI (j := 0) (by omega)) (normPoint_leading H s)

theorem mixedPoint_mem (I : Finset ι) (k M : ℕ) (h : normPoint H s k ∈ nsmulRange M) :
    mixedPoint H s I k ∈ nsmulRange M := by
  induction I using Finset.induction_on with
  | empty => rwa [mixedPoint_empty]
  | insert i I hi ih =>
    rw [mixedPoint_insert H s hi]
    exact sub_mem ih (smul_mem_nsmulRange _ ih)

theorem normPoint_lower (hp : p.Prime) (odd : 2 < p) (I : Finset ι) (hI : I ⊆ s)
    (hd : d ≤ N) {j : ℕ} (hj : j < p-2)
    (h : normPoint H s (s.card+j+I.card) ∈ nsmulRange (p^d)) :
    normPoint H s (s.card+j) ∈ nsmulRange (p^d) :=
  (range_lower hd (mixedPoint_step H s hp odd I hI hj)).mp (mixedPoint_mem H s I _ _ h)

theorem mixedPoint_order [E.IsElliptic] [DecidableEq F] [hp : Fact p.Prime]
    (odd : 2 < p) (I : Finset ι) (hI : I ⊆ s)
    (hA : ∀ t, ∀ a : A t, p^N • a = 0 → a = 0)
    (hu : IsUnit ((p^N : ℕ) : F)) (hp' : IsUnit (p : F))
    (ht : ∀ P : E.toAffine.Point, p • P = 0 → P = 0) (hd : d ≤ N) :
    mixedPoint H s I (s.card+I.card) ∈ nsmulRange (p^d) ↔
      ordExp p (H.kappa hA hu s) ≤ N-d := by
  rw [← normPoint_order_iff H hA hu hp' ht s hd,range_lower hd (normPoint_leading H s),
    range_lower hd (mixedPoint_leading H s hp.out odd I hI)]

/-- A sharp obstruction at the level of cyclic norm algebra alone.
The trivial action of C₃ is enough. This is not an elliptic curve example. -/
theorem mixed_converse_obstruction :
    let f := shiftedNorm (1 : ZMod 3) 3
    f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ f.coeff 2 = 1 ∧
    (f*f).coeff 2 = 0 ∧ (f*f).coeff 4 ≠ 0 := by
  let f := shiftedNorm (1 : ZMod 3) 3
  have eq : f = X^2 := by
    have h : (3 : ZMod 3) = 0 := by decide
    have z3 : (3 : (ZMod 3)[X]) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 3 →+* (ZMod 3)[X]) h
    simp only [f,shiftedNorm,sum_range_succ,sum_range_zero,one_pow,map_one,one_mul]
    linear_combination (1-X) * z3
  change f.coeff 0 = 0 ∧ f.coeff 1 = 0 ∧ f.coeff 2 = 1 ∧
    (f*f).coeff 2 = 0 ∧ (f*f).coeff 4 ≠ 0
  simp [eq,← pow_add,coeff_X_pow]

end TauTrack.Corners.InertTwists
