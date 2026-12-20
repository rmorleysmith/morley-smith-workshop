/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.InertTwists.DerivedTrace
import TauTrack.Corners.InertTwists.NormPolynomial
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Separate variables for the cyclic derivatives

Compare the augmentation-ideal viewpoint of Mazur–Tate and Darmon.
The coefficient of each multi-index is a product of binomial
operators, so no factorial needs to be inverted. On the definite
side the generators label conductor walks. The simultaneous
specialization at the negative of a single variable recovers the
shift convention used in NormPolynomial.
-/

open Finset MvPolynomial
noncomputable section
namespace TauTrack.Corners.InertTwists.Derived.Jet

variable {ι R Y : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [Fintype ι] [DecidableEq ι] in
theorem unit_axis (i : ι) (j : ℕ) :
    (1 + X i : MvPolynomial ι R)^j =
      ∑ k ∈ range (j+1), C ((j.choose k : ℕ) : R) * X i ^ k := by
  rw [add_comm,add_pow]
  exact sum_congr rfl fun k _ => by rw [one_pow,mul_one,C_eq_natCast,mul_comm]

theorem coeff_axes (a : ι → ℕ) (d : ι →₀ ℕ) :
    (∏ i, (1 + X i : MvPolynomial ι R)^(a i)).coeff d =
      ∏ i, ((a i).choose (d i) : R) := by
  simp_rw [unit_axis]
  rw [prod_univ_sum (fun i => range (a i+1)) (fun i k =>
    C (((a i).choose k : ℕ) : R) * X i ^ k)]
  simp only [prod_mul_distrib, ← map_prod, coeff_sum, coeff_C_mul, coeff_prod_X_pow]
  rw [sum_eq_single (d : ι → ℕ)]
  · have h : d = Finsupp.indicator univ (fun i _ => d i) := by
      ext i
      rw [Finsupp.indicator_of_mem (mem_univ i)]
    rw [ite_eq_left h,mul_one]
  · intro k _ hk
    rw [ite_eq_right,mul_zero]
    intro h
    apply hk
    funext i
    exact ((congrArg (fun u : ι →₀ ℕ => u i) h).trans
      (Finsupp.indicator_of_mem (mem_univ i) _)).symm
  · intro hd
    simp only [Fintype.mem_piFinset, mem_range,not_forall,not_lt] at hd
    obtain ⟨i,hi⟩ := hd
    apply mul_eq_zero_of_left
    apply prod_eq_zero (mem_univ i)
    rw [Nat.choose_eq_zero_of_lt hi,Nat.cast_zero]

/-- A generating polynomial for a weighted finite table. -/
def series [Fintype Y] (a : Y → ι → ℕ) (f : Y → R) :=
  ∑ y, C (f y) * ∏ i, (1 + X i : MvPolynomial ι R)^(a y i)

theorem coeff_series [Fintype Y] (a : Y → ι → ℕ) (f : Y → R) (d : ι →₀ ℕ) :
    (series a f).coeff d = ∑ y, f y * ∏ i, ((a y i).choose (d i) : R) := by
  simp only [series,coeff_sum,coeff_C_mul,coeff_axes]

/-- Distinct variables on all cyclic norms. -/
def norms (m : ι → ℕ) (z : ι → R) : MvPolynomial ι R :=
  ∏ i, ∑ j ∈ range (m i), C (z i ^ j) * (1 + X i)^j

theorem coeff_norms (m : ι → ℕ) (z : ι → R) (d : ι →₀ ℕ) :
    (norms m z).coeff d = ∏ i, ∑ j ∈ range (m i), (j.choose (d i)) • z i ^ j := by
  unfold norms
  rw [prod_univ_sum (fun i => range (m i)) (fun i j =>
      C (z i ^ j) * (1 + X i)^j),
    prod_univ_sum (fun i => range (m i)) (fun i (j : ℕ) =>
      j.choose (d i) • z i ^ j)]
  simp only [coeff_sum,prod_mul_distrib,← map_prod,coeff_C_mul,coeff_axes,nsmul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq ι] in
theorem diagonal (m : ι → ℕ) (z : ι → R) :
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => -Polynomial.X) (norms m z) =
      ∏ i, shiftedNorm (z i) (m i) := by
  simp only [norms,map_prod,map_sum,map_mul,map_pow,eval₂Hom_C,map_one,map_add,
    eval₂Hom_X',shiftedNorm,sub_eq_add_neg]

/-- One derivative in each direction. -/
def ones (ι : Type*) [Fintype ι] : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

theorem mixed [Fintype Y] (a : Y → ι → ℕ) (f : Y → R) :
    (series a f).coeff (ones ι) = ∑ y, f y * ∏ i, (a y i : R) := by
  rw [coeff_series]
  simp [ones]

/-- The norm product is the same series on the complete exponent table.
No relation among the powers is needed here. -/
theorem norms_eq_series (m : ι → ℕ) (z : ι → R) :
    norms m z = series (fun u : (∀ i, Fin (m i)) => fun i => (u i).val)
      (fun u => ∏ i, z i ^ (u i).val) := by
  have h (i : ι) :
      (∑ j ∈ range (m i), C (z i ^ j) * (1 + X i : MvPolynomial ι R)^j) =
      ∑ j : Fin (m i), C (z i ^ j.val) * (1 + X i)^j.val := by
    exact (Fin.sum_univ_eq_sum_range (fun j => C (z i ^ j) * (1 + X i)^j) (m i)).symm
  unfold norms series
  simp_rw [h]
  rw [Fintype.prod_sum (fun i (j : Fin (m i)) =>
      C (z i ^ j.val) * (1 + X i)^j.val)]
  simp only [prod_mul_distrib,map_prod]

/-- For the group-ring action, the mixed coefficient is exactly the
product used on the Heegner side. -/
theorem coeff_generators {Γ : Type*} [CommGroup Γ] (m : ι → ℕ) (σ : ι → Γ) :
    (norms m (fun i => MonoidAlgebra.of ℤ Γ (σ i))).coeff (ones ι) =
      ∏ i, TauCeti.kolyvaginDerivative ℤ (σ i) (m i) := by
  rw [coeff_norms]
  refine prod_congr rfl fun i _ => ?_
  rw [← normMoment_generator, normMoment_sum]
  simp [ones]

variable {m n d : ℕ} [NeZero m] [NeZero n]

/-- The two-variable polynomial uses the standard representatives,
so it is defined even before the relations needed for descent. -/
def pair (f : ZMod m → ZMod n → ZMod d) :=
  series (fun u : ZMod m × ZMod n => fun b : Bool => if b then u.1.val else u.2.val)
    (fun u => f u.1 u.2)

theorem coeff_pair (a : d ∣ m) (b : d ∣ n) (f : ZMod m → ZMod n → ZMod d) :
    (pair f).coeff (ones Bool) = moment a b f := by
  have cast {r : ℕ} [NeZero r] (h : d ∣ r) (i : ZMod r) :
      ZMod.castHom h (ZMod d) i = i.val := by
    exact (congrArg (ZMod.castHom h (ZMod d)) (ZMod.natCast_zmod_val i)).symm.trans (map_natCast _ _)
  rw [pair,mixed,Fintype.sum_prod_type]
  simp only [Fintype.prod_bool,ite_true, Bool.false_eq_true, ite_false,moment,cast]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

end TauTrack.Corners.InertTwists.Derived.Jet

open Quaternion NumberField WeierstrassCurve TauCeti
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.ThetaBrandt TauTrack.Corners.Embeddings
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory

noncomputable section
namespace TauTrack.Corners.InertTwists.Derived

open TauTrack.TernarySplit.General
variable {N h : ℕ} [NeZero h] {a b : ℚ} {C : ClassList N a b h}
    {D : ℤ} {hd : D % 4 = 0 ∨ D % 4 = 1} {l r : ℕ} {i : Fin h}

local notation "H" => ℍ[ℚ,a,0,b]

open GrossIntegral TauTrack.S75.TwistFricke TauTrack.GrossPrime
variable [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1)

local notation "Cl" => ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))

namespace Pair

variable {hn hf hi} (P : Pair hn hf hi C l r) {E : WeierstrassCurve ℚ}
    {ψ : Fin h → ℤ} {d : ℕ}

/-- The generating polynomial summed over the positive CM classes.
Its mixed coefficient descends under shifts independently of choices
once the Hecke margins vanish. -/
def polynomial (ψ : Fin h → ℤ) (d : ℕ) : MvPolynomial Bool (ZMod d) :=
  ∑ A : Cl, Jet.pair (fun i j => P.theta ψ A i j)

theorem coeff_polynomial (hl : PrimeAt E N D d l) (hr : PrimeAt E N D d r) :
    (P.polynomial ψ d).coeff (Jet.ones Bool) = P.derived ψ hl hr := by
  rw [polynomial,coeff_sum]
  exact sum_congr rfl fun _ _ => Jet.coeff_pair hl.order hr.order _

end Pair
end TauTrack.Corners.InertTwists.Derived
