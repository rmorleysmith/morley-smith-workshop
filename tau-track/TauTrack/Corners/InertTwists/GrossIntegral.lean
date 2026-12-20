/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Corners.InertTwists.HalfAmplitude

/-!
# The integral Gross period of the positive embedding orbit

Project the actual class group orbit to a weighted Brandt eigenfunction.
Orbit–stabilizer gives an integer identity before reduction. The quaternion
weights occur multiplicatively and cause no division at 3. The quadratic
units contribute a separate factor of 3 at discriminant −3.

Compare Gross (1987), *Heights and the special values of L-series*,
and the fibre count in `GrossProp64Trace.heightCoeff_eq_sum_clK`.
-/

@[expose] public section

open NumberField TauCeti TauCeti.Multiquadratic
open scoped NumberField Classical
open TauTrack.MassFormula TauTrack.Corners.Embeddings TauTrack.Corners.ShaAmplitude
open TauTrack.GrossZagier.QuadFieldConj TauTrack.GrossZagier.GrossGenusTheory
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel.LatticeCholesky TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossPrime

noncomputable section
namespace TauTrack.Corners.InertTwists.GrossIntegral

variable {N h : ℕ} [NeZero h] {a b : ℚ} (C : ClassList N a b h)
    {D : ℤ} [NeZero D.natAbs] (hn : D < 0) (hf : Int.IsFundamentalDiscr D)
    (hi : chiD hf (N : ZMod D.natAbs) = -1) (ψ : Fin h → ℤ)

/-- Weighted eigenfunction on the quaternionic ideal classes. -/
def weighted (i : Fin h) : ℤ := (C.w i : ℤ) * ψ i

/-- Raw ternary amplitude of the given Brandt vector. -/
def amplitude (D : ℤ) : ℤ :=
  ∑ i, ψ i * ((ternSet (C.glue i i).S₁ (-D)).ncard : ℤ)

variable [Fact (¬ IsSquare (D : ℚ))]

/-- The sum over one actual class group orbit. -/
def orbitSum : ℤ :=
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let eX := clK_equiv_EmbClassPos C hn hf (jacobiSym_eq_neg_one_of_chiD C hf hi)
  ∑ A : ClassGroup (𝓞 K), weighted C ψ (eX A).1.1

theorem orbitSum_units :
    4 * orbitSum C hn hf hi ψ =
      (Nat.card (QuadraticOrder.toSubalgebra D hf.emod_four_eq_zero_or_one)ˣ : ℤ) *
      amplitude C ψ D := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let hd := hf.emod_four_eq_zero_or_one
  let hj := jacobiSym_eq_neg_one_of_chiD C hf hi
  let eX := clK_equiv_EmbClassPos C hn hf hj
  have fib (i : Fin h) :
      {e : EmbClass C hd | e ∈ EmbClassPos C hn hf hj ∧ e.1 = i}.ncard =
        (Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i)).card := by
    rw [← Nat.card_coe_set_eq, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨eX.symm ⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have ha : (eX (eX.symm ⟨e, he.1⟩)).1 = e := congrArg Subtype.val (eX.apply_symm_apply ⟨e, he.1⟩)
          rw [ha, he.2]⟩⟩
        invFun := fun ⟨A, hA⟩ ↦ ⟨(eX A).1, (eX A).2, (Finset.mem_filter.mp hA).2⟩
        left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
          dsimp only; exact congrArg Subtype.val (eX.apply_symm_apply ⟨e, he.1⟩))
        right_inv := fun ⟨A, _⟩ ↦ Subtype.ext (by dsimp only; exact eX.symm_apply_apply A) }
  change 4 * (∑ A : ClassGroup (𝓞 K), weighted C ψ (eX A).1.1) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), amplitude, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := natCard_optEmb_mul_units_eq C hd i hn
  rw [classList_natCard_optEmb_eq_ncard_ternSet C i hn hf,
    ← two_mul_card_EmbClassPos_ord C hn hf hj i,fib] at he
  have hc := congrArg (Nat.cast : ℕ → ℤ) he
  push_cast at hc
  rw [Finset.sum_congr rfl (g := fun _ => weighted C ψ i)
    (fun A ha => congrArg (weighted C ψ) (Finset.mem_filter.mp ha).2),
    Finset.sum_const,nsmul_eq_mul,weighted]
  linear_combination -ψ i * hc

section Prime

variable {q : ℕ} [hq : Fact q.Prime] (h4 : q % 4 = 3) (hin : ¬ IsSquare (N : ZMod q))

/-- The class number one exception at −3 is independent of the quaternion weights. -/
def unitIndex (q : ℕ) : ℤ := if q = 3 then 3 else 1

/-- Evaluate any integral function on the positive CM orbit, in the integers. -/
def classSum (f : Fin h → ℤ) : ℤ :=
  let hn : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  letI : Fact (¬ IsSquare ((-(q : ℤ)) : ℚ)) := ⟨not_isSquare_rat_of_neg hn⟩
  let hf := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  let eX := clK_equiv_EmbClassPos C hn hf
    (jacobiSym_eq_neg_one_of_chiD C hf (chi_inert h4 hin hf))
  ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-(q : ℤ)) : ℚ) 0)), f (eX A).1.1

def period := classSum C h4 hin (weighted C ψ)

theorem period_eq :
    period C ψ h4 hin = unitIndex q * (amplitude C ψ (-(q : ℤ)) / 2) := by
  have hn' : -(q : ℤ) < 0 := neg_neg_of_pos (by exact_mod_cast hq.out.pos)
  let : Fact (¬ IsSquare ((-(q : ℤ)) : ℚ)) := ⟨not_isSquare_rat_of_neg hn'⟩
  have hf' := (isPrimeDiscriminant_neg_prime hq.out h4 rfl).isFundamentalDiscr
  have he := orbitSum_units C hn' hf' (chi_inert h4 hin hf') ψ
  rw [QuadraticOrder.card_units_of_neg _ _ hn'] at he
  change orbitSum C hn' hf' (chi_inert h4 hin hf') ψ = _
  unfold unitIndex
  split_ifs at he ⊢ <;> norm_num at he <;> omega

theorem classSum_mul (z : ℤ) :
    classSum C h4 hin (fun i => z * weighted C ψ i) = z * period C ψ h4 hin := by
  unfold period classSum
  dsimp only
  rw [Finset.mul_sum]

/-- Exact division is performed in ℤ, before any reduction. -/
def normalized := period C ψ h4 hin / unitIndex q

theorem normalized_eq : normalized C ψ h4 hin = amplitude C ψ (-(q : ℤ)) / 2 := by
  rw [normalized,period_eq, Int.mul_ediv_cancel_left _ (by unfold unitIndex; split <;> decide)]

open Matrix

omit [NeZero h] in
/-- A rational eigenline with one coordinate ±1 is saturated over ℤ. -/
theorem saturated {f F : Fin h → ℤ}
    (hp : ∃ i, F i = 1 ∨ F i = -1)
    (he : ∃ z : ℚ, (fun i => (f i : ℚ)) = z • (fun i => (F i : ℚ))) :
    ∃ a : ℤ, f = fun i => a * F i := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨z,hz⟩ := he
  have heq (j) : (f j : ℚ) = z * (F j : ℚ) := congrFun hz j
  have hz' : z = ((f i * F i : ℤ) : ℚ) := by
    have hh := heq i
    rcases hi with hi|hi <;> rw [hi] at hh ⊢ <;> push_cast <;> push_cast at hh <;>
      rw [hh] <;> ring
  refine ⟨f i * F i,funext fun j => ?_⟩
  have he' := heq j
  rw [hz'] at he'
  exact_mod_cast he'

/-- A p-primitive integral eigenfunction on this rational line gives the
required unit ambiguity at the root. This also proves that the stabilizer
division is exact for that eigenfunction. -/
theorem root_of_line {f : Fin h → ℤ} {p k : ℕ} [hp : Fact p.Prime]
    (hc : ∃ i, weighted C ψ i = 1 ∨ weighted C ψ i = -1)
    (he : ∃ z : ℚ, (fun i => (f i : ℚ)) = z • (fun i => (weighted C ψ i : ℚ)))
    (hv : ∃ i, ¬ (p : ℤ) ∣ f i) :
    unitIndex q ∣ classSum C h4 hin f ∧
    ∃ u : ZMod (p^k), IsUnit u ∧
      ((classSum C h4 hin f / unitIndex q : ℤ) : ZMod (p^k)) =
        u • ((amplitude C ψ (-(q : ℤ)) / 2 : ℤ) : ZMod (p^k)) := by
  obtain ⟨z,rfl⟩ := saturated hc he
  obtain ⟨i,hi'⟩ := hv
  have hz : ¬ (p : ℤ) ∣ z := fun hd => hi' (dvd_mul_of_dvd_left hd _)
  have hc' : IsCoprime z ((p^k : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (hp.out.coprime_iff_not_dvd.mpr (by rwa [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hz)).symm.pow_right k
  have hu : IsUnit (z : ZMod (p^k)) := by
    obtain ⟨a,b,hab⟩ := hc'
    have e := congrArg (Int.cast : ℤ → ZMod (p^k)) hab
    push_cast at e
    rw [← Nat.cast_pow,ZMod.natCast_self,mul_zero,add_zero] at e
    exact ⟨⟨z,a,by rw [mul_comm]; exact e,e⟩,rfl⟩
  rw [classSum_mul,period_eq,← mul_assoc,mul_comm z,mul_assoc]
  refine ⟨dvd_mul_right _ _,z,hu,?_⟩
  rw [Int.mul_ediv_cancel_left _ (by unfold unitIndex; split <;> decide),Int.cast_mul]
  rfl

end Prime

end TauTrack.Corners.InertTwists.GrossIntegral
