module

public import TauTrack.Corners.Embeddings.PicAction
public import TauTrack.Corners.Embeddings.HasseMinkowski
public import Mathlib.RingTheory.PrincipalIdealDomain
import all Mathlib.Algebra.Algebra.Subalgebra.Basic
import all Mathlib.Algebra.Group.Even
import all Mathlib.Algebra.Group.Subgroup.Defs
import all Mathlib.Algebra.QuadraticAlgebra.Defs
import all Mathlib.Algebra.Star.Subalgebra
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Data.ZMod.Defs
import all Mathlib.FieldTheory.IntermediateField.Basic
import all Mathlib.LinearAlgebra.Matrix.Defs
import all Mathlib.RingTheory.Ideal.Defs
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Field
import all TauTrack.Corners.Embeddings.Saturation
import all TauTrack.MassFormula.ClassList
import all TauTrack.MassFormula.Completeness
import all TauTrack.MassFormula.IdealClass
import all TauTrack.MassFormula.ResidueAlgebra
import TauCeti.Data.Matrix.ZMod
import TauCeti.Data.ZMod.MulCastHom.Sum
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Split
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Localization.AsSubring
import TauCeti.RingTheory.Localization.Ideal
import TauCeti.RingTheory.QuotSMulTop

/-!
# Existence and transitivity up to Atkin–Lehner for optimal embeddings

Let `C : MassFormula.ClassList p c₁ c₃ h` be a class list of `B_{p,∞} = ℍ[ℚ, c₁, 0, c₃]` (`p` an
odd prime), and let `d < 0` be a negative discriminant (`d % 4 = 0 ∨ d % 4 = 1`) with `¬ p² ∣ d` and
`jacobiSym d p ≠ 1`.

This module proves the two structural ingredients of Eichler's optimal-embedding theorem:

1. **Morita correspondence (`one_mem_mul_star`)**: `1 ∈ closure {s_i • (y * star y') | y, y' ∈ I_i}`,
   yielding a right-order-preserving bijection between left `C.O 0`-lattices `L ≤ C.I i` and
   left `C.O i`-ideals `M ≤ C.O i`.
2. **Existence (`nonempty_embClass`)**: starting from an algebra embedding
   `φ : ℚ(√d) →ₐ[ℚ] B` (`HasseMinkowski.exists_algHom_of_classList`), a conductor-lowering step
   modulo each prime `ℓ ∣ f` (`ℓ ≠ p`) via `MatrixLift.matRepOfMatrixUnits` reaches an optimal
   embedding of `O_d` into some `C.O i`.
3. **Transitivity up to Atkin–Lehner (`exists_picAct_eq_or_alAct`)**: any two optimal embeddings
   of `O_d` are conjugated by some `g ∈ Bˣ`; stripping the `p`-part (`RamifiedPrime.exists_factor_p_part`)
   reduces to the prime-to-`p` case (`exists_embIdealMul_eq_of_coprime_p`), proved uniformly for
   arbitrary conductors via row-space Hermite normal form in `M₂(ZMod (ℓ^(v+1)))`.

Classical (recalled): M. Eichler (1955); J. Voight, *Quaternion Algebras*, §30.4. No novelty is
claimed.
-/

@[expose] public section

open Quaternion Matrix
open scoped nonZeroDivisors

namespace TauTrack.Corners.Embeddings

open TauTrack.GrossZagier TauTrack.GrossZagier.QuadFieldConj
open TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.MassFormula
open TauTrack.MassFormula.Residue (IntOrder nrdZ trdZ)
open TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields

variable {c₁ c₃ : ℚ}

private theorem matRep_eq_zero_iff_nsmul {O : Subring ℍ[ℚ, c₁, 0, c₃]} (hO : IntOrder O)
    {N : ℕ} (hN : 0 < N) (M : MassFormula.Residue.MatrixUnits O N) (x : O) :
    matRepOfMatrixUnits hO hN M x = 0 ↔ ∃ y : O, x = N • y := by
  rw [matRepOfMatrixUnits_eq_zero_iff hO hN M, MassFormula.Residue.toRes_eq_zero_iff]
  exact exists_congr fun y ↦ by rw [nsmul_eq_mul]

private lemma intCast_matrix_eq_smul_one {R : Type*} [Ring R] (b : ℤ) :
    (b : Matrix (Fin 2) (Fin 2) R) = (b : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [Int.cast_smul_eq_zsmul, zsmul_one]

private theorem trdZ_nrdZ_apply_generator {O : Subring ℍ[ℚ, c₁, 0, c₃]} (hO : IntOrder O)
    {d : ℤ} (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    (hgen : φ (generator d) ∈ O) :
    trdZ (⟨φ (generator d), hgen⟩ : O) = d ∧
      nrdZ (⟨φ (generator d), hgen⟩ : O) = (d ^ 2 - d) / 4 := by
  have h := trd_nrd_apply_generator hd_neg φ
  have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
    rcases hq with rfl | rfl
    · exact ⟨4 * q ^ 2 - q, by ring⟩
    · exact ⟨4 * q ^ 2 + q, by ring⟩
  refine ⟨?_, ?_⟩
  · have htr : ((trdZ (⟨φ (generator d), hgen⟩ : O) : ℤ) : ℚ) = (d : ℚ) := by
      rw [hO.trdZ_cast]; exact h.1
    exact_mod_cast htr
  · have hnr : ((nrdZ (⟨φ (generator d), hgen⟩ : O) : ℤ) : ℚ) = ((d : ℚ) ^ 2 - (d : ℚ)) / 4 := by
      rw [hO.nrdZ_cast]; exact h.2
    have h4 : (4 : ℚ) * ((nrdZ (⟨φ (generator d), hgen⟩ : O) : ℤ) : ℚ) = (d : ℚ) ^ 2 - (d : ℚ) := by
      linarith
    have h4z : 4 * nrdZ (⟨φ (generator d), hgen⟩ : O) = d ^ 2 - d := by exact_mod_cast h4
    omega

/-! ## Morita correspondence between `L ≤ C.I i` and left `C.O i`-ideals `M ≤ C.O i` -/

section MoritaCorrespondence

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- The two-sided ideal `I_i · Ī_i / nrd(I_i) ≤ C.O 0`. -/
def mulStarSubgroup (i : Fin h) : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  AddSubgroup.closure {z | ∃ y ∈ C.I i, ∃ y' ∈ C.I i, C.s i • (y * star y') = z}

theorem mulStarSubgroup_le_O0 (i : Fin h) :
    mulStarSubgroup C i ≤ (C.O 0).toAddSubgroup := by
  refine (AddSubgroup.closure_le _).mpr ?_
  rintro _ ⟨y, hy, y', hy', rfl⟩
  exact C.mul_star i y hy y' hy'

theorem mulStarSubgroup_mul_left (i : Fin h) :
    ∀ o ∈ C.O 0, ∀ z ∈ mulStarSubgroup C i, o * z ∈ mulStarSubgroup C i := by
  intro o ho z hz
  refine AddSubgroup.closure_induction
    (p := fun z _ ↦ o * z ∈ mulStarSubgroup C i) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨y, hy, y', hy', rfl⟩
    rw [mul_smul_comm, ← mul_assoc]
    exact AddSubgroup.subset_closure ⟨o * y, C.left_mul i o ho y hy, y', hy', rfl⟩
  · rw [mul_zero]; exact (mulStarSubgroup C i).zero_mem
  · intro a b _ _ ha hb; rw [mul_add]; exact (mulStarSubgroup C i).add_mem ha hb
  · intro a _ ha; rw [mul_neg]; exact (mulStarSubgroup C i).neg_mem ha

theorem mulStarSubgroup_mul_right (i : Fin h) :
    ∀ z ∈ mulStarSubgroup C i, ∀ o ∈ C.O 0, z * o ∈ mulStarSubgroup C i := by
  intro z hz o ho
  refine AddSubgroup.closure_induction
    (p := fun z _ ↦ z * o ∈ mulStarSubgroup C i) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨y, hy, y', hy', rfl⟩
    have hstar : star (star o * y') = star y' * o := by rw [star_mul, star_star]
    rw [smul_mul_assoc, mul_assoc, ← hstar]
    exact AddSubgroup.subset_closure
      ⟨y, hy, star o * y', C.left_mul i (star o) (C.star_mem 0 o ho) y' hy', rfl⟩
  · rw [zero_mul]; exact (mulStarSubgroup C i).zero_mem
  · intro a b _ _ ha hb; rw [add_mul]; exact (mulStarSubgroup C i).add_mem ha hb
  · intro a _ ha; rw [neg_mul]; exact (mulStarSubgroup C i).neg_mem ha

theorem mulSubgroup_mulStar_I (i : Fin h) :
    mulSubgroup (mulStarSubgroup C i) (C.I i) = C.I i := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨a, ha, y, hy, rfl⟩
    exact C.left_mul i a (mulStarSubgroup_le_O0 C i ha) y hy
  · intro y hy
    have h1 : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ prodLatt (C.s i) (C.I i) (C.I i) := C.one_mem i
    have hstep : ∀ w ∈ prodLatt (C.s i) (C.I i) (C.I i),
        y * w ∈ mulSubgroup (mulStarSubgroup C i) (C.I i) := by
      intro w hw
      refine AddSubgroup.closure_induction
        (p := fun w _ ↦ y * w ∈ mulSubgroup (mulStarSubgroup C i) (C.I i)) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, v, hv, rfl⟩
        have heq : y * (C.s i • (star u * v)) = (C.s i • (y * star u)) * v := by
          rw [mul_smul_comm, smul_mul_assoc, mul_assoc]
        rw [heq]
        exact mul_mem_mulSubgroup (AddSubgroup.subset_closure ⟨y, hy, u, hu, rfl⟩) hv
      · rw [mul_zero]; exact (mulSubgroup _ _).zero_mem
      · intro a b _ _ ha hb; rw [mul_add]; exact (mulSubgroup _ _).add_mem ha hb
      · intro a _ ha; rw [mul_neg]; exact (mulSubgroup _ _).neg_mem ha
    simpa only [mul_one] using hstep 1 h1

theorem mulStarSubgroup_isLeftLattice (i : Fin h) :
    IsLeftLattice (C.O 0) (mulStarSubgroup C i) := by
  -- Pick any nonzero `y₀ ∈ C.I i`; then `C.s i • (y₀ * star y₀) = k • 1 ∈ mulStarSubgroup C i`
  obtain ⟨_, d₀, hd₀_pos, hd₀O, _⟩ := C.isLeftLattice i
  set y₀ : ℍ[ℚ, c₁, 0, c₃] := (d₀ : ℚ) • (1 : ℍ[ℚ, c₁, 0, c₃])
  have hy₀_mem : y₀ ∈ C.I i := hd₀O 1 (C.O 0).one_mem
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    have hre := congrArg QuaternionAlgebra.re h0
    simp [y₀, hd₀_pos.ne'] at hre
  have hmem0 : C.s i • (y₀ * star y₀) ∈ mulStarSubgroup C i :=
    AddSubgroup.subset_closure ⟨y₀, hy₀_mem, y₀, hy₀_mem, rfl⟩
  have hval : C.s i • (y₀ * star y₀) = ((C.s i * qnrd y₀ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
    rw [mul_star_eq_qnrd, ← QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.coe_mul]
  have hmemO0 : ((C.s i * qnrd y₀ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ C.O 0 :=
    hval ▸ mulStarSubgroup_le_O0 C i hmem0
  obtain ⟨kZ, hkZ⟩ := (rat_mem_intOrder_iff (classList_intOrder C 0) _).mp hmemO0
  have hk_pos : 0 < kZ := by
    have hpos : 0 < C.s i * qnrd y₀ :=
      mul_pos (by have := C.s_mul i; have := C.nI_pos i; nlinarith)
        (MassFormula.qnrd_pos C.hc₁ C.hc₃ hy₀_ne)
    rw [hkZ] at hpos
    exact_mod_cast hpos
  set k : ℕ := kZ.toNat
  have hk_nat_pos : 0 < k := by omega
  have hk_eq : (k : ℚ) = C.s i * qnrd y₀ := by
    rw [hkZ]; exact_mod_cast Int.toNat_of_nonneg hk_pos.le
  refine ⟨mulStarSubgroup_mul_left C i, k, hk_nat_pos, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h1 : x * ((C.s i * qnrd y₀ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ mulStarSubgroup C i := by
      rw [← hval]
      exact mulStarSubgroup_mul_left C i x hx _ hmem0
    rw [← hk_eq, QuaternionAlgebra.mul_coe_eq_smul] at h1
    exact h1
  · rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem (mulStarSubgroup_le_O0 C i hy) k

/-- **`1 ∈ I_i · Ī_i / nrd(I_i)`** (the left Morita identity for every ideal class `C.I i`). -/
theorem one_mem_mulStarSubgroup (i : Fin h) :
    (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ mulStarSubgroup C i := by
  set S := mulStarSubgroup C i
  have hS_le : S ≤ C.I 0 := by rw [C.I_zero]; exact mulStarSubgroup_le_O0 C i
  have hS_lat : IsLeftLattice (C.O 0) S := mulStarSubgroup_isLeftLattice C i
  suffices hidx : S.relIndex (C.I 0) = 1 by
    have heq : S = C.I 0 := le_antisymm hS_le (AddSubgroup.relIndex_eq_one.mp hidx)
    rw [heq, C.I_zero]
    exact (C.O 0).one_mem
  have hidx_pos : 0 < S.relIndex (C.I 0) := by
    obtain ⟨_, k, hk_pos, hkO, _⟩ := hS_lat
    have hk_le : rmul (C.I 0) (k : ℚ) ≤ S := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
      rw [C.I_zero] at hx
      rw [QuaternionAlgebra.mul_coe_eq_smul]
      exact hkO x hx
    have hmul := AddSubgroup.relIndex_mul_relIndex (rmul (C.I 0) (k : ℚ)) S (C.I 0) hk_le hS_le
    have hk0 : ((k : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
      intro h0; have := congrArg QuaternionAlgebra.re h0; simp [hk_pos.ne'] at this
    have hrm := C.relIndex_rmul 0 hk0 (by
      intro z hz; exact mulStarSubgroup_le_O0 C i (hk_le hz))
    rw [C.nI_zero, Nat.cast_one, mul_one, show qnrd ((k : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (k : ℚ) ^ 2 by
      simp [qnrd]] at hrm
    have hpos_tot : 0 < (rmul (C.I 0) (k : ℚ)).relIndex (C.I 0) := by
      by_contra h0
      have hz : (rmul (C.I 0) (k : ℚ)).relIndex (C.I 0) = 0 := by omega
      have hz' : (rmul (C.I 0) (k : ℚ)).relIndex (C.O 0).toAddSubgroup = 0 := by
        rwa [← C.I_zero]
      rw [hz', Nat.cast_zero] at hrm
      exact pow_ne_zero 2 (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk_pos.ne')) hrm.symm
    by_contra h0
    have hS0 : S.relIndex (C.I 0) = 0 := by omega
    rw [hS0, mul_zero] at hmul
    omega
  by_contra hne1
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
  by_cases hqp : q = p
  · subst hqp
    have hS_dual : S ≤ dualP C 0 := le_dualP_of_p_dvd_relIndex C 0 hS_lat hS_le hq_dvd
    have hdual0 : dualP C 0 = ramIdeal C 0 := by
      ext x
      rw [mem_ramIdeal_iff, mem_dualP_iff]
      simp [C.I_zero, C.nI_zero]
    rw [hdual0] at hS_dual
    have hI_le : C.I i ≤ dualP C i := by
      rw [← mulSubgroup_mulStar_I C i, ← mulSubgroup_ramIdeal_zero_I C i]
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨a, ha, y, hy, rfl⟩
      exact mul_mem_mulSubgroup (hS_dual ha) hy
    have h1 : (dualP C i).relIndex (C.I i) = 1 :=
      AddSubgroup.relIndex_eq_one.mpr hI_le
    rw [relIndex_dualP C i] at h1
    have := (hp_prime C).one_lt
    nlinarith
  · -- For prime `q ≠ p`, `matRep : C.O 0 →+* M₂(ZMod q)` maps the two-sided ideal `S` to a
    -- two-sided ideal of `M₂(ZMod q)`. Since `S ⊈ q • C.O 0`, `matRep '' S = ⊤`, so `1 ∈ S + q O_0`.
    have : Fact q.Prime := ⟨hq_prime⟩
    obtain ⟨M⟩ := exists_matrixUnitsPow_of_glue (C.glue 0 0) (C.n_glue_diag 0)
      (C.latt_glue_diag 0) (C.star_mem 0) hq_prime hqp 1
    let ρ : C.O 0 →+* Matrix (Fin 2) (Fin 2) (ZMod (q ^ 1)) :=
      matRepOfMatrixUnits (classList_intOrder C 0) (pow_pos hq_prime.pos 1) M
    have hρ_surj := matRepOfMatrixUnits_surjective (classList_intOrder C 0) (pow_pos hq_prime.pos 1) M
    have hρ_ker := fun x ↦ matRep_eq_zero_iff_nsmul (classList_intOrder C 0) (pow_pos hq_prime.pos 1) M x
    -- First show `∃ s₀ ∈ S, ρ ⟨s₀, _⟩ ≠ 0`
    have hex_nz : ∃ s₀ : C.O 0, (s₀ : ℍ[ℚ, c₁, 0, c₃]) ∈ S ∧ ρ s₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hS_le_q : S ≤ rmul (C.O 0).toAddSubgroup (q : ℚ) := by
        intro z hz
        have hz0 : z ∈ C.O 0 := mulStarSubgroup_le_O0 C i hz
        have hzero : ρ ⟨z, hz0⟩ = 0 := hall ⟨z, hz0⟩ hz
        obtain ⟨y, hy⟩ := (hρ_ker ⟨z, hz0⟩).mp hzero
        refine mem_rmul.mpr ⟨(y : ℍ[ℚ, c₁, 0, c₃]), y.2, ?_⟩
        have h1 := congrArg Subtype.val hy
        rw [AddSubgroupClass.coe_nsmul, pow_one, ← Nat.cast_smul_eq_nsmul ℚ] at h1
        rw [QuaternionAlgebra.mul_coe_eq_smul, ← h1]
      have hI_le_q : C.I i ≤ rmul (C.I i) (q : ℚ) := by
        intro x hx
        rw [← mulSubgroup_mulStar_I C i] at hx
        refine AddSubgroup.closure_induction (p := fun x _ ↦ x ∈ rmul (C.I i) (q : ℚ)) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨a, ha, y, hy, rfl⟩
          obtain ⟨o, ho, rfl⟩ := mem_rmul.mp (hS_le_q ha)
          refine mem_rmul.mpr ⟨o * y, C.left_mul i o ho y hy, ?_⟩
          rw [QuaternionAlgebra.mul_coe_eq_smul, QuaternionAlgebra.mul_coe_eq_smul, smul_mul_assoc]
        · exact (rmul _ _).zero_mem
        · intro u v _ _ hu hv; exact (rmul _ _).add_mem hu hv
        · intro u _ hu; exact (rmul _ _).neg_mem hu
      have hq0 : ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
        intro h0; have := congrArg QuaternionAlgebra.re h0; simp [hq_prime.ne_zero] at this
      have hrel := C.relIndex_rmul i hq0 (by
        intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
        rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
        exact nsmul_mem (C.integral i hy) q)
      have hmul := AddSubgroup.relIndex_mul_relIndex (rmul (C.I i) (q : ℚ)) (C.I i)
        (C.O 0).toAddSubgroup (by
          intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
          rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
          exact nsmul_mem hy q) (C.integral i)
      have h1 : (rmul (C.I i) (q : ℚ)).relIndex (C.I i) = 1 :=
        AddSubgroup.relIndex_eq_one.mpr hI_le_q
      rw [h1, one_mul, relIndex_I_O0 C i] at hmul
      rw [← hmul, show qnrd ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (q : ℚ) ^ 2 by simp [qnrd]] at hrel
      have hq4 : ((q : ℚ) ^ 2 * C.nI i) ^ 2 = (C.nI i : ℚ) ^ 2 := by
        push_cast at hrel; linarith
      have hnI_ne : (C.nI i : ℚ) ≠ 0 := C.nI_ne i
      have hq4' : (q : ℚ) ^ 4 = 1 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hnI_ne)
        linarith
      have hq_gt : (1 : ℚ) < q := by exact_mod_cast hq_prime.one_lt
      have hq4_gt : (1 : ℚ) < (q : ℚ) ^ 4 := one_lt_pow₀ hq_gt (by norm_num)
      linarith
    obtain ⟨s₀, hs₀_mem, hs₀_nz⟩ := hex_nz
    -- Pick a nonzero entry `(r₀, c₀)` of `A := ρ s₀` in `ZMod (q^1) = ZMod q`
    set A := ρ s₀
    obtain ⟨r₀, c₀, hrc⟩ : ∃ r₀ c₀ : Fin 2, A r₀ c₀ ≠ 0 := by
      by_contra h0; push Not at h0; apply hs₀_nz; ext r c; exact h0 r c
    -- Since `q^1 = q` is prime, `A r₀ c₀` is invertible in `ZMod (q^1)`
    have hunit : IsUnit (A r₀ c₀) := by
      have : Fact (q ^ 1).Prime := by simpa [pow_one] using ‹Fact q.Prime›
      exact isUnit_iff_ne_zero.mpr hrc
    obtain ⟨u, hu⟩ := hunit
    -- `E_{0,r₀} * A * (u⁻¹ • E_{c₀,0}) + E_{1,r₀} * A * (u⁻¹ • E_{c₀,1}) = 1`!
    obtain ⟨l₀, hl₀⟩ := hρ_surj (Matrix.single 0 r₀ (1 : ZMod (q ^ 1)))
    obtain ⟨r₀', hr₀'⟩ := hρ_surj (Matrix.single c₀ 0 (((u⁻¹ : (ZMod (q ^ 1))ˣ) : ZMod (q ^ 1))))
    obtain ⟨l₁, hl₁⟩ := hρ_surj (Matrix.single 1 r₀ (1 : ZMod (q ^ 1)))
    obtain ⟨r₁', hr₁'⟩ := hρ_surj (Matrix.single c₀ 1 (((u⁻¹ : (ZMod (q ^ 1))ˣ) : ZMod (q ^ 1))))
    set t : C.O 0 := l₀ * s₀ * r₀' + l₁ * s₀ * r₁'
    have ht_mem : (t : ℍ[ℚ, c₁, 0, c₃]) ∈ S := by
      rw [Subring.coe_add, Subring.coe_mul, Subring.coe_mul, Subring.coe_mul, Subring.coe_mul]
      exact S.add_mem
        (mulStarSubgroup_mul_right C i _ (mulStarSubgroup_mul_left C i _ l₀.2 _ hs₀_mem) _ r₀'.2)
        (mulStarSubgroup_mul_right C i _ (mulStarSubgroup_mul_left C i _ l₁.2 _ hs₀_mem) _ r₁'.2)
    have hρt : ρ t = 1 := by
      change ρ l₀ = _ at hl₀
      change ρ r₀' = _ at hr₀'
      change ρ l₁ = _ at hl₁
      change ρ r₁' = _ at hr₁'
      simp only [t, map_add, map_mul, hl₀, hr₀', hl₁, hr₁']
      have hAeq : ρ s₀ = A := rfl
      rw [hAeq]
      ext a b
      fin_cases r₀ <;> fin_cases c₀ <;> dsimp at hu <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.single, ← hu]
    have hsub0 : ρ (1 - t) = 0 := by rw [map_sub, map_one, hρt, sub_self]
    obtain ⟨y, hy⟩ := (hρ_ker (1 - t)).mp hsub0
    -- Thus `1 = t + q • y ∈ S + q • C.O 0`, so multiplication by `q` on `C.I 0 / S` is surjective!
    have hsup : S ⊔ rmul (C.I 0) (q : ℚ) = C.I 0 := by
      apply le_antisymm
      · exact sup_le hS_le (fun z hz ↦ by
          obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
          rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
          exact nsmul_mem hw q)
      · intro x hx
        have hx0 : x ∈ C.O 0 := by rwa [C.I_zero] at hx
        have h1eq : (1 : ℍ[ℚ, c₁, 0, c₃]) = (t : ℍ[ℚ, c₁, 0, c₃]) +
            (y : ℍ[ℚ, c₁, 0, c₃]) * ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
          have h1 := congrArg Subtype.val hy
          rw [AddSubgroupClass.coe_sub, Subring.coe_one, AddSubgroupClass.coe_nsmul, pow_one,
            ← Nat.cast_smul_eq_nsmul ℚ] at h1
          rw [QuaternionAlgebra.mul_coe_eq_smul, ← h1]
          abel
        have hxeq : x = x * (t : ℍ[ℚ, c₁, 0, c₃]) +
            (x * (y : ℍ[ℚ, c₁, 0, c₃])) * ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
          calc x = x * 1 := (mul_one x).symm
            _ = x * ((t : ℍ[ℚ, c₁, 0, c₃]) + (y : ℍ[ℚ, c₁, 0, c₃]) * ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃])) := by
                rw [h1eq]
            _ = _ := by rw [mul_add, mul_assoc]
        rw [hxeq]
        exact AddSubgroup.add_mem _
          (AddSubgroup.mem_sup_left (mulStarSubgroup_mul_left C i x hx0 _ ht_mem))
          (AddSubgroup.mem_sup_right (mul_mem_rmul (by rw [C.I_zero]; exact (C.O 0).mul_mem hx0 y.2) _))
    -- Contradict `q ∣ S.relIndex (C.I 0)` via Cauchy's theorem on the finite quotient `C.I 0 / S`
    let Q := C.I 0 ⧸ S.addSubgroupOf (C.I 0)
    have hQcard : Nat.card Q = S.relIndex (C.I 0) := rfl
    have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQcard]; exact hidx_pos.ne')
    have : Fintype Q := Fintype.ofFinite Q
    have hsurj : Function.Surjective (fun x : Q ↦ q • x) := by
      intro x
      obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [← hsup, AddSubgroup.mem_sup] at hy
      obtain ⟨s, hs, z0, hz0, hsz⟩ := hy
      obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz0
      refine ⟨QuotientAddGroup.mk ⟨w, hw⟩, ?_⟩
      dsimp only
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq]
      change -((q • (⟨w, hw⟩ : C.I 0) : C.I 0) : ℍ[ℚ, c₁, 0, c₃]) + y ∈ S
      have hqw : ((q • (⟨w, hw⟩ : C.I 0) : C.I 0) : ℍ[ℚ, c₁, 0, c₃]) =
          w * ((q : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [AddSubgroup.coe_nsmul, QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
      rw [hqw, ← hsz]
      simpa [add_comm] using hs
    have hinj : Function.Injective (fun x : Q ↦ q • x) := Finite.injective_iff_surjective.mpr hsurj
    have hdvd_card : q ∣ Fintype.card (Multiplicative Q) := by
      rw [Fintype.card_multiplicative, ← Nat.card_eq_fintype_card, hQcard]
      exact hq_dvd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card q hdvd_card
    have hg_ne : (Multiplicative.toAdd g) ≠ 0 := by
      intro h0
      have h1 : g = 1 := h0
      rw [h1, orderOf_one] at hg
      exact hq_prime.ne_one hg.symm
    have hqg : q • (Multiplicative.toAdd g) = 0 := by
      have hpow : g ^ orderOf g = 1 := pow_orderOf_eq_one g
      rw [hg] at hpow
      exact hpow
    exact hg_ne (hinj (hqg.trans (nsmul_zero q).symm))

/-- Left `C.O i`-ideal associated to a left `C.O 0`-submodule `L ≤ C.I i`. -/
def leftIdealOfSub (i : Fin h) (L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) : AddSubgroup ℍ[ℚ, c₁, 0, c₃] where
  carrier := {z | z ∈ C.O i ∧ ∀ y ∈ C.I i, y * z ∈ L}
  add_mem' ha hb := ⟨(C.O i).add_mem ha.1 hb.1, fun y hy ↦ by
    rw [mul_add]; exact L.add_mem (ha.2 y hy) (hb.2 y hy)⟩
  zero_mem' := ⟨(C.O i).zero_mem, fun _ _ ↦ by rw [mul_zero]; exact L.zero_mem⟩
  neg_mem' ha := ⟨(C.O i).neg_mem ha.1, fun y hy ↦ by
    rw [mul_neg]; exact L.neg_mem (ha.2 y hy)⟩

theorem mem_leftIdealOfSub {i : Fin h} {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]} {z : ℍ[ℚ, c₁, 0, c₃]} :
    z ∈ leftIdealOfSub C i L ↔ z ∈ C.O i ∧ ∀ y ∈ C.I i, y * z ∈ L := Iff.rfl

theorem leftIdealOfSub_mul_left (i : Fin h) (L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    ∀ o ∈ C.O i, ∀ z ∈ leftIdealOfSub C i L, o * z ∈ leftIdealOfSub C i L := by
  intro o ho z hz
  refine ⟨(C.O i).mul_mem ho hz.1, fun y hy ↦ ?_⟩
  rw [← mul_assoc]
  exact hz.2 (y * o) (C.right_mul i y hy o ho)

/-- **Morita round-trip 1**: for any left `C.O 0`-submodule `L ≤ C.I i`,
`C.I i · leftIdealOfSub C i L = L`. -/
theorem mulSubgroup_I_leftIdealOfSub (i : Fin h) {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hL_left : ∀ o ∈ C.O 0, ∀ w ∈ L, o * w ∈ L) (hL_le : L ≤ C.I i) :
    mulSubgroup (C.I i) (leftIdealOfSub C i L) = L := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact hz.2 y hy
  · intro w hw
    have hstep : ∀ a ∈ mulStarSubgroup C i,
        a * w ∈ mulSubgroup (C.I i) (leftIdealOfSub C i L) := by
      intro a ha
      refine AddSubgroup.closure_induction
        (p := fun a _ ↦ a * w ∈ mulSubgroup (C.I i) (leftIdealOfSub C i L)) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨y, hy, y', hy', rfl⟩
        have heq : (C.s i • (y * star y')) * w = y * (C.s i • (star y' * w)) := by
          rw [smul_mul_assoc, mul_smul_comm, mul_assoc]
        rw [heq]
        refine mul_mem_mulSubgroup hy ⟨C.star_mul i y' hy' w (hL_le hw), fun u hu ↦ ?_⟩
        have heq2 : u * (C.s i • (star y' * w)) = (C.s i • (u * star y')) * w := by
          rw [mul_smul_comm, smul_mul_assoc, mul_assoc]
        rw [heq2]
        exact hL_left _ (C.mul_star i u hu y' hy') w hw
      · rw [zero_mul]; exact (mulSubgroup _ _).zero_mem
      · intro a b _ _ ha hb; rw [add_mul]; exact (mulSubgroup _ _).add_mem ha hb
      · intro a _ ha; rw [neg_mul]; exact (mulSubgroup _ _).neg_mem ha
    simpa only [one_mul] using hstep 1 (one_mem_mulStarSubgroup C i)

/-- **Morita round-trip 2**: for any left `C.O i`-ideal `M ≤ C.O i`,
`leftIdealOfSub C i (mulSubgroup (C.I i) M) = M`. -/
theorem leftIdealOfSub_mulSubgroup_I (i : Fin h) {M : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hM_le : M ≤ (C.O i).toAddSubgroup)
    (hM_left : ∀ o ∈ C.O i, ∀ m ∈ M, o * m ∈ M) :
    leftIdealOfSub C i (mulSubgroup (C.I i) M) = M := by
  apply le_antisymm
  · intro z hz
    have hstep : ∀ a ∈ prodLatt (C.s i) (C.I i) (C.I i), a * z ∈ M := by
      intro a ha
      refine AddSubgroup.closure_induction (p := fun a _ ↦ a * z ∈ M) ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨u, hu, v, hv, rfl⟩
        have hvz : v * z ∈ mulSubgroup (C.I i) M := hz.2 v hv
        have heq : (C.s i • (star u * v)) * z = C.s i • (star u * (v * z)) := by
          rw [smul_mul_assoc, mul_assoc]
        rw [heq]
        refine AddSubgroup.closure_induction
          (p := fun w _ ↦ C.s i • (star u * w) ∈ M) ?_ ?_ ?_ ?_ hvz
        · rintro _ ⟨v', hv', m, hm, rfl⟩
          have heq2 : C.s i • (star u * (v' * m)) = (C.s i • (star u * v')) * m := by
            rw [← mul_assoc, smul_mul_assoc]
          rw [heq2]
          exact hM_left _ (C.star_mul i u hu v' hv') m hm
        · rw [mul_zero, smul_zero]; exact M.zero_mem
        · intro a b _ _ ha hb; rw [mul_add, smul_add]; exact M.add_mem ha hb
        · intro a _ ha; rw [mul_neg, smul_neg]; exact M.neg_mem ha
      · rw [zero_mul]; exact M.zero_mem
      · intro a b _ _ ha hb; rw [add_mul]; exact M.add_mem ha hb
      · intro a _ ha; rw [neg_mul]; exact M.neg_mem ha
    simpa only [one_mul] using hstep 1 (C.one_mem i)
  · intro m hm
    exact ⟨hM_le hm, fun y hy ↦ mul_mem_mulSubgroup hy hm⟩

/-- **Morita invariance of right order**: for any left `C.O i`-ideal `M ≤ C.O i`,
`rightOrder (mulSubgroup (C.I i) M) = rightOrder M`. -/
theorem rightOrder_mulSubgroup_I (i : Fin h) {M : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hM_le : M ≤ (C.O i).toAddSubgroup)
    (hM_left : ∀ o ∈ C.O i, ∀ m ∈ M, o * m ∈ M) :
    rightOrder (mulSubgroup (C.I i) M) = rightOrder M := by
  ext z
  constructor
  · intro hz m hm
    have hstep : ∀ y ∈ C.I i, y * (m * z) ∈ mulSubgroup (C.I i) M := fun y hy ↦ by
      rw [← mul_assoc]
      exact hz (y * m) (mul_mem_mulSubgroup hy hm)
    have hmz_O : m * z ∈ C.O i := by
      rw [← SetLike.mem_coe, C.right_order i]
      intro y hy
      have h1 := hstep y hy
      have hle_I : mulSubgroup (C.I i) M ≤ C.I i := (AddSubgroup.closure_le _).mpr <| by
        rintro _ ⟨u, hu, m', hm', rfl⟩; exact C.right_mul i u hu m' (hM_le hm')
      exact hle_I h1
    have hmem : m * z ∈ leftIdealOfSub C i (mulSubgroup (C.I i) M) := ⟨hmz_O, hstep⟩
    rwa [leftIdealOfSub_mulSubgroup_I C i hM_le hM_left] at hmem
  · intro hz w hw
    refine AddSubgroup.closure_induction
      (p := fun w _ ↦ w * z ∈ mulSubgroup (C.I i) M) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨y, hy, m, hm, rfl⟩
      rw [mul_assoc]
      exact mul_mem_mulSubgroup hy (hz m hm)
    · rw [zero_mul]; exact (mulSubgroup _ _).zero_mem
    · intro a b _ _ ha hb; rw [add_mul]; exact (mulSubgroup _ _).add_mem ha hb
    · intro a _ ha; rw [neg_mul]; exact (mulSubgroup _ _).neg_mem ha

/-- For any left `C.O 0`-submodule `L ≤ C.I i`, `rightOrder (leftIdealOfSub C i L) = rightOrder L`. -/
theorem rightOrder_leftIdealOfSub (i : Fin h) {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hL_left : ∀ o ∈ C.O 0, ∀ w ∈ L, o * w ∈ L) (hL_le : L ≤ C.I i) :
    rightOrder (leftIdealOfSub C i L) = rightOrder L := by
  have h1 := rightOrder_mulSubgroup_I C i (M := leftIdealOfSub C i L)
    (fun z hz ↦ hz.1) (leftIdealOfSub_mul_left C i L)
  rw [mulSubgroup_I_leftIdealOfSub C i hL_left hL_le] at h1
  exact h1.symm

end MoritaCorrespondence

/-! ## Existence of an optimal embedding (`nonempty_embClass`) -/

section Existence

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

/-- Every rational quaternion has a positive integer multiple lying in `C.O 0`. -/
theorem exists_pos_nat_smul_mem_O0 (q : ℍ[ℚ, c₁, 0, c₃]) :
    ∃ M : ℕ, 0 < M ∧ (M : ℚ) • q ∈ C.O 0 := by
  set b := (C.glue 0 0).b
  let e : ℍ[ℚ, c₁, 0, c₃] ≃ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := fun x ↦ ![x.re, x.imI, x.imJ, x.imK]
      invFun := fun v ↦ ⟨v 0, v 1, v 2, v 3⟩
      left_inv := fun x ↦ by ext <;> rfl
      right_inv := fun v ↦ by ext r; fin_cases r <;> rfl
      map_add' := fun x y ↦ by ext r; fin_cases r <;> simp
      map_smul' := fun r x ↦ by ext s; fin_cases s <;> simp }
  let f : (Fin 4 → ℚ) →ₗ[ℚ] ℍ[ℚ, c₁, 0, c₃] :=
    { toFun := fun v ↦ ∑ r : Fin 4, v r • b r
      map_add' := fun v w ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Finset.smul_sum, smul_smul] }
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set D : ℕ := ∏ r : Fin 4, (v r).den
    have hD_pos : 0 < D := Finset.prod_pos fun r _ ↦ (v r).den_pos
    let z : Fin 4 → ℤ := fun r ↦ (v r).num * ((D / (v r).den : ℕ) : ℤ)
    have hD_dvd : ∀ r : Fin 4, (v r).den ∣ D := fun r ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    have hz_eq : ∀ r : Fin 4, (z r : ℚ) = (D : ℚ) * v r := fun r ↦ by
      simp only [z, Int.cast_mul, Int.cast_natCast]
      have hd_ne : ((v r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v r).den_pos.ne'
      have hdiv : ((D / (v r).den : ℕ) : ℚ) * ((v r).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hD_dvd r)
      have hrat := Rat.mul_den_eq_num (v r)
      apply mul_right_cancel₀ hd_ne
      calc ((v r).num : ℚ) * ((D / (v r).den : ℕ) : ℚ) * ((v r).den : ℚ)
          = ((v r).num : ℚ) * (((D / (v r).den : ℕ) : ℚ) * ((v r).den : ℚ)) := by ring
        _ = ((v r).num : ℚ) * (D : ℚ) := by rw [hdiv]
        _ = (D : ℚ) * v r * ((v r).den : ℚ) := by rw [← hrat]; ring
    have hofC : ofCoord b z = 0 := by
      have h1 : ofCoord b z = (D : ℚ) • f v := by
        change ∑ r : Fin 4, z r • b r = (D : ℚ) • ∑ r : Fin 4, v r • b r
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Int.cast_smul_eq_zsmul ℚ, hz_eq r, smul_smul]
      rw [h1, hv, smul_zero]
    have hz0 : z = 0 := (C.glue 0 0).ofCoord_injective (hofC.trans (by simp [ofCoord]))
    ext r
    have hzr : (z r : ℚ) = 0 := by rw [hz0]; simp
    rw [hz_eq r] at hzr
    exact (mul_eq_zero.mp hzr).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hcomp_inj : Function.Injective (e.toLinearMap.comp f) := e.injective.comp hf_inj
  have hcomp_surj : Function.Surjective (e.toLinearMap.comp f) :=
    LinearMap.injective_iff_surjective.mp hcomp_inj
  obtain ⟨v, hv⟩ := hcomp_surj (e q)
  have hfq : f v = q := e.injective hv
  set M : ℕ := ∏ r : Fin 4, (v r).den
  have hM_pos : 0 < M := Finset.prod_pos fun r _ ↦ (v r).den_pos
  have hM_dvd : ∀ r : Fin 4, (v r).den ∣ M := fun r ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
  let z : Fin 4 → ℤ := fun r ↦ (v r).num * ((M / (v r).den : ℕ) : ℤ)
  have hz_eq : ∀ r : Fin 4, (z r : ℚ) = (M : ℚ) * v r := fun r ↦ by
    simp only [z, Int.cast_mul, Int.cast_natCast]
    have hd_ne : ((v r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v r).den_pos.ne'
    have hdiv : ((M / (v r).den : ℕ) : ℚ) * ((v r).den : ℚ) = (M : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hM_dvd r)
    have hrat := Rat.mul_den_eq_num (v r)
    apply mul_right_cancel₀ hd_ne
    calc ((v r).num : ℚ) * ((M / (v r).den : ℕ) : ℚ) * ((v r).den : ℚ)
        = ((v r).num : ℚ) * (((M / (v r).den : ℕ) : ℚ) * ((v r).den : ℚ)) := by ring
      _ = ((v r).num : ℚ) * (M : ℚ) := by rw [hdiv]
      _ = (M : ℚ) * v r * ((v r).den : ℚ) := by rw [← hrat]; ring
  refine ⟨M, hM_pos, ?_⟩
  have hmem : (M : ℚ) • q ∈ latt b := by
    refine ⟨z, ?_⟩
    rw [← hfq]
    change ∑ r : Fin 4, z r • b r = (M : ℚ) • ∑ r : Fin 4, v r • b r
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, hz_eq r, smul_smul]
  change (M : ℚ) • q ∈ (C.O 0).toAddSubgroup
  rwa [← C.latt_glue_diag 0]

/-- Every `ℚ`-algebra embedding `φ : ℚ(√d) →ₐ[ℚ] B` can be conjugated so `φ(O_d) ⊆ C.O i`
for some class `i : Fin h`. -/
theorem exists_emb_into_order {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) :
    ∃ (i : Fin h) (g : ℍ[ℚ, c₁, 0, c₃]) (hg : qnrd g ≠ 0),
      conjAlgHom g hg φ (generator d) ∈ C.O i := by
  let L : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
    AddSubgroup.closure {z | ∃ y ∈ C.I 0, ∃ a ∈ toSubalgebra d hd, y * φ a = z}
  obtain ⟨M, hM_pos, hM_mem⟩ := exists_pos_nat_smul_mem_O0 C (φ (generator d))
  have hL_lat : IsLeftLattice (C.O 0) L := by
    refine ⟨fun o ho z hz ↦ ?_, M, hM_pos, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · refine AddSubgroup.closure_induction (p := fun z _ ↦ o * z ∈ L) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨y, hy, a, ha, rfl⟩
        rw [← mul_assoc]
        exact AddSubgroup.subset_closure ⟨o * y, C.left_mul 0 o ho y hy, a, ha, rfl⟩
      · rw [mul_zero]; exact L.zero_mem
      · intro u v _ _ hu hv; rw [mul_add]; exact L.add_mem hu hv
      · intro u _ hu; rw [mul_neg]; exact L.neg_mem hu
    · have hxI : x ∈ C.I 0 := by rw [C.I_zero]; exact hx
      have h1 : x ∈ L :=
        AddSubgroup.subset_closure ⟨x, hxI, 1, (toSubalgebra d hd).one_mem, by rw [map_one, mul_one]⟩
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem h1 M
    · refine AddSubgroup.closure_induction (p := fun z _ ↦ (M : ℚ) • z ∈ C.O 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨y, hy, a, ha, rfl⟩
        rw [C.I_zero] at hy
        obtain ⟨m, n, rfl⟩ := (mem_toSubalgebra_iff d hd a).mp ha
        have h1 : φ (m • 1 + n • generator d) = ((m : ℚ) : ℍ[ℚ, c₁, 0, c₃]) +
            n • φ (generator d) := by
          rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℚ,
            ← QuaternionAlgebra.coe_mul_eq_smul, mul_one]
        rw [h1, mul_add, smul_add, QuaternionAlgebra.mul_coe_eq_smul, smul_smul,
          mul_smul_comm n y, smul_comm (M : ℚ) n, ← mul_smul_comm]
        have hterm1 : ((M : ℚ) * (m : ℚ)) • y ∈ C.O 0 := by
          rw [show ((M : ℚ) * (m : ℚ)) • y = ((M : ℤ) * m) • y by
            rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_mul, Int.cast_natCast]]
          exact (C.O 0).zsmul_mem hy ((M : ℤ) * m)
        have hterm2 : n • (y * ((M : ℚ) • φ (generator d))) ∈ C.O 0 :=
          (C.O 0).zsmul_mem ((C.O 0).mul_mem hy hM_mem) n
        exact (C.O 0).add_mem hterm1 hterm2
      · rw [smul_zero]; exact (C.O 0).zero_mem
      · intro u v _ _ hu hv; rw [smul_add]; exact (C.O 0).add_mem hu hv
      · intro u _ hu; rw [smul_neg]; exact (C.O 0).neg_mem hu
  obtain ⟨i, hi⟩ := C.classOf_surjective_unconditional (Quotient.mk (classSetoid (C.O 0)) ⟨L, hL_lat⟩)
  obtain ⟨g, hg, heq⟩ := Quotient.exact hi
  have hgen_right : φ (generator d) ∈ rightOrder L := by
    intro w hw
    refine AddSubgroup.closure_induction (p := fun w _ ↦ w * φ (generator d) ∈ L) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨y, hy, a, ha, rfl⟩
      rw [mul_assoc, ← map_mul]
      exact AddSubgroup.subset_closure
        ⟨y, hy, a * generator d,
          (toSubalgebra d hd).mul_mem ha ((mem_toSubalgebra_iff d hd _).mpr ⟨0, 1, by simp⟩), rfl⟩
    · rw [zero_mul]; exact L.zero_mem
    · intro u v _ _ hu hv; rw [add_mul]; exact L.add_mem hu hv
    · intro u _ hu; rw [neg_mul]; exact L.neg_mem hu
  refine ⟨i, g, hg, ?_⟩
  have h1 : g * φ (generator d) * qinv g ∈ rightOrder (C.I i) := by
    have hmem : φ (generator d) ∈ rightOrder (rmul (C.I i) g) := heq ▸ hgen_right
    exact ((rightOrderEquiv (C.I i) hg).symm ⟨φ (generator d), hmem⟩).2
  rwa [C.rightOrder_I i] at h1

/-- Non-scalar `2 × 2` matrix over a field has a non-eigenvector. -/
private lemma exists_non_eigenvector {F : Type*} [Field F] (A : Matrix (Fin 2) (Fin 2) F)
    (hns : ∀ r : F, A ≠ r • (1 : Matrix (Fin 2) (Fin 2) F)) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ ∀ r : F, A *ᵥ v ≠ r • v := by
  by_cases h0 : ∀ r : F, A *ᵥ ![1, 0] ≠ r • ![1, 0]
  · exact ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), h0⟩
  push Not at h0
  obtain ⟨r₀, hr₀⟩ := h0
  by_cases h1 : ∀ r : F, A *ᵥ ![0, 1] ≠ r • ![0, 1]
  · exact ⟨![0, 1], fun h ↦ one_ne_zero (congrFun h 1), h1⟩
  push Not at h1
  obtain ⟨r₁, hr₁⟩ := h1
  refine ⟨![1, 1], fun h ↦ one_ne_zero (congrFun h 0), fun r hr ↦ ?_⟩
  have h10 : A 1 0 = 0 := by
    have := congrFun hr₀ 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h00 : A 0 0 = r₀ := by
    have := congrFun hr₀ 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h01 : A 0 1 = 0 := by
    have := congrFun hr₁ 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h11 : A 1 1 = r₁ := by
    have := congrFun hr₁ 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hr0 : r₀ = r := by
    have := congrFun hr 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01] at this
    exact this
  have hr1 : r₁ = r := by
    have := congrFun hr 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11] at this
    exact this
  apply hns r
  ext a b
  fin_cases a <;> fin_cases b <;> simp [h00, h01, h10, h11, hr0, hr1]

/-- **Conductor-lowering step at a prime `ℓ ≠ p`**: given `φ : ℚ(√d) →ₐ[ℚ] B` with
`φ (generator d) ∈ C.O i` of conductor `f = ℓ * f'`, there exist `j : Fin h` and a conjugate `φ'`
with `φ' (generator d) ∈ C.O j` of strictly smaller conductor `f'`. -/
private lemma exists_conductor_div_prime {d : ℤ} (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1)
    {i : Fin h} {φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]}
    (hgen : φ (generator d) ∈ C.O i) {ℓ f' : ℕ} (hℓ_prime : ℓ.Prime) (hℓ_ne_p : ℓ ≠ p)
    (hf' : 0 < f')
    (hcond : elemConductor (C.O i) ⟨φ (generator d), hgen⟩ = ℓ * f') :
    ∃ (j : Fin h) (g : ℍ[ℚ, c₁, 0, c₃]) (hg : qnrd g ≠ 0)
      (hgen' : conjAlgHom g hg φ (generator d) ∈ C.O j),
      elemConductor (C.O j) ⟨conjAlgHom g hg φ (generator d), hgen'⟩ = f' := by
  have hO := classList_intOrder C i
  set x : C.O i := ⟨φ (generator d), hgen⟩
  have htr_nr := trdZ_nrdZ_apply_generator hO hd_neg hd φ hgen
  have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
    rcases hq with rfl | rfl
    · exact ⟨4 * q ^ 2 - q, by ring⟩
    · exact ⟨4 * q ^ 2 + q, by ring⟩
  have hx_disc : elemDisc x = d := by
    rw [elemDisc, htr_nr.1, htr_nr.2, Int.mul_ediv_cancel' hd4]; ring
  have hx_neg : elemDisc x < 0 := hx_disc.symm ▸ hd_neg
  obtain ⟨a, y, hxy, hy_prim, _, _, _, _⟩ := exists_primitive_of_elemDisc_neg hO hx_neg
  rw [hcond] at hxy
  -- Take `ρ : C.O i →+* M₂(ZMod ℓ)` (via `k = 1`, `ℓ ^ 1 = ℓ`)
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  obtain ⟨M⟩ := exists_matrixUnitsPow_of_glue (C.glue i i) (C.n_glue_diag i)
    (C.latt_glue_diag i) (C.star_mem i) hℓ_prime hℓ_ne_p 1
  let eZ : ZMod (ℓ ^ 1) ≃+* ZMod ℓ := ZMod.ringEquivCongr (pow_one ℓ)
  let ρ : C.O i →+* Matrix (Fin 2) (Fin 2) (ZMod ℓ) :=
    (RingHom.mapMatrix eZ.toRingHom).comp
      (matRepOfMatrixUnits hO (pow_pos hℓ_prime.pos 1) M)
  have hρ_surj : Function.Surjective ρ := by
    intro B
    obtain ⟨o, ho⟩ := matRepOfMatrixUnits_surjective hO (pow_pos hℓ_prime.pos 1) M
      (B.map eZ.symm)
    refine ⟨o, ?_⟩
    ext r s
    simp [ρ, ho]
  have hρ_ker : ∀ o : C.O i, ρ o = 0 ↔ ∃ z : C.O i, o = ℓ • z := fun o ↦ by
    have h1 : ρ o = 0 ↔ matRepOfMatrixUnits hO (pow_pos hℓ_prime.pos 1) M o = 0 := by
      constructor
      · intro h0
        ext r s
        have := congrFun (congrFun h0 r) s
        simp only [ρ, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.zero_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at this
        exact eZ.injective (this.trans (map_zero eZ).symm)
      · intro h0
        change (RingHom.mapMatrix eZ.toRingHom) (matRepOfMatrixUnits hO (pow_pos hℓ_prime.pos 1) M o) = 0
        rw [h0, map_zero]
    rw [h1, matRep_eq_zero_iff_nsmul hO (pow_pos hℓ_prime.pos 1) M, pow_one]
  -- `A := ρ y` is non-scalar in `M₂(ZMod ℓ)` by primitivity of `y`
  set A := ρ y
  have hA_ns : ∀ r : ZMod ℓ, A ≠ r • (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) := by
    intro r hr
    set b : ℤ := (r.val : ℤ)
    have hρb : ρ (y - (b : C.O i)) = 0 := by
      rw [map_sub, map_intCast]
      change A - (b : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 0
      rw [hr, intCast_matrix_eq_smul_one]
      have hcast : (b : ZMod ℓ) = r := by simp [b]
      rw [hcast, sub_self]
    obtain ⟨z, hz⟩ := (hρ_ker (y - (b : C.O i))).mp hρb
    have hdiv : IsElemDiv (C.O i) y ℓ := ⟨hℓ_prime.pos, b, z, by
      rw [hz]; exact (natCast_zsmul z ℓ).symm⟩
    exact hℓ_prime.ne_one (hy_prim ℓ hdiv)
  obtain ⟨v, hv_ne, hv_neig⟩ := exists_non_eigenvector A hA_ns
  -- Define `M_sub := {o ∈ C.O i | ρ o *ᵥ v = 0}` and `L := mulSubgroup (C.I i) M_sub`
  let M_sub : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
    { carrier := {z | ∃ o : C.O i, (o : ℍ[ℚ, c₁, 0, c₃]) = z ∧ ρ o *ᵥ v = 0}
      add_mem' := by
        rintro _ _ ⟨o₁, rfl, h₁⟩ ⟨o₂, rfl, h₂⟩
        exact ⟨o₁ + o₂, Subring.coe_add _ _ _, by rw [map_add, Matrix.add_mulVec, h₁, h₂, add_zero]⟩
      zero_mem' := ⟨0, Subring.coe_zero _, by rw [map_zero, Matrix.zero_mulVec]⟩
      neg_mem' := by
        rintro _ ⟨o, rfl, h₁⟩
        exact ⟨-o, NegMemClass.coe_neg o, by rw [map_neg, Matrix.neg_mulVec, h₁, neg_zero]⟩ }
  have hM_le : M_sub ≤ (C.O i).toAddSubgroup := by rintro _ ⟨o, rfl, _⟩; exact o.2
  have hM_left : ∀ o ∈ C.O i, ∀ m ∈ M_sub, o * m ∈ M_sub := by
    rintro o ho _ ⟨m, rfl, hm⟩
    exact ⟨⟨o, ho⟩ * m, Subring.coe_mul (C.O i) ⟨o, ho⟩ m,
      by rw [map_mul, ← Matrix.mulVec_mulVec, hm, Matrix.mulVec_zero]⟩
  have hℓO_le_M : rmul (C.O i).toAddSubgroup (ℓ : ℚ) ≤ M_sub := by
    intro z hz
    obtain ⟨o, ho, rfl⟩ := mem_rmul.mp hz
    refine ⟨ℓ • ⟨o, ho⟩, ?_, ?_⟩
    · rw [AddSubgroupClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, QuaternionAlgebra.mul_coe_eq_smul]
    · have h0 : ρ (ℓ • ⟨o, ho⟩) = 0 := (hρ_ker _).mpr ⟨⟨o, ho⟩, rfl⟩
      rw [h0, Matrix.zero_mulVec]
  -- Key calculation: `ℚ(y) ∩ rightOrder M_sub = ℤ + ℤ · (ℓ • y)`!
  -- Build an explicit nonzero matrix `X ∈ M₂(ZMod ℓ)` with `X *ᵥ v = 0` and `X *ᵥ (A *ᵥ v) ≠ 0`
  set X : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := !![-v 1, v 0; 0, 0]
  have hXv : X *ᵥ v = 0 := by
    ext r; fin_cases r <;> simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hXAv : X *ᵥ (A *ᵥ v) ≠ 0 := by
    intro h0
    have hdet0 : -v 1 * (A *ᵥ v) 0 + v 0 * (A *ᵥ v) 1 = 0 := by
      have := congrFun h0 0
      simpa [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext r; fin_cases r <;> assumption)
      have hAv0 : (A *ᵥ v) 0 = 0 := by
        rw [hv0, zero_mul, add_zero] at hdet0
        exact (mul_eq_zero.mp hdet0).resolve_left (neg_ne_zero.mpr hv1)
      apply hv_neig ((A *ᵥ v) 1 / v 1)
      ext r; fin_cases r
      · simp [hv0, hAv0]
      · simp [div_mul_cancel₀ _ hv1]
    · apply hv_neig ((A *ᵥ v) 0 / v 0)
      ext r; fin_cases r
      · simp [div_mul_cancel₀ _ hv0]
      · simp only [Pi.smul_apply, smul_eq_mul]
        dsimp
        apply mul_left_cancel₀ hv0
        have h1 : v 0 * (A *ᵥ v) 1 = v 1 * (A *ᵥ v) 0 := by linear_combination hdet0
        rw [h1]
        field_simp [hv0]
  obtain ⟨mX, hmX⟩ := hρ_surj X
  have hmX_mem : (mX : ℍ[ℚ, c₁, 0, c₃]) ∈ M_sub := ⟨mX, rfl, by rw [hmX, hXv]⟩
  have hly_right : (ℓ : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) ∈ rightOrder M_sub := by
    rintro _ ⟨m, rfl, hm⟩
    refine ⟨m * (ℓ • y), ?_, ?_⟩
    · rw [Subring.coe_mul, AddSubgroupClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, mul_smul_comm]
    · have h0 : ρ (ℓ • y) = 0 := (hρ_ker _).mpr ⟨y, rfl⟩
      rw [map_mul, h0, mul_zero, Matrix.zero_mulVec]
  have hy_not_right : ∀ (r s : ℚ),
      ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • (y : ℍ[ℚ, c₁, 0, c₃]) ∈ rightOrder M_sub →
      (∃ m : ℤ, r = m) ∧ (∃ n : ℤ, s = (ℓ : ℤ) * n) := by
    intro r s hmem
    -- Multiply by `ℓ`: `ℓ * (r + s y) ∈ rightOrder M_sub`, and `ℓ ∈ M_sub ⇒ ℓ * (r + s y) ∈ M_sub ≤ C.O i`!
    have hℓ_in_M : ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ M_sub := by
      have h1 : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ (C.O i).toAddSubgroup := (C.O i).one_mem
      have h2 : (1 : ℍ[ℚ, c₁, 0, c₃]) * ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ M_sub :=
        hℓO_le_M (mul_mem_rmul h1 (ℓ : ℚ))
      rwa [one_mul] at h2
    have hℓz_in_M : ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) *
        (((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • (y : ℍ[ℚ, c₁, 0, c₃])) ∈ M_sub :=
      hmem _ hℓ_in_M
    have hℓz_eq : ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) *
        (((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • (y : ℍ[ℚ, c₁, 0, c₃])) =
        (((ℓ : ℚ) * r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + ((ℓ : ℚ) * s) • (y : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [QuaternionAlgebra.coe_mul_eq_smul, smul_add, smul_smul,
        ← QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.coe_mul]
    rw [hℓz_eq] at hℓz_in_M
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ :=
      (mem_ratSpan_inter_order_iff_of_primitive hO hy_prim).mp (hM_le hℓz_in_M)
    -- `ℓ z = a' + b' y ∈ M_sub`, and `mX * (ℓ z) ∈ ℓ • M_sub ≤ ℓ • C.O i`, so `X * (a' + b' A) = 0`!
    set w : C.O i := (a' : C.O i) + b' • y
    have hw_coe : (w : ℍ[ℚ, c₁, 0, c₃]) =
        ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) *
          (((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • (y : ℍ[ℚ, c₁, 0, c₃])) := by
      rw [hℓz_eq, ha', hb']
      simp only [w, Subring.coe_add, MassFormula.Residue.coe_intCast, AddSubgroupClass.coe_zsmul]
      rw [← Int.cast_smul_eq_zsmul ℚ]
    have hmw_zero : ρ (mX * w) = 0 := by
      have hm1 : (mX : ℍ[ℚ, c₁, 0, c₃]) *
          (((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • (y : ℍ[ℚ, c₁, 0, c₃])) ∈ M_sub := hmem _ hmX_mem
      obtain ⟨m1, hm1_coe, _⟩ := hm1
      rw [hρ_ker]
      refine ⟨m1, Subtype.ext ?_⟩
      rw [Subring.coe_mul, hw_coe, AddSubgroupClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
        hm1_coe, QuaternionAlgebra.coe_mul_eq_smul, mul_smul_comm]
    have hXab : X * ((a' : ZMod ℓ) • 1 + (b' : ZMod ℓ) • A) = 0 := by
      have h1 : ρ w = (a' : ZMod ℓ) • 1 + (b' : ZMod ℓ) • A := by
        simp only [w, map_add, map_intCast, map_zsmul, A]
        rw [intCast_matrix_eq_smul_one, ← Int.cast_smul_eq_zsmul (ZMod ℓ) b']
      rw [map_mul, hmX, h1] at hmw_zero
      exact hmw_zero
    -- Apply `hXab` to `v` to get `b' ≡ 0 mod ℓ`!
    have hb'_dvd : (ℓ : ℤ) ∣ b' := by
      have hv0 := congrArg (· *ᵥ v) hXab
      rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hXv, smul_zero, zero_add] at hv0
      have hb0 : (b' : ZMod ℓ) = 0 := by
        by_contra hnz
        apply hXAv
        have h1 : (b' : ZMod ℓ)⁻¹ • ((b' : ZMod ℓ) • (X *ᵥ (A *ᵥ v))) = 0 := by
          rw [hv0, smul_zero]
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd b' ℓ).mp hb0
    -- Now `X * ((a' : ZMod ℓ) • 1) = 0` and `X ≠ 0`, so `a' ≡ 0 mod ℓ`!
    have ha'_dvd : (ℓ : ℤ) ∣ a' := by
      have hb0 : (b' : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b' ℓ).mpr hb'_dvd
      rw [hb0, zero_smul, add_zero, Matrix.mul_smul, Matrix.mul_one] at hXab
      have hX_ne : X ≠ 0 := fun h0 ↦ hXAv (by rw [h0, Matrix.zero_mulVec])
      have ha0 : (a' : ZMod ℓ) = 0 := by
        by_contra hnz
        apply hX_ne
        have h1 : (a' : ZMod ℓ)⁻¹ • ((a' : ZMod ℓ) • X) = 0 := by rw [hXab, smul_zero]
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd a' ℓ).mp ha0
    obtain ⟨m, rfl⟩ := ha'_dvd
    obtain ⟨n₀, rfl⟩ := hb'_dvd
    have hℓq : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
    have hr_eq : r = (m : ℚ) := mul_left_cancel₀ hℓq (by push_cast at ha'; exact ha')
    have hs_eq : s = (n₀ : ℚ) := mul_left_cancel₀ hℓq (by push_cast at hb'; exact hb')
    -- Finally, `mX * (m + n₀ y) ∈ M_sub ⇒ X * (m + n₀ A) *ᵥ v = 0 ⇒ n₀ • (X *ᵥ (A *ᵥ v)) = 0 ⇒ ℓ ∣ n₀`!
    have hz_in_O : ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • (y : ℍ[ℚ, c₁, 0, c₃]) =
        (((m : C.O i) + n₀ • y : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [hr_eq, hs_eq, Subring.coe_add, MassFormula.Residue.coe_intCast, AddSubgroupClass.coe_zsmul,
        ← Int.cast_smul_eq_zsmul ℚ]
    have hm_prod := hmem _ hmX_mem
    rw [hz_in_O] at hm_prod
    obtain ⟨m2, hm2_coe, hm2_v⟩ := hm_prod
    have hm2_eq : m2 = mX * ((m : C.O i) + n₀ • y) :=
      Subtype.ext (hm2_coe.trans (Subring.coe_mul (C.O i) _ _).symm)
    rw [hm2_eq, map_mul, hmX, map_add, map_intCast, map_zsmul] at hm2_v
    have hn0_eq : (n₀ : ZMod ℓ) • (X *ᵥ (A *ᵥ v)) = 0 := by
      have h1 : (X * (((m : ℤ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) + n₀ • A)) *ᵥ v =
          (m : ZMod ℓ) • (X *ᵥ v) + (n₀ : ZMod ℓ) • (X *ᵥ (A *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add]
        congr 1
        · rw [intCast_matrix_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
        · rw [← Int.cast_smul_eq_zsmul (ZMod ℓ), Matrix.smul_mulVec, Matrix.mulVec_smul]
      change (X * (((m : ℤ) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) + n₀ • A)) *ᵥ v = 0 at hm2_v
      rw [h1, hXv, smul_zero, zero_add] at hm2_v
      exact hm2_v
    have hn0_dvd : (ℓ : ℤ) ∣ n₀ := by
      have h0 : (n₀ : ZMod ℓ) = 0 := by
        by_contra hnz
        apply hXAv
        have h1 : (n₀ : ZMod ℓ)⁻¹ • ((n₀ : ZMod ℓ) • (X *ᵥ (A *ᵥ v))) = 0 := by
          rw [hn0_eq, smul_zero]
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n₀ ℓ).mp h0
    obtain ⟨n, rfl⟩ := hn0_dvd
    exact ⟨⟨m, hr_eq⟩, ⟨n, by push_cast at hs_eq ⊢; exact hs_eq⟩⟩
  -- Build `L := mulSubgroup (C.I i) M_sub`, show `IsLeftLattice (C.O 0) L`, and pass to `C.I j`
  set L := mulSubgroup (C.I i) M_sub
  have hL_le : L ≤ C.I i := (AddSubgroup.closure_le _).mpr <| by
    rintro _ ⟨u, hu, m, hm, rfl⟩; exact C.right_mul i u hu m (hM_le hm)
  have hL_lat : IsLeftLattice (C.O 0) L := by
    obtain ⟨_, d₀, hd₀_pos, hd₀O, _⟩ := C.isLeftLattice i
    refine ⟨fun o ho w hw ↦ ?_, d₀ * ℓ, Nat.mul_pos hd₀_pos hℓ_prime.pos, fun z hz ↦ ?_,
      fun w hw ↦ ?_⟩
    · refine AddSubgroup.closure_induction (p := fun w _ ↦ o * w ∈ L) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, m, hm, rfl⟩
        rw [← mul_assoc]
        exact mul_mem_mulSubgroup (C.left_mul i o ho u hu) hm
      · rw [mul_zero]; exact L.zero_mem
      · intro u v _ _ hu hv; rw [mul_add]; exact L.add_mem hu hv
      · intro u _ hu; rw [mul_neg]; exact L.neg_mem hu
    · have h1 : (d₀ : ℚ) • z ∈ C.I i := hd₀O z hz
      have hℓ_in_M : ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ M_sub := by
        have h1m : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ (C.O i).toAddSubgroup := (C.O i).one_mem
        have h2m : (1 : ℍ[ℚ, c₁, 0, c₃]) * ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ M_sub :=
          hℓO_le_M (mul_mem_rmul h1m (ℓ : ℚ))
        rwa [one_mul] at h2m
      have h2 : ((d₀ : ℚ) • z) * ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ L :=
        mul_mem_mulSubgroup h1 hℓ_in_M
      rwa [QuaternionAlgebra.mul_coe_eq_smul, smul_smul, mul_comm (ℓ : ℚ), ← Nat.cast_mul] at h2
    · rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (C.integral i (hL_le hw)) (d₀ * ℓ)
  obtain ⟨j, hj⟩ := C.classOf_surjective_unconditional (Quotient.mk (classSetoid (C.O 0)) ⟨L, hL_lat⟩)
  obtain ⟨g, hg, heq⟩ := Quotient.exact hj
  -- Since `x = a + f' • (ℓ • y)` and `ℓ • y ∈ rightOrder M_sub = rightOrder L`,
  -- `g * (ℓ • y) * qinv g ∈ C.O j` is PRIMITIVE in `C.O j`!
  have hRO_eq : rightOrder L = rightOrder M_sub := rightOrder_mulSubgroup_I C i hM_le hM_left
  have hconj_iff : ∀ z : ℍ[ℚ, c₁, 0, c₃], g * z * qinv g ∈ C.O j ↔ z ∈ rightOrder M_sub := by
    intro z
    have heq' : L = rmul (C.I j) g := heq
    rw [← hRO_eq, heq']
    constructor
    · intro hz
      have hz' : g * z * qinv g ∈ rightOrder (C.I j) := by rwa [C.rightOrder_I j]
      have h1 : qinv g * (g * z * qinv g) * g ∈ rightOrder (rmul (C.I j) g) :=
        (rightOrderEquiv (C.I j) hg ⟨_, hz'⟩).2
      have h2 : qinv g * (g * z * qinv g) * g = z := by
        calc qinv g * (g * z * qinv g) * g
            = (qinv g * g) * z * (qinv g * g) := by simp only [mul_assoc]
          _ = z := by rw [qinv_mul hg, one_mul, mul_one]
      rwa [h2] at h1
    · intro hz
      have h1 : g * z * qinv g ∈ rightOrder (C.I j) :=
        ((rightOrderEquiv (C.I j) hg).symm ⟨z, hz⟩).2
      rwa [C.rightOrder_I j] at h1
  have hy'_mem : g * ((ℓ : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃])) * qinv g ∈ C.O j :=
    (hconj_iff _).mpr hly_right
  set y' : C.O j := ⟨g * ((ℓ : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃])) * qinv g, hy'_mem⟩
  have hy'_prim : IsPrimitive (C.O j) y' := by
    intro k ⟨hk_pos, b, z, hkz⟩
    have hkz_coe : (y' : ℍ[ℚ, c₁, 0, c₃]) - ((b : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
        (k : ℚ) • (z : ℍ[ℚ, c₁, 0, c₃]) := by
      have h1 := congrArg Subtype.val hkz
      rw [AddSubgroupClass.coe_sub, MassFormula.Residue.coe_intCast, AddSubgroupClass.coe_zsmul,
        ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast] at h1
      exact h1
    have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hconj_z : g * (((-(b : ℚ) / (k : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) +
        ((ℓ : ℚ) / (k : ℚ)) • (y : ℍ[ℚ, c₁, 0, c₃])) * qinv g = (z : ℍ[ℚ, c₁, 0, c₃]) := by
      have h1 : (k : ℚ) • (g * (((-(b : ℚ) / (k : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) +
          ((ℓ : ℚ) / (k : ℚ)) • (y : ℍ[ℚ, c₁, 0, c₃])) * qinv g) =
          (y' : ℍ[ℚ, c₁, 0, c₃]) - ((b : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        rw [mul_add, add_mul, smul_add, QuaternionAlgebra.mul_coe_eq_smul, smul_mul_assoc,
          mul_qinv hg, smul_smul, ← QuaternionAlgebra.coe_mul_eq_smul, mul_one, mul_smul_comm,
          smul_mul_assoc, smul_smul]
        have hbk : (k : ℚ) * (-(b : ℚ) / (k : ℚ)) = -(b : ℚ) := by field_simp [hkq]
        have hℓk : (k : ℚ) * ((ℓ : ℚ) / (k : ℚ)) = (ℓ : ℚ) := by field_simp [hkq]
        rw [hbk, hℓk]
        simp only [y', mul_smul_comm, smul_mul_assoc]
        ext <;> simp; ring
      have h2 : (k : ℚ) • (g * (((-(b : ℚ) / (k : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) +
          ((ℓ : ℚ) / (k : ℚ)) • (y : ℍ[ℚ, c₁, 0, c₃])) * qinv g) =
          (k : ℚ) • (z : ℍ[ℚ, c₁, 0, c₃]) := h1.trans hkz_coe
      exact smul_right_injective (ℍ[ℚ, c₁, 0, c₃]) hkq h2
    have hmem_RO : ((-(b : ℚ) / (k : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) +
        ((ℓ : ℚ) / (k : ℚ)) • (y : ℍ[ℚ, c₁, 0, c₃]) ∈ rightOrder M_sub :=
      (hconj_iff _).mp (hconj_z.symm ▸ z.2)
    obtain ⟨_, ⟨n, hn⟩⟩ := hy_not_right _ _ hmem_RO
    have h1 : (ℓ : ℚ) = (ℓ : ℚ) * (n : ℚ) * (k : ℚ) := by
      have hℓk : (ℓ : ℚ) / (k : ℚ) = (ℓ : ℚ) * (n : ℚ) := by push_cast at hn; exact hn
      have := congrArg (· * (k : ℚ)) hℓk
      rwa [div_mul_cancel₀ _ hkq] at this
    have hnk : n * (k : ℤ) = 1 := by
      have hℓq : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
      have h2 : (n : ℚ) * (k : ℚ) = 1 := mul_left_cancel₀ hℓq (by linarith)
      exact_mod_cast h2
    have hk_unit : IsUnit (k : ℤ) := isUnit_iff_dvd_one.mpr ⟨n, by linarith⟩
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hk_unit
    exact hk_unit
  -- Finally, `conjAlgHom g hg φ (generator d) = a + f' • y' ∈ C.O j`, so its conductor is `f'`!
  have hgen'_eq : conjAlgHom g hg φ (generator d) =
      (((a : C.O j) + (f' : ℤ) • y' : C.O j) : ℍ[ℚ, c₁, 0, c₃]) := by
    have hx_eq : (x : ℍ[ℚ, c₁, 0, c₃]) = ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) +
        ((f' : ℚ) * (ℓ : ℚ)) • (y : ℍ[ℚ, c₁, 0, c₃]) := by
      have h1 := congrArg Subtype.val (eq_add_of_sub_eq hxy)
      rw [Subring.coe_add, AddSubgroupClass.coe_zsmul, MassFormula.Residue.coe_intCast,
        ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, Nat.cast_mul, mul_comm (ℓ : ℚ)] at h1
      rw [h1, add_comm]
    rw [conjAlgHom_apply]
    change g * (x : ℍ[ℚ, c₁, 0, c₃]) * qinv g = _
    rw [hx_eq, mul_add, add_mul, QuaternionAlgebra.mul_coe_eq_smul, smul_mul_assoc, mul_qinv hg,
      ← QuaternionAlgebra.coe_mul_eq_smul, mul_one, mul_smul_comm, smul_mul_assoc,
      Subring.coe_add, MassFormula.Residue.coe_intCast, AddSubgroupClass.coe_zsmul,
      ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
    congr 1
    simp only [y', mul_smul_comm, smul_mul_assoc, smul_smul]
  have hgen' : conjAlgHom g hg φ (generator d) ∈ C.O j := hgen'_eq ▸ ((a : C.O j) + (f' : ℤ) • y').2
  refine ⟨j, g, hg, hgen', ?_⟩
  have hsub : (⟨conjAlgHom g hg φ (generator d), hgen'⟩ : C.O j) - (a : C.O j) = (f' : ℤ) • y' := by
    apply Subtype.ext
    change conjAlgHom g hg φ (generator d) - ((a : C.O j) : ℍ[ℚ, c₁, 0, c₃]) =
      (((f' : ℤ) • y' : C.O j) : ℍ[ℚ, c₁, 0, c₃])
    rw [hgen'_eq, Subring.coe_add, add_sub_cancel_left]
  have hy'_neg : elemDisc y' < 0 := by
    have htr' := trdZ_nrdZ_apply_generator (classList_intOrder C j) hd_neg hd (conjAlgHom g hg φ) hgen'
    have hx'_disc : elemDisc (⟨conjAlgHom g hg φ (generator d), hgen'⟩ : C.O j) = d := by
      rw [elemDisc, htr'.1, htr'.2, Int.mul_ediv_cancel' hd4]; ring
    have hmul := elemDisc_eq_mul_sq (classList_intOrder C j) hsub
    rw [hx'_disc] at hmul
    have hf'2 : (0 : ℤ) < (f' : ℤ) ^ 2 := by positivity
    nlinarith
  exact elemConductor_eq_of_primitive (classList_intOrder C j) hf' hy'_prim hy'_neg hsub

/-- **Existence of an optimal embedding**: for `d < 0`, `¬ p² ∣ d`, and `jacobiSym d p ≠ 1`,
`EmbClass C hd` is nonempty. -/
theorem nonempty_embClass {d : ℤ} (hd_neg : d < 0) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (hnsq : ¬ (p : ℤ) ^ 2 ∣ d) (hjac : jacobiSym d p ≠ 1) :
    Nonempty (EmbClass C hd) := by
  obtain ⟨φ0⟩ := exists_algHom_of_classList C hd_neg hnsq hjac
  obtain ⟨i₀, g₀, hg₀, hgen₀⟩ := exists_emb_into_order C hd φ0
  -- Strong induction on the conductor `f = elemConductor (C.O i) ⟨φ (generator d), hgen⟩`
  suffices ∀ f : ℕ, 0 < f → ¬ p ∣ f →
      ∀ (i : Fin h) (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
        (hgen : φ (generator d) ∈ C.O i),
        elemConductor (C.O i) ⟨φ (generator d), hgen⟩ = f → Nonempty (EmbClass C hd) by
    set x₀ : C.O i₀ := ⟨conjAlgHom g₀ hg₀ φ0 (generator d), hgen₀⟩
    have hO₀ := classList_intOrder C i₀
    have htr_nr := trdZ_nrdZ_apply_generator hO₀ hd_neg hd (conjAlgHom g₀ hg₀ φ0) hgen₀
    have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
      obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
      rcases hq with rfl | rfl
      · exact ⟨4 * q ^ 2 - q, by ring⟩
      · exact ⟨4 * q ^ 2 + q, by ring⟩
    have hx₀_disc : elemDisc x₀ = d := by
      rw [elemDisc, htr_nr.1, htr_nr.2, Int.mul_ediv_cancel' hd4]; ring
    have hx₀_neg : elemDisc x₀ < 0 := hx₀_disc.symm ▸ hd_neg
    have hf_pos : 0 < elemConductor (C.O i₀) x₀ := elemConductor_pos hO₀ hx₀_neg
    have hf_sq : ((elemConductor (C.O i₀) x₀ : ℤ) ^ 2) ∣ d := by
      rw [← hx₀_disc]
      exact sq_dvd_elemDisc_of_isElemDiv hO₀ (isElemDiv_elemConductor hO₀ hx₀_neg)
    have hf_ndvd : ¬ p ∣ elemConductor (C.O i₀) x₀ := by
      intro hp_dvd
      exact hnsq ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp_dvd) 2).trans hf_sq)
    exact this (elemConductor (C.O i₀) x₀) hf_pos hf_ndvd i₀ (conjAlgHom g₀ hg₀ φ0) hgen₀ rfl
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
  intro hf_pos hf_ndvd i φ hgen hcond
  have hO := classList_intOrder C i
  set x : C.O i := ⟨φ (generator d), hgen⟩
  have htr_nr := trdZ_nrdZ_apply_generator hO hd_neg hd φ hgen
  have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
    rcases hq with rfl | rfl
    · exact ⟨4 * q ^ 2 - q, by ring⟩
    · exact ⟨4 * q ^ 2 + q, by ring⟩
  have hx_disc : elemDisc x = d := by
    rw [elemDisc, htr_nr.1, htr_nr.2, Int.mul_ediv_cancel' hd4]; ring
  have hx_neg : elemDisc x < 0 := hx_disc.symm ▸ hd_neg
  by_cases hf1 : f = 1
  · have hprim : IsPrimitive (C.O i) x := by
      intro k hk
      have hdvd := ((isElemDiv_iff_dvd_elemConductor hO hx_neg).mp hk).2
      rw [hcond, hf1] at hdvd
      exact Nat.dvd_one.mp hdvd
    have hopt : IsOptimalEmb (C.O i) d hd φ :=
      (isOptimalEmb_iff_primitive hO hd_neg hd φ).mpr ⟨hgen, hprim⟩
    exact ⟨mkEmbClass C hd i ⟨φ, hopt⟩⟩
  · obtain ⟨ℓ, hℓ_prime, hℓ_dvd⟩ := Nat.exists_prime_and_dvd hf1
    obtain ⟨f', rfl⟩ := hℓ_dvd
    have hf'_pos : 0 < f' := Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hf_pos; omega)
    have hℓ_ne_p : ℓ ≠ p := fun heq ↦ hf_ndvd (heq ▸ dvd_mul_right ℓ f')
    have hf'_ndvd : ¬ p ∣ f' := fun hdvd ↦ hf_ndvd (dvd_mul_of_dvd_right hdvd ℓ)
    have hf'_lt : f' < ℓ * f' := lt_mul_of_one_lt_left hf'_pos hℓ_prime.one_lt
    obtain ⟨j, g, hg, hgen', hcond'⟩ :=
      exists_conductor_div_prime C hd_neg hd hgen hℓ_prime hℓ_ne_p hf'_pos hcond
    exact ih f' hf'_lt hf'_pos hf'_ndvd j (conjAlgHom g hg φ) hgen' hcond'

end Existence

/-! ## Row-space Hermite normal form in `M₂(ZMod (ℓ^(v+1)))` -/

section MatrixLeftIdeal

/-- In `ZMod (ℓ ^ m)` (`ℓ` prime, `m ≥ 1`), an element is a unit iff `ℓ` does not divide its `.val`. -/
private lemma zmod_pow_isUnit_iff_not_dvd {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : 0 < m)
    (x : ZMod (ℓ ^ m)) : IsUnit x ↔ ¬ ℓ ∣ x.val := by
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm,
    Nat.coprime_pow_left_iff hm, hℓ.coprime_iff_not_dvd]

/-- Every ideal of `ZMod (ℓ ^ (v + 1))` containing `ℓ ^ v` is generated by `ℓ ^ b` for some `b ≤ v`. -/
private lemma ideal_zmod_pow_eq_span_pow {ℓ v : ℕ} (hℓ : ℓ.Prime)
    (I : Ideal (ZMod (ℓ ^ (v + 1)))) (hv : ((ℓ ^ v : ℕ) : ZMod (ℓ ^ (v + 1))) ∈ I) :
    ∃ b : ℕ, b ≤ v ∧ ∀ y : ZMod (ℓ ^ (v + 1)),
      y ∈ I ↔ ∃ c : ZMod (ℓ ^ (v + 1)), y = ((ℓ ^ b : ℕ) : ZMod (ℓ ^ (v + 1))) * c := by
  classical
  have hex : ∃ k : ℕ, ((ℓ ^ k : ℕ) : ZMod (ℓ ^ (v + 1))) ∈ I := ⟨v, hv⟩
  set b := Nat.find hex
  have hb_mem : ((ℓ ^ b : ℕ) : ZMod (ℓ ^ (v + 1))) ∈ I := Nat.find_spec hex
  have hb_le : b ≤ v := Nat.find_min' hex hv
  refine ⟨b, hb_le, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
  · by_cases hy0 : y = 0
    · exact ⟨0, by rw [hy0, mul_zero]⟩
    · have hval_ne : y.val ≠ 0 := by
        intro h0
        have : NeZero (ℓ ^ (v + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
        exact hy0 ((ZMod.val_eq_zero y).mp h0)
      obtain ⟨k, u, hu_ndvd, hval_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hval_ne ℓ hℓ.ne_one
      have hu_unit : IsUnit (u : ZMod (ℓ ^ (v + 1))) := by
        have : NeZero (ℓ ^ (v + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm,
          Nat.coprime_pow_left_iff (Nat.succ_pos v), hℓ.coprime_iff_not_dvd]
        exact hu_ndvd
      obtain ⟨uu, huu⟩ := hu_unit
      have hy_eq : y = ((ℓ ^ k : ℕ) : ZMod (ℓ ^ (v + 1))) * (uu : ZMod (ℓ ^ (v + 1))) := by
        have : NeZero (ℓ ^ (v + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
        have hnat : ((y.val : ℕ) : ZMod (ℓ ^ (v + 1))) = y := ZMod.natCast_zmod_val y
        rw [← hnat, hval_eq, Nat.cast_mul, huu]
      have hℓk_mem : ((ℓ ^ k : ℕ) : ZMod (ℓ ^ (v + 1))) ∈ I := by
        have h1 : ((ℓ ^ k : ℕ) : ZMod (ℓ ^ (v + 1))) =
            ((uu⁻¹ : (ZMod (ℓ ^ (v + 1)))ˣ) : ZMod (ℓ ^ (v + 1))) * y := by
          rw [hy_eq, ← mul_assoc, mul_comm ((uu⁻¹ : (ZMod (ℓ ^ (v + 1)))ˣ) : ZMod (ℓ ^ (v + 1))),
            mul_assoc, Units.inv_mul, mul_one]
        rw [h1]
        exact I.mul_mem_left _ hy
      have hbk : b ≤ k := Nat.find_min' hex hℓk_mem
      refine ⟨((ℓ ^ (k - b) : ℕ) : ZMod (ℓ ^ (v + 1))) * (uu : ZMod (ℓ ^ (v + 1))), ?_⟩
      rw [hy_eq, ← mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hbk]
  · rintro ⟨c, rfl⟩
    exact I.mul_mem_right c hb_mem

/-- **Row-space Hermite normal form for left ideals of `M₂(ZMod (ℓ^(v+1)))`**:
any left ideal `J` containing `ℓ^v • M₂` and not contained in `ℓ • M₂` can be conjugated by a
matrix `P ∈ GL₂(ZMod (ℓ^(v+1)))` to `{M | ∀ r, ℓ^b ∣ M r 1}` for some `b ≤ v`. -/
private lemma leftIdeal_matrix_normalForm {ℓ v : ℕ} (hℓ : ℓ.Prime)
    (J : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (v + 1)))))
    (hJ_left : ∀ A M, M ∈ J → A * M ∈ J)
    (hJ_pow : ∀ M, ((ℓ ^ v : ℕ) : ZMod (ℓ ^ (v + 1))) • M ∈ J)
    (hJ_prim : ∃ M₀ ∈ J, ¬ ∃ M₁, M₀ = (ℓ : ZMod (ℓ ^ (v + 1))) • M₁) :
    ∃ (P : (Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (v + 1))))ˣ) (b : ℕ), b ≤ v ∧
      ∀ M, M ∈ J ↔ ∀ r : Fin 2, ∃ c : ZMod (ℓ ^ (v + 1)),
        (P.1⁻¹ * M * P.1) r 1 = ((ℓ ^ b : ℕ) : ZMod (ℓ ^ (v + 1))) * c := by
  set R := ZMod (ℓ ^ (v + 1))
  have : NeZero (ℓ ^ (v + 1)) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  -- Row space `W` of `J`
  let W : Submodule R (Fin 2 → R) :=
    { carrier := {w | ∃ M ∈ J, M 0 = w}
      add_mem' := by rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩; exact ⟨A + B, J.add_mem hA hB, rfl⟩
      zero_mem' := ⟨0, J.zero_mem, rfl⟩
      smul_mem' := by
        rintro r _ ⟨M, hM, rfl⟩
        refine ⟨(r • (1 : Matrix (Fin 2) (Fin 2) R)) * M, hJ_left _ _ hM, ?_⟩
        ext c; simp }
  have hmem_J_iff_W : ∀ M : Matrix (Fin 2) (Fin 2) R, M ∈ J ↔ M 0 ∈ W ∧ M 1 ∈ W := fun M ↦ by
    constructor
    · intro hM
      refine ⟨⟨M, hM, rfl⟩, ⟨!![(0 : R), 1; 1, 0] * M, hJ_left _ _ hM, ?_⟩⟩
      ext c; fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rintro ⟨⟨A, hA, hA0⟩, ⟨B, hB, hB0⟩⟩
      have hM : M = !![(1 : R), 0; 0, 0] * A + !![(0 : R), 0; 1, 0] * B := by
        ext r c
        fin_cases r <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ← hA0, ← hB0]
      rw [hM]
      exact J.add_mem (hJ_left _ _ hA) (hJ_left _ _ hB)
  -- Find a primitive row `w₀ ∈ W` with a unit coordinate
  obtain ⟨M₀, hM₀, hM₀_np⟩ := hJ_prim
  have hex_entry : ∃ r c : Fin 2, IsUnit (M₀ r c) := by
    by_contra hno
    push Not at hno
    apply hM₀_np
    have hdvd : ∀ r c : Fin 2, ℓ ∣ (M₀ r c).val := fun r c ↦ by
      have h := (zmod_pow_isUnit_iff_not_dvd hℓ (Nat.succ_pos v) (M₀ r c)).not.mp (hno r c)
      push Not at h
      exact h
    refine ⟨Matrix.of (fun r c ↦ (((M₀ r c).val / ℓ : ℕ) : R)), ?_⟩
    ext r c
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← Nat.cast_mul,
      Nat.mul_div_cancel' (hdvd r c), ZMod.natCast_zmod_val]
  obtain ⟨r₀, c₀, hunit⟩ := hex_entry
  set w₀ : Fin 2 → R := M₀ r₀
  have hw₀ : w₀ ∈ W := by
    fin_cases r₀
    · exact (hmem_J_iff_W M₀).mp hM₀ |>.1
    · exact (hmem_J_iff_W M₀).mp hM₀ |>.2
  -- Build `Q ∈ GL₂(R)` with first row `w₀`
  have hexQ : ∃ Q : (Matrix (Fin 2) (Fin 2) R)ˣ, Q.1 0 = w₀ := by
    fin_cases c₀
    · obtain ⟨u, hu⟩ := hunit
      have hu0 : (u : R) = w₀ 0 := hu
      let ui : R := ((u⁻¹ : Rˣ) : R)
      have hui1 : (u : R) * ui = 1 := Units.mul_inv u
      have hui2 : ui * (u : R) = 1 := Units.inv_mul u
      let Q : Matrix (Fin 2) (Fin 2) R := !![w₀ 0, w₀ 1; 0, 1]
      let Qinv : Matrix (Fin 2) (Fin 2) R := !![ui, -ui * w₀ 1; 0, 1]
      have hQQ : Q * Qinv = 1 := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two, ← hu0, hui1]
        · rw [← mul_assoc, hui1, one_mul]; ring
      have hQQ' : Qinv * Q = 1 := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two, ← hu0, hui2]
      exact ⟨⟨Q, Qinv, hQQ, hQQ'⟩, by ext c; fin_cases c <;> rfl⟩
    · obtain ⟨u, hu⟩ := hunit
      have hu1 : (u : R) = w₀ 1 := hu
      let ui : R := ((u⁻¹ : Rˣ) : R)
      have hui1 : (u : R) * ui = 1 := Units.mul_inv u
      have hui2 : ui * (u : R) = 1 := Units.inv_mul u
      let Q : Matrix (Fin 2) (Fin 2) R := !![w₀ 0, w₀ 1; 1, 0]
      let Qinv : Matrix (Fin 2) (Fin 2) R := !![0, 1; ui, -ui * w₀ 0]
      have hQQ : Q * Qinv = 1 := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two, ← hu1, hui1]
        · rw [← mul_assoc, hui1, one_mul]; ring
      have hQQ' : Qinv * Q = 1 := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two, ← hu1, hui2]
      exact ⟨⟨Q, Qinv, hQQ, hQQ'⟩, by ext c; fin_cases c <;> rfl⟩
  obtain ⟨Q, hQ0⟩ := hexQ
  set P : (Matrix (Fin 2) (Fin 2) R)ˣ := Q⁻¹
  have hQinv : Q.1 * P.1 = 1 := Units.mul_inv Q
  -- Consider the ideal `I := {y : R | ![0, y] ᵥ* Q.1 ∈ W}`
  let I : Ideal R :=
    { carrier := {y : R | (![0, y] ᵥ* Q.1) ∈ W}
      add_mem' := fun {a b} ha hb ↦ by
        have h : ![(0 : R), a + b] = ![0, a] + ![0, b] := by ext c; fin_cases c <;> simp
        change (![(0 : R), a + b] ᵥ* Q.1) ∈ W
        rw [h, Matrix.add_vecMul]
        exact W.add_mem ha hb
      zero_mem' := by
        have h : ![(0 : R), 0] = 0 := by ext c; fin_cases c <;> simp
        change (![(0 : R), 0] ᵥ* Q.1) ∈ W
        rw [h, Matrix.zero_vecMul]
        exact W.zero_mem
      smul_mem' := fun r x hx ↦ by
        have h : ![(0 : R), r * x] = r • ![0, x] := by ext c; fin_cases c <;> simp
        change (![(0 : R), r * x] ᵥ* Q.1) ∈ W
        rw [h, Matrix.smul_vecMul]
        exact W.smul_mem r hx }
  have hv_mem_I : ((ℓ ^ v : ℕ) : R) ∈ I := by
    change (![0, ((ℓ ^ v : ℕ) : R)] ᵥ* Q.1) ∈ W
    have hM : ((ℓ ^ v : ℕ) : R) • (!![(0 : R), 1; 0, 0] * Q.1) ∈ J := hJ_pow _
    refine ⟨_, hM, ?_⟩
    ext c; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  obtain ⟨b, hb_le, hb_iff⟩ := ideal_zmod_pow_eq_span_pow hℓ I hv_mem_I
  have h10_mem : ![(1 : R), 0] ᵥ* Q.1 ∈ W := by
    have heq : ![(1 : R), 0] ᵥ* Q.1 = w₀ := by
      ext c; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hQ0]
    rw [heq]; exact hw₀
  have hW_iff : ∀ w : Fin 2 → R, w ∈ W ↔ (w ᵥ* P.1) 1 ∈ I := fun w ↦ by
    set u := w ᵥ* P.1
    have hwu : u ᵥ* Q.1 = w := by
      simp only [u, Matrix.vecMul_vecMul]
      have hPQ : P.1 * Q.1 = 1 := Units.inv_mul Q
      rw [hPQ, Matrix.vecMul_one]
    have hu_split : u = u 0 • ![(1 : R), 0] + ![0, u 1] := by
      ext c; fin_cases c <;> simp
    constructor
    · intro hw
      change (![0, u 1] ᵥ* Q.1) ∈ W
      have hw_split : w = u 0 • (![(1 : R), 0] ᵥ* Q.1) + ![0, u 1] ᵥ* Q.1 := by
        calc w = u ᵥ* Q.1 := hwu.symm
          _ = (u 0 • ![(1 : R), 0] + ![0, u 1]) ᵥ* Q.1 := by rw [← hu_split]
          _ = u 0 • (![(1 : R), 0] ᵥ* Q.1) + ![0, u 1] ᵥ* Q.1 := by
              rw [Matrix.add_vecMul, Matrix.smul_vecMul]
      have hsub : ![0, u 1] ᵥ* Q.1 = w - u 0 • (![(1 : R), 0] ᵥ* Q.1) :=
        eq_sub_of_add_eq' hw_split.symm
      rw [hsub]
      exact W.sub_mem hw (W.smul_mem (u 0) h10_mem)
    · intro hu1
      rw [← hwu, hu_split, Matrix.add_vecMul, Matrix.smul_vecMul]
      exact W.add_mem (W.smul_mem (u 0) h10_mem) hu1
  refine ⟨P, b, hb_le, fun M ↦ ?_⟩
  have hPinv : (P.1⁻¹ : Matrix (Fin 2) (Fin 2) R) = Q.1 := by
    have hdet : IsUnit P.1.det := Matrix.isUnit_iff_isUnit_det _ |>.mp P.isUnit
    have h1 : P.1⁻¹ * P.1 = 1 := Matrix.nonsing_inv_mul P.1 hdet
    have h2 : Q.1 * P.1 = 1 := hQinv
    have h3 : (P.1⁻¹ * P.1) * Q.1 = (Q.1 * P.1) * Q.1 := by rw [h1, h2]
    have hPQ : P.1 * Q.1 = 1 := Units.inv_mul Q
    simpa only [Matrix.mul_assoc, hPQ, Matrix.mul_one] using h3
  have hJ_conj : M ∈ J ↔ Q.1 * M ∈ J :=
    ⟨fun hM ↦ hJ_left Q.1 M hM, fun hQM ↦ by
      have h1 := hJ_left P.1 (Q.1 * M) hQM
      rwa [← Matrix.mul_assoc, Units.inv_mul Q, Matrix.one_mul] at h1⟩
  rw [hPinv, hJ_conj, hmem_J_iff_W]
  have hrow : ∀ r : Fin 2, ((Q.1 * M) r ᵥ* P.1) 1 = (Q.1 * M * P.1) r 1 := fun r ↦ by
    simp [Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
  constructor
  · rintro ⟨h0, h1⟩ r
    fin_cases r
    · exact (hb_iff _).mp (by dsimp; rw [← hrow 0]; exact (hW_iff _).mp h0)
    · exact (hb_iff _).mp (by dsimp; rw [← hrow 1]; exact (hW_iff _).mp h1)
  · intro hall
    exact ⟨(hW_iff _).mpr (by rw [hrow 0]; exact (hb_iff _).mpr (hall 0)),
           (hW_iff _).mpr (by rw [hrow 1]; exact (hb_iff _).mpr (hall 1))⟩

end MatrixLeftIdeal

/-! ## Prime-to-`p` transitivity and full transitivity up to `alAct` -/

section Transitivity

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)
variable {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]

/-- Cancellation of `ℓ^b` modulo `ℓ^(v+1)` gives congruence modulo `ℓ` (for `b ≤ v`). -/
private lemma zmod_cancel_pow_mod_prime {ℓ v b : ℕ} (hℓ : ℓ.Prime) (hb : b ≤ v)
    {x y : ℤ}
    (heq : ((ℓ ^ b : ℕ) : ZMod (ℓ ^ (v + 1))) * (x : ZMod (ℓ ^ (v + 1))) =
           ((ℓ ^ b : ℕ) : ZMod (ℓ ^ (v + 1))) * (y : ZMod (ℓ ^ (v + 1)))) :
    (ℓ : ℤ) ∣ x - y := by
  have hsub : (((ℓ ^ b : ℤ) * (x - y) : ℤ) : ZMod (ℓ ^ (v + 1))) = 0 := by
    push_cast
    rw [mul_sub, sub_eq_zero]
    simpa [Nat.cast_pow] using heq
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  have hpow : (ℓ : ℤ) ^ (v + 1) = (ℓ : ℤ) ^ b * (ℓ : ℤ) ^ (v + 1 - b) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hcast : ((ℓ ^ (v + 1) : ℕ) : ℤ) = (ℓ : ℤ) ^ b * (ℓ : ℤ) ^ (v + 1 - b) := by
    push_cast; exact hpow
  rw [hcast] at hsub
  have hpos : (ℓ : ℤ) ^ b ≠ 0 := pow_ne_zero b (Int.natCast_ne_zero.mpr hℓ.ne_zero)
  have hdvd : (ℓ : ℤ) ^ (v + 1 - b) ∣ x - y := by
    obtain ⟨t, ht⟩ := hsub
    exact ⟨t, mul_left_cancel₀ hpos (by linarith)⟩
  have h1 : (ℓ : ℤ) ∣ (ℓ : ℤ) ^ (v + 1 - b) := dvd_pow_self (ℓ : ℤ) (by omega)
  exact h1.trans hdvd

/-- Similarity invariance of matrix trace and determinant for a unit `P ∈ GL₂(R)`. -/
private lemma trace_conj_unit {R : Type*} [CommRing R] (P : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (A : Matrix (Fin 2) (Fin 2) R) : (P.1⁻¹ * A * P.1).trace = A.trace := by
  have hP : P.1⁻¹ = (P⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ).1 := by
    have hdet : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    have h1 := Matrix.nonsing_inv_mul P.1 hdet
    calc P.1⁻¹ = P.1⁻¹ * (P.1 * (P⁻¹).1) := by rw [Units.mul_inv, Matrix.mul_one]
      _ = (P.1⁻¹ * P.1) * (P⁻¹).1 := by rw [Matrix.mul_assoc]
      _ = (P⁻¹).1 := by rw [h1, Matrix.one_mul]
  rw [hP, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

private lemma det_conj_unit {R : Type*} [CommRing R] (P : (Matrix (Fin 2) (Fin 2) R)ˣ)
    (A : Matrix (Fin 2) (Fin 2) R) : (P.1⁻¹ * A * P.1).det = A.det := by
  have hP : P.1⁻¹ = (P⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ).1 := by
    have hdet : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    have h1 := Matrix.nonsing_inv_mul P.1 hdet
    calc P.1⁻¹ = P.1⁻¹ * (P.1 * (P⁻¹).1) := by rw [Units.mul_inv, Matrix.mul_one]
      _ = (P.1⁻¹ * P.1) * (P⁻¹).1 := by rw [Matrix.mul_assoc]
      _ = (P⁻¹).1 := by rw [h1, Matrix.one_mul]
  rw [hP, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, Units.inv_mul,
    Matrix.det_one, one_mul]

private lemma mat_mul_alphaBar {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (k c₀ c₁' u a10 δ : R) (hc₀ : M 0 1 = k * c₀) (hc₁' : M 1 1 = k * c₁') :
    M * !![0, -(k * u); -a10, δ] =
      k • !![-c₀ * a10, -(M 0 0) * u + c₀ * δ;
             -c₁' * a10, -(M 1 0) * u + c₁' * δ] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc₀, hc₁'] <;> ring

private lemma mat_mul_alpha_div {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (ℓ lb lb1 c₀ c₁' u' a10 δ : R)
    (hpow : ℓ * lb1 = lb) (hc₀ : M 0 1 = lb * c₀) (hc₁' : M 1 1 = lb * c₁') :
    M * !![ℓ * δ, lb * (ℓ * u'); a10, 0] =
      ℓ • !![M 0 0 * δ + lb1 * c₀ * a10, lb * (M 0 0 * u');
             M 1 0 * δ + lb1 * c₁' * a10, lb * (M 1 0 * u')] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc₀, hc₁']
  · rw [← hpow]; ring
  · ring
  · rw [← hpow]; ring
  · ring

/-- Integral `O_d`-ideal `{a ∈ O_d | I_i · φ(a) ⊆ L}` used in prime-to-`p` transitivity. -/
private def transIdealA (i : Fin h) (φ : OptEmb (C.O i) d hd) (L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]) :
    Ideal (QuadraticOrder.numberFieldOrder d hd).toSubalgebra where
  carrier := {a | ∀ y ∈ C.I i, y * φ.1 (a : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ L}
  add_mem' ha hb y hy := by
    rw [Subalgebra.coe_add, map_add, mul_add]; exact L.add_mem (ha y hy) (hb y hy)
  zero_mem' _ _ := by
    rw [Subalgebra.coe_zero, map_zero, mul_zero]; exact L.zero_mem
  smul_mem' r a ha y hy := by
    rw [smul_eq_mul, Subalgebra.coe_mul, map_mul, ← mul_assoc]
    exact ha (y * φ.1 r) (C.right_mul i y hy _ ((φ.2 _).mpr r.2))

/-- Integral `O_d`-ideal `{b ∈ O_d | L · φ(b) ⊆ N · I_i}` used in prime-to-`p` transitivity. -/
private def transIdealB (i : Fin h) (φ : OptEmb (C.O i) d hd) (L : AddSubgroup ℍ[ℚ, c₁, 0, c₃])
    (N : ℕ) : Ideal (QuadraticOrder.numberFieldOrder d hd).toSubalgebra where
  carrier := {b | ∀ w ∈ L, w * φ.1 (b : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ rmul (C.I i) (N : ℚ)}
  add_mem' ha hb w hw := by
    rw [Subalgebra.coe_add, map_add, mul_add]
    exact (rmul (C.I i) (N : ℚ)).add_mem (ha w hw) (hb w hw)
  zero_mem' _ _ := by
    rw [Subalgebra.coe_zero, map_zero, mul_zero]; exact (rmul _ _).zero_mem
  smul_mem' r b hb w hw := by
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_comm (r : QuadraticAlgebra ℚ (d : ℚ) 0),
      map_mul, ← mul_assoc]
    have h1 := hb w hw
    obtain ⟨y, hy, hyN⟩ := mem_rmul.mp h1
    refine mem_rmul.mpr ⟨y * φ.1 r, C.right_mul i y hy _ ((φ.2 _).mpr r.2), ?_⟩
    have hcomm : ((N : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 r = φ.1 r * ((N : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
    rw [← hyN, mul_assoc, ← hcomm, ← mul_assoc]

/-- Local `b ≥ 1` branch of prime-to-`p` transitivity: given a ring hom `ρ : C.O i →+* M₂(ZMod (ℓ^(v+1)))`
putting `M_ℓ = leftIdealOfSub C i L_ℓ` into upper-triangular column form mod `ℓ^b` (`1 ≤ b ≤ v`),
produces `m : ℤ` with `m * N ∈ transIdealA * transIdealB` and `¬ ℓ ∣ m`. -/
private lemma exists_local_not_dvd_of_b_pos (hd_neg : d < 0) (i : Fin h)
    (φ : OptEmb (C.O i) d hd) {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    {N ℓ v N' b : ℕ} (hℓ_prime : ℓ.Prime) (hN'_ndvd : ¬ ℓ ∣ N') (hN_eq : N = ℓ ^ v * N')
    (hb_pos : 0 < b) (hb_le : b ≤ v)
    (hN_in_𝔟 : (N : (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) ∈ transIdealB C hd i φ L N)
    {L_ℓ : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hL_ℓ_def : L_ℓ = L ⊔ rmul (C.I i) ((ℓ ^ v : ℕ) : ℚ))
    (hL_ℓ_left : ∀ o ∈ C.O 0, ∀ w ∈ L_ℓ, o * w ∈ L_ℓ)
    (hL_ℓ_le : L_ℓ ≤ C.I i)
    (hN'_L_ℓ_le : ∀ w ∈ L_ℓ, w * ((N' : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ L)
    (hL_ℓ_opt : ∀ z : QuadraticAlgebra ℚ (d : ℚ) 0, φ.1 z ∈ rightOrder L_ℓ ↔ z ∈ toSubalgebra d hd)
    (ρ : C.O i →+* Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (v + 1))))
    (hρ_surj : Function.Surjective ρ)
    (hρ_ker : ∀ o : C.O i, ρ o = 0 ↔ ∃ z : C.O i, o = (ℓ ^ (v + 1)) • z)
    (hρ_nsmul : ∀ (k : ℕ) (o : C.O i), ρ (k • o) = (k : ZMod (ℓ ^ (v + 1))) • ρ o)
    (hρ_tr : ∀ o : C.O i, (ρ o).trace = (trdZ o : ZMod (ℓ ^ (v + 1))))
    (hρ_det : ∀ o : C.O i, (ρ o).det = (nrdZ o : ZMod (ℓ ^ (v + 1))))
    (hM_ℓ_iff : ∀ o : C.O i, (o : ℍ[ℚ, c₁, 0, c₃]) ∈ leftIdealOfSub C i L_ℓ ↔
      ∀ r : Fin 2, ∃ c : ZMod (ℓ ^ (v + 1)), ρ o r 1 = ((ℓ ^ b : ℕ) : ZMod (ℓ ^ (v + 1))) * c) :
    ∃ m : ℤ, ((m * (N : ℤ) : ℤ) : (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) ∈
        transIdealA C hd i φ L * transIdealB C hd i φ L N ∧ ¬ (ℓ : ℤ) ∣ m := by
  set O_d := (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
  set 𝔞_I := transIdealA C hd i φ L
  set 𝔟_I := transIdealB C hd i φ L N
  set M_ℓ := leftIdealOfSub C i L_ℓ
  set R := ZMod (ℓ ^ (v + 1))
  have : NeZero (ℓ ^ (v + 1)) := ⟨pow_ne_zero _ hℓ_prime.ne_zero⟩
  have hO := classList_intOrder C i
  have hM_ℓ_RO : rightOrder M_ℓ = rightOrder L_ℓ :=
    rightOrder_leftIdealOfSub C i hL_ℓ_left hL_ℓ_le
  have hgen_O : φ.1 (generator d) ∈ C.O i :=
    (φ.2 _).mpr ((mem_toSubalgebra_iff d hd _).mpr ⟨0, 1, by simp⟩)
  set x₀ : C.O i := ⟨φ.1 (generator d), hgen_O⟩
  set A := ρ x₀
  have htr_nr := trdZ_nrdZ_apply_generator hO hd_neg hd φ.1 hgen_O
  have htrA : A 0 0 + A 1 1 = (d : R) := by
    have htr_eq : A.trace = A 0 0 + A 1 1 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [← htr_eq, hρ_tr x₀, htr_nr.1]
  have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = (((d ^ 2 - d) / 4 : ℤ) : R) := by
    have hdet_eq : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      simp [Matrix.det_fin_two]
    rw [← hdet_eq, hρ_det x₀, htr_nr.2]
  obtain ⟨e₀₀, he₀₀⟩ := hρ_surj !![(1 : R), 0; 0, 0]
  have he₀₀_mem : (e₀₀ : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ :=
    (hM_ℓ_iff e₀₀).mpr (fun r ↦ ⟨0, by fin_cases r <;> simp [he₀₀]⟩)
  have hx₀_RO : (x₀ : ℍ[ℚ, c₁, 0, c₃]) ∈ rightOrder M_ℓ := by
    rw [hM_ℓ_RO]
    exact (hL_ℓ_opt (generator d)).mpr ((mem_toSubalgebra_iff d hd _).mpr ⟨0, 1, by simp⟩)
  have heA_mem : ((e₀₀ * x₀ : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ := by
    rw [Subring.coe_mul]; exact hx₀_RO _ he₀₀_mem
  obtain ⟨u, hu⟩ := (hM_ℓ_iff (e₀₀ * x₀)).mp heA_mem 0
  have hA01 : A 0 1 = ((ℓ ^ b : ℕ) : R) * u := by
    have h1 : ρ (e₀₀ * x₀) 0 1 = A 0 1 := by
      rw [map_mul, he₀₀]; simp [Matrix.mul_apply, Fin.sum_univ_two, A]
    rw [← h1]; exact hu
  set t : ℤ := ((A 1 1).val : ℤ)
  have ht_cast : (t : R) = A 1 1 := by
    change (((A 1 1).val : ℤ) : R) = A 1 1
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hd_sub_t : ((d - t : ℤ) : R) = A 0 0 := by
    push_cast; rw [ht_cast, ← htrA]; ring
  have hgen_Od : generator d ∈ O_d := (mem_toSubalgebra_iff d hd _).mpr ⟨0, 1, by simp⟩
  have hcoe_int : ∀ z : ℤ, ((z : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) =
      (z : QuadraticAlgebra ℚ (d : ℚ) 0) := fun z ↦ map_intCast O_d.val z
  have hcoe_nat_φ : ∀ n : ℕ, φ.1 ((n : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) =
      ((n : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := fun n ↦ by
    change φ.1 (O_d.val (n : O_d)) = _
    rw [map_natCast, map_natCast]; ext <;> simp
  set α : O_d := ⟨generator d, hgen_Od⟩ - (t : O_d)
  set αbar : O_d := ((d - t : ℤ) : O_d) - ⟨generator d, hgen_Od⟩
  have hα_add : α + αbar = ((d - 2 * t : ℤ) : O_d) := by
    apply Subtype.ext
    change (generator d - ((t : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0)) +
        ((((d - t : ℤ) : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) - generator d) =
        (((d - 2 * t : ℤ) : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0)
    rw [hcoe_int, hcoe_int, hcoe_int]
    push_cast; ring
  set Nα : ℤ := t ^ 2 - d * t + (d ^ 2 - d) / 4
  have hα_mul : α * αbar = (Nα : O_d) := by
    have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
      obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
      rcases hq with rfl | rfl
      · exact ⟨4 * q ^ 2 - q, by ring⟩
      · exact ⟨4 * q ^ 2 + q, by ring⟩
    have hd4q : (4 : ℚ) * (((d ^ 2 - d) / 4 : ℤ) : ℚ) = (d : ℚ) ^ 2 - (d : ℚ) := by
      exact_mod_cast Int.mul_ediv_cancel' hd4
    apply Subtype.ext
    change (generator d - ((t : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0)) *
        ((((d - t : ℤ) : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) - generator d) =
        ((Nα : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0)
    rw [hcoe_int, hcoe_int, hcoe_int]
    have hre_int : ∀ z : ℤ, ((z : QuadraticAlgebra ℚ (d : ℚ) 0)).re = (z : ℚ) := fun z ↦ by simp
    have him_int : ∀ z : ℤ, ((z : QuadraticAlgebra ℚ (d : ℚ) 0)).im = 0 := fun z ↦ by simp
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        hre_int, him_int, generator_re, generator_im]
      simp only [Nα]
      push_cast
      linear_combination -hd4q / 4
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
        hre_int, him_int, generator_re, generator_im]
      push_cast
      ring
  have hφα_coe : φ.1 (α : QuadraticAlgebra ℚ (d : ℚ) 0) =
      ((x₀ - (t : C.O i) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
    change φ.1 (generator d - ((t : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0)) = _
    rw [hcoe_int, map_sub, map_intCast, AddSubgroupClass.coe_sub, MassFormula.Residue.coe_intCast]
    have h1 : ((t : ℤ) : ℍ[ℚ, c₁, 0, c₃]) = ((t : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by ext <;> simp
    rw [h1]
  have hρα : ρ (x₀ - (t : C.O i)) = !![A 0 0 - A 1 1, ((ℓ ^ b : ℕ) : R) * u; A 1 0, 0] := by
    rw [map_sub, map_intCast, intCast_matrix_eq_smul_one, ht_cast]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [A, hA01]
  have hφα_in_M : ((x₀ - (t : C.O i) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ :=
    (hM_ℓ_iff _).mpr fun r ↦ by
      fin_cases r
      · exact ⟨u, by simp [hρα]⟩
      · exact ⟨0, by simp [hρα]⟩
  have hN'α_in_𝔞 : (N' : O_d) * α ∈ 𝔞_I := fun y hy ↦ by
    rw [Subalgebra.coe_mul, mul_comm ((N' : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0),
      map_mul, hcoe_nat_φ N', ← mul_assoc]
    exact hN'_L_ℓ_le _ (hφα_coe ▸ hφα_in_M.2 y hy)
  have hN'ℓb_in_𝔞 : ((N' * ℓ ^ b : ℕ) : O_d) ∈ 𝔞_I := fun y hy ↦ by
    rw [hcoe_nat_φ (N' * ℓ ^ b), Nat.cast_mul, mul_comm (N' : ℚ), QuaternionAlgebra.coe_mul,
      ← mul_assoc]
    have hℓb_M : (((ℓ ^ b : ℕ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ :=
      (hM_ℓ_iff _).mpr fun r ↦ by
        have hρ_nat : ρ ((ℓ ^ b : ℕ) : C.O i) = ((ℓ ^ b : ℕ) : R) • 1 := by
          rw [map_natCast, Nat.cast_smul_eq_nsmul, nsmul_one]
        rw [hρ_nat]
        fin_cases r
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    have hℓb_coe : (((ℓ ^ b : ℕ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) =
        (((ℓ ^ b : ℕ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      change (C.O i).subtype ((ℓ ^ b : ℕ) : C.O i) = _
      rw [map_natCast, ← map_natCast (algebraMap ℚ ℍ[ℚ, c₁, 0, c₃]) (ℓ ^ b)]
      rfl
    have h1 : y * (((ℓ ^ b : ℕ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ L_ℓ := by
      rw [← hℓb_coe]; exact hℓb_M.2 y hy
    exact hN'_L_ℓ_le _ h1
  have hφαbar_coe : φ.1 (αbar : QuadraticAlgebra ℚ (d : ℚ) 0) =
      ((((d - t : ℤ) : C.O i) - x₀ : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
    change φ.1 ((((d - t : ℤ) : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) - generator d) = _
    rw [hcoe_int, map_sub, map_intCast, AddSubgroupClass.coe_sub, MassFormula.Residue.coe_intCast]
    have h1 : (((d - t : ℤ) : ℤ) : ℍ[ℚ, c₁, 0, c₃]) = (((d - t : ℤ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      ext <;> simp
    rw [h1]
  have hραbar : ρ (((d - t : ℤ) : C.O i) - x₀) =
      !![0, -(((ℓ ^ b : ℕ) : R) * u); -A 1 0, A 0 0 - A 1 1] := by
    rw [map_sub, map_intCast, intCast_matrix_eq_smul_one, hd_sub_t]
    ext r s
    fin_cases r <;> fin_cases s <;> simp [A, hA01]
  have hM_αbar_le : ∀ m ∈ M_ℓ, m * φ.1 (αbar : QuadraticAlgebra ℚ (d : ℚ) 0) ∈
      rmul (C.O i).toAddSubgroup ((ℓ ^ b : ℕ) : ℚ) := by
    intro m hm
    set mo : C.O i := ⟨m, hm.1⟩
    set M := ρ mo
    obtain ⟨c₀, hc₀⟩ := (hM_ℓ_iff mo).mp hm 0
    obtain ⟨c₁', hc₁'⟩ := (hM_ℓ_iff mo).mp hm 1
    change M 0 1 = ((ℓ ^ b : ℕ) : R) * c₀ at hc₀
    change M 1 1 = ((ℓ ^ b : ℕ) : R) * c₁' at hc₁'
    let B : Matrix (Fin 2) (Fin 2) R :=
      !![-c₀ * A 1 0, -(M 0 0) * u + c₀ * (A 0 0 - A 1 1);
         -c₁' * A 1 0, -(M 1 0) * u + c₁' * (A 0 0 - A 1 1)]
    have hprod_mat : ρ (mo * (((d - t : ℤ) : C.O i) - x₀)) = ((ℓ ^ b : ℕ) : R) • B := by
      rw [map_mul, hραbar]
      exact mat_mul_alphaBar M ((ℓ ^ b : ℕ) : R) c₀ c₁' u (A 1 0) (A 0 0 - A 1 1) hc₀ hc₁'
    obtain ⟨oB, hoB⟩ := hρ_surj B
    have hsub0 : ρ (mo * (((d - t : ℤ) : C.O i) - x₀) - (ℓ ^ b) • oB) = 0 := by
      rw [map_sub, hρ_nsmul, hoB, hprod_mat, sub_self]
    obtain ⟨oz, hoz⟩ := (hρ_ker _).mp hsub0
    have heq : mo * (((d - t : ℤ) : C.O i) - x₀) =
        (ℓ ^ b) • (oB + (ℓ ^ (v + 1 - b)) • oz) := by
      have h1 := eq_add_of_sub_eq' hoz
      rw [h1, show ℓ ^ (v + 1) = ℓ ^ (v + 1 - b) * ℓ ^ b by
        rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_nsmul, ← smul_add]
    refine mem_rmul.mpr ⟨((oB + (ℓ ^ (v + 1 - b)) • oz : C.O i) : ℍ[ℚ, c₁, 0, c₃]),
      (oB + (ℓ ^ (v + 1 - b)) • oz).2, ?_⟩
    have hcoe := congrArg Subtype.val heq
    rw [Subring.coe_mul, ← hφαbar_coe, AddSubgroupClass.coe_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, ← QuaternionAlgebra.mul_coe_eq_smul] at hcoe
    exact hcoe.symm
  have hN'αbar_in_𝔟 : ((N' * ℓ ^ (v - b) : ℕ) : O_d) * αbar ∈ 𝔟_I := by
    intro w hw
    have hw_L_ℓ : w ∈ L_ℓ := hL_ℓ_def ▸ AddSubgroup.mem_sup_left hw
    rw [← mulSubgroup_I_leftIdealOfSub C i hL_ℓ_left hL_ℓ_le] at hw_L_ℓ
    have hw_αbar : w * φ.1 (αbar : QuadraticAlgebra ℚ (d : ℚ) 0) ∈
        rmul (C.I i) ((ℓ ^ b : ℕ) : ℚ) := by
      refine AddSubgroup.closure_induction
        (p := fun w _ ↦ w * φ.1 (αbar : QuadraticAlgebra ℚ (d : ℚ) 0) ∈
          rmul (C.I i) ((ℓ ^ b : ℕ) : ℚ)) ?_ ?_ ?_ ?_ hw_L_ℓ
      · rintro _ ⟨y, hy, m, hm, rfl⟩
        obtain ⟨o', ho', hm_eq⟩ := mem_rmul.mp (hM_αbar_le m hm)
        rw [mul_assoc, ← hm_eq, ← mul_assoc]
        exact mul_mem_rmul (C.right_mul i y hy o' ho') _
      · rw [zero_mul]; exact (rmul _ _).zero_mem
      · intro a b' _ _ ha hb; rw [add_mul]; exact (rmul _ _).add_mem ha hb
      · intro a _ ha; rw [neg_mul]; exact (rmul _ _).neg_mem ha
    obtain ⟨y', hy', hy'_eq⟩ := mem_rmul.mp hw_αbar
    rw [Subalgebra.coe_mul, mul_comm, map_mul, hcoe_nat_φ (N' * ℓ ^ (v - b)), ← mul_assoc,
      ← hy'_eq, mul_assoc, ← QuaternionAlgebra.coe_mul, ← Nat.cast_mul]
    have hprod_N : ℓ ^ b * (N' * ℓ ^ (v - b)) = N := by
      rw [hN_eq, mul_comm N' (ℓ ^ (v - b)), ← mul_assoc, ← pow_add, Nat.add_sub_of_le hb_le]
    rw [hprod_N]
    exact mul_mem_rmul hy' (N : ℚ)
  have hm2_in : (((N' : ℤ) * (d - 2 * t) * (N : ℤ) : ℤ) : O_d) ∈ 𝔞_I * 𝔟_I := by
    have hsum_eq : (((N' : ℤ) * (d - 2 * t) * (N : ℤ) : ℤ) : O_d) =
        ((N' : O_d) * α) * (N : O_d) +
        ((N' * ℓ ^ b : ℕ) : O_d) * (((N' * ℓ ^ (v - b) : ℕ) : O_d) * αbar) := by
      have hpow : ℓ ^ b * ℓ ^ (v - b) = ℓ ^ v := by rw [← pow_add, Nat.add_sub_of_le hb_le]
      have hN_cast : (N : O_d) = ((ℓ ^ b : ℕ) : O_d) * ((ℓ ^ (v - b) : ℕ) : O_d) * (N' : O_d) := by
        rw [hN_eq, ← hpow]; push_cast; ring
      have h1 : ((N' * ℓ ^ b : ℕ) : O_d) * (((N' * ℓ ^ (v - b) : ℕ) : O_d) * αbar) =
          ((N' : O_d) * αbar) * (N : O_d) := by
        rw [hN_cast]; push_cast; ring
      rw [h1, ← add_mul, ← mul_add, hα_add]
      push_cast; ring
    rw [hsum_eq]
    exact (𝔞_I * 𝔟_I).add_mem (Ideal.mul_mem_mul hN'α_in_𝔞 hN_in_𝔟)
      (Ideal.mul_mem_mul hN'ℓb_in_𝔞 hN'αbar_in_𝔟)
  have hNα_mod : (Nα : R) = -(((ℓ ^ b : ℕ) : R) * u * A 1 0) := by
    have h1 : (Nα : R) = (t : R) ^ 2 - (d : R) * (t : R) + (((d ^ 2 - d) / 4 : ℤ) : R) := by
      simp only [Nα, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_mul]
    rw [h1, ht_cast, ← htrA, ← hdetA, hA01]
    ring
  have hℓb_dvd_Nα : ((ℓ ^ b : ℕ) : ℤ) ∣ Nα := by
    have h0 : (Nα : ZMod (ℓ ^ b)) = 0 := by
      have hdvd_pow : ℓ ^ b ∣ ℓ ^ (v + 1) := Nat.pow_dvd_pow ℓ (by omega)
      have hcast := congrArg (ZMod.castHom hdvd_pow (ZMod (ℓ ^ b))) hNα_mod
      simp only [map_intCast, map_neg, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
        neg_zero] at hcast
      exact hcast
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd Nα (ℓ ^ b)).mp h0
  obtain ⟨k, hk_eq⟩ := hℓb_dvd_Nα
  have hm1_in : (((N' : ℤ) * k * (N : ℤ) : ℤ) : O_d) ∈ 𝔞_I * 𝔟_I := by
    have hprod_eq : (((N' : ℤ) * k * (N : ℤ) : ℤ) : O_d) =
        ((N' : O_d) * α) * (((N' * ℓ ^ (v - b) : ℕ) : O_d) * αbar) := by
      have h1 : ((N' : O_d) * α) * (((N' * ℓ ^ (v - b) : ℕ) : O_d) * αbar) =
          (N' : O_d) * ((N' * ℓ ^ (v - b) : ℕ) : O_d) * (α * αbar) := by ring
      rw [h1, hα_mul, hk_eq]
      have hpow : ℓ ^ b * ℓ ^ (v - b) = ℓ ^ v := by rw [← pow_add, Nat.add_sub_of_le hb_le]
      have hN_cast : (N : O_d) = ((ℓ ^ b : ℕ) : O_d) * ((ℓ ^ (v - b) : ℕ) : O_d) * (N' : O_d) := by
        rw [hN_eq, ← hpow]; push_cast; ring
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hN_cast]
      push_cast; ring
    rw [hprod_eq]
    exact Ideal.mul_mem_mul hN'α_in_𝔞 hN'αbar_in_𝔟
  by_cases hdt : (ℓ : ℤ) ∣ d - 2 * t
  · refine ⟨(N' : ℤ) * k, hm1_in, fun hdiv ↦ ?_⟩
    have hℓ_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ_prime
    have hℓ_k : (ℓ : ℤ) ∣ k := (hℓ_int.dvd_or_dvd hdiv).resolve_left (by exact_mod_cast hN'_ndvd)
    have hcancel : (ℓ : ℤ) ∣ k - (-(u.val : ℤ) * ((A 1 0).val : ℤ)) := by
      apply zmod_cancel_pow_mod_prime hℓ_prime hb_le
      have h1 : ((ℓ ^ b : ℕ) : R) * (k : R) = (Nα : R) := by
        rw [hk_eq, Int.cast_mul, Int.cast_natCast]
      rw [h1, hNα_mod]
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring
    have hℓ_prod : (ℓ : ℤ) ∣ (u.val : ℤ) * ((A 1 0).val : ℤ) := by
      have := hℓ_k.sub hcancel
      simpa using this
    have hℓ_diag : (ℓ : ℤ) ∣ ((A 0 0 - A 1 1).val : ℤ) := by
      have h0 : ((A 0 0 - A 1 1) : R) = ((d - 2 * t : ℤ) : R) := by
        push_cast; rw [ht_cast, ← htrA]; ring
      have h1 : ℓ ∣ ℓ ^ (v + 1) := dvd_pow_self ℓ (Nat.succ_ne_zero v)
      have h2 := congrArg (ZMod.castHom h1 (ZMod ℓ)) h0
      simp only [map_intCast] at h2
      have h3 : ((d - 2 * t : ℤ) : ZMod ℓ) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hdt
      rw [h3] at h2
      have h4 : (ZMod.castHom h1 (ZMod ℓ)) (A 0 0 - A 1 1) =
          (((A 0 0 - A 1 1).val : ℕ) : ZMod ℓ) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (A 0 0 - A 1 1)]
        simp
      rw [h4, ← Int.cast_natCast] at h2
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp h2
    rcases hℓ_int.dvd_or_dvd hℓ_prod with hℓ_u | hℓ_a10
    · obtain ⟨δ, hδ⟩ := hℓ_diag
      obtain ⟨u', hu'⟩ := hℓ_u
      have hdiag_R : A 0 0 - A 1 1 = (ℓ : R) * (δ : R) := by
        rw [← ZMod.natCast_zmod_val (A 0 0 - A 1 1), ← Int.cast_natCast, hδ, Int.cast_mul,
          Int.cast_natCast]
      have hu_R : u = (ℓ : R) * (u' : R) := by
        rw [← ZMod.natCast_zmod_val u, ← Int.cast_natCast, hu', Int.cast_mul, Int.cast_natCast]
      set zK : QuadraticAlgebra ℚ (d : ℚ) 0 :=
        (ℓ : ℚ)⁻¹ • (generator d - ((t : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0))
      have hzK_RO : φ.1 zK ∈ rightOrder M_ℓ := by
        intro m hm
        set mo : C.O i := ⟨m, hm.1⟩
        set M := ρ mo
        obtain ⟨c₀, hc₀⟩ := (hM_ℓ_iff mo).mp hm 0
        obtain ⟨c₁', hc₁'⟩ := (hM_ℓ_iff mo).mp hm 1
        change M 0 1 = ((ℓ ^ b : ℕ) : R) * c₀ at hc₀
        change M 1 1 = ((ℓ ^ b : ℕ) : R) * c₁' at hc₁'
        let B : Matrix (Fin 2) (Fin 2) R :=
          !![M 0 0 * (δ : R) + ((ℓ ^ (b - 1) : ℕ) : R) * c₀ * A 1 0,
               ((ℓ ^ b : ℕ) : R) * (M 0 0 * (u' : R));
             M 1 0 * (δ : R) + ((ℓ ^ (b - 1) : ℕ) : R) * c₁' * A 1 0,
               ((ℓ ^ b : ℕ) : R) * (M 1 0 * (u' : R))]
        have hprod_B : ρ (mo * (x₀ - (t : C.O i))) = (ℓ : R) • B := by
          have hpow_b : (ℓ : R) * ((ℓ ^ (b - 1) : ℕ) : R) = ((ℓ ^ b : ℕ) : R) := by
            rw [← Nat.cast_mul, ← pow_succ', Nat.sub_add_cancel hb_pos]
          rw [map_mul, hρα, hdiag_R, hu_R]
          exact mat_mul_alpha_div M (ℓ : R) ((ℓ ^ b : ℕ) : R) ((ℓ ^ (b - 1) : ℕ) : R)
            c₀ c₁' (u' : R) (A 1 0) (δ : R) hpow_b hc₀ hc₁'
        obtain ⟨m', hm'⟩ := hρ_surj B
        have hm'_mem : (m' : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ :=
          (hM_ℓ_iff m').mpr fun r ↦ by
            fin_cases r
            · exact ⟨M 0 0 * (u' : R), by simp [hm', B]⟩
            · exact ⟨M 1 0 * (u' : R), by simp [hm', B]⟩
        have hsub0 : ρ (mo * (x₀ - (t : C.O i)) - ℓ • m') = 0 := by
          rw [map_sub, hρ_nsmul, hm', hprod_B, sub_self]
        obtain ⟨oz, hoz⟩ := (hρ_ker _).mp hsub0
        have heq_m : mo * (x₀ - (t : C.O i)) = ℓ • (m' + (ℓ ^ v) • oz) := by
          have h1 := eq_add_of_sub_eq' hoz
          rw [h1, pow_succ, mul_nsmul, ← smul_add]
        have hoz_M : (((ℓ ^ v) • oz : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ :=
          (hM_ℓ_iff _).mpr fun r ↦ by
            refine ⟨((ℓ ^ (v - b) : ℕ) : R) * ρ oz r 1, ?_⟩
            rw [hρ_nsmul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
              ← pow_add, Nat.add_sub_of_le hb_le]
        have hm_eq : m * φ.1 zK = ((m' + (ℓ ^ v) • oz : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
          have hφt : φ.1 ((t : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) =
              ((t : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := φ.1.commutes (t : ℚ)
          have h1 : φ.1 zK = (ℓ : ℚ)⁻¹ • ((x₀ - (t : C.O i) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
            simp only [zK, map_smul, map_sub, hφt, AddSubgroupClass.coe_sub,
              MassFormula.Residue.coe_intCast, x₀]
          have h2 := congrArg Subtype.val heq_m
          rw [Subring.coe_mul, AddSubgroupClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at h2
          rw [h1, mul_smul_comm]
          change (ℓ : ℚ)⁻¹ • ((mo : ℍ[ℚ, c₁, 0, c₃]) * ((x₀ - (t : C.O i) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) = _
          rw [h2, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hℓ_prime.ne_zero), one_smul]
        rw [hm_eq, Subring.coe_add]
        exact M_ℓ.add_mem hm'_mem hoz_M
      rw [hM_ℓ_RO] at hzK_RO
      have hzK_Od : zK ∈ toSubalgebra d hd := (hL_ℓ_opt zK).mp hzK_RO
      obtain ⟨m0, n0, hmn0⟩ := (mem_toSubalgebra_iff d hd zK).mp hzK_Od
      have him := congrArg QuadraticAlgebra.im hmn0
      simp only [zK, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_sub, generator_im,
        QuadraticAlgebra.im_ratCast, sub_zero, QuadraticAlgebra.im_add, zsmul_eq_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, QuadraticAlgebra.re_one,
        QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, smul_eq_mul, mul_zero, zero_mul,
        add_zero, zero_add] at him
      have h1 : (ℓ : ℚ) * (n0 : ℚ) = 1 := by
        have hℓq : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
        field_simp [hℓq] at him
        linarith
      have h1Z : (ℓ : ℤ) * n0 = 1 := by exact_mod_cast h1
      have hℓu : IsUnit (ℓ : ℤ) := isUnit_iff_dvd_one.mpr ⟨n0, h1Z.symm⟩
      rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hℓu
      exact hℓ_prime.ne_one hℓu
    · obtain ⟨δ, hδ⟩ := hℓ_diag
      obtain ⟨a10', ha10'⟩ := hℓ_a10
      have hdiag_R : A 0 0 - A 1 1 = (ℓ : R) * (δ : R) := by
        rw [← ZMod.natCast_zmod_val (A 0 0 - A 1 1), ← Int.cast_natCast, hδ, Int.cast_mul,
          Int.cast_natCast]
      have ha10_R : A 1 0 = (ℓ : R) * (a10' : R) := by
        rw [← ZMod.natCast_zmod_val (A 1 0), ← Int.cast_natCast, ha10', Int.cast_mul,
          Int.cast_natCast]
      let B : Matrix (Fin 2) (Fin 2) R :=
        !![(δ : R), ((ℓ ^ (b - 1) : ℕ) : R) * u; (a10' : R), 0]
      have hρα_eq : ρ (x₀ - (t : C.O i)) = (ℓ : R) • B := by
        have hpow_b : (ℓ : R) * (ℓ : R) ^ (b - 1) = (ℓ : R) ^ b := by
          rw [← pow_succ', Nat.sub_add_cancel hb_pos]
        rw [hρα, hdiag_R, ha10_R]
        ext r s
        fin_cases r <;> fin_cases s <;>
          simp [B, ← mul_assoc, hpow_b]
      obtain ⟨oB, hoB⟩ := hρ_surj B
      have hsub0 : ρ (x₀ - (t : C.O i) - ℓ • oB) = 0 := by
        rw [map_sub, hρ_nsmul, hoB, hρα_eq, sub_self]
      obtain ⟨oz, hoz⟩ := (hρ_ker _).mp hsub0
      have hdiv_ℓ : IsElemDiv (C.O i) x₀ ℓ := by
        refine ⟨hℓ_prime.pos, t, oB + (ℓ ^ v) • oz, ?_⟩
        have h1 := eq_add_of_sub_eq' hoz
        rw [h1, pow_succ, mul_nsmul, ← smul_add, natCast_zsmul]
      have hprim_x₀ := ((isOptimalEmb_iff_primitive hO hd_neg hd φ.1).mp φ.2).2
      exact hℓ_prime.ne_one (hprim_x₀ ℓ hdiv_ℓ)
  · exact ⟨(N' : ℤ) * (d - 2 * t), hm2_in, fun hdiv ↦ by
      have hℓ_int : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ_prime
      exact hdt ((hℓ_int.dvd_or_dvd hdiv).resolve_left (by exact_mod_cast hN'_ndvd))⟩

/-- **Prime-to-`p` transitivity**: if `φ : OptEmb (C.O i) d hd` and `L ≤ C.I i` is a left
`C.O 0`-lattice with `¬ p ∣ L.relIndex (C.I i)` and `φ(K) ∩ rightOrder L = φ(O_d)`, then
`L = embIdealMul C hd i φ.1 𝔞.1` for an invertible fractional ideal `𝔞` of `O_d`. -/
theorem exists_embIdealMul_eq_of_coprime_p (hd_neg : d < 0) (i : Fin h)
    (φ : OptEmb (C.O i) d hd) {L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]}
    (hL : IsLeftLattice (C.O 0) L) (hL_le : L ≤ C.I i)
    (hL_ndvd : ¬ p ∣ L.relIndex (C.I i))
    (hL_opt : ∀ z : QuadraticAlgebra ℚ (d : ℚ) 0,
      φ.1 z ∈ rightOrder L ↔ z ∈ toSubalgebra d hd) :
    ∃ 𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ,
      L = embIdealMul C hd i φ.1 𝔞.1 := by
  -- Strong induction on `N = L.relIndex (C.I i)` so we can strip any scalar factor `L ≤ ℓ • C.I i`
  suffices ∀ N : ℕ, ∀ (L : AddSubgroup ℍ[ℚ, c₁, 0, c₃]),
      L.relIndex (C.I i) = N → IsLeftLattice (C.O 0) L → L ≤ C.I i →
      ¬ p ∣ N →
      (∀ z : QuadraticAlgebra ℚ (d : ℚ) 0, φ.1 z ∈ rightOrder L ↔ z ∈ toSubalgebra d hd) →
      ∃ 𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
        (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ,
        L = embIdealMul C hd i φ.1 𝔞.1 by
    exact this _ L rfl hL hL_le hL_ndvd hL_opt
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro L hN hL hL_le hN_ndvd hL_opt
  have hO := classList_intOrder C i
  -- Prove `0 < N`
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hN
    obtain ⟨_, d₀, hd₀, hd₀O, _⟩ := hL
    have hd_le : rmul (C.O 0).toAddSubgroup (d₀ : ℚ) ≤ L := by
      intro z hz; obtain ⟨x, hx, rfl⟩ := mem_rmul.mp hz
      rw [QuaternionAlgebra.mul_coe_eq_smul]; exact hd₀O x hx
    have hd0 : ((d₀ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
      intro h0'; have := congrArg QuaternionAlgebra.re h0'; simp [hd₀.ne'] at this
    have h1 := C.relIndex_rmul 0 hd0 (by rw [C.I_zero]; exact hd_le.trans (hL_le.trans (C.integral i)))
    have hmul := AddSubgroup.relIndex_mul_relIndex L (C.I i) (C.O 0).toAddSubgroup hL_le (C.integral i)
    rw [hN, zero_mul] at hmul
    have hmul2 := AddSubgroup.relIndex_mul_relIndex _ L (C.O 0).toAddSubgroup hd_le
      (hL_le.trans (C.integral i))
    rw [← hmul, mul_zero] at hmul2
    rw [C.I_zero, C.nI_zero, Nat.cast_one, mul_one, ← hmul2, Nat.cast_zero,
      show qnrd ((d₀ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (d₀ : ℚ) ^ 2 by simp [qnrd]] at h1
    exact pow_ne_zero 2 (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hd₀.ne')) h1.symm
  -- First check if `L ≤ ℓ • C.I i` for some prime `ℓ`; if so, divide by `ℓ` and apply `ih`
  by_cases hprim : ∀ ℓ : ℕ, ℓ.Prime → ¬ (L ≤ rmul (C.I i) (ℓ : ℚ))
  · -- Primitive case: `L` is not contained in `ℓ • C.I i` for any prime `ℓ`!
    -- Define the two integral `O_d`-ideals `𝔞_I` and `𝔟_I`:
    set O_d := (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
    set 𝔞_I : Ideal O_d := transIdealA C hd i φ L
    set 𝔟_I : Ideal O_d := transIdealB C hd i φ L N
    -- Lagrange on `C.I i / L` gives `N • C.I i ≤ L`
    have hN_C_le_L : rmul (C.I i) (N : ℚ) ≤ L := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
      let Q := C.I i ⧸ L.addSubgroupOf (C.I i)
      have hQcard : Nat.card Q = N := hN
      have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQcard]; exact hN_pos.ne')
      have : Fintype Q := Fintype.ofFinite Q
      have hkill : N • (QuotientAddGroup.mk ⟨y, hy⟩ : Q) = 0 := by
        have h1 : (Multiplicative.ofAdd (QuotientAddGroup.mk ⟨y, hy⟩ : Q)) ^
            Fintype.card (Multiplicative Q) = 1 := pow_card_eq_one
        rw [Fintype.card_multiplicative, ← Nat.card_eq_fintype_card, hQcard] at h1
        exact h1
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hkill
      change ((N • (⟨y, hy⟩ : C.I i) : C.I i) : ℍ[ℚ, c₁, 0, c₃]) ∈ L at hkill
      rwa [AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
        ← QuaternionAlgebra.mul_coe_eq_smul] at hkill
    have hN_in_𝔞 : (N : O_d) ∈ 𝔞_I := fun y hy ↦ by
      have hcast : φ.1 ((N : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) =
          ((N : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        change φ.1 (O_d.val (N : O_d)) = _
        rw [map_natCast, map_natCast]; ext <;> simp
      rw [hcast]
      exact hN_C_le_L (mul_mem_rmul hy (N : ℚ))
    have hN_in_𝔟 : (N : O_d) ∈ 𝔟_I := fun w hw ↦ by
      have hcast : φ.1 ((N : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) =
          ((N : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        change φ.1 (O_d.val (N : O_d)) = _
        rw [map_natCast, map_natCast]; ext <;> simp
      rw [hcast]
      exact mul_mem_rmul (hL_le hw) (N : ℚ)
    -- `𝔞_I * 𝔟_I ≤ Ideal.span {N}`
    have hprod_le_N : 𝔞_I * 𝔟_I ≤ Ideal.span {(N : O_d)} := by
      rw [Ideal.mul_le]
      intro a ha b hb
      rw [Ideal.mem_span_singleton]
      set ab : QuadraticAlgebra ℚ (d : ℚ) 0 := ((a * b : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0)
      have hmem : ((N : ℚ)⁻¹ : ℚ) • ab ∈ O_d := by
        change ((N : ℚ)⁻¹ : ℚ) • ab ∈ (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
        rw [numberFieldOrder_toSubalgebra d hd, ← φ.2, ← SetLike.mem_coe, C.right_order i]
        intro y hy
        have h1 : y * φ.1 (a : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ L := ha y hy
        have h2 : (y * φ.1 (a : QuadraticAlgebra ℚ (d : ℚ) 0)) *
            φ.1 (b : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ rmul (C.I i) (N : ℚ) := hb _ h1
        obtain ⟨y', hy', hy'N⟩ := mem_rmul.mp h2
        have heq : y * φ.1 (((N : ℚ)⁻¹ : ℚ) • ab) = y' := by
          rw [map_smul, mul_smul_comm, show ab = (a : QuadraticAlgebra ℚ (d : ℚ) 0) * b from
            Subalgebra.coe_mul _ a b, map_mul, ← mul_assoc, ← hy'N,
            QuaternionAlgebra.mul_coe_eq_smul, smul_smul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'), one_smul]
        rwa [heq]
      refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
      change ab = ((N : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) * (((N : ℚ)⁻¹ : ℚ) • ab)
      have hNcast : ((N : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) =
          algebraMap ℚ (QuadraticAlgebra ℚ (d : ℚ) 0) (N : ℚ) := by
        change O_d.val (N : O_d) = _
        rw [map_natCast, map_natCast]
      rw [hNcast, Algebra.mul_smul_comm, ← Algebra.smul_def, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'), one_smul]
    -- Show `N ∈ 𝔞_I * 𝔟_I`: define `J_int := {n : ℤ | (n * N : O_d) ∈ 𝔞_I * 𝔟_I}`
    let J_int : Ideal ℤ :=
      { carrier := {n : ℤ | ((n * (N : ℤ) : ℤ) : O_d) ∈ 𝔞_I * 𝔟_I}
        add_mem' := fun ha hb ↦ by
          change (((( _ + _ ) * (N : ℤ) : ℤ) : O_d)) ∈ 𝔞_I * 𝔟_I
          rw [add_mul, Int.cast_add]
          exact (𝔞_I * 𝔟_I).add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun r n hn ↦ by
          change (((r * n * (N : ℤ) : ℤ) : O_d)) ∈ 𝔞_I * 𝔟_I
          rw [mul_assoc, Int.cast_mul]
          exact (𝔞_I * 𝔟_I).mul_mem_left (r : O_d) hn }
    have hN_in_Jint : (N : ℤ) ∈ J_int := by
      change ((((N : ℤ) * (N : ℤ) : ℤ) : O_d)) ∈ 𝔞_I * 𝔟_I
      rw [Int.cast_mul, Int.cast_natCast]
      exact Ideal.mul_mem_mul hN_in_𝔞 hN_in_𝔟
    -- For EVERY prime `ℓ ∣ N`, produce `m_ℓ ∈ J_int` with `¬ (ℓ : ℤ) ∣ m_ℓ`!
    have hlocal : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ∃ m : ℤ, m ∈ J_int ∧ ¬ (ℓ : ℤ) ∣ m := by
      intro ℓ hℓ_prime hℓ_dvd
      have hℓ_ne_p : ℓ ≠ p := fun heq ↦ hN_ndvd (heq ▸ hℓ_dvd)
      obtain ⟨v, N', hN'_ndvd, hN_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN_pos.ne' ℓ hℓ_prime.ne_one
      have hv_pos : 0 < v := by
        by_contra hv0
        have hvz : v = 0 := by omega
        rw [hvz, pow_zero, one_mul] at hN_eq
        exact hN'_ndvd (hN_eq ▸ hℓ_dvd)
      have hN'_pos : 0 < N' := Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hN_eq; omega)
      -- Local `ℓ`-part lattice `L_ℓ := L ⊔ (ℓ^v • C.I i)`
      set L_ℓ : AddSubgroup ℍ[ℚ, c₁, 0, c₃] := L ⊔ rmul (C.I i) ((ℓ ^ v : ℕ) : ℚ)
      have hL_ℓ_left : ∀ o ∈ C.O 0, ∀ w ∈ L_ℓ, o * w ∈ L_ℓ := fun o ho w hw ↦ by
        rw [AddSubgroup.mem_sup] at hw
        obtain ⟨l, hl, z0, hz0, rfl⟩ := hw
        obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz0
        rw [mul_add, ← mul_assoc]
        exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left (hL.1 o ho l hl))
          (AddSubgroup.mem_sup_right (mul_mem_rmul (C.left_mul i o ho y hy) _))
      have hL_ℓ_le : L_ℓ ≤ C.I i := sup_le hL_le (fun z hz ↦ by
        obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
        rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
        exact nsmul_mem hy (ℓ ^ v))
      -- `N' • L_ℓ ≤ L`!
      have hN'_L_ℓ_le : ∀ w ∈ L_ℓ, w * ((N' : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ L := by
        intro w hw
        rw [AddSubgroup.mem_sup] at hw
        obtain ⟨l, hl, z0, hz0, rfl⟩ := hw
        obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz0
        rw [add_mul, mul_assoc, ← QuaternionAlgebra.coe_mul, ← Nat.cast_mul, ← hN_eq]
        refine L.add_mem ?_ (hN_C_le_L (mul_mem_rmul hy (N : ℚ)))
        rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
        exact nsmul_mem hl N'
      -- `φ(K) ∩ rightOrder L_ℓ = φ(O_d)` by Bézout on `gcd(N', ℓ^v) = 1`!
      have hL_ℓ_opt : ∀ z : QuadraticAlgebra ℚ (d : ℚ) 0,
          φ.1 z ∈ rightOrder L_ℓ ↔ z ∈ toSubalgebra d hd := by
        intro z
        constructor
        · intro hz
          have hcop : IsCoprime (N' : ℤ) ((ℓ ^ v : ℕ) : ℤ) := by
            rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
            exact ((hℓ_prime.coprime_iff_not_dvd.mpr hN'_ndvd).pow_left v).symm
          obtain ⟨u₁, u₂, hu⟩ := hcop
          have h1 : φ.1 ((N' : ℚ) • z) ∈ rightOrder L := by
            intro w hw
            have hmem : w * φ.1 z ∈ L_ℓ := hz w (AddSubgroup.mem_sup_left hw)
            have h2 := hN'_L_ℓ_le _ hmem
            have h3 : w * φ.1 ((N' : ℚ) • z) = (w * φ.1 z) * ((N' : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
              rw [map_smul, mul_smul_comm, QuaternionAlgebra.mul_coe_eq_smul]
            rwa [h3]
          have h2 : φ.1 (((ℓ ^ v : ℕ) : ℚ) • z) ∈ C.O i := by
            rw [← SetLike.mem_coe, C.right_order i]
            intro y hy
            have hmem : (y * (((ℓ ^ v : ℕ) : ℚ) : ℍ[ℚ, c₁, 0, c₃])) * φ.1 z ∈ L_ℓ :=
              hz _ (AddSubgroup.mem_sup_right (mul_mem_rmul hy _))
            have h3 : y * φ.1 (((ℓ ^ v : ℕ) : ℚ) • z) =
                (y * (((ℓ ^ v : ℕ) : ℚ) : ℍ[ℚ, c₁, 0, c₃])) * φ.1 z := by
              rw [map_smul, mul_smul_comm, QuaternionAlgebra.mul_coe_eq_smul, smul_mul_assoc]
            rw [h3]
            exact hL_ℓ_le hmem
          have hz1 : (N' : ℚ) • z ∈ toSubalgebra d hd := (hL_opt _).mp h1
          have hz2 : ((ℓ ^ v : ℕ) : ℚ) • z ∈ toSubalgebra d hd := (φ.2 _).mp h2
          have hcomb : z = u₁ • ((N' : ℚ) • z) + u₂ • (((ℓ ^ v : ℕ) : ℚ) • z) := by
            rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul,
              ← add_smul]
            have huq : (u₁ : ℚ) * (N' : ℚ) + (u₂ : ℚ) * ((ℓ ^ v : ℕ) : ℚ) = 1 := by
              exact_mod_cast hu
            rw [huq, one_smul]
          rw [hcomb]
          exact (toSubalgebra d hd).add_mem
            ((toSubalgebra d hd).zsmul_mem hz1 u₁) ((toSubalgebra d hd).zsmul_mem hz2 u₂)
        · intro hz w hw
          rw [AddSubgroup.mem_sup] at hw
          obtain ⟨l, hl, z0, hz0, rfl⟩ := hw
          obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz0
          rw [add_mul]
          refine AddSubgroup.add_mem _
            (AddSubgroup.mem_sup_left ((hL_opt z).mpr hz l hl))
            (AddSubgroup.mem_sup_right ?_)
          have hcomm : (((ℓ ^ v : ℕ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 z =
              φ.1 z * (((ℓ ^ v : ℕ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
            rw [QuaternionAlgebra.coe_mul_eq_smul, QuaternionAlgebra.mul_coe_eq_smul]
          rw [mul_assoc, hcomm, ← mul_assoc]
          exact mul_mem_rmul (C.right_mul i y hy _ ((φ.2 z).mpr hz)) _
      -- Pass to `M_ℓ := leftIdealOfSub C i L_ℓ ≤ C.O i`
      set M_ℓ := leftIdealOfSub C i L_ℓ
      have hM_ℓ_RO : rightOrder M_ℓ = rightOrder L_ℓ :=
        rightOrder_leftIdealOfSub C i hL_ℓ_left hL_ℓ_le
      -- Take `ρ₀ : C.O i →+* M₂(ZMod (ℓ^(v+1)))`
      set R := ZMod (ℓ ^ (v + 1))
      have : NeZero (ℓ ^ (v + 1)) := ⟨pow_ne_zero _ hℓ_prime.ne_zero⟩
      obtain ⟨MU⟩ := exists_matrixUnitsPow_of_glue (C.glue i i) (C.n_glue_diag i)
        (C.latt_glue_diag i) (C.star_mem i) hℓ_prime hℓ_ne_p (v + 1)
      let ρ₀ : C.O i →+* Matrix (Fin 2) (Fin 2) R :=
        matRepOfMatrixUnits hO (pow_pos hℓ_prime.pos (v + 1)) MU
      have hρ₀_surj := matRepOfMatrixUnits_surjective hO (pow_pos hℓ_prime.pos (v + 1)) MU
      have hρ₀_ker := matRep_eq_zero_iff_nsmul hO (pow_pos hℓ_prime.pos (v + 1)) MU
      -- Image `J := ρ₀ '' M_ℓ` is a left ideal of `M₂(R)` containing `ℓ^v • M₂(R)` and not in `ℓ • M₂(R)`
      let J : AddSubgroup (Matrix (Fin 2) (Fin 2) R) :=
        { carrier := {A | ∃ o : C.O i, (o : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ ∧ ρ₀ o = A}
          add_mem' := by
            rintro _ _ ⟨o₁, h₁, rfl⟩ ⟨o₂, h₂, rfl⟩
            exact ⟨o₁ + o₂, M_ℓ.add_mem h₁ h₂, map_add ρ₀ o₁ o₂⟩
          zero_mem' := ⟨0, M_ℓ.zero_mem, map_zero ρ₀⟩
          neg_mem' := by
            rintro _ ⟨o, h₁, rfl⟩
            exact ⟨-o, M_ℓ.neg_mem h₁, map_neg ρ₀ o⟩ }
      have hJ_left : ∀ A B, B ∈ J → A * B ∈ J := by
        rintro A _ ⟨o, ho, rfl⟩
        obtain ⟨a, ha⟩ := hρ₀_surj A
        exact ⟨a * o, leftIdealOfSub_mul_left C i L_ℓ _ a.2 _ ho, by rw [map_mul, ha]⟩
      have hJ_pow : ∀ A, ((ℓ ^ v : ℕ) : R) • A ∈ J := fun A ↦ by
        obtain ⟨o, ho⟩ := hρ₀_surj A
        refine ⟨(ℓ ^ v) • o, ⟨((ℓ ^ v) • o).2, fun y hy ↦ ?_⟩, ?_⟩
        · rw [AddSubgroupClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, mul_smul_comm,
            ← QuaternionAlgebra.mul_coe_eq_smul]
          exact AddSubgroup.mem_sup_right (mul_mem_rmul (C.right_mul i y hy _ o.2) _)
        · rw [map_nsmul, ho, ← Nat.cast_smul_eq_nsmul R]
      have hJ_prim : ∃ M₀ ∈ J, ¬ ∃ M₁, M₀ = (ℓ : R) • M₁ := by
        by_contra hall
        push Not at hall
        apply hprim ℓ hℓ_prime
        intro w hw
        have hw_in_L_ℓ : w ∈ L_ℓ := AddSubgroup.mem_sup_left hw
        rw [← mulSubgroup_I_leftIdealOfSub C i hL_ℓ_left hL_ℓ_le] at hw_in_L_ℓ
        refine AddSubgroup.closure_induction
          (p := fun w _ ↦ w ∈ rmul (C.I i) (ℓ : ℚ)) ?_ ?_ ?_ ?_ hw_in_L_ℓ
        · rintro _ ⟨y, hy, z, hz, rfl⟩
          set o : C.O i := ⟨z, hz.1⟩
          obtain ⟨M₁, hM₁⟩ := hall (ρ₀ o) ⟨o, hz, rfl⟩
          obtain ⟨o₁, ho₁⟩ := hρ₀_surj M₁
          have hsub : ρ₀ (o - ℓ • o₁) = 0 := by
            rw [map_sub, map_nsmul, ho₁, ← Nat.cast_smul_eq_nsmul R, hM₁, sub_self]
          obtain ⟨o₂, ho₂⟩ := (hρ₀_ker _).mp hsub
          have ho_eq : o = ℓ • (o₁ + (ℓ ^ v) • o₂) := by
            have h1 : o = ℓ • o₁ + (ℓ ^ (v + 1)) • o₂ := eq_add_of_sub_eq' ho₂
            rw [h1, pow_succ, mul_nsmul, ← smul_add]
          refine mem_rmul.mpr ⟨y * ((o₁ + (ℓ ^ v) • o₂ : C.O i) : ℍ[ℚ, c₁, 0, c₃]),
            C.right_mul i y hy _ (o₁ + (ℓ ^ v) • o₂).2, ?_⟩
          have hz_eq : z = (ℓ : ℚ) • ((o₁ + (ℓ ^ v) • o₂ : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
            have h2 := congrArg Subtype.val ho_eq
            change z = ((ℓ • (o₁ + (ℓ ^ v) • o₂) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) at h2
            rwa [AddSubgroupClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at h2
          rw [hz_eq, mul_smul_comm, QuaternionAlgebra.mul_coe_eq_smul]
        · exact (rmul _ _).zero_mem
        · intro a b _ _ ha hb; exact (rmul _ _).add_mem ha hb
        · intro a _ ha; exact (rmul _ _).neg_mem ha
      -- Apply the Row-Space Hermite Normal Form Lemma!
      obtain ⟨P, b, hb_le, hP_iff⟩ := leftIdeal_matrix_normalForm hℓ_prime J hJ_left hJ_pow hJ_prim
      -- Define the conjugated ring hom `ρ : C.O i →+* M₂(R)`
      have hP_inv : P.1⁻¹ = (P⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ).1 := by
        have hdet : IsUnit P.1.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
        have h1 := Matrix.nonsing_inv_mul P.1 hdet
        calc P.1⁻¹ = P.1⁻¹ * (P.1 * (P⁻¹).1) := by rw [Units.mul_inv, Matrix.mul_one]
          _ = (P.1⁻¹ * P.1) * (P⁻¹).1 := by rw [Matrix.mul_assoc]
          _ = (P⁻¹).1 := by rw [h1, Matrix.one_mul]
      let ρ : C.O i →+* Matrix (Fin 2) (Fin 2) R :=
        { toFun := fun o ↦ P.1⁻¹ * ρ₀ o * P.1
          map_one' := by rw [map_one, Matrix.mul_one, hP_inv, Units.inv_mul]
          map_mul' := fun x y ↦ by
            rw [map_mul, hP_inv]
            calc (P⁻¹).1 * (ρ₀ x * ρ₀ y) * P.1
                = (P⁻¹).1 * ρ₀ x * (P.1 * (P⁻¹).1) * ρ₀ y * P.1 := by
                    rw [Units.mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = ((P⁻¹).1 * ρ₀ x * P.1) * ((P⁻¹).1 * ρ₀ y * P.1) := by simp only [Matrix.mul_assoc]
          map_zero' := by rw [map_zero, Matrix.mul_zero, Matrix.zero_mul]
          map_add' := fun x y ↦ by rw [map_add, Matrix.mul_add, Matrix.add_mul] }
      have hρ_nsmul : ∀ (k : ℕ) (o : C.O i), ρ (k • o) = (k : R) • ρ o := fun k o ↦ by
        rw [nsmul_eq_mul, map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R]
      have hρ_surj : Function.Surjective ρ := fun B ↦ by
        obtain ⟨o, ho⟩ := hρ₀_surj (P.1 * B * (P⁻¹).1)
        refine ⟨o, ?_⟩
        show P.1⁻¹ * ρ₀ o * P.1 = B
        rw [hP_inv, ho]
        calc (P⁻¹).1 * (P.1 * B * (P⁻¹).1) * P.1
            = ((P⁻¹).1 * P.1) * B * ((P⁻¹).1 * P.1) := by simp only [Matrix.mul_assoc]
          _ = B := by rw [Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
      have hρ_ker : ∀ o : C.O i, ρ o = 0 ↔ ∃ z : C.O i, o = (ℓ ^ (v + 1)) • z := fun o ↦ by
        rw [← hρ₀_ker o]
        constructor
        · intro h0
          change P.1⁻¹ * ρ₀ o * P.1 = 0 at h0
          have h1 : P.1 * (P.1⁻¹ * ρ₀ o * P.1) * (P⁻¹).1 = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
          rw [hP_inv] at h1
          have h2 : P.1 * ((P⁻¹).1 * ρ₀ o * P.1) * (P⁻¹).1 = ρ₀ o := by
            calc P.1 * ((P⁻¹).1 * ρ₀ o * P.1) * (P⁻¹).1
                = (P.1 * (P⁻¹).1) * ρ₀ o * (P.1 * (P⁻¹).1) := by simp only [Matrix.mul_assoc]
              _ = ρ₀ o := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
          rwa [h2] at h1
        · intro h0; show P.1⁻¹ * ρ₀ o * P.1 = 0; rw [h0, Matrix.mul_zero, Matrix.zero_mul]
      have hM_ℓ_iff : ∀ o : C.O i, (o : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ ↔
          ∀ r : Fin 2, ∃ c : R, ρ o r 1 = ((ℓ ^ b : ℕ) : R) * c := fun o ↦ by
        have h1 : (o : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ ↔ ρ₀ o ∈ J := by
          constructor
          · intro ho; exact ⟨o, ho, rfl⟩
          · rintro ⟨o', ho', heq⟩
            have hsub : ρ₀ (o - o') = 0 := by rw [map_sub, heq, sub_self]
            obtain ⟨z, hz⟩ := (hρ₀_ker _).mp hsub
            have hoeq : o = o' + (ℓ ^ (v + 1)) • z := eq_add_of_sub_eq' hz
            have hℓv1_mem : (((ℓ ^ (v + 1)) • z : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ := by
              refine ⟨((ℓ ^ (v + 1)) • z).2, fun y hy ↦ ?_⟩
              have heq : y * (((ℓ ^ (v + 1)) • z : C.O i) : ℍ[ℚ, c₁, 0, c₃]) =
                  ℓ • ((y * (z : ℍ[ℚ, c₁, 0, c₃])) * (((ℓ ^ v : ℕ) : ℚ) : ℍ[ℚ, c₁, 0, c₃])) := by
                rw [AddSubgroupClass.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, pow_succ', Nat.cast_mul,
                  ← smul_smul, mul_smul_comm, mul_smul_comm,
                  QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
              rw [heq]
              exact nsmul_mem (AddSubgroup.mem_sup_right (mul_mem_rmul (C.right_mul i y hy _ z.2) _)) ℓ
            rw [hoeq, Subring.coe_add]
            exact M_ℓ.add_mem ho' hℓv1_mem
        rw [h1, hP_iff]
        rfl
      -- Handle `b = 0` vs `b ≥ 1`
      by_cases hb0 : b = 0
      · -- `b = 0`: `1 ∈ M_ℓ`, so `C.I i ≤ L_ℓ`, hence `N' ∈ 𝔞_I` and `N ∈ 𝔟_I`, giving `N' ∈ J_int`!
        have h1_in_M : (1 : ℍ[ℚ, c₁, 0, c₃]) ∈ M_ℓ :=
          (hM_ℓ_iff 1).mpr (fun r ↦ ⟨ρ 1 r 1, by rw [hb0, pow_zero, Nat.cast_one, one_mul]⟩)
        have hN'_in_𝔞 : (N' : O_d) ∈ 𝔞_I := fun y hy ↦ by
          have hy_L_ℓ : y ∈ L_ℓ := by simpa only [mul_one] using h1_in_M.2 y hy
          have hcast : φ.1 ((N' : O_d) : QuadraticAlgebra ℚ (d : ℚ) 0) =
              ((N' : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
            change φ.1 (O_d.val (N' : O_d)) = _
            rw [map_natCast, map_natCast]; ext <;> simp
          rw [hcast]
          exact hN'_L_ℓ_le y hy_L_ℓ
        refine ⟨(N' : ℤ), ?_, by exact_mod_cast hN'_ndvd⟩
        change (((N' : ℤ) * (N : ℤ) : ℤ) : O_d) ∈ 𝔞_I * 𝔟_I
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
        exact Ideal.mul_mem_mul hN'_in_𝔞 hN_in_𝔟
      · -- `1 ≤ b ≤ v`: delegate to `exists_local_not_dvd_of_b_pos`
        have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
        exact exists_local_not_dvd_of_b_pos C hd hd_neg i φ hℓ_prime hN'_ndvd hN_eq hb_pos hb_le
          hN_in_𝔟 rfl hL_ℓ_left hL_ℓ_le hN'_L_ℓ_le hL_ℓ_opt ρ hρ_surj hρ_ker hρ_nsmul
          (fun o ↦ by
            change (P.1⁻¹ * ρ₀ o * P.1).trace = _
            rw [trace_conj_unit P (ρ₀ o), trace_matRepOfMatrixUnits hO (pow_pos hℓ_prime.pos (v + 1)) MU o])
          (fun o ↦ by
            change (P.1⁻¹ * ρ₀ o * P.1).det = _
            rw [det_conj_unit P (ρ₀ o), det_matRepOfMatrixUnits hO (pow_pos hℓ_prime.pos (v + 1)) MU o])
          hM_ℓ_iff
    -- Since `J_int` is a principal ideal of `ℤ` containing `N` and avoiding every prime `ℓ ∣ N`,
    -- `1 ∈ J_int`, i.e., `(N : O_d) ∈ 𝔞_I * 𝔟_I`!
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal J_int
    have hg_eq : J_int = Ideal.span {g} := hg
    have hg_dvd_N : g ∣ (N : ℤ) := by
      have : (N : ℤ) ∈ Ideal.span {g} := hg_eq ▸ hN_in_Jint
      exact Ideal.mem_span_singleton.mp this
    have hg_unit : g.natAbs = 1 := by
      by_contra hne1
      obtain ⟨ℓ, hℓ_prime, hℓ_dvd_g⟩ := Nat.exists_prime_and_dvd hne1
      have hℓ_dvd_N : ℓ ∣ N :=
        hℓ_dvd_g.trans (by simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hg_dvd_N)
      obtain ⟨m, hm_mem, hm_ndvd⟩ := hlocal ℓ hℓ_prime hℓ_dvd_N
      have hg_dvd_m : g ∣ m := Ideal.mem_span_singleton.mp (hg_eq ▸ hm_mem)
      exact hm_ndvd ((Int.natCast_dvd.mpr hℓ_dvd_g).trans hg_dvd_m)
    have h1_in_Jint : (1 : ℤ) ∈ J_int := by
      rw [hg_eq, Ideal.mem_span_singleton]
      exact Int.isUnit_iff_natAbs_eq.mpr hg_unit |>.dvd
    have hN_in_prod : (N : O_d) ∈ 𝔞_I * 𝔟_I := by
      have := h1_in_Jint
      change (((1 * (N : ℤ) : ℤ) : O_d)) ∈ 𝔞_I * 𝔟_I at this
      simpa using this
    -- Assemble the invertible fractional ideal `𝔞_unit` and prove `L = embIdealMul C hd i φ.1 𝔞_unit.1`!
    let 𝔞_f : FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0) :=
      (𝔞_I : FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0))
    let 𝔟_f : FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0) :=
      FractionalIdeal.spanSingleton (nonZeroDivisors O_d) (((N : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) *
        (𝔟_I : FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0))
    have hprod_eq_one : 𝔞_f * 𝔟_f = 1 := by
      have hprod_f : 𝔞_f * 𝔟_f =
          FractionalIdeal.spanSingleton (nonZeroDivisors O_d) (((N : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) *
            ((𝔞_I * 𝔟_I : Ideal O_d) : FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0)) := by
        simp only [𝔞_f, 𝔟_f, FractionalIdeal.coeIdeal_mul]
        ring
      have hN_span : ((Ideal.span {(N : O_d)} : Ideal O_d) :
          FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0)) =
          FractionalIdeal.spanSingleton (nonZeroDivisors O_d) ((N : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) := by
        rw [FractionalIdeal.coeIdeal_span_singleton, map_natCast, Rat.cast_natCast]
      have hprod_ideal : 𝔞_I * 𝔟_I = Ideal.span {(N : O_d)} :=
        le_antisymm hprod_le_N (Ideal.span_singleton_le_iff_mem _ |>.mpr hN_in_prod)
      rw [hprod_f, hprod_ideal, hN_span, ← map_mul (FractionalIdeal.spanSingleton (nonZeroDivisors O_d))]
      have hinv : (((N : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) *
          ((N : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) = 1 := by
        rw [← Rat.cast_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'), Rat.cast_one]
      rw [hinv, map_one]
    let 𝔞_u : (FractionalIdeal (nonZeroDivisors O_d) (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ :=
      ⟨𝔞_f, 𝔟_f, hprod_eq_one, mul_comm 𝔟_f 𝔞_f ▸ hprod_eq_one⟩
    refine ⟨𝔞_u, le_antisymm ?_ ?_⟩
    · -- `L ≤ embIdealMul C hd i φ.1 𝔞_u.1`: write `1 ∈ 𝔞_f * 𝔟_f`!
      intro w hw
      have h1_mem : (1 : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ 𝔞_f * 𝔟_f := by
        rw [hprod_eq_one]; exact FractionalIdeal.one_mem_one _
      have hstep : ∀ c ∈ 𝔞_f * 𝔟_f, w * φ.1 c ∈ embIdealMul C hd i φ.1 𝔞_f := by
        intro c hc
        refine FractionalIdeal.mul_induction_on
          (C := fun c ↦ w * φ.1 c ∈ embIdealMul C hd i φ.1 𝔞_f) hc ?_ ?_
        · intro a ha b hb
          -- `b ∈ 𝔟_f = N⁻¹ • 𝔟_I`, so `w * φ b ∈ C.I i`!
          have hwb : w * φ.1 b ∈ C.I i := by
            refine FractionalIdeal.mul_induction_on
              (C := fun b ↦ w * φ.1 b ∈ C.I i) hb ?_ ?_
            · intro s hs t ht
              obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hs
              obtain ⟨b₀, hb₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ht
              have hb₀_mem : w * φ.1 (b₀ : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ rmul (C.I i) (N : ℚ) :=
                hb₀ w hw
              obtain ⟨y', hy', hy'_eq⟩ := mem_rmul.mp hb₀_mem
              have heq : w * φ.1 ((r • (((N : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0)) *
                  (b₀ : QuadraticAlgebra ℚ (d : ℚ) 0)) =
                  y' * φ.1 (r : QuadraticAlgebra ℚ (d : ℚ) 0) := by
                have hcomm1 : (r • (((N : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0)) *
                    (b₀ : QuadraticAlgebra ℚ (d : ℚ) 0) =
                    (b₀ : QuadraticAlgebra ℚ (d : ℚ) 0) *
                      (((N : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) *
                      (r : QuadraticAlgebra ℚ (d : ℚ) 0) := by
                  change (r : QuadraticAlgebra ℚ (d : ℚ) 0) * _ * _ = _; ring
                have hφinv : φ.1 ((((N : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0)) =
                    (((N : ℚ)⁻¹ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
                  simpa using φ.1.commutes (N : ℚ)⁻¹
                rw [hcomm1, map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← hy'_eq,
                  mul_assoc y', hφinv, ← QuaternionAlgebra.coe_mul,
                  mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN_pos.ne'), QuaternionAlgebra.coe_one,
                  mul_one]
              change w * φ.1 ((r • (((N : ℚ)⁻¹ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0)) *
                  (b₀ : QuadraticAlgebra ℚ (d : ℚ) 0)) ∈ C.I i
              rw [heq]
              exact C.right_mul i y' hy' _ ((φ.2 _).mpr r.2)
            · intro u v hu hv; rw [map_add, mul_add]; exact (C.I i).add_mem hu hv
          rw [mul_comm a b, map_mul, ← mul_assoc]
          exact mul_mem_embIdealMul C hd i φ.1 𝔞_f hwb ha
        · intro u v hu hv; rw [map_add, mul_add]; exact (embIdealMul C hd i φ.1 𝔞_f).add_mem hu hv
      simpa only [map_one, mul_one] using hstep 1 h1_mem
    · -- `embIdealMul C hd i φ.1 𝔞_u.1 ≤ L`
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨y, hy, a, ha, rfl⟩
      obtain ⟨a₀, ha₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp ha
      exact ha₀ y hy
  · -- Non-primitive case: `∃ ℓ prime, L ≤ ℓ • C.I i`, scale down by `ℓ⁻¹` and invoke `ih`!
    push Not at hprim
    obtain ⟨ℓ, hℓ_prime, hL_le_ℓ⟩ := hprim
    have hℓ_ne : ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
      intro h0; have := congrArg QuaternionAlgebra.re h0; simp [hℓ_prime.ne_zero] at this
    have hℓ_qnrd : qnrd ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by simp [qnrd, hℓ_prime.ne_zero]
    set L₁ := rmul L ((ℓ : ℚ)⁻¹ : ℚ)
    have hL₁_le : L₁ ≤ C.I i := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
      obtain ⟨y, hy, hy_eq⟩ := mem_rmul.mp (hL_le_ℓ hw)
      rw [← hy_eq, mul_assoc, ← QuaternionAlgebra.coe_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hℓ_prime.ne_zero), QuaternionAlgebra.coe_one, mul_one]
      exact hy
    have hL₁_lat : IsLeftLattice (C.O 0) L₁ := by
      obtain ⟨hL_left, d₀, hd₀_pos, hd₀O, _⟩ := hL
      refine ⟨rmul_left_mul hL_left _, d₀, hd₀_pos, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have h1 : (ℓ : ℕ) • ((d₀ : ℚ) • x) ∈ L := nsmul_mem (hd₀O x hx) ℓ
        refine mem_rmul.mpr ⟨_, h1, ?_⟩
        rw [← Nat.cast_smul_eq_nsmul ℚ, QuaternionAlgebra.mul_coe_eq_smul, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hℓ_prime.ne_zero), one_smul]
      · rw [Nat.cast_smul_eq_nsmul]
        exact nsmul_mem (C.integral i (hL₁_le hy)) d₀
    have hL_eq : L = rmul L₁ (ℓ : ℚ) := by
      rw [rmul_rmul, ← QuaternionAlgebra.coe_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hℓ_prime.ne_zero), QuaternionAlgebra.coe_one, rmul_one]
    have hidx_ℓ : (rmul (C.I i) (ℓ : ℚ)).relIndex (C.I i) = ℓ ^ 4 := by
      have hrm := C.relIndex_rmul i hℓ_ne (by
        intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
        rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
        exact nsmul_mem (C.integral i hy) ℓ)
      have hmul := AddSubgroup.relIndex_mul_relIndex (rmul (C.I i) (ℓ : ℚ)) (C.I i)
        (C.O 0).toAddSubgroup (by
          intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
          rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
          exact nsmul_mem hy ℓ) (C.integral i)
      rw [relIndex_I_O0 C i] at hmul
      rw [← hmul, show qnrd ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (ℓ : ℚ) ^ 2 by simp [qnrd]] at hrm
      have hq : ((rmul (C.I i) (ℓ : ℚ)).relIndex (C.I i) : ℚ) * (C.nI i : ℚ) ^ 2 =
          ((ℓ : ℚ) ^ 4) * (C.nI i : ℚ) ^ 2 := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, hrm]; push_cast; ring
      have hq' : ((rmul (C.I i) (ℓ : ℚ)).relIndex (C.I i) : ℚ) = (ℓ : ℚ) ^ 4 :=
        mul_right_cancel₀ (pow_ne_zero 2 (C.nI_ne i)) hq
      exact_mod_cast hq'
    have hL₁_idx : L₁.relIndex (C.I i) * ℓ ^ 4 = N := by
      have hmap := AddSubgroup.relIndex_map_map_of_injective L₁ (C.I i) (mulRight_injective hℓ_qnrd)
      change (rmul L₁ (ℓ : ℚ)).relIndex (rmul (C.I i) (ℓ : ℚ)) = L₁.relIndex (C.I i) at hmap
      rw [← hL_eq] at hmap
      rw [← hmap, ← hidx_ℓ,
        AddSubgroup.relIndex_mul_relIndex L (rmul (C.I i) (ℓ : ℚ)) (C.I i) hL_le_ℓ (by
          intro z hz; obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
          rw [QuaternionAlgebra.mul_coe_eq_smul, Nat.cast_smul_eq_nsmul]
          exact nsmul_mem hy ℓ), hN]
    have hL₁_pos : 0 < L₁.relIndex (C.I i) :=
      Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, zero_mul] at hL₁_idx; omega)
    have hL₁_lt : L₁.relIndex (C.I i) < N := by
      have hℓ4 : 1 < ℓ ^ 4 := one_lt_pow₀ hℓ_prime.one_lt (by norm_num)
      nlinarith
    have hL₁_ndvd : ¬ p ∣ L₁.relIndex (C.I i) := fun hdvd ↦
      hN_ndvd (hL₁_idx ▸ dvd_mul_of_dvd_left hdvd (ℓ ^ 4))
    have hL₁_RO : rightOrder L₁ = rightOrder L := by
      ext z
      have hcomm : ∀ w : ℍ[ℚ, c₁, 0, c₃],
          w * ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * z = (w * z) * ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := fun w ↦ by
        rw [QuaternionAlgebra.mul_coe_eq_smul, QuaternionAlgebra.mul_coe_eq_smul, smul_mul_assoc]
      constructor
      · intro hz w hw
        rw [hL_eq] at hw ⊢
        obtain ⟨u, hu, rfl⟩ := mem_rmul.mp hw
        rw [hcomm u]
        exact mul_mem_rmul (hz u hu) (ℓ : ℚ)
      · intro hz u hu
        have h1 : u * ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * z ∈ L :=
          hz _ (hL_eq ▸ mul_mem_rmul hu (ℓ : ℚ))
        rw [hcomm u, hL_eq] at h1
        obtain ⟨v, hv, hv_eq⟩ := mem_rmul.mp h1
        have heq := mulRight_injective hℓ_qnrd hv_eq
        rwa [← heq]
    have hL₁_opt : ∀ z : QuadraticAlgebra ℚ (d : ℚ) 0,
        φ.1 z ∈ rightOrder L₁ ↔ z ∈ toSubalgebra d hd := fun z ↦ by
      rw [hL₁_RO]; exact hL_opt z
    obtain ⟨𝔞₁, h𝔞₁⟩ := ih (L₁.relIndex (C.I i)) hL₁_lt L₁ rfl hL₁_lat hL₁_le hL₁_ndvd hL₁_opt
    have hℓK_ne : ((ℓ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) ≠ 0 := by
      exact_mod_cast Nat.cast_ne_zero.mpr hℓ_prime.ne_zero
    let ℓu : (QuadraticAlgebra ℚ (d : ℚ) 0)ˣ := Units.mk0 ((ℓ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) hℓK_ne
    refine ⟨𝔞₁ * toPrincipalIdeal (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
      (QuadraticAlgebra ℚ (d : ℚ) 0) ℓu, ?_⟩
    rw [Units.val_mul, coe_toPrincipalIdeal, embIdealMul_spanSingleton, ← h𝔞₁, Units.val_mk0,
      show φ.1 ((ℓ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) = ((ℓ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) from
        φ.1.commutes (ℓ : ℚ), hL_eq]

/-- **Transitivity up to Atkin–Lehner**: for any two elements `e₁, e₂ : EmbClass C hd`, there
exists `c : Pic (numberFieldOrder d hd)` such that `e₂ = c • e₁` or `e₂ = alAct (c • e₁)`. -/
theorem exists_picAct_eq_or_alAct (hd_neg : d < 0) (e₁ e₂ : EmbClass C hd) :
    ∃ c : Pic (QuadraticOrder.numberFieldOrder d hd),
      picAct C hd hd_neg c e₁ = e₂ ∨ alAct C hd (picAct C hd hd_neg c e₁) = e₂ := by
  obtain ⟨i₁, φ₁, rfl⟩ := mkEmbClass_surjective C hd e₁
  obtain ⟨i₂, φ₂, rfl⟩ := mkEmbClass_surjective C hd e₂
  -- Skolem–Noether: `φ₂ = conjAlgHom g hg φ₁` for some `g ≠ 0`
  obtain ⟨g, hg_ne, hconj⟩ := exists_conj_of_algHom C.hc₁ C.hc₃ hd_neg φ₁.1 φ₂.1
  have hg_qnrd : qnrd g ≠ 0 := qnrd_ne_zero C.hc₁ C.hc₃ hg_ne
  have hφ₂_eq : φ₂.1 = conjAlgHom g hg_qnrd φ₁.1 := by
    refine AlgHom.ext fun z ↦ ?_
    rw [hconj z, conjQuat_apply, conjAlgHom_apply]
    have hinv : invQuat g = qinv g := by
      simp [invQuat, qinv, nrd_eq_qnrd]
    rw [hinv]
  -- Scale `g` by a positive integer `M` so `rmul (C.I i₂) (M • g) ≤ C.I i₁`
  obtain ⟨_, d₁, hd₁_pos, hd₁O, _⟩ := C.isLeftLattice i₁
  obtain ⟨M₀, hM₀_pos, hM₀_mem⟩ := exists_pos_nat_smul_mem_O0 C g
  set M : ℕ := d₁ * M₀
  have hM_pos : 0 < M := Nat.mul_pos hd₁_pos hM₀_pos
  set g₀ : ℍ[ℚ, c₁, 0, c₃] := (M : ℚ) • g
  have hg₀_qnrd : qnrd g₀ ≠ 0 := by
    have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have h1 : g₀ = ((M : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * g := by
      rw [QuaternionAlgebra.coe_mul_eq_smul]
    rw [h1, qnrd_mul]
    exact mul_ne_zero (by simp [qnrd, hMq]) hg_qnrd
  have hφ₂_g₀ : φ₂.1 = conjAlgHom g₀ hg₀_qnrd φ₁.1 := by
    have hMq : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have h1 : g₀ = ((M : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * g := by
      rw [QuaternionAlgebra.coe_mul_eq_smul]
    refine AlgHom.ext fun z ↦ ?_
    rw [hφ₂_eq]
    have h2 := conjAlgHom_mul (show qnrd ((M : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 by simp [qnrd, hMq])
      hg_qnrd φ₁.1
    rw [conjAlgHom_ratCast hMq] at h2
    have h3 := congrFun (congrArg DFunLike.coe h2) z
    simp only [conjAlgHom_apply, ← h1] at h3
    exact h3.symm
  set L := rmul (C.I i₂) g₀
  have hL_le : L ≤ C.I i₁ := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hz
    have h1 : y * g₀ = (d₁ : ℚ) • (y * ((M₀ : ℚ) • g)) := by
      simp only [g₀, M, Nat.cast_mul, mul_smul_comm, smul_smul]
    rw [h1]
    exact hd₁O _ ((C.O 0).mul_mem (C.integral i₂ hy) hM₀_mem)
  have hL_lat : IsLeftLattice (C.O 0) L := by
    obtain ⟨_, d₂, hd₂_pos, hd₂O, _⟩ := C.isLeftLattice i₂
    obtain ⟨M₁, hM₁_pos, hM₁_mem⟩ := exists_pos_nat_smul_mem_O0 C (qinv g₀)
    refine ⟨rmul_left_mul (C.left_mul i₂) g₀, d₂ * M₁, Nat.mul_pos hd₂_pos hM₁_pos, fun x hx ↦ ?_,
      fun y hy ↦ ?_⟩
    · have h1 : (d₂ : ℚ) • (x * ((M₁ : ℚ) • qinv g₀)) ∈ C.I i₂ :=
        hd₂O _ ((C.O 0).mul_mem hx hM₁_mem)
      refine mem_rmul.mpr ⟨_, h1, ?_⟩
      rw [smul_mul_assoc, mul_assoc x, smul_mul_assoc, qinv_mul hg₀_qnrd, mul_smul_comm, mul_one,
        smul_smul, Nat.cast_mul]
    · rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (C.integral i₁ (hL_le hy)) (d₂ * M₁)
  have hL_opt : ∀ z : QuadraticAlgebra ℚ (d : ℚ) 0,
      φ₁.1 z ∈ rightOrder L ↔ z ∈ toSubalgebra d hd := fun z ↦ by
    rw [← φ₂.2 z, hφ₂_g₀, conjAlgHom_apply]
    constructor
    · intro hz
      have h1 : g₀ * φ₁.1 z * qinv g₀ ∈ rightOrder (C.I i₂) :=
        ((rightOrderEquiv (C.I i₂) hg₀_qnrd).symm ⟨φ₁.1 z, hz⟩).2
      rwa [C.rightOrder_I i₂] at h1
    · intro hz
      have hz' : g₀ * φ₁.1 z * qinv g₀ ∈ rightOrder (C.I i₂) := by rwa [C.rightOrder_I i₂]
      have h1 : qinv g₀ * (g₀ * φ₁.1 z * qinv g₀) * g₀ ∈ rightOrder L :=
        (rightOrderEquiv (C.I i₂) hg₀_qnrd ⟨_, hz'⟩).2
      have h2 : qinv g₀ * (g₀ * φ₁.1 z * qinv g₀) * g₀ = φ₁.1 z := by
        calc qinv g₀ * (g₀ * φ₁.1 z * qinv g₀) * g₀
            = (qinv g₀ * g₀) * φ₁.1 z * (qinv g₀ * g₀) := by simp only [mul_assoc]
          _ = φ₁.1 z := by rw [qinv_mul hg₀_qnrd, one_mul, mul_one]
      rwa [h2] at h1
  -- Strip the `p`-part of `L ≤ C.I i₁` using `RamifiedPrime.exists_factor_p_part`
  rcases exists_factor_p_part C i₁ hL_lat hL_le with
    ⟨L₀, m, u, hL₀_lat, hL₀_le, hL₀_ndvd, hL_eq⟩ |
    ⟨L₀, m, u, hL₀_lat, hL₀_le, hL₀_ndvd, hL_eq⟩
  · -- Even `p`-part: `L = rmul L₀ β` with `β = u * p^m`
    set pm : ℚ := (p : ℚ) ^ m
    set β : ℍ[ℚ, c₁, 0, c₃] := ((u : C.O i₁) : ℍ[ℚ, c₁, 0, c₃]) * (pm : ℍ[ℚ, c₁, 0, c₃])
    have hu_qnrd : qnrd ((u : C.O i₁) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by rw [C.nrd_unit i₁ u]; exact one_ne_zero
    have hpm_ne : pm ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (hp_ne_zero C))
    have hβ_qnrd : qnrd β ≠ 0 := by
      rw [qnrd_mul]; exact mul_ne_zero hu_qnrd (by simp [qnrd, hpm_ne])
    let φ₁' : OptEmb (C.O i₁) d hd := conjEmb C hd i₁ u φ₁
    have hφ₁'_eq : φ₁'.1 = conjAlgHom β hβ_qnrd φ₁.1 := by
      have h1 := conjAlgHom_mul hu_qnrd (show qnrd (pm : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 by
        simp [qnrd, hpm_ne]) φ₁.1
      rw [conjAlgHom_ratCast hpm_ne] at h1
      exact h1.symm
    have hL₀_opt : ∀ z : QuadraticAlgebra ℚ (d : ℚ) 0,
        φ₁'.1 z ∈ rightOrder L₀ ↔ z ∈ toSubalgebra d hd := fun z ↦ by
      rw [← hL_opt z, hL_eq, hφ₁'_eq, conjAlgHom_apply]
      constructor
      · intro hz
        have h1 : qinv β * (β * φ₁.1 z * qinv β) * β ∈ rightOrder (rmul L₀ β) :=
          (rightOrderEquiv L₀ hβ_qnrd ⟨_, hz⟩).2
        have h2 : qinv β * (β * φ₁.1 z * qinv β) * β = φ₁.1 z := by
          calc qinv β * (β * φ₁.1 z * qinv β) * β
              = (qinv β * β) * φ₁.1 z * (qinv β * β) := by simp only [mul_assoc]
            _ = φ₁.1 z := by rw [qinv_mul hβ_qnrd, one_mul, mul_one]
        rwa [h2] at h1
      · intro hz
        exact ((rightOrderEquiv L₀ hβ_qnrd).symm ⟨φ₁.1 z, hz⟩).2
    obtain ⟨𝔞, h𝔞⟩ := exists_embIdealMul_eq_of_coprime_p C hd hd_neg i₁ φ₁' hL₀_lat hL₀_le
      hL₀_ndvd hL₀_opt
    have hrmul_eq : embIdealMul C hd i₁ φ₁'.1 𝔞.1 = rmul (C.I i₂) (g₀ * qinv β) := by
      rw [← h𝔞, ← rmul_rmul]
      have := congrArg (fun S ↦ rmul S (qinv β)) hL_eq
      simpa only [L, rmul_rmul, mul_qinv hβ_qnrd, rmul_one] using this.symm
    have hγ : qnrd (g₀ * qinv β) ≠ 0 := by
      rw [qnrd_mul, qnrd_qinv]; exact mul_ne_zero hg₀_qnrd (inv_ne_zero hβ_qnrd)
    refine ⟨ClassGroup.mk (QuadraticAlgebra ℚ (d : ℚ) 0) 𝔞, Or.inl ?_⟩
    have hmk_eq : mkEmbClass C hd i₁ φ₁ = mkEmbClass C hd i₁ φ₁' :=
      (mkEmbClass_eq_iff C hd).mpr ⟨u, rfl⟩
    rw [hmk_eq, picAct_mk, idealAct_mk, idealActRep_eq_of_rmul C hd hd_neg 𝔞 hγ hrmul_eq]
    refine congrArg (mkEmbClass C hd i₂) (Subtype.ext ?_)
    have hprod : g₀ * qinv β * β = g₀ := by rw [mul_assoc, qinv_mul hβ_qnrd, mul_one]
    have hcomp := conjAlgHom_mul hγ hβ_qnrd φ₁.1
    refine AlgHom.ext fun z ↦ ?_
    change conjAlgHom (g₀ * qinv β) hγ φ₁'.1 z = φ₂.1 z
    rw [hφ₁'_eq, hφ₂_g₀]
    have hz := congrFun (congrArg DFunLike.coe hcomp) z
    dsimp only [conjAlgHom_apply] at hz ⊢
    rw [← hz, hprod]
  · -- Odd `p`-part: `L = rmul L₀ β` with `β = alElem C i₁ * u * p^m`
    set α := alElem C i₁
    have hα_qnrd : qnrd α ≠ 0 := qnrd_alElem_ne_zero C i₁
    have hu_qnrd : qnrd ((u : C.O i₁) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by rw [C.nrd_unit i₁ u]; exact one_ne_zero
    set pm : ℚ := (p : ℚ) ^ m
    have hpm_ne : pm ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (hp_ne_zero C))
    set β : ℍ[ℚ, c₁, 0, c₃] := α * ((u : C.O i₁) : ℍ[ℚ, c₁, 0, c₃]) * (pm : ℍ[ℚ, c₁, 0, c₃])
    have hβ_qnrd : qnrd β ≠ 0 := by
      rw [qnrd_mul, qnrd_mul]
      exact mul_ne_zero (mul_ne_zero hα_qnrd hu_qnrd) (by simp [qnrd, hpm_ne])
    let φ₁' : OptEmb (C.O (alPerm C i₁)) d hd := alEmb C hd i₁ (conjEmb C hd i₁ u φ₁)
    have hφ₁'_eq : φ₁'.1 = conjAlgHom β hβ_qnrd φ₁.1 := by
      have h1 := conjAlgHom_mul (show qnrd (α * ((u : C.O i₁) : ℍ[ℚ, c₁, 0, c₃])) ≠ 0 by
        rw [qnrd_mul]; exact mul_ne_zero hα_qnrd hu_qnrd)
        (show qnrd (pm : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 by simp [qnrd, hpm_ne]) φ₁.1
      rw [conjAlgHom_ratCast hpm_ne, conjAlgHom_mul hα_qnrd hu_qnrd] at h1
      exact h1.symm
    have hL₀_opt : ∀ z : QuadraticAlgebra ℚ (d : ℚ) 0,
        φ₁'.1 z ∈ rightOrder L₀ ↔ z ∈ toSubalgebra d hd := fun z ↦ by
      rw [← hL_opt z, hL_eq, hφ₁'_eq, conjAlgHom_apply]
      constructor
      · intro hz
        have h1 : qinv β * (β * φ₁.1 z * qinv β) * β ∈ rightOrder (rmul L₀ β) :=
          (rightOrderEquiv L₀ hβ_qnrd ⟨_, hz⟩).2
        have h2 : qinv β * (β * φ₁.1 z * qinv β) * β = φ₁.1 z := by
          calc qinv β * (β * φ₁.1 z * qinv β) * β
              = (qinv β * β) * φ₁.1 z * (qinv β * β) := by simp only [mul_assoc]
            _ = φ₁.1 z := by rw [qinv_mul hβ_qnrd, one_mul, mul_one]
        rwa [h2] at h1
      · intro hz
        exact ((rightOrderEquiv L₀ hβ_qnrd).symm ⟨φ₁.1 z, hz⟩).2
    obtain ⟨𝔞, h𝔞⟩ := exists_embIdealMul_eq_of_coprime_p C hd hd_neg (alPerm C i₁) φ₁' hL₀_lat hL₀_le
      hL₀_ndvd hL₀_opt
    have hrmul_eq : embIdealMul C hd (alPerm C i₁) φ₁'.1 𝔞.1 = rmul (C.I i₂) (g₀ * qinv β) := by
      rw [← h𝔞, ← rmul_rmul]
      have := congrArg (fun S ↦ rmul S (qinv β)) hL_eq
      simpa only [L, rmul_rmul, mul_qinv hβ_qnrd, rmul_one] using this.symm
    have hγ : qnrd (g₀ * qinv β) ≠ 0 := by
      rw [qnrd_mul, qnrd_qinv]; exact mul_ne_zero hg₀_qnrd (inv_ne_zero hβ_qnrd)
    refine ⟨ClassGroup.mk (QuadraticAlgebra ℚ (d : ℚ) 0) 𝔞, Or.inr ?_⟩
    rw [alAct_picAct]
    have hmk_eq : mkEmbClass C hd i₁ φ₁ = mkEmbClass C hd i₁ (conjEmb C hd i₁ u φ₁) :=
      (mkEmbClass_eq_iff C hd).mpr ⟨u, rfl⟩
    rw [hmk_eq, alAct_mk, picAct_mk, idealAct_mk, idealActRep_eq_of_rmul C hd hd_neg 𝔞 hγ hrmul_eq]
    refine congrArg (mkEmbClass C hd i₂) (Subtype.ext ?_)
    have hprod : g₀ * qinv β * β = g₀ := by rw [mul_assoc, qinv_mul hβ_qnrd, mul_one]
    have hcomp := conjAlgHom_mul hγ hβ_qnrd φ₁.1
    refine AlgHom.ext fun z ↦ ?_
    change conjAlgHom (g₀ * qinv β) hγ φ₁'.1 z = φ₂.1 z
    rw [hφ₁'_eq, hφ₂_g₀]
    have hz := congrFun (congrArg DFunLike.coe hcomp) z
    dsimp only [conjAlgHom_apply] at hz ⊢
    rw [← hz, hprod]

end Transitivity

end TauTrack.Corners.Embeddings
