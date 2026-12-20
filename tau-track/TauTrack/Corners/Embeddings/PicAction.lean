module

public import TauTrack.Corners.Embeddings.RamifiedPrime
public import TauTrack.Corners.Trace.ClassGroup
public import TauTrack.GrossZagier.QuadFieldConj
public import Mathlib.GroupTheory.GroupAction.Quotient
import all Mathlib.Algebra.Algebra.Subalgebra.Basic
import all Mathlib.Algebra.Star.Subalgebra
import all Mathlib.FieldTheory.IntermediateField.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Field

/-!
# The unit-conjugation quotient, Atkin–Lehner involution, and free `Pic(O_d)` action

Let `C : MassFormula.ClassList p c₁ c₃ h` be a class list of `B_{p,∞} = ℍ[ℚ, c₁, 0, c₃]` (`p` an
odd prime), and let `d < 0` be a negative discriminant (`d % 4 = 0 ∨ d % 4 = 1`) with quadratic
order `O_d = TauCeti.QuadraticOrder.numberFieldOrder d hd` in `K = QuadraticAlgebra ℚ (d : ℚ) 0`.

This module constructs the group actions underlying Eichler's optimal-embedding theorem:

1. **Unit-conjugation action and orbit–stabilizer formula**:
   * `(C.O i)ˣ` acts on `OptEmb (C.O i) d hd` by inner conjugation `u • φ = (z ↦ u φ(z) u⁻¹)`.
   * `stabilizerEquivUnits`: by `QuadFieldConj.centralizer_K_in_quat` and optimality, the
     stabilizer of every `φ : OptEmb (C.O i) d hd` is canonically isomorphic to `O_dˣ`.
   * `EmbOrbit C d hd i` and `orbitCount C d hd i := Nat.card (EmbOrbit C d hd i)`:
     `natCard_optEmb_mul_units_eq` proves
     `Nat.card (OptEmb (C.O i) d hd) * Nat.card O_dˣ = (2 * C.w i) * orbitCount C d hd i`.
   * `EmbClass C d hd := Σ i : Fin h, EmbOrbit C d hd i`, with
     `natCard_embClass_eq_sum : Nat.card (EmbClass C d hd) = ∑ i, orbitCount C d hd i`.
2. **Atkin–Lehner involution `alAct`**:
   * `alAct : EmbClass C d hd → EmbClass C d hd` sends `[i, φ]` to
     `[alPerm C i, conjAlgHom (alElem C i) _ φ]`, and is involutive (`alAct_involutive`).
3. **Free `Pic(O_d)` action**:
   * `embIdealMul C i φ 𝔞`: for an invertible fractional `O_d`-ideal `𝔞`, the left `C.O 0`-lattice
     `C.I i · φ(𝔞)`.
   * `rightOrder_embIdealMul_inter`: `φ(z) ∈ rightOrder (embIdealMul C i φ 𝔞) ↔ z ∈ O_d`.
   * `picAct : Pic (numberFieldOrder d hd) → EmbClass C d hd → EmbClass C d hd`:
     writes `embIdealMul C i φ 𝔞 = rmul (C.I j) g` via `C.classOf_surjective_unconditional` and
     maps `[i, φ] ↦ [j, conjAlgHom g _ φ]`.
   * `picAct_one`, `picAct_mul`, `alAct_picAct` (commutes with `alAct`), and `picAct_free`
     (`c • x = x → c = 1`).

Classical (recalled): M. Eichler (1955); J. Voight, *Quaternion Algebras*, §30.3–30.4. No novelty is
claimed.
-/

@[expose] public section

open Quaternion
open scoped nonZeroDivisors

namespace TauTrack.Corners.Embeddings

open TauTrack.GrossZagier TauTrack.GrossZagier.QuadFieldConj
open TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.MassFormula
open TauTrack.MassFormula.Residue (IntOrder nrdZ trdZ)
open TauCeti TauCeti.QuadraticOrder TauCeti.GlobalNumberFields

variable {c₁ c₃ : ℚ}

/-! ## Helper: negative discriminant is non-square -/

theorem not_isSquare_of_neg {d : ℤ} (hd_neg : d < 0) : ¬ IsSquare d := by
  rintro ⟨r, hr⟩
  nlinarith [mul_self_nonneg r]

/-- `Fact (¬ IsSquare d)` from `d < 0`. -/
theorem fact_not_isSquare_of_neg {d : ℤ} (hd_neg : d < 0) : Fact (¬ IsSquare d) :=
  ⟨not_isSquare_of_neg hd_neg⟩

/-! ## Conjugation of `ℚ`-algebra homomorphisms -/

section ConjAlgHom

/-- Inner conjugation of `φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]` by `g`
(`qnrd g ≠ 0`): `z ↦ g * φ(z) * qinv g`. -/
def conjAlgHom {d : ℤ} (g : ℍ[ℚ, c₁, 0, c₃]) (hg : qnrd g ≠ 0)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) :
    QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃] where
  toFun z := g * φ z * qinv g
  map_one' := by rw [map_one, mul_one, mul_qinv hg]
  map_mul' a b := by
    rw [map_mul]
    calc g * (φ a * φ b) * qinv g
        = g * φ a * 1 * φ b * qinv g := by simp only [mul_assoc, mul_one]
      _ = g * φ a * (qinv g * g) * φ b * qinv g := by rw [qinv_mul hg]
      _ = g * φ a * qinv g * (g * φ b * qinv g) := by simp only [mul_assoc]
  map_zero' := by rw [map_zero, mul_zero, zero_mul]
  map_add' a b := by rw [map_add, mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes]
    change g * (r : ℍ[ℚ, c₁, 0, c₃]) * qinv g = (r : ℍ[ℚ, c₁, 0, c₃])
    rw [QuaternionAlgebra.mul_coe_eq_smul, smul_mul_assoc, mul_qinv hg,
      ← QuaternionAlgebra.coe_mul_eq_smul, mul_one]

@[simp]
theorem conjAlgHom_apply {d : ℤ} (g : ℍ[ℚ, c₁, 0, c₃]) (hg : qnrd g ≠ 0)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) (z : QuadraticAlgebra ℚ (d : ℚ) 0) :
    conjAlgHom g hg φ z = g * φ z * qinv g := rfl

theorem conjAlgHom_one {d : ℤ} (h1 : qnrd (1 : ℍ[ℚ, c₁, 0, c₃]) ≠ 0)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) :
    conjAlgHom 1 h1 φ = φ := by
  refine AlgHom.ext fun z ↦ ?_
  have hqi : qinv (1 : ℍ[ℚ, c₁, 0, c₃]) = 1 := by simp [qinv, qnrd]
  simp [hqi]

theorem conjAlgHom_mul {d : ℤ} {g₁ g₂ : ℍ[ℚ, c₁, 0, c₃]} (h₁ : qnrd g₁ ≠ 0) (h₂ : qnrd g₂ ≠ 0)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) :
    conjAlgHom (g₁ * g₂) (by rw [qnrd_mul]; exact mul_ne_zero h₁ h₂) φ =
      conjAlgHom g₁ h₁ (conjAlgHom g₂ h₂ φ) := by
  refine AlgHom.ext fun z ↦ ?_
  have hq : qinv (g₁ * g₂) = qinv g₂ * qinv g₁ := by
    simp only [qinv, qnrd_mul, star_mul, _root_.mul_inv_rev, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  simp only [conjAlgHom_apply, hq, mul_assoc]

theorem conjAlgHom_ratCast {d : ℤ} {r : ℚ} (hr : r ≠ 0)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) :
    conjAlgHom ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) (by simp [qnrd, hr]) φ = φ := by
  refine AlgHom.ext fun z ↦ ?_
  simp only [conjAlgHom_apply, qinv, qnrd, QuaternionAlgebra.re_coe, QuaternionAlgebra.imI_coe,
    QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imK_coe, QuaternionAlgebra.star_coe]
  simp only [zero_pow two_ne_zero, mul_zero, sub_zero, add_zero]
  rw [QuaternionAlgebra.coe_mul_eq_smul, mul_smul_comm, QuaternionAlgebra.mul_coe_eq_smul,
    smul_smul, smul_smul]
  have h1 : (r ^ 2)⁻¹ * r * r = 1 := by field_simp [hr]
  rw [h1, one_smul]

theorem qinv_unit {O : Subring ℍ[ℚ, c₁, 0, c₃]} (_hO : IntOrder O) (u : Oˣ) :
    qinv ((u : O) : ℍ[ℚ, c₁, 0, c₃]) = (((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) := by
  have hun : qnrd ((u : O) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
    have h1 : ((u : O) : ℍ[ℚ, c₁, 0, c₃]) * (((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    have h2 := congrArg qnrd h1
    rw [qnrd_mul, show qnrd (1 : ℍ[ℚ, c₁, 0, c₃]) = 1 by simp [qnrd]] at h2
    exact left_ne_zero_of_mul_eq_one h2
  have h1 : ((u : O) : ℍ[ℚ, c₁, 0, c₃]) * (((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  calc qinv ((u : O) : ℍ[ℚ, c₁, 0, c₃])
      = qinv ((u : O) : ℍ[ℚ, c₁, 0, c₃]) * 1 := (mul_one _).symm
    _ = qinv ((u : O) : ℍ[ℚ, c₁, 0, c₃]) *
          (((u : O) : ℍ[ℚ, c₁, 0, c₃]) * (((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃])) := by rw [h1]
    _ = (((u⁻¹ : Oˣ) : O) : ℍ[ℚ, c₁, 0, c₃]) := by rw [← mul_assoc, qinv_mul hun, one_mul]

/-- Optimality is preserved by any conjugation mapping `O₁` onto `O₂`. -/
theorem isOptimalEmb_conjAlgHom {O₁ O₂ : Subring ℍ[ℚ, c₁, 0, c₃]} {d : ℤ}
    {hd : d % 4 = 0 ∨ d % 4 = 1} {g : ℍ[ℚ, c₁, 0, c₃]} (hg : qnrd g ≠ 0)
    (hconj : ∀ x : ℍ[ℚ, c₁, 0, c₃], x ∈ O₁ ↔ g * x * qinv g ∈ O₂)
    {φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]}
    (hφ : IsOptimalEmb O₁ d hd φ) :
    IsOptimalEmb O₂ d hd (conjAlgHom g hg φ) := by
  intro z
  rw [conjAlgHom_apply, ← hconj, hφ z]

end ConjAlgHom

/-! ## Unit-conjugation action on `OptEmb (C.O i) d hd` and orbit–stabilizer -/

section UnitAction

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)
variable {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1)

/-- Inner conjugation of an optimal embedding `φ : OptEmb (C.O i) d hd` by a unit `u : (C.O i)ˣ`. -/
def conjEmb (i : Fin h) (u : (C.O i)ˣ) (φ : OptEmb (C.O i) d hd) : OptEmb (C.O i) d hd :=
  have hu : qnrd ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by rw [C.nrd_unit i u]; exact one_ne_zero
  ⟨conjAlgHom ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) hu φ.1,
    isOptimalEmb_conjAlgHom hu (fun x ↦ by
      have hqi := qinv_unit (classList_intOrder C i) u
      rw [hqi]
      constructor
      · intro hx
        exact (C.O i).mul_mem ((C.O i).mul_mem (u : C.O i).2 hx)
          ((u⁻¹ : (C.O i)ˣ) : C.O i).2
      · intro hx
        have h1 : (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
            (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * x *
              (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
            ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ∈ C.O i :=
          (C.O i).mul_mem ((C.O i).mul_mem ((u⁻¹ : (C.O i)ˣ) : C.O i).2 hx) (u : C.O i).2
        have hmul1 : (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
            ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
          rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
        have heq : (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
            (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * x *
              (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
            ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = x := by
          calc (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
                (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * x *
                  (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
                ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])
              = ((((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
                  ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) * x *
                ((((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
                  ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) := by simp only [mul_assoc]
            _ = x := by rw [hmul1, one_mul, mul_one]
        rwa [heq] at h1) φ.2⟩

/-- `MulAction` of `(C.O i)ˣ` on `OptEmb (C.O i) d hd` by inner conjugation. -/
@[instance_reducible]
def unitMulAction (i : Fin h) : MulAction (C.O i)ˣ (OptEmb (C.O i) d hd) where
  smul := conjEmb C hd i
  one_smul φ := Subtype.ext <| AlgHom.ext fun z ↦ by
    change ((1 : (C.O i)ˣ) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 z * qinv ((1 : (C.O i)ˣ) : ℍ[ℚ, c₁, 0, c₃]) =
      φ.1 z
    have hqi : qinv (1 : ℍ[ℚ, c₁, 0, c₃]) = 1 := by simp [qinv, qnrd]
    simp [hqi]
  mul_smul u₁ u₂ φ := Subtype.ext <| AlgHom.ext fun z ↦ by
    have h1 : qnrd ((u₁ : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by rw [C.nrd_unit i u₁]; exact one_ne_zero
    have h2 : qnrd ((u₂ : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by rw [C.nrd_unit i u₂]; exact one_ne_zero
    have hmul : (((u₁ * u₂ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) =
        ((u₁ : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((u₂ : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [Units.val_mul, Subring.coe_mul]
    change (((u₁ * u₂ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 z *
        qinv (((u₁ * u₂ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) =
      ((u₁ : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
        (((u₂ : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 z * qinv ((u₂ : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
        qinv ((u₁ : C.O i) : ℍ[ℚ, c₁, 0, c₃])
    rw [hmul]
    exact congrFun (congrArg DFunLike.coe (conjAlgHom_mul h1 h2 φ.1)) z

/-- Finiteness of `OptEmb (C.O i) d hd` for `d < 0`. -/
theorem finite_optEmb (i : Fin h) (hd_neg : d < 0) : Finite (OptEmb (C.O i) d hd) := by
  have hO := classList_intOrder C i
  have h4 : (4 : ℤ) ∣ d ^ 2 - d := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
    rcases hq with rfl | rfl
    · exact ⟨4 * q ^ 2 - q, by ring⟩
    · exact ⟨4 * q ^ 2 + q, by ring⟩
  have hnn : 0 ≤ (d ^ 2 - d) / 4 := by
    have hpos : 0 ≤ d ^ 2 - d := by nlinarith
    exact Int.ediv_nonneg hpos (by norm_num)
  set m : ℕ := ((d ^ 2 - d) / 4).toNat
  have hm : (m : ℤ) = (d ^ 2 - d) / 4 := Int.toNat_of_nonneg hnn
  have hfin : {x : C.O i | nrdZ x = (m : ℤ)}.Finite := classList_finite_norm_shell C i m
  have : Finite {x : C.O i // nrdZ x = (m : ℤ)} := hfin.to_subtype
  let f : OptEmb (C.O i) d hd → {x : C.O i // nrdZ x = (m : ℤ)} := fun φ ↦
    let p := optEmbEquivPrimitive hO hd_neg hd φ
    ⟨p.1, by rw [hm]; exact p.2.2.1⟩
  have hf : Function.Injective f := fun φ₁ φ₂ heq ↦ by
    have hval : ((optEmbEquivPrimitive hO hd_neg hd) φ₁).1 =
        ((optEmbEquivPrimitive hO hd_neg hd) φ₂).1 :=
      congrArg (fun x : {x : C.O i // nrdZ x = (m : ℤ)} ↦ x.1) heq
    exact (optEmbEquivPrimitive hO hd_neg hd).injective (Subtype.ext hval)
  exact Finite.of_injective f hf

/-- **The stabilizer of any optimal embedding `φ : OptEmb (C.O i) d hd` under `(C.O i)ˣ` is
canonically isomorphic to `(toSubalgebra d hd)ˣ`.** -/
noncomputable def stabilizerEquivUnits (i : Fin h) (hd_neg : d < 0)
    (φ : OptEmb (C.O i) d hd) :
    @MulAction.stabilizer (C.O i)ˣ (OptEmb (C.O i) d hd) _ (unitMulAction C hd i) φ ≃*
      (QuadraticOrder.toSubalgebra d hd)ˣ := by
  letI := unitMulAction C hd i
  have hφ_inj : Function.Injective φ.1 := by
    have : Fact (¬ IsSquare d) := fact_not_isSquare_of_neg hd_neg
    exact φ.1.toRingHom.injective
  -- Map `O_dˣ → stabilizer`
  let toStab : (QuadraticOrder.toSubalgebra d hd)ˣ →*
      MulAction.stabilizer (C.O i)ˣ φ :=
    { toFun := fun a ↦
        let uVal : C.O i := ⟨φ.1 (a : QuadraticOrder.toSubalgebra d hd),
          (φ.2 _).mpr (a : QuadraticOrder.toSubalgebra d hd).2⟩
        let uInv : C.O i := ⟨φ.1 ((a⁻¹ : (QuadraticOrder.toSubalgebra d hd)ˣ) :
            QuadraticOrder.toSubalgebra d hd),
          (φ.2 _).mpr ((a⁻¹ : (QuadraticOrder.toSubalgebra d hd)ˣ) :
            QuadraticOrder.toSubalgebra d hd).2⟩
        let u : (C.O i)ˣ :=
          { val := uVal
            inv := uInv
            val_inv := Subtype.ext <| by
              show φ.1 (a : QuadraticOrder.toSubalgebra d hd) *
                  φ.1 ((a⁻¹ : (QuadraticOrder.toSubalgebra d hd)ˣ) :
                    QuadraticOrder.toSubalgebra d hd) = 1
              rw [← map_mul, ← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one, map_one]
            inv_val := Subtype.ext <| by
              show φ.1 ((a⁻¹ : (QuadraticOrder.toSubalgebra d hd)ˣ) :
                    QuadraticOrder.toSubalgebra d hd) *
                  φ.1 (a : QuadraticOrder.toSubalgebra d hd) = 1
              rw [← map_mul, ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one, map_one] }
        ⟨u, Subtype.ext <| AlgHom.ext fun z ↦ by
          show ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 z * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) =
            φ.1 z
          rw [qinv_unit (classList_intOrder C i) u]
          show φ.1 (a : QuadraticOrder.toSubalgebra d hd) * φ.1 z *
              φ.1 ((a⁻¹ : (QuadraticOrder.toSubalgebra d hd)ˣ) :
                QuadraticOrder.toSubalgebra d hd) = φ.1 z
          rw [← map_mul, ← map_mul, mul_right_comm, ← Subalgebra.coe_mul, Units.mul_inv,
            Subalgebra.coe_one, one_mul]⟩
      map_one' := Subtype.ext (Units.ext (Subtype.ext (map_one φ.1)))
      map_mul' := fun a b ↦ Subtype.ext (Units.ext (Subtype.ext (map_mul φ.1 _ _))) }
  have hbij : Function.Bijective toStab := by
    constructor
    · intro a b hab
      apply Units.ext
      apply Subtype.ext
      exact hφ_inj (congrArg (fun x ↦ ((x.1 : C.O i) : ℍ[ℚ, c₁, 0, c₃])) hab)
    · rintro ⟨u, hu⟩
      have hcomm : ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩ =
          φ.1 ⟨0, 1⟩ * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
        have h1 := congrFun (congrArg (fun (ψ : OptEmb (C.O i) d hd) ↦ (ψ.1 : _ → _)) hu) ⟨0, 1⟩
        change ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩ *
            qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = φ.1 ⟨0, 1⟩ at h1
        have hun : qnrd ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by
          rw [C.nrd_unit i u]; exact one_ne_zero
        have h2 := congrArg (· * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) h1
        simpa only [mul_assoc, qinv_mul hun, mul_one] using h2
      obtain ⟨a, ha⟩ := centralizer_K_in_quat C.hc₁.ne C.hc₃.ne hd_neg φ.1 hcomm
      have hcomm_inv : (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩ =
          φ.1 ⟨0, 1⟩ * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
        have h1 : ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
            (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
          rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
        have h2 : (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
            ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
          rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
        calc (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩
            = (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
                (φ.1 ⟨0, 1⟩ * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
                (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
              simp only [mul_assoc, h1, mul_one]
          _ = (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
                (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 ⟨0, 1⟩) *
                (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by rw [← hcomm]
          _ = φ.1 ⟨0, 1⟩ * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
              rw [← mul_assoc (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]), h2, one_mul]
      obtain ⟨b, hb⟩ := centralizer_K_in_quat C.hc₁.ne C.hc₃.ne hd_neg φ.1 hcomm_inv
      have haO : a ∈ QuadraticOrder.toSubalgebra d hd := (φ.2 a).mp (ha ▸ (u : C.O i).2)
      have hbO : b ∈ QuadraticOrder.toSubalgebra d hd :=
        (φ.2 b).mp (hb ▸ ((u⁻¹ : (C.O i)ˣ) : C.O i).2)
      have hab1 : a * b = 1 := hφ_inj <| by
        rw [map_mul, ha, hb, map_one, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
      have hba1 : b * a = 1 := hφ_inj <| by
        rw [map_mul, ha, hb, map_one, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
      let au : (QuadraticOrder.toSubalgebra d hd)ˣ :=
        { val := ⟨a, haO⟩
          inv := ⟨b, hbO⟩
          val_inv := Subtype.ext hab1
          inv_val := Subtype.ext hba1 }
      exact ⟨au, Subtype.ext (Units.ext (Subtype.ext ha))⟩
  exact (MulEquiv.ofBijective toStab hbij).symm

/-- The orbit equivalence relation of `(C.O i)ˣ` acting on `OptEmb (C.O i) d hd`. -/
def embOrbitSetoid (i : Fin h) : Setoid (OptEmb (C.O i) d hd) :=
  @MulAction.orbitRel (C.O i)ˣ (OptEmb (C.O i) d hd) _ (unitMulAction C hd i)

/-- The set of `(C.O i)ˣ`-conjugacy orbits of optimal embeddings of `O_d` into `C.O i`. -/
def EmbOrbit (i : Fin h) : Type :=
  Quotient (embOrbitSetoid C hd i)

/-- `m_i(d) := #(OptEmb (C.O i) d hd / (C.O i)ˣ)`. -/
noncomputable def orbitCount (i : Fin h) : ℕ :=
  Nat.card (EmbOrbit C hd i)

/-- **Orbit–stabilizer identity for optimal embeddings**:
`#OptEmb(O_i, O_d) · #O_d^× = (2 w_i) · m_i(d)`. -/
theorem natCard_optEmb_mul_units_eq (i : Fin h) (hd_neg : d < 0) :
    Nat.card (OptEmb (C.O i) d hd) * Nat.card (QuadraticOrder.toSubalgebra d hd)ˣ =
      (2 * C.w i) * orbitCount C hd i := by
  let _ : MulAction (C.O i)ˣ (OptEmb (C.O i) d hd) := unitMulAction C hd i
  have : Finite (OptEmb (C.O i) d hd) := finite_optEmb C hd i hd_neg
  have : Finite (EmbOrbit C hd i) := Quotient.finite _
  have : Fintype (OptEmb (C.O i) d hd) := Fintype.ofFinite _
  have : Fintype (C.O i)ˣ := Fintype.ofFinite _
  have : Fintype (EmbOrbit C hd i) := Fintype.ofFinite _
  classical
  have horb : ∀ φ : OptEmb (C.O i) d hd,
      Nat.card (MulAction.orbit (C.O i)ˣ φ) * Nat.card (QuadraticOrder.toSubalgebra d hd)ˣ =
        2 * C.w i := by
    intro φ
    have heq := MulAction.orbitEquivQuotientStabilizer (C.O i)ˣ φ
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (MulAction.stabilizer (C.O i)ˣ φ)
    rw [← Nat.card_congr (stabilizerEquivUnits C hd i hd_neg φ).toEquiv,
      Nat.card_congr heq, ← hlag, C.card_units i]
  -- Partition `OptEmb` into its `(C.O i)ˣ`-orbits
  let q : OptEmb (C.O i) d hd → EmbOrbit C hd i := Quotient.mk (embOrbitSetoid C hd i)
  have hsum : (Finset.univ : Finset (OptEmb (C.O i) d hd)).card =
      ∑ o : EmbOrbit C hd i, (Finset.univ.filter (fun φ : OptEmb (C.O i) d hd ↦ q φ = o)).card :=
    Finset.card_eq_sum_card_fiberwise (f := q) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  have hfib : ∀ o : EmbOrbit C hd i,
      (Finset.univ.filter (fun φ : OptEmb (C.O i) d hd ↦ q φ = o)).card *
        Nat.card (QuadraticOrder.toSubalgebra d hd)ˣ = 2 * C.w i := by
    intro o
    induction o using Quotient.inductionOn with
    | h φ₀ =>
      have hcard : (Finset.univ.filter (fun φ : OptEmb (C.O i) d hd ↦ q φ = q φ₀)).card =
          Nat.card (MulAction.orbit (C.O i)ˣ φ₀) := by
        rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
        refine Nat.card_congr ?_
        refine
          { toFun := fun ⟨φ, hφ⟩ ↦
              ⟨φ, by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
                exact (Quotient.eq (r := embOrbitSetoid C hd i)).mp hφ⟩
            invFun := fun ⟨φ, hφ⟩ ↦
              ⟨φ, by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                exact (Quotient.eq (r := embOrbitSetoid C hd i)).mpr hφ⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hcard]
      exact horb φ₀
  rw [Nat.card_eq_fintype_card, show Fintype.card (OptEmb (C.O i) d hd) =
    (Finset.univ : Finset (OptEmb (C.O i) d hd)).card from rfl, hsum, Finset.sum_mul]
  calc ∑ o : EmbOrbit C hd i,
        (Finset.univ.filter (fun φ : OptEmb (C.O i) d hd ↦ q φ = o)).card *
          Nat.card (QuadraticOrder.toSubalgebra d hd)ˣ
      = ∑ _o : EmbOrbit C hd i, 2 * C.w i := Finset.sum_congr rfl fun o _ ↦ hfib o
    _ = (2 * C.w i) * orbitCount C hd i := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, orbitCount,
          Nat.card_eq_fintype_card, mul_comm]

/-- Rational form of the orbit–stabilizer identity:
`#OptEmb(O_i, O_d) / (2 w_i) = m_i(d) / #O_d^×`. -/
theorem natCard_optEmb_div_two_w (i : Fin h) (hd_neg : d < 0) :
    (Nat.card (OptEmb (C.O i) d hd) : ℚ) / (2 * C.w i) =
      (orbitCount C hd i : ℚ) / Nat.card (QuadraticOrder.toSubalgebra d hd)ˣ := by
  have hu : (Nat.card (QuadraticOrder.toSubalgebra d hd)ˣ : ℚ) ≠ 0 := by
    rw [QuadraticOrder.card_units_of_neg d hd hd_neg]
    split_ifs <;> norm_num
  have hw : (2 * (C.w i : ℚ)) ≠ 0 := by have := C.w_pos i; positivity
  rw [div_eq_div_iff hw hu]
  have hnat := natCard_optEmb_mul_units_eq C hd i hd_neg
  have hq : ((Nat.card (OptEmb (C.O i) d hd) *
      Nat.card (QuadraticOrder.toSubalgebra d hd)ˣ : ℕ) : ℚ) =
      (((2 * C.w i) * orbitCount C hd i : ℕ) : ℚ) := by exact_mod_cast hnat
  push_cast at hq
  linarith

/-- The disjoint union of all `(C.O i)ˣ`-orbits of optimal embeddings of `O_d` across `i : Fin h`. -/
abbrev EmbClass : Type :=
  Σ i : Fin h, EmbOrbit C hd i

/-- Canonical constructor of an element of `EmbClass C hd` from `(i, φ)`. -/
def mkEmbClass (i : Fin h) (φ : OptEmb (C.O i) d hd) : EmbClass C hd :=
  ⟨i, Quotient.mk (embOrbitSetoid C hd i) φ⟩

theorem mkEmbClass_eq_iff {i : Fin h} {φ ψ : OptEmb (C.O i) d hd} :
    mkEmbClass C hd i φ = mkEmbClass C hd i ψ ↔
      ∃ u : (C.O i)ˣ, conjEmb C hd i u φ = ψ := by
  let _ : MulAction (C.O i)ˣ (OptEmb (C.O i) d hd) := unitMulAction C hd i
  constructor
  · intro heq
    have hq : Quotient.mk (embOrbitSetoid C hd i) φ = Quotient.mk (embOrbitSetoid C hd i) ψ :=
      eq_of_heq (Sigma.mk.inj heq).2
    obtain ⟨u, hu⟩ := (Quotient.eq (r := embOrbitSetoid C hd i)).mp hq
    refine ⟨u⁻¹, ?_⟩
    change u⁻¹ • φ = ψ
    have hu' : u • ψ = φ := hu
    rw [← hu', inv_smul_smul]
  · rintro ⟨u, hu⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (Quotient.eq (r := embOrbitSetoid C hd i)).mpr ⟨u⁻¹, by
      change u⁻¹ • ψ = φ
      have hu' : u • φ = ψ := hu
      rw [← hu', inv_smul_smul]⟩

theorem mkEmbClass_surjective (x : EmbClass C hd) :
    ∃ (i : Fin h) (φ : OptEmb (C.O i) d hd), mkEmbClass C hd i φ = x := by
  rcases x with ⟨i, q⟩
  induction q using Quotient.inductionOn with
  | h φ => exact ⟨i, φ, rfl⟩

theorem finite_embClass (hd_neg : d < 0) : Finite (EmbClass C hd) := by
  have : ∀ i : Fin h, Finite (EmbOrbit C hd i) := fun i ↦ by
    have := finite_optEmb C hd i hd_neg
    exact Quotient.finite _
  infer_instance

theorem natCard_embClass_eq_sum (hd_neg : d < 0) :
    Nat.card (EmbClass C hd) = ∑ i : Fin h, orbitCount C hd i := by
  have : ∀ i : Fin h, Finite (EmbOrbit C hd i) := fun i ↦ by
    have := finite_optEmb C hd i hd_neg
    exact Quotient.finite _
  exact Nat.card_sigma

end UnitAction

/-! ## The Atkin–Lehner involution `alAct` on `EmbClass C hd` -/

section AtkinLehnerAction

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)
variable {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1)

/-- Atkin–Lehner conjugation on an individual optimal embedding. -/
noncomputable def alEmb (i : Fin h) (φ : OptEmb (C.O i) d hd) :
    OptEmb (C.O (alPerm C i)) d hd :=
  ⟨conjAlgHom (alElem C i) (qnrd_alElem_ne_zero C i) φ.1,
    isOptimalEmb_conjAlgHom (qnrd_alElem_ne_zero C i) (conj_alElem_mem_iff C i) φ.2⟩

theorem alAct_wellDef (i : Fin h) (φ₁ φ₂ : OptEmb (C.O i) d hd)
    (hrel : (embOrbitSetoid C hd i).r φ₁ φ₂) :
    mkEmbClass C hd (alPerm C i) (alEmb C hd i φ₁) =
      mkEmbClass C hd (alPerm C i) (alEmb C hd i φ₂) := by
  let _ : MulAction (C.O i)ˣ (OptEmb (C.O i) d hd) := unitMulAction C hd i
  obtain ⟨u, hu⟩ := hrel
  change conjEmb C hd i u φ₂ = φ₁ at hu
  rw [mkEmbClass_eq_iff]
  set j := alPerm C i
  set α := alElem C i
  have hα := qnrd_alElem_ne_zero C i
  have hu_mem : α * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α ∈ C.O j :=
    (conj_alElem_mem_iff C i _).mp (u : C.O i).2
  have hu_inv_mem : α * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α ∈ C.O j :=
    (conj_alElem_mem_iff C i _).mp ((u⁻¹ : (C.O i)ˣ) : C.O i).2
  let u' : (C.O j)ˣ :=
    { val := ⟨α * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α, hu_mem⟩
      inv := ⟨α * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α, hu_inv_mem⟩
      val_inv := Subtype.ext <| by
        show α * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α *
            (α * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α) = 1
        have hmul : ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
            (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
          rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
        calc α * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α *
              (α * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α)
            = α * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * (qinv α * α) *
              (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α := by
              simp only [mul_assoc]
          _ = α * (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
              (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) * qinv α := by
              rw [qinv_mul hα, mul_one]; simp only [mul_assoc]
          _ = α * 1 * qinv α := by rw [hmul]
          _ = 1 := by rw [mul_one, mul_qinv hα]
      inv_val := Subtype.ext <| by
        show α * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α *
            (α * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α) = 1
        have hmul : (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
            ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
          rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
        calc α * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α *
              (α * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α)
            = α * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * (qinv α * α) *
              ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α := by simp only [mul_assoc]
          _ = α * ((((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
              ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) * qinv α := by
              rw [qinv_mul hα, mul_one]; simp only [mul_assoc]
          _ = α * 1 * qinv α := by rw [hmul]
          _ = 1 := by rw [mul_one, mul_qinv hα] }
  refine ⟨u'⁻¹, Subtype.ext <| AlgHom.ext fun z ↦ ?_⟩
  show (((u'⁻¹ : (C.O j)ˣ) : C.O j) : ℍ[ℚ, c₁, 0, c₃]) *
      (α * φ₁.1 z * qinv α) * qinv (((u'⁻¹ : (C.O j)ˣ) : C.O j) : ℍ[ℚ, c₁, 0, c₃]) =
    α * φ₂.1 z * qinv α
  rw [qinv_unit (classList_intOrder C j) u'⁻¹, inv_inv]
  have hφ₁ : φ₁.1 z = ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ₂.1 z *
      (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
    have := congrFun (congrArg (fun ψ : OptEmb (C.O i) d hd ↦ (ψ.1 : _ → _)) hu.symm) z
    simpa [conjEmb, conjAlgHom_apply, qinv_unit (classList_intOrder C i) u] using this
  rw [hφ₁]
  show (α * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α) *
      (α * (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ₂.1 z *
        (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) * qinv α) *
      (α * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * qinv α) =
    α * φ₂.1 z * qinv α
  have hmul1 : (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
      ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
    rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
  set v : ℍ[ℚ, c₁, 0, c₃] := ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])
  set vi : ℍ[ℚ, c₁, 0, c₃] := (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])
  calc (α * vi * qinv α) * (α * (v * φ₂.1 z * vi) * qinv α) * (α * v * qinv α)
      = α * vi * (qinv α * α) * v * φ₂.1 z * vi * (qinv α * α) * v * qinv α := by
          simp only [mul_assoc]
    _ = α * (vi * v) * φ₂.1 z * (vi * v) * qinv α := by
          rw [qinv_mul hα, mul_one, mul_one]; simp only [mul_assoc]
    _ = α * φ₂.1 z * qinv α := by rw [hmul1, mul_one, mul_one]

/-- **The Atkin–Lehner involution `alAct : EmbClass C hd → EmbClass C hd`.** -/
noncomputable def alAct : EmbClass C hd → EmbClass C hd :=
  fun ⟨i, q⟩ ↦
    Quotient.liftOn q
      (fun φ ↦ mkEmbClass C hd (alPerm C i) (alEmb C hd i φ))
      (alAct_wellDef C hd i)

@[simp]
theorem alAct_mk (i : Fin h) (φ : OptEmb (C.O i) d hd) :
    alAct C hd (mkEmbClass C hd i φ) = mkEmbClass C hd (alPerm C i) (alEmb C hd i φ) := rfl

/-- **`alAct` is an involution.** -/
theorem alAct_involutive : Function.Involutive (alAct C hd) := by
  intro x
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd x
  rw [alAct_mk, alAct_mk]
  obtain ⟨u, hu⟩ := exists_unit_alElem_mul C i
  have hinv := alPerm_involutive C i
  -- Transport `alEmb (alPerm C i) (alEmb i φ)` along `hinv : alPerm C (alPerm C i) = i`
  have hgoal : ∀ (j : Fin h) (hj : j = i) (ψ : OptEmb (C.O j) d hd),
      (∀ z, ψ.1 z = ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 z *
        qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) →
      mkEmbClass C hd j ψ = mkEmbClass C hd i φ := by
    rintro j rfl ψ hψ
    rw [mkEmbClass_eq_iff]
    refine ⟨u⁻¹, Subtype.ext <| AlgHom.ext fun z ↦ ?_⟩
    show (((u⁻¹ : (C.O j)ˣ) : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * ψ.1 z *
        qinv (((u⁻¹ : (C.O j)ˣ) : C.O j) : ℍ[ℚ, c₁, 0, c₃]) = φ.1 z
    rw [hψ z, qinv_unit (classList_intOrder C j) u, qinv_unit (classList_intOrder C j) u⁻¹,
      inv_inv]
    have hmul1 : (((u⁻¹ : (C.O j)ˣ) : C.O j) : ℍ[ℚ, c₁, 0, c₃]) *
        ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
      rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
    calc (((u⁻¹ : (C.O j)ˣ) : C.O j) : ℍ[ℚ, c₁, 0, c₃]) *
          (((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 z *
            (((u⁻¹ : (C.O j)ˣ) : C.O j) : ℍ[ℚ, c₁, 0, c₃])) *
          ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃])
        = ((((u⁻¹ : (C.O j)ˣ) : C.O j) : ℍ[ℚ, c₁, 0, c₃]) *
            ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃])) * φ.1 z *
          ((((u⁻¹ : (C.O j)ˣ) : C.O j) : ℍ[ℚ, c₁, 0, c₃]) *
            ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃])) := by simp only [mul_assoc]
      _ = φ.1 z := by rw [hmul1, one_mul, mul_one]
  refine hgoal (alPerm C (alPerm C i)) hinv _ (fun z ↦ ?_)
  change conjAlgHom (alElem C (alPerm C i)) (qnrd_alElem_ne_zero C _)
      (conjAlgHom (alElem C i) (qnrd_alElem_ne_zero C i) φ.1) z = _
  rw [← conjAlgHom_mul]
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_ne_zero C)
  have huq : qnrd ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by rw [C.nrd_unit i u]; exact one_ne_zero
  have h1 := conjAlgHom_mul huq (show qnrd ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 by simp [qnrd, hpq]) φ.1
  rw [conjAlgHom_ratCast hpq] at h1
  have h2 : conjAlgHom (alElem C (alPerm C i) * alElem C i)
        (by rw [qnrd_mul]; exact mul_ne_zero (qnrd_alElem_ne_zero C _) (qnrd_alElem_ne_zero C i)) φ.1 =
      conjAlgHom (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((p : ℚ) : ℍ[ℚ, c₁, 0, c₃]))
        (by rw [qnrd_mul]; exact mul_ne_zero huq (by simp [qnrd, hpq])) φ.1 := by
    refine AlgHom.ext fun w ↦ ?_
    simp only [conjAlgHom_apply, hu]
  rw [h2, h1, conjAlgHom_apply]

end AtkinLehnerAction

/-! ## The free action of `Pic(O_d)` on `EmbClass C hd` -/

section PicAction

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)
variable {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) [Fact (¬ IsSquare d)]

/-- The quaternion lattice `C.I i · φ(𝔞)` for a fractional ideal `𝔞` of `O_d`. -/
def embIdealMul (i : Fin h)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    (𝔞 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0)) : AddSubgroup ℍ[ℚ, c₁, 0, c₃] :=
  AddSubgroup.closure {z | ∃ y ∈ C.I i, ∃ a ∈ 𝔞, y * φ a = z}

theorem mul_mem_embIdealMul (i : Fin h)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    (𝔞 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))
    {y : ℍ[ℚ, c₁, 0, c₃]} (hy : y ∈ C.I i) {a : QuadraticAlgebra ℚ (d : ℚ) 0} (ha : a ∈ 𝔞) :
    y * φ a ∈ embIdealMul C hd i φ 𝔞 :=
  AddSubgroup.subset_closure ⟨y, hy, a, ha, rfl⟩

theorem embIdealMul_left_mul (i : Fin h)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    (𝔞 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    ∀ o ∈ C.O 0, ∀ z ∈ embIdealMul C hd i φ 𝔞, o * z ∈ embIdealMul C hd i φ 𝔞 := by
  intro o ho z hz
  refine AddSubgroup.closure_induction
    (p := fun z _ ↦ o * z ∈ embIdealMul C hd i φ 𝔞) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨y, hy, a, ha, rfl⟩
    rw [← mul_assoc]
    exact mul_mem_embIdealMul C hd i φ 𝔞 (C.left_mul i o ho y hy) ha
  · rw [mul_zero]; exact (embIdealMul C hd i φ 𝔞).zero_mem
  · intro x y _ _ hx hy; rw [mul_add]; exact (embIdealMul C hd i φ 𝔞).add_mem hx hy
  · intro x _ hx; rw [mul_neg]; exact (embIdealMul C hd i φ 𝔞).neg_mem hx

theorem embIdealMul_one (i : Fin h) (φ : OptEmb (C.O i) d hd) :
    embIdealMul C hd i φ.1 1 = C.I i := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, hy, a, ha, rfl⟩
    obtain ⟨a', rfl⟩ := (FractionalIdeal.mem_one_iff _).mp ha
    exact C.right_mul i y hy _ ((φ.2 _).mpr a'.2)
  · intro y hy
    have h1 : (1 : QuadraticAlgebra ℚ (d : ℚ) 0) ∈
        (1 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) _) :=
      FractionalIdeal.one_mem_one _
    have := mul_mem_embIdealMul C hd i φ.1 1 hy h1
    rwa [map_one, mul_one] at this

theorem embIdealMul_spanSingleton (i : Fin h)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    (𝔞 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))
    (x : QuadraticAlgebra ℚ (d : ℚ) 0) :
    embIdealMul C hd i φ (𝔞 * FractionalIdeal.spanSingleton _ x) =
      rmul (embIdealMul C hd i φ 𝔞) (φ x) := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, hy, c, hc, rfl⟩
    refine FractionalIdeal.mul_induction_on
      (C := fun c ↦ y * φ c ∈ rmul (embIdealMul C hd i φ 𝔞) (φ x)) hc ?_ ?_
    · intro a ha b hb
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp hb
      have hra : (r : QuadraticAlgebra ℚ (d : ℚ) 0) * a ∈ 𝔞 :=
        𝔞.1.smul_mem r ha
      have heq : y * φ (a * (r • x)) = (y * φ ((r : QuadraticAlgebra ℚ (d : ℚ) 0) * a)) * φ x := by
        have hrx : r • x = (r : QuadraticAlgebra ℚ (d : ℚ) 0) * x := rfl
        rw [hrx, map_mul, map_mul, map_mul]
        have hcomm : φ (r : QuadraticAlgebra ℚ (d : ℚ) 0) * φ a =
            φ a * φ (r : QuadraticAlgebra ℚ (d : ℚ) 0) := by
          rw [← map_mul, ← map_mul, mul_comm]
        rw [hcomm]; simp only [mul_assoc]
      rw [heq]
      exact mul_mem_rmul (mul_mem_embIdealMul C hd i φ 𝔞 hy hra) (φ x)
    · intro u v hu hv
      rw [map_add, mul_add]
      exact (rmul _ _).add_mem hu hv
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
    refine AddSubgroup.closure_induction
      (p := fun w _ ↦ w * φ x ∈ embIdealMul C hd i φ (𝔞 * FractionalIdeal.spanSingleton _ x))
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨y, hy, a, ha, rfl⟩
      rw [mul_assoc, ← map_mul]
      exact mul_mem_embIdealMul C hd i φ _ hy
        (FractionalIdeal.mul_mem_mul ha (FractionalIdeal.mem_spanSingleton_self _ x))
    · rw [zero_mul]; exact (embIdealMul C hd i φ _).zero_mem
    · intro u v _ _ hu hv; rw [add_mul]; exact (embIdealMul C hd i φ _).add_mem hu hv
    · intro u _ hu; rw [neg_mul]; exact (embIdealMul C hd i φ _).neg_mem hu

theorem embIdealMul_mul_eq_mulSubgroup (i : Fin h)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃])
    (𝔞 𝔟 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0)) :
    embIdealMul C hd i φ (𝔞 * 𝔟) =
      AddSubgroup.closure {z | ∃ w ∈ embIdealMul C hd i φ 𝔞, ∃ b ∈ 𝔟, w * φ b = z} := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨y, hy, c, hc, rfl⟩
    refine FractionalIdeal.mul_induction_on
      (C := fun c ↦ y * φ c ∈ AddSubgroup.closure _) hc ?_ ?_
    · intro a ha b hb
      rw [map_mul, ← mul_assoc]
      exact AddSubgroup.subset_closure ⟨y * φ a, mul_mem_embIdealMul C hd i φ 𝔞 hy ha, b, hb, rfl⟩
    · intro u v hu hv
      rw [map_add, mul_add]
      exact AddSubgroup.add_mem _ hu hv
  · refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨w, hw, b, hb, rfl⟩
    refine AddSubgroup.closure_induction
      (p := fun w _ ↦ w * φ b ∈ embIdealMul C hd i φ (𝔞 * 𝔟)) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨y, hy, a, ha, rfl⟩
      rw [mul_assoc, ← map_mul]
      exact mul_mem_embIdealMul C hd i φ (𝔞 * 𝔟) hy (FractionalIdeal.mul_mem_mul ha hb)
    · rw [zero_mul]; exact (embIdealMul C hd i φ _).zero_mem
    · intro u v _ _ hu hv; rw [add_mul]; exact (embIdealMul C hd i φ _).add_mem hu hv
    · intro u _ hu; rw [neg_mul]; exact (embIdealMul C hd i φ _).neg_mem hu

/-- Every nonzero element of `O_d` (`d < 0`) divides a positive integer in `O_d`. -/
private lemma exists_nat_pos_mul_of_mem_nonZeroDivisors (hd_neg : d < 0)
    (r : nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) :
    ∃ m : ℕ, 0 < m ∧ ∃ r' : (QuadraticOrder.numberFieldOrder d hd).toSubalgebra,
      (r : QuadraticAlgebra ℚ (d : ℚ) 0) * (r' : QuadraticAlgebra ℚ (d : ℚ) 0) = (m : ℚ) := by
  have hr0 : (r : QuadraticAlgebra ℚ (d : ℚ) 0) ≠ 0 := by
    intro h0
    have h1 : (r : (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) = 0 := Subtype.ext h0
    exact nonZeroDivisors.ne_zero r.2 h1
  obtain ⟨a, b, hab⟩ := (QuadraticOrder.mem_toSubalgebra_iff d hd _).mp r.1.2
  set r' : QuadraticAlgebra ℚ (d : ℚ) 0 := (a + b * d) • 1 + (-b) • generator d
  have hr'_mem : r' ∈ (QuadraticOrder.numberFieldOrder d hd).toSubalgebra :=
    (QuadraticOrder.mem_toSubalgebra_iff d hd r').mpr ⟨a + b * d, -b, rfl⟩
  have hprod : (r : QuadraticAlgebra ℚ (d : ℚ) 0) * r' =
      ((a ^ 2 + a * b * d + b ^ 2 * ((d ^ 2 - d) / 4) : ℤ) : QuadraticAlgebra ℚ (d : ℚ) 0) := by
    have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
      obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
      rcases hq with rfl | rfl
      · exact ⟨4 * q ^ 2 - q, by ring⟩
      · exact ⟨4 * q ^ 2 + q, by ring⟩
    have hd4q : (4 : ℚ) * (((d ^ 2 - d) / 4 : ℤ) : ℚ) = (d : ℚ) ^ 2 - (d : ℚ) := by
      exact_mod_cast Int.mul_ediv_cancel' hd4
    rw [hab]
    simp only [r', zsmul_eq_mul, mul_one]
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        generator_re, generator_im]
      push_cast
      linear_combination -(b : ℚ) ^ 2 / 4 * hd4q
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        generator_re, generator_im]
      push_cast
      ring
  set nZ : ℤ := a ^ 2 + a * b * d + b ^ 2 * ((d ^ 2 - d) / 4)
  have hnZ_pos : 0 < nZ := by
    have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
      obtain ⟨q, hq⟩ : ∃ q : ℤ, d = 4 * q ∨ d = 4 * q + 1 := ⟨d / 4, by omega⟩
      rcases hq with rfl | rfl
      · exact ⟨4 * q ^ 2 - q, by ring⟩
      · exact ⟨4 * q ^ 2 + q, by ring⟩
    have h4n : 4 * nZ = (2 * a + b * d) ^ 2 - d * b ^ 2 := by
      have := Int.mul_ediv_cancel' hd4
      linear_combination b ^ 2 * this
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      apply hr0
      rw [hab, h.1, h.2]; simp
    rcases hne with ha0 | hb0
    · by_cases hb : b = 0
      · subst hb; nlinarith [sq_pos_of_ne_zero ha0]
      · nlinarith [sq_nonneg (2 * a + b * d), sq_pos_of_ne_zero hb]
    · nlinarith [sq_nonneg (2 * a + b * d), sq_pos_of_ne_zero hb0]
  refine ⟨nZ.toNat, by omega, ⟨r', hr'_mem⟩, ?_⟩
  rw [hprod]
  have hcast : ((nZ.toNat : ℕ) : ℚ) = (nZ : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnZ_pos.le
  rw [hcast]
  ext <;> simp

/-- For any nonzero fractional ideal `𝔞` of `O_d` (`d < 0`), `embIdealMul C hd i φ 𝔞` is a left
`C.O 0`-lattice. -/
theorem embIdealMul_isLeftLattice (i : Fin h) (hd_neg : d < 0)
    (φ : OptEmb (C.O i) d hd)
    (𝔞 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0)) (h𝔞 : 𝔞 ≠ 0) :
    IsLeftLattice (C.O 0) (embIdealMul C hd i φ.1 𝔞) := by
  -- Upper bound: `r • 𝔞 ⊆ O_d` gives `m₂ : ℕ > 0` with `m₂ • 𝔞 ⊆ O_d`
  obtain ⟨r, hr_mem⟩ := 𝔞.isFractional
  obtain ⟨m₂, hm₂_pos, r', hr'⟩ := exists_nat_pos_mul_of_mem_nonZeroDivisors hd hd_neg ⟨r, hr_mem.1⟩
  have hm₂_mem : ∀ a ∈ 𝔞, ((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) * a ∈
      (QuadraticOrder.numberFieldOrder d hd).toSubalgebra := by
    intro a ha
    obtain ⟨b, hb⟩ := hr_mem.2 a ha
    have h1 : (r : QuadraticAlgebra ℚ (d : ℚ) 0) * a = (b : QuadraticAlgebra ℚ (d : ℚ) 0) := by
      simpa [Algebra.smul_def] using hb.symm
    have h2 : ((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) * a =
        (r' : QuadraticAlgebra ℚ (d : ℚ) 0) * (b : QuadraticAlgebra ℚ (d : ℚ) 0) := by
      rw [← hr', mul_comm (r : QuadraticAlgebra ℚ (d : ℚ) 0), mul_assoc, h1]
    rw [h2]
    exact (QuadraticOrder.numberFieldOrder d hd).toSubalgebra.mul_mem r'.2 b.2
  -- Lower bound: pick any nonzero `a₀ ∈ 𝔞`, then `m₂ * a₀ ∈ O_d \ {0}` divides a positive integer `m₁`
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ : ∃ a₀ ∈ 𝔞, a₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h𝔞
    ext x
    simp only [FractionalIdeal.mem_zero_iff]
    exact ⟨fun hx ↦ hall x hx, fun h0 ↦ h0 ▸ 𝔞.zero_mem⟩
  have hma₀_mem : ((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) * a₀ ∈
      (QuadraticOrder.numberFieldOrder d hd).toSubalgebra := hm₂_mem a₀ ha₀_mem
  have hma₀_ne : (⟨((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) * a₀, hma₀_mem⟩ :
      (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) ≠ 0 := by
    intro h0
    have hval : ((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) * a₀ = 0 := congrArg Subtype.val h0
    have hm₂K : ((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) ≠ 0 := by
      exact_mod_cast Nat.cast_ne_zero.mpr hm₂_pos.ne'
    exact ha₀_ne ((mul_eq_zero.mp hval).resolve_left hm₂K)
  obtain ⟨m₁, hm₁_pos, s', hs'⟩ := exists_nat_pos_mul_of_mem_nonZeroDivisors hd hd_neg
    ⟨⟨_, hma₀_mem⟩, mem_nonZeroDivisors_of_ne_zero hma₀_ne⟩
  have hm₁_in_𝔞 : ((m₁ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ 𝔞 := by
    have h1 : ((m₁ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) =
        ((m₂ : (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) * s') • a₀ := by
      rw [Algebra.smul_def, map_mul, map_natCast]
      have hcast : ((m₂ : ℕ) : QuadraticAlgebra ℚ (d : ℚ) 0) =
          ((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) := by push_cast; rfl
      have hs'1 : ((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) * a₀ * (s' : QuadraticAlgebra ℚ (d : ℚ) 0) =
          ((m₁ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) := hs'
      rw [hcast]
      change ((m₁ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) =
        ((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) * (s' : QuadraticAlgebra ℚ (d : ℚ) 0) * a₀
      linear_combination -hs'1
    rw [h1]
    exact 𝔞.1.smul_mem _ ha₀_mem
  -- Combine with `C.isLeftLattice i`
  obtain ⟨_, d₀, hd₀_pos, hd₀O, _⟩ := C.isLeftLattice i
  refine ⟨embIdealMul_left_mul C hd i φ.1 𝔞, d₀ * m₁ * m₂,
    Nat.mul_pos (Nat.mul_pos hd₀_pos hm₁_pos) hm₂_pos, ?_, ?_⟩
  · intro x hx
    have h1 : (d₀ : ℚ) • x ∈ C.I i := hd₀O x hx
    have h2 : ((d₀ : ℚ) • x) * φ.1 ((m₁ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) ∈
        embIdealMul C hd i φ.1 𝔞 := mul_mem_embIdealMul C hd i φ.1 𝔞 h1 hm₁_in_𝔞
    have h3 : (((d₀ * m₁ * m₂ : ℕ) : ℚ) • x) =
        m₂ • (((d₀ : ℚ) • x) * φ.1 ((m₁ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0)) := by
      have hφm : φ.1 ((m₁ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) =
          ((m₁ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := φ.1.commutes (m₁ : ℚ)
      rw [hφm, QuaternionAlgebra.mul_coe_eq_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul,
        Nat.cast_mul, Nat.cast_mul]
      congr 1; ring
    rw [h3]
    exact nsmul_mem h2 m₂
  · intro z hz
    have hm₂_in_I : (m₂ : ℚ) • z ∈ C.I i := by
      refine AddSubgroup.closure_induction
        (p := fun z _ ↦ (m₂ : ℚ) • z ∈ C.I i) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨y, hy, a, ha, rfl⟩
        have hφm : φ.1 ((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) =
            ((m₂ : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := φ.1.commutes (m₂ : ℚ)
        have heq : (m₂ : ℚ) • (y * φ.1 a) =
            y * φ.1 (((m₂ : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) * a) := by
          rw [map_mul, hφm, QuaternionAlgebra.coe_mul_eq_smul, mul_smul_comm]
        rw [heq]
        exact C.right_mul i y hy _ ((φ.2 _).mpr (hm₂_mem a ha))
      · rw [smul_zero]; exact (C.I i).zero_mem
      · intro u v _ _ hu hv; rw [smul_add]; exact (C.I i).add_mem hu hv
      · intro u _ hu; rw [smul_neg]; exact (C.I i).neg_mem hu
    have heq : ((d₀ * m₁ * m₂ : ℕ) : ℚ) • z = (d₀ * m₁) • ((m₂ : ℚ) • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, Nat.cast_mul]
    rw [heq]
    exact nsmul_mem (C.integral i hm₂_in_I) (d₀ * m₁)

/-- **Optimality of the right order of `C.I i · φ(𝔞)`**: for any invertible fractional ideal `𝔞`
of `O_d`, `φ(z) ∈ rightOrder (C.I i · φ(𝔞)) ↔ z ∈ O_d`. -/
theorem mem_rightOrder_embIdealMul_iff (i : Fin h) (φ : OptEmb (C.O i) d hd)
    (𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ)
    (z : QuadraticAlgebra ℚ (d : ℚ) 0) :
    φ.1 z ∈ rightOrder (embIdealMul C hd i φ.1 𝔞.1) ↔
      z ∈ (QuadraticOrder.numberFieldOrder d hd).toSubalgebra := by
  constructor
  · intro hz
    -- Multiply on the right by `φ(𝔞⁻¹)`: `C.I i · φ(z) ⊆ C.I i · φ(𝔞) · φ(𝔞⁻¹) = C.I i`
    have hO : φ.1 z ∈ C.O i := by
      rw [← SetLike.mem_coe, C.right_order i]
      intro y hy
      have h1eq : (𝔞.1 * (𝔞⁻¹).1 :
          FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) _) = 1 :=
        Units.mul_inv 𝔞
      have h1 : (1 : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ (𝔞.1 * (𝔞⁻¹).1 :
          FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) _) := by
        rw [h1eq]
        exact FractionalIdeal.one_mem_one _
      have hstep : ∀ c ∈ (𝔞.1 * (𝔞⁻¹).1 :
          FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) _),
          y * φ.1 (c * z) ∈ C.I i := by
        intro c hc
        refine FractionalIdeal.mul_induction_on
          (C := fun c ↦ y * φ.1 (c * z) ∈ C.I i) hc ?_ ?_
        · intro a ha b hb
          have hya : y * φ.1 a ∈ embIdealMul C hd i φ.1 𝔞.1 :=
            mul_mem_embIdealMul C hd i φ.1 𝔞.1 hy ha
          have hyaz : (y * φ.1 a) * φ.1 z ∈ embIdealMul C hd i φ.1 𝔞.1 := hz _ hya
          have hmem : ((y * φ.1 a) * φ.1 z) * φ.1 b ∈ embIdealMul C hd i φ.1 (𝔞.1 * (𝔞⁻¹).1) := by
            rw [embIdealMul_mul_eq_mulSubgroup]
            exact AddSubgroup.subset_closure ⟨_, hyaz, b, hb, rfl⟩
          rw [h1eq, embIdealMul_one C hd i φ] at hmem
          have heq : y * φ.1 (a * b * z) = ((y * φ.1 a) * φ.1 z) * φ.1 b := by
            rw [mul_right_comm a b z, map_mul, map_mul, mul_assoc, mul_assoc]
            simp only [mul_assoc]
          rwa [heq]
        · intro u v hu hv
          rw [add_mul, map_add, mul_add]
          exact (C.I i).add_mem hu hv
      have h1z := hstep 1 h1
      rwa [one_mul] at h1z
    exact (φ.2 z).mp hO
  · intro hz w hw
    refine AddSubgroup.closure_induction
      (p := fun w _ ↦ w * φ.1 z ∈ embIdealMul C hd i φ.1 𝔞.1) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨y, hy, a, ha, rfl⟩
      rw [mul_assoc, ← map_mul]
      have haz : a * z ∈ 𝔞.1 := by
        rw [mul_comm]
        exact 𝔞.1.1.smul_mem (⟨z, hz⟩ : (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) ha
      exact mul_mem_embIdealMul C hd i φ.1 𝔞.1 hy haz
    · rw [zero_mul]; exact (embIdealMul C hd i φ.1 𝔞.1).zero_mem
    · intro u v _ _ hu hv; rw [add_mul]; exact (embIdealMul C hd i φ.1 𝔞.1).add_mem hu hv
    · intro u _ hu; rw [neg_mul]; exact (embIdealMul C hd i φ.1 𝔞.1).neg_mem hu

/-- Any invertible fractional ideal `𝔞` is nonzero. -/
theorem unit_fractionalIdeal_ne_zero
    (𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ) : 𝔞.1 ≠ 0 := by
  intro h0
  have h1 : (1 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0)) = 0 := by
    rw [← Units.mul_inv 𝔞, h0, zero_mul]
  have hmem : (1 : QuadraticAlgebra ℚ (d : ℚ) 0) ∈
      (0 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) _) :=
    h1 ▸ FractionalIdeal.one_mem_one _
  rw [FractionalIdeal.mem_zero_iff] at hmem
  exact one_ne_zero hmem

/-- Every `embIdealMul C hd i φ 𝔞` (`𝔞` invertible) equals `rmul (C.I j) g` for some `j, g`. -/
theorem exists_embIdealMul_eq_rmul (i : Fin h) (hd_neg : d < 0) (φ : OptEmb (C.O i) d hd)
    (𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ) :
    ∃ (j : Fin h) (g : ℍ[ℚ, c₁, 0, c₃]), qnrd g ≠ 0 ∧
      embIdealMul C hd i φ.1 𝔞.1 = rmul (C.I j) g := by
  have hlat := embIdealMul_isLeftLattice C hd i hd_neg φ 𝔞.1 (unit_fractionalIdeal_ne_zero hd 𝔞)
  obtain ⟨j, hj⟩ := C.classOf_surjective_unconditional
    (Quotient.mk (classSetoid (C.O 0)) ⟨embIdealMul C hd i φ.1 𝔞.1, hlat⟩)
  obtain ⟨g, hg, heq⟩ := Quotient.exact hj
  exact ⟨j, g, hg, heq⟩

/-- Given `embIdealMul C hd i φ 𝔞 = rmul (C.I j) g`, `conjAlgHom g hg φ` is optimal into `C.O j`. -/
theorem isOptimalEmb_of_embIdealMul_eq_rmul {i j : Fin h} {φ : OptEmb (C.O i) d hd}
    {𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ}
    {g : ℍ[ℚ, c₁, 0, c₃]} (hg : qnrd g ≠ 0)
    (heq : embIdealMul C hd i φ.1 𝔞.1 = rmul (C.I j) g) :
    IsOptimalEmb (C.O j) d hd (conjAlgHom g hg φ.1) := by
  intro z
  rw [← numberFieldOrder_toSubalgebra d hd, ← mem_rightOrder_embIdealMul_iff C hd i φ 𝔞 z, heq]
  constructor
  · intro hz
    have hz' : g * φ.1 z * qinv g ∈ rightOrder (C.I j) := by
      rwa [C.rightOrder_I j]
    have h1 : qinv g * (g * φ.1 z * qinv g) * g ∈ rightOrder (rmul (C.I j) g) :=
      (rightOrderEquiv (C.I j) hg ⟨_, hz'⟩).2
    have h2 : qinv g * (g * φ.1 z * qinv g) * g = φ.1 z := by
      calc qinv g * (g * φ.1 z * qinv g) * g
          = (qinv g * g) * φ.1 z * (qinv g * g) := by simp only [mul_assoc]
        _ = φ.1 z := by rw [qinv_mul hg, one_mul, mul_one]
    rwa [h2] at h1
  · intro hz
    have h1 : g * φ.1 z * qinv g ∈ rightOrder (C.I j) :=
      ((rightOrderEquiv (C.I j) hg).symm ⟨φ.1 z, hz⟩).2
    rwa [C.rightOrder_I j] at h1

/-- Independence of the representative `(j, g)` in `EmbClass C hd`. -/
theorem mkEmbClass_eq_of_rmul_eq {j₁ j₂ : Fin h} {g₁ g₂ : ℍ[ℚ, c₁, 0, c₃]}
    (hg₁ : qnrd g₁ ≠ 0) (hg₂ : qnrd g₂ ≠ 0)
    (hrm : rmul (C.I j₁) g₁ = rmul (C.I j₂) g₂)
    {φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]}
    (hopt₁ : IsOptimalEmb (C.O j₁) d hd (conjAlgHom g₁ hg₁ φ))
    (hopt₂ : IsOptimalEmb (C.O j₂) d hd (conjAlgHom g₂ hg₂ φ)) :
    mkEmbClass C hd j₁ ⟨conjAlgHom g₁ hg₁ φ, hopt₁⟩ =
      mkEmbClass C hd j₂ ⟨conjAlgHom g₂ hg₂ φ, hopt₂⟩ := by
  have hg₁0 : g₁ ≠ 0 := fun h0 ↦ hg₁ (by rw [h0]; simp [qnrd])
  have hg₂0 : g₂ ≠ 0 := fun h0 ↦ hg₂ (by rw [h0]; simp [qnrd])
  have hj : j₁ = j₂ := C.eq_of_rmul_eq hg₁0 hg₂0 hrm
  subst hj
  rw [mkEmbClass_eq_iff]
  have hst := rmul_eq_rmul hg₁ hrm
  have hst' := rmul_eq_rmul hg₂ hrm.symm
  have h1 : (g₂ * qinv g₁) * (g₁ * qinv g₂) = 1 := by
    calc (g₂ * qinv g₁) * (g₁ * qinv g₂)
        = g₂ * (qinv g₁ * g₁) * qinv g₂ := by simp only [mul_assoc]
      _ = 1 := by rw [qinv_mul hg₁, mul_one, mul_qinv hg₂]
  have h2 : (g₁ * qinv g₂) * (g₂ * qinv g₁) = 1 := by
    calc (g₁ * qinv g₂) * (g₂ * qinv g₁)
        = g₁ * (qinv g₂ * g₂) * qinv g₁ := by simp only [mul_assoc]
      _ = 1 := by rw [qinv_mul hg₂, mul_one, mul_qinv hg₁]
  let u : (C.O j₁)ˣ := mkUnit (C.right_order j₁) (mem_rightOrder_of_rmul_eq hst)
    (mem_rightOrder_of_rmul_eq hst') h1 h2
  refine ⟨u, Subtype.ext <| AlgHom.ext fun z ↦ ?_⟩
  show (g₂ * qinv g₁) * (g₁ * φ z * qinv g₁) * qinv ((u : C.O j₁) : ℍ[ℚ, c₁, 0, c₃]) =
    g₂ * φ z * qinv g₂
  rw [qinv_unit (classList_intOrder C j₁) u]
  show (g₂ * qinv g₁) * (g₁ * φ z * qinv g₁) * (g₁ * qinv g₂) = g₂ * φ z * qinv g₂
  calc (g₂ * qinv g₁) * (g₁ * φ z * qinv g₁) * (g₁ * qinv g₂)
      = g₂ * (qinv g₁ * g₁) * φ z * (qinv g₁ * g₁) * qinv g₂ := by simp only [mul_assoc]
    _ = g₂ * φ z * qinv g₂ := by rw [qinv_mul hg₁, mul_one, mul_one]

/-- Action of an invertible fractional ideal `𝔞` on a representative `(i, φ)`. -/
noncomputable def idealActRep (hd_neg : d < 0)
    (𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ)
    (i : Fin h) (φ : OptEmb (C.O i) d hd) : EmbClass C hd :=
  let ex := exists_embIdealMul_eq_rmul C hd i hd_neg φ 𝔞
  mkEmbClass C hd ex.choose
    ⟨conjAlgHom ex.choose_spec.choose ex.choose_spec.choose_spec.1 φ.1,
      isOptimalEmb_of_embIdealMul_eq_rmul C hd ex.choose_spec.choose_spec.1
        ex.choose_spec.choose_spec.2⟩

theorem idealActRep_eq_of_rmul (hd_neg : d < 0)
    (𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ)
    {i j : Fin h} {φ : OptEmb (C.O i) d hd} {g : ℍ[ℚ, c₁, 0, c₃]} (hg : qnrd g ≠ 0)
    (heq : embIdealMul C hd i φ.1 𝔞.1 = rmul (C.I j) g) :
    idealActRep C hd hd_neg 𝔞 i φ =
      mkEmbClass C hd j ⟨conjAlgHom g hg φ.1,
        isOptimalEmb_of_embIdealMul_eq_rmul C hd hg heq⟩ := by
  unfold idealActRep
  set ex := exists_embIdealMul_eq_rmul C hd i hd_neg φ 𝔞
  exact mkEmbClass_eq_of_rmul_eq C hd ex.choose_spec.choose_spec.1 hg
    (ex.choose_spec.choose_spec.2.symm.trans heq) _ _

/-- `idealActRep` is invariant under `(C.O i)ˣ`-conjugation of `φ`. -/
theorem idealActRep_conjEmb (hd_neg : d < 0)
    (𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ)
    (i : Fin h) (u : (C.O i)ˣ) (φ : OptEmb (C.O i) d hd) :
    idealActRep C hd hd_neg 𝔞 i (conjEmb C hd i u φ) = idealActRep C hd hd_neg 𝔞 i φ := by
  obtain ⟨j, g, hg, heq⟩ := exists_embIdealMul_eq_rmul C hd i hd_neg φ 𝔞
  have hu : qnrd ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by rw [C.nrd_unit i u]; exact one_ne_zero
  have hu_inv : qnrd (qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) ≠ 0 := by
    rw [qnrd_qinv]; exact inv_ne_zero hu
  have heq' : embIdealMul C hd i (conjEmb C hd i u φ).1 𝔞.1 =
      rmul (C.I j) (g * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) := by
    rw [← rmul_rmul, ← heq]
    apply le_antisymm
    · refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨y, hy, a, ha, rfl⟩
      change y * (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 a *
          qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) ∈
        rmul (embIdealMul C hd i φ.1 𝔞.1) (qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]))
      have hreassoc : y * (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 a *
          qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) =
          (y * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 a) * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
        simp only [mul_assoc]
      rw [hreassoc]
      exact mul_mem_rmul
        (mul_mem_embIdealMul C hd i φ.1 𝔞.1 (C.right_mul i y hy _ (u : C.O i).2) ha) _
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
      refine AddSubgroup.closure_induction
        (p := fun w _ ↦ w * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ∈
          embIdealMul C hd i (conjEmb C hd i u φ).1 𝔞.1) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨y, hy, a, ha, rfl⟩
        have hyu : y * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) ∈ C.I i :=
          C.right_mul i y hy _ ((u⁻¹ : (C.O i)ˣ) : C.O i).2
        have h1 : (y * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
            (conjEmb C hd i u φ).1 a ∈ embIdealMul C hd i (conjEmb C hd i u φ).1 𝔞.1 :=
          mul_mem_embIdealMul C hd i (conjEmb C hd i u φ).1 𝔞.1 hyu ha
        have hmul1 : (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
            ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = 1 := by
          rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one]
        have heq1 : (y * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
            (conjEmb C hd i u φ).1 a = y * φ.1 a * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by
          change (y * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
              (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 a *
                qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) = _
          calc (y * (((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
                (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 a *
                  qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]))
              = y * ((((u⁻¹ : (C.O i)ˣ) : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
                  ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) * φ.1 a *
                qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by simp only [mul_assoc]
            _ = y * φ.1 a * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) := by rw [hmul1, mul_one]
        rwa [← heq1]
      · rw [zero_mul]; exact (embIdealMul C hd i _ _).zero_mem
      · intro x y _ _ hx hy; rw [add_mul]; exact (embIdealMul C hd i _ _).add_mem hx hy
      · intro x _ hx; rw [neg_mul]; exact (embIdealMul C hd i _ _).neg_mem hx
  have hg' : qnrd (g * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) ≠ 0 := by
    rw [qnrd_mul]; exact mul_ne_zero hg hu_inv
  rw [idealActRep_eq_of_rmul C hd hd_neg 𝔞 hg' heq', idealActRep_eq_of_rmul C hd hd_neg 𝔞 hg heq]
  congr 1
  apply Subtype.ext
  refine AlgHom.ext fun z ↦ ?_
  show g * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) *
      (((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * φ.1 z * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) *
      qinv (g * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃])) = g * φ.1 z * qinv g
  have h1 := conjAlgHom_mul hg' hu φ.1
  have h2 : g * qinv ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) * ((u : C.O i) : ℍ[ℚ, c₁, 0, c₃]) = g := by
    rw [mul_assoc, qinv_mul hu, mul_one]
  have h3 := congrFun (congrArg DFunLike.coe h1) z
  simp only [conjAlgHom_apply, h2] at h3
  exact h3.symm

/-- Action of an invertible fractional ideal `𝔞` on `EmbClass C hd`. -/
noncomputable def idealAct (hd_neg : d < 0)
    (𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ) :
    EmbClass C hd → EmbClass C hd :=
  fun ⟨i, q⟩ ↦
    Quotient.liftOn q (fun φ ↦ idealActRep C hd hd_neg 𝔞 i φ) (fun φ₁ φ₂ hrel ↦ by
      let _ : MulAction (C.O i)ˣ (OptEmb (C.O i) d hd) := unitMulAction C hd i
      obtain ⟨u, hu⟩ := hrel
      change conjEmb C hd i u φ₂ = φ₁ at hu
      rw [← hu, idealActRep_conjEmb])

@[simp]
theorem idealAct_mk (hd_neg : d < 0)
    (𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ)
    (i : Fin h) (φ : OptEmb (C.O i) d hd) :
    idealAct C hd hd_neg 𝔞 (mkEmbClass C hd i φ) = idealActRep C hd hd_neg 𝔞 i φ := rfl

/-- `idealAct` is trivial on principal ideals. -/
theorem idealAct_principal (hd_neg : d < 0)
    (x : (QuadraticAlgebra ℚ (d : ℚ) 0)ˣ) (e : EmbClass C hd) :
    idealAct C hd hd_neg (toPrincipalIdeal (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
      (QuadraticAlgebra ℚ (d : ℚ) 0) x) e = e := by
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  rw [idealAct_mk]
  have hx0 : φ.1 (x : QuadraticAlgebra ℚ (d : ℚ) 0) ≠ 0 := by
    intro h0
    have := φ.1.toRingHom.injective (h0.trans (map_zero φ.1).symm)
    exact x.ne_zero this
  have hqx : qnrd (φ.1 (x : QuadraticAlgebra ℚ (d : ℚ) 0)) ≠ 0 := qnrd_ne_zero C.hc₁ C.hc₃ hx0
  have heq : embIdealMul C hd i φ.1
      ((toPrincipalIdeal (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
        (QuadraticAlgebra ℚ (d : ℚ) 0) x).1) =
      rmul (C.I i) (φ.1 (x : QuadraticAlgebra ℚ (d : ℚ) 0)) := by
    have h1 : (toPrincipalIdeal (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
        (QuadraticAlgebra ℚ (d : ℚ) 0) x).1 =
        (1 : FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) _) *
          FractionalIdeal.spanSingleton _ (x : QuadraticAlgebra ℚ (d : ℚ) 0) := by
      rw [one_mul, coe_toPrincipalIdeal]
    rw [h1, embIdealMul_spanSingleton, embIdealMul_one C hd i φ]
  rw [idealActRep_eq_of_rmul C hd hd_neg _ hqx heq]
  congr 1
  apply Subtype.ext
  refine AlgHom.ext fun z ↦ ?_
  show φ.1 (x : QuadraticAlgebra ℚ (d : ℚ) 0) * φ.1 z *
      qinv (φ.1 (x : QuadraticAlgebra ℚ (d : ℚ) 0)) = φ.1 z
  rw [← map_mul, mul_comm (x : QuadraticAlgebra ℚ (d : ℚ) 0) z, map_mul, mul_assoc,
    mul_qinv hqx, mul_one]

/-- `idealAct` is a group action (`(𝔞 * 𝔟) • e = 𝔞 • (𝔟 • e)`). -/
theorem idealAct_mul (hd_neg : d < 0)
    (𝔞 𝔟 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ)
    (e : EmbClass C hd) :
    idealAct C hd hd_neg (𝔞 * 𝔟) e = idealAct C hd hd_neg 𝔞 (idealAct C hd hd_neg 𝔟 e) := by
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  obtain ⟨j, g₁, hg₁, heq₁⟩ := exists_embIdealMul_eq_rmul C hd i hd_neg φ 𝔟
  let ψ : OptEmb (C.O j) d hd :=
    ⟨conjAlgHom g₁ hg₁ φ.1, isOptimalEmb_of_embIdealMul_eq_rmul C hd hg₁ heq₁⟩
  obtain ⟨k, g₂, hg₂, heq₂⟩ := exists_embIdealMul_eq_rmul C hd j hd_neg ψ 𝔞
  rw [idealAct_mk, idealAct_mk, idealActRep_eq_of_rmul C hd hd_neg 𝔟 hg₁ heq₁,
    idealAct_mk, idealActRep_eq_of_rmul C hd hd_neg 𝔞 hg₂ heq₂]
  have heq₁₂ : embIdealMul C hd i φ.1 ((𝔞 * 𝔟).1) = rmul (C.I k) (g₂ * g₁) := by
    rw [Units.val_mul, mul_comm 𝔞.1 𝔟.1, embIdealMul_mul_eq_mulSubgroup, ← rmul_rmul, ← heq₂]
    apply le_antisymm
    · refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨w, hw, a, ha, rfl⟩
      rw [heq₁] at hw
      obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hw
      have h1 : y * ψ.1 a ∈ embIdealMul C hd j ψ.1 𝔞.1 :=
        mul_mem_embIdealMul C hd j ψ.1 𝔞.1 hy ha
      refine mem_rmul.mpr ⟨y * ψ.1 a, h1, ?_⟩
      change y * (g₁ * φ.1 a * qinv g₁) * g₁ = y * g₁ * φ.1 a
      simp only [mul_assoc, qinv_mul hg₁, mul_one]
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
      refine AddSubgroup.closure_induction
        (p := fun w _ ↦ w * g₁ ∈ AddSubgroup.closure _) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨y, hy, a, ha, rfl⟩
        have hy1 : y * g₁ ∈ embIdealMul C hd i φ.1 𝔟.1 := heq₁.symm ▸ mul_mem_rmul hy g₁
        have heq_m : y * ψ.1 a * g₁ = (y * g₁) * φ.1 a := by
          change y * (g₁ * φ.1 a * qinv g₁) * g₁ = y * g₁ * φ.1 a
          simp only [mul_assoc, qinv_mul hg₁, mul_one]
        rw [heq_m]
        exact AddSubgroup.subset_closure ⟨y * g₁, hy1, a, ha, rfl⟩
      · rw [zero_mul]; exact AddSubgroup.zero_mem _
      · intro u v _ _ hu hv; rw [add_mul]; exact AddSubgroup.add_mem _ hu hv
      · intro u _ hu; rw [neg_mul]; exact AddSubgroup.neg_mem _ hu
  have hg₁₂ : qnrd (g₂ * g₁) ≠ 0 := by rw [qnrd_mul]; exact mul_ne_zero hg₂ hg₁
  rw [idealActRep_eq_of_rmul C hd hd_neg (𝔞 * 𝔟) hg₁₂ heq₁₂]
  congr 1
  apply Subtype.ext
  exact conjAlgHom_mul hg₂ hg₁ φ.1

theorem idealAct_one (hd_neg : d < 0) (e : EmbClass C hd) :
    idealAct C hd hd_neg 1 e = e := by
  have h := idealAct_principal C hd hd_neg 1 e
  rwa [map_one] at h

/-- **The action of `Pic(O_d)` on `EmbClass C hd`.** -/
noncomputable def picAct (hd_neg : d < 0) :
    Pic (QuadraticOrder.numberFieldOrder d hd) → EmbClass C hd → EmbClass C hd :=
  fun c e ↦
    Quotient.liftOn (s := QuotientGroup.leftRel
        (toPrincipalIdeal (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
          (QuadraticAlgebra ℚ (d : ℚ) 0)).range)
      (ClassGroup.equiv (QuadraticAlgebra ℚ (d : ℚ) 0) c)
      (fun 𝔞 ↦ idealAct C hd hd_neg 𝔞 e)
      (fun 𝔞₁ 𝔞₂ hrel ↦ by
        obtain ⟨x, hx⟩ := QuotientGroup.leftRel_apply.mp hrel
        have h₂ : 𝔞₂ = 𝔞₁ * toPrincipalIdeal (QuadraticOrder.numberFieldOrder d hd).toSubalgebra
            (QuadraticAlgebra ℚ (d : ℚ) 0) x := by
          rw [hx, mul_inv_cancel_left]
        rw [h₂, idealAct_mul, idealAct_principal])

theorem picAct_mk (hd_neg : d < 0)
    (𝔞 : (FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0))ˣ)
    (e : EmbClass C hd) :
    picAct C hd hd_neg (ClassGroup.mk (QuadraticAlgebra ℚ (d : ℚ) 0) 𝔞) e =
      idealAct C hd hd_neg 𝔞 e := by
  unfold picAct
  rw [ClassGroup.equiv_mk]
  have h1 : Units.mapEquiv (↑(FractionalIdeal.canonicalEquiv
      (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0) (QuadraticAlgebra ℚ (d : ℚ) 0))) 𝔞 = 𝔞 := by
    apply Units.ext
    simp [FractionalIdeal.canonicalEquiv_self]
  change Quotient.liftOn (QuotientGroup.mk _) (fun 𝔟 ↦ idealAct C hd hd_neg 𝔟 e) _ = _
  rw [h1]
  rfl

/-- `MulAction` of `Pic(O_d)` on `EmbClass C hd`. -/
@[instance_reducible]
noncomputable def picMulAction (hd_neg : d < 0) :
    MulAction (Pic (QuadraticOrder.numberFieldOrder d hd)) (EmbClass C hd) where
  smul := picAct C hd hd_neg
  one_smul e := by
    show picAct C hd hd_neg 1 e = e
    rw [← map_one (ClassGroup.mk (R := (QuadraticOrder.numberFieldOrder d hd).toSubalgebra)
      (QuadraticAlgebra ℚ (d : ℚ) 0)), picAct_mk, idealAct_one]
  mul_smul c₁ c₂ e := by
    obtain ⟨𝔞₁, rfl⟩ := (QuadraticOrder.numberFieldOrder d hd).mkPic_surjective c₁
    obtain ⟨𝔞₂, rfl⟩ := (QuadraticOrder.numberFieldOrder d hd).mkPic_surjective c₂
    show picAct C hd hd_neg ((QuadraticOrder.numberFieldOrder d hd).mkPic 𝔞₁ *
        (QuadraticOrder.numberFieldOrder d hd).mkPic 𝔞₂) e =
      picAct C hd hd_neg ((QuadraticOrder.numberFieldOrder d hd).mkPic 𝔞₁)
        (picAct C hd hd_neg ((QuadraticOrder.numberFieldOrder d hd).mkPic 𝔞₂) e)
    rw [← map_mul, picAct_mk, picAct_mk, picAct_mk, idealAct_mul]

/-- **`alAct` commutes with `picAct`.** -/
theorem alAct_picAct (hd_neg : d < 0)
    (c : Pic (QuadraticOrder.numberFieldOrder d hd)) (e : EmbClass C hd) :
    alAct C hd (picAct C hd hd_neg c e) = picAct C hd hd_neg c (alAct C hd e) := by
  obtain ⟨𝔞, rfl⟩ := (QuadraticOrder.numberFieldOrder d hd).mkPic_surjective c
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  rw [picAct_mk, alAct_mk, picAct_mk, idealAct_mk, idealAct_mk]
  obtain ⟨j, g, hg, heq⟩ := exists_embIdealMul_eq_rmul C hd i hd_neg φ 𝔞
  rw [idealActRep_eq_of_rmul C hd hd_neg 𝔞 hg heq, alAct_mk]
  -- Show `embIdealMul (alPerm i) (alEmb i φ) 𝔞 = rmul (C.I (alPerm j)) (alElem j * g * qinv (alElem i))`
  set αi := alElem C i
  set αj := alElem C j
  have hαi : qnrd αi ≠ 0 := qnrd_alElem_ne_zero C i
  have hαj : qnrd αj ≠ 0 := qnrd_alElem_ne_zero C j
  have hγ : qnrd (αj * g * qinv αi) ≠ 0 := by
    rw [qnrd_mul, qnrd_mul, qnrd_qinv]
    exact mul_ne_zero (mul_ne_zero hαj hg) (inv_ne_zero hαi)
  have heq_al : embIdealMul C hd (alPerm C i) (alEmb C hd i φ).1 𝔞.1 =
      rmul (C.I (alPerm C j)) (αj * g * qinv αi) := by
    -- Multiply both sides on the right by `αi` and compare with `𝔓₀ · embIdealMul i φ 𝔞`!
    have hmul_eq : rmul (embIdealMul C hd (alPerm C i) (alEmb C hd i φ).1 𝔞.1) αi =
        rmul (C.I (alPerm C j)) (αj * g) := by
      have h1 : rmul (embIdealMul C hd (alPerm C i) (alEmb C hd i φ).1 𝔞.1) αi =
          mulSubgroup (ramIdeal C 0) (embIdealMul C hd i φ.1 𝔞.1) := by
        apply le_antisymm
        · intro z hz
          obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
          refine AddSubgroup.closure_induction
            (p := fun w _ ↦ w * αi ∈ mulSubgroup (ramIdeal C 0) (embIdealMul C hd i φ.1 𝔞.1))
            ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨y, hy, a, ha, rfl⟩
            have hyα : y * αi ∈ mulSubgroup (ramIdeal C 0) (C.I i) := by
              rw [mulSubgroup_ramIdeal_zero_I C i, dualP_eq_rmul_alElem C i]
              exact mul_mem_rmul hy αi
            have heq1 : y * (alEmb C hd i φ).1 a * αi = (y * αi) * φ.1 a := by
              change y * (αi * φ.1 a * qinv αi) * αi = y * αi * φ.1 a
              calc y * (αi * φ.1 a * qinv αi) * αi
                  = y * αi * φ.1 a * (qinv αi * αi) := by simp only [mul_assoc]
                _ = y * αi * φ.1 a := by rw [qinv_mul hαi, mul_one]
            rw [heq1]
            refine AddSubgroup.closure_induction
              (p := fun t _ ↦ t * φ.1 a ∈ mulSubgroup (ramIdeal C 0) (embIdealMul C hd i φ.1 𝔞.1))
              ?_ ?_ ?_ ?_ hyα
            · rintro _ ⟨r, hr, y', hy', rfl⟩
              rw [mul_assoc]
              exact mul_mem_mulSubgroup hr (mul_mem_embIdealMul C hd i φ.1 𝔞.1 hy' ha)
            · rw [zero_mul]; exact (mulSubgroup _ _).zero_mem
            · intro u v _ _ hu hv; rw [add_mul]; exact (mulSubgroup _ _).add_mem hu hv
            · intro u _ hu; rw [neg_mul]; exact (mulSubgroup _ _).neg_mem hu
          · rw [zero_mul]; exact (mulSubgroup _ _).zero_mem
          · intro u v _ _ hu hv; rw [add_mul]; exact (mulSubgroup _ _).add_mem hu hv
          · intro u _ hu; rw [neg_mul]; exact (mulSubgroup _ _).neg_mem hu
        · refine (AddSubgroup.closure_le _).mpr ?_
          rintro _ ⟨r, hr, w, hw, rfl⟩
          refine AddSubgroup.closure_induction
            (p := fun w _ ↦ r * w ∈ rmul (embIdealMul C hd (alPerm C i) (alEmb C hd i φ).1 𝔞.1) αi)
            ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨y, hy, a, ha, rfl⟩
            have hry : r * y ∈ rmul (C.I (alPerm C i)) αi := by
              rw [← dualP_eq_rmul_alElem C i]
              exact ramIdeal_zero_mul_mem_dualP C i hr hy
            obtain ⟨y', hy', hy'α⟩ := mem_rmul.mp hry
            refine mem_rmul.mpr ⟨y' * (alEmb C hd i φ).1 a,
              mul_mem_embIdealMul C hd (alPerm C i) (alEmb C hd i φ).1 𝔞.1 hy' ha, ?_⟩
            change y' * (αi * φ.1 a * qinv αi) * αi = r * (y * φ.1 a)
            calc y' * (αi * φ.1 a * qinv αi) * αi
                = (y' * αi) * φ.1 a * (qinv αi * αi) := by simp only [mul_assoc]
              _ = r * (y * φ.1 a) := by rw [hy'α, qinv_mul hαi, mul_one, mul_assoc]
          · rw [mul_zero]; exact (rmul _ _).zero_mem
          · intro u v _ _ hu hv; rw [mul_add]; exact (rmul _ _).add_mem hu hv
          · intro u _ hu; rw [mul_neg]; exact (rmul _ _).neg_mem hu
      have h2 : mulSubgroup (ramIdeal C 0) (rmul (C.I j) g) = rmul (C.I (alPerm C j)) (αj * g) := by
        rw [← rmul_rmul, ← dualP_eq_rmul_alElem C j, ← mulSubgroup_ramIdeal_zero_I C j]
        apply le_antisymm
        · refine (AddSubgroup.closure_le _).mpr ?_
          rintro _ ⟨r, hr, w, hw, rfl⟩
          obtain ⟨y, hy, rfl⟩ := mem_rmul.mp hw
          rw [← mul_assoc]
          exact mul_mem_rmul (mul_mem_mulSubgroup hr hy) g
        · intro z hz
          obtain ⟨w, hw, rfl⟩ := mem_rmul.mp hz
          refine AddSubgroup.closure_induction
            (p := fun w _ ↦ w * g ∈ mulSubgroup (ramIdeal C 0) (rmul (C.I j) g)) ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨r, hr, y, hy, rfl⟩
            rw [mul_assoc]
            exact mul_mem_mulSubgroup hr (mul_mem_rmul hy g)
          · rw [zero_mul]; exact (mulSubgroup _ _).zero_mem
          · intro u v _ _ hu hv; rw [add_mul]; exact (mulSubgroup _ _).add_mem hu hv
          · intro u _ hu; rw [neg_mul]; exact (mulSubgroup _ _).neg_mem hu
      rw [h1, heq, h2]
    have := congrArg (fun S ↦ rmul S (qinv αi)) hmul_eq
    simpa only [rmul_rmul, mul_qinv hαi, rmul_one] using this
  rw [idealActRep_eq_of_rmul C hd hd_neg 𝔞 hγ heq_al]
  congr 1
  apply Subtype.ext
  have h1 := conjAlgHom_mul hγ hαi φ.1
  have h2 := conjAlgHom_mul hαj hg φ.1
  have hprod : αj * g * qinv αi * αi = αj * g := by rw [mul_assoc, qinv_mul hαi, mul_one]
  refine AlgHom.ext fun z ↦ ?_
  have h1z := congrFun (congrArg DFunLike.coe h1) z
  have h2z := congrFun (congrArg DFunLike.coe h2) z
  change αj * (g * φ.1 z * qinv g) * qinv αj =
      (αj * g * qinv αi) * (αi * φ.1 z * qinv αi) * qinv (αj * g * qinv αi)
  simp only [conjAlgHom_apply] at h1z h2z
  rw [hprod] at h1z
  exact h2z.symm.trans h1z

/-- **Freeness of the `Pic(O_d)` action**: if `c • e = e`, then `c = 1`. -/
theorem picAct_free (hd_neg : d < 0)
    (c : Pic (QuadraticOrder.numberFieldOrder d hd)) (e : EmbClass C hd)
    (hfix : picAct C hd hd_neg c e = e) : c = 1 := by
  obtain ⟨𝔞, rfl⟩ := (QuadraticOrder.numberFieldOrder d hd).mkPic_surjective c
  obtain ⟨i, φ, rfl⟩ := mkEmbClass_surjective C hd e
  rw [picAct_mk, idealAct_mk] at hfix
  obtain ⟨j, g, hg, heq⟩ := exists_embIdealMul_eq_rmul C hd i hd_neg φ 𝔞
  rw [idealActRep_eq_of_rmul C hd hd_neg 𝔞 hg heq] at hfix
  have hj : j = i := congrArg Sigma.fst hfix
  subst hj
  obtain ⟨u, hu⟩ := (mkEmbClass_eq_iff C hd).mp hfix
  -- Set `g' = u * g`: then `embIdealMul i φ 𝔞 = rmul (C.I j) g'` and `g'` commutes with `φ(K)`!
  set g' : ℍ[ℚ, c₁, 0, c₃] := ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * g
  have hgu : qnrd ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) ≠ 0 := by rw [C.nrd_unit j u]; exact one_ne_zero
  have hg' : qnrd g' ≠ 0 := by rw [qnrd_mul]; exact mul_ne_zero hgu hg
  have heq' : embIdealMul C hd j φ.1 𝔞.1 = rmul (C.I j) g' := by
    rw [heq, ← rmul_rmul, rmul_unit (C.right_order j) u]
  have hcomm : g' * φ.1 ⟨0, 1⟩ = φ.1 ⟨0, 1⟩ * g' := by
    have h1 := congrFun (congrArg (fun ψ : OptEmb (C.O j) d hd ↦ (ψ.1 : _ → _)) hu) ⟨0, 1⟩
    change ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) * (g * φ.1 ⟨0, 1⟩ * qinv g) *
        qinv ((u : C.O j) : ℍ[ℚ, c₁, 0, c₃]) = φ.1 ⟨0, 1⟩ at h1
    have h2 := congrFun (congrArg DFunLike.coe (conjAlgHom_mul hgu hg φ.1)) ⟨0, 1⟩
    simp only [conjAlgHom_apply] at h2
    have h3 : g' * φ.1 ⟨0, 1⟩ * qinv g' = φ.1 ⟨0, 1⟩ := h2.trans h1
    have h4 := congrArg (· * g') h3
    simpa only [mul_assoc, qinv_mul hg', mul_one] using h4
  obtain ⟨x, hx⟩ := centralizer_K_in_quat C.hc₁.ne C.hc₃.ne hd_neg φ.1 hcomm
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact hg' (by rw [← hx]; simp [qnrd])
  -- Prove `𝔞.1 = spanSingleton x`, hence `[𝔞] = 1`!
  have h𝔞_eq : 𝔞.1 = FractionalIdeal.spanSingleton _ x := by
    ext a
    constructor
    · intro ha
      rw [FractionalIdeal.mem_spanSingleton]
      have ha_div : a * x⁻¹ ∈ (QuadraticOrder.numberFieldOrder d hd).toSubalgebra := by
        rw [numberFieldOrder_toSubalgebra d hd, ← φ.2]
        rw [← SetLike.mem_coe, C.right_order j]
        intro y hy
        have h1 : y * φ.1 a ∈ rmul (C.I j) g' := heq' ▸ mul_mem_embIdealMul C hd j φ.1 𝔞.1 hy ha
        obtain ⟨y', hy', hy'g⟩ := mem_rmul.mp h1
        have hφinv : φ.1 x⁻¹ = qinv g' := by
          have hmul1 : φ.1 x * φ.1 x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
          calc φ.1 x⁻¹ = qinv g' * (g' * φ.1 x⁻¹) := by rw [← mul_assoc, qinv_mul hg', one_mul]
            _ = qinv g' := by rw [← hx, hmul1, mul_one]
        have heq_y : y * φ.1 (a * x⁻¹) = y' := by
          rw [map_mul, ← mul_assoc, ← hy'g, hφinv, mul_assoc, mul_qinv hg', mul_one]
        rwa [heq_y]
      refine ⟨⟨a * x⁻¹, ha_div⟩, ?_⟩
      rw [Algebra.smul_def]
      show a * x⁻¹ * x = a
      rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    · intro ha
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).mp ha
      suffices hx_mem : x ∈ 𝔞.1 by
        exact 𝔞.1.1.smul_mem r hx_mem
      -- For every `b ∈ 𝔞⁻¹`, `x * b ∈ O_d` because `C.I j · φ(x * b) ⊆ C.I j · φ(𝔞) · φ(𝔞⁻¹) = C.I j`
      have h1eq : (𝔞.1 * (𝔞⁻¹).1 :
          FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) _) = 1 :=
        Units.mul_inv 𝔞
      have hxb : ∀ b ∈ (𝔞⁻¹).1, x * b ∈ (QuadraticOrder.numberFieldOrder d hd).toSubalgebra := by
        intro b hb
        rw [numberFieldOrder_toSubalgebra d hd, ← φ.2]
        rw [← SetLike.mem_coe, C.right_order j]
        intro y hy
        have hyx : y * φ.1 x ∈ embIdealMul C hd j φ.1 𝔞.1 := by
          rw [heq', hx]; exact mul_mem_rmul hy g'
        have hmem : (y * φ.1 x) * φ.1 b ∈ embIdealMul C hd j φ.1 (𝔞.1 * (𝔞⁻¹).1) := by
          rw [embIdealMul_mul_eq_mulSubgroup]
          exact AddSubgroup.subset_closure ⟨_, hyx, b, hb, rfl⟩
        rw [h1eq, embIdealMul_one C hd j φ] at hmem
        rwa [mul_assoc, ← map_mul] at hmem
      -- Write `1 ∈ 𝔞 * 𝔞⁻¹` to conclude `x = x * 1 ∈ 𝔞`
      have h1 : (1 : QuadraticAlgebra ℚ (d : ℚ) 0) ∈ (𝔞.1 * (𝔞⁻¹).1 :
          FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) _) := by
        rw [h1eq]
        exact FractionalIdeal.one_mem_one _
      have hstep : ∀ c ∈ (𝔞.1 * (𝔞⁻¹).1 :
          FractionalIdeal (nonZeroDivisors (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) _),
          x * c ∈ 𝔞.1 := by
        intro c hc
        refine FractionalIdeal.mul_induction_on (C := fun c ↦ x * c ∈ 𝔞.1) hc ?_ ?_
        · intro a ha b hb
          have heq1 : x * (a * b) =
              (⟨x * b, hxb b hb⟩ : (QuadraticOrder.numberFieldOrder d hd).toSubalgebra) • a := by
            rw [Algebra.smul_def]
            change x * (a * b) = (x * b) * a
            ring
          rw [heq1]
          exact 𝔞.1.1.smul_mem _ ha
        · intro u v hu hv
          rw [mul_add]
          exact 𝔞.1.1.add_mem hu hv
      simpa using hstep 1 h1
  rw [ClassGroup.mk_eq_one_iff_exists]
  exact ⟨Units.mk0 x hx0, Units.ext (by rw [coe_toPrincipalIdeal, Units.val_mk0, h𝔞_eq])⟩

end PicAction

end TauTrack.Corners.Embeddings
