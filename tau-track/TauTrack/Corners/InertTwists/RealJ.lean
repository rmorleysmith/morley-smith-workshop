/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerBridge.SystemConj
import all Mathlib.Algebra.Field.Defs
import all Mathlib.FieldTheory.IsSepClosed
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.FieldTheory.FunctionField.Divisor.Principal
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Manin.LevelN
import all TauTrack.S73.RibetWalk
import all TauTrack.Siegel.EvenQuatGram
import TauCeti.Analysis.PositiveDefinite.Pullback
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.ThreeFourOne
import TauCeti.NumberTheory.Chebotarev.Crossing.TaggedCount
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.NumberTheory.Chebotarev.Density.Ramification
import TauCeti.NumberTheory.Chebotarev.GaloisCharacter.Cyclotomic.Series
import TauCeti.NumberTheory.EffectiveBounds.Discriminant.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.SUnits.Height
import TauCeti.NumberTheory.NumberField.Units.Conjugate

/-!
# The principal singular modulus is real at every conductor

Use TauCeti's explicit complex quadratic order and the lattice evaluation
from MainTheoremCM. The generator τ of the order satisfies −conj τ = τ − D,
so the modular invariant is fixed by complex conjugation.
-/

@[expose] public section

open UpperHalfPlane NumberField ComplexConjugate
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.QuadraticOrder
open TauTrack.Heegner.MainTheoremCM

namespace TauTrack.Corners.InertTwists

theorem conj_jPic_one {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f] :
    conj (jPic K hK ψ f 1) = jPic K hK ψ f 1 := by
  let D := (f : ℤ)^2 * NumberField.discr K
  have hd := IsTotallyComplex.discr_lt_zero hK
  have hD : D < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (Int.ofNat_ne_zero.mpr (NeZero.ne f))) hd
  let τ : ℍ := ⟨complexGenerator D, im_complexGenerator_pos hD⟩
  let ι := ψ.comp (algebraMap K (SeparableClosure K))
  let O := intAddMulOrder K f
  let I : O.invertibleProperFractionalIdeals := 1
  have hlat : (τ.periodPair.lattice : Set ℂ) =
      ι '' (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
    have he : (τ.periodPair.lattice : Set ℂ) =
        ((O.toSubalgebra.map ι.toIntAlgHom).toSubmodule : Set ℂ) := by
      unfold O
      rw [map_toSubalgebra_intAddMulOrder_eq_complexOrder hK hd.le,
        complexOrder_toSubmodule, PeriodPair.lattice, periodPair_ω₁, periodPair_ω₂, Set.pair_comm]
    rw [he]
    ext z
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, Subalgebra.mem_map, Set.mem_image]
    change (∃ x ∈ O.toSubalgebra, ι x = z) ↔
      ∃ x ∈ (1 : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K), ι x = z
    simp only [FractionalIdeal.mem_one_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,⟨⟨x,hx⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,x.2,rfl⟩
  have hj := jPicOfEmbedding_mkPic_eq hK ι f I hlat
  rw [show O.mkPic I = 1 from map_one _, UpperHalfPlane.weierstrassCurve_j_periodPair] at hj
  have hu : UpperHalfPlane.J • τ = ModularGroup.T ^ (-D) • τ := by
    apply UpperHalfPlane.ext
    rw [coe_J_smul, modular_T_zpow_smul]
    simp [τ, complexGenerator, map_ofNat]
    ring
  unfold jPic
  rw [hj, ← j_J_smul, hu, j_smul_SL2Z]

open TauTrack.HeegnerBridge TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]

/-- Reflection on the Picard orbit, with the origin fixed. -/
theorem conj_jPic_inv (a : Pic (intAddMulOrder K f)) :
    conj (jPic K hK ψ f a) = jPic K hK ψ f a⁻¹ := by
  let σ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  simpa only [mul_one] using conj_jPic_mul hK f (isComplexConj_complexConj σ ψ)
    (complexConj_not_mem_fixingSubgroup σ ψ) (conj_jPic_one hK ψ f) a

/-- Singular moduli fixed by the reflection are precisely the classes killed by two. -/
theorem jPic_real_iff (a : Pic (intAddMulOrder K f)) :
    (jPic K hK ψ f a).im = 0 ↔ a ^ 2 = 1 := by
  rw [← Complex.conj_eq_iff_im, conj_jPic_inv, (jPic_injective hK ψ f).eq_iff,
    sq, mul_eq_one_iff_eq_inv, eq_comm]

/-- The reflection acts on a cyclic orbit of period dividing four
by swapping positions one and three and fixing zero and two. -/
theorem conj_jPic_four (a : Pic (intAddMulOrder K f)) (ha : a ^ 4 = 1) {i : ℕ} (hi : i ≤ 4) :
    conj (jPic K hK ψ f (a ^ i)) = jPic K hK ψ f (a ^ (4-i)) := by
  rw [conj_jPic_inv, (jPic_injective hK ψ f).eq_iff]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_of_le hi, ha]

end TauTrack.Corners.InertTwists
