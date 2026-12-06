import TauTrack.Braiding.Classification
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Discriminant forms as braidings (S76)

A `ℚ/ℤ`-valued quadratic map `Q` on a finite abelian group, read through a character
`χ : ℚ/ℤ → Kˣ`, is a quadratic form `χ ∘ Q` (`QuadForm.ofQuadraticMap`). At odd order it is the
self-braiding of a braiding of graded modules with the standard associator, unique up to gauge
(`existsUnique_braiding_of_quadraticMap`). With `e(x) = exp(2πix)` (`expChar`) and TauCeti's cyclic
model of the `A₂` discriminant form, this gives the `A₂` braiding on `ℤ/3` with twist `e(1/3)`
(`a2QuadForm_gen`, `a2_braiding`).

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Izv. Akad.
  Nauk SSSR 43 (1979).
-/

namespace TauTrack.Braiding

open TauCeti

section Bridge

variable {K : Type*} [CommMonoid K] {C : Type*} [AddCommGroup C]

/-- The polar form of a `ℚ/ℤ`-valued quadratic map, pushed through a character `χ` into `Kˣ`:
a bicharacter on `C`, written multiplicatively. -/
def polarBichar (Q : QuadraticMap ℤ C (AddCircle (1 : ℚ))) (χ : AddCircle (1 : ℚ) →+ Additive Kˣ) :
    Multiplicative C →* Multiplicative C →* Kˣ where
  toFun a :=
    { toFun b := (χ (QuadraticMap.polar Q a.toAdd b.toAdd)).toMul
      map_one' := by simp
      map_mul' b b' := by simp [QuadraticMap.polar_add_right] }
  map_one' := by
    ext b
    simp
  map_mul' a a' := by
    ext b
    simp [QuadraticMap.polar_add_left]

/-- **A `ℚ/ℤ`-valued quadratic map, read through a character, is a quadratic form**
`q(a) = χ(Q(a))` on `C` with values in `Kˣ`. -/
def QuadForm.ofQuadraticMap (Q : QuadraticMap ℤ C (AddCircle (1 : ℚ)))
    (χ : AddCircle (1 : ℚ) →+ Additive Kˣ) : QuadForm (Multiplicative C) K where
  toFun a := (χ (Q a.toAdd)).toMul
  map_inv' a := by simp
  polar := polarBichar Q χ
  polar_apply' a b := by
    simp [polarBichar, QuadraticMap.polar, toMul_sub, div_eq_mul_inv]

theorem QuadForm.ofQuadraticMap_apply (Q : QuadraticMap ℤ C (AddCircle (1 : ℚ)))
    (χ : AddCircle (1 : ℚ) →+ Additive Kˣ) (a : Multiplicative C) :
    QuadForm.ofQuadraticMap Q χ a = (χ (Q a.toAdd)).toMul := rfl

end Bridge

section OddOrder

variable {K : Type*} [CommSemiring K] {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C]

/-- **Discriminant forms of odd order are braidings.** A `ℚ/ℤ`-valued quadratic map on a finite
abelian group of odd order, read through a character, is the self-braiding of a braiding of
`C`-graded modules with the standard associator, and this braiding is unique up to gauge. -/
theorem existsUnique_braiding_of_quadraticMap {m : ℕ} (hm : Fintype.card C = 2 * m + 1)
    (Q : QuadraticMap ℤ C (AddCircle (1 : ℚ))) (χ : AddCircle (1 : ℚ) →+ Additive Kˣ) :
    (∃ R : RSymbols (FSymbols.ofMul K (Multiplicative C)),
      quadForm R = QuadForm.ofQuadraticMap Q χ) ∧
    ∀ R R' : RSymbols (FSymbols.ofMul K (Multiplicative C)),
      quadForm R = QuadForm.ofQuadraticMap Q χ → quadForm R' = QuadForm.ofQuadraticMap Q χ →
        GaugeEquiv R R' := by
  have hm' : Fintype.card (Multiplicative C) = 2 * m + 1 := by simpa using hm
  exact ⟨exists_quadForm_eq hm' _, fun R R' h h' ↦ (gaugeEquiv_iff hm' R R').2 (h.trans h'.symm)⟩

end OddOrder

section Exp

open Complex in
/-- The character `x ↦ exp(2πi x)` of `ℚ`. -/
noncomputable def expRat : ℚ →+ Additive ℂˣ where
  toFun x := Additive.ofMul (Units.mk0 (exp (2 * Real.pi * I * x)) (exp_ne_zero _))
  map_zero' := by simp
  map_add' x y := by
    rw [← ofMul_mul]
    congr 1
    ext
    simp [mul_add, exp_add]

open Complex in
theorem expRat_apply (x : ℚ) :
    ((expRat x).toMul : ℂ) = exp (2 * Real.pi * I * x) := rfl

/-- The character `e(x) = exp(2πi x)` of `ℚ/ℤ`. -/
noncomputable def expChar : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift _ expRat (by
    rintro _ ⟨n, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply Additive.toMul.injective
    ext
    rw [expRat_apply]
    simp only [zsmul_eq_mul, mul_one, Rat.cast_intCast, toMul_zero, Units.val_one]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * n = n * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I n)

open Complex in
theorem expChar_coe (x : ℚ) :
    ((expChar (x : AddCircle (1 : ℚ))).toMul : ℂ) = exp (2 * Real.pi * I * x) := rfl

end Exp

section A2

open IntegralLattice

/-- The `A₂` discriminant form on `ℤ/3`: TauCeti's cyclic model `typeAStandardQuadraticModule 2`,
isometric to the discriminant module of the `A₂` root lattice
(`TauCeti.IntegralLattice.typeADiscriminantQuadraticIsometry`). -/
noncomputable def a2Map : QuadraticMap ℤ (ZMod 3) (AddCircle (1 : ℚ)) :=
  (typeAStandardQuadraticModule 2).quadratic

theorem a2Map_one : a2Map 1 = (((1 : ℚ) / 3 : ℚ) : AddCircle (1 : ℚ)) := by
  refine (typeAStandardQuadraticModule_quadratic_one 2).trans ?_
  norm_num

/-- The quadratic form `e(Q)` of the `A₂` discriminant module. -/
noncomputable def a2QuadForm : QuadForm (Multiplicative (ZMod 3)) ℂ :=
  QuadForm.ofQuadraticMap a2Map expChar

/-- The generator of the `A₂` discriminant form has twist `e(1/3) = exp(2πi/3)`. -/
theorem a2QuadForm_gen :
    (a2QuadForm (Multiplicative.ofAdd 1) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [a2QuadForm, QuadForm.ofQuadraticMap_apply, toAdd_ofAdd, a2Map_one, expChar_coe]
  congr 1
  push_cast
  ring

/-- **The `A₂` braiding.** There is a braiding of `ℤ/3`-graded complex vector spaces with the
standard associator whose self-braiding is the `A₂` discriminant form, and it is unique up to
gauge. -/
theorem a2_braiding :
    (∃ R : RSymbols (FSymbols.ofMul ℂ (Multiplicative (ZMod 3))), quadForm R = a2QuadForm) ∧
    ∀ R R' : RSymbols (FSymbols.ofMul ℂ (Multiplicative (ZMod 3))),
      quadForm R = a2QuadForm → quadForm R' = a2QuadForm → GaugeEquiv R R' :=
  existsUnique_braiding_of_quadraticMap (m := 1) (by simp) a2Map expChar

end A2

end TauTrack.Braiding
