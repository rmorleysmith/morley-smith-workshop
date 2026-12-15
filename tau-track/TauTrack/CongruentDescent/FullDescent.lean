/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.CongruentDescent.FullDescentLocal
import TauTrack.CongruentDescent.LocalObstructions
import TauTrack.CongruentDescent.KernelDescent
import TauTrack.GrossZagier.TunnellCongruentNumber

/-!
# The full 2-descent on `E_n : y² = x³ - n²x`

The three points of order two of `E_n` are `(e, 0)` for `e ∈ {0, n, -n}`. For each of them Tau
Ceti's `twoTorsionCharacter` is a character `E[2] → μ₂`, and the image of the Kummer class of a
point `P` under it is the square class of `x(P) - e` (`explicitCoeff1_twoTorsionCharacter_kummerMap`,
Silverman X.1.4, recalled). This module assembles from these the classical full 2-descent:

* `IsCongruentModel W N`: `W` is `y² = x³ - N² x`; `congruentCurve n` and all its base changes are.
* `isDescentTriple_twoDescentUnit`: the three units `x - e` of a point form a descent triple.
* `sqEq_of_torsionRes_eq_kummerMap`: if the restriction of a class `c` to `L` is the Kummer class
  of a point `P ∈ E(L)`, the square class over `K` attached to `c` by the character of `(e, 0)`
  becomes, in `L`, the square class of `x(P) - e` (naturality of the Weil pairing and of the
  Kummer map).
* `eq_zero_of_explicitCoeff1_twoTorsionCharacter`: two characters of distinct points of order two
  detect `H¹(G_K, E[2])`.
* `selCoord n i c`: the squarefree integer attached to a class `c ∈ H¹(G_ℚ, E_n[2])` by the
  character of the `i`-th point of order two; `selCoord_injective` for any two of the three.
* `localTriple_of_mem_selmerGroup`: for a class of the 2-Selmer group, the triple
  `(selCoord 0, selCoord 1, selCoord 2)` is locally soluble at every place of `ℚ`; its forms at
  `ℚ_[p]` and `ℝ` follow.
* `sqEq_selCoord_add_kummerMap`: adding the Kummer class of a rational point `P` multiplies the
  coordinates by the square classes of `x(P) - e`.
-/

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain
open TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.Szpiro.Places TauTrack.IsogenyBSD TauTrack.GrossZagier.TunnellCongruentNumber
open Rat.HeightOneSpectrum

namespace TauTrack.CongruentDescent

/-! ### The model `y² = x³ - N² x` -/

section Model

variable {K : Type*} [Field K]

/-- **`W` is the curve `y² = x³ - N² x`.** -/
structure IsCongruentModel (W : WeierstrassCurve K) (N : K) : Prop where
  a₁ : W.a₁ = 0
  a₂ : W.a₂ = 0
  a₃ : W.a₃ = 0
  a₄ : W.a₄ = -N ^ 2
  a₆ : W.a₆ = 0

namespace IsCongruentModel

variable {W : WeierstrassCurve K} {N : K} (hW : IsCongruentModel W N)
include hW

theorem equation_iff (x y : K) : W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - N ^ 2 * x := by
  rw [Affine.equation_iff, hW.a₁, hW.a₂, hW.a₃, hW.a₄, hW.a₆]
  constructor <;> intro h <;> linear_combination h

theorem polynomialY_evalEval (e : K) : W.toAffine.polynomialY.evalEval e 0 = 0 := by
  rw [Affine.evalEval_polynomialY, hW.a₁, hW.a₃]
  ring

theorem neg_polynomialX_evalEval (e : K) :
    -W.toAffine.polynomialX.evalEval e 0 = 3 * e ^ 2 - N ^ 2 := by
  rw [Affine.evalEval_polynomialX, hW.a₁, hW.a₂, hW.a₄]
  ring

theorem nonsingular {e : K} (he : e ^ 3 - N ^ 2 * e = 0) (hc : 3 * e ^ 2 - N ^ 2 ≠ 0) :
    W.toAffine.Nonsingular e 0 := by
  rw [Affine.nonsingular_iff', hW.equation_iff]
  refine ⟨by linear_combination -he, Or.inl ?_⟩
  rw [hW.a₁, hW.a₂, hW.a₄]
  intro h
  exact hc (by linear_combination -h)

end IsCongruentModel

/-- The `x`-coordinates `0, N, -N` of the points of order two of `y² = x³ - N² x`. -/
def rootE (N : K) : Fin 3 → K := ![0, N, -N]

theorem rootE_cube (N : K) (i : Fin 3) : rootE N i ^ 3 - N ^ 2 * rootE N i = 0 := by
  fin_cases i <;> simp [rootE] <;> ring

theorem rootE_deriv {N : K} (hN : N ≠ 0) (h2 : (2 : K) ≠ 0) (i : Fin 3) :
    3 * rootE N i ^ 2 - N ^ 2 ≠ 0 := by
  fin_cases i
  · simpa [rootE] using hN
  · simp only [rootE, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show 3 * N ^ 2 - N ^ 2 = 2 * N ^ 2 by ring]
    exact mul_ne_zero h2 (pow_ne_zero 2 hN)
  · simp only [rootE, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [show 3 * (-N) ^ 2 - N ^ 2 = 2 * N ^ 2 by ring]
    exact mul_ne_zero h2 (pow_ne_zero 2 hN)

theorem map_rootE {L : Type*} [Field L] (f : K →+* L) (N : K) (i : Fin 3) :
    f (rootE N i) = rootE (f N) i := by
  fin_cases i <;> simp [rootE]

theorem rootE_injective {N : K} (hN : N ≠ 0) (h2 : (2 : K) ≠ 0) :
    Function.Injective (rootE N) := by
  intro i j h
  have h2N : 2 * N ≠ 0 := mul_ne_zero h2 hN
  fin_cases i <;> fin_cases j <;> simp [rootE] at h ⊢ <;>
    first
    | exact absurd h.symm hN
    | exact absurd h hN
    | exact absurd (by linear_combination h) h2N
    | exact absurd (by linear_combination -h) h2N

/-- **The descent triple of a point**: the units `x - e` of Tau Ceti's `twoDescentUnit` at the three
points `(0, 0)`, `(N, 0)`, `(-N, 0)` of order two form a descent triple. -/
theorem isDescentTriple_twoDescentUnit [DecidableEq K] {W : WeierstrassCurve K} {N : K}
    (hW : IsCongruentModel W N) (hN : N ≠ 0) (h2 : (2 : K) ≠ 0) {n : ℤ} (hn : (n : K) = N)
    {e₀ e₁ e₂ : K} (he₀ : e₀ = 0) (he₁ : e₁ = N) (he₂ : e₂ = -N)
    (hT₀ : W.toAffine.Nonsingular e₀ 0) (hψ₀ : W.toAffine.polynomialY.evalEval e₀ 0 = 0)
    (hT₁ : W.toAffine.Nonsingular e₁ 0) (hψ₁ : W.toAffine.polynomialY.evalEval e₁ 0 = 0)
    (hT₂ : W.toAffine.Nonsingular e₂ 0) (hψ₂ : W.toAffine.polynomialY.evalEval e₂ 0 = 0)
    (P : W.toAffine.Point) :
    IsDescentTriple n (W.twoDescentUnit hT₀ hψ₀ P : K) (W.twoDescentUnit hT₁ hψ₁ P : K)
      (W.twoDescentUnit hT₂ hψ₂ P : K) := by
  subst he₀ he₁ he₂ hn
  rcases P with _ | ⟨x, y, h⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  have hxy : y ^ 2 = x ^ 3 - (n : K) ^ 2 * x := (hW.equation_iff x y).mp h.1
  have h2N : 2 * (n : K) ≠ 0 := mul_ne_zero h2 hN
  by_cases hx0 : x = 0
  · subst hx0
    have hne₁ : (0 : K) ≠ n := fun h ↦ hN h.symm
    have hne₂ : (0 : K) ≠ -n := fun h ↦ hN (neg_eq_zero.mp h.symm)
    rw [coe_twoDescentUnit_some_of_eq W hT₀ hψ₀ h rfl, hW.neg_polynomialX_evalEval,
      coe_twoDescentUnit_some_of_ne W hT₁ hψ₁ h hne₁,
      coe_twoDescentUnit_some_of_ne W hT₂ hψ₂ h hne₂]
    exact Or.inr (Or.inl ⟨by ring, by ring, by ring⟩)
  by_cases hx1 : x = n
  · subst hx1
    have hne₂ : (n : K) ≠ -n := fun h ↦ h2N (by linear_combination h)
    rw [coe_twoDescentUnit_some_of_ne W hT₀ hψ₀ h hx0,
      coe_twoDescentUnit_some_of_eq W hT₁ hψ₁ h rfl, hW.neg_polynomialX_evalEval,
      coe_twoDescentUnit_some_of_ne W hT₂ hψ₂ h hne₂]
    exact Or.inr (Or.inr (Or.inl ⟨by ring, by ring, by ring⟩))
  by_cases hx2 : x = -n
  · subst hx2
    rw [coe_twoDescentUnit_some_of_ne W hT₀ hψ₀ h hx0,
      coe_twoDescentUnit_some_of_ne W hT₁ hψ₁ h hx1,
      coe_twoDescentUnit_some_of_eq W hT₂ hψ₂ h rfl, hW.neg_polynomialX_evalEval]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, by ring, by ring⟩)))
  have hy : y ≠ 0 := by
    rintro rfl
    have h0 : x * (x - n) * (x + n) = 0 := by linear_combination -hxy
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · exact hx0 h0
      · exact hx1 (sub_eq_zero.mp h0)
    · exact hx2 (eq_neg_of_add_eq_zero_left h0)
  rw [coe_twoDescentUnit_some_of_ne W hT₀ hψ₀ h hx0,
    coe_twoDescentUnit_some_of_ne W hT₁ hψ₁ h hx1,
    coe_twoDescentUnit_some_of_ne W hT₂ hψ₂ h hx2]
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, y, hy, hxy, by ring, by ring, by ring⟩)))

end Model

/-! ### Square classes from Kummer classes -/

/-- Units with the same Kummer class have the same square class. -/
theorem sqEq_of_kummerMap_eq {K : Type*} [Field K] (h2 : IsUnit ((2 : ℕ) : K)) {a b : Kˣ}
    (h : kummerMap K 2 h2 a = kummerMap K 2 h2 b) : SqEq (a : K) (b : K) := by
  have h1 : kummerMap K 2 h2 (a * b⁻¹) = 1 := by
    rw [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨s, hs⟩ := (kummerMap_eq_one_iff h2 _).mp h1
  refine ⟨s, s.ne_zero, ?_⟩
  have := congrArg Units.val hs
  simp only [Units.val_pow_eq_pow_val, Units.val_mul] at this
  rw [this, mul_left_comm, Units.mul_inv, mul_one]

/-! ### Restriction to a completion -/

section Transfer

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
  {L : Type*} [Field L] [Algebra K L] [DecidableEq L]

/-- **The local square class of a global class**: if the restriction of `c ∈ H¹(G_K, E[2])` to `L`
is the Kummer class of `P ∈ E(L)`, and `a ∈ Kˣ` represents the image of `c` under the character of
the point `(e, 0)`, then `a` and `x(P) - e` have the same square class in `L`. -/
theorem sqEq_of_torsionRes_eq_kummerMap (h2K : IsUnit ((2 : ℕ) : K)) (h2L : IsUnit ((2 : ℕ) : L))
    (τL : SeparableClosure K →ₐ[K] SeparableClosure L) {e : K}
    (hT : W.toAffine.Nonsingular e 0) (hψ : W.toAffine.polynomialY.evalEval e 0 = 0)
    (hT' : (W.baseChange L).toAffine.Nonsingular (algebraMap K L e) 0)
    (hψ' : (W.baseChange L).toAffine.polynomialY.evalEval (algebraMap K L e) 0 = 0)
    (c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2))
    (P : (W.baseChange L).toAffine.Point)
    (hP : W.torsionRes τL 2 c = (W.baseChange L).kummerMap 2 h2L P)
    (a : Kˣ) (ha : Multiplicative.toAdd (kummerMap K 2 h2K a) =
      explicitCoeff1 _ _ (W.twoTorsionCharacter hT hψ h2K) continuous_of_discreteTopology c) :
    SqEq (algebraMap K L a) ((W.baseChange L).twoDescentUnit hT' hψ' P : L) := by
  have hTT : (⟨.some (algebraMap K L e) 0 hT', Affine.Point.some_mem_torsionBy_two hT' hψ'⟩ :
      AddSubgroup.torsionBy (W.baseChange L).toAffine.Point (2 : ℕ)).val =
      W.toAffine.pointMap L (⟨.some e 0 hT, Affine.Point.some_mem_torsionBy_two hT hψ⟩ :
        AddSubgroup.torsionBy W.toAffine.Point (2 : ℕ)).val := by
    simp only [Affine.pointMap_some, map_zero]
  have key := W.explicitMap1_explicitCoeff1_weilPairingCoeff 2 h2K τL hTT c
  rw [← W.twoTorsionCharacter_eq_weilPairingCoeff hT hψ h2K,
    ← (W.baseChange L).twoTorsionCharacter_eq_weilPairingCoeff hT' hψ' h2L,
    ← ha, explicitMap1_kummerMap, hP, explicitCoeff1_twoTorsionCharacter_kummerMap] at key
  exact sqEq_of_kummerMap_eq h2L (Multiplicative.toAdd.injective key)

end Transfer

/-! ### Two characters detect `H¹(G_K, E[2])` -/

section Injective

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- **Two characters detect `H¹(G_K, E[2])`**: a class killed by the characters of two distinct
points `(e₁, 0)`, `(e₂, 0)` of order two vanishes. On a cocycle `z`, the two images are
coboundaries into the trivial module `μ₂`, hence zero, so every value of `z` lies in
`{O, (e₁, 0)} ∩ {O, (e₂, 0)} = {O}`. -/
theorem eq_zero_of_explicitCoeff1_twoTorsionCharacter (h2 : IsUnit ((2 : ℕ) : K)) {e₁ e₂ : K}
    (hT₁ : W.toAffine.Nonsingular e₁ 0) (hψ₁ : W.toAffine.polynomialY.evalEval e₁ 0 = 0)
    (hT₂ : W.toAffine.Nonsingular e₂ 0) (hψ₂ : W.toAffine.polynomialY.evalEval e₂ 0 = 0)
    (he : e₁ ≠ e₂) (c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2))
    (h₁ : explicitCoeff1 _ _ (W.twoTorsionCharacter hT₁ hψ₁ h2) continuous_of_discreteTopology c =
      0)
    (h₂ : explicitCoeff1 _ _ (W.twoTorsionCharacter hT₂ hψ₂ h2) continuous_of_discreteTopology c =
      0) :
    c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
  rw [H1pi_eq_zero_iff]
  suffices hz : (z : AbsoluteGaloisGroup K → W.TorsionCoeff 2) = 0 by
    rw [hz]
    exact AddSubgroup.zero_mem _
  have hval : ∀ {e : K} (hT : W.toAffine.Nonsingular e 0)
      (hψ : W.toAffine.polynomialY.evalEval e 0 = 0),
      explicitCoeff1 _ _ (W.twoTorsionCharacter hT hψ h2) continuous_of_discreteTopology
        (z : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)) = 0 →
      ∀ g, ((z : AbsoluteGaloisGroup K → W.TorsionCoeff 2) g : W.PointCoeff) = 0 ∨
        ((z : AbsoluteGaloisGroup K → W.TorsionCoeff 2) g : W.PointCoeff) =
          W.basePointCoeff (.some e 0 hT) := by
    intro e hT hψ hc g
    rw [explicitCoeff1_mk, H1pi_eq_zero_iff, mem_B1_iff] at hc
    obtain ⟨a, ha⟩ := hc
    have hg := (cocyclesMap1_apply _ _ _ _ _ _ _ _ z g).symm.trans (ha g).symm
    rw [mu2_smul_eq_self, sub_self] at hg
    exact (W.twoTorsionCharacter_eq_zero_iff hT hψ h2).mp hg
  funext g
  rcases hval hT₁ hψ₁ h₁ g with h | h
  · exact ZeroMemClass.coe_eq_zero.mp h
  rcases hval hT₂ hψ₂ h₂ g with h' | h'
  · exact ZeroMemClass.coe_eq_zero.mp h'
  exfalso
  have := W.basePointCoeff_injective (h.symm.trans h')
  simp only [Affine.Point.some.injEq] at this
  exact he this.1

end Injective

/-! ### The congruent-number curve -/

theorem isCongruentModel_congruentCurve (n : ℕ) :
    IsCongruentModel (congruentCurve n) ((n : ℤ) : ℚ) where
  a₁ := by simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]
  a₂ := by simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]
  a₃ := by simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]
  a₄ := by simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]
  a₆ := by simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

theorem isCongruentModel_baseChange (n : ℕ) (L : Type*) [Field L] [Algebra ℚ L] :
    IsCongruentModel ((congruentCurve n).baseChange L) ((n : ℤ) : L) := by
  have h := isCongruentModel_congruentCurve n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show algebraMap ℚ L (congruentCurve n).a₁ = 0
    rw [h.a₁, map_zero]
  · show algebraMap ℚ L (congruentCurve n).a₂ = 0
    rw [h.a₂, map_zero]
  · show algebraMap ℚ L (congruentCurve n).a₃ = 0
    rw [h.a₃, map_zero]
  · show algebraMap ℚ L (congruentCurve n).a₄ = _
    rw [h.a₄, map_neg, map_pow, map_intCast]
  · show algebraMap ℚ L (congruentCurve n).a₆ = 0
    rw [h.a₆, map_zero]

section Congruent

variable (n : ℕ) [NeZero n]

theorem isUnit_two_rat : IsUnit ((2 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)

theorem intCast_n_ne_zero_of_ratAlgebra (L : Type*) [Field L] [Algebra ℚ L] :
    ((n : ℤ) : L) ≠ 0 :=
  intCast_ne_zero_of_ratAlgebra (by exact_mod_cast NeZero.ne n)

theorem two_ne_zero_of_ratAlgebra (L : Type*) [Field L] [Algebra ℚ L] : (2 : L) ≠ 0 := by
  have := (isUnit_two_natCast_of_ratAlgebra L).ne_zero
  exact_mod_cast this

omit [NeZero n] in
/-- The point `(e_i, 0)` of order two of `y² = x³ - n² x`. -/
theorem nonsingular_rootE {L : Type*} [Field L] {W : WeierstrassCurve L}
    (hW : IsCongruentModel W ((n : ℤ) : L)) (hN : ((n : ℤ) : L) ≠ 0) (h2 : (2 : L) ≠ 0)
    (i : Fin 3) : W.toAffine.Nonsingular (rootE ((n : ℤ) : L) i) 0 :=
  hW.nonsingular (rootE_cube _ i) (rootE_deriv hN h2 i)

/-- The point `(e_i, 0)` of `E_n(ℚ)`. -/
theorem nonsingular_rootE_rat (i : Fin 3) :
    (congruentCurve n).toAffine.Nonsingular (rootE ((n : ℤ) : ℚ) i) 0 :=
  nonsingular_rootE n (isCongruentModel_congruentCurve n)
    (intCast_n_ne_zero_of_ratAlgebra n ℚ) two_ne_zero i

/-- The point `(e_i, 0)` of `E_n(ℚ)`, transported to a `ℚ`-algebra field `L`. -/
theorem nonsingular_algebraMap_rootE (L : Type*) [Field L] [Algebra ℚ L] (i : Fin 3) :
    ((congruentCurve n).baseChange L).toAffine.Nonsingular
      (algebraMap ℚ L (rootE ((n : ℤ) : ℚ) i)) 0 := by
  rw [map_rootE, map_intCast]
  exact nonsingular_rootE n (isCongruentModel_baseChange n L)
    (intCast_n_ne_zero_of_ratAlgebra n L) (two_ne_zero_of_ratAlgebra L) i

/-- The character of `E_n[2]` attached to the `i`-th point of order two. -/
noncomputable abbrev congruentCharacter (i : Fin 3) :=
  (congruentCurve n).twoTorsionCharacter (nonsingular_rootE_rat n i)
    ((isCongruentModel_congruentCurve n).polynomialY_evalEval _) isUnit_two_rat

/-- The unit `x - e_i` of a rational point of `E_n`. -/
noncomputable abbrev congruentUnit (i : Fin 3) (P : (congruentCurve n).toAffine.Point) : ℚˣ :=
  (congruentCurve n).twoDescentUnit
    (nonsingular_rootE_rat n i)
    ((isCongruentModel_congruentCurve n).polynomialY_evalEval _) P

/-! ### Squarefree representatives of classes of `H¹(G_ℚ, μ₂)` -/

/-- The squarefree integer whose Kummer class is a given class of `H¹(G_ℚ, μ₂)`. -/
noncomputable def sqfreeOf (h : H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)) : ℤ :=
  squarefreeRep (QuotientGroup.mk
    (Classical.choose (kummerMap_surjective isUnit_two_rat (Multiplicative.ofAdd h))))

theorem sqfreeOf_ne_zero (h : H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)) : sqfreeOf h ≠ 0 :=
  squarefreeRep_ne_zero _

theorem squarefree_sqfreeOf (h : H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)) :
    Squarefree (sqfreeOf h) :=
  squarefree_squarefreeRep _

/-- **`sqfreeOf h` represents `h`.** -/
theorem kummerMap_sqfreeOf (h : H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)) :
    Multiplicative.toAdd (kummerMap ℚ 2 isUnit_two_rat
      (Units.mk0 (sqfreeOf h : ℚ) (Int.cast_ne_zero.mpr (sqfreeOf_ne_zero h)))) = h := by
  set a := Classical.choose (kummerMap_surjective isUnit_two_rat (Multiplicative.ofAdd h))
  have ha : kummerMap ℚ 2 isUnit_two_rat a = Multiplicative.ofAdd h :=
    Classical.choose_spec (kummerMap_surjective isUnit_two_rat (Multiplicative.ofAdd h))
  have hmk := mk_squarefreeRep (QuotientGroup.mk a :
    ℚˣ ⧸ (powMonoidHom 2 : ℚˣ →* ℚˣ).range)
  rw [QuotientGroup.eq] at hmk
  obtain ⟨b, hb⟩ := hmk
  have hb1 : kummerMap ℚ 2 isUnit_two_rat (powMonoidHom 2 b) = 1 :=
    (kummerMap_eq_one_iff isUnit_two_rat _).mpr ⟨b, rfl⟩
  rw [hb, map_mul, map_inv] at hb1
  have : kummerMap ℚ 2 isUnit_two_rat
      (Units.mk0 (squarefreeRep (QuotientGroup.mk a) : ℚ)
        (Int.cast_ne_zero.mpr (squarefreeRep_ne_zero _))) = kummerMap ℚ 2 isUnit_two_rat a :=
    eq_of_inv_mul_eq_one hb1
  unfold sqfreeOf
  rw [this, ha]
  rfl

theorem sqfreeOf_injective : Function.Injective sqfreeOf := by
  intro h₁ h₂ h
  rw [← kummerMap_sqfreeOf h₁, ← kummerMap_sqfreeOf h₂]
  congr 2
  exact Units.ext (by simp [h])

/-! ### The coordinates of a class of `H¹(G_ℚ, E_n[2])` -/

/-- **The `i`-th coordinate of a class `c ∈ H¹(G_ℚ, E_n[2])`**: the squarefree integer whose square
class is the image of `c` under the character of the `i`-th point of order two. For the Kummer
class of a point `P` it is the squarefree part of `x(P) - e_i`. -/
noncomputable def selCoord (i : Fin 3)
    (c : H1 (AbsoluteGaloisGroup ℚ) ((congruentCurve n).TorsionCoeff 2)) : ℤ :=
  sqfreeOf (explicitCoeff1 _ _ (congruentCharacter n i) continuous_of_discreteTopology c)

theorem selCoord_ne_zero (i : Fin 3) (c) : selCoord n i c ≠ 0 := sqfreeOf_ne_zero _

theorem squarefree_selCoord (i : Fin 3) (c) : Squarefree (selCoord n i c) :=
  squarefree_sqfreeOf _

theorem kummerMap_selCoord (i : Fin 3) (c) :
    Multiplicative.toAdd (kummerMap ℚ 2 isUnit_two_rat
      (Units.mk0 (selCoord n i c : ℚ) (Int.cast_ne_zero.mpr (selCoord_ne_zero n i c)))) =
      explicitCoeff1 _ _ (congruentCharacter n i) continuous_of_discreteTopology c :=
  kummerMap_sqfreeOf _

/-- **Any two coordinates determine the class.** -/
theorem selCoord_injective {i j : Fin 3} (hij : i ≠ j) {c₁ c₂}
    (hi : selCoord n i c₁ = selCoord n i c₂) (hj : selCoord n j c₁ = selCoord n j c₂) :
    c₁ = c₂ := by
  rw [← sub_eq_zero]
  have hrE := rootE_injective (intCast_n_ne_zero_of_ratAlgebra n ℚ) two_ne_zero
  refine eq_zero_of_explicitCoeff1_twoTorsionCharacter (congruentCurve n) isUnit_two_rat
    (nonsingular_rootE_rat n i)
    ((isCongruentModel_congruentCurve n).polynomialY_evalEval _)
    (nonsingular_rootE_rat n j)
    ((isCongruentModel_congruentCurve n).polynomialY_evalEval _)
    (fun h ↦ hij (hrE h)) _ ?_ ?_
  · rw [map_sub, sub_eq_zero]
    exact sqfreeOf_injective hi
  · rw [map_sub, sub_eq_zero]
    exact sqfreeOf_injective hj

/-! ### Local solubility of the coordinates of a Selmer class -/

/-- **The coordinates of a 2-Selmer class are locally soluble at every place.** -/
theorem localTriple_of_mem_selmerGroup
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    {c : H1 (AbsoluteGaloisGroup ℚ) ((congruentCurve n).TorsionCoeff 2)}
    (hc : c ∈ (congruentCurve n).selmerGroup τ 2) (v : Place ℚ) :
    LocalTriple v.Completion n (selCoord n 0 c) (selCoord n 1 c) (selCoord n 2 c) := by
  classical
  have hloc := ((congruentCurve n).mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap τ
    isUnit_two_rat).mp hc v
  obtain ⟨P, hP⟩ := hloc
  have h2L : IsUnit ((2 : ℕ) : v.Completion) := isUnit_two_natCast_of_ratAlgebra _
  have hW := isCongruentModel_baseChange n v.Completion
  have hψ' : ∀ i : Fin 3, ((congruentCurve n).baseChange v.Completion).toAffine.polynomialY.evalEval
      (algebraMap ℚ v.Completion (rootE ((n : ℤ) : ℚ) i)) 0 = 0 := fun i ↦ hW.polynomialY_evalEval _
  have hsq : ∀ i : Fin 3, SqEq ((selCoord n i c : ℤ) : v.Completion)
      (((congruentCurve n).baseChange v.Completion).twoDescentUnit
        (nonsingular_algebraMap_rootE n v.Completion i) (hψ' i) P : v.Completion) := by
    intro i
    have := sqEq_of_torsionRes_eq_kummerMap (congruentCurve n) isUnit_two_rat h2L (τ v)
      (nonsingular_rootE_rat n i)
      ((isCongruentModel_congruentCurve n).polynomialY_evalEval _)
      (nonsingular_algebraMap_rootE n v.Completion i) (hψ' i) c P hP.symm _
      (kummerMap_selCoord n i c)
    simpa using this
  refine ⟨_, _, _, ?_, hsq 0, hsq 1, hsq 2⟩
  refine isDescentTriple_twoDescentUnit hW (intCast_n_ne_zero_of_ratAlgebra n _)
    (two_ne_zero_of_ratAlgebra _)
    (n := (n : ℤ)) rfl ?_ ?_ ?_ _ _ _ _ _ _ P
  · simp [rootE]
  · simp [rootE]
  · simp [rootE]

/-- The coordinates of a 2-Selmer class are locally soluble over `ℚ_[p]`. -/
theorem localTriple_padic_of_mem_selmerGroup
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    {c : H1 (AbsoluteGaloisGroup ℚ) ((congruentCurve n).TorsionCoeff 2)}
    (hc : c ∈ (congruentCurve n).selmerGroup τ 2) (p : ℕ) [hp : Fact p.Prime] :
    LocalTriple ℚ_[p] n (selCoord n 0 c) (selCoord n 1 c) (selCoord n 2 c) := by
  have : Fact (primesEquiv (place ⟨p, hp.out⟩) : ℕ).Prime := ⟨(primesEquiv _).2⟩
  have h := (localTriple_of_mem_selmerGroup n τ hc (Sum.inl (place ⟨p, hp.out⟩))).map
    (adicCompletion.padicEquiv (place ⟨p, hp.out⟩)).toRingHom
  have hpe : primesEquiv (place ⟨p, hp.out⟩) = ⟨p, hp.out⟩ := primesEquiv_place' _
  revert h
  generalize primesEquiv (place ⟨p, hp.out⟩) = P at hpe
  subst hpe
  exact id

/-- The coordinates of a 2-Selmer class are locally soluble over `ℝ`. -/
theorem localTriple_real_of_mem_selmerGroup
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    {c : H1 (AbsoluteGaloisGroup ℚ) ((congruentCurve n).TorsionCoeff 2)}
    (hc : c ∈ (congruentCurve n).selmerGroup τ 2) :
    LocalTriple ℝ n (selCoord n 0 c) (selCoord n 1 c) (selCoord n 2 c) :=
  (localTriple_of_mem_selmerGroup n τ hc (Sum.inr Rat.infinitePlace)).map
    (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
      Rat.isReal_infinitePlace).toRingHom

/-! ### Adding the Kummer class of a rational point -/

/-- **Adding the Kummer class of `P ∈ E_n(ℚ)`** multiplies the `i`-th coordinate by the square
class of `x(P) - e_i`. -/
theorem sqEq_selCoord_add_kummerMap (i : Fin 3)
    (c : H1 (AbsoluteGaloisGroup ℚ) ((congruentCurve n).TorsionCoeff 2))
    (P : (congruentCurve n).toAffine.Point) :
    SqEq ((selCoord n i (c + (congruentCurve n).kummerMap 2 isUnit_two_rat P) : ℤ) : ℚ)
      ((selCoord n i c : ℚ) * (congruentUnit n i P : ℚ)) := by
  have key := kummerMap_selCoord n i (c + (congruentCurve n).kummerMap 2 isUnit_two_rat P)
  rw [map_add, ← kummerMap_selCoord n i c, congruentCharacter,
    explicitCoeff1_twoTorsionCharacter_kummerMap, ← toAdd_mul, ← map_mul] at key
  have := sqEq_of_kummerMap_eq isUnit_two_rat (Multiplicative.toAdd.injective key)
  simpa using this

end Congruent

end TauTrack.CongruentDescent
