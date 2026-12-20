module

public import TauTrack.HeegnerBridge.Roots
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.QuaternionBasis
import all Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import all Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.LinearAlgebra.Matrix.Transvection
import all Mathlib.NumberTheory.NumberField.Basic
import all Mathlib.SetTheory.ZFC.PSet
import all Mathlib.Topology.Category.TopPair
import all TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
import all TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.BinaryQuadraticForm.HilbertClassPolynomial
import all TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Class
import all TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Functoriality
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
import all TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
import all TauCeti.Topology.PathComponent
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.Heegner.ModularPolynomialKronecker
import all TauTrack.HeegnerBridge.CMValues
import all TauTrack.HeegnerBridge.Roots
import all TauTrack.HeegnerBridge.Trace
import all TauTrack.Kolyvagin.RingClassTower
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Flat.Rank
import Mathlib.Tactic.Determinant.Echelon.Reflection
import Mathlib.Tactic.Echelon.Bareiss
import Mathlib.Tactic.Echelon.Cert
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Tower
import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Index.Discriminant

/-!
# Heegner points on `X₀(N)` through the pair `(j, j(N·))`

Let `N` be a prime, `K` an imaginary quadratic field and `𝔫 ≠ 𝔫'` the two primes of `K` of norm
`N` (the Heegner hypothesis). For an order `O_f` with `N ∤ f` and a class `c ∈ Pic(O_f)`, a
**Heegner point** for `c` is a point `τ` of the upper half-plane with

  `j(τ) = j(c)`  and  `j(Nτ) = j([𝔫] c)`.

Such a point exists for every `c` (`exists_heegnerTau`): it is a root of `Φ_N(j(c), Y)`. When the
classes of `𝔫` and `𝔫'` in `Pic(O_f)` differ and the units of `O_f` are `±1`, the function `j(N·)`
separates the fibre of `X₀(N) → X(1)` at `τ` (`injective_orbitVal_heegner`), so every function
`F` on `X₀(N)` with rational expansions at the cusps takes at `τ` the value of an element
`heegnerValue E c` of the ring class field `K[f]`, and

  `σ_g (heegnerValue E c) = heegnerValue E (g ⋆ c)`

for the Artin automorphism `σ_g` of `g ∈ Pic(O_f)` (`artin_heegnerValue`).

For a prime `q ∤ fN` inert in `K`, the `q + 1` points `Aτ` (`A` a primitive representative of
determinant `q`) of the Hecke orbit of a Heegner point for `c` are Heegner points for the `q + 1`
classes of `Pic(O_{fq})` above `c`, each class occurring once (`hecke_orbit_heegner`). In terms of
values: `∑_A F(Aτ) = ∑_{c̃ ↦ c} F(τ_c̃)`, the trace from `K[fq]` to `K[f]`
(`sum_hecke_eq_sum_fibre`). No lattice enters: everything is read from the roots of modular
polynomials at singular moduli.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauCeti.Multiquadratic
open scoped MatrixGroups Manifold Classical

noncomputable section

namespace TauTrack.HeegnerBridge

/-! ## Points with prescribed `(j, j(N·))` -/

section Existence

variable {N : ℕ} [NeZero N]

theorem card_primitiveReps_le (hN : N.Prime) : (primitiveReps (N : ℤ)).card ≤ N + 1 := by
  have h1 := roots_cyclicIsogenyPolynomial (n := N) j UpperHalfPlane.I
  have h2 : Multiset.card (cyclicIsogenyPolynomial N j UpperHalfPlane.I).roots ≤ N + 1 := by
    rw [← modularPolyAt_j hN, ← natDegree_modularPolyAt hN (j UpperHalfPlane.I)]
    exact card_roots' _
  rw [h1, Multiset.card_map] at h2
  exact h2

theorem primitiveReps_eq_image_orbitMat (hN : N.Prime) :
    primitiveReps (N : ℤ) = Finset.univ.image (orbitMat N) := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro A hA
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA
    exact orbitMat_mem N i
  · rw [Finset.card_image_of_injective _ (orbitMat_injective N hN.one_lt), Finset.card_univ,
      Fintype.card_fin]
    exact card_primitiveReps_le hN

theorem card_primitiveReps (hN : N.Prime) : (primitiveReps (N : ℤ)).card = N + 1 := by
  rw [primitiveReps_eq_image_orbitMat hN,
    Finset.card_image_of_injective _ (orbitMat_injective N hN.one_lt), Finset.card_univ,
    Fintype.card_fin]

/-- A root `y` of `Φ_N(j(τ₀), Y)` is `j(Nτ)` for a point `τ` with `j(τ) = j(τ₀)`. -/
theorem exists_tau_of_evalModularPoly_eq_zero (hN : N.Prime) (τ₀ : ℍ) (y : ℂ)
    (h : evalModularPoly N (j τ₀) y = 0) : ∃ τ : ℍ, j τ = j τ₀ ∧ jN N τ = y := by
  rw [evalModularPoly_j hN, ← IsRoot.def, ← mem_roots (monic_cyclicIsogenyPolynomial j τ₀).ne_zero,
    roots_cyclicIsogenyPolynomial, Multiset.mem_map] at h
  obtain ⟨A, hA, rfl⟩ := h
  have hA' : A ∈ Finset.univ.image (orbitMat N) := by
    rw [← primitiveReps_eq_image_orbitMat hN]
    exact hA
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hA'
  have hval := orbitVal_jN_eq N τ₀ i
  refine Fin.cases ?_ (fun b ↦ ?_) i
  · refine ⟨τ₀, rfl, ?_⟩
    rw [← orbitVal_jN_eq N τ₀ 0]
    rfl
  · refine ⟨repMat (b : ℤ) • τ₀, j_smul_SL2Z _ _, ?_⟩
    rw [← orbitVal_jN_eq N τ₀ b.succ, orbitVal_succ, fricke_shift]

end Existence

/-! ## Heegner points -/

section Heegner

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ)

/-- Every singular modulus is a value of `j`. -/
theorem exists_j_eq_jPic (f : ℕ) [NeZero f] (c : Pic (intAddMulOrder K f)) :
    ∃ τ : ℍ, j τ = jPic K hK ψ f c := by
  have h := isRoot_hilbertClassPolynomial_jPic hK ψ f c
  obtain ⟨q, hq⟩ := (TauCeti.BinaryQuadraticForm.isRoot_hilbertClassPolynomial_iff _).mp h
  induction q using Quotient.inductionOn with
  | h g => exact ⟨_, hq⟩

variable (N : ℕ) [Fact N.Prime]

include hK in
omit [IsTotallyComplex K] in
/-- An ideal of norm `N` is prime to the conductor of `O_f` when `N ∤ f`. -/
theorem mem_integralIdealsPrimeTo_of_absNorm {𝔫 : Ideal (𝓞 K)} (h𝔫 : Ideal.absNorm 𝔫 = N)
    (f : ℕ) [NeZero f] (hNf : ¬ N ∣ f) :
    𝔫 ∈ integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus := by
  have hN : N.Prime := Fact.out
  rw [(intAddMulOrder K f).mem_integralIdealsPrimeTo_conductorModulus_iff,
    conductor_intAddMulOrder hK f]
  refine ⟨fun hbot ↦ ?_, (Ideal.eq_top_iff_one _).mpr ?_⟩
  · rw [hbot, Ideal.absNorm_bot] at h𝔫
    exact hN.ne_zero h𝔫.symm
  have hcop : IsCoprime (N : ℤ) (f : ℤ) :=
    (Nat.prime_iff_prime_int.mp hN).coprime_iff_not_dvd.mpr (by exact_mod_cast hNf)
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : (1 : 𝓞 K) = (u : 𝓞 K) * (N : 𝓞 K) + (v : 𝓞 K) * (f : 𝓞 K) := by
    exact_mod_cast huv.symm
  have hN_mem : (N : 𝓞 K) ∈ 𝔫 := by
    have := Ideal.absNorm_mem 𝔫
    rwa [h𝔫] at this
  rw [h1]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ hN_mem)
    (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- **The Heegner hypothesis with a choice of prime above `N`**: two ideals `𝔫`, `𝔫'` of norm
`N` in `𝓞 K`. -/
structure HeegnerPrime (K : Type) [Field K] [NumberField K] (N : ℕ) where
  /-- The chosen prime above `N`. -/
  𝔫 : Ideal (𝓞 K)
  /-- The other prime above `N`. -/
  𝔫' : Ideal (𝓞 K)
  absNorm_𝔫 : Ideal.absNorm 𝔫 = N
  absNorm_𝔫' : Ideal.absNorm 𝔫' = N

variable {N}
variable (H : HeegnerPrime K N) (f : ℕ) [NeZero f]

/-- The prime `𝔫` as an ideal prime to the conductor of `O_f`. -/
def HeegnerPrime.primeTo (hNf : ¬ N ∣ f) :
    integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
  ⟨H.𝔫, mem_integralIdealsPrimeTo_of_absNorm hK N H.absNorm_𝔫 f hNf⟩

/-- The prime `𝔫'` as an ideal prime to the conductor of `O_f`. -/
def HeegnerPrime.primeTo' (hNf : ¬ N ∣ f) :
    integralIdealsPrimeTo (intAddMulOrder K f).conductorModulus :=
  ⟨H.𝔫', mem_integralIdealsPrimeTo_of_absNorm hK N H.absNorm_𝔫' f hNf⟩

/-- The class of `𝔫 ∩ O_f` in `Pic(O_f)`. -/
def HeegnerPrime.cls (hNf : ¬ N ∣ f) : Pic (intAddMulOrder K f) :=
  (intAddMulOrder K f).picClass (H.primeTo hK f hNf)

/-- The class of `𝔫' ∩ O_f` in `Pic(O_f)`. -/
def HeegnerPrime.cls' (hNf : ¬ N ∣ f) : Pic (intAddMulOrder K f) :=
  (intAddMulOrder K f).picClass (H.primeTo' hK f hNf)

theorem evalModularPoly_jPic_cls (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) :
    evalModularPoly N (jPic K hK ψ f c) (jPic K hK ψ f (H.cls hK f hNf * c)) = 0 := by
  have hN : N.Prime := Fact.out
  have h := evalModularPoly_jPic_picClass hK ψ f (H.primeTo hK f hNf)
    (by change (Ideal.absNorm H.𝔫).Prime; rw [H.absNorm_𝔫]; exact hN) c
  have he : Ideal.absNorm ((H.primeTo hK f hNf : integralIdealsPrimeTo _) : Ideal (𝓞 K)) = N :=
    H.absNorm_𝔫
  rw [he] at h
  exact h

theorem evalModularPoly_jPic_cls' (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) :
    evalModularPoly N (jPic K hK ψ f c) (jPic K hK ψ f (H.cls' hK f hNf * c)) = 0 := by
  have hN : N.Prime := Fact.out
  have h := evalModularPoly_jPic_picClass hK ψ f (H.primeTo' hK f hNf)
    (by change (Ideal.absNorm H.𝔫').Prime; rw [H.absNorm_𝔫']; exact hN) c
  have he : Ideal.absNorm ((H.primeTo' hK f hNf : integralIdealsPrimeTo _) : Ideal (𝓞 K)) = N :=
    H.absNorm_𝔫'
  rw [he] at h
  exact h

/-- `τ` is a Heegner point for the class `c` of `O_f`: `j(τ) = j(c)` and `j(Nτ) = j([𝔫] c)`. -/
def IsHeegnerPoint [NeZero N] (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) (τ : ℍ) : Prop :=
  j τ = jPic K hK ψ f c ∧ jN N τ = jPic K hK ψ f (H.cls hK f hNf * c)

/-- **Heegner points exist for every class.** -/
theorem exists_heegnerTau [NeZero N] (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) :
    ∃ τ : ℍ, IsHeegnerPoint hK ψ H f hNf c τ := by
  have hN : N.Prime := Fact.out
  obtain ⟨τ₀, hτ₀⟩ := exists_j_eq_jPic hK ψ f c
  have h := evalModularPoly_jPic_cls hK ψ H f hNf c
  rw [← hτ₀] at h
  obtain ⟨τ, h1, h2⟩ := exists_tau_of_evalModularPoly_eq_zero hN τ₀ _ h
  exact ⟨τ, h1.trans hτ₀, h2⟩

/-- A Heegner point for the class `c`. -/
def heegnerTau [NeZero N] (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ℍ :=
  (exists_heegnerTau hK ψ H f hNf c).choose

theorem heegnerTau_spec [NeZero N] (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) :
    IsHeegnerPoint hK ψ H f hNf c (heegnerTau hK ψ H f hNf c) :=
  (exists_heegnerTau hK ψ H f hNf c).choose_spec

/-- **Separation at Heegner points**: if the classes of `𝔫` and `𝔫'` in `Pic(O_f)` differ and the
units of `O_f` are `±1`, then `j(N·)` separates the fibre of `X₀(N) → X(1)` above `j(c)`. -/
theorem injective_orbitVal_heegner [NeZero N] (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hj : j τ = jPic K hK ψ f c) : Function.Injective (orbitVal N (jN N) τ) := by
  classical
  refine injective_orbitVal_jN_of_jPic hK ψ f c {H.cls hK f hNf * c, H.cls' hK f hNf * c}
    (fun c' hc' ↦ ?_) ?_ hj
  · rcases Finset.mem_insert.mp hc' with rfl | h
    · exact evalModularPoly_jPic_cls hK ψ H f hNf c
    · rw [Finset.mem_singleton.mp h]
      exact evalModularPoly_jPic_cls' hK ψ H f hNf c
  · have hne : H.cls hK f hNf * c ≠ H.cls' hK f hNf * c := fun h ↦ hnd (mul_right_cancel h)
    rw [Finset.card_pair hne]
    have := sub_one_le_natCard_ker_mapPic hK f hNf hunit
    omega

/-! ## Values at Heegner points and the Artin action -/

section Values

variable [NeZero N] {F : ℍ → ℂ} (E : RatExpr N F)

/-- The element of the ring class field `K[f]` whose image under the complex embedding is the
value of `F` at a Heegner point for `c`. -/
def heegnerValue (hNf : ¬ N ∣ f) (c : Pic (intAddMulOrder K f)) : ringClassFieldOf K f :=
  E.cmValue hK ψ f c (H.cls hK f hNf * c)

/-- **Values at Heegner points lie in the ring class field.** -/
theorem psi_heegnerValue (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) :
    RatExpr.psiRCF ψ f (heegnerValue hK ψ H f E hNf c) = F τ := by
  refine E.psi_value hK ψ f hτ.1 hτ.2 ?_
  rw [← hτ.1]
  exact E.D_ne_zero_of_injective (injective_orbitVal_heegner hK ψ H f hNf hunit hnd c hτ.1)

omit [Fact N.Prime] in
theorem star_mul (g a c : Pic (intAddMulOrder K f)) :
    RatExpr.star hK ψ f g (a * c) = a * RatExpr.star hK ψ f g c := by
  unfold RatExpr.star
  split_ifs <;> exact mul_left_comm _ _ _

/-- **Shimura reciprocity at Heegner points**: `σ_g (heegnerValue c) = heegnerValue (g ⋆ c)`. -/
theorem artin_heegnerValue (hNf : ¬ N ∣ f) (g c : Pic (intAddMulOrder K f)) :
    ringClassArtinEquiv (intAddMulOrder K f) g (heegnerValue hK ψ H f E hNf c) =
      heegnerValue hK ψ H f E hNf (RatExpr.star hK ψ f g c) := by
  rw [heegnerValue, E.artin_value, star_mul]
  rfl

include E in
/-- The value of `F` at a Heegner point depends on the class only. -/
theorem eq_of_isHeegnerPoint (hNf : ¬ N ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ τ' : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) (hτ' : IsHeegnerPoint hK ψ H f hNf c τ') :
    F τ = F τ' := by
  rw [← psi_heegnerValue hK ψ H f E hNf hunit hnd c hτ,
    ← psi_heegnerValue hK ψ H f E hNf hunit hnd c hτ']

end Values

/-! ## The Hecke orbit of a Heegner point -/

section Hecke

variable [NeZero N]

omit [NeZero N] [IsTotallyComplex K] in
theorem mapPic_cls {q : ℕ} [NeZero q] (hNf : ¬ N ∣ f) (hNfq : ¬ N ∣ f * q) :
    (conductorOrderHom hK f q).mapPic (H.cls hK (f * q) hNfq) = H.cls hK f hNf := by
  unfold conductorOrderHom HeegnerPrime.cls
  rw [mapPic_ofLE_picClass]
  rfl

omit [NeZero N] [IsTotallyComplex K] in
theorem mapPic_cls' {q : ℕ} [NeZero q] (hNf : ¬ N ∣ f) (hNfq : ¬ N ∣ f * q) :
    (conductorOrderHom hK f q).mapPic (H.cls' hK (f * q) hNfq) = H.cls' hK f hNf := by
  unfold conductorOrderHom HeegnerPrime.cls'
  rw [mapPic_ofLE_picClass]
  rfl

omit [NeZero N] in
theorem cls_ne_cls'_mul {q : ℕ} [NeZero q] (hNf : ¬ N ∣ f) (hNfq : ¬ N ∣ f * q)
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) :
    H.cls hK (f * q) hNfq ≠ H.cls' hK (f * q) hNfq := fun h ↦
  hnd (by rw [← mapPic_cls hK H f hNf hNfq, ← mapPic_cls' hK H f hNf hNfq, h])

omit [Fact N.Prime] in
/-- For an upper triangular `A = (a b; 0 d)`, `N · (Aτ) = A' · (Nτ)` with `A' = (a Nb; 0 d)`. -/
theorem exists_scaleGL_smul_toGLReal_smul {q : ℕ} (hq : (q : ℤ) ≠ 0)
    (A : FixedDetMatrix (Fin 2) ℤ (q : ℤ)) (hA : A.val 1 0 = 0) (τ : ℍ) :
    ∃ A' : FixedDetMatrix (Fin 2) ℤ (q : ℤ),
      scaleGL N • (toGLReal hq A • τ) = toGLReal hq A' • (scaleGL N • τ) := by
  have hdet : A.val 0 0 * A.val 1 1 = q := by
    have h := A.property
    rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at h
    exact h
  have h11 : A.val 1 1 ≠ 0 := fun h ↦ hq (by rw [← hdet, h, mul_zero])
  obtain ⟨A', h00, h01, h10, h11'⟩ : ∃ A' : FixedDetMatrix (Fin 2) ℤ (q : ℤ),
      A'.val 0 0 = A.val 0 0 ∧ A'.val 0 1 = (N : ℤ) * A.val 0 1 ∧ A'.val 1 0 = 0 ∧
        A'.val 1 1 = A.val 1 1 :=
    ⟨⟨!![A.val 0 0, (N : ℤ) * A.val 0 1; 0, A.val 1 1], by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero]; exact hdet⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨A', ?_⟩
  apply UpperHalfPlane.ext
  have hqpos : (0 : ℝ) < ((q : ℤ) : ℝ) := by
    have : (0 : ℤ) < (q : ℤ) := by
      have := Int.natCast_nonneg q
      omega
    exact_mod_cast this
  have hd : ∀ B : FixedDetMatrix (Fin 2) ℤ (q : ℤ), 0 < ((toGLReal hq B).det : ℝ) := fun B ↦ by
    rw [det_toGLReal]
    exact hqpos
  rw [coe_scaleGL_smul, UpperHalfPlane.coe_smul_of_det_pos (hd A),
    UpperHalfPlane.coe_smul_of_det_pos (hd A'), coe_scaleGL_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal_apply, hA, h00, h01, h10, h11']
  have h11C : ((A.val 1 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h11
  push_cast
  simp only [zero_mul, zero_add]
  field_simp

variable {q : ℕ} [Fact q.Prime]

/-- **The Hecke orbit of a Heegner point consists of Heegner points of the larger conductor.**
For `q ∤ f` inert in `K`, `τ` a Heegner point for `c ∈ Pic(O_f)` and `A` an upper triangular
integral matrix of determinant `q`, the point `Aτ` is a Heegner point for a class of
`Pic(O_{fq})` above `c`. -/
theorem hecke_orbit_isHeegnerPoint (hqf : ¬ q ∣ f)
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNf : ¬ N ∣ f) (hNfq : ¬ N ∣ f * q)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) (A : FixedDetMatrix (Fin 2) ℤ (q : ℤ))
    (hA : A.val 1 0 = 0) :
    ∃ c' : Pic (intAddMulOrder K (f * q)), (conductorOrderHom hK f q).mapPic c' = c ∧
      IsHeegnerPoint hK ψ H (f * q) hNfq c'
        (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) := by
  have hq : q.Prime := Fact.out
  have hN : N.Prime := Fact.out
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hker := natCard_ker_mapPic_of_inert hK f hqf hinert hunit
  -- the `j`-invariant of `Aτ`
  have h1 := modularPoly_eval_j_toGLReal_smul hq A τ
  rw [hτ.1] at h1
  obtain ⟨hnodup, hroots⟩ := nodup_roots_modularPolyAt_jPic hK ψ f (p := q) c ∅ (by simp)
    (by rw [hker]; simp)
  rcases hroots _ h1 with ⟨c₀, hc₀, -⟩ | ⟨c', hc', hj'⟩
  · simp at hc₀
  -- the `j`-invariant of `N · Aτ`
  obtain ⟨A', hA'⟩ := exists_scaleGL_smul_toGLReal_smul (N := N) hq0 A hA τ
  have h2 := modularPoly_eval_j_toGLReal_smul hq A' (scaleGL N • τ)
  rw [← hA'] at h2
  change evalModularPoly q (jN N τ) (jN N (toGLReal hq0 A • τ)) = 0 at h2
  rw [hτ.2] at h2
  obtain ⟨-, hroots2⟩ := nodup_roots_modularPolyAt_jPic hK ψ f (p := q)
    (H.cls hK f hNf * c) ∅ (by simp) (by rw [hker]; simp)
  rcases hroots2 _ h2 with ⟨c₀, hc₀, -⟩ | ⟨c'', hc'', hjN'⟩
  · simp at hc₀
  refine ⟨c', hc', hj', ?_⟩
  -- the two are linked by `Φ_N`
  have h3 := modularPoly_eval_j_scaleGL hN (toGLReal hq0 A • τ)
  change evalModularPoly N (j (toGLReal hq0 A • τ)) (jN N (toGLReal hq0 A • τ)) = 0 at h3
  rw [hj', hjN'] at h3
  have hnd' := cls_ne_cls'_mul hK H f hNf hNfq hnd
  have hfq1 : f * q ≠ 1 := fun h ↦ hq.ne_one (Nat.eq_one_of_mul_eq_one_left h)
  have hne : H.cls hK (f * q) hNfq * c' ≠ H.cls' hK (f * q) hNfq * c' := fun h ↦
    hnd' (mul_right_cancel h)
  obtain ⟨-, hroots3⟩ := nodup_roots_modularPolyAt_jPic hK ψ (f * q) (p := N) c'
    {H.cls hK (f * q) hNfq * c', H.cls' hK (f * q) hNfq * c'}
    (fun d hd ↦ by
      rcases Finset.mem_insert.mp hd with rfl | h
      · exact evalModularPoly_jPic_cls hK ψ H (f * q) hNfq c'
      · rw [Finset.mem_singleton.mp h]
        exact evalModularPoly_jPic_cls' hK ψ H (f * q) hNfq c')
    (by
      rw [Finset.card_pair hne]
      have := sub_one_le_natCard_ker_mapPic hK (f * q) hNfq (Or.inl hfq1)
      omega)
  rcases hroots3 _ h3 with ⟨d, hd, hjd⟩ | ⟨d, -, hjd⟩
  · have hc''d : c'' = d := jPic_injective hK ψ (f * q) hjd
    rcases Finset.mem_insert.mp hd with rfl | h
    · rw [hjN', hc''d]
    · exfalso
      rw [Finset.mem_singleton.mp h] at hc''d
      have h4 : (conductorOrderHom hK f q).mapPic c'' =
          (conductorOrderHom hK f q).mapPic (H.cls' hK (f * q) hNfq * c') := by rw [hc''d]
      rw [hc'', map_mul, mapPic_cls' hK H f hNf hNfq, hc'] at h4
      exact hnd (mul_right_cancel h4)
  · exact absurd hjd (jPic_ne_jPic_mul hK ψ (f * q) hN.one_lt c'' d)

omit [Fact N.Prime] [NeZero N] [IsTotallyComplex K] in
/-- The fibre of `Pic(O_{fq}) → Pic(O_f)` above a class has as many elements as the kernel. -/
theorem card_fibre_mapPic [Fintype (Pic (intAddMulOrder K (f * q)))]
    (c : Pic (intAddMulOrder K f)) :
    (Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c).card =
      Nat.card (conductorOrderHom hK f q).mapPic.ker := by
  have hsurj := mapPic_conductorOrderHom_surjective hK f q
  have h1 : (Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c).card =
      (Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = 1).card :=
    MonoidHom.card_fiber_eq_of_mem_range (conductorOrderHom hK f q).mapPic (hsurj c) (hsurj 1)
  rw [h1, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ MonoidHom.mem_ker.symm)

/-- **The Hecke orbit is the Galois orbit.** For `q ∤ f` inert in `K`, a Heegner point `τ` for
`c ∈ Pic(O_f)` and a function `F` of the class over `ℚ`, the sum of `F` over the `q + 1` points
of the Hecke orbit of `τ` is the sum over the classes `c'` of `Pic(O_{fq})` above `c` of the
values at the Heegner points for `c'`: the trace from `K[fq]` to `K[f]`. -/
theorem sum_hecke_eq_sum_fibre [Fintype (Pic (intAddMulOrder K (f * q)))] (hqf : ¬ q ∣ f)
    (hinert : (Ideal.span {(q : 𝓞 K)}).IsPrime) (hNf : ¬ N ∣ f) (hNfq : ¬ N ∣ f * q)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3))
    (hnd : H.cls hK f hNf ≠ H.cls' hK f hNf) (c : Pic (intAddMulOrder K f)) {τ : ℍ}
    (hτ : IsHeegnerPoint hK ψ H f hNf c τ) {F : ℍ → ℂ} (E : RatExpr N F) :
    ∑ A ∈ primitiveReps (q : ℤ),
        F (toGLReal (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero) A • τ) =
      ∑ c' ∈ Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c,
        RatExpr.psiRCF ψ (f * q) (heegnerValue hK ψ H (f * q) E hNfq c') := by
  have hq : q.Prime := Fact.out
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hfq1 : f * q ≠ 1 := fun h ↦ hq.ne_one (Nat.eq_one_of_mul_eq_one_left h)
  have hnd' := cls_ne_cls'_mul hK H f hNf hNfq hnd
  have hker := natCard_ker_mapPic_of_inert hK f hqf hinert hunit
  have hex : ∀ A : FixedDetMatrix (Fin 2) ℤ (q : ℤ), A ∈ primitiveReps (q : ℤ) →
      ∃ c' : Pic (intAddMulOrder K (f * q)), (conductorOrderHom hK f q).mapPic c' = c ∧
        IsHeegnerPoint hK ψ H (f * q) hNfq c' (toGLReal hq0 A • τ) := fun A hA ↦
    hecke_orbit_isHeegnerPoint hK ψ H f hqf hinert hNf hNfq hunit hnd c hτ A
      (mem_primitiveReps.mp hA).1.1
  set g : FixedDetMatrix (Fin 2) ℤ (q : ℤ) → Pic (intAddMulOrder K (f * q)) := fun A ↦
    if hA : A ∈ primitiveReps (q : ℤ) then (hex A hA).choose else 1 with hg
  have hgspec : ∀ A (hA : A ∈ primitiveReps (q : ℤ)),
      (conductorOrderHom hK f q).mapPic (g A) = c ∧
        IsHeegnerPoint hK ψ H (f * q) hNfq (g A) (toGLReal hq0 A • τ) := fun A hA ↦ by
    simp only [hg, hA, ↓reduceDIte]
    exact (hex A hA).choose_spec
  -- the classes of distinct points of the orbit are distinct
  have hnodup : ((primitiveReps (q : ℤ)).val.map fun A ↦ j (toGLReal hq0 A • τ)).Nodup := by
    have h := (nodup_roots_modularPolyAt_jPic hK ψ f (p := q) c ∅ (by simp)
      (by rw [hker]; simp)).1
    rw [← hτ.1, modularPolyAt_j hq, roots_cyclicIsogenyPolynomial] at h
    exact h
  have hinj : Set.InjOn g (primitiveReps (q : ℤ)) := by
    intro A hA B hB hAB
    refine Multiset.inj_on_of_nodup_map hnodup A hA B hB ?_
    rw [(hgspec A hA).2.1, (hgspec B hB).2.1, hAB]
  have himg : (primitiveReps (q : ℤ)).image g =
      Finset.univ.filter fun c' ↦ (conductorOrderHom hK f q).mapPic c' = c := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c' hc'
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hc'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgspec A hA).1⟩
    · rw [card_fibre_mapPic, hker, Finset.card_image_of_injOn hinj, card_primitiveReps hq]
  rw [← himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  exact (psi_heegnerValue hK ψ H (f * q) E hNfq (Or.inl hfq1) hnd' (g A) (hgspec A hA).2).symm

end Hecke

end Heegner

end TauTrack.HeegnerBridge
