module

public import TauTrack.HeegnerBridge.CMValues
public import TauTrack.Kolyvagin.RingClassTower
import all TauCeti.Algebra.Module.Primitive.Basic
import all TauCeti.FieldTheory.FunctionField.Different.Divisor
import all TauCeti.Geometry.Hodge.Morphism
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
import all TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import all TauCeti.NumberTheory.ModularForms.LevelOne.CyclicIsogenyPolynomial
import all TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Functoriality
import all TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import all TauTrack.Heegner.MainTheoremCM
import all TauTrack.Heegner.ModularPolynomialKronecker
import all TauTrack.HeegnerBridge.Trace

/-!
# The roots of the modular polynomial at a CM point

Let `K` be imaginary quadratic, `O_f` its order of conductor `f`, `p ∤ f` a prime and
`c ∈ Pic(O_f)`. The polynomial `Φ_p(j(c), Y)` has degree `p + 1`, and its roots are known from the
main theorem of complex multiplication:

* `j(c̃)` for the classes `c̃ ∈ Pic(O_{fp})` above `c` (there are `p − χ_K(p)` of them when the
  units of `O_f` are `±1`), and
* `j([𝔭] c)` for the primes `𝔭` of norm `p` (two classes when `p` splits and `[𝔭] ≠ [𝔭̄]`).

When these are `p + 1` in number they are all the roots and each is simple. Consequently the
`p + 1` values of `j` on the Hecke orbit of a point `τ` with `j(τ) = j(c)` are pairwise distinct:
`j(N·)` separates the fibre of `X₀(N) → X(1)` above `j(c)`, and the denominator of the rational
expression of `Rationality.lean` does not vanish there. The argument counts roots of `Φ_p` and
uses no lattice computation.

## Main results

* `orbitMat`, `orbitVal_jN_eq`: the fibre values of `j(N·)` are the values of `j` at the
  primitive representatives of determinant `N`.
* `injective_orbitVal_jN_of_nodup`: simple roots give separation.
* `natCard_ker_mapPic`: `#ker(Pic O_{fp} → Pic O_f) = p − χ_K(p)` (unit condition).
* `nodup_roots_modularPoly_jPic`: the root count.
-/

@[expose] public section

open Matrix Polynomial UpperHalfPlane CongruenceSubgroup NumberField
open TauCeti TauCeti.ModularForm FixedDetMatrices
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.MainTheoremCM TauTrack.Heegner.ModularPolynomial TauTrack.Kolyvagin
open TauCeti.Multiquadratic
open scoped MatrixGroups Manifold

noncomputable section

namespace TauTrack.HeegnerBridge

/-! ## The fibre as the primitive representatives -/

section Fibre

variable (N : ℕ) [NeZero N]

/-- The matrix `(N 0; 0 1)`. -/
def infMat : FixedDetMatrix (Fin 2) ℤ (N : ℤ) := ⟨!![(N : ℤ), 0; 0, 1], by simp⟩

theorem infMat_mem_reps : infMat N ∈ reps (N : ℤ) := by
  refine ⟨rfl, ?_, le_rfl, ?_⟩
  · change (0 : ℤ) < N
    exact_mod_cast NeZero.pos N
  · change |(0 : ℤ)| < |(1 : ℤ)|
    norm_num

omit [NeZero N] in
theorem isPrimitive_infMat : TauCeti.IsPrimitive (infMat N).val :=
  ⟨(Matrix.entryAddMonoidHom ℤ 1 1).toIntLinearMap, rfl⟩

omit [NeZero N] in
theorem isPrimitive_shiftMat (b : Fin N) : TauCeti.IsPrimitive (shiftMat N b).val :=
  ⟨(Matrix.entryAddMonoidHom ℤ 0 0).toIntLinearMap, rfl⟩

/-- The primitive representative of determinant `N` attached to an index of the fibre. -/
def orbitMat : Fin (N + 1) → FixedDetMatrix (Fin 2) ℤ (N : ℤ) :=
  Fin.cons (infMat N) (shiftMat N)

theorem orbitMat_mem (i : Fin (N + 1)) : orbitMat N i ∈ primitiveReps (N : ℤ) := by
  refine Fin.cases ?_ (fun b ↦ ?_) i
  · exact mem_primitiveReps.mpr ⟨infMat_mem_reps N, isPrimitive_infMat N⟩
  · simp only [orbitMat, Fin.cons_succ]
    exact mem_primitiveReps.mpr ⟨shiftMat_mem_reps N b, isPrimitive_shiftMat N b⟩

omit [NeZero N] in
theorem orbitMat_injective (hN : 1 < N) : Function.Injective (orbitMat N) := by
  have h00 : ∀ b : Fin N, (shiftMat N b).val 0 0 = 1 := fun _ ↦ rfl
  have h00' : (infMat N).val 0 0 = N := rfl
  have h01 : ∀ b : Fin N, (shiftMat N b).val 0 1 = (b : ℤ) := fun _ ↦ rfl
  have hne : ∀ b : Fin N, infMat N ≠ shiftMat N b := fun b h ↦ by
    have := congrArg (fun A : FixedDetMatrix (Fin 2) ℤ (N : ℤ) ↦ A.val 0 0) h
    simp only [h00, h00'] at this
    omega
  intro i k hik
  induction i using Fin.cases with
  | zero =>
    induction k using Fin.cases with
    | zero => rfl
    | succ b => exact absurd hik (hne b)
  | succ a =>
    induction k using Fin.cases with
    | zero => exact absurd hik.symm (hne a)
    | succ b =>
      simp only [orbitMat, Fin.cons_succ] at hik
      have := congrArg (fun A : FixedDetMatrix (Fin 2) ℤ (N : ℤ) ↦ A.val 0 1) hik
      simp only [h01] at this
      exact congrArg Fin.succ (Fin.ext (by exact_mod_cast this))

theorem toGLReal_infMat_smul (τ : ℍ) :
    toGLReal (natCast_int_ne_zero N) (infMat N) • τ = scaleGL N • τ := by
  apply UpperHalfPlane.ext
  have hdet : 0 < ((toGLReal (natCast_int_ne_zero N) (infMat N)).det : ℝ) := by
    rw [det_toGLReal]
    exact_mod_cast NeZero.pos N
  rw [UpperHalfPlane.coe_smul_of_det_pos hdet, coe_scaleGL_smul]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal_apply]
  simp [infMat]

/-- The values of `j(N·)` on the fibre are the values of `j` at the primitive representatives. -/
theorem orbitVal_jN_eq (τ : ℍ) (i : Fin (N + 1)) :
    orbitVal N (jN N) τ i = j (toGLReal (natCast_int_ne_zero N) (orbitMat N i) • τ) := by
  refine Fin.cases ?_ (fun b ↦ ?_) i
  · rw [orbitVal_zero, jN]
    simp only [orbitMat, Fin.cons_zero, toGLReal_infMat_smul]
  · rw [orbitVal_succ]
    have h := congrFun (jN_comp_fricke N) (shift N b τ)
    simp only [Function.comp_apply] at h
    rw [h]
    rfl

/-- If the polynomial `∏ (Y − j(Aτ))` over the primitive representatives has simple roots, then
`j(N·)` separates the fibre above `j(τ)`. -/
theorem injective_orbitVal_jN_of_nodup (hN : 1 < N) (τ : ℍ)
    (h : (cyclicIsogenyPolynomial N j τ).roots.Nodup) :
    Function.Injective (orbitVal N (jN N) τ) := by
  rw [roots_cyclicIsogenyPolynomial] at h
  intro i k hik
  rw [orbitVal_jN_eq, orbitVal_jN_eq] at hik
  exact orbitMat_injective N hN
    (Multiset.inj_on_of_nodup_map h _ (orbitMat_mem N i) _ (orbitMat_mem N k) hik)

end Fibre

/-! ## Counting roots -/

/-- A monic polynomial of degree `n` with `n` known distinct roots has simple roots, and they are
the known ones. -/
theorem nodup_roots_of_card_le {P : ℂ[X]} (R : Finset ℂ)
    (hR : ∀ y ∈ R, P.IsRoot y) (hP : P ≠ 0) (hcard : P.natDegree ≤ R.card) :
    P.roots.Nodup ∧ P.roots.toFinset = R := by
  classical
  have hsub : R ⊆ P.roots.toFinset := fun y hy ↦ by
    rw [Multiset.mem_toFinset, mem_roots hP]
    exact hR y hy
  have h1 : R.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have h2 : P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
  have h3 : Multiset.card P.roots ≤ P.natDegree := card_roots' P
  have heq : P.roots.toFinset.card = Multiset.card P.roots := by omega
  refine ⟨Multiset.toFinset_card_eq_card_iff_nodup.mp heq, ?_⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-! ## The kernel of `Pic(O_{fp}) → Pic(O_f)` -/

section Kernel

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

/-- **The class number of `O_{fp}`**: `h(O_{fp}) = h(O_f) · (p − χ_K(p))` for a prime `p ∤ f`,
when the units of `O_f` are those of `O_{fp}`. -/
theorem natCard_pic_mul_prime (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] {p : ℕ}
    [Fact p.Prime] (hndvd : ¬ p ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)) :
    (Nat.card (Pic (intAddMulOrder K (f * p))) : ℤ) =
      Nat.card (Pic (intAddMulOrder K f)) *
        ((p : ℤ) - fundamentalDiscriminantChar (NumberField.discr K)
          (isFundamentalDiscr_discr hK) p) := by
  have hp : p.Prime := Fact.out
  have h1 := card_pic_intAddMulOrder_mul_index_eq hK f
  have h2 := card_pic_intAddMulOrder_mul_index_eq hK (f * p)
  have hpf : (f * p).primeFactors = insert p f.primeFactors := by
    rw [Nat.primeFactors_mul (NeZero.ne f) hp.ne_zero, hp.primeFactors, Finset.union_comm,
      Finset.singleton_union]
  have hnotmem : p ∉ f.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact fun h ↦ hndvd h.2.1
  have hfac_self : (f * p).factorization p = 1 := by
    rw [Nat.factorization_mul (NeZero.ne f) hp.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, hp.factorization_self, zero_add]
  have hfac_other : ∀ q ∈ f.primeFactors, (f * p).factorization q = f.factorization q := by
    intro q hq
    have hne : q ≠ p := fun h ↦ hnotmem (h ▸ hq)
    have hnd : ¬ q ∣ p := fun hdvd ↦
      hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp hdvd)
    rw [Nat.factorization_mul (NeZero.ne f) hp.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  rw [hpf, Finset.prod_insert hnotmem, hfac_self, Nat.sub_self, pow_zero, one_mul] at h2
  have hprod_eq :
      ∏ q ∈ f.primeFactors, (q : ℤ) ^ ((f * p).factorization q - 1) *
        ((q : ℤ) - fundamentalDiscriminantChar (NumberField.discr K)
          (isFundamentalDiscr_discr hK) q) =
      ∏ q ∈ f.primeFactors, (q : ℤ) ^ (f.factorization q - 1) *
        ((q : ℤ) - fundamentalDiscriminantChar (NumberField.discr K)
          (isFundamentalDiscr_discr hK) q) :=
    Finset.prod_congr rfl fun q hq ↦ by rw [hfac_other q hq]
  rw [hprod_eq] at h2
  have hfp1 : f * p ≠ 1 := fun heq ↦ hp.ne_one (Nat.eq_one_of_mul_eq_one_left heq)
  have hidx : (Units.map ((intAddMulOrder K (f * p)).toRingOfIntegers.val :
        (intAddMulOrder K (f * p)).toRingOfIntegers →* 𝓞 K)).range.index =
      (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index := by
    rw [index_range_unitsMap_intAddMulOrder hK, index_range_unitsMap_intAddMulOrder hK,
      ite_eq_right_iff.2 (fun hc ↦ absurd hc hfp1)]
    rcases hunit with hf1 | ⟨hd4, hd3⟩
    · rw [ite_eq_right_iff.2 (fun hc ↦ absurd hc hf1)]
    · rw [ite_eq_right_iff.2 (fun hc ↦ absurd hc hd4),
        ite_eq_right_iff.2 (fun hc ↦ absurd hc hd3)]
      split_ifs <;> rfl
  have hpos : (0 : ℤ) < ((Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index : ℤ) := by
    rw [index_range_unitsMap_intAddMulOrder hK]
    split_ifs <;> norm_num
  rw [hidx] at h2
  refine mul_right_cancel₀ hpos.ne' ?_
  rw [h2, mul_right_comm, h1]
  ring

/-- **The kernel of `Pic(O_{fp}) → Pic(O_f)` has `p − χ_K(p)` elements.** -/
theorem natCard_ker_mapPic (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] {p : ℕ}
    [Fact p.Prime] (hndvd : ¬ p ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)) :
    (Nat.card (conductorOrderHom hK f p).mapPic.ker : ℤ) =
      (p : ℤ) - fundamentalDiscriminantChar (NumberField.discr K)
          (isFundamentalDiscr_discr hK) p := by
  have hsurj := mapPic_conductorOrderHom_surjective hK f p
  have hlag : Nat.card ((conductorOrderHom hK f p).mapPic.ker) *
      Nat.card (Pic (intAddMulOrder K f)) = Nat.card (Pic (intAddMulOrder K (f * p))) := by
    have heq := QuotientGroup.quotientKerEquivOfSurjective (conductorOrderHom hK f p).mapPic hsurj
    rw [← Nat.card_congr heq.toEquiv]
    exact Subgroup.card_mul_index (conductorOrderHom hK f p).mapPic.ker
  have hmul := natCard_pic_mul_prime hK f hndvd hunit
  have hpos : (0 : ℤ) < (Nat.card (Pic (intAddMulOrder K f)) : ℤ) := by
    exact_mod_cast Nat.card_pos
  refine mul_right_cancel₀ hpos.ne' ?_
  rw [← Nat.cast_mul, hlag, hmul]
  ring

/-- The kernel has at least `p − 1` elements. -/
theorem sub_one_le_natCard_ker_mapPic (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] {p : ℕ}
    [Fact p.Prime] (hndvd : ¬ p ∣ f)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)) :
    p ≤ Nat.card (conductorOrderHom hK f p).mapPic.ker + 1 := by
  have h := natCard_ker_mapPic hK f hndvd hunit
  have hle := fundamentalDiscriminantChar_le_one (isFundamentalDiscr_discr hK) (p : ZMod _)
  omega

/-- For an inert prime the kernel has `p + 1` elements. -/
theorem natCard_ker_mapPic_of_inert (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] {p : ℕ}
    [Fact p.Prime] (hndvd : ¬ p ∣ f) (hinert : (Ideal.span {(p : 𝓞 K)}).IsPrime)
    (hunit : f ≠ 1 ∨ (NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)) :
    Nat.card (conductorOrderHom hK f p).mapPic.ker = p + 1 := by
  have h := natCard_ker_mapPic hK f hndvd hunit
  rw [(fundamentalDiscriminantChar_discr_eq_neg_one_iff_isPrime hK p).2 hinert] at h
  omega

end Kernel

/-! ## The roots of `Φ_p(j(c), Y)` -/

section CMRoots

/-- The polynomial `Φ_p(x, Y) ∈ ℂ[Y]`. -/
def modularPolyAt (p : ℕ) (x : ℂ) : ℂ[X] :=
  (modularPoly p).map (Polynomial.eval₂RingHom (Int.castRingHom ℂ) x)

theorem eval_modularPolyAt (p : ℕ) (x y : ℂ) :
    (modularPolyAt p x).eval y = evalModularPoly p x y := by
  rw [modularPolyAt, eval_map]
  rfl

theorem monic_modularPolyAt {p : ℕ} (hp : p.Prime) (x : ℂ) : (modularPolyAt p x).Monic :=
  (monic_modularPoly hp).map _

theorem natDegree_modularPolyAt {p : ℕ} (hp : p.Prime) (x : ℂ) :
    (modularPolyAt p x).natDegree = p + 1 := by
  rw [modularPolyAt, (monic_modularPoly hp).natDegree_map, natDegree_modularPoly hp]

theorem modularPolyAt_j {p : ℕ} [NeZero p] (hp : p.Prime) (τ : ℍ) :
    modularPolyAt p (j τ) = cyclicIsogenyPolynomial p j τ :=
  modularPoly_map_eval_j hp τ

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  (hK : Module.finrank ℚ K = 2) (ψ : SeparableClosure K →+* ℂ) (f : ℕ) [NeZero f]

/-- Singular moduli of orders of different conductors are different. -/
theorem jPic_ne_jPic_mul {p : ℕ} [NeZero p] (hp : 1 < p) (c : Pic (intAddMulOrder K f))
    (c' : Pic (intAddMulOrder K (f * p))) :
    jPic K hK ψ f c ≠ jPic K hK ψ (f * p) c' := by
  intro h
  have h1 := isRoot_hilbertClassPolynomial_jPic hK ψ f c
  have h2 := isRoot_hilbertClassPolynomial_jPic hK ψ (f * p) c'
  rw [← h] at h2
  have heq := TauCeti.BinaryQuadraticForm.eq_of_isRoot_hilbertClassPolynomial h1 h2
  have e1 := neg_orderDiscrNat_eq hK f
  have e2 := neg_orderDiscrNat_eq hK (f * p)
  rw [heq] at e1
  have hd : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have hf : (f : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have h3 : ((f : ℤ) ^ 2) * NumberField.discr K = ((f * p : ℕ) : ℤ) ^ 2 * NumberField.discr K :=
    e1.symm.trans e2
  have h4 : ((f : ℤ) ^ 2) = ((f * p : ℕ) : ℤ) ^ 2 := mul_right_cancel₀ hd h3
  push_cast at h4
  have h5 : (f : ℤ) ^ 2 * 1 = (f : ℤ) ^ 2 * (p : ℤ) ^ 2 := by linear_combination h4
  have h6 : (1 : ℤ) = (p : ℤ) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hf) h5
  have h7 : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  nlinarith

/-- **The roots of `Φ_p(j(c), Y)`.** If `S` is a set of classes of `O_f` whose singular moduli
are roots, and `S` together with the fibre of `Pic(O_{fp}) → Pic(O_f)` above `c` has at least
`p + 1` elements, then all roots are simple and each is the singular modulus of a class of `S` or
of a class of the fibre. -/
theorem nodup_roots_modularPolyAt_jPic {p : ℕ} [Fact p.Prime] (c : Pic (intAddMulOrder K f))
    (S : Finset (Pic (intAddMulOrder K f)))
    (hS : ∀ c' ∈ S, evalModularPoly p (jPic K hK ψ f c) (jPic K hK ψ f c') = 0)
    (hcard : p + 1 ≤ S.card + Nat.card (conductorOrderHom hK f p).mapPic.ker) :
    (modularPolyAt p (jPic K hK ψ f c)).roots.Nodup ∧
      ∀ y : ℂ, evalModularPoly p (jPic K hK ψ f c) y = 0 →
        (∃ c' ∈ S, y = jPic K hK ψ f c') ∨
          ∃ c' : Pic (intAddMulOrder K (f * p)),
            (conductorOrderHom hK f p).mapPic c' = c ∧ y = jPic K hK ψ (f * p) c' := by
  classical
  have hp : p.Prime := Fact.out
  have : Fintype (Pic (intAddMulOrder K (f * p))) := Fintype.ofFinite _
  set φ := (conductorOrderHom hK f p).mapPic with hφ
  set T : Finset (Pic (intAddMulOrder K (f * p))) := Finset.univ.filter fun c' ↦ φ c' = c with hT
  have hTcard : T.card = Nat.card φ.ker := by
    have hsurj := mapPic_conductorOrderHom_surjective hK f p
    have h1 : T.card = (Finset.univ.filter fun c' ↦ φ c' = 1).card :=
      MonoidHom.card_fiber_eq_of_mem_range φ (hsurj c) (hsurj 1)
    rw [h1, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ MonoidHom.mem_ker.symm)
  set R : Finset ℂ := S.image (jPic K hK ψ f) ∪ T.image (jPic K hK ψ (f * p)) with hR
  have hdisj : Disjoint (S.image (jPic K hK ψ f)) (T.image (jPic K hK ψ (f * p))) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hy2
    exact jPic_ne_jPic_mul hK ψ f hp.one_lt a b hb.symm
  have hRcard : R.card = S.card + T.card := by
    rw [hR, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (jPic_injective hK ψ f),
      Finset.card_image_of_injective _ (jPic_injective hK ψ (f * p))]
  have hroot : ∀ y ∈ R, (modularPolyAt p (jPic K hK ψ f c)).IsRoot y := by
    intro y hy
    rw [IsRoot, eval_modularPolyAt]
    rcases Finset.mem_union.mp hy with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact hS a ha
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      have hb' : φ b = c := (Finset.mem_filter.mp hb).2
      rw [evalModularPoly_symm hp, ← hb']
      exact evalModularPoly_jPic_conductor_lower hK ψ f b
  obtain ⟨hnodup, hroots⟩ := nodup_roots_of_card_le R hroot
    (monic_modularPolyAt hp _).ne_zero (by rw [natDegree_modularPolyAt hp, hRcard, hTcard]; exact hcard)
  refine ⟨hnodup, fun y hy ↦ ?_⟩
  have hyR : y ∈ R := by
    rw [← hroots, Multiset.mem_toFinset, mem_roots (monic_modularPolyAt hp _).ne_zero, IsRoot,
      eval_modularPolyAt]
    exact hy
  rcases Finset.mem_union.mp hyR with h | h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact Or.inl ⟨a, ha, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨b, (Finset.mem_filter.mp hb).2, rfl⟩

/-- **Separation of the fibre at a CM point**: under the root count, `j(N·)` separates the fibre
of `X₀(N) → X(1)` above `j(c)`. -/
theorem injective_orbitVal_jN_of_jPic {N : ℕ} [Fact N.Prime] [NeZero N]
    (c : Pic (intAddMulOrder K f)) (S : Finset (Pic (intAddMulOrder K f)))
    (hS : ∀ c' ∈ S, evalModularPoly N (jPic K hK ψ f c) (jPic K hK ψ f c') = 0)
    (hcard : N + 1 ≤ S.card + Nat.card (conductorOrderHom hK f N).mapPic.ker)
    {τ : ℍ} (hj : j τ = jPic K hK ψ f c) :
    Function.Injective (orbitVal N (jN N) τ) := by
  have hN : N.Prime := Fact.out
  refine injective_orbitVal_jN_of_nodup N hN.one_lt τ ?_
  rw [← modularPolyAt_j hN, hj]
  exact (nodup_roots_modularPolyAt_jPic hK ψ f c S hS hcard).1

end CMRoots

end TauTrack.HeegnerBridge
