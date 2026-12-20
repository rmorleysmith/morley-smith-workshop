module

public import TauTrack.Unramified.FormalFiltration
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel.ValuativeExtension
public import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.Henselian

/-!
# The kernel of reduction under the Galois group of an unramified extension

Let `L / K` be a finite extension of nonarchimedean local fields and `E` an elliptic curve over `L` with an
integral Weierstrass equation `C` fixed by an automorphism `σ` of `L / K` of finite order `n`. The points of `E(L)`
with a pole in the `x`-coordinate are the points of the formal group of `C` over `𝓂[L]`.

* `exists_aux_formalGroupPoint`: such a point is the image of a point of the formal group.
* `formalWEval_smul`: the parametrisation commutes with `σ`.
* `exists_eq_sub_of_pole`: if on every graded piece `𝓂^k / 𝓂^(k+1)` an element of trace zero is `σy − y` (the
  additive Hilbert 90 of `GradedHilbert90.lean`), then a point `P` with a pole and `∑ i < n, σ^i P = 0` is
  `σQ − Q` (successive approximation, `Approximation.lean`, along the filtration of `FormalFiltration.lean`).

Good reduction is not used here: the statement concerns the kernel of reduction of any integral model, which is why
it serves both `GoodReduction.lean` and `SplitNode.lean`.
-/

@[expose] public section

namespace TauTrack.Unramified

open WeierstrassCurve ValuativeRel TauCeti IsLocalRing

section Parametrisation

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- The uniform structure of the topological additive group of a local field. -/
noncomputable local instance uniformSpaceLocal : UniformSpace L :=
  IsTopologicalAddGroup.rightUniformSpace L

local instance isUniformAddGroupLocal : IsUniformAddGroup L := isUniformAddGroup_of_addCommGroup

local instance factIsAdicLocal : Fact (IsAdic 𝓂[L]) := ⟨isAdic_maximalIdeal L⟩

local instance isLinearTopologyLocal : IsLinearTopology 𝒪[L] 𝒪[L] :=
  (isAdic_maximalIdeal L).isLinearTopology

variable (C : WeierstrassCurve 𝒪[L])

/-- **Auxiliary points of the formal group.** Over the integers of a local field in which
`2 ≠ 0`, every point `P` of `Ê(𝓂)` with `P ≠ -P` admits a point `U` different from `P` and `-P`
with `U ≠ -U`: the point with parameter `2 t ^ 2`, where `t` is the parameter of `P`. -/
theorem exists_aux_formalGroupPoint (h2 : (2 : L) ≠ 0) (P : FormalGroupPoint C 𝓂[L])
    (hP : P ≠ -P) : ∃ U : FormalGroupPoint C 𝓂[L], U ≠ P ∧ U ≠ -P ∧ U ≠ -U := by
  have h2' : (2 : 𝒪[L]) ≠ 0 := fun h => h2 (by
    have h' := congrArg (algebraMap 𝒪[L] L) h
    rwa [map_ofNat, map_zero] at h')
  set t : 𝒪[L] := (P : 𝒪[L]) with ht
  have htm : t ∈ 𝓂[L] := P.property
  have htu : ¬ IsUnit t := (IsLocalRing.mem_maximalIdeal t).1 htm
  have ht0 : t ≠ 0 := by
    intro h
    apply hP
    have hP0 : P = 0 := FormalGroupPoint.ext h
    rw [hP0, neg_zero]
  have hE : PowerSeries.HasEval t := P.hasEval
  have hsm : 2 * t ^ 2 ∈ 𝓂[L] := Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ htm 2 two_pos)
  have hs0 : 2 * t ^ 2 ≠ 0 := mul_ne_zero h2' (pow_ne_zero 2 ht0)
  refine ⟨⟨2 * t ^ 2, hsm⟩, ?_, ?_, ?_⟩
  · intro h
    have h1 : 2 * t ^ 2 = t := congrArg FormalGroupPoint.val h
    have h3 : t * (2 * t - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact ht0 h4
    · exact htu (IsUnit.of_mul_eq_one 2 (by linear_combination h4))
  · intro h
    have h1 : 2 * t ^ 2 = C.formalInverseEval t := congrArg FormalGroupPoint.val h
    rw [C.formalInverseEval_eq hE] at h1
    have h3 : t * (2 * t + C.formalInverseDenomInvEval t) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact ht0 h4
    · have hu := C.isUnit_formalInverseDenomInvEval hE
      have hmem : C.formalInverseDenomInvEval t ∈ 𝓂[L] := by
        have : C.formalInverseDenomInvEval t = -(2 * t) := by linear_combination h4
        rw [this]
        exact neg_mem (Ideal.mul_mem_left _ _ htm)
      exact (IsLocalRing.mem_maximalIdeal _).1 hmem hu
  · intro h
    have h1 : C.formalInverseEval (2 * t ^ 2) = 2 * t ^ 2 :=
      (congrArg FormalGroupPoint.val h).symm
    have hEs : PowerSeries.HasEval (2 * t ^ 2) :=
      (isAdic_maximalIdeal L).isTopologicallyNilpotent_of_mem hsm
    have h3 := C.a₁_mul_add_a₃_mul_formalWEval_eq_two_of_formalInverseEval_eq hEs hs0 h1
    rw [C.formalWEval_eq_pow_mul_formalUEval hEs] at h3
    have h4 : 2 * (t ^ 2 * (C.a₁ + C.a₃ * (2 * t ^ 2) ^ 2 * C.formalUEval (2 * t ^ 2)) - 1) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact h2' h5
    · exact htu (IsUnit.of_mul_eq_one (t * (C.a₁ + C.a₃ * (2 * t ^ 2) ^ 2 * C.formalUEval (2 * t ^ 2)))
        (by linear_combination h5))

end Parametrisation

section Cyclic

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- The uniform structure of the topological additive group of a local field. -/
noncomputable local instance uniformSpaceLocal' : UniformSpace L :=
  IsTopologicalAddGroup.rightUniformSpace L

local instance isUniformAddGroupLocal' : IsUniformAddGroup L := isUniformAddGroup_of_addCommGroup

local instance factIsAdicLocal' : Fact (IsAdic 𝓂[L]) := ⟨isAdic_maximalIdeal L⟩

local instance isLinearTopologyLocal' : IsLinearTopology 𝒪[L] 𝒪[L] :=
  (isAdic_maximalIdeal L).isLinearTopology

variable (C : WeierstrassCurve 𝒪[L])

/-- An automorphism of `L / K` maps the maximal ideal of `𝒪[L]` to itself. -/
theorem smul_mem_maximalIdeal (σ : L ≃ₐ[K] L) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) : σ • x ∈ 𝓂[L] := by
  have hx' := (Valuation.mem_maximalIdeal_iff (v := valuation L)).1 hx
  refine (Valuation.mem_maximalIdeal_iff (v := valuation L)).2 ?_
  change valuation L ((σ • x : 𝒪[L]) : L) < 1
  rwa [AlgEquiv.coe_smul_integerRing, σ.valuation_eq]

/-- **The series `w` commutes with automorphisms fixing the curve.** -/
theorem formalWEval_smul (σ : L ≃ₐ[K] L)
    (hσC : C.map (MulSemiringAction.toRingHom (L ≃ₐ[K] L) 𝒪[L] σ) = C) {t : 𝒪[L]}
    (ht : t ∈ 𝓂[L]) : C.formalWEval (σ • t) = σ • C.formalWEval t := by
  have hI : IsAdic 𝓂[L] := isAdic_maximalIdeal L
  have hE := hI.isTopologicallyNilpotent_of_mem ht
  have hw : C.formalWEval t ∈ 𝓂[L] := by
    simpa using C.formalWEval_mem (I := 𝓂[L]) (k := 1) hE (by simpa using ht)
  refine (C.eq_formalWEval_of_wEquation hI (smul_mem_maximalIdeal σ ht)
    (smul_mem_maximalIdeal σ hw) ?_).symm
  have h := congrArg (fun x => σ • x) (C.formalWEval_wEquation hE)
  have ha₁ : σ • C.a₁ = C.a₁ := by simpa using congrArg WeierstrassCurve.a₁ hσC
  have ha₂ : σ • C.a₂ = C.a₂ := by simpa using congrArg WeierstrassCurve.a₂ hσC
  have ha₃ : σ • C.a₃ = C.a₃ := by simpa using congrArg WeierstrassCurve.a₃ hσC
  have ha₄ : σ • C.a₄ = C.a₄ := by simpa using congrArg WeierstrassCurve.a₄ hσC
  have ha₆ : σ • C.a₆ = C.a₆ := by simpa using congrArg WeierstrassCurve.a₆ hσC
  simp only [wEquationRHS_def, smul_add, smul_mul', smul_pow', Algebra.algebraMap_self,
    RingHom.id_apply, ha₁, ha₂, ha₃, ha₄, ha₆] at h ⊢
  exact h

open scoped Classical in
/-- **Points with a pole of norm zero under a cyclic group of automorphisms.** Let `L / K` be a
finite extension of nonarchimedean local fields with `2 ≠ 0`, `C` a Weierstrass equation over
`𝒪[L]` with elliptic generic fibre `E`, and `σ` an automorphism of `L / K` with `σ^n = 1` fixing
the coefficients of `C`, acting on `E(L)` through the coordinates (`act`). Suppose that for every
`k ≥ 1` an element `x` of `𝓂[L] ^ k` whose trace `∑ i < n, σ^i x` lies in `𝓂[L] ^ (k + 1)` is
congruent to `σ y - y` modulo `𝓂[L] ^ (k + 1)` for some `y ∈ 𝓂[L] ^ k`. Then every point `P`
of `E(L)` which is zero or has a pole in its `x`-coordinate, and satisfies
`∑ i < n, σ^i P = 0`, is `σ Q - Q` for some `Q ∈ E(L)`. -/
theorem exists_eq_sub_of_pole_classical (h2 : (2 : L) ≠ 0) {E : WeierstrassCurve L}
    [E.IsElliptic]
    (hC : C.baseChange L = E) (σ : L ≃ₐ[K] L)
    (hσC : C.map (MulSemiringAction.toRingHom (L ≃ₐ[K] L) 𝒪[L] σ) = C)
    (n : ℕ) (hn : σ ^ n = 1)
    (H90 : ∀ k, k ≠ 0 → ∀ x ∈ 𝓂[L] ^ k,
      ∑ i ∈ Finset.range n, (σ ^ i) • x ∈ 𝓂[L] ^ (k + 1) →
        ∃ y ∈ 𝓂[L] ^ k, x - (σ • y - y) ∈ 𝓂[L] ^ (k + 1))
    (act : E.toAffine.Point →+ E.toAffine.Point)
    (hactx : ∀ P, (act P).xCoord = σ P.xCoord) (hacty : ∀ P, (act P).yCoord = σ P.yCoord)
    {P : E.toAffine.Point} (hP : P = 0 ∨ 1 < valuation L P.xCoord)
    (hN : cyclicNorm act n P = 0) : ∃ Q : E.toAffine.Point, P = act Q - Q := by
  subst hC
  have hI : IsAdic 𝓂[L] := isAdic_maximalIdeal L
  set fp := C.formalPointHom (S := L) 𝓂[L] (exists_aux_formalGroupPoint C h2) with hfp
  have hfpinj : Function.Injective fp := C.formalPointHom_injective 𝓂[L] _
  -- the parametrisation commutes with `σ`
  have hequiv : ∀ (t : 𝒪[L]) (ht : t ∈ 𝓂[L]),
      fp ⟨σ • t, smul_mem_maximalIdeal σ ht⟩ = act (fp ⟨t, ht⟩) := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · have h0 : (⟨σ • (0 : 𝒪[L]), smul_mem_maximalIdeal σ ht⟩ : FormalGroupPoint C 𝓂[L]) = 0 :=
        FormalGroupPoint.ext (smul_zero σ)
      rw [h0, show (⟨0, ht⟩ : FormalGroupPoint C 𝓂[L]) = 0 from rfl, map_zero, map_zero]
    · have hσt0 : σ • t ≠ 0 := by
        intro h
        apply ht0
        have := congrArg (fun x => σ⁻¹ • x) h
        simpa using this
      have hE := hI.isTopologicallyNilpotent_of_mem ht
      have hw0 : algebraMap 𝒪[L] L (C.formalWEval t) ≠ 0 :=
        C.algebraMap_formalWEval_ne_zero hE
          ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝒪[L] L)).mpr ht0)
      have hcoe : ∀ x : 𝒪[L], algebraMap 𝒪[L] L (σ • x) = σ (algebraMap 𝒪[L] L x) := fun x => rfl
      have hne : fp ⟨t, ht⟩ ≠ 0 := by
        rw [hfp, C.formalPointHom_apply 𝓂[L]]
        exact fun h => ht0 ((C.formalPoint_eq_zero_iff hI ht).1 h)
      have hx : (fp ⟨t, ht⟩).xCoord =
          algebraMap 𝒪[L] L t / algebraMap 𝒪[L] L (C.formalWEval t) := by
        rw [hfp, C.formalPointHom_apply 𝓂[L]]
        exact C.xCoord_formalPoint hI ht ht0
      have hy : (fp ⟨t, ht⟩).yCoord = -(algebraMap 𝒪[L] L (C.formalWEval t))⁻¹ := by
        rw [hfp, C.formalPointHom_apply 𝓂[L]]
        exact C.yCoord_formalPoint hI ht ht0
      have hx' : (fp ⟨σ • t, smul_mem_maximalIdeal σ ht⟩).xCoord =
          algebraMap 𝒪[L] L (σ • t) / algebraMap 𝒪[L] L (C.formalWEval (σ • t)) := by
        rw [hfp, C.formalPointHom_apply 𝓂[L]]
        exact C.xCoord_formalPoint hI (smul_mem_maximalIdeal σ ht) hσt0
      have hy' : (fp ⟨σ • t, smul_mem_maximalIdeal σ ht⟩).yCoord =
          -(algebraMap 𝒪[L] L (C.formalWEval (σ • t)))⁻¹ := by
        rw [hfp, C.formalPointHom_apply 𝓂[L]]
        exact C.yCoord_formalPoint hI (smul_mem_maximalIdeal σ ht) hσt0
      refine Affine.Point.eq_of_coords ?_ ?_ ?_ ?_
      · rw [hfp, C.formalPointHom_apply 𝓂[L]]
        exact fun h => hσt0 ((C.formalPoint_eq_zero_iff hI _).1 h)
      · intro h
        have h1 := hacty (fp ⟨t, ht⟩)
        rw [h, Affine.Point.yCoord_zero, hy, map_neg, map_inv₀] at h1
        exact hw0 (by simpa using h1.symm)
      · rw [hactx, hx, hx', formalWEval_smul C σ hσC ht, hcoe, hcoe, map_div₀]
      · rw [hacty, hy, hy', formalWEval_smul C σ hσC ht, hcoe, map_neg, map_inv₀]
  -- the action of `σ` on the formal group
  let φ : FormalGroupPoint C 𝓂[L] →+ FormalGroupPoint C 𝓂[L] :=
    { toFun := fun p => ⟨σ • (p : 𝒪[L]), smul_mem_maximalIdeal σ p.property⟩
      map_zero' := FormalGroupPoint.ext (smul_zero σ)
      map_add' := fun p q => hfpinj (by
        rw [map_add, hequiv _ (p + q).property, hequiv _ p.property, hequiv _ q.property,
          ← map_add, ← map_add]) }
  have hφ : ∀ p, fp (φ p) = act (fp p) := fun p => hequiv _ p.property
  have hφi : ∀ (i : ℕ) (p : FormalGroupPoint C 𝓂[L]), fp ((φ^[i]) p) = (act^[i]) (fp p) := by
    intro i
    induction i with
    | zero => intro p; rfl
    | succ i ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hφ, ih]
  -- `P` is parametrised
  obtain ⟨p, rfl⟩ : ∃ p, fp p = P := by
    rcases hP with rfl | hP
    · exact ⟨0, map_zero _⟩
    · have hP0 : P ≠ 0 := by
        rintro rfl
        simp at hP
      obtain ⟨x, y, hns, rfl⟩ := Affine.Point.exists_eq_some_of_ne_zero hP0
      rw [Affine.Point.xCoord_some] at hP
      have : WeierstrassCurve.IsIntegral 𝒪[L] (C.baseChange L) := ⟨C, rfl⟩
      have hlt : valuation L x < valuation L y :=
        Affine.valuation_x_lt_valuation_y (valuation L) hns.left hP
      have hy1 : 1 < valuation L y := hP.trans hlt
      have hyv0 : 0 < valuation L y := zero_lt_one.trans hy1
      have htv : valuation L (-(x / y)) < 1 := by
        rw [Valuation.map_neg, map_div₀]
        exact (div_lt_one₀ hyv0).mpr hlt
      have hsv : valuation L (-y⁻¹) < 1 := by
        rw [Valuation.map_neg, map_inv₀]
        exact (inv_lt_one₀ hyv0).mpr hy1
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp at hy1
      have htm : (⟨-(x / y), htv.le⟩ : 𝒪[L]) ∈ 𝓂[L] :=
        (Valuation.mem_maximalIdeal_iff (v := valuation L)).2 htv
      have hsm : (⟨-y⁻¹, hsv.le⟩ : 𝒪[L]) ∈ 𝓂[L] :=
        (Valuation.mem_maximalIdeal_iff (v := valuation L)).2 hsv
      refine ⟨⟨_, htm⟩, ?_⟩
      rw [hfp, C.formalPointHom_apply 𝓂[L]]
      refine C.formalPoint_eq_some (K := L) hI htm hsm hns ?_ ?_
      · change -(x / y) * y = -x
        field_simp
      · change -y⁻¹ * y = -1
        field_simp
  -- the norm of the parameter vanishes
  have hNp : cyclicNorm φ n p = 0 := by
    apply hfpinj
    rw [map_zero, cyclicNorm, map_sum]
    simp only [hφi]
    exact hN
  -- the action of `σ` on `𝒪[L]`
  set Φ : 𝒪[L] →+* 𝒪[L] := MulSemiringAction.toRingHom (L ≃ₐ[K] L) 𝒪[L] σ with hΦ
  have hΦi : ∀ (i : ℕ) (x : 𝒪[L]), (Φ^[i]) x = (σ ^ i) • x := by
    intro i
    induction i with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
      rfl
  have hsep : ∀ x : 𝒪[L], (∀ k, x ∈ 𝓂[L] ^ k) → x = 0 := fun x hx =>
    IsHausdorff.haus' (I := 𝓂[L]) x fun k => SModEq.zero.2 (by simpa using hx k)
  obtain ⟨q, hq⟩ := exists_eq_sub_of_cyclicNorm_eq_zero (W := C) (I := 𝓂[L]) hsep Φ
    (fun x hx => smul_mem_maximalIdeal σ hx) φ (fun p => rfl) n
    (fun x => by rw [hΦi, hn, one_smul])
    (fun k hk x hx htr => by
      simp only [hΦi] at htr
      exact H90 k hk x hx htr) hNp
  exact ⟨fp q, by rw [hq, map_sub, hφ]⟩

/-- **Points with a pole of norm zero under a cyclic group of automorphisms**, for any decidable
equality on `L`; see `exists_eq_sub_of_pole_classical`. -/
theorem exists_eq_sub_of_pole [inst : DecidableEq L] (h2 : (2 : L) ≠ 0) {E : WeierstrassCurve L}
    [E.IsElliptic] (hC : C.baseChange L = E) (σ : L ≃ₐ[K] L)
    (hσC : C.map (MulSemiringAction.toRingHom (L ≃ₐ[K] L) 𝒪[L] σ) = C)
    (n : ℕ) (hn : σ ^ n = 1)
    (H90 : ∀ k, k ≠ 0 → ∀ x ∈ 𝓂[L] ^ k,
      ∑ i ∈ Finset.range n, (σ ^ i) • x ∈ 𝓂[L] ^ (k + 1) →
        ∃ y ∈ 𝓂[L] ^ k, x - (σ • y - y) ∈ 𝓂[L] ^ (k + 1))
    (act : E.toAffine.Point →+ E.toAffine.Point)
    (hactx : ∀ P, (act P).xCoord = σ P.xCoord) (hacty : ∀ P, (act P).yCoord = σ P.yCoord)
    {P : E.toAffine.Point} (hP : P = 0 ∨ 1 < valuation L P.xCoord)
    (hN : cyclicNorm act n P = 0) : ∃ Q : E.toAffine.Point, P = act Q - Q := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  exact exists_eq_sub_of_pole_classical C h2 hC σ hσC n hn H90 act hactx hacty hP hN

end Cyclic

end TauTrack.Unramified
