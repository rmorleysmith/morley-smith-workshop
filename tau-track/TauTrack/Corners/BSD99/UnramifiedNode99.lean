/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Corners.BSD99.NodeLang
import TauTrack.Unramified.CohomologySplitNode
import TauTrack.Kolyvagin.UnramifiedSplitNode

/-!
# Unramified descent classes at a node, split or not

Let `E` be an elliptic curve over a nonarchimedean local field `L` with `2 ≠ 0`, given by a minimal
equation whose reduction has a node: a singular point `(x₀, y₀)` at which the tangent quadratic
`T² + a₁ T - (3 x₀ + a₂)` has nonzero discriminant. The tangent slopes need not lie in the residue
field, so nonsplit multiplicative reduction is included.

* Over a finite unramified extension `M / L` with Frobenius `σ`, a point of `E₀(M)` of norm zero
  is `σ b - b` (`exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_nodalReduction`). The proof is
  that of `TauTrack.Unramified.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode`, with
  the residue-field step supplied by `exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isNode`,
  which needs no rational tangent slope.
* If `v(Δ_min) ≤ 1`, every point of `E(M)` has nonsingular reduction for every unramified `M`
  (`nonsingularReduction_baseChange_eq_top_of_le_one`): the base change stays minimal with the same
  `v(Δ_min)`, and a discriminant outside `𝔪²` leaves no point reducing to the node. So `Ĥ⁻¹` of
  `E(M)` vanishes, and an unramified cocycle killed by any `p` is a coboundary
  (`isCoboundary₁_of_unramified_of_node_of_le_one`); no bound on `p` enters.
* For a descent datum `D` whose open subgroup contains the image of inertia, the class of `D.Q`
  restricts to zero in `H¹(L, E)` (`DescentDatum.pointRes_classQ_eq_zero_of_unramified_node`).

This is the input of Kolyvagin's local condition at a place of nonsplit multiplicative reduction
with `v(Δ_min) = 1`, for every prime `p`, including the residue characteristic.

## Main results

* `TauTrack.Corners.BSD99.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_nodalReduction`.
* `TauTrack.Corners.BSD99.nonsingularReduction_baseChange_eq_top_of_le_one`.
* `TauTrack.Corners.BSD99.isCoboundary₁_of_unramified_of_node_of_le_one`.
* `TauTrack.Corners.BSD99.DescentDatum.pointRes_classQ_eq_zero_of_unramified_node`.
-/

noncomputable section

namespace TauTrack.Corners.BSD99

open WeierstrassCurve ValuativeRel TauCeti IsLocalRing TauTrack.Unramified

section NormZero

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L] [IsGalois K L] [IsUnramified K L] [DecidableEq L]

/-- **Norm-zero points with nonsingular reduction over an unramified extension, at a node.** Let
`L / K` be a finite unramified Galois extension of nonarchimedean local fields with `2 ≠ 0`, of
degree `n` and with Frobenius `σ`, and let `E` be an elliptic curve over `K` given by a minimal
equation whose reduction has a singular point `(x₀, y₀)` at which the tangent quadratic
`T² + a₁ T - (3 x₀ + a₂)` has nonzero discriminant. Then every point `a ∈ E₀(L)` with
`a + σ a + ⋯ + σ^(n-1) a = 0` is `σ b - b` for some `b ∈ E(L)`. -/
theorem exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_nodalReduction (h2 : (2 : L) ≠ 0)
    (E : WeierstrassCurve K) [E.IsElliptic] [IsMinimal 𝒪[K] E] {x₀ y₀ : 𝓀[K]}
    (h : ((integralModel 𝒪[K] E).map (residue 𝒪[K])).toAffine.IsSingular x₀ y₀)
    (hd : ((integralModel 𝒪[K] E).map (residue 𝒪[K])).a₁ ^ 2 +
      4 * (3 * x₀ + ((integralModel 𝒪[K] E).map (residue 𝒪[K])).a₂) ≠ 0)
    {a : (E⁄L).toAffine.Point}
    (ha : a ∈ (E⁄L).toAffine.nonsingularReduction (valuation L))
    (hN : cyclicNorm (Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := K) (L := L)).toAlgHom)
      (Module.finrank K L) a = 0) :
    ∃ b : (E⁄L).toAffine.Point,
      a = Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := K) (L := L)).toAlgHom b - b := by
  classical
  set σ := frobeniusAlgEquiv (K := K) (L := L) with hσ
  set act := Affine.Point.map (W' := E) σ.toAlgHom with hact
  set n := Module.finrank K L with hnn
  set E₀ := (E⁄L).toAffine.nonsingularReduction (valuation L) with hE₀
  have hσn : σ ^ n = 1 := by
    rw [hnn, ← IsUnramified.inertiaDegree_eq_finrank (K := K) (L := L),
      ← orderOf_frobeniusAlgEquiv]
    exact pow_orderOf_eq_one σ
  have hactn : ∀ P, (act^[n]) P = P := by
    intro P
    rw [hact, iterate_map_algEquiv, hσn]
    exact (Affine.Point.map_eq_self_iff _ P).2 ⟨rfl, rfl⟩
  have hRS : (algebraMap 𝒪[L] L).comp (algebraMap 𝒪[K] 𝒪[L]) =
      (algebraMap K L).comp (algebraMap 𝒪[K] K) :=
    RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation L) x
  have hmodel : integralModel (valuation L).valuationSubring (E⁄L) =
      (integralModel 𝒪[K] E).map (algebraMap 𝒪[K] 𝒪[L]) :=
    integralModel_baseChange (R := 𝒪[K]) (S := 𝒪[L]) hRS E
  -- the reduced curve
  have := Fintype.ofFinite 𝓀[K]
  set C : WeierstrassCurve 𝓀[K] := (integralModel 𝒪[K] E).map (residue 𝒪[K]) with hCdef
  set π := Affine.Point.map (W' := C) (FiniteField.frobeniusAlgHom 𝓀[K] 𝓀[L]) with hπ
  obtain ⟨act₀, hact₀, red, hredsurj, hredzero, hredact⟩ :
      ∃ act₀ : E₀ →+ E₀, (∀ P, (act₀ P : (E⁄L).toAffine.Point) = act P) ∧
        ∃ red : E₀ →+ (C.baseChange 𝓀[L]).toAffine.Point,
          Function.Surjective red ∧
          (∀ P : E₀, red P = 0 → (P : (E⁄L).toAffine.Point) = 0 ∨
            1 < valuation L (P : (E⁄L).toAffine.Point).xCoord) ∧
          ∀ P, red (act₀ P) = π (red P) := by
    let _ : Algebra 𝓀[K] (ResidueField (valuation L).valuationSubring) :=
      inferInstanceAs (Algebra 𝓀[K] 𝓀[L])
    have hC : (integralModel (valuation L).valuationSubring (E⁄L)).map
        (residue (valuation L).valuationSubring) =
          C.baseChange (ResidueField (valuation L).valuationSubring) := by
      rw [hmodel, hCdef, WeierstrassCurve.baseChange, WeierstrassCurve.map_map,
        WeierstrassCurve.map_map]
      rfl
    have hτ : ∀ x, valuation L x ≤ 1 →
        valuation L (σ.toAlgHom x - x ^ Fintype.card 𝓀[K]) < 1 := by
      intro x hx
      rw [Fintype.card_eq_nat_card]
      exact valuation_frobeniusAlgEquiv_sub_pow (K := K) (L := L) ⟨x, hx⟩
    refine ⟨AddMonoidHom.codRestrict (act.comp E₀.subtype) E₀ fun P =>
      Affine.Point.map_mem_nonsingularReduction (valuation L) hC hτ P.2, fun P => rfl,
      (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point)
        hC).toAddMonoidHom.comp ((E⁄L).toAffine.nonsingularReductionHom (valuation L)),
      ?_, ?_, ?_⟩
    · intro Q
      obtain ⟨P, hP⟩ := Affine.nonsingularReductionHom_surjective (valuation L)
        (W := (E⁄L).toAffine)
        ((AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point) hC).symm Q)
      exact ⟨P, (congrArg (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point)
        hC) hP).trans (AddEquiv.apply_symm_apply _ Q)⟩
    · intro P hP
      refine (Affine.nonsingularReductionHom_eq_zero_iff (valuation L) P).1 ?_
      exact (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point) hC).injective
        (hP.trans (map_zero _).symm)
    · exact fun P =>
        Affine.Point.cast_nonsingularReductionHom_map_eq_map_frobeniusAlgHom (valuation L) hC hτ P
  have hact₀i : ∀ (i : ℕ) (P : E₀), (((act₀^[i]) P : E₀) : (E⁄L).toAffine.Point) =
      (act^[i]) P := by
    intro i
    induction i with
    | zero => intro P; rfl
    | succ i ih => intro P; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hact₀, ih]
  have hredacti : ∀ (i : ℕ) P, red ((act₀^[i]) P) = (π^[i]) (red P) := by
    intro i
    induction i with
    | zero => intro P; rfl
    | succ i ih => intro P; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hredact, ih]
  -- the norm of the reduction vanishes
  set a₀ : E₀ := ⟨a, ha⟩ with ha₀
  have hN₀ : cyclicNorm act₀ n a₀ = 0 := by
    apply Subtype.ext
    have : ((cyclicNorm act₀ n a₀ : E₀) : (E⁄L).toAffine.Point) = cyclicNorm act n a := by
      rw [cyclicNorm, cyclicNorm, ← AddSubgroup.subtype_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => hact₀i i a₀
    rw [this, hN]
    rfl
  have hfin : Module.finrank 𝓀[K] 𝓀[L] = n := by
    rw [hnn, ← IsUnramified.inertiaDegree_eq_finrank (K := K) (L := L), inertiaDegree_def]
  have hNred : cyclicNorm π (Module.finrank 𝓀[K] 𝓀[L]) (red a₀) = 0 := by
    rw [hfin, cyclicNorm]
    simp only [← hredacti]
    rw [← map_sum]
    exact (congrArg red hN₀).trans (map_zero red)
  obtain ⟨c, hc⟩ := exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_isNode (F := 𝓀[K])
    (k := 𝓀[L]) C h hd hNred
  obtain ⟨b₀, rfl⟩ := hredsurj c
  -- the difference lies in the kernel of reduction and has norm zero
  set a' : E₀ := a₀ - (act₀ b₀ - b₀) with ha'
  have hreda' : red a' = 0 := by
    rw [ha', map_sub, map_sub, hredact, hc, sub_self]
  have ha'coe : (a' : (E⁄L).toAffine.Point) = a - (act b₀ - b₀) := by
    rw [ha', AddSubgroup.coe_sub, AddSubgroup.coe_sub, hact₀]
  have hNa' : cyclicNorm act n (a' : (E⁄L).toAffine.Point) = 0 := by
    rw [ha'coe, cyclicNorm_sub, hN, cyclicNorm_map_sub_self, hactn, sub_self, sub_zero]
  -- the kernel of reduction
  set C' : WeierstrassCurve 𝒪[L] := (integralModel 𝒪[K] E).map (algebraMap 𝒪[K] 𝒪[L]) with hC'
  have hC'L : C'.baseChange L = E⁄L := baseChange_map_integralModel hRS E
  have hσC : C'.map (MulSemiringAction.toRingHom (L ≃ₐ[K] L) 𝒪[L] σ) = C' := by
    rw [hC', WeierstrassCurve.map_map]
    congr 1
    ext x
    exact congrArg Subtype.val (smul_algebraMap_integer σ x)
  obtain ⟨b₁, hb₁⟩ := exists_eq_sub_of_pole C' h2 hC'L σ hσC n hσn
    (fun k _ x hx htr => exists_frobenius_smul_sub_mem (K := K) (L := L) k hx htr) act
    (fun P => Affine.Point.xCoord_map _ P) (fun P => Affine.Point.yCoord_map _ P)
    (hredzero a' hreda') hNa'
  refine ⟨b₀ + b₁, ?_⟩
  rw [map_add]
  have : a = a' + (act b₀ - b₀) := by rw [ha'coe]; abel
  rw [this, hb₁]
  abel


omit [FiniteDimensional K L] [IsGalois K L] in
/-- **At most one power of the maximal ideal in the discriminant gives `E₀ = E` over every
unramified extension.** If `E` is minimal over `K` with `v(Δ_min) ≤ 1` (reduction type `I₀` or
`I₁`), then every point of `E(L)` has nonsingular reduction for each unramified `L / K`. -/
theorem nonsingularReduction_baseChange_eq_top_of_le_one (E : WeierstrassCurve K) [E.IsElliptic]
    [IsMinimal 𝒪[K] E] (hΔ : E.localMinimalDiscriminantValuation 𝒪[K] ≤ 1) :
    (E⁄L).toAffine.nonsingularReduction (valuation L) = ⊤ := by
  have : IsMinimal (valuation L).valuationSubring (E⁄L) :=
    inferInstanceAs (IsMinimal 𝒪[L] (E⁄L))
  have : IsDiscreteValuationRing (valuation L).valuationSubring :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[L])
  apply Affine.nonsingularReduction_eq_top_of_Δ_notMem
  intro hmem
  have h1 : (((E⁄L).localMinimalDiscriminantValuation (valuation L).valuationSubring : ℕ) : ENat) =
      IsDiscreteValuationRing.addVal (valuation L).valuationSubring
        (integralModel (valuation L).valuationSubring (E⁄L)).Δ :=
    (E⁄L).localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_smul _ 1 (one_smul _ _)
  have h1' : (E⁄L).localMinimalDiscriminantValuation (valuation L).valuationSubring ≤ 1 := by
    have := localMinimalDiscriminantValuation_baseChange_of_isUnramified (K := K) (L := L) E
    exact (le_of_eq this).trans hΔ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (valuation L).valuationSubring
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hmem
  have h2 := IsDiscreteValuationRing.addVal_le_iff_dvd.2 hmem
  rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
    ← h1] at h2
  have h3 : ((2 : ℕ) : ENat) ≤ ((E⁄L).localMinimalDiscriminantValuation
      (valuation L).valuationSubring : ENat) := by simpa using h2
  have h4 := ENat.natCast_le_natCast.1 h3
  omega

end NormZero

section Cohomology

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  (E : WeierstrassCurve L)

open scoped Classical in
/-- **Unramified cocycles killed by any `p` are coboundaries at a node with `v(Δ_min) ≤ 1`.** Let
`E` be an elliptic curve over a nonarchimedean local field `L` with `2 ≠ 0`, given by a minimal
equation with `v(Δ_min) ≤ 1` whose reduction has a singular point `(x₀, y₀)` at which the tangent
quadratic has nonzero discriminant. For every natural number `p`, a continuous `1`-cocycle `c` of
`G_L` with values in `E(Lˢ)` which vanishes on an open normal subgroup containing the inertia
subgroup, and such that `p • c` is a coboundary, is a coboundary. -/
theorem isCoboundary₁_of_unramified_of_node_of_le_one [E.IsElliptic] [IsMinimal 𝒪[L] E]
    (h2 : (2 : L) ≠ 0) {x₀ y₀ : 𝓀[L]}
    (h : ((integralModel 𝒪[L] E).map (residue 𝒪[L])).toAffine.IsSingular x₀ y₀)
    (hd : ((integralModel 𝒪[L] E).map (residue 𝒪[L])).a₁ ^ 2 +
      4 * (3 * x₀ + ((integralModel 𝒪[L] E).map (residue 𝒪[L])).a₂) ≠ 0)
    (hΔ : E.localMinimalDiscriminantValuation 𝒪[L] ≤ 1) (p : ℕ)
    {c : AbsoluteGaloisGroup L → E.PointCoeff} (hc : groupCohomology.IsCocycle₁ c)
    (hcont : Continuous c) (N' : Subgroup (AbsoluteGaloisGroup L)) [N'.Normal]
    (hN'open : IsOpen (N' : Set (AbsoluteGaloisGroup L)))
    (hI : separableClosureInertiaSubgroup L ≤ N') (hcN : ∀ g ∈ N', c g = 0)
    (hcp : groupCohomology.IsCoboundary₁ (p • c)) :
    groupCohomology.IsCoboundary₁ c := by
  refine isCoboundary₁_of_unramified_of_norm E p (fun f _ => ?_) hc hcont N' hN'open hI hcN hcp
  intro _ _ _ _ _
  have h2M : (2 : unramifiedExtension L (SeparableClosure L) f) ≠ 0 := by
    intro h'
    apply h2
    have := congrArg (algebraMap (unramifiedExtension L (SeparableClosure L) f)
      (SeparableClosure L)) h'
    rw [map_ofNat, map_zero] at this
    exact (map_eq_zero_iff (algebraMap L (SeparableClosure L))
      (algebraMap L (SeparableClosure L)).injective).1 (by rw [map_ofNat]; exact this)
  refine ⟨1, Nat.coprime_one_left p, fun a hN => ?_⟩
  rw [one_smul]
  refine exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_nodalReduction (K := L)
    (L := unramifiedExtension L (SeparableClosure L) f) h2M E h hd ?_ hN
  rw [nonsingularReduction_baseChange_eq_top_of_le_one (K := L)
    (L := unramifiedExtension L (SeparableClosure L) f) E hΔ]
  trivial

end Cohomology

section Descent

open TauCeti.ContCohomology TauTrack.Kolyvagin

variable {K : Type*} {L : Type} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]
  (ρ : SeparableClosure K →ₐ[K] SeparableClosure L)
  {W : WeierstrassCurve K} [(W⁄L).IsElliptic] [IsMinimal 𝒪[L] (W⁄L)]
  {N : Subgroup (AbsoluteGaloisGroup K)} {p : ℕ} {P : W.PointCoeff} (D : DescentDatum N p P)

/-- **Unramified places of nodal reduction with `v(Δ_min) ≤ 1` kill `classQ` for every `p`.** If
`W⁄L` is minimal with `v(Δ_min) ≤ 1` and a node in its reduction (tangent slopes in the residue
field or not), `2 ≠ 0` in `L`, and the inertia subgroup of `G_L` maps into `N`, then
`pointRes ρ D.classQ = 0`. -/
theorem DescentDatum.pointRes_classQ_eq_zero_of_unramified_node (h2 : (2 : L) ≠ 0)
    {x₀ y₀ : 𝓀[L]}
    (h : ((integralModel 𝒪[L] (W⁄L)).map (residue 𝒪[L])).toAffine.IsSingular x₀ y₀)
    (hd : ((integralModel 𝒪[L] (W⁄L)).map (residue 𝒪[L])).a₁ ^ 2 +
      4 * (3 * x₀ + ((integralModel 𝒪[L] (W⁄L)).map (residue 𝒪[L])).a₂) ≠ 0)
    (hΔ : (W⁄L).localMinimalDiscriminantValuation 𝒪[L] ≤ 1)
    (hunr : ∀ g ∈ separableClosureInertiaSubgroup L, absoluteGaloisGroupMap ρ g ∈ N) :
    W.pointRes ρ D.classQ = 0 := by
  rw [DescentDatum.classQ, W.pointRes_eq_explicitMap1, H1pi, QuotientAddGroup.mk'_apply,
    explicitMap1_mk]
  have key : ∀ z : Z1 (AbsoluteGaloisGroup L) (W⁄L).PointCoeff,
      (∀ g, (z : AbsoluteGaloisGroup L → (W⁄L).PointCoeff) g =
        W.pointCoeffBaseChange ρ (D.Q (absoluteGaloisGroupMap ρ g))) →
      (z : H1 (AbsoluteGaloisGroup L) (W⁄L).PointCoeff) = 0 := by
    intro z hz
    refine H1pi_eq_zero_iff.2 (mem_B1_iff.2 ?_)
    obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.1 z.property
    have hnormal : (N.comap (absoluteGaloisGroupMap ρ : AbsoluteGaloisGroup L →*
        AbsoluteGaloisGroup K)).Normal := D.normal.comap _
    refine isCoboundary₁_of_unramified_of_node_of_le_one (W⁄L) h2 h hd hΔ p hcoc
      hcont (N.comap (absoluteGaloisGroupMap ρ : AbsoluteGaloisGroup L →* AbsoluteGaloisGroup K))
      (D.isOpen.preimage (absoluteGaloisGroupMap ρ).continuous) (fun g hg => hunr g hg)
      (fun g hg => ?_) ⟨W.pointCoeffBaseChange ρ P, fun g => ?_⟩
    · have hgN : absoluteGaloisGroupMap ρ g ∈ N := hg
      rw [hz, D.Q_eq_zero_of_mem hgN, map_zero]
    · change _ = p • (z : AbsoluteGaloisGroup L → (W⁄L).PointCoeff) g
      rw [hz, ← map_nsmul, D.nsmul_Q, map_sub, W.pointCoeffBaseChange_smul]
  exact key _ fun g => rfl

end Descent

end TauTrack.Corners.BSD99
