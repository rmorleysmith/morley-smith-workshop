module

public import TauTrack.Unramified.CohomologySplitNode
public import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
public import TauCeti.AlgebraicGeometry.EllipticCurve.NodePolynomial
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Unramified
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.TateAlgorithm
public import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
public import TauCeti.NumberTheory.LocalField.Henselian

/-!
# Unramified cocycles at split multiplicative reduction, through the Tamagawa number

Let `L` be a nonarchimedean local field with `2 ≠ 0` and `E` an elliptic curve over `L` given by a
minimal equation with split multiplicative reduction. Over every finite unramified extension `M`
of `L` the reduction stays split multiplicative and `v(Δ_min)` does not change, so the index
`[E(M) : E₀(M)]` equals `v_L(Δ_min)` (Kodaira, Néron; Silverman VII.6.1, recalled). This is the
Tamagawa number `c_L` of `E`, which for a Tate curve is the order of `M^× / O_M^× q^ℤ`.

`Unramified/SplitNode.lean` proves that `Ĥ⁻¹(Gal(M/L), E(M))` is killed by that index, and
`Unramified/CohomologySplitNode.lean` that an unramified cocycle killed by `p` is a coboundary
when the index is prime to `p`, with the index bounded by `max 4 v(Δ_min)`. With the index
computed exactly, the hypothesis becomes `p ∤ v(Δ_min)`, that is `p ∤ c_L`: Kolyvagin's
condition at a bad place (Gross, *Kolyvagin's work on modular elliptic curves*, 1991, recalled).
Nothing relates `p` to the residue characteristic of `L`.

## Main results

* `TauTrack.LocalTamagawa.hasSplitMultiplicativeReduction_baseChange_of_isUnramified`: split
  multiplicative reduction persists in unramified extensions.
* `TauTrack.LocalTamagawa.index_nonsingularReduction_baseChange_eq_of_isUnramified`: over an
  unramified extension `M`, `[E(M) : E₀(M)] = v_L(Δ_min)`.
* `TauTrack.LocalTamagawa.exists_splitNode_of_hasSplitMultiplicativeReduction`: a singular point
  of the reduction and a tangent slope `α` with `2α + a₁ ≠ 0`, the data used by
  `Unramified/SplitNode.lean`.
* `TauTrack.LocalTamagawa.exists_nsmul_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitMultiplicative`:
  `Ĥ⁻¹(Gal(M/L), E(M))` is killed by `v_L(Δ_min)`.
* `TauTrack.LocalTamagawa.isCoboundary₁_of_unramified_of_splitMultiplicative`: an unramified
  cocycle `c` with `p • c` a coboundary is a coboundary when `p ∤ v_L(Δ_min)`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.LocalTamagawa

open WeierstrassCurve ValuativeRel TauCeti IsLocalRing Polynomial TauTrack.Unramified

section NodeData

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- **The node data of a split multiplicative reduction.** If `W` is given by a minimal equation
with split multiplicative reduction and the residue field is perfect, the reduction has a singular
point `(x₀, y₀)`, and its tangent quadratic `T² + a₁ T - (3 x₀ + a₂)` has a root `α` with
`2α + a₁ ≠ 0`. The node polynomial is `c₄` times this quadratic, it splits, and its discriminant
`-c₄ c₆` equals `c₄² (2α + a₁)²`, which is nonzero. -/
theorem exists_splitNode_of_hasSplitMultiplicativeReduction [PerfectField (ResidueField R)]
    (W : WeierstrassCurve F) [h : W.HasSplitMultiplicativeReduction R] :
    ∃ x₀ y₀ α : ResidueField R,
      ((integralModel R W).map (residue R)).toAffine.IsSingular x₀ y₀ ∧
      α ^ 2 + ((integralModel R W).map (residue R)).a₁ * α -
        (3 * x₀ + ((integralModel R W).map (residue R)).a₂) = 0 ∧
      2 * α + ((integralModel R W).map (residue R)).a₁ ≠ 0 := by
  set V := (integralModel R W).map (residue R) with hV
  have hm : W.HasMultiplicativeReduction R := h.toHasMultiplicativeReduction
  have hΔ : V.Δ = 0 := (reduction_Δ_eq_zero_iff R).mpr (hm.not_hasGoodReduction R)
  obtain ⟨x₀, y₀, hxy⟩ := Affine.exists_isSingular_of_Δ_eq_zero V.toAffine hΔ
  have hc₄ : V.c₄ ≠ 0 := hm.reduction_c₄_ne_zero R
  have hc₆ : V.c₆ ≠ 0 := hm.reduction_c₆_ne_zero R
  have hnode := nodePolynomial_eq_of_isSingular V hxy
  have hsplit : V.nodePolynomial.Splits := (hm.splits_nodePolynomial_reduction_iff R).mpr h
  rw [hnode] at hsplit
  have hq : (C 1 * X ^ 2 + C V.a₁ * X + C (-(3 * x₀ + V.a₂))).Splits :=
    (splits_mul_iff_right (C_ne_zero.mpr hc₄) (Splits.C _)).mp hsplit
  obtain ⟨α, hα⟩ := (splits_quadratic_iff_exists_root one_ne_zero).mp hq
  refine ⟨x₀, y₀, α, hxy, by linear_combination hα, fun h0 => ?_⟩
  have hcoeff : V.nodePolynomial.coeff 0 = V.c₄ * (-(3 * x₀ + V.a₂)) := by
    rw [hnode]
    simp
  rw [nodePolynomial_coeff_zero] at hcoeff
  have hdisc := V.discrim_nodePolynomial
  rw [hcoeff, discrim] at hdisc
  exact mul_ne_zero hc₄ hc₆ (by
    linear_combination hdisc - V.c₄ ^ 2 * (2 * α + V.a₁) * h0 + 4 * V.c₄ ^ 2 * hα)

end NodeData

section Unramified

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- **Split multiplicative reduction persists in unramified extensions.** Multiplicative
reduction is preserved by base change, the reduction over `L` is the base change of the reduction
over `K`, and a node polynomial that splits over `𝓀[K]` splits over `𝓀[L]`. -/
theorem hasSplitMultiplicativeReduction_baseChange_of_isUnramified (W : WeierstrassCurve K)
    [W.IsElliptic] [h : W.HasSplitMultiplicativeReduction 𝒪[K]] :
    (W⁄L).HasSplitMultiplicativeReduction 𝒪[L] := by
  have hm : W.HasMultiplicativeReduction 𝒪[K] := h.toHasMultiplicativeReduction
  have hred : (W⁄L).reduction 𝒪[L] = (W.reduction 𝒪[K]).baseChange 𝓀[L] :=
    W.reduction_baseChange 𝒪[K] 𝒪[L] algebraMap_comp_algebraMap_integerRing
  have hmult : (W⁄L).HasMultiplicativeReduction 𝒪[L] :=
    (W.hasMultiplicativeReduction_baseChange_iff 𝒪[K] 𝒪[L]
      algebraMap_comp_algebraMap_integerRing).mpr hm
  apply (hmult.splits_nodePolynomial_reduction_iff 𝒪[L]).mp
  rw [hred, WeierstrassCurve.baseChange, map_nodePolynomial]
  exact ((hm.splits_nodePolynomial_reduction_iff 𝒪[K]).mpr h).map _

/-- **The index of `E₀` over an unramified extension at split multiplicative reduction** (Kodaira,
Néron; Silverman VII.6.1, recalled). If `W` is given by a minimal equation over `K` with split
multiplicative reduction and `L / K` is unramified, then `[E(L) : E₀(L)] = v_K(Δ_min)`. -/
theorem index_nonsingularReduction_baseChange_eq_of_isUnramified [DecidableEq L]
    (W : WeierstrassCurve K) [W.IsElliptic] [W.HasSplitMultiplicativeReduction 𝒪[K]] :
    ((W⁄L).toAffine.nonsingularReduction (valuation L)).index =
      W.localMinimalDiscriminantValuation 𝒪[K] := by
  have hs := hasSplitMultiplicativeReduction_baseChange_of_isUnramified (L := L) W
  have : (W⁄L).HasSplitMultiplicativeReduction (valuation L).valuationSubring := hs
  have : IsDiscreteValuationRing (valuation L).valuationSubring :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[L])
  have : HenselianLocalRing (valuation L).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[L])
  have : PerfectField (ResidueField (valuation L).valuationSubring) :=
    inferInstanceAs (PerfectField 𝓀[L])
  rw [Affine.index_nonsingularReduction_eq_localMinimalDiscriminantValuation (valuation L) (W⁄L)]
  exact localMinimalDiscriminantValuation_baseChange_of_isUnramified W

variable [FiniteDimensional K L] [IsGalois K L] [DecidableEq L]

/-- **`Ĥ⁻¹(Gal(L/K), E(L))` at split multiplicative reduction is killed by `v(Δ_min)`.** Let
`L / K` be a finite unramified Galois extension of nonarchimedean local fields with `2 ≠ 0`, of
degree `n` and with Frobenius `σ`, and let `E` be an elliptic curve over `K` given by a minimal
equation with split multiplicative reduction. Every point `a ∈ E(L)` with
`a + σ a + ⋯ + σ^(n-1) a = 0` satisfies `v_K(Δ_min) • a = σ b - b` for some `b ∈ E(L)`. The
multiplier is the index `[E(L) : E₀(L)]` (`index_nonsingularReduction_baseChange_eq_of_isUnramified`),
so `v_K(Δ_min) • a ∈ E₀(L)`, where `exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode`
applies. -/
theorem exists_nsmul_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitMultiplicative
    (h2 : (2 : L) ≠ 0) (E : WeierstrassCurve K) [E.IsElliptic]
    [E.HasSplitMultiplicativeReduction 𝒪[K]] (a : (E⁄L).toAffine.Point)
    (hN : cyclicNorm (Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := K) (L := L)).toAlgHom)
      (Module.finrank K L) a = 0) :
    ∃ b : (E⁄L).toAffine.Point, E.localMinimalDiscriminantValuation 𝒪[K] • a =
      Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := K) (L := L)).toAlgHom b - b := by
  obtain ⟨x₀, y₀, α, h, hα, hn⟩ :=
    exists_splitNode_of_hasSplitMultiplicativeReduction (R := 𝒪[K]) E
  rw [← index_nonsingularReduction_baseChange_eq_of_isUnramified (L := L) E]
  refine exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode h2 E h hα hn
    (AddSubgroup.nsmul_index_mem _ a) ?_
  rw [cyclicNorm] at hN ⊢
  simp only [iterate_map_nsmul]
  rw [← Finset.smul_sum, hN, smul_zero]

end Unramified

section Cohomology

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  (E : WeierstrassCurve L)

open scoped Classical in
/-- **Unramified cocycles killed by `p` are coboundaries when `p ∤ v(Δ_min)`, at split
multiplicative reduction.** Let `E` be an elliptic curve over a nonarchimedean local field `L`
with `2 ≠ 0`, given by a minimal equation with split multiplicative reduction, and let `p` be a
prime not dividing `v(Δ_min)`. A continuous `1`-cocycle `c` of `G_L` with values in `E(Lˢ)` which
vanishes on an open normal subgroup containing the inertia subgroup, and such that `p • c` is a
coboundary, is a coboundary. No hypothesis relates `p` to the residue characteristic. -/
theorem isCoboundary₁_of_unramified_of_splitMultiplicative [E.IsElliptic]
    [E.HasSplitMultiplicativeReduction 𝒪[L]] (h2 : (2 : L) ≠ 0) {p : ℕ} (hp : p.Prime)
    (hpv : ¬ p ∣ E.localMinimalDiscriminantValuation 𝒪[L])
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
  exact ⟨_, (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpv)),
    exists_nsmul_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitMultiplicative (K := L)
      (L := unramifiedExtension L (SeparableClosure L) f) h2M E⟩

end Cohomology

end TauTrack.LocalTamagawa
