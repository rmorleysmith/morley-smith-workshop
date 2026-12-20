module

public import TauTrack.Unramified.GoodReduction
public import TauTrack.Kolyvagin.UnramifiedEvaluation
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Coefficients
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.LocalField.Frobenius
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField

/-!
# Unramified cocycles at good reduction are coboundaries

Let `L` be a nonarchimedean local field with `2 ≠ 0` and `E` an elliptic curve over `L` with good
reduction. A continuous `1`-cocycle `c` of `G_L = Gal(Lˢ/L)` with values in `E(Lˢ)` which vanishes
on an open normal subgroup `N'` containing the inertia subgroup is a coboundary. No hypothesis is
made on the residue characteristic.

Let `φ` be a Frobenius lift. The point `a = c φ` is fixed by inertia, so its coordinates lie in
the unramified extension `M` of some degree `f`, which may be taken divisible by the index of
`N'`. Then `c (φ ^ f) = 0`, and the cocycle relation says that the norm of `a` from `M` to `L`
vanishes. By `exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_good` there is `b ∈ E(M)` with
`a = φ b - b`. The cocycle `g ↦ c g - (g b - b)` vanishes at `φ` and on inertia, which together
generate `G_L` topologically, hence everywhere.

## Main results

* `TauTrack.Unramified.exists_frobenius_lift`,
  `TauTrack.Unramified.frobenius_lift_apply_unramifiedExtension`: a Frobenius lift in `Gal(Lˢ/L)`
  acts on the unramified extension of degree `f` in `Lˢ` as its Frobenius.
* `TauTrack.Unramified.isCoboundary₁_of_unramified_of_norm`: the same argument with the norm-zero
  property as a hypothesis, allowing a multiplier `m` prime to `p` when `p • c` is a coboundary.
* `TauTrack.Unramified.isCoboundary₁_of_unramified_of_good`: the statement above.
-/

@[expose] public section

noncomputable section

namespace TauTrack.Unramified

open WeierstrassCurve ValuativeRel TauCeti IsLocalRing IntermediateField Finset

section FrobeniusLift

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- **Frobenius lifts in the absolute Galois group of the separable closure.** There is an
element `φ` of `Gal(Lˢ/L)` whose class modulo inertia is the arithmetic Frobenius and which
raises every root of every `X^{q^f} - X`, `f ≠ 0`, to the `q`-th power. -/
theorem exists_frobenius_lift :
    ∃ φ : AbsoluteGaloisGroup L,
      (φ : AbsoluteGaloisGroup L ⧸ separableClosureInertiaSubgroup L) =
        unramifiedQuotientFrobenius L ∧
      ∀ (x : SeparableClosure L) (f : ℕ), f ≠ 0 → x ^ Nat.card 𝓀[L] ^ f = x →
        φ x = x ^ Nat.card 𝓀[L] := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobeniusLift L
  refine ⟨absoluteGaloisGroupRestrictEquiv L σ,
    (unramifiedQuotientFrobenius_eq_mk_of_isArithFrobeniusLift hσ).symm, fun x f hf hx => ?_⟩
  have h := (isArithFrobeniusLift_iff.1 hσ) (x : AlgebraicClosure L) f hf
    (by rw [← SubmonoidClass.coe_pow, hx])
  apply Subtype.ext
  exact (coe_absoluteGaloisGroupRestrictEquiv_apply L σ x).trans
    (h.trans (SubmonoidClass.coe_pow x _).symm)

/-- A Frobenius lift acts on the unramified extension of degree `f` as its Frobenius. -/
theorem frobenius_lift_apply_unramifiedExtension {φ : AbsoluteGaloisGroup L}
    (hφ : ∀ (x : SeparableClosure L) (f : ℕ), f ≠ 0 → x ^ Nat.card 𝓀[L] ^ f = x →
      φ x = x ^ Nat.card 𝓀[L]) {f : ℕ} (hf : f ≠ 0)
    [ValuativeRel (unramifiedExtension L (SeparableClosure L) f)]
    [TopologicalSpace (unramifiedExtension L (SeparableClosure L) f)]
    [IsNonarchimedeanLocalField (unramifiedExtension L (SeparableClosure L) f)]
    [ValuativeExtension L (unramifiedExtension L (SeparableClosure L) f)]
    [IsUnramified L (unramifiedExtension L (SeparableClosure L) f)]
    (z : unramifiedExtension L (SeparableClosure L) f) :
    φ (z : SeparableClosure L) =
      (frobeniusAlgEquiv (K := L) (L := unramifiedExtension L (SeparableClosure L) f) z :
        SeparableClosure L) := by
  have h : ((φ : SeparableClosure L ≃ₐ[L] SeparableClosure L) : SeparableClosure L →ₐ[L]
      SeparableClosure L).comp (unramifiedExtension L (SeparableClosure L) f).val =
      (unramifiedExtension L (SeparableClosure L) f).val.comp
        (frobeniusAlgEquiv (K := L) (L := unramifiedExtension L (SeparableClosure L) f)).toAlgHom := by
    refine algHom_ext_of_eq_adjoin L (unramifiedExtension_def L (SeparableClosure L) f)
      fun x hx => ?_
    rw [Polynomial.mem_rootSet, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] at hx
    have hx' := hx.2
    simp only [AlgHom.comp_apply, coe_val, AlgEquiv.coe_toAlgHom]
    rw [frobeniusAlgEquiv_apply_of_pow_natCard_pow_eq_self hf
      (Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hx')), SubmonoidClass.coe_pow]
    exact hφ x f hf hx'
  exact DFunLike.congr_fun h z

end FrobeniusLift

section Cocycle

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  (E : WeierstrassCurve L)

open scoped Classical in
/-- **Unramified cocycles killed by `p` are coboundaries, given the norm-zero property.** Let `E`
be a Weierstrass curve over a nonarchimedean local field `L` and `p` a natural number. Suppose
that for every `f ≠ 0`, with `M` the unramified extension of degree `f` in `Lˢ` and `τ` its
Frobenius, there is `m` prime to `p` such that every `a ∈ E(M)` of norm zero satisfies
`m • a = τ b - b` for some `b ∈ E(M)`. Then a continuous `1`-cocycle `c` of `G_L` with values in
`E(Lˢ)` which vanishes on an open normal subgroup containing the inertia subgroup, and for which
`p • c` is a coboundary, is a coboundary. -/
theorem isCoboundary₁_of_unramified_of_norm (p : ℕ)
    (hU : ∀ (f : ℕ), f ≠ 0 →
      ∀ [ValuativeRel (unramifiedExtension L (SeparableClosure L) f)]
        [TopologicalSpace (unramifiedExtension L (SeparableClosure L) f)]
        [IsNonarchimedeanLocalField (unramifiedExtension L (SeparableClosure L) f)]
        [ValuativeExtension L (unramifiedExtension L (SeparableClosure L) f)]
        [IsUnramified L (unramifiedExtension L (SeparableClosure L) f)],
      ∃ m : ℕ, m.Coprime p ∧
        ∀ a : (E⁄(unramifiedExtension L (SeparableClosure L) f)).toAffine.Point,
          cyclicNorm (Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := L)
            (L := unramifiedExtension L (SeparableClosure L) f)).toAlgHom)
            (Module.finrank L (unramifiedExtension L (SeparableClosure L) f)) a = 0 →
          ∃ b : (E⁄(unramifiedExtension L (SeparableClosure L) f)).toAffine.Point,
            m • a = Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := L)
              (L := unramifiedExtension L (SeparableClosure L) f)).toAlgHom b - b)
    {c : AbsoluteGaloisGroup L → E.PointCoeff} (hc : groupCohomology.IsCocycle₁ c)
    (hcont : Continuous c) (N' : Subgroup (AbsoluteGaloisGroup L)) [N'.Normal]
    (hN'open : IsOpen (N' : Set (AbsoluteGaloisGroup L)))
    (hI : separableClosureInertiaSubgroup L ≤ N') (hcN : ∀ g ∈ N', c g = 0)
    (hcp : groupCohomology.IsCoboundary₁ (p • c)) :
    groupCohomology.IsCoboundary₁ c := by
  set I := separableClosureInertiaSubgroup L with hIdef
  obtain ⟨φ, hφq, hφ⟩ := exists_frobenius_lift (L := L)
  have hfin : Finite (AbsoluteGaloisGroup L ⧸ N') := N'.quotient_finite_of_isOpen hN'open
  have hidx : N'.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hφm : φ ^ N'.index ∈ N' := N'.pow_index_mem φ
  -- the cocycle on the powers of `φ`
  have hcpow : ∀ k : ℕ, c (φ ^ k) = ∑ i ∈ range k, (φ ^ i) • c φ := by
    intro k
    induction k with
    | zero => rw [pow_zero, range_zero, sum_empty]; exact hcN 1 N'.one_mem
    | succ k ih => rw [pow_succ, hc, ih, sum_range_succ, add_comm]
  -- `c φ` is fixed by inertia
  have haI : ∀ i ∈ I, i • c φ = c φ := by
    intro i hi
    have h1 : c (i * φ) = c φ := by
      have hn : φ⁻¹ * i * φ ∈ N' := by
        have := (inferInstance : N'.Normal).conj_mem i (hI hi) φ⁻¹
        simpa using this
      have : i * φ = φ * (φ⁻¹ * i * φ) := by group
      rw [this, hc, hcN _ hn, smul_zero, zero_add]
    rw [hc, hcN i (hI hi), add_zero] at h1
    exact h1
  -- the coordinates of `c φ` lie in the maximal unramified extension
  set Pa := E.pointCoeffEquiv.symm (c φ) with hPa
  have hPaI : ∀ i ∈ I, Affine.Point.map (W' := E)
      (i : SeparableClosure L ≃ₐ[L] SeparableClosure L).toAlgHom Pa = Pa := fun i hi => by
    rw [hPa, ← pointCoeffEquiv_symm_smul, haI i hi]
  have hmemur : ∀ z : SeparableClosure L, (∀ i ∈ I, i z = z) →
      z ∈ maximalUnramifiedExtension L (SeparableClosure L) := by
    intro z hz
    rw [← InfiniteGalois.fixedField_fixingSubgroup
      (maximalUnramifiedExtension L (SeparableClosure L)),
      ← separableClosureInertiaSubgroup_eq_fixingSubgroup]
    exact fun i => hz i i.2
  obtain ⟨f₁, hf₁, hx⟩ := mem_maximalUnramifiedExtension_iff.1
    (hmemur Pa.xCoord fun i hi => ((Affine.Point.map_eq_self_iff _ Pa).1 (hPaI i hi)).1)
  obtain ⟨f₂, hf₂, hy⟩ := mem_maximalUnramifiedExtension_iff.1
    (hmemur Pa.yCoord fun i hi => ((Affine.Point.map_eq_self_iff _ Pa).1 (hPaI i hi)).2)
  set f := f₁ * f₂ * N'.index with hfdef
  have hf : f ≠ 0 := mul_ne_zero (mul_ne_zero hf₁ hf₂) hidx
  set M := unramifiedExtension L (SeparableClosure L) f with hM
  have hxM : Pa.xCoord ∈ M :=
    unramifiedExtension_le_of_dvd hf ⟨f₂ * N'.index, by rw [hfdef]; ring⟩ hx
  have hyM : Pa.yCoord ∈ M :=
    unramifiedExtension_le_of_dvd hf ⟨f₁ * N'.index, by rw [hfdef]; ring⟩ hy
  let _ := finiteIntermediateFieldValuativeRel L (SeparableClosure L) M
  let _ := finiteIntermediateFieldTopology L (SeparableClosure L) M
  have := finiteIntermediateField_isNonarchimedeanLocalField L (SeparableClosure L) M
  have := finiteIntermediateField_valuativeExtension L (SeparableClosure L) M
  have : IsUnramified L M := isUnramified_unramifiedExtension
  -- descend `c φ` to `M`
  obtain ⟨aM, haM⟩ := (Affine.Point.exists_map_eq_iff (W := E) Pa M.val).2
    ⟨⟨⟨_, hxM⟩, rfl⟩, ⟨⟨_, hyM⟩, rfl⟩⟩
  set τ := frobeniusAlgEquiv (K := L) (L := M) with hτ
  have hcomm : ∀ Q : (E⁄M).toAffine.Point,
      Affine.Point.map (W' := E) (φ : SeparableClosure L ≃ₐ[L] SeparableClosure L).toAlgHom
        (Affine.Point.map (W' := E) M.val Q) =
      Affine.Point.map (W' := E) M.val (Affine.Point.map (W' := E) τ.toAlgHom Q) := by
    intro Q
    have hh : (φ : SeparableClosure L ≃ₐ[L] SeparableClosure L).toAlgHom.comp M.val =
        M.val.comp τ.toAlgHom :=
      AlgHom.ext fun z => frobenius_lift_apply_unramifiedExtension hφ hf z
    rw [Affine.Point.map_map, Affine.Point.map_map, hh]
  have hcommi : ∀ (i : ℕ) (Q : (E⁄M).toAffine.Point),
      Affine.Point.map (W' := E) M.val (((Affine.Point.map (W' := E) τ.toAlgHom)^[i]) Q) =
        E.pointCoeffEquiv.symm ((φ ^ i) • E.pointCoeffEquiv (Affine.Point.map (W' := E) M.val Q)) := by
    intro i
    induction i with
    | zero => intro Q; simp
    | succ i ih =>
      intro Q
      rw [Function.iterate_succ_apply', ← hcomm, ih, pow_succ', mul_smul,
        pointCoeffEquiv_symm_smul E φ]
  have hcf : c (φ ^ f) = 0 := by
    have : φ ^ f = (φ ^ N'.index) ^ (f₁ * f₂) := by rw [← pow_mul, hfdef, mul_comm]
    rw [this]
    exact hcN _ (N'.pow_mem hφm _)
  have hnorm : cyclicNorm (Affine.Point.map (W' := E) τ.toAlgHom) (Module.finrank L M) aM = 0 := by
    apply Affine.Point.map_injective (W' := E) M.val
    rw [map_zero, cyclicNorm, map_sum]
    simp only [hcommi, haM, hPa, AddEquiv.apply_symm_apply]
    rw [← map_sum, finrank_unramifiedExtension hf, ← hcpow, hcf, map_zero]
  obtain ⟨m, hmp, hUm⟩ := hU f hf
  obtain ⟨bM, hbM⟩ := hUm aM hnorm
  -- the coboundary
  set b : E.PointCoeff := E.pointCoeffEquiv (Affine.Point.map (W' := E) M.val bM) with hb
  have hφb : φ • b - b = m • c φ := by
    rw [hb, smul_pointCoeffEquiv, hcomm, ← map_sub, ← map_sub, ← hbM, map_nsmul, map_nsmul, haM,
      hPa, AddEquiv.apply_symm_apply]
  have hIb : ∀ i ∈ I, i • b = b := by
    intro i hi
    have hh : (i : SeparableClosure L ≃ₐ[L] SeparableClosure L).toAlgHom.comp M.val = M.val :=
      AlgHom.ext fun z => (mem_separableClosureInertiaSubgroup_iff.1 hi) z
        (unramifiedExtension_le_maximalUnramifiedExtension L (SeparableClosure L) f z.2)
    rw [hb, smul_pointCoeffEquiv, Affine.Point.map_map, hh]
  -- `m • c` is the coboundary of `b`
  have hmc : ∀ g, m • c g = g • b - b := by
    intro g
    set c' : AbsoluteGaloisGroup L → E.PointCoeff := fun g => m • c g - (g • b - b) with hc'def
    have hc' : groupCohomology.IsCocycle₁ c' := by
      intro g h
      change m • c (g * h) - ((g * h) • b - b) =
        g • (m • c h - (h • b - b)) + (m • c g - (g • b - b))
      rw [hc g h, mul_smul, smul_sub, smul_sub, nsmul_add, smul_comm g m (c h)]
      abel
    have hcont' : Continuous c' :=
      ((continuous_of_discreteTopology (f := fun x : E.PointCoeff => m • x)).comp hcont).sub
        ((continuous_id.smul continuous_const).sub continuous_const)
    have hzero : c' = 0 := by
      refine groupCohomology.eq_zero_of_eqOn_zero_of_topologicalClosure_closure_eq_top hc' hcont'
        (s := {φ} ∪ (I : Set (AbsoluteGaloisGroup L))) ?_ ?_
      · rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, Subgroup.closure_eq]
        exact TauTrack.Kolyvagin.topologicalClosure_zpowers_sup_separableClosureInertiaSubgroup hφq
      · rintro g (rfl | hg)
        · simp only [hc'def, hφb, sub_self, Pi.zero_apply]
        · simp only [hc'def, hcN g (hI hg), hIb g hg, sub_self, smul_zero, Pi.zero_apply]
    have := congrFun hzero g
    simp only [hc'def, Pi.zero_apply, sub_eq_zero] at this
    exact this
  -- combine with `p • c` by Bézout
  obtain ⟨x, hx⟩ := hcp
  have hbez : (m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hmp.gcd_eq_one, Nat.cast_one]
  have hsmul : ∀ (g : AbsoluteGaloisGroup L) (z : ℤ) (y : E.PointCoeff),
      g • (z • y) = z • (g • y) := fun g z y => smul_comm g z y
  refine ⟨Nat.gcdA m p • b + Nat.gcdB m p • x, fun g => ?_⟩
  have hxg : g • x - x = p • c g := hx g
  calc g • (Nat.gcdA m p • b + Nat.gcdB m p • x) - (Nat.gcdA m p • b + Nat.gcdB m p • x)
      = Nat.gcdA m p • (g • b - b) + Nat.gcdB m p • (g • x - x) := by
        rw [smul_add, hsmul, hsmul, smul_sub, smul_sub]
        abel
    _ = ((m : ℤ) * Nat.gcdA m p + (p : ℤ) * Nat.gcdB m p) • c g := by
        rw [← hmc, hxg, add_smul, mul_comm (m : ℤ), mul_comm (p : ℤ), mul_smul, mul_smul,
          natCast_zsmul, natCast_zsmul]
    _ = c g := by rw [hbez, one_smul]

open scoped Classical in
/-- **Unramified cocycles at good reduction are coboundaries.** Let `L` be a nonarchimedean local
field with `2 ≠ 0` and `E` an elliptic curve over `L` with good reduction. A continuous
`1`-cocycle of `G_L` with values in `E(Lˢ)` which vanishes on an open normal subgroup containing
the inertia subgroup is a coboundary. -/
theorem isCoboundary₁_of_unramified_of_good [IsIntegral 𝒪[L] E]
    [(integralModel 𝒪[L] E).IsElliptic] (h2 : (2 : L) ≠ 0)
    {c : AbsoluteGaloisGroup L → E.PointCoeff} (hc : groupCohomology.IsCocycle₁ c)
    (hcont : Continuous c) (N' : Subgroup (AbsoluteGaloisGroup L)) [N'.Normal]
    (hN'open : IsOpen (N' : Set (AbsoluteGaloisGroup L)))
    (hI : separableClosureInertiaSubgroup L ≤ N') (hcN : ∀ g ∈ N', c g = 0) :
    groupCohomology.IsCoboundary₁ c := by
  refine isCoboundary₁_of_unramified_of_norm E 0 (fun f _ => ?_) hc hcont N' hN'open hI hcN
    ⟨0, fun g => by simp⟩
  intro _ _ _ _ _
  refine ⟨1, Nat.coprime_zero_right 1 |>.2 rfl, fun a ha => ?_⟩
  have h2M : (2 : unramifiedExtension L (SeparableClosure L) f) ≠ 0 := by
    intro h
    apply h2
    have := congrArg (algebraMap (unramifiedExtension L (SeparableClosure L) f)
      (SeparableClosure L)) h
    rw [map_ofNat, map_zero] at this
    exact (map_eq_zero_iff (algebraMap L (SeparableClosure L))
      (algebraMap L (SeparableClosure L)).injective).1 (by rw [map_ofNat]; exact this)
  rw [one_smul]
  exact exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_good (K := L)
    (L := unramifiedExtension L (SeparableClosure L) f) h2M E ha

end Cocycle

end TauTrack.Unramified

end
