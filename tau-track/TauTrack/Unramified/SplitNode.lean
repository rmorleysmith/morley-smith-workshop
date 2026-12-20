module

public import TauTrack.Unramified.GoodReduction
public import TauTrack.Unramified.Node
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified

/-!
# Norm-zero points over an unramified extension at a split node

Let `L / K` be a finite unramified Galois extension of nonarchimedean local fields of degree `n`,
with Frobenius `σ`, and let `E` be an elliptic curve over `K` given by a minimal equation whose
reduction has a node with tangent slopes in the residue field (split multiplicative reduction).

* On the subgroup `E₀(L)` of points with nonsingular reduction, `Ĥ⁻¹` vanishes: a point
  `a ∈ E₀(L)` with `a + σ a + ⋯ + σ^(n-1) a = 0` is `σ b - b`
  (`exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode`). The proof is that of
  `exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_good`, with the nonsingular locus of the
  reduced cubic in place of the reduced elliptic curve
  (`exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_node`), and the same argument on the kernel
  of reduction (`exists_eq_sub_of_pole`).
* On `E(L)` the index `m = [E(L) : E₀(L)]` is at most `max 4 v(Δ_min)`
  (`Affine.index_nonsingularReduction_baseChange_le_of_isUnramified`), and `m • a ∈ E₀(L)`, so
  that every norm-zero point `a` has `m • a = σ b - b`
  (`exists_nsmul_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode`): `Ĥ⁻¹(Gal(L/K), E(L))` is
  killed by `m`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.Unramified

open WeierstrassCurve ValuativeRel TauCeti IsLocalRing

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L] [IsGalois K L] [IsUnramified K L] [DecidableEq L]

/-- **Norm-zero points with nonsingular reduction over an unramified extension, at a split
node.** Let `L / K` be a finite unramified Galois extension of nonarchimedean local fields with
`2 ≠ 0`, of degree `n` and with Frobenius `σ`, and let `E` be an elliptic curve over `K` given by
a minimal equation whose reduction has a singular point `(x₀, y₀)` with tangent quadratic
`T² + a₁ T - (3 x₀ + a₂)` having two distinct roots in `𝓀[K]`. Then every point `a ∈ E₀(L)` with
`a + σ a + ⋯ + σ^(n-1) a = 0` is `σ b - b` for some `b ∈ E(L)`. -/
theorem exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode (h2 : (2 : L) ≠ 0)
    (E : WeierstrassCurve K) [E.IsElliptic] [IsMinimal 𝒪[K] E] {x₀ y₀ α : 𝓀[K]}
    (h : ((integralModel 𝒪[K] E).map (residue 𝒪[K])).toAffine.IsSingular x₀ y₀)
    (hα : α ^ 2 + ((integralModel 𝒪[K] E).map (residue 𝒪[K])).a₁ * α -
      (3 * x₀ + ((integralModel 𝒪[K] E).map (residue 𝒪[K])).a₂) = 0)
    (hn : 2 * α + ((integralModel 𝒪[K] E).map (residue 𝒪[K])).a₁ ≠ 0)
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
  obtain ⟨c, hc⟩ := exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_node (F := 𝓀[K])
    (k := 𝓀[L]) C h hα hn hNred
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

/-- **`Ĥ⁻¹(Gal(L/K), E(L))` at a split node is killed by the index of `E₀(L)`.** In the setting
of `exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode`, there is a positive integer
`m ≤ max 4 v(Δ_min)`, the index of `E₀(L)` in `E(L)`, such that every point `a ∈ E(L)` with
`a + σ a + ⋯ + σ^(n-1) a = 0` satisfies `m • a = σ b - b` for some `b ∈ E(L)`. -/
theorem exists_nsmul_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode (h2 : (2 : L) ≠ 0)
    (E : WeierstrassCurve K) [E.IsElliptic] [IsMinimal 𝒪[K] E] {x₀ y₀ α : 𝓀[K]}
    (h : ((integralModel 𝒪[K] E).map (residue 𝒪[K])).toAffine.IsSingular x₀ y₀)
    (hα : α ^ 2 + ((integralModel 𝒪[K] E).map (residue 𝒪[K])).a₁ * α -
      (3 * x₀ + ((integralModel 𝒪[K] E).map (residue 𝒪[K])).a₂) = 0)
    (hn : 2 * α + ((integralModel 𝒪[K] E).map (residue 𝒪[K])).a₁ ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ max 4 (E.localMinimalDiscriminantValuation 𝒪[K]) ∧
      ∀ a : (E⁄L).toAffine.Point,
        cyclicNorm (Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := K) (L := L)).toAlgHom)
          (Module.finrank K L) a = 0 →
        ∃ b : (E⁄L).toAffine.Point, m • a =
          Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := K) (L := L)).toAlgHom b - b := by
  set E₀ := (E⁄L).toAffine.nonsingularReduction (valuation L) with hE₀
  have hle : E₀.index ≤ max 4 (E.localMinimalDiscriminantValuation 𝒪[K]) :=
    Affine.index_nonsingularReduction_baseChange_le_of_isUnramified E
  have : IsMinimal (valuation L).valuationSubring (E⁄L) :=
    inferInstanceAs (IsMinimal 𝒪[L] (E⁄L))
  have : IsDiscreteValuationRing (valuation L).valuationSubring :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[L])
  have : HenselianLocalRing (valuation L).valuationSubring :=
    inferInstanceAs (HenselianLocalRing 𝒪[L])
  have : PerfectField (ResidueField (valuation L).valuationSubring) :=
    inferInstanceAs (PerfectField 𝓀[L])
  have hpos : 0 < E₀.index := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  refine ⟨E₀.index, hpos, hle, fun a hN => ?_⟩
  refine exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_splitNode h2 E h hα hn
    (AddSubgroup.nsmul_index_mem E₀ a) ?_
  rw [cyclicNorm] at hN ⊢
  simp only [iterate_map_nsmul]
  rw [← Finset.smul_sum, hN, smul_zero]

end TauTrack.Unramified
