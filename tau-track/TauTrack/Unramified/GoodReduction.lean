module

public import TauTrack.Unramified.KernelOfReduction
public import TauTrack.Unramified.GradedHilbert90
public import TauTrack.Unramified.Lang
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
public import TauCeti.NumberTheory.LocalField.Henselian

/-!
# Norm-zero points over an unramified extension at good reduction

Let `L / K` be a finite unramified Galois extension of nonarchimedean local fields of degree `n`,
with Frobenius `σ`, and let `E` be an elliptic curve over `K` with good reduction. Then
`Ĥ⁻¹(Gal(L/K), E(L)) = 0`: a point `a ∈ E(L)` with `a + σ a + ⋯ + σ^(n-1) a = 0` is `σ b - b`.

The proof has three steps.

* Reduction `E(L) → Ẽ(𝓀[L])` is onto (`Affine.Point.reductionHom_surjective`, `𝒪[L]` being
  Henselian) and carries `σ` to the `q`-power map
  (`Affine.Point.cast_reductionHom_map_eq_map_frobeniusAlgHom`).
* On the reduced curve a norm-zero point is `π c - c`
  (`exists_eq_frobenius_sub_of_cyclicNorm_eq_zero`, by Lang's theorem).
* After subtracting `σ b₀ - b₀` for a lift `b₀` of `c`, the point lies in the kernel of reduction,
  where the statement is `exists_eq_sub_of_pole` (the formal group, filtered by the powers of the
  maximal ideal, with graded pieces handled by `exists_frobenius_smul_sub_mem`).

## Main result

* `TauTrack.Unramified.exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_good`.
-/

@[expose] public section

noncomputable section

namespace TauTrack.Unramified

open WeierstrassCurve ValuativeRel TauCeti IsLocalRing

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [FiniteDimensional K L] [IsGalois K L] [IsUnramified K L] [DecidableEq L]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [FiniteDimensional K L] [IsGalois K L] [IsUnramified K L] in
/-- Iterating the action of an automorphism on points is the action of its power. -/
theorem iterate_map_algEquiv (E : WeierstrassCurve K) (σ : L ≃ₐ[K] L) (i : ℕ)
    (P : (E⁄L).toAffine.Point) :
    ((Affine.Point.map (W' := E) σ.toAlgHom)^[i]) P =
      Affine.Point.map (W' := E) (σ ^ i : L ≃ₐ[K] L).toAlgHom P := by
  induction i with
  | zero =>
    rw [Function.iterate_zero, id, pow_zero]
    exact ((Affine.Point.map_eq_self_iff _ P).2 ⟨rfl, rfl⟩).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Affine.Point.map_map, pow_succ']
    rfl

/-- **Norm-zero points over an unramified extension at good reduction.** Let `L / K` be a finite
unramified Galois extension of nonarchimedean local fields with `2 ≠ 0`, of degree `n` and with
Frobenius `σ`, and let `E` be an elliptic curve over `K` with good reduction. A point `a` of
`E(L)` with `a + σ a + ⋯ + σ^(n-1) a = 0` is `σ b - b` for some `b ∈ E(L)`. -/
theorem exists_eq_frobenius_sub_of_cyclicNorm_eq_zero_of_good (h2 : (2 : L) ≠ 0)
    (E : WeierstrassCurve K) [IsIntegral 𝒪[K] E] [(integralModel 𝒪[K] E).IsElliptic]
    {a : (E⁄L).toAffine.Point}
    (hN : cyclicNorm (Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := K) (L := L)).toAlgHom)
      (Module.finrank K L) a = 0) :
    ∃ b : (E⁄L).toAffine.Point,
      a = Affine.Point.map (W' := E) (frobeniusAlgEquiv (K := K) (L := L)).toAlgHom b - b := by
  classical
  set σ := frobeniusAlgEquiv (K := K) (L := L) with hσ
  set act := Affine.Point.map (W' := E) σ.toAlgHom with hact
  set n := Module.finrank K L with hn
  have hσn : σ ^ n = 1 := by
    rw [hn, ← IsUnramified.inertiaDegree_eq_finrank (K := K) (L := L), ← orderOf_frobeniusAlgEquiv]
    exact pow_orderOf_eq_one σ
  have hactn : ∀ P, (act^[n]) P = P := by
    intro P
    rw [hact, iterate_map_algEquiv, hσn]
    exact (Affine.Point.map_eq_self_iff _ P).2 ⟨rfl, rfl⟩
  -- good reduction over `L`
  have hRS : (algebraMap 𝒪[L] L).comp (algebraMap 𝒪[K] 𝒪[L]) =
      (algebraMap K L).comp (algebraMap 𝒪[K] K) :=
    RingHom.ext fun x ↦ Valuation.HasExtension.val_algebraMap (vA := valuation L) x
  have hint : IsIntegral 𝒪[L] (E⁄L) := IsIntegral.baseChange hRS E
  have hmodel : integralModel (valuation L).valuationSubring (E⁄L) =
      (integralModel 𝒪[K] E).map (algebraMap 𝒪[K] 𝒪[L]) :=
    integralModel_baseChange (R := 𝒪[K]) (S := 𝒪[L]) hRS E
  have hell : (integralModel (valuation L).valuationSubring (E⁄L)).IsElliptic := by
    rw [hmodel]; infer_instance
  have hEell : (E⁄L).IsElliptic := by
    rw [← baseChange_map_integralModel hRS E]
    infer_instance
  -- the reduced curve
  have := Fintype.ofFinite 𝓀[K]
  set C : WeierstrassCurve 𝓀[K] := (integralModel 𝒪[K] E).map (residue 𝒪[K]) with hCdef
  set π := Affine.Point.map (W' := C) (FiniteField.frobeniusAlgHom 𝓀[K] 𝓀[L]) with hπ
  obtain ⟨red, hredsurj, hredzero, hredact⟩ :
      ∃ red : (E⁄L).toAffine.Point →+ (C.baseChange 𝓀[L]).toAffine.Point,
        Function.Surjective red ∧ (∀ P, red P = 0 → P = 0 ∨ 1 < valuation L P.xCoord) ∧
          ∀ P, red (act P) = π (red P) := by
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
    refine ⟨(AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point)
      hC).toAddMonoidHom.comp (Affine.Point.reductionHom (valuation L)), ?_, ?_, ?_⟩
    · intro Q
      obtain ⟨P, hP⟩ := Affine.Point.reductionHom_surjective (valuation L)
        (W := (E⁄L).toAffine)
        ((AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point) hC).symm Q)
      exact ⟨P, (congrArg (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point)
        hC) hP).trans (AddEquiv.apply_symm_apply _ Q)⟩
    · intro P hP
      refine (Affine.Point.reductionHom_eq_zero_iff (valuation L) P).1 ?_
      exact (AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point) hC).injective
        (hP.trans (map_zero _).symm)
    · exact fun P =>
        Affine.Point.cast_reductionHom_map_eq_map_frobeniusAlgHom (valuation L) hC hτ P
  have hredacti : ∀ (i : ℕ) P, red ((act^[i]) P) = (π^[i]) (red P) := by
    intro i
    induction i with
    | zero => intro P; rfl
    | succ i ih => intro P; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        hredact, ih]
  -- the norm of the reduction vanishes
  have hfin : Module.finrank 𝓀[K] 𝓀[L] = n := by
    rw [hn, ← IsUnramified.inertiaDegree_eq_finrank (K := K) (L := L), inertiaDegree_def]
  have hNred : cyclicNorm π (Module.finrank 𝓀[K] 𝓀[L]) (red a) = 0 := by
    rw [hfin, cyclicNorm]
    simp only [← hredacti]
    rw [← map_sum]
    exact (congrArg red hN).trans (map_zero red)
  obtain ⟨c, hc⟩ := exists_eq_frobenius_sub_of_cyclicNorm_eq_zero (F := 𝓀[K]) (k := 𝓀[L])
    C.toAffine hNred
  obtain ⟨b₀, rfl⟩ := hredsurj c
  -- the difference lies in the kernel of reduction and has norm zero
  set a' := a - (act b₀ - b₀) with ha'
  have hreda' : red a' = 0 := by
    rw [ha', map_sub, map_sub, hredact, hc, sub_self]
  have hNa' : cyclicNorm act n a' = 0 := by
    rw [ha', cyclicNorm_sub, hN, cyclicNorm_map_sub_self, hactn, sub_self, sub_zero]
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
  have : a = a' + (act b₀ - b₀) := by rw [ha']; abel
  rw [this, hb₁]
  abel

end TauTrack.Unramified

end
