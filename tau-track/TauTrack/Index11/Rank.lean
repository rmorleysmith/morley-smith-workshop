module

public import TauTrack.Index11.Twist
public import TauTrack.S52.Isogeny11
public import TauTrack.LargeImage.TorsionCoeffBridge
public import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# `rank E(K) = rank E(ℚ) + rank E^D(ℚ)` for 11a1, and rank one over `ℚ(√−7)` from below

* `rank_prod_int`, `finrank_prod_int`: ranks of products of abelian groups add (no freeness: rank
  nullity over `ℤ`).
* `finrank_eq_of_ker_two_of_two_mem_range`: a homomorphism whose kernel is killed by 2 and whose
  image contains `2N` preserves the rank.
* `plusMinus`: `E(ℚ) × E^D(ℚ) → E(K)`, `(a, b) ↦ a + ψ⁻¹(b)`. Its kernel is killed by 2
  (`two_nsmul_eq_zero_of_plusMinus`) and its image contains `2E(K)`
  (`exists_plusMinus_eq_two_nsmul`, from `2P = (P + σP) + (P − σP)`).
* `finrank_curveK_eq`: **`rank E(K) = rank E(ℚ) + rank E^D(ℚ)`**.
* `exists_algEquiv_apply_eq_neg`: if `D` is not a square in `ℚ`, some automorphism of `K` sends
  `t` to `−t`.
* `finrank_curveK_neg7`: **for `K = ℚ(√−7)`, `rank E(K) = rank E^{(−7)}(ℚ) ≥ 1`**, with
  `rank E(ℚ) = 0` (S52 `finrank_point_curve11a2`) and S48's point `(36, 484)` of infinite order.

The upper bound `rank E^{(−7)}(ℚ) ≤ 1` is not here (`docs/CS-K3-INDEX-11.md` §4, item 1).

S79 stage K3, lane A.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.WorkedExamples TauTrack.S48 Module

namespace TauTrack.Index11

/-! ### Two rank lemmas over `ℤ` -/

universe u v

/-- The rank of a product of abelian groups is the sum of the ranks (no freeness needed: rank
nullity for the second projection). -/
theorem rank_prod_int (M N : Type u) [AddCommGroup M] [AddCommGroup N] :
    Module.rank ℤ (M × N) = Module.rank ℤ M + Module.rank ℤ N := by
  have h := LinearMap.rank_range_add_rank_ker (LinearMap.snd ℤ M N)
  rw [Submodule.range_snd, rank_top, LinearMap.ker_snd,
    rank_range_of_injective _ LinearMap.inl_injective] at h
  rw [← h, add_comm]

/-- A homomorphism of abelian groups whose kernel is killed by `2` and whose image contains every
double has domain and target of the same rank. -/
theorem finrank_eq_of_ker_two_of_two_mem_range {M : Type u} {N : Type v} [AddCommGroup M]
    [AddCommGroup N] (f : M →+ N) (hker : ∀ x, f x = 0 → 2 • x = 0)
    (hrange : ∀ y, ∃ x, f x = 2 • y) : finrank ℤ M = finrank ℤ N := by
  set F := f.toIntLinearMap
  have h1 := LinearMap.lift_rank_range_add_rank_ker F
  have hk : Module.rank ℤ (LinearMap.ker F) = 0 := by
    refine rank_eq_zero_iff.mpr fun x ↦ ⟨2, two_ne_zero, ?_⟩
    apply Subtype.ext
    simpa [two_smul, two_nsmul] using hker x x.2
  have h2 := Submodule.rank_quotient_add_rank (LinearMap.range F)
  have hq : Module.rank ℤ (N ⧸ LinearMap.range F) = 0 := by
    refine rank_eq_zero_iff.mpr fun y ↦ ⟨2, two_ne_zero, ?_⟩
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      obtain ⟨x, hx⟩ := hrange y
      exact ⟨x, by simpa [F, two_smul, two_nsmul] using hx⟩
  rw [hk, Cardinal.lift_zero, add_zero] at h1
  rw [hq, zero_add] at h2
  rw [h2] at h1
  rw [finrank, finrank, ← Cardinal.toNat_lift.{v} (Module.rank ℤ M),
    ← Cardinal.toNat_lift.{u} (Module.rank ℤ N), h1]

/-- The rank of a product of finitely generated abelian groups, as a `finrank`. -/
theorem finrank_prod_int (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
    [Module.Finite ℤ N] : finrank ℤ (M × N) = finrank ℤ M + finrank ℤ N := by
  rw [finrank, finrank, finrank, rank_prod_int,
    Cardinal.toNat_add (rank_lt_aleph0 ℤ M) (rank_lt_aleph0 ℤ N)]

/-! ### The decomposition of `E(K)` -/

section Decomposition

variable {K : Type*} [Field K] [Algebra ℚ K] [CharZero K] [DecidableEq K]

omit [CharZero K] in
theorem map_bcK (σ : K ≃ₐ[ℚ] K) {W : WeierstrassCurve ℚ} (R : W.toAffine.Point) :
    Affine.Point.map σ.toAlgHom (bcK K W R) = bcK K W R :=
  Affine.Point.map_baseChange _ _

omit [CharZero K] in
theorem bcK_injective (W : WeierstrassCurve ℚ) : Function.Injective (bcK K W) :=
  Affine.Point.map_injective _

variable [Algebra.IsQuadraticExtension ℚ K]

/-- The inverse twist map is anti-equivariant too. -/
theorem map_twistEquiv_symm {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) (σ : K ≃ₐ[ℚ] K)
    (hσt : σ t = -t) (Q : (twistK D K).toAffine.Point) :
    Affine.Point.map σ.toAlgHom ((twistEquiv hD ht).symm Q) =
      -(twistEquiv hD ht).symm (Affine.Point.map σ.toAlgHom Q) := by
  apply (twistEquiv hD ht).injective
  rw [map_neg, AddEquiv.apply_symm_apply]
  have h := map_twistEquiv hD ht σ hσt (Affine.Point.map σ.toAlgHom ((twistEquiv hD ht).symm Q))
  rw [map_map_of_quadratic, AddEquiv.apply_symm_apply] at h
  have h' := congrArg (Affine.Point.map σ.toAlgHom) h
  rwa [map_map_of_quadratic, map_neg] at h'

/-- The map `E(ℚ) × E^D(ℚ) → E(K)`, `(a, b) ↦ a + ψ⁻¹(b)`. -/
noncomputable def plusMinus {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D) :
    (curve11a2.baseChange ℚ).toAffine.Point × ((twistModel D).baseChange ℚ).toAffine.Point →+
      (curveK K).toAffine.Point :=
  (bcK K _).coprod ((twistEquiv hD ht).symm.toAddMonoidHom.comp (bcK K _))

omit [Algebra.IsQuadraticExtension ℚ K] in
theorem plusMinus_apply {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D)
    (x : (curve11a2.baseChange ℚ).toAffine.Point × ((twistModel D).baseChange ℚ).toAffine.Point) :
    plusMinus hD ht x = bcK K _ x.1 + (twistEquiv hD ht).symm (bcK K _ x.2) := rfl

/-- **The kernel of `E(ℚ) × E^D(ℚ) → E(K)` is killed by 2.** -/
theorem two_nsmul_eq_zero_of_plusMinus {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D)
    {σ : K ≃ₐ[ℚ] K} (hσt : σ t = -t)
    (x : (curve11a2.baseChange ℚ).toAffine.Point × ((twistModel D).baseChange ℚ).toAffine.Point)
    (hx : plusMinus hD ht x = 0) : 2 • x = 0 := by
  rw [plusMinus_apply] at hx
  set a := bcK K _ x.1
  set c := (twistEquiv hD ht).symm (bcK K _ x.2) with hc
  have hσc : Affine.Point.map σ.toAlgHom c = -c := by
    rw [hc, map_twistEquiv_symm hD ht σ hσt, map_bcK]
  have hx' := congrArg (Affine.Point.map σ.toAlgHom) hx
  rw [map_add, map_bcK, hσc, map_zero] at hx'
  change a + -c = 0 at hx'
  have ha : 2 • a = 0 := by rw [two_nsmul]; linear_combination (norm := abel_nf) hx + hx'
  have hc2 : 2 • c = 0 := by rw [two_nsmul]; linear_combination (norm := abel_nf) hx - hx'
  refine Prod.ext ?_ ?_
  · apply bcK_injective (K := K)
    rw [Prod.smul_fst, map_nsmul, ha, Prod.fst_zero, map_zero]
  · apply bcK_injective (K := K)
    apply (twistEquiv hD ht).symm.injective
    rw [Prod.smul_snd, map_nsmul, map_nsmul, ← hc, hc2, Prod.snd_zero, map_zero, map_zero]

/-- **The image of `E(ℚ) × E^D(ℚ) → E(K)` contains `2E(K)`**: `2P = (P + σP) + (P − σP)`. -/
theorem exists_plusMinus_eq_two_nsmul {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (hσt : σ t = -t) (P : (curveK K).toAffine.Point) :
    ∃ x, plusMinus hD ht x = 2 • P := by
  obtain ⟨a, ha⟩ := exists_plus hσ P
  obtain ⟨b, hb⟩ := exists_minus hD ht hσ hσt P
  refine ⟨(a, b), ?_⟩
  rw [plusMinus_apply, ha, hb, AddEquiv.symm_apply_apply, two_nsmul]
  abel

/-- **`rank E(K) = rank E(ℚ) + rank E^D(ℚ)`** for 11a1 and its twist by `D`, over a quadratic
extension `K = ℚ(t)`, `t² = D`. -/
theorem finrank_curveK_eq {D : ℤ} (hD : D ≠ 0) {t : K} (ht : t ^ 2 = D)
    {σ : K ≃ₐ[ℚ] K} (hσ : σ ≠ 1) (hσt : σ t = -t) :
    finrank ℤ (curveK K).toAffine.Point =
      finrank ℤ (curve11a2.baseChange ℚ).toAffine.Point +
        finrank ℤ ((twistModel D).baseChange ℚ).toAffine.Point := by
  have := LargeImage.isElliptic_curve11a2
  have := isElliptic_twistModel hD
  rw [← finrank_prod_int]
  exact (finrank_eq_of_ker_two_of_two_mem_range (plusMinus hD ht)
    (two_nsmul_eq_zero_of_plusMinus hD ht hσt) (exists_plusMinus_eq_two_nsmul hD ht hσ hσt)).symm

omit [CharZero K] [DecidableEq K] in
/-- If `t² = D` with `D` not a square in `ℚ`, some automorphism of the quadratic extension `K`
sends `t` to `−t`. -/
theorem exists_algEquiv_apply_eq_neg {D : ℤ} (hD : ¬IsSquare (D : ℚ)) {t : K} (ht : t ^ 2 = D) :
    ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 ∧ σ t = -t := by
  have h2 := Algebra.IsQuadraticExtension.card_algEquiv_eq_two ℚ K
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 := by
    by_contra h
    push Not at h
    have : Nat.card (K ≃ₐ[ℚ] K) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ (h a).trans (h b).symm⟩, ⟨1⟩⟩
    omega
  refine ⟨σ, hσ, ?_⟩
  have hsq : σ t ^ 2 = t ^ 2 := by rw [← map_pow, ht, map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exfalso
    obtain ⟨q, hq⟩ :=
      (Algebra.IsQuadraticExtension.mem_range_algebraMap_iff_apply_eq_self ℚ K hσ).mpr h
    refine hD ⟨q, (algebraMap ℚ K).injective ?_⟩
    rw [map_mul, hq, ← sq, ht, map_intCast]
  · exact h

/-- **`E(K)` for `K = ℚ(√−7)`: its rank is the rank of the twist `E^{(−7)}(ℚ)`, and positive.**
`E(ℚ)` has rank 0 (S52), and `E^{(−7)}(ℚ)` contains S48's point `(36, 484)` of infinite order. -/
theorem finrank_curveK_neg7 {ω : K} (hω : ω ^ 2 = ω - 2) :
    finrank ℤ (curveK K).toAffine.Point =
        finrank ℤ ((twistModel (-7)).baseChange ℚ).toAffine.Point ∧
      0 < finrank ℤ (curveK K).toAffine.Point := by
  have ht : (2 * ω - 1) ^ 2 = ((-7 : ℤ) : K) := by push_cast; linear_combination 4 * hω
  have hD : ¬IsSquare ((-7 : ℤ) : ℚ) := fun h ↦ by
    have := h.nonneg
    norm_num at this
  obtain ⟨σ, hσ, hσt⟩ := exists_algEquiv_apply_eq_neg hD ht
  have h := finrank_curveK_eq (by norm_num) ht hσ hσt
  rw [S52.finrank_point_curve11a2, zero_add] at h
  refine ⟨h, h ▸ ?_⟩
  have := (S48.finrank_heegnerTwist_pos).1
  rwa [heegnerTwist_eq_twistModel] at this

end Decomposition

end TauTrack.Index11
