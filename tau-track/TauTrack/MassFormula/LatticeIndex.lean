module

public import TauTrack.TernarySplit.BrandtQuatUnits

/-!
# Indices of quaternion lattices and Gram determinants

For lattices `latt b = ⊕ ℤ bᵣ` of a quaternion algebra `B = ℍ[ℚ, c₁, 0, c₃]` (`QuatZ.latt`):

* `index_range_mulVecLin`: the image of an integer matrix `M` with `det M ≠ 0` on `ℤⁿ` has index
  `|det M|` (Mathlib's `Submodule.natAbs_det_equiv`);
* `relIndex_latt`: if `b'ᵣ = Σₛ Cᵣₛ bₛ` with `C` an integer matrix of nonzero determinant and the
  coordinates on `b` are unique, then `[latt b : latt b'] = |det C|`;
* `gramOf_comb`: `gramOf b' = C · gramOf b · Cᵀ` (`gramOf` is the Gram matrix of the polar form
  `re (x ȳ)`, `TernarySplit/Algebra.lean`);
* `relIndex_sq_mul_det`: **`[latt b : latt b']² · det gramOf b = det gramOf b'`** for
  `latt b' ≤ latt b` (the discriminant of a sublattice);
* `latt_mul_right`, `gramOf_mul_right`: right multiplication by `α` sends `latt b` to
  `latt (b · α)` and multiplies the polar form by `nrd α`;
* `det_gramOf_glue`: for a `QuatGlue` (`General.lean`) of level `q` and norm `n`,
  `det gramOf b = (n/2)⁴ q²`;
* `relIndex_rmul_glue`: **for two `QuatGlue`s `Q₀`, `Q` of the same level and `α ≠ 0` with
  `(latt Q.b) α ⊆ latt Q₀.b`, the index is `(nrd α · n(Q)/n(Q₀))²`.** With `Q₀` the order `O` and
  `Q` a left `O`-ideal `I`, this is `[O : I α] = (nrd(I) nrd(α))²`: the reduced norm of the integral
  ideal `I α` is `nrd(I) nrd(α)`.

Classical (recalled): the discriminant of a sublattice is the index squared times the discriminant;
for quaternion ideals, `[O : I]` = `nrd(I)²` (Voight, *Quaternion Algebras*, §16.4). No novelty is
claimed.
-/

@[expose] public section

open Quaternion Matrix

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.Siegel.LatticeCholesky TauTrack.GrossZagier TauTrack.TernarySplit
open TauTrack.TernarySplit.QuatZ TauTrack.TernarySplit.General
open TauTrack.GrossZagier.QuaternionBrandtSystem

/-! ## Indices of images of integer matrices -/

/-- **The image of an integer matrix of nonzero determinant has index `|det|`.** -/
theorem index_range_mulVecLin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (h : M.det ≠ 0) :
    (M.mulVecLin.toAddMonoidHom).range.index = M.det.natAbs := by
  have hinj : Function.Injective (M *ᵥ ·) := by
    intro x y hxy
    have h1 : M.adjugate *ᵥ (M *ᵥ x) = M.adjugate *ᵥ (M *ᵥ y) := by
      simp only at hxy
      rw [hxy]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    funext i
    have := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ h this
  set H := (M.mulVecLin.toAddMonoidHom).range
  have hmem : ∀ w, M *ᵥ w ∈ H.toIntSubmodule := fun w ↦ ⟨w, rfl⟩
  let e : (Fin n → ℤ) ≃+ H.toIntSubmodule :=
    AddEquiv.ofBijective
      (AddMonoidHom.mk' (fun w ↦ (⟨M *ᵥ w, hmem w⟩ : H.toIntSubmodule))
        fun w w' ↦ by ext; simp [Matrix.mulVec_add])
      ⟨fun w w' h ↦ hinj (congrArg Subtype.val h), fun ⟨v, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩
  have hdet := Submodule.natAbs_det_equiv H.toIntSubmodule e
  have hlin : H.toIntSubmodule.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → ℤ) →+ _) =
      Matrix.toLin' M := by
    ext w i
    rfl
  rw [hlin, LinearMap.det_toLin'] at hdet
  rw [hdet]
  rfl

variable {c₁ c₃ : ℚ}

/-! ## Sublattices -/

/-- `ofCoord b' x = ofCoord b (Cᵀ x)` when `b'ᵣ = ofCoord b (Cᵣ)`. -/
theorem ofCoord_comb {b b' : Fin 4 → ℍ[ℚ, c₁, 0, c₃]} {C : Matrix (Fin 4) (Fin 4) ℤ}
    (hC : ∀ r, b' r = ofCoord b (C r)) (x : Fin 4 → ℤ) :
    ofCoord b' x = ofCoord b (Cᵀ *ᵥ x) := by
  simp only [ofCoord, hC, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four,
    Int.cast_add, Int.cast_mul, add_smul, mul_smul, smul_add]
  module

/-- **`[latt b : latt b'] = |det C|`** for `b'ᵣ = Σₛ Cᵣₛ bₛ`, `det C ≠ 0`. -/
theorem relIndex_latt {b b' : Fin 4 → ℍ[ℚ, c₁, 0, c₃]} (hinj : Function.Injective (ofCoord b))
    {C : Matrix (Fin 4) (Fin 4) ℤ} (hC : ∀ r, b' r = ofCoord b (C r)) (hdet : C.det ≠ 0) :
    (latt b').relIndex (latt b) = C.det.natAbs := by
  let f : (Fin 4 → ℤ) →+ latt b :=
    { toFun := fun x ↦ ⟨ofCoord b x, x, rfl⟩
      map_zero' := Subtype.ext (ofCoord_zero b)
      map_add' := fun x y ↦ Subtype.ext (ofCoord_add b x y) }
  have hf : Function.Injective f := fun x y h ↦ hinj (congrArg Subtype.val h)
  have hfs : Function.Surjective f := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have heq : (latt b').addSubgroupOf (latt b) =
      ((Cᵀ).mulVecLin.toAddMonoidHom).range.map f := by
    ext ⟨y, hy⟩
    simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Cᵀ *ᵥ x, ⟨x, rfl⟩, Subtype.ext (ofCoord_comb hC x).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, hz⟩
      refine ⟨x, ?_⟩
      have := congrArg Subtype.val hz
      simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
      rw [ofCoord_comb hC x]
      exact this
  rw [AddSubgroup.relIndex, heq, AddSubgroup.index_map_of_bijective ⟨hf, hfs⟩,
    index_range_mulVecLin (by rwa [Matrix.det_transpose]), Matrix.det_transpose]

/-! ## Gram matrices -/

/-- The polar form in components. -/
theorem qpolar_eq (x y : ℍ[ℚ, c₁, 0, c₃]) :
    qpolar x y = x.re * y.re - c₁ * x.imI * y.imI - c₃ * x.imJ * y.imJ +
      c₁ * c₃ * x.imK * y.imK := by
  simp [qpolar, QuaternionAlgebra.re_mul]
  ring

theorem qpolar_ofCoord (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (x y : Fin 4 → ℤ) :
    qpolar (ofCoord b x) (ofCoord b y) = ∑ s, ∑ t, (x s : ℚ) * y t * qpolar (b s) (b t) := by
  simp only [qpolar_eq, ofCoord, Fin.sum_univ_four, QuaternionAlgebra.re_add,
    QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
    QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul]
  ring

/-- **Change of basis**: `gramOf b' = C · gramOf b · Cᵀ`. -/
theorem gramOf_comb {b b' : Fin 4 → ℍ[ℚ, c₁, 0, c₃]} {C : Matrix (Fin 4) (Fin 4) ℤ}
    (hC : ∀ r, b' r = ofCoord b (C r)) :
    gramOf b' = C.map (Int.cast : ℤ → ℚ) * gramOf b * (C.map (Int.cast : ℤ → ℚ))ᵀ := by
  ext i j
  simp only [gramOf, Matrix.of_apply, hC, qpolar_ofCoord, Matrix.mul_apply, Matrix.map_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

theorem det_gramOf_comb {b b' : Fin 4 → ℍ[ℚ, c₁, 0, c₃]} {C : Matrix (Fin 4) (Fin 4) ℤ}
    (hC : ∀ r, b' r = ofCoord b (C r)) :
    (gramOf b').det = ((C.det : ℤ) : ℚ) ^ 2 * (gramOf b).det := by
  rw [gramOf_comb hC, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have : (C.map (Int.cast : ℤ → ℚ)).det = ((C.det : ℤ) : ℚ) := by
    rw [← Int.cast_det]
  rw [this]
  ring

/-- **The discriminant of a sublattice**: `[latt b : latt b']² · det gramOf b = det gramOf b'`. -/
theorem relIndex_sq_mul_det {b b' : Fin 4 → ℍ[ℚ, c₁, 0, c₃]}
    (hinj : Function.Injective (ofCoord b)) (hle : latt b' ≤ latt b)
    (hdet' : (gramOf b').det ≠ 0) :
    (((latt b').relIndex (latt b) : ℕ) : ℚ) ^ 2 * (gramOf b).det = (gramOf b').det := by
  choose C₀ hC using fun r ↦ hle (basis_mem_latt b' r)
  set C : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of C₀
  have hC' : ∀ r, b' r = ofCoord b (C r) := fun r ↦ (hC r).symm
  have hd := det_gramOf_comb hC'
  have hCdet : C.det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hd
    exact hdet' (by rw [hd]; ring)
  rw [relIndex_latt hinj hC' hCdet, hd]
  congr 1
  have h2 : ((C.det.natAbs : ℤ)) ^ 2 = C.det ^ 2 := Int.natAbs_sq C.det
  have h3 : (((C.det.natAbs : ℕ) : ℤ) : ℚ) ^ 2 = ((C.det : ℤ) : ℚ) ^ 2 := by
    rw [← Int.cast_pow, ← Int.cast_pow, h2]
  rw [Int.cast_natCast] at h3
  exact h3

/-! ## Right translates -/

/-- `latt (b · α) = (latt b) α`. -/
theorem latt_mul_right (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (α : ℍ[ℚ, c₁, 0, c₃]) :
    latt (fun r ↦ b r * α) = (latt b).map (AddMonoidHom.mulRight α) := by
  ext y
  simp only [AddSubgroup.mem_map, AddMonoidHom.coe_mulRight]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨ofCoord b x, ⟨x, rfl⟩, ?_⟩
    simp only [ofCoord, Finset.sum_mul, smul_mul_assoc]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨x, ?_⟩
    simp only [ofCoord, Finset.sum_mul, smul_mul_assoc]

theorem qpolar_mul_right (x y α : ℍ[ℚ, c₁, 0, c₃]) :
    qpolar (x * α) (y * α) = qnrd α * qpolar x y := by
  simp [qpolar_eq, qnrd]
  ring

/-- Right multiplication by `α` multiplies the polar form by `nrd α`. -/
theorem gramOf_mul_right (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (α : ℍ[ℚ, c₁, 0, c₃]) :
    gramOf (fun r ↦ b r * α) = qnrd α • gramOf b := by
  ext i j
  simp [gramOf, qpolar_mul_right]

theorem det_gramOf_mul_right (b : Fin 4 → ℍ[ℚ, c₁, 0, c₃]) (α : ℍ[ℚ, c₁, 0, c₃]) :
    (gramOf (fun r ↦ b r * α)).det = qnrd α ^ 4 * (gramOf b).det := by
  rw [gramOf_mul_right, Matrix.det_smul, Fintype.card_fin]

/-! ## Gluings -/

variable {q : ℕ}

/-- The Gram matrix of a gluing: `gramOf b = (n/2) G`. -/
theorem gramOf_glue (Q : QuatGlue q c₁ c₃) :
    gramOf Q.b = (Q.n / 2) • Q.L.G.map (Int.cast : ℤ → ℚ) := by
  ext i j
  have h := Q.gram i j
  simp only [gramOf, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, h]
  have := Q.hn
  field_simp

/-- **`det gramOf b = (n/2)⁴ q²`** for a gluing of level `q`. -/
theorem det_gramOf_glue (Q : QuatGlue q c₁ c₃) :
    (gramOf Q.b).det = (Q.n / 2) ^ 4 * (q : ℚ) ^ 2 := by
  rw [gramOf_glue, Matrix.det_smul, Fintype.card_fin, ← Int.cast_det, Q.L.det]
  push_cast
  ring

/-- **The index of an integral right translate**: for gluings `Q₀`, `Q` of the same level and
`α ≠ 0` with `(latt Q.b) α ⊆ latt Q₀.b`, `[latt Q₀.b : (latt Q.b) α] = (nrd α · n(Q)/n(Q₀))²`. -/
theorem relIndex_rmul_glue (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (Q₀ Q : QuatGlue q c₁ c₃)
    {α : ℍ[ℚ, c₁, 0, c₃]} (hα : α ≠ 0)
    (hle : (latt Q.b).map (AddMonoidHom.mulRight α) ≤ latt Q₀.b) :
    ((((latt Q.b).map (AddMonoidHom.mulRight α)).relIndex (latt Q₀.b) : ℕ) : ℚ) =
      (qnrd α * Q.n / Q₀.n) ^ 2 := by
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast Q.hq.ne_zero
  have hn₀ := Q₀.hn
  have hn := Q.hn
  have hnrd : qnrd α ≠ 0 := by
    intro h
    exact hα ((nrd_eq_zero_iff_of_neg hc₁ hc₃ α).mp h)
  rw [← latt_mul_right] at hle ⊢
  have h := relIndex_sq_mul_det Q₀.ofCoord_injective hle (by
    rw [det_gramOf_mul_right, det_gramOf_glue]
    positivity)
  rw [det_gramOf_mul_right, det_gramOf_glue, det_gramOf_glue] at h
  set x := (((latt (fun r ↦ Q.b r * α)).relIndex (latt Q₀.b) : ℕ) : ℚ) with hx
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hsq : x ^ 2 = ((qnrd α * Q.n / Q₀.n) ^ 2) ^ 2 := by
    have hk : (Q₀.n / 2) ^ 4 * (q : ℚ) ^ 2 ≠ 0 := by positivity
    field_simp at h ⊢
    nlinarith [h]
  exact (pow_left_inj₀ hx0 (sq_nonneg _) two_ne_zero).mp hsq

end TauTrack.MassFormula
