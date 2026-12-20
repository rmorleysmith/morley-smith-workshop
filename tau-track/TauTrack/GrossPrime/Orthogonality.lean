module

public import TauTrack.GrossPrime.HeckeTheta

/-!
# Orthogonality of the newform to the complement of its eigenline

Let `D : ThetaBrandtData N (Fin n)` be generated theta data at a prime level `N`, `ψ` an integer
eigenline of the Hecke correspondences `t_ℓ = B(ℓ)ᵀ` (Gross coordinates), and `f` the newform
with `T_ℓ f = a_ℓ f`. The generated line certificate (`ThetaBrandt.LineCert`) for the matrices
`eigN ℓ_k a_k = (B(ℓ_k) − a_k)·diag(2w)` says `Σ_k C_k N_k = d (ψ_{a₀}·1 − ψ e_{a₀}ᵀ)`.

* `eq_sum_of_lineCert`: **every `x` with `⟨ψ, x⟩ = 0` is `Σ_k (t_{ℓ_k} − a_k) y_k`**, with
  `y_k = C_kᵀ (2 W x) / (d ψ_{a₀})` explicit (`lineVec`). The certificate that proves the
  eigenline is one-dimensional also exhibits its orthogonal complement as the sum of the images of
  `t_ℓ − a_ℓ`: the two statements are transposes of one matrix identity.
* `petersson_heightForm_eq_zero`: **`⟨f, heightForm L u x⟩ = 0` whenever `⟨ψ, x⟩ = 0`**, for
  every `u`: `T_ℓ` is self-adjoint with `T_ℓ f = a_ℓ f` (`petersson_heckeT0`), and
  `heightForm L u (t_ℓ y) = T_ℓ (heightForm L u y)` (`heckeT0_heightForm`).

This is the step that, at 11 and 37, came from the explicit decompositions
`Brandt11.grossTheta11_eq` and `Brandt37.grossTheta_eq` together with orthogonality to the
Eisenstein series; here it is uniform in the level and needs no other eigenforms.

Classical links (recalled): B. Gross, *Heights and the special values of L-series* (1987),
§§4–5 (the Hecke equivariance of the height pairing); M. Eichler (1955); H. Petersson. No novelty
is claimed.
-/

@[expose] public section

open ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate

namespace TauTrack.GrossPrime

open TauTrack.Siegel TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossZagier.RankinSelbergOne

variable {N : ℕ} [NeZero N] {n r : ℕ}

/-! ## The complement of the eigenline -/

/-- The preimage vectors `y_k = C_kᵀ (2 W x) / (d ψ_{a₀})`. -/
noncomputable def lineVec (D : ThetaBrandtData N (Fin n)) (Cs : Fin r → Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (ψ : Fin n → ℤ) (a₀ : Fin n) (x : Fin n → ℚ) (k : Fin r) : Fin n → ℚ :=
  fun j ↦ (∑ l, (Cs k l j : ℚ) * (2 * D.w l * x l)) / (d * ψ a₀)

omit [NeZero N] in
/-- `(t_ℓ − a) y = (eigN ℓ a)ᵀ y / (2 w)`, entrywise. -/
theorem transpose_mulVec_sub_eq (D : ThetaBrandtData N (Fin n)) (ℓ : ℕ) (a : ℤ)
    (y : Fin n → ℚ) (i : Fin n) :
    ((D.bQ ℓ).transpose.mulVec y - (a : ℚ) • y) i =
      (∑ j, (D.eigN ℓ a j i : ℚ) * y j) / (2 * D.w i) := by
  have hwi := D.w_cast_ne i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, ThetaBrandtData.bQ, ThetaBrandtData.eigN]
  push_cast
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [sub_div, Finset.sum_div]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by field_simp
  · field_simp

omit [NeZero N] in
/-- **The orthogonal complement of the eigenline is `Σ_k (t_{ℓ_k} − a_k)(ℚ^n)`**, from the line
certificate. -/
theorem eq_sum_of_lineCert (D : ThetaBrandtData N (Fin n)) {ℓ : Fin r → ℕ} {a : Fin r → ℤ}
    {Cs : Fin r → Matrix (Fin n) (Fin n) ℤ} {d : ℤ} {ψ : Fin n → ℤ} {a₀ : Fin n} (hd : d ≠ 0)
    (ha : ψ a₀ ≠ 0) (h : LineCert (fun k ↦ D.eigN (ℓ k) (a k)) Cs d ψ a₀) (x : Fin n → ℚ)
    (hx : wpair D.w (fun j ↦ (ψ j : ℚ)) x = 0) :
    x = ∑ k, ((D.bQ (ℓ k)).transpose.mulVec (lineVec D Cs d ψ a₀ x k) -
      (a k : ℚ) • lineVec D Cs d ψ a₀ x k) := by
  set z : Fin n → ℚ := fun l ↦ 2 * D.w l * x l with hz
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have ha' : (ψ a₀ : ℚ) ≠ 0 := by exact_mod_cast ha
  have hψz : ∑ l, (ψ l : ℚ) * z l = 0 := by
    have e : ∑ l, (ψ l : ℚ) * z l = 2 * wpair D.w (fun j ↦ (ψ j : ℚ)) x := by
      simp only [wpair, Finset.mul_sum, hz]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [e, hx, mul_zero]
  have hcert : ∀ l i, ∑ k, ∑ j, (Cs k l j : ℚ) * (D.eigN (ℓ k) (a k) j i : ℚ) =
      d * ((if l = i then (ψ a₀ : ℚ) else 0) - if i = a₀ then (ψ l : ℚ) else 0) := by
    intro l i
    have hq := congrArg (fun t : ℤ ↦ (t : ℚ)) (h l i)
    simp only [Matrix.mul_apply] at hq
    push_cast at hq
    exact hq
  funext i
  have hwi := D.w_cast_ne i
  simp only [Finset.sum_apply]
  simp_rw [transpose_mulVec_sub_eq]
  rw [← Finset.sum_div]
  have hmain : ∑ k, ∑ j, (D.eigN (ℓ k) (a k) j i : ℚ) * lineVec D Cs d ψ a₀ x k j =
      (∑ l, z l * ∑ k, ∑ j, (Cs k l j : ℚ) * (D.eigN (ℓ k) (a k) j i : ℚ)) / (d * ψ a₀) := by
    simp only [lineVec, Finset.mul_sum, Finset.sum_div]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [hz]
    ring
  rw [hmain]
  simp only [hcert]
  have hterm : ∀ l, z l * (d * ((if l = i then (ψ a₀ : ℚ) else 0) - if i = a₀ then (ψ l : ℚ) else 0)) =
      (if l = i then d * ψ a₀ * z i else 0) - (if i = a₀ then (d : ℚ) else 0) * ((ψ l : ℚ) * z l) := by
    intro l
    split_ifs <;> subst_vars <;> ring
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _), ← Finset.mul_sum, hψz, mul_zero, sub_zero, hz]
  field_simp

/-! ## Orthogonality -/

theorem petersson_sum_right {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {κ : Type*}
    (f : CuspForm (Γ.map (mapGL ℝ)) 2) (s : Finset κ)
    (g : κ → ModularForm (Γ.map (mapGL ℝ)) 2) :
    peterssonInnerCosetsMF f (∑ k ∈ s, g k) = ∑ k ∈ s, peterssonInnerCosetsMF f (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, peterssonInnerCosetsMF_add_right, ih]

theorem petersson_sub_right {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (f : CuspForm (Γ.map (mapGL ℝ)) 2) (g h : ModularForm (Γ.map (mapGL ℝ)) 2) :
    peterssonInnerCosetsMF f (g - h) = peterssonInnerCosetsMF f g - peterssonInnerCosetsMF f h := by
  have e : g - h = g + (-1 : ℂ) • h := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e, peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_smul_right]
  ring

/-- **The newform is orthogonal to `heightForm L u x` for `x ⊥ ψ`.** Inputs: the theta relation
`T_ℓ θ_ij = Σ_k B(ℓ)_jk θ_ik` at each `ℓ_k`, the eigen-relations `T_{ℓ_k} f = a_k f`, and the line
certificate for `eigN ℓ_k a_k`. -/
theorem petersson_heightForm_eq_zero (D : ThetaBrandtData N (Fin n)) {ℓ : Fin r → ℕ}
    (hℓ : ∀ k, (ℓ k).Prime) (hℓN : ∀ k, (ℓ k).Coprime N) {a : Fin r → ℤ}
    (hT : ∀ k, HeckeThetaRel D (hℓ k)) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hf : ∀ k, heckeTCuspNat 2 (ℓ k) (_hn := ⟨(hℓ k).ne_zero⟩)
        (CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f) =
      ((a k : ℤ) : ℂ) • CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 N)) f)
    {Cs : Fin r → Matrix (Fin n) (Fin n) ℤ} {d : ℤ} {ψ : Fin n → ℤ} {a₀ : Fin n} (hd : d ≠ 0)
    (ha : ψ a₀ ≠ 0) (hcert : LineCert (fun k ↦ D.eigN (ℓ k) (a k)) Cs d ψ a₀)
    (u x : Fin n → ℚ) (hx : wpair D.w (fun j ↦ (ψ j : ℚ)) x = 0) :
    peterssonInnerCosetsMF f (heightForm D.L u x) = 0 := by
  rw [eq_sum_of_lineCert D hd ha hcert x hx, heightForm_sum_right, petersson_sum_right]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  set y := lineVec D Cs d ψ a₀ x k
  rw [heightForm_sub_right, heightForm_smul_right, ← heckeT0_heightForm D (hℓ k) (hT k),
    petersson_sub_right, petersson_heckeT0 (hℓ k) (hℓN k) f (by simp) (hf k),
    peterssonInnerCosetsMF_smul_right]
  push_cast
  ring

end TauTrack.GrossPrime
