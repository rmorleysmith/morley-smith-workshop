module

public import Mathlib
public import TauTrack.Siegel.Hamiltonian

/-!
# Noether in genus two: charges of a particle on `ℍ₂`, and the June diagonal

S73 round 3, target 2 (`docs/S73-PLAN.md` §7). Modelling only.

A point `Z = X + iY` of the Siegel upper half-space `ℍ₂` is its complex structure `J_Z` on `ℝ⁴`
(`Siegel/ComplexStructure.lean`: `J_Z² = −1`, `J_Zᵀ Ĵ J_Z = Ĵ`), so `ℍ₂` is the space of complex
structures compatible with the symplectic form, the symmetric space `Sp(4, ℝ)/U(2)` (Siegel 1943). A
particle is a curve `J(t)` with velocity `V(t)`, and its geodesic equation is `V̇ = JV²`
(`IsCSGeodesic`). The classical geodesics through `J₀` are `exp(tη)J₀exp(−tη)` with `ηJ₀ = −J₀η`
(Helgason, *Differential geometry, Lie groups and symmetric spaces*, Ch. IV); `eq_mul_exp` and
`isCSGeodesic_mul_exp` show these are exactly the solutions.

* `charge_const`: **Noether**: the charge `μ = JV` is conserved. It is the moment map of the
  `Sp(4, ℝ)`-action, and it solves the motion: `eq_mul_exp`, `J(t) = J₀ exp(−tμ)`.
* `conj`, `charge_conj`: the action of a unit `g` moves the charge by `μ ↦ gμg⁻¹`.
* `charge_mul_self`, `trace_charge_pow_const`, `trace_conj_pow`: **the two Casimirs**
  `tr μ²` (the energy: `μ² = V²`) and `tr μ⁴` are conserved and invariant under the action.
* `charge_mem_sp`, `charge_eq_hamiltonianField`: when `J(t) ∈ sp(4)` (true for every `J_Z`,
  `complexStructure_mem_sp`), the charge lies in `sp(4)`: it is the quadratic Hamiltonian of the
  symmetric matrix `Ĵμ`, a quaternary quadratic form; the genus-one charge of `NoetherOrbifold` is
  Gauss's binary form.
* `commute_forall_iff`: **parity**: an involution `P` commuting with `J(0)` commutes with `J(t)` for
  all `t` exactly when it commutes with the charge.
* `conj_complexStructure`, `complexStructure_injective`, `commute_Peps_iff`: for
  `ε = diag(1, −1)` and `P_ε = diag(ε, ε)`, `J_Z` commutes with `P_ε` exactly on the June diagonal
  `z = Z₁₂ = 0` (the Humbert surface `H₁`, the zero divisor of `χ₁₀`).
* `stays_on_diagonal_iff`: **a particle through the June diagonal stays on it for all time exactly
  when its transverse charge `μ − P_εμP_ε` vanishes**.
* `isCSGeodesic_flat`, `flat_eq`, `transverseCharge_flat`, `trace_charge_flat_sq`,
  `trace_charge_flat_four`: the June flat `Z(t) = i·diag(e^{at}, e^{bt})` (two decoupled tasks) is a
  geodesic with transverse charge `0` and Casimirs `2(a² + b²)`, `2(a⁴ + b⁴)`.
* `isCSGeodesic_rotated`, `rotated_eq`, `rotated_leaves`, `transverseCharge_rotated_ne_zero`:
  rotated by `R = (1 −1; 1 1)` it starts on the diagonal (`Y(0) = 2`), leaves it at once when
  `a ≠ b`, and so carries transverse charge.

Matrices carry the `ℓ∞`-operator norm, a complete normed algebra, so that `HasDerivAt.mul` and
`hasDerivAt_exp_smul_const` apply. The form of the geodesic equation in Siegel's coordinates,
`Z̈ = −iŻY⁻¹Ż`, is not derived here.
-/

@[expose] public section

open Matrix NormedSpace

namespace TauTrack.SiegelNoether.NoetherGenusTwo

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A geodesic in the space of complex structures: `J² = −1`, `J̇ = V`, `V̇ = JV²`. -/
structure IsCSGeodesic (J V : ℝ → Matrix ι ι ℝ) : Prop where
  sq : ∀ t, J t * J t = -1
  hasDerivAt_J : ∀ t, HasDerivAt J (V t) t
  hasDerivAt_V : ∀ t, HasDerivAt V (J t * V t * V t) t

/-- The Noether charge `μ = JV`. -/
def charge (J V : ℝ → Matrix ι ι ℝ) (t : ℝ) : Matrix ι ι ℝ := J t * V t

namespace IsCSGeodesic

variable {J V : ℝ → Matrix ι ι ℝ}

/-- The velocity is tangent: `VJ = −JV` (differentiate `J² = −1`). -/
theorem anticomm (h : IsCSGeodesic J V) (t : ℝ) : V t * J t = -(J t * V t) := by
  have h1 : HasDerivAt (fun s => J s * J s) (V t * J t + J t * V t) t :=
    (h.hasDerivAt_J t).fun_mul (h.hasDerivAt_J t)
  have hc : (fun s => J s * J s) = fun _ => (-1 : Matrix ι ι ℝ) := funext h.sq
  rw [hc] at h1
  exact eq_neg_of_add_eq_zero_left (h1.unique (hasDerivAt_const t _))

theorem hasDerivAt_charge (h : IsCSGeodesic J V) (t : ℝ) : HasDerivAt (charge J V) 0 t := by
  show HasDerivAt (fun s => J s * V s) 0 t
  refine ((h.hasDerivAt_J t).fun_mul (h.hasDerivAt_V t)).congr_deriv ?_
  rw [← mul_assoc, ← mul_assoc, h.sq t]
  simp

/-- **Noether: the charge is conserved.** -/
theorem charge_const (h : IsCSGeodesic J V) (t : ℝ) : charge J V t = charge J V 0 :=
  is_const_of_deriv_eq_zero (fun s => (h.hasDerivAt_charge s).differentiableAt)
    (fun s => (h.hasDerivAt_charge s).deriv) t 0

/-- The velocity from the charge: `V = J(−μ)`. -/
theorem velocity_eq (h : IsCSGeodesic J V) (t : ℝ) : V t = J t * -charge J V 0 := by
  rw [← h.charge_const t, charge, mul_neg, ← mul_assoc, h.sq t]
  simp

/-- **The charge solves the motion**: `J(t) = J(0) exp(−tμ)`. -/
theorem eq_mul_exp (h : IsCSGeodesic J V) (t : ℝ) :
    J t = J 0 * exp (t • -charge J V 0) := by
  set μ := charge J V 0
  have hd : ∀ s, HasDerivAt (fun s => J s * exp (s • μ)) 0 s := by
    intro s
    refine ((h.hasDerivAt_J s).fun_mul (hasDerivAt_exp_smul_const' μ s)).congr_deriv ?_
    rw [h.velocity_eq s, mul_neg, neg_mul, ← mul_assoc, neg_add_cancel]
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [zero_smul, exp_zero, mul_one] at hc
  have hcomm : Commute (t • μ) (t • -μ) :=
    (((Commute.refl μ).neg_right).smul_left t).smul_right t
  calc J t = J t * exp (t • μ) * exp (t • -μ) := by
        rw [mul_assoc, ← Matrix.exp_add_of_commute _ _ hcomm, smul_neg, add_neg_cancel, exp_zero,
          mul_one]
    _ = J 0 * exp (t • -μ) := by rw [hc]

/-- The action of a unit `g`: `gJg⁻¹` is a geodesic with velocity `gVg⁻¹`. -/
theorem conj (h : IsCSGeodesic J V) {g : Matrix ι ι ℝ} (hg : IsUnit g.det) :
    IsCSGeodesic (fun t => g * J t * g⁻¹) (fun t => g * V t * g⁻¹) where
  sq t := by
    have hgi : g * g⁻¹ = 1 := mul_nonsing_inv g hg
    simp only [mul_assoc, nonsing_inv_mul_cancel_left g _ hg]
    rw [← mul_assoc (J t), h.sq t, neg_one_mul, mul_neg, hgi]
  hasDerivAt_J t := ((h.hasDerivAt_J t).const_mul g).mul_const g⁻¹
  hasDerivAt_V t := by
    refine (((h.hasDerivAt_V t).const_mul g).mul_const g⁻¹).congr_deriv ?_
    simp only [mul_assoc, nonsing_inv_mul_cancel_left g _ hg]

theorem charge_conj {g : Matrix ι ι ℝ} (hg : IsUnit g.det) (t : ℝ) :
    charge (fun t => g * J t * g⁻¹) (fun t => g * V t * g⁻¹) t = g * charge J V t * g⁻¹ := by
  simp only [charge, mul_assoc, nonsing_inv_mul_cancel_left g _ hg]

/-- `μ² = V²`: the quadratic Casimir is the energy. -/
theorem charge_mul_self (h : IsCSGeodesic J V) (t : ℝ) :
    charge J V t * charge J V t = V t * V t := by
  simp only [charge]
  rw [mul_assoc, ← mul_assoc (V t), h.anticomm t, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc,
    h.sq t]
  simp

/-- **The Casimirs `tr μᵏ` are conserved.** -/
theorem trace_charge_pow_const (h : IsCSGeodesic J V) (k : ℕ) (t : ℝ) :
    trace (charge J V t ^ k) = trace (charge J V 0 ^ k) := by
  rw [h.charge_const t]

/-- **Parity.** If `P` commutes with `J(0)` and with the charge, it commutes with `J(t)`. -/
theorem commute_of_charge (h : IsCSGeodesic J V) {P : Matrix ι ι ℝ} (hJ0 : Commute P (J 0))
    (hμ : Commute P (charge J V 0)) (t : ℝ) : Commute P (J t) := by
  rw [h.eq_mul_exp t]
  exact hJ0.mul_right (hμ.neg_right.smul_right t).exp_right

/-- If `P` commutes with `J(t)` for all `t`, it commutes with the velocity. -/
theorem commute_velocity (h : IsCSGeodesic J V) {P : Matrix ι ι ℝ} (hP : ∀ t, Commute P (J t))
    (t : ℝ) : Commute P (V t) := by
  have h1 : HasDerivAt (fun s => P * J s - J s * P) (P * V t - V t * P) t :=
    ((h.hasDerivAt_J t).const_mul P).sub ((h.hasDerivAt_J t).mul_const P)
  have hc : (fun s => P * J s - J s * P) = fun _ => 0 :=
    funext fun s => sub_eq_zero.mpr (hP s).eq
  rw [hc] at h1
  exact sub_eq_zero.mp (h1.unique (hasDerivAt_const t 0))

/-- **A particle keeps the symmetry `P` for all time exactly when its charge does.** -/
theorem commute_forall_iff (h : IsCSGeodesic J V) {P : Matrix ι ι ℝ} (hJ0 : Commute P (J 0)) :
    (∀ t, Commute P (J t)) ↔ Commute P (charge J V 0) :=
  ⟨fun hP => (hP 0).mul_right (h.commute_velocity hP 0),
    fun hμ t => h.commute_of_charge hJ0 hμ t⟩

end IsCSGeodesic

/-- The Casimirs are invariant under the action: `tr (gμg⁻¹)ᵏ = tr μᵏ`. -/
theorem trace_conj_pow {g : Matrix ι ι ℝ} (hg : IsUnit g.det) (μ : Matrix ι ι ℝ) (k : ℕ) :
    trace ((g * μ * g⁻¹) ^ k) = trace (μ ^ k) := by
  have hc : (g * μ * g⁻¹) ^ k = g * μ ^ k * g⁻¹ := by
    induction k with
    | zero => simp [mul_nonsing_inv g hg]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc, nonsing_inv_mul_cancel_left g _ hg]
  rw [hc, trace_mul_comm, ← mul_assoc, nonsing_inv_mul g hg, one_mul]

/-! ## Witnesses: `J₀ exp(tξ)` -/

theorem exp_conj_of_anticomm {J₀ ξ : Matrix ι ι ℝ} (hJ : J₀ * J₀ = -1)
    (hξ : ξ * J₀ = -(J₀ * ξ)) (t : ℝ) : J₀ * exp (t • ξ) = exp (t • -ξ) * J₀ := by
  have hinv : J₀⁻¹ = -J₀ := Matrix.inv_eq_right_inv (by rw [mul_neg, hJ, neg_neg])
  have hu : IsUnit J₀ :=
    ⟨⟨J₀, -J₀, by rw [mul_neg, hJ, neg_neg], by rw [neg_mul, hJ, neg_neg]⟩, rfl⟩
  have h3 : J₀ * ξ * J₀ = ξ := by
    rw [mul_assoc, hξ, mul_neg, ← mul_assoc, hJ, neg_one_mul, neg_neg]
  have hc : J₀ * (t • ξ) * J₀⁻¹ = t • -ξ := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, mul_neg, h3]
  have h := Matrix.exp_conj J₀ (t • ξ) hu
  rw [hc] at h
  rw [h, mul_assoc, hinv, neg_mul, hJ, neg_neg, mul_one]

/-- **Every `J₀ exp(tξ)` with `ξJ₀ = −J₀ξ` is a geodesic**, with charge `−ξ`. -/
theorem isCSGeodesic_mul_exp {J₀ ξ : Matrix ι ι ℝ} (hJ : J₀ * J₀ = -1)
    (hξ : ξ * J₀ = -(J₀ * ξ)) :
    IsCSGeodesic (fun t => J₀ * exp (t • ξ)) (fun t => J₀ * exp (t • ξ) * ξ) := by
  have hsq : ∀ t : ℝ, J₀ * exp (t • ξ) * (J₀ * exp (t • ξ)) = -1 := fun t => by
    have hcomm : Commute (t • -ξ) (t • ξ) :=
      (((Commute.refl ξ).neg_left).smul_left t).smul_right t
    calc J₀ * exp (t • ξ) * (J₀ * exp (t • ξ)) = J₀ * exp (t • ξ) * J₀ * exp (t • ξ) := by
          rw [← mul_assoc]
      _ = exp (t • -ξ) * (J₀ * J₀) * exp (t • ξ) := by
          rw [exp_conj_of_anticomm hJ hξ t, mul_assoc (exp _) J₀ J₀]
      _ = -1 := by
          rw [hJ, mul_neg_one, neg_mul, ← Matrix.exp_add_of_commute _ _ hcomm, smul_neg,
            neg_add_cancel, exp_zero]
  have hanti : ∀ t : ℝ, ξ * (J₀ * exp (t • ξ)) = -(J₀ * exp (t • ξ) * ξ) := fun t => by
    have hce : Commute ξ (exp (t • ξ)) := ((Commute.refl ξ).smul_right t).exp_right
    rw [← mul_assoc, hξ, neg_mul, mul_assoc, hce.eq, ← mul_assoc]
  refine ⟨hsq, fun t => ?_, fun t => ?_⟩
  · refine ((hasDerivAt_exp_smul_const ξ t).const_mul J₀).congr_deriv ?_
    show J₀ * (exp (t • ξ) * ξ) = J₀ * exp (t • ξ) * ξ
    rw [mul_assoc]
  · refine (((hasDerivAt_exp_smul_const ξ t).const_mul J₀).mul_const ξ).congr_deriv ?_
    have alg : ∀ A : Matrix ι ι ℝ, A * A = -1 → ξ * A = -(A * ξ) →
        A * (A * ξ) * (A * ξ) = A * ξ * ξ := by
      intro A h1 h2
      calc A * (A * ξ) * (A * ξ) = (A * A) * (ξ * A) * ξ := by simp only [mul_assoc]
        _ = A * ξ * ξ := by rw [h1, h2]; simp
    show J₀ * (exp (t • ξ) * ξ) * ξ =
      J₀ * exp (t • ξ) * (J₀ * exp (t • ξ) * ξ) * (J₀ * exp (t • ξ) * ξ)
    rw [alg _ (hsq t) (hanti t)]
    simp only [mul_assoc]

theorem charge_mul_exp {J₀ ξ : Matrix ι ι ℝ} (hJ : J₀ * J₀ = -1) (hξ : ξ * J₀ = -(J₀ * ξ))
    (t : ℝ) : charge (fun t => J₀ * exp (t • ξ)) (fun t => J₀ * exp (t • ξ) * ξ) t = -ξ := by
  simp only [charge]
  rw [← mul_assoc, (isCSGeodesic_mul_exp hJ hξ).sq t, neg_one_mul]

end Abstract

/-! ## The charge is a quadratic Hamiltonian -/

section Symplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

open TauTrack.Siegel

/-- The linear condition `MᵀĴ + ĴM = 0` cutting out `sp(2n, ℝ)`. -/
noncomputable def spDefect : Matrix (n ⊕ n) (n ⊕ n) ℝ →ₗ[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℝ where
  toFun M := Mᵀ * Matrix.J n ℝ + Matrix.J n ℝ * M
  map_add' M N := by
    simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' c M := by
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, RingHom.id_apply]

theorem spDefect_eq_zero_iff (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) :
    spDefect M = 0 ↔ M ∈ LieAlgebra.Symplectic.sp n ℝ := by
  rw [mem_sp_iff]
  exact add_eq_zero_iff_eq_neg

namespace IsCSGeodesic

variable {J V : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}

theorem velocity_mem_sp (h : IsCSGeodesic J V)
    (hsp : ∀ t, J t ∈ LieAlgebra.Symplectic.sp n ℝ) (t : ℝ) :
    V t ∈ LieAlgebra.Symplectic.sp n ℝ := by
  let L := LinearMap.toContinuousLinearMap (spDefect (n := n))
  have h1 := L.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt_J t)
  have hc : (⇑L ∘ J) = fun _ => 0 :=
    funext fun s => (spDefect_eq_zero_iff (J s)).mpr (hsp s)
  rw [hc] at h1
  exact (spDefect_eq_zero_iff (V t)).mp (h1.unique (hasDerivAt_const t 0))

/-- **The charge lies in `sp(2n, ℝ)`.** -/
theorem charge_mem_sp (h : IsCSGeodesic J V) (hsp : ∀ t, J t ∈ LieAlgebra.Symplectic.sp n ℝ)
    (t : ℝ) : charge J V t ∈ LieAlgebra.Symplectic.sp n ℝ := by
  have hJ := (mem_sp_iff _).mp (hsp t)
  have hV := (mem_sp_iff _).mp (h.velocity_mem_sp hsp t)
  rw [mem_sp_iff, charge, transpose_mul]
  calc (V t)ᵀ * (J t)ᵀ * Matrix.J n ℝ = (V t)ᵀ * ((J t)ᵀ * Matrix.J n ℝ) := mul_assoc _ _ _
    _ = -((V t)ᵀ * Matrix.J n ℝ * J t) := by rw [hJ, mul_neg, mul_assoc]
    _ = Matrix.J n ℝ * (V t * J t) := by rw [hV, neg_mul, neg_neg, mul_assoc]
    _ = -(Matrix.J n ℝ * (J t * V t)) := by rw [h.anticomm t, mul_neg]

/-- **The charge is the quadratic Hamiltonian of the symmetric matrix `Ĵμ`.** -/
theorem charge_eq_hamiltonianField (h : IsCSGeodesic J V)
    (hsp : ∀ t, J t ∈ LieAlgebra.Symplectic.sp n ℝ) (t : ℝ) :
    charge J V t = hamiltonianField (Matrix.J n ℝ * charge J V t) ∧
      (Matrix.J n ℝ * charge J V t).IsSymm := by
  refine ⟨?_, (mem_sp_iff_isSymm _).mp (h.charge_mem_sp hsp t)⟩
  rw [hamiltonianField, ← mul_assoc, J_squared, neg_one_mul, neg_neg]

end IsCSGeodesic

/-- A complex structure `J_Z` lies in `sp(2n, ℝ)`: `J_Zᵀ Ĵ = −Ĵ J_Z`. -/
theorem complexStructure_mem_sp {X Y : Matrix n n ℝ} (hX : X.IsSymm) (hY : Y.IsSymm)
    (hYu : IsUnit Y.det) : complexStructure X Y ∈ LieAlgebra.Symplectic.sp n ℝ := by
  rw [mem_sp_iff]
  have h1 := transpose_mul_J_mul_complexStructure hX hY hYu
  have h2 := complexStructure_mul_self (X := X) hYu
  calc (complexStructure X Y)ᵀ * Matrix.J n ℝ
      = (complexStructure X Y)ᵀ * Matrix.J n ℝ * (complexStructure X Y * complexStructure X Y) *
          -1 := by rw [h2]; simp
    _ = -(Matrix.J n ℝ * complexStructure X Y) := by
        rw [← mul_assoc, h1]; simp

end Symplectic

/-! ## Siegel coordinates and the June diagonal -/

section Siegel

open TauTrack.Siegel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The `GL(n, ℝ)` part of the action**: `Z ↦ UZUᵀ` conjugates `J_Z` by `diag(U, U⁻ᵀ)`. -/
theorem conj_complexStructure (U X Y : Matrix n n ℝ) (hU : IsUnit U.det) :
    fromBlocks U 0 0 (U⁻¹)ᵀ * complexStructure X Y * fromBlocks U⁻¹ 0 0 Uᵀ =
      complexStructure (U * X * Uᵀ) (U * Y * Uᵀ) := by
  have hinv : (U * Y * Uᵀ)⁻¹ = (U⁻¹)ᵀ * Y⁻¹ * U⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, mul_assoc]
  have h1 : ∀ B : Matrix n n ℝ, U⁻¹ * (U * B) = B := fun B => nonsing_inv_mul_cancel_left U B hU
  have h2 : ∀ B : Matrix n n ℝ, Uᵀ * ((U⁻¹)ᵀ * B) = B := fun B => by
    rw [← mul_assoc, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mul]
  rw [complexStructure, complexStructure, hinv, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, sub_zero, add_zero, zero_add,
    mul_neg, neg_mul, mul_sub, sub_mul, mul_assoc, h1, h2]

/-- `Z ↦ J_Z` is injective: `J_Z` has blocks `Y⁻¹` and `Y⁻¹X`. -/
theorem complexStructure_injective {X Y X' Y' : Matrix n n ℝ} (hY : IsUnit Y.det)
    (hY' : IsUnit Y'.det) (h : complexStructure X Y = complexStructure X' Y') :
    X = X' ∧ Y = Y' := by
  rw [complexStructure, complexStructure] at h
  obtain ⟨-, -, h21, h22⟩ := fromBlocks_inj.mp h
  have hYY : Y = Y' := by
    rw [← Matrix.nonsing_inv_nonsing_inv Y hY, h21, Matrix.nonsing_inv_nonsing_inv Y' hY']
  subst hYY
  refine ⟨?_, rfl⟩
  calc X = Y * (Y⁻¹ * X) := (mul_nonsing_inv_cancel_left Y X hY).symm
    _ = X' := by rw [h22, mul_nonsing_inv_cancel_left Y X' hY]

/-- `ε = diag(1, −1)`, the reflection `z ↦ −z` of `Z = (τ z; z τ′)`. -/
def eps : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]

/-- `P_ε = diag(ε, ε) ∈ Sp(4, ℤ)`, acting on `ℍ₂` by `(τ, z, τ′) ↦ (τ, −z, τ′)`. -/
def Peps : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks eps 0 0 eps

theorem eps_mul_eps : eps * eps = 1 := by
  rw [eps, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem eps_transpose : epsᵀ = eps := diagonal_transpose _

theorem eps_inv : eps⁻¹ = eps := Matrix.inv_eq_right_inv eps_mul_eps

theorem isUnit_det_eps : IsUnit eps.det := isUnit_det_of_right_inverse eps_mul_eps

theorem Peps_mul_Peps : Peps * Peps = 1 := by
  rw [Peps, fromBlocks_multiply, eps_mul_eps]
  simp [fromBlocks_one]

theorem Peps_conj (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    Peps * complexStructure X Y * Peps = complexStructure (eps * X * eps) (eps * Y * eps) := by
  have h := conj_complexStructure eps X Y isUnit_det_eps
  rw [eps_inv, eps_transpose] at h
  exact h

theorem eps_conj_apply (X : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    (eps * X * eps) i j = ![1, -1] i * X i j * ![1, -1] j := by
  simp [eps, diagonal_mul, mul_diagonal]

theorem eps_conj_eq_iff {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.IsSymm) :
    eps * X * eps = X ↔ X 0 1 = 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    rw [eps_conj_apply] at h01
    simp at h01
    linarith
  · intro h
    have h10 : X 1 0 = 0 := by rw [hX.apply 0 1]; exact h
    ext i j
    rw [eps_conj_apply]
    fin_cases i <;> fin_cases j <;> simp [h, h10]

/-- **`J_Z` commutes with `P_ε` exactly on the June diagonal `z = 0`.** -/
theorem commute_Peps_iff {X Y : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.IsSymm) (hY : Y.IsSymm)
    (hYu : IsUnit Y.det) : Commute Peps (complexStructure X Y) ↔ X 0 1 = 0 ∧ Y 0 1 = 0 := by
  have hdet : IsUnit (eps * Y * eps).det := by
    rw [det_mul, det_mul]
    exact (isUnit_det_eps.mul hYu).mul isUnit_det_eps
  rw [← eps_conj_eq_iff hX, ← eps_conj_eq_iff hY]
  constructor
  · intro h
    have h1 : Peps * complexStructure X Y * Peps = complexStructure X Y := by
      rw [h.eq, mul_assoc, Peps_mul_Peps, mul_one]
    rw [Peps_conj] at h1
    exact complexStructure_injective hdet hYu h1
  · rintro ⟨h1, h2⟩
    have h3 : Peps * complexStructure X Y * Peps = complexStructure X Y := by
      rw [Peps_conj, h1, h2]
    show Peps * complexStructure X Y = complexStructure X Y * Peps
    calc Peps * complexStructure X Y = Peps * complexStructure X Y * Peps * Peps := by
          rw [mul_assoc _ Peps Peps, Peps_mul_Peps, mul_one]
      _ = complexStructure X Y * Peps := by rw [h3]

/-- The transverse charge: the part of `μ` odd under `z ↦ −z`. -/
def transverseCharge (μ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  μ - Peps * μ * Peps

theorem transverseCharge_eq_zero_iff (μ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    transverseCharge μ = 0 ↔ Commute Peps μ := by
  rw [transverseCharge, sub_eq_zero]
  constructor
  · intro h
    show Peps * μ = μ * Peps
    conv_rhs => rw [h]
    rw [mul_assoc (Peps * μ), Peps_mul_Peps, mul_one]
  · intro h
    rw [h.eq, mul_assoc, Peps_mul_Peps, mul_one]

/-- **A particle through the June diagonal stays on it for all time exactly when its transverse
charge vanishes.** -/
theorem stays_on_diagonal_iff {X Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {V : ℝ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ}
    (h : IsCSGeodesic (fun t => complexStructure (X t) (Y t)) V)
    (hX : ∀ t, (X t).IsSymm) (hY : ∀ t, (Y t).IsSymm) (hYu : ∀ t, IsUnit (Y t).det)
    (h0 : X 0 0 1 = 0 ∧ Y 0 0 1 = 0) :
    (∀ t, X t 0 1 = 0 ∧ Y t 0 1 = 0) ↔
      transverseCharge (charge (fun t => complexStructure (X t) (Y t)) V 0) = 0 := by
  rw [transverseCharge_eq_zero_iff,
    ← h.commute_forall_iff ((commute_Peps_iff (hX 0) (hY 0) (hYu 0)).mpr h0)]
  exact forall_congr' fun t => (commute_Peps_iff (hX t) (hY t) (hYu t)).symm

/-! ## Examples: the June flat, and a rotation of it -/

/-- `ξ = diag(−a, −b, a, b)`. -/
def xiFlat (a b : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  diagonal (Sum.elim (-![a, b]) ![a, b])

theorem J_mul_J : Matrix.J (Fin 2) ℝ * Matrix.J (Fin 2) ℝ = -1 := J_squared (Fin 2) ℝ

theorem xiFlat_anticomm (a b : ℝ) :
    xiFlat a b * Matrix.J (Fin 2) ℝ = -(Matrix.J (Fin 2) ℝ * xiFlat a b) := by
  rw [xiFlat, ← fromBlocks_diagonal, Matrix.J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_neg]
  simp [diagonal_neg]

/-- **The June flat** `t ↦ J₀ exp(tξ)` is a geodesic. -/
theorem isCSGeodesic_flat (a b : ℝ) :
    IsCSGeodesic (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b))
      (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b) * xiFlat a b) :=
  isCSGeodesic_mul_exp J_mul_J (xiFlat_anticomm a b)

/-- The diagonal imaginary part `Y(t) = diag(e^{at}, e^{bt})`. -/
noncomputable def yFlat (a b t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal fun i => Real.exp (t * ![a, b] i)

theorem yFlat_mul (a b t : ℝ) :
    yFlat a b t * (diagonal fun i => Real.exp (-(t * ![a, b] i))) = 1 := by
  rw [yFlat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem yFlat_inv (a b t : ℝ) :
    (yFlat a b t)⁻¹ = diagonal fun i => Real.exp (-(t * ![a, b] i)) :=
  Matrix.inv_eq_right_inv (yFlat_mul a b t)

/-- **The flat is the June diagonal**: `J₀ exp(tξ) = J_Z` for `Z(t) = i·diag(e^{at}, e^{bt})`. -/
theorem flat_eq (a b t : ℝ) :
    Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b) = complexStructure 0 (yFlat a b t) := by
  have hv : exp (t • Sum.elim (-![a, b]) ![a, b]) =
      Sum.elim (fun i => Real.exp (-(t * ![a, b] i))) (fun i => Real.exp (t * ![a, b] i)) := by
    funext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    rcases i with i | i <;> fin_cases i <;> simp
  have he : exp (t • xiFlat a b) =
      diagonal (exp (t • Sum.elim (-![a, b]) ![a, b])) := by
    rw [xiFlat, ← diagonal_smul, Matrix.exp_diagonal]
  rw [he, hv, ← fromBlocks_diagonal, complexStructure, yFlat_inv, Matrix.J, fromBlocks_multiply]
  simp [yFlat]

theorem commute_Peps_xiFlat (a b : ℝ) : Commute Peps (xiFlat a b) := by
  rw [Peps, eps, fromBlocks_diagonal, xiFlat]
  show diagonal _ * diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem charge_flat (a b t : ℝ) :
    charge (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b))
      (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b) * xiFlat a b) t = -xiFlat a b :=
  charge_mul_exp J_mul_J (xiFlat_anticomm a b) t

/-- The June flat has **no transverse charge**. -/
theorem transverseCharge_flat (a b : ℝ) :
    transverseCharge (charge (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b))
      (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b) * xiFlat a b) 0) = 0 := by
  rw [charge_flat, transverseCharge_eq_zero_iff]
  exact (commute_Peps_xiFlat a b).neg_right

/-- **The quadratic Casimir of the flat**: `tr μ² = 2(a² + b²)`, the energies of the two tasks add. -/
theorem trace_charge_flat_sq (a b t : ℝ) :
    trace (charge (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b))
      (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b) * xiFlat a b) t ^ 2) =
      2 * (a ^ 2 + b ^ 2) := by
  rw [charge_flat, neg_sq, xiFlat, diagonal_pow, trace_diagonal, Fintype.sum_sum_type]
  simp [Fin.sum_univ_two]
  ring

/-- **The quartic Casimir of the flat**: `tr μ⁴ = 2(a⁴ + b⁴)`. -/
theorem trace_charge_flat_four (a b t : ℝ) :
    trace (charge (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b))
      (fun t => Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b) * xiFlat a b) t ^ 4) =
      2 * (a ^ 4 + b ^ 4) := by
  rw [charge_flat, Even.neg_pow ⟨2, rfl⟩, xiFlat, diagonal_pow, trace_diagonal,
    Fintype.sum_sum_type]
  simp [Fin.sum_univ_two]
  ring

/-- The rotation `R = (1 −1; 1 1)`. -/
def rot : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 1]

theorem isUnit_det_rot : IsUnit rot.det := by
  rw [isUnit_iff_ne_zero, rot, det_fin_two_of]
  norm_num

/-- `g = diag(R, R⁻ᵀ) ∈ Sp(4, ℝ)`. -/
noncomputable def gRot : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks rot 0 0 (rot⁻¹)ᵀ

theorem gRot_mul : gRot * fromBlocks rot⁻¹ 0 0 rotᵀ = 1 := by
  rw [gRot, fromBlocks_multiply, ← transpose_mul, mul_nonsing_inv rot isUnit_det_rot,
    transpose_one]
  simp [fromBlocks_one]

theorem gRot_inv : gRot⁻¹ = fromBlocks rot⁻¹ 0 0 rotᵀ := Matrix.inv_eq_right_inv gRot_mul

theorem isUnit_det_gRot : IsUnit gRot.det := isUnit_det_of_right_inverse gRot_mul

/-- The rotated flat is a geodesic. -/
theorem isCSGeodesic_rotated (a b : ℝ) :
    IsCSGeodesic (fun t => gRot * (Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b)) * gRot⁻¹)
      (fun t => gRot * (Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b) * xiFlat a b) * gRot⁻¹) :=
  (isCSGeodesic_flat a b).conj isUnit_det_gRot

/-- The rotated flat in Siegel coordinates: `Z(t) = iR·diag(e^{at}, e^{bt})·Rᵀ`. -/
theorem rotated_eq (a b t : ℝ) :
    gRot * (Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b)) * gRot⁻¹ =
      complexStructure 0 (rot * yFlat a b t * rotᵀ) := by
  rw [flat_eq, gRot_inv, gRot, conj_complexStructure rot 0 _ isUnit_det_rot]
  simp

theorem rotated_offDiag (a b t : ℝ) :
    (rot * yFlat a b t * rotᵀ) 0 1 = Real.exp (t * a) - Real.exp (t * b) := by
  have hy : yFlat a b t = !![Real.exp (t * a), 0; 0, Real.exp (t * b)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [yFlat]
  have hR : rotᵀ = !![1, 1; -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]
  rw [hy, hR, rot, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp
  ring

/-- **The rotated particle starts on the June diagonal** (`Y(0) = 2`) **and leaves it at once**
when `a ≠ b`. -/
theorem rotated_leaves {a b : ℝ} (hab : a ≠ b) {t : ℝ} (ht : t ≠ 0) :
    (rot * yFlat a b t * rotᵀ) 0 1 ≠ 0 := by
  rw [rotated_offDiag, sub_ne_zero, Ne, Real.exp_eq_exp]
  intro h
  exact hab (mul_left_cancel₀ ht h)

theorem rotated_start (a b : ℝ) : (rot * yFlat a b 0 * rotᵀ) 0 1 = 0 := by
  rw [rotated_offDiag]
  simp

/-- **The rotated particle carries transverse charge** (`a ≠ b`): by `stays_on_diagonal_iff`, since
it leaves the diagonal. -/
theorem transverseCharge_rotated_ne_zero {a b : ℝ} (hab : a ≠ b) :
    transverseCharge
      (charge (fun t => gRot * (Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b)) * gRot⁻¹)
        (fun t => gRot * (Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b) * xiFlat a b) * gRot⁻¹)
        0) ≠ 0 := by
  have hfun : (fun t => gRot * (Matrix.J (Fin 2) ℝ * exp (t • xiFlat a b)) * gRot⁻¹) =
      fun t => complexStructure ((fun _ : ℝ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) t)
        ((fun t => rot * yFlat a b t * rotᵀ) t) :=
    funext fun t => rotated_eq a b t
  have hg := isCSGeodesic_rotated a b
  rw [hfun] at hg ⊢
  have hYs : ∀ t, (rot * yFlat a b t * rotᵀ).IsSymm := fun t => by
    show (rot * yFlat a b t * rotᵀ)ᵀ = rot * yFlat a b t * rotᵀ
    rw [transpose_mul, transpose_mul, transpose_transpose, yFlat, diagonal_transpose, mul_assoc]
  have hYu : ∀ t, IsUnit (rot * yFlat a b t * rotᵀ).det := fun t => by
    rw [det_mul, det_mul, det_transpose]
    exact (isUnit_det_rot.mul (isUnit_det_of_right_inverse (yFlat_mul a b t))).mul isUnit_det_rot
  intro h0
  have h1 := (stays_on_diagonal_iff (X := fun _ => 0) (Y := fun t => rot * yFlat a b t * rotᵀ) hg
    (fun _ => isSymm_zero) hYs hYu ⟨rfl, rotated_start a b⟩).mpr h0 1
  exact rotated_leaves hab one_ne_zero h1.2

end Siegel

end TauTrack.SiegelNoether.NoetherGenusTwo
