module

public import TauTrack.RankinSelberg.Trace
public import TauTrack.RankinSelberg.Residue
public import TauTrack.LevelEleven.Basic
import Mathlib.Tactic

/-!
# Rankin–Selberg at level 11

For `f = η(z)²η(11z)² = ∑ aₙqⁿ` (the newform of `Γ₀(11)`, curve 11a), the trace weight of
`Trace.lean` is

`G(z) = y² (|f(z)|² + (1/121) ∑_{j < 11} |f((z + j)/11)|²)`   (`traceWeight_eta11Form`),

from the coset representatives `1`, `T^{−j}S` of `Γ₀(11)` (`bijective_rep11`) and the Fricke
relation `f(−1/z) = −(z²/11) f(z/11)` (`eta11_S_smul`). The eleven maps `z ↦ (z + j)/11` tile the
strip, so the second part contributes `11^σ` times the first (`lintegral_strip_traceWeight`).

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg at level 11).
-/

@[expose] public section

open Complex MeasureTheory Set ModularGroup Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti
open scoped ENNReal MatrixGroups ModularForm Real

namespace TauTrack.RankinSelberg

/-! ## Coset representatives of `Γ₀(11)` -/

theorem neg_one_mem_Gamma0 (N : ℕ) : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp

/-- `−I ∈ Γ₀(N)`, so adjoining `±I` changes nothing. -/
theorem withCenter_Gamma0 (N : ℕ) : (Gamma0 N).withCenter = Gamma0 N := by
  ext γ
  rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
  constructor
  · rintro ⟨γ', hγ', rfl | rfl⟩
    · exact hγ'
    · have h : -γ' = (-1) * γ' := by ext i j; simp
      rw [h]
      exact Subgroup.mul_mem _ (neg_one_mem_Gamma0 N) hγ'
  · intro h
    exact ⟨γ, h, Or.inl rfl⟩

/-- The representatives `1` and `T^{−j}S`, `j < 11`, of `SL(2, ℤ)/Γ₀(11)`. -/
noncomputable def rep11 : Option (Fin 11) → SL(2, ℤ)
  | none => 1
  | some j => T ^ (-(j : ℤ)) * S

theorem TS_inv_mul_TS_10 (i j : ℤ) : ((T ^ (-i) * S)⁻¹ * (T ^ (-j) * S)) 1 0 = j - i := by
  simp [Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  ring

theorem TS_10 (j : ℤ) : (T ^ (-j) * S) 1 0 = 1 := by
  simp [ModularGroup.coe_T_zpow, ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]

theorem TS_inv_10 (j : ℤ) : ((T ^ (-j) * S)⁻¹) 1 0 = -1 := by
  simp [Matrix.SpecialLinearGroup.coe_inv, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]

theorem injective_rep11 :
    Function.Injective fun i ↦ (QuotientGroup.mk (rep11 i) : SL(2, ℤ) ⧸ (Gamma0 11).withCenter) := by
  intro a b hab
  simp only [QuotientGroup.eq, withCenter_Gamma0, Gamma0_mem] at hab
  rcases a with _ | i <;> rcases b with _ | j
  · rfl
  · simp only [rep11, inv_one, one_mul] at hab
    rw [TS_10] at hab
    exact absurd hab (by decide)
  · simp only [rep11, mul_one] at hab
    rw [TS_inv_10] at hab
    exact absurd hab (by decide)
  · simp only [rep11] at hab
    rw [TS_inv_mul_TS_10, ZMod.intCast_zmod_eq_zero_iff_dvd] at hab
    have hi := i.isLt
    have hj := j.isLt
    have : ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hab (by omega)
    congr 1
    exact Fin.ext (by omega)

theorem card_quotient_Gamma0_eleven :
    Nat.card (SL(2, ℤ) ⧸ (Gamma0 11).withCenter) = 12 := by
  rw [withCenter_Gamma0, ← Subgroup.index_eq_card, Gamma0_prime_index 11 (by norm_num)]

/-- **The twelve representatives**: `1` and `T^{−j}S`, `j < 11`. -/
theorem bijective_rep11 :
    Function.Bijective fun i ↦ (QuotientGroup.mk (rep11 i) : SL(2, ℤ) ⧸ (Gamma0 11).withCenter) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨injective_rep11, ?_⟩
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, card_quotient_Gamma0_eleven]
  simp

/-! ## The Fricke relation -/

/-- `η(−1/u)² = −iu η(u)²`, on `ℍ`. -/
theorem etaSq_S_smul (u : ℍ) : etaSq (S • u) = -I * u * etaSq u := by
  rw [modular_S_smul]
  change ModularForm.eta ((-(u : ℂ))⁻¹) ^ 2 = -I * u * ModularForm.eta u ^ 2
  rw [show (-(u : ℂ))⁻¹ = -1 / u by field_simp,
    TauCeti.ModularForm.eta_neg_one_div_sq u.im_pos]

/-- `w ↦ w/11` on `ℍ`, as the action of `diag(11, 1)⁻¹`. -/
noncomputable def div11 (w : ℍ) : ℍ := (scaleGL 11)⁻¹ • w

theorem coe_div11 (w : ℍ) : (div11 w : ℂ) = w / 11 := by
  have h := coe_scaleGL_smul (d := 11) (div11 w)
  rw [div11, smul_inv_smul] at h
  rw [div11]
  conv_rhs => rw [h]
  push_cast
  ring

theorem im_div11 (w : ℍ) : (div11 w).im = w.im / 11 := by
  change (div11 w : ℂ).im = (w : ℂ).im / 11
  rw [coe_div11]
  simp

theorem re_div11 (w : ℍ) : (div11 w).re = w.re / 11 := by
  change (div11 w : ℂ).re = (w : ℂ).re / 11
  rw [coe_div11]
  simp

theorem scaleGL_smul_S_smul (w : ℍ) : scaleGL 11 • (S • w) = S • div11 w := by
  apply UpperHalfPlane.ext
  simp only [coe_scaleGL_smul, modular_S_smul, UpperHalfPlane.coe_mk]
  rw [coe_div11]
  have := w.ne_zero
  push_cast
  field_simp

theorem scaleGL_smul_div11 (w : ℍ) : scaleGL 11 • div11 w = w := smul_inv_smul _ _

/-- **The Fricke relation** for `f = η(z)²η(11z)²`: `f(−1/w) = −(w²/11) f(w/11)`. -/
theorem eta11_S_smul (w : ℍ) : eta11 (S • w) = -((w : ℂ) ^ 2 / 11) * eta11 (div11 w) := by
  rw [eta11, eta11, scaleGL_smul_S_smul, scaleGL_smul_div11, etaSq_S_smul, etaSq_S_smul,
    coe_div11]
  linear_combination ((w : ℂ) ^ 2 / 11 * etaSq w * etaSq (div11 w)) * Complex.I_sq

theorem S_inv_smul (w : ℍ) : S⁻¹ • w = S • w := by
  have h : (S⁻¹ : SL(2, ℤ)) = -S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S]
  rw [h, SL_neg_smul]

theorem denom_S_inv (w : ℍ) : denom (S⁻¹ : SL(2, ℤ)) w = -w := by
  rw [ModularGroup.denom_apply]
  simp [ModularGroup.coe_S]

/-- `f ∣[2] S⁻¹ = −(1/11) f(·/11)`: the expansion of `f` at the cusp `0`. -/
theorem eta11Form_slash_S_inv (w : ℍ) :
    (⇑eta11Form ∣[(2 : ℤ)] S⁻¹) w = -(1 / 11) * eta11Form (div11 w) := by
  rw [ModularForm.SL_slash_apply, S_inv_smul, denom_S_inv]
  change eta11 (S • w) * _ = -(1 / 11) * eta11 (div11 w)
  rw [eta11_S_smul]
  have := w.ne_zero
  rw [zpow_neg, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp

/-- The point `(z + j)/11`. -/
noncomputable def shrinkPt (j : Fin 11) (z : ℍ) : ℍ := div11 (((j : ℕ) : ℝ) +ᵥ z)

theorem im_shrinkPt (j : Fin 11) (z : ℍ) : (shrinkPt j z).im = z.im / 11 := by
  rw [shrinkPt, im_div11, vadd_im]

theorem re_shrinkPt (j : Fin 11) (z : ℍ) : (shrinkPt j z).re = (z.re + j) / 11 := by
  rw [shrinkPt, re_div11, vadd_re]
  ring

theorem eta11Form_slash_rep11_some (j : Fin 11) (z : ℍ) :
    (⇑eta11Form ∣[(2 : ℤ)] (rep11 (some j))⁻¹) z = -(1 / 11) * eta11Form (shrinkPt j z) := by
  have hd : denom (T ^ ((j : ℕ) : ℤ) : SL(2, ℤ)) z = 1 := by
    simp only [ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
    simp
  rw [rep11, mul_inv_rev, ← zpow_neg, neg_neg, SlashAction.slash_mul, ModularForm.SL_slash_apply,
    eta11Form_slash_S_inv, modular_T_zpow_smul, hd, one_zpow, mul_one, shrinkPt,
    Int.cast_natCast]

/-- **The trace weight of `η(z)²η(11z)²`**:
`G(z) = |f(z)|²y² + ∑_{j<11} |f((z + j)/11)|² y²/121`. -/
theorem traceWeight_eta11Form (z : ℍ) :
    traceWeight (Γ := Gamma0 11) eta11Form z =
      ‖eta11Form z‖ ^ 2 * z.im ^ (2 : ℤ) +
        ∑ j : Fin 11, ‖eta11Form (shrinkPt j z)‖ ^ 2 / 121 * z.im ^ (2 : ℤ) := by
  rw [traceWeight_eq_sum _ rep11 bijective_rep11, Fintype.sum_option]
  congr 1
  · simp [rep11]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eta11Form_slash_rep11_some, norm_mul, norm_neg, mul_pow]
    have h : ‖(1 / 11 : ℂ)‖ ^ 2 = 1 / 121 := by norm_num
    rw [h]
    ring

end TauTrack.RankinSelberg
