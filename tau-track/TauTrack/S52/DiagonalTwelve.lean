import TauTrack.S52.DiagonalVanishing

/-!
# On the diagonal, a Siegel cusp form of degree 2 and weight 12 is `Δ(τ)` times a function of `τ′`

Step 7(e) proved that a Siegel cusp form of degree 2 and weight `k < 12` vanishes at every
`diag(τ, τ′)`, because each `τ ↦ φ_c(τ, 0)` is a cusp form of level one and weight `k`. At weight
12 that space is the line spanned by `Δ`.

* `fjCoeff_zero_right_mul_discriminant`: `φ_c(τ, 0)·Δ(τ₀) = φ_c(τ₀, 0)·Δ(τ)`.
* `apply_diag_mul_discriminant`: **`F(diag(τ, τ′))·Δ(τ₀) = F(diag(τ₀, τ′))·Δ(τ)`**: on the
  diagonal `F` is `Δ(τ)` times a function of `τ′`.

The symmetric statement `F(diag(τ, τ′)) = c·Δ(τ)Δ(τ′)` needs the symmetry of `F` under exchanging
the two variables, which is not used here. S52 queue row 10(b) (`docs/S52-PROGRESS.md`).
-/

open Matrix Complex UpperHalfPlane ModularForm
open scoped Real MatrixGroups

namespace TauTrack.S52

open TauTrack.Siegel

/-- At weight 12, `φ_c(·, 0)` is a multiple of `Δ`: `φ_c(τ, 0)·Δ(τ₀) = φ_c(τ₀, 0)·Δ(τ)`. -/
theorem fjCoeff_zero_right_mul_discriminant (F : SiegelModularForm (Fin 2) 12) (hF : F.IsCusp)
    (c : ℤ) {τ τ₀ : ℂ} (hτ : 0 < τ.im) (hτ₀ : 0 < τ₀.im) :
    fjCoeff F c τ 0 * CuspForm.discriminant ⟨τ₀, hτ₀⟩ =
      fjCoeff F c τ₀ 0 * CuspForm.discriminant ⟨τ, hτ⟩ := by
  obtain ⟨l, hl⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (fjZeroCusp F hF c)
  have h1 : fjCoeff F c τ 0 = l * CuspForm.discriminant ⟨τ, hτ⟩ :=
    (congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ f ⟨τ, hτ⟩) hl).symm
  have h2 : fjCoeff F c τ₀ 0 = l * CuspForm.discriminant ⟨τ₀, hτ₀⟩ :=
    (congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ f ⟨τ₀, hτ₀⟩) hl).symm
  rw [h1, h2]
  ring

/-- **On the diagonal, a Siegel cusp form of degree 2 and weight 12 is `Δ(τ)` times a function of
`τ′`**: `F(diag(τ, τ′))·Δ(τ₀) = F(diag(τ₀, τ′))·Δ(τ)`. -/
theorem apply_diag_mul_discriminant (F : SiegelModularForm (Fin 2) 12) (hF : F.IsCusp)
    {τ τ₀ τ' : ℂ} (hZ : IsSiegel (!![τ, 0; 0, τ'] : Matrix (Fin 2) (Fin 2) ℂ))
    (hZ₀ : IsSiegel (!![τ₀, 0; 0, τ'] : Matrix (Fin 2) (Fin 2) ℂ)) :
    F ⟨_, hZ⟩ * CuspForm.discriminant ⟨τ₀, im_pos_of_isSiegel_two hZ₀⟩ =
      F ⟨_, hZ₀⟩ * CuspForm.discriminant ⟨τ, im_pos_of_isSiegel_two hZ⟩ := by
  have h := (F.hasSum_fourierJacobi hZ).mul_right
    (CuspForm.discriminant ⟨τ₀, im_pos_of_isSiegel_two hZ₀⟩)
  have h₀ := (F.hasSum_fourierJacobi hZ₀).mul_right
    (CuspForm.discriminant ⟨τ, im_pos_of_isSiegel_two hZ⟩)
  have he : (fun c : ℤ ↦ fjCoeff F c τ 0 * cexp (π * Complex.I * (c * τ')) *
        CuspForm.discriminant ⟨τ₀, im_pos_of_isSiegel_two hZ₀⟩) =
      fun c : ℤ ↦ fjCoeff F c τ₀ 0 * cexp (π * Complex.I * (c * τ')) *
        CuspForm.discriminant ⟨τ, im_pos_of_isSiegel_two hZ⟩ := by
    funext c
    have hc := fjCoeff_zero_right_mul_discriminant F hF c (im_pos_of_isSiegel_two hZ)
      (im_pos_of_isSiegel_two hZ₀)
    linear_combination cexp (π * Complex.I * (c * τ')) * hc
  rw [he] at h
  exact h.unique h₀

end TauTrack.S52
