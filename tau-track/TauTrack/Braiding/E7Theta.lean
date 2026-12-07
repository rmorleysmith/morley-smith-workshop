import TauTrack.Braiding.MMSDuality
import TauTrack.RamanujanTau.Basic

/-!
# The `E₈` root line is `η⁷` times the `E₇` characters against the `A₁` thetas (S76 §1ac)

`JacobiFourOne` made `E_{4,1}(τ, z) = θ_{E₈}(τ, zα)` (`α` a root) into a Jacobi form of weight 4
and index 1, and `MMSDuality` made the `(E₇)₁` characters `χ^{E₇}_μ` out of the semion by the
duality `Φ₁`. Here the two meet:

  **`θ_{E₈}(τ, zα) = η(τ)⁷·(χ^{E₇}₀(τ)·θ_{1,0}(τ, z) + χ^{E₇}₁(τ)·θ_{1,1}(τ, z))`**
  (`e8Line_eq_e7`),

the branching `E₈ ⊃ A₁ × E₇` on the root line: the theta components of `E_{4,1}` are `η⁷χ^{E₇}_μ`.

The route stays inside the corpus's index-one theory. `E_{4,1}` is not a cusp form, so its theta
components are taken through `Δ·E_{4,1}`, a cusp form of weight 16 (`deltaLine`, `JacobiMul`):

* its discriminant function `d` has `d(3) = 0` and `d(4) = 1` (`Δ = q + …`, `E_{4,1} = 1 + O(q)`),
  so §1y's `jacobiCusp_sixteen` gives **`d = (E₄φ_{12,1} − E₆φ_{10,1})/12`** on coefficients
  (`deltaLineCoeff_eq`);
* on theta components (`comp_deltaLine`) this is `(E₄h¹² − E₆h¹⁰)/12`, and with
  `h¹⁰₁ = η¹⁸θ_{1,0}`, `h¹⁰₀ = −η¹⁸θ_{1,1}` (§1x), `h¹² = −24ϑ_{19/2}h¹⁰` (§1v) and `η¹⁹` Serre-flat
  of weight `19/2`, it is `η³¹·χ^{E₇}_μ` (`comp_deltaLine_zero`, `comp_deltaLine_one`): the
  numerator of `Φ₁` appears verbatim;
* dividing by `Δ = η²⁴` gives the components `e41Comp μ = η⁷χ^{E₇}_μ` of `E_{4,1}`
  (`e41Comp_zero`, `e41Comp_one`) and the decomposition above.

At `z = 0` this is `E₄ = η⁸(χ^{E₇}₀χ^{A₁}₀ + χ^{E₇}₁χ^{A₁}₁)`, i.e. `MMSDuality.e8Char_eq_coset`
again, now read off the lattice. Classical: the decomposition of the `(E₈)₁` basic
representation under `(A₁)₁ × (E₇)₁` and of `θ_{E₈}` along `A₁ ⊕ E₇ ⊂ E₈` (Kac and Peterson;
Eichler and Zagier for `E_{4,1}`) `[memory]`. The link of ours that reached it: §1y's basis of
`J^cusp_{16,1}` and the duality `Φ₁` of §1ab. No novelty is claimed.
-/

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real Topology MatrixGroups

namespace TauTrack.Braiding.E7Theta

open Siegel Siegel.PlusSpace HeatFourteen SerreHeat HeatIndex SemionTheta SemionMonodromy
  MMSFamily MMSDuality HeatTenTwelve HeatSixteen LatticeJacobi JacobiFourOne JacobiMul

/-! ## `Δ·E_{4,1}` -/

theorem deltaCoef_zero : (qExpansion 1 TauTrack.Δ₁₂).coeff 0 = 0 := by
  rw [TauTrack.coe_Δ₁₂, TauCeti.ModularForm.discriminant_qExpansion_coeff_zero]

theorem deltaCoef_one : (qExpansion 1 TauTrack.Δ₁₂).coeff 1 = 1 := by
  rw [TauTrack.coe_Δ₁₂, discriminant_qExpansion_coeff_one]

section Root

variable {α : E8Space} (hα : α ∈ e8) (h2 : ‖α‖ ^ 2 = 2)

include h2 in
theorem index_one : ‖α‖ ^ 2 = 2 * (1 : ℤ) := by rw [h2]; norm_num

theorem weight_sixteen : (16 : ℤ) = 12 + 4 := by norm_num

/-- **`Δ·E_{4,1}`**, a Jacobi form of weight 16 and index 1. -/
noncomputable def deltaLine : JacobiForm 16 1 :=
  mulForm TauTrack.Δ₁₂ (e8LineJacobi hα (index_one h2)) one_pos weight_sixteen

/-- The `(n, r)` coefficients of `Δ·E_{4,1}`. -/
noncomputable def deltaLineC : ℤ → ℤ → ℂ :=
  mulCoef (fun i ↦ (qExpansion 1 TauTrack.Δ₁₂).coeff i) fun n r ↦ (lineCoef e8 α n r : ℂ)

theorem hasSum_deltaLine : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ deltaLineC (α := α) nr.1 nr.2 *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) ((deltaLine hα h2).toFun τ z) :=
  hasSum_mulForm TauTrack.Δ₁₂ (e8LineJacobi hα (index_one h2)) one_pos weight_sixteen
    (c := fun n r ↦ (lineCoef e8 α n r : ℂ)) (fun _ hτ z ↦ hasSum_e8Line hα hτ z)

/-- **The discriminant function `d` of `Δ·E_{4,1}`**. -/
noncomputable def deltaLineCoeff : ℤ → ℂ := indexOneC (deltaLineC (α := α))

theorem hasSum_jc_deltaLineCoeff : ∀ τ : ℂ, 0 < τ.im → ∀ z : ℂ,
    HasSum (fun nr : ℤ × ℤ ↦ jc (deltaLineCoeff (α := α)) nr.1 nr.2 *
      cexp (2 * π * I * (nr.1 * τ + nr.2 * z))) ((deltaLine hα h2).toFun τ z) := by
  intro τ hτ z
  simpa only [deltaLineCoeff, jc_indexOneC (deltaLine hα h2) (hasSum_deltaLine hα h2)] using
    hasSum_deltaLine hα h2 τ hτ z

include hα h2 in
theorem deltaLineCoeff_nonpos : ∀ N ≤ 0, deltaLineCoeff (α := α) N = 0 := by
  intro N hN
  rcases hN.lt_or_eq with hlt | rfl
  · exact indexOneC_neg (JacobiForm.coef_support (deltaLine hα h2) (hasSum_deltaLine hα h2)) hlt
  · rw [deltaLineCoeff, indexOneC_zero, deltaLineC, mulCoef_zero_zero]
    exact mul_eq_zero_of_left deltaCoef_zero _

include hα h2 in
theorem deltaLineCoeff_mem : deltaLineCoeff (α := α) ∈ jacobiCuspCoeffs 16 := by
  have h := discPart_mem_jacobiCuspCoeffs (deltaLine hα h2) (hasSum_jc_deltaLineCoeff hα h2)
    (deltaLineCoeff_nonpos hα h2)
  have hd : discPart (deltaLineCoeff (α := α)) = deltaLineCoeff (α := α) := by
    funext N
    unfold discPart
    split_ifs with h4
    · rfl
    · exact (discSupported_indexOneC _ N (by omega)).symm
  rwa [hd] at h

include hα h2 in
theorem lineCoef_zero_one : (lineCoef e8 α 0 1 : ℂ) = 0 := by
  by_contra h
  have := sq_le_of_lineCoef_ne_zero isEven_e8 hα (index_one h2) (by exact_mod_cast h)
  norm_num at this

include hα h2 in
/-- `d(3) = 0`: `Δ = q + …` and `E_{4,1}` has no `q⁰ζ¹` term. -/
theorem deltaLineCoeff_three : deltaLineCoeff (α := α) 3 = 0 := by
  have h01 := lineCoef_zero_one hα h2
  simp only [deltaLineCoeff, indexOneC, deltaLineC, mulCoef]
  norm_num [Finset.sum_range_succ, h01, deltaCoef_zero]

include hα in
/-- `d(4) = 1`: the `q¹ζ⁰` coefficient of `Δ·E_{4,1}` is `τ(1)·1`. -/
theorem deltaLineCoeff_four : deltaLineCoeff (α := α) 4 = 1 := by
  have h00 := lineCoef_e8_zero_zero hα
  simp only [deltaLineCoeff, indexOneC, deltaLineC, mulCoef]
  norm_num [Finset.sum_range_succ, h00, deltaCoef_zero, deltaCoef_one]

include hα h2 in
/-- **`Δ·E_{4,1} = (E₄φ_{12,1} − E₆φ_{10,1})/12`** on discriminant functions (§1y's
`jacobiCusp_sixteen` with `d(3) = 0`, `d(4) = 1`). -/
theorem deltaLineCoeff_eq :
    deltaLineCoeff (α := α) = (-(1 / 12) : ℂ) • sixteenA + (1 / 12 : ℂ) • sixteenB := by
  have h := jacobiCusp_sixteen (deltaLineCoeff_mem hα h2)
  rw [deltaLineCoeff_three hα h2, deltaLineCoeff_four hα] at h
  rw [h]
  norm_num

/-! ## The theta components of `Δ·E_{4,1}` -/

include hα h2 in
theorem cusp_deltaLineCoeff :
    ∀ n r : ℤ, 4 * ((1 : ℕ) : ℤ) * n - r ^ 2 ≤ 0 → jc (deltaLineCoeff (α := α)) n r = 0 := by
  intro n r h
  exact deltaLineCoeff_nonpos hα h2 _ (by simpa using h)

/-- **The theta components of `Δ·E_{4,1}`**. -/
noncomputable def compDelta : CompData 1 :=
  CompData.ofJacobi (N := 1) (deltaLine hα h2) (c := fun n r ↦ jc (deltaLineCoeff (α := α)) n r)
    (hasSum_jc_deltaLineCoeff hα h2) (cusp_deltaLineCoeff hα h2) ⟨8, by norm_num⟩

theorem b_compTwelve_disc (μ : ZMod (2 * 1)) (D : ℤ) :
    compTwelve.b μ D =
      if (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 then phiTwelveC0 D else 0 := by
  unfold compTwelve
  exact b_ofJacobi_disc (k := 12) (φ := phiTwelveForm) (c₀ := phiTwelveC0)
    hasSum_jc_phiTwelveC0 cusp_phiTwelveC0 _ μ D

/-- A good residue: `D ≡ −μ² (4)` forces `D ≡ 0, 3 (4)`. -/
theorem mod_four_of_good {μ : ZMod (2 * 1)} {D : ℤ}
    (h : (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0) : D % 4 = 0 ∨ D % 4 = 3 := by
  have hv : μ.val < 2 := ZMod.val_lt μ
  have : μ.val = 0 ∨ μ.val = 1 := by omega
  rcases this with h0 | h1
  · rw [h0] at h; left; simpa using h
  · rw [h1] at h; right; push_cast at h; omega

/-- Shifting by `4i` keeps the residue. -/
theorem good_shift (μ : ZMod (2 * 1)) (D : ℤ) (i : ℕ) :
    (D - ((4 * 1 : ℕ) : ℤ) * i + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) =
      (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) := by
  have e : D - ((4 * 1 : ℕ) : ℤ) * i + (μ.val : ℤ) ^ 2 =
      (D + (μ.val : ℤ) ^ 2) + 4 * ((1 : ℕ) : ℤ) * (-(i : ℤ)) := by push_cast; ring
  rw [e, Int.add_mul_emod_self_left]

/-- `discPart c₀` agrees with `c₀` at a good residue. -/
theorem discPart_of_good {c₀ : ℤ → ℂ} {μ : ZMod (2 * 1)} {D : ℤ}
    (h : (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0) : discPart c₀ D = c₀ D := by
  unfold discPart
  simp only [mod_four_of_good h, ↓reduceIte]

include hα h2 in
/-- **`b^{ΔE}_μ(D) = (Σ e₄(i)b¹²_μ(D − 4i) − Σ e₆(i)b¹⁰_μ(D − 4i))/12`**. -/
theorem b_compDelta (μ : ZMod (2 * 1)) (D : ℤ) :
    (compDelta hα h2).b μ D =
      1 / 12 * ∑ i ∈ Finset.range (D.toNat + 1),
          (qExpansion 1 E₄).coeff i * compTwelve.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) -
        1 / 12 * ∑ i ∈ Finset.range (D.toNat + 1),
          (qExpansion 1 E₆).coeff i * compTen.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) := by
  have hb : (compDelta hα h2).b μ D =
      if (D + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 then deltaLineCoeff (α := α) D
        else 0 := by
    unfold compDelta
    exact b_ofJacobi_disc (hasSum_jc_deltaLineCoeff hα h2) (cusp_deltaLineCoeff hα h2) _ μ D
  rw [hb]
  split_ifs with hg
  · rw [deltaLineCoeff_eq hα h2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sixteenA, sixteenB, jmul]
    have h10 : ∀ i ∈ Finset.range (D.toNat + 1),
        (qExpansion 1 E₆).coeff i * phiTenCoeff (D - 4 * i) =
          (qExpansion 1 E₆).coeff i * compTen.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) := by
      intro i _
      rw [b_compTen_disc, good_shift]
      simp only [hg, ↓reduceIte]
      have hg' : (D - 4 * i + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 := by
        have := good_shift μ D i; push_cast at this ⊢; rw [this]; exact_mod_cast hg
      rw [phiTenCoeff, discPart_of_good hg']
      push_cast; ring_nf
    have h12 : ∀ i ∈ Finset.range (D.toNat + 1),
        (qExpansion 1 E₄).coeff i * phiTwelveCoeff (D - 4 * i) =
          (qExpansion 1 E₄).coeff i * compTwelve.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) := by
      intro i _
      rw [b_compTwelve_disc, good_shift]
      simp only [hg, ↓reduceIte]
      have hg' : (D - 4 * i + (μ.val : ℤ) ^ 2) % (4 * ((1 : ℕ) : ℤ)) = 0 := by
        have := good_shift μ D i; push_cast at this ⊢; rw [this]; exact_mod_cast hg
      rw [phiTwelveCoeff, discPart_of_good hg']
      push_cast; ring_nf
    rw [Finset.sum_congr rfl h10, Finset.sum_congr rfl h12]
    ring
  · have h0 : ∀ i ∈ Finset.range (D.toNat + 1),
        compTen.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) = 0 := by
      intro i _
      rw [b_compTen_disc, good_shift]
      simp only [hg, ↓reduceIte]
    have h0' : ∀ i ∈ Finset.range (D.toNat + 1),
        compTwelve.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) = 0 := by
      intro i _
      rw [b_compTwelve_disc, good_shift]
      simp only [hg, ↓reduceIte]
    have s1 : ∑ i ∈ Finset.range (D.toNat + 1),
        (qExpansion 1 E₄).coeff i * compTwelve.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [h0' i hi, mul_zero]
    have s2 : ∑ i ∈ Finset.range (D.toNat + 1),
        (qExpansion 1 E₆).coeff i * compTen.b μ (D - ((4 * 1 : ℕ) : ℤ) * i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [h0 i hi, mul_zero]
    rw [s1, s2]
    ring

include hα h2 in
/-- **`h^{ΔE}_μ = (E₄h¹²_μ − E₆h¹⁰_μ)/12`** as functions on `ℍ`. -/
theorem comp_compDelta (μ : ZMod (2 * 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    (compDelta hα h2).comp μ τ =
      1 / 12 * (e4C τ * compTwelve.comp μ τ) - 1 / 12 * (e6C τ * compTen.comp μ τ) := by
  have hx : 0 < (τ / (4 * ((1 : ℕ) : ℂ))).im := by
    simp only [Nat.cast_one, mul_one]
    rw [div_ofNat_im]
    positivity
  have e : (((4 * 1 : ℕ) : ℂ)) * (τ / (4 * ((1 : ℕ) : ℂ))) = τ := by push_cast; ring
  have hE4 : HasSum (fun i : ℕ ↦ (qExpansion 1 E₄).coeff i * cexp (2 * π * I * (i *
      (((4 * 1 : ℕ) : ℂ) * (τ / (4 * ((1 : ℕ) : ℂ))))))) (e4C τ) := by
    simp only [e]
    exact hasSum_modularForm E₄ hτ
  have hE6 : HasSum (fun i : ℕ ↦ (qExpansion 1 E₆).coeff i * cexp (2 * π * I * (i *
      (((4 * 1 : ℕ) : ℂ) * (τ / (4 * ((1 : ℕ) : ℂ))))))) (e6C τ) := by
    simp only [e]
    exact hasSum_modularForm E₆ hτ
  have h4 := SerreHeat.hasSum_qmul (L := 4 * 1) (by norm_num) (compTwelve.nonpos μ) hE4
    (hasSum_qser (compTwelve.qsummable μ) (compTwelve.nonpos μ) hx)
  have h6 := SerreHeat.hasSum_qmul (L := 4 * 1) (by norm_num) (compTen.nonpos μ) hE6
    (hasSum_qser (compTen.qsummable μ) (compTen.nonpos μ) hx)
  have h := (h4.mul_left (1 / 12)).sub (h6.mul_left (1 / 12))
  have hc : (compDelta hα h2).comp μ τ =
      qser ((compDelta hα h2).b μ) (τ / (4 * ((1 : ℕ) : ℂ))) := rfl
  have hc10 : compTen.comp μ τ = qser (compTen.b μ) (τ / (4 * ((1 : ℕ) : ℂ))) := rfl
  have hc12 : compTwelve.comp μ τ = qser (compTwelve.b μ) (τ / (4 * ((1 : ℕ) : ℂ))) := rfl
  rw [hc, hc10, hc12]
  refine (hasSum_qser ((compDelta hα h2).qsummable μ) ((compDelta hα h2).nonpos μ) hx).unique ?_
  convert h using 2 with D
  rw [b_compDelta]
  ring

end Root

/-! ## The `E₇` characters -/

theorem compTen_one_eq {τ : ℂ} (hτ : 0 < τ.im) :
    compTen.comp 1 τ = η τ ^ 19 * semionChar 0 τ := by
  have hη := eta_ne_zero hτ
  rw [compTen_one hτ, semionChar]
  field_simp

theorem compTen_zero_eq {τ : ℂ} (hτ : 0 < τ.im) :
    compTen.comp 0 τ = -1 * (η τ ^ 19 * semionChar 1 τ) := by
  have hη := eta_ne_zero hτ
  rw [compTen_zero hτ, semionChar]
  field_simp

/-- `h¹² = −24·ϑ_{19/2}h¹⁰` on components (§1v). -/
theorem compTwelve_eq (μ : ZMod (2 * 1)) {τ : ℂ} (hτ : 0 < τ.im) :
    compTwelve.comp μ τ = -24 * serreC (19 / 2) (compTen.comp μ) τ := by
  have h := serreC_compTen μ hτ
  linear_combination 24 * h

/-- `ϑ_{19/2}(η¹⁹u) = η¹⁹ϑ₀u`. -/
theorem serreC_eta_nineteen (u : ℂ → ℂ) (hu : ∀ σ : ℂ, 0 < σ.im → DifferentiableAt ℂ u σ)
    {τ : ℂ} (hτ : 0 < τ.im) :
    serreC (19 / 2) (fun σ ↦ η σ ^ 19 * u σ) τ = η τ ^ 19 * serreC 0 u τ := by
  have h := serreC_eta_pow_mul 19 0 hτ (hu τ hτ)
  rw [show (0 : ℂ) + ((19 : ℕ) : ℂ) / 2 = 19 / 2 by norm_num] at h
  exact h

theorem serreC_compTen_one {τ : ℂ} (hτ : 0 < τ.im) :
    serreC (19 / 2) (compTen.comp 1) τ = η τ ^ 19 * serreC 0 (semionChar 0) τ := by
  rw [serreC_congr (19 / 2) (f := compTen.comp 1) (g := fun σ ↦ η σ ^ 19 * semionChar 0 σ)
    (fun σ hσ ↦ compTen_one_eq hσ) hτ]
  exact serreC_eta_nineteen _ (fun σ hσ ↦ differentiableAt_semionChar 0 hσ) hτ

theorem serreC_compTen_zero {τ : ℂ} (hτ : 0 < τ.im) :
    serreC (19 / 2) (compTen.comp 0) τ = -1 * (η τ ^ 19 * serreC 0 (semionChar 1) τ) := by
  rw [serreC_congr_smul (19 / 2) (-1) (f := compTen.comp 0)
    (g := fun σ ↦ η σ ^ 19 * semionChar 1 σ) (fun σ hσ ↦ compTen_zero_eq hσ) hτ]
  rw [serreC_eta_nineteen _ (fun σ hσ ↦ differentiableAt_semionChar 1 hσ) hτ]

section Root

variable {α : E8Space} (hα : α ∈ e8) (h2 : ‖α‖ ^ 2 = 2)

include hα h2 in
/-- **`h^{ΔE}₁ = η³¹·χ^{E₇}₁`**: the numerator of `Φ₁` appears verbatim. -/
theorem comp_compDelta_one {τ : ℂ} (hτ : 0 < τ.im) :
    (compDelta hα h2).comp 1 τ = η τ ^ 31 * e7Char1 τ := by
  have hη := eta_ne_zero hτ
  rw [comp_compDelta hα h2 1 hτ, compTwelve_eq 1 hτ, serreC_compTen_one hτ, compTen_one_eq hτ,
    e7Char1, dualMap]
  field_simp
  ring

include hα h2 in
/-- **`h^{ΔE}₀ = η³¹·χ^{E₇}₀`**. -/
theorem comp_compDelta_zero {τ : ℂ} (hτ : 0 < τ.im) :
    (compDelta hα h2).comp 0 τ = η τ ^ 31 * e7Char0 τ := by
  have hη := eta_ne_zero hτ
  rw [comp_compDelta hα h2 0 hτ, compTwelve_eq 0 hτ, serreC_compTen_zero hτ, compTen_zero_eq hτ,
    e7Char0, dualMap]
  field_simp
  ring

/-- **The theta components of `E_{4,1}`**: those of `Δ·E_{4,1}`, divided by `Δ = η²⁴`. -/
noncomputable def e41Comp (μ : ZMod (2 * 1)) (τ : ℂ) : ℂ :=
  (compDelta hα h2).comp μ τ / η τ ^ 24

include hα h2 in
theorem e41Comp_zero {τ : ℂ} (hτ : 0 < τ.im) : e41Comp hα h2 0 τ = η τ ^ 7 * e7Char0 τ := by
  have hη := eta_ne_zero hτ
  rw [e41Comp, comp_compDelta_zero hα h2 hτ]
  field_simp

include hα h2 in
theorem e41Comp_one {τ : ℂ} (hτ : 0 < τ.im) : e41Comp hα h2 1 τ = η τ ^ 7 * e7Char1 τ := by
  have hη := eta_ne_zero hτ
  rw [e41Comp, comp_compDelta_one hα h2 hτ]
  field_simp

include hα h2 in
/-- **`E_{4,1}(τ, z) = Σ_μ h_μ(τ)θ_{1,μ}(τ, z)`** with `h_μ = e41Comp μ`. -/
theorem e8Line_eq_sum {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    e8Line α τ z = ∑ μ : ZMod (2 * 1), e41Comp hα h2 μ τ * thetaIndex 1 μ.val τ z := by
  have hη := eta_ne_zero hτ
  have h := CompData.jacobiFun_ofJacobi (N := 1) (deltaLine hα h2)
    (c := fun n r ↦ jc (deltaLineCoeff (α := α)) n r) (hasSum_jc_deltaLineCoeff hα h2)
    (cusp_deltaLineCoeff hα h2) ⟨8, by norm_num⟩ hτ z
  change (compDelta hα h2).jacobiFun τ z = (deltaLine hα h2).toFun τ z at h
  have hΔ : TauTrack.Δ₁₂ (ofComplex τ) = η τ ^ 24 := by
    rw [TauTrack.coe_Δ₁₂, ofComplex_apply_of_im_pos hτ]
    rfl
  rw [deltaLine, mulForm_apply, hΔ, CompData.jacobiFun] at h
  have he : (e8LineJacobi hα (index_one h2)).toFun τ z = e8Line α τ z := rfl
  rw [he] at h
  simp only [e41Comp, div_mul_eq_mul_div, ← Finset.sum_div, h]
  field_simp

include hα h2 in
/-- **`θ_{E₈}(τ, zα) = η⁷(χ^{E₇}₀θ_{1,0} + χ^{E₇}₁θ_{1,1})`**: the branching `E₈ ⊃ A₁ × E₇` on
the root line. -/
theorem e8Line_eq_e7 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    e8Line α τ z =
      η τ ^ 7 * (e7Char0 τ * thetaIndex 1 0 τ z + e7Char1 τ * thetaIndex 1 1 τ z) := by
  rw [e8Line_eq_sum hα h2 hτ z]
  have hu : (Finset.univ : Finset (ZMod (2 * 1))) = {0, 1} := by decide
  rw [hu, Finset.sum_pair (by decide), e41Comp_zero hα h2 hτ, e41Comp_one hα h2 hτ]
  have h0 : ((0 : ZMod (2 * 1)).val : ℤ) = 0 := rfl
  have h1 : ((1 : ZMod (2 * 1)).val : ℤ) = 1 := rfl
  rw [h0, h1]
  ring

end Root

end TauTrack.Braiding.E7Theta
