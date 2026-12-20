module

public import TauTrack.Braiding.Metaplectic
public import TauTrack.Braiding.CodeMacWilliams
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Aesop.Search.Queue
import Mathlib.Tactic.ITauto
import all TauCeti.NumberTheory.Modular.Generators

/-!
# Odd rank in examples: semions, `ℤ³`, and `η` (S76)

The metaplectic theory of `Metaplectic` applied to the corpus's examples.

* **Semions in every length.** `A(0) = √2 ℤ^ι` has the finite quadratic module `n` semions
  (§1g). Its theta vector, with components `θ₃(2τ)^{n − wt c} θ₂(2τ)^{wt c}` (in the corpus's
  `cosetTheta 0`, `cosetTheta 1`), satisfies the `S`-law in semion form for **every** `n`
  (`wordWeight_cosetTheta_S_smul_cpow`), and is a vector-valued modular form of weight `n/2` for
  `Mp₂(ℤ)` (`thetaVec_aZero_mslash`). For odd `n`, `s⁴` acts by `−1`
  (`weilRep_aZero_s_pow_four`).
* **`ℤ³`, the Navier–Stokes lattice.** `cosetTheta 0 τ = θ(2τ)` and
  `cosetTheta 0 τ + cosetTheta 1 τ = θ(τ/2)` for Mathlib's `jacobiTheta`. So the `0`-component of
  the theta vector of `√2 ℤ³` is `θ(2τ)³ = ∑_n r₃(n) qⁿ` (`thetaVec_fin_three_zero`), the heat
  trace of `T³` at `τ = it/2`. The other seven components are the heat traces of the boxes with
  antiperiodic directions, `∑_{y ∈ ℤ³ + c/2} e^{2πiτ|y|²}`; `Mp₂(ℤ)` mixes all eight, by the
  Weil representation of three semions (central charge `3`).
* **`η`.** Dedekind's `η` is invariant under the weight-`1/2` slash action with the character
  `etaChar` (`eta_mslash`): `s ↦ e(−1/8)`, `t ↦ e(1/24)`. The `24` of `η` is the order of `t` in
  that character.
-/

@[expose] public section

namespace TauTrack.Braiding.Metaplectic

open TauCeti FiniteQuadraticModule Complex Module ZLattice TauTrack.Hub.CodeTheta
open scoped UpperHalfPlane Real

/-! ### Semions in every length -/

section Semions

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The `S`-law in semion form, in every length `n`**:
`g_{A,B}(−1/τ) = (−iτ)^{n/2} 2^{−n/2} g_{A+B, A−B}(τ)` for `A = θ₃(2τ)`, `B = θ₂(2τ)`. For even
`n` this is `wordWeight_cosetTheta_S_smul`. -/
theorem wordWeight_cosetTheta_S_smul_cpow (τ : ℍ) (c : ι → ZMod 2) :
    wordWeight (cosetTheta 0 (ModularGroup.S • τ : ℍ)) (cosetTheta 1 (ModularGroup.S • τ : ℍ)) c =
      (-I * τ) ^ ((Fintype.card ι : ℂ) / 2) * ((√(2 ^ Fintype.card ι : ℕ) : ℂ)⁻¹ *
        wordWeight (cosetTheta 0 τ + cosetTheta 1 τ) (cosetTheta 0 τ - cosetTheta 1 τ) c) := by
  let _ : MeasurableSpace ((ConstructionA.zeroLattice 2 ι).RealModelSpace
    (isPosDef_zeroLattice ι)) := borel _
  have : BorelSpace ((ConstructionA.zeroLattice 2 ι).RealModelSpace
    (isPosDef_zeroLattice ι)) := ⟨rfl⟩
  have : Fintype (latticeModule (isEven_aZero ι)) :=
    Fintype.ofEquiv (semions ι) (semionsIsometry ι).toLinearEquiv.toEquiv
  have : Fintype (DiscriminantGroup (aZero ι)) :=
    Fintype.ofEquiv _ (latticeEquiv (isEven_aZero ι)).symm.toEquiv
  have h := congrFun (thetaVec_S_smul_cpow (isEven_aZero ι) τ) (semionsIsometry ι c)
  rw [finrank_aZeroSpace, thetaVec_semionsIsometry, Pi.smul_apply, smul_eq_mul,
    weilS_isometry_apply] at h
  have hg : thetaVec (isEven_aZero ι) τ ∘ semionsIsometry ι =
      wordWeight (cosetTheta 0 τ) (cosetTheta 1 τ) :=
    funext (thetaVec_semionsIsometry ι τ)
  rw [hg, weilS_wordWeight, Pi.smul_apply, smul_eq_mul] at h
  convert h using 2

/-- **The theta vector of `√2 ℤ^ι` is a vector-valued modular form of weight `n/2` for
`Mp₂(ℤ)`**, with the Weil representation of `n` semions. -/
theorem thetaVec_aZero_mslash (g : Mp2Z) :
    mslash (Fintype.card ι)
      (weilRep (latticeModule (isEven_aZero ι)) (isNondegenerate_latticeModule _)) g
      (thetaVec (isEven_aZero ι)) = thetaVec (isEven_aZero ι) := by
  let _ : MeasurableSpace ((ConstructionA.zeroLattice 2 ι).RealModelSpace
    (isPosDef_zeroLattice ι)) := borel _
  have : BorelSpace ((ConstructionA.zeroLattice 2 ι).RealModelSpace
    (isPosDef_zeroLattice ι)) := ⟨rfl⟩
  have : Fintype (latticeModule (isEven_aZero ι)) :=
    Fintype.ofEquiv (semions ι) (semionsIsometry ι).toLinearEquiv.toEquiv
  have : Fintype (DiscriminantGroup (aZero ι)) :=
    Fintype.ofEquiv _ (latticeEquiv (isEven_aZero ι)).symm.toEquiv
  have h := thetaVec_mslash (isEven_aZero ι) g
  rwa [finrank_aZeroSpace] at h

omit [DecidableEq ι] in
/-- **For odd length, `s⁴` acts by `−1`** on the theta vector's representation: `n` semions
with `n` odd are genuinely metaplectic. -/
theorem weilRep_aZero_s_pow_four (hn : Odd (Fintype.card ι)) :
    (weilRep (latticeModule (isEven_aZero ι)) (isNondegenerate_latticeModule _) (s ^ 4) :
      Module.End ℂ (latticeModule (isEven_aZero ι) → ℂ)) = -1 :=
  weilRep_latticeModule_s_pow_four _ (by rwa [finrank_aZeroSpace])

end Semions

/-! ### `ℤ³` and Mathlib's `θ` -/

section Cube

theorem summable_halfTerm (τ : ℍ) :
    Summable fun p : ℤ ↦ cexp (π * I * ((p : ℂ) ^ 2 / 2) * τ) :=
  (summable_norm_halfTerm τ).of_norm

theorem summable_ite_halfTerm (a : ZMod 2) (τ : ℍ) :
    Summable fun p : ℤ ↦ if (p : ZMod 2) = a then cexp (π * I * ((p : ℂ) ^ 2 / 2) * τ) else 0 :=
  (summable_norm_halfTerm τ).of_norm_bounded fun p ↦ by
    split_ifs <;> simp

/-- **`θ₃(2τ)` is Mathlib's `θ(2τ)`**: the even integers `p = 2m` give `e^{πi(2m)²τ/2}`. -/
theorem cosetTheta_zero_eq_jacobiTheta (τ : ℂ) : cosetTheta 0 τ = jacobiTheta (2 * τ) := by
  rw [cosetTheta, jacobiTheta]
  have hinj : Function.Injective fun m : ℤ ↦ 2 * m := fun a b h ↦ by simpa using h
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun m ↦ ?_
    have h2 : (((2 * m : ℤ)) : ZMod 2) = 0 := by
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
    simp only [h2, ite_true]
    congr 1
    push_cast
    ring
  · intro p hp
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
    obtain ⟨hp, -⟩ := hp
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd p 2).mp hp
    exact ⟨m, rfl⟩

/-- **`θ₃(2τ) + θ₂(2τ) = θ(τ/2)`**: the two cosets of `2ℤ` make up `ℤ`. -/
theorem cosetTheta_add_eq_jacobiTheta (τ : ℍ) :
    cosetTheta 0 τ + cosetTheta 1 τ = jacobiTheta ((τ : ℂ) / 2) := by
  rw [cosetTheta, cosetTheta, ← (summable_ite_halfTerm 0 τ).tsum_add (summable_ite_halfTerm 1 τ),
    jacobiTheta]
  refine tsum_congr fun p ↦ ?_
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (p : ZMod 2) with h | h <;>
    simp only [h, ite_true, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
      ite_false, add_zero, zero_add] <;> congr 1 <;> ring

theorem wordWeight_zero {ι : Type*} [Fintype ι] (X Y : ℂ) :
    wordWeight X Y (fun _ : ι ↦ 0) = X ^ Fintype.card ι := by
  simp [wordWeight]

/-- **The heat trace of `T³` is the `0`-component of the theta vector of `√2 ℤ³`**:
`Θ(τ)(0) = θ(2τ)³ = ∑_n r₃(n) qⁿ`. -/
theorem thetaVec_fin_three_zero (τ : ℍ) :
    thetaVec (isEven_aZero (Fin 3)) τ (semionsIsometry (Fin 3) (fun _ ↦ 0)) =
      jacobiTheta (2 * (τ : ℂ)) ^ 3 := by
  rw [thetaVec_semionsIsometry, wordWeight_zero, Fintype.card_fin,
    cosetTheta_zero_eq_jacobiTheta]

/-- **Inversion of the `ℤ³` heat trace, through the semion `S`-law**:
`θ(−2/τ)³ = (−iτ)^{3/2} (√2)^{−3} θ(τ/2)³`. -/
theorem jacobiTheta_cube_S_smul (τ : ℍ) :
    jacobiTheta (2 * ((ModularGroup.S • τ : ℍ) : ℂ)) ^ 3 =
      (-I * τ) ^ ((3 : ℂ) / 2) * (((√2 : ℂ) ^ 3)⁻¹ * jacobiTheta ((τ : ℂ) / 2) ^ 3) := by
  have h := wordWeight_cosetTheta_S_smul_cpow (Fin 3) τ (fun _ ↦ 0)
  rw [wordWeight_zero, wordWeight_zero, Fintype.card_fin, sqrt_two_pow] at h
  rw [← cosetTheta_zero_eq_jacobiTheta, ← cosetTheta_add_eq_jacobiTheta, h]
  push_cast
  ring

end Cube

/-! ### `η` in weight `1/2` -/

section Eta

open _root_.ModularForm TauCeti.ModularForm

/-- The eta character as a representation on `ℂ`. -/
noncomputable def etaRep : Mp2Z →* (Module.End ℂ ℂ)ˣ :=
  (Units.map (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom).comp etaChar

theorem etaRep_inv_apply (g : Mp2Z) (z : ℂ) :
    (↑(etaRep g)⁻¹ : Module.End ℂ ℂ) z = ((etaChar g : ℂ))⁻¹ * z := by
  rw [← map_inv, etaRep, MonoidHom.comp_apply, Units.coe_map, map_inv etaChar,
    Units.val_inv_eq_inv_val]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Module.algebraMap_end_apply,
    smul_eq_mul]

theorem sqrt_eq_halfPow (z : ℂ) : Complex.sqrt z = halfPow z := by
  rw [Complex.sqrt, halfPow, one_div]

theorem etaChar_s_val : (etaChar s : ℂ) = cexp (2 * π * I * (-1 / 8 : ℝ)) := by
  rw [etaChar, lift_s]
  rfl

theorem etaChar_r_val : (etaChar r : ℂ) = cexp (2 * π * I * (-1 / 12 : ℝ)) := by
  rw [etaChar, lift_r]
  rfl

theorem eta_S_smul (τ : ℍ) :
    η ((ModularGroup.S • τ : ℍ) : ℂ) = cexp (2 * π * I * (-1 / 8 : ℝ)) * halfPow τ * η τ := by
  have h := neg_I_mul_cpow τ 1
  rw [Nat.cast_one, pow_one] at h
  rw [coe_S_smul, show -(τ : ℂ)⁻¹ = -1 / τ by ring, eta_neg_one_div τ.im_pos, sqrt_eq_halfPow,
    halfPow, h]
  push_cast
  ring_nf

open TauCeti.ModularGroup in
open UpperHalfPlane (modular_T_smul coe_vadd) in
theorem eta_R_smul (τ : ℍ) :
    η ((R • τ : ℍ) : ℂ) = cexp (2 * π * I * (-1 / 12 : ℝ)) * halfPow ((τ : ℂ) + 1) * η τ := by
  rw [R, mul_smul, eta_S_smul, modular_T_smul, coe_vadd]
  push_cast
  have h : cexp (2 * π * I * (-1 / 12)) = cexp (2 * π * I * (-1 / 8)) * cexp (π * I / 12) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [add_comm (1 : ℂ), eta_add_one, h]
  ring

/-- **`η` is a modular form of weight `1/2` for `Mp₂(ℤ)` with the character `etaChar`.** -/
theorem eta_mslash (g : Mp2Z) :
    mslash 1 etaRep g (fun τ : ℍ ↦ η (τ : ℂ)) = fun τ : ℍ ↦ η (τ : ℂ) := by
  refine mslash_eq_self _ _ ?_ ?_ g
  · funext τ
    simp only [slashS, slashGen, LinearMap.coe_mk, AddHom.coe_mk, etaRep_inv_apply, eta_S_smul,
      pow_one, etaChar_s_val, smul_eq_mul]
    have h1 := halfPow_ne_zero τ.im_pos
    have h2 := Complex.exp_ne_zero (2 * π * I * (-1 / 8 : ℝ))
    field_simp
  · funext τ
    simp only [slashR, slashGen, LinearMap.coe_mk, AddHom.coe_mk, etaRep_inv_apply, eta_R_smul,
      pow_one, etaChar_r_val, smul_eq_mul]
    have h1 := halfPow_ne_zero (im_add_one_pos τ)
    have h2 := Complex.exp_ne_zero (2 * π * I * (-1 / 12 : ℝ))
    field_simp

end Eta

end TauTrack.Braiding.Metaplectic
