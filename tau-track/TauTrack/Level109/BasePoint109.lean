/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Level109.Instance109
import TauTrack.Level109.BaseCert109
import TauTrack.HeegnerDenom.SplitNeg7
import TauTrack.HeegnerDenom.SingularModuli

/-!
# The CM base point of `109a1` over `Kneg7 = ℚ(√−7)`

Evaluates `denom109` at the conductor-1 CM point `τ₁ = (−159 + √−7) / 218 ∈ ℍ` of discriminant `−7`
(`Kneg7 = ℚ(√−7)`), builds the split-prime data `H109Neg7 : HeegnerPrime Kneg7 109`
(`109 = (11 − 4ω)(7 + 4ω)` with `ω = (1 + √−7)/2`), and algebraically pins the exact `Kneg7`-rational
Heegner point:

* `yK109 = (0, 2ω − 1) = (0, √−7) ∈ (E109Q⁄Kneg7)(Kneg7)`.
* `j_tau109Neg7`: `j(τ₁) = j(τ₀) = −3375`, hence `d₁₀₉(τ₁) = −290871 ≠ 0`.
* `t109_tau109Neg7`: `t₁₀₉(τ₁) = −9 + 2√−7` via `τ₁ = (3 −8; −4 11) • τ₀`, `109 τ₁ = T⁻⁸⁰ • τ₀`,
  and `etaSq_smul` (`etaSqExp γ = etaSqExp T⁻⁸⁰ + 6`).
* `x109_tau109Neg7`: `A₁₀₉(τ₁) / d₁₀₉(τ₁)² = 0`, proved purely algebraically by extending
  `BaseCert109.apply_Y109` and `BaseCert109.apply_E4_109` across `closure U109d` / `closure U109`
  and eliminating `x` via an explicit `ℤ[√−7]` Bézout identity.
* `y109_tau109Neg7`: `C₁₀₉(τ₁) / d₁₀₉(τ₁)³ = √−7`, directly from the linear `Y`-relation at `x = 0`.
* `hconj_tau109Neg7`: `conj(param(τ₁)) = −param(τ₁)`, from `w₁₀₉(γ_J • τ₁) = J • τ₁` with
  `γ_J = (−4 −3; 327 245) ∈ Γ₀(109)` and `denom109.param_J_smul_of_d_ne_zero`.
* `heckeBaseOne109`: `HeckeBaseOne denom109 fricke109 Kneg7 finrank_Kneg7` via `HeckeBaseOne.ofPolyJ`.
-/

open UpperHalfPlane hiding I
open Complex NumberField QuadraticAlgebra Matrix Matrix.SpecialLinearGroup WeierstrassCurve
open CongruenceSubgroup Filter Topology ModularForm
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.Heegner.Level11 (s7 s7_sq s7_im tau0 coe_tau0)
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom TauTrack.Kolyvagin TauTrack.PeriodBridge
open scoped MatrixGroups PeriodPair Real NumberField Manifold

noncomputable section

namespace TauTrack.Level109

attribute [local instance] TauTrack.Index11.fact_neg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7

private theorem fact_prime_109_bp : Fact (Nat.Prime 109) := ⟨prime_109⟩
attribute [local instance] fact_prime_109_bp

/-! ## Split prime `109 = (11 − 4ω)(7 + 4ω)` and conductor-1 CM point `τ₁ = (−159 + √−7)/218` -/

/-- `π₁₀₉ = 11 − 4ω ∈ 𝓞 Kneg7` (embedding to `9 − 2√−7`, norm `109`). -/
def pi109 : 𝓞 Kneg7 := ⟨⟨11, -4⟩, isIntegral_mk_int_Kneg7 11 (-4)⟩

/-- `π₁₀₉' = 7 + 4ω ∈ 𝓞 Kneg7` (embedding to `9 + 2√−7`, norm `109`). -/
def pi109' : 𝓞 Kneg7 := ⟨⟨7, 4⟩, isIntegral_mk_int_Kneg7 7 4⟩

theorem pi109_mul_pi109' : pi109 * pi109' = (109 : 𝓞 Kneg7) := by
  apply RingOfIntegers.ext
  change (⟨11, -4⟩ : Kneg7) * ⟨7, 4⟩ = (109 : Kneg7)
  have h109 : (109 : Kneg7) = ⟨109, 0⟩ := (map_ofNat (algebraMap ℚ Kneg7) 109).symm
  rw [h109]
  ext
  · change (11 : ℚ) * 7 + (-2) * (-4) * 4 = 109; norm_num
  · change (11 : ℚ) * 4 + (-4) * 7 + 1 * (-4) * 4 = 0; norm_num

theorem pi109_coprime_pi109' : Ideal.span {pi109} ⊔ Ideal.span {pi109'} = ⊤ := by
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
  refine ⟨(pi109' - 6) * pi109, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
    (-6) * pi109', Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
  have hadd : pi109 + pi109' = 18 := by
    apply RingOfIntegers.ext
    change (⟨11, -4⟩ : Kneg7) + ⟨7, 4⟩ = (18 : Kneg7)
    have h18 : (18 : Kneg7) = ⟨18, 0⟩ := (map_ofNat (algebraMap ℚ Kneg7) 18).symm
    rw [h18]
    ext <;> norm_num
  have h1 : (pi109' - 6) * pi109 + (-6) * pi109' = pi109 * pi109' - 6 * (pi109 + pi109') := by ring
  rw [h1, hadd, pi109_mul_pi109']
  norm_num

private theorem absNorm_span_pi109_and_pi109' :
    Ideal.absNorm (Ideal.span {pi109}) = 109 ∧ Ideal.absNorm (Ideal.span {pi109'}) = 109 := by
  have hmul : Ideal.span {pi109} * Ideal.span {pi109'} = Ideal.span {(109 : 𝓞 Kneg7)} := by
    rw [Ideal.span_singleton_mul_span_singleton, pi109_mul_pi109']
  have hprod : Ideal.absNorm (Ideal.span {pi109}) * Ideal.absNorm (Ideal.span {pi109'}) = 109 ^ 2 := by
    rw [← map_mul, hmul, Ideal.absNorm_span_singleton]
    have hcast : (109 : 𝓞 Kneg7) = algebraMap ℤ (𝓞 Kneg7) (109 : ℤ) := by simp
    rw [hcast, Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis Kneg7),
      ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, finrank_Kneg7]
    norm_num
  have hne1 : Ideal.absNorm (Ideal.span {pi109}) ≠ 1 := by
    intro h1
    have htop := Ideal.absNorm_eq_one_iff.mp h1
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 Kneg7, pi109 * c = 1 := ⟨(u⁻¹ : (𝓞 Kneg7)ˣ), by rw [← hu, Units.mul_inv]⟩
    have h109 : (109 : 𝓞 Kneg7) * c = pi109' := by
      rw [← pi109_mul_pi109', mul_comm pi109 pi109', mul_assoc, hc, mul_one]
    obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg7 c
    have hK := congrArg (algebraMap (𝓞 Kneg7) Kneg7) h109
    change (109 : Kneg7) * (c : Kneg7) = (⟨7, 4⟩ : Kneg7) at hK
    rw [hmn] at hK
    have hre := congrArg QuadraticAlgebra.re hK
    have h109K : (109 : Kneg7) = ⟨109, 0⟩ := (map_ofNat (algebraMap ℚ Kneg7) 109).symm
    rw [h109K] at hre
    change (109 : ℚ) * (m : ℚ) + (-2) * 0 * (n : ℚ) = 7 at hre
    have hZ : (109 : ℤ) * m = 7 := by exact_mod_cast (by linarith : (109 : ℚ) * (m : ℚ) = 7)
    omega
  have hne1' : Ideal.absNorm (Ideal.span {pi109'}) ≠ 1 := by
    intro h1
    have htop := Ideal.absNorm_eq_one_iff.mp h1
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨u, hu⟩ := htop
    obtain ⟨c, hc⟩ : ∃ c : 𝓞 Kneg7, pi109' * c = 1 := ⟨(u⁻¹ : (𝓞 Kneg7)ˣ), by rw [← hu, Units.mul_inv]⟩
    have h109 : (109 : 𝓞 Kneg7) * c = pi109 := by
      rw [← pi109_mul_pi109', mul_assoc, hc, mul_one]
    obtain ⟨m, n, hmn⟩ := exists_int_coords_Kneg7 c
    have hK := congrArg (algebraMap (𝓞 Kneg7) Kneg7) h109
    change (109 : Kneg7) * (c : Kneg7) = (⟨11, -4⟩ : Kneg7) at hK
    rw [hmn] at hK
    have hre := congrArg QuadraticAlgebra.re hK
    have h109K : (109 : Kneg7) = ⟨109, 0⟩ := (map_ofNat (algebraMap ℚ Kneg7) 109).symm
    rw [h109K] at hre
    change (109 : ℚ) * (m : ℚ) + (-2) * 0 * (n : ℚ) = 11 at hre
    have hZ : (109 : ℤ) * m = 11 := by exact_mod_cast (by linarith : (109 : ℚ) * (m : ℚ) = 11)
    omega
  have hdvd : Ideal.absNorm (Ideal.span {pi109}) ∣ 109 ^ 2 := ⟨_, hprod.symm⟩
  rw [Nat.dvd_prime_pow prime_109] at hdvd
  obtain ⟨k, hk2, hk⟩ := hdvd
  have hk1 : k = 1 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact absurd (by simpa using hk) hne1
    · rfl
    · rw [hk] at hprod
      have : Ideal.absNorm (Ideal.span {pi109'}) = 1 := by nlinarith
      exact absurd this hne1'
  subst hk1
  have ha : Ideal.absNorm (Ideal.span {pi109}) = 109 := by simpa using hk
  refine ⟨ha, ?_⟩
  rw [ha] at hprod
  nlinarith

/-- The split-prime data `H109Neg7 : HeegnerPrime Kneg7 109` with `𝔫 = (11 − 4ω)`, `𝔫' = (7 + 4ω)`. -/
def H109Neg7 : HeegnerPrime Kneg7 109 where
  𝔫 := Ideal.span {pi109}
  𝔫' := Ideal.span {pi109'}
  absNorm_𝔫 := absNorm_span_pi109_and_pi109'.1
  absNorm_𝔫' := absNorm_span_pi109_and_pi109'.2

theorem H109Neg7_mul : H109Neg7.𝔫 * H109Neg7.𝔫' = Ideal.span {(109 : 𝓞 Kneg7)} := by
  simp only [H109Neg7, Ideal.span_singleton_mul_span_singleton, pi109_mul_pi109']

theorem H109Neg7_ne : H109Neg7.𝔫 ≠ H109Neg7.𝔫' := by
  intro heq
  have h := pi109_coprime_pi109'
  change H109Neg7.𝔫 ⊔ H109Neg7.𝔫' = ⊤ at h
  rw [heq, sup_idem] at h
  have h1 := congrArg Ideal.absNorm h
  rw [H109Neg7.absNorm_𝔫', Ideal.absNorm_top] at h1
  norm_num at h1

/-- The conductor-1 CM base point `τ₁ = (−159 + √−7) / 218 ∈ ℍ`. -/
def tau109Neg7 : ℍ :=
  ⟨(-159 + s7) / 218, by simp [s7, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]⟩

@[simp]
theorem coe_tau109Neg7 : (tau109Neg7 : ℂ) = (-159 + s7) / 218 := rfl

theorem hlat_top_109 :
    ((scaleGL 109 • tau109Neg7).periodPair.lattice : Set ℂ) =
      ιKneg7 '' (Set.range (algebraMap (𝓞 Kneg7) Kneg7)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((-80 * m + n : ℤ) : ℚ), (m : ℚ)⟩ : Kneg7),
      ⟨⟨⟨((-80 * m + n : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg7 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau109Neg7]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 80 * b, ?_⟩
    change _ = ιKneg7 (y : Kneg7)
    rw [hab]
    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau109Neg7]
    push_cast; ring

theorem hlat_bot_109 :
    (((Units.mk0 (109 : ℂ) (by norm_num)) • tau109Neg7.periodPair).lattice : Set ℂ) =
      ιKneg7 '' (algebraMap (𝓞 Kneg7) Kneg7 '' (H109Neg7.𝔫' : Set (𝓞 Kneg7))) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg7 := ⟨⟨((11 * n - 8 * m : ℤ) : ℚ), ((3 * m - 4 * n : ℤ) : ℚ)⟩,
      isIntegral_mk_int_Kneg7 _ _⟩
    refine ⟨(pi109' * c : 𝓞 Kneg7),
      ⟨pi109' * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((pi109' * c : 𝓞 Kneg7) : Kneg7) =
        ⟨((109 * n - 80 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (⟨7, 4⟩ : Kneg7) * ⟨((11 * n - 8 * m : ℤ) : ℚ), ((3 * m - 4 * n : ℤ) : ℚ)⟩ = _
      ext
      · change (7 : ℚ) * (11 * n - 8 * m : ℤ) + (-2) * 4 * (3 * m - 4 * n : ℤ) = (109 * n - 80 * m : ℤ)
        push_cast; ring
      · change (7 : ℚ) * (3 * m - 4 * n : ℤ) + 4 * (11 * n - 8 * m : ℤ) + 1 * 4 * (3 * m - 4 * n : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg7 ((pi109' * c : 𝓞 Kneg7) : Kneg7) = _
    rw [hpc]
    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tau109Neg7]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg7 c
    refine PeriodPair.mem_lattice.mpr ⟨4 * a + 11 * b, 3 * a + 8 * b, ?_⟩
    have hpc : ((pi109' * c : 𝓞 Kneg7) : Kneg7) =
        ⟨((7 * a - 8 * b : ℤ) : ℚ), ((4 * a + 11 * b : ℤ) : ℚ)⟩ := by
      change (⟨7, 4⟩ : Kneg7) * (c : Kneg7) = _
      rw [hab]
      ext
      · change (7 : ℚ) * a + (-2) * 4 * b = (7 * a - 8 * b : ℤ); push_cast; ring
      · change (7 : ℚ) * b + 4 * a + 1 * 4 * b = (4 * a + 11 * b : ℤ); push_cast; ring
    change _ = ιKneg7 ((pi109' * c : 𝓞 Kneg7) : Kneg7)
    rw [hpc]
    simp only [ιKneg7, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tau109Neg7]
    push_cast; ring

/-! ## `SL₂(ℤ)` transformations, `j(τ₁) = −3375`, `t₁₀₉(τ₁) = −9 + 2√−7`, and `E₄(τ₁)` -/

/-- The level-109 eta unit `t₁₀₉(τ) = (η(τ) / η(109 τ))² = eta109 1 τ / eta109 2 τ`. -/
def t109 (τ : ℍ) : ℂ := eta109 1 (by decide) τ / eta109 2 (by decide) τ

theorem mdiff_t109 : MDiff t109 :=
  (eta109 1 (by decide)).holo'.div (eta109 2 (by decide)).holo' (eta109_ne_zero 2 (by decide))

theorem t109_eq_etaSq (τ : ℍ) : t109 τ = etaSq τ / etaSq (scaleGL 109 • τ) := by
  have h1 : eta109 1 (by decide) τ = ModularForm.eta (τ : ℂ) ^ 22 * ModularForm.eta (109 * (τ : ℂ)) ^ 2 :=
    eta109_apply 1 (by decide) τ
  have h2 : eta109 2 (by decide) τ = ModularForm.eta (τ : ℂ) ^ 20 * ModularForm.eta (109 * (τ : ℂ)) ^ 4 :=
    eta109_apply 2 (by decide) τ
  have hcoe : ((scaleGL 109 • τ : ℍ) : ℂ) = 109 * (τ : ℂ) := by rw [coe_scaleGL_smul]; norm_cast
  have hη1 : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have hηN : ModularForm.eta (109 * (τ : ℂ)) ≠ 0 := by
    rw [← hcoe]; exact ModularForm.eta_ne_zero (scaleGL 109 • τ).im_pos
  rw [t109, h1, h2, etaSq, etaSq, hcoe]
  field_simp [hη1, hηN]

theorem eta109_eq_t109_pow_mul {r s : ℕ} (hr : 1 ≤ r ∧ r ≤ 11) (hs : 1 ≤ s ∧ s ≤ 11)
    (hrs : r ≤ s) (τ : ℍ) :
    eta109 r hr τ = t109 τ ^ (s - r) * eta109 s hs τ := by
  have hcoe : ((scaleGL 109 • τ : ℍ) : ℂ) = 109 * (τ : ℂ) := by rw [coe_scaleGL_smul]; norm_cast
  have hηN : ModularForm.eta (109 * (τ : ℂ)) ≠ 0 := by
    rw [← hcoe]; exact ModularForm.eta_ne_zero (scaleGL 109 • τ).im_pos
  rw [eta109_apply, eta109_apply, t109_eq_etaSq, etaSq, etaSq, hcoe, div_pow, ← pow_mul, ← pow_mul]
  have he1 : 24 - 2 * r = 2 * (s - r) + (24 - 2 * s) := by omega
  have he2 : 2 * s = 2 * (s - r) + 2 * r := by omega
  rw [he1, he2, pow_add, pow_add]
  field_simp [hηN]

/-- `γ₁₀₉ = (3 −8; −4 11) ∈ SL₂(ℤ)` satisfying `γ₁₀₉ • τ₀ = τ₁`. -/
def gamma109Neg7 : SL(2, ℤ) := ⟨!![3, -8; -4, 11], by norm_num [Matrix.det_fin_two_of]⟩

private def tMinusEighty : SL(2, ℤ) := ⟨!![1, -80; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

private theorem denom_gamma109Neg7 : denom gamma109Neg7 tau0 = 9 - 2 * s7 := by
  rw [ModularGroup.denom_apply, coe_tau0]
  simp [gamma109Neg7]
  ring

private theorem denom_tMinusEighty : denom tMinusEighty tau0 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusEighty]

private theorem nu109_ne_zero : (9 - 2 * s7 : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [s7_im] at this

theorem gamma109Neg7_smul : gamma109Neg7 • tau0 = tau109Neg7 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau109Neg7]
  simp only [gamma109Neg7, coe_tau0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  have hden : (-4 : ℂ) * ((1 + s7) / 2) + 11 ≠ 0 := by
    convert nu109_ne_zero using 1; ring
  rw [div_eq_div_iff hden (by norm_num)]
  linear_combination 2 * s7_sq

theorem scale109_smul_tau109Neg7 : scaleGL 109 • tau109Neg7 = tMinusEighty • tau0 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau109Neg7]
  simp only [tMinusEighty, coe_tau0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

/-- **`j(τ₁) = −3375`**. -/
theorem j_tau109Neg7 : j tau109Neg7 = (-3375 : ℂ) := by
  rw [← gamma109Neg7_smul, j_smul_SL2Z, j_tau0_eq]

theorem d109_tau109Neg7 : d109 tau109Neg7 = (-290871 : ℂ) := by
  rw [d109_eq, j_tau109Neg7]
  norm_num

theorem d109_tau109Neg7_ne_zero : d109 tau109Neg7 ≠ 0 := by
  rw [d109_tau109Neg7]; norm_num

private theorem etaSqExp_gamma109 : etaSqExp gamma109Neg7 = etaSqExp tMinusEighty + 6 := by
  simp only [etaSqExp, gamma109Neg7, tMinusEighty,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  decide

private theorem stdAddChar_six_zmod12 : ZMod.stdAddChar (6 : ZMod 12) = (-1 : ℂ) := by
  have h := ZMod.stdAddChar_coe (N := 12) 6
  rw [show (6 : ZMod 12) = ((6 : ℤ) : ZMod 12) by decide, h]
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((6 : ℤ) : ℂ) / (12 : ℕ) = (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [he, Complex.exp_pi_mul_I]

theorem etaSq_tau109Neg7 :
    etaSq tau109Neg7 = (-9 + 2 * s7) * etaSq (scaleGL 109 • tau109Neg7) := by
  rw [scale109_smul_tau109Neg7, ← gamma109Neg7_smul, etaSq_smul, etaSq_smul, etaSqExp_gamma109,
    AddChar.map_add_eq_mul, stdAddChar_six_zmod12, denom_gamma109Neg7, denom_tMinusEighty]
  ring

/-- **`t₁₀₉(τ₁) = −9 + 2√−7`**. -/
theorem t109_tau109Neg7 : t109 tau109Neg7 = -9 + 2 * s7 := by
  rw [t109_eq_etaSq, etaSq_tau109Neg7]
  have hne : etaSq (scaleGL 109 • tau109Neg7) ≠ 0 :=
    pow_ne_zero 2 (ModularForm.eta_ne_zero (scaleGL 109 • tau109Neg7).im_pos)
  exact mul_div_cancel_right₀ _ hne

theorem E₄_scale109_tau109Neg7 :
    ModularForm.E₄ (scaleGL 109 • tau109Neg7) = ModularForm.E₄ tau0 := by
  rw [scale109_smul_tau109Neg7, E₄_smul, denom_tMinusEighty]
  simp

theorem E₄_tau109Neg7 :
    ModularForm.E₄ tau109Neg7 = (-9 + 2 * s7) ^ 4 * ModularForm.E₄ tau0 := by
  rw [← gamma109Neg7_smul, E₄_smul, denom_gamma109Neg7]
  ring

/-! ## Purely algebraic `ℤ[√−7]` polynomial elimination for `x₁₀₉(τ₁) = 0` and `y₁₀₉(τ₁) = √−7` -/

private def z7Add (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
private def z7Mul (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 - 7 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)
private def z7Pow (p : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => z7Mul (z7Pow p n) p

private def z7ToC (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * s7

private theorem z7ToC_add (p q : ℤ × ℤ) : z7ToC (z7Add p q) = z7ToC p + z7ToC q := by
  simp only [z7ToC, z7Add]; push_cast; ring

private theorem z7ToC_mul (p q : ℤ × ℤ) : z7ToC (z7Mul p q) = z7ToC p * z7ToC q := by
  simp only [z7ToC, z7Mul]; push_cast
  linear_combination -(p.2 : ℂ) * (q.2 : ℂ) * s7_sq

private theorem z7ToC_pow (p : ℤ × ℤ) (n : ℕ) : z7ToC (z7Pow p n) = z7ToC p ^ n := by
  induction n with
  | zero => simp [z7Pow, z7ToC]
  | succ n ih => rw [z7Pow, z7ToC_mul, ih, pow_succ]

private def evalZ7Poly (l : List (ℤ × ℤ)) (X : ℂ) : ℂ :=
  match l with
  | [] => 0
  | c :: cs => z7ToC c + X * evalZ7Poly cs X

private def z7PolyAdd : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => z7Add p q :: z7PolyAdd ps qs

private def z7PolyScale (c : ℤ × ℤ) (ps : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  ps.map (z7Mul c)

private def z7PolyMul : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | [], _ => []
  | p :: ps, qs => z7PolyAdd (z7PolyScale p qs) ((0, 0) :: z7PolyMul ps qs)

private theorem evalZ7Poly_add (ps qs : List (ℤ × ℤ)) (X : ℂ) :
    evalZ7Poly (z7PolyAdd ps qs) X = evalZ7Poly ps X + evalZ7Poly qs X := by
  induction ps generalizing qs with
  | nil => simp [z7PolyAdd, evalZ7Poly]
  | cons p ps ih =>
    cases qs with
    | nil => simp [z7PolyAdd, evalZ7Poly]
    | cons q qs =>
      simp only [z7PolyAdd, evalZ7Poly, z7ToC_add, ih]
      ring

private theorem evalZ7Poly_scale (c : ℤ × ℤ) (ps : List (ℤ × ℤ)) (X : ℂ) :
    evalZ7Poly (z7PolyScale c ps) X = z7ToC c * evalZ7Poly ps X := by
  induction ps with
  | nil => simp [z7PolyScale, evalZ7Poly]
  | cons p ps ih =>
    simp only [z7PolyScale, List.map_cons, evalZ7Poly, z7ToC_mul] at ih ⊢
    rw [ih]; ring

private theorem evalZ7Poly_mul (ps qs : List (ℤ × ℤ)) (X : ℂ) :
    evalZ7Poly (z7PolyMul ps qs) X = evalZ7Poly ps X * evalZ7Poly qs X := by
  induction ps with
  | nil => simp [z7PolyMul, evalZ7Poly]
  | cons p ps ih =>
    simp only [z7PolyMul, evalZ7Poly_add, evalZ7Poly_scale, evalZ7Poly, z7ToC, ih]
    push_cast; ring

private def coeffOfE4_109 (i : ℕ) : ℤ × ℤ :=
  (cE109.filter fun t ↦ t.2.1 == i).foldl
    (fun acc t ↦
      let term := z7Mul (t.2.2.2, 0) (z7Pow (-9, 2) t.2.2.1)
      z7Add acc (if t.1 then z7Mul term (z7Pow (-9, 2) 4) else term))
    (0, 0)

private def pE109 : List (ℤ × ℤ) := [
  (0, 0),
  (-11515283395338240, -91644128565221376),
  (-17193990758999040, -136837995694039296),
  (1212624806803200, 9650647741855680),
  (-3530099633760000, -28094219966424000),
  (-5020994686397760, -39959475313635024),
  (5161799829795840, 41080069937423616),
  (-927595742068800, -7382250225567120),
  (-6945035126400, -55271908659360)
]

private def Qw109 : List (ℤ × ℤ) := [
  (0, 0),
  (-18432, 0),
  (-20736, 0),
  (11712, 0),
  (-6272, 0),
  (-5872, 0),
  (11013, 0),
  (-4394, 0),
  (513, 0),
  (4, 0)
]

private def U109_bez : List (ℤ × ℤ) := [
  (-345777519687624369297210050418356651312854405872122880, 2751862753290512753883113708193208021381939132880570112),
  (-490001712188760712419728116002362167261791618673378560, 3899667803849682438325951265813286766746665718954970944),
  (715878273099880686072694353200551789259353104435978240, -5697301424954385129591124075083000975661441212368357376),
  (-837208039888056526064686052656899346286105896502313120, 6662901694143184252971711589894413339945024551768141288),
  (582439302505813768706037112785804296483750068607216340, -4635330324730823321021515528629541341250037283119880941),
  (-173150162840386123880697567206313717729697185782605320, 1378011746619915827823783885250636410467098057770336818),
  (17274268675771633812796659630012415252513606677597060, -137476885721585998048807603016210102193978581909350969),
  (136130320322486273159672017654901378849021924639760, -1083390147593693188491633392087291937609869201908324)
]

private def V109_bez : List (ℤ × ℤ) := [
  (94730124596622991870493439859094467861750711308263902569895370310912, 0),
  (172789237660792235869156530528997974821016940049583045816748072374720, 0),
  (-139926620051105369099507504443185565583708526485775293244646219990080, 0),
  (185755009200652152680234215196223732661044259135568960427203120792880, 0),
  (-97033222121822539275603804900186620956789128539138666370586333329792, 0),
  (13885514335649576852533526917201516661038527682051221851483288907120, 0),
  (105028179704537966006568017586414325122243237021345631398329313120, 0)
]

private def D_bez109 : ℤ := 23260517260783923981650582750282617510779860781382894844129427456000000

set_option maxRecDepth 200000 in
private theorem pE109_eq_coeffs :
    [coeffOfE4_109 0, coeffOfE4_109 1, coeffOfE4_109 2, coeffOfE4_109 3,
      coeffOfE4_109 4, coeffOfE4_109 5, coeffOfE4_109 6, coeffOfE4_109 7,
      coeffOfE4_109 8] = pE109 := by decide +kernel

private theorem bezout_pE109_Qw109 :
    z7PolyAdd (z7PolyMul U109_bez pE109) (z7PolyMul V109_bez Qw109) =
      [(0, 0), (D_bez109, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] := by
  decide +kernel

private theorem eval_pE109_eq (x : ℂ) :
    (cE109.map fun t ↦ (t.2.2.2 : ℂ) *
      ((if t.1 then (-9 + 2 * s7) ^ 4 else 1) * (x ^ t.2.1 * (-9 + 2 * s7) ^ t.2.2.1))).sum =
      evalZ7Poly pE109 x := by
  have hterm : ∀ t : Bool × ℕ × ℕ × ℤ,
      (t.2.2.2 : ℂ) * ((if t.1 then (-9 + 2 * s7) ^ 4 else 1) *
        (x ^ t.2.1 * (-9 + 2 * s7) ^ t.2.2.1)) =
        z7ToC (let term := z7Mul (t.2.2.2, 0) (z7Pow (-9, 2) t.2.2.1)
          if t.1 then z7Mul term (z7Pow (-9, 2) 4) else term) * x ^ t.2.1 := by
    intro t
    cases h : t.1 <;> simp only [↓reduceIte, Bool.false_eq_true, z7ToC_mul, z7ToC_pow]
    · simp only [z7ToC]; push_cast; ring
    · simp only [z7ToC]; push_cast; ring
  have hsum : ∀ (l : List (Bool × ℕ × ℕ × ℤ)), (∀ t ∈ l, t.2.1 ≤ 8) →
      (l.map fun t ↦ z7ToC (let term := z7Mul (t.2.2.2, 0) (z7Pow (-9, 2) t.2.2.1)
        if t.1 then z7Mul term (z7Pow (-9, 2) 4) else term) * x ^ t.2.1).sum =
        ∑ i ∈ Finset.range 9,
          z7ToC ((l.filter fun t ↦ t.2.1 == i).foldl
            (fun acc t ↦
              let term := z7Mul (t.2.2.2, 0) (z7Pow (-9, 2) t.2.2.1)
              z7Add acc (if t.1 then z7Mul term (z7Pow (-9, 2) 4) else term))
            (0, 0)) * x ^ i := by
    intro l hl
    have hfold : ∀ (m : List (Bool × ℕ × ℕ × ℤ)) (acc : ℤ × ℤ),
        z7ToC (m.foldl (fun a t ↦
          let term := z7Mul (t.2.2.2, 0) (z7Pow (-9, 2) t.2.2.1)
          z7Add a (if t.1 then z7Mul term (z7Pow (-9, 2) 4) else term)) acc) =
          z7ToC acc + (m.map fun t ↦ z7ToC (let term := z7Mul (t.2.2.2, 0) (z7Pow (-9, 2) t.2.2.1)
            if t.1 then z7Mul term (z7Pow (-9, 2) 4) else term)).sum := by
      intro m
      induction m with
      | nil => intro acc; simp
      | cons t m ihm =>
        intro acc
        rw [List.foldl_cons, ihm, z7ToC_add, List.map_cons, List.sum_cons]
        ring
    induction l with
    | nil => simp [z7ToC]
    | cons t l ih =>
      have ht : t.2.1 < 9 := Nat.lt_succ_of_le (hl t List.mem_cons_self)
      rw [List.map_cons, List.sum_cons, ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))]
      have hterm_sum : ∀ i ∈ Finset.range 9,
          z7ToC (((t :: l).filter fun s ↦ s.2.1 == i).foldl
            (fun acc s ↦
              let term := z7Mul (s.2.2.2, 0) (z7Pow (-9, 2) s.2.2.1)
              z7Add acc (if s.1 then z7Mul term (z7Pow (-9, 2) 4) else term))
            (0, 0)) * x ^ i =
          (if t.2.1 = i then z7ToC (let term := z7Mul (t.2.2.2, 0) (z7Pow (-9, 2) t.2.2.1)
            if t.1 then z7Mul term (z7Pow (-9, 2) 4) else term) * x ^ i else 0) +
          z7ToC ((l.filter fun s ↦ s.2.1 == i).foldl
            (fun acc s ↦
              let term := z7Mul (s.2.2.2, 0) (z7Pow (-9, 2) s.2.2.1)
              z7Add acc (if s.1 then z7Mul term (z7Pow (-9, 2) 4) else term))
            (0, 0)) * x ^ i := by
        intro i _
        rw [List.filter_cons]
        by_cases heq : t.2.1 = i
        · simp only [heq, beq_self_eq_true, ↓reduceIte, List.foldl_cons, hfold, z7ToC_add]
          simp only [z7ToC]; push_cast; ring
        · have hbf : (t.2.1 == i) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, heq, zero_add]
      rw [Finset.sum_congr rfl hterm_sum, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr ht)]
  rw [show (cE109.map fun t ↦ (t.2.2.2 : ℂ) * ((if t.1 then (-9 + 2 * s7) ^ 4 else 1) *
        (x ^ t.2.1 * (-9 + 2 * s7) ^ t.2.2.1))) =
      cE109.map fun t ↦ z7ToC (let term := z7Mul (t.2.2.2, 0) (z7Pow (-9, 2) t.2.2.1)
        if t.1 then z7Mul term (z7Pow (-9, 2) 4) else term) * x ^ t.2.1 by
    exact List.map_congr_left fun t _ ↦ hterm t]
  rw [hsum cE109 (fun t ht ↦ (cE109_bound t ht).1), ← pE109_eq_coeffs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, evalZ7Poly, coeffOfE4_109]
  ring

private theorem continuousAt_comp_ofComplex_109 {F : ℍ → ℂ} (hF : MDiff F) (τ : ℍ) :
    ContinuousAt (F ∘ ofComplex) (τ : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd
    (isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (0 : ℝ)) Complex.continuous_im)
    (τ : ℂ) τ.im_pos).continuousAt

private theorem continuousAt_list_sum_109 {α : Type*} (l : List α) (f : α → ℂ → ℂ) (z : ℂ)
    (hf : ∀ a ∈ l, ContinuousAt (f a) z) :
    ContinuousAt (fun w ↦ (l.map fun a ↦ f a w).sum) z := by
  induction l with
  | nil => simpa using continuousAt_const
  | cons a l ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)
    have heq : (fun w ↦ ((a :: l).map fun b ↦ f b w).sum) =
        fun w ↦ f a w + (l.map fun b ↦ f b w).sum := by
      funext w; simp [List.map_cons, List.sum_cons]
    rw [heq]
    exact h1.add h2

private theorem e4_vanish_all_109 (τ : ℍ) :
    (cE109.map fun t ↦ (t.2.2.2 : ℂ) *
      ((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 109 • τ)) *
        (A109 τ ^ t.2.1 * (d109 τ ^ 2) ^ (8 - t.2.1) * t109 τ ^ t.2.2.1))).sum = 0 := by
  let R : ℂ → ℂ := fun z ↦
    (cE109.map fun t ↦ (t.2.2.2 : ℂ) *
      ((if t.1 then ((e4Form 109 : ℍ → ℂ) ∘ ofComplex) z else ((e4NForm 109 : ℍ → ℂ) ∘ ofComplex) z) *
        ((A109 ∘ ofComplex) z ^ t.2.1 *
          ((d109 ∘ ofComplex) z ^ 2) ^ (8 - t.2.1) * (t109 ∘ ofComplex) z ^ t.2.2.1))).sum
  have hRU : ∀ z ∈ U109, R z = 0 := by
    intro z hz
    obtain ⟨hF, -, -⟩ := mem_U109 hz
    set w : ℍ := ofComplex z
    have hFA := F109MF_mul_A109 w
    have h0 := apply_E4_109 w
    have hη9 : eta109 9 (by decide) w ≠ 0 := eta109_ne_zero 9 (by decide) w
    have hmul : F109MF w ^ 8 * eta109 9 (by decide) w * R z = 0 := by
      have hterm : ∀ t ∈ cE109,
          F109MF w ^ 8 * eta109 9 (by decide) w * ((t.2.2.2 : ℂ) *
            ((if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 109 • w)) *
              (A109 w ^ t.2.1 * (d109 w ^ 2) ^ (8 - t.2.1) * t109 w ^ t.2.2.1))) =
          (d109 w ^ 2) ^ 8 * ((t.2.2.2 : ℂ) *
            (((if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 109 • w)) *
              (G109MF w ^ t.2.1 * F109MF w ^ (8 - t.2.1))) *
              (ModularForm.eta (w : ℂ) ^ (24 - 2 * (9 - t.2.2.1)) *
                ModularForm.eta (109 * (w : ℂ)) ^ (2 * (9 - t.2.2.1))))) := by
        intro t ht
        have ⟨hi, hj⟩ := cE109_bound t ht
        have heta : eta109 (9 - t.2.2.1) (by omega) w = t109 w ^ t.2.2.1 * eta109 9 (by decide) w := by
          have := eta109_eq_t109_pow_mul (r := 9 - t.2.2.1) (s := 9) (by omega) (by decide) (by omega) w
          rwa [show 9 - (9 - t.2.2.1) = t.2.2.1 by omega] at this
        rw [← eta109_apply (9 - t.2.2.1) (by omega) w, heta]
        have hFpow : F109MF w ^ 8 = F109MF w ^ t.2.1 * F109MF w ^ (8 - t.2.1) := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        have hdPow : (d109 w ^ 2) ^ 8 = (d109 w ^ 2) ^ t.2.1 * (d109 w ^ 2) ^ (8 - t.2.1) := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        rw [hFpow, hdPow]
        have hp : F109MF w ^ t.2.1 * A109 w ^ t.2.1 = G109MF w ^ t.2.1 * (d109 w ^ 2) ^ t.2.1 := by
          rw [← mul_pow, hFA, mul_pow]
        set E := if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 109 • w)
        calc F109MF w ^ t.2.1 * F109MF w ^ (8 - t.2.1) * eta109 9 (by decide) w *
              ((t.2.2.2 : ℂ) * (E * (A109 w ^ t.2.1 * (d109 w ^ 2) ^ (8 - t.2.1) * t109 w ^ t.2.2.1)))
            = (F109MF w ^ t.2.1 * A109 w ^ t.2.1) * F109MF w ^ (8 - t.2.1) *
              (d109 w ^ 2) ^ (8 - t.2.1) * (t.2.2.2 : ℂ) * E * (t109 w ^ t.2.2.1 * eta109 9 (by decide) w) := by ring
          _ = (G109MF w ^ t.2.1 * (d109 w ^ 2) ^ t.2.1) * F109MF w ^ (8 - t.2.1) *
              (d109 w ^ 2) ^ (8 - t.2.1) * (t.2.2.2 : ℂ) * E * (t109 w ^ t.2.2.1 * eta109 9 (by decide) w) := by rw [hp]
          _ = _ := by ring
      have hsum_mul : ∀ (c : ℂ) (l : List ℂ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l with
        | nil => simp
        | cons a l ih => simp [mul_add, ih]
      dsimp only [R]
      simp only [Function.comp_apply, e4Form_apply, e4NForm_apply]
      rw [hsum_mul, List.map_map]
      have heq_l : (cE109.map ((F109MF w ^ 8 * eta109 9 (by decide) w * ·) ∘ fun t ↦
            (t.2.2.2 : ℂ) * ((if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 109 • w)) *
              (A109 w ^ t.2.1 * (d109 w ^ 2) ^ (8 - t.2.1) * t109 w ^ t.2.2.1)))) =
          (cE109.map fun t ↦ (t.2.2.2 : ℂ) *
            (((if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 109 • w)) *
              (G109MF w ^ t.2.1 * F109MF w ^ (8 - t.2.1))) *
              (ModularForm.eta (w : ℂ) ^ (24 - 2 * (9 - t.2.2.1)) *
                ModularForm.eta (109 * (w : ℂ)) ^ (2 * (9 - t.2.2.1))))).map ((d109 w ^ 2) ^ 8 * ·) := by
        rw [List.map_map]
        exact List.map_congr_left fun t ht ↦ hterm t ht
      rw [heq_l, ← hsum_mul, h0, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 8 hF) hη9)
  have hA_c := continuousAt_comp_ofComplex_109 mdiff_A109 τ
  have hd_c := continuousAt_comp_ofComplex_109 isGamma0Fn_d109.mdiff τ
  have ht_c := continuousAt_comp_ofComplex_109 mdiff_t109 τ
  have he4_c : ContinuousAt ((⇑(e4Form 109) : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) :=
    continuousAt_comp_ofComplex_109 (e4Form 109).holo' τ
  have he4N_c : ContinuousAt ((⇑(e4NForm 109) : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) :=
    continuousAt_comp_ofComplex_109 (e4NForm 109).holo' τ
  have hR_c : ContinuousAt R (τ : ℂ) :=
    continuousAt_list_sum_109 cE109 _ (τ : ℂ) fun t _ ↦ by
      cases t.1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> fun_prop
  have : (𝓝[U109] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U109 τ)
  have hR0 := tendsto_nhds_unique (hR_c.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hRU z hz).symm))
  simpa [R, Function.comp_apply, ofComplex_apply, e4Form_apply, e4NForm_apply] using hR0

private theorem param_eq_some_109 (τ : ℍ) (hd : d109 τ ≠ 0) :
    ∃ hns : (E109Q⁄ℂ).toAffine.Nonsingular (A109 τ / d109 τ ^ 2) (denom109.C τ / d109 τ ^ 3),
      bridge109.param τ = Affine.Point.some (A109 τ / d109 τ ^ 2) (denom109.C τ / d109 τ ^ 3) hns :=
  denom109.param_eq_some τ hd

/-- Dense open subset of `U109` where `d₁₀₉ ≠ 0`. -/
private def U109d : Set ℂ := {z ∈ U109 | d109 (ofComplex z) ≠ 0}

private theorem mem_closure_U109d (τ : ℍ) : (τ : ℂ) ∈ closure U109d := by
  let gd : ℂ → ℂ := fun z ↦ gU109 z * d109 (ofComplex z)
  have hgd_an : AnalyticOnNhd ℂ gd {z : ℂ | 0 < z.im} := fun z hz ↦
    (analyticOnNhd_gU109 z hz).mul
      ((UpperHalfPlane.mdifferentiable_iff.mp isGamma0Fn_d109.mdiff).analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_im) z hz)
  have hex : ∃ τ₀ : ℍ, (τ₀ : ℂ) ∈ U109d := by
    obtain ⟨τ₀, hτ₀⟩ := ((((TauTrack.Bridge37b.eventually_ne_zero_atImInfty F109MF qExpansion_F109MF_ne_zero).and
      (TauTrack.Bridge37b.eventually_ne_zero_atImInfty phi109MF qExpansion_phi109MF_ne_zero)).and
      (TauTrack.Bridge37b.eventually_ne_zero_atImInfty h109MF qExpansion_h109MF_ne_zero)).and
      (eventually_aeval_j_ne_zero polyD109_ne_zero)).exists
    refine ⟨τ₀, mem_U109_coe.mpr ⟨hτ₀.1.1.1, hτ₀.1.1.2, hτ₀.1.2⟩, ?_⟩
    simpa [d109, ofComplex_apply] using hτ₀.2
  by_contra hnot
  rw [mem_closure_iff_nhds] at hnot
  push Not at hnot
  obtain ⟨t, ht, hdisj⟩ := hnot
  have h0_ev : gd =ᶠ[𝓝 (τ : ℂ)] 0 := by
    filter_upwards [ht, (isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (0 : ℝ))
      Complex.continuous_im).mem_nhds τ.im_pos] with z hzt hzim
    by_contra hgdne
    have h12 := mul_ne_zero_iff.mp hgdne
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hzt, ⟨⟨hzim, h12.1⟩, h12.2⟩⟩
  have h0_all : Set.EqOn gd 0 {z : ℂ | 0 < z.im} :=
    hgd_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_halfSpace_im_gt 0).isPreconnected τ.im_pos h0_ev
  obtain ⟨τ₀, hτ₀⟩ := hex
  have hne : gd (τ₀ : ℂ) ≠ 0 := mul_ne_zero hτ₀.1.2 hτ₀.2
  exact hne (h0_all τ₀.im_pos)

private theorem y_vanish_all_109 (τ : ℍ) :
    (cY109.map fun t ↦
      if t.1 then
        (t.2.2.2 : ℂ) * ((2 * denom109.C τ + A109 τ * d109 τ) * d109 τ *
          A109 τ ^ t.2.1 * (d109 τ ^ 2) ^ (3 - t.2.1) * t109 τ ^ t.2.2.1)
      else
        (t.2.2.2 : ℂ) * (A109 τ ^ t.2.1 * (d109 τ ^ 2) ^ (5 - t.2.1) * t109 τ ^ t.2.2.1)).sum = 0 := by
  let R : ℂ → ℂ := fun z ↦
    (cY109.map fun t ↦
      if t.1 then
        (t.2.2.2 : ℂ) * ((2 * (denom109.C ∘ ofComplex) z + (A109 ∘ ofComplex) z * (d109 ∘ ofComplex) z) *
          (d109 ∘ ofComplex) z *
          (A109 ∘ ofComplex) z ^ t.2.1 * ((d109 ∘ ofComplex) z ^ 2) ^ (3 - t.2.1) *
          (t109 ∘ ofComplex) z ^ t.2.2.1)
      else
        (t.2.2.2 : ℂ) * ((A109 ∘ ofComplex) z ^ t.2.1 * ((d109 ∘ ofComplex) z ^ 2) ^ (5 - t.2.1) *
          (t109 ∘ ofComplex) z ^ t.2.2.1)).sum
  have hRU : ∀ z ∈ U109d, R z = 0 := by
    intro z hz
    obtain ⟨hF, hφ, -⟩ := mem_U109 hz.1
    have hd : d109 (ofComplex z) ≠ 0 := hz.2
    set w : ℍ := ofComplex z
    have hFA := F109MF_mul_A109 w
    have hFC : F109MF w ^ 2 * phi109MF w * (2 * denom109.C w + A109 w * d109 w) =
        2 * h109MF w * d109 w ^ 3 := by
      obtain ⟨hns, hparam⟩ := param_eq_some_109 w hd
      rw [bridge109.param_eq, bridge109_f, expCurve_eq_some_iff E109Q hns] at hparam
      have hlift := lift109_zero z hz.1
      have hwp' := hlift.2.2
      rw [eU109, qU109, Function.comp_apply] at hwp'
      have ha1 : (E109Q.a₁ : ℂ) = 1 := by simp [E109Q, curve109a1, WeierstrassCurve.baseChange]
      have ha3 : (E109Q.a₃ : ℂ) = 0 := by simp [E109Q, curve109a1, WeierstrassCurve.baseChange]
      have hEq := hparam.2.2
      rw [hwp', ha1, ha3] at hEq
      change 2 * h109MF w / (F109MF w ^ 2 * phi109MF w) =
        2 * (denom109.C w / d109 w ^ 3) + 1 * (A109 w / d109 w ^ 2) + 0 at hEq
      have hd2 := pow_ne_zero 2 hd
      have hd3 := pow_ne_zero 3 hd
      field_simp [hF, hφ, hd, hd2, hd3] at hEq
      linear_combination -hEq
    have h0 := apply_Y109 w
    have hη5 : eta109 5 (by decide) w ≠ 0 := eta109_ne_zero 5 (by decide) w
    have hmul : F109MF w ^ 5 * phi109MF w * eta109 5 (by decide) w * R z = 0 := by
      have hterm : ∀ t ∈ cY109,
          F109MF w ^ 5 * phi109MF w * eta109 5 (by decide) w *
            (if t.1 then
              (t.2.2.2 : ℂ) * ((2 * denom109.C w + A109 w * d109 w) * d109 w *
                A109 w ^ t.2.1 * (d109 w ^ 2) ^ (3 - t.2.1) * t109 w ^ t.2.2.1)
            else
              (t.2.2.2 : ℂ) * (A109 w ^ t.2.1 * (d109 w ^ 2) ^ (5 - t.2.1) * t109 w ^ t.2.2.1)) =
          (d109 w ^ 2) ^ 5 *
            (if t.1 then
              (2 * (t.2.2.2 : ℂ)) * ((h109MF w * (G109MF w ^ t.2.1 * F109MF w ^ (3 - t.2.1))) *
                (ModularForm.eta (w : ℂ) ^ (24 - 2 * (5 - t.2.2.1)) *
                  ModularForm.eta (109 * (w : ℂ)) ^ (2 * (5 - t.2.2.1))))
            else
              (t.2.2.2 : ℂ) * ((phi109MF w * (G109MF w ^ t.2.1 * F109MF w ^ (5 - t.2.1))) *
                (ModularForm.eta (w : ℂ) ^ (24 - 2 * (5 - t.2.2.1)) *
                  ModularForm.eta (109 * (w : ℂ)) ^ (2 * (5 - t.2.2.1))))) := by
        intro t ht
        have ⟨hiT, hi5, hj⟩ := cY109_bound t ht
        have heta : eta109 (5 - t.2.2.1) (by omega) w = t109 w ^ t.2.2.1 * eta109 5 (by decide) w := by
          have := eta109_eq_t109_pow_mul (r := 5 - t.2.2.1) (s := 5) (by omega) (by decide) (by omega) w
          rwa [show 5 - (5 - t.2.2.1) = t.2.2.1 by omega] at this
        rw [← eta109_apply (5 - t.2.2.1) (by omega) w, heta]
        rcases t with ⟨b, i, j, c⟩
        dsimp only at hiT hi5 hj ⊢
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hFpow : F109MF w ^ 5 = F109MF w ^ i * F109MF w ^ (5 - i) := by
            rw [← pow_add, Nat.add_sub_of_le hi5]
          have hdPow : (d109 w ^ 2) ^ 5 = (d109 w ^ 2) ^ i * (d109 w ^ 2) ^ (5 - i) := by
            rw [← pow_add, Nat.add_sub_of_le hi5]
          have hp : F109MF w ^ i * A109 w ^ i = G109MF w ^ i * (d109 w ^ 2) ^ i := by
            rw [← mul_pow, hFA, mul_pow]
          rw [hFpow, hdPow]
          calc F109MF w ^ i * F109MF w ^ (5 - i) * phi109MF w * eta109 5 (by decide) w *
                ((c : ℂ) * (A109 w ^ i * (d109 w ^ 2) ^ (5 - i) * t109 w ^ j))
              = (F109MF w ^ i * A109 w ^ i) * F109MF w ^ (5 - i) * phi109MF w *
                (d109 w ^ 2) ^ (5 - i) * (c : ℂ) * (t109 w ^ j * eta109 5 (by decide) w) := by ring
            _ = (G109MF w ^ i * (d109 w ^ 2) ^ i) * F109MF w ^ (5 - i) * phi109MF w *
                (d109 w ^ 2) ^ (5 - i) * (c : ℂ) * (t109 w ^ j * eta109 5 (by decide) w) := by rw [hp]
            _ = _ := by ring
        · simp only [↓reduceIte]
          have hi3 : i ≤ 3 := hiT rfl
          have hFpow : F109MF w ^ 5 = F109MF w ^ 2 * (F109MF w ^ i * F109MF w ^ (3 - i)) := by
            rw [← pow_add, Nat.add_sub_of_le hi3, ← pow_add]
          have hdPow : (d109 w ^ 2) ^ 5 = d109 w ^ 4 * ((d109 w ^ 2) ^ i * (d109 w ^ 2) ^ (3 - i)) := by
            rw [← pow_add, Nat.add_sub_of_le hi3]; ring
          have hp : F109MF w ^ i * A109 w ^ i = G109MF w ^ i * (d109 w ^ 2) ^ i := by
            rw [← mul_pow, hFA, mul_pow]
          rw [hFpow, hdPow]
          calc F109MF w ^ 2 * (F109MF w ^ i * F109MF w ^ (3 - i)) * phi109MF w * eta109 5 (by decide) w *
                ((c : ℂ) * ((2 * denom109.C w + A109 w * d109 w) * d109 w *
                  A109 w ^ i * (d109 w ^ 2) ^ (3 - i) * t109 w ^ j))
              = (F109MF w ^ 2 * phi109MF w * (2 * denom109.C w + A109 w * d109 w)) * d109 w *
                (F109MF w ^ i * A109 w ^ i) * F109MF w ^ (3 - i) *
                (d109 w ^ 2) ^ (3 - i) * (c : ℂ) * (t109 w ^ j * eta109 5 (by decide) w) := by ring
            _ = (2 * h109MF w * d109 w ^ 3) * d109 w *
                (G109MF w ^ i * (d109 w ^ 2) ^ i) * F109MF w ^ (3 - i) *
                (d109 w ^ 2) ^ (3 - i) * (c : ℂ) * (t109 w ^ j * eta109 5 (by decide) w) := by rw [hFC, hp]
            _ = _ := by ring
      have hsum_mul : ∀ (c : ℂ) (l : List ℂ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l with
        | nil => simp
        | cons a l ih => simp [mul_add, ih]
      dsimp only [R]
      simp only [Function.comp_apply]
      rw [hsum_mul, List.map_map]
      have heq_l : (cY109.map ((F109MF w ^ 5 * phi109MF w * eta109 5 (by decide) w * ·) ∘ fun t ↦
            if t.1 then
              (t.2.2.2 : ℂ) * ((2 * denom109.C w + A109 w * d109 w) * d109 w *
                A109 w ^ t.2.1 * (d109 w ^ 2) ^ (3 - t.2.1) * t109 w ^ t.2.2.1)
            else
              (t.2.2.2 : ℂ) * (A109 w ^ t.2.1 * (d109 w ^ 2) ^ (5 - t.2.1) * t109 w ^ t.2.2.1))) =
          (cY109.map fun t ↦
            if t.1 then
              (2 * (t.2.2.2 : ℂ)) * ((h109MF w * (G109MF w ^ t.2.1 * F109MF w ^ (3 - t.2.1))) *
                (ModularForm.eta (w : ℂ) ^ (24 - 2 * (5 - t.2.2.1)) *
                  ModularForm.eta (109 * (w : ℂ)) ^ (2 * (5 - t.2.2.1))))
            else
              (t.2.2.2 : ℂ) * ((phi109MF w * (G109MF w ^ t.2.1 * F109MF w ^ (5 - t.2.1))) *
                (ModularForm.eta (w : ℂ) ^ (24 - 2 * (5 - t.2.2.1)) *
                  ModularForm.eta (109 * (w : ℂ)) ^ (2 * (5 - t.2.2.1))))).map ((d109 w ^ 2) ^ 5 * ·) := by
        rw [List.map_map]
        exact List.map_congr_left fun t ht ↦ hterm t ht
      rw [heq_l, ← hsum_mul, h0, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hF) hφ) hη5)
  have hA_c := continuousAt_comp_ofComplex_109 mdiff_A109 τ
  have hC_c := continuousAt_comp_ofComplex_109 denom109.hC.mdiff τ
  have hd_c := continuousAt_comp_ofComplex_109 isGamma0Fn_d109.mdiff τ
  have ht_c := continuousAt_comp_ofComplex_109 mdiff_t109 τ
  have hR_c : ContinuousAt R (τ : ℂ) :=
    continuousAt_list_sum_109 cY109 _ (τ : ℂ) fun t _ ↦ by
      cases t.1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> fun_prop
  have : (𝓝[U109d] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U109d τ)
  have hR0 := tendsto_nhds_unique (hR_c.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hRU z hz).symm))
  simpa [R, Function.comp_apply, ofComplex_apply] using hR0

/-- Linear `Y`-relation at `τ₁`: `Y · (32 + 48x − 23x² + x³) − 2√−7 · (32 + 56x + 9x² − 25x³ + 5x⁴) = 0`. -/
private theorem y_lin_tau109Neg7 :
    let x := A109 tau109Neg7 / d109 tau109Neg7 ^ 2
    let Y := (2 * denom109.C tau109Neg7 + A109 tau109Neg7 * d109 tau109Neg7) / d109 tau109Neg7 ^ 3
    Y * (32 + 48 * x - 23 * x ^ 2 + x ^ 3) -
      (2 * s7) * (32 + 56 * x + 9 * x ^ 2 - 25 * x ^ 3 + 5 * x ^ 4) = 0 := by
  have hd : d109 tau109Neg7 ≠ 0 := d109_tau109Neg7_ne_zero
  have hd2 : d109 tau109Neg7 ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hd3 : d109 tau109Neg7 ^ 3 ≠ 0 := pow_ne_zero 3 hd
  set x := A109 tau109Neg7 / d109 tau109Neg7 ^ 2
  set Y := (2 * denom109.C tau109Neg7 + A109 tau109Neg7 * d109 tau109Neg7) / d109 tau109Neg7 ^ 3
  have hA : A109 tau109Neg7 = x * d109 tau109Neg7 ^ 2 := by
    simp only [x]; rw [div_mul_cancel₀ _ hd2]
  have hY : 2 * denom109.C tau109Neg7 + A109 tau109Neg7 * d109 tau109Neg7 = Y * d109 tau109Neg7 ^ 3 := by
    simp only [Y]; rw [div_mul_cancel₀ _ hd3]
  have h0 := y_vanish_all_109 tau109Neg7
  simp only [cY109, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Bool.false_eq_true, ↓reduceIte, t109_tau109Neg7] at h0
  rw [hY, hA] at h0
  have hfac : (d109 tau109Neg7 ^ 2) ^ 5 * ((106 - 72 * s7) *
      (Y * (32 + 48 * x - 23 * x ^ 2 + x ^ 3) -
        (2 * s7) * (32 + 56 * x + 9 * x ^ 2 - 25 * x ^ 3 + 5 * x ^ 4))) = 0 := by
    linear_combination h0 - (d109 tau109Neg7 ^ 2) ^ 5 *
      (Y * (-28 * x ^ 3 - 76 * x ^ 2 + 276 * x + 400) + 32 * s7 ^ 2 +
        s7 * (Y * (8 * x ^ 3 - 24 * x ^ 2 + 24 * x - 32) - 40 * x ^ 4 + 200 * x ^ 3 -
          72 * x ^ 2 - 448 * x - 544) -
        180 * x ^ 4 + 900 * x ^ 3 - 324 * x ^ 2 - 2016 * x - 1376) * s7_sq
  have hne1 : (d109 tau109Neg7 ^ 2) ^ 5 ≠ 0 := pow_ne_zero 5 hd2
  have hne2 : (106 - 72 * s7 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne1)).resolve_left hne2

/-- **`x₁₀₉(τ₁) = 0`**, proved purely algebraically by Bézout elimination of `pE109` and `Qw109`. -/
theorem x109_tau109Neg7 : A109 tau109Neg7 / d109 tau109Neg7 ^ 2 = 0 := by
  set x : ℂ := A109 tau109Neg7 / d109 tau109Neg7 ^ 2
  set y : ℂ := denom109.C tau109Neg7 / d109 tau109Neg7 ^ 3
  set Y : ℂ := (2 * denom109.C tau109Neg7 + A109 tau109Neg7 * d109 tau109Neg7) / d109 tau109Neg7 ^ 3
  have hd : d109 tau109Neg7 ≠ 0 := d109_tau109Neg7_ne_zero
  have hd2 : d109 tau109Neg7 ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hA : A109 tau109Neg7 = x * d109 tau109Neg7 ^ 2 := by
    simp only [x]; rw [div_mul_cancel₀ _ hd2]
  have hY_eq : Y = 2 * y + x := by
    simp only [Y, y, x]; field_simp [hd]
  have hweq := denom109.equation_div hd
  rw [Affine.equation_iff] at hweq
  simp only [denom109_A, denom109_d, E109Q, curve109a1, WeierstrassCurve.baseChange,
    map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, eq_ratCast] at hweq
  change y ^ 2 + 1 * x * y + 0 * y = x ^ 3 + (-1) * x ^ 2 + (-8) * x + (-7) at hweq
  have hYsq : Y ^ 2 = 4 * x ^ 3 - 3 * x ^ 2 - 32 * x - 28 := by
    rw [hY_eq]; linear_combination 4 * hweq
  have hQw : evalZ7Poly Qw109 x = 0 := by
    have hlin := y_lin_tau109Neg7
    dsimp only at hlin
    have hsq : Y ^ 2 * (32 + 48 * x - 23 * x ^ 2 + x ^ 3) ^ 2 +
        28 * (32 + 56 * x + 9 * x ^ 2 - 25 * x ^ 3 + 5 * x ^ 4) ^ 2 = 0 := by
      have h1 : (Y * (32 + 48 * x - 23 * x ^ 2 + x ^ 3)) ^ 2 =
          ((2 * s7) * (32 + 56 * x + 9 * x ^ 2 - 25 * x ^ 3 + 5 * x ^ 4)) ^ 2 := by
        rw [sub_eq_zero.mp hlin]
      linear_combination h1 + 4 * (32 + 56 * x + 9 * x ^ 2 - 25 * x ^ 3 + 5 * x ^ 4) ^ 2 * s7_sq
    rw [hYsq] at hsq
    simp only [Qw109, evalZ7Poly, z7ToC]
    push_cast
    linear_combination hsq
  have hpE : evalZ7Poly pE109 x = 0 := by
    rw [← eval_pE109_eq]
    have h0 := e4_vanish_all_109 tau109Neg7
    have hE4_ne : ModularForm.E₄ tau0 ≠ 0 := E₄_tau0_ne_zero_of_j
    have hsum_mul : ∀ (c : ℂ) (l : List ℂ), c * l.sum = (l.map (c * ·)).sum := by
      intro c l; induction l with
      | nil => simp
      | cons a l ih => simp [mul_add, ih]
    have hfac : (d109 tau109Neg7 ^ 2) ^ 8 * ModularForm.E₄ tau0 *
        (cE109.map fun t ↦ (t.2.2.2 : ℂ) *
          ((if t.1 then (-9 + 2 * s7) ^ 4 else 1) * (x ^ t.2.1 * (-9 + 2 * s7) ^ t.2.2.1))).sum = 0 := by
      rw [hsum_mul, List.map_map, ← h0]
      exact congrArg List.sum (List.map_congr_left fun t ht ↦ by
        have hi := (cE109_bound t ht).1
        rw [Function.comp_apply, hA, t109_tau109Neg7, E₄_tau109Neg7, E₄_scale109_tau109Neg7, mul_pow]
        have hdPow : (d109 tau109Neg7 ^ 2) ^ 8 =
            (d109 tau109Neg7 ^ 2) ^ t.2.1 * (d109 tau109Neg7 ^ 2) ^ (8 - t.2.1) := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        rw [hdPow]
        cases t.1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring)
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (pow_ne_zero 8 hd2) hE4_ne)
  have hbez := congrArg (fun ps ↦ evalZ7Poly ps x) bezout_pE109_Qw109
  rw [evalZ7Poly_add, evalZ7Poly_mul, evalZ7Poly_mul, hpE, hQw, mul_zero, mul_zero, add_zero] at hbez
  simp only [evalZ7Poly, z7ToC] at hbez
  push_cast at hbez
  have hD_ne : (D_bez109 : ℂ) ≠ 0 := by norm_num [D_bez109]
  have hxeq : (D_bez109 : ℂ) * x = 0 := by linear_combination -hbez
  exact (mul_eq_zero.mp hxeq).resolve_left hD_ne

/-- **`y₁₀₉(τ₁) = √−7`**, directly from the linear `Y`-relation at `x = 0`. -/
theorem y109_tau109Neg7 : denom109.C tau109Neg7 / d109 tau109Neg7 ^ 3 = s7 := by
  have hd : d109 tau109Neg7 ≠ 0 := d109_tau109Neg7_ne_zero
  have hx := x109_tau109Neg7
  have hlin := y_lin_tau109Neg7
  dsimp only at hlin
  rw [hx] at hlin
  have hY : (2 * denom109.C tau109Neg7 + A109 tau109Neg7 * d109 tau109Neg7) / d109 tau109Neg7 ^ 3 =
      2 * s7 := by linear_combination hlin / 32
  have hA0 : A109 tau109Neg7 = 0 := by
    have := div_eq_zero_iff.mp hx
    exact this.resolve_right (pow_ne_zero 2 hd)
  rw [hA0, zero_mul, add_zero] at hY
  linear_combination hY / 2

/-! ## Complex conjugation relation at `tau109Neg7` -/

/-- `γ_J = (−4 −3; 327 245) ∈ Γ₀(109)` satisfying `w₁₀₉(γ_J • τ₁) = J • τ₁`. -/
def gammaJ109 : SL(2, ℤ) := ⟨!![-4, -3; 327, 245], by norm_num [Matrix.det_fin_two_of]⟩

theorem gammaJ109_mem : gammaJ109 ∈ Gamma0 109 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  change (109 : ℤ) ∣ 327
  exact ⟨3, by norm_num⟩

theorem fricke_gammaJ109_tau109Neg7 :
    fricke 109 (gammaJ109 • tau109Neg7) = UpperHalfPlane.J • tau109Neg7 := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_specialLinearGroup_apply, coe_J_smul, coe_tau109Neg7]
  simp only [gammaJ109, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  have hs7_conj : starRingEnd ℂ s7 = -s7 := by simp [s7]
  simp only [map_div₀, map_add, map_neg, map_ofNat, hs7_conj]
  have h2 : (327 : ℂ) * ((-159 + s7) / 218) + 245 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  have h4 : (13 + 3 * s7 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  have hgam : ((-4 : ℂ) * ((-159 + s7) / 218) + -3) / ((327 : ℂ) * ((-159 + s7) / 218) + 245) =
      (-18 - 4 * s7) / (109 * (13 + 3 * s7)) := by
    rw [div_eq_div_iff h2 (mul_ne_zero (by norm_num) h4)]
    ring
  have hnum : (-18 - 4 * s7 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s7_im] at this
  rw [hgam]
  field_simp [hnum, h4]
  linear_combination 4 * s7_sq

/-- **Conjugation relation at `tau109Neg7`**: `conj(param(τ₁)) = −param(τ₁)` (`T₀ = O`). -/
theorem hconj_tau109Neg7 :
    conjPointC E109Q (bridge109.param tau109Neg7) =
      (-1 : ℤ) • bridge109.param tau109Neg7 + ratPointC E109Q fricke109.T₀ := by
  change conjPointC E109Q (denom109.base.param tau109Neg7) = _
  rw [← denom109.param_J_smul_of_d_ne_zero d109_tau109Neg7_ne_zero, ← fricke_gammaJ109_tau109Neg7]
  exact (fricke109.param_fricke (gammaJ109 • tau109Neg7)).trans
    (by rw [bridge109.param_smul gammaJ109 gammaJ109_mem tau109Neg7])

/-! ## The explicit `Kneg7`-rational Heegner point `yK109` and `heckeBaseOne109` -/

theorem nonsingular_yK109 :
    (E109Q⁄Kneg7).toAffine.Nonsingular (0 : Kneg7) (⟨-1, 2⟩ : Kneg7) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp only [E109Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
  refine ⟨?_, ?_⟩
  · ext <;> simp [pow_succ] <;> norm_num
  · right
    intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him

/-- **The explicit CM Heegner point `yK109 = (0, 2ω − 1) = (0, √−7) ∈ (E109Q⁄Kneg7)(Kneg7)`.** -/
def yK109 : (E109Q⁄Kneg7).toAffine.Point :=
  .some (0 : Kneg7) (⟨-1, 2⟩ : Kneg7) nonsingular_yK109

theorem mapPointKToC_yK109 :
    mapPointKToC E109Q Kneg7 ιKneg7 yK109 = bridge109.param tau109Neg7 := by
  obtain ⟨h1, e1⟩ := mapPointKToC_some E109Q Kneg7 ιKneg7 nonsingular_yK109
  obtain ⟨h2, e2⟩ := param_eq_some_109 tau109Neg7 d109_tau109Neg7_ne_zero
  rw [yK109, e1, e2, Affine.Point.some.injEq, x109_tau109Neg7, y109_tau109Neg7, map_zero, ιKneg7_mk]
  constructor
  · rfl
  · push_cast; ring

end TauTrack.Level109
