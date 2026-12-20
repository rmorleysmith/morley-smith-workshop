/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level73.Instance73
public import TauTrack.Level73.BaseCert73
public import TauTrack.HeegnerBridge.Instances.SplitNeg2
import all Mathlib.SetTheory.ZFC.PSet
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.WordFiltration.Basic
import TauCeti.FieldTheory.Minpoly
import TauCeti.RingTheory.Etale.FlatUnramified
import TauCeti.RingTheory.IntegralClosure.IntegralRestrict
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Norm.Henselian
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.RingTheory.Unramified.Section.Idempotent

/-!
# The CM base point of `73a1` over `Kneg2 = ℚ(√−2)`

Evaluates `denom73` at the conductor-1 CM point `τ₁ = (−12 + i√2) / 73 ∈ ℍ` of discriminant `−8`
(`Kneg2 = ℚ(√−2)`), builds the split-prime data `H73Neg2 : HeegnerPrime Kneg2 73`
(`73 = (1 − 6ω)(1 + 6ω)`), and algebraically pins the exact `Kneg2`-rational Heegner point:

* `yK73 = ((1 + 3ω)/2, (−2 + 3ω)/4) ∈ (E73Q⁄Kneg2)(Kneg2)`.
* `t73_tau73Neg2`: `t₇₃(τ₁) = −1 + 6 i√2` via `τ₁ = (−1 0; 6 −1) • i√2` and `etaSq_smul`,
  giving `d₇₃(τ₁) = −22 + 78 i√2 ≠ 0` and `d₇₃(w₇₃ τ₁) = −22 − 78 i√2 ≠ 0`.
* `x73_tau73Neg2`: `A₇₃(τ₁) / d₇₃(τ₁)² = (1 + 3 i√2) / 2`, proved purely algebraically by
  extending `Cert73.apply_PXt73` and `BaseCert73.apply_E4_73` across `closure U73` and eliminating
  `X = 4x − 3` via an explicit `ℤ[√−2]` Bézout identity.
* `y73_tau73Neg2`: `C₇₃(τ₁) / d₇₃(τ₁)³ = (−2 + 3 i√2) / 4`, proved purely algebraically from
  `BaseCert73.apply_Y73` extended across `closure U73`.
* `hconj_tau73Neg2`: `conj(param(τ₁)) = −param(τ₁) + (3/4, −3/8)`, from
  `w₇₃(γ_J • τ₁) = J • τ₁` with `γ_J = (−6 −1; 73 12) ∈ Γ₀(73)`.
* `mapPointKToC_yK73`, `hlat_top_73`, `hlat_bot_73`: all inputs to `DenomBaseOne.ofEtaUnitPoly`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex NumberField QuadraticAlgebra Matrix Matrix.SpecialLinearGroup WeierstrassCurve
open CongruenceSubgroup Filter Topology ModularForm
open TauCeti TauCeti.ModularForm TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.BaseOne TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom TauTrack.Kolyvagin TauTrack.PeriodBridge
open scoped MatrixGroups PeriodPair Real NumberField Manifold

noncomputable section

namespace TauTrack.Level73

attribute [local instance] TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2

private theorem fact_prime_73_bp : Fact (Nat.Prime 73) := ⟨prime_73⟩
attribute [local instance] fact_prime_73_bp

/-! ## Split prime `73 = (1 − 6ω)(1 + 6ω)` and conductor-1 CM point `τ₁ = (−12 + i√2)/73` -/

/-- `π₇₃ = 1 − 6ω ∈ 𝓞 Kneg2` (norm `73`). -/
def π73Neg2 : 𝓞 Kneg2 := 1 - 6 * ωIntNeg2

/-- `π₇₃' = 1 + 6ω ∈ 𝓞 Kneg2` (norm `73`). -/
def π73Neg2' : 𝓞 Kneg2 := 1 + 6 * ωIntNeg2

theorem π73Neg2_mul : π73Neg2 * π73Neg2' = (73 : 𝓞 Kneg2) := by
  have hsq := ωIntNeg2_sq
  simp only [π73Neg2, π73Neg2']
  linear_combination -36 * hsq

theorem absNorm_π73Neg2 : Ideal.absNorm (Ideal.span {π73Neg2}) = 73 := by
  rw [Ideal.absNorm_span_singleton]
  have h : π73Neg2 = ((1 : ℤ) : 𝓞 Kneg2) + ((-6 : ℤ) : 𝓞 Kneg2) * ωIntNeg2 := by
    simp [π73Neg2]; ring
  rw [h, algebraNorm_int_coords_Kneg2]
  norm_num

theorem absNorm_π73Neg2' : Ideal.absNorm (Ideal.span {π73Neg2'}) = 73 := by
  rw [Ideal.absNorm_span_singleton]
  have h : π73Neg2' = ((1 : ℤ) : 𝓞 Kneg2) + ((6 : ℤ) : 𝓞 Kneg2) * ωIntNeg2 := by
    simp [π73Neg2']
  rw [h, algebraNorm_int_coords_Kneg2]
  norm_num

/-- The split-prime data `H73Neg2 : HeegnerPrime Kneg2 73` with `𝔫 = (1 − 6ω)`, `𝔫' = (1 + 6ω)`. -/
def H73Neg2 : HeegnerPrime Kneg2 73 where
  𝔫 := Ideal.span {π73Neg2}
  𝔫' := Ideal.span {π73Neg2'}
  absNorm_𝔫 := absNorm_π73Neg2
  absNorm_𝔫' := absNorm_π73Neg2'

theorem H73Neg2_mul : H73Neg2.𝔫 * H73Neg2.𝔫' = Ideal.span {(73 : 𝓞 Kneg2)} := by
  change Ideal.span {π73Neg2} * Ideal.span {π73Neg2'} = _
  rw [Ideal.span_singleton_mul_span_singleton, π73Neg2_mul]

theorem H73Neg2_ne : H73Neg2.𝔫 ≠ H73Neg2.𝔫' := by
  intro heq
  change Ideal.span {π73Neg2} = Ideal.span {π73Neg2'} at heq
  have hmem : (2 : 𝓞 Kneg2) ∈ Ideal.span {π73Neg2} := by
    have h1 : π73Neg2 ∈ Ideal.span {π73Neg2} := Ideal.subset_span rfl
    have h2 : π73Neg2' ∈ Ideal.span {π73Neg2} := heq ▸ Ideal.subset_span rfl
    have hsum : π73Neg2 + π73Neg2' = (2 : 𝓞 Kneg2) := by simp [π73Neg2, π73Neg2']; ring
    rw [← hsum]
    exact Ideal.add_mem _ h1 h2
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  have hnorm := congrArg (fun x : 𝓞 Kneg2 ↦ (Algebra.norm ℤ x).natAbs) hc
  rw [map_mul, Int.natAbs_mul] at hnorm
  have h2 : (Algebra.norm ℤ (2 : 𝓞 Kneg2)).natAbs = 4 := by
    have h2e : (2 : 𝓞 Kneg2) = ((2 : ℤ) : 𝓞 Kneg2) + ((0 : ℤ) : 𝓞 Kneg2) * ωIntNeg2 := by simp
    rw [h2e, algebraNorm_int_coords_Kneg2]; norm_num
  have h73 : (Algebra.norm ℤ π73Neg2).natAbs = 73 := by
    rw [← Ideal.absNorm_span_singleton]; exact absNorm_π73Neg2
  rw [h2, h73] at hnorm
  have hdvd : 73 ∣ 4 := ⟨(Algebra.norm ℤ c).natAbs, hnorm⟩
  norm_num at hdvd

/-- The conductor-1 CM base point `τ₁ = (−12 + i√2) / 73 ∈ ℍ`. -/
def tau73Neg2 : ℍ :=
  ⟨(-12 + s2C) / 73, by simp [s2C, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]⟩

@[simp]
theorem coe_tau73Neg2 : (tau73Neg2 : ℂ) = (-12 + s2C) / 73 := rfl

theorem hlat_top_73 :
    ((scaleGL 73 • tau73Neg2).periodPair.lattice : Set ℂ) =
      ιKneg2 '' (Set.range (algebraMap (𝓞 Kneg2) Kneg2)) := by
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    refine ⟨(⟨((n - 12 * m : ℤ) : ℚ), (m : ℚ)⟩ : Kneg2),
      ⟨⟨⟨((n - 12 * m : ℤ) : ℚ), (m : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩, rfl⟩, ?_⟩
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau73Neg2]
    push_cast; ring
  · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 y
    refine PeriodPair.mem_lattice.mpr ⟨b, a + 12 * b, ?_⟩
    change _ = ιKneg2 (y : Kneg2)
    rw [hab]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, coe_scaleGL_smul, coe_tau73Neg2]
    push_cast; ring

theorem hlat_bot_73 :
    (((Units.mk0 (73 : ℂ) (by norm_num)) • tau73Neg2.periodPair).lattice : Set ℂ) =
      ιKneg2 '' (algebraMap (𝓞 Kneg2) Kneg2 '' (H73Neg2.𝔫' : Set (𝓞 Kneg2))) := by
  have hπ' : (π73Neg2' : Kneg2) = ⟨(1 : ℚ), (6 : ℚ)⟩ := by
    simp only [π73Neg2', map_add, map_one, map_mul, map_ofNat, coe_ωIntNeg2]
    ext <;> simp
  ext z; constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    let c : 𝓞 Kneg2 := ⟨⟨(n : ℚ), ((m - 6 * n : ℤ) : ℚ)⟩, isIntegral_mk_int_Kneg2 _ _⟩
    refine ⟨(π73Neg2' * c : 𝓞 Kneg2),
      ⟨π73Neg2' * c, Ideal.mul_mem_right c _ (Ideal.subset_span rfl), rfl⟩, ?_⟩
    have hpc : ((π73Neg2' * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((73 * n - 12 * m : ℤ) : ℚ), (m : ℚ)⟩ := by
      change (π73Neg2' : Kneg2) * (c : Kneg2) = _
      rw [hπ']
      change (⟨1, 6⟩ : Kneg2) * ⟨(n : ℚ), ((m - 6 * n : ℤ) : ℚ)⟩ = _
      ext
      · change (1 : ℚ) * (n : ℤ) + (-2) * 6 * (m - 6 * n : ℤ) = (73 * n - 12 * m : ℤ)
        push_cast; ring
      · change (1 : ℚ) * (m - 6 * n : ℤ) + 6 * (n : ℤ) + 0 * 6 * (m - 6 * n : ℤ) = (m : ℤ)
        push_cast; ring
    change ιKneg2 ((π73Neg2' * c : 𝓞 Kneg2) : Kneg2) = _
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tau73Neg2]
    push_cast; ring
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨a, b, hab⟩ := exists_int_coords_Kneg2 c
    refine PeriodPair.mem_lattice.mpr ⟨6 * a + b, a, ?_⟩
    have hpc : ((π73Neg2' * c : 𝓞 Kneg2) : Kneg2) =
        ⟨((a - 12 * b : ℤ) : ℚ), ((6 * a + b : ℤ) : ℚ)⟩ := by
      change (π73Neg2' : Kneg2) * (c : Kneg2) = _
      rw [hπ', hab]
      ext
      · change (1 : ℚ) * a + (-2) * 6 * b = (a - 12 * b : ℤ); push_cast; ring
      · change (1 : ℚ) * b + 6 * a + 0 * 6 * b = (6 * a + b : ℤ); push_cast; ring
    change _ = ιKneg2 ((π73Neg2' * c : 𝓞 Kneg2) : Kneg2)
    rw [hpc]
    simp only [ιKneg2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_intCast,
      PeriodPair.smul_ω₁, PeriodPair.smul_ω₂, Units.val_mk0, UpperHalfPlane.periodPair_ω₁,
      UpperHalfPlane.periodPair_ω₂, coe_tau73Neg2]
    push_cast; ring

/-! ## `SL₂(ℤ)` transformations, `t₇₃(τ₁) = −1 + 6 i√2`, `d₇₃(τ₁)`, and `E₄(τ₁)` -/

/-- `γ₇₃ = (−1 0; 6 −1) ∈ SL₂(ℤ)` satisfying `γ₇₃ • i√2 = τ₁`. -/
def gamma73Neg2 : SL(2, ℤ) := ⟨!![-1, 0; 6, -1], by norm_num [Matrix.det_fin_two_of]⟩

def tMinusTwelve : SL(2, ℤ) := ⟨!![1, -12; 0, 1], by norm_num [Matrix.det_fin_two_of]⟩

private theorem denom_gamma73Neg2 : denom gamma73Neg2 tau0Neg2 = 6 * s2C - 1 := by
  rw [ModularGroup.denom_apply, coe_tau0Neg2]
  simp [gamma73Neg2]
  ring

private theorem denom_tMinusTwelve : denom tMinusTwelve tau0Neg2 = 1 := by
  rw [ModularGroup.denom_apply]
  simp [tMinusTwelve]

private theorem nu73_ne_zero : (6 * s2C - 1 : ℂ) ≠ 0 := by
  intro h
  have him : (6 * s2C - 1 : ℂ).im = 0 := by rw [h]; simp
  simp [s2C] at him

theorem gamma73Neg2_smul : gamma73Neg2 • tau0Neg2 = tau73Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_tau73Neg2]
  simp only [gamma73Neg2, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  rw [div_eq_div_iff (by convert nu73_ne_zero) (by norm_num)]
  linear_combination -6 * s2C_sq

theorem scale73_smul_tau73Neg2 : scaleGL 73 • tau73Neg2 = tMinusTwelve • tau0Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_scaleGL_smul, coe_specialLinearGroup_apply, coe_tau73Neg2]
  simp only [tMinusTwelve, coe_tau0Neg2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  ring

private theorem etaSqExp_gamma73 : etaSqExp gamma73Neg2 = etaSqExp tMinusTwelve := by
  simp only [etaSqExp, gamma73Neg2, tMinusTwelve,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  decide

theorem etaSq_tau73Neg2 :
    etaSq tau73Neg2 = (-1 + 6 * s2C) * etaSq (scaleGL 73 • tau73Neg2) := by
  rw [scale73_smul_tau73Neg2, ← gamma73Neg2_smul, etaSq_smul, etaSq_smul, etaSqExp_gamma73,
    denom_gamma73Neg2, denom_tMinusTwelve]
  ring

/-- **`t₇₃(τ₁) = −1 + 6 i√2`**. -/
theorem t73_tau73Neg2 : t73 tau73Neg2 = -1 + 6 * s2C := by
  have hcoe : (73 : ℂ) * (tau73Neg2 : ℂ) = ((scaleGL 73 • tau73Neg2 : ℍ) : ℂ) := by
    rw [coe_scaleGL_smul]; norm_num
  rw [t73_eq_sq, div_pow, hcoe]
  change etaSq tau73Neg2 / etaSq (scaleGL 73 • tau73Neg2) = _
  rw [etaSq_tau73Neg2]
  have hne : etaSq (scaleGL 73 • tau73Neg2) ≠ 0 := by
    rw [etaSq, ← hcoe]
    refine pow_ne_zero 2 (ModularForm.eta_ne_zero ?_)
    show (0 : ℝ) < (73 * (tau73Neg2 : ℂ)).im
    rw [show (73 : ℂ) = ((73 : ℝ) : ℂ) from rfl, Complex.im_ofReal_mul]
    exact mul_pos (by norm_num) tau73Neg2.im_pos
  exact mul_div_cancel_right₀ _ hne

theorem d73_tau73Neg2 : d73 tau73Neg2 = -22 + 78 * s2C := by
  rw [d73_eq, t73_tau73Neg2]
  linear_combination 36 * s2C_sq

theorem d73_tau73Neg2_ne_zero : d73 tau73Neg2 ≠ 0 := by
  rw [d73_tau73Neg2]
  intro h
  have := congrArg Complex.im h
  simp [s2C] at this

theorem t73_fricke_tau73Neg2 : t73 (fricke 73 tau73Neg2) = -1 - 6 * s2C := by
  rw [t73_fricke, t73_tau73Neg2]
  have hne : (-1 + 6 * s2C : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s2C] at this
  rw [div_eq_iff hne]
  linear_combination 36 * s2C_sq

theorem d73_fricke_tau73Neg2 : d73 (fricke 73 tau73Neg2) = -22 - 78 * s2C := by
  rw [d73_eq, t73_fricke_tau73Neg2]
  linear_combination 36 * s2C_sq

theorem d73_fricke_tau73Neg2_ne_zero : d73 (fricke 73 tau73Neg2) ≠ 0 := by
  rw [d73_fricke_tau73Neg2]
  intro h
  have := congrArg Complex.im h
  simp [s2C] at this

theorem E₄_scale73_tau73Neg2 :
    ModularForm.E₄ (scaleGL 73 • tau73Neg2) = ModularForm.E₄ tau0Neg2 := by
  rw [scale73_smul_tau73Neg2, E₄_smul, denom_tMinusTwelve]
  simp

theorem E₄_tau73Neg2 :
    ModularForm.E₄ tau73Neg2 = (-1 + 6 * s2C) ^ 4 * ModularForm.E₄ tau0Neg2 := by
  rw [← gamma73Neg2_smul, E₄_smul, denom_gamma73Neg2]
  ring

/-! ## Purely algebraic `ℤ[√−2]` polynomial elimination for `x₇₃(τ₁) = (1 + 3 i√2)/2` -/

private def z2Add (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
private def z2Mul (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 * q.1 - 2 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)
private def z2Pow (p : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => z2Mul (z2Pow p n) p

private def z2ToC (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * s2C

private theorem z2ToC_add (p q : ℤ × ℤ) : z2ToC (z2Add p q) = z2ToC p + z2ToC q := by
  simp only [z2ToC, z2Add]; push_cast; ring

private theorem z2ToC_mul (p q : ℤ × ℤ) : z2ToC (z2Mul p q) = z2ToC p * z2ToC q := by
  simp only [z2ToC, z2Mul]; push_cast
  linear_combination -(p.2 : ℂ) * (q.2 : ℂ) * s2C_sq

private theorem z2ToC_pow (p : ℤ × ℤ) (n : ℕ) : z2ToC (z2Pow p n) = z2ToC p ^ n := by
  induction n with
  | zero => simp [z2Pow, z2ToC]
  | succ n ih => rw [z2Pow, z2ToC_mul, ih, pow_succ]

private def evalZ2Poly (l : List (ℤ × ℤ)) (X : ℂ) : ℂ :=
  match l with
  | [] => 0
  | c :: cs => z2ToC c + X * evalZ2Poly cs X

private def z2PolyAdd : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => z2Add p q :: z2PolyAdd ps qs

private def z2PolyScale (c : ℤ × ℤ) (ps : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  ps.map (z2Mul c)

private def z2PolyMul : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | [], _ => []
  | p :: ps, qs => z2PolyAdd (z2PolyScale p qs) ((0, 0) :: z2PolyMul ps qs)

private theorem evalZ2Poly_add (ps qs : List (ℤ × ℤ)) (X : ℂ) :
    evalZ2Poly (z2PolyAdd ps qs) X = evalZ2Poly ps X + evalZ2Poly qs X := by
  induction ps generalizing qs with
  | nil => simp [z2PolyAdd, evalZ2Poly]
  | cons p ps ih =>
    cases qs with
    | nil => simp [z2PolyAdd, evalZ2Poly]
    | cons q qs =>
      simp only [z2PolyAdd, evalZ2Poly, z2ToC_add, ih]
      ring

private theorem evalZ2Poly_scale (c : ℤ × ℤ) (ps : List (ℤ × ℤ)) (X : ℂ) :
    evalZ2Poly (z2PolyScale c ps) X = z2ToC c * evalZ2Poly ps X := by
  induction ps with
  | nil => simp [z2PolyScale, evalZ2Poly]
  | cons p ps ih =>
    simp only [z2PolyScale, List.map_cons, evalZ2Poly, z2ToC_mul] at ih ⊢
    rw [ih]; ring

private theorem evalZ2Poly_mul (ps qs : List (ℤ × ℤ)) (X : ℂ) :
    evalZ2Poly (z2PolyMul ps qs) X = evalZ2Poly ps X * evalZ2Poly qs X := by
  induction ps with
  | nil => simp [z2PolyMul, evalZ2Poly]
  | cons p ps ih =>
    simp only [z2PolyMul, evalZ2Poly_add, evalZ2Poly_scale, evalZ2Poly, z2ToC, ih]
    push_cast; ring

private def coeffOfPXt (i : ℕ) : ℤ × ℤ :=
  (cPXt73.filter fun t ↦ t.1 == i).foldl
    (fun acc t ↦ z2Add acc (z2Mul (t.2.2, 0) (z2Pow (-1, 6) t.2.1))) (0, 0)

private def coeffOfE4 (i : ℕ) : ℤ × ℤ :=
  (cE4_73.filter fun t ↦ t.2.1 == i).foldl
    (fun acc t ↦
      let term := z2Mul (t.2.2.2, 0) (z2Pow (-1, 6) t.2.2.1)
      z2Add acc (if t.1 then z2Mul term (z2Pow (-1, 6) 4) else term))
    (0, 0)

private def PK73 : List (ℤ × ℤ) := [
  (4687018108, 1062167736),
  (-1506823800, 395012016),
  (187475556, -149171544),
  (-13041040, 25111584),
  (-87612, -2733048),
  (147720, 185904),
  (-11684, -3432)
]
private def SK73 : List (ℤ × ℤ) := [
  (632317334927707631751815077939553523473232, 632140019886076235041062312326698931340432),
  (-277681232237093968765281766383348204549120, -1021624499659252587019444621755260762784),
  (28201791848704688720494645724025098125920, -18866073750428123976468892264626635473152),
  (-401184040499683287687148613545546306560, 2177933154193892145633524895897691780512),
  (-103135926352046368441378117119716146608, -89784596565070669747386035725314221712)
]
private def U73_bez : List (ℤ × ℤ) := [
  (-724075186232817579565884125677630554591927669110784225510240252238035523876367417176589576800105560708044278273936692329714455924969396051146410523697887367877937893408320551301401633184959109228405910277176628970162244815190047260788002053411527294748961216213446474058642845546129401856182446847464314909544810524133359307320984, 101459024416155601130649676108968567589717086393465083713270523724331918518574297044589254391520422586885631961197396256428808080450692597168231084800049910126672859126140118956056088952820545490901710368189889259830916394043537234197448536971516626510679003149408154671667503810164360239759937216591465322616670471988776191729012),
  (13194585605063936155928011104242499582487501987908502406949624282715193480983328967829107283927271051885124303552793045423369574428379518369022310054358376820529877028437950697381022778584409808265441139084266729564108145041956815691997211027867700933018613169417934305942182753176245653923225108554882404448365567362490272950968, -30377047629858326394568792005919223751201378538586326879589557721574350997430646095658453336735310425194247473403970901864459786152987168511326161935245853461224292428230236393173873139054943431287739754045444661339381278756147325275334641420886905212425111184266003421295372309221032804327324061328614577816886802860193770768472),
  (-1366400445394899076187437730749317553017012601353350175532667492849293699427920145135949886720144965645375985135393762334635930125614981656634645158716615612235118984676012114127832104099747749142282659807932070495832309253060722092153738094080049646955992486928851956257622708830299746039832871380468679797036725363794155102352, 6619494334134579875747063670748911520667131337925141383070043071447692501868142371430212022400048572425782008661952456435205836638005302997998923582328446350296436090944354220962874791937219399136757816757368247255134893173260784963565969362308609705187707340688087921856220341818963917298780588768713634359835191064772405292116)
]
private def V73_bez : List (ℤ × ℤ) := [
  (1759744050433890239306572419811339082893262978064842609720573164129350239110710696623858262395568796723145129044020975533595275721827871040746410069406311429193898312825976243564480055470268400031251866050632093540641981775472450740746041619446714935762766402979902121216587881597885395918137699152, -2036505738101769970323755012200559651794593449229054562452317706244112961200013682028911053180045162753234403510877967991354446198410524364957164043981732928626613221768935966991687483529286432383752263094036379398579301475535490387824304050585324135888401416241430978985494633829878416968256962723),
  (-294899543188178497182926941923939504743840721770917594121507730760521004813048183673107499572588373574652922643396443627941241441683205321449627540907059071776273204663400268631992560545016672475076282486636660523122962478446771262699774516812817252832010169015785217447826824798831893326358590830, 300447810578704819774493469309349681806458973477852324282629868186266438405101257679113523093561179944304678004354651531570776607763760285591244912694985354118075044887187039033769434109275234421544738265946611567645333823233026832718214504468728076233284951852859663801553461025011430604211775370),
  (-583318575300251649513425908147785171506648715831568237349440776334120536840047277685580418909880557615686856763085844499447872651306479331861445104475545521278747135942052453248588204563100500542035757068113906407280366348354053368548169383573929583402587545645454136899946800394224255088675642, -52921164055730759731560160812447371015414439972629682224818500295922553264859256477337700815639676039904104002282176959933954736470512135595357915774177922718235769237261633236574090053664671032080684584625156444082301113096693969609645499387057536742408923223905578556613275786663261481293561432),
  (1462760258222807746161469200984818272369190293902034239460845751297148206206363532815881151237247299337786491695800463251501382706815002515950874849958174346296594056170382872560454799917692899794535840510649229557035651472026249903924271090897957611435088239664960687550969092451209745057714590, 5339584633341637401976910140093959219778734252943271624624054003798871387059329684053663207843919890006833035170460791317109310508218921271511925671328109872468630395471030368859397953564143986700955047173960785927255873208884197279513930777974828957875615491982209662145336617613891921745725790),
  (-250882654794348079531470118693483509648246419166051214827094996240694219770580408606030860728226143058939394258570355578523393297012869439782167696989587754328258200465390284022658675248321244793044852013892447564963427539465615933708244981864140804679994682894863482365573463422396800820316742, -486031291893798007901892162587308963050487685398504587624747816985637018311547846518651005130641446767300515943157453333759309176385635595913537877718083984241166626385171299494734071744524358744744536628166653755581442260851156268277265226025223701888916680895313748933105844381896967974623597)
]
private def D_bez73 : ℤ := 78143709740327732306620630935165839376491150411494932339991034300149561808042196518182868260966458573042792834406977293179509969441844384850574087833213821306457318882859247894425592163981972426744457643341184809100680090671604279847482235880258832386888156490779174148714181142394266899883848059849405139678739003765896444762256855040000

private theorem PK73_eq_coeffs :
    [coeffOfPXt 0, coeffOfPXt 1, coeffOfPXt 2, coeffOfPXt 3,
      coeffOfPXt 4, coeffOfPXt 5, coeffOfPXt 6] = PK73 := by decide +kernel

private theorem SK73_eq_coeffs :
    [coeffOfE4 0, coeffOfE4 1, coeffOfE4 2, coeffOfE4 3, coeffOfE4 4] = SK73 := by decide +kernel

private theorem bezout_PK73_SK73 :
    z2PolyAdd (z2PolyMul U73_bez PK73) (z2PolyMul V73_bez SK73) =
      [(D_bez73, -6 * D_bez73), (D_bez73, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] := by
  decide +kernel

private theorem eval_PK73_eq (X : ℂ) :
    (cPXt73.map fun t ↦ (t.2.2 : ℂ) * (X ^ t.1 * (-1 + 6 * s2C) ^ t.2.1)).sum =
      evalZ2Poly PK73 X := by
  have hterm : ∀ t : ℕ × ℕ × ℤ,
      (t.2.2 : ℂ) * (X ^ t.1 * (-1 + 6 * s2C) ^ t.2.1) =
        z2ToC (z2Mul (t.2.2, 0) (z2Pow (-1, 6) t.2.1)) * X ^ t.1 := by
    intro t
    rw [z2ToC_mul, z2ToC_pow]
    simp only [z2ToC]; push_cast; ring
  have hsum : ∀ (l : List (ℕ × ℕ × ℤ)), (∀ t ∈ l, t.1 ≤ 6) →
      (l.map fun t ↦ z2ToC (z2Mul (t.2.2, 0) (z2Pow (-1, 6) t.2.1)) * X ^ t.1).sum =
        ∑ i ∈ Finset.range 7,
          z2ToC ((l.filter fun t ↦ t.1 == i).foldl
            (fun acc t ↦ z2Add acc (z2Mul (t.2.2, 0) (z2Pow (-1, 6) t.2.1))) (0, 0)) * X ^ i := by
    intro l hl
    have hfold : ∀ (m : List (ℕ × ℕ × ℤ)) (acc : ℤ × ℤ),
        z2ToC (m.foldl (fun a t ↦ z2Add a (z2Mul (t.2.2, 0) (z2Pow (-1, 6) t.2.1))) acc) =
          z2ToC acc + (m.map fun t ↦ z2ToC (z2Mul (t.2.2, 0) (z2Pow (-1, 6) t.2.1))).sum := by
      intro m
      induction m with
      | nil => intro acc; simp
      | cons t m ihm =>
        intro acc
        rw [List.foldl_cons, ihm, z2ToC_add, List.map_cons, List.sum_cons]
        ring
    induction l with
    | nil => simp [z2ToC]
    | cons t l ih =>
      have ht : t.1 < 7 := Nat.lt_succ_of_le (hl t List.mem_cons_self)
      rw [List.map_cons, List.sum_cons, ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))]
      have hterm_sum : ∀ i ∈ Finset.range 7,
          z2ToC (((t :: l).filter fun s ↦ s.1 == i).foldl
            (fun acc s ↦ z2Add acc (z2Mul (s.2.2, 0) (z2Pow (-1, 6) s.2.1))) (0, 0)) * X ^ i =
          (if t.1 = i then z2ToC (z2Mul (t.2.2, 0) (z2Pow (-1, 6) t.2.1)) * X ^ i else 0) +
          z2ToC ((l.filter fun s ↦ s.1 == i).foldl
            (fun acc s ↦ z2Add acc (z2Mul (s.2.2, 0) (z2Pow (-1, 6) s.2.1))) (0, 0)) * X ^ i := by
        intro i _
        rw [List.filter_cons]
        by_cases heq : t.1 = i
        · simp only [heq, beq_self_eq_true, ↓reduceIte, List.foldl_cons, hfold, z2ToC_add]
          simp only [z2ToC]; push_cast; ring
        · have hbf : (t.1 == i) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, heq, zero_add]
      rw [Finset.sum_congr rfl hterm_sum, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr ht)]
  rw [show (cPXt73.map fun t ↦ (t.2.2 : ℂ) * (X ^ t.1 * (-1 + 6 * s2C) ^ t.2.1)) =
      cPXt73.map fun t ↦ z2ToC (z2Mul (t.2.2, 0) (z2Pow (-1, 6) t.2.1)) * X ^ t.1 by
    exact List.map_congr_left fun t _ ↦ hterm t]
  rw [hsum cPXt73 (fun t ht ↦ (cPXt73_bound t ht).1), ← PK73_eq_coeffs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, evalZ2Poly, coeffOfPXt]
  ring

private theorem eval_SK73_eq (X : ℂ) :
    (cE4_73.map fun t ↦ (t.2.2.2 : ℂ) *
      ((if t.1 then (-1 + 6 * s2C) ^ 4 else 1) * (X ^ t.2.1 * (-1 + 6 * s2C) ^ t.2.2.1))).sum =
      evalZ2Poly SK73 X := by
  have hterm : ∀ t : Bool × ℕ × ℕ × ℤ,
      (t.2.2.2 : ℂ) * ((if t.1 then (-1 + 6 * s2C) ^ 4 else 1) *
        (X ^ t.2.1 * (-1 + 6 * s2C) ^ t.2.2.1)) =
        z2ToC (let term := z2Mul (t.2.2.2, 0) (z2Pow (-1, 6) t.2.2.1)
          if t.1 then z2Mul term (z2Pow (-1, 6) 4) else term) * X ^ t.2.1 := by
    intro t
    cases h : t.1 <;> simp only [↓reduceIte, Bool.false_eq_true, z2ToC_mul, z2ToC_pow]
    · simp only [z2ToC]; push_cast; ring
    · simp only [z2ToC]; push_cast; ring
  have hsum : ∀ (l : List (Bool × ℕ × ℕ × ℤ)), (∀ t ∈ l, t.2.1 ≤ 4) →
      (l.map fun t ↦ z2ToC (let term := z2Mul (t.2.2.2, 0) (z2Pow (-1, 6) t.2.2.1)
        if t.1 then z2Mul term (z2Pow (-1, 6) 4) else term) * X ^ t.2.1).sum =
        ∑ i ∈ Finset.range 5,
          z2ToC ((l.filter fun t ↦ t.2.1 == i).foldl
            (fun acc t ↦
              let term := z2Mul (t.2.2.2, 0) (z2Pow (-1, 6) t.2.2.1)
              z2Add acc (if t.1 then z2Mul term (z2Pow (-1, 6) 4) else term))
            (0, 0)) * X ^ i := by
    intro l hl
    have hfold : ∀ (m : List (Bool × ℕ × ℕ × ℤ)) (acc : ℤ × ℤ),
        z2ToC (m.foldl (fun a t ↦
          let term := z2Mul (t.2.2.2, 0) (z2Pow (-1, 6) t.2.2.1)
          z2Add a (if t.1 then z2Mul term (z2Pow (-1, 6) 4) else term)) acc) =
          z2ToC acc + (m.map fun t ↦ z2ToC (let term := z2Mul (t.2.2.2, 0) (z2Pow (-1, 6) t.2.2.1)
            if t.1 then z2Mul term (z2Pow (-1, 6) 4) else term)).sum := by
      intro m
      induction m with
      | nil => intro acc; simp
      | cons t m ihm =>
        intro acc
        rw [List.foldl_cons, ihm, z2ToC_add, List.map_cons, List.sum_cons]
        ring
    induction l with
    | nil => simp [z2ToC]
    | cons t l ih =>
      have ht : t.2.1 < 5 := Nat.lt_succ_of_le (hl t List.mem_cons_self)
      rw [List.map_cons, List.sum_cons, ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))]
      have hterm_sum : ∀ i ∈ Finset.range 5,
          z2ToC (((t :: l).filter fun s ↦ s.2.1 == i).foldl
            (fun acc s ↦
              let term := z2Mul (s.2.2.2, 0) (z2Pow (-1, 6) s.2.2.1)
              z2Add acc (if s.1 then z2Mul term (z2Pow (-1, 6) 4) else term))
            (0, 0)) * X ^ i =
          (if t.2.1 = i then z2ToC (let term := z2Mul (t.2.2.2, 0) (z2Pow (-1, 6) t.2.2.1)
            if t.1 then z2Mul term (z2Pow (-1, 6) 4) else term) * X ^ i else 0) +
          z2ToC ((l.filter fun s ↦ s.2.1 == i).foldl
            (fun acc s ↦
              let term := z2Mul (s.2.2.2, 0) (z2Pow (-1, 6) s.2.2.1)
              z2Add acc (if s.1 then z2Mul term (z2Pow (-1, 6) 4) else term))
            (0, 0)) * X ^ i := by
        intro i _
        rw [List.filter_cons]
        by_cases heq : t.2.1 = i
        · simp only [heq, beq_self_eq_true, ↓reduceIte, List.foldl_cons, hfold, z2ToC_add]
          simp only [z2ToC]; push_cast; ring
        · have hbf : (t.2.1 == i) = false := beq_false_of_ne heq
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, heq, zero_add]
      rw [Finset.sum_congr rfl hterm_sum, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr ht)]
  rw [show (cE4_73.map fun t ↦ (t.2.2.2 : ℂ) * ((if t.1 then (-1 + 6 * s2C) ^ 4 else 1) *
        (X ^ t.2.1 * (-1 + 6 * s2C) ^ t.2.2.1))) =
      cE4_73.map fun t ↦ z2ToC (let term := z2Mul (t.2.2.2, 0) (z2Pow (-1, 6) t.2.2.1)
        if t.1 then z2Mul term (z2Pow (-1, 6) 4) else term) * X ^ t.2.1 by
    exact List.map_congr_left fun t _ ↦ hterm t]
  rw [hsum cE4_73 (fun t ht ↦ (cE4_73_bound t ht).1), ← SK73_eq_coeffs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, evalZ2Poly, coeffOfE4]
  ring

private theorem continuousAt_comp_ofComplex_bp {F : ℍ → ℂ} (hF : MDiff F) (τ : ℍ) :
    ContinuousAt (F ∘ ofComplex) (τ : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd
    (isOpen_lt (continuous_const : Continuous fun _ : ℂ ↦ (0 : ℝ)) Complex.continuous_im)
    (τ : ℂ) τ.im_pos).continuousAt

private theorem continuousAt_list_sum {α : Type*} (l : List α) (f : α → ℂ → ℂ) (z : ℂ)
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

private theorem pxt_vanish_all (τ : ℍ) :
    (cPXt73.map fun t ↦ (t.2.2 : ℂ) *
      ((4 * A73 τ - 3 * d73 τ ^ 2) ^ t.1 * (d73 τ ^ 2) ^ (6 - t.1) * t73 τ ^ t.2.1)).sum = 0 := by
  let R : ℂ → ℂ := fun z ↦
    (cPXt73.map fun t ↦ (t.2.2 : ℂ) *
      ((4 * (A73 ∘ ofComplex) z - 3 * (d73 ∘ ofComplex) z ^ 2) ^ t.1 *
        ((d73 ∘ ofComplex) z ^ 2) ^ (6 - t.1) * (t73 ∘ ofComplex) z ^ t.2.1)).sum
  have hRU : ∀ z ∈ U73, R z = 0 := by
    intro z hz
    obtain ⟨hF, -, -⟩ := mem_U73 hz
    set w : ℍ := ofComplex z
    have hFA : F73MF w * (4 * A73 w - 3 * d73 w ^ 2) = (4 * G73MF w - 3 * F73MF w) * d73 w ^ 2 := by
      linear_combination 4 * F73MF_mul_A73 w
    have h0 := apply_PXt73 w
    have hη7 : eta73 7 (by decide) w ≠ 0 := eta73_ne_zero 7 (by decide) w
    have hmul : F73MF w ^ 6 * eta73 7 (by decide) w * R z = 0 := by
      have hterm : ∀ t ∈ cPXt73,
          F73MF w ^ 6 * eta73 7 (by decide) w * ((t.2.2 : ℂ) *
            ((4 * A73 w - 3 * d73 w ^ 2) ^ t.1 * (d73 w ^ 2) ^ (6 - t.1) * t73 w ^ t.2.1)) =
          (d73 w ^ 2) ^ 6 * ((t.2.2 : ℂ) * ((4 * G73MF w - 3 * F73MF w) ^ t.1 *
            F73MF w ^ (6 - t.1) *
            (ModularForm.eta (w : ℂ) ^ (24 - 2 * (7 - t.2.1)) *
              ModularForm.eta (73 * (w : ℂ)) ^ (2 * (7 - t.2.1))))) := by
        intro t ht
        have ⟨hi, hj⟩ := cPXt73_bound t ht
        have heta : eta73 (7 - t.2.1) (by omega) w = t73 w ^ t.2.1 * eta73 7 (by decide) w := by
          have := eta73_eq_t73_pow_mul (r := 7 - t.2.1) (s := 7) (by omega) (by decide) (by omega) w
          rwa [show 7 - (7 - t.2.1) = t.2.1 by omega] at this
        rw [← eta73_apply (7 - t.2.1) (by omega) w, heta]
        have hFpow : F73MF w ^ 6 = F73MF w ^ t.1 * F73MF w ^ (6 - t.1) := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        have hdPow : (d73 w ^ 2) ^ 6 = (d73 w ^ 2) ^ t.1 * (d73 w ^ 2) ^ (6 - t.1) := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        rw [hFpow, hdPow]
        have hp : F73MF w ^ t.1 * (4 * A73 w - 3 * d73 w ^ 2) ^ t.1 =
            (4 * G73MF w - 3 * F73MF w) ^ t.1 * (d73 w ^ 2) ^ t.1 := by
          rw [← mul_pow, hFA, mul_pow]
        calc F73MF w ^ t.1 * F73MF w ^ (6 - t.1) * eta73 7 (by decide) w *
              ((t.2.2 : ℂ) * ((4 * A73 w - 3 * d73 w ^ 2) ^ t.1 * (d73 w ^ 2) ^ (6 - t.1) * t73 w ^ t.2.1))
            = (F73MF w ^ t.1 * (4 * A73 w - 3 * d73 w ^ 2) ^ t.1) * F73MF w ^ (6 - t.1) *
              (d73 w ^ 2) ^ (6 - t.1) * (t.2.2 : ℂ) * (t73 w ^ t.2.1 * eta73 7 (by decide) w) := by ring
          _ = ((4 * G73MF w - 3 * F73MF w) ^ t.1 * (d73 w ^ 2) ^ t.1) * F73MF w ^ (6 - t.1) *
              (d73 w ^ 2) ^ (6 - t.1) * (t.2.2 : ℂ) * (t73 w ^ t.2.1 * eta73 7 (by decide) w) := by rw [hp]
          _ = _ := by ring
      have hsum_mul : ∀ (c : ℂ) (l : List ℂ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l with
        | nil => simp
        | cons a l ih => simp [mul_add, ih]
      dsimp only [R]
      simp only [Function.comp_apply]
      rw [hsum_mul, List.map_map]
      have heq_l : (cPXt73.map ((F73MF w ^ 6 * eta73 7 (by decide) w * ·) ∘ fun t ↦
            (t.2.2 : ℂ) * ((4 * A73 w - 3 * d73 w ^ 2) ^ t.1 * (d73 w ^ 2) ^ (6 - t.1) * t73 w ^ t.2.1))) =
          (cPXt73.map fun t ↦ (d73 w ^ 2) ^ 6 * ((t.2.2 : ℂ) * ((4 * G73MF w - 3 * F73MF w) ^ t.1 *
            F73MF w ^ (6 - t.1) * (ModularForm.eta (w : ℂ) ^ (24 - 2 * (7 - t.2.1)) *
              ModularForm.eta (73 * (w : ℂ)) ^ (2 * (7 - t.2.1)))))) :=
        List.map_congr_left fun t ht ↦ hterm t ht
      rw [heq_l, show (cPXt73.map fun t ↦ (d73 w ^ 2) ^ 6 * ((t.2.2 : ℂ) *
            ((4 * G73MF w - 3 * F73MF w) ^ t.1 * F73MF w ^ (6 - t.1) *
              (ModularForm.eta (w : ℂ) ^ (24 - 2 * (7 - t.2.1)) *
                ModularForm.eta (73 * (w : ℂ)) ^ (2 * (7 - t.2.1)))))) =
          (cPXt73.map fun t ↦ (t.2.2 : ℂ) * ((4 * G73MF w - 3 * F73MF w) ^ t.1 *
            F73MF w ^ (6 - t.1) * (ModularForm.eta (w : ℂ) ^ (24 - 2 * (7 - t.2.1)) *
              ModularForm.eta (73 * (w : ℂ)) ^ (2 * (7 - t.2.1))))).map ((d73 w ^ 2) ^ 6 * ·) by
        rw [List.map_map]; rfl, ← hsum_mul, h0, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 6 hF) hη7)
  have hA_c := continuousAt_comp_ofComplex_bp mdiff_A73 τ
  have hd_c := continuousAt_comp_ofComplex_bp isGamma0Fn_d73.mdiff τ
  have ht_c := continuousAt_comp_ofComplex_bp isGamma0Fn_t73.mdiff τ
  have hR_c : ContinuousAt R (τ : ℂ) :=
    continuousAt_list_sum cPXt73 _ (τ : ℂ) fun t _ ↦ by fun_prop
  have : (𝓝[U73] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U73 τ)
  have hR0 := tendsto_nhds_unique (hR_c.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hRU z hz).symm))
  simpa [R, Function.comp_apply, ofComplex_apply] using hR0

private theorem e4_vanish_all (τ : ℍ) :
    (cE4_73.map fun t ↦ (t.2.2.2 : ℂ) *
      ((if t.1 then ModularForm.E₄ τ else ModularForm.E₄ (scaleGL 73 • τ)) *
        ((4 * A73 τ - 3 * d73 τ ^ 2) ^ t.2.1 * (d73 τ ^ 2) ^ (4 - t.2.1) * t73 τ ^ t.2.2.1))).sum = 0 := by
  let R : ℂ → ℂ := fun z ↦
    (cE4_73.map fun t ↦ (t.2.2.2 : ℂ) *
      ((if t.1 then ((e4Form 73 : ℍ → ℂ) ∘ ofComplex) z else ((e4NForm 73 : ℍ → ℂ) ∘ ofComplex) z) *
        ((4 * (A73 ∘ ofComplex) z - 3 * (d73 ∘ ofComplex) z ^ 2) ^ t.2.1 *
          ((d73 ∘ ofComplex) z ^ 2) ^ (4 - t.2.1) * (t73 ∘ ofComplex) z ^ t.2.2.1))).sum
  have hRU : ∀ z ∈ U73, R z = 0 := by
    intro z hz
    obtain ⟨hF, -, -⟩ := mem_U73 hz
    set w : ℍ := ofComplex z
    have hFA : F73MF w * (4 * A73 w - 3 * d73 w ^ 2) = (4 * G73MF w - 3 * F73MF w) * d73 w ^ 2 := by
      linear_combination 4 * F73MF_mul_A73 w
    have h0 := apply_E4_73 w
    have hη9 : eta73 9 (by decide) w ≠ 0 := eta73_ne_zero 9 (by decide) w
    have hmul : F73MF w ^ 4 * eta73 9 (by decide) w * R z = 0 := by
      have hterm : ∀ t ∈ cE4_73,
          F73MF w ^ 4 * eta73 9 (by decide) w * ((t.2.2.2 : ℂ) *
            ((if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 73 • w)) *
              ((4 * A73 w - 3 * d73 w ^ 2) ^ t.2.1 * (d73 w ^ 2) ^ (4 - t.2.1) * t73 w ^ t.2.2.1))) =
          (d73 w ^ 2) ^ 4 * ((t.2.2.2 : ℂ) *
            ((if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 73 • w)) *
              ((4 * G73MF w - 3 * F73MF w) ^ t.2.1 * F73MF w ^ (4 - t.2.1)) *
              (ModularForm.eta (w : ℂ) ^ (24 - 2 * (9 - t.2.2.1)) *
                ModularForm.eta (73 * (w : ℂ)) ^ (2 * (9 - t.2.2.1))))) := by
        intro t ht
        have ⟨hi, hj⟩ := cE4_73_bound t ht
        have heta : eta73 (9 - t.2.2.1) (by omega) w = t73 w ^ t.2.2.1 * eta73 9 (by decide) w := by
          have := eta73_eq_t73_pow_mul (r := 9 - t.2.2.1) (s := 9) (by omega) (by decide) (by omega) w
          rwa [show 9 - (9 - t.2.2.1) = t.2.2.1 by omega] at this
        rw [← eta73_apply (9 - t.2.2.1) (by omega) w, heta]
        have hFpow : F73MF w ^ 4 = F73MF w ^ t.2.1 * F73MF w ^ (4 - t.2.1) := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        have hdPow : (d73 w ^ 2) ^ 4 = (d73 w ^ 2) ^ t.2.1 * (d73 w ^ 2) ^ (4 - t.2.1) := by
          rw [← pow_add, Nat.add_sub_of_le hi]
        rw [hFpow, hdPow]
        have hp : F73MF w ^ t.2.1 * (4 * A73 w - 3 * d73 w ^ 2) ^ t.2.1 =
            (4 * G73MF w - 3 * F73MF w) ^ t.2.1 * (d73 w ^ 2) ^ t.2.1 := by
          rw [← mul_pow, hFA, mul_pow]
        set E := if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 73 • w)
        calc F73MF w ^ t.2.1 * F73MF w ^ (4 - t.2.1) * eta73 9 (by decide) w *
              ((t.2.2.2 : ℂ) * (E * ((4 * A73 w - 3 * d73 w ^ 2) ^ t.2.1 *
                (d73 w ^ 2) ^ (4 - t.2.1) * t73 w ^ t.2.2.1)))
            = (F73MF w ^ t.2.1 * (4 * A73 w - 3 * d73 w ^ 2) ^ t.2.1) * F73MF w ^ (4 - t.2.1) *
              (d73 w ^ 2) ^ (4 - t.2.1) * (t.2.2.2 : ℂ) * E * (t73 w ^ t.2.2.1 * eta73 9 (by decide) w) := by ring
          _ = ((4 * G73MF w - 3 * F73MF w) ^ t.2.1 * (d73 w ^ 2) ^ t.2.1) * F73MF w ^ (4 - t.2.1) *
              (d73 w ^ 2) ^ (4 - t.2.1) * (t.2.2.2 : ℂ) * E * (t73 w ^ t.2.2.1 * eta73 9 (by decide) w) := by rw [hp]
          _ = _ := by ring
      have hsum_mul : ∀ (c : ℂ) (l : List ℂ), c * l.sum = (l.map (c * ·)).sum := by
        intro c l; induction l with
        | nil => simp
        | cons a l ih => simp [mul_add, ih]
      dsimp only [R]
      simp only [Function.comp_apply, e4Form_apply, e4NForm_apply]
      rw [hsum_mul, List.map_map]
      have heq_l : (cE4_73.map ((F73MF w ^ 4 * eta73 9 (by decide) w * ·) ∘ fun t ↦
            (t.2.2.2 : ℂ) * ((if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 73 • w)) *
              ((4 * A73 w - 3 * d73 w ^ 2) ^ t.2.1 * (d73 w ^ 2) ^ (4 - t.2.1) * t73 w ^ t.2.2.1)))) =
          (cE4_73.map fun t ↦ (t.2.2.2 : ℂ) *
            ((if t.1 then ModularForm.E₄ w else ModularForm.E₄ (scaleGL 73 • w)) *
              ((4 * G73MF w - 3 * F73MF w) ^ t.2.1 * F73MF w ^ (4 - t.2.1)) *
              (ModularForm.eta (w : ℂ) ^ (24 - 2 * (9 - t.2.2.1)) *
                ModularForm.eta (73 * (w : ℂ)) ^ (2 * (9 - t.2.2.1))))).map ((d73 w ^ 2) ^ 4 * ·) := by
        rw [List.map_map]
        exact List.map_congr_left fun t ht ↦ hterm t ht
      rw [heq_l, ← hsum_mul, h0, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 4 hF) hη9)
  have hA_c := continuousAt_comp_ofComplex_bp mdiff_A73 τ
  have hd_c := continuousAt_comp_ofComplex_bp isGamma0Fn_d73.mdiff τ
  have ht_c := continuousAt_comp_ofComplex_bp isGamma0Fn_t73.mdiff τ
  have he4_c : ContinuousAt ((⇑(e4Form 73) : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) :=
    continuousAt_comp_ofComplex_bp (e4Form 73).holo' τ
  have he4N_c : ContinuousAt ((⇑(e4NForm 73) : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) :=
    continuousAt_comp_ofComplex_bp (e4NForm 73).holo' τ
  have hR_c : ContinuousAt R (τ : ℂ) :=
    continuousAt_list_sum cE4_73 _ (τ : ℂ) fun t _ ↦ by
      cases t.1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> fun_prop
  have : (𝓝[U73] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U73 τ)
  have hR0 := tendsto_nhds_unique (hR_c.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hRU z hz).symm))
  simpa [R, Function.comp_apply, ofComplex_apply, e4Form_apply, e4NForm_apply] using hR0

/-- **`x₇₃(τ₁) = (1 + 3 i√2) / 2`**, proved purely algebraically by Bézout elimination of
`PK73` and `SK73`. -/
theorem x73_tau73Neg2 : A73 tau73Neg2 / d73 tau73Neg2 ^ 2 = (1 + 3 * s2C) / 2 := by
  set x : ℂ := A73 tau73Neg2 / d73 tau73Neg2 ^ 2
  set X : ℂ := 4 * x - 3
  have hd2 : d73 tau73Neg2 ^ 2 ≠ 0 := pow_ne_zero 2 d73_tau73Neg2_ne_zero
  have h4A : 4 * A73 tau73Neg2 - 3 * d73 tau73Neg2 ^ 2 = X * d73 tau73Neg2 ^ 2 := by
    simp only [X, x]; rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hd2]
  have hsum_mul : ∀ (c : ℂ) (l : List ℂ), c * l.sum = (l.map (c * ·)).sum := by
    intro c l; induction l with
    | nil => simp
    | cons a l ih => simp [mul_add, ih]
  have hPK : evalZ2Poly PK73 X = 0 := by
    rw [← eval_PK73_eq]
    have h0 := pxt_vanish_all tau73Neg2
    have hfac : (d73 tau73Neg2 ^ 2) ^ 6 *
        (cPXt73.map fun t ↦ (t.2.2 : ℂ) * (X ^ t.1 * (-1 + 6 * s2C) ^ t.2.1)).sum = 0 := by
      rw [hsum_mul, List.map_map, ← h0]
      congr 1
      refine List.map_congr_left fun t ht ↦ ?_
      have hi := (cPXt73_bound t ht).1
      rw [Function.comp_apply, h4A, t73_tau73Neg2, mul_pow]
      have hdPow : (d73 tau73Neg2 ^ 2) ^ 6 =
          (d73 tau73Neg2 ^ 2) ^ t.1 * (d73 tau73Neg2 ^ 2) ^ (6 - t.1) := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      rw [hdPow]; ring
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 6 hd2)
  have hSK : evalZ2Poly SK73 X = 0 := by
    rw [← eval_SK73_eq]
    have h0 := e4_vanish_all tau73Neg2
    have hE4_ne : ModularForm.E₄ tau0Neg2 ≠ 0 := E₄_tau0Neg2_ne_zero
    have hfac : (d73 tau73Neg2 ^ 2) ^ 4 * ModularForm.E₄ tau0Neg2 *
        (cE4_73.map fun t ↦ (t.2.2.2 : ℂ) *
          ((if t.1 then (-1 + 6 * s2C) ^ 4 else 1) * (X ^ t.2.1 * (-1 + 6 * s2C) ^ t.2.2.1))).sum = 0 := by
      rw [hsum_mul, List.map_map, ← h0]
      congr 1
      refine List.map_congr_left fun t ht ↦ ?_
      have hi := (cE4_73_bound t ht).1
      rw [Function.comp_apply, h4A, t73_tau73Neg2, E₄_tau73Neg2, E₄_scale73_tau73Neg2, mul_pow]
      have hdPow : (d73 tau73Neg2 ^ 2) ^ 4 =
          (d73 tau73Neg2 ^ 2) ^ t.2.1 * (d73 tau73Neg2 ^ 2) ^ (4 - t.2.1) := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      rw [hdPow]
      cases t.1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (pow_ne_zero 4 hd2) hE4_ne)
  have hbez := congrArg (fun ps ↦ evalZ2Poly ps X) bezout_PK73_SK73
  rw [evalZ2Poly_add, evalZ2Poly_mul, evalZ2Poly_mul, hPK, hSK, mul_zero, mul_zero, add_zero] at hbez
  simp only [evalZ2Poly, z2ToC] at hbez
  push_cast at hbez
  have hD_ne : (D_bez73 : ℂ) ≠ 0 := by norm_num [D_bez73]
  have hXeq : (D_bez73 : ℂ) * (X - (-1 + 6 * s2C)) = 0 := by linear_combination -hbez
  have hX : X = -1 + 6 * s2C := sub_eq_zero.mp ((mul_eq_zero.mp hXeq).resolve_left hD_ne)
  have hx : 4 * x - 3 = -1 + 6 * s2C := hX
  linear_combination hx / 4

/-! ## Purely algebraic `y₇₃(τ₁) = (−2 + 3 i√2)/4` from `BaseCert73.apply_Y73` -/

private theorem y_rel_all (τ : ℍ) :
    let X := 4 * A73 τ - 3 * d73 τ ^ 2
    let D := d73 τ ^ 2
    let t := t73 τ
    let Y := 2 * C73 τ + A73 τ * d73 τ
    (584 : ℂ) * Y * d73 τ ^ 3 * t + 104 * Y * d73 τ ^ 3 * t ^ 2 -
      104 * Y * d73 τ * X * t - 8 * Y * d73 τ * X * t ^ 2 -
      5329 * D ^ 3 * t - 1095 * D ^ 3 * t ^ 2 - 64 * D ^ 3 * t ^ 3 +
      657 * X * D ^ 2 * t + 111 * X * D ^ 2 * t ^ 2 -
      111 * X ^ 2 * D * t - 9 * X ^ 2 * D * t ^ 2 +
      64 * X ^ 3 + 15 * X ^ 3 * t + X ^ 3 * t ^ 2 = 0 := by
  let R : ℂ → ℂ := fun z ↦
    let A := (A73 ∘ ofComplex) z
    let C := (C73 ∘ ofComplex) z
    let d := (d73 ∘ ofComplex) z
    let t := (t73 ∘ ofComplex) z
    let X := 4 * A - 3 * d ^ 2
    let D := d ^ 2
    let Y := 2 * C + A * d
    (584 : ℂ) * Y * d ^ 3 * t + 104 * Y * d ^ 3 * t ^ 2 -
      104 * Y * d * X * t - 8 * Y * d * X * t ^ 2 -
      5329 * D ^ 3 * t - 1095 * D ^ 3 * t ^ 2 - 64 * D ^ 3 * t ^ 3 +
      657 * X * D ^ 2 * t + 111 * X * D ^ 2 * t ^ 2 -
      111 * X ^ 2 * D * t - 9 * X ^ 2 * D * t ^ 2 +
      64 * X ^ 3 + 15 * X ^ 3 * t + X ^ 3 * t ^ 2
  have hRU : ∀ z ∈ U73, R z = 0 := by
    intro z hz
    obtain ⟨hF, hφ, -⟩ := mem_U73 hz
    set w : ℍ := ofComplex z
    have hFA : F73MF w * (4 * A73 w - 3 * d73 w ^ 2) = (4 * G73MF w - 3 * F73MF w) * d73 w ^ 2 := by
      linear_combination 4 * F73MF_mul_A73 w
    have hFC : F73MF w ^ 2 * phi73MF w * (2 * C73 w + A73 w * d73 w) =
        2 * h73MF w * d73 w ^ 3 := by
      have hC := C73_eq_on_U73 hz
      rw [qU73] at hC
      change 2 * C73 w + A73 w * d73 w = 2 * h73MF w / (F73MF w ^ 2 * phi73MF w) * d73 w ^ 3 at hC
      field_simp [hF, hφ] at hC
      linear_combination hC
    have h0 := apply_Y73 w
    have he1 := eta73_eq_t73_pow_mul (r := 1) (s := 4) (by decide) (by decide) (by omega) w
    have he2 := eta73_eq_t73_pow_mul (r := 2) (s := 4) (by decide) (by decide) (by omega) w
    have he3 := eta73_eq_t73_pow_mul (r := 3) (s := 4) (by decide) (by decide) (by omega) w
    have hη4 : eta73 4 (by decide) w ≠ 0 := eta73_ne_zero 4 (by decide) w
    dsimp only at h0
    rw [he1, he2, he3] at h0
    have hmul : F73MF w ^ 3 * phi73MF w * eta73 4 (by decide) w * R z = 0 := by
      dsimp only [R]
      simp only [Function.comp_apply]
      set X0 := 4 * G73MF w - 3 * F73MF w
      set XA := 4 * A73 w - 3 * d73 w ^ 2
      set Y0 := 2 * C73 w + A73 w * d73 w
      set F := F73MF w
      set H := h73MF w
      set P := phi73MF w
      set d := d73 w
      set t := t73 w
      set e4 := eta73 4 (by decide) w
      have hFA2 : F ^ 2 * XA ^ 2 = X0 ^ 2 * d ^ 4 := by
        linear_combination (F * XA + X0 * d ^ 2) * hFA
      have hFA3 : F ^ 3 * XA ^ 3 = X0 ^ 3 * d ^ 6 := by
        linear_combination (F ^ 2 * XA ^ 2 + F * XA * (X0 * d ^ 2) + (X0 * d ^ 2) ^ 2) * hFA
      linear_combination d ^ 6 * h0 +
        e4 * (584 * F * d ^ 3 * t + 104 * F * d ^ 3 * t ^ 2 -
          104 * F * d * XA * t - 8 * F * d * XA * t ^ 2) * hFC +
        e4 * (-208 * H * d ^ 4 * t - 16 * H * d ^ 4 * t ^ 2 +
          657 * P * F ^ 2 * d ^ 4 * t + 111 * P * F ^ 2 * d ^ 4 * t ^ 2) * hFA +
        e4 * (-111 * P * F * d ^ 2 * t - 9 * P * F * d ^ 2 * t ^ 2) * hFA2 +
        e4 * (64 * P + 15 * P * t + P * t ^ 2) * hFA3
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hF) hφ) hη4)
  have hA_c := continuousAt_comp_ofComplex_bp mdiff_A73 τ
  have hC_c := continuousAt_comp_ofComplex_bp mdiff_C73 τ
  have hd_c := continuousAt_comp_ofComplex_bp isGamma0Fn_d73.mdiff τ
  have ht_c := continuousAt_comp_ofComplex_bp isGamma0Fn_t73.mdiff τ
  have hR_c : ContinuousAt R (τ : ℂ) := by dsimp only [R]; fun_prop
  have : (𝓝[U73] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_U73 τ)
  have hR0 := tendsto_nhds_unique (hR_c.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hRU z hz).symm))
  simpa [R, Function.comp_apply, ofComplex_apply] using hR0

/-- **`y₇₃(τ₁) = (−2 + 3 i√2) / 4`**, proved purely algebraically from `y_rel_all`. -/
theorem y73_tau73Neg2 : C73 tau73Neg2 / d73 tau73Neg2 ^ 3 = (-2 + 3 * s2C) / 4 := by
  have hd : d73 tau73Neg2 ≠ 0 := d73_tau73Neg2_ne_zero
  have hd2 : d73 tau73Neg2 ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hd3 : d73 tau73Neg2 ^ 3 ≠ 0 := pow_ne_zero 3 hd
  set x := A73 tau73Neg2 / d73 tau73Neg2 ^ 2
  set y := C73 tau73Neg2 / d73 tau73Neg2 ^ 3
  have hx : x = (1 + 3 * s2C) / 2 := x73_tau73Neg2
  have hA : A73 tau73Neg2 = x * d73 tau73Neg2 ^ 2 := by
    simp only [x]; rw [div_mul_cancel₀ _ hd2]
  have hC : C73 tau73Neg2 = y * d73 tau73Neg2 ^ 3 := by
    simp only [y]; rw [div_mul_cancel₀ _ hd3]
  have h0 := y_rel_all tau73Neg2
  dsimp only at h0
  rw [hA, hC, hx, t73_tau73Neg2] at h0
  have hfac : d73 tau73Neg2 ^ 6 *
      ((-2304 + 6816 * s2C) * (y - (-2 + 3 * s2C) / 4)) = 0 := by
    linear_combination h0 / 2 -
      d73 tau73Neg2 ^ 6 * (3888 * s2C ^ 3 - 648 * s2C ^ 2 - 1728 * s2C * y -
        9072 * s2C + 864 * y + 1728) * s2C_sq
  have hne1 : d73 tau73Neg2 ^ 6 ≠ 0 := pow_ne_zero 6 hd
  have hne2 : (-2304 + 6816 * s2C : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s2C] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne1)).resolve_left hne2)

/-! ## Complex conjugation relation at `tau73Neg2` -/

/-- `γ_J = (−6 −1; 73 12) ∈ Γ₀(73)` satisfying `w₇₃(γ_J • τ₁) = J • τ₁`. -/
def gammaJ73 : SL(2, ℤ) := ⟨!![-6, -1; 73, 12], by norm_num [Matrix.det_fin_two_of]⟩

theorem gammaJ73_mem : gammaJ73 ∈ Gamma0 73 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  change (73 : ℤ) ∣ 73
  exact dvd_refl 73

theorem fricke_gammaJ73_tau73Neg2 :
    fricke 73 (gammaJ73 • tau73Neg2) = UpperHalfPlane.J • tau73Neg2 := by
  apply UpperHalfPlane.ext
  rw [coe_fricke, coe_specialLinearGroup_apply, coe_J_smul, coe_tau73Neg2]
  simp only [gammaJ73, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
    eq_intCast]
  push_cast
  simp only [map_div₀, map_add, map_neg, map_ofNat, s2C_conj]
  have h2 : (73 : ℂ) * ((-12 + s2C) / 73) + 12 ≠ 0 := by
    have : (73 : ℂ) * ((-12 + s2C) / 73) + 12 = s2C := by ring
    rw [this]; exact s2C_ne_zero
  have h3 : (-1 - 6 * s2C : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [s2C] at this
  have hgam : ((-6 : ℂ) * ((-12 + s2C) / 73) + -1) / ((73 : ℂ) * ((-12 + s2C) / 73) + 12) =
      (-1 - 6 * s2C) / (73 * s2C) := by
    rw [div_eq_div_iff h2 (mul_ne_zero (by norm_num) s2C_ne_zero)]
    ring
  have h1 : (73 : ℂ) * ((-1 - 6 * s2C) / (73 * s2C)) = (-1 - 6 * s2C) / s2C := by
    have h73 : (73 : ℂ) ≠ 0 := by norm_num
    rw [← mul_div_assoc, mul_comm (73 : ℂ) s2C, mul_comm (73 : ℂ) (-1 - 6 * s2C),
      mul_div_mul_right _ _ h73]
  rw [hgam, h1, div_div_eq_mul_div, neg_one_mul, neg_div, neg_inj, div_eq_div_iff h3 (by norm_num)]
  linear_combination -6 * s2C_sq

/-- **Conjugation relation at `tau73Neg2`**: `conj(param(τ₁)) = −param(τ₁) + (3/4, −3/8)`. -/
theorem hconj_tau73Neg2 :
    conjPointC E73Q (bridge73.param tau73Neg2) =
      (-1 : ℤ) • bridge73.param tau73Neg2 + ratPointC E73Q fricke73.T₀ := by
  change conjPointC E73Q (denom73.base.param tau73Neg2) = _
  rw [← frickeBezout73.param_J_smul tau73Neg2, ← fricke_gammaJ73_tau73Neg2]
  exact (fricke73.param_fricke (gammaJ73 • tau73Neg2)).trans
    (by rw [bridge73.param_smul gammaJ73 gammaJ73_mem tau73Neg2])

/-! ## The explicit `Kneg2`-rational Heegner point `yK73` and `t0_73` -/

theorem nonsingular_yK73 :
    (E73Q⁄Kneg2).toAffine.Nonsingular (⟨1 / 2, 3 / 2⟩ : Kneg2) (⟨-1 / 2, 3 / 4⟩ : Kneg2) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff]
  simp only [E73Q, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    WeierstrassCurve.toAffine]
  refine ⟨?_, ?_⟩
  · ext <;> simp [pow_succ] <;> norm_num
  · right
    intro h
    have him := congrArg QuadraticAlgebra.im h
    simp at him
    norm_num at him

/-- **The explicit CM Heegner point `yK73 = ((1 + 3ω)/2, (−2 + 3ω)/4) ∈ (E73Q⁄Kneg2)(Kneg2)`.** -/
def yK73 : (E73Q⁄Kneg2).toAffine.Point :=
  .some (⟨1 / 2, 3 / 2⟩ : Kneg2) (⟨-1 / 2, 3 / 4⟩ : Kneg2) nonsingular_yK73

theorem mapPointKToC_yK73 :
    mapPointKToC E73Q Kneg2 ιKneg2 yK73 = bridge73.param tau73Neg2 := by
  obtain ⟨h1, e1⟩ := mapPointKToC_some E73Q Kneg2 ιKneg2 nonsingular_yK73
  obtain ⟨h2, e2⟩ := param_eq_some_73 tau73Neg2 d73_tau73Neg2_ne_zero
  rw [yK73, e1, e2, Affine.Point.some.injEq, x73_tau73Neg2, y73_tau73Neg2, ιKneg2_mk, ιKneg2_mk]
  constructor <;> push_cast <;> ring

/-- `t₀ = −1 + 6ω ∈ Kneg2` mapping to `t₇₃(τ₁) = −1 + 6 i√2`. -/
def t0_73 : Kneg2 := ⟨-1, 6⟩

theorem ιKneg2_t0_73 : ιKneg2 t0_73 = t73 tau73Neg2 := by
  rw [t0_73, ιKneg2_mk, t73_tau73Neg2]
  push_cast; ring

theorem t0_73_ne_zero : t0_73 ≠ 0 := by
  intro h
  have hre := congrArg QuadraticAlgebra.re h
  simp [t0_73] at hre

end TauTrack.Level73
