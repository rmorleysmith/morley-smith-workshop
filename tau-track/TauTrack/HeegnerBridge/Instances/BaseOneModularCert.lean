/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDLadder.GenusOneTheta
public import TauTrack.S52.EtaPairForm
public import TauTrack.LevelEleven.EtaSq
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import all TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import all TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient

/-!
# Modular-form and Kronecker-certificate helpers for class-number-one CM evaluations

Provides reusable level-`N` modular forms and Kronecker-substitution `q`-expansion certificates
shared by `HeegnerBase19.lean` and `HeegnerBase17.lean`:

* `e4Form N`, `e4NForm N`, `e6Form N`, `e6NForm N`: `E₄(z)`, `E₄(Nz)`, `E₆(z)`, `E₆(Nz)` as
  `ModularForm (Γ0 N) k`, with `SL₂(ℤ)` transformation laws `E₄_smul`, `E₆_smul` and integral
  `q`-expansions `e4Z`, `e4NZ`, `e6Z`, `e6NZ`.
* `etaTwoForm`: for prime `N` and positive even `a, b` with even `(a + b) / 2`, `24 ∣ a + N b`,
  and `24 ∣ N a + b`, packages `η(z)ᵃ η(Nz)ᵇ` as `ModularForm (Γ0 N) ((a + b) / 2)` with
  nonvanishing `etaTwoForm_ne_zero` and integral `q`-expansion `etaTwoZ`.
* Kronecker `Cert` extensions: signed-integer tables (`packZ`, `packZAbs`, `cert_of_agreeZ`),
  shift `cert_X_pow_mul`, powers `cert_pow`, expansion `agreeZ_expand`, pentagonal series up to
  `q⁴⁶`, computable `e4List`/`e6List`, and the generic Sturm equality lemma
  `modularForm_eq_of_cert`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup PowerSeries
open TauCeti TauCeti.ModularForm TauCeti.EisensteinSeries
open TauTrack TauTrack.S52
open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.GenusOne
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open scoped MatrixGroups Real ArithmeticFunction.sigma Pointwise

noncomputable section

namespace TauTrack.HeegnerBridge.Instances

/-! ## `SL₂(ℤ)` transformation laws for `E₄` and `E₆` -/

theorem E₄_smul (γ : SL(2, ℤ)) (w : ℍ) :
    ModularForm.E₄ (γ • w) = denom γ w ^ 4 * ModularForm.E₄ w := by
  have h := ModularForm.E₄.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h
  have h2 := congrFun h w
  rw [ModularForm.SL_slash_apply] at h2
  have h3 : ModularForm.E₄ (γ • w) * denom γ w ^ (-4 : ℤ) = ModularForm.E₄ w := h2
  have hd := denom_ne_zero γ w
  rw [← h3, zpow_neg]
  field_simp

theorem E₆_smul (γ : SL(2, ℤ)) (w : ℍ) :
    ModularForm.E₆ (γ • w) = denom γ w ^ 6 * ModularForm.E₆ w := by
  have h := ModularForm.E₆.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h
  have h2 := congrFun h w
  rw [ModularForm.SL_slash_apply] at h2
  have h3 : ModularForm.E₆ (γ • w) * denom γ w ^ (-6 : ℤ) = ModularForm.E₆ w := h2
  have hd := denom_ne_zero γ w
  rw [← h3, zpow_neg]
  field_simp

/-! ## `E₄(z)`, `E₄(Nz)`, `E₆(z)`, `E₆(Nz)` as modular forms on `Γ₀(N)` -/

private theorem map_Gamma0_one_eq_SL :
    (Gamma0 1).map (mapGL ℝ) = (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := by
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_range, mem_Gamma0_iff_dvd, Nat.cast_one, one_dvd,
    true_and]

theorem Γ0_le_conjAct_scaleGL_SL (N : ℕ) [NeZero N] :
    Γ0 N ≤ ConjAct.toConjAct (scaleGL N)⁻¹ • (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := by
  have h := TauCeti.Gamma0_map_le_conjAct_scaleGL 1 N
  rw [mul_one, map_Gamma0_one_eq_SL] at h
  exact h

/-- `E₄(z)` restricted to `M₄(Γ₀(N))`. -/
def e4Form (N : ℕ) : ModularForm (Γ0 N) 4 :=
  ModularForm.restrict Γ0_le ModularForm.E₄

/-- `E₄(Nz)` in `M₄(Γ₀(N))`. -/
def e4NForm (N : ℕ) [NeZero N] : ModularForm (Γ0 N) 4 :=
  TauCeti.ModularForm.levelRaise N (Γ0_le_conjAct_scaleGL_SL N) ModularForm.E₄

/-- `E₆(z)` restricted to `M₆(Γ₀(N))`. -/
def e6Form (N : ℕ) : ModularForm (Γ0 N) 6 :=
  ModularForm.restrict Γ0_le ModularForm.E₆

/-- `E₆(Nz)` in `M₆(Γ₀(N))`. -/
def e6NForm (N : ℕ) [NeZero N] : ModularForm (Γ0 N) 6 :=
  TauCeti.ModularForm.levelRaise N (Γ0_le_conjAct_scaleGL_SL N) ModularForm.E₆

@[simp] theorem e4Form_apply (N : ℕ) (τ : ℍ) : e4Form N τ = ModularForm.E₄ τ := rfl
@[simp] theorem e4NForm_apply (N : ℕ) [NeZero N] (τ : ℍ) :
    e4NForm N τ = ModularForm.E₄ (scaleGL N • τ) :=
  TauCeti.ModularForm.levelRaise_apply _ _ τ

@[simp] theorem e6Form_apply (N : ℕ) (τ : ℍ) : e6Form N τ = ModularForm.E₆ τ := rfl
@[simp] theorem e6NForm_apply (N : ℕ) [NeZero N] (τ : ℍ) :
    e6NForm N τ = ModularForm.E₆ (scaleGL N • τ) :=
  TauCeti.ModularForm.levelRaise_apply _ _ τ

/-- Integral `q`-expansion of `E₄`: `1 + 240 ∑ σ₃(n) qⁿ`. -/
def e4Z : ℤ⟦X⟧ := 1 + 240 * TauCeti.divisorSumSeries (R := ℤ) 3

/-- Integral `q`-expansion of `E₆`: `1 − 504 ∑ σ₅(n) qⁿ`. -/
def e6Z : ℤ⟦X⟧ := 1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5

/-- Integral `q`-expansion of `E₄(Nz)`. -/
def e4NZ (N : ℕ) [NeZero N] : ℤ⟦X⟧ := PowerSeries.expand N (NeZero.ne N) e4Z

/-- Integral `q`-expansion of `E₆(Nz)`. -/
def e6NZ (N : ℕ) [NeZero N] : ℤ⟦X⟧ := PowerSeries.expand N (NeZero.ne N) e6Z

private theorem one_mem_strictPeriods_SL : (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  have h := TauCeti.one_mem_strictPeriods_Gamma0_map 1
  rwa [map_Gamma0_one_eq_SL] at h

theorem map_e4Z (N : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) e4Z = qExpansion 1 (e4Form N) := by
  have h : ⇑(e4Form N) = ⇑ModularForm.E₄ := rfl
  rw [h, TauCeti.ModularForm.qExpansion_E₄_eq, e4Z]

theorem map_e6Z (N : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) e6Z = qExpansion 1 (e6Form N) := by
  have h : ⇑(e6Form N) = ⇑ModularForm.E₆ := rfl
  rw [h, TauCeti.ModularForm.qExpansion_E₆_eq, e6Z]

theorem map_e4NZ (N : ℕ) [NeZero N] :
    PowerSeries.map (Int.castRingHom ℂ) (e4NZ N) = qExpansion 1 (e4NForm N) := by
  rw [e4NForm, TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL,
    TauCeti.ModularForm.qExpansion_E₄_eq, e4NZ, e4Z, PowerSeries.map_expand]

theorem map_e6NZ (N : ℕ) [NeZero N] :
    PowerSeries.map (Int.castRingHom ℂ) (e6NZ N) = qExpansion 1 (e6NForm N) := by
  rw [e6NForm, TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL,
    TauCeti.ModularForm.qExpansion_E₆_eq, e6NZ, e6Z, PowerSeries.map_expand]

/-! ## Generic two-divisor eta products `η(z)ᵃ η(Nz)ᵇ` in `M_k(Γ₀(N))` -/

section EtaTwo

/-- Exponent function assigning `a` to `δ = 1`, `b` to `δ = N`, and `0` elsewhere. -/
def etaTwoExp (N a b : ℕ) : ℕ → ℤ := fun δ ↦ if δ = 1 then (a : ℤ) else if δ = N then (b : ℤ) else 0

private theorem etaTwoExp_one (N a b : ℕ) : etaTwoExp N a b 1 = (a : ℤ) := by
  simp [etaTwoExp]

private theorem etaTwoExp_self {N : ℕ} (h1N : 1 ≠ N) (a b : ℕ) :
    etaTwoExp N a b N = (b : ℤ) := by
  simp [etaTwoExp, h1N.symm]

def etaTwo_cusp_aux (N a b : ℕ) [hp : Fact N.Prime]
    (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_even : Even a) (hb_even : Even b)
    (h24a : 24 ∣ a + N * b) (h24b : 24 ∣ N * a + b) :
    haveI : NeZero N := ⟨hp.out.ne_zero⟩
    CuspForm ((Gamma1 N).map (mapGL ℝ)) (((a + b) / 2 : ℕ) : ℤ) :=
  haveI : NeZero N := ⟨hp.out.ne_zero⟩
  have h1N : (1 : ℕ) ≠ N := hp.out.one_lt.ne
  have ha2 : 2 ∣ a + b := by
    obtain ⟨u, rfl⟩ := ha_even
    obtain ⟨v, rfl⟩ := hb_even
    exact ⟨u + v, by ring⟩
  have hsum : ∑ δ ∈ N.divisors, etaTwoExp N a b δ = 2 * (((a + b) / 2 : ℕ) : ℤ) := by
    rw [hp.out.divisors, Finset.sum_pair h1N, etaTwoExp_one, etaTwoExp_self h1N]
    have hdiv : 2 * ((a + b) / 2) = a + b := Nat.mul_div_cancel' ha2
    exact_mod_cast hdiv.symm
  have h24_1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * etaTwoExp N a b δ := by
    rw [hp.out.divisors, Finset.sum_pair h1N, etaTwoExp_one, etaTwoExp_self h1N]
    obtain ⟨m, hm⟩ := h24a
    refine ⟨(m : ℤ), ?_⟩
    have hmZ : ((a + N * b : ℕ) : ℤ) = 24 * (m : ℤ) := by exact_mod_cast hm
    push_cast at hmZ ⊢
    linarith
  have h24_2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * etaTwoExp N a b δ := by
    rw [hp.out.divisors, Finset.sum_pair h1N, etaTwoExp_one, etaTwoExp_self h1N,
      Nat.div_one, Nat.div_self hp.out.pos]
    obtain ⟨m, hm⟩ := h24b
    refine ⟨(m : ℤ), ?_⟩
    have hmZ : ((N * a + b : ℕ) : ℤ) = 24 * (m : ℤ) := by exact_mod_cast hm
    push_cast at hmZ ⊢
    linarith
  etaQuotientCuspForm N (etaTwoExp N a b) (((a + b) / 2 : ℕ) : ℤ) hsum h24_1 h24_2 (by
    intro d hd
    rw [hp.out.divisors, Finset.mem_insert, Finset.mem_singleton] at hd
    rw [etaQuotientOrder_def, hp.out.divisors, Finset.sum_pair h1N, etaTwoExp_one,
      etaTwoExp_self h1N, Int.natAbs_natCast]
    have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha_pos
    have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb_pos
    have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hp.out.pos
    rcases hd with rfl | rfl
    · simp only [Nat.gcd_one_right, Nat.cast_one, one_pow, one_mul, mul_one]
      positivity
    · simp only [Nat.gcd_one_left, Nat.gcd_self, Nat.cast_one, one_pow, one_mul, mul_one]
      positivity)

theorem etaTwo_mem_charSpace_one (N a b : ℕ) [hp : Fact N.Prime]
    (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_even : Even a) (hb_even : Even b)
    (hk_even : Even ((a + b) / 2)) (h24a : 24 ∣ a + N * b) (h24b : 24 ∣ N * a + b) :
    haveI : NeZero N := ⟨hp.out.ne_zero⟩
    etaTwo_cusp_aux N a b ha_pos hb_pos ha_even hb_even h24a h24b ∈
      cuspFormCharSpace (N := N) (((a + b) / 2 : ℕ) : ℤ) (1 : (ZMod N)ˣ →* ℂˣ) := by
  have : NeZero N := ⟨hp.out.ne_zero⟩
  have h1N : (1 : ℕ) ≠ N := hp.out.one_lt.ne
  rw [mem_cuspFormCharSpace_one_iff]
  rintro - ⟨γ, hγ, rfl⟩
  have ha2 : 2 ∣ a + b := by
    obtain ⟨u, rfl⟩ := ha_even
    obtain ⟨v, rfl⟩ := hb_even
    exact ⟨u + v, by ring⟩
  have hsum : ∑ δ ∈ N.divisors, etaTwoExp N a b δ = 2 * (((a + b) / 2 : ℕ) : ℤ) := by
    rw [hp.out.divisors, Finset.sum_pair h1N, etaTwoExp_one, etaTwoExp_self h1N]
    have hdiv : 2 * ((a + b) / 2) = a + b := Nat.mul_div_cancel' ha2
    exact_mod_cast hdiv.symm
  have h24_1 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, (δ : ℤ) * etaTwoExp N a b δ := by
    rw [hp.out.divisors, Finset.sum_pair h1N, etaTwoExp_one, etaTwoExp_self h1N]
    obtain ⟨m, hm⟩ := h24a
    refine ⟨(m : ℤ), ?_⟩
    have hmZ : ((a + N * b : ℕ) : ℤ) = 24 * (m : ℤ) := by exact_mod_cast hm
    push_cast at hmZ ⊢; linarith
  have h24_2 : (24 : ℤ) ∣ ∑ δ ∈ N.divisors, ((N / δ : ℕ) : ℤ) * etaTwoExp N a b δ := by
    rw [hp.out.divisors, Finset.sum_pair h1N, etaTwoExp_one, etaTwoExp_self h1N,
      Nat.div_one, Nat.div_self hp.out.pos]
    obtain ⟨m, hm⟩ := h24b
    refine ⟨(m : ℤ), ?_⟩
    have hmZ : ((N * a + b : ℕ) : ℤ) = 24 * (m : ℤ) := by exact_mod_cast hm
    push_cast at hmZ ⊢; linarith
  have hslash := etaQuotient_slash_eq_smul hsum h24_1 h24_2 hγ
  have hcop : Int.gcd (N : ℤ) (γ 1 1) = 1 := by
    have hrow := γ.isCoprime_row 1
    obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hγ
    exact Int.isCoprime_iff_gcd_eq_one.mp ((hrow.of_isCoprime_of_dvd_left ⟨t, ht⟩))
  have hsq_neg1 : ((kroneckerSym (-1) (γ 1 1) : ℤ) : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one (by simp)
  have hsq_N : ((kroneckerSym (N : ℤ) (γ 1 1) : ℤ) : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one hcop
  have hk1 : ((kroneckerSym (-1) (γ 1 1) : ℤ) : ℂ) ^ (((a + b) / 2 : ℕ) : ℤ) = 1 := by
    obtain ⟨m, hm⟩ := hk_even
    rw [zpow_natCast, hm, ← two_mul, pow_mul, hsq_neg1, one_pow]
  have h1a : ((kroneckerSym ((1 : ℕ) : ℤ) (γ 1 1) : ℤ) : ℂ) ^ (a : ℤ) = 1 := by
    simp [kroneckerSym_one_left]
  have hNb : ((kroneckerSym (N : ℤ) (γ 1 1) : ℤ) : ℂ) ^ (b : ℤ) = 1 := by
    obtain ⟨m, hm⟩ := hb_even
    rw [zpow_natCast, hm, ← two_mul, pow_mul, hsq_N, one_pow]
  have hchi : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ (((a + b) / 2 : ℕ) : ℤ) *
      ∏ δ ∈ N.divisors, (kroneckerSym δ (γ 1 1) : ℂ) ^ etaTwoExp N a b δ = 1 := by
    rw [hp.out.divisors, Finset.prod_pair h1N, etaTwoExp_one, etaTwoExp_self h1N, hk1, h1a, hNb,
      mul_one, mul_one]
  rw [hchi, one_smul] at hslash
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
  exact hslash

/-- **`η(z)ᵃ η(Nz)ᵇ` as a modular form of weight `(a + b) / 2` on `Γ₀(N)`** for prime `N`,
positive even `a, b` with even `(a + b) / 2`, `24 ∣ a + N b`, and `24 ∣ N a + b`. -/
def etaTwoForm (N a b : ℕ) [hp : Fact N.Prime]
    (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_even : Even a) (hb_even : Even b)
    (hk_even : Even ((a + b) / 2)) (h24a : 24 ∣ a + N * b) (h24b : 24 ∣ N * a + b) :
    ModularForm (Γ0 N) (((a + b) / 2 : ℕ) : ℤ) :=
  haveI : NeZero N := ⟨hp.out.ne_zero⟩
  CuspForm.toModularFormₗ
    (cuspFormCharSpaceOneEquiv N (((a + b) / 2 : ℕ) : ℤ)
      ⟨etaTwo_cusp_aux N a b ha_pos hb_pos ha_even hb_even h24a h24b,
        etaTwo_mem_charSpace_one N a b ha_pos hb_pos ha_even hb_even hk_even h24a h24b⟩)

theorem etaTwoForm_apply (N a b : ℕ) [hp : Fact N.Prime]
    (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_even : Even a) (hb_even : Even b)
    (hk_even : Even ((a + b) / 2)) (h24a : 24 ∣ a + N * b) (h24b : 24 ∣ N * a + b) (τ : ℍ) :
    etaTwoForm N a b ha_pos hb_pos ha_even hb_even hk_even h24a h24b τ =
      η (τ : ℂ) ^ a * η (N * (τ : ℂ)) ^ b := by
  have : NeZero N := ⟨hp.out.ne_zero⟩
  have h1N : (1 : ℕ) ≠ N := hp.out.one_lt.ne
  rw [etaTwoForm, CuspForm.toModularFormₗ_apply]
  change (cuspFormCharSpaceOneEquiv N (((a + b) / 2 : ℕ) : ℤ)
    ⟨etaTwo_cusp_aux N a b ha_pos hb_pos ha_even hb_even h24a h24b,
      etaTwo_mem_charSpace_one N a b ha_pos hb_pos ha_even hb_even hk_even h24a h24b⟩) τ = _
  rw [coe_cuspFormCharSpaceOneEquiv_apply]
  change etaQuotient N (etaTwoExp N a b) (τ : ℂ) = _
  rw [etaQuotient_apply, hp.out.divisors, Finset.prod_pair h1N, etaTwoExp_one, etaTwoExp_self h1N]
  simp [zpow_natCast]

theorem etaTwoForm_ne_zero (N a b : ℕ) [hp : Fact N.Prime]
    (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_even : Even a) (hb_even : Even b)
    (hk_even : Even ((a + b) / 2)) (h24a : 24 ∣ a + N * b) (h24b : 24 ∣ N * a + b) (τ : ℍ) :
    etaTwoForm N a b ha_pos hb_pos ha_even hb_even hk_even h24a h24b τ ≠ 0 := by
  have : NeZero N := ⟨hp.out.ne_zero⟩
  rw [etaTwoForm, CuspForm.toModularFormₗ_apply]
  change (cuspFormCharSpaceOneEquiv N (((a + b) / 2 : ℕ) : ℤ)
    ⟨etaTwo_cusp_aux N a b ha_pos hb_pos ha_even hb_even h24a h24b,
      etaTwo_mem_charSpace_one N a b ha_pos hb_pos ha_even hb_even hk_even h24a h24b⟩) τ ≠ 0
  rw [coe_cuspFormCharSpaceOneEquiv_apply]
  exact etaQuotient_ne_zero N (etaTwoExp N a b) τ.im_pos

/-- Integral `q`-expansion `q^v · ∏(1 − qⁿ)ᵃ · ∏(1 − q^{Nn})ᵇ` of `η(z)ᵃ η(Nz)ᵇ`. -/
def etaTwoZ (N a b v : ℕ) [NeZero N] : ℤ⟦X⟧ :=
  PowerSeries.X ^ v *
    (pentagonalSeries ℤ ^ a * PowerSeries.expand N (NeZero.ne N) (pentagonalSeries ℤ) ^ b)

private theorem rep_etaTwoZ (N a b v : ℕ) [NeZero N] (ha : a ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0) :
    Rep (etaTwoZ N a b v) (fun q ↦ q ^ v *
      ((∏' n : ℕ, (1 - q ^ (n + 1))) ^ a * (∏' n : ℕ, (1 - (q ^ N) ^ (n + 1))) ^ b)) :=
  (Rep.var.pow hv).mul ((Rep.euler.pow ha).mul ((rep_expand Rep.euler N (NeZero.ne N)).pow hb))

theorem map_etaTwoZ (N a b : ℕ) [hp : Fact N.Prime]
    (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_even : Even a) (hb_even : Even b)
    (hk_even : Even ((a + b) / 2)) (h24a : 24 ∣ a + N * b) (h24b : 24 ∣ N * a + b) :
    haveI : NeZero N := ⟨hp.out.ne_zero⟩
    PowerSeries.map (Int.castRingHom ℂ) (etaTwoZ N a b ((a + N * b) / 24)) =
      qExpansion 1 (etaTwoForm N a b ha_pos hb_pos ha_even hb_even hk_even h24a h24b) := by
  have : NeZero N := ⟨hp.out.ne_zero⟩
  set f := etaTwoForm N a b ha_pos hb_pos ha_even hb_even hk_even h24a h24b
  set v := (a + N * b) / 24
  have hv_mul : 24 * v = a + N * b := Nat.mul_div_cancel' h24a
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hv_mul
    omega
  have hprod : ∀ τ : ℍ, f τ = Function.Periodic.qParam 1 (τ : ℂ) ^ v *
      ((∏' n : ℕ, (1 - Function.Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ a *
        (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (τ : ℂ) ^ N) ^ (n + 1))) ^ b) := by
    intro τ
    have h1 : Function.Periodic.qParam 24 (τ : ℂ) ^ a *
        Function.Periodic.qParam 24 (N * (τ : ℂ)) ^ b =
        Function.Periodic.qParam 1 (τ : ℂ) ^ v := by
      simp only [Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      congr 1
      have hvc : (24 : ℂ) * (v : ℂ) = (a : ℂ) + (N : ℂ) * (b : ℂ) := by exact_mod_cast hv_mul
      push_cast
      linear_combination -(2 * π * Complex.I * (τ : ℂ) / 24) * hvc
    have h2 : ∀ n : ℕ, eta_q n (τ : ℂ) = Function.Periodic.qParam 1 (τ : ℂ) ^ (n + 1) := fun _ ↦ rfl
    have h3 : ∀ n : ℕ, eta_q n (N * (τ : ℂ)) =
        (Function.Periodic.qParam 1 (τ : ℂ) ^ N) ^ (n + 1) := by
      intro n
      simp only [eta_q, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    have e : ∀ x y P Q : ℂ, (x * P) ^ a * (y * Q) ^ b = (x ^ a * y ^ b) * (P ^ a * Q ^ b) := by
      intros; ring
    rw [etaTwoForm_apply]
    simp only [ModularForm.eta, h2, h3]
    rw [e, h1]
  ext n
  rw [PowerSeries.coeff_map]
  refine UpperHalfPlane.qExpansion_coeff_unique (f := f)
    (c := fun k ↦ ((etaTwoZ N a b v).coeff k : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero f zero_lt_one
      (TauCeti.one_mem_strictPeriods_Gamma0_map N)) (fun τ ↦ ?_) n
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := rep_etaTwoZ N a b v ha_pos.ne' hb_pos.ne' hv_ne _ hq
  beta_reduce at he
  rw [hprod, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

/-- Value of `η(z)^{2m} η(Nz)^{2n}` in terms of `etaSq`. -/
theorem etaTwoForm_eq_etaSq (N m n : ℕ) [hp : Fact N.Prime]
    (ha_pos : 0 < 2 * m) (hb_pos : 0 < 2 * n) (ha_even : Even (2 * m)) (hb_even : Even (2 * n))
    (hk_even : Even ((2 * m + 2 * n) / 2)) (h24a : 24 ∣ 2 * m + N * (2 * n))
    (h24b : 24 ∣ N * (2 * m) + 2 * n) (τ : ℍ) :
    haveI : NeZero N := ⟨hp.out.ne_zero⟩
    etaTwoForm N (2 * m) (2 * n) ha_pos hb_pos ha_even hb_even hk_even h24a h24b τ =
      etaSq τ ^ m * etaSq (scaleGL N • τ) ^ n := by
  have : NeZero N := ⟨hp.out.ne_zero⟩
  rw [etaTwoForm_apply, etaSq, etaSq, coe_scaleGL_smul, ← pow_mul, ← pow_mul]

end EtaTwo

/-! ## Kronecker certificate extensions -/

section KroneckerExt

/-- Horner's rule over `ℤ` for a signed integer table `Σ lᵢ Bⁱ`. -/
def packZ (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + B * packZ B xs

/-- `ℓ¹` norm of a signed integer table `Σ |lᵢ|`. -/
def packZAbs : List ℤ → ℤ
  | [] => 0
  | x :: xs => |x| + packZAbs xs

theorem sum_getD_eq_packZ (B : ℤ) (l : List ℤ) :
    ∑ n ∈ Finset.range l.length, l.getD n 0 * B ^ n = packZ B l := by
  induction l with
  | nil => simp [packZ]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', packZ, ← ih, Finset.mul_sum, add_comm]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [List.getD_cons_succ, pow_succ]
      ring

theorem sum_getD_abs_eq_packZAbs (l : List ℤ) :
    ∑ n ∈ Finset.range l.length, |l.getD n 0| = packZAbs l := by
  induction l with
  | nil => simp [packZAbs]
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', packZAbs, ← ih, add_comm]
    simp

/-- Certificate of a power series given by a signed integer table. -/
theorem cert_of_agreeZ (B : ℤ) {K : ℕ} {A : ℤ⟦X⟧} {l : List ℤ} (h : AgreeTo K A (zT l))
    (hlen : l.length = K + 1) : Cert B K A (packZ B l) (packZAbs l) := by
  constructor
  · have hE : ev B K A = packZ B l := by
      rw [ev, ← sum_getD_eq_packZ, hlen]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zT]
    rw [hE]
  · rw [nu, ← sum_getD_abs_eq_packZAbs, hlen]
    refine (Finset.sum_congr rfl fun n hn ↦ ?_).le
    rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), zT]

/-- Certificate of `X ^ v * A` from a certificate of `A`. -/
theorem cert_X_pow_mul {B : ℤ} {K : ℕ} {A : ℤ⟦X⟧} {e m : ℤ} (v : ℕ) (h : Cert B K A e m) :
    Cert B K (PowerSeries.X ^ v * A) (B ^ v * e) m := by
  constructor
  · have hsplit : ev B K (PowerSeries.X ^ v * A) ≡ B ^ v * ev B K A [ZMOD B ^ (K + 1)] := by
      rw [ev, ev, Finset.mul_sum]
      have h1 : ∑ n ∈ Finset.range (K + 1), coeff n (PowerSeries.X ^ v * A) * B ^ n =
          ∑ n ∈ Finset.Ico v (K + 1), coeff (n - v) A * B ^ n := by
        by_cases hv : v ≤ K + 1
        · rw [← Finset.sum_range_add_sum_Ico _ hv]
          have hlow : ∑ n ∈ Finset.range v, coeff n (PowerSeries.X ^ v * A) * B ^ n = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              rw [coeff_X_pow_mul', ite_eq_right (by have := Finset.mem_range.mp hn; omega), zero_mul]
          rw [hlow, zero_add]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [coeff_X_pow_mul', ite_eq_left (Finset.mem_Ico.mp hn).1]
        · have hv' : K + 1 ≤ v := by omega
          rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
          exact Finset.sum_eq_zero fun n hn ↦ by
            rw [coeff_X_pow_mul', ite_eq_right (by have := Finset.mem_range.mp hn; omega), zero_mul]
      have h2 : ∑ n ∈ Finset.Ico v (K + 1), coeff (n - v) A * B ^ n =
          ∑ j ∈ Finset.range (K + 1 - v), B ^ v * (coeff j A * B ^ j) := by
        refine Finset.sum_nbij' (fun n ↦ n - v) (fun j ↦ j + v)
          (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hn; omega))
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun n hn ↦ by have := Finset.mem_Ico.mp hn; omega)
          (fun j _ ↦ by omega)
          (fun n hn ↦ by
            have hnv : v ≤ n := (Finset.mem_Ico.mp hn).1
            rw [← mul_assoc, mul_comm (B ^ v), mul_assoc, ← pow_add, Nat.add_sub_of_le hnv])
      rw [h1, h2]
      have hle : K + 1 - v ≤ K + 1 := Nat.sub_le _ _
      rw [← Finset.sum_range_add_sum_Ico (fun j ↦ B ^ v * (coeff j A * B ^ j)) hle]
      have hhi : B ^ (K + 1) ∣ ∑ j ∈ Finset.Ico (K + 1 - v) (K + 1), B ^ v * (coeff j A * B ^ j) := by
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hj1 : K + 1 ≤ v + j := by have := Finset.mem_Ico.mp hj; omega
        have heq : B ^ v * (coeff j A * B ^ j) = coeff j A * B ^ (v + j) := by
          rw [pow_add]; ring
        rw [heq]
        exact Dvd.dvd.mul_left (pow_dvd_pow B hj1) _
      symm
      rw [Int.modEq_iff_dvd]
      simpa using dvd_neg.mpr hhi
    exact hsplit.trans (h.1.mul_left (B ^ v))
  · refine le_trans ?_ h.2
    rw [nu, nu]
    by_cases hv : v ≤ K + 1
    · rw [← Finset.sum_range_add_sum_Ico _ hv]
      have hlow : ∑ n ∈ Finset.range v, |coeff n (PowerSeries.X ^ v * A)| = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [coeff_X_pow_mul', ite_eq_right (by have := Finset.mem_range.mp hn; omega), abs_zero]
      rw [hlow, zero_add]
      have hbij : ∑ n ∈ Finset.Ico v (K + 1), |coeff n (PowerSeries.X ^ v * A)| =
          ∑ j ∈ Finset.range (K + 1 - v), |coeff j A| :=
        Finset.sum_nbij' (fun n ↦ n - v) (fun j ↦ j + v)
          (fun n hn ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hn; omega))
          (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
          (fun n hn ↦ by have := Finset.mem_Ico.mp hn; omega)
          (fun j _ ↦ by omega)
          (fun n hn ↦ by rw [coeff_X_pow_mul', ite_eq_left (Finset.mem_Ico.mp hn).1])
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
        fun _ _ _ ↦ abs_nonneg _
    · have hzero : ∑ n ∈ Finset.range (K + 1), |coeff n (PowerSeries.X ^ v * A)| = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [coeff_X_pow_mul', ite_eq_right (by have := Finset.mem_range.mp hn; omega), abs_zero]
      rw [hzero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Certificate of `A ^ k` by induction on `k`. -/
theorem cert_pow {B : ℤ} {K : ℕ} {A : ℤ⟦X⟧} {e m : ℤ} (h : Cert B K A e m) :
    ∀ k : ℕ, Cert B K (A ^ k) (e ^ k) (m ^ k)
  | 0 => by
    rw [pow_zero, pow_zero, pow_zero]
    constructor
    · rw [ev, Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [coeff_one, hn])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h0)]
      simp
    · rw [nu, Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [coeff_one, hn])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h0)]
      simp
  | k + 1 => by
    rw [pow_succ, pow_succ, pow_succ]
    exact (cert_pow h k).mul h

/-- Expand a coefficient table by `q ↦ q ^ N`, truncated to length `len`. -/
def expandList (N len : ℕ) (l : List ℤ) : List ℤ :=
  (List.range len).map fun n ↦ if N ∣ n then l.getD (n / N) 0 else 0

theorem length_expandList (N len : ℕ) (l : List ℤ) : (expandList N len l).length = len := by
  simp [expandList]

theorem agreeZ_expand {N K : ℕ} (hN : N ≠ 0) {A : ℤ⟦X⟧} {l : List ℤ}
    (h : AgreeTo K A (zT l)) :
    AgreeTo K (PowerSeries.expand N hN A) (zT (expandList N (K + 1) l)) := by
  intro n hn
  rw [PowerSeries.coeff_expand, zT, expandList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; omega), List.getElem_range]
  simp only [Option.map_some, Option.getD_some]
  split_ifs with hd
  · exact h (n / N) ((Nat.div_le_self n N).trans hn)
  · rfl

/-- Computable divisor-sum helper `∑_{1 ≤ d ≤ m, d ∣ n} d ^ k`. -/
def sigmaGo (k n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => sigmaGo k n d + if d + 1 ∣ n then (d + 1) ^ k else 0

/-- Computable `σ_k(n)` by structural recursion (fast in the kernel). -/
def sigmaFast (k n : ℕ) : ℕ := sigmaGo k n n

private theorem sigmaGo_eq (k n m : ℕ) :
    sigmaGo k n m = ∑ d ∈ Finset.Icc 1 m, if d ∣ n then d ^ k else 0 := by
  induction m with
  | zero => simp [sigmaGo]
  | succ m ih =>
    rw [sigmaGo, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]

theorem sigmaFast_eq_sigma (k n : ℕ) : sigmaFast k n = σ k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sigmaFast, sigmaGo]
  · rw [sigmaFast, sigmaGo_eq, ArithmeticFunction.sigma_apply, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, hn⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hd⟩

/-- Computable `q`-expansion table for `E₄` up to `q^K`. -/
def e4List (K : ℕ) : List ℤ :=
  (List.range (K + 1)).map fun n ↦ if n = 0 then 1 else 240 * (sigmaFast 3 n : ℤ)

/-- Computable `q`-expansion table for `E₆` up to `q^K`. -/
def e6List (K : ℕ) : List ℤ :=
  (List.range (K + 1)).map fun n ↦ if n = 0 then 1 else -504 * (sigmaFast 5 n : ℤ)

theorem length_e4List (K : ℕ) : (e4List K).length = K + 1 := by simp [e4List]
theorem length_e6List (K : ℕ) : (e6List K).length = K + 1 := by simp [e6List]

theorem agreeZ_e4 (K : ℕ) : AgreeTo K e4Z (zT (e4List K)) := by
  intro n hn
  rw [e4Z, map_add, coeff_one, coeff_ofNat_mul,
    TauCeti.coeff_divisorSumSeries, zT, e4List, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; omega), List.getElem_range]
  simp only [Option.map_some, Option.getD_some, sigmaFast_eq_sigma]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp [hn0]

theorem agreeZ_e6 (K : ℕ) : AgreeTo K e6Z (zT (e6List K)) := by
  intro n hn
  rw [e6Z, map_sub, coeff_one, coeff_ofNat_mul,
    TauCeti.coeff_divisorSumSeries, zT, e6List, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_range]; omega), List.getElem_range]
  simp only [Option.map_some, Option.getD_some, sigmaFast_eq_sigma]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp [hn0]

/-- Pentagonal-series table `∏(1 − qⁿ)` up to `q⁴⁶`. -/
def pent46 : List ℤ :=
  [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0,
   0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]

theorem length_pent46 : pent46.length = 46 + 1 := by decide

private theorem not_mem_range_pentagonal46 {n : ℕ} (hn : n ≤ 46)
    (h : n ∉ ({0, 1, 2, 5, 7, 12, 15, 22, 26, 35, 40} : Finset ℕ)) :
    n ∉ Set.range pentagonal := by
  rintro ⟨k, hk⟩
  rw [pentagonal_def] at hk
  have hle : k * (3 * k - 1) ≤ 93 := by omega
  have hk_lo : -5 ≤ k := by nlinarith
  have hk_hi : k ≤ 5 := by nlinarith
  interval_cases k <;> simp_all

theorem agreeZ_pent46 : AgreeTo 46 (pentagonalSeries ℤ) (zT pent46) := by
  intro n hn
  by_cases hmem : n ∈ ({0, 1, 2, 5, 7, 12, 15, 22, 26, 35, 40} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := coeff_pentagonalSeries_pentagonal ℤ 0
      simpa [pent46, zT, pentagonal_def] using h0
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 1
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-1)
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 2
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-2)
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 3
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-3)
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 4
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-4)
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ 5
    · simpa [pent46, zT, pentagonal_def] using coeff_pentagonalSeries_pentagonal ℤ (-5)
  · rw [coeff_pentagonalSeries_eq_zero ℤ (not_mem_range_pentagonal46 hn hmem)]
    have hzero : ∀ m ≤ 46, m ∉ ({0, 1, 2, 5, 7, 12, 15, 22, 26, 35, 40} : Finset ℕ) →
        zT pent46 m = 0 := by decide
    exact (hzero n hn hmem).symm

/-- Pentagonal-series table truncated to `q⁴²`. -/
def pent42 : List ℤ := pent46.take (42 + 1)

theorem length_pent42 : pent42.length = 42 + 1 := by decide

theorem agreeZ_pent42 : AgreeTo 42 (pentagonalSeries ℤ) (zT pent42) := by
  intro n hn
  rw [agreeZ_pent46 n (by omega)]
  have hEq : ∀ m ≤ 42, zT pent46 m = zT pent42 m := by decide
  exact hEq n hn

/-- **Generic Sturm equality via a Kronecker certificate** on `Γ₀(N)` (`N` prime). -/
theorem modularForm_eq_of_cert {N : ℕ} [NeZero N] (hN : N.Prime) {k : ℤ} {K : ℕ}
    (hk : (k * ((N + 1 : ℕ) : ℤ)).toNat / 12 ≤ K)
    {F G : ModularForm (Γ0 N) k} {A B : ℤ⟦X⟧}
    (hF : PowerSeries.map (Int.castRingHom ℂ) A = qExpansion 1 F)
    (hG : PowerSeries.map (Int.castRingHom ℂ) B = qExpansion 1 G)
    {base e m : ℤ} (hC : Cert base K (A - B) e m)
    (he : e % base ^ (K + 1) = 0) (hm : m < base) :
    F = G := by
  have hw : (Γ0 N).strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  refine ModularForm.eq_of_sturm_bound F G fun i hi ↦ ?_
  rw [Subgroup.card_quotient_mapGL_eq_index, Gamma0_prime_index N hN] at hi
  have hiK : i ≤ K := le_trans hi hk
  rw [hw, ← hF, ← hG, coeff_map, coeff_map]
  have hsub := hC.coeff_eq_zero he hm i hiK
  rw [map_sub, sub_eq_zero] at hsub
  exact congrArg (Int.castRingHom ℂ) hsub

end KroneckerExt

end TauTrack.HeegnerBridge.Instances
