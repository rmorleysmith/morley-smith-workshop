module

public import TauTrack.CentralValue32.PeterssonNorm

/-!
# The central value of the twist by `χ₋₈`: `L(f₃₂ ⊗ χ₋₈, 1) = ϖ/(2√2)`

With `f₃₂ = η(4z)²η(8z)²` (`eta32FormGamma0`) and `ϖ` the lemniscate constant:

* **`L_twistChiD_neg_eight_eta32`**: `L(f₃₂ ⊗ χ₋₈, 1) = ϖ/(2√2)`.

The proof is the Rankin–Selberg theorem
`RankinSelbergOne.petersson_trace_eq_central_L_product` at level `N = 32` and discriminant
`D = −8`,

`⟨f₃₂, tr_{256 → 32}(Θ · E₁^{(32, −8)})⟩ = (32/8π²)·√8·L(f₃₂, 1)·L(f₃₂ ⊗ χ₋₈, 1)`,

`Θ = 1/2 + Σ r(n) qⁿ` the theta series of `ℚ(√−2)`, read with the Petersson norm
`⟨f₃₂, f₃₂⟩ = ϖ²/(8π²)` (`peterssonNorm_eta32`) and `L(f₃₂, 1) = ϖ/4` (`centralValue32`):

* the trace is `32·Θ(z)·Θ(4z)` (`thetaTrace32Eight`, `coeff32_thetaTrace32Eight`);
* `32·Θ(z)·Θ(4z) − 8·f₃₂` (`eisPart32Eight`) satisfies `T₅ g = 6·g`
  (`heckeTNat_five_eisPart32Eight`, by the Sturm bound in the form
  `heckeTNat_five_eq_six_smul_of_coeff`), so it is orthogonal to `f₃₂` and
  `⟨f₃₂, 32·Θ(z)·Θ(4z)⟩ = 8·⟨f₃₂, f₃₂⟩` (`peterssonInnerCosetsMF_eta32_thetaTrace32Eight`).

Hence `8·ϖ²/(8π²) = (32/8π²)·2√2·(ϖ/4)·L(f₃₂ ⊗ χ₋₈, 1)`.

The integer tables: `thetaInt8 n` is the number of representations `n = x² + 2y²`, and
`traceInt8 k = 8·Σ_j thetaInt8(k − 4j)·thetaInt8(j)` are the coefficients of `32·Θ(z)·Θ(4z)`.
The numerical checks are in `scripts/numerics/petersson_norm_32.py`.
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.GrossZagier.GrossProjections
open HeckeRing.GL2 TauCeti TauCeti.ModularForm TauCeti.EisensteinSeries
open scoped MatrixGroups

namespace TauTrack.CentralValue32

/-! ### The discriminant `−8` -/

/-- `−8` is a fundamental discriminant. -/
theorem isFundamentalDiscr_neg_eight : Int.IsFundamentalDiscr (-8) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inr ⟨by decide, ?_, by decide⟩)
  rw [show (-8 : ℤ) / 4 = -(2 : ℕ) by decide]
  exact (Int.squarefree_natCast.mpr Nat.prime_two.squarefree).neg

instance : NeZero (-8 : ℤ).natAbs := ⟨by decide⟩

local notation "hD8" => isFundamentalDiscr_neg_eight

/-- The character `χ₋₈` on natural numbers, with integer values. -/
def chi8Int (d : ℕ) : ℤ :=
  if d % 8 = 1 then 1 else if d % 8 = 3 then 1 else if d % 8 = 5 then -1 else
    if d % 8 = 7 then -1 else 0

/-- `χ₋₈(d) = chi8Int d`. -/
theorem chiD_neg_eight_natCast (d : ℕ) :
    chiD hD8 ((d : ℕ) : ZMod (-8 : ℤ).natAbs) = (chi8Int d : ℂ) := by
  have h : chiD hD8 ((d : ℕ) : ZMod (-8 : ℤ).natAbs) = ((ZMod.χ₈' ((d : ℤ) : ZMod 8) : ℤ) : ℂ) := by
    dsimp [chiD]
    rw [show ((d : ℕ) : ZMod (-8 : ℤ).natAbs) = ((d : ℤ) : ZMod (-8 : ℤ).natAbs) by push_cast; rfl,
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    exact congrArg (Int.cast : ℤ → ℂ)
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_eight d)
  rw [h, ZMod.χ₈'_int_eq_if_mod_eight, chi8Int]
  congr 1
  have hlt : d % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : ((d : ℤ) % 2 = 0) ↔ (d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 6) := by omega
  have h8 : ((d : ℤ) % 8 = 1 ∨ (d : ℤ) % 8 = 3) ↔ (d % 8 = 1 ∨ d % 8 = 3) := by omega
  simp only [h2, h8]
  interval_cases hd : d % 8 <;> simp

/-- Twice the `n`-th Fourier coefficient of `Θ_{ℚ(√−2)} = 1/2 + Σ r(n) qⁿ`: the number of
representations `n = x² + 2y²`. -/
def thetaInt8 (n : ℕ) : ℤ := if n = 0 then 1 else 2 * ∑ d ∈ n.divisors, chi8Int d

/-- `B_{1, χ₋₈} = −1`. -/
theorem generalizedBernoulli_one_chiD_neg_eight :
    (chiD hD8).generalizedBernoulli 1 = -1 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one (chiD_ne_one (by norm_num) hD8)]
  have hU : (Finset.univ : Finset (ZMod (-8 : ℤ).natAbs)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  rw [hU]
  have h0 := chiD_neg_eight_natCast 0
  have h1 := chiD_neg_eight_natCast 1
  have h2 := chiD_neg_eight_natCast 2
  have h3 := chiD_neg_eight_natCast 3
  have h4 := chiD_neg_eight_natCast 4
  have h5 := chiD_neg_eight_natCast 5
  have h6 := chiD_neg_eight_natCast 6
  have h7 := chiD_neg_eight_natCast 7
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3 h4 h5 h6 h7
  have hv1 : (1 : ZMod (-8 : ℤ).natAbs).val = 1 := by decide
  have hv3 : (3 : ZMod (-8 : ℤ).natAbs).val = 3 := by decide
  have hv5 : (5 : ZMod (-8 : ℤ).natAbs).val = 5 := by decide
  have hv7 : (7 : ZMod (-8 : ℤ).natAbs).val = 7 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_singleton, h0, h1, h2, h3, h4, h5, h6, h7, hv1, hv3, hv5, hv7]
  norm_num [chi8Int]

/-- The Fourier coefficients of `Θ_{ℚ(√−2)}` are `thetaInt8 n / 2`. -/
theorem qExpansion_thetaK_neg_eight_coeff (n : ℕ) :
    (qExpansion 1 (thetaK hD8)).coeff n = (thetaInt8 n : ℂ) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [qExpansion_thetaK_coeff_zero (by norm_num) hD8, generalizedBernoulli_one_chiD_neg_eight]
    norm_num [thetaInt8]
  · rw [qExpansion_thetaK_coeff (by norm_num) hD8 hn, rK]
    simp only [chiD_neg_eight_natCast, thetaInt8, hn, ↓reduceIte]
    push_cast
    ring

/-- `[Γ₀(32) : Γ₀(256)] = 8`. -/
theorem relIndex_Gamma0_256_32 :
    (Gamma0 (32 * (-8 : ℤ).natAbs)).relIndex (Gamma0 32) = (-8 : ℤ).natAbs := by
  have h := Subgroup.relIndex_mul_index
    (Gamma0_le_Gamma0_of_dvd (show 2 ^ 5 ∣ 2 ^ 8 by norm_num))
  rw [Gamma0_prime_power_index 2 Nat.prime_two 5 (by norm_num),
    Gamma0_prime_power_index 2 Nat.prime_two 8 (by norm_num)] at h
  have h256 : 32 * (-8 : ℤ).natAbs = 2 ^ 8 := by decide
  have h8 : (-8 : ℤ).natAbs = 8 := by decide
  have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
  rw [h256, h8, h32]
  omega

/-- The trace `tr_{256 → 32}(Θ_{ℚ(√−2)} · E₁^{(32, −8)}) = 32·Θ(z)·Θ(4z)` in `M₂(Γ₀(32))`. -/
noncomputable def thetaTrace32Eight : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  traceMF 32 (32 * (-8 : ℤ).natAbs) (dvd_mul_right 32 _) (thetaKE1Prod 32 hD8)

/-- The Fourier coefficients of `32·Θ_{ℚ(√−2)}(z)·Θ_{ℚ(√−2)}(4z)`. -/
def traceInt8 (k : ℕ) : ℤ :=
  8 * ∑ j ∈ Finset.range (k / 4 + 1), thetaInt8 (k - 4 * j) * thetaInt8 j

/-- The `k`-th Fourier coefficient of `thetaTrace32Eight` is `traceInt8 k`. -/
theorem coeff32_thetaTrace32Eight (k : ℕ) :
    coeff32 k thetaTrace32Eight = (traceInt8 k : ℂ) := by
  rw [coeff32_apply, thetaTrace32Eight,
    qExpansion_traceMF_thetaKE1Prod_coeff (e := 4) (by norm_num) hD8 (by decide)
      (fun p hp h ↦ by rw [prime_dvd_32 hp h]; decide) relIndex_Gamma0_256_32 k]
  simp only [qExpansion_thetaK_neg_eight_coeff, traceInt8]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### The Hecke operator `T₅` and the central value -/

/-- A form `G ∈ M₂(Γ₀(32))` whose first nine coefficients satisfy the `T₅`-recurrence with
eigenvalue `6` has `T₅ G = 6·G` (the Sturm bound `modForm32_eq_zero_of_coeff`). -/
theorem heckeTNat_five_eq_six_smul_of_coeff (G : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2)
    (h : ∀ i < 9, coeff32 (5 * i) G + (if 5 ∣ i then 5 * coeff32 (i / 5) G else 0) =
      6 * coeff32 i G) :
    heckeTNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩)
        (ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32)) G) =
      (6 : ℂ) • ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32)) G := by
  set F : ModularForm ((Gamma1 32).map (mapGL ℝ)) 2 :=
    ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32)) G with hFdef
  have hF : F ∈ modFormCharSpace 2 (1 : (ZMod 32)ˣ →* ℂˣ) :=
    (mem_modFormCharSpace_one_iff _).mpr fun γ hγ ↦ by
      rw [ModularForm.coe_restrict]
      exact SlashInvariantFormClass.slash_action_eq _ γ hγ
  have hTF := heckeTNat_mem_modFormCharSpace (k := 2) (χ := 1) Nat.prime_five hF
  have hFcoeff : ∀ k : ℕ, (qExpansion 1 F).coeff k = coeff32 k G := fun k ↦ rfl
  have hzero : modFormCharSpaceOneEquiv 32 2 ⟨_, hTF⟩ - (6 : ℂ) • G = 0 := by
    apply modForm32_eq_zero_of_coeff
    intro i hi
    rw [map_sub, map_smul, smul_eq_mul]
    have hT : coeff32 i (modFormCharSpaceOneEquiv 32 2 ⟨_, hTF⟩) =
        coeff32 (5 * i) G + if 5 ∣ i then 5 * coeff32 (i / 5) G else 0 := by
      rw [coeff32_apply, coe_modFormCharSpaceOneEquiv_apply]
      change (qExpansion 1
        ⇑(heckeTNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩) F)).coeff i = _
      rw [heckeTNat_def,
        qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
          2 Nat.prime_five (by decide) 1 hF i, hFcoeff, hFcoeff]
      simp
    rw [hT, h i hi, sub_self]
  have hcoe : (⇑(modFormCharSpaceOneEquiv 32 2 ⟨_, hTF⟩) : ℍ → ℂ) =
      ⇑(heckeTNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩) F) :=
    coe_modFormCharSpaceOneEquiv_apply _
  ext τ
  have hτ := congrArg (fun g : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 ↦ g τ) hzero
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_zero, Pi.zero_apply] at hτ
  rw [hcoe] at hτ
  have h6 : ((6 : ℂ) • F) τ = ((6 : ℂ) • G) τ := rfl
  rw [h6]
  linear_combination hτ

/-- The part of `32·Θ(z)·Θ(4z)` (`Θ = Θ_{ℚ(√−2)}`) complementary to the cusp form:
`32·Θ(z)·Θ(4z) − 8·f₃₂`. -/
noncomputable def eisPart32Eight : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  thetaTrace32Eight - (8 : ℂ) • CuspForm.toModularFormₗ eta32FormGamma0

/-- The `k`-th Fourier coefficient of `eisPart32Eight` is `traceInt8 k − 8·a_k(f₃₂)`. -/
theorem coeff32_eisPart32Eight (k : ℕ) :
    coeff32 k eisPart32Eight =
      (traceInt8 k : ℂ) - 8 * ((TauTrack.S54.eta32Series.coeff k : ℤ) : ℂ) := by
  rw [eisPart32Eight, map_sub, map_smul, coeff32_thetaTrace32Eight, smul_eq_mul, coeff32_apply]
  congr 2
  exact qExpansion_eta32FormGamma0_coeff k

/-- `T₅` acts on `32·Θ(z)·Θ(4z) − 8·f₃₂` by `6 = 1 + 5`. -/
theorem heckeTNat_five_eisPart32Eight :
    heckeTNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩)
        (ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32)) eisPart32Eight) =
      (6 : ℂ) • ModularForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma0 32))
        eisPart32Eight := by
  apply heckeTNat_five_eq_six_smul_of_coeff
  intro i hi
  simp only [coeff32_eisPart32Eight]
  have e0 := TauTrack.S56.coeff_eta32Series_zero
  have e1 := TauTrack.S56.coeff_eta32Series_one
  have e5 := coeff_eta32Series_five
  have e25 := coeff_eta32Series_twentyFive
  have ez : ∀ n : ℕ, n % 4 ≠ 1 → TauTrack.S54.eta32Series.coeff n = 0 :=
    fun n hn ↦ TauTrack.S54.coeff_eta32Series_of_mod_four hn
  have t0 : traceInt8 0 = 8 := by decide
  have t1 : traceInt8 1 = 16 := by decide
  have t2 : traceInt8 2 = 16 := by decide
  have t3 : traceInt8 3 = 32 := by decide
  have t4 : traceInt8 4 = 32 := by decide
  have t5 : traceInt8 5 = 32 := by decide
  have t6 : traceInt8 6 = 64 := by decide
  have t7 : traceInt8 7 = 64 := by decide
  have t8 : traceInt8 8 = 64 := by decide
  have t10 : traceInt8 10 = 96 := by decide
  have t15 : traceInt8 15 = 192 := by decide
  have t20 : traceInt8 20 = 192 := by decide
  have t25 : traceInt8 25 = 240 := by decide
  have t30 : traceInt8 30 = 384 := by decide
  have t35 : traceInt8 35 = 384 := by decide
  have t40 : traceInt8 40 = 384 := by decide
  interval_cases i
  · norm_num [t0, e0]
  · norm_num [t1, t5, e1, e5]
  · norm_num [t2, t10, ez 2 (by decide), ez 10 (by decide)]
  · norm_num [t3, t15, ez 3 (by decide), ez 15 (by decide)]
  · norm_num [t4, t20, ez 4 (by decide), ez 20 (by decide)]
  · norm_num [t5, t25, t1, e5, e25, e1]
  · norm_num [t6, t30, ez 6 (by decide), ez 30 (by decide)]
  · norm_num [t7, t35, ez 7 (by decide), ez 35 (by decide)]
  · norm_num [t8, t40, ez 8 (by decide), ez 40 (by decide)]

/-- `⟨f₃₂, 32·Θ(z)·Θ(4z)⟩ = 8·⟨f₃₂, f₃₂⟩`, `Θ = Θ_{ℚ(√−2)}`. -/
theorem peterssonInnerCosetsMF_eta32_thetaTrace32Eight :
    peterssonInnerCosetsMF eta32FormGamma0 thetaTrace32Eight =
      8 * peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) := by
  have h0 : peterssonInnerCosetsMF eta32FormGamma0 eisPart32Eight = 0 :=
    peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne (N := 32) (n := 5) 2 (by decide)
      eta32FormGamma0 eisPart32Eight heckeTCuspNat_five_eta32FormGamma0
      heckeTNat_five_eisPart32Eight (by norm_num [map_ofNat])
  have hsplit : thetaTrace32Eight =
      eisPart32Eight + (8 : ℂ) • CuspForm.toModularFormₗ eta32FormGamma0 := by
    rw [eisPart32Eight, sub_add_cancel]
  rw [hsplit, peterssonInnerCosetsMF_add_right, h0, zero_add,
    peterssonInnerCosetsMF_smul_right]

open TauCeti.Real in
/-- **The central value of the twist by `χ₋₈`**: `L(f₃₂ ⊗ χ₋₈, 1) = ϖ/(2√2)`, `ϖ` the lemniscate
constant. -/
theorem L_twistChiD_neg_eight_eta32 :
    ModularForm.L two_pos (twistChiD 32 hD8 eta32FormGamma0) 1 =
      ((lemniscateConstant / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
  have hRS := petersson_trace_eq_central_L_product (N := 32) (D := -8) (by norm_num) hD8
    eta32FormGamma0 isWeightTwoHeckeSeq_eta32FormGamma0 qExpansion_eta32FormGamma0_conj
  have h8 := peterssonInnerCosetsMF_eta32_thetaTrace32Eight
  rw [thetaTrace32Eight, hRS, peterssonNorm_eta32, centralValue32] at h8
  have hsqrt : Real.sqrt (((-8 : ℤ).natAbs : ℕ) : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (((-8 : ℤ).natAbs : ℕ) : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h8
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hϖ : (lemniscateConstant : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr lemniscateConstant_pos.ne'
  push_cast at h8 ⊢
  field_simp at h8 ⊢
  linear_combination (1 / 32 : ℂ) * h8

end TauTrack.CentralValue32
