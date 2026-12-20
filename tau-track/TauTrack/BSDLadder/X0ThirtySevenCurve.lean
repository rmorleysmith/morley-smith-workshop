module

public import TauTrack.BSDLadder.X0ThirtySevenShells
public import TauTrack.BSDLadder.Newform37
public import TauTrack.SerreDerivative.QExpansion
public import TauTrack.Szpiro.CartierHasse
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# `X₀(37)` covers `y² + y = x³ − x`: the weight-16 identity behind the parametrization

Let `f = q − 2q² − 3q³ + 2q⁴ − ⋯` be the newform of 37a1 (`newform37`, the cusp form
`(θ_C − θ_D)/2` of `S52/Cusp37.lean`), and put

  `G = (−9θ_A² + 11θ_Aθ_B + 3θ_Aθ_C − θ_B² + 3θ_Bθ_C − 3θ_C²)/4 = 1 − 2q − 5q² + q³ + ⋯`,

a modular form of weight 4 on `Γ₀(37)` built from the theta series of the four lattices of the
genus, and `H = f·ϑ₄G − 2G·ϑ₂f = f·DG − 2G·Df = −2q + 10q² + 6q³ − ⋯` (`ϑ_k = D − (k/12)E₂` the
Serre derivative, `D = q d/dq`; the `E₂` terms cancel), of weight 8. The weight-16 identity

  **`H² = f²(4G³ − 4Gf⁴ + f⁶)`**

holds by Sturm's bound for `M₁₆(Γ₀(37))` (coefficients `q⁰, …, q⁵⁰`; `[SL₂(ℤ) : Γ₀(37)] = 38`).
So `x = G/f² = q⁻² + 2q⁻¹ + 5 + 9q + 18q² + ⋯` and `2y + 1 = H/f⁴ = −2q⁻³ − 6q⁻² − 18q⁻¹ − ⋯`
satisfy `(2y + 1)² = 4x³ − 4x + 1`, that is **`y² + y = x³ − x`**, the curve 37a1, and
`Dx = H/f³ = f·(2y + 1)`: the invariant differential `dx/(2y + 1)` pulls back to `2πi f(z) dz`.

Over `ℤ` (normalised so that every coefficient is an integer): with `θ_L = ∑ r_L(2n) qⁿ`
(`thetaZ`), `φ₂ = θ_C − θ_D = 2f` (`phi2`), `g₄ = 4G` (`g4`) and `h = φ₂·θg₄ − 2g₄·θφ₂ = 8H`
(`hint`, `θ = X d/dX` of `Szpiro.Cartier.theta`), the identity reads

  `4h² = φ₂²(4g₄³ − 4g₄φ₂⁴ + φ₂⁶)` in `ℤ⟦q⟧` (`relZ37`).

## Main results

* `relZ37`: the weight-16 identity `4h² = φ₂²(4g₄³ − 4g₄φ₂⁴ + φ₂⁶)` in `ℤ⟦q⟧`.
* `sturm16`: `lhs16 = rhs16`, the same identity in `M₁₆(Γ₀(37))` for the modular forms
  `phiF = θ_C − θ_D`, `g4F` and `hF = phiF·ϑ₄g4F − 2g4F·ϑ₂phiF`, by Sturm's bound.
* `coeff_relZ37_le`: the identity coefficientwise up to `q⁵⁰`, from the kernel-checked tables.
* `map_phi2`: `φ₂` is twice the `q`-expansion of `newform37`; `coeff_zero_phi2`, `coeff_one_phi2`,
  `constantCoeff_g4`: `φ₂ = 2q + ⋯` and `g₄ = 4 + ⋯`.
* `map_thetaZ`, `map_phi2F`, `map_g4F`, `map_hint`: the integral series are the `q`-expansions
  of the modular forms `θ_L`, `phiF`, `g4F`, `hF`.

The shells `r_L(2m)` for `m ≤ 50`, the coefficient tables and their kernel checks are in
`X0ThirtySevenShells.lean`.

This is the parametrization of `X₀(37)⁺ = X₀(37)/w₃₇` by 37a1 studied by B. Mazur and
H. P. F. Swinnerton-Dyer, *Arithmetic of Weil curves*, Invent. Math. 25 (1974) `[memory]`, where
the coordinate `x` is a modular function on `X₀(37)⁺` with a double pole at the cusp `∞`. The link
reached here: the coordinates are written with the theta series of the four quaternion lattices
of level 37 instead of `℘`-functions. J. Sturm, *On the congruence of modular forms* (1987) for
the bound. Template: `Szpiro/X0ElevenCurve.lean` and `Szpiro/EichlerShimura11.lean` (level 11).
Lane D of the 8 Dec 2026 push.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.BSDLadder.X0ThirtySeven

open TauTrack.S52

/-! ## Integral `q`-expansions -/

/-- `θ_L` with integer coefficients: `∑ r_L(2n) qⁿ`. -/
noncomputable def thetaZ (c : TauTrack.S52.Gram37) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (c.lattice.representationNumber (2 * n) : ℤ)

/-- `θ_A`. -/
noncomputable def tA : PowerSeries ℤ := thetaZ gramA

/-- `θ_B`. -/
noncomputable def tB : PowerSeries ℤ := thetaZ gramB

/-- `θ_C`. -/
noncomputable def tC : PowerSeries ℤ := thetaZ gramC

/-- `θ_D`. -/
noncomputable def tD : PowerSeries ℤ := thetaZ gramD

/-- `2f`, twice the newform of 37a1. -/
noncomputable def phi2 : PowerSeries ℤ := tC - tD

/-- `4G`, where `G = x·f²` has weight 4. -/
noncomputable def g4 : PowerSeries ℤ :=
  -9 * tA ^ 2 + 11 * tA * tB + 3 * tA * tC - tB ^ 2 + 3 * tB * tC - 3 * tC ^ 2

/-- The Rankin–Cohen combination, `8·(f ϑG − 2G ϑf)`. -/
noncomputable def hint : PowerSeries ℤ :=
  phi2 * TauTrack.Szpiro.Cartier.theta g4 - 2 * g4 * TauTrack.Szpiro.Cartier.theta phi2

/-! ## The coefficients up to `q⁵⁰` -/

/-- `A` has the coefficients `a` up to `q⁵⁰`. -/
def Agree (A : ℤ⟦X⟧) (a : ℕ → ℤ) : Prop := ∀ n ≤ 50, coeff n A = a n

theorem Agree.mul {A B : ℤ⟦X⟧} {a b c : ℕ → ℤ} (hA : Agree A a) (hB : Agree B b)
    (hc : ∀ n ≤ 50, cv a b n = c n) : Agree (A * B) c := by
  intro n hn
  rw [← hc n hn, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hA i (hi'.trans hn), hB (n - i) ((Nat.sub_le n i).trans hn)]

theorem Agree.theta {A : ℤ⟦X⟧} {a : ℕ → ℤ} (hA : Agree A a) :
    Agree (Szpiro.Cartier.theta A) (th a) := by
  intro n hn
  rw [Szpiro.Cartier.coeff_theta, hA n hn, th]

theorem agree_tA : Agree tA (zN shellsA50) := fun n hn ↦ by
  rw [tA, thetaZ, coeff_mk, shells_gramA_50 n (by omega), zN]

theorem agree_tB : Agree tB (zN shellsB50) := fun n hn ↦ by
  rw [tB, thetaZ, coeff_mk, shells_gramB_50 n (by omega), zN]

theorem agree_tC : Agree tC (zN shellsC50) := fun n hn ↦ by
  rw [tC, thetaZ, coeff_mk, shells_gramC_50 n (by omega), zN]

theorem agree_tD : Agree tD (zN shellsD50) := fun n hn ↦ by
  rw [tD, thetaZ, coeff_mk, shells_gramD_50 n (by omega), zN]

theorem agree_phi2 : Agree phi2 (zT tPhi) := fun n hn ↦ by
  rw [phi2, map_sub, agree_tC n hn, agree_tD n hn, tPhi_spec n hn]

theorem agree_g4 : Agree g4 (zT tG4) := fun n hn ↦ by
  have hAA := agree_tA.mul agree_tA tAA_spec n hn
  have hAB := agree_tA.mul agree_tB tAB_spec n hn
  have hAC := agree_tA.mul agree_tC tAC_spec n hn
  have hBB := agree_tB.mul agree_tB tBB_spec n hn
  have hBC := agree_tB.mul agree_tC tBC_spec n hn
  have hCC := agree_tC.mul agree_tC tCC_spec n hn
  rw [← tG4_spec n hn, g4]
  simp only [sq, mul_assoc, neg_mul, map_add, map_sub, map_neg, coeff_ofNat_mul, hAA, hAB, hAC,
    hBB, hBC, hCC]

theorem agree_hint : Agree hint (zT tH) := fun n hn ↦ by
  have h1 := agree_phi2.mul agree_g4.theta tX1_spec n hn
  have h2 := agree_g4.mul agree_phi2.theta tX2_spec n hn
  rw [← tH_spec n hn, hint, mul_assoc 2, map_sub, coeff_ofNat_mul, h1, h2]

/-- **The weight-16 identity up to `q⁵⁰`**, from the tables. -/
theorem coeff_relZ37_le (n : ℕ) (hn : n ≤ 50) :
    coeff n (4 * hint ^ 2) = coeff n (phi2 ^ 2 * (4 * g4 ^ 3 - 4 * g4 * phi2 ^ 4 + phi2 ^ 6)) := by
  have hP2 := agree_phi2.mul agree_phi2 tP2_spec
  have hP4 := hP2.mul hP2 tP4_spec
  have hP6 := hP4.mul hP2 tP6_spec
  have hG2 := agree_g4.mul agree_g4 tG2_spec
  have hG3 := hG2.mul agree_g4 tG3_spec
  have hGP4 := agree_g4.mul hP4 tGP4_spec
  have hIn : Agree (4 * (g4 * g4 * g4) - 4 * (g4 * (phi2 * phi2 * (phi2 * phi2))) +
      phi2 * phi2 * (phi2 * phi2) * (phi2 * phi2)) (zT tIn) := fun m hm ↦ by
    rw [map_add, map_sub, coeff_ofNat_mul, coeff_ofNat_mul, hG3 m hm, hGP4 m hm, hP6 m hm,
      tIn_spec m hm]
  have hR := hP2.mul hIn tR_spec n hn
  have hL := agree_hint.mul agree_hint tHH_spec n hn
  have e : phi2 ^ 2 * (4 * g4 ^ 3 - 4 * g4 * phi2 ^ 4 + phi2 ^ 6) = phi2 * phi2 *
      (4 * (g4 * g4 * g4) - 4 * (g4 * (phi2 * phi2 * (phi2 * phi2))) +
        phi2 * phi2 * (phi2 * phi2) * (phi2 * phi2)) := by ring
  rw [e, hR, sq, coeff_ofNat_mul, hL, table50 n hn]

theorem coeff_zero_phi2 : coeff 0 phi2 = 0 := agree_phi2 0 (by norm_num)

theorem coeff_one_phi2 : coeff 1 phi2 = 2 := agree_phi2 1 (by norm_num)

theorem constantCoeff_g4 : constantCoeff g4 = 4 := by
  rw [← coeff_zero_eq_constantCoeff_apply, agree_g4 0 (by norm_num)]
  rfl

/-! ## The modular forms -/

/-- `Γ₀(37)` in `GL₂(ℝ)`. -/
abbrev Γ₃₇ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 37).map (mapGL ℝ)

theorem Γ₃₇_le : Γ₃₇ ≤ 𝒮ℒ := Subgroup.map_le_range _ _

/-- `φ = θ_C − θ_D = 2f`. -/
noncomputable def phiF : ModularForm Γ₃₇ 2 := gramC.thetaForm - gramD.thetaForm

/-- The product `θ_L θ_M`, of weight 4. -/
noncomputable def tt (c d : Gram37) : ModularForm Γ₃₇ 4 :=
  ModularForm.mcast (by norm_num) (c.thetaForm.mul d.thetaForm)

/-- `g₄ = −9θ_A² + 11θ_Aθ_B + 3θ_Aθ_C − θ_B² + 3θ_Bθ_C − 3θ_C² = 4G`. -/
noncomputable def g4F : ModularForm Γ₃₇ 4 :=
  (-9 : ℂ) • tt gramA gramA + (11 : ℂ) • tt gramA gramB + (3 : ℂ) • tt gramA gramC -
    tt gramB gramB + (3 : ℂ) • tt gramB gramC - (3 : ℂ) • tt gramC gramC

/-- `h = φ·ϑ₄g₄ − 2g₄·ϑ₂φ = 8H`, the Rankin–Cohen bracket `−[g₄, φ]/2`. -/
noncomputable def hF : ModularForm Γ₃₇ 8 :=
  ModularForm.mcast (by norm_num) (phiF.mul (Derivative.serreDerivativeMF 4 g4F Γ₃₇_le)) -
    (2 : ℂ) • ModularForm.mcast (by norm_num)
      (g4F.mul (Derivative.serreDerivativeMF 2 phiF Γ₃₇_le))

open Derivative in
theorem hF_apply (τ : ℍ) : hF τ = phiF τ * D g4F τ - 2 * (g4F τ * D phiF τ) := by
  simp only [hF, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  change phiF τ * serreDerivative 4 g4F τ - 2 * (g4F τ * serreDerivative 2 phiF τ) = _
  simp only [serreDerivative_apply]
  ring

open Derivative in
theorem coe_hF : ⇑hF = ⇑phiF * D ⇑g4F - (2 : ℂ) • (⇑g4F * D ⇑phiF) := by
  funext τ
  simp [hF_apply]

theorem isQNice37 {k : ℤ} (f : ModularForm Γ₃₇ k) : IsQNice ⇑f where
  per := SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map 37)
  hol := f.holo'
  bdd := ModularFormClass.bdd_at_infty f

theorem qExpansion_eq_qExpansionAt {k : ℤ} (f : ModularForm Γ₃₇ k) :
    qExpansion 1 f = qExpansionAt 1 f := by
  rw [qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

theorem qExpansion_mul37 {a b : ℤ} (f : ModularForm Γ₃₇ a) (g : ModularForm Γ₃₇ b) :
    qExpansion 1 (f.mul g) = qExpansion 1 f * qExpansion 1 g :=
  ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma0_map 37) f g

theorem cartier_theta_eq (f : ℂ⟦X⟧) : Szpiro.Cartier.theta f = TauTrack.theta f := by
  ext n
  rw [Szpiro.Cartier.coeff_theta, TauTrack.coeff_theta]

/-! ## Integral series as `q`-expansions -/

theorem map_thetaZ (c : Gram37) :
    PowerSeries.map (Int.castRingHom ℂ) (thetaZ c) = qExpansion 1 c.thetaForm := by
  ext n
  rw [coeff_map, thetaZ, coeff_mk, c.qExpansion_thetaForm_coeff]
  simp

theorem map_phi2F : PowerSeries.map (Int.castRingHom ℂ) phi2 = qExpansion 1 phiF := by
  rw [phi2, tC, tD, map_sub, map_thetaZ, map_thetaZ, phiF,
    qExpansion_eq_qExpansionAt (gramC.thetaForm - gramD.thetaForm), map_sub,
    ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt]

theorem qExpansion_tt (c d : Gram37) :
    qExpansion 1 (tt c d) = qExpansion 1 c.thetaForm * qExpansion 1 d.thetaForm := by
  rw [tt, ModularForm.qExpansion_mcast, qExpansion_mul37]

theorem map_g4F : PowerSeries.map (Int.castRingHom ℂ) g4 = qExpansion 1 g4F := by
  rw [qExpansion_eq_qExpansionAt, g4F]
  simp only [map_add, map_sub, map_smul, ← qExpansion_eq_qExpansionAt, qExpansion_tt,
    smul_eq_C_mul, map_neg C, map_ofNat C]
  simp only [g4, tA, tB, tC, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
    map_thetaZ]
  ring

theorem qExpansion_hF : qExpansion 1 hF = qExpansion 1 phiF * TauTrack.theta (qExpansion 1 g4F) -
    (2 : ℂ) • (qExpansion 1 g4F * TauTrack.theta (qExpansion 1 phiF)) := by
  have hp := isQNice37 phiF
  have hg := isQNice37 g4F
  rw [coe_hF, UpperHalfPlane.qExpansion_sub (hp.mul hg.deriv).analyticAt
    ((hg.mul hp.deriv).smul 2).analyticAt, UpperHalfPlane.qExpansion_smul
    (hg.mul hp.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hp.analyticAt hg.deriv.analyticAt,
    UpperHalfPlane.qExpansion_mul hg.analyticAt hp.deriv.analyticAt, qExpansion_D hg,
    qExpansion_D hp]

theorem map_hint : PowerSeries.map (Int.castRingHom ℂ) hint = qExpansion 1 hF := by
  rw [hint, map_sub, map_mul, map_mul, map_mul, Szpiro.Cartier.map_theta,
    Szpiro.Cartier.map_theta, map_phi2F, map_g4F, qExpansion_hF, cartier_theta_eq,
    cartier_theta_eq, map_ofNat, smul_eq_C_mul, map_ofNat C 2]
  ring

/-- **`φ₂` is twice the newform of 37a1.** -/
theorem map_phi2 : PowerSeries.map (Int.castRingHom ℂ) phi2 =
    2 * qExpansion 1 TauTrack.BSDLadder.Newform37.newform37.toCuspForm := by
  ext n
  rw [coeff_map, coeff_ofNat_mul, Newform37.coe_newform37, coe_cusp37a, qExpansion_form37a_coeff,
    phi2, tC, tD, map_sub, thetaZ, thetaZ, coeff_mk, coeff_mk]
  simp only [eq_intCast, Int.cast_sub, Int.cast_natCast]
  ring

/-! ## The weight-16 identity -/

/-- `h²`. -/
noncomputable def m0 : ModularForm Γ₃₇ 16 := ModularForm.mcast (by norm_num) (hF.mul hF)

/-- `φ²g₄³`. -/
noncomputable def m1 : ModularForm Γ₃₇ 16 := ModularForm.mcast (by norm_num)
  ((phiF.mul phiF).mul (g4F.mul (g4F.mul g4F)))

/-- `φ²·g₄φ⁴`. -/
noncomputable def m2 : ModularForm Γ₃₇ 16 := ModularForm.mcast (by norm_num)
  ((phiF.mul phiF).mul (g4F.mul ((phiF.mul phiF).mul (phiF.mul phiF))))

/-- `φ²·φ⁶`. -/
noncomputable def m3 : ModularForm Γ₃₇ 16 := ModularForm.mcast (by norm_num)
  ((phiF.mul phiF).mul ((phiF.mul phiF).mul ((phiF.mul phiF).mul (phiF.mul phiF))))

/-- `4h²`. -/
noncomputable def lhs16 : ModularForm Γ₃₇ 16 := (4 : ℂ) • m0

/-- `φ²(4g₄³ − 4g₄φ⁴ + φ⁶)`. -/
noncomputable def rhs16 : ModularForm Γ₃₇ 16 := (4 : ℂ) • m1 - (4 : ℂ) • m2 + m3

theorem qExpansion_lhs16 :
    qExpansion 1 lhs16 = PowerSeries.map (Int.castRingHom ℂ) (4 * hint ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs16, map_smul, ← qExpansion_eq_qExpansionAt, m0,
    ModularForm.qExpansion_mcast, qExpansion_mul37, map_mul, map_pow, map_hint, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_rhs16 : qExpansion 1 rhs16 = PowerSeries.map (Int.castRingHom ℂ)
    (phi2 ^ 2 * (4 * g4 ^ 3 - 4 * g4 * phi2 ^ 4 + phi2 ^ 6)) := by
  rw [qExpansion_eq_qExpansionAt, rhs16]
  simp only [map_add, map_sub, map_smul, ← qExpansion_eq_qExpansionAt, m1, m2, m3,
    ModularForm.qExpansion_mcast, qExpansion_mul37, smul_eq_C_mul, map_ofNat C]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_phi2F, map_g4F]
  ring

theorem card_quotient_Γ₃₇ : Nat.card (𝒮ℒ ⧸ Γ₃₇.subgroupOf 𝒮ℒ) = 38 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, Gamma0_prime_index 37 (by decide)]

/-- **The weight-16 identity** `4h² = φ²(4g₄³ − 4g₄φ⁴ + φ⁶)` in `M₁₆(Γ₀(37))`, by Sturm's bound
(coefficients `q⁰, …, q⁵⁰`). -/
theorem sturm16 : lhs16 = rhs16 := by
  have hw : Γ₃₇.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 37
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₃₇] at hi
  have hi50 : i ≤ 50 := by simpa using hi
  rw [hw, qExpansion_lhs16, qExpansion_rhs16, coeff_map, coeff_map, coeff_relZ37_le i hi50]

/-- **The weight-16 identity over `ℤ`**: `4h² = φ₂²(4g₄³ − 4g₄φ₂⁴ + φ₂⁶)` with `φ₂ = 2f`,
`g₄ = 4G`, `h = 8H`; equivalently `H² = f²(4G³ − 4Gf⁴ + f⁶)`, the curve `y² + y = x³ − x` in
`x = G/f²`, `2y + 1 = H/f⁴`. -/
theorem relZ37 : 4 * hint ^ 2 = phi2 ^ 2 * (4 * g4 ^ 3 - 4 * g4 * phi2 ^ 4 + phi2 ^ 6) := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← qExpansion_lhs16, ← qExpansion_rhs16, sturm16]

end TauTrack.BSDLadder.X0ThirtySeven
