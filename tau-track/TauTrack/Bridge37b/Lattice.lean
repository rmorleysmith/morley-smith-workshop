/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.Bridge37b.Connected
import TauTrack.PeriodBridge.Basic
import TauTrack.BSDLadder.EichlerShimura37b

/-!
# The periods of the newform of 37b1 lie in the period lattice of 37b1

Let `f = f_b` be the newform of 37b1 (`cusp37b`), `φ = 2f` (`phibF`), and `F, G, h` the forms of
weights 4, 4, 10 of `X0ThirtySevenBCurve.lean`, with `h = F·ϑG − G·ϑF` and the weight-20 identity
`4h² = φ²·F·(4G³ + 4G²F − 92GF² − 199F³)` (`sturm20`).

On `U = {z ∈ ℍ : F(z)·φ(z)·h(z) ≠ 0}` put `x = G/F`, `p = x + 1/3` and `q = 2h/(F²φ)`. Then
`q² = 4p³ − g₂p − g₃` with `g₂ = c₄/12`, `g₃ = c₆/216` of 37b1, and `p′ = 𝓔_f′·q`, where
`𝓔_f(τ) = 2πi ∫_{i∞}^τ f(z) dz`. The set `U` is open, connected (`Connected.lean`: `ℍ` minus the
zeros of a holomorphic function `≢ 0`) and `Γ₀(37)`-stable. The elliptic logarithm along `U`
(`Szpiro.CurveLift.exists_lift`) gives a constant `c` with `(℘, ℘′)(𝓔_f + c) = (p, q)` on `U`.

The functions `p, q` are `Γ₀(37)`-invariant (weights `4 − 4` and `10 − 8 − 2`). So for
`γ ∈ Γ₀(37)` and `τ ∈ U`, `(℘, ℘′)` agree at `𝓔_f(γτ) + c` and at `𝓔_f(τ) + c`, and
`𝓔_f(γτ) − 𝓔_f(τ) = 2πi ∫_{i∞}^{γ i∞} f(z) dz` lies in the period lattice.

The map `X₀(37) → 37b1` has degree 2 and the fibre over `O` is `{∞, P}` with `P` a non-cuspidal
point (B. Mazur and H. P. F. Swinnerton-Dyer, *Arithmetic of Weil curves*, Invent. Math. 25 (1974),
recalled): `x` has poles in `ℍ` on the orbit of `P`, where `F` vanishes. This is why the argument
runs on `U` and not on `ℍ`.

## Main results

* `apply_weight20`: the identity `4h² = φ²·F·I` at every point of `ℍ`.
* `qExpansion_FbF_ne_zero`, `qExpansion_phibF_ne_zero`, `qExpansion_hbF_ne_zero`: `F`, `φ`, `h`
  are not zero (`h = −43808 q⁸ + ⋯`).
* `exists_lift37b`: **the elliptic logarithm of `(x, y)` along `U`.**
* `period_mem_periodLattice37b`: **`2πi·∫_{i∞}^{γ i∞} f(z) dz ∈ Λ_{37b1}` for every
  `γ ∈ Γ₀(37)`.**
-/

open UpperHalfPlane hiding I
open Complex Real Set Filter Topology CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open PowerSeries TauCeti
open scoped MatrixGroups Manifold PeriodPair

local notation "𝒟" => Derivative.normalizedDerivOfComplex

noncomputable section

namespace TauTrack.Bridge37b

open TauTrack.S52 TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThirtySevenB
open TauTrack.Heegner.Level37 TauTrack.BSDLadder.EichlerShimura37b TauTrack.EichlerFricke
open TauTrack.HeegnerBridge.Instances

/-! ### Power series -/

/-- The coefficient of `X^{a+b}` in `A·B`, when `A` and `B` vanish to orders `a` and `b`. -/
theorem coeff_add_mul_of_lt {R : Type*} [CommRing R] {A B : R⟦X⟧} {a b : ℕ}
    (hA : ∀ i < a, coeff i A = 0) (hB : ∀ j < b, coeff j B = 0) :
    coeff (a + b) (A * B) = coeff a A * coeff b B := by
  obtain ⟨A', rfl⟩ := X_pow_dvd_iff.mpr hA
  obtain ⟨B', rfl⟩ := X_pow_dvd_iff.mpr hB
  have e : X ^ a * A' * (X ^ b * B') = X ^ (a + b) * (A' * B') := by ring
  have h1 := coeff_X_pow_mul (A' * B') (a + b) 0
  have h2 := coeff_X_pow_mul A' a 0
  have h3 := coeff_X_pow_mul B' b 0
  simp only [zero_add] at h1 h2 h3
  rw [e, h1, h2, h3, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, map_mul]

/-- `h = F·ϑG − G·ϑF = −43808 q⁸ + ⋯`. -/
theorem coeff_eight_hintb : coeff 8 hintb = -43808 := by
  have hG : ∀ j < 3, coeff j (Szpiro.Cartier.theta Gb) = 0 := fun j hj ↦ by
    rw [Szpiro.Cartier.coeff_theta, coeff_Gb_lt hj, mul_zero]
  have hF : ∀ j < 5, coeff j (Szpiro.Cartier.theta Fb) = 0 := fun j hj ↦ by
    rw [Szpiro.Cartier.coeff_theta, coeff_Fb_lt hj, mul_zero]
  have h1 : coeff 8 (Fb * Szpiro.Cartier.theta Gb) = coeff 5 Fb * coeff 3 (Szpiro.Cartier.theta Gb) :=
    coeff_add_mul_of_lt (a := 5) (b := 3) (fun i hi ↦ coeff_Fb_lt hi) hG
  have h2 : coeff 8 (Gb * Szpiro.Cartier.theta Fb) = coeff 3 Gb * coeff 5 (Szpiro.Cartier.theta Fb) :=
    coeff_add_mul_of_lt (a := 3) (b := 5) (fun i hi ↦ coeff_Gb_lt hi) hF
  rw [hintb, map_sub, h1, h2, Szpiro.Cartier.coeff_theta, Szpiro.Cartier.coeff_theta,
    coeff_five_Fb, coeff_three_Gb]
  norm_num

/-! ### The forms -/

theorem qExpansion_FbF_ne_zero : qExpansion 1 FbF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 5) map_Fb
  rw [h0, coeff_map, coeff_five_Fb, map_zero] at h
  norm_num at h

theorem qExpansion_phibF_ne_zero : qExpansion 1 phibF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 1) map_phib2
  rw [h0, coeff_map, coeff_one_phib2, map_zero] at h
  norm_num at h

theorem qExpansion_hbF_ne_zero : qExpansion 1 hbF ≠ 0 := by
  intro h0
  have h := congrArg (coeff 8) map_hintb
  rw [h0, coeff_map, coeff_eight_hintb, map_zero] at h
  norm_num at h

theorem phibF_apply (τ : ℍ) : phibF τ = 2 * cusp37b τ := by
  change gramA.thetaForm τ - gramB.thetaForm τ =
    2 * ((1 / 2 : ℂ) * (gramA.thetaForm τ - gramB.thetaForm τ))
  ring

/-- **The weight-20 identity at every point of `ℍ`**: `4h² = φ²·F·(4G³ + 4G²F − 92GF² − 199F³)`. -/
theorem apply_weight20 (τ : ℍ) :
    4 * hbF τ ^ 2 = phibF τ ^ 2 * (FbF τ * (4 * GbF τ ^ 3 + 4 * GbF τ ^ 2 * FbF τ -
      92 * GbF τ * FbF τ ^ 2 - 199 * FbF τ ^ 3)) := by
  have h := congrArg (fun M : ModularForm Γ₃₇ 20 ↦ M τ) sturm20
  change 4 * (hbF τ * hbF τ) = (phibF τ * phibF τ) * (FbF τ *
    (4 * (GbF τ * (GbF τ * GbF τ)) + 4 * ((GbF τ * GbF τ) * FbF τ) -
      92 * (GbF τ * (FbF τ * FbF τ)) - 199 * (FbF τ * (FbF τ * FbF τ)))) at h
  linear_combination h

/-- A modular form on `Γ₀(37)` transforms by `(cτ + d)^k`. -/
theorem apply_smul {k : ℤ} (M : ModularForm Γ₃₇ k) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) (w : ℍ) :
    M (γ • w) = denom γ w ^ k * M w := by
  have h := congrFun (M.slash_action_eq' (mapGL ℝ γ) (Subgroup.mem_map_of_mem _ hγ)) w
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
    ModularForm.SL_slash_apply] at h
  have hd := denom_ne_zero γ w
  have h' : M (γ • w) * denom γ w ^ (-k) = M w := h
  rw [← h', _root_.zpow_neg]
  field_simp [hd]

/-! ### The domain `U` -/

theorem isOpen_upper : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im

theorem analyticOnNhd_comp {k : ℤ} (M : ModularForm Γ₃₇ k) :
    AnalyticOnNhd ℂ (⇑M ∘ ofComplex) {z : ℂ | 0 < z.im} :=
  (UpperHalfPlane.mdifferentiable_iff.mp M.holo').analyticOnNhd isOpen_upper

/-- `F·φ·h` on `ℂ`. -/
def gU (z : ℂ) : ℂ := FbF (ofComplex z) * phibF (ofComplex z) * hbF (ofComplex z)

/-- **The domain `U = {z ∈ ℍ : F(z)·φ(z)·h(z) ≠ 0}`.** -/
def U37 : Set ℂ := {z : ℂ | 0 < z.im ∧ gU z ≠ 0}

theorem analyticOnNhd_gU : AnalyticOnNhd ℂ gU {z : ℂ | 0 < z.im} := fun z hz ↦
  ((analyticOnNhd_comp FbF z hz).mul (analyticOnNhd_comp phibF z hz)).mul
    (analyticOnNhd_comp hbF z hz)

theorem gU_coe (τ : ℍ) : gU τ = FbF τ * phibF τ * hbF τ := by
  simp only [gU, ofComplex_apply]

theorem mem_U37_coe {τ : ℍ} : (τ : ℂ) ∈ U37 ↔ FbF τ ≠ 0 ∧ phibF τ ≠ 0 ∧ hbF τ ≠ 0 := by
  simp only [U37, Set.mem_ofPred_eq, gU_coe, ne_eq, mul_eq_zero, not_or]
  exact ⟨fun h ↦ ⟨h.2.1.1, h.2.1.2, h.2.2⟩, fun h ↦ ⟨τ.im_pos, ⟨h.1, h.2.1⟩, h.2.2⟩⟩

theorem mem_U37 {z : ℂ} (hz : z ∈ U37) :
    FbF (ofComplex z) ≠ 0 ∧ phibF (ofComplex z) ≠ 0 ∧ hbF (ofComplex z) ≠ 0 := by
  have h := hz.2
  simp only [gU, ne_eq, mul_eq_zero, not_or] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `U` is not empty: `F`, `φ` and `h` do not vanish high in `ℍ`. -/
theorem exists_mem_U37 : ∃ τ : ℍ, (τ : ℂ) ∈ U37 := by
  obtain ⟨τ, hτ⟩ := (((eventually_ne_zero_atImInfty FbF qExpansion_FbF_ne_zero).and
    (eventually_ne_zero_atImInfty phibF qExpansion_phibF_ne_zero)).and
    (eventually_ne_zero_atImInfty hbF qExpansion_hbF_ne_zero)).exists
  exact ⟨τ, mem_U37_coe.mpr ⟨hτ.1.1, hτ.1.2, hτ.2⟩⟩

theorem isOpen_U37 : IsOpen U37 := by
  have h := analyticOnNhd_gU.continuousOn.isOpen_inter_preimage isOpen_upper
    (isOpen_compl_singleton (x := (0 : ℂ)))
  have e : U37 = {z : ℂ | 0 < z.im} ∩ gU ⁻¹' {0}ᶜ := Set.ext fun z ↦ Iff.rfl
  rw [e]
  exact h

theorem isPreconnected_U37 : IsPreconnected U37 := by
  obtain ⟨τ, hτ⟩ := exists_mem_U37
  exact isPreconnected_upper_setOf_ne_zero analyticOnNhd_gU τ.im_pos hτ.2

/-- **`U` is `Γ₀(37)`-stable.** -/
theorem smul_mem_U37 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) {τ : ℍ} (hτ : (τ : ℂ) ∈ U37) :
    ((γ • τ : ℍ) : ℂ) ∈ U37 := by
  obtain ⟨h1, h2, h3⟩ := mem_U37_coe.mp hτ
  have hd := denom_ne_zero γ τ
  rw [mem_U37_coe, apply_smul FbF hγ, apply_smul phibF hγ, apply_smul hbF hγ]
  exact ⟨mul_ne_zero (zpow_ne_zero _ hd) h1, mul_ne_zero (zpow_ne_zero _ hd) h2,
    mul_ne_zero (zpow_ne_zero _ hd) h3⟩

/-! ### The coordinates on `U` -/

/-- `p = x + b₂/12 = G/F + 1/3`. -/
def pU (z : ℂ) : ℂ := GbF (ofComplex z) / FbF (ofComplex z) + 1 / 3

/-- `q = 2y + a₁x + a₃ = 2h/(F²φ)`. -/
def qU (z : ℂ) : ℂ := 2 * hbF (ofComplex z) / (FbF (ofComplex z) ^ 2 * phibF (ofComplex z))

/-- The Eichler integral of `f_b` on `ℂ`. -/
def eU : ℂ → ℂ := eichler cusp37b ∘ ofComplex

theorem c₄_E37bQ : (E37bQ.c₄ : ℂ) = 1120 := by
  simp only [E37bQ, curve37b1, WeierstrassCurve.baseChange,
    WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  norm_num

theorem c₆_E37bQ : (E37bQ.c₆ : ℂ) = 36296 := by
  simp only [E37bQ, curve37b1, WeierstrassCurve.baseChange,
    WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  norm_num

/-- **The curve**: `q² = 4p³ − g₂p − g₃` on `U`. -/
theorem qU_sq {z : ℂ} (hz : z ∈ U37) :
    qU z ^ 2 = 4 * pU z ^ 3 - (periodPair E37bQ).g₂ * pU z - (periodPair E37bQ).g₃ := by
  obtain ⟨hF, hφ, -⟩ := mem_U37 hz
  have h := apply_weight20 (ofComplex z)
  rw [periodPair_g₂, periodPair_g₃, c₄_E37bQ, c₆_E37bQ]
  simp only [qU, pU]
  field_simp
  linear_combination (69984 : ℂ) * h

theorem hasDerivAt_comp {k : ℤ} (M : ModularForm Γ₃₇ k) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (⇑M ∘ ofComplex) (2 * π * I * 𝒟 (⇑M) (ofComplex z)) z := by
  have hd := ((analyticOnNhd_comp M z hz).differentiableAt).hasDerivAt
  have he := deriv_comp_ofComplex_eq (⇑M) (ofComplex z)
  rw [coe_ofComplex_of_im_pos hz] at he
  rwa [he] at hd

theorem hasDerivAt_eU {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt eU (π * I * phibF (ofComplex z)) z := by
  have h := hasDerivAt_eichler cusp37b hz
  rw [phibF_apply]
  refine h.congr_deriv ?_
  ring

/-- **The differential**: `p′ = 𝓔_f′·q` on `U`. -/
theorem deriv_pU {z : ℂ} (hz : z ∈ U37) : deriv pU z = deriv eU z * qU z := by
  obtain ⟨hF, hφ, -⟩ := mem_U37 hz
  have hG := hasDerivAt_comp GbF hz.1
  have hFd := hasDerivAt_comp FbF hz.1
  have hp : HasDerivAt pU
      ((2 * π * I * 𝒟 (⇑GbF) (ofComplex z) * FbF (ofComplex z) -
        GbF (ofComplex z) * (2 * π * I * 𝒟 (⇑FbF) (ofComplex z))) / FbF (ofComplex z) ^ 2) z :=
    (hG.div hFd hF).add_const (1 / 3)
  have hh : hbF (ofComplex z) = FbF (ofComplex z) * 𝒟 (⇑GbF) (ofComplex z) -
      GbF (ofComplex z) * 𝒟 (⇑FbF) (ofComplex z) := congrFun coe_hbF (ofComplex z)
  rw [hp.deriv, (hasDerivAt_eU hz.1).deriv, qU, hh]
  field_simp

theorem deriv_eU_ne_zero {z : ℂ} (hz : z ∈ U37) : deriv eU z ≠ 0 := by
  obtain ⟨-, hφ, -⟩ := mem_U37 hz
  rw [(hasDerivAt_eU hz.1).deriv]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero) hφ

/-- **The elliptic logarithm along `U`**: for a constant `c`, `𝓔_f + c` avoids the lattice on `U`
and `(℘, ℘′)(𝓔_f + c) = (p, q)` there. -/
theorem exists_lift37b : ∃ c : ℂ, ∀ z ∈ U37, eU z + c ∉ (periodPair E37bQ).lattice ∧
    ℘[periodPair E37bQ] (eU z + c) = pU z ∧ ℘'[periodPair E37bQ] (eU z + c) = qU z := by
  obtain ⟨τ₀, hτ₀⟩ := exists_mem_U37
  obtain ⟨hF₀, hφ₀, hh₀⟩ := mem_U37 hτ₀
  have hpD : DifferentiableOn ℂ pU U37 := fun z hz ↦
    (((hasDerivAt_comp GbF hz.1).div (hasDerivAt_comp FbF hz.1) (mem_U37 hz).1).add_const
      (1 / 3 : ℂ)).differentiableAt.differentiableWithinAt
  have heD : DifferentiableOn ℂ eU U37 := fun z hz ↦
    (hasDerivAt_eU hz.1).differentiableAt.differentiableWithinAt
  have hq : ContinuousAt qU (τ₀ : ℂ) := by
    have hH := analyticOnNhd_comp hbF _ hτ₀.1
    have hFa := analyticOnNhd_comp FbF _ hτ₀.1
    have hφa := analyticOnNhd_comp phibF _ hτ₀.1
    exact ((analyticAt_const.mul hH).div ((hFa.pow 2).mul hφa)
      (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)).continuousAt
  have hq₀ : qU (τ₀ : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hh₀) (mul_ne_zero (pow_ne_zero 2 hF₀) hφ₀)
  exact Szpiro.CurveLift.exists_lift (periodPair E37bQ) isOpen_U37 isPreconnected_U37 hpD heD
    (fun z hz ↦ qU_sq hz) (fun z hz ↦ deriv_pU hz) (fun z hz ↦ deriv_eU_ne_zero hz) hτ₀ hq hq₀

/-! ### Invariance and the periods -/

theorem pU_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) {τ : ℍ} (hτ : (τ : ℂ) ∈ U37) :
    pU ((γ • τ : ℍ) : ℂ) = pU τ := by
  obtain ⟨hF, -, -⟩ := mem_U37_coe.mp hτ
  have hd := zpow_ne_zero (4 : ℤ) (denom_ne_zero γ τ)
  simp only [pU, ofComplex_apply]
  rw [apply_smul GbF hγ, apply_smul FbF hγ]
  field_simp

theorem qU_smul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) {τ : ℍ} (hτ : (τ : ℂ) ∈ U37) :
    qU ((γ • τ : ℍ) : ℂ) = qU τ := by
  obtain ⟨hF, hφ, -⟩ := mem_U37_coe.mp hτ
  have hd := denom_ne_zero γ τ
  simp only [qU, ofComplex_apply]
  rw [apply_smul hbF hγ, apply_smul FbF hγ, apply_smul phibF hγ]
  have e10 : denom γ τ ^ (10 : ℤ) = (denom γ τ ^ (4 : ℤ)) ^ 2 * denom γ τ ^ (2 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hd]
    norm_num
  rw [e10]
  have h4 := zpow_ne_zero (4 : ℤ) hd
  have h2 := zpow_ne_zero (2 : ℤ) hd
  field_simp

/-- **The periods of `f_b` lie in the period lattice of 37b1**:
`2πi·∫_{i∞}^{γ i∞} f_b(z) dz ∈ Λ_{37b1}` for every `γ ∈ Γ₀(37)`. -/
theorem period_mem_periodLattice37b {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 37) :
    2 * π * I * Manin.LevelN.period cusp37b γ ∈ (E37bQ.baseChange ℂ).periodLattice := by
  have hlat : (periodPair E37bQ).lattice = (E37bQ.baseChange ℂ).periodLattice :=
    (Szpiro.RealPeriod.exists_periodPair_baseChange E37bQ).choose_spec.1
  obtain ⟨c, hc⟩ := exists_lift37b
  obtain ⟨τ, hτ⟩ := exists_mem_U37
  have hγτ := smul_mem_U37 hγ hτ
  obtain ⟨h1, h2, h3⟩ := hc _ hγτ
  obtain ⟨h1', h2', h3'⟩ := hc _ hτ
  have hsub := Szpiro.CurveLift.sub_mem_lattice_of_eq (periodPair E37bQ) h1 h1'
    (by rw [h2, h2', pU_smul hγ hτ]) (by rw [h3, h3', qU_smul hγ hτ])
  have e : eU ((γ • τ : ℍ) : ℂ) + c - (eU τ + c) = 2 * π * I * Manin.LevelN.period cusp37b γ := by
    simp only [eU, Function.comp_apply, ofComplex_apply]
    rw [eichler_smul cusp37b hγ]
    ring
  rw [← hlat, ← e]
  exact hsub

end TauTrack.Bridge37b
