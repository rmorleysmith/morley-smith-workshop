module

public import TauTrack.BSDLadder.X0ThirtySevenBShells

/-!
# `X₀(37)` covers 37b1: the weight-20 identity, by Sturm's bound

The integral series of `X0ThirtySevenBShells.lean` are `q`-expansions of modular forms on
`Γ₀(37)`: `θ_A, θ_B, θ_C` of the theta series of the lattices (`map_th37`), `φ_b = θ_A − θ_B = 2f_b`
of `phibF` (`Heegner/Level37Forms.lean`), `F`, `G` of the weight-4 forms `FbF`, `GbF` (sums of
products `θᵢθⱼ`, `map_pairSum37`), and `h = F·θG − G·θF` of the weight-10 form
`hbF = FbF·ϑ₄GbF − GbF·ϑ₄FbF` (Serre derivatives; the `E₂` terms cancel, `map_hintb`). So both
sides of `4h² = φ_b²·F·I` are `q`-expansions of forms in `M₂₀(Γ₀(37))` (`lhs20`, `rhs20`), and
Sturm's bound for index 38 is `⌊20·38/12⌋ = 63`.

## Main results

* `sturm20`: **`lhs20 = rhs20`** in `M₂₀(Γ₀(37))`, from the coefficients `q⁰, …, q⁶³`
  (`coeffs37b`, TauCeti's `ModularForm.eq_of_sturm_bound`).
* `rel37b`: **the identity `4h² = φ_b²·F·(4G³ + 4G²F − 92GF² − 199F³)` in `ℤ⟦q⟧`**: with
  `x = G/F` and `2y + 1 = h/(F²f_b)`, the functions `x`, `y` on `X₀(37)` satisfy
  `y² + y = x³ + x² − 23x − 50` (37b1) and `q dx/dq = f_b·(2y + 1)`.
* `map_phib2_cusp37b`: `φ_b` is twice the `q`-expansion of `cusp37b`.

Classical sources: J. Sturm, *On the congruence of modular forms* (1987); B. Mazur and
H. P. F. Swinnerton-Dyer, *Arithmetic of Weil curves*, Invent. Math. 25 (1974), for the two
elliptic quotients of `X₀(37)` (`[memory]`). Template: `X0ThreeEightyNineCurve.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

noncomputable section

namespace TauTrack.BSDLadder.X0ThirtySevenB

open TauTrack.S52 TauTrack.BSDLadder.X0ThirtySeven TauTrack.Heegner.Level37

/-! ## Modular forms on `Γ₀(37)` -/

theorem map_th37 (k : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (th37 k) = qExpansion 1 (lat37 k).thetaForm :=
  map_thetaZ _

/-- `Σ c θᵢθⱼ` as a modular form of weight 4. -/
def pairMF37 (l : List (ℕ × ℕ × ℤ)) : ModularForm Γ₃₇ 4 :=
  (l.map fun t ↦ (t.2.2 : ℂ) • tt (lat37 t.1) (lat37 t.2.1)).sum

theorem map_pairSum37 (l : List (ℕ × ℕ × ℤ)) :
    PowerSeries.map (Int.castRingHom ℂ) (pairSum37 l) = qExpansion 1 (pairMF37 l) := by
  induction l with
  | nil =>
    rw [pairSum37, pairMF37, List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, map_zero,
      qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    rw [pairSum37, pairMF37, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons] at *
    rw [map_add, ih, qExpansion_eq_qExpansionAt (_ + _), map_add, map_smul,
      ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt, qExpansion_tt, map_mul,
      map_mul, map_C, map_th37, map_th37, smul_eq_C_mul]
    simp

/-- `F`, of weight 4. -/
def FbF : ModularForm Γ₃₇ 4 := pairMF37 cFb

/-- `G`, of weight 4. -/
def GbF : ModularForm Γ₃₇ 4 := pairMF37 cGb

theorem map_Fb : PowerSeries.map (Int.castRingHom ℂ) Fb = qExpansion 1 FbF := map_pairSum37 cFb

theorem map_Gb : PowerSeries.map (Int.castRingHom ℂ) Gb = qExpansion 1 GbF := map_pairSum37 cGb

/-- `h = F·ϑ₄G − G·ϑ₄F`, of weight 10. -/
def hbF : ModularForm Γ₃₇ 10 :=
  ModularForm.mcast (by norm_num) (FbF.mul (Derivative.serreDerivativeMF 4 GbF Γ₃₇_le)) -
    ModularForm.mcast (by norm_num) (GbF.mul (Derivative.serreDerivativeMF 4 FbF Γ₃₇_le))

open Derivative in
theorem coe_hbF : ⇑hbF = ⇑FbF * D ⇑GbF - ⇑GbF * D ⇑FbF := by
  funext τ
  simp only [hbF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change FbF τ * serreDerivative 4 GbF τ - GbF τ * serreDerivative 4 FbF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_hbF : qExpansion 1 hbF = qExpansion 1 FbF * TauTrack.theta (qExpansion 1 GbF) -
    qExpansion 1 GbF * TauTrack.theta (qExpansion 1 FbF) := by
  have hf := isQNice37 FbF
  have hg := isQNice37 GbF
  rw [coe_hbF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_hintb : PowerSeries.map (Int.castRingHom ℂ) hintb = qExpansion 1 hbF := by
  rw [hintb, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_Fb, map_Gb, qExpansion_hbF, cartier_theta_eq, cartier_theta_eq]

/-- **`φ_b` is twice the newform of 37b1.** -/
theorem map_phib2_cusp37b :
    PowerSeries.map (Int.castRingHom ℂ) phib2 = 2 * qExpansion 1 cusp37b := by
  ext n
  rw [coeff_map, coeff_ofNat_mul, coe_cusp37b, qExpansion_form37b_coeff, phib2, tA, tB, map_sub,
    thetaZ, thetaZ, coeff_mk, coeff_mk]
  simp only [eq_intCast, Int.cast_sub, Int.cast_natCast]
  ring

/-! ## The weight-20 identity -/

/-- `I = 4G³ + 4G²F − 92GF² − 199F³`, of weight 12. -/
def ibF : ModularForm Γ₃₇ 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (GbF.mul (GbF.mul GbF)) +
    (4 : ℂ) • ModularForm.mcast (by norm_num) ((GbF.mul GbF).mul FbF) -
    (92 : ℂ) • ModularForm.mcast (by norm_num) (GbF.mul (FbF.mul FbF)) -
    (199 : ℂ) • ModularForm.mcast (by norm_num) (FbF.mul (FbF.mul FbF))

/-- `4h²`. -/
def lhs20 : ModularForm Γ₃₇ 20 := (4 : ℂ) • ModularForm.mcast (by norm_num) (hbF.mul hbF)

/-- `φ_b²·F·I`. -/
def rhs20 : ModularForm Γ₃₇ 20 :=
  ModularForm.mcast (by norm_num) ((phibF.mul phibF).mul (FbF.mul ibF))

theorem qExpansion_lhs20 :
    qExpansion 1 lhs20 = PowerSeries.map (Int.castRingHom ℂ) (4 * hintb ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul37, map_mul, map_pow, map_hintb, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_ibF : qExpansion 1 ibF = PowerSeries.map (Int.castRingHom ℂ) innerb := by
  rw [qExpansion_eq_qExpansionAt, ibF]
  simp only [map_add, map_sub, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul37, smul_eq_C_mul, map_ofNat C]
  simp only [innerb, map_mul, map_add, map_sub, map_pow, map_ofNat, map_Fb, map_Gb]
  ring

theorem qExpansion_rhs20 :
    qExpansion 1 rhs20 = PowerSeries.map (Int.castRingHom ℂ) (phib2 ^ 2 * (Fb * innerb)) := by
  rw [rhs20, ModularForm.qExpansion_mcast, qExpansion_mul37, qExpansion_mul37,
    qExpansion_mul37, qExpansion_ibF, map_mul, map_mul, map_pow, map_phib2, map_Fb]
  ring

/-- **The weight-20 identity in `M₂₀(Γ₀(37))`**, from its first 64 coefficients (Sturm). -/
theorem sturm20 : lhs20 = rhs20 := by
  have hw : Γ₃₇.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 37
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₃₇] at hi
  have hi63 : i ≤ 63 := by simpa using hi
  rw [hw, qExpansion_lhs20, qExpansion_rhs20, coeff_map, coeff_map, coeffs37b i hi63]

/-- **The identity `4h² = φ_b²·F·I` in `ℤ⟦q⟧`**: the curve `y² + y = x³ + x² − 23x − 50` in
`x = G/F`, `2y + 1 = h/(F²f_b)`, and `q dx/dq = f_b·(2y + 1)`. -/
theorem rel37b : Rel37b := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← qExpansion_lhs20, ← qExpansion_rhs20, sturm20]

end TauTrack.BSDLadder.X0ThirtySevenB
