module

public import TauTrack.BSDLadder.X0FortyThreeShells
public import TauTrack.BSDLadder.X0ThreeEightyNineCurve

/-!
# `X₀(43)` covers 43a1: the weight-20 identity, by Sturm's bound

The integral series of `X0FortyThreeShells.lean` are `q`-expansions of modular forms on `Γ₀(43)`:
`θ_k` of the theta series of the lattices `I_2⁻¹ I_k` (`map_thetaZ43`), `φ = 2f₄₃` of
`θ_2 − θ_3` (`map_phiZ43`), `F`, `G` of the weight-4 forms `FF`, `GG` (sums of products `θᵢθⱼ`,
`map_pairSum43`), and `h = F·θG − G·θF` of the weight-10 form `hMF = FF·ϑ₄GG − GG·ϑ₄FF` (Serre
derivatives; the `E₂` terms cancel, `map_hint43`). So both sides of `4h² = φ²·F·I` are
`q`-expansions of forms in `M₂₀(Γ₀(43))` (`lhs20`, `rhs20`), and Sturm's bound for index 44 is
`⌊20·44/12⌋ = 73`.

* `sturm20`: **`lhs20 = rhs20` in `M₂₀(Γ₀(43))`**, from the coefficients `q⁰, …, q⁷³`
  (`coeffs43`; TauCeti's `ModularForm.eq_of_sturm_bound`).
* `rel43`: **the identity `4h² = φ²·F·(4G³ + 4G²F + F³)` in `ℤ⟦q⟧`**: the equation of 43a1,
  `y² + y = x³ + x²`, for `x = G/F` and `2y + 1 = h/(F²f₄₃)`, with `q dx/dq = f₄₃·(2y + 1)`.

No named inputs.

Classical sources: J. Sturm, *On the congruence of modular forms* (1987); B. Mazur and
P. Swinnerton-Dyer, Invent. Math. 25 (1974) (`[memory]`). Templates: `X0ThirtySevenCurve.lean`,
`X0ThreeEightyNineCurve.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

noncomputable section

namespace TauTrack.BSDLadder.X0FortyThree

open TauTrack.Siegel TauTrack.GrossZagier.PrimeLevelDuality.Level43 TauTrack.BSDLadder.Kronecker

/-! ## Modular forms on `Γ₀(43)` -/

/-- `Γ₀(43)` in `GL₂(ℝ)`. -/
abbrev Γ₄₃ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 43).map (mapGL ℝ)

theorem Γ₄₃_le : Γ₄₃ ≤ 𝒮ℒ := Subgroup.map_le_range _ _

theorem isQNice43 {k : ℤ} (f : ModularForm Γ₄₃ k) : IsQNice ⇑f where
  per := SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map 43)
  hol := f.holo'
  bdd := ModularFormClass.bdd_at_infty f

theorem qExpansion_eq_qExpansionAt {k : ℤ} (f : ModularForm Γ₄₃ k) :
    qExpansion 1 f = qExpansionAt 1 f := by
  rw [qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

theorem qExpansion_mul43 {a b : ℤ} (f : ModularForm Γ₄₃ a) (g : ModularForm Γ₄₃ b) :
    qExpansion 1 (f.mul g) = qExpansion 1 f * qExpansion 1 g :=
  ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma0_map 43) f g

theorem map_thetaZ43 (k : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (thetaZ43 k) = qExpansion 1 (lat k).thetaForm :=
  map_thetaZ (lat k)

/-- `θᵢθⱼ`, of weight 4. -/
def tt (i j : ℕ) : ModularForm Γ₄₃ 4 :=
  ModularForm.mcast (by norm_num) ((lat i).thetaForm.mul (lat j).thetaForm)

theorem qExpansion_tt (i j : ℕ) :
    qExpansion 1 (tt i j) = qExpansion 1 (lat i).thetaForm * qExpansion 1 (lat j).thetaForm := by
  rw [tt, ModularForm.qExpansion_mcast, qExpansion_mul43]

/-- `Σ c θᵢθⱼ` as a modular form of weight 4. -/
def pairMF (l : List (ℕ × ℕ × ℤ)) : ModularForm Γ₄₃ 4 :=
  (l.map fun t ↦ (t.2.2 : ℂ) • tt t.1 t.2.1).sum

theorem map_pairSum43 (l : List (ℕ × ℕ × ℤ)) :
    PowerSeries.map (Int.castRingHom ℂ) (pairSum43 l) = qExpansion 1 (pairMF l) := by
  induction l with
  | nil =>
    rw [pairSum43, pairMF, List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, map_zero,
      qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    rw [pairSum43, pairMF, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons] at *
    rw [map_add, ih, qExpansion_eq_qExpansionAt (_ + _), map_add, map_smul,
      ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt, qExpansion_tt, map_mul,
      map_mul, map_C, map_thetaZ43, map_thetaZ43, smul_eq_C_mul]
    simp

/-- `F = (θ_2 − θ_3)²`, of weight 4. -/
def FF : ModularForm Γ₄₃ 4 := pairMF cF

/-- `G`, of weight 4. -/
def GG : ModularForm Γ₄₃ 4 := pairMF cG

theorem map_F43 : PowerSeries.map (Int.castRingHom ℂ) F43 = qExpansion 1 FF := map_pairSum43 cF

theorem map_G43 : PowerSeries.map (Int.castRingHom ℂ) G43 = qExpansion 1 GG := map_pairSum43 cG

/-- `φ = θ_2 − θ_3 = 2f₄₃`, of weight 2. -/
def phiMF : ModularForm Γ₄₃ 2 := g_2_2.thetaForm - g_2_3.thetaForm

theorem map_phiZ43 : PowerSeries.map (Int.castRingHom ℂ) phiZ43 = qExpansion 1 phiMF := by
  rw [phiZ43, map_sub, map_thetaZ43, map_thetaZ43, phiMF,
    qExpansion_eq_qExpansionAt (g_2_2.thetaForm - g_2_3.thetaForm), map_sub,
    ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt]
  rfl

/-- `h = F·ϑ₄G − G·ϑ₄F`, of weight 10. -/
def hMF : ModularForm Γ₄₃ 10 :=
  ModularForm.mcast (by norm_num) (FF.mul (Derivative.serreDerivativeMF 4 GG Γ₄₃_le)) -
    ModularForm.mcast (by norm_num) (GG.mul (Derivative.serreDerivativeMF 4 FF Γ₄₃_le))

open Derivative in
theorem coe_hMF : ⇑hMF = ⇑FF * D ⇑GG - ⇑GG * D ⇑FF := by
  funext τ
  simp only [hMF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change FF τ * serreDerivative 4 GG τ - GG τ * serreDerivative 4 FF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_hMF : qExpansion 1 hMF = qExpansion 1 FF * TauTrack.theta (qExpansion 1 GG) -
    qExpansion 1 GG * TauTrack.theta (qExpansion 1 FF) := by
  have hf := isQNice43 FF
  have hg := isQNice43 GG
  rw [coe_hMF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_hint43 : PowerSeries.map (Int.castRingHom ℂ) hint43 = qExpansion 1 hMF := by
  rw [hint43, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F43, map_G43, qExpansion_hMF, X0ThirtySeven.cartier_theta_eq,
    X0ThirtySeven.cartier_theta_eq]

/-! ## The weight-20 identity -/

/-- `I = 4G³ + 4G²F + F³`, of weight 12. -/
def iMF : ModularForm Γ₄₃ 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (GG.mul (GG.mul GG)) +
    (4 : ℂ) • ModularForm.mcast (by norm_num) ((GG.mul GG).mul FF) +
    ModularForm.mcast (by norm_num) (FF.mul (FF.mul FF))

/-- `4h²`. -/
def lhs20 : ModularForm Γ₄₃ 20 := (4 : ℂ) • ModularForm.mcast (by norm_num) (hMF.mul hMF)

/-- `φ²·F·I`. -/
def rhs20 : ModularForm Γ₄₃ 20 :=
  ModularForm.mcast (by norm_num) ((phiMF.mul phiMF).mul (FF.mul iMF))

theorem qExpansion_lhs20 :
    qExpansion 1 lhs20 = PowerSeries.map (Int.castRingHom ℂ) (4 * hint43 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul43, map_mul, map_pow, map_hint43, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_iMF : qExpansion 1 iMF = PowerSeries.map (Int.castRingHom ℂ) inner43 := by
  rw [qExpansion_eq_qExpansionAt, iMF]
  simp only [map_add, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul43, smul_eq_C_mul, map_ofNat C]
  simp only [inner43, map_mul, map_add, map_pow, map_ofNat, map_F43, map_G43]
  ring

theorem qExpansion_rhs20 :
    qExpansion 1 rhs20 = PowerSeries.map (Int.castRingHom ℂ) (phiZ43 ^ 2 * (F43 * inner43)) := by
  rw [rhs20, ModularForm.qExpansion_mcast, qExpansion_mul43, qExpansion_mul43,
    qExpansion_mul43, qExpansion_iMF, map_mul, map_mul, map_pow, map_phiZ43, map_F43]
  ring

theorem card_quotient_Γ₄₃ : Nat.card (𝒮ℒ ⧸ Γ₄₃.subgroupOf 𝒮ℒ) = 44 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, Gamma0_prime_index 43 (by norm_num)]

/-- **The weight-20 identity `4h² = φ²·F·I` in `M₂₀(Γ₀(43))`**, by Sturm's bound (coefficients
`q⁰, …, q⁷³`). -/
theorem sturm20 : lhs20 = rhs20 := by
  have hw : Γ₄₃.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 43
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₄₃] at hi
  have hi73 : i ≤ 73 := by simpa using hi
  rw [hw, qExpansion_lhs20, qExpansion_rhs20, coeff_map, coeff_map, coeffs43 i hi73]

/-- **The weight-20 identity `4h² = φ²·F·(4G³ + 4G²F + F³)` in `ℤ⟦q⟧`**: the equation
`y² + y = x³ + x²` of 43a1 for `x = G/F`, `2y + 1 = h/(F²f₄₃)`. -/
theorem rel43 : Rel43 := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← qExpansion_lhs20, ← qExpansion_rhs20, sturm20]

end TauTrack.BSDLadder.X0FortyThree
