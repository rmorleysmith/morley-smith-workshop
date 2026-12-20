module

public import TauTrack.BSDLadder.Traces389Honda
public import TauTrack.BSDLadder.X0ThirtySevenCurve

/-!
# `X₀(389)` covers 389a1: the weight-20 identity from 651 coefficients, by Sturm's bound

The integral series of `X0ThreeEightyNineShells.lean` are `q`-expansions of modular forms on
`Γ₀(389)`: `θₖ` of the theta series of the lattices (`map_thetaZ389`), `φ = 2f` of
`2·comb Ls v` (`map_phiZ`), `F`, `G` of the weight-4 forms `FF`, `GG` (sums of products
`θᵢθⱼ`, `map_pairSum`), and `h = F·θG − G·θF` of the weight-10 form
`hMF = FF·ϑ₄GG − GG·ϑ₄FF` (Serre derivatives; the `E₂` terms cancel, `map_hint389`).
So both sides of the identity `4h² = φ²·F·I` are `q`-expansions of forms in `M₂₀(Γ₀(389))`
(`lhs20`, `rhs20`), and Sturm's bound for index 390 is `⌊20·390/12⌋ = 650`.

* `sturm20`: **`Coeffs389 → lhs20 = rhs20`**: the coefficients `q⁰, …, q⁶⁵⁰` decide the identity
  in `M₂₀(Γ₀(389))` (TauCeti's `ModularForm.eq_of_sturm_bound`).
* `rel389_of_coeffs`: **`Coeffs389 → Rel389`**, the identity in `ℤ⟦q⟧`.
* `traces389_of_coeffs`: **`Coeffs389 → Traces389 newform389`**: Eichler–Shimura for 389a1
  (`Traces389Honda.traces389_of_rel389`).
* `coeff_eq_LFunction_of_coeffs`: `Coeffs389 →` **modularity of 389a1**, `aₙ(f) = aₙ(E)` for
  all `n`.
* `analyticOrderNatAt_eq_finrank_389a1_of_coeffs`: `Coeffs389 →` **the rank clause of BSD for
  389a1**: every continuation of `L(E, s)` vanishes at `s = 1` to order `rank E(ℚ) = 2`.

## The hypothesis `Coeffs389`

`Coeffs389` (`X0ThreeEightyNineShells.lean`): a finite identity between the coefficients
`q⁰, …, q⁶⁵⁰` of products of theta series of 14 quaternary forms; it is the equation of 389a1
pulled back to `X₀(389)`. It is proved in `Coeffs389/Proof.lean` (`coeffs389`, 14 Dec 2026): the
theta series by one packed histogram per lattice, the identity by a Kronecker certificate
(`KroneckerCert.lean`). The theorems of this file are stated there without the hypothesis
(`rel389`, `traces389`, `coeff_eq_LFunction_389a1`, `analyticOrderNatAt_eq_finrank_389a1`).

Classical sources: J. Sturm, *On the congruence of modular forms* (1987); Eichler (1954) and
Shimura (1958) for the congruence relation; D. Zagier (1985) for the parametrization of 389a1
(`[memory]`). Template: `X0ThirtySevenCurve.lean`.

Lane D of the 8 Dec 2026 push, round 5.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

noncomputable section

namespace TauTrack.BSDLadder.X0ThreeEightyNine

open TauTrack.S52 TauTrack.BSDLadder.Newform389

/-! ## Modular forms on `Γ₀(389)` -/

/-- `Γ₀(389)` in `GL₂(ℝ)`. -/
abbrev Γ₃₈₉ : Subgroup (GL (Fin 2) ℝ) := (Gamma0 389).map (mapGL ℝ)

theorem Γ₃₈₉_le : Γ₃₈₉ ≤ 𝒮ℒ := Subgroup.map_le_range _ _

theorem isQNice389 {k : ℤ} (f : ModularForm Γ₃₈₉ k) : IsQNice ⇑f where
  per := SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_strictPeriods_Gamma0_map 389)
  hol := f.holo'
  bdd := ModularFormClass.bdd_at_infty f

theorem qExpansion_eq_qExpansionAt {k : ℤ} (f : ModularForm Γ₃₈₉ k) :
    qExpansion 1 f = qExpansionAt 1 f := by
  rw [qExpansionAt_one, CongruenceSubgroup.strictWidthInfty_Gamma0]

theorem qExpansion_mul389 {a b : ℤ} (f : ModularForm Γ₃₈₉ a) (g : ModularForm Γ₃₈₉ b) :
    qExpansion 1 (f.mul g) = qExpansion 1 f * qExpansion 1 g :=
  ModularForm.qExpansion_mul one_pos (one_mem_strictPeriods_Gamma0_map 389) f g

/-- The lattice `Lₖ`, indexed by `ℕ` (`L₀` past 21). -/
def LsN (k : ℕ) : Gram389 := if h : k < 22 then Ls ⟨k, h⟩ else L0

theorem LsN_G {k : ℕ} (hk : k < 22) : (LsN k).G = Gs k := by
  unfold LsN
  split_ifs
  exact Ls_G _

theorem map_thetaZ389 {k : ℕ} (hk : k < 22) :
    PowerSeries.map (Int.castRingHom ℂ) (thetaZ389 k) = qExpansion 1 (LsN k).thetaForm := by
  ext m
  rw [coeff_map, thetaZ389, coeff_mk, Gram389.qExpansion_thetaForm_coeff,
    show (2 * (m : ℚ)) = ((2 * m : ℤ) : ℚ) by push_cast; rfl,
    Gram389.representationNumber_eq_rep, LsN_G hk]
  simp

/-- `θᵢθⱼ`, of weight 4. -/
def tt (i j : ℕ) : ModularForm Γ₃₈₉ 4 :=
  ModularForm.mcast (by norm_num) ((LsN i).thetaForm.mul (LsN j).thetaForm)

theorem qExpansion_tt (i j : ℕ) :
    qExpansion 1 (tt i j) = qExpansion 1 (LsN i).thetaForm * qExpansion 1 (LsN j).thetaForm := by
  rw [tt, ModularForm.qExpansion_mcast, qExpansion_mul389]

/-- `Σ c θᵢθⱼ` as a modular form of weight 4. -/
def pairMF (l : List (ℕ × ℕ × ℤ)) : ModularForm Γ₃₈₉ 4 :=
  (l.map fun t ↦ (t.2.2 : ℂ) • tt t.1 t.2.1).sum

theorem map_pairSum (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 < 22 ∧ t.2.1 < 22) :
    PowerSeries.map (Int.castRingHom ℂ) (pairSum l) = qExpansion 1 (pairMF l) := by
  induction l with
  | nil =>
    rw [pairSum, pairMF, List.map_nil, List.sum_nil, List.map_nil, List.sum_nil, map_zero,
      qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [pairSum, pairMF, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons] at *
    rw [map_add, hr, qExpansion_eq_qExpansionAt (_ + _), map_add, map_smul,
      ← qExpansion_eq_qExpansionAt, ← qExpansion_eq_qExpansionAt, qExpansion_tt, map_mul,
      map_mul, map_C, map_thetaZ389 ht.1, map_thetaZ389 ht.2, smul_eq_C_mul]
    simp

/-- `F`, of weight 4. -/
def FF : ModularForm Γ₃₈₉ 4 := pairMF cF

/-- `G`, of weight 4. -/
def GG : ModularForm Γ₃₈₉ 4 := pairMF cG

theorem cF_lt : ∀ t ∈ cF, t.1 < 22 ∧ t.2.1 < 22 := by decide +kernel

theorem cG_lt : ∀ t ∈ cG, t.1 < 22 ∧ t.2.1 < 22 := by decide +kernel

theorem map_F389 : PowerSeries.map (Int.castRingHom ℂ) F389 = qExpansion 1 FF :=
  map_pairSum cF cF_lt

theorem map_G389 : PowerSeries.map (Int.castRingHom ℂ) G389 = qExpansion 1 GG :=
  map_pairSum cG cG_lt

/-- `φ = 2f = Σ vₖθₖ`, of weight 2. -/
def phiMF : ModularForm Γ₃₈₉ 2 := (2 : ℂ) • comb Ls fun k ↦ vv k

theorem qExpansion_comb389_coeff (m : ℕ) :
    (qExpansion 1 (comb Ls fun k ↦ vv k)).coeff m = (1 / 2 : ℂ) * (R m : ℂ) := by
  rw [← qExpansion_cusp389_coeff, cusp389, qExpansion_combCusp_coeff, qExpansion_comb_coeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (2 * (m : ℚ)) = ((2 * m : ℤ) : ℚ) by push_cast; rfl,
    Gram389.representationNumber_eq_rep]

theorem map_phiZ : PowerSeries.map (Int.castRingHom ℂ) phiZ = qExpansion 1 phiMF := by
  ext m
  rw [coeff_map, coeff_phiZ, phiMF, qExpansion_eq_qExpansionAt, map_smul,
    ← qExpansion_eq_qExpansionAt, coeff_smul, qExpansion_comb389_coeff, smul_eq_mul]
  simp

/-- `h = F·ϑ₄G − G·ϑ₄F`, of weight 10. -/
def hMF : ModularForm Γ₃₈₉ 10 :=
  ModularForm.mcast (by norm_num) (FF.mul (Derivative.serreDerivativeMF 4 GG Γ₃₈₉_le)) -
    ModularForm.mcast (by norm_num) (GG.mul (Derivative.serreDerivativeMF 4 FF Γ₃₈₉_le))

open Derivative in
theorem coe_hMF : ⇑hMF = ⇑FF * D ⇑GG - ⇑GG * D ⇑FF := by
  funext τ
  simp only [hMF, _root_.sub_apply, Pi.sub_apply, Pi.mul_apply]
  change FF τ * serreDerivative 4 GG τ - GG τ * serreDerivative 4 FF τ = _
  simp only [serreDerivative_apply]
  ring

theorem qExpansion_hMF : qExpansion 1 hMF = qExpansion 1 FF * TauTrack.theta (qExpansion 1 GG) -
    qExpansion 1 GG * TauTrack.theta (qExpansion 1 FF) := by
  have hf := isQNice389 FF
  have hg := isQNice389 GG
  rw [coe_hMF, UpperHalfPlane.qExpansion_sub (hf.mul hg.deriv).analyticAt
    (hg.mul hf.deriv).analyticAt, UpperHalfPlane.qExpansion_mul hf.analyticAt
    hg.deriv.analyticAt, UpperHalfPlane.qExpansion_mul hg.analyticAt hf.deriv.analyticAt,
    qExpansion_D hg, qExpansion_D hf]

theorem map_hint389 : PowerSeries.map (Int.castRingHom ℂ) hint389 = qExpansion 1 hMF := by
  rw [hint389, map_sub, map_mul, map_mul, Szpiro.Cartier.map_theta, Szpiro.Cartier.map_theta,
    map_F389, map_G389, qExpansion_hMF, X0ThirtySeven.cartier_theta_eq,
    X0ThirtySeven.cartier_theta_eq]

/-! ## The weight-20 identity -/

/-- `I = 4G³ + 4G²F − 8GF² + F³`, of weight 12. -/
def iMF : ModularForm Γ₃₈₉ 12 :=
  (4 : ℂ) • ModularForm.mcast (by norm_num) (GG.mul (GG.mul GG)) +
    (4 : ℂ) • ModularForm.mcast (by norm_num) ((GG.mul GG).mul FF) -
    (8 : ℂ) • ModularForm.mcast (by norm_num) (GG.mul (FF.mul FF)) +
    ModularForm.mcast (by norm_num) (FF.mul (FF.mul FF))

/-- `4h²`. -/
def lhs20 : ModularForm Γ₃₈₉ 20 := (4 : ℂ) • ModularForm.mcast (by norm_num) (hMF.mul hMF)

/-- `φ²·F·I`. -/
def rhs20 : ModularForm Γ₃₈₉ 20 :=
  ModularForm.mcast (by norm_num) ((phiMF.mul phiMF).mul (FF.mul iMF))

theorem qExpansion_lhs20 :
    qExpansion 1 lhs20 = PowerSeries.map (Int.castRingHom ℂ) (4 * hint389 ^ 2) := by
  rw [qExpansion_eq_qExpansionAt, lhs20, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul389, map_mul, map_pow, map_hint389, map_ofNat,
    smul_eq_C_mul, map_ofNat C]
  ring

theorem qExpansion_iMF : qExpansion 1 iMF = PowerSeries.map (Int.castRingHom ℂ) inner389 := by
  rw [qExpansion_eq_qExpansionAt, iMF]
  simp only [map_add, map_sub, map_smul, ← qExpansion_eq_qExpansionAt,
    ModularForm.qExpansion_mcast, qExpansion_mul389, smul_eq_C_mul, map_ofNat C]
  simp only [inner389, map_mul, map_add, map_sub, map_pow, map_ofNat, map_F389, map_G389]
  ring

theorem qExpansion_rhs20 :
    qExpansion 1 rhs20 = PowerSeries.map (Int.castRingHom ℂ) (phiZ ^ 2 * (F389 * inner389)) := by
  rw [rhs20, ModularForm.qExpansion_mcast, qExpansion_mul389, qExpansion_mul389,
    qExpansion_mul389, qExpansion_iMF, map_mul, map_mul, map_pow, map_phiZ, map_F389]
  ring

theorem card_quotient_Γ₃₈₉ : Nat.card (𝒮ℒ ⧸ Γ₃₈₉.subgroupOf 𝒮ℒ) = 390 := by
  rw [Subgroup.card_quotient_mapGL_eq_index, Gamma0_prime_index 389 (by norm_num)]

/-- **The weight-20 identity in `M₂₀(Γ₀(389))` from its first 651 coefficients** (Sturm). -/
theorem sturm20 (h : Coeffs389) : lhs20 = rhs20 := by
  have hw : Γ₃₈₉.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 389
  refine ModularForm.eq_of_sturm_bound _ _ fun i hi ↦ ?_
  rw [card_quotient_Γ₃₈₉] at hi
  have hi650 : i ≤ 650 := by simpa using hi
  rw [hw, qExpansion_lhs20, qExpansion_rhs20, coeff_map, coeff_map, h i hi650]

/-- **`Coeffs389 → Rel389`**: the identity `4h² = φ²·F·I` in `ℤ⟦q⟧`. -/
theorem rel389_of_coeffs (h : Coeffs389) : Rel389 := by
  apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [← qExpansion_lhs20, ← qExpansion_rhs20, sturm20 h]

/-! ## Consequences -/

open TauTrack.BSDLadder.Rank389 TauTrack.S51

/-- **Eichler–Shimura for 389a1 from the 651 coefficients.** -/
theorem traces389_of_coeffs (h : Coeffs389) : Traces389 newform389 :=
  Traces389Honda.traces389_of_rel389 (rel389_of_coeffs h)

/-- **Modularity of 389a1 from the 651 coefficients**: `aₙ(f) = aₙ(E)` for every `n`. -/
theorem coeff_eq_LFunction_of_coeffs (h : Coeffs389) (n : ℕ) :
    (qExpansion 1 newform389.toCuspForm).coeff n = (E389Q.LFunction n : ℂ) :=
  coeff_eq_of_traces newform389_χ (traces389_of_coeffs h) n

/-- **The rank clause of BSD for 389a1 from the 651 coefficients**: every continuation of
`L(E, s)` to an open set containing 1 vanishes there to order `rank E(ℚ) = 2`. -/
theorem analyticOrderNatAt_eq_finrank_389a1_of_coeffs (h : Coeffs389) ⦃F : ℂ → ℂ⦄
    ⦃U : Set ℂ⦄ (hF : LSeries.IsContinuationOn ((↑) ∘ E389Q.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderNatAt F 1 = Module.finrank ℤ E389Q.toAffine.Point :=
  analyticOrderNatAt_eq_finrank_389a1_theta (traces389_of_coeffs h) hF h₁

end TauTrack.BSDLadder.X0ThreeEightyNine
