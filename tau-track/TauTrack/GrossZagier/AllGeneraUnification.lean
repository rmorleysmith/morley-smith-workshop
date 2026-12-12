import TauTrack.Braiding.SiegelMetaplecticTower
import TauTrack.GrossZagier.YoshidaGenusTwo
import TauTrack.GrossZagier.BochererBridge

/-!
# S87 Capstone: All-Genera Metaplectic Siegel `Φ`-Tower & Genus-2 Yoshida–Böcherer Unification

This capstone module welds together the three S87 pillars:

1. **All-Genera Vector-Valued Metaplectic Siegel `Φ`-Tower on `ℂ[(L^∨ / L)^g]`**
   (`SiegelMetaplecticTower`):
   * Places both the odd-rank ternary lattices (`evenTernaryLattice S`, central charge
     `gaussSign = 3 : ZMod 8`, `weilRep (s⁴) = -1`) and the even-rank quaternary lattices
     (`evenQuaternaryLattice G`, central charge `gaussSign = 4 : ZMod 8`, `weilRep (s⁴) = +1`)
     inside the single `ℕ`-indexed Siegel tower `siegelThetaTower`, with exact `Φ`-lowering on the
     `0`-coset, automatic cusp vanishing on every non-zero boundary coset `b ≠ 0`, Cauchy
     direct-sum orthogonality, and all-genera Poisson inversion (`siegelThetaVec_inversion_imag_allRank`
     on the imaginary cone in every rank; `siegelThetaVec_inversion_evenRank` holomorphically on all
     of `ℍ_n` for quaternary rank `4 = 2 · 2`).

2. **Analytic ↔ Quaternionic Genus-2 Fourier Coefficient Identification**
   (`YoshidaGenusTwo` ↔ `BochererBridge`):
   * Identifies the analytic Siegel Fourier expansion coefficients `yoshidaCusp11Coeff`,
     `yoshidaCusp32Coeff`, `yoshidaCusp37bCoeff`, and `yoshidaDiag37aCoeff` on `ℍ_2` with the
     quaternionic arithmetic counts `yoshidaCoeff11`, `yoshidaCoeff32`, `yoshidaCoeff37b`, and
     `yoshidaCoeff37a`.

3. **Unconditional Genus-2 Yoshida–Böcherer Central `L`-Value Theorems (`N = 11, 32, 37`)**:
   * **Levels `11`, `32`, `37b1`**: each Saito–Kurokawa–Yoshida lift vanishes at genera `0` and `1`,
     lies in `ker Φ` at genus `2`, is non-zero on `ℍ_2` (**exact genus of birth = 2**), and its
     squared principal discriminant-`D` Siegel Fourier coefficient computes
     `√|D| · L(f_N, 1) · L(f_N ⊗ χ_D, 1)` unconditionally across all inert negative fundamental
     discriminants `D < 0` (`n ≡ 3 mod 8` squarefree at `N = 32`).
   * **Level `37` (`37a1`, odd functional equation `L(37a1, 1) = 0`)**: permanently invisible to the
     trace-zero ternary tower in all genera (`ternaryTheta37a_vanishes_allGenera`) and annihilated
     in the `(1, 37a1)` Saito–Kurokawa channel in all genera, yet visibly non-zero in the diagonal
     quaternary Yoshida channel `yoshidaDiag37a` (`[q^{T_red(D)}] = embC D`), with non-vanishing
     genus-character (`D = -15`) and cubic class-character (`D = -23`) Böcherer sums on its analytic
     Siegel Fourier coefficients.
-/

open Complex Filter Topology Matrix ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups BigOperators Classical

namespace TauTrack.GrossZagier.AllGeneraUnification

open TauTrack.Siegel
open TauTrack.Braiding
open TauTrack.Braiding.MetaplecticHoweBridge
open TauTrack.Braiding.SiegelMetaplecticTower
open TauTrack.GrossZagier
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.TunnellQuaternions (eta32FormGamma0)
open TauTrack.GrossZagier.QuaternionBrandtSystem
open TauTrack.GrossZagier.YoshidaGenusTwo
open TauTrack.GrossZagier.BochererBridge
open TauTrack.S52
open TauTrack.S75.TwistFricke (chiD)

/-! ## Pillar I: Ternary (`σ = 3`) & Quaternary (`σ = 4`) Realizations in the All-Genera Tower -/

/-- **All-genera vector-valued metaplectic tower package for every rank-`3` ternary lattice**:
central charge `3 ∈ ZMod 8` (`s⁴ ↦ -1`), recovery of `siegelTheta` at the `0`-coset, `Φ`-lowering
with automatic vanishing on non-zero boundary cosets `b ≠ 0`, and imaginary-cone symplectic Poisson
inversion in every genus `n`. -/
theorem evenTernaryLattice_allGenera_tower (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] :
    (latticeModule (isEven_evenTernaryLattice S)).gaussSign = (3 : ZMod 8) ∧
    (∀ (g : ℕ) (Z : SiegelUpperHalfSpace (tower g)),
      siegelThetaTower (isEven_evenTernaryLattice S) g Z 0 =
        siegelTheta (evenTernaryLattice S) Z.1) ∧
    (∀ (g : ℕ) (Z : SiegelUpperHalfSpace (tower g))
        (a : tower g → latticeModule (isEven_evenTernaryLattice S))
        (b : latticeModule (isEven_evenTernaryLattice S)),
      Tendsto
        (fun t : ℝ ↦
          siegelThetaTower (isEven_evenTernaryLattice S) (g + 1) (pinch Z t)
            (Sum.elim a (fun _ ↦ b)))
        atTop (𝓝 (if b = 0 then siegelThetaTower (isEven_evenTernaryLattice S) g Z a else 0))) ∧
    (∀ (g : ℕ) {Y : Matrix (tower g) (tower g) ℝ} (_hY : Y.PosDef),
      siegelThetaVec (isEven_evenTernaryLattice S) (I • cx Y⁻¹) =
        (((Y.det ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) •
          weilFSiegel (latticeModule (isEven_evenTernaryLattice S))
            (siegelThetaVec (isEven_evenTernaryLattice S) (I • cx Y))) := by
  refine ⟨gaussSign_evenTernaryLattice S,
    fun g Z ↦ siegelThetaVec_zero (isEven_evenTernaryLattice S) Z.1,
    fun g Z a b ↦ tendsto_siegelThetaTower_pinch (isEven_evenTernaryLattice S) g Z a b,
    fun g Y hY ↦ ?_⟩
  simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat] using
    siegelThetaVec_inversion_imag_allRank (isEven_evenTernaryLattice S) hY

/-- **All-genera vector-valued metaplectic tower package for every rank-`4` quaternary lattice**:
central charge `4 ∈ ZMod 8` (`s⁴ ↦ +1`), recovery of `siegelTheta` at the `0`-coset, `Φ`-lowering
with automatic vanishing on non-zero boundary cosets `b ≠ 0`, and full holomorphic `ℍ_{tower g}`
symplectic Poisson inversion in every genus `g`. -/
theorem evenQuaternaryLattice_allGenera_tower
    (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] :
    (latticeModule (isEven_evenQuaternaryLattice G)).gaussSign = (4 : ZMod 8) ∧
    (∀ (g : ℕ) (Z : SiegelUpperHalfSpace (tower g)),
      siegelThetaTower (isEven_evenQuaternaryLattice G) g Z 0 =
        siegelTheta (evenQuaternaryLattice G) Z.1) ∧
    (∀ (g : ℕ) (Z : SiegelUpperHalfSpace (tower g))
        (a : tower g → latticeModule (isEven_evenQuaternaryLattice G))
        (b : latticeModule (isEven_evenQuaternaryLattice G)),
      Tendsto
        (fun t : ℝ ↦
          siegelThetaTower (isEven_evenQuaternaryLattice G) (g + 1) (pinch Z t)
            (Sum.elim a (fun _ ↦ b)))
        atTop (𝓝 (if b = 0 then siegelThetaTower (isEven_evenQuaternaryLattice G) g Z a else 0))) ∧
    (∀ (g : ℕ) {Z : Matrix (tower g) (tower g) ℂ} (_hZ : IsSiegel Z),
      siegelThetaVec (isEven_evenQuaternaryLattice G) (-Z⁻¹) =
        ((-I) ^ (Fintype.card (tower g) * 2) * Z.det ^ 2) •
          weilFSiegel (latticeModule (isEven_evenQuaternaryLattice G))
            (siegelThetaVec (isEven_evenQuaternaryLattice G) Z)) :=
  ⟨gaussSign_evenQuaternaryLattice G,
    fun g Z ↦ siegelThetaVec_zero (isEven_evenQuaternaryLattice G) Z.1,
    fun g Z a b ↦ tendsto_siegelThetaTower_pinch (isEven_evenQuaternaryLattice G) g Z a b,
    fun g _ hZ ↦
      siegelThetaVec_inversion_evenRank (isEven_evenQuaternaryLattice G)
        (by rw [finrank_euclideanSpace_fin]) hZ⟩

/-! ## Pillar II: Analytic Siegel Fourier Coefficients (`ℍ_2`) = Quaternionic Arithmetic Counts -/

private lemma repNumber_fin2_eq_quatRep2
    (G : Matrix (Fin 4) (Fin 4) ℤ) [PosDefEvenQuaternary G] (T : Matrix (Fin 2) (Fin 2) ℤ) :
    Siegel.repNumber (evenQuaternaryLattice G) (T.map (Int.cast : ℤ → ℝ)) = quatRep2 G T := by
  rw [repNumber_evenQuaternaryLattice G T, quatRep2_eq_card_subtype G T]

/-- Level `11`: analytic genus-2 Siegel Fourier coefficient equals `yoshidaCoeff11`. -/
theorem yoshidaCusp11Coeff_eq_yoshidaCoeff11 (T : Matrix (Fin 2) (Fin 2) ℤ) :
    yoshidaCusp11Coeff T = (yoshidaCoeff11 T : ℂ) := by
  simp only [yoshidaCusp11Coeff, yoshidaCoeff11, quatLattice11_1, quatLattice11_2,
    quatLattice11_12, repNumber_fin2_eq_quatRep2]
  push_cast
  ring

/-- Level `32`: analytic genus-2 Siegel Fourier coefficient equals `yoshidaCoeff32`. -/
theorem yoshidaCusp32Coeff_eq_yoshidaCoeff32 (T : Matrix (Fin 2) (Fin 2) ℤ) :
    yoshidaCusp32Coeff T = (yoshidaCoeff32 T : ℂ) := by
  simp only [yoshidaCusp32Coeff, yoshidaCoeff32, quatLattice32_R1, quatLattice32_R2,
    quatLattice32_I12, repNumber_fin2_eq_quatRep2]
  push_cast
  ring

/-- Level `37` (`37b1`): analytic genus-2 Siegel Fourier coefficient equals `yoshidaCoeff37b`. -/
theorem yoshidaCusp37bCoeff_eq_yoshidaCoeff37b (T : Matrix (Fin 2) (Fin 2) ℤ) :
    yoshidaCusp37bCoeff T = (yoshidaCoeff37b T : ℂ) := by
  simp only [yoshidaCusp37bCoeff, yoshidaCoeff37b, quatLattice37_A, quatLattice37_B,
    quatLattice37_C, quatLattice37_D, repNumber_fin2_eq_quatRep2]
  push_cast
  ring

/-- Level `37` (`37a1`): analytic genus-2 Siegel Fourier coefficient equals `yoshidaCoeff37a`. -/
theorem yoshidaDiag37aCoeff_eq_yoshidaCoeff37a (T : Matrix (Fin 2) (Fin 2) ℤ) :
    yoshidaDiag37aCoeff T = (yoshidaCoeff37a T : ℂ) := by
  simp only [yoshidaDiag37aCoeff, yoshidaCoeff37a, quatLattice37_C, quatLattice37_D,
    repNumber_fin2_eq_quatRep2]
  push_cast
  ring

/-! ## Pillar III: Unconditional Genus-2 Yoshida–Böcherer Master Theorems (`N = 11, 32, 37`) -/

/-- **Level `11` (`11a1`) Genus-2 Yoshida–Böcherer Master Theorem**:
`yoshidaCusp11` vanishes at genera `0` and `1`, lies in `ker Φ` at genus `2`, is non-zero on `ℍ_2`
(**exact genus of birth = 2**), expands in the holomorphic Fourier series
`∑_T yoshidaCusp11Coeff T · exp(π i fpair T Z)`, and its squared principal coefficient
`(yoshidaCusp11Coeff (principalMatRed D))²` computes `√|D| · L(f₁₁, 1) · L(f₁₁ ⊗ χ_D, 1)`
unconditionally for every negative fundamental discriminant `D < 0` with `χ_D(11) = -1`. -/
theorem yoshida_bocherer_master_11 {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (∀ τ : ℍ, yoshidaCusp11 (DegreeOne.m1 (τ : ℂ)) = 0) ∧
    (∀ Z : SiegelUpperHalfSpace (Fin 1),
      Tendsto (fun t : ℝ ↦ yoshidaCusp11 (n := Fin 1 ⊕ Fin 1) (pinch Z t).1) atTop (𝓝 0)) ∧
    (∃ Z : SiegelUpperHalfSpace (Fin 2), yoshidaCusp11 Z.1 ≠ 0) ∧
    (∀ {Z : Matrix (Fin 2) (Fin 2) ℂ}, (Z.map Complex.im).PosDef →
      HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
        yoshidaCusp11Coeff T * cexp (π * I * fpair T Z)) (yoshidaCusp11 Z)) ∧
    ((Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      (2 * (Real.pi : ℂ) ^ 2 / 5) *
        peterssonInnerCosetsMF TauTrack.eta11Form (CuspForm.toModularFormₗ TauTrack.eta11Form) *
        yoshidaCusp11Coeff (principalMatRed D) ^ 2) ∧
    (ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 = 0 ↔
      yoshidaCusp11Coeff (principalMatRed D) = 0) := by
  refine ⟨yoshidaCusp11_genus1, tendsto_yoshidaCusp11_pinch_zero,
    exists_yoshidaCusp11_genus2_ne_zero, fun hZ ↦ hasSum_yoshidaCusp11 hZ, ?_, ?_⟩
  · rw [yoshidaCusp11Coeff_eq_yoshidaCoeff11]
    exact bocherer_central_L_11 hD_neg hD_fund hχ11
  · rw [yoshidaCusp11Coeff_eq_yoshidaCoeff11, Rat.cast_eq_zero]
    exact L_twist_eta11_eq_zero_iff_yoshidaCoeff11 hD_neg hD_fund hχ11

/-- **Level `32` (`E₃₂` / Tunnell) Genus-2 Yoshida–Böcherer Master Theorem**:
`yoshidaCusp32` vanishes at genera `0` and `1`, lies in `ker Φ` at genus `2`, is non-zero on `ℍ_2`
(**exact genus of birth = 2**), and its squared principal coefficient
`(yoshidaCusp32Coeff (principalMatRed (-n)))²` computes `√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1)`
unconditionally for every squarefree `n ≡ 3 (mod 8)`. -/
theorem yoshida_bocherer_master_32 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    (∀ τ : ℍ, yoshidaCusp32 (DegreeOne.m1 (τ : ℂ)) = 0) ∧
    (∀ Z : SiegelUpperHalfSpace (Fin 1),
      Tendsto (fun t : ℝ ↦ yoshidaCusp32 (n := Fin 1 ⊕ Fin 1) (pinch Z t).1) atTop (𝓝 0)) ∧
    (∃ Z : SiegelUpperHalfSpace (Fin 2), yoshidaCusp32 Z.1 ≠ 0) ∧
    (∀ {Z : Matrix (Fin 2) (Fin 2) ℂ}, (Z.map Complex.im).PosDef →
      HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
        yoshidaCusp32Coeff T * cexp (π * I * fpair T Z)) (yoshidaCusp32 Z)) ∧
    ((Real.sqrt (n : ℝ) : ℂ) * ModularForm.L two_pos eta32FormGamma0 1 *
        ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      ((Real.pi : ℂ) ^ 2 / 2) *
        peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) *
        yoshidaCusp32Coeff (principalMatRed (-(n : ℤ))) ^ 2) ∧
    (ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 = 0 ↔
      yoshidaCusp32Coeff (principalMatRed (-(n : ℤ))) = 0) := by
  refine ⟨yoshidaCusp32_genus1, tendsto_yoshidaCusp32_pinch_zero,
    exists_yoshidaCusp32_genus2_ne_zero, fun hZ ↦ hasSum_yoshidaCusp32 hZ, ?_, ?_⟩
  · rw [yoshidaCusp32Coeff_eq_yoshidaCoeff32]
    exact bocherer_central_L_32 hn_sq hn8 hD_fund
  · rw [yoshidaCusp32Coeff_eq_yoshidaCoeff32, Rat.cast_eq_zero]
    exact L_twist_eta32_eq_zero_iff_yoshidaCoeff32 hn_sq hn8 hD_fund

/-- **Level `37` (`37b1`) Genus-2 Yoshida–Böcherer Master Theorem**:
`yoshidaCusp37b` vanishes at genera `0` and `1`, lies in `ker Φ` at genus `2`, is non-zero on `ℍ_2`
(**exact genus of birth = 2**), and its squared principal coefficient
`(yoshidaCusp37bCoeff (principalMatRed D))²` computes `√|D| · L(f₃₇b, 1) · L(f₃₇b ⊗ χ_D, 1)`
unconditionally for every negative fundamental discriminant `D < 0` with `χ_D(37) = -1`. -/
theorem yoshida_bocherer_master_37b {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (∀ τ : ℍ, yoshidaCusp37b (DegreeOne.m1 (τ : ℂ)) = 0) ∧
    (∀ Z : SiegelUpperHalfSpace (Fin 1),
      Tendsto (fun t : ℝ ↦ yoshidaCusp37b (n := Fin 1 ⊕ Fin 1) (pinch Z t).1) atTop (𝓝 0)) ∧
    (∃ Z : SiegelUpperHalfSpace (Fin 2), yoshidaCusp37b Z.1 ≠ 0) ∧
    (∀ {Z : Matrix (Fin 2) (Fin 2) ℂ}, (Z.map Complex.im).PosDef →
      HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
        yoshidaCusp37bCoeff T * cexp (π * I * fpair T Z)) (yoshidaCusp37b Z)) ∧
    ((Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos cusp37b 1 *
        ModularForm.L two_pos (twistChiD 37 hD_fund cusp37b) 1 =
      (4 * (Real.pi : ℂ) ^ 2 / 3) *
        peterssonInnerCosetsMF cusp37b (CuspForm.toModularFormₗ cusp37b) *
        yoshidaCusp37bCoeff (principalMatRed D) ^ 2) ∧
    (ModularForm.L two_pos (twistChiD 37 hD_fund cusp37b) 1 = 0 ↔
      yoshidaCusp37bCoeff (principalMatRed D) = 0) := by
  refine ⟨yoshidaCusp37b_genus1, tendsto_yoshidaCusp37b_pinch_zero,
    exists_yoshidaCusp37b_genus2_ne_zero, fun hZ ↦ hasSum_yoshidaCusp37b hZ, ?_, ?_⟩
  · rw [yoshidaCusp37bCoeff_eq_yoshidaCoeff37b]
    exact bocherer_central_L_37b hD_neg hD_fund hχ37
  · rw [yoshidaCusp37bCoeff_eq_yoshidaCoeff37b, Rat.cast_eq_zero]
    exact L_twist_cusp37b_eq_zero_iff_yoshidaCoeff37b hD_neg hD_fund hχ37

/-- **Level `37` (`37a1`, rank 1, `L(37a1, 1) = 0`) All-Genera Dichotomy & Twisted Böcherer
Master Theorem**:
1. In the trace-zero ternary tower, `R₂⁰ ≃ R₃⁰` are `O(3)`-isometric, so `37a1`'s ternary theta
   series vanishes in **every** genus `g`;
2. In the `(1, 37a1)` Saito–Kurokawa channel, `yoshidaLift37 ![1, 1, 1] ![0, 1, -1] = 0` in **every**
   genus `g`;
3. In the diagonal `(37a1, 37a1)` quaternary Yoshida channel `yoshidaDiag37a`, `Φ` lowers to
   `cusp37a` at genus `1`, `[q^{principalMatRed D}] yoshidaDiag37a = embC D` for every `D < 0`
   (`4 ∣ D² - D`), and on multi-class discriminants the untwisted Böcherer sums vanish while the
   genus-character (`D = -15`) and cubic class-character (`D = -23`) Böcherer sums on the analytic
   Siegel Fourier coefficients are non-zero (`2` and `3 / 2`). -/
theorem yoshida_bocherer_master_37a
    {D : ℤ} (hD_neg : D < 0) (hD4 : 4 ∣ D ^ 2 - D)
    {ω : ℂ} (hω : 1 + ω + ω ^ 2 = 0) :
    (∀ (g : ℕ) (Z : Matrix (tower g) (tower g) ℂ),
      siegelTheta (evenTernaryLattice (grossTernaryMat37 1)) Z =
        siegelTheta (evenTernaryLattice (grossTernaryMat37 2)) Z) ∧
    (∀ (g : ℕ) (Z : Matrix (tower g) (tower g) ℂ),
      yoshidaLift37 ![1, 1, 1] ![0, 1, -1] Z = 0) ∧
    (∀ τ : ℍ, yoshidaDiag37a (DegreeOne.m1 (τ : ℂ)) = cusp37a τ) ∧
    (yoshidaDiag37aCoeff (principalMatRed D) = (embC D : ℂ)) ∧
    (yoshidaDiag37aCoeff !![2, 1; 1, 8] / 2 + yoshidaDiag37aCoeff !![4, 1; 1, 4] / 2 = 0 ∧
      yoshidaDiag37aCoeff !![2, 1; 1, 8] / 2 - yoshidaDiag37aCoeff !![4, 1; 1, 4] / 2 = 2) ∧
    (yoshidaDiag37aCoeff !![2, 1; 1, 12] / 2 + yoshidaDiag37aCoeff !![4, 1; 1, 6] / 2 +
        yoshidaDiag37aCoeff !![4, -1; -1, 6] / 2 = 0 ∧
      yoshidaDiag37aCoeff !![2, 1; 1, 12] / 2 +
        ω * (yoshidaDiag37aCoeff !![4, 1; 1, 6] / 2) +
        ω ^ 2 * (yoshidaDiag37aCoeff !![4, -1; -1, 6] / 2) = 3 / 2) := by
  refine ⟨fun g Z ↦ siegelTheta_evenTernaryLattice_gross37_one_eq_two Z,
    fun g Z ↦ (yoshidaLift37_one_a_eq_zero Z).1,
    yoshidaDiag37a_genus1,
    ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [yoshidaDiag37aCoeff_eq_yoshidaCoeff37a, yoshidaCoeff37a_principalMat hD_neg hD4]
    norm_cast
  · simp_rw [yoshidaDiag37aCoeff_eq_yoshidaCoeff37a]
    exact_mod_cast bochererSum37a_neg15_trivial
  · simp_rw [yoshidaDiag37aCoeff_eq_yoshidaCoeff37a]
    exact_mod_cast bochererSum37a_neg15_genus
  · simp_rw [yoshidaDiag37aCoeff_eq_yoshidaCoeff37a]
    exact_mod_cast bochererSum37a_neg23_trivial
  · simp_rw [yoshidaDiag37aCoeff_eq_yoshidaCoeff37a]
    exact bochererSum37a_neg23_cubic hω

end TauTrack.GrossZagier.AllGeneraUnification
