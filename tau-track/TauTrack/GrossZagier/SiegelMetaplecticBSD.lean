module

public import TauTrack.GrossZagier.AllGeneraUnification
public import TauTrack.GrossZagier.FrameworkUnification
public import TauTrack.GrossZagier.OrbitalBocherer37
public import TauTrack.GrossZagier.TunnellCongruentNumber
public import TauTrack.BSDLadder.Level11BSDConsolidation
public import TauTrack.BSDLadder.BSD37LeadingCoeff
public import TauTrack.BSDLadder.ShaTwoCremona
public import TauTrack.BSDLadder.Rank389Factor
public import TauTrack.SiegelNoether.NoetherUnification
import all Mathlib.Basic.Finite.Defs
import all Mathlib.NumberTheory.ModularForms.QExpansion
import all Mathlib.RingTheory.PowerSeries.Basic
import all Mathlib.SetTheory.ZFC.PSet
import all TauCeti.Algebra.Polynomial.Laurent.Derivative
import all TauCeti.AlgebraicGeometry.EllipticCurve.BirchSwinnertonDyer.Statement
import all TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.RealPeriod
import all TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import all TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
import all TauCeti.FieldTheory.FunctionField.Divisor.Principal
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.LSeries.Continuation
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.MatrixModule
import all TauCeti.RingTheory.FormalGroup.Height.Basic
import all TauTrack.BSDLadder.Level11BSDConsolidation
import all TauTrack.GrossZagier.BochererBridge
import all TauTrack.GrossZagier.KleinOrbitalBocherer
import all TauTrack.GrossZagier.OrbitalBocherer37
import all TauTrack.GrossZagier.QuaternionBrandtSystem
import all TauTrack.GrossZagier.RankinSelbergOne
import all TauTrack.GrossZagier.TunnellCongruentNumber
import all TauTrack.GrossZagier.TunnellQuaternions
import all TauTrack.GrossZagier.YoshidaGenusTwo
import all TauTrack.Hub.ConductorTower
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.Kolyvagin.UnramifiedEvaluation
import all TauTrack.LevelEleven.CuspForm
import all TauTrack.Manin.LevelN
import all TauTrack.S48.BSD11
import all TauTrack.S52.Cusp37
import all TauTrack.S54.Eta32Form
import all TauTrack.S54.Gauss32
import all TauTrack.S56.EulerCoeff
import all TauTrack.S73.RibetWalk
import all TauTrack.S73.ThreeSquaresMod8
import all TauTrack.Siegel.Basic
import all TauTrack.Siegel.DegreeOne
import all TauTrack.Siegel.LatticeCholesky
import all TauTrack.Siegel.Theta
import all TauTrack.Szpiro.SelmerDual11
import all TauTrack.Szpiro.ShaThree11
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.Analysis.Contour.PolarPart.Decomposition
import TauCeti.Data.ENat.ENNReal
import TauCeti.Data.Set.Finite
import TauCeti.Geometry.Manifold.Complex.Chart
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.Order.Interval.Finite
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.MvPolynomial
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Flagship Capstone: Siegel–Metaplectic–Böcherer BSD Packages & The Tate Equivalence Conjecture

This flagship capstone synthesizes our native Cauchy–Dirichlet × Witt × Siegel–Metaplectic–Noether
framework (`S86`–`S90`) into an intrinsic automorphic-lattice formulation of the
Birch–Swinnerton-Dyer invariants, states our formal Lean conjecture equating this native
Siegel–Metaplectic `Φ`-tower datum with Tate's scheme/Weierstrass formulation
(`WeierstrassCurve.BirchSwinnertonDyer`), and proves the unconditional bridge theorems across our
flagship channels (`11a1`, `32a2` & Tunnell's `congruentCurve n` including unconditional `n = 3` /
`288a1`, `37b1`, and `37a1`):

1. **Native Siegel–Metaplectic–Böcherer BSD Packages**:
   * `RankZeroSiegelMetaplecticBSD`: captures rank-`0` eigenforms via genus-`2`
     Saito–Kurokawa–Yoshida birth in `ker Φ` (**exact genus of birth `= 2`**), rational Brandt
     constant `c_N > 0`, unconditional `L(f, 1) ≠ 0`, and Böcherer's principal discriminant square
     identity `√|D| · L(f, 1) · L(f ⊗ χ_D, 1) = c_N · π² · ⟨f, f⟩ · a(T_red(D); Y)²`.
     Proved for `11a1` (`siegelMetaplecticBSD_11a1`, `c₁₁ = 2/5`), `32a2`
     (`siegelMetaplecticBSD_32a2`, `c₃₂ = 1/2`), and `37b1` (`siegelMetaplecticBSD_37b1`,
     `c₃₇b = 4/3`, with twist non-vanishing across all 4 inert Heegner discriminants
     `D = -8, -19, -43, -163`).
   * `RankOneSiegelMetaplecticBSD`: captures odd-sign rank-`1` eigenforms via all-genera `O(3)`
     trace-zero ternary (`σ = 3`) theta cancellation, Saito–Kurokawa `(1, f)` annihilation, a
     diagonal quaternary `(f, f)` Yoshida lift lowering under `Φ` to `f`, **universal all-`D`
     untwisted orbital Böcherer vanishing** (`∀ D < 0`, proved via the Klein-quadric `Λ²` signed
     permutation isometry `kleinIso37`), non-vanishing twisted class-character sums (`Cl(-15)`,
     `Cl(-23)`), and `L(f, 1) = 0 ∧ L'(f, 1) > 0`. Proved for `37a1`
     (`siegelMetaplecticBSD_37a1`) and paired with `siegelMetaplecticBSD_37b1` and Eichler's all-`D`
     embedding count `eichler_count_37_allD` in `siegelMetaplecticBSD_J0_37_split`.

2. **Formal Equivalence Conjecture with Tate's Scheme/Weierstrass BSD**:
   * `SiegelMetaplecticBSDDatum E`: equips `E : WeierstrassCurve ℚ` with a level-`N` modular form
     `f`, automorphic tower rank `r_aut`, positive leading period-height invariant `Q_aut > 0`, and
     Siegel–Metaplectic–Böcherer `Φ`-tower witness in ranks `0` and `1`.
   * `MatchesTateBSD`: identifies `r_aut = rank E(ℚ)`, `Finite E.sha`, and `Q_aut = E.bsdQuotient`.
   * **General Bridge Equivalence (`matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha`)**:
     proves for *every* elliptic curve `E/ℚ` and datum `d : SiegelMetaplecticBSDDatum E` that
     `d.MatchesTateBSD ↔ (E.BirchSwinnertonDyer ∧ Finite E.sha)`.
   * **`SiegelMetaplecticTateEquivalenceConjecture : Prop`**: the statement that every
     elliptic curve `E/ℚ` admits a `SiegelMetaplecticBSDDatum E` matching Tate's BSD invariants,
     together with `siegelMetaplecticTateEquivalence_implies_tauCetiBSD` and the two-way
     equivalence under `SiegelMetaplecticBSDRealizationConjecture`.
   * **Logical status.** `MatchesTateBSD` does not depend on the datum
     (`matchesTateBSD_iff_of_datum`), and the bridge equivalence uses only the fields
     `modularity`, `analyticOrderAt_eq` and `leadingCoeff_eq`; the field `towerWitness` is not
     used by any theorem. So the equivalence conjecture is the realization statement together
     with BSD and finiteness of `Ш`. The realization statement itself is weaker than the three
     constructed instances suggest, because the packages do not yet force their content:
     `yoshidaLift` and `diagLift` are arbitrary functions subject to the listed properties and
     are not required to be combinations of theta series of quaternary lattices;
     `AdmissibleDiscr` is a free predicate that need only contain one basepoint; the two ternary
     matrices of the rank-one package are not tied to quaternion orders (and
     `ternary_cancel_allGenera` already forces them to be isometric, since a rank-three lattice
     is determined by its degree-three theta series); and for rank `≥ 2` the witness is the
     equation `ord = r` alone. Tightening the packages so that the realization statement has
     the intended strength is open work.

3. **Proved Unconditional Tate-Bridge Theorems Across `11a1`, `32a2`/`288a1`/Tunnell, and `37a1`**:
   * **`11a1` (`curve11a2.baseChange ℚ`)**: unconditional `datum11a1`, rank match `0 = 0`,
     `L(11a1, 1) = Ω / 5`, `Ш(11a1/ℚ)[p] = 0` across all 9 primes
     `{2, 3, 5, 7, 13, 17, 19, 23, 37}`, Eichler's all-`D` embedding count `eichler_count_11_allD`,
     and `MatchesTateBSD ↔ (Finite Ш ∧ #Ш = 1)`.
   * **`32a2` (`E32Q`) & Tunnell (`congruentCurve n`, `n ≡ 3 mod 8`)**: unconditional `datum32a2`
     (via positivity of `eta32FormGamma0` on the imaginary axis), Fermat rank match `0 = 0`
     (`¬ IsCongruentNumber 1` & `analyticOrderAt_eq_finrank_E32Q`), unconditional rank-`0` /
     non-congruence / BSD rank clause for `congruentCurve 3` (`288a1`: `¬ IsCongruentNumber 3` &
     `analyticOrderAt_eq_finrank_congruentCurve_three`), all-`m` twist modularity, Tunnell's
     equivalence `IsCongruentNumber n ↔ yoshidaCusp32Coeff (principalMatRed (-n)) = 0` under the
     hypothesis `(congruentCurve n).BirchSwinnertonDyer` (the direction through `L(E_n, 1)` is
     unconditional), and
     unconditional rank-`2` (`n = 219`, `IsCongruentNumber 219 ∧ L(E_{219}, 1) = 0`) witness.
   * **`37a1` (`curve37a1.baseChange ℚ`)**: unconditional `datum37a1`, rank match `1 = 1`,
     universal all-`D` orbital Böcherer vanishing ↔ `L(37a1, 1) = 0`, `L'(37a1, 1) > 0`,
     `Ш(37a1/ℚ)[2] = 0`, and `MatchesTateBSD ↔ (Finite Ш ∧ L'(f₃₇a, 1) = Ω · Reg · #Ш)`.

**Update (14 Dec 2026).** `Ш(11a1/ℚ)[p] = 0` is proved for every prime `p`, and `Ш(11a1/ℚ) = 0`:
`Index11/ShaAllPrimes.lean`, `Index11/ShaEleven.lean` (`birchSwinnertonDyer_curve11a2`, no hypothesis) and
`Index11/ShaTrivial.lean` (`sha_curve11a2_eq_bot`, `leadingCoeff_curve11a2_eq_period_div_five`). The
statements below that list particular primes or keep a hypothesis on the remaining ones are earlier stages of
that result.
-/

@[expose] public section

open Complex Filter Topology Matrix ModularForm WeierstrassCurve
open UpperHalfPlane hiding I
open TauCeti TauCeti.WorkedExamples
open scoped Real MatrixGroups BigOperators Classical NumberField

namespace TauTrack.GrossZagier.SiegelMetaplecticBSD

open TauTrack.Siegel
open TauTrack.Braiding
open TauTrack.Braiding.MetaplecticHoweBridge
open TauTrack.Braiding.SiegelMetaplecticTower
open TauTrack.GrossZagier
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.TunnellQuaternions (eta32FormGamma0)
open TauTrack.GrossZagier.TunnellWaldspurger
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.GrossZagier.QuaternionBrandtSystem
open TauTrack.GrossZagier.YoshidaGenusTwo
open TauTrack.GrossZagier.BochererBridge
open TauTrack.GrossZagier.AllGeneraUnification
open TauTrack.GrossZagier.OrbitalBocherer37
open TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.BSDLadder
open TauTrack.BSDLadder.Level11BSDConsolidation
open TauTrack.BSDLadder.BSD37
open TauTrack.S52
open TauTrack.SiegelNoether.NoetherGenusTwo
open TauTrack.SiegelNoether.NoetherAllGenera
open TauTrack.SiegelNoether.NoetherBlockSplitting
open TauTrack.SiegelNoether.NoetherUnification
open TauTrack.S75.TwistFricke (chiD)

/-! ## Section 1: Native Siegel–Metaplectic–Böcherer BSD Packages -/

/-- **Native Rank-0 Siegel–Metaplectic–Böcherer BSD Package** for a weight-`2` eigenform
`f ∈ S₂(Γ₀(N))`:
1. An all-genera Siegel lift `yoshidaLift` vanishing at genus `1`, lying in `ker Φ` at genus `2`,
   and non-zero on `ℍ_2` (**exact genus of birth `= 2`**);
2. Rational genus-`2` Siegel Fourier expansion coefficients `yoshidaCoeff` and a positive rational
   Brandt proportionality constant `brandtConst > 0`;
3. Non-vanishing central `L`-value `L(f, 1) ≠ 0`;
4. Unconditional principal Böcherer square formula and twist-vanishing equivalence across an
   inhabited admissible family of negative fundamental discriminants `D < 0`. -/
structure RankZeroSiegelMetaplecticBSD (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) where
  /-- All-genera quaternary Siegel–Yoshida lift on `Matrix n n ℂ`. -/
  yoshidaLift : ∀ {n : Type} [Fintype n] [DecidableEq n], Matrix n n ℂ → ℂ
  /-- Rational genus-`2` Fourier coefficients of `yoshidaLift`. -/
  yoshidaCoeff : Matrix (Fin 2) (Fin 2) ℤ → ℚ
  /-- Rational Brandt–Petersson proportionality constant `c_N > 0`. -/
  brandtConst : ℚ
  brandtConst_pos : 0 < brandtConst
  /-- Admissible negative fundamental discriminants for the definite quaternionic genus. -/
  AdmissibleDiscr : ℤ → Prop
  /-- Vanishing at genus `1`. -/
  vanishes_genus1 : ∀ τ : ℍ, yoshidaLift (DegreeOne.m1 (τ : ℂ)) = 0
  /-- Membership in `ker Φ` at genus `2` under Siegel boundary pinching. -/
  mem_ker_siegelPhi : ∀ Z : SiegelUpperHalfSpace (Fin 1),
    Tendsto (fun t : ℝ ↦ yoshidaLift (n := Fin 1 ⊕ Fin 1) (pinch Z t).1) atTop (𝓝 0)
  /-- Genuine birth at genus `2` (`yoshidaLift ≠ 0` on `ℍ_2`). -/
  born_at_genus2 : ∃ Z : SiegelUpperHalfSpace (Fin 2), yoshidaLift Z.1 ≠ 0
  /-- Holomorphic Siegel Fourier expansion on `ℍ_2`. -/
  hasSum_genus2 : ∀ {Z : Matrix (Fin 2) (Fin 2) ℂ}, (Z.map Complex.im).PosDef →
    HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
      (yoshidaCoeff T : ℂ) * cexp (Real.pi * I * fpair T Z)) (yoshidaLift Z)
  /-- Non-vanishing central `L`-value `L(f, 1) ≠ 0`. -/
  L_one_ne_zero : ModularForm.L two_pos f 1 ≠ 0
  /-- Existence of a basepoint admissible discriminant with non-zero principal coefficient. -/
  exists_basepoint : ∃ D : ℤ, D < 0 ∧ AdmissibleDiscr D ∧ yoshidaCoeff (principalMatRed D) ≠ 0
  /-- Böcherer's central `L`-value identity on admissible negative fundamental discriminants. -/
  bocherer_central_L : ∀ {D : ℤ} [NeZero D.natAbs],
    D < 0 → ∀ (hD_fund : Int.IsFundamentalDiscr D), AdmissibleDiscr D →
      (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
          ModularForm.L two_pos (twistChiD N hD_fund f) 1 =
        ((brandtConst : ℂ) * (Real.pi : ℂ) ^ 2) *
          peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
          (yoshidaCoeff (principalMatRed D) : ℂ) ^ 2
  /-- Exact twist-vanishing equivalence `L(f ⊗ χ_D, 1) = 0 ↔ a(T_red(D); Y) = 0`. -/
  twist_L_eq_zero_iff : ∀ {D : ℤ} [NeZero D.natAbs],
    D < 0 → ∀ (hD_fund : Int.IsFundamentalDiscr D), AdmissibleDiscr D →
      (ModularForm.L two_pos (twistChiD N hD_fund f) 1 = 0 ↔
        yoshidaCoeff (principalMatRed D) = 0)

/-- **Unconditional Siegel–Metaplectic–Böcherer Package for `11a1` (`η(z)²η(11z)²`,
`c₁₁ = 2 / 5`)**. -/
noncomputable def siegelMetaplecticBSD_11a1 :
    RankZeroSiegelMetaplecticBSD 11 TauTrack.eta11Form where
  yoshidaLift := yoshidaCusp11
  yoshidaCoeff := yoshidaCoeff11
  brandtConst := 2 / 5
  brandtConst_pos := by norm_num
  AdmissibleDiscr D :=
    ∃ (hD : Int.IsFundamentalDiscr D), chiD hD (11 : ZMod D.natAbs) = -1
  vanishes_genus1 := yoshidaCusp11_genus1
  mem_ker_siegelPhi := tendsto_yoshidaCusp11_pinch_zero
  born_at_genus2 := exists_yoshidaCusp11_genus2_ne_zero
  hasSum_genus2 hZ := by
    simpa only [yoshidaCusp11Coeff_eq_yoshidaCoeff11] using hasSum_yoshidaCusp11 hZ
  L_one_ne_zero := L_eta11_one_ne_zero
  exists_basepoint := by
    refine ⟨-3, by decide, ⟨isFundamentalDiscr_neg_three, chiD_11_neg_three⟩, ?_⟩
    rw [yoshidaCoeff11_principalMat (by decide) (by decide), grossM11_neg_three]
    norm_num
  bocherer_central_L {D} _ hD_neg hD_fund hadm := by
    obtain ⟨hD', hχ⟩ := hadm
    have hχ' : chiD hD_fund (11 : ZMod D.natAbs) = -1 := by convert hχ
    have hB := bocherer_central_L_11 hD_neg hD_fund hχ'
    push_cast
    linear_combination hB
  twist_L_eq_zero_iff {D} _ hD_neg hD_fund hadm := by
    obtain ⟨hD', hχ⟩ := hadm
    have hχ' : chiD hD_fund (11 : ZMod D.natAbs) = -1 := by convert hχ
    exact L_twist_eta11_eq_zero_iff_yoshidaCoeff11 hD_neg hD_fund hχ'

/-- **Unconditional Siegel–Metaplectic–Böcherer Package for `32a2` (`η(4z)²η(8z)²`,
`c₃₂ = 1 / 2`)**. -/
noncomputable def siegelMetaplecticBSD_32a2 :
    RankZeroSiegelMetaplecticBSD 32 eta32FormGamma0 where
  yoshidaLift := yoshidaCusp32
  yoshidaCoeff := yoshidaCoeff32
  brandtConst := 1 / 2
  brandtConst_pos := by norm_num
  AdmissibleDiscr D := ∃ n : ℕ, Squarefree n ∧ n % 8 = 3 ∧ D = -(n : ℤ)
  vanishes_genus1 := yoshidaCusp32_genus1
  mem_ker_siegelPhi := tendsto_yoshidaCusp32_pinch_zero
  born_at_genus2 := exists_yoshidaCusp32_genus2_ne_zero
  hasSum_genus2 hZ := by
    simpa only [TunnellCongruentNumber.yoshidaCusp32Coeff_eq_yoshidaCoeff32] using
      hasSum_yoshidaCusp32 hZ
  L_one_ne_zero := L_eta32_one_ne_zero
  exists_basepoint := by
    refine ⟨-3, by decide, ⟨3, Nat.prime_three.squarefree, by decide, rfl⟩, ?_⟩
    rw [show (-(3 : ℤ)) = -((3 : ℕ) : ℤ) from rfl,
      yoshidaCoeff32_principalMat (n := 3) (by decide), coeff_tunnellSeries_one_three]
    norm_num
  bocherer_central_L {D} _ _ hD_fund hadm := by
    obtain ⟨n, hn_sq, hn8, rfl⟩ := hadm
    have hnat : ((-(n : ℤ)).natAbs : ℝ) = (n : ℝ) := by simp
    have hB := bocherer_central_L_32 hn_sq hn8 hD_fund
    rw [hnat]
    push_cast
    linear_combination hB
  twist_L_eq_zero_iff {D} _ _ hD_fund hadm := by
    obtain ⟨n, hn_sq, hn8, rfl⟩ := hadm
    exact L_twist_eta32_eq_zero_iff_yoshidaCoeff32 hn_sq hn8 hD_fund

/-- **Unconditional Siegel–Metaplectic–Böcherer Package for `37b1` (`cusp37b`,
`c₃₇b = 4 / 3`)**. -/
noncomputable def siegelMetaplecticBSD_37b1 : RankZeroSiegelMetaplecticBSD 37 cusp37b where
  yoshidaLift := yoshidaCusp37b
  yoshidaCoeff := yoshidaCoeff37b
  brandtConst := 4 / 3
  brandtConst_pos := by norm_num
  AdmissibleDiscr D :=
    ∃ (hD : Int.IsFundamentalDiscr D), chiD hD (37 : ZMod D.natAbs) = -1
  vanishes_genus1 := yoshidaCusp37b_genus1
  mem_ker_siegelPhi := tendsto_yoshidaCusp37b_pinch_zero
  born_at_genus2 := exists_yoshidaCusp37b_genus2_ne_zero
  hasSum_genus2 hZ := by
    simpa only [yoshidaCusp37bCoeff_eq_yoshidaCoeff37b] using hasSum_yoshidaCusp37b hZ
  L_one_ne_zero := L_cusp37b_one_ne_zero
  exists_basepoint := by
    refine ⟨-8, by decide, ⟨GrossDefiniteFormula.isFundamentalDiscr_neg_eight,
      GrossDefiniteFormula.chiD_37_neg_eight⟩, ?_⟩
    rw [yoshidaCoeff37b_principalMat (by decide) (by decide), grossM_neg8]
    norm_num
  bocherer_central_L {D} _ hD_neg hD_fund hadm := by
    obtain ⟨hD', hχ⟩ := hadm
    have hχ' : chiD hD_fund (37 : ZMod D.natAbs) = -1 := by convert hχ
    have hB := bocherer_central_L_37b hD_neg hD_fund hχ'
    push_cast
    linear_combination hB
  twist_L_eq_zero_iff {D} _ hD_neg hD_fund hadm := by
    obtain ⟨hD', hχ⟩ := hadm
    have hχ' : chiD hD_fund (37 : ZMod D.natAbs) = -1 := by convert hχ
    exact L_twist_cusp37b_eq_zero_iff_yoshidaCoeff37b hD_neg hD_fund hχ'

/-- **Native Rank-1 Siegel–Metaplectic–Böcherer BSD Package** for an odd-sign weight-`2`
eigenform `f ∈ S₂(Γ₀(N))`:
1. All-genera trace-zero ternary (`σ = 3`) theta cancellation between two distinct quaternionic
   trace-zero lattices;
2. Diagonal `(f, f)` quaternary Yoshida lift `diagLift` projecting under `Φ` to `f` at genus `1`,
   with rational genus-`2` Siegel Fourier expansion coefficients `diagCoeff`;
3. **Universal All-`D` Untwisted Orbital Böcherer Vanishing**: for *every* `D < 0`,
   `∑_{T ∈ reducedEvenForms D} diagCoeff T / #Aut(T) = 0` (the genus-`2` avatar of `L(f, 1) = 0`);
4. **Non-Vanishing Twisted Orbital Böcherer Witness** on a multi-class discriminant `D < 0`;
5. Simple zero at `s = 1` with strictly positive real derivative `0 < Re L'(f, 1)`. -/
structure RankOneSiegelMetaplecticBSD (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) where
  /-- Pair of trace-zero ternary Gram matrices whose theta series cancel in all genera. -/
  ternaryMat₁ : Matrix (Fin 3) (Fin 3) ℤ
  ternaryMat₂ : Matrix (Fin 3) (Fin 3) ℤ
  posDef₁ : PosDefTernary ternaryMat₁
  posDef₂ : PosDefTernary ternaryMat₂
  ternary_cancel_allGenera : ∀ (g : ℕ) (Z : Matrix (tower g) (tower g) ℂ),
    siegelTheta (evenTernaryLattice ternaryMat₁) Z =
      siegelTheta (evenTernaryLattice ternaryMat₂) Z
  /-- All-genera diagonal quaternary Yoshida lift projecting to `f` at genus `1`. -/
  diagLift : ∀ {n : Type} [Fintype n] [DecidableEq n], Matrix n n ℂ → ℂ
  diagCoeff : Matrix (Fin 2) (Fin 2) ℤ → ℚ
  lowers_to_f_at_genus1 : ∀ τ : ℍ, diagLift (DegreeOne.m1 (τ : ℂ)) = f τ
  hasSum_genus2 : ∀ {Z : Matrix (Fin 2) (Fin 2) ℂ}, (Z.map Complex.im).PosDef →
    HasSum (fun T : Matrix (Fin 2) (Fin 2) ℤ ↦
      (diagCoeff T : ℂ) * cexp (Real.pi * I * fpair T Z)) (diagLift Z)
  /-- Universal untwisted orbital Böcherer vanishing across ALL negative discriminants `D < 0`. -/
  untwisted_orbital_vanishing : ∀ {D : ℤ}, D < 0 →
    ∑ T ∈ reducedEvenForms D, diagCoeff T / (autSL2Card T : ℚ) = 0
  /-- Non-vanishing class-character twisted orbital Böcherer witness. -/
  exists_twisted_orbital_nonvanishing :
    ∃ (D : ℤ) (χ : Matrix (Fin 2) (Fin 2) ℤ → ℂ),
      D < 0 ∧
      ∑ T ∈ reducedEvenForms D, χ T * ((diagCoeff T : ℂ) / (autSL2Card T : ℂ)) ≠ 0
  /-- Simple zero `ord_{s=1} L(f, s) = 1`, `L(f, 1) = 0`, and `0 < Re L'(f, 1)`. -/
  analyticOrderAt_one : analyticOrderAt (ModularForm.L two_pos f) 1 = 1
  L_one_eq_zero : ModularForm.L two_pos f 1 = 0
  deriv_L_one_re_pos : 0 < (deriv (ModularForm.L two_pos f) 1).re

/-- Exact equality `ModularForm.L _ newform37.toCuspForm s = ModularForm.L two_pos cusp37a s`
away from `s = 0` (both are Mellin transforms of `t ↦ cusp37a (i t)`). -/
theorem L_newform37_eq_L_cusp37a_of_ne_zero {s : ℂ} (hs : s ≠ 0) :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) Newform37.newform37.toCuspForm s =
      ModularForm.L two_pos cusp37a s := by
  rw [ModularForm.L_apply_of_ne_zero _ _ hs, ModularForm.L_apply_of_ne_zero _ _ hs,
    CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
  simp only [Newform37.coe_newform37]

/-- `ModularForm.L _ newform37.toCuspForm` and `ModularForm.L two_pos cusp37a` agree on `𝓝 1`. -/
theorem L_newform37_eventuallyEq_L_cusp37a :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) Newform37.newform37.toCuspForm =ᶠ[𝓝 (1 : ℂ)]
      ModularForm.L two_pos cusp37a := by
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with s hs
  exact L_newform37_eq_L_cusp37a_of_ne_zero hs

/-- `ord_{s=1} L(cusp37a, s) = 1`. -/
theorem analyticOrderAt_L_cusp37a :
    analyticOrderAt (ModularForm.L two_pos cusp37a) 1 = 1 := by
  rw [← analyticOrderAt_congr L_newform37_eventuallyEq_L_cusp37a]
  exact Rank37.analyticOrderAt_L_newform37

/-- `L(cusp37a, 1) = 0`. -/
theorem L_cusp37a_one_eq_zero : ModularForm.L two_pos cusp37a 1 = 0 := by
  rw [← L_newform37_eq_L_cusp37a_of_ne_zero one_ne_zero]
  have hA := (CuspForm.differentiable_L (by norm_num : (0 : ℤ) < 2)
    Newform37.newform37.toCuspForm).analyticAt (1 : ℂ)
  by_contra hne
  have h0 := hA.analyticOrderAt_eq_zero.2 hne
  rw [Rank37.analyticOrderAt_L_newform37] at h0
  exact one_ne_zero h0

/-- `0 < Re L'(cusp37a, 1)`. -/
theorem deriv_L_cusp37a_one_re_pos :
    0 < (deriv (ModularForm.L two_pos cusp37a) 1).re := by
  rw [← L_newform37_eventuallyEq_L_cusp37a.deriv_eq]
  exact Rank389.deriv_L_newform37_pos

/-- **Unconditional Siegel–Metaplectic–Böcherer Package for `37a1` (`cusp37a = (θ_C − θ_D)/2`,
rank `1`)**. -/
noncomputable def siegelMetaplecticBSD_37a1 : RankOneSiegelMetaplecticBSD 37 cusp37a where
  ternaryMat₁ := grossTernaryMat37 1
  ternaryMat₂ := grossTernaryMat37 2
  posDef₁ := inferInstance
  posDef₂ := inferInstance
  ternary_cancel_allGenera _ Z := siegelTheta_evenTernaryLattice_gross37_one_eq_two Z
  diagLift := yoshidaDiag37a
  diagCoeff := yoshidaCoeff37a
  lowers_to_f_at_genus1 := yoshidaDiag37a_genus1
  hasSum_genus2 hZ := by
    simpa only [OrbitalBocherer37.yoshidaDiag37aCoeff_eq_yoshidaCoeff37a] using
      hasSum_yoshidaDiag37a hZ
  untwisted_orbital_vanishing hD := orbitalBochererSum37a_eq_zero hD
  exists_twisted_orbital_nonvanishing := by
    refine ⟨-15, fun T ↦ if T = !![2, 1; 1, 8] then 1 else -1, by decide, ?_⟩
    have hne : (!![2, 1; 1, 8] : Matrix (Fin 2) (Fin 2) ℤ) ≠ !![4, 1; 1, 4] := by decide
    rw [reducedEvenForms_neg15, Finset.sum_pair hne]
    simp only [↓reduceIte, hne.symm]
    have h1 := orbitalBocherer37a_dichotomy.2.2.1.2
    intro h0
    have hq : yoshidaCoeff37a !![2, 1; 1, 8] / (autSL2Card !![2, 1; 1, 8] : ℚ) -
        yoshidaCoeff37a !![4, 1; 1, 4] / (autSL2Card !![4, 1; 1, 4] : ℚ) = 0 := by
      have hc : ((yoshidaCoeff37a !![2, 1; 1, 8] / (autSL2Card !![2, 1; 1, 8] : ℚ) -
          yoshidaCoeff37a !![4, 1; 1, 4] / (autSL2Card !![4, 1; 1, 4] : ℚ) : ℚ) : ℂ) = 0 := by
        push_cast
        linear_combination h0
      exact_mod_cast hc
    linarith
  analyticOrderAt_one := analyticOrderAt_L_cusp37a
  L_one_eq_zero := L_cusp37a_one_eq_zero
  deriv_L_one_re_pos := deriv_L_cusp37a_one_re_pos

/-- **Complete Jacobian Split Package for `J₀(37) ∼ 37a1 × 37b1` (Level `37`)**:
pairs the rank-`1` package `siegelMetaplecticBSD_37a1` and the rank-`0` package
`siegelMetaplecticBSD_37b1` with the Klein-quadric `Λ²` isometry `kleinIso37`, universal all-`D`
orbital Böcherer vanishing on `37a1`, class-number-one Heegner exclusion `embC D = 0` across all 9
Heegner discriminants, unconditional `L(cusp37b ⊗ χ_D, 1) ≠ 0` across all 4 inert Heegner
discriminants `D ∈ {-8, -19, -43, -163}`, and Eichler's general-`D` embedding count
`embA D + 2 * embC D = 2 * h(ℚ(√D))`. -/
theorem siegelMetaplecticBSD_J0_37_split :
    (∀ p : Fin 6 → ℤ,
      pfInt (kleinIso37 p) = pfInt p ∧
      gcd6 (kleinIso37 p) = gcd6 p ∧
      dotProduct (kleinIso37 p) ((wedge2Gram gramD.G).mulVec (kleinIso37 p)) =
        dotProduct p ((wedge2Gram gramC.G).mulVec p)) ∧
    (∀ {D : ℤ}, D < 0 →
      ∑ T ∈ reducedEvenForms D, yoshidaDiag37aCoeff T / (autSL2Card T : ℂ) = 0) ∧
    (embC (-3) = 0 ∧ embC (-4) = 0 ∧ embC (-7) = 0 ∧ embC (-8) = 0 ∧
      embC (-11) = 0 ∧ embC (-19) = 0 ∧ embC (-43) = 0 ∧ embC (-67) = 0 ∧
      embC (-163) = 0) ∧
    (ModularForm.L two_pos (twistChiD 37 GrossDefiniteFormula.isFundamentalDiscr_neg_eight
        cusp37b) 1 ≠ 0 ∧
      ModularForm.L two_pos (twistChiD 37 OrbitalBocherer37.isFundamentalDiscr_neg19
        cusp37b) 1 ≠ 0 ∧
      ModularForm.L two_pos (twistChiD 37 OrbitalBocherer37.isFundamentalDiscr_neg43
        cusp37b) 1 ≠ 0 ∧
      ModularForm.L two_pos (twistChiD 37 OrbitalBocherer37.isFundamentalDiscr_neg163
        cusp37b) 1 ≠ 0) ∧
    (∀ {D : ℤ} [NeZero D.natAbs], D < 0 →
      ∀ (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))],
        chiD hD_fund (37 : ZMod D.natAbs) = -1 →
          embA D + 2 * embC D = 2 * NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  ⟨fun p ↦ ⟨pfInt_kleinIso37 p, gcd6_kleinIso37 p, wedge2Gram_kleinIso37 p⟩,
    fun hD ↦ orbitalBochererSum_yoshidaDiag37a_eq_zero hD,
    embC_heegner_eq_zero,
    ⟨L_twist_cusp37b_one_ne_zero_neg8,
      L_twist_cusp37b_one_ne_zero_neg19,
      L_twist_cusp37b_one_ne_zero_neg43,
      L_twist_cusp37b_one_ne_zero_neg163⟩,
    fun {_} _ hD_neg hD_fund _ hχ37 ↦
      GrossHeight37.eichler_count_37_allD hD_neg hD_fund hχ37⟩

/-! ## Section 2: Formal Equivalence Conjecture with Tate's Scheme/Weierstrass BSD -/

/-- **Siegel–Metaplectic `Φ`-Tower Witness at Rank `r`**:
in rank `0` (`r = 0`), supplies a full `RankZeroSiegelMetaplecticBSD N f` package (genus-`2`
birth in `ker Φ` and Böcherer central `L`-formula); in rank `1` (`r = 1`), supplies a full
`RankOneSiegelMetaplecticBSD N f` package (all-genera ternary cancellation, diagonal Yoshida lift,
and universal all-`D` orbital Böcherer vanishing); in higher rank `r ≥ 2`, records the higher-order
vanishing `ord_{s=1} L(f, s) = r` awaiting higher-genus `Φ`-tower lifts. -/
def TowerChannelWitness (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) : ℕ → Type 1
  | 0 => RankZeroSiegelMetaplecticBSD N f
  | 1 => RankOneSiegelMetaplecticBSD N f
  | r + 2 => ULift.{1} (PLift (analyticOrderAt (ModularForm.L two_pos f) 1 = (r + 2 : ℕ)))

/-- **Siegel–Metaplectic BSD Datum** attached to an elliptic curve `E : WeierstrassCurve ℚ`:
links `E` via coefficient-by-coefficient modularity to a weight-`2` cusp form `f ∈ S₂(Γ₀(N))`,
records the automorphic rank `r_aut` and positive real leading invariant `Q_aut > 0`, and carries
the native `TowerChannelWitness N f r_aut` from our Siegel–Metaplectic–Böcherer `Φ`-tower. -/
structure SiegelMetaplecticBSDDatum (E : WeierstrassCurve ℚ) [E.IsElliptic] where
  /-- Modular level `N`. -/
  N : ℕ
  neZero_N : NeZero N
  /-- Associated weight-`2` cusp form on `Γ₀(N)`. -/
  f : CuspForm ((CongruenceSubgroup.Gamma0 N).map
    (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
  /-- All-`m` modularity matching `E.LFunction` to the `q`-expansion of `f`. -/
  modularity : ∀ m : ℕ, (E.LFunction m : ℂ) = (qExpansion 1 f).coeff m
  /-- Automorphic rank at `s = 1`. -/
  r_aut : ℕ
  /-- Positive real automorphic period-height invariant `L^{(r_aut)}(f, 1) / r_aut!`. -/
  Q_aut : ℝ
  Q_aut_pos : 0 < Q_aut
  /-- Exact vanishing order of `L(f, s)` at `s = 1`. -/
  analyticOrderAt_eq : analyticOrderAt (ModularForm.L two_pos f) 1 = r_aut
  /-- Leading Taylor coefficient of `L(f, s)` at `s = 1` equals `Q_aut`. -/
  leadingCoeff_eq :
    iteratedDeriv r_aut (ModularForm.L two_pos f) 1 / (r_aut.factorial : ℂ) = (Q_aut : ℂ)
  /-- Native Siegel–Metaplectic–Böcherer `Φ`-tower witness at rank `r_aut`. -/
  towerWitness : @TowerChannelWitness N neZero_N f r_aut

attribute [instance] SiegelMetaplecticBSDDatum.neZero_N

namespace SiegelMetaplecticBSDDatum

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] (d : SiegelMetaplecticBSDDatum E)

/-- Every `SiegelMetaplecticBSDDatum E` furnishes an entire analytic continuation of `L(E, s)`. -/
theorem exists_isContinuationOn_univ (d : SiegelMetaplecticBSDDatum E) :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff d.f
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
  have ha : (fun m ↦ (qExpansion 1 d.f).coeff m) = ((↑) ∘ E.LFunction : ℕ → ℂ) := by
    funext m
    exact (d.modularity m).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- Every analytic continuation `F` of `L(E, s)` on `U` agrees on `U` with `ModularForm.L _ d.f`. -/
theorem eqOn_L_of_isContinuationOn {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos d.f) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos d.f) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos d.f (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  rw [show ModularForm.L two_pos d.f s =
      LSeries (fun m ↦ (qExpansion 1 d.f).coeff m) s from by simpa using hL.symm]
  congr 1
  funext m
  exact (d.modularity m).symm

/-- Every continuation `F` of `L(E, s)` on `U ∋ 1` agrees with `ModularForm.L _ d.f` on `𝓝 1`. -/
theorem eventuallyEq_L_at_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F =ᶠ[𝓝 (1 : ℂ)] ModularForm.L two_pos d.f :=
  Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁) (d.eqOn_L_of_isContinuationOn hF)

/-- **The Siegel–Metaplectic ↔ Tate Bridge Predicate (`MatchesTateBSD`)**:
asserts that our native automorphic datum `(r_aut, Q_aut)` coincides with Tate's scheme/Weierstrass
BSD invariants `(rank E(ℚ), Finite Ш, E.bsdQuotient)`. The predicate reads only `r_aut` and
`Q_aut`, which the fields `analyticOrderAt_eq` and `leadingCoeff_eq` determine from `E`. -/
def MatchesTateBSD : Prop :=
  d.r_aut = Module.finrank ℤ E.toAffine.Point ∧
  ∃ (_ : Finite E.sha), d.Q_aut = E.bsdQuotient

/-- **General Bridge Theorem**: for *any* elliptic curve `E/ℚ` and datum
`d : SiegelMetaplecticBSDDatum E`, matching the automorphic datum `(r_aut, Q_aut)` to Tate's
Weierstrass invariants is equivalent to `E.BirchSwinnertonDyer ∧ Finite E.sha`. The proof uses the fields `modularity`,
`analyticOrderAt_eq` and `leadingCoeff_eq` only. -/
theorem matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha :
    d.MatchesTateBSD ↔ (E.BirchSwinnertonDyer ∧ Finite E.sha) := by
  constructor
  · rintro ⟨hrank, hfin, hQ⟩
    refine ⟨⟨?_, ?_⟩, hfin⟩
    · intro F U hF h₁
      rw [analyticOrderAt_congr (d.eventuallyEq_L_at_one hF h₁), d.analyticOrderAt_eq, hrank]
    · intro _ F U hF h₁
      have hev := d.eventuallyEq_L_at_one hF h₁
      have hordNat : analyticOrderNatAt F 1 = d.r_aut := by
        rw [analyticOrderNatAt, analyticOrderAt_congr hev, d.analyticOrderAt_eq,
          ENat.toNat_natCast]
      rw [hordNat, hev.iteratedDeriv_eq d.r_aut, d.leadingCoeff_eq, hQ]
  · rintro ⟨hBSD, hfin⟩
    have : Finite E.sha := hfin
    obtain ⟨F, hF⟩ := d.exists_isContinuationOn_univ
    have hev := d.eventuallyEq_L_at_one hF (Set.mem_univ 1)
    have hrank : d.r_aut = Module.finrank ℤ E.toAffine.Point := by
      have h1 := hBSD.analyticOrderAt_eq_finrank hF (Set.mem_univ 1)
      rw [analyticOrderAt_congr hev, d.analyticOrderAt_eq] at h1
      exact Nat.cast_injective h1
    refine ⟨hrank, hfin, ?_⟩
    have hlead := hBSD.leadingCoeff_eq_bsdQuotient hF (Set.mem_univ 1)
    have hordNat : analyticOrderNatAt F 1 = d.r_aut := by
      rw [analyticOrderNatAt, analyticOrderAt_congr hev, d.analyticOrderAt_eq,
        ENat.toNat_natCast]
    rw [hordNat, hev.iteratedDeriv_eq d.r_aut, d.leadingCoeff_eq] at hlead
    exact_mod_cast hlead

/-- Matching our Siegel–Metaplectic datum to Tate's invariants implies `E.BirchSwinnertonDyer`. -/
theorem birchSwinnertonDyer_of_matchesTateBSD (hm : d.MatchesTateBSD) :
    E.BirchSwinnertonDyer :=
  (d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.mp hm).1

/-- **`MatchesTateBSD` does not depend on the datum.** Any two data on the same curve match
Tate's invariants together or not at all, because each is equivalent to
`E.BirchSwinnertonDyer ∧ Finite E.sha`. In particular the tower witness carried by a datum has
no influence on `MatchesTateBSD`. -/
theorem matchesTateBSD_iff_of_datum (d' : SiegelMetaplecticBSDDatum E) :
    d.MatchesTateBSD ↔ d'.MatchesTateBSD :=
  d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.trans
    d'.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.symm

end SiegelMetaplecticBSDDatum

/-- **Realization statement (`SiegelMetaplecticBSDRealizationConjecture`)**:
every elliptic curve `E/ℚ` has a `SiegelMetaplecticBSDDatum E`. Field by field this asserts:
modularity of `E` (a theorem of Wiles and Breuil–Conrad–Diamond–Taylor); that `L(f, s)` has
finite order `r` at `s = 1` with positive real leading coefficient; and, for `r = 0` or `r = 1`,
a rank-zero or rank-one package. For `r ≥ 2` the witness is the equation `ord = r` alone. See
"Logical status" in the module header for the respects in which the packages are weaker than
their three constructed instances. -/
def SiegelMetaplecticBSDRealizationConjecture : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Nonempty (SiegelMetaplecticBSDDatum E)

/-- **Tate-bridge statement (`SiegelMetaplecticTateEquivalenceConjecture`)**:
for every elliptic curve `E/ℚ`, there exists a `d : SiegelMetaplecticBSDDatum E` whose automorphic
rank and period-height invariant match Tate's scheme/Weierstrass BSD invariants
(`d.MatchesTateBSD`). By `matchesTateBSD_iff_of_datum` and
`matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha` this is the realization statement together
with the Birch–Swinnerton-Dyer conjecture and finiteness of `Ш` for every `E`. -/
def SiegelMetaplecticTateEquivalenceConjecture : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ d : SiegelMetaplecticBSDDatum E, d.MatchesTateBSD

/-- **Soundness of the Tate-Bridge Conjecture**: `SiegelMetaplecticTateEquivalenceConjecture`
implies `TauCeti.BirchSwinnertonDyerConjecture` (and finiteness of `Ш(E/ℚ)` for every `E/ℚ`). -/
theorem siegelMetaplecticTateEquivalence_implies_tauCetiBSD
    (h : SiegelMetaplecticTateEquivalenceConjecture) :
    TauCeti.BirchSwinnertonDyerConjecture ∧
      ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite E.sha := by
  refine ⟨fun E _ ↦ ?_, fun E _ ↦ ?_⟩
  · obtain ⟨d, hd⟩ := h E
    exact d.birchSwinnertonDyer_of_matchesTateBSD hd
  · obtain ⟨d, hd⟩ := h E
    exact (d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.mp hd).2

/-- **Two-Way Global Equivalence under `Φ`-Tower Realization**: once every `E/ℚ` admits a
`SiegelMetaplecticBSDDatum E`, our `SiegelMetaplecticTateEquivalenceConjecture` is **logically
equivalent** to Tate's `BirchSwinnertonDyerConjecture` + finiteness of `Ш(E/ℚ)`. -/
theorem siegelMetaplecticTateEquivalence_iff_of_realization
    (hreal : SiegelMetaplecticBSDRealizationConjecture) :
    SiegelMetaplecticTateEquivalenceConjecture ↔
      (TauCeti.BirchSwinnertonDyerConjecture ∧
        ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Finite E.sha) := by
  constructor
  · exact siegelMetaplecticTateEquivalence_implies_tauCetiBSD
  · rintro ⟨hBSD, hSha⟩ E _
    obtain ⟨d⟩ := hreal E
    exact ⟨d, d.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha.mpr ⟨hBSD E, hSha E⟩⟩

/-! ## Section 3: Unconditional Realizations & Proved Tate Bridges (`11a1`, `32a2`, `37a1`) -/

/-! ### 3.1 Channel 1: Conductor `11` (`11a1` / `curve11a2.baseChange ℚ`) -/

/-- Exact equality `ModularForm.L two_pos TauTrack.eta11Form 1 = Ω(11a1) / 5` (Manin `c = 1`). -/
theorem L_eta11Form_one_eq_period_div_five :
    ModularForm.L two_pos TauTrack.eta11Form 1 =
      (((curve11a2.baseChange ℚ).minimalRealPeriod / 5 : ℝ) : ℂ) := by
  have hEq : ModularForm.L two_pos TauTrack.eta11Form 1 = TauTrack.S48.Lf 1 := by
    rw [TauTrack.S48.Lf]
  rw [hEq]
  push_cast
  rw [show ((curve11a2.baseChange ℚ).minimalRealPeriod : ℂ) = 5 * TauTrack.S48.Lf 1 from
    TauTrack.Szpiro.minimalRealPeriod_E11Q_eq_five_mul_Lf_one]
  ring

/-- **Unconditional `SiegelMetaplecticBSDDatum` for `11a1` (`curve11a2.baseChange ℚ`)**. -/
noncomputable def datum11a1 : SiegelMetaplecticBSDDatum (curve11a2.baseChange ℚ) where
  N := 11
  neZero_N := inferInstance
  f := TauTrack.eta11Form
  modularity m := by
    rw [modularity_curve11a2 m]
    exact (TauTrack.newform11_spec m).symm
  r_aut := 0
  Q_aut := (curve11a2.baseChange ℚ).minimalRealPeriod / 5
  Q_aut_pos := div_pos (curve11a2.baseChange ℚ).minimalRealPeriod_pos (by norm_num)
  analyticOrderAt_eq := by
    rw [Nat.cast_zero,
      ((CuspForm.differentiable_L two_pos TauTrack.eta11Form).analyticAt 1).analyticOrderAt_eq_zero]
    exact L_eta11_one_ne_zero
  leadingCoeff_eq := by
    simp [L_eta11Form_one_eq_period_div_five]
  towerWitness := siegelMetaplecticBSD_11a1

/-- **Unconditional Level-`11` Siegel–Metaplectic ↔ Tate Bridge Master Theorem**:
1. `11a1` carries the unconditional `SiegelMetaplecticBSDDatum` `datum11a1` (with
   `siegelMetaplecticBSD_11a1` born at genus `2` in `ker Φ` and Humbert geodesic factorization);
2. Its automorphic rank matches `rank 11a1(ℚ) = 0` unconditionally (`analyticOrderAt_eq_finrank`);
3. `Ш(11a1/ℚ)[p] = 0` holds unconditionally across all 9 primes
   `{2, 3, 5, 7, 13, 17, 19, 23, 37}`;
4. Eichler's general-`D` embedding count `(3 * emb1 D + 2 * emb2 D) * |𝓞_Kˣ| = 24 * h(K)` holds
   for every negative fundamental discriminant `D < 0` with `χ_D(11) = -1`;
5. `datum11a1.MatchesTateBSD ↔ (Finite Ш(11a1/ℚ) ∧ #Ш(11a1/ℚ) = 1)`. -/
theorem tateBridge_11a1 :
    (datum11a1.r_aut = Module.finrank ℤ (curve11a2.baseChange ℚ).toAffine.Point) ∧
    (∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (curve11a2.baseChange ℚ).LFunction) F U →
      (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (curve11a2.baseChange ℚ).toAffine.Point) ∧
    (∀ {p : ℕ}, p ∈ provedShaPrimes11 →
      AddSubgroup.torsionBy (curve11a2.baseChange ℚ).sha p = ⊥) ∧
    (∀ {D : ℤ} [NeZero D.natAbs], D < 0 →
      ∀ (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))],
        chiD hD_fund (11 : ZMod D.natAbs) = -1 →
          (3 * emb1 D + 2 * emb2 D) * Nat.card (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))ˣ =
            24 * NumberField.classNumber (QuadraticAlgebra ℚ (D : ℚ) 0)) ∧
    (datum11a1.MatchesTateBSD ↔
      (Finite (curve11a2.baseChange ℚ).sha ∧
        Nat.card (curve11a2.baseChange ℚ).sha = 1)) := by
  refine ⟨TauTrack.S52.finrank_point_curve11a2.symm,
    analyticOrderAt_eq_finrank_curve11a2,
    fun hp ↦ torsionBy_sha_curve11a2_eq_bot_of_mem hp,
    fun {_} _ hD_neg hD_fund _ hχ11 ↦
      GrossHeightPrime.eichler_count_11_allD hD_neg hD_fund hχ11, ?_⟩
  rw [datum11a1.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha,
    birchSwinnertonDyer_curve11a2_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1 h2⟩, fun ⟨h2, h1⟩ ↦ ⟨fun _ ↦ h1, h2⟩⟩

/-! ### 3.2 Channel 2: Conductor `32` (`E32Q` & Tunnell's Congruent-Number Family `n ≡ 3 mod 8`) -/

instance isElliptic_E32Q : TauTrack.S56.E32Q.IsElliptic := by
  rw [← congruentCurve_one_eq_E32Q]
  infer_instance

/-- On the positive imaginary axis, `eta32FormGamma0 (i t) = η(4it)² η(8it)²` is a strictly
positive real number. -/
theorem resToImagAxis_eta32FormGamma0_pos {t : ℝ} (ht : 0 < t) :
    ((resToImagAxis eta32FormGamma0 t).re : ℂ) = resToImagAxis eta32FormGamma0 t ∧
      0 < (resToImagAxis eta32FormGamma0 t).re := by
  have h4 : (0 : ℝ) < 4 * t := by positivity
  have h8 : (0 : ℝ) < 8 * t := by positivity
  have e4 := TauTrack.eta_I_mul_re h4
  have e8 := TauTrack.eta_I_mul_re h8
  have n4 : ModularForm.eta (I * ((4 * t : ℝ) : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simpa using h4)
  have n8 : ModularForm.eta (I * ((8 * t : ℝ) : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (by simpa using h8)
  have hval : resToImagAxis eta32FormGamma0 t =
      (((ModularForm.eta (I * ((4 * t : ℝ) : ℂ))).re ^ 2 *
        (ModularForm.eta (I * ((8 * t : ℝ) : ℂ))).re ^ 2 : ℝ) : ℂ) := by
    rw [resToImagAxis_of_pos _ ht,
      show eta32FormGamma0 ⟨I * t, by simpa using ht⟩ =
        TauTrack.S54.eta32Form ⟨I * t, by simpa using ht⟩ from
        congrFun TunnellQuaternions.coe_eta32FormGamma0 _,
      TauTrack.S54.eta32Form_apply, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      e4, e8]
    show ModularForm.eta (4 * (I * t)) ^ 2 * ModularForm.eta (8 * (I * t)) ^ 2 = _
    rw [show (4 : ℂ) * (I * t) = I * ((4 * t : ℝ) : ℂ) by push_cast; ring,
        show (8 : ℂ) * (I * t) = I * ((8 * t : ℝ) : ℂ) by push_cast; ring]
  have r4 : (ModularForm.eta (I * ((4 * t : ℝ) : ℂ))).re ≠ 0 :=
    fun h ↦ n4 (by rw [← e4, h, Complex.ofReal_zero])
  have r8 : (ModularForm.eta (I * ((8 * t : ℝ) : ℂ))).re ≠ 0 :=
    fun h ↦ n8 (by rw [← e8, h, Complex.ofReal_zero])
  rw [hval, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

theorem eta32FormGamma0_ofComplex_I_mul {t : ℝ} (ht : 0 < t) :
    eta32FormGamma0 (ofComplex (I * t)) =
      (((resToImagAxis eta32FormGamma0 t).re : ℝ) : ℂ) := by
  rw [(resToImagAxis_eta32FormGamma0_pos ht).1, resToImagAxis_of_pos _ ht,
    ofComplex_apply_of_im_pos (by simpa using ht)]

/-- The central value `L(η(4z)²η(8z)², 1)` equals `2π ∫₀^∞ η(4it)²η(8it)² dt`. -/
theorem L_eta32_one_eq_two_pi_integral :
    ModularForm.L two_pos eta32FormGamma0 1 =
      ((2 * Real.pi * ∫ t in Set.Ioi (0 : ℝ),
          (resToImagAxis eta32FormGamma0 t).re : ℝ) : ℂ) := by
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, Gammaℂ_one,
    mellin, sub_self]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (0 : ℂ) •
        eta32FormGamma0 (ofComplex (I * t)) =
      ∫ t in Set.Ioi (0 : ℝ), (((resToImagAxis eta32FormGamma0 t).re : ℝ) : ℂ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Complex.cpow_zero, one_smul, eta32FormGamma0_ofComplex_I_mul ht]
  rw [hcongr, integral_complex_ofReal]
  push_cast
  field_simp

theorem integrableOn_resToImagAxis_eta32FormGamma0 :
    MeasureTheory.IntegrableOn (resToImagAxis eta32FormGamma0) (Set.Ioi 0) := by
  have h := ((CuspForm.isStrongFEPair two_pos eta32FormGamma0).hasMellin 1).1
  rw [MellinConvergent] at h
  refine h.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  simp only [ModularForm.weakFEPair_f, sub_self, Complex.cpow_zero, one_smul]
  rw [resToImagAxis_of_pos _ ht, ofComplex_apply_of_im_pos (by simpa using ht)]

/-- `L(η(4z)²η(8z)², 1)` is real (`Im = 0`). -/
theorem L_eta32_one_eq_re :
    ModularForm.L two_pos eta32FormGamma0 1 =
      (((ModularForm.L two_pos eta32FormGamma0 1).re : ℝ) : ℂ) := by
  rw [L_eta32_one_eq_two_pi_integral, Complex.ofReal_re]

/-- `L(η(4z)²η(8z)², 1)` has strictly positive real part. -/
theorem L_eta32_one_re_pos :
    0 < (ModularForm.L two_pos eta32FormGamma0 1).re := by
  rw [L_eta32_one_eq_two_pi_integral, Complex.ofReal_re]
  have hint := integrableOn_resToImagAxis_eta32FormGamma0
  have hpos : 0 < ∫ t in Set.Ioi (0 : ℝ), (resToImagAxis eta32FormGamma0 t).re := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        (resToImagAxis_eta32FormGamma0_pos ht).2.le) hint.re]
    refine lt_of_lt_of_le (by simp)
      (MeasureTheory.measure_mono (s := Set.Ioi (0 : ℝ)) fun t (ht : 0 < t) ↦
        ⟨(resToImagAxis_eta32FormGamma0_pos ht).2.ne', ht⟩)
  positivity

/-- **Unconditional `SiegelMetaplecticBSDDatum` for `32a2` (`E32Q : y² = x³ - x`)**. -/
noncomputable def datum32a2 : SiegelMetaplecticBSDDatum TauTrack.S56.E32Q where
  N := 32
  neZero_N := inferInstance
  f := eta32FormGamma0
  modularity m := by
    rw [TunnellQuaternions.qExpansion_eta32FormGamma0_coeff, TauTrack.S56.modularity_32a]
  r_aut := 0
  Q_aut := (ModularForm.L two_pos eta32FormGamma0 1).re
  Q_aut_pos := L_eta32_one_re_pos
  analyticOrderAt_eq := by
    rw [Nat.cast_zero,
      ((CuspForm.differentiable_L two_pos eta32FormGamma0).analyticAt 1).analyticOrderAt_eq_zero]
    exact L_eta32_one_ne_zero
  leadingCoeff_eq := by
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact L_eta32_one_eq_re
  towerWitness := siegelMetaplecticBSD_32a2

/-- **Unconditional Congruent-Number Bridge for `n = 3` (`congruentCurve 3` / `288a1`)**:
combines `Zeta12.Rank288`'s complete 2-descent with `TunnellWaldspurger`'s `c₃ = 2 ≠ 0` to prove
unconditionally `¬ IsCongruentNumber 3`, `rank E₃(ℚ) = 0`, and the BSD rank clause
`analyticOrderAt_eq_finrank_congruentCurve_three`. -/
theorem tateBridge_congruentCurve_three :
    (¬ IsCongruentNumber 3 ∧ Module.finrank ℤ (congruentCurve 3).toAffine.Point = 0) ∧
    (∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 3).LFunction) F U →
      (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve 3).toAffine.Point) :=
  ⟨⟨not_isCongruentNumber_three, finrank_point_congruentCurve_three⟩,
    analyticOrderAt_eq_finrank_congruentCurve_three⟩

/-- **Unconditional Level-`32` & Tunnell Congruent-Number Siegel–Metaplectic ↔ Tate Bridge**:
1. `E32Q = congruentCurve 1` carries the unconditional `SiegelMetaplecticBSDDatum` `datum32a2`
   (with `siegelMetaplecticBSD_32a2`), matching Fermat's rank-`0` descent
   `datum32a2.r_aut = rank E32Q(ℚ) = 0`, `¬ IsCongruentNumber 1`, and **Clause 1
   (`analyticOrderAt_eq_finrank_E32Q`) of Tate's BSD unconditionally**;
2. `congruentCurve 3` (`288a1`) satisfies unconditionally `¬ IsCongruentNumber 3`,
   `rank E₃(ℚ) = 0`, and its BSD rank clause (`analyticOrderAt_eq_finrank_congruentCurve_three`);
3. For every squarefree `n ≡ 3 (mod 8)`, `congruentCurve n` is unconditionally modular with entire
   `L`-function, and `L(congruentCurve n, 1) = 0 ↔ yoshidaCusp32Coeff (principalMatRed (-n)) = 0`;
4. Under `(congruentCurve n).BirchSwinnertonDyer` (or its rank clause alone), Tunnell's criterion
   bridges rational right triangles directly to the genus-`2` Yoshida coefficient and ternary
   metaplectic representation counts:
   `IsCongruentNumber n ↔ yoshidaCusp32Coeff (principalMatRed (-n)) = 0`;
5. Unconditional rank-`2` (`n = 219 = 3 · 73`, root number `+1`) witness:
   `IsCongruentNumber 219 ∧ rank E_{219}(ℚ) ≠ 0 ∧ L(E_{219}, 1) = 0`;
6. `datum32a2.MatchesTateBSD ↔ (E32Q.BirchSwinnertonDyer ∧ Finite Ш(E32Q/ℚ))`. -/
theorem tateBridge_32a2_and_tunnell :
    (datum32a2.r_aut = Module.finrank ℤ TauTrack.S56.E32Q.toAffine.Point ∧
      ¬ IsCongruentNumber 1) ∧
    (∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ TauTrack.S56.E32Q.LFunction) F U →
      (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ TauTrack.S56.E32Q.toAffine.Point) ∧
    (¬ IsCongruentNumber 3 ∧
      ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
        LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 3).LFunction) F U →
        (1 : ℂ) ∈ U →
          analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve 3).toAffine.Point) ∧
    (∀ {n : ℕ}, Squarefree n → n % 8 = 3 →
      (∃ F, LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F Set.univ) ∧
      (∀ {F : ℂ → ℂ} {U : Set ℂ},
        LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U → (1 : ℂ) ∈ U →
          (F 1 = 0 ↔ yoshidaCusp32Coeff (principalMatRed (-(n : ℤ))) = 0)) ∧
      (∀ [NeZero n], (congruentCurve n).BirchSwinnertonDyer →
        (IsCongruentNumber n ↔ yoshidaCusp32Coeff (principalMatRed (-(n : ℤ))) = 0))) ∧
    (IsCongruentNumber 219 ∧
      Module.finrank ℤ (congruentCurve 219).toAffine.Point ≠ 0 ∧
      ∀ {F : ℂ → ℂ} {U : Set ℂ},
        LSeries.IsContinuationOn ((↑) ∘ (congruentCurve 219).LFunction) F U → (1 : ℂ) ∈ U →
          F 1 = 0) ∧
    (datum32a2.MatchesTateBSD ↔
      (TauTrack.S56.E32Q.BirchSwinnertonDyer ∧ Finite TauTrack.S56.E32Q.sha)) := by
  refine ⟨⟨finrank_point_E32Q.symm, not_isCongruentNumber_one⟩,
    analyticOrderAt_eq_finrank_E32Q,
    ⟨not_isCongruentNumber_three, analyticOrderAt_eq_finrank_congruentCurve_three⟩,
    fun {n} hn_sq hn8 ↦ ⟨exists_isContinuationOn_univ_congruentCurve hn_sq hn8,
      fun hF h₁ ↦ L_congruentCurve_one_eq_zero_iff_yoshidaCusp32Coeff hn_sq hn8 hF h₁,
      fun hBSD ↦ ?_⟩,
    ⟨isCongruentNumber_219, finrank_point_congruentCurve_219_ne_zero,
      fun hF h₁ ↦ L_congruentCurve_219_one_eq_zero hF h₁⟩,
    datum32a2.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha⟩
  rw [TunnellCongruentNumber.yoshidaCusp32Coeff_eq_yoshidaCoeff32, Rat.cast_eq_zero]
  exact (tunnell_congruent_number_iff hn_sq hn8 hBSD).2

/-! ### 3.3 Channel 3: Conductor `37` (`37a1` / `curve37a1.baseChange ℚ`) -/

/-- `deriv (ModularForm.L two_pos cusp37a) 1` is real (`Im = 0`). -/
theorem deriv_L_cusp37a_one_eq_re :
    deriv (ModularForm.L two_pos cusp37a) 1 =
      (((deriv (ModularForm.L two_pos cusp37a) 1).re : ℝ) : ℂ) := by
  rw [← L_newform37_eventuallyEq_L_cusp37a.deriv_eq, Rank389.deriv_L_newform37,
    Complex.ofReal_re]

/-- **Unconditional `SiegelMetaplecticBSDDatum` for `37a1` (`curve37a1.baseChange ℚ`)**. -/
@[no_expose] noncomputable def datum37a1 : SiegelMetaplecticBSDDatum (curve37a1.baseChange ℚ) where
  N := 37
  neZero_N := inferInstance
  f := cusp37a
  modularity m := by
    rw [EichlerShimura37.modularity_E37Q m]
    rfl
  r_aut := 1
  Q_aut := (deriv (ModularForm.L two_pos cusp37a) 1).re
  Q_aut_pos := deriv_L_cusp37a_one_re_pos
  analyticOrderAt_eq := by
    simpa using analyticOrderAt_L_cusp37a
  leadingCoeff_eq := by
    rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one]
    exact deriv_L_cusp37a_one_eq_re
  towerWitness := siegelMetaplecticBSD_37a1

/-- **Unconditional Level-`37` (`37a1`) Siegel–Metaplectic ↔ Tate Bridge Master Theorem**:
1. `37a1` (`curve37a1.baseChange ℚ`) carries the unconditional rank-`1` datum `datum37a1` (with
   `siegelMetaplecticBSD_37a1`, universal all-`D` untwisted orbital Böcherer vanishing, twisted
   `Cl(-15)` / `Cl(-23)` non-vanishing, and equi-diagonal Humbert geodesic factorization);
2. Its automorphic rank matches `rank 37a1(ℚ) = 1` unconditionally (`analyticOrderAt_eq_finrank`);
3. `Ш(37a1/ℚ)[2] = 0` holds unconditionally (`sha_torsionBy_two_curve37a1`);
4. `datum37a1.MatchesTateBSD ↔ (Finite Ш(37a1/ℚ) ∧ L'(cusp37a, 1) = Ω · Reg · #Ш)`. -/
theorem tateBridge_37a1 :
    (datum37a1.r_aut = Module.finrank ℤ (curve37a1.baseChange ℚ).toAffine.Point) ∧
    (∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (curve37a1.baseChange ℚ).LFunction) F U →
      (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (curve37a1.baseChange ℚ).toAffine.Point) ∧
    (AddSubgroup.torsionBy (curve37a1.baseChange ℚ).sha 2 = ⊥) ∧
    (∀ {D : ℤ}, D < 0 →
      ∑ T ∈ reducedEvenForms D, yoshidaCoeff37a T / (autSL2Card T : ℚ) = 0) ∧
    (datum37a1.MatchesTateBSD ↔
      (Finite (curve37a1.baseChange ℚ).sha ∧
        deriv (ModularForm.L two_pos cusp37a) 1 =
          (((curve37a1.baseChange ℚ).minimalRealPeriod *
            (curve37a1.baseChange ℚ).toAffine.regulator *
            Nat.card (curve37a1.baseChange ℚ).sha : ℝ) : ℂ))) := by
  refine ⟨TauTrack.S51.finrank_point_curve37a1.symm,
    EichlerShimura37.analyticOrderAt_eq_finrank_E37Q,
    sha_torsionBy_two_curve37a1,
    fun hD ↦ orbitalBochererSum37a_eq_zero hD, ?_⟩
  rw [datum37a1.matchesTateBSD_iff_birchSwinnertonDyer_and_finite_sha,
    birchSwinnertonDyer_E37Q_iff, L_newform37_eventuallyEq_L_cusp37a.deriv_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1 h2⟩, fun ⟨h2, h1⟩ ↦ ⟨fun _ ↦ h1, h2⟩⟩

end TauTrack.GrossZagier.SiegelMetaplecticBSD
