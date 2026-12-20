module

public import TauTrack.Szpiro.RealPeriodLattice
public import TauTrack.Szpiro.X0ElevenParametrization
public import TauTrack.BSDLadder.RankClause
public import TauCeti.AlgebraicGeometry.EllipticCurve.GlobalMinimalModel

/-!
# Manin's input for 11a1

**Theorem.** The real period of the minimal model `y² + y = x³ − x² − 10x − 20` of 11a1 is the
real period `10πκ` of the lattice `2πi·Λ_f` of `2πi f(z) dz`, `f = η(z)²η(11z)²`,
`κ = Im ∫₀^{i∞} f(z) dz` (`maninLattice_E11Q`). So `Ω = 5·L(f, 1)`
(`minimalRealPeriod_E11Q_eq_five_mul_Lf_one`), and the Birch–Swinnerton-Dyer statement for 11a1
follows from modularity and `Ш` trivial (`birchSwinnertonDyer_11a1_of_two`), or from the trace
input and `Ш[p] = 0` (`birchSwinnertonDyer_11a1_of_traces_sha`).

## The argument

* `modularParametrization11`: the period lattice of 11a1 is `2πi·Λ_f`, which is S51's
  `omegaLattice11` (`mem_periodLattice_E11C_iff`).
* `realPeriod_baseChange_eq` (`Szpiro/RealPeriodLattice.lean`): for `Δ < 0` the real period is the
  least positive real point of the period lattice; here `Δ = −11⁵` and that point is `10πκ`
  (S51's `isRealPeriod_omegaLattice11`).
* The equation is globally minimal (`Δ = −11⁵` and `c₄ = 496` are coprime), so it computes
  TauCeti's `minimalRealPeriod` (`isGlobalMinimal_E11Q`, `minimalRealPeriod_E11Q`).

## Classical links

* Manin's constant of 11a1 is `1` (Manin 1972; Edixhoven 1991; Cremona's tables), here in the form
  S51 asked for: the real period, not only the lattice.
* `Ω(11a1) = 5·L(f, 1) = 1.2692…`: the BSD quotient `#Ш·∏c_p·Ω/#E(ℚ)² = 1·5·Ω/25` equals
  `L(E, 1)` (Birch–Swinnerton-Dyer 1965, Cremona).

## References

* Yu. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR 36
  (1972).
* B. Edixhoven, *On the Manin constants of modular elliptic curves*, Arithmetic Algebraic Geometry
  (Texel, 1989), Progr. Math. 89 (1991).
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., 1997.
-/

@[expose] public section

open Complex TauCeti TauCeti.WorkedExamples TauTrack.Manin TauTrack.S48 TauTrack.S51
open scoped Real Pointwise

namespace TauTrack.Szpiro

/-- The period lattice of 11a1 is S51's lattice `2πi·Λ_f`. -/
theorem mem_periodLattice_E11C_iff {z : ℂ} : z ∈ E11C.periodLattice ↔ z ∈ omegaLattice11 := by
  rw [show E11C.periodLattice = _ from modularParametrization11,
    Submodule.mem_smul_pointwise_iff_exists, mem_omegaLattice11_iff,
    ← periodLatticeℤ_toAddSubgroup]
  rfl

theorem Δ_E11Q : E11Q.Δ = -11 ^ 5 := by
  simp [E11Q, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_curve11a2]
  norm_num

/-- **The real period of 11a1 is `10πκ`**, `κ = Im ∫₀^{i∞} f(z) dz`. -/
theorem realPeriod_E11Q : (E11Q.baseChange ℝ).realPeriod = 10 * π * κ := by
  obtain ⟨hpos, hmem, hreal⟩ := isRealPeriod_omegaLattice11
  refine RealPeriod.realPeriod_baseChange_eq E11Q (by rw [Δ_E11Q]; norm_num) hpos
    (mem_periodLattice_E11C_iff.mpr hmem) fun z hz ↦ hreal z (mem_periodLattice_E11C_iff.mp hz)

/-- `y² + y = x³ − x² − 10x − 20` is globally minimal: `Δ = −11⁵` and `c₄ = 496` are coprime. -/
theorem isGlobalMinimal_E11Q : WeierstrassCurve.IsGlobalMinimal ℤ E11Q := by
  refine WeierstrassCurve.isGlobalMinimal_baseChange_of_isCoprime (O := ℤ) curve11a2 ?_
  rw [Δ_curve11a2, c₄_curve11a2, Int.isCoprime_iff_gcd_eq_one]
  norm_num

theorem minimalRealPeriod_E11Q : E11Q.minimalRealPeriod = (E11Q.baseChange ℝ).realPeriod :=
  isGlobalMinimal_E11Q.minimalRealPeriod_eq

/-- **Manin's input for 11a1** (S51 `maninLattice`): the real period of the minimal model is the
real period of the lattice `2πi·Λ_f`. -/
theorem maninLattice_E11Q : IsRealPeriod omegaLattice11 E11Q.minimalRealPeriod := by
  rw [minimalRealPeriod_E11Q, realPeriod_E11Q]
  exact isRealPeriod_omegaLattice11

/-- **`Ω(11a1) = 5·L(f, 1)`**, S48's `maninConstant` equation. -/
theorem minimalRealPeriod_E11Q_eq_five_mul_Lf_one : (E11Q.minimalRealPeriod : ℂ) = 5 * Lf 1 :=
  realPeriod_eq_five_mul_Lf_one maninLattice_E11Q

/-- **The two inputs** left for BSD at 11a1: modularity and `Ш` trivial. -/
structure BSDInputs11Two : Prop where
  /-- **Modularity**: the Dirichlet coefficients of `L(E, s)` are those of `η(z)²η(11z)²`. -/
  modularity : ∀ n : ℕ, E11Q.LFunction n = newform11 n
  /-- **The Shafarevich–Tate group is trivial.** -/
  sha : Nat.card E11Q.sha = 1

theorem BSDInputs11Two.toBSDInputs11Three (h : BSDInputs11Two) : S52.BSDInputs11Three :=
  ⟨h.modularity, maninLattice_E11Q, h.sha⟩

/-- **BSD for 11a1 from modularity and `Ш` trivial.** -/
theorem birchSwinnertonDyer_11a1_of_two (h : BSDInputs11Two) : E11Q.BirchSwinnertonDyer :=
  S52.birchSwinnertonDyer_11a1_of_three h.toBSDInputs11Three

/-- **BSD for 11a1 from the trace input and `Ш[p] = 0`**: lane D's
`birchSwinnertonDyer_11a1_of_traces` with Manin's input discharged. -/
theorem birchSwinnertonDyer_11a1_of_traces_sha
    (htr : ∀ (p : ℕ) [Fact p.Prime], p ≠ 11 →
      (curve11a2.map (Int.castRingHom (ZMod p))).frobeniusTrace = newform11 p)
    (hsha : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy E11Q.sha p = ⊥) :
    E11Q.BirchSwinnertonDyer :=
  BSDLadder.birchSwinnertonDyer_11a1_of_traces htr maninLattice_E11Q hsha

end TauTrack.Szpiro
