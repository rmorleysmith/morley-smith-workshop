module

public import TauTrack.RankTwoTwist.TwistRule
public import TauTrack.RankTwoTwist.PairRule
public import TauTrack.BSDLadder.Velu11
public import TauTrack.Szpiro.EichlerShimura11
public import TauTrack.Corners.Twists.Rule
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Isogeny
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.WorkedExamples
import all TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import all TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import all TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauTrack.BSDLadder.Velu11
import all TauTrack.Corners.Twists.Rule
import all TauTrack.GrossPrime.PrimeD
import all TauTrack.Kolyvagin.SelmerAwayClass
import all TauTrack.LevelEleven.CuspForm
import all TauTrack.RankinSelberg.EisensteinBound
import all TauTrack.S73.ThreeSquaresMod8
import all TauTrack.ShimuraKohnen.ThetaKernel
import all TauTrack.Siegel.SiegelPhiN
import all TauTrack.Szpiro.SelmerDual11

/-!
# The twist of `11a3` by `χ₋₃`, at the hexagonal corner: the curve and its coefficients

`E₉₉ : y² − 3y = x³ + 3x² − 9` (`curve99`), of discriminant `−3⁶ · 11` and conductor `99`, is
TauCeti's integral quadratic twist of `curve11a3` (Cremona's 11a3, `y² + y = x³ − x²`) by
`(t, n) = (1, 1)`, `t² − 4n = −3`: the twist by the character of `ℚ(√−3)`, the field of the
corner `ρ`. It is good outside `{3, 11}`, multiplicative at 11 and additive at 3.

* `twist_curve99`: `curve11a3.quadraticTwistOf 1 1 = curve99`.
* `LFunction_curve99`: **`aₙ(E₉₉) = (n/3) aₙ(11a3)`** for every `n` (`RankTwoTwist.TwistRule`).
* `modularity11a3`: `aₙ(11a3) = aₙ(f₁₁)`, from Vélu's 5-isogeny `11a3 → 11a1`
  (`BSDLadder.Velu11.phi11`, TauCeti's `Isogeny.LFunction_eq`) and Eichler–Shimura for 11a1
  (`Szpiro.EichlerShimura.modularity_E11Q`).
* `hcoeff_curve99`: **`aₙ(E₉₉) = χ₋₃(n) aₙ(f₁₁)`**, in the form of the rank-zero rule.

Classical links (recalled): J. Vélu (1971); M. Eichler (1954), G. Shimura (1958).
-/

@[expose] public section

open WeierstrassCurve TauCeti TauCeti.Multiquadratic ModularForm UpperHalfPlane
open TauCeti.WorkedExamples (curve11a2 curve11a3 Δ_curve11a3)
open TauTrack.S75.TwistFricke (chiD)

namespace TauTrack.Corners.Twists.Twist99

open TauTrack.RankTwoTwist.Rule

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **The curve `E₉₉ = 11a3 ⊗ χ₋₃`**: `y² − 3y = x³ + 3x² − 9`. -/
abbrev curve99 : WeierstrassCurve ℤ := ⟨0, 3, -3, 0, -9⟩

/-- `E₉₉` over `ℚ`. -/
abbrev E99 : WeierstrassCurve ℚ := curve99.baseChange ℚ

theorem Δ_curve99 : curve99.Δ = -8019 := by
  simp [Δ, b₂, b₄, b₆, b₈]

theorem Δ_curve99_eq : curve99.Δ = -((11 : ℤ) ^ 1 * (3 : ℤ) ^ 6) := by
  rw [Δ_curve99]
  norm_num

theorem c₄_curve99 : curve99.c₄ = 144 := by
  simp [c₄, b₂, b₄]

/-- `E₉₉` is elliptic over every commutative `ℚ`-algebra. -/
instance instIsEllipticBaseChangeCurve99 {R : Type*} [CommRing R] [Algebra ℚ R] :
    (curve99.baseChange R).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve99, map_neg, map_ofNat,
    ← map_ofNat (algebraMap ℚ R), ← map_neg]
  exact (IsUnit.mk0 (-8019 : ℚ) (by norm_num)).map _

/-- The identity change of variables. -/
def varId : VariableChange ℤ := ⟨1, 0, 0, 0⟩

/-- **`E₉₉` is the twist of `11a3` by `t² − 4n = −3`.** -/
theorem twist_curve99 : varId • curve11a3.quadraticTwistOf 1 1 = curve99 := by
  ext <;> simp [varId, quadraticTwistOf, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

instance prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The traces modulo 2: `a₂(E₉₉) = 2 = χ₋₃(2) a₂(11a3)`. -/
theorem frobeniusTrace_two :
    (curve99.map (Int.castRingHom (ZMod 2))).frobeniusTrace =
      TauTrack.GrossPrime.eulerChi 3 2 *
        (curve11a3.map (Int.castRingHom (ZMod 2))).frobeniusTrace := by
  rw [frobeniusTrace_map_eq_card, frobeniusTrace_map_eq_card]
  decide +kernel

/-- **`aₙ(E₉₉) = (n/3) aₙ(11a3)`** for every `n`. -/
theorem LFunction_curve99 (m : ℕ) :
    E99.LFunction m = TauTrack.GrossPrime.eulerChi 3 m * (curve11a3.baseChange ℚ).LFunction m :=
  LFunction_twist (N := 11) (q := 3) (by norm_num) (by norm_num) (by norm_num) varId (t := 1)
    (n := 1) (by norm_num) twist_curve99
    (forall_not_dvd_of_eq_one (a := 1) (by norm_num) (Or.inr (by rw [Δ_curve11a3]; norm_num)))
    (forall_not_dvd_of_eq_two (a := 1) (b := 6) (by norm_num) (by norm_num)
      (Or.inr (by rw [Δ_curve99_eq]; norm_num)))
    (by rw [Δ_curve11a3]; norm_num) (by rw [Δ_curve11a3]; norm_num)
    (by rw [Δ_curve99]; norm_num) (by rw [Δ_curve99]; norm_num)
    (by rw [Δ_curve99]; norm_num) (by rw [c₄_curve99]; norm_num) (by rw [Δ_curve99]; norm_num)
    frobeniusTrace_two m

/-- **`aₙ(11a3) = aₙ(f₁₁)`**: Vélu's isogeny `11a3 → 11a1` and Eichler–Shimura for 11a1. -/
theorem modularity11a3 (n : ℕ) :
    ((curve11a3.baseChange ℚ).LFunction n : ℂ) = (qExpansion 1 TauTrack.eta11Form).coeff n := by
  rw [TauTrack.BSDLadder.Velu11.phi11.LFunction_eq, TauTrack.newform11_spec]
  exact_mod_cast TauTrack.Szpiro.EichlerShimura.modularity_E11Q n

/-- **`aₙ(E₉₉) = χ₋₃(n) aₙ(f₁₁)`**, with `χ₋₃` the character of the corner `ρ`. -/
theorem hcoeff_curve99 (n : ℕ) :
    (E99.LFunction n : ℂ) = chiD Corner.rho.fund n * (qExpansion 1 TauTrack.eta11Form).coeff n :=
  hcoeff_of_twist (q := 3) (by norm_num) (D := Corner.rho.D) rfl Corner.rho.fund modularity11a3
    LFunction_curve99 n

end TauTrack.Corners.Twists.Twist99
