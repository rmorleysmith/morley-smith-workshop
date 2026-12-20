module

public import TauTrack.MassFormula.ResidueAlgebra
public import TauTrack.GrossZagier.QuadFieldConj
public import TauCeti.NumberTheory.QuadraticOrder.Field
import all Mathlib.Algebra.QuadraticAlgebra.Defs
import all Mathlib.Algebra.Ring.Subring.Defs
import all Mathlib.Tactic.Linarith.Frontend
import all Mathlib.Util.AtomM.Recurse
import all TauCeti.Algebra.Module.Primitive.Basic
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import all TauCeti.NumberTheory.BinaryQuadraticForm.Content
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.NumberField.Global.Orders.Basic
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauCeti.RingTheory.MvPowerSeries.Primitive.Basic
import all TauCeti.RingTheory.PowerSeries.Primitive
import all TauTrack.GrossZagier.QuadFieldConj
import all TauTrack.MassFormula.ClassList
import all TauTrack.MassFormula.Completeness
import all TauTrack.MassFormula.ResidueAlgebra
import all TauTrack.S54.Gauss32
import all TauTrack.Siegel.PlusSpaceLevelFour
import TauCeti.Algebra.Polynomial.Lifts
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticAlgebra.Square
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.RealClosure.Complexification
import TauCeti.FieldTheory.RealClosure.OrderExtension
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Subring.Basic
import TauCeti.RingTheory.Subring.Torsion
import TauCeti.RingTheory.Valuation.Pair

/-!
# Optimal embeddings and saturation in a definite quaternion order

Let `B = ℍ[ℚ, c₁, 0, c₃]` (`c₁, c₃ < 0`) be a definite quaternion algebra over `ℚ` and `O ⊆ B` an
order with integral norms (`MassFormula.Residue.IntOrder O`).

* `elemDisc x = trd(x)² − 4 nrd(x)`: the discriminant of `ℤ[x]`, strictly negative off `ℤ`.
* `IsPrimitive O x`: no integer `k > 1` and `a : ℤ` satisfy `(x − a)/k ∈ O`.
* `elemConductor O x`: the largest `f ≥ 1` with `(x − a)/f ∈ O` for some `a : ℤ`. The set of such
  divisors is closed under `lcm` (`dvd_elemConductor_iff`), `f² ∣ elemDisc x`, and
  `optDisc O x = elemDisc x / f²` is a negative discriminant (`optDisc_mod_four`).
* `sat_eq_adjoin` / `disc_eq_conductor_sq_mul`: for `x ∈ O \ ℤ`, the saturated order
  `ℚ(x) ∩ O` is `ℤ[y]` for the primitive generator `y = (x − a)/f`, and
  `elemDisc x = f² · elemDisc y`.
* `IsOptimalEmb O d hd φ` / `OptEmb O d hd`: a `ℚ`-algebra embedding `φ : ℚ(√d) →ₐ[ℚ] B` with
  `φ⁻¹(O) = O_d` (`TauCeti.QuadraticOrder.toSubalgebra d hd`).
* `optEmbEquivPrimitive`: `OptEmb O d hd` is in bijection with primitive elements of `O` of trace
  `d` and norm `(d² − d)/4`. When `d` is fundamental, every embedding of `O_d` is automatically
  optimal (`isOptimalEmb_of_isFundamentalDiscr`).
* `traceNormEquivSigmaOptEmb`: **for `m ≥ 1` and `s² < 4m`, the elements of `O` of trace `s` and
  norm `m` are in bijection with pairs `(f, φ)` where `f² ∣ (4m − s²)` gives a discriminant
  `d = (s² − 4m)/f²` and `φ ∈ OptEmb O d hd`.**

Classical (recalled): M. Eichler (1955), *Zur Zahlentheorie der Quaternionen-Algebren*;
M.-F. Vignéras (1980), ch. III §5; J. Voight, *Quaternion Algebras* (2021), ch. 30. No novelty is
claimed.
-/

@[expose] public section

open Quaternion

namespace TauTrack.Corners.Embeddings

open TauTrack.GrossZagier (nrd)
open TauTrack.GrossZagier.QuadFieldConj (algHomOfSq not_isSquare_rat_of_neg)
open TauTrack.MassFormula.Residue (IntOrder nrdZ trdZ)
open TauTrack.TernarySplit (qnrd)
open TauCeti.QuadraticOrder

variable {c₁ c₃ : ℚ}

/-! ## Basic arithmetic of `IntOrder` -/

section IntOrderHelpers

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]} (hO : IntOrder O)

/-- The discriminant `trd(x)² − 4 nrd(x)` of an element `x ∈ O`. -/
noncomputable def elemDisc (x : O) : ℤ := trdZ x ^ 2 - 4 * nrdZ x

/-- `4 nrd(x) − trd(x)² = nrd(2x − trd(x))` in `B`. -/
theorem nrd_two_mul_sub_trd (x : ℍ[ℚ, c₁, 0, c₃]) :
    nrd ((2 : ℚ) • x - ((2 * x.re : ℚ) : ℍ[ℚ, c₁, 0, c₃])) = 4 * nrd x - (2 * x.re) ^ 2 := by
  have h : (2 : ℚ) • x - ((2 * x.re : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = ⟨0, 2 * x.imI, 2 * x.imJ, 2 * x.imK⟩ := by
    ext
    · simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_coe,
        smul_eq_mul, sub_self]
    · simp only [QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imI_coe,
        smul_eq_mul, sub_zero]
    · simp only [QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imJ_coe,
        smul_eq_mul, sub_zero]
    · simp only [QuaternionAlgebra.imK_sub, QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_coe,
        smul_eq_mul, sub_zero]
  rw [h]
  simp [nrd]
  ring

/-- For `x ∈ O`, `(2x − trdZ x)² = elemDisc x` in `B`. -/
theorem two_mul_sub_trdZ_sq (hO : IntOrder O) (x : O) :
    let δ : ℍ[ℚ, c₁, 0, c₃] := (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ x : ℚ) : ℍ[ℚ, c₁, 0, c₃])
    δ * δ = ((elemDisc x : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  intro δ
  have htr : 2 * (x : ℍ[ℚ, c₁, 0, c₃]).re = (trdZ x : ℚ) := (hO.trdZ_cast x).symm
  have hnr : nrd (x : ℍ[ℚ, c₁, 0, c₃]) = (nrdZ x : ℚ) := (hO.nrdZ_cast x).symm
  have hre : δ.re = 0 := by
    simp [δ]
    linarith
  have hδnrd : nrd δ = -((elemDisc x : ℚ)) := by
    have h1 := nrd_two_mul_sub_trd (x : ℍ[ℚ, c₁, 0, c₃])
    rw [htr, hnr] at h1
    rw [show δ = (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ x : ℚ) : ℍ[ℚ, c₁, 0, c₃]) from rfl, h1]
    simp [elemDisc]
  rw [TauTrack.GrossZagier.mul_self_eq, hre, hδnrd]
  ext <;> simp

/-- In a definite algebra, `elemDisc x ≤ 0`, with `elemDisc x = 0` iff `x` is rational (an integer). -/
theorem elemDisc_nonpos (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (hO : IntOrder O) (x : O) :
    elemDisc x ≤ 0 := by
  have htr : 2 * (x : ℍ[ℚ, c₁, 0, c₃]).re = (trdZ x : ℚ) := (hO.trdZ_cast x).symm
  have hnr : nrd (x : ℍ[ℚ, c₁, 0, c₃]) = (nrdZ x : ℚ) := (hO.nrdZ_cast x).symm
  have h1 := nrd_two_mul_sub_trd (x : ℍ[ℚ, c₁, 0, c₃])
  have hnn : 0 ≤ nrd ((2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((2 * (x : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) :
      ℍ[ℚ, c₁, 0, c₃])) :=
    TauTrack.GrossZagier.QuaternionBrandtSystem.nrd_nonneg_of_neg hc₁ hc₃ _
  rw [h1, htr, hnr] at hnn
  have : ((elemDisc x : ℤ) : ℚ) ≤ 0 := by
    simp only [elemDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
    linarith
  exact_mod_cast this

/-- `elemDisc x = 0` iff `x` lies in `ℚ` (i.e. `x = x.re`). -/
theorem elemDisc_eq_zero_iff (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (hO : IntOrder O) (x : O) :
    elemDisc x = 0 ↔ ∃ a : ℤ, (x : ℍ[ℚ, c₁, 0, c₃]) = ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
  have htr : 2 * (x : ℍ[ℚ, c₁, 0, c₃]).re = (trdZ x : ℚ) := (hO.trdZ_cast x).symm
  have hnr : nrd (x : ℍ[ℚ, c₁, 0, c₃]) = (nrdZ x : ℚ) := (hO.nrdZ_cast x).symm
  constructor
  · intro h0
    have hδ0 : nrd ((2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((2 * (x : ℍ[ℚ, c₁, 0, c₃]).re : ℚ) :
        ℍ[ℚ, c₁, 0, c₃])) = 0 := by
      rw [nrd_two_mul_sub_trd, htr, hnr]
      have h0q : ((elemDisc x : ℤ) : ℚ) = 0 := by exact_mod_cast h0
      simp only [elemDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at h0q
      linarith
    have hδ := (TauTrack.GrossZagier.QuaternionBrandtSystem.nrd_eq_zero_iff_of_neg hc₁ hc₃ _).mp hδ0
    have h2tr : Even (trdZ x) := by
      have : trdZ x ^ 2 = 4 * nrdZ x := by unfold elemDisc at h0; linarith
      have h2 : (2 : ℤ) ∣ trdZ x ^ 2 := ⟨2 * nrdZ x, by linarith⟩
      exact even_iff_two_dvd.mpr (Int.prime_two.dvd_of_dvd_pow h2)
    obtain ⟨a, ha⟩ := h2tr
    refine ⟨a, ?_⟩
    have hre : (x : ℍ[ℚ, c₁, 0, c₃]).re = (a : ℚ) := by
      have haq : (trdZ x : ℚ) = 2 * (a : ℚ) := by exact_mod_cast (show trdZ x = 2 * a by omega)
      linarith
    have hi := congrArg QuaternionAlgebra.imI hδ
    have hj := congrArg QuaternionAlgebra.imJ hδ
    have hk := congrArg QuaternionAlgebra.imK hδ
    simp only [QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imI_coe,
      QuaternionAlgebra.imI_zero, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imJ_coe, QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_coe, QuaternionAlgebra.imK_zero,
      sub_zero, smul_eq_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hi hj hk
    ext <;> simp [hre, hi, hj, hk]
  · rintro ⟨a, ha⟩
    have htr' : trdZ x = 2 * a := by
      have : (trdZ x : ℚ) = ((2 * a : ℤ) : ℚ) := by rw [← htr, ha]; simp
      exact_mod_cast this
    have hnr' : nrdZ x = a ^ 2 := by
      have : (nrdZ x : ℚ) = ((a ^ 2 : ℤ) : ℚ) := by rw [← hnr, ha]; simp [nrd]
      exact_mod_cast this
    simp [elemDisc, htr', hnr']
    ring

/-- Any rational scalar in an `IntOrder` is an integer. -/
theorem rat_mem_intOrder_iff (hO : IntOrder O) (r : ℚ) :
    ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ O ↔ ∃ a : ℤ, r = a := by
  constructor
  · intro hr
    let x : O := ⟨(r : ℍ[ℚ, c₁, 0, c₃]), hr⟩
    have h2r : (trdZ x : ℚ) = 2 * r := by
      have := hO.trdZ_cast x
      simpa [x] using this
    have hr2 : (nrdZ x : ℚ) = r ^ 2 := by
      have := hO.nrdZ_cast x
      simpa [x, qnrd] using this
    have hsq : trdZ x ^ 2 = 4 * nrdZ x := by
      have : ((trdZ x ^ 2 : ℤ) : ℚ) = ((4 * nrdZ x : ℤ) : ℚ) := by
        push_cast
        rw [h2r, hr2]
        ring
      exact_mod_cast this
    have hev : (2 : ℤ) ∣ trdZ x :=
      Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * nrdZ x, by linarith⟩
    obtain ⟨a, ha⟩ := hev
    refine ⟨a, ?_⟩
    have haq : (trdZ x : ℚ) = 2 * (a : ℚ) := by exact_mod_cast ha
    linarith
  · rintro ⟨a, rfl⟩
    have heq : (((a : ℤ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) = (a : ℍ[ℚ, c₁, 0, c₃]) := by ext <;> simp
    rw [heq]
    exact intCast_mem O a

/-- `elemDisc x ≡ 0 or 1 (mod 4)` for every `x ∈ O`. -/
theorem elemDisc_mod_four (x : O) : elemDisc x % 4 = 0 ∨ elemDisc x % 4 = 1 := by
  unfold elemDisc
  rcases Int.emod_two_eq_zero_or_one (trdZ x) with h | h
  · left
    obtain ⟨k, hk⟩ : ∃ k, trdZ x = 2 * k := ⟨trdZ x / 2, by omega⟩
    rw [hk]
    have : (2 * k) ^ 2 - 4 * nrdZ x = 4 * (k ^ 2 - nrdZ x) := by ring
    omega
  · right
    obtain ⟨k, hk⟩ : ∃ k, trdZ x = 2 * k + 1 := ⟨trdZ x / 2, by omega⟩
    rw [hk]
    have : (2 * k + 1) ^ 2 - 4 * nrdZ x = 4 * (k ^ 2 + k - nrdZ x) + 1 := by ring
    omega

/-- `trdZ (x + a) = trdZ x + 2 a` for `a : ℤ`. -/
theorem trdZ_add_intCast (hO : IntOrder O) (x : O) (a : ℤ) :
    trdZ (x + (a : O)) = trdZ x + 2 * a := by
  have : ((trdZ (x + (a : O)) : ℤ) : ℚ) = ((trdZ x + 2 * a : ℤ) : ℚ) := by
    push_cast
    rw [hO.trdZ_cast, hO.trdZ_cast, Subring.coe_add, MassFormula.Residue.coe_intCast]
    simp
    ring
  exact_mod_cast this

/-- `nrdZ (x + a) = nrdZ x + a * trdZ x + a²` for `a : ℤ`. -/
theorem nrdZ_add_intCast (hO : IntOrder O) (x : O) (a : ℤ) :
    nrdZ (x + (a : O)) = nrdZ x + a * trdZ x + a ^ 2 := by
  have : ((nrdZ (x + (a : O)) : ℤ) : ℚ) = ((nrdZ x + a * trdZ x + a ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hO.nrdZ_cast, hO.nrdZ_cast, hO.trdZ_cast, Subring.coe_add, MassFormula.Residue.coe_intCast]
    simp [qnrd]
    ring
  exact_mod_cast this

/-- Shifting by an integer preserves `elemDisc`. -/
theorem elemDisc_add_intCast (hO : IntOrder O) (x : O) (a : ℤ) :
    elemDisc (x + (a : O)) = elemDisc x := by
  simp only [elemDisc, trdZ_add_intCast hO, nrdZ_add_intCast hO]
  ring

/-- `nrdZ (k • y) = k² * nrdZ y` for `k : ℤ`. -/
theorem nrdZ_zsmul (hO : IntOrder O) (k : ℤ) (y : O) :
    nrdZ (k • y) = k ^ 2 * nrdZ y := by
  have : ((nrdZ (k • y) : ℤ) : ℚ) = ((k ^ 2 * nrdZ y : ℤ) : ℚ) := by
    push_cast
    rw [hO.nrdZ_cast, hO.nrdZ_cast, AddSubgroupClass.coe_zsmul]
    have h1 : (k • (y : ℍ[ℚ, c₁, 0, c₃])) = ((k : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃])) := by
      ext <;> simp
    rw [h1, TauTrack.TernarySplit.qnrd_smul]
  exact_mod_cast this

/-- `trdZ (k • y) = k * trdZ y` for `k : ℤ`. -/
theorem trdZ_zsmul (hO : IntOrder O) (k : ℤ) (y : O) :
    trdZ (k • y) = k * trdZ y := by
  rw [zsmul_eq_mul]
  exact hO.trdZ_intCast_mul k y

/-- `elemDisc (a + k • y) = k² * elemDisc y`. -/
theorem elemDisc_eq_mul_sq (hO : IntOrder O) {x y : O} {a k : ℤ}
    (h : x - (a : O) = k • y) : elemDisc x = k ^ 2 * elemDisc y := by
  have hx : x = k • y + (a : O) := eq_add_of_sub_eq h
  rw [hx, elemDisc_add_intCast hO, elemDisc, trdZ_zsmul hO, nrdZ_zsmul hO, elemDisc]
  ring

/-- If `x - a = k • y` in `O`, then `2 x - trdZ x = k • (2 y - trdZ y)` in `B`. -/
theorem two_mul_sub_trdZ_of_sub_eq_zsmul (hO : IntOrder O) {x y : O} {a k : ℤ}
    (h : x - (a : O) = k • y) :
    (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ x : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
      (k : ℚ) • ((2 : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) - ((trdZ y : ℚ) : ℍ[ℚ, c₁, 0, c₃])) := by
  have hx : x = k • y + (a : O) := eq_add_of_sub_eq h
  have htr : trdZ x = k * trdZ y + 2 * a := by
    rw [hx, trdZ_add_intCast hO, trdZ_zsmul hO]
  have hcoe : (x : ℍ[ℚ, c₁, 0, c₃]) = (k : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) +
      ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
    rw [hx, Subring.coe_add, AddSubgroupClass.coe_zsmul, MassFormula.Residue.coe_intCast]
    ext <;> simp
  rw [hcoe, htr]
  ext
  · simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.re_smul, QuaternionAlgebra.re_add,
      QuaternionAlgebra.re_coe, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  · simp only [QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imI_coe, smul_eq_mul, add_zero, sub_zero]
    ring
  · simp only [QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imJ_add,
      QuaternionAlgebra.imJ_coe, smul_eq_mul, add_zero, sub_zero]
    ring
  · simp only [QuaternionAlgebra.imK_sub, QuaternionAlgebra.imK_smul, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.imK_coe, smul_eq_mul, add_zero, sub_zero]
    ring

end IntOrderHelpers

/-! ## Primitivity, conductors, and saturation -/

section Saturation

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- **A divisor of `x` modulo `ℤ` in `O`**: `k > 0` and `(x − a)/k ∈ O` for some `a : ℤ`. -/
def IsElemDiv (O : Subring ℍ[ℚ, c₁, 0, c₃]) (x : O) (k : ℕ) : Prop :=
  0 < k ∧ ∃ (a : ℤ) (y : O), x - (a : O) = (k : ℤ) • y

/-- **Primitive element of `O` modulo `ℤ`**: no `k > 1` divides `x − a` in `O`. -/
def IsPrimitive (O : Subring ℍ[ℚ, c₁, 0, c₃]) (x : O) : Prop :=
  ∀ k : ℕ, IsElemDiv O x k → k = 1

theorem isElemDiv_one (x : O) : IsElemDiv O x 1 :=
  ⟨Nat.one_pos, 0, x, by simp⟩

theorem isElemDiv_of_dvd {x : O} {k d : ℕ} (hd : 0 < d) (hdk : d ∣ k) (hk : IsElemDiv O x k) :
    IsElemDiv O x d := by
  obtain ⟨_, a, y, hxy⟩ := hk
  obtain ⟨q, rfl⟩ := hdk
  refine ⟨hd, a, (q : ℤ) • y, ?_⟩
  rw [hxy, Nat.cast_mul, mul_smul]

/-- **Closure under `lcm`**: if `k₁` and `k₂` divide `x` mod `ℤ` in `O`, so does `lcm k₁ k₂`. -/
theorem isElemDiv_lcm {x : O} {k₁ k₂ : ℕ} (h₁ : IsElemDiv O x k₁) (h₂ : IsElemDiv O x k₂) :
    IsElemDiv O x (Nat.lcm k₁ k₂) := by
  obtain ⟨hk₁, a₁, y₁, hy₁⟩ := h₁
  obtain ⟨hk₂, a₂, y₂, hy₂⟩ := h₂
  set g := Nat.gcd k₁ k₂ with hg
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k₂ hk₁
  set m₁ := k₂ / g with hm₁
  set m₂ := k₁ / g with hm₂
  set L := Nat.lcm k₁ k₂ with hL
  have hL_pos : 0 < L := Nat.lcm_pos hk₁ hk₂
  have hm₁g : m₁ * g = k₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right k₁ k₂)
  have hm₂g : m₂ * g = k₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left k₁ k₂)
  have hL₁ : L = m₁ * k₁ := by
    have hprod := Nat.gcd_mul_lcm k₁ k₂
    rw [← hg, ← hL] at hprod
    have : g * L = g * (m₁ * k₁) := by
      calc g * L = k₁ * k₂ := hprod
        _ = k₁ * (m₁ * g) := by rw [hm₁g]
        _ = g * (m₁ * k₁) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  have hL₂ : L = m₂ * k₂ := by
    have hprod := Nat.gcd_mul_lcm k₁ k₂
    rw [← hg, ← hL] at hprod
    have : g * L = g * (m₂ * k₂) := by
      calc g * L = k₁ * k₂ := hprod
        _ = (m₂ * g) * k₂ := by rw [hm₂g]
        _ = g * (m₂ * k₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  have hbez : (g : ℤ) = (k₁ : ℤ) * Nat.gcdA k₁ k₂ + (k₂ : ℤ) * Nat.gcdB k₁ k₂ :=
    Nat.gcd_eq_gcd_ab k₁ k₂
  set u : ℤ := Nat.gcdA k₁ k₂
  set v : ℤ := Nat.gcdB k₁ k₂
  have huv : u * (m₂ : ℤ) + v * (m₁ : ℤ) = 1 := by
    have h1 : (g : ℤ) * (u * (m₂ : ℤ) + v * (m₁ : ℤ)) = (g : ℤ) * 1 := by
      have hm₁z : (m₁ : ℤ) * (g : ℤ) = (k₂ : ℤ) := by exact_mod_cast hm₁g
      have hm₂z : (m₂ : ℤ) * (g : ℤ) = (k₁ : ℤ) := by exact_mod_cast hm₂g
      calc (g : ℤ) * (u * (m₂ : ℤ) + v * (m₁ : ℤ))
          = ((m₂ : ℤ) * (g : ℤ)) * u + ((m₁ : ℤ) * (g : ℤ)) * v := by ring
        _ = (k₁ : ℤ) * u + (k₂ : ℤ) * v := by rw [hm₁z, hm₂z]
        _ = (g : ℤ) := hbez.symm
        _ = (g : ℤ) * 1 := (mul_one _).symm
    exact mul_left_cancel₀ (by exact_mod_cast hg_pos.ne') h1
  refine ⟨hL_pos, v * (m₁ : ℤ) * a₁ + u * (m₂ : ℤ) * a₂, v • y₁ + u • y₂, ?_⟩
  have hL₁z : (L : ℤ) = (m₁ : ℤ) * (k₁ : ℤ) := by exact_mod_cast hL₁
  have hL₂z : (L : ℤ) = (m₂ : ℤ) * (k₂ : ℤ) := by exact_mod_cast hL₂
  have e1 : (L : ℤ) • (v • y₁) = (v * (m₁ : ℤ)) • (x - (a₁ : O)) := by
    rw [hy₁, smul_smul, smul_smul, hL₁z]
    congr 1; ring
  have e2 : (L : ℤ) • (u • y₂) = (u * (m₂ : ℤ)) • (x - (a₂ : O)) := by
    rw [hy₂, smul_smul, smul_smul, hL₂z]
    congr 1; ring
  rw [smul_add, e1, e2, smul_sub, smul_sub]
  have hsumx : (v * (m₁ : ℤ)) • x + (u * (m₂ : ℤ)) • x = x := by
    rw [← add_smul, show v * (m₁ : ℤ) + u * (m₂ : ℤ) = 1 by linarith, one_smul]
  have hsuma : (v * (m₁ : ℤ)) • (a₁ : O) + (u * (m₂ : ℤ)) • (a₂ : O) =
      ((v * (m₁ : ℤ) * a₁ + u * (m₂ : ℤ) * a₂ : ℤ) : O) := by
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]
  calc x - ((v * (m₁ : ℤ) * a₁ + u * (m₂ : ℤ) * a₂ : ℤ) : O)
      = ((v * (m₁ : ℤ)) • x + (u * (m₂ : ℤ)) • x) -
          ((v * (m₁ : ℤ)) • (a₁ : O) + (u * (m₂ : ℤ)) • (a₂ : O)) := by rw [hsumx, hsuma]
    _ = ((v * (m₁ : ℤ)) • x - (v * (m₁ : ℤ)) • (a₁ : O)) +
          ((u * (m₂ : ℤ)) • x - (u * (m₂ : ℤ)) • (a₂ : O)) := by abel

/-- For `elemDisc x < 0`, every `k` dividing `x` mod `ℤ` satisfies `k² ∣ |elemDisc x|` and
`k ≤ |elemDisc x|`. -/
theorem sq_dvd_elemDisc_of_isElemDiv (hO : IntOrder O) {x : O} {k : ℕ} (hk : IsElemDiv O x k) :
    (k : ℤ) ^ 2 ∣ elemDisc x := by
  obtain ⟨_, a, y, hxy⟩ := hk
  exact ⟨elemDisc y, elemDisc_eq_mul_sq hO hxy⟩

theorem le_natAbs_elemDisc_of_isElemDiv (hO : IntOrder O) {x : O} (hx : elemDisc x < 0) {k : ℕ}
    (hk : IsElemDiv O x k) : k ≤ (elemDisc x).natAbs := by
  have hdvd : k ^ 2 ∣ (elemDisc x).natAbs := by
    have h := sq_dvd_elemDisc_of_isElemDiv hO hk
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_pow] using this
  have hpos : 0 < (elemDisc x).natAbs := Int.natAbs_pos.mpr hx.ne
  have hle : k ^ 2 ≤ (elemDisc x).natAbs := Nat.le_of_dvd hpos hdvd
  have hk1 : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
  exact hk1.trans hle

/-- **The conductor `elemConductor O x`**: the largest `f ≥ 1` such that `(x − a)/f ∈ O` for some
`a : ℤ` (defined for elements with `elemDisc x < 0`). -/
noncomputable def elemConductor (O : Subring ℍ[ℚ, c₁, 0, c₃]) (x : O) : ℕ :=
  sSup {k : ℕ | IsElemDiv O x k}

theorem bddAbove_isElemDiv (hO : IntOrder O) {x : O} (hx : elemDisc x < 0) :
    BddAbove {k : ℕ | IsElemDiv O x k} :=
  ⟨(elemDisc x).natAbs, fun _ hk ↦ le_natAbs_elemDisc_of_isElemDiv hO hx hk⟩

theorem isElemDiv_elemConductor (hO : IntOrder O) {x : O} (hx : elemDisc x < 0) :
    IsElemDiv O x (elemConductor O x) :=
  Nat.sSup_mem ⟨1, isElemDiv_one x⟩ (bddAbove_isElemDiv hO hx)

theorem elemConductor_pos (hO : IntOrder O) {x : O} (hx : elemDisc x < 0) :
    0 < elemConductor O x :=
  (isElemDiv_elemConductor hO hx).1

/-- **`k` divides `x` mod `ℤ` in `O` iff `k > 0` and `k ∣ elemConductor O x`.** -/
theorem isElemDiv_iff_dvd_elemConductor (hO : IntOrder O) {x : O} (hx : elemDisc x < 0)
    {k : ℕ} : IsElemDiv O x k ↔ 0 < k ∧ k ∣ elemConductor O x := by
  have hbdd := bddAbove_isElemDiv hO hx
  have hf := isElemDiv_elemConductor hO hx
  constructor
  · intro hk
    refine ⟨hk.1, ?_⟩
    have hlcm := isElemDiv_lcm hk hf
    have hle : Nat.lcm k (elemConductor O x) ≤ elemConductor O x := le_csSup hbdd hlcm
    have hge : elemConductor O x ≤ Nat.lcm k (elemConductor O x) :=
      Nat.le_of_dvd (Nat.lcm_pos hk.1 hf.1) (Nat.dvd_lcm_right _ _)
    have heq : Nat.lcm k (elemConductor O x) = elemConductor O x := le_antisymm hle hge
    exact heq ▸ Nat.dvd_lcm_left k (elemConductor O x)
  · rintro ⟨hk0, hdk⟩
    exact isElemDiv_of_dvd hk0 hdk hf

/-- Shifting by an integer preserves `IsElemDiv`, `IsPrimitive`, and `elemConductor`. -/
theorem isElemDiv_add_intCast {x : O} (b : ℤ) (k : ℕ) :
    IsElemDiv O (x + (b : O)) k ↔ IsElemDiv O x k := by
  constructor
  · rintro ⟨hk, a, y, h⟩
    refine ⟨hk, a - b, y, ?_⟩
    rw [← h]
    push_cast
    abel
  · rintro ⟨hk, a, y, h⟩
    refine ⟨hk, a + b, y, ?_⟩
    rw [← h]
    push_cast
    abel

theorem isPrimitive_add_intCast {x : O} (b : ℤ) :
    IsPrimitive O (x + (b : O)) ↔ IsPrimitive O x := by
  simp only [IsPrimitive, isElemDiv_add_intCast]

theorem elemConductor_add_intCast (x : O) (b : ℤ) :
    elemConductor O (x + (b : O)) = elemConductor O x := by
  simp only [elemConductor, isElemDiv_add_intCast]

/-- If `x - a = f • y` with `f > 0` and `y` primitive, then `elemConductor O x = f`. -/
theorem elemConductor_eq_of_primitive (hO : IntOrder O) {x y : O} {a : ℤ} {f : ℕ}
    (hf : 0 < f) (hy_prim : IsPrimitive O y) (hy_disc : elemDisc y < 0)
    (hxy : x - (a : O) = (f : ℤ) • y) : elemConductor O x = f := by
  have hx_disc : elemDisc x < 0 := by
    rw [elemDisc_eq_mul_sq hO hxy]
    exact mul_neg_of_pos_of_neg (by positivity) hy_disc
  have hfx : IsElemDiv O x f := ⟨hf, a, y, hxy⟩
  have hfdvd : f ∣ elemConductor O x := ((isElemDiv_iff_dvd_elemConductor hO hx_disc).mp hfx).2
  obtain ⟨q, hq⟩ := hfdvd
  have hq_pos : 0 < q := by
    have hcp := elemConductor_pos hO hx_disc
    rw [hq] at hcp
    exact Nat.pos_of_mul_pos_left hcp
  obtain ⟨_, b, z, hbz⟩ := isElemDiv_elemConductor hO hx_disc
  rw [hq, Nat.cast_mul, mul_smul] at hbz
  have hfb : ((f : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * ((y : ℍ[ℚ, c₁, 0, c₃]) - (q : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃])) =
      (((b - a : ℤ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
    have h1 : (x : ℍ[ℚ, c₁, 0, c₃]) - ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
        ((f : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * (y : ℍ[ℚ, c₁, 0, c₃]) := by
      have hsub := congrArg Subtype.val hxy
      rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_zsmul, MassFormula.Residue.coe_intCast] at hsub
      rw [hsub]; ext <;> simp
    have h2 : (x : ℍ[ℚ, c₁, 0, c₃]) - ((b : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
        ((f : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * ((q : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃])) := by
      have hsub := congrArg Subtype.val hbz
      rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_zsmul, AddSubgroupClass.coe_zsmul,
        MassFormula.Residue.coe_intCast] at hsub
      rw [hsub]; ext <;> simp
    calc ((f : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * ((y : ℍ[ℚ, c₁, 0, c₃]) - (q : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃]))
        = ((f : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * (y : ℍ[ℚ, c₁, 0, c₃]) -
            ((f : ℚ) : ℍ[ℚ, c₁, 0, c₃]) * ((q : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃])) := mul_sub _ _ _
      _ = ((x : ℍ[ℚ, c₁, 0, c₃]) - ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃])) -
            ((x : ℍ[ℚ, c₁, 0, c₃]) - ((b : ℚ) : ℍ[ℚ, c₁, 0, c₃])) := by rw [← h1, ← h2]
      _ = (((b - a : ℤ) : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by ext <;> simp
  have hf_dvd_ba : (f : ℤ) ∣ b - a := by
    have hr : ((((b - a : ℤ) / (f : ℚ) : ℚ)) : ℍ[ℚ, c₁, 0, c₃]) ∈ O := by
      have hfq : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
      have heq : ((((b - a : ℤ) / (f : ℚ) : ℚ)) : ℍ[ℚ, c₁, 0, c₃]) =
          (y : ℍ[ℚ, c₁, 0, c₃]) - (q : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃]) := by
        have h3 := congrArg ((f : ℚ)⁻¹ • ·) hfb
        have h4 : (f : ℚ)⁻¹ • (((f : ℚ) : ℍ[ℚ, c₁, 0, c₃]) *
            ((y : ℍ[ℚ, c₁, 0, c₃]) - (q : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃]))) =
            (y : ℍ[ℚ, c₁, 0, c₃]) - (q : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃]) := by
          rw [QuaternionAlgebra.coe_mul_eq_smul, smul_smul, inv_mul_cancel₀ hfq, one_smul]
        rw [h4] at h3
        rw [h3]
        ext <;> simp [div_eq_inv_mul]
      rw [heq]
      exact O.sub_mem y.2 (O.zsmul_mem z.2 q)
    obtain ⟨c, hc⟩ := (rat_mem_intOrder_iff hO _).mp hr
    refine ⟨c, ?_⟩
    have hfq : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    have hq' : ((b - a : ℤ) : ℚ) = (f : ℚ) * (c : ℚ) := by
      rw [← hc]; field_simp [hfq]
    have : ((b - a : ℤ) : ℚ) = (((f : ℤ) * c : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_natCast]; exact hq'
    exact_mod_cast this
  obtain ⟨c, hc⟩ := hf_dvd_ba
  have hy_div : IsElemDiv O y q := by
    refine ⟨hq_pos, c, z, ?_⟩
    apply Subtype.ext
    have hfq : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
    have h3 : (f : ℚ) • ((y : ℍ[ℚ, c₁, 0, c₃]) - (q : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃])) =
        (f : ℚ) • ((c : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [← QuaternionAlgebra.coe_mul_eq_smul, hfb, hc]
      ext <;> simp
    have h4 := congrArg ((f : ℚ)⁻¹ • ·) h3
    simp only [smul_smul, inv_mul_cancel₀ hfq, one_smul] at h4
    have h5 : (y : ℍ[ℚ, c₁, 0, c₃]) - ((c : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
        (q : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [← h4]; abel
    rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_zsmul, MassFormula.Residue.coe_intCast]
    exact h5
  rw [hq, hy_prim q hy_div, mul_one]

/-- **The optimal discriminant** `optDisc O x = elemDisc x / (elemConductor O x)²`. -/
noncomputable def optDisc (O : Subring ℍ[ℚ, c₁, 0, c₃]) (x : O) : ℤ :=
  elemDisc x / (elemConductor O x : ℤ) ^ 2

/-- **Saturation produces a primitive generator `y ∈ O`** with `x − a = f • y`,
`elemDisc x = f² · elemDisc y`, and `elemDisc y = optDisc O x`. -/
theorem exists_primitive_of_elemDisc_neg (hO : IntOrder O) {x : O} (hx : elemDisc x < 0) :
    ∃ (a : ℤ) (y : O),
      x - (a : O) = (elemConductor O x : ℤ) • y ∧
      IsPrimitive O y ∧
      elemDisc x = (elemConductor O x : ℤ) ^ 2 * elemDisc y ∧
      elemDisc y = optDisc O x ∧
      elemDisc y < 0 ∧
      (elemDisc y % 4 = 0 ∨ elemDisc y % 4 = 1) := by
  obtain ⟨hf_pos, a, y, hxy⟩ := isElemDiv_elemConductor hO hx
  have hdisc := elemDisc_eq_mul_sq hO hxy
  have hf2_pos : (0 : ℤ) < (elemConductor O x : ℤ) ^ 2 := by positivity
  have hy_prim : IsPrimitive O y := by
    intro k ⟨hk_pos, b, z, hbz⟩
    have hfk : IsElemDiv O x (elemConductor O x * k) := by
      set f := elemConductor O x
      refine ⟨Nat.mul_pos hf_pos hk_pos, a + (f : ℤ) * b, z, ?_⟩
      have h1 : y = (k : ℤ) • z + (b : O) := eq_add_of_sub_eq hbz
      have h2 : x = (f : ℤ) • y + (a : O) := eq_add_of_sub_eq hxy
      rw [h2, h1, smul_add, smul_smul, Nat.cast_mul]
      have h3 : (f : ℤ) • (b : O) + (a : O) = ((a + (f : ℤ) * b : ℤ) : O) := by
        simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]; abel
      rw [add_assoc, h3, add_sub_cancel_right]
    have hdvd := ((isElemDiv_iff_dvd_elemConductor hO hx).mp hfk).2
    have hle : elemConductor O x * k ≤ elemConductor O x := Nat.le_of_dvd hf_pos hdvd
    have hle1 : k ≤ 1 := by nlinarith
    omega
  have hy_opt : elemDisc y = optDisc O x := by
    rw [optDisc, hdisc, Int.mul_ediv_cancel_left _ hf2_pos.ne']
  have hy_neg : elemDisc y < 0 := by nlinarith
  exact ⟨a, y, hxy, hy_prim, hdisc, hy_opt, hy_neg, elemDisc_mod_four y⟩

/-- **Saturation of `ℤ[x]` in `O`**: if `y ∈ O` is primitive (`elemDisc y < 0`), then
`ℚ(y) ∩ O = ℤ + ℤ·y`. -/
theorem mem_ratSpan_inter_order_iff_of_primitive (hO : IntOrder O) {y : O}
    (hy_prim : IsPrimitive O y) {r s : ℚ} :
    ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • (y : ℍ[ℚ, c₁, 0, c₃]) ∈ O ↔
      (∃ m : ℤ, r = m) ∧ (∃ n : ℤ, s = n) := by
  constructor
  · intro hmem
    let q : O := ⟨((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • (y : ℍ[ℚ, c₁, 0, c₃]), hmem⟩
    set m : ℕ := s.den with hm_def
    set n : ℤ := s.num with hn_def
    have hm_pos : 0 < m := s.den_pos
    have hcop : Nat.Coprime n.natAbs m := s.reduced
    have hs_eq : s = (n : ℚ) / (m : ℚ) := (Rat.num_div_den s).symm
    have hbez_z : IsCoprime n (m : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
    obtain ⟨u, v, huv⟩ := hbez_z
    let z : O := u • q + v • y
    -- `m • z - y = (m * u * r : B) ∈ O ∩ ℚ = ℤ`
    have hm_sub : ((m : ℤ) • z : ℍ[ℚ, c₁, 0, c₃]) - (y : ℍ[ℚ, c₁, 0, c₃]) =
        (((m : ℚ) * (u : ℚ) * r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have huv_q : (u : ℚ) * (n : ℚ) + (v : ℚ) * (m : ℚ) = 1 := by exact_mod_cast huv
      have hz_coe : (z : ℍ[ℚ, c₁, 0, c₃]) =
          (((u : ℚ) * r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + ((u : ℚ) * s + (v : ℚ)) • (y : ℍ[ℚ, c₁, 0, c₃]) := by
        simp only [z, Subring.coe_add, AddSubgroupClass.coe_zsmul, q, smul_add]
        have h1 : u • (((r : ℚ) : ℍ[ℚ, c₁, 0, c₃])) = (((u : ℚ) * r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
          ext <;> simp
        have h2 : u • (s • (y : ℍ[ℚ, c₁, 0, c₃])) = ((u : ℚ) * s) • (y : ℍ[ℚ, c₁, 0, c₃]) := by
          ext <;> simp <;> ring
        have h3 : v • (y : ℍ[ℚ, c₁, 0, c₃]) = (v : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) := by
          ext <;> simp
        rw [h1, h2, h3, add_assoc, ← add_smul]
      have hms : (m : ℚ) * ((u : ℚ) * s + (v : ℚ)) = 1 := by
        rw [hs_eq]
        field_simp [hm_ne]
        linarith
      have hmz : ((m : ℤ) • z : ℍ[ℚ, c₁, 0, c₃]) = (m : ℚ) • (z : ℍ[ℚ, c₁, 0, c₃]) := by
        ext <;> simp
      rw [hmz, hz_coe, smul_add, smul_smul, hms, one_smul]
      ext
      · simp; ring
      · simp
      · simp
      · simp
    have hmur_mem : (((m : ℚ) * (u : ℚ) * r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ O := by
      rw [← hm_sub]
      exact O.sub_mem (O.zsmul_mem z.2 m) y.2
    obtain ⟨c, hc⟩ := (rat_mem_intOrder_iff hO _).mp hmur_mem
    have hm_div : IsElemDiv O y m := by
      refine ⟨hm_pos, -c, z, ?_⟩
      apply Subtype.ext
      rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_zsmul, MassFormula.Residue.coe_intCast,
        Int.cast_neg]
      have h2 : (((m : ℚ) * (u : ℚ) * r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
          ((c : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by rw [hc]
      rw [h2] at hm_sub
      calc (y : ℍ[ℚ, c₁, 0, c₃]) - ((-(c : ℚ) : ℚ) : ℍ[ℚ, c₁, 0, c₃])
          = (y : ℍ[ℚ, c₁, 0, c₃]) + ((c : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by ext <;> simp
        _ = (y : ℍ[ℚ, c₁, 0, c₃]) + (((m : ℤ) • z : ℍ[ℚ, c₁, 0, c₃]) - (y : ℍ[ℚ, c₁, 0, c₃])) := by
          rw [hm_sub]
        _ = ((m : ℤ) • z : ℍ[ℚ, c₁, 0, c₃]) := by abel
    have hm1 : m = 1 := hy_prim m hm_div
    have hs_int : s = (n : ℚ) := by rw [hs_eq, hm1]; simp
    have hr_mem : ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ O := by
      have heq : ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
          (q : ℍ[ℚ, c₁, 0, c₃]) - n • (y : ℍ[ℚ, c₁, 0, c₃]) := by
        simp only [q, hs_int]
        ext <;> simp
      rw [heq]
      exact O.sub_mem q.2 (O.zsmul_mem y.2 n)
    exact ⟨(rat_mem_intOrder_iff hO r).mp hr_mem, ⟨n, hs_int⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have h1 : ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) ∈ O := (rat_mem_intOrder_iff hO a).mpr ⟨a, rfl⟩
    have h2 : (b : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) ∈ O := by
      rw [show (b : ℚ) • (y : ℍ[ℚ, c₁, 0, c₃]) = b • (y : ℍ[ℚ, c₁, 0, c₃]) by ext <;> simp]
      exact O.zsmul_mem y.2 b
    exact O.add_mem h1 h2

end Saturation

/-! ## Optimal embeddings of imaginary quadratic orders `O_d` -/

section OptimalEmbeddings

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- **Optimal embedding of `O_d` into `O`**: a `ℚ`-algebra homomorphism
`φ : ℚ(√d) →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]` such that `φ(ℚ(√d)) ∩ O = φ(O_d)`. -/
def IsOptimalEmb (O : Subring ℍ[ℚ, c₁, 0, c₃]) (d : ℤ) (hd : d % 4 = 0 ∨ d % 4 = 1)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) : Prop :=
  ∀ z : QuadraticAlgebra ℚ (d : ℚ) 0, φ z ∈ O ↔ z ∈ toSubalgebra d hd

/-- **The type of optimal embeddings of `O_d` into `O`.** -/
abbrev OptEmb (O : Subring ℍ[ℚ, c₁, 0, c₃]) (d : ℤ) (hd : d % 4 = 0 ∨ d % 4 = 1) : Type :=
  {φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃] // IsOptimalEmb O d hd φ}

/-- Every element of `QuadraticAlgebra ℚ (d : ℚ) 0` is `r + s • generator d`. -/
theorem quadraticAlgebra_eq_add_smul_generator (d : ℤ) (z : QuadraticAlgebra ℚ (d : ℚ) 0) :
    z = ((z.re - (d : ℚ) * z.im : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) +
      (2 * z.im) • generator d := by
  ext <;> simp [generator] <;> ring

/-- Characterisation of `IsOptimalEmb` by `φ (generator d)` being a primitive element of `O`. -/
theorem isOptimalEmb_iff_primitive (hO : IntOrder O) {d : ℤ} (_hd_neg : d < 0)
    (hd : d % 4 = 0 ∨ d % 4 = 1)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) :
    IsOptimalEmb O d hd φ ↔
      ∃ hy : φ (generator d) ∈ O, IsPrimitive O ⟨φ (generator d), hy⟩ := by
  have hgen_mem : generator d ∈ toSubalgebra d hd :=
    (mem_toSubalgebra_iff d hd _).mpr ⟨0, 1, by simp⟩
  constructor
  · intro hopt
    have hy : φ (generator d) ∈ O := (hopt (generator d)).mpr hgen_mem
    refine ⟨hy, fun k ⟨hk_pos, a, z, hkz⟩ ↦ ?_⟩
    have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    let w : QuadraticAlgebra ℚ (d : ℚ) 0 :=
      (k : ℚ)⁻¹ • (generator d - ((a : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0))
    have hφw : φ w = (z : ℍ[ℚ, c₁, 0, c₃]) := by
      have hkz' : φ (generator d) - ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) =
          (k : ℚ) • (z : ℍ[ℚ, c₁, 0, c₃]) := by
        have h1 := congrArg Subtype.val hkz
        rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_zsmul, MassFormula.Residue.coe_intCast] at h1
        rw [h1]; ext <;> simp
      have hmap_a : φ ((a : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) = ((a : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
        change φ (algebraMap ℚ _ (a : ℚ)) = algebraMap ℚ _ (a : ℚ)
        exact φ.commutes (a : ℚ)
      rw [show w = (k : ℚ)⁻¹ • (generator d - ((a : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0)) from rfl,
        map_smul, map_sub, hmap_a, hkz', smul_smul, inv_mul_cancel₀ hkq, one_smul]
    have hw_mem : w ∈ toSubalgebra d hd := (hopt w).mp (hφw ▸ z.2)
    obtain ⟨m, n, hmn⟩ := (mem_toSubalgebra_iff d hd w).mp hw_mem
    have him := congrArg QuadraticAlgebra.im hmn
    simp only [w, generator, zsmul_eq_mul, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_intCast,
      smul_eq_mul, zero_mul, add_zero, sub_zero,
      show ((a : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0).im = 0 from rfl] at him
    have hkn : (k : ℤ) * n = 1 := by
      have : ((k : ℤ) * n : ℚ) = 1 := by
        push_cast
        have h1 : (k : ℚ)⁻¹ * (1 / 2) = (n : ℚ) * (1 / 2) := by linarith
        field_simp [hkq] at h1
        linarith
      exact_mod_cast this
    have hu : IsUnit (k : ℤ) := isUnit_iff_dvd_one.mpr ⟨n, hkn.symm⟩
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
    exact hu
  · rintro ⟨hy, hprim⟩ z
    rw [quadraticAlgebra_eq_add_smul_generator d z]
    set r : ℚ := z.re - (d : ℚ) * z.im
    set s : ℚ := 2 * z.im
    have hmap : φ (((r : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) + s • generator d) =
        ((r : ℚ) : ℍ[ℚ, c₁, 0, c₃]) + s • φ (generator d) := by
      rw [map_add, map_smul]
      congr 1
      change φ (algebraMap ℚ _ r) = algebraMap ℚ _ r
      exact φ.commutes r
    rw [hmap, mem_ratSpan_inter_order_iff_of_primitive hO (y := ⟨φ (generator d), hy⟩) hprim,
      mem_toSubalgebra_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨a, b, ?_⟩
      rw [ha, hb]
      ext <;> simp [generator]
    · rintro ⟨a, b, hab⟩
      have him := congrArg QuadraticAlgebra.im hab
      simp only [zsmul_eq_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, QuadraticAlgebra.im_intCast,
        QuadraticAlgebra.re_intCast, generator_im, smul_eq_mul, zero_mul, add_zero, zero_add,
        show ((r : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0).im = 0 from rfl] at him
      have hs : s = (b : ℚ) := by linarith
      have hre := congrArg QuadraticAlgebra.re hab
      simp only [zsmul_eq_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
        QuadraticAlgebra.im_intCast, generator_re, smul_eq_mul, mul_one,
        show ((r : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0).re = r from rfl] at hre
      have hr : r = (a : ℚ) := by rw [hs] at hre; linarith
      exact ⟨⟨a, hr⟩, ⟨b, hs⟩⟩

/-- For any `φ : ℚ(√d) →ₐ[ℚ] B` (`d < 0`), `φ (generator d)` satisfies `trd = d`,
`nrd = (d² − d)/4`. -/
theorem trd_nrd_apply_generator {d : ℤ} (hd_neg : d < 0)
    (φ : QuadraticAlgebra ℚ (d : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]) :
    2 * (φ (generator d)).re = (d : ℚ) ∧
      nrd (φ (generator d)) = ((d : ℚ) ^ 2 - (d : ℚ)) / 4 := by
  rw [← TauTrack.GrossZagier.root_iff _ (by exact_mod_cast hd_neg : (d : ℚ) < 0)]
  have hq : generator d * generator d - (d : ℚ) • generator d +
      (((d : ℚ) ^ 2 - (d : ℚ)) / 4 : ℚ) = 0 := by
    ext <;> simp [generator] <;> ring
  have hmap := congrArg φ hq
  rw [map_zero, map_add, map_sub, map_mul, map_smul] at hmap
  have hconst : φ ((((d : ℚ) ^ 2 - (d : ℚ)) / 4 : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) =
      ((((d : ℚ) ^ 2 - (d : ℚ)) / 4 : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
    change φ (algebraMap ℚ _ _) = algebraMap ℚ _ _
    exact φ.commutes _
  rwa [hconst] at hmap

/-- For `x ∈ O` with `trdZ x = d` and `nrdZ x = (d² − d)/4` (`d < 0`), `2x − d` squares to `d` and
`algHomOfSq (2x − d)` sends `generator d` to `x`. -/
theorem algHomOfSq_apply_generator (hO : IntOrder O) {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1)
    {x : O} (htr : trdZ x = d) (hnr : nrdZ x = (d ^ 2 - d) / 4) :
    let δ : ℍ[ℚ, c₁, 0, c₃] := (2 : ℚ) • (x : ℍ[ℚ, c₁, 0, c₃]) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃])
    ∃ hsq : δ * δ = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]),
      algHomOfSq δ hsq (generator d) = (x : ℍ[ℚ, c₁, 0, c₃]) := by
  have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, pow_two, Int.mul_emod]
    rcases hd with h | h <;> simp [h]
  have hdisc : elemDisc x = d := by
    rw [elemDisc, htr, hnr, Int.mul_ediv_cancel' hd4]
    ring
  have hsq := two_mul_sub_trdZ_sq hO x
  rw [htr, hdisc] at hsq
  refine ⟨hsq, ?_⟩
  simp only [algHomOfSq, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    generator_re, generator_im]
  ext
  · simp; ring
  · simp
  · simp
  · simp

/-- **Bijection between optimal embeddings `OptEmb O d hd` and primitive elements of `O` with
trace `d` and norm `(d² − d)/4`.** -/
noncomputable def optEmbEquivPrimitive (hO : IntOrder O) {d : ℤ} (hd_neg : d < 0)
    (hd : d % 4 = 0 ∨ d % 4 = 1) :
    OptEmb O d hd ≃ {x : O // trdZ x = d ∧ nrdZ x = (d ^ 2 - d) / 4 ∧ IsPrimitive O x} where
  toFun φ :=
    have h := (isOptimalEmb_iff_primitive hO hd_neg hd φ.1).mp φ.2
    have htn := trd_nrd_apply_generator hd_neg φ.1
    let x : O := ⟨φ.1 (generator d), h.1⟩
    have hd4 : (4 : ℤ) ∣ d ^ 2 - d := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, pow_two, Int.mul_emod]
      rcases hd with h4 | h4 <;> simp [h4]
    have htr : trdZ x = d := by
      have : (trdZ x : ℚ) = (d : ℚ) := by rw [hO.trdZ_cast x]; exact htn.1
      exact_mod_cast this
    have hnr : nrdZ x = (d ^ 2 - d) / 4 := by
      have hq : (nrdZ x : ℚ) = (((d ^ 2 - d) / 4 : ℤ) : ℚ) := by
        rw [hO.nrdZ_cast x, ← TauTrack.MassFormula.nrd_eq_qnrd, htn.2]
        have h4q : ((4 * ((d ^ 2 - d) / 4) : ℤ) : ℚ) = ((d ^ 2 - d : ℤ) : ℚ) := by
          exact_mod_cast Int.mul_ediv_cancel' hd4
        push_cast at h4q
        linarith
      exact_mod_cast hq
    ⟨x, htr, hnr, h.2⟩
  invFun x :=
    let h := algHomOfSq_apply_generator hO hd x.2.1 x.2.2.1
    let φ := algHomOfSq ((2 : ℚ) • (x.1 : ℍ[ℚ, c₁, 0, c₃]) - ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃])) h.choose
    have hφgen : φ (generator d) = (x.1 : ℍ[ℚ, c₁, 0, c₃]) := h.choose_spec
    ⟨φ, (isOptimalEmb_iff_primitive hO hd_neg hd φ).mpr
      ⟨hφgen ▸ x.1.2, by
        have heq : (⟨φ (generator d), hφgen ▸ x.1.2⟩ : O) = x.1 := Subtype.ext hφgen
        rw [heq]
        exact x.2.2.2⟩⟩
  left_inv φ := by
    apply Subtype.ext
    apply QuadraticAlgebra.algHom_ext
    dsimp only
    simp only [algHomOfSq, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, zero_smul, zero_add, one_smul]
    have hω : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (d : ℚ) 0) =
        (2 : ℚ) • generator d - ((d : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) := by
      ext
      · simp [generator]; ring
      · simp [generator]
    rw [hω, map_sub, map_smul]
    have hconst : φ.1 ((d : ℚ) : QuadraticAlgebra ℚ (d : ℚ) 0) = ((d : ℚ) : ℍ[ℚ, c₁, 0, c₃]) := by
      change φ.1 (algebraMap ℚ _ (d : ℚ)) = algebraMap ℚ _ (d : ℚ)
      exact φ.1.commutes (d : ℚ)
    rw [hconst]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (algHomOfSq_apply_generator hO hd x.2.1 x.2.2.1).choose_spec

/-- **For a fundamental discriminant `D < 0`, every embedding of `O_D` into `O` is optimal.** -/
theorem isOptimalEmb_of_isFundamentalDiscr (hO : IntOrder O) {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D)
    {φ : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]}
    (hφ : φ (generator D) ∈ O) :
    IsOptimalEmb O D hD_fund.emod_four_eq_zero_or_one φ := by
  rw [isOptimalEmb_iff_primitive hO hD_neg hD_fund.emod_four_eq_zero_or_one φ]
  refine ⟨hφ, fun k hk ↦ ?_⟩
  let x : O := ⟨φ (generator D), hφ⟩
  have htn := trd_nrd_apply_generator hD_neg φ
  have hdisc_x : elemDisc x = D := by
    have : ((elemDisc x : ℤ) : ℚ) = (D : ℚ) := by
      simp only [elemDisc, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat]
      rw [hO.trdZ_cast x, hO.nrdZ_cast x, ← TauTrack.MassFormula.nrd_eq_qnrd]
      show (2 * (φ (generator D)).re) ^ 2 - 4 * nrd (φ (generator D)) = (D : ℚ)
      rw [htn.1, htn.2]; ring
    exact_mod_cast this
  obtain ⟨_, a, y, hxy⟩ := hk
  have hdy : D = (k : ℤ) ^ 2 * elemDisc y := hdisc_x ▸ elemDisc_eq_mul_sq hO hxy
  exact hD_fund.eq_one_of_eq_sq_mul hdy (elemDisc_mod_four y)

/-- **For a fundamental discriminant `D < 0`, `OptEmb O D` is in bijection with all elements of `O`
of trace `D` and norm `(D² − D)/4`.** -/
noncomputable def optEmbEquivRootsOfFund (hO : IntOrder O) {D : ℤ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) :
    OptEmb O D hD_fund.emod_four_eq_zero_or_one ≃
      {x : O // trdZ x = D ∧ nrdZ x = (D ^ 2 - D) / 4} :=
  (optEmbEquivPrimitive hO hD_neg hD_fund.emod_four_eq_zero_or_one).trans
    { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1⟩
      invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2, by
        intro k ⟨_, a, y, hxy⟩
        have hdisc_x : elemDisc x.1 = D := by
          have hd4 : (4 : ℤ) ∣ D ^ 2 - D := by
            obtain ⟨q, hq⟩ : ∃ q : ℤ, D = 4 * q ∨ D = 4 * q + 1 :=
              ⟨D / 4, by have := hD_fund.emod_four_eq_zero_or_one; omega⟩
            rcases hq with rfl | rfl
            · exact ⟨4 * q ^ 2 - q, by ring⟩
            · exact ⟨4 * q ^ 2 + q, by ring⟩
          rw [elemDisc, x.2.1, x.2.2, Int.mul_ediv_cancel' hd4]
          ring
        exact hD_fund.eq_one_of_eq_sq_mul (hdisc_x ▸ elemDisc_eq_mul_sq hO hxy)
          (elemDisc_mod_four y)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end OptimalEmbeddings

/-! ## Target 1: Bijection for the trace formula (elements of trace `s` and norm `m`) -/

section TraceBijection

variable {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- The valid conductors `f ≥ 1` for a negative integer `Δ = s² − 4m < 0`: `f² ∣ Δ` and
`Δ/f² ≡ 0 or 1 (mod 4)`. -/
def ValidConductor (s : ℤ) (m : ℕ) : Set ℕ :=
  {f : ℕ | 0 < f ∧ (f : ℤ) ^ 2 ∣ s ^ 2 - 4 * (m : ℤ) ∧
    ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
      (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1)}

/-- For `f ∈ ValidConductor s m`, `(s² − 4m)/f² < 0` when `s² < 4m`. -/
theorem disc_div_sq_neg {s : ℤ} {m : ℕ} (hs : s ^ 2 < 4 * (m : ℤ)) {f : ℕ}
    (hf : f ∈ ValidConductor s m) : (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 < 0 := by
  have hf2 : (0 : ℤ) < (f : ℤ) ^ 2 := by have := hf.1; positivity
  have hmul : (f : ℤ) ^ 2 * ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2) = s ^ 2 - 4 * (m : ℤ) :=
    Int.mul_ediv_cancel' hf.2.1
  nlinarith

/-- Parity identity: if `f² ∣ s² − 4m` and `d = (s² − 4m)/f²`, then `2 ∣ s − f·d`. -/
theorem two_dvd_sub_mul_disc {s : ℤ} {m : ℕ} {f : ℕ} (hf : f ∈ ValidConductor s m) :
    (2 : ℤ) ∣ s - (f : ℤ) * ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2) := by
  set d := (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2
  have hmul : (f : ℤ) ^ 2 * d = s ^ 2 - 4 * (m : ℤ) := Int.mul_ediv_cancel' hf.2.1
  have hmod2 : (s - (f : ℤ) * d) % 2 = 0 := by
    have hsq : s ^ 2 % 2 = ((f : ℤ) ^ 2 * d) % 2 := by
      have : s ^ 2 = (f : ℤ) ^ 2 * d + 4 * (m : ℤ) := by linarith
      omega
    rcases Int.emod_two_eq_zero_or_one s with hs | hs <;>
      rcases Int.emod_two_eq_zero_or_one (f : ℤ) with hf2 | hf2 <;>
      rcases Int.emod_two_eq_zero_or_one d with hd2 | hd2 <;>
      simp [pow_two, Int.mul_emod, Int.sub_emod, hs, hf2, hd2] at hsq ⊢
  exact Int.dvd_of_emod_eq_zero hmod2

lemma four_dvd_sq_sub_of_mod_four {d : ℤ} (hd : d % 4 = 0 ∨ d % 4 = 1) :
    (4 : ℤ) ∣ d ^ 2 - d := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d = 4 * k ∨ d = 4 * k + 1 := ⟨d / 4, by omega⟩
  rcases hk with rfl | rfl
  · exact ⟨4 * k ^ 2 - k, by ring⟩
  · exact ⟨4 * k ^ 2 + k, by ring⟩

lemma two_dvd_elemDisc_sub_trdZ (y : O) : (2 : ℤ) ∣ elemDisc y - trdZ y := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, trdZ y = 2 * k ∨ trdZ y = 2 * k + 1 := ⟨trdZ y / 2, by omega⟩
  unfold elemDisc
  rcases hk with h | h <;> rw [h]
  · exact ⟨2 * k ^ 2 - k - 2 * nrdZ y, by ring⟩
  · exact ⟨2 * k ^ 2 + k - 2 * nrdZ y, by ring⟩

noncomputable def traceNormToSigma (hO : IntOrder O) {s : ℤ} {m : ℕ}
    (hs : s ^ 2 < 4 * (m : ℤ))
    (x : {x : O // trdZ x = s ∧ nrdZ x = (m : ℤ)}) :
    Σ f : ValidConductor s m, OptEmb O ((s ^ 2 - 4 * (m : ℤ)) / (f.1 : ℤ) ^ 2) f.2.2.2 :=
  have hx_disc : elemDisc x.1 = s ^ 2 - 4 * (m : ℤ) := by rw [elemDisc, x.2.1, x.2.2]
  have hx_neg : elemDisc x.1 < 0 := by linarith
  have hsat := exists_primitive_of_elemDisc_neg hO hx_neg
  let f := elemConductor O x.1
  have hf_valid : f ∈ ValidConductor s m := by
    obtain ⟨_, y, _, _, hmul, hopt, _, hmod⟩ := hsat
    refine ⟨elemConductor_pos hO hx_neg, ?_, ?_⟩
    · rw [← hx_disc]; exact ⟨elemDisc y, hmul⟩
    · rw [← hx_disc, ← optDisc, ← hopt]; exact hmod
  let d : ℤ := (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2
  have hd_neg : d < 0 := disc_div_sq_neg hs hf_valid
  have hd_eq : d = optDisc O x.1 := by rw [optDisc, hx_disc]
  have hsat_spec := hsat.choose_spec
  let y := hsat_spec.choose
  have hy_all := hsat_spec.choose_spec
  have hy_prim : IsPrimitive O y := hy_all.2.1
  have hy_disc : elemDisc y = d := hy_all.2.2.2.1.trans hd_eq.symm
  have h2dvd : (2 : ℤ) ∣ d - trdZ y := hy_disc ▸ two_dvd_elemDisc_sub_trdZ y
  let k : ℤ := (d - trdZ y) / 2
  let y' : O := y + (k : O)
  have hy'_tr : trdZ y' = d := by
    rw [trdZ_add_intCast hO, Int.mul_ediv_cancel' h2dvd]; ring
  have hy'_disc : elemDisc y' = d := by
    rw [elemDisc_add_intCast hO, hy_disc]
  have hd4 : (4 : ℤ) ∣ d ^ 2 - d := four_dvd_sq_sub_of_mod_four hf_valid.2.2
  have hy'_nr : nrdZ y' = (d ^ 2 - d) / 4 := by
    have h1 : d ^ 2 - 4 * nrdZ y' = d := by
      calc d ^ 2 - 4 * nrdZ y' = trdZ y' ^ 2 - 4 * nrdZ y' := by rw [hy'_tr]
        _ = elemDisc y' := rfl
        _ = d := hy'_disc
    have h2 : 4 * nrdZ y' = 4 * ((d ^ 2 - d) / 4) := by
      rw [Int.mul_ediv_cancel' hd4]; linarith
    omega
  have hy'_prim : IsPrimitive O y' := (isPrimitive_add_intCast k).mpr hy_prim
  ⟨⟨f, hf_valid⟩, (optEmbEquivPrimitive hO hd_neg hf_valid.2.2).symm ⟨y', hy'_tr, hy'_nr, hy'_prim⟩⟩

noncomputable def sigmaToTraceNorm (hO : IntOrder O) {s : ℤ} {m : ℕ}
    (hs : s ^ 2 < 4 * (m : ℤ)) :
    (Σ f : ValidConductor s m,
      OptEmb O ((s ^ 2 - 4 * (m : ℤ)) / (f.1 : ℤ) ^ 2) f.2.2.2) →
      {x : O // trdZ x = s ∧ nrdZ x = (m : ℤ)}
  | ⟨⟨f, hf⟩, φ⟩ =>
    let d : ℤ := (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2
    have hd_neg : d < 0 := disc_div_sq_neg hs hf
    let y' := optEmbEquivPrimitive hO hd_neg hf.2.2 φ
    let c : ℤ := (s - (f : ℤ) * d) / 2
    let x : O := (f : ℤ) • y'.1 + (c : O)
    have htr : trdZ x = s := by
      rw [trdZ_add_intCast hO, trdZ_zsmul hO, y'.2.1,
        Int.mul_ediv_cancel' (two_dvd_sub_mul_disc hf)]
      ring
    have hdisc : elemDisc x = s ^ 2 - 4 * (m : ℤ) := by
      have hd4 : (4 : ℤ) ∣ d ^ 2 - d := four_dvd_sq_sub_of_mod_four hf.2.2
      have hy'_disc : elemDisc y'.1 = d := by
        rw [elemDisc, y'.2.1, y'.2.2.1, Int.mul_ediv_cancel' hd4]; ring
      rw [elemDisc_eq_mul_sq hO (x := x) (y := y'.1) (a := c) (k := (f : ℤ)) (by simp [x]),
        hy'_disc, Int.mul_ediv_cancel' hf.2.1]
    have hnr : nrdZ x = (m : ℤ) := by
      unfold elemDisc at hdisc
      rw [htr] at hdisc
      linarith
    ⟨x, htr, hnr⟩

theorem sigmaToTraceNorm_left_inv (hO : IntOrder O) {s : ℤ} {m : ℕ}
    (hs : s ^ 2 < 4 * (m : ℤ)) (z : {x : O // trdZ x = s ∧ nrdZ x = (m : ℤ)}) :
    sigmaToTraceNorm hO hs (traceNormToSigma hO hs z) = z := by
  rcases z with ⟨x, htr, hnr⟩
  apply Subtype.ext
  apply Subtype.ext
  dsimp only [traceNormToSigma, sigmaToTraceNorm]
  rw [Equiv.apply_symm_apply]
  have hx_disc : elemDisc x = s ^ 2 - 4 * (m : ℤ) := by rw [elemDisc, htr, hnr]
  have hx_neg : elemDisc x < 0 := by linarith
  set hsat := exists_primitive_of_elemDisc_neg hO hx_neg
  set a := hsat.choose
  set y := hsat.choose_spec.choose
  have hy_all := hsat.choose_spec.choose_spec
  set f := elemConductor O x
  set d : ℤ := (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2
  have hxy : x - (a : O) = (f : ℤ) • y := hy_all.1
  have htr_xy : s = (f : ℤ) * trdZ y + 2 * a := by
    have hx_eq : x = (f : ℤ) • y + (a : O) := eq_add_of_sub_eq hxy
    rw [← htr, hx_eq, trdZ_add_intCast hO, trdZ_zsmul hO]
  have hy_disc : elemDisc y = d := by
    rw [hy_all.2.2.2.1, optDisc, hx_disc]
  have h2dvd : (2 : ℤ) ∣ d - trdZ y := hy_disc ▸ two_dvd_elemDisc_sub_trdZ y
  have hca : (f : ℤ) * ((d - trdZ y) / 2) + (s - (f : ℤ) * d) / 2 = a := by
    have h1 : 2 * ((d - trdZ y) / 2) = d - trdZ y := Int.mul_ediv_cancel' h2dvd
    have h2 : 2 * ((s - (f : ℤ) * d) / 2) = s - (f : ℤ) * d := by
      have hdvd : (2 : ℤ) ∣ s - (f : ℤ) * d := by
        have : s - (f : ℤ) * d = 2 * a - (f : ℤ) * (d - trdZ y) := by linarith
        rw [this]
        exact dvd_sub (dvd_mul_right 2 a) (dvd_mul_of_dvd_right h2dvd (f : ℤ))
      exact Int.mul_ediv_cancel' hdvd
    nlinarith
  have hx_eq : x = (f : ℤ) • (y + (((d - trdZ y) / 2 : ℤ) : O)) + (((s - (f : ℤ) * d) / 2 : ℤ) : O) := by
    have h1 : x = (f : ℤ) • y + (a : O) := eq_add_of_sub_eq hxy
    rw [smul_add, add_assoc, h1]
    congr 1
    have : (f : ℤ) • (((d - trdZ y) / 2 : ℤ) : O) + (((s - (f : ℤ) * d) / 2 : ℤ) : O) =
        (((f : ℤ) * ((d - trdZ y) / 2) + (s - (f : ℤ) * d) / 2 : ℤ) : O) := by
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul]
    rw [this, hca]
  exact congrArg Subtype.val hx_eq.symm

theorem sigmaToTraceNorm_injective (hO : IntOrder O) {s : ℤ} {m : ℕ}
    (hs : s ^ 2 < 4 * (m : ℤ)) : Function.Injective (sigmaToTraceNorm hO hs) := by
  rintro ⟨⟨f₁, hf₁⟩, φ₁⟩ ⟨⟨f₂, hf₂⟩, φ₂⟩ heq
  have hx_eq : (sigmaToTraceNorm hO hs ⟨⟨f₁, hf₁⟩, φ₁⟩).1 =
      (sigmaToTraceNorm hO hs ⟨⟨f₂, hf₂⟩, φ₂⟩).1 := congrArg Subtype.val heq
  dsimp only [sigmaToTraceNorm] at hx_eq
  set d₁ : ℤ := (s ^ 2 - 4 * (m : ℤ)) / (f₁ : ℤ) ^ 2
  set d₂ : ℤ := (s ^ 2 - 4 * (m : ℤ)) / (f₂ : ℤ) ^ 2
  set y₁ := optEmbEquivPrimitive hO (disc_div_sq_neg hs hf₁) hf₁.2.2 φ₁
  set y₂ := optEmbEquivPrimitive hO (disc_div_sq_neg hs hf₂) hf₂.2.2 φ₂
  set c₁' : ℤ := (s - (f₁ : ℤ) * d₁) / 2
  set c₂' : ℤ := (s - (f₂ : ℤ) * d₂) / 2
  have hy₁_disc : elemDisc y₁.1 = d₁ := by
    rw [elemDisc, y₁.2.1, y₁.2.2.1, Int.mul_ediv_cancel' (four_dvd_sq_sub_of_mod_four hf₁.2.2)]
    ring
  have hy₂_disc : elemDisc y₂.1 = d₂ := by
    rw [elemDisc, y₂.2.1, y₂.2.2.1, Int.mul_ediv_cancel' (four_dvd_sq_sub_of_mod_four hf₂.2.2)]
    ring
  have hf₁_eq : elemConductor O ((f₁ : ℤ) • y₁.1 + (c₁' : O)) = f₁ :=
    elemConductor_eq_of_primitive hO hf₁.1 y₁.2.2.2 (hy₁_disc.symm ▸ disc_div_sq_neg hs hf₁)
      (a := c₁') (by simp)
  have hf₂_eq : elemConductor O ((f₂ : ℤ) • y₂.1 + (c₂' : O)) = f₂ :=
    elemConductor_eq_of_primitive hO hf₂.1 y₂.2.2.2 (hy₂_disc.symm ▸ disc_div_sq_neg hs hf₂)
      (a := c₂') (by simp)
  have hff : f₁ = f₂ := hf₁_eq ▸ hx_eq ▸ hf₂_eq
  subst hff
  -- Now `f₁ = f₂`, so `d₁ = d₂`, `c₁' = c₂'`, and `(f₁ : ℤ) • y₁.1 = (f₁ : ℤ) • y₂.1`.
  have hsmul : (f₁ : ℤ) • y₁.1 = (f₁ : ℤ) • y₂.1 := add_right_cancel hx_eq
  have hy_eq : y₁.1 = y₂.1 := by
    apply Subtype.ext
    have hq : (f₁ : ℚ) • (y₁.1 : ℍ[ℚ, c₁, 0, c₃]) = (f₁ : ℚ) • (y₂.1 : ℍ[ℚ, c₁, 0, c₃]) := by
      have hval := congrArg Subtype.val hsmul
      rw [AddSubgroupClass.coe_zsmul, AddSubgroupClass.coe_zsmul] at hval
      have h1 : ∀ z : O, ((f₁ : ℤ) • (z : ℍ[ℚ, c₁, 0, c₃])) = (f₁ : ℚ) • (z : ℍ[ℚ, c₁, 0, c₃]) :=
        fun z ↦ by ext <;> simp
      rwa [← h1 y₁.1, ← h1 y₂.1]
    have hfq : (f₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf₁.1.ne'
    have := congrArg ((f₁ : ℚ)⁻¹ • ·) hq
    simpa [smul_smul, inv_mul_cancel₀ hfq] using this
  have hφ : φ₁ = φ₂ := (optEmbEquivPrimitive hO (disc_div_sq_neg hs hf₁) hf₁.2.2).injective
    (Subtype.ext hy_eq)
  rw [hφ]

/-- **Target 1 Bijection**: for `s² < 4m`, elements `x ∈ O` of trace `s` and norm `m` are in
canonical bijection with pairs `(f, φ)` where `f ∈ ValidConductor s m` and `φ` is an optimal
embedding of `O_{(s² − 4m)/f²}` into `O`. -/
noncomputable def traceNormEquivSigmaOptEmb (hO : IntOrder O) {s : ℤ} {m : ℕ}
    (hs : s ^ 2 < 4 * (m : ℤ)) :
    {x : O // trdZ x = s ∧ nrdZ x = (m : ℤ)} ≃
      Σ f : ValidConductor s m, OptEmb O ((s ^ 2 - 4 * (m : ℤ)) / (f.1 : ℤ) ^ 2) f.2.2.2 where
  toFun := traceNormToSigma hO hs
  invFun := sigmaToTraceNorm hO hs
  left_inv := sigmaToTraceNorm_left_inv hO hs
  right_inv := fun w ↦
    sigmaToTraceNorm_injective hO hs (sigmaToTraceNorm_left_inv hO hs (sigmaToTraceNorm hO hs w))

/-- **Finite cardinality version of Target 1** for a positive-definite order with finite norm shells:
summing over `s² < 4m` and `f² ∣ (4m − s²)` with `(s² − 4m)/f² ≡ 0, 1 (mod 4)` counts all
non-scalar elements of `O` of norm `m`. -/
theorem ncard_norm_eq_scalar_add_sum_optEmb (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) (hO : IntOrder O)
    {m : ℕ} (hm : 0 < m) (hfin : {x : O | nrdZ x = (m : ℤ)}.Finite) :
    {x : O | nrdZ x = (m : ℤ)}.ncard =
      (if IsSquare m then 2 else 0) +
        ∑ s ∈ (Finset.Icc (-(2 * m : ℤ)) (2 * m)).filter (fun s ↦ s ^ 2 < 4 * (m : ℤ)),
          ∑ f ∈ (Finset.filter (fun f : ℕ ↦ f ^ 2 ∣ (4 * (m : ℤ) - s ^ 2).toNat)
              ((4 * (m : ℤ) - s ^ 2).toNat).divisors : Finset ℕ),
            if hmod : ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
                (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1) then
              Nat.card (OptEmb O ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2) hmod)
            else 0 := by
  classical
  have : Finite {x : O // nrdZ x = (m : ℤ)} := hfin.to_subtype
  -- Split `{x : O | nrdZ x = m}` into scalar (`trdZ x ^ 2 = 4m`) and non-scalar (`trdZ x ^ 2 < 4m`).
  set S : Set O := {x : O | nrdZ x = (m : ℤ)}
  set S_sc : Set O := {x : O | nrdZ x = (m : ℤ) ∧ trdZ x ^ 2 = 4 * (m : ℤ)}
  set S_ns : Set O := {x : O | nrdZ x = (m : ℤ) ∧ trdZ x ^ 2 < 4 * (m : ℤ)}
  have hS_union : S = S_sc ∪ S_ns := by
    ext x
    simp only [S, S_sc, S_ns, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hle := elemDisc_nonpos hc₁ hc₃ hO x
      rw [elemDisc, hx] at hle
      rcases lt_or_eq_of_le (show trdZ x ^ 2 ≤ 4 * (m : ℤ) by linarith) with hlt | heq
      · exact Or.inr ⟨hx, hlt⟩
      · exact Or.inl ⟨hx, heq⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hS_disj : Disjoint S_sc S_ns := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2, h2.2]
  have hS_sc_fin : S_sc.Finite := hfin.subset fun x hx ↦ hx.1
  have hS_ns_fin : S_ns.Finite := hfin.subset fun x hx ↦ hx.1
  rw [hS_union, Set.ncard_union_eq hS_disj hS_sc_fin hS_ns_fin]
  congr 1
  · -- Scalar part: `if IsSquare m then 2 else 0`
    split_ifs with hsq
    · obtain ⟨k, hk⟩ := hsq
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
      have hS_sc_eq : S_sc = {((k : ℤ) : O), (-(k : ℤ) : O)} := by
        ext x
        simp only [S_sc, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hnr, htr2⟩
          have hdisc0 : elemDisc x = 0 := by rw [elemDisc, hnr]; linarith
          obtain ⟨a, ha⟩ := (elemDisc_eq_zero_iff hc₁ hc₃ hO x).mp hdisc0
          have hxa : x = (a : O) := Subtype.ext (by rw [ha, MassFormula.Residue.coe_intCast])
          have ha2 : a ^ 2 = (k : ℤ) ^ 2 := by
            have h1 : nrdZ (a : O) = a ^ 2 := by
              have := nrdZ_add_intCast hO 0 a
              have h0n : nrdZ (0 : O) = 0 := by
                have : (nrdZ (0 : O) : ℚ) = 0 := by rw [hO.nrdZ_cast]; simp [qnrd]
                exact_mod_cast this
              have h0t : trdZ (0 : O) = 0 := by
                have : (trdZ (0 : O) : ℚ) = 0 := by rw [hO.trdZ_cast]; simp
                exact_mod_cast this
              simpa [h0n, h0t] using this
            rw [hxa, h1, hk] at hnr
            have h' : a ^ 2 = ((k * k : ℕ) : ℤ) := hnr
            push_cast at h'
            linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha2 with rfl | rfl
          · exact Or.inl hxa
          · exact Or.inr hxa
        · rintro (rfl | rfl)
          · have htr1 : trdZ ((k : ℤ) : O) = 2 * (k : ℤ) := by
              have : (trdZ ((k : ℤ) : O) : ℚ) = 2 * (k : ℚ) := by
                rw [hO.trdZ_cast, MassFormula.Residue.coe_intCast]; simp
              exact_mod_cast this
            have hnr1 : nrdZ ((k : ℤ) : O) = (k : ℤ) ^ 2 := by
              have : (nrdZ ((k : ℤ) : O) : ℚ) = (k : ℚ) ^ 2 := by
                rw [hO.nrdZ_cast, MassFormula.Residue.coe_intCast]; simp [qnrd]
              exact_mod_cast this
            rw [htr1, hnr1, hk]; push_cast; constructor <;> ring
          · have htr1 : trdZ ((-(k : ℤ) : ℤ) : O) = -(2 * (k : ℤ)) := by
              have : (trdZ ((-(k : ℤ) : ℤ) : O) : ℚ) = -(2 * (k : ℚ)) := by
                rw [hO.trdZ_cast, MassFormula.Residue.coe_intCast]; simp
              exact_mod_cast this
            have hnr1 : nrdZ ((-(k : ℤ) : ℤ) : O) = (k : ℤ) ^ 2 := by
              have : (nrdZ ((-(k : ℤ) : ℤ) : O) : ℚ) = (k : ℚ) ^ 2 := by
                rw [hO.nrdZ_cast, MassFormula.Residue.coe_intCast]; simp [qnrd]
              exact_mod_cast this
            rw [← Int.cast_neg, htr1, hnr1, hk]; push_cast; constructor <;> ring
      rw [hS_sc_eq, Set.ncard_pair]
      intro heq
      have hre := congrArg (fun z : O ↦ (z : ℍ[ℚ, c₁, 0, c₃]).re) heq
      simp at hre
      exact hk0 hre
    · rw [Set.ncard_eq_zero hS_sc_fin, Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hnr, htr2⟩
      apply hsq
      have hdisc0 : elemDisc x = 0 := by rw [elemDisc, hnr]; linarith
      obtain ⟨a, ha⟩ := (elemDisc_eq_zero_iff hc₁ hc₃ hO x).mp hdisc0
      have hxa : x = (a : O) := Subtype.ext (by rw [ha, MassFormula.Residue.coe_intCast])
      have ha2 : a ^ 2 = (m : ℤ) := by
        have hnr1 : nrdZ (a : O) = a ^ 2 := by
          have : (nrdZ (a : O) : ℚ) = (a : ℚ) ^ 2 := by
            rw [hO.nrdZ_cast, MassFormula.Residue.coe_intCast]; simp [qnrd]
          exact_mod_cast this
        rw [hxa, hnr1] at hnr; exact hnr
      refine ⟨a.natAbs, ?_⟩
      have : (a.natAbs : ℤ) * (a.natAbs : ℤ) = (m : ℤ) := by
        rw [← sq, Int.natAbs_sq]; exact ha2
      exact_mod_cast this.symm
  · -- Non-scalar part: fiber over `s = trdZ x` and apply `traceNormEquivSigmaOptEmb`
    set T := (Finset.Icc (-(2 * m : ℤ)) (2 * m)).filter (fun s ↦ s ^ 2 < 4 * (m : ℤ))
    have hmemT : ∀ s : ℤ, s ∈ T ↔ s ^ 2 < 4 * (m : ℤ) := fun s ↦ by
      simp only [T, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
      · by_contra hle; nlinarith [not_le.mp hle]
      · by_contra hle; nlinarith [not_le.mp hle]
    have hS_ns_eq : S_ns = ⋃ s ∈ T, {x : O | trdZ x = s ∧ nrdZ x = (m : ℤ)} := by
      ext x
      simp only [S_ns, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨hnr, htr⟩
        exact ⟨trdZ x, (hmemT _).mpr htr, rfl, hnr⟩
      · rintro ⟨s, hs, rfl, hnr⟩
        exact ⟨hnr, (hmemT _).mp hs⟩
    have hS_ns_card : S_ns.ncard = ∑ s ∈ T, {x : O | trdZ x = s ∧ nrdZ x = (m : ℤ)}.ncard := by
      rw [Set.ncard_eq_toFinset_card S_ns hS_ns_fin]
      have htoF : hS_ns_fin.toFinset =
          T.biUnion (fun s ↦ (hfin.subset (t := {x : O | trdZ x = s ∧ nrdZ x = (m : ℤ)})
            (fun _ hx ↦ hx.2)).toFinset) := by
        ext x; simp [hS_ns_eq]
      rw [htoF, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        exact (Set.ncard_eq_toFinset_card {x : O | trdZ x = s ∧ nrdZ x = (m : ℤ)} _).symm
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h1 h2
        exact hne (h1.1.symm.trans h2.1)
    rw [hS_ns_card]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s ^ 2 < 4 * (m : ℤ) := (hmemT s).mp hs
    have hfin_s : {x : O | trdZ x = s ∧ nrdZ x = (m : ℤ)}.Finite :=
      hfin.subset fun _ hx ↦ hx.2
    rw [← Nat.card_coe_set_eq]
    change Nat.card {x : O // trdZ x = s ∧ nrdZ x = (m : ℤ)} = _
    rw [Nat.card_congr (traceNormEquivSigmaOptEmb hO hs_lt)]
    set N : ℕ := (4 * (m : ℤ) - s ^ 2).toNat
    have hN_pos : 0 < N := by omega
    have hN_cast : (N : ℤ) = 4 * (m : ℤ) - s ^ 2 := Int.toNat_of_nonneg (by omega)
    set F := N.divisors.filter (fun f ↦ f ^ 2 ∣ N)
    have hF_valid : ∀ f : ℕ, f ∈ ValidConductor s m ↔
        f ∈ F ∧ ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
          (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1) := by
      intro f
      simp only [ValidConductor, F, Set.mem_ofPred_eq, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hf0, hf2, hmod⟩
        have hf2N : f ^ 2 ∣ N := by
          have h1 : (f : ℤ) ^ 2 ∣ (N : ℤ) := by
            rw [hN_cast, show 4 * (m : ℤ) - s ^ 2 = -(s ^ 2 - 4 * (m : ℤ)) by ring]
            exact dvd_neg.mpr hf2
          exact_mod_cast h1
        exact ⟨⟨⟨(dvd_pow_self f two_ne_zero).trans hf2N, hN_pos.ne'⟩, hf2N⟩, hmod⟩
      · rintro ⟨⟨⟨_, _⟩, hf2N⟩, hmod⟩
        have hf0 : 0 < f := by
          by_contra h0
          have hf0' : f = 0 := by omega
          subst hf0'; simp at hf2N; omega
        have hf2 : (f : ℤ) ^ 2 ∣ s ^ 2 - 4 * (m : ℤ) := by
          have h1 : (f : ℤ) ^ 2 ∣ (N : ℤ) := by exact_mod_cast hf2N
          rw [hN_cast] at h1
          have := dvd_neg.mpr h1
          rwa [show -(4 * (m : ℤ) - s ^ 2) = s ^ 2 - 4 * (m : ℤ) by ring] at this
        exact ⟨hf0, hf2, hmod⟩
    -- Convert `Nat.card (Σ f : ValidConductor s m, ...)` to the Finset sum over `F`
    have : Finite {x : O // trdZ x = s ∧ nrdZ x = (m : ℤ)} := hfin_s.to_subtype
    have : Finite (Σ f : ValidConductor s m,
        OptEmb O ((s ^ 2 - 4 * (m : ℤ)) / (f.1 : ℤ) ^ 2) f.2.2.2) :=
      Finite.of_equiv _ (traceNormEquivSigmaOptEmb hO hs_lt)
    set F' : Finset ℕ := F.filter (fun f : ℕ ↦
      (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
        (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1)
    let eF : ValidConductor s m ≃ F' :=
      { toFun := fun ⟨f, hf⟩ ↦ ⟨f, Finset.mem_filter.mpr ((hF_valid f).mp hf)⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨f, (hF_valid f).mpr (Finset.mem_filter.mp hf)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let _ : Fintype (ValidConductor s m) := Fintype.ofEquiv F' eF.symm
    have : ∀ f : ValidConductor s m,
        Finite (OptEmb O ((s ^ 2 - 4 * (m : ℤ)) / (f.1 : ℤ) ^ 2) f.2.2.2) := fun f ↦
      Finite.of_injective
        (fun φ ↦ (⟨f, φ⟩ : Σ g : ValidConductor s m,
          OptEmb O ((s ^ 2 - 4 * (m : ℤ)) / (g.1 : ℤ) ^ 2) g.2.2.2))
        (fun _ _ h ↦ by simpa using h)
    rw [Nat.card_sigma]
    have hsum_F : (∑ f ∈ F,
        if hmod : ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
            (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1) then
          Nat.card (OptEmb O ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2) hmod)
        else 0) =
        ∑ f ∈ F',
          if hmod : ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
              (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1) then
            Nat.card (OptEmb O ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2) hmod)
          else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ F) fun f hf hnf ↦ ?_
      have hnot : ¬ ((s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 0 ∨
          (s ^ 2 - 4 * (m : ℤ)) / (f : ℤ) ^ 2 % 4 = 1) := fun h ↦
        hnf (Finset.mem_filter.mpr ⟨hf, h⟩)
      exact dite_eq_right hnot
    rw [hsum_F]
    refine Finset.sum_bij (fun f _ ↦ f.1) (fun f _ ↦ Finset.mem_filter.mpr ((hF_valid f.1).mp f.2))
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun f hf' ↦ ⟨⟨f, (hF_valid f).mpr (Finset.mem_filter.mp hf')⟩,
        Finset.mem_univ _, rfl⟩) (fun f _ ↦ ?_)
    simp only [f.2.2.2, ↓reduceDIte]

end TraceBijection

end TauTrack.Corners.Embeddings
