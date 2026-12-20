module

public import TauTrack.GrossZagier.QuaternionBrandtSystem
public import TauTrack.ShimuraKohnen.SquareClassAllD
public import TauTrack.Braiding.MetaplecticHoweBridge
public import TauTrack.GrossZagier.TunnellWaldspurger
public import TauTrack.GrossZagier.GrossDefiniteFormula

/-!
# S86 Capstone: Cauchy–Dirichlet × Metaplectic–Howe Framework Unification

This module synthesizes the three S86 framework bridges with S82–S85's Kohnen–Zagier,
Tunnell–Waldspurger, and Gross definite central `L`-value theorems:

1. **Metaplectic Central-Charge-`3` (`Mp₂(ℤ) → Γ₀(4)`) Lattice Formulas for Central `L`-Values**
   (`MetaplecticHoweBridge` + `TunnellWaldspurger` + `GrossDefiniteFormula`):
   * At level `32` (`n ≡ 3 (mod 8)` squarefree), Tunnell's weight-`3/2` coefficient is expressed
     directly by the representation numbers of the rank-`3` even Euclidean lattices
     `tunnellLattice32` and `tunnellLattice8` (both carrying metaplectic central charge
     `gaussSign = 3 : ZMod 8`, `weilRep (s⁴) = -1`), yielding
     `√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1) =
       (π² / 8) · ⟨f₃₂, f₃₂⟩ · (2 · rep(L₃₂, 2n) − rep(L₈, 2n))²`
     and the exact lattice-representation vanishing equivalence
     `L(f₃₂ ⊗ χ_{-n}, 1) = 0 ↔ rep(L₈, 2n) = 2 · rep(L₃₂, 2n)`.
   * At levels `11` (`11a1`) and `37` (`37b1`), Gross's central `L`-value products equal
     `(2π² / 5) · ⟨f₁₁, f₁₁⟩ · (rep(L₁₁,₁, 2|D|) − rep(L₁₁,₂, 2|D|))²` and
     `(4π² / 3) · ⟨f₃₇b, f₃₇b⟩ · (rep(L₃₇,A, 2|D|) − rep(L₃₇,C, 2|D|))²` across all inert negative
     fundamental discriminants `D < 0`, while the `37a1` Brandt eigenvector `![0, 1, -1]`
     annihilates the genus-1 ternary theta map identically (`gross37a1_metaplectic_obstruction`).

2. **Cauchy–Dirichlet Brandt–Bell ↔ Witt Rankin–Selberg Unification (`N = 11, 32, 37`)**
   (`QuaternionBrandtSystem` + `SquareClassAllD`):
   * At every unramified prime `p ∤ N · |D|`, the operator-valued Bell series of the integer
     quaternionic `BrandtSystem` (`brandtTheta11`, `brandtTheta32`, `brandtTheta37`) satisfies
     `(1 - B_p X + p X²) · bell_p(B) = 1`, projects on the cuspidal Brandt eigenvector to the
     weight-`2` `qExpansion` eigenvalue `a_f(p)`, and pairs under TauCeti's big-Witt product with
     `Θ_K`'s Witt vector `teichmuller 1 + teichmuller (χ_D(p))` to reproduce the exact local
     Rankin–Selberg factor of `L(f, s) · L(f ⊗ χ_D, s)`.

3. **Cauchy–Dirichlet Square-Class Ray Module (`S57(g)`) ↔ All-Discriminant Kohnen–Zagier**
   (`SquareClassAllD`):
   * Combines two-sided Dirichlet inversion `chiDTwistAF * chiDTwistInvAF = 1` in
     `ArithmeticFunction ℂ` with Kohnen–Zagier (1981, Corollary 1) for every non-fundamental
     discriminant `|D| m²` (`m ≥ 1`) across all six 1D level-one cusp spaces
     (`S₁₂, S₁₆, S₁₈, S₂₀, S₂₂, S₂₆`).
-/

@[expose] public section

open Complex ModularForm UpperHalfPlane PowerSeries Matrix
open scoped MatrixGroups BigOperators

namespace TauTrack.GrossZagier.FrameworkUnification

open TauTrack.GrossZagier
open TauTrack.GrossZagier.QuaternionBrandtSystem
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.GrossZagier.TunnellWaldspurger
open TauTrack.GrossZagier.GrossDefiniteFormula
open TauTrack.Braiding.MetaplecticHoweBridge
open TauTrack.ShimuraKohnen
open TauTrack.ShimuraKohnen.SquareClassAllD
open TauTrack.ShimuraKohnen.PosPlusSpace
open TauTrack.Siegel.Tunnell
open TauTrack.S75.TwistFricke (chiD)

/-! ## Pillar I: Metaplectic Central-Charge-`3` Lattice Formulas for Central `L`-Values -/

private lemma finsum_one_eq_ncard {S : Set (ℤ × ℤ × ℤ)} (hS : S.Finite) :
    (∑ᶠ v ∈ S, (1 : ℤ)) = (S.ncard : ℤ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card S hS]

private lemma ternSet_tunnellMat8_eq (n : ℕ) :
    ternSet tunnellMat8 (n : ℤ) =
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (n : ℤ)} := by
  ext ⟨x, y, z⟩
  have htf : tf tunnellMat8 x y z = x ^ 2 + 2 * y ^ 2 + 8 * z ^ 2 := by
    simp [tf, tunnellMat8]
    ring
  simp only [ternSet, Set.mem_ofPred_eq, htf]

private lemma ternSet_tunnellMat32_eq (n : ℕ) :
    ternSet tunnellMat32 (n : ℤ) =
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = (n : ℤ)} := by
  ext ⟨x, y, z⟩
  have htf : tf tunnellMat32 x y z = x ^ 2 + 2 * y ^ 2 + 32 * z ^ 2 := by
    simp [tf, tunnellMat32]
    ring
  simp only [ternSet, Set.mem_ofPred_eq, htf]

private lemma finite_ternSet (S : Matrix (Fin 3) (Fin 3) ℤ) [PosDefTernary S] (n : ℕ) :
    (ternSet S (n : ℤ)).Finite := by
  refine ((ZLattice.finite_shell (evenTernaryLattice S) (2 * (n : ℝ))).preimage
    (ternaryLatticeVec_injective S).injOn).subset fun v hv ↦ ?_
  rw [Set.mem_preimage, ZLattice.mem_shell]
  refine ⟨ternaryLatticeVec_mem S v, ?_⟩
  rw [norm_sq_ternaryLatticeVec v, hv]
  norm_cast

/-- **Metaplectic representation-number formula for Tunnell's weight-`3/2` coefficients**:
for every odd `n`, twice the `n`-th coefficient of `η(8z)η(16z)θ(2z)` equals
`2 · rep(tunnellLattice32, 2n) − rep(tunnellLattice8, 2n)` on the rank-`3` even Euclidean lattices
of central charge `3 ∈ ZMod 8`. -/
theorem two_mul_tunnellCoeff_eq_metaplecticRep {n : ℕ} (hn : Odd n) :
    2 * (tunnellSeries 1).coeff n =
      2 * (ZLattice.representationNumber tunnellLattice32 (2 * (n : ℝ)) : ℤ) -
        (ZLattice.representationNumber tunnellLattice8 (2 * (n : ℝ)) : ℤ) := by
  have h2 := two_mul_coeff_tunnellSeries 1 hn
  simp only [Nat.cast_one, mul_one] at h2
  have h32f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = (n : ℤ)}.Finite := by
    rw [← ternSet_tunnellMat32_eq n]
    exact finite_ternSet tunnellMat32 n
  have h8f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (n : ℤ)}.Finite := by
    rw [← ternSet_tunnellMat8_eq n]
    exact finite_ternSet tunnellMat8 n
  rw [finsum_one_eq_ncard h32f, finsum_one_eq_ncard h8f, ← ternSet_tunnellMat32_eq n,
    ← ternSet_tunnellMat8_eq n, ← representationNumber_evenTernaryLattice tunnellMat32 n,
    ← representationNumber_evenTernaryLattice tunnellMat8 n] at h2
  exact h2

/-- **Tunnell–Waldspurger (`n ≡ 3 (mod 8)`) in the `(O(3), Mp₂(ℤ))` metaplectic lattice framework**:
unifies central charge `gaussSign = 3 : ZMod 8` (`s⁴ ↦ -1`) on `tunnellLattice8` and
`tunnellLattice32` with the central `L`-value product `√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1)`. -/
theorem tunnell_waldspurger_metaplectic_lattice {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    (TauTrack.Braiding.latticeModule isEven_tunnellLattice8).gaussSign = (3 : ZMod 8) ∧
    (TauTrack.Braiding.latticeModule isEven_tunnellLattice32).gaussSign = (3 : ZMod 8) ∧
    (Real.sqrt (n : ℝ) : ℂ) * ModularForm.L two_pos eta32FormGamma0 1 *
        ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      ((Real.pi : ℂ) ^ 2 / 8) *
        peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) *
        (2 * (ZLattice.representationNumber tunnellLattice32 (2 * (n : ℝ)) : ℂ) -
          (ZLattice.representationNumber tunnellLattice8 (2 * (n : ℝ)) : ℂ)) ^ 2 := by
  refine ⟨gaussSign_tunnellLattice8, gaussSign_tunnellLattice32, ?_⟩
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have hrep : (2 : ℂ) * (((tunnellSeries 1).coeff n : ℤ) : ℂ) =
      2 * (ZLattice.representationNumber tunnellLattice32 (2 * (n : ℝ)) : ℂ) -
        (ZLattice.representationNumber tunnellLattice8 (2 * (n : ℝ)) : ℂ) := by
    exact_mod_cast two_mul_tunnellCoeff_eq_metaplecticRep hodd
  rw [tunnell_waldspurger_mod8_eq_3 hn_sq hn8 hD_fund, ← hrep]
  ring

/-- **Tunnell's congruent-number vanishing criterion (`n ≡ 3 (mod 8)`) on metaplectic Euclidean
lattices**: `L(f₃₂ ⊗ χ_{-n}, 1) = 0` if and only if the norm-`2n` shell of `tunnellLattice8` has
twice the cardinality of the norm-`2n` shell of `tunnellLattice32`. -/
theorem L_twist_eta32_one_eq_zero_iff_metaplecticRep {n : ℕ} (hn_sq : Squarefree n)
    (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      GrossHeightTunnell.isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 = 0 ↔
      ZLattice.representationNumber tunnellLattice8 (2 * (n : ℝ)) =
        2 * ZLattice.representationNumber tunnellLattice32 (2 * (n : ℝ)) := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have hrep := two_mul_tunnellCoeff_eq_metaplecticRep hodd
  dsimp only [tunnellLattice8, tunnellLattice32] at hrep ⊢
  rw [L_twist_eta32_one_eq_zero_iff hn_sq hn8 hD_fund]
  omega

/-- **Gross's definite central `L`-value formula at level `11` (`11a1`) on metaplectic Euclidean
lattices**: for every negative fundamental discriminant `D < 0` with `χ_D(11) = -1`,
`√|D| · L(f₁₁, 1) · L(f₁₁ ⊗ χ_D, 1)` is given directly by the squared shell-count difference of the
rank-`3` metaplectic lattices `grossLattice11_1` and `grossLattice11_2` (`gaussSign = 3`). -/
theorem gross_definite_formula_11_metaplectic_lattice {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    (TauTrack.Braiding.latticeModule isEven_grossLattice11_1).gaussSign = (3 : ZMod 8) ∧
    (TauTrack.Braiding.latticeModule isEven_grossLattice11_2).gaussSign = (3 : ZMod 8) ∧
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.eta11Form 1 *
        ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 =
      (2 * (Real.pi : ℂ) ^ 2 / 5) *
        peterssonInnerCosetsMF TauTrack.eta11Form (CuspForm.toModularFormₗ TauTrack.eta11Form) *
        ((ZLattice.representationNumber grossLattice11_1 (2 * (D.natAbs : ℝ)) : ℂ) -
          (ZLattice.representationNumber grossLattice11_2 (2 * (D.natAbs : ℝ)) : ℂ)) ^ 2 := by
  refine ⟨gaussSign_grossLattice11_1, gaussSign_grossLattice11_2, ?_⟩
  have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
  have hD_eq : -(D.natAbs : ℤ) = D := by omega
  have hm : (grossM11 D : ℂ) =
      (ZLattice.representationNumber grossLattice11_1 (2 * (D.natAbs : ℝ)) : ℂ) -
        (ZLattice.representationNumber grossLattice11_2 (2 * (D.natAbs : ℝ)) : ℂ) := by
    have hz := grossThetaDiff11_coeff_eq_grossM11 hpos
    rw [hD_eq, ← representationNumber_evenTernaryLattice S1 D.natAbs,
      ← representationNumber_evenTernaryLattice S2 D.natAbs] at hz
    exact_mod_cast hz.symm
  rw [gross_definite_formula_11 hD_neg hD_fund hχ11, hm]

/-- **Exact metaplectic lattice vanishing equivalence at level `11` (`11a1`)**:
`L(f₁₁ ⊗ χ_D, 1) = 0 ↔ rep(grossLattice11_1, 2|D|) = rep(grossLattice11_2, 2|D|)`. -/
theorem L_twist_eta11_one_eq_zero_iff_metaplecticRep {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ11 : chiD hD_fund (11 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 11 hD_fund TauTrack.eta11Form) 1 = 0 ↔
      ZLattice.representationNumber grossLattice11_1 (2 * (D.natAbs : ℝ)) =
        ZLattice.representationNumber grossLattice11_2 (2 * (D.natAbs : ℝ)) := by
  have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
  have hD_eq : -(D.natAbs : ℤ) = D := by omega
  have hz := grossThetaDiff11_coeff_eq_grossM11 hpos
  rw [hD_eq, ← representationNumber_evenTernaryLattice S1 D.natAbs,
    ← representationNumber_evenTernaryLattice S2 D.natAbs] at hz
  dsimp only [grossLattice11_1, grossLattice11_2]
  rw [L_twist_eta11_one_eq_zero_iff hD_neg hD_fund hχ11]
  omega

/-- **Gross's definite central `L`-value formula at level `37` (`37b1`) on metaplectic Euclidean
lattices**: for every negative fundamental discriminant `D < 0` with `χ_D(37) = -1`,
`√|D| · L(f₃₇b, 1) · L(f₃₇b ⊗ χ_D, 1)` is given directly by the squared shell-count difference of
the rank-`3` metaplectic lattices `grossLattice37_A` and `grossLattice37_C` (`gaussSign = 3`). -/
theorem gross_definite_formula_37b_metaplectic_lattice {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    (TauTrack.Braiding.latticeModule isEven_grossLattice37_A).gaussSign = (3 : ZMod 8) ∧
    (TauTrack.Braiding.latticeModule isEven_grossLattice37_C).gaussSign = (3 : ZMod 8) ∧
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos TauTrack.S52.cusp37b 1 *
        ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 =
      (4 * (Real.pi : ℂ) ^ 2 / 3) *
        peterssonInnerCosetsMF TauTrack.S52.cusp37b
          (CuspForm.toModularFormₗ TauTrack.S52.cusp37b) *
        ((ZLattice.representationNumber grossLattice37_A (2 * (D.natAbs : ℝ)) : ℂ) -
          (ZLattice.representationNumber grossLattice37_C (2 * (D.natAbs : ℝ)) : ℂ)) ^ 2 := by
  refine ⟨gaussSign_grossLattice37_A, gaussSign_grossLattice37_C, ?_⟩
  have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
  have hD_eq : -(D.natAbs : ℤ) = D := by omega
  have hm : (grossM D : ℂ) =
      (ZLattice.representationNumber grossLattice37_A (2 * (D.natAbs : ℝ)) : ℂ) -
        (ZLattice.representationNumber grossLattice37_C (2 * (D.natAbs : ℝ)) : ℂ) := by
    have hz := grossThetaDiff37_coeff_eq_grossM hpos
    rw [hD_eq, ← representationNumber_evenTernaryLattice SA D.natAbs,
      ← representationNumber_evenTernaryLattice SC D.natAbs] at hz
    exact_mod_cast hz.symm
  rw [gross_definite_formula_37b hD_neg hD_fund hχ37, hm]

/-- **Exact metaplectic lattice vanishing equivalence at level `37` (`37b1`)**:
`L(f₃₇b ⊗ χ_D, 1) = 0 ↔ rep(grossLattice37_A, 2|D|) = rep(grossLattice37_C, 2|D|)`. -/
theorem L_twist_cusp37b_one_eq_zero_iff_metaplecticRep {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχ37 : chiD hD_fund (37 : ZMod D.natAbs) = -1) :
    ModularForm.L two_pos (twistChiD 37 hD_fund TauTrack.S52.cusp37b) 1 = 0 ↔
      ZLattice.representationNumber grossLattice37_A (2 * (D.natAbs : ℝ)) =
        ZLattice.representationNumber grossLattice37_C (2 * (D.natAbs : ℝ)) := by
  have hpos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
  have hD_eq : -(D.natAbs : ℤ) = D := by omega
  have hz := grossThetaDiff37_coeff_eq_grossM hpos
  rw [hD_eq, ← representationNumber_evenTernaryLattice SA D.natAbs,
    ← representationNumber_evenTernaryLattice SC D.natAbs] at hz
  dsimp only [grossLattice37_A, grossLattice37_C]
  rw [L_twist_cusp37b_one_eq_zero_iff hD_neg hD_fund hχ37]
  omega

/-- **Genus-1 Waldspurger obstruction for `37a1` (`L(37a1, 1) = 0`, sign `-1`)**:
while `(0, 1, -1)` is a genuine `brandtTheta37` eigenvector with eigenvalue `a_m(37a1)` for every
`m : ℕ`, the Atkin–Lehner `j₃₇`-conjugacy between `R₂⁰` and `R₃⁰` makes their genus-1 ternary theta
series identical (`grossTernaryTheta37 1 = grossTernaryTheta37 2`), annihilating the genus-1
Waldspurger lift and forcing `37a1` to appear first at genus 2 (S87). -/
theorem gross37a1_metaplectic_obstruction (m : ℕ) :
    brandtTheta37.B m *ᵥ ![0, 1, -1] = eigA m • ![0, 1, -1] ∧
    (qExpansion 1 TauTrack.S52.cusp37a).coeff m = (eigA m : ℂ) ∧
    grossTernaryTheta37 1 = grossTernaryTheta37 2 ∧
    ∑ i : Fin 3,
      ((![(0 : ℚ), 1, -1] i) / (brandtTheta37.w i : ℚ)) • grossTernaryTheta37 i = 0 :=
  ⟨brandtTheta37_mulVec_a m, qExpansion_cusp37a_coeff_eq_eigA m,
    grossTernaryTheta37_one_eq_two, brandtTheta37_a1_ternaryTheta_vanishes⟩

/-! ## Pillar II: Cauchy–Dirichlet Brandt–Bell ↔ Witt Rankin–Selberg Unification -/

/-- **Level `11` (`11a1`) Brandt–Bell ↔ Witt Rankin–Selberg unification**:
at every unramified prime `p ∤ 11 · |D|`, the operator-valued Bell series of the quaternionic
`BrandtSystem` `brandtTheta11` inverts `1 - B_p X + p X²`, acts on the cuspidal eigenvector
`![2, -3]` by `[q^p] f₁₁`, and pairs in `BigWittVector ⊤ ℂ` with `Θ_K` to yield the local
Rankin–Selberg factor of `L(f₁₁, s) · L(f₁₁ ⊗ χ_D, s)`. -/
theorem brandtBell_witt_unification_11 {p : ℕ} (hp : p.Prime) (hp11 : p ≠ 11)
    {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = (qExpansion 1 TauTrack.eta11Form).coeff p)
    (hprod : α * β = (p : ℂ)) {s : ℂ} (hs : 3 < s.re) :
    (1 - C (brandtTheta11.B p) * X +
        C ((p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * X ^ 2) *
      CauchyDirichlet.bellOf (fun e ↦ brandtTheta11.B (p ^ e)) = 1 ∧
    ((brandtTheta11.B p).map (Int.cast : ℤ → ℂ)).mulVec ![(2 : ℂ), -3] =
      (qExpansion 1 TauTrack.eta11Form).coeff p • ![(2 : ℂ), -3] ∧
    (1 - etaND 11 hD p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
        (∑' e : ℕ,
          LSeries.term (fun n ↦ rK hD n * (qExpansion 1 TauTrack.eta11Form).coeff n) s (p ^ e)) =
      (1 - (qExpansion 1 TauTrack.eta11Form).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ *
        (1 - chiD hD p * (qExpansion 1 TauTrack.eta11Form).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
  have hp11_dvd : ¬ p ∣ 11 := fun hd ↦
    hp11 (((Nat.dvd_prime (by decide : Nat.Prime 11)).mp hd).resolve_left hp.ne_one)
  exact ⟨brandtTheta11_bell_mul hp hp11_dvd, brandtTheta11_mulVec_cusp_qExpansion p,
    (wittSeries_rankinSelberg_eta11Form hp hp11 hD hpD hsum hprod hs).2⟩

/-- **Level `32` (`E₃₂`) Brandt–Bell ↔ Witt Rankin–Selberg unification**:
at every odd prime `p ∤ |D|`, the operator-valued Bell series of `brandtTheta32` inverts
`1 - B_p X + p X²`, acts on `![3, -1]` by `[q^p] f₃₂`, and pairs in `BigWittVector ⊤ ℂ` with `Θ_K`
to yield the local Rankin–Selberg factor of `L(f₃₂, s) · L(f₃₂ ⊗ χ_D, s)`. -/
theorem brandtBell_witt_unification_32 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = (qExpansion 1 eta32FormGamma0).coeff p)
    (hprod : α * β = (p : ℂ)) {s : ℂ} (hs : 3 < s.re) :
    (1 - C (brandtTheta32.B p) * X +
        C ((p : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * X ^ 2) *
      CauchyDirichlet.bellOf (fun e ↦ brandtTheta32.B (p ^ e)) = 1 ∧
    ((brandtTheta32.B p).map (Int.cast : ℤ → ℂ)).mulVec ![(3 : ℂ), -1] =
      (qExpansion 1 eta32FormGamma0).coeff p • ![(3 : ℂ), -1] ∧
    (1 - etaND 32 hD p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
        (∑' e : ℕ,
          LSeries.term (fun n ↦ rK hD n * (qExpansion 1 eta32FormGamma0).coeff n) s (p ^ e)) =
      (1 - (qExpansion 1 eta32FormGamma0).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ *
        (1 - chiD hD p * (qExpansion 1 eta32FormGamma0).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
  have hp32_dvd : ¬ p ∣ 32 := fun hd ↦ by
    have hd2 : p ∣ 2 ^ 5 := hd
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd2)).resolve_left hp.ne_one)
  exact ⟨brandtTheta32_bell_mul hp hp32_dvd, brandtTheta32_mulVec_cusp_qExpansion p,
    (wittSeries_rankinSelberg_eta32FormGamma0 hp hp2 hD hpD hsum hprod hs).2⟩

/-- **Level `37` (`37b1`) Brandt–Bell ↔ Witt Rankin–Selberg unification**:
at every unramified prime `p ∤ 37 · |D|`, the operator-valued Bell series of `brandtTheta37` inverts
`1 - B_p X + p X²`, acts on `![2, -1, -1]` by `[q^p] f₃₇b`, and pairs in `BigWittVector ⊤ ℂ` with
`Θ_K` to yield the local Rankin–Selberg factor of `L(f₃₇b, s) · L(f₃₇b ⊗ χ_D, s)`. -/
theorem brandtBell_witt_unification_37b {p : ℕ} (hp : p.Prime) (hp37 : p ≠ 37)
    {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D) (hpD : ¬ p ∣ D.natAbs)
    {α β : ℂ} (hsum : α + β = (qExpansion 1 TauTrack.S52.cusp37b).coeff p)
    (hprod : α * β = (p : ℂ)) {s : ℂ} (hs : 3 < s.re) :
    (1 - C (brandtTheta37.B p) * X +
        C ((p : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) * X ^ 2) *
      CauchyDirichlet.bellOf (fun e ↦ brandtTheta37.B (p ^ e)) = 1 ∧
    brandtTheta37.B p *ᵥ ![2, -1, -1] = eigB p • ![2, -1, -1] ∧
    (qExpansion 1 TauTrack.S52.cusp37b).coeff p = (eigB p : ℂ) ∧
    (1 - etaND 37 hD p * (p : ℂ) ^ (-(2 * s - 1)))⁻¹ *
        (∑' e : ℕ,
          LSeries.term (fun n ↦ rK hD n * (qExpansion 1 TauTrack.S52.cusp37b).coeff n) s (p ^ e)) =
      (1 - (qExpansion 1 TauTrack.S52.cusp37b).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ *
        (1 - chiD hD p * (qExpansion 1 TauTrack.S52.cusp37b).coeff p * (p : ℂ) ^ (-s) +
          (p : ℂ) ^ (1 - 2 * s))⁻¹ := by
  have hp37_dvd : ¬ p ∣ 37 := fun hd ↦
    hp37 (((Nat.dvd_prime (by decide : Nat.Prime 37)).mp hd).resolve_left hp.ne_one)
  exact ⟨brandtTheta37_bell_mul hp hp37_dvd, brandtTheta37_mulVec_b p,
    qExpansion_cusp37b_coeff_eq_eigB p,
    (wittSeries_rankinSelberg_cusp37b hp hp37 hD hpD hsum hprod hs).2⟩

/-! ## Pillar III: Cauchy–Dirichlet Square-Class Ray Module (`S57(g)`) ↔ All-`D m²` Kohnen–Zagier -/

/-- **Unified `S57(g)` Dirichlet-algebra square-class inversion and Kohnen–Zagier Corollary 1**
across all six 1D level-one cusp spaces (`S₁₂ = ℂΔ`, `S₁₆ = ℂΔE₄`, `S₂₀ = ℂΔE₄²` for fundamental
`D_+ > 0` incl. `D_+ = 1`; `S₁₈ = ℂΔE₆`, `S₂₂ = ℂΔE₄E₆`, `S₂₆ = ℂΔE₄²E₆` for fundamental
`D_- < 0`) and every conductor `m ≥ 1`. -/
theorem kohnenZagier_allSix_squareClass_package
    {Dp Dn : ℤ} (hDp : Int.IsFundamentalDiscr Dp) (hDp_pos : 0 < Dp) [NeZero Dp.natAbs]
    (hDn : Int.IsFundamentalDiscr Dn) (hDn_neg : Dn < 0) [NeZero Dn.natAbs]
    {m : ℕ} (hm : 1 ≤ m) :
    (∀ lam : ℕ, chiDTwistAF Dp hDp lam * chiDTwistInvAF Dp hDp lam = 1 ∧
      chiDTwistAF Dn hDn lam * chiDTwistInvAF Dn hDn lam = 1) ∧
    (hSix.coeff (Dp.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm hSix : ℂ) =
      kzRayFactor Dp hDp 6 deltaAF m ^ 2 * ((Nat.factorial 5 : ℂ) / (Real.pi : ℂ) ^ 6) *
        (((Dp.natAbs : ℝ) ^ ((11 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 12) (twistOne (chiD hDp) deltaForm) 6 /
        (petOne deltaForm : ℂ)) ∧
    (hEight.coeff (Dp.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm hEight : ℂ) =
      kzRayFactor Dp hDp 8 deltaE4AF m ^ 2 * ((Nat.factorial 7 : ℂ) / (Real.pi : ℂ) ^ 8) *
        (((Dp.natAbs : ℝ) ^ ((15 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 16) (twistOne (chiD hDp) deltaE4Form) 8 /
        (petOne deltaE4Form : ℂ)) ∧
    (hTenPos.coeff (Dp.natAbs * m ^ 2) ^ 2 / (plusPetPosNorm hTenPos : ℂ) =
      kzRayFactor Dp hDp 10 deltaE4SqAF m ^ 2 * ((Nat.factorial 9 : ℂ) / (Real.pi : ℂ) ^ 10) *
        (((Dp.natAbs : ℝ) ^ ((19 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L (by norm_num : (0 : ℤ) < 20) (twistOne (chiD hDp) deltaE4SqForm) 10 /
        (petOne deltaE4SqForm : ℂ)) ∧
    (hTen.coeff (Dn.natAbs * m ^ 2) ^ 2 / (plusPet hTen : ℂ) =
      kzRayFactor Dn hDn 9 deltaE6AF m ^ 2 * ((Nat.factorial 8 : ℂ) / (Real.pi : ℂ) ^ 9) *
        (((Dn.natAbs : ℝ) ^ ((17 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L eighteen_pos (twistOne (chiD hDn) deltaE6) 9 /
        (petOne deltaE6 : ℂ)) ∧
    (hTwelve.coeff (Dn.natAbs * m ^ 2) ^ 2 / (plusPetK (m := 6) hTwelve : ℂ) =
      kzRayFactor Dn hDn 11 deltaE10AF m ^ 2 * ((Nat.factorial 10 : ℂ) / (Real.pi : ℂ) ^ 11) *
        (((Dn.natAbs : ℝ) ^ ((21 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L twentyTwo_pos (twistOne (chiD hDn) deltaE10) 11 /
        (petOne deltaE10 : ℂ)) ∧
    (hFourteen.coeff (Dn.natAbs * m ^ 2) ^ 2 / (plusPetK (m := 7) hFourteen : ℂ) =
      kzRayFactor Dn hDn 13 deltaE14AF m ^ 2 * ((Nat.factorial 12 : ℂ) / (Real.pi : ℂ) ^ 13) *
        (((Dn.natAbs : ℝ) ^ ((25 : ℝ) / 2) : ℝ) : ℂ) *
        ModularForm.L twentySix_pos (twistOne (chiD hDn) deltaE14) 13 /
        (petOne deltaE14 : ℂ)) :=
  ⟨fun lam ↦ ⟨chiDTwistAF_mul_chiDTwistInvAF hDp lam, chiDTwistAF_mul_chiDTwistInvAF hDn lam⟩,
    kohnenZagierDeltaSquareClassAllD hDp hDp_pos hm,
    kohnenZagierDeltaE4SquareClassAllD hDp hDp_pos hm,
    kohnenZagierDeltaE4SqSquareClassAllD hDp hDp_pos hm,
    kohnenZagierTenSquareClassAllD hDn hDn_neg hm,
    kohnenZagierTwelveSquareClassAllD hDn hDn_neg hm,
    kohnenZagierFourteenSquareClassAllD hDn hDn_neg hm⟩

end TauTrack.GrossZagier.FrameworkUnification
