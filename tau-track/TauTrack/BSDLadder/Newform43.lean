module

public import TauTrack.BSDLadder.Theta43
public import TauTrack.Siegel.EvenQuatGramCusp
public import TauTrack.S51.AnalyticHalf37
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Boundary
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimePower
import all TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
import all TauCeti.NumberTheory.ModularForms.DiamondOperators
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import all TauCeti.NumberTheory.QuadraticOrder.Basic
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauTrack.Braiding.Parity
import all TauTrack.Hub.ConductorTower
import all TauTrack.S52.Theta37
import all TauTrack.S54.Gauss32
import all TauTrack.Siegel.EvenQuatGram
import all TauTrack.Siegel.EvenQuatGramCusp
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# The newform of level 43 with sign `−1` as `(θ_2 − θ_3)/2`, a TauCeti `Newform 43 2`

The quaternion algebra ramified at `43` and `∞` has class number 4; the two-sided prime above 43
exchanges the classes `I_2` and `I_3` (`PrimeLevelDuality/Level43.lean`). Let `θ_j` be the theta
series of the lattice `g 2 j = I_2⁻¹ I_j`, a modular form of weight 2 on `Γ₀(43)`
(`EvenQuatGram.thetaForm`). The form

  `f₄₃ = (θ_2 − θ_3)/2 = q − 2q² − 2q³ + 2q⁴ − 4q⁵ + 4q⁶ + q⁹ + 8q¹⁰ + 3q¹¹ − 4q¹² − 5q¹³ + ⋯`

(`an43`, `Theta43.lean`) is the newform of the elliptic curve 43a1, `y² + y = x³ + x²`
(`X0FortyThreeCurve.lean` for the comparison with the curve; nothing about the curve is used here).

* `cusp43`: `f₄₃` as a cusp form on `Γ₀(43)` (`EvenQuatGram.halfDiffCusp`: the two theta series
  have the same constant term at both cusps).
* `qExpansion_cusp43_coeff`, `qExpansion_cusp43_coeff_eq`: `aₘ = (r_2(2m) − r_3(2m))/2`, and
  `aₘ = an43[m]` for `m ≤ 73`.
* `cuspForm43_eq_zero_of_coeff`: **the Sturm bound at level 43 and weight 2**: the index of
  `Γ₀(43)` is 44 and `⌊2·44/12⌋ = 7`, so eight vanishing coefficients force a cusp form to be 0.
* `heckeT_cusp43_le`: **`T_p f₄₃ = λ_p f₄₃` for `p = 2, 3, 5, 7`** with
  `λ = −2, −2, −4, 0`, by the Sturm bound (eight coefficients of `T_p f − λ f`, which need
  `a₄₉`).
* `eq_smul_f43χ_of_eigen`: **multiplicity one**: the joint eigenspace of `T₂, T₃, T₅, T₇` with
  these eigenvalues is the line `ℂ f₄₃` (the Hecke recurrences and `a₁ = 0` give
  `a₀ = ⋯ = a₇ = 0`).
* `heckeGen_f43χ_eq_smul`: hence `f₄₃` is an eigenvector of every `T_p` (the Hecke ring of
  `Γ₀(43)` is commutative: TauCeti's Atkin–Lehner anti-involution).
* `f43χ_mem_cuspFormsNew`: `f₄₃` is new (`S₂(SL₂(ℤ)) = 0`).
* `newform43 : Newform 43 2`, `coe_newform43`, `newform43_χ`,
  `qExpansion_newform43_coeff_eq`: its coefficients `a₀, …, a₇₃`; `a₄₃ = −1`.
* `frickeSign_newform43`: **the Fricke sign is `+1`** (TauCeti's `a_p = −ε_p` at `p = 43`), so
  the sign of the functional equation is `−1` (`rootNumber_newform43`), the analytic rank is odd
  (`odd_analyticRank_newform43`) and **`L(f₄₃, 1) = 0`** (`L_newform43_one`).

No named inputs.

Classical sources: M. Eichler, *Über die Darstellbarkeit von Modulformen durch Thetareihen*,
J. reine angew. Math. 195 (1955); A. Pizer, *An algorithm for computing modular forms on
`Γ₀(N)`*, J. Algebra 64 (1980); J. Sturm, *On the congruence of modular forms* (1987);
A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970) (`[memory]`).
Templates: `Newform37.lean`, `Newform389.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 HeckeRing.GLn Filter
open TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.BSDLadder.Newform43

open TauTrack.Siegel TauTrack.GrossZagier.PrimeLevelDuality.Level43
  TauTrack.BSDLadder.X0FortyThree TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.X0ThirtySeven
  TauTrack.BSDLadder.X0ThreeEightyNine

/-! ### The cusp form and its coefficients -/

theorem prime_43 : Nat.Prime 43 := by norm_num

/-- **`f₄₃ = (θ_2 − θ_3)/2`**, a cusp form of weight 2 on `Γ₀(43)`: half the difference of the
theta series of the lattices `I_2⁻¹ I_2` and `I_2⁻¹ I_3`. -/
def cusp43 : CuspForm ((Gamma0 43).map (mapGL ℝ)) 2 := g_2_2.halfDiffCusp g_2_3 prime_43

theorem coe_cusp43 : ⇑cusp43 = ⇑((g 2 2).halfDiff (g 2 3)) := rfl

/-- The coefficients of `f₄₃` are half-differences of representation numbers. -/
theorem qExpansion_cusp43_coeff (m : ℕ) :
    (qExpansion 1 cusp43).coeff m =
      ((g_2_2.lattice.representationNumber (2 * m) : ℂ) -
        g_2_3.lattice.representationNumber (2 * m)) / 2 :=
  g_2_2.qExpansion_halfDiffCusp_coeff g_2_3 prime_43 m

/-- **The coefficients `a₀, …, a₇₃` of `f₄₃`**: `q − 2q² − 2q³ + 2q⁴ − 4q⁵ + ⋯`. -/
theorem qExpansion_cusp43_coeff_eq (m : ℕ) (hm : m ≤ 73) :
    (qExpansion 1 cusp43).coeff m = (an43.getD m 0 : ℤ) := by
  have h2 := agree43_2 m hm
  have h3 := agree43_3 m hm
  rw [coeff_thetaZ] at h2 h3
  have hs := sh43_sub m hm
  rw [← h2, ← h3, zT] at hs
  have hc := congrArg (Int.cast : ℤ → ℂ) hs
  push_cast at hc
  rw [qExpansion_cusp43_coeff]
  linear_combination hc / 2

/-! ### The Sturm bound at level 43 -/

/-- **The Sturm bound at level 43 and weight 2**: eight vanishing coefficients force a cusp form
on `Γ₀(43)` to be 0 (the index of `Γ₀(43)` is 44 and `⌊2·44/12⌋ = 7`). -/
theorem cuspForm43_eq_zero_of_coeff (g : CuspForm ((Gamma0 43).map (mapGL ℝ)) 2)
    (h : ∀ i < 8, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  have hG : CuspForm.toModularFormₗ g = 0 := by
    apply ModularForm.sturm_bound_finiteIndex_SL2Z
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index 43 prime_43]
    refine lt_of_lt_of_le (b := ((8 : ℕ) : ℕ∞)) ?_
      (PowerSeries.nat_le_order _ _ fun i hi ↦ h i hi)
    exact_mod_cast (by decide : ((2 : ℤ) * ((43 + 1 : ℕ) : ℤ)).toNat / 12 < 8)
  exact CuspForm.toModularFormₗ_injective (by rw [hG, map_zero])

/-! ### The trivial-character line -/

/-- `cusp43` in the trivial-character space `S₂(Γ₁(43), 1)`. -/
def f43χ : cuspFormCharSpace (N := 43) 2 (1 : (ZMod 43)ˣ →* ℂˣ) :=
  ⟨res cusp43, restrict_mem_cuspFormCharSpace_one cusp43⟩

theorem coe_f43χ : ⇑(f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) = ⇑cusp43 := rfl

theorem coeff_f43χ (m : ℕ) (hm : m ≤ 73) :
    (qExpansion 1 (f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)).coeff m =
      (an43.getD m 0 : ℤ) := by
  rw [coe_f43χ]
  exact qExpansion_cusp43_coeff_eq m hm

theorem coeff_f43χ_one :
    (qExpansion 1 (f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)).coeff 1 = 1 := by
  rw [coeff_f43χ 1 (by norm_num)]
  simp [an43]

theorem f43χ_ne_zero : (f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) ≠ 0 := by
  intro h
  have h1 := coeff_f43χ_one
  rw [h] at h1
  have h0 : (⇑(0 : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h1
  simp at h1

/-! ### The Sturm checks at 2, 3, 5 and 7 -/

/-- The eigenvalues `a₂, a₃, a₅, a₇ = −2, −2, −4, 0` of `f₄₃`. -/
def lam (p : ℕ) : ℤ := an43.getD p 0

/-- The trivial character at a prime, and the weight-2 power. -/
theorem one_char_mul_pow {p : ℕ} (hp : Nat.Coprime p 43) :
    ((1 : (ZMod 43)ˣ →* ℂˣ) (ZMod.unitOfCoprime p hp) : ℂ) * (p : ℂ) ^ ((2 : ℤ) - 1) = p := by
  simp

/-- **`T_p cusp43 = λ·cusp43` from eight coefficients**, for a prime `p ≤ 10` prime to 43: the
form `T_p f − λ f` has trivial character, its `i`-th coefficient is
`a_{pi} + p·a_{i/p} − λ a_i` (TauCeti's recurrence for `T_p`), and the Sturm bound at level 43
needs `i ≤ 7`. -/
theorem heckeT_prime_cusp43_of_coeffs {p : ℕ} (hp : p.Prime) (hp43 : Nat.Coprime p 43) (ev : ℤ)
    (hp7 : p * 7 ≤ 73)
    (hc : ∀ i < 8, an43.getD (p * i) 0 +
      (if p ∣ i then (p : ℤ) * an43.getD (i / p) 0 else 0) = ev * an43.getD i 0) :
    heckeTCuspNat (N := 43) 2 p (_hn := ⟨hp.ne_zero⟩) (res cusp43) =
      (ev : ℂ) • res cusp43 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmem : res cusp43 ∈ cuspFormCharSpace (N := 43) 2 (1 : (ZMod 43)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one cusp43
  have hTmem := heckeTCuspNat_mem_cuspFormCharSpace (k := 2) (χ := 1) hp hmem
  have hsum : heckeTCuspNat (N := 43) 2 p (res cusp43) + (-(ev : ℂ)) • res cusp43 ∈
      cuspFormCharSpace (N := 43) 2 (1 : (ZMod 43)ˣ →* ℂˣ) :=
    add_mem hTmem (Submodule.smul_mem _ _ hmem)
  have hg : (⇑(cuspFormCharSpaceOneEquiv 43 2 ⟨_, hsum⟩) : ℍ → ℂ) =
      ⇑(heckeTCuspNat (N := 43) 2 p (res cusp43) + (-(ev : ℂ)) • res cusp43) :=
    coe_cuspFormCharSpaceOneEquiv_apply _
  have hzero : cuspFormCharSpaceOneEquiv 43 2 ⟨_, hsum⟩ = 0 := by
    apply cuspForm43_eq_zero_of_coeff
    intro i hi
    have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map 43
    have hT' := ModularFormClass.analyticAt_cuspFunction_zero
      (heckeTCuspNat (N := 43) 2 p (res cusp43)) one_pos h1
    have hr' := ModularFormClass.analyticAt_cuspFunction_zero (res cusp43) one_pos h1
    have hs' := ModularFormClass.analyticAt_cuspFunction_zero ((-(ev : ℂ)) • res cusp43)
      one_pos h1
    have e : (⇑(heckeTCuspNat (N := 43) 2 p (res cusp43) + (-(ev : ℂ)) • res cusp43) :
        ℍ → ℂ) = ⇑(heckeTCuspNat (N := 43) 2 p (res cusp43)) +
          (-(ev : ℂ)) • ⇑(res cusp43) := rfl
    have e2 : (⇑((-(ev : ℂ)) • res cusp43) : ℍ → ℂ) = (-(ev : ℂ)) • ⇑(res cusp43) := rfl
    rw [e2] at hs'
    have hrec :=
      qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
        2 hp hp43 (1 : (ZMod 43)ˣ →* ℂˣ) hmem i
    have hres : (⇑(res cusp43) : ℍ → ℂ) = ⇑cusp43 := rfl
    rw [hg, e, UpperHalfPlane.qExpansion_add hT' hs', UpperHalfPlane.qExpansion_smul hr',
      map_add, PowerSeries.coeff_smul, heckeTCuspNat_def, hrec, hres, one_char_mul_pow,
      qExpansion_cusp43_coeff_eq (p * i) (by nlinarith),
      qExpansion_cusp43_coeff_eq i (by omega)]
    have hci := congrArg (Int.cast : ℤ → ℂ) (hc i hi)
    by_cases hd : p ∣ i
    · simp only [hd, ↓reduceIte] at hci ⊢
      rw [qExpansion_cusp43_coeff_eq (i / p)
        (le_trans (Nat.div_le_self i p) (by omega))]
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
    · simp only [hd, ↓reduceIte] at hci ⊢
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
  have hfun : (⇑(heckeTCuspNat (N := 43) 2 p (res cusp43) + (-(ev : ℂ)) • res cusp43) :
      ℍ → ℂ) = 0 := by
    rw [← hg, hzero]
    rfl
  refine DFunLike.ext _ _ fun τ ↦ ?_
  have h := congrFun hfun τ
  have e : (⇑(heckeTCuspNat (N := 43) 2 p (res cusp43) + (-(ev : ℂ)) • res cusp43) τ) =
      heckeTCuspNat (N := 43) 2 p (res cusp43) τ + (-(ev : ℂ)) * res cusp43 τ := rfl
  have e' : (⇑((ev : ℂ) • res cusp43) τ) = (ev : ℂ) * res cusp43 τ := rfl
  rw [e, Pi.zero_apply] at h
  rw [e']
  linear_combination h

theorem prime_le_7 {p : ℕ} (hp : p.Prime) (h : p ≤ 7) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  interval_cases p <;> first | (exfalso; norm_num at hp; done) | simp

theorem coprime_43 {p : ℕ} (hp : p.Prime) (h : p ≤ 7) : Nat.Coprime p 43 :=
  (Nat.coprime_primes hp prime_43).mpr (by omega)

/-- **`T_p f₄₃ = a_p f₄₃` for `p = 2, 3, 5, 7`**: `T₂ f = −2f`, `T₃ f = −2f`, `T₅ f = −4f`,
`T₇ f = 0`. -/
theorem heckeT_cusp43_le {p : ℕ} (hp : p.Prime) (h : p ≤ 7) :
    heckeTCuspNat (N := 43) 2 p (_hn := ⟨hp.ne_zero⟩) (res cusp43) =
      (lam p : ℂ) • res cusp43 := by
  rcases prime_le_7 hp h with rfl | rfl | rfl | rfl
  · exact heckeT_prime_cusp43_of_coeffs hp (by norm_num) _ (by norm_num) (by decide)
  · exact heckeT_prime_cusp43_of_coeffs hp (by norm_num) _ (by norm_num) (by decide)
  · exact heckeT_prime_cusp43_of_coeffs hp (by norm_num) _ (by norm_num) (by decide)
  · exact heckeT_prime_cusp43_of_coeffs hp (by norm_num) _ (by norm_num) (by decide)

/-! ### Multiplicity one for `(T₂, T₃, T₅, T₇)` -/

/-- The Hecke ring generator at a prime acts on the trivial-character space as `T_p`. -/
theorem coe_heckeGen {p : ℕ} (hp : p.Prime)
    (g : cuspFormCharSpace (N := 43) 2 (1 : (ZMod 43)ˣ →* ℂˣ)) :
    (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 p) g :
        CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) =
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) (g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) :=
  coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 2 1 hp g

/-- The Hecke recurrence of an eigenvector of the generator at a good prime. -/
theorem coeff_prime_mul_of_heckeGen_eq_smul {p : ℕ} (hp : p.Prime) (hp43 : Nat.Coprime p 43)
    {g : cuspFormCharSpace (N := 43) 2 (1 : (ZMod 43)ˣ →* ℂˣ)} {c : ℂ}
    (h : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 p) g = c • g) (m : ℕ) :
    (qExpansion 1 (g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)).coeff (p * m) =
      c * (qExpansion 1 (g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)).coeff m -
        if p ∣ m then (p : ℂ) *
          (qExpansion 1 (g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)).coeff (m / p) else 0 := by
  have hT : heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩)
      (g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) =
      c • (g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) := by
    rw [← coe_heckeGen hp, h]
    rfl
  have := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hp43 g.property c).1
    hT m
  rw [this]
  simp

theorem heckeGen_f43χ_le {p : ℕ} (hp : p.Prime) (h : p ≤ 7) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 p) f43χ = (lam p : ℂ) • f43χ := by
  apply Subtype.ext
  rw [coe_heckeGen hp]
  exact heckeT_cusp43_le hp h

theorem primes_lt_8 (q : ℕ) (_hq : q.Prime) (h : q < 8) : q ≤ 7 := by omega

/-- **Multiplicity one**: the joint eigenspace of `T₂, T₃, T₅, T₇` with the eigenvalues
`−2, −2, −4, 0` in `S₂(Γ₀(43))` is the line `ℂ f₄₃`. -/
theorem eq_smul_f43χ_of_eigen (g : cuspFormCharSpace (N := 43) 2 (1 : (ZMod 43)ˣ →* ℂˣ))
    (hg : ∀ p, p.Prime → p ≤ 7 →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 p) g = (lam p : ℂ) • g) :
    g = (qExpansion 1 (g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)).coeff 1 • f43χ := by
  set c := (qExpansion 1 (g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)).coeff 1 with hc
  set h := g - c • f43χ with hh
  have eh : ∀ p, p.Prime → p ≤ 7 →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 p) h = (lam p : ℂ) • h := by
    intro p hp hp7
    rw [hh, map_sub, map_smul, hg p hp hp7, heckeGen_f43χ_le hp hp7, smul_sub, smul_comm]
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 (h : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)).coeff m
    with ha
  have h1mem := TauCeti.one_mem_strictPeriods_Gamma1_map 43
  have a0 : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero _ one_pos h1mem
  have a1 : a 1 = 0 := by
    have hg' := ModularFormClass.analyticAt_cuspFunction_zero
      (g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) one_pos h1mem
    have hf' := ModularFormClass.analyticAt_cuspFunction_zero
      (c • (f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)) one_pos h1mem
    have hf'' := ModularFormClass.analyticAt_cuspFunction_zero
      (f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) one_pos h1mem
    have e : (⇑(h : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) : ℍ → ℂ) =
        ⇑(g : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) -
          c • ⇑(f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) := rfl
    have e' : (⇑(c • (f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2)) : ℍ → ℂ) =
        c • ⇑(f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) := rfl
    rw [e'] at hf'
    simp only [ha]
    rw [e, UpperHalfPlane.qExpansion_sub hg' hf', UpperHalfPlane.qExpansion_smul hf'', map_sub,
      PowerSeries.coeff_smul, coeff_f43χ_one, ← hc]
    simp
  have hzero7 : ∀ m < 8, a m = (fun _ ↦ (0 : ℂ)) m :=
    Newform389.eq_of_rec a (fun _ ↦ 0) (fun p ↦ (lam p : ℂ)) primes_lt_8 a0 a1
      (fun p hp hp7 m _ ↦ coeff_prime_mul_of_heckeGen_eq_smul hp (coprime_43 hp hp7)
        (eh p hp hp7) m)
      (fun _ _ _ _ _ ↦ by simp)
  have hzero : cuspFormCharSpaceOneEquiv 43 2 h = 0 := by
    apply cuspForm43_eq_zero_of_coeff
    intro i hi
    have e : (⇑(cuspFormCharSpaceOneEquiv 43 2 h) : ℍ → ℂ) =
        ⇑(h : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) := coe_cuspFormCharSpaceOneEquiv_apply _
    rw [e]
    exact hzero7 i hi
  have h0 : h = 0 := by
    have := congrArg (cuspFormCharSpaceOneEquiv 43 2).symm hzero
    rwa [LinearEquiv.symm_apply_apply, map_zero] at this
  rw [hh, sub_eq_zero] at h0
  exact h0

/-- The `Γ₀(43)` Hecke ring is commutative on the trivial-character space. -/
theorem heckeGen_comm (p q : ℕ) (g : cuspFormCharSpace (N := 43) 2 (1 : (ZMod 43)ˣ →* ℂˣ)) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 q)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 p) g) =
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 p)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 q) g) := by
  have h := (Commute.map
    (HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution 43)
      (atkinLehnerAntiInvolution_onHeckeCoset_eq_self 43)
      (heckeTGeneratorGamma0 43 q) (heckeTGeneratorGamma0 43 p))
    (heckeRingHomCuspCharSpace (N := 43) 2 (1 : (ZMod 43)ˣ →* ℂˣ))).eq
  exact LinearMap.congr_fun h g

/-- **`f₄₃` is an eigenvector of the Hecke generator at every `p`**: the generator commutes with
those at 2, 3, 5, 7, so it preserves their joint eigenspace `ℂ f₄₃`. -/
theorem heckeGen_f43χ_eq_smul (p : ℕ) :
    ∃ c : ℂ, heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 p) f43χ = c • f43χ := by
  set g := heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 43 p) f43χ with hg
  refine ⟨_, eq_smul_f43χ_of_eigen g fun q hq hq7 ↦ ?_⟩
  rw [hg, heckeGen_comm p q, heckeGen_f43χ_le hq hq7, map_smul]

/-! ### Newness -/

/-- **`f₄₃` is new**: the only proper divisor level of 43 is 1, where `S₂ = 0`. -/
theorem f43χ_mem_cuspFormsNew :
    (f43χ : CuspForm ((Gamma1 43).map (mapGL ℝ)) 2) ∈ cuspFormsNew 43 2 := by
  rw [mem_cuspFormsNew_iff]
  intro M d h hM g
  have hM1 : M = 1 := by
    rcases (Nat.dvd_prime prime_43).1 (dvd_of_mul_left_dvd h) with h1 | h2
    · exact h1
    · exact absurd h2 hM
  subst hM1
  obtain rfl := Newform11.cuspForm_levelOne_two_eq_zero g
  convert CuspForm.peterssonInnerCosets_zero_left (Γ := Gamma1 43) _ using 2
  ext τ
  simp

/-! ### The newform -/

/-- **`f₄₃ = (θ_2 − θ_3)/2` as a TauCeti newform of level 43, weight 2, trivial nebentypus.** -/
@[no_expose] def newform43 : Newform 43 2 where
  toEigenformAwayFromLevel := EigenformAwayFromLevel.ofForallPrime f43χ.property f43χ_ne_zero
    fun p _ _ ↦ heckeGen_f43χ_eq_smul p
  isNew := f43χ_mem_cuspFormsNew
  isNorm := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]
    exact coeff_f43χ_one

theorem coe_newform43 : ⇑newform43.toCuspForm = ⇑cusp43 := by rfl

theorem newform43_χ : newform43.χ = 1 := by rfl

/-- The coefficients of the newform are half-differences of representation numbers. -/
theorem qExpansion_newform43_coeff (m : ℕ) :
    (qExpansion 1 newform43.toCuspForm).coeff m =
      ((g_2_2.lattice.representationNumber (2 * m) : ℂ) -
        g_2_3.lattice.representationNumber (2 * m)) / 2 := by
  rw [coe_newform43]
  exact qExpansion_cusp43_coeff m

/-- **The coefficients `a₀, …, a₇₃` of the newform.** -/
theorem qExpansion_newform43_coeff_eq (m : ℕ) (hm : m ≤ 73) :
    (qExpansion 1 newform43.toCuspForm).coeff m = (an43.getD m 0 : ℤ) :=
  coeff_f43χ m hm

theorem qExpansion_newform43_coeff_two : (qExpansion 1 newform43.toCuspForm).coeff 2 = -2 := by
  rw [qExpansion_newform43_coeff_eq 2 (by norm_num)]
  simp [an43]

/-- **`a₄₃ = −1`.** -/
theorem qExpansion_newform43_coeff_43 : (qExpansion 1 newform43.toCuspForm).coeff 43 = -1 := by
  rw [qExpansion_newform43_coeff_eq 43 (by norm_num)]
  simp [an43]

/-! ### The Fricke sign and the central value -/

/-- **The Fricke sign of `f₄₃` is `+1`**: `a₄₃ = −ε₄₃·(√43)⁰` and `a₄₃ = −1`. -/
theorem frickeSign_newform43 : newform43.frickeSign newform43_χ = 1 := by
  have hpsq : ¬ 43 ^ 2 ∣ 43 := by norm_num
  have h := newform43.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul newform43_χ
    prime_43 dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    newform43.atkinLehnerSign_self newform43_χ, qExpansion_newform43_coeff_43] at h
  linear_combination h

/-- **The sign of the functional equation of `L(f₄₃, s)` is `i²·(+1) = −1`.** -/
theorem rootNumber_newform43 :
    Complex.I ^ (2 : ℤ) * newform43.frickeSign newform43_χ = -1 := by
  rw [frickeSign_newform43, zpow_two, Complex.I_mul_I, mul_one]

/-- **The analytic rank of `f₄₃` is odd**, from the root number `−1` (TauCeti's parity
theorem). -/
theorem odd_analyticRank_newform43 :
    Odd (newform43.analyticRank (by norm_num : (0 : ℤ) < 2)) :=
  TauTrack.S51.odd_analyticRank_of_coeff_prime_eq_neg_one prime_43 newform43 newform43_χ
    qExpansion_newform43_coeff_43

/-- **`L(f₄₃, 1) = 0`**: the entire `L`-function of the newform vanishes at the central point. -/
theorem L_newform43_one :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) newform43.toCuspForm 1 = 0 := by
  have h := (newform43.analyticRank_pos_iff (by norm_num : (0 : ℤ) < 2)).1
    odd_analyticRank_newform43.pos
  rwa [show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num] at h

end TauTrack.BSDLadder.Newform43
