module

public import TauTrack.BSDLadder.GenusOneTheta
public import TauTrack.S51.AnalyticHalf37
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.NumberTheory.ModularForms.QExpansion
import all Mathlib.RingTheory.PowerSeries.Basic
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.LinearAlgebra.IntegralLattice.Gram
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimePower
import all TauCeti.NumberTheory.ModularForms.DiamondOperators
import all TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
import all TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import all TauCeti.NumberTheory.ModularForms.LevelOne.TraceFormula.ExplicitElement.Basic
import all TauCeti.NumberTheory.ModularForms.ModularSymbols.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.Basic
import all TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
import all TauCeti.NumberTheory.ModularForms.Newforms.Eigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import all TauCeti.NumberTheory.ModularForms.Newforms.Newform
import all TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.Siegel.EvenQuatGram
import all TauTrack.Siegel.EvenQuatGramCusp
import TauCeti.Analysis.Contour.PolarPart.Decomposition
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# The newform of a prime level of genus one as a half-difference of two theta series

Let `N ≥ 5` be a prime with `⌊2(N + 1)/12⌋ < 4` (so `N ≤ 19`), and let `a, b : EvenQuatGram N` be
two even quaternary lattices of determinant `N²` and level `N` whose theta series satisfy
`r_a(2m) − r_b(2m) = 2aₘ` for `m ≤ K` with a table `an = [0, 1, a₂, a₃, …]` (`HalfDiffData`).
Then

  `f = (θ_a − θ_b)/2 = q + a₂q² + a₃q³ + ⋯`

is a cusp form of weight 2 on `Γ₀(N)` (`EvenQuatGram.halfDiffCusp`), and:

* `cuspForm_eq_zero_of_coeff`: **the Sturm bound at level `N` and weight 2**: four vanishing
  coefficients force a cusp form on `Γ₀(N)` to be 0.
* `heckeT_cusp_le`: **`T₂f = a₂f` and `T₃f = a₃f`**, by the Sturm bound (four coefficients of
  `T_p f − a_p f`, which need `a₀, …, a₉`; the two finite checks are fields of the data).
* `eq_smul_fχ_of_eigen`: **multiplicity one**: the joint eigenspace of `T₂, T₃` with these
  eigenvalues is the line `ℂ f` (the Hecke recurrences and `a₁ = 0` give `a₀ = ⋯ = a₃ = 0`).
* `heckeGen_fχ_eq_smul`: hence `f` is an eigenvector of every `T_p` (the Hecke ring of `Γ₀(N)`
  is commutative: TauCeti's Atkin–Lehner anti-involution).
* `fχ_mem_cuspFormsNew`: `f` is new (`S₂(SL₂(ℤ)) = 0`).
* `newform : Newform N 2`, `coe_newform`, `newform_χ`, `qExpansion_newform_coeff_eq`.
* `frickeSign_newform`: **the Fricke sign is `−1`** when `a_N = 1` (TauCeti's `a_p = −ε_p`), so
  `f ∣₂ W_N = −f` (`slash_fricke_cusp`).
* `isMultiplicative`, `coeff_prime_pow_add_two`, `coeff_level_pow`: the Hecke relations of the
  coefficients at every prime.

No named inputs. The levels 17 and 19 are instances (`Newform17.lean`, `Newform19.lean`).

Classical sources: M. Eichler, J. reine angew. Math. 195 (1955); A. Pizer, J. Algebra 64 (1980);
J. Sturm (1987); A. O. L. Atkin and J. Lehner, Math. Ann. 185 (1970) (`[memory]`).
Template: `Newform43.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 HeckeRing.GLn Filter
open TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.BSDLadder

open TauTrack.Siegel TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.GenusOne

/-- Two quaternary lattices of prime level `N` whose half-difference of theta series is
`q + ⋯` with the table `an` up to `q^K`, and the finite checks that make it a newform of sign
`+1` in the functional equation when `X₀(N)` has genus one. -/
structure HalfDiffData (N : ℕ) [NeZero N] where
  /-- The level is prime. -/
  prime : N.Prime
  /-- The first lattice. -/
  a : EvenQuatGram N
  /-- The second lattice. -/
  b : EvenQuatGram N
  /-- The coefficients `a₀, …, a_K` of `(θ_a − θ_b)/2`. -/
  an : List ℤ
  /-- The length of the table. -/
  K : ℕ
  coeff_sub : ∀ m ≤ K, PowerSeries.coeff m (phiZ a b) = 2 * an.getD m 0
  nine_le : 9 ≤ K
  level_le : N ≤ K
  an_one : an.getD 1 0 = 1
  an_level : an.getD N 0 = 1
  sturm : 2 * (N + 1) / 12 < 4
  five_le : 5 ≤ N
  hecke2 : ∀ i < 4, an.getD (2 * i) 0 + (if 2 ∣ i then (2 : ℤ) * an.getD (i / 2) 0 else 0) =
    an.getD 2 0 * an.getD i 0
  hecke3 : ∀ i < 4, an.getD (3 * i) 0 + (if 3 ∣ i then (3 : ℤ) * an.getD (i / 3) 0 else 0) =
    an.getD 3 0 * an.getD i 0

namespace HalfDiffData

variable {N : ℕ} [NeZero N] (D : HalfDiffData N)

/-! ### The cusp form and its coefficients -/

/-- **`f = (θ_a − θ_b)/2`**, a cusp form of weight 2 on `Γ₀(N)`. -/
def cusp : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 := D.a.halfDiffCusp D.b D.prime

theorem coe_cusp : ⇑D.cusp = ⇑(D.a.halfDiff D.b) := rfl

/-- The coefficients of `f` are half-differences of representation numbers. -/
theorem qExpansion_cusp_coeff (m : ℕ) :
    (qExpansion 1 D.cusp).coeff m =
      ((D.a.lattice.representationNumber (2 * m) : ℂ) -
        D.b.lattice.representationNumber (2 * m)) / 2 :=
  D.a.qExpansion_halfDiffCusp_coeff D.b D.prime m

/-- `2aₘ(f) = r_a(2m) − r_b(2m)`, the coefficient of `φ = θ_a − θ_b`. -/
theorem two_mul_qExpansion_cusp_coeff (m : ℕ) :
    2 * (qExpansion 1 D.cusp).coeff m = (PowerSeries.coeff m (phiZ D.a D.b) : ℤ) := by
  rw [qExpansion_cusp_coeff, phiZ, map_sub, coeff_thetaZ, coeff_thetaZ]
  push_cast
  ring

/-- **The coefficients `a₀, …, a_K` of `f`.** -/
theorem qExpansion_cusp_coeff_eq (m : ℕ) (hm : m ≤ D.K) :
    (qExpansion 1 D.cusp).coeff m = (D.an.getD m 0 : ℤ) := by
  have h := D.two_mul_qExpansion_cusp_coeff m
  rw [D.coeff_sub m hm] at h
  push_cast at h
  linear_combination h / 2

/-! ### The Sturm bound at level `N` -/

include D in
/-- **The Sturm bound at level `N` and weight 2**: four vanishing coefficients force a cusp form
on `Γ₀(N)` to be 0 (the index of `Γ₀(N)` is `N + 1` and `⌊2(N + 1)/12⌋ ≤ 3`). -/
theorem cuspForm_eq_zero_of_coeff (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (h : ∀ i < 4, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  have hG : CuspForm.toModularFormₗ g = 0 := by
    apply ModularForm.sturm_bound_finiteIndex_SL2Z
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index N D.prime]
    refine lt_of_lt_of_le (b := ((4 : ℕ) : ℕ∞)) ?_
      (PowerSeries.nat_le_order _ _ fun i hi ↦ h i hi)
    have e : ((2 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat = 2 * (N + 1) := by
      rw [show (2 : ℤ) * ((N + 1 : ℕ) : ℤ) = ((2 * (N + 1) : ℕ) : ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
    rw [e]
    exact_mod_cast D.sturm
  exact CuspForm.toModularFormₗ_injective (by rw [hG, map_zero])

/-! ### The trivial-character line -/

/-- `f` in the trivial-character space `S₂(Γ₁(N), 1)`. -/
def fχ : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
  ⟨res D.cusp, restrict_mem_cuspFormCharSpace_one D.cusp⟩

theorem coe_fχ : ⇑(D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) = ⇑D.cusp := rfl

theorem coeff_fχ (m : ℕ) (hm : m ≤ D.K) :
    (qExpansion 1 (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff m =
      (D.an.getD m 0 : ℤ) := by
  rw [coe_fχ]
  exact D.qExpansion_cusp_coeff_eq m hm

theorem coeff_fχ_one :
    (qExpansion 1 (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 = 1 := by
  rw [D.coeff_fχ 1 (le_trans (by norm_num) D.nine_le), D.an_one]
  simp

theorem fχ_ne_zero : (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) ≠ 0 := by
  intro h
  have h1 := D.coeff_fχ_one
  rw [h] at h1
  have h0 : (⇑(0 : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h1
  simp at h1

/-! ### The Sturm checks at 2 and 3 -/

/-- The eigenvalues `a₂`, `a₃` of `f`. -/
def lam (p : ℕ) : ℤ := D.an.getD p 0

omit [NeZero N] in
/-- The trivial character at a prime, and the weight-2 power. -/
theorem one_char_mul_pow {p : ℕ} (hp : Nat.Coprime p N) :
    ((1 : (ZMod N)ˣ →* ℂˣ) (ZMod.unitOfCoprime p hp) : ℂ) * (p : ℂ) ^ ((2 : ℤ) - 1) = p := by
  simp

/-- **`T_p f = λ·f` from four coefficients**, for a prime `p ≤ 3`: the form `T_p f − λ f` has
trivial character, its `i`-th coefficient is `a_{pi} + p·a_{i/p} − λ a_i` (TauCeti's recurrence
for `T_p`), and the Sturm bound at level `N` needs `i ≤ 3`. -/
theorem heckeT_prime_cusp_of_coeffs {p : ℕ} (hp : p.Prime) (hpN : Nat.Coprime p N) (ev : ℤ)
    (hp3 : p * 3 ≤ D.K)
    (hc : ∀ i < 4, D.an.getD (p * i) 0 +
      (if p ∣ i then (p : ℤ) * D.an.getD (i / p) 0 else 0) = ev * D.an.getD i 0) :
    heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res D.cusp) =
      (ev : ℂ) • res D.cusp := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmem : res D.cusp ∈ cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one D.cusp
  have hTmem := heckeTCuspNat_mem_cuspFormCharSpace (k := 2) (χ := 1) hp hmem
  have hsum : heckeTCuspNat (N := N) 2 p (res D.cusp) + (-(ev : ℂ)) • res D.cusp ∈
      cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
    add_mem hTmem (Submodule.smul_mem _ _ hmem)
  have hg : (⇑(cuspFormCharSpaceOneEquiv N 2 ⟨_, hsum⟩) : ℍ → ℂ) =
      ⇑(heckeTCuspNat (N := N) 2 p (res D.cusp) + (-(ev : ℂ)) • res D.cusp) :=
    coe_cuspFormCharSpaceOneEquiv_apply _
  have hzero : cuspFormCharSpaceOneEquiv N 2 ⟨_, hsum⟩ = 0 := by
    apply D.cuspForm_eq_zero_of_coeff
    intro i hi
    have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map N
    have hT' := ModularFormClass.analyticAt_cuspFunction_zero
      (heckeTCuspNat (N := N) 2 p (res D.cusp)) one_pos h1
    have hr' := ModularFormClass.analyticAt_cuspFunction_zero (res D.cusp) one_pos h1
    have hs' := ModularFormClass.analyticAt_cuspFunction_zero ((-(ev : ℂ)) • res D.cusp)
      one_pos h1
    have e : (⇑(heckeTCuspNat (N := N) 2 p (res D.cusp) + (-(ev : ℂ)) • res D.cusp) :
        ℍ → ℂ) = ⇑(heckeTCuspNat (N := N) 2 p (res D.cusp)) +
          (-(ev : ℂ)) • ⇑(res D.cusp) := rfl
    have e2 : (⇑((-(ev : ℂ)) • res D.cusp) : ℍ → ℂ) = (-(ev : ℂ)) • ⇑(res D.cusp) := rfl
    rw [e2] at hs'
    have hrec :=
      qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
        2 hp hpN (1 : (ZMod N)ˣ →* ℂˣ) hmem i
    have hres : (⇑(res D.cusp) : ℍ → ℂ) = ⇑D.cusp := rfl
    rw [hg, e, UpperHalfPlane.qExpansion_add hT' hs', UpperHalfPlane.qExpansion_smul hr',
      map_add, PowerSeries.coeff_smul, heckeTCuspNat_def, hrec, hres, one_char_mul_pow,
      D.qExpansion_cusp_coeff_eq (p * i) (by nlinarith),
      D.qExpansion_cusp_coeff_eq i (by have := D.nine_le; omega)]
    have hci := congrArg (Int.cast : ℤ → ℂ) (hc i hi)
    by_cases hd : p ∣ i
    · simp only [hd, ↓reduceIte] at hci ⊢
      rw [D.qExpansion_cusp_coeff_eq (i / p)
        (le_trans (Nat.div_le_self i p) (by have := D.nine_le; omega))]
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
    · simp only [hd, ↓reduceIte] at hci ⊢
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
  have hfun : (⇑(heckeTCuspNat (N := N) 2 p (res D.cusp) + (-(ev : ℂ)) • res D.cusp) :
      ℍ → ℂ) = 0 := by
    rw [← hg, hzero]
    rfl
  refine DFunLike.ext _ _ fun τ ↦ ?_
  have h := congrFun hfun τ
  have e : (⇑(heckeTCuspNat (N := N) 2 p (res D.cusp) + (-(ev : ℂ)) • res D.cusp) τ) =
      heckeTCuspNat (N := N) 2 p (res D.cusp) τ + (-(ev : ℂ)) * res D.cusp τ := rfl
  have e' : (⇑((ev : ℂ) • res D.cusp) τ) = (ev : ℂ) * res D.cusp τ := rfl
  rw [e, Pi.zero_apply] at h
  rw [e']
  linear_combination h

omit [NeZero N] in
theorem prime_le_3 {p : ℕ} (hp : p.Prime) (h : p ≤ 3) : p = 2 ∨ p = 3 := by
  interval_cases p <;> first | (exfalso; norm_num at hp; done) | simp

include D in
theorem coprime_level {p : ℕ} (hp : p.Prime) (h : p ≤ 3) : Nat.Coprime p N :=
  (Nat.coprime_primes hp D.prime).mpr (by have := D.five_le; omega)

/-- **`T_p f = a_p f` for `p = 2, 3`.** -/
theorem heckeT_cusp_le {p : ℕ} (hp : p.Prime) (h : p ≤ 3) :
    heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res D.cusp) =
      (D.lam p : ℂ) • res D.cusp := by
  have h9 := D.nine_le
  rcases prime_le_3 hp h with rfl | rfl
  · exact D.heckeT_prime_cusp_of_coeffs hp (D.coprime_level hp h) _ (by omega) D.hecke2
  · exact D.heckeT_prime_cusp_of_coeffs hp (D.coprime_level hp h) _ (by omega) D.hecke3

/-! ### Multiplicity one for `(T₂, T₃)` -/

/-- The Hecke ring generator at a prime acts on the trivial-character space as `T_p`. -/
theorem coe_heckeGen {p : ℕ} (hp : p.Prime)
    (g : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ)) :
    (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) g :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) =
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :=
  coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 2 1 hp g

/-- The Hecke recurrence of an eigenvector of the generator at a good prime. -/
theorem coeff_prime_mul_of_heckeGen_eq_smul {p : ℕ} (hp : p.Prime) (hpN : Nat.Coprime p N)
    {g : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ)} {c : ℂ}
    (h : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) g = c • g) (m : ℕ) :
    (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff (p * m) =
      c * (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff m -
        if p ∣ m then (p : ℂ) *
          (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff (m / p) else 0 := by
  have hT : heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩)
      (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) =
      c • (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) := by
    rw [← coe_heckeGen hp, h]
    rfl
  have := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpN g.property c).1
    hT m
  rw [this]
  simp

theorem heckeGen_fχ_le {p : ℕ} (hp : p.Prime) (h : p ≤ 3) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) D.fχ = (D.lam p : ℂ) • D.fχ := by
  apply Subtype.ext
  rw [coe_heckeGen hp]
  exact D.heckeT_cusp_le hp h

omit [NeZero N] in
theorem primes_lt_4 (q : ℕ) (_hq : q.Prime) (h : q < 4) : q ≤ 3 := by omega

/-- **Multiplicity one**: the joint eigenspace of `T₂, T₃` with the eigenvalues `a₂, a₃` in
`S₂(Γ₀(N))` is the line `ℂ f`. -/
theorem eq_smul_fχ_of_eigen (g : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ))
    (hg : ∀ p, p.Prime → p ≤ 3 →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) g = (D.lam p : ℂ) • g) :
    g = (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 • D.fχ := by
  set c := (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 with hc
  set h := g - c • D.fχ with hh
  have eh : ∀ p, p.Prime → p ≤ 3 →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) h = (D.lam p : ℂ) • h := by
    intro p hp hp3
    rw [hh, map_sub, map_smul, hg p hp hp3, D.heckeGen_fχ_le hp hp3, smul_sub, smul_comm]
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 (h : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff m
    with ha
  have h1mem := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have a0 : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero _ one_pos h1mem
  have a1 : a 1 = 0 := by
    have hg' := ModularFormClass.analyticAt_cuspFunction_zero
      (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) one_pos h1mem
    have hf' := ModularFormClass.analyticAt_cuspFunction_zero
      (c • (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)) one_pos h1mem
    have hf'' := ModularFormClass.analyticAt_cuspFunction_zero
      (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) one_pos h1mem
    have e : (⇑(h : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) : ℍ → ℂ) =
        ⇑(g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) -
          c • ⇑(D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) := rfl
    have e' : (⇑(c • (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)) : ℍ → ℂ) =
        c • ⇑(D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) := rfl
    rw [e'] at hf'
    simp only [ha]
    rw [e, UpperHalfPlane.qExpansion_sub hg' hf', UpperHalfPlane.qExpansion_smul hf'', map_sub,
      PowerSeries.coeff_smul, D.coeff_fχ_one, ← hc]
    simp
  have hzero3 : ∀ m < 4, a m = (fun _ ↦ (0 : ℂ)) m :=
    Newform389.eq_of_rec a (fun _ ↦ 0) (fun p ↦ (D.lam p : ℂ)) primes_lt_4 a0 a1
      (fun p hp hp3 m _ ↦ coeff_prime_mul_of_heckeGen_eq_smul hp (D.coprime_level hp hp3)
        (eh p hp hp3) m)
      (fun _ _ _ _ _ ↦ by simp)
  have hzero : cuspFormCharSpaceOneEquiv N 2 h = 0 := by
    apply D.cuspForm_eq_zero_of_coeff
    intro i hi
    have e : (⇑(cuspFormCharSpaceOneEquiv N 2 h) : ℍ → ℂ) =
        ⇑(h : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) := coe_cuspFormCharSpaceOneEquiv_apply _
    rw [e]
    exact hzero3 i hi
  have h0 : h = 0 := by
    have := congrArg (cuspFormCharSpaceOneEquiv N 2).symm hzero
    rwa [LinearEquiv.symm_apply_apply, map_zero] at this
  rw [hh, sub_eq_zero] at h0
  exact h0

/-- The `Γ₀(N)` Hecke ring is commutative on the trivial-character space. -/
theorem heckeGen_comm (p q : ℕ) (g : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ)) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N q)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) g) =
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N q) g) := by
  have h := (Commute.map
    (HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution N)
      (atkinLehnerAntiInvolution_onHeckeCoset_eq_self N)
      (heckeTGeneratorGamma0 N q) (heckeTGeneratorGamma0 N p))
    (heckeRingHomCuspCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ))).eq
  exact LinearMap.congr_fun h g

/-- **`f` is an eigenvector of the Hecke generator at every `p`**: the generator commutes with
those at 2 and 3, so it preserves their joint eigenspace `ℂ f`. -/
theorem heckeGen_fχ_eq_smul (p : ℕ) :
    ∃ c : ℂ, heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) D.fχ = c • D.fχ := by
  set g := heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) D.fχ with hg
  refine ⟨_, D.eq_smul_fχ_of_eigen g fun q hq hq3 ↦ ?_⟩
  rw [hg, heckeGen_comm p q, D.heckeGen_fχ_le hq hq3, map_smul]

/-! ### Newness -/

/-- **`f` is new**: the only proper divisor level of the prime `N` is 1, where `S₂ = 0`. -/
theorem fχ_mem_cuspFormsNew :
    (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) ∈ cuspFormsNew N 2 := by
  rw [mem_cuspFormsNew_iff]
  intro M d h hM g
  have hM1 : M = 1 := by
    rcases (Nat.dvd_prime D.prime).1 (dvd_of_mul_left_dvd h) with h1 | h2
    · exact h1
    · exact absurd h2 hM
  subst hM1
  obtain rfl := Newform11.cuspForm_levelOne_two_eq_zero g
  convert CuspForm.peterssonInnerCosets_zero_left (Γ := Gamma1 N) _ using 2
  ext τ
  simp

/-! ### The newform -/

/-- **`f = (θ_a − θ_b)/2` as a TauCeti newform of level `N`, weight 2, trivial nebentypus.** -/
@[no_expose] def newform : Newform N 2 where
  toEigenformAwayFromLevel := EigenformAwayFromLevel.ofForallPrime D.fχ.property D.fχ_ne_zero
    fun p _ _ ↦ D.heckeGen_fχ_eq_smul p
  isNew := D.fχ_mem_cuspFormsNew
  isNorm := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]
    exact D.coeff_fχ_one

theorem coe_newform : ⇑D.newform.toCuspForm = ⇑D.cusp := by rfl

theorem newform_χ : D.newform.χ = 1 := by rfl

/-- **The coefficients `a₀, …, a_K` of the newform.** -/
theorem qExpansion_newform_coeff_eq (m : ℕ) (hm : m ≤ D.K) :
    (qExpansion 1 D.newform.toCuspForm).coeff m = (D.an.getD m 0 : ℤ) :=
  D.coeff_fχ m hm

/-- **`a_N = 1`.** -/
theorem qExpansion_newform_coeff_level : (qExpansion 1 D.newform.toCuspForm).coeff N = 1 := by
  rw [D.qExpansion_newform_coeff_eq N D.level_le, D.an_level]
  simp

/-! ### The Fricke sign -/

/-- **The Fricke sign of `f` is `−1`**: `a_N = −ε_N·(√N)⁰` and `a_N = 1`. -/
theorem frickeSign_newform : D.newform.frickeSign D.newform_χ = -1 := by
  have hpsq : ¬ N ^ 2 ∣ N := by
    intro h
    have := Nat.le_of_dvd D.prime.pos h
    nlinarith [D.prime.two_le]
  have h := D.newform.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul D.newform_χ
    D.prime dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    D.newform.atkinLehnerSign_self D.newform_χ, D.qExpansion_newform_coeff_level] at h
  linear_combination h

/-- With Fricke sign `−1`, `f ∣₂ W_N = −f`. -/
theorem slash_fricke_cusp : (⇑D.cusp ∣[(2 : ℤ)] frickeGL ℝ N) = -⇑D.cusp := by
  have h := coe_normalizedFrickeOperatorCusp (N := N) 2 D.newform.toCuspForm
  rw [D.newform.normalizedFrickeOperatorCusp_eq_frickeSign_smul D.newform_χ,
    D.frickeSign_newform, atkinLehnerNormalizer_def, sub_self, zpow_zero,
    one_smul] at h
  rw [← D.coe_newform, ← h]
  ext τ
  simp

/-! ### The Hecke relations of the coefficients -/

/-- `aₙ(f)`. -/
abbrev ac (n : ℕ) : ℂ := (qExpansion 1 D.cusp).coeff n

theorem ac_zero : D.ac 0 = 0 := by
  rw [ac, D.qExpansion_cusp_coeff_eq 0 (Nat.zero_le _)]
  have h := D.coeff_sub 0 (Nat.zero_le _)
  rw [coeff_zero_phiZ] at h
  have h' : D.an.getD 0 0 = 0 := by omega
  rw [h']
  simp

theorem ac_one : D.ac 1 = 1 := D.newform.toEigenform_qExpansion_coeff_one

theorem ac_mul_coprime {m n : ℕ} (h : m.Coprime n) : D.ac (m * n) = D.ac m * D.ac n := by
  have hm := D.newform.toEigenform.qExpansion_coeff_mul
    D.newform.toEigenform_qExpansion_coeff_one h
  simp only [Newform.toEigenform_toCuspForm] at hm
  exact hm

omit [NeZero N] in
/-- The trivial character of `(ℤ/N)ˣ`, extended by zero, at an integer prime to `N`. -/
theorem ofUnitHom_one_apply_of_coprime {p : ℕ} (hp : Nat.Coprime p N) :
    (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N) p = 1 := by
  rw [← ZMod.coe_unitOfCoprime p hp, MulChar.ofUnitHom_coe]
  simp

include D in
/-- The trivial character vanishes at the level. -/
theorem ofUnitHom_one_apply_level :
    (MulChar.ofUnitHom (1 : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N) (N : ℕ) = 0 := by
  have : Fact (1 < N) := ⟨D.prime.one_lt⟩
  refine MulChar.map_nonunit _ ?_
  rw [ZMod.natCast_self]
  exact not_isUnit_zero

/-- **`a_{p^{e+2}} = a_p a_{p^{e+1}} − p a_{p^e}`** for `f` at a prime `p ≠ N`. -/
theorem ac_prime_pow_add_two {p : ℕ} (hp : p.Prime) (hpN : p ≠ N) (e : ℕ) :
    D.ac (p ^ (e + 2)) = D.ac p * D.ac (p ^ (e + 1)) - p * D.ac (p ^ e) := by
  have h := D.newform.toEigenform.qExpansion_coeff_prime_pow_add_two
    D.newform.toEigenform_qExpansion_coeff_one hp e
  have hc : Nat.Coprime p N := (Nat.coprime_primes hp D.prime).2 hpN
  simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, D.newform_χ] at h
  change (qExpansion 1 D.newform.toCuspForm).coeff (p ^ (e + 2)) = _
  rw [h, ofUnitHom_one_apply_of_coprime hc]
  norm_num
  rfl

/-- **`a(Nᵉ) = 1` for `f`**, from `U_N f = a_N f` and `a_N = 1`. -/
theorem ac_level_pow (e : ℕ) : D.ac (N ^ e) = 1 := by
  induction e using Nat.twoStepInduction with
  | zero => simpa using D.ac_one
  | one =>
    rw [pow_one]
    exact D.qExpansion_newform_coeff_level
  | more e ih0 ih1 =>
    have h := D.newform.toEigenform.qExpansion_coeff_prime_pow_add_two
      D.newform.toEigenform_qExpansion_coeff_one D.prime e
    simp only [Newform.toEigenform_toCuspForm, Newform.toEigenform_χ, D.newform_χ] at h
    change (qExpansion 1 D.newform.toCuspForm).coeff (N ^ (e + 2)) = _
    rw [h, D.ofUnitHom_one_apply_level]
    change D.ac N * D.ac (N ^ (e + 1)) - _ = _
    rw [ih1, show D.ac N = 1 from D.qExpansion_newform_coeff_level]
    ring

variable {p : ℕ} (hp : p.Prime)
include hp

theorem ac_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : D.ac (p * m) = D.ac p * D.ac m :=
  D.ac_mul_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)

theorem ac_prime_mul_prime_mul (hpN : p ≠ N) (m : ℕ) :
    D.ac (p * (p * m)) = D.ac p * D.ac (p * m) - p * D.ac m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [D.ac_zero]
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hc (k : ℕ) : Nat.Coprime (p ^ k) m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm')
  rw [show p * (p * (p ^ e * m')) = p ^ (e + 2) * m' by ring,
    show p * (p ^ e * m') = p ^ (e + 1) * m' by ring, D.ac_mul_coprime (hc _),
    D.ac_mul_coprime (hc _), D.ac_mul_coprime (hc _), D.ac_prime_pow_add_two hp hpN e]
  ring

end HalfDiffData

end TauTrack.BSDLadder
