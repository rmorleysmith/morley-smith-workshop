module

public import TauTrack.BSDLadder.Newform389Blocks1
public import TauTrack.BSDLadder.Newform389Blocks2
public import TauTrack.BSDLadder.Newform389Blocks3
public import TauTrack.BSDLadder.Newform389Blocks4
public import TauTrack.BSDLadder.Newform389Blocks5
public import TauTrack.BSDLadder.Newform37
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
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
import all TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
import all TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import all TauTrack.BSDLadder.Newform389Lattices
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# The newform of level 389 as `½ Σ vₖ θₖ`, a TauCeti `Newform 389 2`

The 22 lattices of `Newform389Data.lean` are the norm forms of the left ideal classes of a maximal
order of the quaternion algebra ramified at `{389, ∞}`, up to isometry. Their theta series are
modular forms of weight 2 on `Γ₀(389)` (`Newform389Lattices.lean`, from TauCeti's theta series of
even lattices of level `N`; the level-37 file `S52/Theta37.lean` takes the same route), and the
combination `f = ½ Σ vₖ θₖ` with `Σ vₖ = 0` is a cusp form (`combCusp`).

* `qExpansion_cusp389_coeff`: `aₘ(f) = ½ R(m)` with `R(m) = Σₖ vₖ rₖ(2m)`; `R_one`: `a₁ = 1`.
* `R_rec`, `heckeT_cusp389`: **`T_p f = a_p(389a1) f` for every prime `p ≤ 61`**, exactly (for all
  coefficients), from Eichler's relation for the combination (`brandt2`, …, `brandt61`:
  252 kernel-checked blocks of plane certificates and the left-eigenvector checks).
* `cuspForm389_eq_zero_of_coeff`: **the Sturm bound at level 389**: the index of `Γ₀(389)` is 390,
  so 66 vanishing coefficients force a cusp form of weight 2 to be 0.
* `eq_zero_of_rec`: the Hecke recurrences at the primes `p ≤ 61` and `a₀ = a₁ = 0` force
  `aₘ = 0` for `m ≤ 66` (every `m ≤ 66` has a prime factor `≤ 61`).
* `eq_smul_f389χ_of_eigen`: **multiplicity one**: the joint eigenspace of the `T_p`, `p ≤ 61`, with
  the eigenvalues `a_p(389a1)` is the line `ℂ f`.
* `heckeGen_f389χ_eq_smul`: hence `f` is an eigenvector of every `T_p` (the Hecke ring of `Γ₀(389)`
  is commutative: TauCeti's Atkin–Lehner anti-involution).
* `f389χ_mem_cuspFormsNew`: `f` is new (`S₂(SL₂(ℤ)) = 0`).
* `newform389 : Newform 389 2`, `coe_newform389`, `newform389_χ`.
* `qExpansion_newform389_coeff_eq`: **its coefficients `a₀, …, a₆₆` are those of 389a1**
  (`an389`); in particular `a₂ = −2`.

The modularity of 389a1 is not used: every statement is about the theta series. No named inputs.

Classical sources: M. Eichler, *Über die Darstellbarkeit von Modulformen durch Thetareihen*,
J. reine angew. Math. 195 (1955); A. Pizer, *An algorithm for computing modular forms on `Γ₀(N)`*,
J. Algebra 64 (1980); J. Sturm (1987) for the bound; A. O. L. Atkin and J. Lehner (1970) for
newforms (`[memory]`).

Lane D of the 8 Dec 2026 push (round 3).
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 HeckeRing.GLn Filter
open TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.BSDLadder.Newform389

/-! ### The cusp form and its coefficients -/

theorem sum_vv : ∑ k : Fin 22, vv k = 0 := by
  simp [Fin.sum_univ_succ, vv, vList]

/-- **The cusp form `½ Σ vₖ θₖ` on `Γ₀(389)`.** -/
def cusp389 : CuspForm ((Gamma0 389).map (mapGL ℝ)) 2 :=
  combCusp Ls (fun k ↦ vv k) sum_vv

/-- `R(m) = Σₖ vₖ rₖ(2m)`: twice the `m`-th coefficient. -/
def R (m : ℕ) : ℤ := ∑ k ∈ Finset.range 22, vv k * (rep (Gs k) (2 * m) : ℤ)

theorem qExpansion_cusp389_coeff (m : ℕ) :
    (qExpansion 1 cusp389).coeff m = (1 / 2 : ℂ) * (R m : ℂ) := by
  rw [cusp389, qExpansion_combCusp_coeff, R]
  congr 1
  simp only [Ls_G]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (vv k : ℂ) * ((rep (Gs k) (2 * m) : ℕ) : ℂ)) 22]
  push_cast
  rfl

theorem R_one : R 1 = 2 := by
  simp only [R, Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_one, mul_one]
  simp [vv, vList, rep_two_0, rep_two_1, rep_two_2, rep_two_4, rep_two_5, rep_two_6, rep_two_8,
    rep_two_9, rep_two_11, rep_two_13, rep_two_14, rep_two_15, rep_two_17, rep_two_20]

/-- **Eichler's relation for `R` at `p` is the Hecke recurrence.** -/
theorem R_rec {p : ℕ} (h : ∀ n : ℕ, ∑ i ∈ Finset.range 22, vv i * ((rep (Gs i) (2 * p * n) : ℤ) +
      p * if p ∣ n then (rep (Gs i) (2 * (n / p : ℕ)) : ℤ) else 0) = lam p * R n) (n : ℕ) :
    R (p * n) = lam p * R n - if p ∣ n then p * R (n / p) else 0 := by
  rw [← h n]
  have e : ∀ i, rep (Gs i) (2 * ((p * n : ℕ) : ℤ)) = rep (Gs i) (2 * p * n) := fun i ↦ by
    congr 1
    push_cast
    ring
  simp only [R, e, mul_add, Finset.sum_add_distrib]
  split_ifs
  · rw [Finset.mul_sum]
    simp only [mul_left_comm]
    ring
  · simp

/-- **`T_p f = λ f` from the recurrence of `R`.** -/
theorem heckeT_cusp389 {p : ℕ} (hp : p.Prime) (hp389 : Nat.Coprime p 389)
    (h : ∀ n, R (p * n) = lam p * R n - if p ∣ n then p * R (n / p) else 0) :
    heckeTCuspNat (N := 389) 2 p (_hn := ⟨hp.ne_zero⟩) (res cusp389) =
      (lam p : ℂ) • res cusp389 := by
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hp389
    (restrict_mem_cuspFormCharSpace_one cusp389)]
  intro m
  have hres : (⇑(res cusp389) : ℍ → ℂ) = ⇑cusp389 := rfl
  rw [hres, qExpansion_cusp389_coeff, qExpansion_cusp389_coeff, qExpansion_cusp389_coeff, h m]
  simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  split_ifs
  · push_cast
    simp only [zpow_one]
    ring
  · push_cast
    ring

theorem prime_le_61 {p : ℕ} (hp : p.Prime) (h : p ≤ 61) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) := by
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

/-- **`T_p f = a_p(389a1)·f` for every prime `p ≤ 61`.** -/
theorem heckeT_cusp389_le {p : ℕ} (hp : p.Prime) (h : p ≤ 61) :
    heckeTCuspNat (N := 389) 2 p (_hn := ⟨hp.ne_zero⟩) (res cusp389) =
      (lam p : ℂ) • res cusp389 := by
  have hc : Nat.Coprime p 389 := (Nat.coprime_primes hp (by norm_num)).mpr (by omega)
  have hm := prime_le_61 hp h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  exacts [heckeT_cusp389 hp hc (R_rec brandt2), heckeT_cusp389 hp hc (R_rec brandt3),
    heckeT_cusp389 hp hc (R_rec brandt5), heckeT_cusp389 hp hc (R_rec brandt7),
    heckeT_cusp389 hp hc (R_rec brandt11), heckeT_cusp389 hp hc (R_rec brandt13),
    heckeT_cusp389 hp hc (R_rec brandt17), heckeT_cusp389 hp hc (R_rec brandt19),
    heckeT_cusp389 hp hc (R_rec brandt23), heckeT_cusp389 hp hc (R_rec brandt29),
    heckeT_cusp389 hp hc (R_rec brandt31), heckeT_cusp389 hp hc (R_rec brandt37),
    heckeT_cusp389 hp hc (R_rec brandt41), heckeT_cusp389 hp hc (R_rec brandt43),
    heckeT_cusp389 hp hc (R_rec brandt47), heckeT_cusp389 hp hc (R_rec brandt53),
    heckeT_cusp389 hp hc (R_rec brandt59), heckeT_cusp389 hp hc (R_rec brandt61)]

/-! ### Recurrences determine the first 67 coefficients -/

/-- **The Hecke recurrences at the primes `p ≤ B` determine `aₘ` for `m < M`** from `a₀` and
`a₁`, when every prime below `M` is at most `B`. -/
theorem eq_of_rec (a b c : ℕ → ℂ) {M B : ℕ} (hB : ∀ q, q.Prime → q < M → q ≤ B)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (ha : ∀ p, p.Prime → p ≤ B → ∀ m, p * m < M →
      a (p * m) = c p * a m - if p ∣ m then (p : ℂ) * a (m / p) else 0)
    (hb : ∀ p, p.Prime → p ≤ B → ∀ m, p * m < M →
      b (p * m) = c p * b m - if p ∣ m then (p : ℂ) * b (m / p) else 0) :
    ∀ m < M, a m = b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      exacts [h0, h1]
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    have hpB : m.minFac ≤ B := hB _ hp (lt_of_le_of_lt (Nat.minFac_le (by omega)) hm)
    have h2 := hp.two_le
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0' | h0'
      · rw [h0', mul_zero] at hk
        omega
      · exact h0'
    have hkm : k < m := by
      rw [hk]
      nlinarith
    have hkp : k / m.minFac < m := lt_of_le_of_lt (Nat.div_le_self _ _) hkm
    rw [hk] at hm ⊢
    rw [ha _ hp hpB k hm, hb _ hp hpB k hm, ih k hkm (by omega)]
    split_ifs
    · rw [ih _ hkp (by omega)]
    · rfl

theorem primes_le_61 (q : ℕ) (hq : q.Prime) (h : q < 67) : q ≤ 61 := by
  interval_cases q <;> first | omega | (exfalso; norm_num at hq)

/-- The list `an389` satisfies the Hecke recurrences below 67. -/
theorem an389_rec : ∀ p < 62, p.Prime → ∀ m < 67, p * m < 67 →
    an389.getD (p * m) 0 = lam p * an389.getD m 0 -
      (if p ∣ m then (p : ℤ) * an389.getD (m / p) 0 else 0) := by
  decide +kernel

/-! ### The Sturm bound at level 389 -/

/-- **The Sturm bound at level 389 and weight 2**: 66 vanishing coefficients force a cusp form
on `Γ₀(389)` to be 0 (the index of `Γ₀(389)` is 390 and `⌊2·390/12⌋ = 65`). -/
theorem cuspForm389_eq_zero_of_coeff (g : CuspForm ((Gamma0 389).map (mapGL ℝ)) 2)
    (h : ∀ i < 66, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  have hG : CuspForm.toModularFormₗ g = 0 := by
    apply ModularForm.sturm_bound_finiteIndex_SL2Z
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index 389 (by norm_num)]
    refine lt_of_lt_of_le (b := ((66 : ℕ) : ℕ∞)) ?_
      (PowerSeries.nat_le_order _ _ fun i hi ↦ h i hi)
    exact_mod_cast (by decide : ((2 : ℤ) * ((389 + 1 : ℕ) : ℤ)).toNat / 12 < 66)
  exact CuspForm.toModularFormₗ_injective (by rw [hG, map_zero])

/-! ### The trivial-character line and multiplicity one -/

/-- `cusp389` in the trivial-character space `S₂(Γ₁(389), 1)`. -/
def f389χ : cuspFormCharSpace (N := 389) 2 (1 : (ZMod 389)ˣ →* ℂˣ) :=
  ⟨res cusp389, restrict_mem_cuspFormCharSpace_one cusp389⟩

theorem coe_f389χ : ⇑(f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) = ⇑cusp389 := rfl

theorem coeff_f389χ (m : ℕ) :
    (qExpansion 1 (f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)).coeff m =
      (1 / 2 : ℂ) * (R m : ℂ) := by
  rw [coe_f389χ]
  exact qExpansion_cusp389_coeff m

theorem coeff_f389χ_one :
    (qExpansion 1 (f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)).coeff 1 = 1 := by
  rw [coeff_f389χ, R_one]
  norm_num

theorem f389χ_ne_zero : (f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) ≠ 0 := by
  intro h
  have h1 := coeff_f389χ_one
  rw [h] at h1
  have h0 : (⇑(0 : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h1
  simp at h1

/-- The Hecke ring generator at a prime acts on the trivial-character space as `T_p`. -/
theorem coe_heckeGen {p : ℕ} (hp : p.Prime)
    (g : cuspFormCharSpace (N := 389) 2 (1 : (ZMod 389)ˣ →* ℂˣ)) :
    (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 p) g :
        CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) =
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) (g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) :=
  coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 2 1 hp g

/-- The Hecke recurrence of an eigenvector of the generator at a good prime. -/
theorem coeff_prime_mul_of_heckeGen_eq_smul {p : ℕ} (hp : p.Prime) (hp389 : Nat.Coprime p 389)
    {g : cuspFormCharSpace (N := 389) 2 (1 : (ZMod 389)ˣ →* ℂˣ)} {c : ℂ}
    (h : heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 p) g = c • g) (m : ℕ) :
    (qExpansion 1 (g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)).coeff (p * m) =
      c * (qExpansion 1 (g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)).coeff m -
        if p ∣ m then (p : ℂ) *
          (qExpansion 1 (g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)).coeff (m / p) else 0 := by
  have hT : heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩)
      (g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) =
      c • (g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) := by
    rw [← coe_heckeGen hp, h]
    rfl
  have := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hp389 g.property c).1
    hT m
  rw [this]
  simp

theorem coprime_389 {p : ℕ} (hp : p.Prime) (h : p ≤ 61) : Nat.Coprime p 389 :=
  (Nat.coprime_primes hp (by norm_num)).mpr (by omega)

theorem heckeGen_f389χ_le {p : ℕ} (hp : p.Prime) (h : p ≤ 61) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 p) f389χ = (lam p : ℂ) • f389χ := by
  apply Subtype.ext
  rw [coe_heckeGen hp]
  exact heckeT_cusp389_le hp h

/-- **Multiplicity one**: the joint eigenspace of the `T_p`, `p ≤ 61`, with eigenvalues
`a_p(389a1)`, is the line `ℂ f`. -/
theorem eq_smul_f389χ_of_eigen (g : cuspFormCharSpace (N := 389) 2 (1 : (ZMod 389)ˣ →* ℂˣ))
    (hg : ∀ p, p.Prime → p ≤ 61 →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 p) g = (lam p : ℂ) • g) :
    g = (qExpansion 1 (g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)).coeff 1 • f389χ := by
  set c := (qExpansion 1 (g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)).coeff 1 with hc
  set h := g - c • f389χ with hh
  have eh : ∀ p, p.Prime → p ≤ 61 →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 p) h = (lam p : ℂ) • h := by
    intro p hp hp61
    rw [hh, map_sub, map_smul, hg p hp hp61, heckeGen_f389χ_le hp hp61, smul_sub, smul_comm]
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 (h : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)).coeff m
    with ha
  have h1mem := TauCeti.one_mem_strictPeriods_Gamma1_map 389
  have a0 : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero _ one_pos h1mem
  have a1 : a 1 = 0 := by
    have hg' := ModularFormClass.analyticAt_cuspFunction_zero
      (g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) one_pos h1mem
    have hf' := ModularFormClass.analyticAt_cuspFunction_zero
      (c • (f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)) one_pos h1mem
    have hf'' := ModularFormClass.analyticAt_cuspFunction_zero
      (f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) one_pos h1mem
    have e : (⇑(h : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) : ℍ → ℂ) =
        ⇑(g : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) -
          c • ⇑(f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) := rfl
    have e' : (⇑(c • (f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2)) : ℍ → ℂ) =
        c • ⇑(f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) := rfl
    rw [e'] at hf'
    simp only [ha]
    rw [e, UpperHalfPlane.qExpansion_sub hg' hf', UpperHalfPlane.qExpansion_smul hf'', map_sub,
      PowerSeries.coeff_smul, coeff_f389χ_one, ← hc]
    simp
  have hzero66 : ∀ m < 67, a m = (fun _ ↦ (0 : ℂ)) m :=
    eq_of_rec a (fun _ ↦ 0) (fun p ↦ (lam p : ℂ)) primes_le_61 a0 a1
      (fun p hp hp61 m _ ↦ coeff_prime_mul_of_heckeGen_eq_smul hp (coprime_389 hp hp61)
        (eh p hp hp61) m)
      (fun _ _ _ _ _ ↦ by simp)
  have hzero : cuspFormCharSpaceOneEquiv 389 2 h = 0 := by
    apply cuspForm389_eq_zero_of_coeff
    intro i hi
    have e : (⇑(cuspFormCharSpaceOneEquiv 389 2 h) : ℍ → ℂ) =
        ⇑(h : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) := coe_cuspFormCharSpaceOneEquiv_apply _
    rw [e]
    exact hzero66 i (by omega)
  have h0 : h = 0 := by
    have := congrArg (cuspFormCharSpaceOneEquiv 389 2).symm hzero
    rwa [LinearEquiv.symm_apply_apply, map_zero] at this
  rw [hh, sub_eq_zero] at h0
  exact h0

/-- The `Γ₀(389)` Hecke ring is commutative on the trivial-character space. -/
theorem heckeGen_comm (p q : ℕ) (g : cuspFormCharSpace (N := 389) 2 (1 : (ZMod 389)ˣ →* ℂˣ)) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 q)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 p) g) =
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 p)
        (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 q) g) := by
  have h := (Commute.map
    (HeckeCosetModule.mul_comm_of_antiInvolution ℤ (atkinLehnerAntiInvolution 389)
      (atkinLehnerAntiInvolution_onHeckeCoset_eq_self 389)
      (heckeTGeneratorGamma0 389 q) (heckeTGeneratorGamma0 389 p))
    (heckeRingHomCuspCharSpace (N := 389) 2 (1 : (ZMod 389)ˣ →* ℂˣ))).eq
  exact LinearMap.congr_fun h g

/-- **`f` is an eigenvector of the Hecke generator at every `p`.** -/
theorem heckeGen_f389χ_eq_smul (p : ℕ) :
    ∃ c : ℂ, heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 p) f389χ = c • f389χ := by
  set g := heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 389 p) f389χ with hg
  refine ⟨_, eq_smul_f389χ_of_eigen g fun q hq hq61 ↦ ?_⟩
  rw [hg, heckeGen_comm p q, heckeGen_f389χ_le hq hq61, map_smul]

/-! ### Newness -/

/-- **`f` is new**: the only proper divisor level of 389 is 1, where `S₂ = 0`. -/
theorem f389χ_mem_cuspFormsNew :
    (f389χ : CuspForm ((Gamma1 389).map (mapGL ℝ)) 2) ∈ cuspFormsNew 389 2 := by
  rw [mem_cuspFormsNew_iff]
  intro M d h hM g
  have hM1 : M = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 389)).1 (dvd_of_mul_left_dvd h) with h1 | h2
    · exact h1
    · exact absurd h2 hM
  subst hM1
  obtain rfl := Newform11.cuspForm_levelOne_two_eq_zero g
  convert CuspForm.peterssonInnerCosets_zero_left (Γ := Gamma1 389) _ using 2
  ext τ
  simp

/-! ### The newform -/

/-- **`½ Σ vₖ θₖ` as a TauCeti newform of level 389, weight 2, trivial nebentypus.** -/
@[no_expose] def newform389 : Newform 389 2 where
  toEigenformAwayFromLevel := EigenformAwayFromLevel.ofForallPrime f389χ.property f389χ_ne_zero
    fun p _ _ ↦ heckeGen_f389χ_eq_smul p
  isNew := f389χ_mem_cuspFormsNew
  isNorm := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]
    exact coeff_f389χ_one

theorem coe_newform389 : ⇑newform389.toCuspForm = ⇑cusp389 := by rfl

theorem newform389_χ : newform389.χ = 1 := by rfl

theorem qExpansion_newform389_coeff (m : ℕ) :
    (qExpansion 1 newform389.toCuspForm).coeff m = (1 / 2 : ℂ) * (R m : ℂ) :=
  coeff_f389χ m

/-- **The coefficients `a₀, …, a₆₆` of the newform are those of 389a1.** -/
theorem qExpansion_newform389_coeff_eq (m : ℕ) (hm : m < 67) :
    (qExpansion 1 newform389.toCuspForm).coeff m = (an389.getD m 0 : ℂ) := by
  refine eq_of_rec (fun m ↦ (qExpansion 1 newform389.toCuspForm).coeff m)
    (fun m ↦ (an389.getD m 0 : ℂ)) (fun p ↦ (lam p : ℂ)) primes_le_61 ?_ ?_ ?_ ?_ m hm
  · rw [CuspFormClass.qExpansion_coeff_zero _ one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map 389)]
    simp [an389]
  · rw [qExpansion_newform389_coeff, R_one]
    simp [an389]
  · intro p hp hp61 n _
    exact coeff_prime_mul_of_heckeGen_eq_smul hp (coprime_389 hp hp61)
      (heckeGen_f389χ_le hp hp61) n
  · intro p hp hp61 n hn
    have := an389_rec p (by omega) hp n (by nlinarith [hp.two_le]) hn
    rw [this]
    push_cast
    split_ifs <;> simp

theorem qExpansion_newform389_coeff_two : (qExpansion 1 newform389.toCuspForm).coeff 2 = -2 := by
  rw [qExpansion_newform389_coeff_eq 2 (by norm_num)]
  simp [an389]

end TauTrack.BSDLadder.Newform389
