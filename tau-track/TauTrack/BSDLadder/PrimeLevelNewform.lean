module

public import TauTrack.BSDLadder.Newform389
public import TauTrack.S51.AnalyticHalf37
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Int.Cast.Lemmas
import all TauCeti.Analysis.Complex.Fuchsian.Cusp.Datum
import all TauCeti.FieldTheory.FunctionField.Place.Basic
import all TauCeti.Geometry.Hodge.Dimension
import all TauCeti.GroupTheory.GroupExtension.Of.FactorSet
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
import all TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimePower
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
import all TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import TauCeti.GroupTheory.GroupExtension.Of.FactorSet

/-!
# A newform of prime level and weight 2 from a table of coefficients

`Newform37.lean`, `Newform389.lean` and `Newform43.lean` turn a cusp form of weight 2 on `Γ₀(N)`,
`N` prime, with a table of its first coefficients into a TauCeti `Newform N 2`. The argument does
not depend on the level; this file states it once.

A `TableEigen N` is a cusp form `f` of weight 2 on `Γ₀(N)`, `N` prime, with integers `a m` such
that

* `aₘ(f) = a m` for `m ≤ M` and `a 1 = 1`,
* `S` exceeds Sturm's bound `⌊2(N + 1)/12⌋` of `S₂(Γ₀(N))`, `2 < S ≤ N` and `(S − 1)² ≤ M`,
* for every prime `p < S` and every `i < S`: `a(pi) + [p ∣ i]·p·a(i/p) = a(p)·a(i)`
  (the first `S` coefficients of `T_p f − a(p) f` vanish).

For such a datum `D`:

* `D.cuspForm_eq_zero_of_coeff`: **Sturm's bound**: a cusp form of weight 2 on `Γ₀(N)` whose
  coefficients `q⁰, …, q^{S−1}` vanish is 0.
* `D.heckeT_prime`: **`T_p f = a(p)·f` for the primes `p < S`**.
* `D.eq_smul_fχ_of_eigen`: **multiplicity one**: the joint eigenspace of these `T_p` with the
  eigenvalues `a(p)` is the line `ℂ f` (the Hecke recurrences and `a₁ = 0` force the coefficients
  below `S` to vanish).
* `D.heckeGen_fχ_eq_smul`: `f` is an eigenvector of the Hecke generator at every `p` (the Hecke
  ring of `Γ₀(N)` is commutative: TauCeti's Atkin–Lehner anti-involution).
* `D.fχ_mem_cuspFormsNew`: `f` is new (`S₂(SL₂(ℤ)) = 0`).
* `D.newform : Newform N 2`, with `D.coe_newform`, `D.newform_χ`, `D.qExpansion_newform_coeff_eq`.
* `D.frickeSign_newform`, `D.rootNumber_newform`, `D.odd_analyticRank_newform`,
  `D.L_newform_one`: if `N ≤ M` and `a N = −1`, the Fricke sign is `+1`, the sign of the
  functional equation is `−1`, the analytic rank is odd and **`L(f, 1) = 0`**.

Classical sources: J. Sturm, *On the congruence of modular forms* (1987); A. O. L. Atkin and
J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970) (`[memory]`).
Template: `Newform43.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 HeckeRing.GLn Filter
open TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.BSDLadder.PrimeLevel

/-- A cusp form of weight 2 on `Γ₀(N)`, `N` prime, with a table `a` of its coefficients up to
`q^M` on which the Hecke relations at the primes below `S` hold for the indices below `S`, where
`S` exceeds Sturm's bound of `S₂(Γ₀(N))`. -/
structure TableEigen (N : ℕ) where
  /-- The cusp form. -/
  f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  /-- The table of coefficients. -/
  a : ℕ → ℤ
  /-- The number of coefficients in Sturm's bound. -/
  S : ℕ
  /-- The length of the table. -/
  M : ℕ
  prime : N.Prime
  sturm : ((2 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat / 12 < S
  S_le : S ≤ N
  two_lt : 2 < S
  sq_le : (S - 1) * (S - 1) ≤ M
  coeff : ∀ m ≤ M, (qExpansion 1 f).coeff m = a m
  one : a 1 = 1
  hecke : ∀ p < S, p.Prime → ∀ i < S,
    a (p * i) + (if p ∣ i then (p : ℤ) * a (i / p) else 0) = a p * a i

namespace TableEigen

variable {N : ℕ} [NeZero N] (D : TableEigen N)

/-! ### Sturm's bound -/

/-- **Sturm's bound at prime level and weight 2**: `S` vanishing coefficients force a cusp form
on `Γ₀(N)` to be 0 (the index of `Γ₀(N)` is `N + 1` and `⌊2(N + 1)/12⌋ < S`). -/
theorem cuspForm_eq_zero_of_coeff (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (h : ∀ i < D.S, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  have hG : CuspForm.toModularFormₗ g = 0 := by
    apply ModularForm.sturm_bound_finiteIndex_SL2Z
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index N D.prime]
    refine lt_of_lt_of_le (b := ((D.S : ℕ) : ℕ∞)) ?_
      (PowerSeries.nat_le_order _ _ fun i hi ↦ h i hi)
    exact_mod_cast D.sturm
  exact CuspForm.toModularFormₗ_injective (by rw [hG, map_zero])

omit [NeZero N] in
theorem mul_le_M {p i : ℕ} (hp : p < D.S) (hi : i < D.S) : p * i ≤ D.M :=
  le_trans (Nat.mul_le_mul (by omega) (by omega)) D.sq_le

omit [NeZero N] in
theorem le_M {i : ℕ} (hi : i < D.S) : i ≤ D.M := by
  have h := D.mul_le_M (p := 1) (by have := D.two_lt; omega) hi
  rwa [one_mul] at h

omit [NeZero N] in
theorem coprime {p : ℕ} (hp : p.Prime) (h : p < D.S) : Nat.Coprime p N :=
  (Nat.coprime_primes hp D.prime).mpr (by have := D.S_le; omega)

/-! ### The trivial-character line -/

/-- `f` in the trivial-character space `S₂(Γ₁(N), 1)`. -/
def fχ : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
  ⟨res D.f, restrict_mem_cuspFormCharSpace_one D.f⟩

omit [NeZero N] in
theorem coe_fχ : ⇑(D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) = ⇑D.f := rfl

omit [NeZero N] in
theorem coeff_fχ (m : ℕ) (hm : m ≤ D.M) :
    (qExpansion 1 (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff m = D.a m := by
  rw [coe_fχ]
  exact D.coeff m hm

omit [NeZero N] in
theorem coeff_fχ_one :
    (qExpansion 1 (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 = 1 := by
  rw [D.coeff_fχ 1 (D.le_M (by have := D.two_lt; omega)), D.one]
  simp

omit [NeZero N] in
theorem fχ_ne_zero : (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) ≠ 0 := by
  intro h
  have h1 := D.coeff_fχ_one
  rw [h] at h1
  have h0 : (⇑(0 : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h1
  simp at h1

/-! ### The Sturm checks at the primes below `S` -/

omit [NeZero N] in
/-- The trivial character at a prime, and the weight-2 power. -/
theorem one_char_mul_pow {p : ℕ} (hp : Nat.Coprime p N) :
    ((1 : (ZMod N)ˣ →* ℂˣ) (ZMod.unitOfCoprime p hp) : ℂ) * (p : ℂ) ^ ((2 : ℤ) - 1) = p := by
  simp

/-- **`T_p f = a(p)·f` for a prime `p < S`**: the form `T_p f − a(p) f` has trivial character,
its `i`-th coefficient is `a_{pi} + p·a_{i/p} − a(p) a_i` (TauCeti's recurrence for `T_p`), and
Sturm's bound needs `i < S`. -/
theorem heckeT_prime {p : ℕ} (hp : p.Prime) (hpS : p < D.S) :
    heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res D.f) = (D.a p : ℂ) • res D.f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpN : Nat.Coprime p N := D.coprime hp hpS
  set ev : ℤ := D.a p with hev
  have hmem : res D.f ∈ cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one D.f
  have hTmem := heckeTCuspNat_mem_cuspFormCharSpace (k := 2) (χ := 1) hp hmem
  have hsum : heckeTCuspNat (N := N) 2 p (res D.f) + (-(ev : ℂ)) • res D.f ∈
      cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
    add_mem hTmem (Submodule.smul_mem _ _ hmem)
  have hg : (⇑(cuspFormCharSpaceOneEquiv N 2 ⟨_, hsum⟩) : ℍ → ℂ) =
      ⇑(heckeTCuspNat (N := N) 2 p (res D.f) + (-(ev : ℂ)) • res D.f) :=
    coe_cuspFormCharSpaceOneEquiv_apply _
  have hzero : cuspFormCharSpaceOneEquiv N 2 ⟨_, hsum⟩ = 0 := by
    apply D.cuspForm_eq_zero_of_coeff
    intro i hi
    have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map N
    have hT' := ModularFormClass.analyticAt_cuspFunction_zero
      (heckeTCuspNat (N := N) 2 p (res D.f)) one_pos h1
    have hr' := ModularFormClass.analyticAt_cuspFunction_zero (res D.f) one_pos h1
    have hs' := ModularFormClass.analyticAt_cuspFunction_zero ((-(ev : ℂ)) • res D.f)
      one_pos h1
    have e : (⇑(heckeTCuspNat (N := N) 2 p (res D.f) + (-(ev : ℂ)) • res D.f) :
        ℍ → ℂ) = ⇑(heckeTCuspNat (N := N) 2 p (res D.f)) +
          (-(ev : ℂ)) • ⇑(res D.f) := rfl
    have e2 : (⇑((-(ev : ℂ)) • res D.f) : ℍ → ℂ) = (-(ev : ℂ)) • ⇑(res D.f) := rfl
    rw [e2] at hs'
    have hrec :=
      qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
        2 hp hpN (1 : (ZMod N)ˣ →* ℂˣ) hmem i
    have hres : (⇑(res D.f) : ℍ → ℂ) = ⇑D.f := rfl
    have hpi : p * i ≤ D.M := D.mul_le_M hpS hi
    have hi' : i ≤ D.M := D.le_M hi
    rw [hg, e, UpperHalfPlane.qExpansion_add hT' hs', UpperHalfPlane.qExpansion_smul hr',
      map_add, PowerSeries.coeff_smul, heckeTCuspNat_def, hrec, hres, one_char_mul_pow,
      D.coeff (p * i) hpi, D.coeff i hi']
    have hci := congrArg (Int.cast : ℤ → ℂ) (D.hecke p hpS hp i hi)
    by_cases hd : p ∣ i
    · simp only [hd, ↓reduceIte] at hci ⊢
      rw [D.coeff (i / p) (le_trans (Nat.div_le_self i p) hi')]
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
    · simp only [hd, ↓reduceIte] at hci ⊢
      push_cast at hci
      rw [smul_eq_mul]
      linear_combination hci
  have hfun : (⇑(heckeTCuspNat (N := N) 2 p (res D.f) + (-(ev : ℂ)) • res D.f) :
      ℍ → ℂ) = 0 := by
    rw [← hg, hzero]
    rfl
  refine DFunLike.ext _ _ fun τ ↦ ?_
  have h := congrFun hfun τ
  have e : (⇑(heckeTCuspNat (N := N) 2 p (res D.f) + (-(ev : ℂ)) • res D.f) τ) =
      heckeTCuspNat (N := N) 2 p (res D.f) τ + (-(ev : ℂ)) * res D.f τ := rfl
  have e' : (⇑((ev : ℂ) • res D.f) τ) = (ev : ℂ) * res D.f τ := rfl
  rw [e, Pi.zero_apply] at h
  rw [e']
  linear_combination h

/-! ### Multiplicity one -/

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

theorem heckeGen_fχ_lt {p : ℕ} (hp : p.Prime) (h : p < D.S) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) D.fχ = (D.a p : ℂ) • D.fχ := by
  apply Subtype.ext
  rw [coe_heckeGen hp]
  exact D.heckeT_prime hp h

/-- **Multiplicity one**: the joint eigenspace of the `T_p`, `p < S` prime, with the eigenvalues
`a(p)` in `S₂(Γ₀(N))` is the line `ℂ f`. -/
theorem eq_smul_fχ_of_eigen (g : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ))
    (hg : ∀ p, p.Prime → p < D.S →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) g = (D.a p : ℂ) • g) :
    g = (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 • D.fχ := by
  set c := (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 with hc
  set h := g - c • D.fχ with hh
  have eh : ∀ p, p.Prime → p < D.S →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) h = (D.a p : ℂ) • h := by
    intro p hp hpS
    rw [hh, map_sub, map_smul, hg p hp hpS, D.heckeGen_fχ_lt hp hpS, smul_sub, smul_comm]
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
  have hzeroS : ∀ m < D.S, a m = (fun _ ↦ (0 : ℂ)) m :=
    Newform389.eq_of_rec a (fun _ ↦ 0) (fun p ↦ (D.a p : ℂ)) (B := D.S - 1)
      (fun q _ hq ↦ by omega) a0 a1
      (fun p hp hpS m _ ↦ coeff_prime_mul_of_heckeGen_eq_smul hp
        (D.coprime hp (by have := D.two_lt; omega)) (eh p hp (by have := D.two_lt; omega)) m)
      (fun _ _ _ _ _ ↦ by simp)
  have hzero : cuspFormCharSpaceOneEquiv N 2 h = 0 := by
    apply D.cuspForm_eq_zero_of_coeff
    intro i hi
    have e : (⇑(cuspFormCharSpaceOneEquiv N 2 h) : ℍ → ℂ) =
        ⇑(h : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) := coe_cuspFormCharSpaceOneEquiv_apply _
    rw [e]
    exact hzeroS i hi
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
those at the primes below `S`, so it preserves their joint eigenspace `ℂ f`. -/
theorem heckeGen_fχ_eq_smul (p : ℕ) :
    ∃ c : ℂ, heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) D.fχ = c • D.fχ := by
  set g := heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) D.fχ with hg
  refine ⟨_, D.eq_smul_fχ_of_eigen g fun q hq hqS ↦ ?_⟩
  rw [hg, heckeGen_comm p q, D.heckeGen_fχ_lt hq hqS, map_smul]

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

/-- **`f` as a TauCeti newform of level `N`, weight 2, trivial nebentypus.** -/
@[no_expose] def newform : Newform N 2 where
  toEigenformAwayFromLevel := EigenformAwayFromLevel.ofForallPrime D.fχ.property D.fχ_ne_zero
    fun p _ _ ↦ D.heckeGen_fχ_eq_smul p
  isNew := D.fχ_mem_cuspFormsNew
  isNorm := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]
    exact D.coeff_fχ_one

theorem coe_newform : ⇑D.newform.toCuspForm = ⇑D.f := by rfl

theorem newform_χ : D.newform.χ = 1 := by rfl

/-- **The coefficients `a₀, …, a_M` of the newform.** -/
theorem qExpansion_newform_coeff_eq (m : ℕ) (hm : m ≤ D.M) :
    (qExpansion 1 D.newform.toCuspForm).coeff m = D.a m :=
  D.coeff_fχ m hm

/-! ### The Fricke sign and the central value -/

section Sign

variable (hNM : N ≤ D.M) (haN : D.a N = -1)
include hNM haN

/-- **`a_N = −1`.** -/
theorem qExpansion_newform_coeff_level : (qExpansion 1 D.newform.toCuspForm).coeff N = -1 := by
  rw [D.qExpansion_newform_coeff_eq N hNM, haN]
  simp

/-- **The Fricke sign is `+1`**: `a_N = −ε_N·(√N)⁰` and `a_N = −1`. -/
theorem frickeSign_newform : D.newform.frickeSign D.newform_χ = 1 := by
  have hpsq : ¬ N ^ 2 ∣ N := by
    intro h
    have := Nat.le_of_dvd D.prime.pos h
    nlinarith [D.prime.two_le]
  have h := D.newform.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul D.newform_χ
    D.prime dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    D.newform.atkinLehnerSign_self D.newform_χ, D.qExpansion_newform_coeff_level hNM haN] at h
  linear_combination h

/-- **The sign of the functional equation of `L(f, s)` is `i²·(+1) = −1`.** -/
theorem rootNumber_newform :
    Complex.I ^ (2 : ℤ) * D.newform.frickeSign D.newform_χ = -1 := by
  rw [D.frickeSign_newform hNM haN, zpow_two, Complex.I_mul_I, mul_one]

/-- **The analytic rank of `f` is odd**, from the root number `−1` (TauCeti's parity theorem). -/
theorem odd_analyticRank_newform :
    Odd (D.newform.analyticRank (by norm_num : (0 : ℤ) < 2)) :=
  TauTrack.S51.odd_analyticRank_of_coeff_prime_eq_neg_one D.prime D.newform D.newform_χ
    (D.qExpansion_newform_coeff_level hNM haN)

/-- **`L(f, 1) = 0`**: the entire `L`-function of the newform vanishes at the central point. -/
theorem L_newform_one :
    ModularForm.L (by norm_num : (0 : ℤ) < 2) D.newform.toCuspForm 1 = 0 := by
  have h := (D.newform.analyticRank_pos_iff (by norm_num : (0 : ℤ) < 2)).1
    (D.odd_analyticRank_newform hNM haN).pos
  rwa [show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num] at h

end Sign

end TableEigen

end TauTrack.BSDLadder.PrimeLevel
