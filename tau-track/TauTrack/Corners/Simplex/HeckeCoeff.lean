/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.BSDLadder.PrimeLevelNewform
import TauTrack.GrossPrime.Formula

/-!
# A newform of prime level from Hecke relations below Sturm's bound, complex coefficients

`BSDLadder.PrimeLevelNewform.TableEigen` turns a cusp form of weight 2 on `Γ₀(N)`, `N` prime, with
an integer table of coefficients satisfying the Hecke relations below Sturm's bound into a TauCeti
`Newform N 2`. The integers enter that argument only through their images in `ℂ`. This file states
the same argument for the coefficients `c(m) = a_m(f) ∈ ℂ` themselves, so that it applies to the
newforms of a Galois orbit, whose coefficients lie in a totally real field.

A `CoeffEigen N` is a cusp form `f` of weight 2 on `Γ₀(N)`, `N` prime, with `c(1) = 1`, and `S`
exceeding Sturm's bound `⌊2(N + 1)/12⌋` of `S₂(Γ₀(N))`, `2 < S ≤ N`, such that for every prime
`p < S` and every `i < S`: `c(pi) + [p ∣ i]·p·c(i/p) = c(p)·c(i)`.

* `heckeT_prime`: **`T_p f = c(p)·f` for the primes `p < S`** (Sturm's bound).
* `eq_smul_fχ_of_eigen`: **multiplicity one** for the joint eigenspace of these `T_p`.
* `newform`: **`f` as a TauCeti `Newform N 2`** (the Hecke ring of `Γ₀(N)` is commutative,
  TauCeti's Atkin–Lehner anti-involution; `S₂(SL₂(ℤ)) = 0` gives newness).
* `isWeightTwoHeckeSeq`: **the coefficients of `f` form a normalised Hecke sequence**
  (`GrossPrime.isWeightTwoHeckeSeq_of_newform`).

The proofs are those of `TableEigen` (`BSDLadder/PrimeLevelNewform.lean`), read on `c`.
Classical sources: J. Sturm, *On the congruence of modular forms* (1987); A. O. L. Atkin and
J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970).
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 HeckeRing.GLn Filter
open TauTrack.Manin.LevelN
open TauTrack.BSDLadder TauTrack.GrossZagier.RankinSelbergOne
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.Corners.Simplex

/-- A cusp form of weight 2 on `Γ₀(N)`, `N` prime, normalised, whose coefficients satisfy the
Hecke relations at the primes below `S` for the indices below `S`, where `S` exceeds Sturm's
bound of `S₂(Γ₀(N))`. -/
structure CoeffEigen (N : ℕ) where
  /-- The cusp form. -/
  f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  /-- The number of coefficients in Sturm's bound. -/
  S : ℕ
  prime : N.Prime
  sturm : ((2 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat / 12 < S
  S_le : S ≤ N
  two_lt : 2 < S
  one : (qExpansion 1 f).coeff 1 = 1
  hecke : ∀ p < S, p.Prime → ∀ i < S,
    (qExpansion 1 f).coeff (p * i) +
        (if p ∣ i then (p : ℂ) * (qExpansion 1 f).coeff (i / p) else 0) =
      (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff i

namespace CoeffEigen

variable {N : ℕ} [NeZero N] (D : CoeffEigen N)

/-- The coefficients of `f`. -/
def c (m : ℕ) : ℂ := (qExpansion 1 D.f).coeff m

/-- **Sturm's bound at prime level and weight 2**. -/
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
theorem coprime {p : ℕ} (hp : p.Prime) (h : p < D.S) : Nat.Coprime p N :=
  (Nat.coprime_primes hp D.prime).mpr (by have := D.S_le; omega)

/-- `f` in the trivial-character space `S₂(Γ₁(N), 1)`. -/
def fχ : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
  ⟨res D.f, restrict_mem_cuspFormCharSpace_one D.f⟩

omit [NeZero N] in
theorem coe_fχ : ⇑(D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) = ⇑D.f := rfl

omit [NeZero N] in
theorem coeff_fχ (m : ℕ) :
    (qExpansion 1 (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff m = D.c m := by
  rw [coe_fχ]
  rfl

omit [NeZero N] in
theorem coeff_fχ_one :
    (qExpansion 1 (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 = 1 := by
  rw [D.coeff_fχ 1]
  exact D.one

omit [NeZero N] in
theorem fχ_ne_zero : (D.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) ≠ 0 := by
  intro h
  have h1 := D.coeff_fχ_one
  rw [h] at h1
  have h0 : (⇑(0 : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) : ℍ → ℂ) = 0 := rfl
  rw [h0, UpperHalfPlane.qExpansion_zero] at h1
  simp at h1

omit [NeZero N] in
theorem one_char_mul_pow {p : ℕ} (hp : Nat.Coprime p N) :
    ((1 : (ZMod N)ˣ →* ℂˣ) (ZMod.unitOfCoprime p hp) : ℂ) * (p : ℂ) ^ ((2 : ℤ) - 1) = p := by
  simp

/-- **`T_p f = c(p)·f` for a prime `p < S`**: `T_p f − c(p) f` has trivial character and its
`i`-th coefficient `c(pi) + p·c(i/p) − c(p) c(i)` vanishes for `i < S`. -/
theorem heckeT_prime {p : ℕ} (hp : p.Prime) (hpS : p < D.S) :
    heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res D.f) = D.c p • res D.f := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpN : Nat.Coprime p N := D.coprime hp hpS
  set ev : ℂ := D.c p with hev
  have hmem : res D.f ∈ cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one D.f
  have hTmem := heckeTCuspNat_mem_cuspFormCharSpace (k := 2) (χ := 1) hp hmem
  have hsum : heckeTCuspNat (N := N) 2 p (res D.f) + (-ev) • res D.f ∈
      cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
    add_mem hTmem (Submodule.smul_mem _ _ hmem)
  have hg : (⇑(cuspFormCharSpaceOneEquiv N 2 ⟨_, hsum⟩) : ℍ → ℂ) =
      ⇑(heckeTCuspNat (N := N) 2 p (res D.f) + (-ev) • res D.f) :=
    coe_cuspFormCharSpaceOneEquiv_apply _
  have hzero : cuspFormCharSpaceOneEquiv N 2 ⟨_, hsum⟩ = 0 := by
    apply D.cuspForm_eq_zero_of_coeff
    intro i hi
    have h1 := TauCeti.one_mem_strictPeriods_Gamma1_map N
    have hT' := ModularFormClass.analyticAt_cuspFunction_zero
      (heckeTCuspNat (N := N) 2 p (res D.f)) one_pos h1
    have hr' := ModularFormClass.analyticAt_cuspFunction_zero (res D.f) one_pos h1
    have hs' := ModularFormClass.analyticAt_cuspFunction_zero ((-ev) • res D.f) one_pos h1
    have e : (⇑(heckeTCuspNat (N := N) 2 p (res D.f) + (-ev) • res D.f) : ℍ → ℂ) =
        ⇑(heckeTCuspNat (N := N) 2 p (res D.f)) + (-ev) • ⇑(res D.f) := rfl
    have e2 : (⇑((-ev) • res D.f) : ℍ → ℂ) = (-ev) • ⇑(res D.f) := rfl
    rw [e2] at hs'
    have hrec :=
      qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_mem_cuspFormCharSpace
        2 hp hpN (1 : (ZMod N)ˣ →* ℂˣ) hmem i
    have hres : (⇑(res D.f) : ℍ → ℂ) = ⇑D.f := rfl
    rw [hg, e, UpperHalfPlane.qExpansion_add hT' hs', UpperHalfPlane.qExpansion_smul hr',
      map_add, PowerSeries.coeff_smul, heckeTCuspNat_def, hrec, hres, one_char_mul_pow]
    have hci := D.hecke p hpS hp i hi
    simp only [c] at hev
    by_cases hd : p ∣ i
    · simp only [hd, ↓reduceIte] at hci ⊢
      rw [smul_eq_mul, hev]
      linear_combination hci
    · simp only [hd, ↓reduceIte] at hci ⊢
      rw [smul_eq_mul, hev]
      linear_combination hci
  have hfun : (⇑(heckeTCuspNat (N := N) 2 p (res D.f) + (-ev) • res D.f) : ℍ → ℂ) = 0 := by
    rw [← hg, hzero]
    rfl
  refine DFunLike.ext _ _ fun τ ↦ ?_
  have h := congrFun hfun τ
  have e : (⇑(heckeTCuspNat (N := N) 2 p (res D.f) + (-ev) • res D.f) τ) =
      heckeTCuspNat (N := N) 2 p (res D.f) τ + (-ev) * res D.f τ := rfl
  have e' : (⇑(ev • res D.f) τ) = ev * res D.f τ := rfl
  rw [e, Pi.zero_apply] at h
  rw [e']
  linear_combination h

/-- The Hecke ring generator at a prime acts on the trivial-character space as `T_p`. -/
theorem coe_heckeGen {p : ℕ} (hp : p.Prime)
    (g : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ)) :
    (heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) g :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) =
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :=
  coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 2 1 hp g

theorem heckeGen_fχ_lt {p : ℕ} (hp : p.Prime) (h : p < D.S) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) D.fχ = D.c p • D.fχ := by
  apply Subtype.ext
  rw [coe_heckeGen hp]
  exact D.heckeT_prime hp h

/-- **Multiplicity one**: the joint eigenspace of the `T_p`, `p < S` prime, with the eigenvalues
`c(p)` in `S₂(Γ₀(N))` is the line `ℂ f`. -/
theorem eq_smul_fχ_of_eigen (g : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ))
    (hg : ∀ p, p.Prime → p < D.S →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) g = D.c p • g) :
    g = (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 • D.fχ := by
  set c := (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 with hc
  set h := g - c • D.fχ with hh
  have eh : ∀ p, p.Prime → p < D.S →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) h = D.c p • h := by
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
    Newform389.eq_of_rec a (fun _ ↦ 0) (fun p ↦ D.c p) (B := D.S - 1)
      (fun q _ hq ↦ by omega) a0 a1
      (fun p hp hpS m _ ↦ PrimeLevel.TableEigen.coeff_prime_mul_of_heckeGen_eq_smul hp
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

/-- **`f` is an eigenvector of the Hecke generator at every `p`.** -/
theorem heckeGen_fχ_eq_smul (p : ℕ) :
    ∃ c : ℂ, heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) D.fχ = c • D.fχ := by
  set g := heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) D.fχ with hg
  refine ⟨_, D.eq_smul_fχ_of_eigen g fun q hq hqS ↦ ?_⟩
  rw [hg, PrimeLevel.TableEigen.heckeGen_comm p q, D.heckeGen_fχ_lt hq hqS, map_smul]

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

/-- **`f` as a TauCeti newform of level `N`, weight 2, trivial nebentypus.** -/
def newform : Newform N 2 where
  toEigenformAwayFromLevel := EigenformAwayFromLevel.ofForallPrime D.fχ.property D.fχ_ne_zero
    fun p _ _ ↦ D.heckeGen_fχ_eq_smul p
  isNew := D.fχ_mem_cuspFormsNew
  isNorm := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]
    exact D.coeff_fχ_one

theorem coe_newform : ⇑D.newform.toCuspForm = ⇑D.f := rfl

theorem newform_χ : D.newform.χ = 1 := rfl

/-- **The coefficients of `f` form a normalised Hecke sequence of level `N`.** -/
theorem isWeightTwoHeckeSeq : IsWeightTwoHeckeSeq N (fun m ↦ (qExpansion 1 D.f).coeff m) :=
  GrossPrime.isWeightTwoHeckeSeq_of_newform D.newform D.f D.coe_newform D.newform_χ

end CoeffEigen

end TauTrack.Corners.Simplex
