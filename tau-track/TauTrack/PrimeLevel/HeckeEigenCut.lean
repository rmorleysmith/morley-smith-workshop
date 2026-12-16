/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.BSDLadder.PrimeLevelNewform
import TauTrack.HeegnerDenom.PrimeLevelBridge

/-!
# Prime-level weight-2 newforms from a Sturm-bounded Hecke cut

Factors the multiplicity-one and newform assembly of `BSDLadder/PrimeLevelNewform.lean` so that
any cusp form `f ∈ S₂(Γ₀(N))` (`N` prime) normalized by `a₁(f) = 1` that is an eigenvector of `T_p`
for every prime `p < S` (where `⌊2(N + 1)/12⌋ < S ≤ N`) promotes directly to a TauCeti
`Newform N 2` of trivial nebentypus, with:

* `HeckeEigenCut.newform : Newform N 2`, `coe_newform`, `newform_χ`;
* `HeckeEigenCut.heckeT_prime`: `T_ℓ f = a_ℓ(f) · f` for **every** prime `ℓ`;
* `HeckeEigenCut.frickeSign_eq_neg_one`, `slash_fricke_neg`, `frickeEigen_neg`: from `a_N(f) = 1`;
* `HeckeEigenCut.coeff_level_eq_one_of_slash_fricke_neg`: conversely, `f ∣₂ W_N = −f` forces
  `frickeSign = −1` and `a_N(f) = 1`;
* `TableEigen.toHeckeEigenCut`: embeds the table-based `TableEigen N` backend into `HeckeEigenCut N`.

Both `TableEigen` (theta-table verification up to `(S − 1)²`) and `BrandtPlaneEigen` (Eichler
isotropic-plane verification at primes `p < S`, requiring no theta coefficients beyond `q¹`) feed
into `HeckeEigenCut N`.
-/

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2 HeckeRing.GLn Filter
open TauTrack.Manin.LevelN TauTrack.BSDLadder.PrimeLevel TauTrack.EichlerFricke
  TauTrack.HeegnerDenom.PrimeLevelBridge
open scoped MatrixGroups ModularForm Topology

noncomputable section

namespace TauTrack.PrimeLevel

/-- A normalized cusp form `f ∈ S₂(Γ₀(N))` at prime level `N` that is an eigenvector of `T_p`
for every prime `p < S`, where `S` exceeds Sturm's bound `⌊2(N + 1)/12⌋`. -/
structure HeckeEigenCut (N : ℕ) [NeZero N] where
  /-- The cusp form on `Γ₀(N)`. -/
  f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  /-- Sturm cutoff `S > ⌊2(N + 1)/12⌋`. -/
  S : ℕ
  prime : N.Prime
  sturm : ((2 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat / 12 < S
  S_le : S ≤ N
  two_lt : 2 < S
  coeff_one : (qExpansion 1 f).coeff 1 = 1
  /-- Eigenvalues at primes `p < S`. -/
  c : ℕ → ℂ
  heckeT_lt : ∀ {p : ℕ} (hp : p.Prime), p < S →
    heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res f) = c p • res f

namespace HeckeEigenCut

variable {N : ℕ} [NeZero N] (H : HeckeEigenCut N)

/-- **Sturm's bound at prime level and weight 2**: `S` vanishing coefficients force a cusp form
on `Γ₀(N)` to be 0. -/
theorem cuspForm_eq_zero_of_coeff (g : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (h : ∀ i < H.S, (qExpansion 1 g).coeff i = 0) : g = 0 := by
  have hG : CuspForm.toModularFormₗ g = 0 := by
    apply ModularForm.sturm_bound_finiteIndex_SL2Z
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_prime_index N H.prime]
    refine lt_of_lt_of_le (b := ((H.S : ℕ) : ℕ∞)) ?_
      (PowerSeries.nat_le_order _ _ fun i hi ↦ h i hi)
    exact_mod_cast H.sturm
  exact CuspForm.toModularFormₗ_injective (by rw [hG, map_zero])

theorem coprime {p : ℕ} (hp : p.Prime) (h : p < H.S) : Nat.Coprime p N :=
  (Nat.coprime_primes hp H.prime).mpr (by have := H.S_le; omega)

/-- `f` in the trivial-character space `S₂(Γ₁(N), 1)`. -/
def fχ : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ) :=
  ⟨res H.f, restrict_mem_cuspFormCharSpace_one H.f⟩

theorem coe_fχ : ⇑(H.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) = ⇑H.f := rfl

theorem coeff_fχ_one :
    (qExpansion 1 (H.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 = 1 := by
  rw [H.coe_fχ]
  exact H.coeff_one

theorem fχ_ne_zero : (H.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) ≠ 0 := by
  intro h0
  have h1 := H.coeff_fχ_one
  rw [h0, FunLike.coe_zero, qExpansion_zero, map_zero] at h1
  exact zero_ne_one h1

theorem heckeGen_fχ_lt {p : ℕ} (hp : p.Prime) (h : p < H.S) :
    heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) H.fχ = H.c p • H.fχ := by
  apply Subtype.ext
  rw [TableEigen.coe_heckeGen hp]
  exact H.heckeT_lt hp h

/-- **Multiplicity one**: the joint eigenspace of `T_p` (`p < S`) with eigenvalues `c p` in
`S₂(Γ₀(N))` is the line `ℂ · f`. -/
theorem eq_smul_fχ_of_eigen (g : cuspFormCharSpace (N := N) 2 (1 : (ZMod N)ˣ →* ℂˣ))
    (hg : ∀ p, p.Prime → p < H.S →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) g = H.c p • g) :
    g = (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 • H.fχ := by
  set c1 := (qExpansion 1 (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff 1 with hc1
  set h := g - c1 • H.fχ with hh
  have eh : ∀ p, p.Prime → p < H.S →
      heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) h = H.c p • h := by
    intro p hp hpS
    rw [hh, map_sub, map_smul, hg p hp hpS, H.heckeGen_fχ_lt hp hpS, smul_sub, smul_comm]
  set a : ℕ → ℂ := fun m ↦ (qExpansion 1 (h : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)).coeff m
    with ha
  have h1mem := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have a0 : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero _ one_pos h1mem
  have a1 : a 1 = 0 := by
    have hg' := ModularFormClass.analyticAt_cuspFunction_zero
      (g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) one_pos h1mem
    have hf' := ModularFormClass.analyticAt_cuspFunction_zero
      (c1 • (H.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)) one_pos h1mem
    have hf'' := ModularFormClass.analyticAt_cuspFunction_zero
      (H.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) one_pos h1mem
    have e : (⇑(h : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) : ℍ → ℂ) =
        ⇑(g : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) -
          c1 • ⇑(H.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) := rfl
    have e' : (⇑(c1 • (H.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)) : ℍ → ℂ) =
        c1 • ⇑(H.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) := rfl
    rw [e'] at hf'
    simp only [ha]
    rw [e, UpperHalfPlane.qExpansion_sub hg' hf', UpperHalfPlane.qExpansion_smul hf'', map_sub,
      PowerSeries.coeff_smul, H.coeff_fχ_one, ← hc1]
    simp
  have hzeroS : ∀ m < H.S, a m = (fun _ ↦ (0 : ℂ)) m :=
    TauTrack.BSDLadder.Newform389.eq_of_rec a (fun _ ↦ 0) H.c (B := H.S - 1)
      (fun q _ hq ↦ by omega) a0 a1
      (fun p hp hpS m _ ↦ TableEigen.coeff_prime_mul_of_heckeGen_eq_smul hp
        (H.coprime hp (by have := H.two_lt; omega)) (eh p hp (by have := H.two_lt; omega)) m)
      (fun _ _ _ _ _ ↦ by simp)
  have hzero : cuspFormCharSpaceOneEquiv N 2 h = 0 := by
    apply H.cuspForm_eq_zero_of_coeff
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
    ∃ c : ℂ, heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) H.fχ = c • H.fχ := by
  set g := heckeRingHomCuspCharSpace 2 1 (heckeTGeneratorGamma0 N p) H.fχ with hg
  refine ⟨_, H.eq_smul_fχ_of_eigen g fun q hq hqS ↦ ?_⟩
  rw [hg, TableEigen.heckeGen_comm p q, H.heckeGen_fχ_lt hq hqS, map_smul]

/-- **`f` is new**: the only proper divisor of the prime `N` is 1, where `S₂(SL₂(ℤ)) = 0`. -/
theorem fχ_mem_cuspFormsNew :
    (H.fχ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) ∈ cuspFormsNew N 2 := by
  rw [mem_cuspFormsNew_iff]
  intro M d h hM g
  have hM1 : M = 1 := by
    rcases (Nat.dvd_prime H.prime).1 (dvd_of_mul_left_dvd h) with h1 | h2
    · exact h1
    · exact absurd h2 hM
  subst hM1
  obtain rfl := TauTrack.BSDLadder.Newform11.cuspForm_levelOne_two_eq_zero g
  convert CuspForm.peterssonInnerCosets_zero_left (Γ := Gamma1 N) _ using 2
  ext τ
  simp

/-- **`f` as a TauCeti `Newform N 2` of trivial nebentypus.** -/
def newform : Newform N 2 where
  toEigenformAwayFromLevel := EigenformAwayFromLevel.ofForallPrime H.fχ.property H.fχ_ne_zero
    fun p _ _ ↦ H.heckeGen_fχ_eq_smul p
  isNew := H.fχ_mem_cuspFormsNew
  isNorm := by
    rw [EigenformAwayFromLevel.ofForallPrime_toCuspForm]
    exact H.coeff_fχ_one

theorem coe_newform : ⇑H.newform.toCuspForm = ⇑H.f := rfl

theorem newform_χ : H.newform.χ = 1 := rfl

/-- **`T_ℓ f = a_ℓ(f) · f` for every prime `ℓ`.** -/
theorem heckeT_prime {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) :
    heckeTCuspNat (N := N) 2 ℓ (res H.f) = ((qExpansion 1 H.f).coeff ℓ) • res H.f := by
  have hres : H.newform.toCuspForm = res H.f := by
    ext τ; exact congrFun H.coe_newform τ
  have hT := H.newform.heckeTCuspNat_eq_qExpansion_coeff_smul hℓ
  rw [hres] at hT
  have hcoe : (qExpansion 1 (res H.f)).coeff ℓ = (qExpansion 1 H.f).coeff ℓ := rfl
  rwa [hcoe] at hT

/-- `a_N(f) = −ε_N`, where `ε_N = H.newform.frickeSign H.newform_χ`. -/
theorem coeff_level_eq_neg_frickeSign :
    (qExpansion 1 H.f).coeff N = -H.newform.frickeSign H.newform_χ := by
  have hpsq : ¬ N ^ 2 ∣ N := by
    intro h
    have := Nat.le_of_dvd H.prime.pos h
    nlinarith [H.prime.two_le]
  have h := H.newform.qExpansion_coeff_prime_eq_neg_atkinLehnerSign_mul H.newform_χ
    H.prime dvd_rfl hpsq
  rw [show ((2 : ℤ) - 2) = 0 by norm_num, zpow_zero, mul_one,
    H.newform.atkinLehnerSign_self H.newform_χ, H.coe_newform] at h
  exact h

/-- **Fricke sign `−1` from `a_N(f) = 1`.** -/
theorem frickeSign_eq_neg_one (haN : (qExpansion 1 H.f).coeff N = 1) :
    H.newform.frickeSign H.newform_χ = -1 := by
  have h := H.coeff_level_eq_neg_frickeSign
  rw [haN] at h
  linear_combination h

/-- **Fricke action `f ∣₂ W_N = −f` from `a_N(f) = 1`.** -/
theorem slash_fricke_neg (haN : (qExpansion 1 H.f).coeff N = 1) :
    (⇑H.f ∣[(2 : ℤ)] frickeGL ℝ N) = -⇑H.f := by
  have h := coe_normalizedFrickeOperatorCusp (N := N) 2 H.newform.toCuspForm
  rw [H.newform.normalizedFrickeOperatorCusp_eq_frickeSign_smul H.newform_χ,
    H.frickeSign_eq_neg_one haN, atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul] at h
  rw [← H.coe_newform, ← h]
  ext τ
  simp

/-- **`FrickeEigen f (−1)` from `a_N(f) = 1`.** -/
theorem frickeEigen_neg (haN : (qExpansion 1 H.f).coeff N = 1) :
    FrickeEigen H.f (-1) :=
  frickeEigen_neg_one_of_slash H.f (H.slash_fricke_neg haN)

/-- **Converse: `f ∣₂ W_N = −f` implies `frickeSign = −1` and `a_N(f) = 1`.** -/
theorem frickeSign_eq_neg_one_of_slash_fricke_neg
    (hw : (⇑H.f ∣[(2 : ℤ)] frickeGL ℝ N) = -⇑H.f) :
    H.newform.frickeSign H.newform_χ = -1 := by
  have h := coe_normalizedFrickeOperatorCusp (N := N) 2 H.newform.toCuspForm
  rw [H.newform.normalizedFrickeOperatorCusp_eq_frickeSign_smul H.newform_χ,
    atkinLehnerNormalizer_def, sub_self, zpow_zero, one_smul, H.coe_newform, hw] at h
  have hne : (⇑H.f : ℍ → ℂ) ≠ 0 := by
    intro h0
    have h1 := H.coeff_one
    rw [h0, qExpansion_zero, map_zero] at h1
    exact zero_ne_one h1
  have ⟨τ, hτ⟩ : ∃ τ : ℍ, H.f τ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hval := congrFun h τ
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, H.coe_newform] at hval
  exact mul_right_cancel₀ hτ (by linear_combination hval)

/-- **`a_N(f) = 1` from `f ∣₂ W_N = −f`** (requires no `q^N` coefficient computation). -/
theorem coeff_level_eq_one_of_slash_fricke_neg
    (hw : (⇑H.f ∣[(2 : ℤ)] frickeGL ℝ N) = -⇑H.f) :
    (qExpansion 1 H.f).coeff N = 1 := by
  rw [H.coeff_level_eq_neg_frickeSign, H.frickeSign_eq_neg_one_of_slash_fricke_neg hw]
  norm_num

end HeckeEigenCut

/-- Embed a table-based `TableEigen N` into `HeckeEigenCut N`. -/
def toHeckeEigenCutOfTable {N : ℕ} [NeZero N] (D : TableEigen N) : HeckeEigenCut N where
  f := D.f
  S := D.S
  prime := D.prime
  sturm := D.sturm
  S_le := D.S_le
  two_lt := D.two_lt
  coeff_one := by
    rw [D.coeff 1 (D.le_M (by have := D.two_lt; omega)), D.one]
    norm_cast
  c p := (D.a p : ℂ)
  heckeT_lt hp h := D.heckeT_prime hp h

end TauTrack.PrimeLevel
