/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.PrimeLevel.HeckeEigenCut
import TauTrack.TernarySplit.BrandtEigenline
import TauTrack.PrimeLevel.PolyTruncExtraPure

/-!
# Eichler isotropic-plane Hecke eigenforms at any prime level

Generalizes `BSDLadder/Newform389.lean` from level `389` to **any prime level `N`**: given
`r ≤ 256` quaternary lattices `L : Fin r → EvenQuatGram N`, integer weights `v : Fin r → ℤ` with
`∑ v = 0` and `∑ v_k r_k(2) = 2 · d` (`d ≠ 0`), and Eichler isotropic-plane certificates
(`Newform389.checkBlock` and `Newform389.checkComb`) for every prime `p < S` (where
`⌊2(N + 1)/12⌋ < S ≤ N`), constructs:

* `EvenQuatGram.representationNumber_eq_rep`, `EvenQuatGram.finite_qform`: general-level bridges
  between `EvenQuatGram.lattice.representationNumber` and `Newform389.rep`;
* `BrandtPlaneEigen N`: bundles the lattices, weights, and prime-level block/eigenvector checks;
* `BrandtPlaneEigen.cusp`: the normalized weight-2 cusp form `(2d)⁻¹ ∑ v_k θ_{L_k}` on `Γ₀(N)`;
* `BrandtPlaneEigen.toHeckeEigenCut`: promotes `cusp` to a `HeckeEigenCut N` (hence a TauCeti
  `Newform N 2` with full Hecke action at all primes) with **no theta tables beyond `q¹`**;
* `BrandtPlaneEigen.eq_eigenForm`: identifies `cusp` with `ThetaBrandtData.eigenForm` when the
  lattices and weights come from a generated `TernarySplit/Q{N}Eigen` row.
-/

open UpperHalfPlane hiding I
open Matrix ModularForm TauCeti TauCeti.ModularForm TauCeti.IntegralLattice
  CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open TauTrack.Siegel TauTrack.BSDLadder.Newform389 TauTrack.TernarySplit.PrimeLevel
  TauTrack.TernarySplit.ThetaBrandt TauTrack.Manin.LevelN
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.PrimeLevel

/-! ## General-level bridge between `EvenQuatGram N` and `Newform389.rep` -/

section EvenQuatGramRep

variable {N : ℕ} (c : EvenQuatGram N)

theorem EvenQuatGram.norm_coordEquiv (v : Fin 4 → ℤ) :
    c.lattice.norm (c.coordEquiv v : Fin 4 → ℚ) = (qform c.G v : ℤ) := by
  rw [norm_apply, c.coe_coordEquiv, c.form_lattice, qform_eq]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem EvenQuatGram.representationNumber_eq_rep (n : ℤ) :
    c.lattice.representationNumber (n : ℚ) = rep c.G n := by
  have hset : c.lattice.vectorsOfNorm (n : ℚ) =
      c.coordEquiv '' {v : Fin 4 → ℤ | qform c.G v = n} := by
    ext x
    simp only [mem_vectorsOfNorm, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨c.coordEquiv.symm x, ?_, LinearEquiv.apply_symm_apply _ _⟩
      have h := EvenQuatGram.norm_coordEquiv c (c.coordEquiv.symm x)
      rw [LinearEquiv.apply_symm_apply, hx] at h
      exact_mod_cast h.symm
    · rintro ⟨v, hv, rfl⟩
      rw [EvenQuatGram.norm_coordEquiv, hv]
  rw [representationNumber_def, hset, Set.ncard_image_of_injective _ c.coordEquiv.injective]
  rfl

theorem EvenQuatGram.finite_qform [NeZero N] (hN : 0 < N) (m : ℤ) :
    {v : Fin 4 → ℤ | qform c.G v = m}.Finite := by
  set B : ℤ := |m| * (|c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3|) with hB
  refine (Set.Finite.pi (t := fun _ : Fin 4 ↦ Set.Icc (-B) B)
    fun _ ↦ Set.finite_Icc _ _).subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro i
  have h := c.coord_sq_le (c.coordEquiv v : Fin 4 → ℚ) i
  rw [← norm_apply, EvenQuatGram.norm_coordEquiv, hv, c.coe_coordEquiv] at h
  have h' : (N : ℤ) * v i ^ 2 ≤ m * c.A i i := by
    simp only at h
    exact_mod_cast h
  have hAi : |c.A i i| ≤ |c.A 0 0| + |c.A 1 1| + |c.A 2 2| + |c.A 3 3| := by
    have := abs_nonneg (c.A 0 0); have := abs_nonneg (c.A 1 1)
    have := abs_nonneg (c.A 2 2); have := abs_nonneg (c.A 3 3)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have hN1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hsq : v i ^ 2 ≤ B := by
    have e1 : m * c.A i i ≤ |m| * |c.A i i| := by
      rw [← abs_mul]; exact le_abs_self _
    have e2 : |m| * |c.A i i| ≤ B := mul_le_mul_of_nonneg_left hAi (abs_nonneg m)
    have e3 : v i ^ 2 ≤ (N : ℤ) * v i ^ 2 := by nlinarith [sq_nonneg (v i)]
    linarith
  have hB0 : 0 ≤ B := le_trans (sq_nonneg (v i)) hsq
  constructor <;> nlinarith [sq_nonneg (v i)]

end EvenQuatGramRep

/-! ## Eichler isotropic-plane eigenform structure -/

/-- Prime-level weight-2 cusp form built from `r ≤ 256` quaternary lattices and Eichler
isotropic-plane certificates at primes `p < S`. -/
structure BrandtPlaneEigen (N : ℕ) where
  prime : N.Prime
  /-- Number of distinct quaternary lattices (`≤ 256` for packed 1-byte `planeK`). -/
  r : ℕ
  hr : r ≤ 256
  /-- The lattices `L_0, …, L_{r-1}` of level `N`. -/
  L : Fin r → EvenQuatGram N
  /-- Integer left-eigenvector weights `v_0, …, v_{r-1}`. -/
  v : Fin r → ℤ
  sum_v : ∑ k : Fin r, v k = 0
  /-- Normalization scale `d ≠ 0` such that `∑ v_k r_k(2) = 2 d` (`d = 1` for all optimal rows). -/
  d : ℤ
  hd : d ≠ 0
  sum_r2 : ∑ k : Fin r, v k * ((L k).lattice.representationNumber 2 : ℤ) = 2 * d
  /-- Sturm cutoff `⌊2(N + 1)/12⌋ < S ≤ N`. -/
  S : ℕ
  sturm : ((2 : ℤ) * ((N + 1 : ℕ) : ℤ)).toNat / 12 < S
  S_le : S ≤ N
  two_lt : 2 < S
  /-- Eigenvalues `λ_p` at primes `p < S`. -/
  lam : ℕ → ℤ
  /-- For each prime `p < S`, Eichler isotropic-plane blocks and left-eigenvector check. -/
  blk : ℕ → ℕ → List ℤ × List ℤ × List ℕ
  hblk : ∀ {p : ℕ}, p.Prime → p < S → ∀ i (hi : i < r), v ⟨i, hi⟩ ≠ 0 →
    checkBlock (L ⟨i, hi⟩).G (fun j ↦ if hj : j < r then (L ⟨j, hj⟩).G else 0)
      p (blk p i).1 (blk p i).2.1 (blk p i).2.2 = true
  hcomb : ∀ {p : ℕ}, p.Prime → p < S →
    checkComb r (fun j ↦ if hj : j < r then v ⟨j, hj⟩ else 0) (lam p)
      (fun i ↦ (blk p i).2.2) = true

namespace BrandtPlaneEigen

variable {N : ℕ} [NeZero N] (B : BrandtPlaneEigen N)

/-- Indexed Gram matrices `ℕ → Matrix (Fin 4) (Fin 4) ℤ` padded with `0` beyond `r`. -/
def Gs (j : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  if hj : j < B.r then (B.L ⟨j, hj⟩).G else 0

/-- Indexed weights `ℕ → ℤ` padded with `0` beyond `r`. -/
def vv (j : ℕ) : ℤ :=
  if hj : j < B.r then B.v ⟨j, hj⟩ else 0

/-- Raw weighted representation sum `R(m) = ∑_{k < r} v_k r_k(2m)`. -/
def R (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range B.r, B.vv k * (rep (B.Gs k) (2 * m) : ℤ)

/-- Normalized weight-2 cusp form `(2 d)⁻¹ ∑ v_k θ_{L_k}` on `Γ₀(N)`. -/
def cusp : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  (((B.d : ℂ)⁻¹)) • combCuspN B.L B.v B.prime B.sum_v

theorem qExpansion_cusp_coeff (m : ℕ) :
    (qExpansion 1 B.cusp).coeff m = ((B.d : ℂ)⁻¹) * ((1 / 2 : ℂ) * (B.R m : ℂ)) := by
  have h1mem := TauCeti.one_mem_strictPeriods_Gamma0_map N
  have hf := ModularFormClass.analyticAt_cuspFunction_zero
    (combCuspN B.L B.v B.prime B.sum_v) one_pos h1mem
  change (qExpansion 1 (((B.d : ℂ)⁻¹) • ⇑(combCuspN B.L B.v B.prime B.sum_v))).coeff m = _
  rw [UpperHalfPlane.qExpansion_smul hf, map_smul, smul_eq_mul, coe_combCuspN, qExpansion_combN_coeff]
  congr 1
  congr 1
  rw [R]
  push_cast
  have hsum : ∑ k ∈ Finset.range B.r, (B.vv k : ℂ) * ((rep (B.Gs k) (2 * (m : ℤ)) : ℕ) : ℂ) =
      ∑ k : Fin B.r, (B.vv k : ℂ) * ((rep (B.Gs k) (2 * (m : ℤ)) : ℕ) : ℂ) :=
    (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      (B.vv k : ℂ) * ((rep (B.Gs k) (2 * (m : ℤ)) : ℕ) : ℂ)) B.r).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [vv, Gs, k.isLt, ↓reduceDIte]
  have hrep := EvenQuatGram.representationNumber_eq_rep (B.L k) (2 * (m : ℤ))
  have hcast : (((2 * (m : ℤ) : ℤ) : ℚ)) = (2 * m : ℚ) := by push_cast; rfl
  rw [hcast] at hrep
  rw [hrep]

omit [NeZero N] in
theorem R_one : B.R 1 = 2 * B.d := by
  rw [← B.sum_r2, R]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ B.vv k * (rep (B.Gs k) (2 * (1 : ℕ)) : ℤ)) B.r]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [vv, Gs, k.isLt, ↓reduceDIte]
  have hrep := EvenQuatGram.representationNumber_eq_rep (B.L k) 2
  have hcast : ((2 : ℤ) : ℚ) = (2 : ℚ) := by norm_num
  rw [hcast] at hrep
  rw [hrep]
  simp

theorem coeff_cusp_one : (qExpansion 1 B.cusp).coeff 1 = 1 := by
  rw [B.qExpansion_cusp_coeff 1, B.R_one]
  have hd : (B.d : ℂ) ≠ 0 := by exact_mod_cast B.hd
  push_cast
  field_simp

theorem R_rec {p : ℕ} (hp : p.Prime) (hpS : p < B.S) (n : ℕ) :
    B.R (p * n) = B.lam p * B.R n - if p ∣ n then (p : ℤ) * B.R (n / p) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hbe := brandt_eigen (Gs := B.Gs) (N := B.r) B.hr B.vv
    (fun k hk ↦ by simp [vv, Nat.not_lt.mpr hk]) (B.lam p) (B.blk p)
    (fun i hi ↦ by simp [Gs, hi, (B.L ⟨i, hi⟩).symm])
    (fun i hi a ↦ by simp [Gs, hi, (B.L ⟨i, hi⟩).even a])
    (fun i hi m ↦ by simp only [Gs, hi, ↓reduceDIte]; exact EvenQuatGram.finite_qform _ B.prime.pos m)
    (fun i hi hv ↦ by
      simp only [vv, hi, ↓reduceDIte] at hv
      have hb := B.hblk hp hpS i hi hv
      simpa only [Gs, hi, ↓reduceDIte] using (show checkBlock (B.L ⟨i, hi⟩).G B.Gs p _ _ _ = true from hb))
    (B.hcomb hp hpS) n
  have hR_eq : ∑ k ∈ Finset.range B.r, B.vv k * (rep (B.Gs k) (2 * (n : ℤ)) : ℤ) = B.R n := rfl
  rw [hR_eq] at hbe
  rw [← hbe]
  have e : ∀ i, rep (B.Gs i) (2 * ((p * n : ℕ) : ℤ)) = rep (B.Gs i) (2 * (p : ℤ) * n) := fun i ↦ by
    congr 1; push_cast; ring
  simp only [R, e, mul_add, Finset.sum_add_distrib]
  split_ifs
  · rw [Finset.mul_sum]
    simp only [mul_left_comm]
    ring
  · simp

theorem heckeT_lt {p : ℕ} (hp : p.Prime) (hpS : p < B.S) :
    heckeTCuspNat (N := N) 2 p (_hn := ⟨hp.ne_zero⟩) (res B.cusp) =
      (B.lam p : ℂ) • res B.cusp := by
  have hpN : Nat.Coprime p N := (Nat.coprime_primes hp B.prime).mpr (by have := B.S_le; omega)
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpN
    (restrict_mem_cuspFormCharSpace_one B.cusp)]
  intro m
  have hres : (⇑(res B.cusp) : ℍ → ℂ) = ⇑B.cusp := rfl
  rw [hres, B.qExpansion_cusp_coeff, B.qExpansion_cusp_coeff, B.qExpansion_cusp_coeff, B.R_rec hp hpS m]
  simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  split_ifs
  · push_cast
    simp only [zpow_one]
    ring
  · push_cast
    ring

/-- **Promote `BrandtPlaneEigen N` to `HeckeEigenCut N`** (and hence `Newform N 2`). -/
def toHeckeEigenCut : HeckeEigenCut N where
  f := B.cusp
  S := B.S
  prime := B.prime
  sturm := B.sturm
  S_le := B.S_le
  two_lt := B.two_lt
  coeff_one := B.coeff_cusp_one
  c p := (B.lam p : ℂ)
  heckeT_lt hp hpS := B.heckeT_lt hp hpS

/-- Direct identification with `ThetaBrandtData.eigenForm` when the lattices & weights come from
row `a₀` of a `ThetaBrandtData N (Fin r)`. -/
theorem cusp_eq_eigenForm (D : ThetaBrandtData N (Fin B.r)) (a₀ : Fin B.r)
    (hL : ∀ j, D.L a₀ j = B.L j) (hd_eq : D.phiOf B.v a₀ = (B.d : ℚ)) :
    B.cusp = D.eigenForm B.prime B.v B.sum_v a₀ := by
  ext τ
  simp only [cusp, ThetaBrandtData.eigenForm, ThetaBrandtData.rowForm, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hd_eq]
  have h1 : combCuspN (fun j ↦ D.L a₀ j) B.v B.prime B.sum_v =
      combCuspN B.L B.v B.prime B.sum_v := by
    congr 1; exact funext hL
  rw [h1]
  push_cast
  rfl

end BrandtPlaneEigen

/-! ## Bridge from pure `checkCombFastP` to `Newform389.checkComb` -/

private theorem countMod256P_eq_count_map_planeK (k : ℕ) (pl : List ℕ) :
    TauTrack.PrimeLevel.PolyTruncExtraPure.countMod256P k pl = (pl.map planeK).count k := by
  induction pl with
  | nil => rfl
  | cons x xs ih =>
    rw [TauTrack.PrimeLevel.PolyTruncExtraPure.countMod256P, List.map_cons, List.count_cons, ih]
    simp only [planeK, byte, pow_zero, Nat.div_one]
    split_ifs <;> omega

private theorem sumRangeInt_eq_finset_sum (f : ℕ → ℤ) :
    ∀ n : ℕ, TauTrack.HeegnerDenom.PolyTruncPure.sumRangeInt f n = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
    rw [TauTrack.HeegnerDenom.PolyTruncPure.sumRangeInt, Finset.sum_range_succ,
      sumRangeInt_eq_finset_sum f n]

/-- **Fast Brandt eigenvector bridge**: lifts `checkCombFastP r v lam P = true` (checked in pure
`Init` without `Finset.sum` or 256-loop overhead) directly to `Newform389.checkComb`. -/
theorem checkComb_of_checkCombFastP (r : ℕ) (v : List ℤ) (lam : ℤ) (P : ℕ → List ℕ)
    (h : TauTrack.PrimeLevel.PolyTruncExtraPure.checkCombFastP r v lam P = true) :
    checkComb r (fun j ↦ if j < r then v.getD j 0 else 0) lam P = true := by
  rw [checkComb, List.all_eq_true]
  intro k _
  rw [beq_iff_eq]
  have hs := TauTrack.PrimeLevel.PolyTruncExtraPure.checkCombFastP_sound r v lam P h k
  rw [sumRangeInt_eq_finset_sum] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i < r := Finset.mem_range.mp hi
  simp only [hir, ↓reduceIte, countMod256P_eq_count_map_planeK]

end TauTrack.PrimeLevel
