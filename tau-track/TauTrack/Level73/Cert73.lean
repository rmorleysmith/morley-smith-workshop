/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.Level73.X0SeventyThree
public import TauTrack.HeegnerBridge.Instances.BaseOneModularCert
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import all Mathlib.Data.Nat.Prime.Defs
import all Mathlib.Order.Interval.Finset.Defs
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Data.Nat.Prime.IntCast
import TauCeti.Data.ZMod.OrderOf
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Basic
import TauCeti.NumberTheory.Supernatural
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Multiplicity
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension

/-!
# Certified level-73 modular-form identities for the denominator bridge and CM base point

Constructs two weight-12 modular forms `MA_scaledF73` and `MC2_scaledF73` in `M₁₂(Γ₀(73))`
from `e4Form 73`, `e6Form 73`, `g73_0..4.thetaForm`, and `etaTwoForm 73 (24 − 2r) (2r)`
(`1 ≤ r ≤ 11`), and proves three identities on `Γ₀(73)` by Sturm's bound and Kronecker
certificates:

* `sturm16_MA73` (weight 16, Sturm bound 98):
  `F73MF · MA_scaledF73 = denA73 · G73MF · D2F73`, certifying
  `A₇₃ = x · d² = (MA_scaledF73 / denA73) / η_{14, 10}`.
* `sturm22_MC273` (weight 22, Sturm bound 135):
  `F73MF² · phi73MF · MC2_scaledF73 = 2 · denC73 · h73MF · D3F73`, certifying
  `(2y + x) · d³ = (MC2_scaledF73 / denC73) / η_{10, 14}`.
* `sturm36_PXt73` (weight 36, Sturm bound 222):
  `∑ c_{i,j} (4 G73MF − 3 F73MF)^i · F73MF^(6 − i) · η_{10 + 2j, 14 − 2j} = 0`,
  relating `X = 4x − 3` and `t = (η / η₇₃)²` algebraically for the exact CM evaluation at `τ_K`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

namespace TauTrack.Level73

open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances

private theorem fact_prime_73_cert : Fact (Nat.Prime 73) := ⟨prime_73⟩
attribute [local instance] fact_prime_73_cert

/-! ## Modular-reduction Kronecker combinators -/

theorem cert_one73 (B : ℤ) (N : ℕ) : Cert B N 1 1 1 := by
  refine ⟨?_, ?_⟩
  · have hev : ev B N 1 = 1 := by
      rw [ev, Finset.sum_eq_single 0]
      · simp
      · intro n _ hn; simp [coeff_one, hn]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    rw [hev]
  · have hnu : nu N 1 = 1 := by
      rw [nu, Finset.sum_eq_single 0]
      · simp
      · intro n _ hn; simp [coeff_one, hn]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    rw [hnu]

theorem cert_emod73 {B : ℤ} {N : ℕ} {A : ℤ⟦X⟧} {e m : ℤ} (h : Cert B N A e m) :
    Cert B N A (e % B ^ (N + 1)) m :=
  ⟨h.1.trans (Int.mod_modEq e (B ^ (N + 1))).symm, h.2⟩

def mulMod73 (B : ℤ) (N : ℕ) (a b : ℤ) : ℤ := (a * b) % B ^ (N + 1)

def powMod73 (B : ℤ) (N : ℕ) (e : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => mulMod73 B N (powMod73 B N e k) e

theorem cert_mulMod73 {B : ℤ} {N : ℕ} {A A' : ℤ⟦X⟧} {e e' m m' : ℤ}
    (h : Cert B N A e m) (h' : Cert B N A' e' m') :
    Cert B N (A * A') (mulMod73 B N e e') (m * m') :=
  cert_emod73 (h.mul h')

theorem cert_powMod73 {B : ℤ} {N : ℕ} {A : ℤ⟦X⟧} {e m : ℤ} (h : Cert B N A e m) (k : ℕ) :
    Cert B N (A ^ k) (powMod73 B N e k) (m ^ k) := by
  induction k with
  | zero => simpa [powMod73] using cert_one73 B N
  | succ k ih =>
    rw [pow_succ, powMod73, pow_succ]
    exact cert_mulMod73 ih h

theorem agreeTo_takeN {M N : ℕ} {A : ℤ⟦X⟧} {sh : List ℕ} (h : AgreeTo N A (zN sh)) (hMN : M ≤ N) :
    AgreeTo M A (zN (sh.take (M + 1))) := by
  intro n hn
  rw [h n (hn.trans hMN), zN, zN]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < M + 1)]

theorem agreeTo_takeZ {M N : ℕ} {A : ℤ⟦X⟧} {l : List ℤ} (h : AgreeTo N A (zT l)) (hMN : M ≤ N) :
    AgreeTo M A (zT (l.take (M + 1))) := by
  intro n hn
  rw [h n (hn.trans hMN), zT, zT]
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : n < M + 1)]

/-! ## Level-73 eta products `η_{24 − 2r, 2r}` (`1 ≤ r ≤ 11`) and pentagonal series up to `q^222` -/

/-- `η(z)^{24 − 2r} η(73z)^{2r} ∈ M₁₂(Γ₀(73))` for `1 ≤ r ≤ 11`. -/
@[no_expose] noncomputable def eta73 (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 11) : ModularForm (Γ 73) 12 :=
  ModularForm.mcast (by omega)
    (etaTwoForm 73 (24 - 2 * r) (2 * r) (by omega) (by omega)
      ⟨12 - r, by omega⟩ ⟨r, by omega⟩ ⟨6, by omega⟩
      ⟨1 + 6 * r, by omega⟩ ⟨73 - 6 * r, by omega⟩)

theorem eta73_apply (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 11) (τ : ℍ) :
    eta73 r hr τ = ModularForm.eta (τ : ℂ) ^ (24 - 2 * r) * ModularForm.eta (73 * (τ : ℂ)) ^ (2 * r) := by
  simp only [eta73, ModularForm.mcast_apply]
  exact etaTwoForm_apply 73 (24 - 2 * r) (2 * r) _ _ _ _ _ _ _ τ

theorem eta73_ne_zero (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 11) (τ : ℍ) : eta73 r hr τ ≠ 0 := by
  simp only [eta73, ModularForm.mcast_apply]
  exact etaTwoForm_ne_zero 73 (24 - 2 * r) (2 * r) _ _ _ _ _ _ _ τ

/-- Integral `q`-expansion of `eta73 r`: `q^{1 + 6r} P(q)^{24 − 2r} P(q^{73})^{2r}`. -/
noncomputable def eta73Z (r : ℕ) : ℤ⟦X⟧ := etaTwoZ 73 (24 - 2 * r) (2 * r) (1 + 6 * r)

set_option maxHeartbeats 1000000 in
theorem map_eta73Z (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 11) :
    PowerSeries.map (Int.castRingHom ℂ) (eta73Z r) = qExpansion 1 (eta73 r hr) := by
  have hv : (24 - 2 * r + 73 * (2 * r)) / 24 = 1 + 6 * r := by omega
  rw [eta73, ModularForm.qExpansion_mcast, eta73Z, ← hv]
  exact map_etaTwoZ 73 (24 - 2 * r) (2 * r) _ _ _ _ _ _ _

/-- Pentagonal-series table `∏(1 − qⁿ)` up to `q^222`. -/
def pent222 : List ℤ := [
  1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0,
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0,
  0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0,
  0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1]

set_option maxRecDepth 10000 in
theorem length_pent222 : pent222.length = 223 := rfl

private theorem pent_bound222 {k : ℤ} (h : pentagonal k ≤ 222) : -12 ≤ k ∧ k ≤ 12 := by
  rw [pentagonal_def] at h
  by_contra hk
  have h446 : 446 ≤ k * (3 * k - 1) := by
    rcases not_and_or.mp hk with h | h <;> push Not at h <;> nlinarith
  have h223 : 223 ≤ k * (3 * k - 1) / 2 := by omega
  have := Int.toNat_le.mp h
  omega

set_option maxRecDepth 100000 in
private theorem pent222_val :
    ∀ k ∈ Finset.Icc (-12 : ℤ) 12, ((Int.negOnePow k : ℤˣ) : ℤ) = zT pent222 (pentagonal k) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem pent222_nonzero :
    ∀ m ≤ 222, zT pent222 m ≠ 0 → ∃ k ∈ Finset.Icc (-12 : ℤ) 12, pentagonal k = m := by
  decide +kernel

theorem agreeZ_pent222 : AgreeTo 222 (pentagonalSeries ℤ) (zT pent222) := by
  intro n hn
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound222 hn
    rw [coeff_pentagonalSeries_pentagonal]
    exact pent222_val k (Finset.mem_Icc.mpr hk)
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    by_contra hne
    obtain ⟨k, -, hk⟩ := pent222_nonzero n hn (Ne.symm hne)
    exact h ⟨k, hk⟩

/-- Modular-form powers on `Γ₀(73)`. -/
noncomputable def mfPow73 {k : ℤ} (f : ModularForm (Γ 73) k) : (n : ℕ) → ModularForm (Γ 73) (n * k)
  | 0 => ModularForm.mcast (by simp) (1 : ModularForm (Γ 73) 0)
  | n + 1 => ModularForm.mcast (by push_cast; ring) ((mfPow73 f n).mul f)

theorem qExpansion_mfPow73 {k : ℤ} (f : ModularForm (Γ 73) k) (n : ℕ) :
    qExpansion 1 (mfPow73 f n) = (qExpansion 1 f) ^ n := by
  induction n with
  | zero =>
    rw [mfPow73, ModularForm.qExpansion_mcast, pow_zero]
    ext m
    have h1 := UpperHalfPlane.qExpansion_coeff_unique (f := (1 : ModularForm (Γ 73) 0))
      (c := fun m ↦ if m = 0 then (1 : ℂ) else 0) zero_lt_one
      (ModularFormClass.analyticAt_cuspFunction_zero _ zero_lt_one
        (one_mem_strictPeriods_Gamma0_map 73))
      (fun τ ↦ by
        have h : (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 0) •
            Function.Periodic.qParam 1 (τ : ℂ) ^ m) = fun m ↦ if m = 0 then 1 else 0 := by
          funext m; split_ifs with h0 <;> simp [h0]
        rw [h]; exact hasSum_ite_eq 0 (1 : ℂ)) m
    rw [← h1, coeff_one]
  | succ n ih =>
    rw [mfPow73, ModularForm.qExpansion_mcast, qExpansion_mul', ih, pow_succ]

theorem qExpansion_add73 {k : ℤ} (f g : ModularForm (Γ 73) k) :
    qExpansion 1 ⇑(f + g) = qExpansion 1 f + qExpansion 1 g := by
  rw [qExpansion_eq_qExpansionAt (f + g), map_add, ← qExpansion_eq_qExpansionAt,
    ← qExpansion_eq_qExpansionAt]

theorem qExpansion_sub73 {k : ℤ} (f g : ModularForm (Γ 73) k) :
    qExpansion 1 ⇑(f - g) = qExpansion 1 f - qExpansion 1 g := by
  rw [qExpansion_eq_qExpansionAt (f - g), map_sub, ← qExpansion_eq_qExpansionAt,
    ← qExpansion_eq_qExpansionAt]

theorem qExpansion_smul73 {k : ℤ} (c : ℂ) (f : ModularForm (Γ 73) k) :
    qExpansion 1 ⇑(c • f) = C c * qExpansion 1 f := by
  rw [qExpansion_eq_qExpansionAt (c • f), map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]

/-! ## Weight-12 basis on `Γ₀(73)` -/

noncomputable def cDiffMF (i : ℕ) : ModularForm (Γ 73) 2 :=
  (lat73 i).thetaForm - (lat73 (i + 1)).thetaForm

noncomputable def cDiffZ (i : ℕ) : ℤ⟦X⟧ :=
  thetaZ (lat73 i) - thetaZ (lat73 (i + 1))

theorem map_cDiffZ (i : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) (cDiffZ i) = qExpansion 1 (cDiffMF i) := by
  rw [cDiffZ, cDiffMF, map_sub, map_thetaZ, map_thetaZ, qExpansion_sub73]

inductive Basis12Item73
  | monom (e4 e6 c0 c1 c2 c3 t0 : ℕ) (h : 4 * e4 + 6 * e6 + 2 * (c0 + c1 + c2 + c3 + t0) = 12)
  | eta (r : ℕ) (hr : 1 ≤ r ∧ r ≤ 11)

noncomputable def basis12ItemMF73 : Basis12Item73 → ModularForm (Γ 73) 12
  | .monom e4 e6 c0 c1 c2 c3 t0 h =>
    ModularForm.mcast (b := 12) (by omega)
      ((((mfPow73 (e4Form 73) e4).mul (mfPow73 (e6Form 73) e6)).mul
        ((mfPow73 (cDiffMF 0) c0).mul (mfPow73 (cDiffMF 1) c1))).mul
        (((mfPow73 (cDiffMF 2) c2).mul (mfPow73 (cDiffMF 3) c3)).mul
          (mfPow73 g73_0.thetaForm t0)))
  | .eta r hr => eta73 r hr

noncomputable def basis12ItemPS73 : Basis12Item73 → ℤ⟦X⟧
  | .monom e4 e6 c0 c1 c2 c3 t0 _ =>
    ((e4Z ^ e4 * e6Z ^ e6) * (cDiffZ 0 ^ c0 * cDiffZ 1 ^ c1)) *
      ((cDiffZ 2 ^ c2 * cDiffZ 3 ^ c3) * thetaZ g73_0 ^ t0)
  | .eta r _ => eta73Z r

theorem map_basis12Item73 (item : Basis12Item73) :
    PowerSeries.map (Int.castRingHom ℂ) (basis12ItemPS73 item) =
      qExpansion 1 (basis12ItemMF73 item) := by
  cases item with
  | monom e4 e6 c0 c1 c2 c3 t0 h =>
    simp only [basis12ItemPS73, basis12ItemMF73, ModularForm.qExpansion_mcast, qExpansion_mul',
      qExpansion_mfPow73, map_mul, map_pow, map_cDiffZ, map_thetaZ]
    rw [map_e4Z 73, map_e6Z 73]
  | eta r hr =>
    exact map_eta73Z r hr

noncomputable def basis12MF73 (l : List (Basis12Item73 × ℤ)) : ModularForm (Γ 73) 12 :=
  (l.map fun t ↦ (t.2 : ℂ) • basis12ItemMF73 t.1).sum

noncomputable def basis12PS73 (l : List (Basis12Item73 × ℤ)) : ℤ⟦X⟧ :=
  (l.map fun t ↦ C t.2 * basis12ItemPS73 t.1).sum

theorem map_basis12_73 (l : List (Basis12Item73 × ℤ)) :
    PowerSeries.map (Int.castRingHom ℂ) (basis12PS73 l) = qExpansion 1 (basis12MF73 l) := by
  induction l with
  | nil =>
    simp only [basis12PS73, basis12MF73, List.map_nil, List.sum_nil, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    simp only [basis12PS73, basis12MF73, List.map_cons, List.sum_cons, map_add, map_mul,
      map_C] at ih ⊢
    rw [ih, qExpansion_add73 ((t.2 : ℂ) • basis12ItemMF73 t.1) _,
      qExpansion_smul73 (t.2 : ℂ) (basis12ItemMF73 t.1), map_basis12Item73]
    simp

/-! ## Generic Kronecker evaluators up to `N ≤ 222` -/

def sh73_full (k : ℕ) : List ℕ :=
  [sh73_0, sh73_1, sh73_2, sh73_3, sh73_4].getD k []

theorem agree73_full : ∀ k < 5, AgreeTo 222 (thetaZ (lat73 k)) (zN (sh73_full k)) := by
  intro k hk
  interval_cases k
  exacts [agree73_0, agree73_1, agree73_2, agree73_3, agree73_4]

set_option maxRecDepth 100000 in
theorem length_sh73_full : ∀ k < 5, (sh73_full k).length = 223 := by decide +kernel

def E73_N (B : ℤ) (N k : ℕ) : ℤ := packI B ((sh73_full k).take (N + 1))
def M73_N (N k : ℕ) : ℤ := packI 1 ((sh73_full k).take (N + 1))
def DE73_N (B : ℤ) (N k : ℕ) : ℤ := packD B 0 ((sh73_full k).take (N + 1))
def DM73_N (N k : ℕ) : ℤ := packD 1 0 ((sh73_full k).take (N + 1))
def eE4_N (B : ℤ) (N : ℕ) : ℤ := packZ B (e4List N)
def mE4_N (N : ℕ) : ℤ := packZAbs (e4List N)
def eE6_N (B : ℤ) (N : ℕ) : ℤ := packZ B (e6List N)
def mE6_N (N : ℕ) : ℤ := packZAbs (e6List N)
def ePent_N (B : ℤ) (N : ℕ) : ℤ := packZ B (pent222.take (N + 1))
def mPent_N (N : ℕ) : ℤ := packZAbs (pent222.take (N + 1))
def ePent73_N (B : ℤ) (N : ℕ) : ℤ := packZ B (expandList 73 (N + 1) (pent222.take (N + 1)))
def mPent73_N (N : ℕ) : ℤ := packZAbs (expandList 73 (N + 1) (pent222.take (N + 1)))

def evEta73 (B : ℤ) (N r : ℕ) : ℤ :=
  (B ^ (1 + 6 * r) * mulMod73 B N (powMod73 B N (ePent_N B N) (24 - 2 * r))
    (powMod73 B N (ePent73_N B N) (2 * r))) % B ^ (N + 1)

def nuEta73 (N r : ℕ) : ℤ := mPent_N N ^ (24 - 2 * r) * mPent73_N N ^ (2 * r)

theorem cert_th73_N (B : ℤ) {N : ℕ} (hN : N ≤ 222) {k : ℕ} (hk : k < 5) :
    Cert B N (thetaZ (lat73 k)) (E73_N B N k) (M73_N N k) :=
  cert_of_agree B (agreeTo_takeN (agree73_full k hk) hN)
    (by rw [List.length_take, length_sh73_full k hk]; omega)

theorem cert_dth73_N (B : ℤ) {N : ℕ} (hN : N ≤ 222) {k : ℕ} (hk : k < 5) :
    Cert B N (Szpiro.Cartier.theta (thetaZ (lat73 k))) (DE73_N B N k) (DM73_N N k) :=
  cert_theta_of_agree B (agreeTo_takeN (agree73_full k hk) hN)
    (by rw [List.length_take, length_sh73_full k hk]; omega)

theorem cert_e4_N (B : ℤ) (N : ℕ) : Cert B N e4Z (eE4_N B N) (mE4_N N) :=
  cert_of_agreeZ B (agreeZ_e4 N) (length_e4List N)

theorem cert_e6_N (B : ℤ) (N : ℕ) : Cert B N e6Z (eE6_N B N) (mE6_N N) :=
  cert_of_agreeZ B (agreeZ_e6 N) (length_e6List N)

theorem cert_cDiff_N (B : ℤ) {N : ℕ} (hN : N ≤ 222) {i : ℕ} (hi : i < 4) :
    Cert B N (cDiffZ i) (E73_N B N i - E73_N B N (i + 1)) (M73_N N i + M73_N N (i + 1)) :=
  (cert_th73_N B hN (by omega)).sub (cert_th73_N B hN (by omega))

theorem cert_eta73_N (B : ℤ) {N : ℕ} (hN : N ≤ 222) (r : ℕ) :
    Cert B N (eta73Z r) (evEta73 B N r) (nuEta73 N r) := by
  have hp : Cert B N (pentagonalSeries ℤ) (ePent_N B N) (mPent_N N) :=
    cert_of_agreeZ B (agreeTo_takeZ agreeZ_pent222 hN)
      (by rw [List.length_take, length_pent222]; omega)
  have hp73 : Cert B N (PowerSeries.expand 73 (by norm_num) (pentagonalSeries ℤ))
      (ePent73_N B N) (mPent73_N N) :=
    cert_of_agreeZ B (agreeZ_expand (by norm_num) (agreeTo_takeZ agreeZ_pent222 hN))
      (length_expandList 73 (N + 1) _)
  have hmul := cert_mulMod73 (cert_powMod73 hp (24 - 2 * r)) (cert_powMod73 hp73 (2 * r))
  exact cert_emod73 (cert_X_pow_mul (1 + 6 * r) hmul)

def basis12ItemE73 (B : ℤ) (N : ℕ) : Basis12Item73 → ℤ
  | .monom e4 e6 c0 c1 c2 c3 t0 _ =>
    mulMod73 B N
      (mulMod73 B N (mulMod73 B N (powMod73 B N (eE4_N B N) e4) (powMod73 B N (eE6_N B N) e6))
        (mulMod73 B N (powMod73 B N (E73_N B N 0 - E73_N B N 1) c0)
          (powMod73 B N (E73_N B N 1 - E73_N B N 2) c1)))
      (mulMod73 B N
        (mulMod73 B N (powMod73 B N (E73_N B N 2 - E73_N B N 3) c2)
          (powMod73 B N (E73_N B N 3 - E73_N B N 4) c3))
        (powMod73 B N (E73_N B N 0) t0))
  | .eta r _ => evEta73 B N r

def basis12ItemM73 (N : ℕ) : Basis12Item73 → ℤ
  | .monom e4 e6 c0 c1 c2 c3 t0 _ =>
    ((mE4_N N ^ e4 * mE6_N N ^ e6) *
      ((M73_N N 0 + M73_N N 1) ^ c0 * (M73_N N 1 + M73_N N 2) ^ c1)) *
      (((M73_N N 2 + M73_N N 3) ^ c2 * (M73_N N 3 + M73_N N 4) ^ c3) * M73_N N 0 ^ t0)
  | .eta r _ => nuEta73 N r

private theorem cert_basis12Item73 (B : ℤ) {N : ℕ} (hN : N ≤ 222) (item : Basis12Item73) :
    Cert B N (basis12ItemPS73 item) (basis12ItemE73 B N item) (basis12ItemM73 N item) := by
  cases item with
  | monom e4 e6 c0 c1 c2 c3 t0 _ =>
    simp only [basis12ItemPS73, basis12ItemE73, basis12ItemM73]
    have h1 := cert_mulMod73 (cert_powMod73 (cert_e4_N B N) e4) (cert_powMod73 (cert_e6_N B N) e6)
    have h2 := cert_mulMod73 (cert_powMod73 (cert_cDiff_N B hN (i := 0) (by decide)) c0)
      (cert_powMod73 (cert_cDiff_N B hN (i := 1) (by decide)) c1)
    have h3 := cert_mulMod73 (cert_powMod73 (cert_cDiff_N B hN (i := 2) (by decide)) c2)
      (cert_powMod73 (cert_cDiff_N B hN (i := 3) (by decide)) c3)
    have h4 := cert_powMod73 (cert_th73_N B hN (k := 0) (by decide)) t0
    exact cert_mulMod73 (cert_mulMod73 h1 h2) (cert_mulMod73 h3 h4)
  | eta r _ =>
    exact cert_eta73_N B hN r

def basis12E73 (B : ℤ) (N : ℕ) (l : List (Basis12Item73 × ℤ)) : ℤ :=
  l.foldl (fun acc t ↦ (acc + t.2 * basis12ItemE73 B N t.1) % B ^ (N + 1)) 0

def basis12M73 (N : ℕ) (l : List (Basis12Item73 × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2| * basis12ItemM73 N t.1).sum

private theorem cert_basis12_aux73 (B : ℤ) {N : ℕ} (hN : N ≤ 222) (l : List (Basis12Item73 × ℤ))
    {S0 : ℤ⟦X⟧} {e0 m0 : ℤ} (h0 : Cert B N S0 e0 m0) :
    Cert B N (S0 + basis12PS73 l)
      (l.foldl (fun acc t ↦ (acc + t.2 * basis12ItemE73 B N t.1) % B ^ (N + 1)) e0)
      (m0 + basis12M73 N l) := by
  induction l generalizing S0 e0 m0 with
  | nil => simpa [basis12PS73, basis12M73] using h0
  | cons t l ih =>
    have ht := (cert_basis12Item73 B hN t.1).C_mul t.2
    have hrec := ih (cert_emod73 (h0.add ht))
    simpa only [basis12PS73, basis12M73, List.map_cons, List.sum_cons, List.foldl_cons,
      add_assoc] using hrec

private theorem cert_basis12_73 (B : ℤ) {N : ℕ} (hN : N ≤ 222) (l : List (Basis12Item73 × ℤ)) :
    Cert B N (basis12PS73 l) (basis12E73 B N l) (basis12M73 N l) := by
  simpa only [zero_add, basis12E73] using cert_basis12_aux73 B hN l (Cert.zero B N)

def pairE73_N (B : ℤ) (N : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2.2 * mulMod73 B N (E73_N B N t.1) (E73_N B N t.2.1)).sum % B ^ (N + 1)

def pairM73_N (N : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2.2| * (M73_N N t.1 * M73_N N t.2.1)).sum

def pairDE73_N (B : ℤ) (N : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2.2 * (mulMod73 B N (DE73_N B N t.1) (E73_N B N t.2.1) +
    mulMod73 B N (E73_N B N t.1) (DE73_N B N t.2.1))).sum % B ^ (N + 1)

def pairDM73_N (N : ℕ) (l : List (ℕ × ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ |t.2.2| * (DM73_N N t.1 * M73_N N t.2.1 + M73_N N t.1 * DM73_N N t.2.1)).sum

theorem cert_pairSum73_N (B : ℤ) {N : ℕ} (hN : N ≤ 222) (l : List (ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, t.1 < 5 ∧ t.2.1 < 5) :
    Cert B N (pairSum lat73 l) (pairE73_N B N l) (pairM73_N N l) := by
  apply cert_emod73
  induction l with
  | nil => exact Cert.zero B N
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := (cert_mulMod73 (cert_th73_N B hN ht.1) (cert_th73_N B hN ht.2)).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [TauTrack.BSDLadder.ThetaParam.pairSum_cons, pairM73_N, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    exact h.add hr

theorem cert_theta_pairSum73_N (B : ℤ) {N : ℕ} (hN : N ≤ 222) (l : List (ℕ × ℕ × ℤ))
    (hl : ∀ t ∈ l, t.1 < 5 ∧ t.2.1 < 5) :
    Cert B N (Szpiro.Cartier.theta (pairSum lat73 l)) (pairDE73_N B N l) (pairDM73_N N l) := by
  apply cert_emod73
  induction l with
  | nil =>
    have h : Szpiro.Cartier.theta (pairSum lat73 []) = 0 := by
      simpa [pairSum] using Szpiro.Cartier.theta_C_mul (0 : ℤ) (0 : ℤ⟦X⟧)
    rw [h]; exact Cert.zero B N
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    have h := ((cert_mulMod73 (cert_dth73_N B hN ht.1) (cert_th73_N B hN ht.2)).add
      (cert_mulMod73 (cert_th73_N B hN ht.1) (cert_dth73_N B hN ht.2))).C_mul t.2.2
    have hr := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    rw [TauTrack.BSDLadder.ThetaParam.pairSum_cons, Szpiro.Cartier.theta_add,
      Szpiro.Cartier.theta_C_mul, Szpiro.Cartier.theta_mul, pairDM73_N, List.map_cons,
      List.sum_cons, List.map_cons, List.sum_cons]
    exact h.add hr

/-! ## Certificate 1: `M_A` (weight 16, Sturm bound 98) -/

/-- Scaling denominator of `M_A`. -/
def denA73 : ℤ := 14122506249787154644998144000

/-- Coefficients of `denA73 · M_A` in the weight-12 basis. -/
def cMA73 : List (Basis12Item73 × ℤ) := [
  (.eta 1 (by decide), -4334369237765986583222784000),
  (.eta 2 (by decide), -186226162367585418526390272000),
  (.eta 3 (by decide), -16933420278610753312952358912000),
  (.eta 4 (by decide), -55144348675755093971571902976000),
  (.eta 5 (by decide), -3220910124662578036855336169472000),
  (.eta 6 (by decide), 6752752494979651295266757818368000),
  (.eta 7 (by decide), -251671562769226445394499448999424000),
  (.eta 8 (by decide), 699878406195205902726017441531904000),
  (.eta 9 (by decide), -12065746502826912966874029517547520000),
  (.eta 10 (by decide), 26816353315842812535905217854593536000),
  (.eta 11 (by decide), -243420318636807598627443031016423424000),
  (.monom 0 0 6 0 0 0 0 (by decide), -8836816939013293838228793364676484),
  (.monom 0 0 5 1 0 0 0 (by decide), 19455901222113778287258471118383453),
  (.monom 0 0 5 0 1 0 0 (by decide), 972037319355931601340587555539297),
  (.monom 0 0 5 0 0 1 0 (by decide), -14518483953022230595755101167308040),
  (.monom 0 0 4 2 0 0 0 (by decide), -9494627386824443056975385449585303),
  (.monom 0 0 4 1 1 0 0 (by decide), 3774078461698183528693432239687784),
  (.monom 0 0 4 1 0 1 0 (by decide), 29579220938944651238009254757726884),
  (.monom 0 0 4 0 2 0 0 (by decide), -7581260946611461362189123507928032),
  (.monom 0 0 4 0 1 1 0 (by decide), -1460766335504550763642372383674260),
  (.monom 0 0 4 0 0 2 0 (by decide), -9456691643320919970615055796962610),
  (.monom 0 0 3 3 0 0 0 (by decide), -1129656836372046773795055725271511),
  (.monom 0 0 3 2 1 0 0 (by decide), 9480018181548747109281475976750954),
  (.monom 0 0 3 2 0 1 0 (by decide), -10759431220415818961688480807123369),
  (.monom 0 0 3 1 2 0 0 (by decide), -9116219627593127491911109452562932),
  (.monom 0 0 3 1 1 1 0 (by decide), 5403164033531562667285674592394507),
  (.monom 0 0 3 1 0 2 0 (by decide), 17250769095744929658201838752286335),
  (.monom 0 0 3 0 2 1 0 (by decide), -892617098454537291926207288298957),
  (.monom 0 0 3 0 0 3 0 (by decide), -3876093817583610880547610862456079),
  (.monom 0 0 2 4 0 0 0 (by decide), 16223293511395625617455974510335626),
  (.monom 0 0 2 3 1 0 0 (by decide), -4494875415759864678704368377713516),
  (.monom 0 0 2 3 0 1 0 (by decide), 7762108614160786144602626532462984),
  (.monom 0 0 2 2 2 0 0 (by decide), -1278329348325660324202323023282385),
  (.monom 0 0 2 2 1 1 0 (by decide), 135640602011512094061210927540982),
  (.monom 0 0 2 2 0 2 0 (by decide), -4600742006957426876743467229683197),
  (.monom 0 0 2 1 2 1 0 (by decide), -791640819114172270379101693194729),
  (.monom 0 0 2 1 0 3 0 (by decide), 5943270007929818690245591790033414),
  (.monom 0 0 1 5 0 0 0 (by decide), -19880849785047608062126901850017769),
  (.monom 0 0 1 4 1 0 0 (by decide), -38635251958386705333453086803319328),
  (.monom 0 0 1 4 0 1 0 (by decide), -4161136553377884463633064093949103),
  (.monom 0 0 1 3 2 0 0 (by decide), 25139231929650037674123379697168348),
  (.monom 0 0 1 3 1 1 0 (by decide), 13780174423752972001195185522381261),
  (.monom 0 0 1 3 0 2 0 (by decide), 10186336188902485617459117830691314),
  (.monom 0 0 1 2 2 1 0 (by decide), -9867991767937032794523766610146212),
  (.monom 0 0 1 2 0 3 0 (by decide), -1709793490777154660536649364746841),
  (.monom 0 0 0 6 0 0 0 (by decide), -6548672444235807667037830903296000),
  (.monom 0 0 0 5 1 0 0 (by decide), -24648034980264278269354749976356000),
  (.monom 0 0 0 5 0 1 0 (by decide), -13205592513007191211520853760788000),
  (.monom 0 0 0 4 2 0 0 (by decide), -30607100021230299332830950179184000),
  (.monom 0 0 0 4 1 1 0 (by decide), -26924928397796196877138116435612000),
  (.monom 0 0 0 4 0 2 0 (by decide), -12983225884591584628302115575888000),
  (.monom 0 0 0 3 2 1 0 (by decide), -747908663155913760199821857592000),
  (.monom 0 0 0 3 0 3 0 (by decide), 366084433936894622197558316292000),
  (.monom 0 0 5 0 0 0 1 (by decide), 1778419565970572017035865936667404),
  (.monom 0 0 4 0 0 1 1 (by decide), 1778085294267437570291005870273728),
  (.monom 1 0 3 1 0 0 0 (by decide), -667449640071522618515993971352),
  (.monom 1 0 3 0 1 0 0 (by decide), 3276792357325395108084187116580),
  (.monom 1 0 2 2 0 0 0 (by decide), 4630824409659062627252082883352),
  (.monom 1 0 2 1 1 0 0 (by decide), 696512299469026493761666115420),
  (.monom 1 0 2 1 0 1 0 (by decide), 211109556759174038826432000),
  (.monom 0 0 3 0 3 0 0 (by decide), 2607828634544220404639455888979138),
  (.monom 0 0 3 0 1 2 0 (by decide), -3703834463993800040243855711930122),
  (.monom 0 0 2 1 3 0 0 (by decide), 4157559405751229682815620023204123),
  (.monom 0 0 2 1 1 2 0 (by decide), 3914381941271699672442465355416063),
  (.monom 0 0 2 0 4 0 0 (by decide), -8008064570306325790916530141567334),
  (.monom 0 0 2 0 3 1 0 (by decide), -287003630615002645008100617730654),
  (.monom 0 0 2 0 2 2 0 (by decide), 519835105070501020934994976365098),
  (.monom 0 0 2 0 1 3 0 (by decide), 16322499650886767994640524284705),
  (.monom 0 0 2 0 0 4 0 (by decide), -952051145169293440470832674773797),
  (.monom 0 0 1 2 3 0 0 (by decide), -7089311814735616025106317054300725),
  (.monom 0 0 1 2 1 2 0 (by decide), 1389706089127242269581333200325429),
  (.monom 0 0 1 1 4 0 0 (by decide), -3770590345750992042777591116769437),
  (.monom 0 0 1 1 3 1 0 (by decide), -2140968159179044760754776468753382),
  (.monom 0 0 1 1 2 2 0 (by decide), 895427777659592531043593266421729),
  (.monom 0 0 1 1 1 3 0 (by decide), 887257806207119083514185823351197),
  (.monom 0 0 1 1 0 4 0 (by decide), 1283578266802919901818140068140872),
  (.monom 0 0 1 0 5 0 0 (by decide), 11101882471713565039795689935083619),
  (.monom 0 0 1 0 4 1 0 (by decide), 3943247053119890910864172334928452)
]

noncomputable def MA_scaledF73 : ModularForm (Γ 73) 12 := basis12MF73 cMA73
noncomputable def MA_scaledPS73 : ℤ⟦X⟧ := basis12PS73 cMA73

theorem map_MA_scaled73 :
    PowerSeries.map (Int.castRingHom ℂ) MA_scaledPS73 = qExpansion 1 MA_scaledF73 :=
  map_basis12_73 cMA73

/-- `d² · η_{14, 10} = η_{22, 2} + 30 η_{20, 4} + 353 η_{18, 6} + 1920 η_{16, 8} + 4096 η_{14, 10}`. -/
noncomputable def D2F73 : ModularForm (Γ 73) 12 :=
  eta73 1 (by decide) + (30 : ℂ) • eta73 2 (by decide) + (353 : ℂ) • eta73 3 (by decide) +
    (1920 : ℂ) • eta73 4 (by decide) + (4096 : ℂ) • eta73 5 (by decide)

noncomputable def D2PS73 : ℤ⟦X⟧ :=
  eta73Z 1 + C 30 * eta73Z 2 + C 353 * eta73Z 3 + C 1920 * eta73Z 4 + C 4096 * eta73Z 5

theorem map_D2_73 : PowerSeries.map (Int.castRingHom ℂ) D2PS73 = qExpansion 1 D2F73 := by
  simp only [D2PS73, D2F73, map_add, map_mul, map_C, qExpansion_add73, qExpansion_smul73]
  rw [map_eta73Z 1 (by decide), map_eta73Z 2 (by decide), map_eta73Z 3 (by decide),
    map_eta73Z 4 (by decide), map_eta73Z 5 (by decide)]
  simp

private def B98 : ℤ := 2 ^ 240
private def eD2_98 : ℤ :=
  (evEta73 B98 98 1 + 30 * evEta73 B98 98 2 + 353 * evEta73 B98 98 3 +
    1920 * evEta73 B98 98 4 + 4096 * evEta73 B98 98 5) % B98 ^ 99
private def mD2_98 : ℤ :=
  nuEta73 98 1 + |30| * nuEta73 98 2 + |353| * nuEta73 98 3 +
    |1920| * nuEta73 98 4 + |4096| * nuEta73 98 5
private def eS16_73 : ℤ :=
  mulMod73 B98 98 (pairE73_N B98 98 cF73) (basis12E73 B98 98 cMA73) -
    denA73 * mulMod73 B98 98 (pairE73_N B98 98 cG73) eD2_98
private def mS16_73 : ℤ :=
  pairM73_N 98 cF73 * basis12M73 98 cMA73 + |denA73| * (pairM73_N 98 cG73 * mD2_98)

set_option maxRecDepth 200000 in
private theorem eS16_73_mod : eS16_73 % B98 ^ 99 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mS16_73_lt : mS16_73 < B98 := by decide +kernel

private theorem cert_S16_73 :
    Cert B98 98 (F73 * MA_scaledPS73 - C denA73 * (G73 * D2PS73)) eS16_73 mS16_73 := by
  have hD2 : Cert B98 98 D2PS73 eD2_98 mD2_98 :=
    cert_emod73 (((((cert_eta73_N B98 (by norm_num) 1).add
      ((cert_eta73_N B98 (by norm_num) 2).C_mul 30)).add
      ((cert_eta73_N B98 (by norm_num) 3).C_mul 353)).add
      ((cert_eta73_N B98 (by norm_num) 4).C_mul 1920)).add
      ((cert_eta73_N B98 (by norm_num) 5).C_mul 4096))
  exact (cert_mulMod73 (cert_pairSum73_N B98 (by norm_num) cF73 (by decide))
      (cert_basis12_73 B98 (by norm_num) cMA73)).sub
    ((cert_mulMod73 (cert_pairSum73_N B98 (by norm_num) cG73 (by decide)) hD2).C_mul denA73)

/-- **Weight-16 Sturm identity**: `F73MF · MA_scaledF73 = denA73 · G73MF · D2F73`. -/
theorem sturm16_MA73 :
    ModularForm.mcast (b := 16) (by norm_num) (F73MF.mul MA_scaledF73) =
      (denA73 : ℂ) • ModularForm.mcast (b := 16) (by norm_num) (G73MF.mul D2F73) := by
  refine modularForm_eq_of_cert prime_73 (K := 98) (by decide)
    (A := F73 * MA_scaledPS73) (B := C denA73 * (G73 * D2PS73)) ?_ ?_ cert_S16_73
    eS16_73_mod mS16_73_lt
  · rw [ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_F73, map_MA_scaled73]
  · rw [qExpansion_smul73, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_mul,
      map_C, map_G73, map_D2_73]; simp

theorem apply_MA73 (τ : ℍ) :
    F73MF τ * MA_scaledF73 τ = (denA73 : ℂ) * (G73MF τ * D2F73 τ) :=
  congrArg (fun M : ModularForm (Γ 73) 16 ↦ M τ) sturm16_MA73

/-! ## Certificate 2: `M_{C2}` (weight 22, Sturm bound 135) -/

/-- Scaling denominator of `M_{C2}`. -/
def denC73 : ℤ := 8247543649875698312678916096000

/-- Coefficients of `denC73 · M_{C2}` in the weight-12 basis. -/
def cMC273 : List (Basis12Item73 × ℤ) := [
  (.eta 1 (by decide), 674972766054148018343720587776000),
  (.eta 2 (by decide), -3706376886692555099366436069888000),
  (.eta 3 (by decide), 191865652639481208613721467834368000),
  (.eta 4 (by decide), -811243706622526251161657627346432000),
  (.eta 5 (by decide), 24421415020197686872678718261356032000),
  (.eta 6 (by decide), -90443845128231025093298890456621056000),
  (.eta 7 (by decide), 1877299201455610487746934454422312448000),
  (.eta 8 (by decide), -4819258990782259944289712697670018560000),
  (.eta 9 (by decide), 78155016108191279224068373197929828352000),
  (.eta 10 (by decide), -139336182053473676212042292618595869184000),
  (.eta 11 (by decide), 1646140748631302583026939384535062241792000),
  (.monom 0 0 6 0 0 0 0 (by decide), 18246934414435990194455803383724683492),
  (.monom 0 0 5 1 0 0 0 (by decide), -36273427694292371346299462098643767789),
  (.monom 0 0 5 0 1 0 0 (by decide), 3050161233516908169589809291181176587),
  (.monom 0 0 5 0 0 1 0 (by decide), 32347615667860659794142758522198701020),
  (.monom 0 0 4 2 0 0 0 (by decide), 26852585989772673912224706028552946117),
  (.monom 0 0 4 1 1 0 0 (by decide), 945613033553114695381235612589557564),
  (.monom 0 0 4 1 0 1 0 (by decide), -51541205882659480568856953148914991897),
  (.monom 0 0 4 0 2 0 0 (by decide), -868824852052916846341388554361146148),
  (.monom 0 0 4 0 1 1 0 (by decide), 9964909031715575011178774747516558044),
  (.monom 0 0 4 0 0 2 0 (by decide), 24286848864975680111380112986565759008),
  (.monom 0 0 3 3 0 0 0 (by decide), -2550272600463141548204345218599397801),
  (.monom 0 0 3 2 1 0 0 (by decide), -5679746882865314526197028831187470738),
  (.monom 0 0 3 2 0 1 0 (by decide), 27347793006354999414871846376367314722),
  (.monom 0 0 3 1 2 0 0 (by decide), 1667125963901718091691703106695621190),
  (.monom 0 0 3 1 1 1 0 (by decide), -12324172738280510258699798909634312895),
  (.monom 0 0 3 1 0 2 0 (by decide), -31227538373390678221578571368907397723),
  (.monom 0 0 3 0 2 1 0 (by decide), 1194965838823152005948889763734639588),
  (.monom 0 0 3 0 0 3 0 (by decide), 9746835627097027860924913161108057392),
  (.monom 0 0 2 4 0 0 0 (by decide), 5897821115870653686916223747054986641),
  (.monom 0 0 2 3 1 0 0 (by decide), -2271435546319259957353470325337298758),
  (.monom 0 0 2 3 0 1 0 (by decide), -6075596572244635206688677984062716083),
  (.monom 0 0 2 2 2 0 0 (by decide), -1706372747943928995734595483231597250),
  (.monom 0 0 2 2 1 1 0 (by decide), -2718427004894804150908585898679627509),
  (.monom 0 0 2 2 0 2 0 (by decide), 10347422281050579542032325038724215219),
  (.monom 0 0 2 1 2 1 0 (by decide), -1477728228537319270807717543809768991),
  (.monom 0 0 2 1 0 3 0 (by decide), -9503062162591932243621331727481051327),
  (.monom 0 0 1 5 0 0 0 (by decide), 2531332235736785476925225832108794868),
  (.monom 0 0 1 4 1 0 0 (by decide), -1025368617862591939195949928781871143),
  (.monom 0 0 1 4 0 1 0 (by decide), 2955642982111470981816252970487065164),
  (.monom 0 0 1 3 2 0 0 (by decide), -1668699078075655443102741813095423475),
  (.monom 0 0 1 3 1 1 0 (by decide), 3518969276556253728809758999682555969),
  (.monom 0 0 1 3 0 2 0 (by decide), 1515996386344083169308811836081897683),
  (.monom 0 0 1 2 2 1 0 (by decide), -3157314548310927810464914162885528516),
  (.monom 0 0 1 2 0 3 0 (by decide), 183499316739230223453627203983747019),
  (.monom 0 0 0 6 0 0 0 (by decide), 1766084531642528728067591339033640000),
  (.monom 0 0 0 5 1 0 0 (by decide), 9043800068174652129288088673995680000),
  (.monom 0 0 0 5 0 1 0 (by decide), 326890839575555964771110924184144000),
  (.monom 0 0 0 4 2 0 0 (by decide), 9788811483828843936502311352375368000),
  (.monom 0 0 0 4 1 1 0 (by decide), -1391337614644078840791282287544960000),
  (.monom 0 0 0 4 0 2 0 (by decide), 1290359670318887097291538201345584000),
  (.monom 0 0 0 3 2 1 0 (by decide), -2998047784019088422443711188499200000),
  (.monom 0 0 0 3 0 3 0 (by decide), 2176784873062715579974859966829984000),
  (.monom 0 0 5 0 0 0 1 (by decide), -3584980518669907699433547302391789452),
  (.monom 0 0 4 0 0 1 1 (by decide), -3584437908799665166725407935220028864),
  (.monom 1 0 3 1 0 0 0 (by decide), 1347522767379876580586256537953176),
  (.monom 1 0 3 0 1 0 0 (by decide), -7043285244608215354579078734113540),
  (.monom 1 0 3 0 0 1 0 (by decide), 1030942956234462289084864512000),
  (.monom 1 0 2 2 0 0 0 (by decide), -9682363801447241277192897866081176),
  (.monom 1 0 2 1 1 0 0 (by decide), -1268781322335060766005051496158460),
  (.monom 1 0 2 1 0 1 0 (by decide), -12443270941673035733594198016000),
  (.monom 0 0 3 0 3 0 0 (by decide), 7040798640031161315146638196335828267),
  (.monom 0 0 3 0 1 2 0 (by decide), 3220152895962089618641286209881129694),
  (.monom 0 0 2 1 3 0 0 (by decide), 3149368495239174433113576946416376790),
  (.monom 0 0 2 1 1 2 0 (by decide), 8015527240639024393601625477998202426),
  (.monom 0 0 2 0 4 0 0 (by decide), 343147674757493170622260363859606949),
  (.monom 0 0 2 0 3 1 0 (by decide), -3087344915718720788793109875260371279),
  (.monom 0 0 2 0 2 2 0 (by decide), 5273574757427707691861017988926737340),
  (.monom 0 0 2 0 1 3 0 (by decide), -1311287444184744377404893857282018867),
  (.monom 0 0 2 0 0 4 0 (by decide), 1275611896688848431051265322971109548),
  (.monom 0 0 1 2 3 0 0 (by decide), 3662337699259109614994172630629528007),
  (.monom 0 0 1 2 1 2 0 (by decide), 951721773591318356544522092561809963),
  (.monom 0 0 1 1 4 0 0 (by decide), -4553532275845143668084275328616230814),
  (.monom 0 0 1 1 3 1 0 (by decide), 584678581503161988731014120962377348),
  (.monom 0 0 1 1 2 2 0 (by decide), 5254609991255019601292580207286266997),
  (.monom 0 0 1 1 1 3 0 (by decide), 3553523522479999795961106959731355247),
  (.monom 0 0 1 1 0 4 0 (by decide), 492661083823897398445715023031980991),
  (.monom 0 0 1 0 5 0 0 (by decide), -3826109309425271787596133775847778774),
  (.monom 0 0 1 0 4 1 0 (by decide), -106722844913571497537367920194417057)
]

noncomputable def MC2_scaledF73 : ModularForm (Γ 73) 12 := basis12MF73 cMC273
noncomputable def MC2_scaledPS73 : ℤ⟦X⟧ := basis12PS73 cMC273

theorem map_MC2_scaled73 :
    PowerSeries.map (Int.castRingHom ℂ) MC2_scaledPS73 = qExpansion 1 MC2_scaledF73 :=
  map_basis12_73 cMC273

/-- `d³ · η_{10, 14} = η_{22, 2} + 45 η_{20, 4} + ⋯ + 262144 η_{10, 14}`. -/
noncomputable def D3F73 : ModularForm (Γ 73) 12 :=
  eta73 1 (by decide) + (45 : ℂ) • eta73 2 (by decide) + (867 : ℂ) • eta73 3 (by decide) +
    (9135 : ℂ) • eta73 4 (by decide) + (55488 : ℂ) • eta73 5 (by decide) +
    (184320 : ℂ) • eta73 6 (by decide) + (262144 : ℂ) • eta73 7 (by decide)

noncomputable def D3PS73 : ℤ⟦X⟧ :=
  eta73Z 1 + C 45 * eta73Z 2 + C 867 * eta73Z 3 + C 9135 * eta73Z 4 +
    C 55488 * eta73Z 5 + C 184320 * eta73Z 6 + C 262144 * eta73Z 7

theorem map_D3_73 : PowerSeries.map (Int.castRingHom ℂ) D3PS73 = qExpansion 1 D3F73 := by
  simp only [D3PS73, D3F73, map_add, map_mul, map_C, qExpansion_add73, qExpansion_smul73]
  rw [map_eta73Z 1 (by decide), map_eta73Z 2 (by decide), map_eta73Z 3 (by decide),
    map_eta73Z 4 (by decide), map_eta73Z 5 (by decide), map_eta73Z 6 (by decide),
    map_eta73Z 7 (by decide)]
  simp

private def B135 : ℤ := 2 ^ 304
private def eD3_135 : ℤ :=
  (evEta73 B135 135 1 + 45 * evEta73 B135 135 2 + 867 * evEta73 B135 135 3 +
    9135 * evEta73 B135 135 4 + 55488 * evEta73 B135 135 5 +
    184320 * evEta73 B135 135 6 + 262144 * evEta73 B135 135 7) % B135 ^ 136
private def mD3_135 : ℤ :=
  nuEta73 135 1 + |45| * nuEta73 135 2 + |867| * nuEta73 135 3 +
    |9135| * nuEta73 135 4 + |55488| * nuEta73 135 5 +
    |184320| * nuEta73 135 6 + |262144| * nuEta73 135 7
private def ePhi_135 : ℤ :=
  (E73_N B135 135 0 - E73_N B135 135 1) + 2 * (E73_N B135 135 2 - E73_N B135 135 3)
private def mPhi_135 : ℤ :=
  (M73_N 135 0 + M73_N 135 1) + |2| * (M73_N 135 2 + M73_N 135 3)
private def eF_135 : ℤ := pairE73_N B135 135 cF73
private def eG_135 : ℤ := pairE73_N B135 135 cG73
private def eH_135 : ℤ :=
  (mulMod73 B135 135 eF_135 (pairDE73_N B135 135 cG73) -
    mulMod73 B135 135 eG_135 (pairDE73_N B135 135 cF73)) % B135 ^ 136
private def mH_135 : ℤ :=
  pairM73_N 135 cF73 * pairDM73_N 135 cG73 + pairM73_N 135 cG73 * pairDM73_N 135 cF73
private def eS22_73 : ℤ :=
  mulMod73 B135 135 (mulMod73 B135 135 (mulMod73 B135 135 eF_135 eF_135) ePhi_135)
      (basis12E73 B135 135 cMC273) -
    (2 * denC73) * mulMod73 B135 135 eH_135 eD3_135
private def mS22_73 : ℤ :=
  ((pairM73_N 135 cF73 * pairM73_N 135 cF73) * mPhi_135) * basis12M73 135 cMC273 +
    |2 * denC73| * (mH_135 * mD3_135)

set_option maxRecDepth 200000 in
private theorem eS22_73_mod : eS22_73 % B135 ^ 136 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mS22_73_lt : mS22_73 < B135 := by decide +kernel

private theorem cert_S22_73 :
    Cert B135 135 ((F73 * F73 * phi73) * MC2_scaledPS73 - C (2 * denC73) * (h73 * D3PS73))
      eS22_73 mS22_73 := by
  have hF := cert_pairSum73_N B135 (N := 135) (by norm_num) cF73 (by decide)
  have hG := cert_pairSum73_N B135 (N := 135) (by norm_num) cG73 (by decide)
  have hDF := cert_theta_pairSum73_N B135 (N := 135) (by norm_num) cF73 (by decide)
  have hDG := cert_theta_pairSum73_N B135 (N := 135) (by norm_num) cG73 (by decide)
  have hH : Cert B135 135 h73 eH_135 mH_135 :=
    cert_emod73 ((cert_mulMod73 hF hDG).sub (cert_mulMod73 hG hDF))
  have hP : Cert B135 135 phi73 ePhi_135 mPhi_135 :=
    ((cert_th73_N B135 (by norm_num) (k := 0) (by decide)).sub
      (cert_th73_N B135 (by norm_num) (k := 1) (by decide))).add
      (((cert_th73_N B135 (by norm_num) (k := 2) (by decide)).sub
        (cert_th73_N B135 (by norm_num) (k := 3) (by decide))).C_mul 2)
  have hD3 : Cert B135 135 D3PS73 eD3_135 mD3_135 :=
    cert_emod73 (((((((cert_eta73_N B135 (by norm_num) 1).add
      ((cert_eta73_N B135 (by norm_num) 2).C_mul 45)).add
      ((cert_eta73_N B135 (by norm_num) 3).C_mul 867)).add
      ((cert_eta73_N B135 (by norm_num) 4).C_mul 9135)).add
      ((cert_eta73_N B135 (by norm_num) 5).C_mul 55488)).add
      ((cert_eta73_N B135 (by norm_num) 6).C_mul 184320)).add
      ((cert_eta73_N B135 (by norm_num) 7).C_mul 262144))
  exact (cert_mulMod73 (cert_mulMod73 (cert_mulMod73 hF hF) hP)
      (cert_basis12_73 B135 (by norm_num) cMC273)).sub
    ((cert_mulMod73 hH hD3).C_mul (2 * denC73))

/-- **Weight-22 Sturm identity**: `F73MF² · phi73MF · MC2_scaledF73 = 2 · denC73 · h73MF · D3F73`. -/
theorem sturm22_MC273 :
    ModularForm.mcast (b := 22) (by norm_num)
        (((F73MF.mul F73MF).mul phi73MF).mul MC2_scaledF73) =
      (2 * denC73 : ℂ) • ModularForm.mcast (b := 22) (by norm_num) (h73MF.mul D3F73) := by
  refine modularForm_eq_of_cert prime_73 (K := 135) (by decide)
    (A := (F73 * F73 * phi73) * MC2_scaledPS73) (B := C (2 * denC73) * (h73 * D3PS73)) ?_ ?_
    cert_S22_73 eS22_73_mod mS22_73_lt
  · rw [ModularForm.qExpansion_mcast, qExpansion_mul', qExpansion_mul', qExpansion_mul',
      map_mul, map_mul, map_mul, map_F73, map_phi73, map_MC2_scaled73]
  · simp only [qExpansion_smul73, ModularForm.qExpansion_mcast, qExpansion_mul', map_mul, map_C,
      map_h73, map_D3_73]
    simp

theorem apply_MC273 (τ : ℍ) :
    F73MF τ ^ 2 * phi73MF τ * MC2_scaledF73 τ = 2 * (denC73 : ℂ) * (h73MF τ * D3F73 τ) := by
  have h := congrArg (fun M : ModularForm (Γ 73) 22 ↦ M τ) sturm22_MC273
  change ((F73MF τ * F73MF τ) * phi73MF τ) * MC2_scaledF73 τ =
    (2 * (denC73 : ℂ)) * (h73MF τ * D3F73 τ) at h
  linear_combination h

/-! ## Certificate 3: `P(4x − 3, t) = 0` (weight 36, Sturm bound 222) -/

/-- Terms `(i, j, c)` of `P(X, t) = ∑ c · X^i · t^j = 0` (`X = 4x − 3`, `t = (η/η₇₃)²`),
homogenized as `∑ c · (4G − 3F)^i · F^{6 − i} · η_{10 + 2j, 14 − 2j} = 0` (`r = 7 − j ∈ [1, 7]`). -/
def cPXt73 : List (ℕ × ℕ × ℤ) := [
  (0, 2, 28398241), (0, 3, 11670510), (0, 4, 1881137), (0, 5, 140160), (0, 6, 4096),
  (1, 2, -8558374), (1, 3, -3176084), (1, 4, -376534), (1, 5, -14208),
  (2, 2, 2041007), (2, 3, 580642), (2, 4, 49775), (2, 5, 1152),
  (3, 1, -682112), (3, 2, -470996), (3, 3, -91736), (3, 4, -6452), (3, 5, -128),
  (4, 1, 84096), (4, 2, 49775), (4, 3, 7954), (4, 4, 383),
  (5, 1, -14208), (5, 2, -5158), (5, 3, -596), (5, 4, -22),
  (6, 0, 4096), (6, 1, 1920), (6, 2, 353), (6, 3, 30), (6, 4, 1)
]

noncomputable def X4F73MF : ModularForm (Γ 73) 4 := (4 : ℂ) • G73MF - (3 : ℂ) • F73MF
noncomputable def X4F73PS : ℤ⟦X⟧ := C 4 * G73 - C 3 * F73

theorem map_X4F73 : PowerSeries.map (Int.castRingHom ℂ) X4F73PS = qExpansion 1 X4F73MF := by
  rw [X4F73PS, X4F73MF, map_sub, map_mul, map_mul, map_C, map_C, map_G73, map_F73,
    qExpansion_sub73, qExpansion_smul73, qExpansion_smul73]
  simp

noncomputable def pxtTermMF (t : ℕ × ℕ × ℤ) (ht : t.1 ≤ 6 ∧ t.2.1 ≤ 6) : ModularForm (Γ 73) 36 :=
  (t.2.2 : ℂ) • ModularForm.mcast (b := 36) (by omega)
    (((mfPow73 X4F73MF t.1).mul (mfPow73 F73MF (6 - t.1))).mul
      (eta73 (7 - t.2.1) (by omega)))

noncomputable def pxtTermPS (t : ℕ × ℕ × ℤ) : ℤ⟦X⟧ :=
  C t.2.2 * (X4F73PS ^ t.1 * F73 ^ (6 - t.1) * eta73Z (7 - t.2.1))

theorem map_pxtTerm (t : ℕ × ℕ × ℤ) (ht : t.1 ≤ 6 ∧ t.2.1 ≤ 6) :
    PowerSeries.map (Int.castRingHom ℂ) (pxtTermPS t) = qExpansion 1 (pxtTermMF t ht) := by
  simp only [pxtTermPS, pxtTermMF, qExpansion_smul73, ModularForm.qExpansion_mcast,
    qExpansion_mul', qExpansion_mfPow73, map_mul, map_pow, map_C, map_X4F73, map_F73]
  rw [map_eta73Z (7 - t.2.1) (by omega)]
  simp

noncomputable def pxtSumMF : (l : List (ℕ × ℕ × ℤ)) → (∀ t ∈ l, t.1 ≤ 6 ∧ t.2.1 ≤ 6) →
    ModularForm (Γ 73) 36
  | [], _ => 0
  | t :: l, hl =>
    pxtTermMF t (hl t List.mem_cons_self) +
      pxtSumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))

noncomputable def pxtSumPS (l : List (ℕ × ℕ × ℤ)) : ℤ⟦X⟧ :=
  (l.map pxtTermPS).sum

theorem map_pxtSum (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 ≤ 6 ∧ t.2.1 ≤ 6) :
    PowerSeries.map (Int.castRingHom ℂ) (pxtSumPS l) = qExpansion 1 (pxtSumMF l hl) := by
  induction l with
  | nil =>
    simp only [pxtSumPS, pxtSumMF, List.map_nil, List.sum_nil, map_zero]
    rw [qExpansion_eq_qExpansionAt, map_zero]
  | cons t l ih =>
    change PowerSeries.map (Int.castRingHom ℂ) (pxtTermPS t + pxtSumPS l) =
      qExpansion 1 ⇑(pxtTermMF t (hl t List.mem_cons_self) +
        pxtSumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)))
    rw [map_add, qExpansion_add73, map_pxtTerm, ih]

private def B222 : ℤ := 2 ^ 384
private def eF_222 : ℤ := pairE73_N B222 222 cF73
private def eG_222 : ℤ := pairE73_N B222 222 cG73
private def eX_222 : ℤ := (4 * eG_222 - 3 * eF_222) % B222 ^ 223
private def mF_222 : ℤ := pairM73_N 222 cF73
private def mX_222 : ℤ := |4| * pairM73_N 222 cG73 + |3| * mF_222

private def eS36_73 : ℤ :=
  cPXt73.foldl (fun acc t ↦
    (acc + t.2.2 * mulMod73 B222 222
      (mulMod73 B222 222 (powMod73 B222 222 eX_222 t.1) (powMod73 B222 222 eF_222 (6 - t.1)))
      (evEta73 B222 222 (7 - t.2.1))) % B222 ^ 223) 0

private def mS36_73 : ℤ :=
  (cPXt73.map fun t ↦ |t.2.2| * ((mX_222 ^ t.1 * mF_222 ^ (6 - t.1)) * nuEta73 222 (7 - t.2.1))).sum

set_option maxRecDepth 200000 in
private theorem eS36_73_mod : eS36_73 % B222 ^ 223 = 0 := by decide +kernel

set_option maxRecDepth 200000 in
private theorem mS36_73_lt : mS36_73 < B222 := by decide +kernel

private theorem cert_pxtSum_aux (l : List (ℕ × ℕ × ℤ))
    {S0 : ℤ⟦X⟧} {e0 m0 : ℤ} (h0 : Cert B222 222 S0 e0 m0) :
    Cert B222 222 (S0 + pxtSumPS l)
      (l.foldl (fun acc t ↦
        (acc + t.2.2 * mulMod73 B222 222
          (mulMod73 B222 222 (powMod73 B222 222 eX_222 t.1) (powMod73 B222 222 eF_222 (6 - t.1)))
          (evEta73 B222 222 (7 - t.2.1))) % B222 ^ 223) e0)
      (m0 + (l.map fun t ↦ |t.2.2| * ((mX_222 ^ t.1 * mF_222 ^ (6 - t.1)) *
        nuEta73 222 (7 - t.2.1))).sum) := by
  have hF : Cert B222 222 F73 eF_222 mF_222 :=
    cert_pairSum73_N B222 (by norm_num) cF73 (by decide)
  have hG : Cert B222 222 G73 eG_222 (pairM73_N 222 cG73) :=
    cert_pairSum73_N B222 (by norm_num) cG73 (by decide)
  have hX : Cert B222 222 X4F73PS eX_222 mX_222 :=
    cert_emod73 ((hG.C_mul 4).sub (hF.C_mul 3))
  induction l generalizing S0 e0 m0 with
  | nil => simpa [pxtSumPS] using h0
  | cons t l ih =>
    have ht := (cert_mulMod73 (cert_mulMod73 (cert_powMod73 hX t.1)
      (cert_powMod73 hF (6 - t.1))) (cert_eta73_N B222 (by norm_num) (7 - t.2.1))).C_mul t.2.2
    have hrec := ih (cert_emod73 (h0.add ht))
    simpa only [pxtSumPS, pxtTermPS, List.map_cons, List.sum_cons, List.foldl_cons,
      add_assoc] using hrec

theorem cPXt73_bound : ∀ t ∈ cPXt73, t.1 ≤ 6 ∧ t.2.1 ≤ 6 := by decide

/-- **Weight-36 Sturm identity**: `∑ c_{i,j} (4G − 3F)^i F^{6 − i} η_{10 + 2j, 14 − 2j} = 0`. -/
theorem sturm36_PXt73 : pxtSumMF cPXt73 cPXt73_bound = 0 := by
  have hC : Cert B222 222 (pxtSumPS cPXt73 - 0) eS36_73 mS36_73 := by
    rw [sub_zero]
    simpa only [zero_add, eS36_73, mS36_73] using cert_pxtSum_aux cPXt73 (Cert.zero B222 222)
  refine modularForm_eq_of_cert prime_73 (K := 222) (by decide)
    (A := pxtSumPS cPXt73) (B := 0) (map_pxtSum cPXt73 cPXt73_bound) ?_ hC
    eS36_73_mod mS36_73_lt
  rw [map_zero, qExpansion_eq_qExpansionAt, map_zero]

theorem mfPow73_apply {k : ℤ} (f : ModularForm (Γ 73) k) (n : ℕ) (τ : ℍ) :
    mfPow73 f n τ = f τ ^ n := by
  induction n with
  | zero => simp [mfPow73]
  | succ n ih =>
    change mfPow73 f n τ * f τ = f τ ^ (n + 1)
    rw [ih, pow_succ]

private theorem pxtTermMF_apply (t : ℕ × ℕ × ℤ) (ht : t.1 ≤ 6 ∧ t.2.1 ≤ 6) (τ : ℍ) :
    pxtTermMF t ht τ = (t.2.2 : ℂ) * ((4 * G73MF τ - 3 * F73MF τ) ^ t.1 *
      F73MF τ ^ (6 - t.1) *
      (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (7 - t.2.1)) *
        ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (7 - t.2.1)))) := by
  change (t.2.2 : ℂ) * ((mfPow73 X4F73MF t.1 τ * mfPow73 F73MF (6 - t.1) τ) *
    eta73 (7 - t.2.1) (by omega) τ) = _
  rw [mfPow73_apply, mfPow73_apply, eta73_apply]
  have hX : X4F73MF τ = 4 * G73MF τ - 3 * F73MF τ := rfl
  rw [hX]

/-- Pointwise evaluation of `pxtSumMF` on `ℍ`. -/
theorem pxtSumMF_apply (l : List (ℕ × ℕ × ℤ)) (hl : ∀ t ∈ l, t.1 ≤ 6 ∧ t.2.1 ≤ 6) (τ : ℍ) :
    pxtSumMF l hl τ =
      (l.map fun t ↦ (t.2.2 : ℂ) * ((4 * G73MF τ - 3 * F73MF τ) ^ t.1 *
        F73MF τ ^ (6 - t.1) *
        (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (7 - t.2.1)) *
          ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (7 - t.2.1))))).sum := by
  induction l with
  | nil => simp [pxtSumMF]
  | cons t l ih =>
    change pxtTermMF t (hl t List.mem_cons_self) τ +
      pxtSumMF l (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)) τ = _
    rw [pxtTermMF_apply, ih, List.map_cons, List.sum_cons]

/-- **Pointwise weight-36 identity on `ℍ`**:
`∑ c_{i,j} (4G − 3F)^i F^{6 − i} η(τ)^{10 + 2j} η(73τ)^{14 − 2j} = 0`. -/
theorem apply_PXt73 (τ : ℍ) :
    (cPXt73.map fun t ↦ (t.2.2 : ℂ) * ((4 * G73MF τ - 3 * F73MF τ) ^ t.1 *
      F73MF τ ^ (6 - t.1) *
      (ModularForm.eta (τ : ℂ) ^ (24 - 2 * (7 - t.2.1)) *
        ModularForm.eta (73 * (τ : ℂ)) ^ (2 * (7 - t.2.1))))).sum = 0 := by
  rw [← pxtSumMF_apply cPXt73 cPXt73_bound τ, sturm36_PXt73]
  rfl

end TauTrack.Level73
