/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.HeegnerDenom.BoxSliceBridge
public import TauTrack.HeegnerBridge.Instances.BaseOneModularCert
public import TauTrack.BSDLadder.ThetaParam
import all Mathlib.NumberTheory.ModularForms.Basic
import all Mathlib.NumberTheory.ModularForms.QExpansion
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.ArcPairing
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.CuspCircle
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Decomposition
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.OnCurveCapture
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.PieceLog
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.NonCorner.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.Rho.AddOne.Geometry
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Winding.Rho.Value

/-!
# Generic `Δ(z)`, `Δ(Nz)`, modular-form power/linearity helpers, and pure-Kronecker certificates

Shared infrastructure for prime-level Sturm certificates (used by both `Level109` and `Level67`):

* `deltaFormN N` and `deltaNFormN N`: `Δ(z)` and `Δ(Nz)` in `M₁₂(Γ₀(N))`, with pointwise
  evaluation (`ModularForm.discriminant`), nonvanishing, and integral `q`-expansions `deltaZ`
  and `deltaNZ N`.
* `mfPowN`, `qExpansion_mfPowN`, `qExpansion_addN`, `qExpansion_subN`, `qExpansion_smulN`.
* `agreeTo_takeN`, `agreeTo_takeZ`, `agreeTo_expand_zT`: truncation and level-expansion lemmas
  for `AgreeTo` tables.
* `cert_X_pow_pure`, `cert_deltaZ_pure`, `cert_deltaNZ_pure`, `cert_etaTwoZ_pure`: pure
  `BoxSlicePure` Kronecker certificates lifting directly from zero-import `*_Raw` computations.
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open PowerSeries
open scoped MatrixGroups

noncomputable section

namespace TauTrack.HeegnerDenom.DeltaFormN

open TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.ThetaParam
open TauTrack.BSDLadder.X0ThirtySeven (zN zT)
open TauTrack.BSDLadder.X0ThreeEightyNine (AgreeTo)
open TauTrack.HeegnerBridge.Instances
open TauTrack.HeegnerDenom.BoxSlicePure TauTrack.HeegnerDenom.BoxSliceBridge

protected abbrev Γ0N (N : ℕ) : Subgroup (GL (Fin 2) ℝ) := (Gamma0 N).map (mapGL ℝ)

theorem Γ0N_le_SL (N : ℕ) :
    DeltaFormN.Γ0N N ≤ (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range :=
  fun _ ⟨γ, _, hγ⟩ ↦ ⟨γ, hγ⟩

private theorem one_mem_strictPeriods_SL' :
    (1 : ℝ) ∈ ((mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  have h := TauCeti.one_mem_strictPeriods_Gamma0_map 1
  have hsub : (Gamma0 1).map (mapGL ℝ) = (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ).range := by
    ext g
    simp [CongruenceSubgroup.Gamma0, Subsingleton.elim _ (0 : ZMod 1)]
  rwa [hsub] at h

/-! ## `Δ(z)` and `Δ(Nz)` on `Γ₀(N)` -/

/-- `Δ(z) = η(z)²⁴` restricted to `M₁₂(Γ₀(N))`. -/
def deltaFormN (N : ℕ) : ModularForm (DeltaFormN.Γ0N N) 12 :=
  ModularForm.restrict (Γ0N_le_SL N) (CuspForm.toModularFormₗ CuspForm.discriminant)

/-- `Δ(Nz) = η(Nz)²⁴` in `M₁₂(Γ₀(N))`. -/
def deltaNFormN (N : ℕ) [NeZero N] : ModularForm (DeltaFormN.Γ0N N) 12 :=
  TauCeti.ModularForm.levelRaise N (Γ0_le_conjAct_scaleGL_SL N)
    (CuspForm.toModularFormₗ CuspForm.discriminant)

@[simp] theorem deltaFormN_apply (N : ℕ) (τ : ℍ) :
    deltaFormN N τ = ModularForm.discriminant τ := rfl

@[simp] theorem deltaNFormN_apply (N : ℕ) [NeZero N] (τ : ℍ) :
    deltaNFormN N τ = ModularForm.discriminant (scaleGL N • τ) :=
  TauCeti.ModularForm.levelRaise_apply _ _ τ

theorem deltaFormN_eq_eta_pow (N : ℕ) (τ : ℍ) :
    deltaFormN N τ = ModularForm.eta (τ : ℂ) ^ 24 := rfl

theorem deltaFormN_ne_zero (N : ℕ) (τ : ℍ) : deltaFormN N τ ≠ 0 := by
  rw [deltaFormN_eq_eta_pow]
  exact pow_ne_zero 24 (ModularForm.eta_ne_zero τ.im_pos)

theorem deltaNFormN_ne_zero (N : ℕ) [NeZero N] (τ : ℍ) : deltaNFormN N τ ≠ 0 := by
  rw [deltaNFormN_apply]
  exact pow_ne_zero 24 (ModularForm.eta_ne_zero (scaleGL N • τ).im_pos)

/-- Integral `q`-expansion `q · ∏(1 − qⁿ)²⁴` of `Δ(z)`. -/
def deltaZ : ℤ⟦X⟧ := PowerSeries.X * PowerSeries.pentagonalSeries ℤ ^ 24

/-- Integral `q`-expansion `q^N · ∏(1 − q^{Nn})²⁴` of `Δ(Nz)`. -/
def deltaNZ (N : ℕ) [NeZero N] : ℤ⟦X⟧ :=
  PowerSeries.X ^ N * PowerSeries.expand N (NeZero.ne N) (PowerSeries.pentagonalSeries ℤ) ^ 24

theorem map_deltaZ (N : ℕ) :
    PowerSeries.map (Int.castRingHom ℂ) deltaZ = qExpansion 1 (deltaFormN N) := by
  have hrep : TauTrack.Rep deltaZ (fun q ↦ q * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 24) :=
    TauTrack.Rep.var.mul (TauTrack.Rep.euler.pow (by norm_num : (24 : ℕ) ≠ 0))
  have hprod : ∀ τ : ℍ, deltaFormN N τ = Function.Periodic.qParam 1 (τ : ℂ) *
      (∏' n : ℕ, (1 - Function.Periodic.qParam 1 (τ : ℂ) ^ (n + 1))) ^ 24 := fun τ ↦ by
    rw [deltaFormN_apply, TauCeti.ModularForm.discriminant_eq_qParam_mul_tprod_pow]
  ext n
  rw [PowerSeries.coeff_map]
  refine UpperHalfPlane.qExpansion_coeff_unique (f := deltaFormN N)
    (c := fun k ↦ (deltaZ.coeff k : ℂ)) zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero (deltaFormN N) zero_lt_one
      (TauCeti.one_mem_strictPeriods_Gamma0_map N)) (fun τ ↦ ?_) n
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one zero_lt_one τ.im_pos
  obtain ⟨hs, he⟩ := hrep _ hq
  beta_reduce at he
  rw [hprod, ← he]
  simpa only [smul_eq_mul] using hs.of_norm.hasSum

theorem map_deltaNZ (N : ℕ) [NeZero N] :
    PowerSeries.map (Int.castRingHom ℂ) (deltaNZ N) = qExpansion 1 (deltaNFormN N) := by
  have hqΔ : qExpansion 1 (CuspForm.toModularFormₗ CuspForm.discriminant) =
      PowerSeries.map (Int.castRingHom ℂ) deltaZ := by
    have hcoe : (⇑(CuspForm.toModularFormₗ CuspForm.discriminant) : ℍ → ℂ) = (deltaFormN N : ℍ → ℂ) := rfl
    rw [congrArg (qExpansion 1) hcoe]
    exact (map_deltaZ N).symm
  have hexp : PowerSeries.expand N (NeZero.ne N) deltaZ = deltaNZ N := by
    rw [deltaZ, deltaNZ, map_mul, map_pow, PowerSeries.expand_X]
  rw [deltaNFormN, TauCeti.ModularForm.qExpansion_levelRaise one_mem_strictPeriods_SL',
    hqΔ, ← PowerSeries.map_expand, hexp]

/-! ## Modular-form powers and `q`-expansion linearity on `Γ₀(N)` -/

/-- Modular-form powers `f^n ∈ M_{nk}(Γ₀(N))`. -/
def mfPowN {N : ℕ} {k : ℤ} (f : ModularForm (DeltaFormN.Γ0N N) k) : (n : ℕ) → ModularForm (DeltaFormN.Γ0N N) (n * k)
  | 0 => ModularForm.mcast (by simp) (1 : ModularForm (DeltaFormN.Γ0N N) 0)
  | n + 1 => ModularForm.mcast (by push_cast; ring) ((mfPowN f n).mul f)

@[simp] theorem mfPowN_apply {N : ℕ} {k : ℤ} (f : ModularForm (DeltaFormN.Γ0N N) k) (n : ℕ) (τ : ℍ) :
    mfPowN f n τ = f τ ^ n := by
  induction n with
  | zero =>
    rw [mfPowN, ModularForm.mcast_apply, pow_zero]
    rfl
  | succ n ih =>
    rw [mfPowN, ModularForm.mcast_apply]
    change mfPowN f n τ * f τ = f τ ^ (n + 1)
    rw [ih, pow_succ]

theorem qExpansion_mfPowN {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (DeltaFormN.Γ0N N) k) (n : ℕ) :
    qExpansion 1 (mfPowN f n) = (qExpansion 1 f) ^ n := by
  induction n with
  | zero =>
    rw [mfPowN, ModularForm.qExpansion_mcast, pow_zero]
    ext m
    have h1 := UpperHalfPlane.qExpansion_coeff_unique (f := (1 : ModularForm (DeltaFormN.Γ0N N) 0))
      (c := fun m ↦ if m = 0 then (1 : ℂ) else 0) zero_lt_one
      (ModularFormClass.analyticAt_cuspFunction_zero _ zero_lt_one
        (TauCeti.one_mem_strictPeriods_Gamma0_map N))
      (fun τ ↦ by
        have h : (fun m : ℕ ↦ (if m = 0 then (1 : ℂ) else 0) •
            Function.Periodic.qParam 1 (τ : ℂ) ^ m) = fun m ↦ if m = 0 then 1 else 0 := by
          funext m; split_ifs with h0 <;> simp [h0]
        rw [h]; exact hasSum_ite_eq 0 (1 : ℂ)) m
    rw [← h1, coeff_one]
  | succ n ih =>
    rw [mfPowN, ModularForm.qExpansion_mcast, qExpansion_mul', ih, pow_succ]

theorem qExpansion_addN {N : ℕ} [NeZero N] {k : ℤ} (f g : ModularForm (DeltaFormN.Γ0N N) k) :
    qExpansion 1 ⇑(f + g) = qExpansion 1 f + qExpansion 1 g := by
  rw [qExpansion_eq_qExpansionAt (f + g), map_add, ← qExpansion_eq_qExpansionAt,
    ← qExpansion_eq_qExpansionAt]

theorem qExpansion_subN {N : ℕ} [NeZero N] {k : ℤ} (f g : ModularForm (DeltaFormN.Γ0N N) k) :
    qExpansion 1 ⇑(f - g) = qExpansion 1 f - qExpansion 1 g := by
  rw [qExpansion_eq_qExpansionAt (f - g), map_sub, ← qExpansion_eq_qExpansionAt,
    ← qExpansion_eq_qExpansionAt]

theorem qExpansion_smulN {N : ℕ} [NeZero N] {k : ℤ} (c : ℂ) (f : ModularForm (DeltaFormN.Γ0N N) k) :
    qExpansion 1 ⇑(c • f) = C c * qExpansion 1 f := by
  rw [qExpansion_eq_qExpansionAt (c • f), map_smul, ← qExpansion_eq_qExpansionAt, smul_eq_C_mul]

/-! ## Truncation, expansion, and pure-Kronecker certificates -/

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

/-- `AgreeTo K (expand p A) (zT lExp)` when `lExp` places `l[k]` at index `p * k` and `0` elsewhere. -/
theorem agreeTo_expand_zT {p K : ℕ} (hp : p ≠ 0) {A : ℤ⟦X⟧} {l lExp : List ℤ}
    (hA : AgreeTo (K / p) A (zT l))
    (hl : ∀ n ≤ K, lExp.getD n 0 = if p ∣ n then l.getD (n / p) 0 else 0) :
    AgreeTo K (PowerSeries.expand p hp A) (zT lExp) := by
  intro n hn
  rw [zT, hl n hn]
  by_cases hd : p ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have hk : k ≤ K / p := by
      have hp0 : 0 < p := Nat.pos_of_ne_zero hp
      exact (Nat.le_div_iff_mul_le hp0).mpr (by simpa [mul_comm] using hn)
    have hdiv : p * k / p = k := Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp)
    simp only [dvd_mul_right, ↓reduceIte, hdiv, PowerSeries.coeff_expand_mul p hp A k, hA k hk, zT]
  · simp only [hd, ↓reduceIte, PowerSeries.coeff_expand_of_not_dvd p hp A hd]

/-- Certificate for `X ^ v` using `powModP (B ^ (K + 1)) B v` (valid for ALL `v : ℕ`). -/
theorem cert_X_pow_pure (B : ℤ) (K v : ℕ) :
    Cert B K (PowerSeries.X ^ v) (powModP (B ^ (K + 1)) B v) 1 := by
  have hX : Cert B K (PowerSeries.X : ℤ⟦X⟧) B 1 := by
    by_cases hK : K = 0
    · subst hK
      refine ⟨?_, ?_⟩
      · simp only [ev, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
          coeff_zero_X, pow_one]
        exact (Int.modEq_zero_iff_dvd.mpr dvd_rfl).symm
      · simp [nu]
    · refine ⟨?_, ?_⟩
      · rw [ev, Finset.sum_eq_single 1]
        · simp
        · intro b _ hb; simp [PowerSeries.coeff_X, hb]
        · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
      · rw [nu, Finset.sum_eq_single 1]
        · simp
        · intro b _ hb; simp [PowerSeries.coeff_X, hb]
        · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  simpa using cert_pow_modP hX v

/-- Certificate for `deltaZ = X * pentagonalSeries ℤ ^ 24`. -/
theorem cert_deltaZ_pure {B : ℤ} {K : ℕ} {eP mP : ℤ}
    (hP : Cert B K (PowerSeries.pentagonalSeries ℤ) eP mP) :
    Cert B K deltaZ
      (mulModP (B ^ (K + 1)) (powModP (B ^ (K + 1)) B 1) (powModP (B ^ (K + 1)) eP 24))
      (1 * mP ^ 24) := by
  have h1 : deltaZ = PowerSeries.X ^ 1 * PowerSeries.pentagonalSeries ℤ ^ 24 := by
    simp [deltaZ]
  rw [h1]
  exact cert_mul_modP (cert_X_pow_pure B K 1) (cert_pow_modP hP 24)

/-- Certificate for `deltaNZ N = X ^ N * expand N (pentagonalSeries ℤ) ^ 24`. -/
theorem cert_deltaNZ_pure {N : ℕ} [NeZero N] {B : ℤ} {K : ℕ} {ePN mPN : ℤ}
    (hPN : Cert B K (PowerSeries.expand N (NeZero.ne N) (PowerSeries.pentagonalSeries ℤ)) ePN mPN) :
    Cert B K (deltaNZ N)
      (mulModP (B ^ (K + 1)) (powModP (B ^ (K + 1)) B N) (powModP (B ^ (K + 1)) ePN 24))
      (1 * mPN ^ 24) :=
  cert_mul_modP (cert_X_pow_pure B K N) (cert_pow_modP hPN 24)

/-- Certificate for `etaTwoZ N a b v`. -/
theorem cert_etaTwoZ_pure {N : ℕ} [NeZero N] {B : ℤ} {K : ℕ} (a b v : ℕ)
    {eP mP ePN mPN : ℤ}
    (hP : Cert B K (PowerSeries.pentagonalSeries ℤ) eP mP)
    (hPN : Cert B K (PowerSeries.expand N (NeZero.ne N) (PowerSeries.pentagonalSeries ℤ)) ePN mPN) :
    Cert B K (etaTwoZ N a b v)
      (mulModP (B ^ (K + 1)) (powModP (B ^ (K + 1)) B v)
        (mulModP (B ^ (K + 1)) (powModP (B ^ (K + 1)) eP a) (powModP (B ^ (K + 1)) ePN b)))
      (1 * (mP ^ a * mPN ^ b)) :=
  cert_mul_modP (cert_X_pow_pure B K v)
    (cert_mul_modP (cert_pow_modP hP a) (cert_pow_modP hPN b))

end TauTrack.HeegnerDenom.DeltaFormN
