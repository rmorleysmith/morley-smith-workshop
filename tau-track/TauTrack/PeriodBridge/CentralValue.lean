/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.PeriodBridge.Basic

/-!
# `L(E, 1)/Ω` from a period bridge with Fricke sign `−1`, at any level

Let `B : PeriodBridge N W` with a Fricke relation `F : B.FrickeRelation (−1)`, and let
`m = ord(T₀)` be the order of the image of the cusp `0`. By `FrickeRelation.expCurve_L_one`,
`exp_W(L(f, 1)) = T₀`. So `m·L(f, 1)` is a real period of `W`, and no smaller multiple of `L(f, 1)`
is a period.

## Main results

* `FrickeRelation.exists_int_mul_L_one_eq`: **`m·L(f, 1) = k·ω` with `k ∈ ℤ` prime to `m`**, for
  `ω` the least positive real period of `Λ_W` (`S51.IsRealPeriod`). No hypothesis on `W`.
* `FrickeRelation.exists_mul_L_one_eq_mul_minimalRealPeriod`: for a global minimal model with
  `Δ < 0` and `L(f, 1) > 0`, **`m·L(f, 1) = k·Ω` with `0 < k` prime to `m`**, `Ω` TauCeti's
  `minimalRealPeriod`. The statement of `GenusOneBSD.exists_mul_L_one_eq_mul_minimalRealPeriod`,
  with the genus-one data replaced by a period bridge.
* `FrickeRelation.exists_int_two_mul_mul_L_one_eq_mul_minimalRealPeriod`: for `Δ > 0`
  (two real components, `Ω = 2ω`), `2m·L(f, 1) = k·Ω` with `k` prime to `m`.
* `FrickeRelation.L_one_eq_minimalRealPeriod_div_of_lt`: **a crude bound fixes `k = 1`**:
  if `m·L(f, 1) < r·Ω` and every `k > 1` prime to `m` is at least `r`, then `L(f, 1) = Ω/m`
  (`Δ < 0`).
* `FrickeRelation.mul_L_one_eq_of_bounds`, `FrickeRelation.two_mul_mul_L_one_eq_of_bounds`: the
  same with two-sided bounds and any target `k₀`, for any sign of `Δ`.
* `eqOn_L`, `exists_isContinuationOn_univ`, `FrickeRelation.continuation_one_eq_of_lt`,
  `FrickeRelation.birchSwinnertonDyer_iff_of_rank_zero`: the statements for `L(W, s)`.

Classical source: B. Birch and H. P. F. Swinnerton-Dyer, *Notes on elliptic curves II*, J. reine
angew. Math. 218 (1965); B. Mazur and H. P. F. Swinnerton-Dyer, Invent. Math. 25 (1974), §2
(recalled): `L(E, 1)/Ω ∈ ℚ` through the image of the cusp `0`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Real Set CongruenceSubgroup Matrix.SpecialLinearGroup WeierstrassCurve
open TauCeti TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Instances TauTrack.EichlerFricke
open TauTrack.Szpiro.RealPeriod
open scoped MatrixGroups ModularForm

noncomputable section

namespace TauTrack.PeriodBridge

variable {N : ℕ} [NeZero N] {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-! ### Rational points in `W(ℂ)` -/

/-- `ratPointC W` as an additive homomorphism. -/
def ratPointCHom (W : WeierstrassCurve ℚ) :
    W.toAffine.Point →+ (W.baseChange ℂ).toAffine.Point :=
  letI := Classical.decEq ℂ
  AddMonoidHom.mk' (ratPointC W) (Affine.Point.mapAlong_add _ _)

omit [W.IsElliptic] in
theorem ratPointCHom_apply (T : W.toAffine.Point) : ratPointCHom W T = ratPointC W T := rfl

theorem ratPointCHom_injective (W : WeierstrassCurve ℚ) :
    Function.Injective (ratPointCHom W) := by
  classical
  intro P Q h
  change Affine.Point.mapAlong (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective P =
    Affine.Point.mapAlong (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective Q at h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hns =>
      change Affine.Point.mapAlong (algebraMap ℚ ℂ) _ 0 =
        Affine.Point.mapAlong (algebraMap ℚ ℂ) _ (.some x y hns) at h
      rw [Affine.Point.mapAlong_zero, Affine.Point.mapAlong_some] at h
      exact absurd h.symm (Affine.Point.some_ne_zero _)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change Affine.Point.mapAlong (algebraMap ℚ ℂ) _ (.some x₁ y₁ h₁) =
        Affine.Point.mapAlong (algebraMap ℚ ℂ) _ 0 at h
      rw [Affine.Point.mapAlong_some, Affine.Point.mapAlong_zero] at h
      exact absurd h (Affine.Point.some_ne_zero _)
    | some x₂ y₂ h₂ =>
      rw [Affine.Point.mapAlong_some, Affine.Point.mapAlong_some, Affine.Point.some.injEq] at h
      have hx : x₁ = x₂ := (algebraMap ℚ ℂ).injective h.1
      have hy : y₁ = y₂ := (algebraMap ℚ ℂ).injective h.2
      subst hx; subst hy; rfl

/-! ### The multiples of `L(f, 1)` in the period lattice -/

variable {B : PeriodBridge N W}

/-- `exp_W(n·L(f, 1)) = n • T₀`. -/
theorem FrickeRelation.expCurve_nsmul_L_one (F : B.FrickeRelation (-1)) (n : ℕ) :
    expCurve W (((n * (ModularForm.L two_pos B.f 1).re : ℝ) : ℂ)) = ratPointCHom W (n • F.T₀) := by
  have h1 : ((n * (ModularForm.L two_pos B.f 1).re : ℝ) : ℂ) =
      n • ModularForm.L two_pos B.f 1 := by
    rw [nsmul_eq_mul, F.L_one_eq_re]
    push_cast
    rfl
  rw [h1, map_nsmul, F.expCurve_L_one, map_nsmul, ratPointCHom_apply]

/-- **`n·L(f, 1)` is a period of `W` exactly when `n • T₀ = 0`.** -/
theorem FrickeRelation.mul_L_one_mem_iff (F : B.FrickeRelation (-1)) (n : ℕ) :
    ((n * (ModularForm.L two_pos B.f 1).re : ℝ) : ℂ) ∈ (W.baseChange ℂ).periodLattice ↔
      n • F.T₀ = 0 := by
  rw [← GenusOneBSD.expCurve_eq_zero_iff, F.expCurve_nsmul_L_one,
    ← map_zero (ratPointCHom W), (ratPointCHom_injective W).eq_iff]

/-- `m·L(f, 1) ∈ Λ_W` for `m = ord(T₀)`. -/
theorem FrickeRelation.addOrderOf_mul_L_one_mem (F : B.FrickeRelation (-1)) :
    (((addOrderOf F.T₀ : ℕ) * (ModularForm.L two_pos B.f 1).re : ℝ) : ℂ) ∈
      (W.baseChange ℂ).periodLattice :=
  (F.mul_L_one_mem_iff _).mpr (addOrderOf_nsmul_eq_zero F.T₀)

/-- **`m·L(f, 1) = k·ω` with `k` prime to `m = ord(T₀)`**, for `ω` the least positive real period
of `W`. -/
theorem FrickeRelation.exists_int_mul_L_one_eq (F : B.FrickeRelation (-1)) {ω : ℝ}
    (hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω) :
    ∃ k : ℤ, IsCoprime k (addOrderOf F.T₀ : ℤ) ∧
      (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re = k * ω := by
  set m := addOrderOf F.T₀
  set L := (ModularForm.L two_pos B.f 1).re
  have hm_pos : 0 < m := addOrderOf_pos_iff.mpr F.isOfFinAddOrder_T₀
  obtain ⟨hω_pos, hω_mem, hω_real⟩ := hω
  obtain ⟨n, hn⟩ := hω_real _ F.addOrderOf_mul_L_one_mem (Complex.ofReal_im _)
  have hn_real : (m : ℝ) * L = (n : ℝ) * ω := by exact_mod_cast hn
  refine ⟨n, ?_, hn_real⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  set g := Int.gcd n m
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hm_pos.ne')
  obtain ⟨m', hm'⟩ : g ∣ m := by
    have h := Int.gcd_dvd_right n (m : ℤ)
    exact Int.natCast_dvd_natCast.mp (by simpa [g] using h)
  obtain ⟨n', hn'⟩ : (g : ℤ) ∣ n := Int.gcd_dvd_left n m
  have hm'_pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h, mul_zero] at hm'; omega
    · exact h
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hdiv : (m' : ℝ) * L = (n' : ℝ) * ω := by
    apply mul_left_cancel₀ hgR
    calc (g : ℝ) * ((m' : ℝ) * L) = (m : ℝ) * L := by rw [hm']; push_cast; ring
      _ = (n : ℝ) * ω := hn_real
      _ = (g : ℝ) * ((n' : ℝ) * ω) := by rw [hn']; push_cast; ring
  have hmem : ((m' * L : ℝ) : ℂ) ∈ (W.baseChange ℂ).periodLattice := by
    have hcast : ((m' * L : ℝ) : ℂ) = n' • (ω : ℂ) := by
      rw [hdiv, zsmul_eq_mul]; push_cast; rfl
    rw [hcast]
    exact (W.baseChange ℂ).periodLattice.toAddSubgroup.zsmul_mem hω_mem n'
  have hmdvd : m ∣ m' := addOrderOf_dvd_of_nsmul_eq_zero ((F.mul_L_one_mem_iff m').mp hmem)
  have hmle : m ≤ m' := Nat.le_of_dvd hm'_pos hmdvd
  rw [hm'] at hmle
  have hg1 : g ≤ 1 := by nlinarith
  omega

/-! ### The real period `Ω` of a global minimal model -/

/-- **`Δ < 0`: `m·L(f, 1) = k·Ω` with `k ∈ ℤ` prime to `m`.** -/
theorem FrickeRelation.exists_int_mul_L_one_eq_mul_minimalRealPeriod
    (F : B.FrickeRelation (-1)) (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0) :
    ∃ k : ℤ, IsCoprime k (addOrderOf F.T₀ : ℤ) ∧
      (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re = k * W.minimalRealPeriod := by
  obtain ⟨ω, hω⟩ := exists_isRealPeriod_periodLattice W
  have hΩ : W.minimalRealPeriod = ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq W hΔ hω.1 hω.2.1 hω.2.2
  rw [hΩ]
  exact F.exists_int_mul_L_one_eq hω

/-- **`Δ > 0`: `2m·L(f, 1) = k·Ω` with `k ∈ ℤ` prime to `m`** (two real components, `Ω = 2ω`). -/
theorem FrickeRelation.exists_int_two_mul_mul_L_one_eq_mul_minimalRealPeriod
    (F : B.FrickeRelation (-1)) (hmin : W.IsGlobalMinimal ℤ) (hΔ : 0 < W.Δ) :
    ∃ k : ℤ, IsCoprime k (addOrderOf F.T₀ : ℤ) ∧
      2 * (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re = k * W.minimalRealPeriod := by
  obtain ⟨ω, hω⟩ := exists_isRealPeriod_periodLattice W
  have hΩ : W.minimalRealPeriod = 2 * ω := by
    rw [hmin.minimalRealPeriod_eq]
    exact realPeriod_baseChange_eq_two_mul W hΔ hω.1 hω.2.1 hω.2.2
  obtain ⟨k, hk, hk_eq⟩ := F.exists_int_mul_L_one_eq hω
  refine ⟨k, hk, ?_⟩
  rw [hΩ, mul_assoc, hk_eq]
  ring

/-- **`L(f, 1)/Ω` for a global minimal model with `Δ < 0`**: if `L(f, 1) > 0`, then
`m·L(f, 1) = k·Ω` with `0 < k` prime to `m = ord(T₀)`. -/
theorem FrickeRelation.exists_mul_L_one_eq_mul_minimalRealPeriod (F : B.FrickeRelation (-1))
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0) (hpos : 0 < (ModularForm.L two_pos B.f 1).re) :
    ∃ k : ℕ, 0 < k ∧ Nat.Coprime k (addOrderOf F.T₀) ∧
      (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re = k * W.minimalRealPeriod := by
  obtain ⟨k, hk, hk_eq⟩ := F.exists_int_mul_L_one_eq_mul_minimalRealPeriod hmin hΔ
  have hm_pos : 0 < addOrderOf F.T₀ := addOrderOf_pos_iff.mpr F.isOfFinAddOrder_T₀
  have hΩ_pos : 0 < W.minimalRealPeriod := W.minimalRealPeriod_pos
  have hk_pos : 0 < k := by
    have h1 : (0 : ℝ) < (k : ℝ) * W.minimalRealPeriod := by
      rw [← hk_eq]
      exact mul_pos (by exact_mod_cast hm_pos) hpos
    exact_mod_cast (pos_of_mul_pos_left h1 hΩ_pos.le)
  refine ⟨k.toNat, by omega, ?_, ?_⟩
  · have hk' : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
    rw [← hk', Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at hk
    exact hk
  · rw [hk_eq]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hk_pos.le).symm

/-- **Exact central value from a crude bound** (`Δ < 0`): if `L(f, 1) > 0`, `m·L(f, 1) < r·Ω`, and
every `k > 1` prime to `m` satisfies `r ≤ k`, then `L(f, 1) = Ω/m`. -/
theorem FrickeRelation.L_one_eq_minimalRealPeriod_div_of_lt (F : B.FrickeRelation (-1))
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0) (hpos : 0 < (ModularForm.L two_pos B.f 1).re)
    {m r : ℕ} (hm : addOrderOf F.T₀ = m) (hr : ∀ k : ℕ, 1 < k → Nat.Coprime k m → r ≤ k)
    (hlt : (m : ℝ) * (ModularForm.L two_pos B.f 1).re < r * W.minimalRealPeriod) :
    ModularForm.L two_pos B.f 1 = ((W.minimalRealPeriod / m : ℝ) : ℂ) := by
  obtain ⟨k, hk_pos, hcop_km, hk_eq⟩ := F.exists_mul_L_one_eq_mul_minimalRealPeriod hmin hΔ hpos
  rw [hm] at hcop_km hk_eq
  have hm_pos : 0 < m := by rw [← hm]; exact addOrderOf_pos_iff.mpr F.isOfFinAddOrder_T₀
  have hΩ_pos : 0 < W.minimalRealPeriod := W.minimalRealPeriod_pos
  have hkr : k < r := by
    have h1 : (k : ℝ) * W.minimalRealPeriod < r * W.minimalRealPeriod := by rwa [← hk_eq]
    exact_mod_cast lt_of_mul_lt_mul_right h1 hΩ_pos.le
  have hk1 : k = 1 := by
    by_contra hk_ne
    exact absurd (hr k (by omega) hcop_km) (by omega)
  rw [hk1, Nat.cast_one, one_mul] at hk_eq
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hLre : (ModularForm.L two_pos B.f 1).re = W.minimalRealPeriod / m :=
    eq_div_of_mul_eq hmR (by rw [mul_comm]; exact hk_eq)
  rw [F.L_one_eq_re, hLre]

/-- **Two-sided bounds fix `k`**: if `a·ω < m·L(f, 1) < b·ω` and `k₀` is the only integer prime to
`m` strictly between `a` and `b`, then `m·L(f, 1) = k₀·ω`. -/
theorem FrickeRelation.mul_L_one_eq_of_bounds (F : B.FrickeRelation (-1)) {ω : ℝ}
    (hω : S51.IsRealPeriod (W.baseChange ℂ).periodLattice.toAddSubgroup ω) {a b : ℝ} {k₀ : ℤ}
    (hlo : a * ω < (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re)
    (hhi : (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re < b * ω)
    (huniq : ∀ k : ℤ, IsCoprime k (addOrderOf F.T₀ : ℤ) → a < k → (k : ℝ) < b → k = k₀) :
    (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re = k₀ * ω := by
  obtain ⟨k, hk, hk_eq⟩ := F.exists_int_mul_L_one_eq hω
  rw [hk_eq] at hlo hhi ⊢
  rw [huniq k hk (lt_of_mul_lt_mul_right hlo hω.1.le) (lt_of_mul_lt_mul_right hhi hω.1.le)]

/-- **Two-sided bounds fix `k` when `Δ > 0`**: if `a·Ω < 2m·L(f, 1) < b·Ω` and `k₀` is the only
integer prime to `m` strictly between `a` and `b`, then `2m·L(f, 1) = k₀·Ω`. -/
theorem FrickeRelation.two_mul_mul_L_one_eq_of_bounds (F : B.FrickeRelation (-1))
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : 0 < W.Δ) {a b : ℝ} {k₀ : ℤ}
    (hlo : a * W.minimalRealPeriod < 2 * (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re)
    (hhi : 2 * (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re < b * W.minimalRealPeriod)
    (huniq : ∀ k : ℤ, IsCoprime k (addOrderOf F.T₀ : ℤ) → a < k → (k : ℝ) < b → k = k₀) :
    2 * (addOrderOf F.T₀ : ℝ) * (ModularForm.L two_pos B.f 1).re = k₀ * W.minimalRealPeriod := by
  obtain ⟨k, hk, hk_eq⟩ := F.exists_int_two_mul_mul_L_one_eq_mul_minimalRealPeriod hmin hΔ
  have hΩ := W.minimalRealPeriod_pos
  rw [hk_eq] at hlo hhi ⊢
  rw [huniq k hk (lt_of_mul_lt_mul_right hlo hΩ.le) (lt_of_mul_lt_mul_right hhi hΩ.le)]

/-! ### The `L`-function of `W` -/

variable (B) in
/-- **Every continuation of `L(W, s)` agrees with `L(f, s)` on its domain.** -/
theorem eqOn_L {F : ℂ → ℂ} {U : Set ℂ} (hF : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos B.f) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos B.f) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos B.f (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  rw [show ModularForm.L two_pos B.f s =
      LSeries (fun m ↦ (qExpansion 1 B.f).coeff m) s from by simpa using hL.symm]
  congr 1
  funext m
  exact (B.coeff_eq m).symm

/-- **`L(W, s)` has a continuation to all of `ℂ`.** -/
theorem exists_isContinuationOn_univ (B : PeriodBridge N W) :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ W.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff B.f
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
  have ha : (fun n ↦ (qExpansion 1 B.f).coeff n) = ((↑) ∘ W.LFunction : ℕ → ℂ) := by
    funext n
    exact (B.coeff_eq n).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **`L(W, 1) = Ω/m`** for every continuation of `L(W, s)`, under the hypotheses of
`L_one_eq_minimalRealPeriod_div_of_lt`. -/
theorem FrickeRelation.continuation_one_eq_of_lt (F : B.FrickeRelation (-1))
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0) (hpos : 0 < (ModularForm.L two_pos B.f 1).re)
    {m r : ℕ} (hm : addOrderOf F.T₀ = m) (hr : ∀ k : ℕ, 1 < k → Nat.Coprime k m → r ≤ k)
    (hlt : (m : ℝ) * (ModularForm.L two_pos B.f 1).re < r * W.minimalRealPeriod)
    ⦃G : ℂ → ℂ⦄ ⦃U : Set ℂ⦄ (hG : LSeries.IsContinuationOn ((↑) ∘ W.LFunction) G U)
    (h₁ : (1 : ℂ) ∈ U) :
    G 1 = ((W.minimalRealPeriod / m : ℝ) : ℂ) := by
  rw [B.eqOn_L hG h₁, F.L_one_eq_minimalRealPeriod_div_of_lt hmin hΔ hpos hm hr hlt]

/-- **The Birch–Swinnerton-Dyer statement in rank 0 reduces to `#Ш = 1`**: under the hypotheses of
`L_one_eq_minimalRealPeriod_div_of_lt`, with `rank W(ℚ) = 0` and `#W(ℚ)_tors = ∏ c_v = m`. -/
theorem FrickeRelation.birchSwinnertonDyer_iff_of_rank_zero (F : B.FrickeRelation (-1))
    (hmin : W.IsGlobalMinimal ℤ) (hΔ : W.Δ < 0) (hpos : 0 < (ModularForm.L two_pos B.f 1).re)
    {m r : ℕ} (hm : addOrderOf F.T₀ = m) (hr : ∀ k : ℕ, 1 < k → Nat.Coprime k m → r ≤ k)
    (hlt : (m : ℝ) * (ModularForm.L two_pos B.f 1).re < r * W.minimalRealPeriod)
    (hrank : Module.finrank ℤ W.toAffine.Point = 0)
    (htors : Nat.card (AddCommGroup.torsion W.toAffine.Point) = m)
    (htam : W.tamagawaProduct (R := ℤ) = m) :
    W.BirchSwinnertonDyer ↔ (Finite W.sha → Nat.card W.sha = 1) := by
  have hm_pos : 0 < m := by rw [← hm]; exact addOrderOf_pos_iff.mpr F.isOfFinAddOrder_T₀
  exact GenusOneBSD.birchSwinnertonDyer_iff_of_rank_zero W hm_pos hrank htors htam
    (B.exists_isContinuationOn_univ) (F.continuation_one_eq_of_lt hmin hΔ hpos hm hr hlt)

end TauTrack.PeriodBridge
