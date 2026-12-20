/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankThree.Fricke
public import TauTrack.RankThree.ThirdDeriv
public import TauCeti.Analysis.Analytic.Reflection
public import TauCeti.NumberTheory.NumberField.Quadratic.DecompositionLaw

/-!
# Parity in quadratic twist families: the sign of `f ⊗ χ_D` is `w(f)·χ_D(−N)`

Let `Γ` be an arithmetic subgroup, `F ∈ S₂(Γ)` and `N ≥ 1`. Say that `F` *has root number `ε` at
level `N`* (`HasRootNumber F N ε`) if

  `F(−1/(Nz)) = −ε N z² F(z)`,

i.e. `F ∣₂ W_N = −ε F` for the normalised Fricke involution. With `ψ(t) = F(it/√N)` and
`Λ_N(s) = ∫₀^∞ t^{s−1} ψ(t) dt` (TauCeti's `frickeCompletedL F N`) this file proves, for
`ε = ±1`:

* `frickeCompletedL_two_sub`: **Hecke's functional equation `Λ_N(2 − s) = ε Λ_N(s)`**, by the
  Mellin changes of variables `t ↦ 1/t` and `t^{−2}` (`RankThree.frickeCompletedL_two_sub` is the
  case `ε = −1`).
* `iteratedDeriv_frickeCompletedL_one_eq_zero`: **`Λ_N^{(j)}(1) = 0` whenever `(−1)^j ≠ ε`**.
* `neg_one_pow_analyticOrderNatAt_L`: **`(−1)^{ord_{s=1} L(F, s)} = ε`** when the order is finite
  (TauCeti's reflection lemma `AnalyticAt.neg_one_pow_analyticOrderNatAt_eq_of_reflection`).
* `le_analyticOrderAt_L_succ`: if `ord_{s=1} L(F, s) ≥ m` and `(−1)^m ≠ ε`, then the order is at
  least `m + 1`: **the root number fixes the order modulo 2, and a vanishing of the right parity
  raises it by two**.

For the twists, with `f ∈ S₂(Γ₀(N))` of root number `w` and `D` a fundamental discriminant prime
to `N`:

* `twistChiD_hasRootNumber`: **Birch's lemma: `f ⊗ χ_D` has root number `w·χ_D(−N)` at level
  `N D²`** (`CentralValue32.FrickeLevel.twistForm_fricke_apply`).
* `parityBit`: `π_D = [χ_D(N) = 1]`. For `D < 0` and `N` prime to `D`,
  `χ_D(−N) = (−1)^{π_D}` (`chi_neg_eq_neg_one_pow_parityBit`), and for `N` prime,
  `π_D = 0` exactly when `N` is inert in `ℚ(√D)` (`parityBit_eq_zero_iff_isPrime`, TauCeti's
  decomposition law), so `π_D = [N splits in ℚ(√D)]`.
* `twist_hasRootNumber_parity`, `neg_one_pow_analyticOrderNatAt_twist`,
  `analyticOrderNatAt_twist_mod_two`: **for `w = +1` and `D < 0`, the root number of `f ⊗ χ_D`
  is `(−1)^{π_D}` and `ord_{s=1} L(f ⊗ χ_D, s) ≡ π_D (mod 2)`**.
* `L_twist_one_eq_zero_of_parityBit`, `odd_analyticOrderNatAt_twist_of_split`,
  `even_analyticOrderNatAt_twist_of_inert`: **`N` split ⇒ `L(f ⊗ χ_D, 1) = 0` and the order is
  odd; `N` inert ⇒ the order is even**.
* `two_le_analyticOrderAt_twist_of_inert`, `three_le_analyticOrderAt_twist_of_split`: **inert and
  `L(f ⊗ χ_D, 1) = 0` ⇒ order `≥ 2`; split and `L′(f ⊗ χ_D, 1) = 0` ⇒ order `≥ 3`**.

The twisting lemma is B. Birch's (*Elliptic curves and modular functions*, Symp. Math. 4 (1970));
the sign `χ_D(−N)` is that of Gross–Zagier, Invent. Math. 84 (1986), §IV; the functional equation
is Hecke's.
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic ModularForm CongruenceSubgroup
  Matrix.SpecialLinearGroup
open MeasureTheory Set Filter Topology
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD qExpansion_twistChiD_coeff)
open TauTrack.TwistFamily.DerivSeries (psi lvl frickeCompletedL_eq_mellin)

noncomputable section

namespace TauTrack.RankLadder

/-! ### 1. Root numbers and the functional equation -/

section RootNumber

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {F : CuspForm Γ 2} {N : ℕ} [NeZero N] {ε : ℂ}

/-- **`F` has root number `ε` at level `N`**: `F(−1/(Nz)) = −ε N z² F(z)`, i.e. `F ∣₂ W_N = −ε F`
for the normalised Fricke involution. -/
def HasRootNumber (F : CuspForm Γ 2) (N : ℕ) [NeZero N] (ε : ℂ) : Prop :=
  ∀ z : ℍ, F (frickeGL ℝ N • z) = -(ε * N) * (z : ℂ) ^ 2 * F z

/-- Root number `+1` is the corpus's `F(−1/(Nz)) = −N z² F(z)`. -/
theorem hasRootNumber_one_iff :
    HasRootNumber F N 1 ↔ ∀ z : ℍ, F (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * F z := by
  simp only [HasRootNumber, one_mul]

/-- Root number `−1` is the corpus's `F(−1/(Nz)) = N z² F(z)`. -/
theorem hasRootNumber_neg_one_iff :
    HasRootNumber F N (-1) ↔ ∀ z : ℍ, F (frickeGL ℝ N • z) = (N : ℂ) * (z : ℂ) ^ 2 * F z := by
  simp only [HasRootNumber, neg_one_mul, neg_neg]

/-- **`ψ(1/t) = ε t² ψ(t)`** for `t > 0` (`SecondDeriv.psi_inv`, `DerivSeries.psi_inv`). -/
theorem psi_inv (h : HasRootNumber F N ε) (hε : ε = 1 ∨ ε = -1) {t : ℝ} (ht : 0 < t) :
    psi F N t⁻¹ = ε * (t : ℂ) ^ 2 * psi F N t := by
  rcases hε with rfl | rfl
  · rw [one_mul]
    exact TauTrack.RankTwoTwist.SecondDeriv.psi_inv (hasRootNumber_one_iff.1 h) ht
  · rw [TauTrack.TwistFamily.DerivSeries.psi_inv (hasRootNumber_neg_one_iff.1 h) ht]
    ring

/-- **Hecke's functional equation**: `Λ_N(2 − s) = ε Λ_N(s)` for every `s`. -/
theorem frickeCompletedL_two_sub (h : HasRootNumber F N ε) (hε : ε = 1 ∨ ε = -1) (s : ℂ) :
    CuspForm.frickeCompletedL F (lvl N) (2 - s) = ε * CuspForm.frickeCompletedL F (lvl N) s := by
  rw [frickeCompletedL_eq_mellin]
  have hcongr : mellin (psi F N) (2 - s) =
      mellin (fun t ↦ ε • ((t : ℂ) ^ (-(2 : ℂ)) • psi F N t⁻¹)) (2 - s) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have h' := psi_inv h hε (inv_pos.2 ht0)
    rw [inv_inv] at h'
    have hp : (t : ℂ) ^ (-(2 : ℂ)) = ((t : ℂ) ^ 2)⁻¹ := by
      rw [Complex.cpow_neg, Complex.cpow_two]
    simp only
    rw [h', hp]
    simp only [smul_eq_mul]
    push_cast
    ring
  rw [hcongr, mellin_const_smul, mellin_cpow_smul, show 2 - s + -(2 : ℂ) = -s by ring,
    mellin_comp_inv, neg_neg, smul_eq_mul]

/-- **The odd-or-even derivatives vanish**: `Λ_N^{(j)}(1) = 0` whenever `(−1)^j ≠ ε`. -/
theorem iteratedDeriv_frickeCompletedL_one_eq_zero (h : HasRootNumber F N ε)
    (hε : ε = 1 ∨ ε = -1) {j : ℕ} (hj : (-1 : ℂ) ^ j ≠ ε) :
    iteratedDeriv j (CuspForm.frickeCompletedL F (lvl N)) 1 = 0 := by
  have hfe : (fun z ↦ CuspForm.frickeCompletedL F (lvl N) (2 - z)) =
      fun z ↦ ε • CuspForm.frickeCompletedL F (lvl N) z :=
    funext fun z ↦ by rw [smul_eq_mul]; exact frickeCompletedL_two_sub h hε z
  have h1 := congrFun (congrArg (iteratedDeriv j) hfe) 1
  rw [iteratedDeriv_comp_const_sub, iteratedDeriv_fun_const_smul_field] at h1
  simp only [smul_eq_mul] at h1
  rw [show (2 : ℂ) - 1 = 1 by norm_num] at h1
  have h2 : ((-1 : ℂ) ^ j - ε) * iteratedDeriv j (CuspForm.frickeCompletedL F (lvl N)) 1 = 0 := by
    rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hj)

variable [Γ.IsArithmetic]

/-- The order of `Λ_N` at `1` is that of `L(F, s)`. -/
theorem analyticOrderAt_frickeCompletedL_one :
    analyticOrderAt (CuspForm.frickeCompletedL F (lvl N)) 1 =
      analyticOrderAt (ModularForm.L two_pos F) 1 :=
  CuspForm.analyticOrderAt_frickeCompletedL_eq_L F (lvl N) two_pos (by norm_num)

/-- **The root number is `(−1)` to the order of vanishing**: `(−1)^{ord_{s=1} L(F, s)} = ε`. -/
theorem neg_one_pow_analyticOrderNatAt_L (h : HasRootNumber F N ε) (hε : ε = 1 ∨ ε = -1)
    (hfin : analyticOrderAt (ModularForm.L two_pos F) 1 ≠ ⊤) :
    (-1 : ℂ) ^ analyticOrderNatAt (ModularForm.L two_pos F) 1 = ε := by
  have hA := (CuspForm.differentiable_frickeCompletedL F (lvl N)).analyticAt (1 : ℂ)
  have hfin' : analyticOrderAt (CuspForm.frickeCompletedL F (lvl N)) 1 ≠ ⊤ := by
    rwa [analyticOrderAt_frickeCompletedL_one]
  have h' := hA.neg_one_pow_analyticOrderNatAt_eq_of_reflection (ε := ε) hfin'
    (Filter.Eventually.of_forall fun s ↦ by
      simp only [smul_eq_mul]
      rw [show (2 : ℂ) * 1 - s = 2 - s by ring]
      exact frickeCompletedL_two_sub h hε s)
  simpa only [analyticOrderNatAt, analyticOrderAt_frickeCompletedL_one] using h'

/-- `ord_{s=1} L(F, s) ≥ m` is the vanishing of `Λ_N^{(i)}(1)` for `i < m`. -/
theorem natCast_le_analyticOrderAt_L_iff {m : ℕ} :
    (m : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1 ↔
      ∀ i < m, iteratedDeriv i (CuspForm.frickeCompletedL F (lvl N)) 1 = 0 := by
  rw [← analyticOrderAt_frickeCompletedL_one (N := N),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    ((CuspForm.differentiable_frickeCompletedL F (lvl N)).analyticAt (1 : ℂ))]

/-- `ord_{s=1} L(F, s) ≥ m` is the vanishing of `L^{(i)}(F, 1)` for `i < m`. -/
theorem natCast_le_analyticOrderAt_L_iff' {m : ℕ} :
    (m : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1 ↔
      ∀ i < m, iteratedDeriv i (ModularForm.L two_pos F) 1 = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    ((CuspForm.differentiable_L two_pos F).analyticAt (1 : ℂ))

/-- **A vanishing of the wrong parity is free**: if `ord_{s=1} L(F, s) ≥ m` and `(−1)^m ≠ ε`,
then `ord_{s=1} L(F, s) ≥ m + 1`. -/
theorem le_analyticOrderAt_L_succ (h : HasRootNumber F N ε) (hε : ε = 1 ∨ ε = -1) {m : ℕ}
    (hm : (m : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1) (hpar : (-1 : ℂ) ^ m ≠ ε) :
    ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1 := by
  rw [natCast_le_analyticOrderAt_L_iff (N := N)] at hm ⊢
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · exact hm i hi
  · exact iteratedDeriv_frickeCompletedL_one_eq_zero h hε hpar

/-- `ord_{s=1} L(F, s) ≥ 1` is `L(F, 1) = 0`. -/
theorem one_le_analyticOrderAt_L_iff :
    (1 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1 ↔ ModularForm.L two_pos F 1 = 0 := by
  have h := natCast_le_analyticOrderAt_L_iff' (F := F) (m := 1)
  simp only [Nat.cast_one, Nat.lt_one_iff, forall_eq, iteratedDeriv_zero] at h
  exact h

/-- `ord_{s=1} L(F, s) ≥ 2` is `L(F, 1) = L′(F, 1) = 0`. -/
theorem two_le_analyticOrderAt_L_iff :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos F) 1 ↔
      ModularForm.L two_pos F 1 = 0 ∧ deriv (ModularForm.L two_pos F) 1 = 0 := by
  have h := natCast_le_analyticOrderAt_L_iff' (F := F) (m := 2)
  rw [show ((2 : ℕ) : ℕ∞) = 2 from rfl] at h
  rw [h]
  constructor
  · intro hi
    exact ⟨by simpa using hi 0 (by norm_num), by simpa using hi 1 (by norm_num)⟩
  · rintro ⟨h0, h1⟩ i hi
    interval_cases i
    · simpa using h0
    · simpa using h1

end RootNumber

/-! ### 2. The twists -/

section Twist

variable {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]

/-- **Birch's lemma**: if `f` has root number `w` at level `N` then `f ⊗ χ_D` has root number
`w·χ_D(−N)` at level `N D²`. -/
theorem twistChiD_hasRootNumber (hD : Int.IsFundamentalDiscr D)
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} {w : ℂ} (hf : HasRootNumber f N w)
    (hcop : Nat.Coprime N D.natAbs) :
    HasRootNumber (twistChiD N hD f) (N * D.natAbs ^ 2)
      (w * (fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) : ℂ)) := by
  unfold HasRootNumber at hf ⊢
  intro z
  rw [TauTrack.RankTwoTwist.Rule.twistChiD_eq_twistForm,
    TauTrack.CentralValue32.FrickeLevel.twistForm_fricke_apply f (c₀ := -(w * N)) hf
      (isPrimitive_fundamentalDiscriminantCharCast hD)
      (fundamentalDiscriminantCharCast_isQuadratic hD) hcop z,
    chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  ring

omit [NeZero N] [NeZero D.natAbs] in
/-- For `N` prime to `D`, `χ_D(N) = ±1`. -/
theorem chi_eq_one_or_neg_one (hD : Int.IsFundamentalDiscr D) (hcop : Nat.Coprime N D.natAbs) :
    fundamentalDiscriminantChar D hD (N : ZMod D.natAbs) = 1 ∨
      fundamentalDiscriminantChar D hD (N : ZMod D.natAbs) = -1 := by
  have hu : IsUnit ((N : ℕ) : ZMod D.natAbs) := (ZMod.isUnit_iff_coprime N D.natAbs).2 hcop
  exact Int.isUnit_iff.1 (hu.map (fundamentalDiscriminantChar D hD))

omit [NeZero N] [NeZero D.natAbs] in
/-- For `D < 0`, `χ_D(−N) = −χ_D(N)` (`χ_D(−1) = sign D`). -/
theorem chi_neg_eq_neg (hD : Int.IsFundamentalDiscr D) (hneg : D < 0) :
    fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) =
      -fundamentalDiscriminantChar D hD ((N : ℕ) : ZMod D.natAbs) := by
  rw [neg_eq_neg_one_mul, map_mul, fundamentalDiscriminantChar_neg_one hD,
    Int.sign_eq_neg_one_of_neg hneg, neg_one_mul]

/-- **The parity bit** `π_D = [χ_D(N) = 1]`; for `N` prime to `D` it is `[N splits in ℚ(√D)]`
(`parityBit_eq_zero_iff_isPrime`). -/
def parityBit {D : ℤ} (hD : Int.IsFundamentalDiscr D) (N : ℕ) : ℕ :=
  if fundamentalDiscriminantChar D hD (N : ZMod D.natAbs) = 1 then 1 else 0

omit [NeZero N] [NeZero D.natAbs] in
theorem parityBit_le_one (hD : Int.IsFundamentalDiscr D) : parityBit hD N ≤ 1 := by
  unfold parityBit
  split_ifs <;> norm_num

omit [NeZero N] [NeZero D.natAbs] in
theorem parityBit_eq_one_iff (hD : Int.IsFundamentalDiscr D) :
    parityBit hD N = 1 ↔ fundamentalDiscriminantChar D hD (N : ZMod D.natAbs) = 1 := by
  unfold parityBit
  split_ifs with h <;> simp [h]

omit [NeZero N] [NeZero D.natAbs] in
theorem parityBit_eq_zero_iff (hD : Int.IsFundamentalDiscr D) (hcop : Nat.Coprime N D.natAbs) :
    parityBit hD N = 0 ↔ fundamentalDiscriminantChar D hD (N : ZMod D.natAbs) = -1 := by
  unfold parityBit
  rcases chi_eq_one_or_neg_one hD hcop with h | h <;> simp [h]

omit [NeZero N] [NeZero D.natAbs] in
/-- **`χ_D(−N) = (−1)^{π_D}`** for `D < 0` and `N` prime to `D`. -/
theorem chi_neg_eq_neg_one_pow_parityBit (hD : Int.IsFundamentalDiscr D) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) :
    fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = (-1) ^ parityBit hD N := by
  rw [chi_neg_eq_neg hD hneg]
  unfold parityBit
  rcases chi_eq_one_or_neg_one hD hcop with h | h <;> simp [h]

/-- **`π_D = 0` exactly when `N` is inert in `K`**, for a quadratic field `K` of discriminant `D`
and a prime `N` prime to `D` (TauCeti's decomposition law
`fundamentalDiscriminantChar_discr_eq_neg_one_iff_isPrime`). Since `N` is unramified, `π_D = 1`
exactly when `N` splits in `K`. -/
theorem parityBit_eq_zero_iff_isPrime {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) [Fact p.Prime]
    (hcop : Nat.Coprime p (NumberField.discr K).natAbs) :
    parityBit (isFundamentalDiscr_discr hK) p = 0 ↔
      (Ideal.span {(p : NumberField.RingOfIntegers K)}).IsPrime := by
  rw [parityBit_eq_zero_iff _ hcop, ← fundamentalDiscriminantChar_discr_eq_neg_one_iff_isPrime hK p]

/-! ### 3. Parity of the order for `w = +1` -/

variable (hD : Int.IsFundamentalDiscr D) {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}

instance neZero_level : NeZero (N * D.natAbs ^ 2) :=
  ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero 2 (NeZero.ne _))⟩

/-- **The root number of `f ⊗ χ_D` is `(−1)^{π_D}`** for `f` of root number `+1` and `D < 0`. -/
theorem twist_hasRootNumber_parity (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) :
    HasRootNumber (twistChiD N hD f) (N * D.natAbs ^ 2) ((-1) ^ parityBit hD N) := by
  have h := twistChiD_hasRootNumber hD hf hcop
  rwa [chi_neg_eq_neg_one_pow_parityBit hD hneg hcop, one_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at h

omit [NeZero N] [NeZero D.natAbs] in
theorem neg_one_pow_parityBit_eq_one_or :
    (-1 : ℂ) ^ parityBit hD N = 1 ∨ (-1 : ℂ) ^ parityBit hD N = -1 := by
  unfold parityBit
  split_ifs <;> simp

/-- The order of `L(f ⊗ χ_D, s)` at `1` is finite when `a₁(f) ≠ 0`. -/
theorem analyticOrderAt_twist_ne_top (ha1 : (qExpansion 1 f).coeff 1 ≠ 0) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 ≠ ⊤ := by
  refine CuspForm.analyticOrderAt_L_ne_top_of_qExpansion_coeff_ne_zero _ two_pos 1 (n := 1) ?_
  rw [strictWidthInfty_Gamma1, qExpansion_twistChiD_coeff, Nat.cast_one, map_one, one_mul]
  exact ha1

/-- **`(−1)^{ord_{s=1} L(f ⊗ χ_D, s)} = (−1)^{π_D}`** for `f` of root number `+1`, `a₁(f) ≠ 0`,
`D < 0` prime to `N`. -/
theorem neg_one_pow_analyticOrderNatAt_twist (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (ha1 : (qExpansion 1 f).coeff 1 ≠ 0) :
    (-1 : ℂ) ^ analyticOrderNatAt (ModularForm.L two_pos (twistChiD N hD f)) 1 =
      (-1) ^ parityBit hD N :=
  neg_one_pow_analyticOrderNatAt_L (twist_hasRootNumber_parity hD hf hneg hcop)
    (neg_one_pow_parityBit_eq_one_or hD) (analyticOrderAt_twist_ne_top hD ha1)

/-- **`ord_{s=1} L(f ⊗ χ_D, s) ≡ π_D (mod 2)`.** -/
theorem analyticOrderNatAt_twist_mod_two (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (ha1 : (qExpansion 1 f).coeff 1 ≠ 0) :
    analyticOrderNatAt (ModularForm.L two_pos (twistChiD N hD f)) 1 % 2 = parityBit hD N := by
  have h := neg_one_pow_analyticOrderNatAt_twist hD hf hneg hcop ha1
  have hπ := parityBit_le_one (N := N) hD
  set n := analyticOrderNatAt (ModularForm.L two_pos (twistChiD N hD f)) 1
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow] at h
    rw [Nat.even_iff.1 hn]
    interval_cases hπ' : parityBit hD N
    · rfl
    · norm_num at h
  · rw [hn.neg_one_pow] at h
    rw [Nat.odd_iff.1 hn]
    interval_cases hπ' : parityBit hD N
    · norm_num at h
    · rfl

/-- **`N` split ⇒ `L(f ⊗ χ_D, 1) = 0`**: the root number of the twist is `−1`. -/
theorem L_twist_one_eq_zero_of_parityBit (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 1) :
    ModularForm.L two_pos (twistChiD N hD f) 1 = 0 := by
  have h := twist_hasRootNumber_parity hD hf hneg hcop
  rw [hπ, pow_one] at h
  exact TauTrack.RankThree.L_one_eq_zero (hasRootNumber_neg_one_iff.1 h)

/-- **`N` split ⇒ `ord_{s=1} L(f ⊗ χ_D, s)` is odd.** -/
theorem odd_analyticOrderNatAt_twist_of_split (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (ha1 : (qExpansion 1 f).coeff 1 ≠ 0)
    (hπ : parityBit hD N = 1) :
    Odd (analyticOrderNatAt (ModularForm.L two_pos (twistChiD N hD f)) 1) := by
  have h := analyticOrderNatAt_twist_mod_two hD hf hneg hcop ha1
  rw [hπ] at h
  exact Nat.odd_iff.2 h

/-- **`N` inert ⇒ `ord_{s=1} L(f ⊗ χ_D, s)` is even.** -/
theorem even_analyticOrderNatAt_twist_of_inert (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (ha1 : (qExpansion 1 f).coeff 1 ≠ 0)
    (hπ : parityBit hD N = 0) :
    Even (analyticOrderNatAt (ModularForm.L two_pos (twistChiD N hD f)) 1) := by
  have h := analyticOrderNatAt_twist_mod_two hD hf hneg hcop ha1
  rw [hπ] at h
  exact Nat.even_iff.2 h

/-- **Inert, `L(f ⊗ χ_D, 1) = 0` ⇒ order `≥ 2`** (`L′(f ⊗ χ_D, 1) = 0` by the sign `+1`). -/
theorem two_le_analyticOrderAt_twist_of_inert (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 0)
    (hL : ModularForm.L two_pos (twistChiD N hD f) 1 = 0) :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 := by
  have h := twist_hasRootNumber_parity hD hf hneg hcop
  rw [hπ, pow_zero] at h
  exact le_analyticOrderAt_L_succ h (Or.inl rfl) (m := 1)
    (by rw [Nat.cast_one]; exact one_le_analyticOrderAt_L_iff.2 hL) (by norm_num)

/-- **Split, `L′(f ⊗ χ_D, 1) = 0` ⇒ order `≥ 3`** (`L(f ⊗ χ_D, 1) = 0` and `L″(f ⊗ χ_D, 1) = 0` by
the sign `−1`). -/
theorem three_le_analyticOrderAt_twist_of_split (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 1)
    (hL' : deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0) :
    (3 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 := by
  have h := twist_hasRootNumber_parity hD hf hneg hcop
  rw [hπ, pow_one] at h
  exact le_analyticOrderAt_L_succ h (Or.inr rfl) (m := 2)
    (two_le_analyticOrderAt_L_iff.2 ⟨L_twist_one_eq_zero_of_parityBit hD hf hneg hcop hπ, hL'⟩)
    (by norm_num)

end Twist

end TauTrack.RankLadder
