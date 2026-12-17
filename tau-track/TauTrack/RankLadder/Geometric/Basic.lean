/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Rule
import TauTrack.RankLadder.Geometric.Ternary

/-!
# The rank ladder, geometrically: where the CM points of discriminant `D` live

Let `N` be a prime and `B` the quaternion algebra over `ℚ` ramified at `N` and `∞`, with maximal
orders `O_1, …, O_n` (the supersingular points of `X₀(N)` in characteristic `N`), and let `D < 0`
be a fundamental discriminant. The vector `e(D) = (eᵢ(D))ᵢ` counts the embeddings `O_D → O_i`
(Gross's ternary lattices: `eᵢ(D) = #{y : yᵀ Sᵢ y = |D|}`), and Gross's point is
`c_D = (eᵢ(D)/2wᵢ)ᵢ`, `2wᵢ = #O_i^×`. Let `ψ` be the eigenvector of `f` in these coordinates and
`ψ^⊥` the hyperplane `{v : Σᵢ ψᵢ vᵢ = 0}`; `⟨ψ, c_D⟩ = 0` for the height pairing exactly when
`e(D) ∈ ψ^⊥` (`wpair_grossPoint_eq_zero_iff`).

**The parity bit is where the CM points live.** By Eichler's theorem,
`Σᵢ eᵢ(D)/#O_i^× = (1 − χ_D(N))·h(D)/#O_D^×`: if `N` splits in `ℚ(√D)`, then `e(D) = 0` and the CM
points of discriminant `D` lie on `X₀(N)` as Heegner points; otherwise they lie on the definite
side, as the support of `c_D`.

* `psiPerp`, `mem_psiPerp`, `wpair_grossPoint_eq_zero_iff`: the hyperplane `ψ^⊥`.
* `EichlerCount`, `eq_zero_iff_of_eichlerCount`: **from Eichler's count, `e = 0 ⟺ χ = 1`**
  (`h, u > 0`). This is the one place Eichler's theorem enters; its statement is the
  identity (E1) of task T022 in Gross's coordinates.
* `GrossLevel`: the data of one prime level: `f`, `ψ`, `w`, `e(·)`, `q = ⟨ψ, ψ⟩` and Gross's formula
  `√|D| L(f, 1) L(f ⊗ χ_D, 1) = 2π² ⟨f, f⟩ (Σᵢ ψᵢ eᵢ(D))²/q` for inert `D`, under an input per `D`
  (`GrossLevel.input`: Gross's Proposition 6.4 for `c_D` at the levels of `GrossPrime`, nothing at
  37).
  - `GrossLevel.EichlerVanishing`: `e(D) = 0 ⟺ χ_D(N) = 1`, and
    `eichlerVanishing_of_eichlerCount` from Eichler's count;
  - `parityBit_eq_ite`: **`π_D = [e(D) = 0]`**;
  - `analyticOrderAt_eq_zero_of_not_mem_psiPerp`: **`e(D) ∉ ψ^⊥ ⇒ ord = 0`**;
  - `two_le_analyticOrderAt_of_mem_psiPerp`, `analyticOrderAt_eq_two_of_mem_psiPerp`:
    **`0 ≠ e(D) ∈ ψ^⊥ ⇒ ord ≥ 2`, and `= 2` with the `L″` certificate**;
  - `odd_analyticOrderNatAt_of_emb_eq_zero`, `analyticOrderAt_eq_one_of_emb_eq_zero`,
    `three_le_analyticOrderAt_of_emb_eq_zero`, `analyticOrderAt_eq_three_of_emb_eq_zero`:
    **`e(D) = 0 ⇒ ord` odd; `1` if the Heegner point has infinite order, `3` if it is torsion
    (with the `L‴` certificate)**;
  - `Matches`, `geomOrder`, `analyticOrderAt_twist_eq_geomOrder`: **the rule over `Amplitude`**:
    `ord = 0` off `ψ^⊥`, `2` on `ψ^⊥ ∖ 0`, `1 + 2·[y_D torsion]` at `e(D) = 0`.
* `LadderCertificate.parity_eq_ite`: the parity bit of a ladder certificate is `[e(D) = 0]` for any
  vector `e` with Eichler's vanishing.

Classical links: M. Eichler, J. reine angew. Math. 195 (1955); M.-F. Vignéras, LNM 800 (1980),
ch. III §5; B. Gross, *Heights and the special values of L-series* (1987), §1–§3 and Prop. 11.2;
B. Gross and D. Zagier, Invent. Math. 84 (1986); for the two sides of the CM points, B. Gross,
*Heegner points on X₀(N)* (1984) and J. Voight, *Quaternion Algebras* (2021), ch. 30.
-/

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic TauCeti.BinaryQuadraticForm ModularForm
  CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate
open TauTrack.Siegel TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceLocal TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossPrime (grossPoint wpair wpair_grossPoint)
open TauTrack.RankThree (GrossZagier)

noncomputable section

namespace TauTrack.RankLadder.Geometric

open TauTrack.RankLadder

/-! ### 1. The hyperplane `ψ^⊥` -/

variable {n : ℕ}

/-- The linear form `v ↦ Σᵢ ψᵢ vᵢ`. -/
def psiForm (ψ : Fin n → ℤ) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ i, (ψ i : ℚ) * v i
  map_add' v v' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_left_comm]

/-- **The hyperplane `ψ^⊥ = {v : Σᵢ ψᵢ vᵢ = 0}`.** -/
def psiPerp (ψ : Fin n → ℤ) : Submodule ℚ (Fin n → ℚ) := LinearMap.ker (psiForm ψ)

theorem mem_psiPerp {ψ : Fin n → ℤ} {v : Fin n → ℚ} :
    v ∈ psiPerp ψ ↔ ∑ i, (ψ i : ℚ) * v i = 0 := by
  rw [psiPerp, LinearMap.mem_ker]
  rfl

/-- A vector of naturals as a rational vector. -/
def natVec (e : Fin n → ℕ) : Fin n → ℚ := fun i ↦ (e i : ℚ)

theorem natVec_eq_zero_iff {e : Fin n → ℕ} : natVec e = 0 ↔ e = 0 := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simpa [natVec] using this
  · rintro rfl
    funext i
    simp [natVec]

theorem natVec_zero_mem_psiPerp (ψ : Fin n → ℤ) : natVec (0 : Fin n → ℕ) ∈ psiPerp ψ := by
  rw [natVec_eq_zero_iff.2 rfl]
  exact (psiPerp ψ).zero_mem

/-- **`c_D ⊥ ψ` for the height pairing exactly when `e(D) ∈ ψ^⊥`**: `⟨ψ, c_D⟩ = (Σᵢ ψᵢ eᵢ)/2`. -/
theorem wpair_grossPoint_eq_zero_iff {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) (ψ : Fin n → ℤ)
    (e : Fin n → ℕ) :
    wpair w (fun j ↦ (ψ j : ℚ)) (grossPoint w e) = 0 ↔ natVec e ∈ psiPerp ψ := by
  rw [wpair_grossPoint hw, mem_psiPerp]
  simp [natVec]

/-! ### 2. Eichler's count -/

/-- **Eichler's count (E1) in Gross's coordinates**: `Σᵢ eᵢ/2wᵢ = (1 − χ)·h/u`, i.e. the Gross point
`c = (eᵢ/2wᵢ)ᵢ` has degree `(1 − χ)·h/u`. With `eᵢ = #Emb(O_D, O_i)`, `2wᵢ = #O_i^×`,
`χ = χ_D(N)`, `h = #Pic(O_D)` and `u = #O_D^×` this is M. Eichler's theorem on optimal embeddings
(J. reine angew. Math. 195 (1955); M.-F. Vignéras, LNM 800 (1980), Thm. III.5.11; J. Voight,
*Quaternion Algebras* (2021), Thm. 30.4.7), statement (E1) of task T022. -/
def EichlerCount (w e : Fin n → ℕ) (χ : ℤ) (h u : ℕ) : Prop :=
  ∑ i, (e i : ℚ) / (2 * w i) = (1 - χ) * h / u

/-- `Σᵢ (c_D)ᵢ = Σᵢ eᵢ/2wᵢ`: the left side of Eichler's count is the degree of the Gross point. -/
theorem sum_grossPoint (w e : Fin n → ℕ) :
    ∑ i, grossPoint w e i = ∑ i, (e i : ℚ) / (2 * w i) := rfl

/-- **Eichler's count decides the vanishing of `e`**: `e = 0` exactly when `χ = 1`. -/
theorem eq_zero_iff_of_eichlerCount {w e : Fin n → ℕ} {χ : ℤ} {h u : ℕ} (hw : ∀ i, 0 < w i)
    (hh : 0 < h) (hu : 0 < u) (hE : EichlerCount w e χ h u) : e = 0 ↔ χ = 1 := by
  have hu' : (0 : ℚ) < u := by exact_mod_cast hu
  have hh' : (0 : ℚ) < h := by exact_mod_cast hh
  have hterm : ∀ i ∈ Finset.univ, (0 : ℚ) ≤ (e i : ℚ) / (2 * w i) := fun i _ ↦
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  constructor
  · rintro rfl
    unfold EichlerCount at hE
    simp only [Pi.zero_apply, Nat.cast_zero, zero_div, Finset.sum_const_zero] at hE
    have h1 : ((1 : ℚ) - χ) * h = 0 := by
      rw [eq_comm, div_eq_zero_iff] at hE
      exact hE.resolve_right hu'.ne'
    have h2 : (1 : ℚ) - χ = 0 := (mul_eq_zero.1 h1).resolve_right hh'.ne'
    have : (χ : ℚ) = 1 := by linarith
    exact_mod_cast this
  · intro h1
    unfold EichlerCount at hE
    rw [h1, Int.cast_one, sub_self, zero_mul, zero_div] at hE
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hE
    funext i
    have hi := hall i (Finset.mem_univ i)
    have hw' : (2 * (w i : ℚ)) ≠ 0 := by have := hw i; positivity
    rw [div_eq_zero_iff] at hi
    exact_mod_cast hi.resolve_right hw'

/-! ### 3. A level -/

/-- **The data of one prime level `N`**: the newform `f`, its eigenvector `ψ` in Gross's
coordinates, the weights `wᵢ = #O_i^×/2`, the embedding numbers `e(D)`, `q = ⟨ψ, ψ⟩ ≠ 0`, and
Gross's formula for inert `D` under an input per `D` (`input`). -/
structure GrossLevel where
  /-- The level. -/
  N : ℕ
  [neZero : NeZero N]
  /-- The number of maximal orders. -/
  n : ℕ
  /-- The newform. -/
  f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  /-- Its eigenvector in Gross's coordinates. -/
  ψ : Fin n → ℤ
  /-- `wᵢ = #O_i^×/2`. -/
  w : Fin n → ℕ
  w_pos : ∀ i, 0 < w i
  /-- `eᵢ(D) = #Emb(O_D, O_i)`. -/
  emb : ℤ → Fin n → ℕ
  /-- `⟨ψ, ψ⟩`. -/
  q : ℚ
  hq : q ≠ 0
  /-- The input of Gross's formula at `D` (Gross's Proposition 6.4 for `c_D`, or nothing). -/
  input : ∀ {D : ℤ} [NeZero D.natAbs], Int.IsFundamentalDiscr D → Prop
  /-- Gross's formula for inert `D`. -/
  formula : ∀ {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D), D < 0 →
    chiD hD ((N : ℕ) : ZMod D.natAbs) = -1 → input hD →
    (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
        ModularForm.L two_pos (twistChiD N hD f) 1 =
      2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
        (((∑ i, (ψ i : ℚ) * emb D i) ^ 2 / q : ℚ) : ℂ)

namespace GrossLevel

attribute [instance] neZero

variable (Λ : GrossLevel) {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)

/-- The amplitude `⟨ψ, e(D)⟩ = Σᵢ ψᵢ eᵢ(D)`. -/
def amp (D : ℤ) : ℚ := ∑ i, (Λ.ψ i : ℚ) * Λ.emb D i

theorem amp_eq_zero_iff (D : ℤ) : Λ.amp D = 0 ↔ natVec (Λ.emb D) ∈ psiPerp Λ.ψ := by
  rw [mem_psiPerp]
  rfl

/-- **Eichler's vanishing at `D`**: `e(D) = 0` exactly when `N` splits in `ℚ(√D)`. -/
def EichlerVanishing : Prop :=
  Λ.emb D = 0 ↔ fundamentalDiscriminantChar D hD ((Λ.N : ℕ) : ZMod D.natAbs) = 1

omit [NeZero D.natAbs] in
/-- **Eichler's vanishing from Eichler's count** (statement (E1) of T022, with `h = #Pic(O_D)` and
`u = #O_D^×`). -/
theorem eichlerVanishing_of_eichlerCount {h u : ℕ} (hh : 0 < h) (hu : 0 < u)
    (hE : EichlerCount Λ.w (Λ.emb D)
      (fundamentalDiscriminantChar D hD ((Λ.N : ℕ) : ZMod D.natAbs)) h u) :
    Λ.EichlerVanishing hD :=
  eq_zero_iff_of_eichlerCount Λ.w_pos hh hu hE

variable {Λ hD}

omit [NeZero D.natAbs] in
/-- **`π_D = [e(D) = 0]`**: the parity bit is where the CM points of discriminant `D` live. -/
theorem parityBit_eq_ite (hE : Λ.EichlerVanishing hD) :
    parityBit hD Λ.N = if Λ.emb D = 0 then 1 else 0 := by
  unfold parityBit
  by_cases h : Λ.emb D = 0
  · simp [h, hE.1 h]
  · have h' : ¬ fundamentalDiscriminantChar D hD ((Λ.N : ℕ) : ZMod D.natAbs) = 1 :=
      fun h' ↦ h (hE.2 h')
    simp [h, h']

omit [NeZero D.natAbs] in
theorem parityBit_eq_one_iff_emb (hE : Λ.EichlerVanishing hD) :
    parityBit hD Λ.N = 1 ↔ Λ.emb D = 0 := by
  rw [parityBit_eq_ite hE]
  split_ifs with h <;> simp [h]

omit [NeZero D.natAbs] in
theorem parityBit_eq_zero_iff_emb (hE : Λ.EichlerVanishing hD) :
    parityBit hD Λ.N = 0 ↔ Λ.emb D ≠ 0 := by
  rw [parityBit_eq_ite hE]
  split_ifs with h <;> simp [h]

omit [NeZero D.natAbs] in
/-- `e(D) ≠ 0` and `N ∤ D`: `N` is inert, `χ_D(N) = −1`. -/
theorem chiD_eq_neg_one (hcop : Nat.Coprime Λ.N D.natAbs) (hE : Λ.EichlerVanishing hD)
    (he : Λ.emb D ≠ 0) : chiD hD ((Λ.N : ℕ) : ZMod D.natAbs) = -1 := by
  have h0 := (parityBit_eq_zero_iff_emb hE).2 he
  rw [parityBit_eq_zero_iff hD hcop] at h0
  rw [chiD, fundamentalDiscriminantCharCast_apply, h0]
  norm_num

/-- **The inert datum of the level at `D`**: Gross's formula with `t = ⟨ψ, e(D)⟩`. -/
def inertDatum (Λ : GrossLevel) (hD : Int.IsFundamentalDiscr D) (hneg : D < 0)
    (hχ : chiD hD ((Λ.N : ℕ) : ZMod D.natAbs) = -1) (hP : Λ.input hD) :
    GrossInertDatum hD Λ.f where
  t := Λ.amp D
  q := Λ.q
  hq := Λ.hq
  formula := Λ.formula hD hneg hχ hP

/-! ### 4. The three geometric rungs -/

variable {Λ : GrossLevel} {hD : Int.IsFundamentalDiscr D}

omit [NeZero D.natAbs] in
theorem emb_ne_zero_of_not_mem_psiPerp (he : natVec (Λ.emb D) ∉ psiPerp Λ.ψ) : Λ.emb D ≠ 0 := by
  rintro h
  rw [h] at he
  exact he (natVec_zero_mem_psiPerp Λ.ψ)

/-- **Off the hyperplane: `e(D) ∉ ψ^⊥ ⇒ L(f, 1) ≠ 0` and `L(f ⊗ χ_D, 1) ≠ 0`.** -/
theorem central_values_ne_zero_of_not_mem_psiPerp (hf0 : Λ.f ≠ 0) (hneg : D < 0)
    (hcop : Nat.Coprime Λ.N D.natAbs) (hE : Λ.EichlerVanishing hD) (hP : Λ.input hD)
    (he : natVec (Λ.emb D) ∉ psiPerp Λ.ψ) :
    ModularForm.L two_pos Λ.f 1 ≠ 0 ∧ ModularForm.L two_pos (twistChiD Λ.N hD Λ.f) 1 ≠ 0 :=
  (Λ.inertDatum hD hneg (chiD_eq_neg_one hcop hE (emb_ne_zero_of_not_mem_psiPerp he)) hP
    ).central_values_ne_zero hf0 fun h ↦ he ((Λ.amp_eq_zero_iff D).1 h)

/-- **Rung `0`, geometrically: `e(D) ∉ ψ^⊥ ⇒ ord_{s=1} L(f ⊗ χ_D, s) = 0`.** -/
theorem analyticOrderAt_eq_zero_of_not_mem_psiPerp (hf0 : Λ.f ≠ 0) (hneg : D < 0)
    (hcop : Nat.Coprime Λ.N D.natAbs) (hE : Λ.EichlerVanishing hD) (hP : Λ.input hD)
    (he : natVec (Λ.emb D) ∉ psiPerp Λ.ψ) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD Λ.N hD Λ.f)) 1 = 0 :=
  (analyticOrderAt_L_eq_zero_iff _).2
    (central_values_ne_zero_of_not_mem_psiPerp hf0 hneg hcop hE hP he).2

/-- **Rung `2`, geometrically: `0 ≠ e(D) ∈ ψ^⊥` and `L(f, 1) ≠ 0` ⇒ `ord ≥ 2`.** -/
theorem two_le_analyticOrderAt_of_mem_psiPerp (hf : HasRootNumber Λ.f Λ.N 1) (hneg : D < 0)
    (hcop : Nat.Coprime Λ.N D.natAbs) (hE : Λ.EichlerVanishing hD) (hP : Λ.input hD)
    (he0 : Λ.emb D ≠ 0) (he : natVec (Λ.emb D) ∈ psiPerp Λ.ψ)
    (hL : ModularForm.L two_pos Λ.f 1 ≠ 0) :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD Λ.N hD Λ.f)) 1 :=
  (Λ.inertDatum hD hneg (chiD_eq_neg_one hcop hE he0) hP).two_le_analyticOrderAt hf hneg hcop
    ((parityBit_eq_zero_iff_emb hE).2 he0) hL ((Λ.amp_eq_zero_iff D).2 he)

/-- **Rung `2`, geometrically: `0 ≠ e(D) ∈ ψ^⊥`, `L(f, 1) ≠ 0` and `Σ aₘ K₂(m x) ≠ 0` ⇒
`ord = 2`.** -/
theorem analyticOrderAt_eq_two_of_mem_psiPerp (hf : HasRootNumber Λ.f Λ.N 1) (hneg : D < 0)
    (hcop : Nat.Coprime Λ.N D.natAbs) (hE : Λ.EichlerVanishing hD) (hP : Λ.input hD)
    (he0 : Λ.emb D ≠ 0) (he : natVec (Λ.emb D) ∈ psiPerp Λ.ψ)
    (hL : ModularForm.L two_pos Λ.f 1 ≠ 0) {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m, (qExpansion 1 (twistChiD Λ.N hD Λ.f)).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (hS : TwistSeriesCert Λ.N D c 2) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD Λ.N hD Λ.f)) 1 = 2 :=
  (Λ.inertDatum hD hneg (chiD_eq_neg_one hcop hE he0) hP).analyticOrderAt_eq_two hf hneg hcop
    ((parityBit_eq_zero_iff_emb hE).2 he0) hL ((Λ.amp_eq_zero_iff D).2 he) hc hb hS

/-- **Rungs `1` and `3`, geometrically: `e(D) = 0 ⇒ ord_{s=1} L(f ⊗ χ_D, s)` is odd.** -/
theorem odd_analyticOrderNatAt_of_emb_eq_zero (hf : HasRootNumber Λ.f Λ.N 1) (hneg : D < 0)
    (hcop : Nat.Coprime Λ.N D.natAbs) (ha1 : (qExpansion 1 Λ.f).coeff 1 ≠ 0)
    (hE : Λ.EichlerVanishing hD) (he : Λ.emb D = 0) :
    Odd (analyticOrderNatAt (ModularForm.L two_pos (twistChiD Λ.N hD Λ.f)) 1) :=
  odd_analyticOrderNatAt_twist_of_split hD hf hneg hcop ha1 ((parityBit_eq_one_iff_emb hE).2 he)

/-- **Rung `1`, geometrically: `e(D) = 0` and `y_D` of infinite order ⇒ `ord = 1`.** -/
theorem analyticOrderAt_eq_one_of_emb_eq_zero (H : HeegnerDatum hD Λ.f)
    (hGZ' : GrossZagierNonTorsion H.B) (hf : HasRootNumber Λ.f Λ.N 1) (hneg : D < 0)
    (hcop : Nat.Coprime Λ.N D.natAbs) (hE : Λ.EichlerVanishing hD) (he : Λ.emb D = 0)
    (hnt : ¬ H.IsTorsion) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD Λ.N hD Λ.f)) 1 = 1 :=
  H.analyticOrderAt_eq_one hGZ' hf hneg hcop ((parityBit_eq_one_iff_emb hE).2 he) hnt

/-- **Rung `3`, geometrically: `e(D) = 0`, `y_D` torsion and `L(f, 1) ≠ 0` ⇒ `ord ≥ 3`.** -/
theorem three_le_analyticOrderAt_of_emb_eq_zero (H : HeegnerDatum hD Λ.f) (hGZ : GrossZagier H.B)
    (hf : HasRootNumber Λ.f Λ.N 1) (hneg : D < 0) (hcop : Nat.Coprime Λ.N D.natAbs)
    (hE : Λ.EichlerVanishing hD) (he : Λ.emb D = 0) (hL : ModularForm.L two_pos Λ.f 1 ≠ 0)
    (htor : H.IsTorsion) :
    (3 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD Λ.N hD Λ.f)) 1 :=
  H.three_le_analyticOrderAt hGZ hf hneg hcop ((parityBit_eq_one_iff_emb hE).2 he) hL htor

/-- **Rung `3`, geometrically: `e(D) = 0`, `y_D` torsion, `L(f, 1) ≠ 0` and `Σ aₘ K₃(m x) ≠ 0` ⇒
`ord = 3`.** -/
theorem analyticOrderAt_eq_three_of_emb_eq_zero (H : HeegnerDatum hD Λ.f)
    (hGZ : GrossZagier H.B) (hf : HasRootNumber Λ.f Λ.N 1) (hneg : D < 0)
    (hcop : Nat.Coprime Λ.N D.natAbs) (hE : Λ.EichlerVanishing hD) (he : Λ.emb D = 0)
    (hL : ModularForm.L two_pos Λ.f 1 ≠ 0) (htor : H.IsTorsion) {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m, (qExpansion 1 (twistChiD Λ.N hD Λ.f)).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (hS : TwistSeriesCert Λ.N D c 3) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD Λ.N hD Λ.f)) 1 = 3 :=
  H.analyticOrderAt_eq_three hGZ hf hneg hcop ((parityBit_eq_one_iff_emb hE).2 he) hL htor hc hb hS

/-! ### 5. The rule over `Amplitude` -/

/-- **The amplitude datum sits on the geometry of `e(D)`**: Gross's formula with
`t = ⟨ψ, e(D)⟩` when `e(D) ≠ 0`, a Heegner datum when `e(D) = 0`. -/
def Matches (Λ : GrossLevel) (A : Amplitude hD Λ.f) : Prop :=
  A.elim (fun G ↦ Λ.emb D ≠ 0 ∧ G.t = Λ.amp D) (fun _ ↦ Λ.emb D = 0)

open scoped Classical in
/-- **The geometric order**: `1 + 2·[y_D torsion]` at `e(D) = 0`, `2` on `ψ^⊥ ∖ 0`, `0` off `ψ^⊥`. -/
def geomOrder (Λ : GrossLevel) (A : Amplitude hD Λ.f) : ℕ :=
  if Λ.emb D = 0 then 1 + 2 * A.ampBit
  else if natVec (Λ.emb D) ∈ psiPerp Λ.ψ then 2 else 0

/-- The inert datum of the level, as an amplitude on the geometry. -/
theorem matches_inertDatum (hneg : D < 0) (hcop : Nat.Coprime Λ.N D.natAbs)
    (hE : Λ.EichlerVanishing hD) (hP : Λ.input hD) (he : Λ.emb D ≠ 0) :
    Λ.Matches (Sum.inl (Λ.inertDatum hD hneg (chiD_eq_neg_one hcop hE he) hP) :
      Amplitude hD Λ.f) :=
  ⟨he, rfl⟩

open scoped Classical in
/-- **The rule, geometrically**: for an amplitude datum on the geometry of `e(D)`, with its
classical input and the `L^{(π_D + 2)}` certificate when the amplitude vanishes,

  **`ord_{s=1} L(f ⊗ χ_D, s) = 0` off `ψ^⊥`, `2` on `ψ^⊥ ∖ 0`, `1 + 2·[y_D torsion]` at
  `e(D) = 0`.** -/
theorem analyticOrderAt_twist_eq_geomOrder (A : Amplitude hD Λ.f) (hA : A.ClassicalInput)
    (hM : Λ.Matches A) (hE : Λ.EichlerVanishing hD) (hf : HasRootNumber Λ.f Λ.N 1)
    (ha1 : (qExpansion 1 Λ.f).coeff 1 ≠ 0) (hneg : D < 0) (hcop : Nat.Coprime Λ.N D.natAbs)
    (hL : ModularForm.L two_pos Λ.f 1 ≠ 0) {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m, (qExpansion 1 (twistChiD Λ.N hD Λ.f)).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (hS : A.vanishes → TwistSeriesCert Λ.N D c (parityBit hD Λ.N + 2)) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD Λ.N hD Λ.f)) 1 = (Λ.geomOrder A : ℕ) := by
  have hπ : parityBit hD Λ.N = A.parity := by
    cases A with
    | inl G =>
      have he : Λ.emb D ≠ 0 := hM.1
      simp only [Amplitude.parity, Sum.elim_inl]
      exact (parityBit_eq_zero_iff_emb hE).2 he
    | inr H =>
      have he : Λ.emb D = 0 := hM
      simp only [Amplitude.parity, Sum.elim_inr]
      exact (parityBit_eq_one_iff_emb hE).2 he
  rw [analyticOrderAt_twist_eq_parity_add_two_mul A hA hf ha1 hneg hcop hπ hL hc hb hS,
    parityBit_eq_ite hE]
  cases A with
  | inl G =>
    obtain ⟨he, ht⟩ : Λ.emb D ≠ 0 ∧ G.t = Λ.amp D := hM
    have hbit : Amplitude.ampBit (Sum.inl G : Amplitude hD Λ.f) =
        if natVec (Λ.emb D) ∈ psiPerp Λ.ψ then 1 else 0 := by
      by_cases hp : natVec (Λ.emb D) ∈ psiPerp Λ.ψ
      · simp only [hp, ↓reduceIte]
        rw [Amplitude.ampBit_eq_one_iff]
        show G.t = 0
        rw [ht]
        exact (Λ.amp_eq_zero_iff D).2 hp
      · simp only [hp, ↓reduceIte]
        rw [Amplitude.ampBit_eq_zero_iff]
        show ¬ G.t = 0
        rw [ht]
        exact fun h ↦ hp ((Λ.amp_eq_zero_iff D).1 h)
    unfold geomOrder
    simp only [he, ite_false, hbit]
    split_ifs <;> rfl
  | inr H =>
    have he : Λ.emb D = 0 := hM
    unfold geomOrder
    simp only [he, ite_true]

end GrossLevel

/-! ### 6. Ladder certificates -/

/-- **The parity bit of a ladder certificate is `[e(D) = 0]`** for any vector `e` with Eichler's
vanishing `e = 0 ⟺ χ_D(N) = 1`. -/
theorem LadderCertificate.parity_eq_ite (C : LadderCertificate) (e : Fin n → ℕ)
    (hE : e = 0 ↔ fundamentalDiscriminantChar C.D C.hD ((C.N : ℕ) : ZMod C.D.natAbs) = 1) :
    C.parity = if e = 0 then 1 else 0 := by
  rw [C.parity_eq_parityBit]
  unfold parityBit
  by_cases h : e = 0
  · simp [h, hE.1 h]
  · have h' : ¬ fundamentalDiscriminantChar C.D C.hD ((C.N : ℕ) : ZMod C.D.natAbs) = 1 :=
      fun h' ↦ h (hE.2 h')
    simp [h, h']

end TauTrack.RankLadder.Geometric
