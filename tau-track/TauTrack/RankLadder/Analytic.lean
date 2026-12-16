/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Deriv
import TauTrack.GrossPrime.SmallD
import TauTrack.RankThree.GrossZagier

/-!
# The rule `ord_{s=1} L(f ⊗ χ_D, s) = π_D + 2·[t_D = 0]` (STRUCTURES 1.323), analytically

Let `N` be a prime, `f ∈ S₂(Γ₀(N))` a newform of root number `+1` with `L(f, 1) ≠ 0`, and `D < 0` a
fundamental discriminant prime to `N`; `F = f ⊗ χ_D`, `π_D = [N splits in ℚ(√D)]` (`parityBit`).
The *amplitude* `t_D` is

* for `N` inert (`π_D = 0`): the Gross amplitude `Σ ψᵢ eᵢ(D)` of B. Gross, *Heights and the special
  values of L-series* (1987): Gross's formula reads
  `√|D| L(f, 1) L(F, 1) = 2π² ⟨f, f⟩ (Σ ψᵢ eᵢ(D))² / ⟨ψ, ψ⟩` (`GrossPrime.gross_formula`, whose one
  input beyond generated data is Gross's Proposition 6.4, `GrossProp64`);
* for `N` split (`π_D = 1`): the Heegner point `y_D = Tr_{H/K} φ(x_D)`, up to torsion
  (`RankThree.heegnerTrace`), and the Gross–Zagier formula `L′(E/K, 1) = c ĥ(y_D)`, `c ≠ 0`.

This file proves, with the classical inputs as hypotheses:

* `GrossInertDatum`: Gross's formula at `(N, D)` with amplitude `t` and `⟨ψ, ψ⟩ = q ≠ 0`;
  `GrossInertDatum.ofGrossFormula` builds it from the inputs of `GrossPrime.gross_formula`.
  - `analyticOrderAt_eq_zero`: **`t_D ≠ 0 ⇒ ord = 0`**;
  - `L_twist_eq_zero`, `two_le_analyticOrderAt`: **`t_D = 0 ⇒ L(F, 1) = 0`, hence `ord ≥ 2`**;
  - `analyticOrderAt_eq_two`: with the `L″` certificate `Σ aₘ K₂(m x) ≠ 0`, **`ord = 2`**.
* `GrossZagierNonTorsion`: the Gross–Zagier formula in the direction complementary to
  `RankThree.GrossZagier`: a Heegner trace of infinite order gives `L′(E/K, 1) ≠ 0`.
  `HeegnerDatum`: a period bridge for `f` and a Heegner system for `D`.
  - `deriv_L_twist_ne_zero`, `analyticOrderAt_eq_one`: **`y_D` of infinite order ⇒ `ord = 1`**;
  - `deriv_L_twist_eq_zero`, `three_le_analyticOrderAt`: **`y_D` torsion ⇒ `L′(F, 1) = 0`, hence
    `ord ≥ 3`**;
  - `analyticOrderAt_eq_three`: with the `L‴` certificate `Σ aₘ K₃(m x) ≠ 0`, **`ord = 3`**.
* `Amplitude`: the inert or the split datum; `Amplitude.vanishes` is `t_D = 0` (inert) or
  `y_D` torsion (split), `Amplitude.ampBit = [t_D = 0]`.
* `analyticOrderAt_twist_eq_parity_add_two_mul`: **the rule**
  `ord_{s=1} L(f ⊗ χ_D, s) = π_D + 2·[t_D = 0]`, given the `L^{(π_D + 2)}` certificate
  `Σ aₘ K_{π_D+2}(m x) ≠ 0` when the amplitude vanishes.

Classical links: B. Gross (1987), Prop. 11.2, Cor. 11.6; J.-L. Waldspurger (1981); B. Gross and
D. Zagier, Invent. Math. 84 (1986), Thm. V.2.1; S.-W. Zhang (2001); X. Yuan, S.-W. Zhang,
W. Zhang (2013); B. Birch (1970) for the twisting lemma.
-/

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic TauCeti.BinaryQuadraticForm ModularForm
  CongruenceSubgroup Matrix.SpecialLinearGroup
open HeckeRing.GL2
open scoped MatrixGroups ComplexConjugate
open TauTrack.Siegel TauTrack.TernarySplit.ThetaBrandt TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceLocal TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.TwistFamily.DerivSeries (xN xN_pos)
open TauTrack.RankThree (GrossZagier heegnerTrace IsHeegnerSystem)

noncomputable section

namespace TauTrack.RankLadder

variable {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs] {hD : Int.IsFundamentalDiscr D}
  {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}

/-! ### 0. Generalities -/

/-- `ord_{s=1} L(F, s) = 0` exactly when `L(F, 1) ≠ 0`. -/
theorem analyticOrderAt_L_eq_zero_iff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (F : CuspForm Γ 2) :
    analyticOrderAt (ModularForm.L two_pos F) 1 = 0 ↔ ModularForm.L two_pos F 1 ≠ 0 :=
  ((CuspForm.differentiable_L two_pos F).analyticAt (1 : ℂ)).analyticOrderAt_eq_zero

/-- `ord_{s=1} L(F, s) = 1` exactly when `L(F, 1) = 0` and `L′(F, 1) ≠ 0`. -/
theorem analyticOrderAt_L_eq_one_iff {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (F : CuspForm Γ 2) :
    analyticOrderAt (ModularForm.L two_pos F) 1 = 1 ↔
      ModularForm.L two_pos F 1 = 0 ∧ deriv (ModularForm.L two_pos F) 1 ≠ 0 := by
  have h := analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := 1)
    ((CuspForm.differentiable_L two_pos F).analyticAt (1 : ℂ))
  simp only [Nat.cast_one, Nat.lt_one_iff, forall_eq, iteratedDeriv_zero, iteratedDeriv_one] at h
  exact h

omit [NeZero N] in
/-- A cusp form with `a₁ ≠ 0` is not zero. -/
theorem ne_zero_of_coeff_one_ne_zero (ha1 : (qExpansion 1 f).coeff 1 ≠ 0) : f ≠ 0 := by
  rintro rfl
  simp [qExpansion_zero] at ha1

omit [NeZero N] [NeZero D.natAbs] in
/-- `χ_D(N) = −1` in `ℂ` is `π_D = 0`. -/
theorem parityBit_eq_zero_of_chiD (hχ : chiD hD (N : ZMod D.natAbs) = -1) :
    parityBit hD N = 0 := by
  unfold parityBit
  rw [chiD, fundamentalDiscriminantCharCast_apply] at hχ
  split_ifs with h
  · rw [h] at hχ
    norm_num at hχ
  · rfl

/-- The `L^{(k)}` certificate of the twist: `Σ aₘ K_k(m x) ≠ 0`, `x = 2π/√(N D²)`. -/
def TwistSeriesCert (N : ℕ) [NeZero N] (D : ℤ) [NeZero D.natAbs] (c : ℕ → ℝ) (k : ℕ) : Prop :=
  ∑' m : ℕ, c m * Kk k (m * xN (N * D.natAbs ^ 2)) ≠ 0

/-! ### 1. `N` inert: Gross's formula -/

/-- **Gross's formula at `(N, D)`** with amplitude `t = Σ ψᵢ eᵢ(D)` and `q = ⟨ψ, ψ⟩ ≠ 0`:
`√|D| L(f, 1) L(f ⊗ χ_D, 1) = 2π² ⟨f, f⟩ t²/q`. -/
structure GrossInertDatum (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) where
  /-- The amplitude `Σ ψᵢ eᵢ(D)`. -/
  t : ℚ
  /-- `⟨ψ, ψ⟩`. -/
  q : ℚ
  hq : q ≠ 0
  /-- Gross's formula. -/
  formula : (Real.sqrt (D.natAbs : ℝ) : ℂ) * ModularForm.L two_pos f 1 *
      ModularForm.L two_pos (twistChiD N hD f) 1 =
    2 * (Real.pi : ℂ) ^ 2 * peterssonInnerCosetsMF f (CuspForm.toModularFormₗ f) *
      ((t ^ 2 / q : ℚ) : ℂ)

/-- **The inert datum from Gross's formula** (`GrossPrime.gross_formula`): the generated theta
data, Eichler's identity, the line certificate and Gross's Proposition 6.4 (`hP`). -/
def GrossInertDatum.ofGrossFormula (hN : N.Prime) {n r : ℕ} (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) (hχ : chiD hD_fund (N : ZMod D.natAbs) = -1)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hhecke : IsWeightTwoHeckeSeq N (fun m ↦ (qExpansion 1 f).coeff m))
    (hreal : ∀ m : ℕ, conj ((qExpansion 1 f).coeff m) = (qExpansion 1 f).coeff m)
    (Θ : ThetaBrandtData N (Fin n)) (ψ : Fin n → ℤ)
    (hE : ∀ i τ, ∑ j, ((Θ.phiOf ψ j : ℚ) : ℂ) / (2 * (Θ.w j : ℂ)) * (Θ.L i j).thetaForm τ =
      ((Θ.phiOf ψ i : ℚ) : ℂ) * f τ)
    {ℓ : Fin r → ℕ} (hℓ : ∀ k, (ℓ k).Prime) (hℓN : ∀ k, (ℓ k).Coprime N)
    (hT : ∀ k, TauTrack.GrossPrime.HeckeThetaRel Θ (hℓ k)) {a : Fin r → ℤ}
    (ha : ∀ k, (qExpansion 1 f).coeff (ℓ k) = (a k : ℂ))
    {Cs : Fin r → Matrix (Fin n) (Fin n) ℤ} {d : ℤ} {a₀ : Fin n} (hd : d ≠ 0) (hψ₀ : ψ a₀ ≠ 0)
    (hcert : LineCert (fun k ↦ Θ.eigN (ℓ k) (a k)) Cs d ψ a₀)
    (e : Fin n → ℕ) (hP : TauTrack.GrossPrime.GrossProp64 N Θ.L hD_fund
      (TauTrack.GrossPrime.grossPoint Θ.w e)) :
    GrossInertDatum hD_fund f where
  t := ∑ i, (ψ i : ℚ) * e i
  q := TauTrack.GrossPrime.wpair Θ.w (fun j ↦ (ψ j : ℚ)) (fun j ↦ (ψ j : ℚ))
  hq := TauTrack.GrossPrime.wpair_self_ne_zero Θ.w_pos (i₀ := a₀) (by exact_mod_cast hψ₀)
  formula := TauTrack.GrossPrime.gross_formula hN hD_neg hD_fund hχ f hhecke hreal Θ ψ hE hℓ hℓN
    hT ha hd hψ₀ hcert e hP

namespace GrossInertDatum

variable (G : GrossInertDatum hD f)

/-- **`t_D ≠ 0 ⇒ L(f, 1) ≠ 0` and `L(f ⊗ χ_D, 1) ≠ 0`** (Petersson positivity). -/
theorem central_values_ne_zero (hf0 : f ≠ 0) (ht : G.t ≠ 0) :
    ModularForm.L two_pos f 1 ≠ 0 ∧ ModularForm.L two_pos (twistChiD N hD f) 1 ≠ 0 :=
  TauTrack.GrossPrime.central_values_ne_zero hf0 (div_ne_zero (pow_ne_zero 2 ht) G.hq) G.formula

/-- **`t_D ≠ 0 ⇒ ord_{s=1} L(f ⊗ χ_D, s) = 0`.** -/
theorem analyticOrderAt_eq_zero (hf0 : f ≠ 0) (ht : G.t ≠ 0) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0 :=
  (analyticOrderAt_L_eq_zero_iff _).2 (G.central_values_ne_zero hf0 ht).2

/-- **`t_D = 0` and `L(f, 1) ≠ 0` ⇒ `L(f ⊗ χ_D, 1) = 0`.** -/
theorem L_twist_eq_zero (hL : ModularForm.L two_pos f 1 ≠ 0) (ht : G.t = 0) :
    ModularForm.L two_pos (twistChiD N hD f) 1 = 0 := by
  have h := G.formula
  rw [ht] at h
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Rat.cast_zero,
    mul_zero] at h
  have hD0 : (Real.sqrt (D.natAbs : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D.natAbs)
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero hD0 hL)

/-- **`N` inert, `t_D = 0` ⇒ `ord_{s=1} L(f ⊗ χ_D, s) ≥ 2`.** -/
theorem two_le_analyticOrderAt (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 0)
    (hL : ModularForm.L two_pos f 1 ≠ 0) (ht : G.t = 0) :
    (2 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 :=
  two_le_analyticOrderAt_twist_of_inert hD hf hneg hcop hπ (G.L_twist_eq_zero hL ht)

/-- **`N` inert, `t_D = 0`, `Σ aₘ K₂(m x) ≠ 0` ⇒ `ord_{s=1} L(f ⊗ χ_D, s) = 2`.** -/
theorem analyticOrderAt_eq_two (hf : HasRootNumber f N 1) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 0)
    (hL : ModularForm.L two_pos f 1 ≠ 0) (ht : G.t = 0) {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m, (qExpansion 1 (twistChiD N hD f)).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (hS : TwistSeriesCert N D c 2) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 = 2 := by
  have h := twist_hasRootNumber_parity hD hf hneg hcop
  rw [hπ] at h
  have h2 := analyticOrderAt_L_eq_ladder (p := 0) (Nat.zero_le 1) h
    (one_mem_strictPeriods_Gamma1_map _) hc hb 1
    (fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
      simpa using G.L_twist_eq_zero hL ht) hS
  simpa using h2

end GrossInertDatum

/-! ### 2. `N` split: Heegner points and the Gross–Zagier formula -/

section Split

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- **The Gross–Zagier formula for the period bridge `B`, in the non-torsion direction**: for every
fundamental discriminant `D < 0` prime to `N`, every `β` with `β² ≡ D (mod 4N)` and every Heegner
system `Q`, if the Heegner trace `y = Σᵢ param(τ_{Qᵢ})` has infinite order in `W(ℂ)`, then
`d/ds [L(f, s) · L(f ⊗ χ_D, s)]` does not vanish at `s = 1`.

It is a theorem, with the conventions of `RankThree.GrossZagier`: `y` is the image of
`y_K = Tr_{H/K} param(x₁) ∈ W(K)` under the injection `W(K) ↪ W(ℂ)`, so `y_K` has infinite order;
the Néron–Tate height is positive definite on `W(K) ⊗ ℝ`, so `ĥ(y_K) > 0`; and
`L′(W/K, 1) = c_{W,K} ĥ(y_K)` with `c_{W,K} ≠ 0` and `L(W/K, s) = L(f, s) L(f ⊗ χ_D, s)`:
B. Gross and D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84 (1986),
Theorem V.2.1 and Corollary V.2.2, under their standing hypotheses on `D`; S.-W. Zhang,
*Heights of Heegner points on Shimura curves*, Ann. of Math. 153 (2001), and X. Yuan, S.-W. Zhang,
W. Zhang, *The Gross–Zagier formula on Shimura curves*, Ann. of Math. Stud. 184 (2013), in
general. Together with `RankThree.GrossZagier B` it says: `y` is torsion exactly when
`L′(W/K, 1) = 0`. -/
def GrossZagierNonTorsion (B : PeriodBridge N W) : Prop :=
  ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D), D < 0 →
    Nat.Coprime N D.natAbs → ∀ β : ℤ, β ^ 2 ≡ D [ZMOD 4 * N] →
    ∀ (h : ℕ) (Q : Fin h → ↥(posDef D.natAbs ⊓ primitiveForms (-(D.natAbs : ℤ)))),
      IsHeegnerSystem N β Q →
      (∀ m : ℕ, 0 < m → m • heegnerTrace B Q ≠ 0) →
      deriv (fun s ↦ ModularForm.L two_pos B.f s * ModularForm.L two_pos (twistChiD N hD B.f) s)
        1 ≠ 0

end Split

/-- **The split datum**: the curve `W` of `f` with its period bridge, a residue `β` with
`β² ≡ D (mod 4N)` and a Heegner system of discriminant `D` (`RankThree.GrossZagier`). -/
structure HeegnerDatum (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) where
  /-- The curve of `f`. -/
  W : WeierstrassCurve ℚ
  [isElliptic_W : W.IsElliptic]
  /-- The period bridge: `f` and the parametrisation `X₀(N) → W`. -/
  B : PeriodBridge N W
  hB : B.f = f
  /-- The Heegner residue: `β² ≡ D (mod 4N)`. -/
  β : ℤ
  hβ : β ^ 2 ≡ D [ZMOD 4 * N]
  /-- The class number. -/
  h : ℕ
  /-- The Heegner forms. -/
  Q : Fin h → ↥(posDef D.natAbs ⊓ primitiveForms (-(D.natAbs : ℤ)))
  hQ : IsHeegnerSystem N β Q

namespace HeegnerDatum

attribute [instance] isElliptic_W

variable (H : HeegnerDatum hD f)

/-- `y_D` is torsion: the Heegner trace has finite order. -/
def IsTorsion : Prop := ∃ m : ℕ, 0 < m ∧ m • heegnerTrace H.B H.Q = 0

/-- `d/ds [L(f, s) L(f ⊗ χ_D, s)]` at `1` is `L(f, 1) L′(f ⊗ χ_D, 1)` when `L(f ⊗ χ_D, 1) = 0`. -/
theorem deriv_L_mul_eq (hF : ModularForm.L two_pos (twistChiD N hD f) 1 = 0) :
    deriv (fun s ↦ ModularForm.L two_pos H.B.f s *
        ModularForm.L two_pos (twistChiD N hD H.B.f) s) 1 =
      ModularForm.L two_pos f 1 * deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 := by
  rw [H.hB, deriv_fun_mul ((CuspForm.differentiable_L two_pos f) 1)
    ((CuspForm.differentiable_L two_pos (twistChiD N hD f)) 1), hF, mul_zero, zero_add]

/-- **`y_D` of infinite order ⇒ `L′(f ⊗ χ_D, 1) ≠ 0`**, given `GrossZagierNonTorsion`. -/
theorem deriv_L_twist_ne_zero (hGZ' : GrossZagierNonTorsion H.B) (hf : HasRootNumber f N 1)
    (hneg : D < 0) (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 1)
    (hnt : ¬ H.IsTorsion) : deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 ≠ 0 := by
  have hnt' : ∀ m : ℕ, 0 < m → m • heegnerTrace H.B H.Q ≠ 0 := fun m hm h0 ↦ hnt ⟨m, hm, h0⟩
  have h := hGZ' D hD hneg hcop H.β H.hβ H.h H.Q H.hQ hnt'
  rw [H.deriv_L_mul_eq (L_twist_one_eq_zero_of_parityBit hD hf hneg hcop hπ)] at h
  exact right_ne_zero_of_mul h

/-- **`N` split, `y_D` of infinite order ⇒ `ord_{s=1} L(f ⊗ χ_D, s) = 1`.** -/
theorem analyticOrderAt_eq_one (hGZ' : GrossZagierNonTorsion H.B) (hf : HasRootNumber f N 1)
    (hneg : D < 0) (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 1)
    (hnt : ¬ H.IsTorsion) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 = 1 :=
  (analyticOrderAt_L_eq_one_iff _).2 ⟨L_twist_one_eq_zero_of_parityBit hD hf hneg hcop hπ,
    H.deriv_L_twist_ne_zero hGZ' hf hneg hcop hπ hnt⟩

/-- **`y_D` torsion and `L(f, 1) ≠ 0` ⇒ `L′(f ⊗ χ_D, 1) = 0`**, given `RankThree.GrossZagier`. -/
theorem deriv_L_twist_eq_zero (hGZ : GrossZagier H.B) (hf : HasRootNumber f N 1)
    (hneg : D < 0) (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 1)
    (hL : ModularForm.L two_pos f 1 ≠ 0) (htor : H.IsTorsion) :
    deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0 := by
  have h := hGZ D hD hneg hcop H.β H.hβ H.h H.Q H.hQ htor
  rw [H.deriv_L_mul_eq (L_twist_one_eq_zero_of_parityBit hD hf hneg hcop hπ)] at h
  exact (mul_eq_zero.1 h).resolve_left hL

/-- **`N` split, `y_D` torsion ⇒ `ord_{s=1} L(f ⊗ χ_D, s) ≥ 3`.** -/
theorem three_le_analyticOrderAt (hGZ : GrossZagier H.B) (hf : HasRootNumber f N 1)
    (hneg : D < 0) (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 1)
    (hL : ModularForm.L two_pos f 1 ≠ 0) (htor : H.IsTorsion) :
    (3 : ℕ∞) ≤ analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 :=
  three_le_analyticOrderAt_twist_of_split hD hf hneg hcop hπ
    (H.deriv_L_twist_eq_zero hGZ hf hneg hcop hπ hL htor)

/-- **`N` split, `y_D` torsion, `Σ aₘ K₃(m x) ≠ 0` ⇒ `ord_{s=1} L(f ⊗ χ_D, s) = 3`.** -/
theorem analyticOrderAt_eq_three (hGZ : GrossZagier H.B) (hf : HasRootNumber f N 1)
    (hneg : D < 0) (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 1)
    (hL : ModularForm.L two_pos f 1 ≠ 0) (htor : H.IsTorsion) {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m, (qExpansion 1 (twistChiD N hD f)).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2) (hS : TwistSeriesCert N D c 3) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 = 3 := by
  have h := twist_hasRootNumber_parity hD hf hneg hcop
  rw [hπ] at h
  have h3 := analyticOrderAt_L_eq_ladder (p := 1) le_rfl h
    (one_mem_strictPeriods_Gamma1_map _) hc hb 1
    (fun i hi ↦ by
      obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
      simpa using H.deriv_L_twist_eq_zero hGZ hf hneg hcop hπ hL htor) hS
  simpa using h3

end HeegnerDatum

/-! ### 3. The rule -/

/-- **The amplitude datum at `(f, D)`**: Gross's formula when `N` is inert (`Sum.inl`), a period
bridge and a Heegner system when `N` splits (`Sum.inr`). -/
abbrev Amplitude (hD : Int.IsFundamentalDiscr D) (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :=
  GrossInertDatum hD f ⊕ HeegnerDatum hD f

namespace Amplitude

/-- The parity of the datum: `0` for inert, `1` for split. -/
def parity (A : Amplitude hD f) : ℕ :=
  A.elim (fun _ ↦ 0) (fun _ ↦ 1)

/-- **`t_D = 0`**: the Gross amplitude vanishes (inert), or the Heegner point is torsion
(split). -/
def vanishes (A : Amplitude hD f) : Prop :=
  A.elim (fun G ↦ G.t = 0) (fun H ↦ H.IsTorsion)

open scoped Classical in
/-- The amplitude bit `[t_D = 0]`. -/
def ampBit (A : Amplitude hD f) : ℕ := if A.vanishes then 1 else 0

/-- The classical input the datum needs: nothing beyond Gross's formula (already inside the inert
datum); for the split datum, the direction of Gross–Zagier for the period bridge that applies:
`RankThree.GrossZagier` if `y_D` is torsion, `GrossZagierNonTorsion` if not. -/
def ClassicalInput (A : Amplitude hD f) : Prop :=
  A.elim (fun _ ↦ True) (fun H ↦ (H.IsTorsion → GrossZagier H.B) ∧
    (¬ H.IsTorsion → GrossZagierNonTorsion H.B))

theorem ampBit_le_one (A : Amplitude hD f) : A.ampBit ≤ 1 := by
  unfold ampBit
  split_ifs <;> norm_num

theorem ampBit_eq_one_iff (A : Amplitude hD f) : A.ampBit = 1 ↔ A.vanishes := by
  unfold ampBit
  split_ifs with h <;> simp [h]

theorem ampBit_eq_zero_iff (A : Amplitude hD f) : A.ampBit = 0 ↔ ¬ A.vanishes := by
  unfold ampBit
  split_ifs with h <;> simp [h]

end Amplitude

/-- **The rule** (STRUCTURES 1.323): let `f ∈ S₂(Γ₀(N))` have root number `+1`, `a₁(f) ≠ 0` and
`L(f, 1) ≠ 0`, let `D < 0` be a fundamental discriminant prime to `N`, `π_D` the parity bit, and
`A` an amplitude datum of the parity `π_D` with its classical input. If the amplitude vanishes,
assume the `L^{(π_D + 2)}` certificate `Σ aₘ K_{π_D + 2}(m x) ≠ 0` (`aₘ` the real coefficients of
`f ⊗ χ_D`, `|aₘ| ≤ C m²`, `x = 2π/√(N D²)`). Then

  **`ord_{s=1} L(f ⊗ χ_D, s) = π_D + 2·[t_D = 0]`.** -/
theorem analyticOrderAt_twist_eq_parity_add_two_mul (A : Amplitude hD f)
    (hA : A.ClassicalInput) (hf : HasRootNumber f N 1) (ha1 : (qExpansion 1 f).coeff 1 ≠ 0)
    (hneg : D < 0) (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = A.parity)
    (hL : ModularForm.L two_pos f 1 ≠ 0) {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ m, (qExpansion 1 (twistChiD N hD f)).coeff m = (c m : ℂ))
    (hb : ∀ m : ℕ, |c m| ≤ C * (m : ℝ) ^ 2)
    (hS : A.vanishes → TwistSeriesCert N D c (parityBit hD N + 2)) :
    analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 =
      (parityBit hD N + 2 * A.ampBit : ℕ) := by
  cases A with
  | inl G =>
    simp only [Amplitude.parity, Sum.elim_inl] at hπ
    by_cases ht : G.t = 0
    · have hv : Amplitude.vanishes (Sum.inl G : Amplitude hD f) := ht
      rw [hπ, (Amplitude.ampBit_eq_one_iff (Sum.inl G : Amplitude hD f)).2 hv]
      have hS' := hS hv
      rw [hπ] at hS'
      exact G.analyticOrderAt_eq_two hf hneg hcop hπ hL ht hc hb hS'
    · have hv : ¬ Amplitude.vanishes (Sum.inl G : Amplitude hD f) := ht
      rw [hπ, (Amplitude.ampBit_eq_zero_iff (Sum.inl G : Amplitude hD f)).2 hv]
      exact G.analyticOrderAt_eq_zero (ne_zero_of_coeff_one_ne_zero ha1) ht
  | inr H =>
    simp only [Amplitude.parity, Sum.elim_inr] at hπ
    obtain ⟨hGZ, hGZ'⟩ := hA
    by_cases ht : H.IsTorsion
    · have hv : Amplitude.vanishes (Sum.inr H : Amplitude hD f) := ht
      rw [hπ, (Amplitude.ampBit_eq_one_iff (Sum.inr H : Amplitude hD f)).2 hv]
      have hS' := hS hv
      rw [hπ] at hS'
      exact H.analyticOrderAt_eq_three (hGZ ht) hf hneg hcop hπ hL ht hc hb hS'
    · have hv : ¬ Amplitude.vanishes (Sum.inr H : Amplitude hD f) := ht
      rw [hπ, (Amplitude.ampBit_eq_zero_iff (Sum.inr H : Amplitude hD f)).2 hv]
      exact H.analyticOrderAt_eq_one (hGZ' ht) hf hneg hcop hπ ht

end TauTrack.RankLadder
