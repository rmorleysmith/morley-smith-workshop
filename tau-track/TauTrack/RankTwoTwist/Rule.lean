/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.SecondDeriv
public import TauTrack.GrossPrime.PrimeD
public import TauTrack.TwistFamily.TwistDeriv

/-!
# The rank-two rule: weak BSD for `f ⊗ χ_D` from Gross's formula, an `L″` certificate and the rank

Let `N` be a prime, `f ∈ S₂(Γ₀(N))` a newform with `f(−1/(Nz)) = −N z² f(z)` (root number `+1`),
`D` a fundamental discriminant prime to `N` with `χ_D(−N) = 1`, and `E/ℚ` a curve with
`aₙ(E) = χ_D(n) aₙ(f)`. Gross's formula (B. Gross, *Heights and the special values of
L-series*, 1987; `GrossPrime/`) at a pair `(N, D)` where the quaternion sum `Σ ψᵢ eᵢ(D)` vanishes
gives `L(f, 1) · L(f ⊗ χ_D, 1) = 0`, and at the eight levels of 1.315 another discriminant gives
`L(f, 1) ≠ 0`. This file turns the proof of `weakBSD_ETQ` (STRUCTURES 1.317) into a rule.

* `twistChiD_fricke`: **Birch's lemma for `F = f ⊗ χ_D`**: `F(−1/(N D² z)) = −N D² z² F(z)` when
  `χ_D(−N) = 1`; so `L(F, s)` has root number `+1`.
* `GrossTwistCertificate`: the per-curve data. Its fields are the newform and its Fricke relation,
  the discriminant, the two outputs of Gross's formula, the curve with its coefficient identity,
  the `L″` certificate `Σ aₘ K(m x) > 0` (`x = 2π/√(N D²)`, `SecondDeriv.lean`), and
  `rank E(ℚ) = 2`.
* `GrossTwistCertificate.analyticOrderAt_continuation`: **every continuation of `L(E, s)` to an
  open set containing `1` vanishes there to order exactly two**.
* `weakBSD_of_grossTwistCertificate`: **weak BSD for `E`**, proved once.

The second-derivative series is that of J. Buhler, B. Gross, D. Zagier (Math. Comp. 44 (1985)) and
J. Cremona (*Algorithms for modular elliptic curves*, §2.13).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.TwistFamily.DerivSeries (xN xN_pos)
open TauTrack.BSDLadder.Rank389 (K)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD qExpansion_twistChiD_coeff)

namespace TauTrack.RankTwoTwist.Rule

/-! ### 1. The twisted form -/

section Twisted

variable {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]

/-- `twistChiD` is Birch's twist `twistForm f χ_D` of `CentralValue32/TwistFrickeLevel.lean`. -/
theorem twistChiD_eq_twistForm (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) :
    twistChiD N hD f = TauTrack.CentralValue32.FrickeLevel.twistForm f (chiD hD) :=
  rfl

/-- **Birch's lemma for `F = f ⊗ χ_D`**: from `f(−1/(Nz)) = −N z² f(z)` and `χ_D(−N) = 1`,
`F(−1/(N D² z)) = −N D² z² F(z)`. -/
theorem twistChiD_fricke (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * f z)
    (hcop : Nat.Coprime N D.natAbs)
    (hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = 1) (z : ℍ) :
    twistChiD N hD f (frickeGL ℝ (N * D.natAbs ^ 2) • z) =
      -((N * D.natAbs ^ 2 : ℕ) : ℂ) * (z : ℂ) ^ 2 * twistChiD N hD f z := by
  rw [twistChiD_eq_twistForm, TauTrack.CentralValue32.FrickeLevel.twistForm_fricke_apply f hf
    (isPrimitive_fundamentalDiscriminantCharCast hD) (fundamentalDiscriminantCharCast_isQuadratic hD)
    hcop z, chiD, fundamentalDiscriminantCharCast_apply, hχ]
  push_cast
  ring

end Twisted

/-! ### 2. The certificate and the rule -/

/-- **The per-curve data of the rank-two rule.** A newform `f` of level `N` with root number `+1`,
a fundamental discriminant `D` with `χ_D(−N) = 1`, the two outputs of Gross's formula
(`L(f, 1) ≠ 0` and `L(f, 1) · L(f ⊗ χ_D, 1) = 0`), a curve `E` with `aₙ(E) = χ_D(n) aₙ(f)`, the
`L″` certificate `Σ aₘ K(m x) > 0` with `x = 2π/√(N D²)`, and `rank E(ℚ) = 2`. -/
structure GrossTwistCertificate where
  /-- The level. -/
  N : ℕ
  [neZero_N : NeZero N]
  /-- The weight-two newform of level `N`. -/
  f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  /-- `f(−1/(Nz)) = −N z² f(z)`: `f ∣ W_N = −f`, root number `+1`. -/
  hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = -(N : ℂ) * (z : ℂ) ^ 2 * f z
  /-- The fundamental discriminant. -/
  D : ℤ
  [neZero_D : NeZero D.natAbs]
  hD : Int.IsFundamentalDiscr D
  hcop : Nat.Coprime N D.natAbs
  /-- `χ_D(−N) = 1`, so that `f ⊗ χ_D` has root number `+1`. -/
  hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = 1
  /-- `L(f, 1) ≠ 0` (Gross's formula at another discriminant). -/
  hL : ModularForm.L two_pos f 1 ≠ 0
  /-- Gross's formula at a vanishing quaternion sum: `L(f, 1) · L(f ⊗ χ_D, 1) = 0`. -/
  hGross : ModularForm.L two_pos f 1 * ModularForm.L two_pos (twistChiD N hD f) 1 = 0
  /-- The curve. -/
  E : WeierstrassCurve ℚ
  /-- `aₙ(E) = χ_D(n) aₙ(f)`. -/
  hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n
  /-- The `L″` certificate: `Σ aₘ K(m x) > 0`, `x = 2π/√(N D²)`. -/
  hseries : 0 < ∑' m : ℕ, (E.LFunction m : ℝ) * K (m * xN (N * D.natAbs ^ 2))
  /-- The rank. -/
  hrank : Module.finrank ℤ E.toAffine.Point = 2

namespace GrossTwistCertificate

attribute [instance] neZero_N neZero_D

variable (C : GrossTwistCertificate)

instance neZero_level : NeZero (C.N * C.D.natAbs ^ 2) :=
  ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero 2 (NeZero.ne _))⟩

/-- The twisted form `F = f ⊗ χ_D ∈ S₂(Γ₁(N D²))`. -/
noncomputable abbrev F : CuspForm ((Gamma1 (C.N * C.D.natAbs ^ 2)).map (mapGL ℝ)) 2 :=
  twistChiD C.N C.hD C.f

/-- **`L(f ⊗ χ_D, 1) = 0`**. -/
theorem L_F_one : ModularForm.L two_pos C.F 1 = 0 :=
  (mul_eq_zero.mp C.hGross).resolve_left C.hL

/-- `aₙ(E)` is the `n`-th coefficient of `F`. -/
theorem coeff_F (n : ℕ) : (C.E.LFunction n : ℂ) = (qExpansion 1 C.F).coeff n := by
  rw [qExpansion_twistChiD_coeff, C.hcoeff]

theorem coeff_F_real (m : ℕ) : (qExpansion 1 C.F).coeff m = ((C.E.LFunction m : ℝ) : ℂ) := by
  rw [← C.coeff_F m]
  push_cast
  rfl

/-- **`L(F, s)` vanishes to order exactly two at `s = 1`.** -/
theorem analyticOrderAt_L_F : analyticOrderAt (ModularForm.L two_pos C.F) 1 = 2 :=
  SecondDeriv.analyticOrderAt_L_eq_two (twistChiD_fricke C.hD C.f C.hf C.hcop C.hχ)
    (one_mem_strictPeriods_Gamma1_map _) C.coeff_F_real
    (TauTrack.TwistFamily.abs_LFunction_le_sq C.E) C.L_F_one C.hseries.ne'

/-- **`L″(F, 1) > 0`.** -/
theorem deriv_deriv_L_F_pos : 0 < (deriv (deriv (ModularForm.L two_pos C.F)) 1).re := by
  rw [SecondDeriv.deriv_deriv_L_eq_series (twistChiD_fricke C.hD C.f C.hf C.hcop C.hχ)
    (one_mem_strictPeriods_Gamma1_map _) C.coeff_F_real
    (TauTrack.TwistFamily.abs_LFunction_le_sq C.E) C.L_F_one, Complex.ofReal_re]
  exact mul_pos (mul_pos two_pos (xN_pos _)) C.hseries

/-- **`L(E, s)` has an entire continuation.** -/
theorem exists_isContinuationOn_univ :
    ∃ G, LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff C.F
  rw [strictWidthInfty_Gamma1] at h
  have ha : (fun m ↦ (qExpansion 1 C.F).coeff m) = ((↑) ∘ C.E.LFunction : ℕ → ℂ) := by
    funext m
    exact (C.coeff_F m).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **Every continuation of `L(E, s)` agrees with `L(F, s)` on its domain.** -/
theorem continuation_eq_L {G : ℂ → ℂ} {U : Set ℂ}
    (hG : LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G U) :
    Set.EqOn G (ModularForm.L two_pos C.F) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hG
    (CuspForm.differentiable_L two_pos C.F) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos C.F (s := s) (by norm_num; linarith)
  rw [strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos C.F s = LSeries (fun m ↦ (qExpansion 1 C.F).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact (C.coeff_F m).symm

/-- **Every continuation of `L(E, s)` to an open set containing `1` vanishes there to order
exactly two.** -/
theorem analyticOrderAt_continuation {G : ℂ → ℂ} {U : Set ℂ}
    (hG : LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt G 1 = 2 := by
  have hev : G =ᶠ[nhds 1] ModularForm.L two_pos C.F :=
    Filter.eventuallyEq_of_mem (hG.isOpen.mem_nhds h₁) (C.continuation_eq_L hG)
  rw [analyticOrderAt_congr hev, C.analyticOrderAt_L_F]

end GrossTwistCertificate

/-- **The rank-two rule**: weak BSD for the curve of a `GrossTwistCertificate`. Every continuation
of `L(E, s)` to an open set containing `1` vanishes there to order `rank E(ℚ) = 2`. -/
theorem weakBSD_of_grossTwistCertificate (C : GrossTwistCertificate) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD C.E.toAffine :=
  TauTrack.BSDBridge.weakBSD_of_analyticOrderAt_eq_finrank C.E C.exists_isContinuationOn_univ
    fun _ _ hG h₁ ↦ by rw [C.analyticOrderAt_continuation hG h₁, C.hrank]; rfl

end TauTrack.RankTwoTwist.Rule
