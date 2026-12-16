/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankThree.ThirdDeriv
import TauTrack.RankThree.Fricke
import TauTrack.RankThree.GrossZagier

/-!
# The rank-three rule: weak BSD for `f ⊗ χ_D` from Gross–Zagier, an `L‴` certificate and the rank

Let `f ∈ S₂(Γ₀(N))` satisfy `f(−1/(Nz)) = −N z² f(z)` (root number `+1`) and `L(f, 1) ≠ 0`; let
`D < 0` be a fundamental discriminant prime to `N` with `χ_D(−N) = −1` and `β² ≡ D (mod 4N)`; and
let `E/ℚ` be a curve with `aₙ(E) = χ_D(n) aₙ(f)`. Then `F = f ⊗ χ_D` has root number `−1`
(`twistChiD_fricke_neg`, Birch), so `L(F, 1) = 0`. If the Heegner trace `y_K` of a period bridge for
`f` has finite order, the Gross–Zagier formula (`GrossZagier`, a hypothesis) gives
`(L(f, s) L(F, s))′ = 0` at `s = 1`, hence `L(f, 1) L′(F, 1) = 0` and `L′(F, 1) = 0`. Then
`L″(F, 1) = 0` by the sign, and `L‴(F, 1) = 2x Σ aₘ K₃(m x)` with `x = 2π/√(N D²)`
(`ThirdDeriv.lean`); a certificate for `Σ aₘ K₃(m x) > 0` gives order of vanishing exactly three,
and with `rank E(ℚ) = 3` weak BSD follows.

* `RankThreeCertificate`, `weakBSD_of_rankThreeCertificate`: **the analytic core**, with
  `L′(F, 1) = 0` as a field.
* `HeegnerTwistCertificate`, `HeegnerTwistCertificate.deriv_L_F_eq_zero`: the per-curve data with
  a period bridge and a Heegner system of finite-order trace in place of `L′(F, 1) = 0`;
  **`GrossZagier B` gives `L′(F, 1) = 0`**.
* `weakBSD_of_heegnerTwistCertificate`: **weak BSD for `E`, given `GrossZagier`**.

This is the argument of J. Buhler, B. Gross and D. Zagier, *On the conjecture of Birch and
Swinnerton-Dyer for an elliptic curve of rank 3*, Math. Comp. 44 (1985), 473–481, for
`5077a1`: there the Heegner point is torsion, the Gross–Zagier formula (B. Gross and D. Zagier,
Invent. Math. 84 (1986)) gives `L′ = 0`, and the numerical value of `L‴(1)` gives order three.
-/

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic TauCeti.BinaryQuadraticForm ModularForm
  CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.TwistFamily.DerivSeries (xN xN_pos)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD qExpansion_twistChiD_coeff)

namespace TauTrack.RankThree

/-! ### 1. The analytic core -/

/-- **The analytic core of the rank-three rule.** A newform `f` of level `N` with root number
`+1`, a fundamental discriminant `D` prime to `N` with `χ_D(−N) = −1`, `L′(f ⊗ χ_D, 1) = 0`, a
curve `E` with `aₙ(E) = χ_D(n) aₙ(f)`, the `L‴` certificate `Σ aₘ K₃(m x) > 0` with
`x = 2π/√(N D²)`, and `rank E(ℚ) = 3`. -/
structure RankThreeCertificate where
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
  /-- `χ_D(−N) = −1`, so that `f ⊗ χ_D` has root number `−1`. -/
  hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = -1
  /-- `L′(f ⊗ χ_D, 1) = 0`. -/
  hL' : deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0
  /-- The curve. -/
  E : WeierstrassCurve ℚ
  /-- `aₙ(E) = χ_D(n) aₙ(f)`. -/
  hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n
  /-- The `L‴` certificate: `Σ aₘ K₃(m x) > 0`, `x = 2π/√(N D²)`. -/
  hseries : 0 < ∑' m : ℕ, (E.LFunction m : ℝ) * K3 (m * xN (N * D.natAbs ^ 2))
  /-- The rank. -/
  hrank : Module.finrank ℤ E.toAffine.Point = 3

namespace RankThreeCertificate

attribute [instance] neZero_N neZero_D

variable (C : RankThreeCertificate)

instance neZero_level : NeZero (C.N * C.D.natAbs ^ 2) :=
  ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero 2 (NeZero.ne _))⟩

/-- The twisted form `F = f ⊗ χ_D ∈ S₂(Γ₁(N D²))`. -/
noncomputable abbrev F : CuspForm ((Gamma1 (C.N * C.D.natAbs ^ 2)).map (mapGL ℝ)) 2 :=
  twistChiD C.N C.hD C.f

/-- `F(−1/(N D² z)) = N D² z² F(z)`: root number `−1`. -/
theorem fricke_F (z : ℍ) :
    C.F (frickeGL ℝ (C.N * C.D.natAbs ^ 2) • z) =
      ((C.N * C.D.natAbs ^ 2 : ℕ) : ℂ) * (z : ℂ) ^ 2 * C.F z :=
  twistChiD_fricke_neg C.hD C.f C.hf C.hcop C.hχ z

/-- **`L(f ⊗ χ_D, 1) = 0`** (the sign). -/
theorem L_F_one : ModularForm.L two_pos C.F 1 = 0 := L_one_eq_zero C.fricke_F

/-- `aₙ(E)` is the `n`-th coefficient of `F`. -/
theorem coeff_F (n : ℕ) : (C.E.LFunction n : ℂ) = (qExpansion 1 C.F).coeff n := by
  rw [qExpansion_twistChiD_coeff, C.hcoeff]

theorem coeff_F_real (m : ℕ) : (qExpansion 1 C.F).coeff m = ((C.E.LFunction m : ℝ) : ℂ) := by
  rw [← C.coeff_F m]
  push_cast
  rfl

/-- **`L″(f ⊗ χ_D, 1) = 0`.** -/
theorem deriv_deriv_L_F : deriv (deriv (ModularForm.L two_pos C.F)) 1 = 0 :=
  deriv_deriv_L_eq_zero C.fricke_F C.hL'

/-- **`L‴(f ⊗ χ_D, 1) = 2x Σ aₘ K₃(m x) > 0`.** -/
theorem deriv_deriv_deriv_L_F_pos :
    0 < (deriv (deriv (deriv (ModularForm.L two_pos C.F))) 1).re := by
  rw [deriv_deriv_deriv_L_eq_series C.fricke_F (one_mem_strictPeriods_Gamma1_map _)
    C.coeff_F_real (TauTrack.TwistFamily.abs_LFunction_le_sq C.E) C.hL', Complex.ofReal_re]
  exact mul_pos (mul_pos two_pos (xN_pos _)) C.hseries

/-- **`L(f ⊗ χ_D, s)` vanishes to order exactly three at `s = 1`.** -/
theorem analyticOrderAt_L_F : analyticOrderAt (ModularForm.L two_pos C.F) 1 = 3 :=
  analyticOrderAt_L_eq_three C.fricke_F (one_mem_strictPeriods_Gamma1_map _) C.coeff_F_real
    (TauTrack.TwistFamily.abs_LFunction_le_sq C.E) C.hL' C.hseries.ne'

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
exactly three.** -/
theorem analyticOrderAt_continuation {G : ℂ → ℂ} {U : Set ℂ}
    (hG : LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt G 1 = 3 := by
  have hev : G =ᶠ[nhds 1] ModularForm.L two_pos C.F :=
    Filter.eventuallyEq_of_mem (hG.isOpen.mem_nhds h₁) (C.continuation_eq_L hG)
  rw [analyticOrderAt_congr hev, C.analyticOrderAt_L_F]

end RankThreeCertificate

/-- **The analytic rank-three rule**: weak BSD for the curve of a `RankThreeCertificate`. Every
continuation of `L(E, s)` to an open set containing `1` vanishes there to order
`rank E(ℚ) = 3`. -/
theorem weakBSD_of_rankThreeCertificate (C : RankThreeCertificate) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD C.E.toAffine :=
  TauTrack.BSDBridge.weakBSD_of_analyticOrderAt_eq_finrank C.E C.exists_isContinuationOn_univ
    fun _ _ hG h₁ ↦ by rw [C.analyticOrderAt_continuation hG h₁, C.hrank]; rfl

/-! ### 2. Heegner points in place of `L′(F, 1) = 0` -/

/-- **The per-curve data of the rank-three rule.** The data of a `RankThreeCertificate` without
`L′(f ⊗ χ_D, 1) = 0`, together with `D < 0`, `L(f, 1) ≠ 0`, a period bridge `B` for an elliptic
curve `W` with `B.f = f`, a residue `β` with `β² ≡ D (mod 4N)`, a Heegner system `Q` (one Heegner
form `[a, b, c]`, `N ∣ a`, `b ≡ β (mod 2N)`, in each class of `Pic(O_K)`), and the finiteness of the
order of the Heegner trace `y = Σᵢ param(τ_{Qᵢ}) ∈ W(ℂ)`. -/
structure HeegnerTwistCertificate where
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
  /-- `K = ℚ(√D)` is imaginary quadratic. -/
  hneg : D < 0
  hcop : Nat.Coprime N D.natAbs
  /-- `χ_D(−N) = −1`, so that `f ⊗ χ_D` has root number `−1`. -/
  hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = -1
  /-- `L(f, 1) ≠ 0`. -/
  hL : ModularForm.L two_pos f 1 ≠ 0
  /-- The curve. -/
  E : WeierstrassCurve ℚ
  /-- `aₙ(E) = χ_D(n) aₙ(f)`. -/
  hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n
  /-- The `L‴` certificate: `Σ aₘ K₃(m x) > 0`, `x = 2π/√(N D²)`. -/
  hseries : 0 < ∑' m : ℕ, (E.LFunction m : ℝ) * K3 (m * xN (N * D.natAbs ^ 2))
  /-- The rank. -/
  hrank : Module.finrank ℤ E.toAffine.Point = 3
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
  /-- The Heegner trace has finite order. -/
  htors : ∃ m : ℕ, 0 < m ∧ m • heegnerTrace B Q = 0

namespace HeegnerTwistCertificate

attribute [instance] neZero_N neZero_D isElliptic_W

variable (C : HeegnerTwistCertificate)

/-- `L(f ⊗ χ_D, 1) = 0` (the sign). -/
theorem L_F_one : ModularForm.L two_pos (twistChiD C.N C.hD C.f) 1 = 0 :=
  haveI : NeZero (C.N * C.D.natAbs ^ 2) :=
    ⟨mul_ne_zero (NeZero.ne _) (pow_ne_zero 2 (NeZero.ne _))⟩
  L_one_eq_zero (twistChiD_fricke_neg C.hD C.f C.hf C.hcop C.hχ)

/-- **Gross–Zagier gives `L′(f ⊗ χ_D, 1) = 0`**: the derivative of `L(f, s) L(f ⊗ χ_D, s)` at `1`
is `L′(f, 1) · 0 + L(f, 1) · L′(f ⊗ χ_D, 1)`, and `L(f, 1) ≠ 0`. -/
theorem deriv_L_F_eq_zero (hGZ : GrossZagier C.B) :
    deriv (ModularForm.L two_pos (twistChiD C.N C.hD C.f)) 1 = 0 := by
  have h := hGZ C.D C.hD C.hneg C.hcop C.β C.hβ C.h C.Q C.hQ C.htors
  rw [C.hB, deriv_fun_mul ((CuspForm.differentiable_L two_pos C.f) 1)
    ((CuspForm.differentiable_L two_pos (twistChiD C.N C.hD C.f)) 1), C.L_F_one, mul_zero,
    zero_add] at h
  exact (mul_eq_zero.1 h).resolve_left C.hL

/-- The analytic core of a `HeegnerTwistCertificate`, given `GrossZagier`. -/
def toRankThreeCertificate (hGZ : GrossZagier C.B) : RankThreeCertificate where
  N := C.N
  f := C.f
  hf := C.hf
  D := C.D
  hD := C.hD
  hcop := C.hcop
  hχ := C.hχ
  hL' := C.deriv_L_F_eq_zero hGZ
  E := C.E
  hcoeff := C.hcoeff
  hseries := C.hseries
  hrank := C.hrank

end HeegnerTwistCertificate

/-- **The rank-three rule**: weak BSD for the curve of a `HeegnerTwistCertificate`, given the
Gross–Zagier formula for its period bridge. Every continuation of `L(E, s)` to an open set
containing `1` vanishes there to order `rank E(ℚ) = 3`. -/
theorem weakBSD_of_heegnerTwistCertificate (C : HeegnerTwistCertificate)
    (hGZ : GrossZagier C.B) : TauTrack.BSDBridge.FormalConjectures.WeakBSD C.E.toAffine :=
  weakBSD_of_rankThreeCertificate (C.toRankThreeCertificate hGZ)

end TauTrack.RankThree
