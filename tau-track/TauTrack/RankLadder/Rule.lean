/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankLadder.Analytic
import TauTrack.RankTwoTwist.Rule
import TauTrack.RankThree.Rule
import TauTrack.Corners.Twists.RankZero

/-!
# The ladder rule: weak BSD on the rungs `rank = π_D + 2·[t_D = 0]`

Let `f ∈ S₂(Γ₀(N))` have root number `+1` and `L(f, 1) ≠ 0`, `D < 0` a fundamental discriminant
prime to `N`, and `E/ℚ` a curve with `aₙ(E) = χ_D(n) aₙ(f)`, so that `L(E, s) = L(f ⊗ χ_D, s)`.

* `LadderCertificate`: the per-curve data of one rung: the parity bit `p` with
  `χ_D(−N) = (−1)^p`, the amplitude bit `a`, the rung certificate `RungCert p a`

  | `(p, a)` | certificate                                         |
  |----------|-----------------------------------------------------|
  | `(0, 0)` | `L(F, 1) ≠ 0`                                       |
  | `(1, 0)` | `L′(F, 1) ≠ 0`                                      |
  | `(0, 1)` | `L(F, 1) = 0` and `Σ aₘ K₂(m x) > 0`                |
  | `(1, 1)` | `L′(F, 1) = 0` and `Σ aₘ K₃(m x) > 0`               |

  (`F = f ⊗ χ_D`, `x = 2π/√(N D²)`, `K_k` of `Deriv.lean`), and `rank E(ℚ) = p + 2a`.
* `LadderCertificate.ord_eq_parity_add_two_mul`: **`ord_{s=1} L(E, s) = p + 2a`**.
* `weakBSD_of_ladderCertificate`: **weak BSD for `E`**, by the corpus's rules:
  rung `0` by `Corners.Twists.weakBSD_of_analyticRankZeroTwist`, rung `2` by
  `RankTwoTwist.Rule.weakBSD_of_grossTwistCertificate`, rung `3` by
  `RankThree.weakBSD_of_rankThreeCertificate`, rung `1` by `weakBSD_of_rankOneTwist` below (the
  corpus's rank-one rule `TwistFamily.weakBSD_of_twist` is the case `D = −8`).
* `LadderCertificate.ofGrossTwistCertificate`, `ofRankThreeCertificate`,
  `ofHeegnerTwistCertificate`: the corpus's rung-`2` and rung-`3` certificates as ladder
  certificates (the last from a Heegner system with torsion trace and `RankThree.GrossZagier`).
* `weakBSD_of_grossTwistCertificate_of_grossDatum`, `weakBSD_of_heegnerTwistCertificate_of_rule`:
  the corpus's rung-`2` and rung-`3` certificates through the rule `weakBSD_of_amplitude`.
* `LadderCertificate.ofAmplitude`, `weakBSD_of_amplitude`: **the rule at the level of curves**:
  from an amplitude datum (`Analytic.lean`: Gross's formula when `N` is inert, a Heegner system
  with the two directions of Gross–Zagier when `N` splits), the certificate
  `Σ aₘ K_{π+2}(m x) > 0` when the amplitude vanishes, and `rank E(ℚ) = π_D + 2·[t_D = 0]`,
  weak BSD holds for `E`.
* `RungCertificate`, `weakBSD_of_rungCertificate`: **rung `π + 2j` for every `j`**: if
  `L^{(π+2i)}(F, 1) = 0` for `i < j`, `Σ aₘ K_{π+2j}(m x) > 0` and `rank E(ℚ) = π + 2j`, weak BSD
  holds for `E` (`Deriv.analyticOrderAt_L_eq_ladder`).
* `weakBSD_of_rungFour`, `weakBSD_of_rungFive`, and `weakBSD_of_rungFour_of_grossDatum`,
  `weakBSD_of_rungFive_of_heegnerDatum`: rungs `4` and `5`, where the amplitude supplies the
  first vanishing (`L(F, 1) = 0`, resp. `L′(F, 1) = 0`) and the second (`L″(F, 1) = 0`, resp.
  `L‴(F, 1) = 0`) is a hypothesis.
-/

open UpperHalfPlane hiding I
open Complex TauCeti TauCeti.Multiquadratic TauCeti.BinaryQuadraticForm ModularForm
  CongruenceSubgroup Matrix.SpecialLinearGroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.TwistFamily.DerivSeries (xN xN_pos)
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD qExpansion_twistChiD_coeff)
open TauTrack.RankThree (GrossZagier RankThreeCertificate HeegnerTwistCertificate
  weakBSD_of_rankThreeCertificate)
open TauTrack.RankTwoTwist.Rule (GrossTwistCertificate weakBSD_of_grossTwistCertificate)
open TauTrack.Corners.Twists (AnalyticRankZeroTwist weakBSD_of_analyticRankZeroTwist)

noncomputable section

namespace TauTrack.RankLadder

/-! ### 1. Curves whose `L`-function is a twist -/

section TwistCurve

variable {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs] {hD : Int.IsFundamentalDiscr D}
  {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} {E : WeierstrassCurve ℚ}

/-- `aₙ(E)` is the `n`-th coefficient of `f ⊗ χ_D`. -/
theorem coeff_twist_eq (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    (n : ℕ) : (E.LFunction n : ℂ) = (qExpansion 1 (twistChiD N hD f)).coeff n := by
  rw [qExpansion_twistChiD_coeff, hcoeff]

theorem coeff_twist_real
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n) (m : ℕ) :
    (qExpansion 1 (twistChiD N hD f)).coeff m = ((E.LFunction m : ℝ) : ℂ) := by
  rw [← coeff_twist_eq hcoeff m]
  push_cast
  rfl

omit [NeZero N] [NeZero D.natAbs] in
/-- `a₁(f) = a₁(E) = 1`. -/
theorem coeff_one_eq_one
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n) :
    (qExpansion 1 f).coeff 1 = 1 := by
  have h := hcoeff 1
  rw [E.isMultiplicative_LFunction.map_one, Nat.cast_one, map_one, one_mul] at h
  exact_mod_cast h.symm

omit [NeZero N] [NeZero D.natAbs] in
theorem coeff_one_ne_zero
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n) :
    (qExpansion 1 f).coeff 1 ≠ 0 := by
  rw [coeff_one_eq_one hcoeff]
  exact one_ne_zero

/-- **`L(E, s)` has an entire continuation.** -/
theorem exists_isContinuationOn_univ_twist
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n) :
    ∃ G, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) G Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff (twistChiD N hD f)
  rw [strictWidthInfty_Gamma1] at h
  have ha : (fun m ↦ (qExpansion 1 (twistChiD N hD f)).coeff m) = ((↑) ∘ E.LFunction : ℕ → ℂ) := by
    funext m
    exact (coeff_twist_eq hcoeff m).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **Every continuation of `L(E, s)` agrees with `L(f ⊗ χ_D, s)` on its domain.** -/
theorem continuation_eq_L_twist
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    {G : ℂ → ℂ} {U : Set ℂ} (hG : LSeries.IsContinuationOn ((↑) ∘ E.LFunction) G U) :
    Set.EqOn G (ModularForm.L two_pos (twistChiD N hD f)) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hG
    (CuspForm.differentiable_L two_pos (twistChiD N hD f)) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos (twistChiD N hD f) (s := s)
    (by norm_num; linarith)
  rw [strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos (twistChiD N hD f) s =
      LSeries (fun m ↦ (qExpansion 1 (twistChiD N hD f)).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact (coeff_twist_eq hcoeff m).symm

/-- **Weak BSD for `E` from `ord_{s=1} L(f ⊗ χ_D, s) = rank E(ℚ)`.** -/
theorem weakBSD_of_twist_of_analyticOrderAt
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    (hord : analyticOrderAt (ModularForm.L two_pos (twistChiD N hD f)) 1 =
      Module.finrank ℤ E.toAffine.Point) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD E.toAffine :=
  TauTrack.BSDBridge.weakBSD_of_analyticOrderAt_eq_finrank E
    (exists_isContinuationOn_univ_twist hcoeff) fun _ _ hG h₁ ↦ by
      have hev := Filter.eventuallyEq_of_mem (hG.isOpen.mem_nhds h₁)
        (continuation_eq_L_twist hcoeff hG)
      rw [analyticOrderAt_congr hev, hord]

/-- **The rank-one rule for any discriminant**: if `f ⊗ χ_D` has root number `−1`
(`χ_D(−N) = −1`), `L′(f ⊗ χ_D, 1) ≠ 0` and `rank E(ℚ) = 1`, weak BSD holds for `E`. The case
`D = −8` is the corpus's `TwistFamily.weakBSD_of_twist`. -/
theorem weakBSD_of_rankOneTwist (hf : HasRootNumber f N 1) (hcop : Nat.Coprime N D.natAbs)
    (hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = -1)
    (hL' : deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 ≠ 0)
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    (hrank : Module.finrank ℤ E.toAffine.Point = 1) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD E.toAffine := by
  have h := twistChiD_hasRootNumber hD hf hcop
  rw [hχ, one_mul, Int.cast_neg, Int.cast_one] at h
  refine weakBSD_of_twist_of_analyticOrderAt hcoeff ?_
  rw [hrank, Nat.cast_one]
  exact (analyticOrderAt_L_eq_one_iff _).2
    ⟨TauTrack.RankThree.L_one_eq_zero (hasRootNumber_neg_one_iff.1 h), hL'⟩

end TwistCurve

/-- **The parity bit from the sign**: if `χ_D(−N) = (−1)^p` with `p ≤ 1`, then `p = π_D`. -/
theorem parityBit_eq_of_chi_neg {N : ℕ} {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) {p : ℕ} (hp : p ≤ 1)
    (h : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = (-1) ^ p) :
    parityBit hD N = p := by
  rw [chi_neg_eq_neg_one_pow_parityBit hD hneg hcop] at h
  have h2 := parityBit_le_one (N := N) hD
  interval_cases p <;> interval_cases hq : parityBit hD N <;> simp_all

/-! ### 2. The ladder certificate, rungs `0` to `3` -/

/-- **The rung certificate** at parity `p` and amplitude bit `a`, for `F = f ⊗ χ_D` and
`x = 2π/√(N D²)`: `(0, 0)` `L(F, 1) ≠ 0`; `(0, 1)` `L(F, 1) = 0` and `Σ aₘ K₂(m x) > 0`;
`(1, 0)` `L′(F, 1) ≠ 0`; `(1, 1)` `L′(F, 1) = 0` and `Σ aₘ K₃(m x) > 0`. -/
def RungCert (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (E : WeierstrassCurve ℚ) : ℕ → ℕ → Prop
  | 0, 0 => ModularForm.L two_pos (twistChiD N hD f) 1 ≠ 0
  | 0, _ => ModularForm.L two_pos (twistChiD N hD f) 1 = 0 ∧
      0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk 2 (m * xN (N * D.natAbs ^ 2))
  | _, 0 => deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 ≠ 0
  | _, _ => deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0 ∧
      0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk 3 (m * xN (N * D.natAbs ^ 2))

section RungCert

variable {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs] {hD : Int.IsFundamentalDiscr D}
  {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} {E : WeierstrassCurve ℚ}

theorem rungCert_zero_zero :
    RungCert N hD f E 0 0 ↔ ModularForm.L two_pos (twistChiD N hD f) 1 ≠ 0 := Iff.rfl

theorem rungCert_zero_one :
    RungCert N hD f E 0 1 ↔ ModularForm.L two_pos (twistChiD N hD f) 1 = 0 ∧
      0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk 2 (m * xN (N * D.natAbs ^ 2)) := Iff.rfl

theorem rungCert_one_zero :
    RungCert N hD f E 1 0 ↔ deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 ≠ 0 := Iff.rfl

theorem rungCert_one_one :
    RungCert N hD f E 1 1 ↔ deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0 ∧
      0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk 3 (m * xN (N * D.natAbs ^ 2)) := Iff.rfl

end RungCert

/-- **The ladder certificate** of a curve `E` with `L(E, s) = L(f ⊗ χ_D, s)`, on the rung
`(p, a)`: `rank E(ℚ) = p + 2a`. -/
structure LadderCertificate where
  /-- The level. -/
  N : ℕ
  [neZero_N : NeZero N]
  /-- The weight-two newform of level `N`. -/
  f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  /-- Root number `+1`: `f(−1/(Nz)) = −N z² f(z)`. -/
  hf : HasRootNumber f N 1
  /-- `L(f, 1) ≠ 0`. -/
  hL : ModularForm.L two_pos f 1 ≠ 0
  /-- The fundamental discriminant. -/
  D : ℤ
  [neZero_D : NeZero D.natAbs]
  hD : Int.IsFundamentalDiscr D
  hneg : D < 0
  hcop : Nat.Coprime N D.natAbs
  /-- The curve. -/
  E : WeierstrassCurve ℚ
  /-- `aₙ(E) = χ_D(n) aₙ(f)`. -/
  hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n
  /-- The parity bit. -/
  parity : ℕ
  hparity : parity ≤ 1
  /-- `χ_D(−N) = (−1)^p`: `f ⊗ χ_D` has root number `(−1)^p`. -/
  hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = (-1) ^ parity
  /-- The amplitude bit `[t_D = 0]`. -/
  amp : ℕ
  hamp : amp ≤ 1
  /-- The rung certificate. -/
  cert : RungCert N hD f E parity amp
  /-- The rank. -/
  hrank : Module.finrank ℤ E.toAffine.Point = parity + 2 * amp

namespace LadderCertificate

attribute [instance] neZero_N neZero_D

variable (C : LadderCertificate)

/-- The twisted form `F = f ⊗ χ_D`. -/
noncomputable abbrev F : CuspForm ((Gamma1 (C.N * C.D.natAbs ^ 2)).map (mapGL ℝ)) 2 :=
  twistChiD C.N C.hD C.f

/-- **The parity bit is `π_D`**: `p = [χ_D(N) = 1]`, i.e. `[N splits in ℚ(√D)]` for `N` prime. -/
theorem parity_eq_parityBit : C.parity = parityBit C.hD C.N :=
  (parityBit_eq_of_chi_neg C.hD C.hneg C.hcop C.hparity C.hχ).symm

/-- `f ⊗ χ_D` has root number `(−1)^p`. -/
theorem hasRootNumber_F : HasRootNumber C.F (C.N * C.D.natAbs ^ 2) ((-1) ^ C.parity) := by
  have h := twistChiD_hasRootNumber C.hD C.hf C.hcop
  rwa [C.hχ, one_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h

/-- Rung `0` as the corpus's `AnalyticRankZeroTwist`. -/
def toAnalyticRankZeroTwist (hp : C.parity = 0) (ha : C.amp = 0) : AnalyticRankZeroTwist where
  N := C.N
  f := C.f
  D := C.D
  hD := C.hD
  hL := by
    have h := C.cert
    rw [hp, ha] at h
    exact rungCert_zero_zero.1 h
  E := C.E
  hcoeff := C.hcoeff

/-- Rung `2` as the corpus's `GrossTwistCertificate`. -/
def toGrossTwistCertificate (hp : C.parity = 0) (ha : C.amp = 1) : GrossTwistCertificate where
  N := C.N
  f := C.f
  hf := hasRootNumber_one_iff.1 C.hf
  D := C.D
  hD := C.hD
  hcop := C.hcop
  hχ := by
    have h := C.hχ
    rwa [hp, pow_zero] at h
  hL := C.hL
  hGross := by
    have h := C.cert
    rw [hp, ha] at h
    rw [(rungCert_zero_one.1 h).1, mul_zero]
  E := C.E
  hcoeff := C.hcoeff
  hseries := by
    have h := C.cert
    rw [hp, ha] at h
    exact (rungCert_zero_one.1 h).2
  hrank := by rw [C.hrank, hp, ha]

/-- Rung `3` as the corpus's `RankThreeCertificate`. -/
def toRankThreeCertificate (hp : C.parity = 1) (ha : C.amp = 1) : RankThreeCertificate where
  N := C.N
  f := C.f
  hf := hasRootNumber_one_iff.1 C.hf
  D := C.D
  hD := C.hD
  hcop := C.hcop
  hχ := by
    have h := C.hχ
    rwa [hp, pow_one] at h
  hL' := by
    have h := C.cert
    rw [hp, ha] at h
    exact (rungCert_one_one.1 h).1
  E := C.E
  hcoeff := C.hcoeff
  hseries := by
    have h := C.cert
    rw [hp, ha] at h
    exact (rungCert_one_one.1 h).2
  hrank := by rw [C.hrank, hp, ha]

/-- **`ord_{s=1} L(f ⊗ χ_D, s) = p + 2a`.** Rungs `2` and `3` are the corpus's
`GrossTwistCertificate.analyticOrderAt_L_F` and `RankThreeCertificate.analyticOrderAt_L_F`. -/
theorem ord_eq_parity_add_two_mul :
    analyticOrderAt (ModularForm.L two_pos C.F) 1 = (C.parity + 2 * C.amp : ℕ) := by
  have hc := C.cert
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 C.hparity with hp | hp <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 C.hamp with ha | ha
  · rw [hp, ha] at hc ⊢
    exact (analyticOrderAt_L_eq_zero_iff _).2 (rungCert_zero_zero.1 hc)
  · rw [hp, ha]
    exact (C.toGrossTwistCertificate hp ha).analyticOrderAt_L_F
  · have hr := C.hasRootNumber_F
    rw [hp, pow_one] at hr
    rw [hp, ha] at hc ⊢
    exact (analyticOrderAt_L_eq_one_iff _).2
      ⟨TauTrack.RankThree.L_one_eq_zero (hasRootNumber_neg_one_iff.1 hr), rungCert_one_zero.1 hc⟩
  · rw [hp, ha]
    exact (C.toRankThreeCertificate hp ha).analyticOrderAt_L_F

/-- **`ord_{s=1} L(f ⊗ χ_D, s) = π_D + 2a`.** -/
theorem ord_eq_parityBit_add_two_mul :
    analyticOrderAt (ModularForm.L two_pos C.F) 1 = (parityBit C.hD C.N + 2 * C.amp : ℕ) := by
  rw [← C.parity_eq_parityBit]
  exact C.ord_eq_parity_add_two_mul

/-- **Every continuation of `L(E, s)` to an open set containing `1` vanishes there to order
`rank E(ℚ)`.** -/
theorem analyticOrderAt_continuation {G : ℂ → ℂ} {U : Set ℂ}
    (hG : LSeries.IsContinuationOn ((↑) ∘ C.E.LFunction) G U) (h₁ : (1 : ℂ) ∈ U) :
    analyticOrderAt G 1 = Module.finrank ℤ C.E.toAffine.Point := by
  have hev := Filter.eventuallyEq_of_mem (hG.isOpen.mem_nhds h₁)
    (continuation_eq_L_twist C.hcoeff hG)
  rw [analyticOrderAt_congr hev, C.ord_eq_parity_add_two_mul, C.hrank]

end LadderCertificate

/-- **The ladder rule**: weak BSD for the curve of a `LadderCertificate`, rung by rung by the
corpus's rules: rung `0` `weakBSD_of_analyticRankZeroTwist`, rung `1` `weakBSD_of_rankOneTwist`,
rung `2` `weakBSD_of_grossTwistCertificate`, rung `3` `weakBSD_of_rankThreeCertificate`. -/
theorem weakBSD_of_ladderCertificate (C : LadderCertificate) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD C.E.toAffine := by
  have hc := C.cert
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 C.hparity with hp | hp <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 C.hamp with ha | ha
  · exact weakBSD_of_analyticRankZeroTwist (C.toAnalyticRankZeroTwist hp ha)
      (by rw [C.hrank, hp, ha] : Module.finrank ℤ C.E.toAffine.Point = 0)
  · exact weakBSD_of_grossTwistCertificate (C.toGrossTwistCertificate hp ha)
  · rw [hp, ha] at hc
    refine weakBSD_of_rankOneTwist C.hf C.hcop ?_ (rungCert_one_zero.1 hc) C.hcoeff
      (by rw [C.hrank, hp, ha])
    have h := C.hχ
    rwa [hp, pow_one] at h
  · exact weakBSD_of_rankThreeCertificate (C.toRankThreeCertificate hp ha)

/-! ### 3. Constructors -/

namespace LadderCertificate

/-- **Rung `3` from a Heegner system** with torsion trace, given `RankThree.GrossZagier`
(`HeegnerTwistCertificate.deriv_L_F_eq_zero`). -/
def ofHeegnerTwistCertificate (H : HeegnerTwistCertificate) (hGZ : GrossZagier H.B) :
    LadderCertificate where
  N := H.N
  f := H.f
  hf := hasRootNumber_one_iff.2 H.hf
  hL := H.hL
  D := H.D
  hD := H.hD
  hneg := H.hneg
  hcop := H.hcop
  E := H.E
  hcoeff := H.hcoeff
  parity := 1
  hparity := le_rfl
  hχ := by rw [H.hχ, pow_one]
  amp := 1
  hamp := le_rfl
  cert := rungCert_one_one.2 ⟨H.deriv_L_F_eq_zero hGZ, H.hseries⟩
  hrank := H.hrank

/-- **Rung `2` from the corpus's `GrossTwistCertificate`.** -/
def ofGrossTwistCertificate (C : GrossTwistCertificate) (hneg : C.D < 0) : LadderCertificate where
  N := C.N
  f := C.f
  hf := hasRootNumber_one_iff.2 C.hf
  hL := C.hL
  D := C.D
  hD := C.hD
  hneg := hneg
  hcop := C.hcop
  E := C.E
  hcoeff := C.hcoeff
  parity := 0
  hparity := zero_le_one
  hχ := by rw [C.hχ, pow_zero]
  amp := 1
  hamp := le_rfl
  cert := rungCert_zero_one.2 ⟨C.L_F_one, C.hseries⟩
  hrank := C.hrank

/-- **Rung `3` from the corpus's `RankThreeCertificate`**, with `D < 0` and `L(f, 1) ≠ 0`. -/
def ofRankThreeCertificate (C : RankThreeCertificate) (hneg : C.D < 0)
    (hL : ModularForm.L two_pos C.f 1 ≠ 0) : LadderCertificate where
  N := C.N
  f := C.f
  hf := hasRootNumber_one_iff.2 C.hf
  hL := hL
  D := C.D
  hD := C.hD
  hneg := hneg
  hcop := C.hcop
  E := C.E
  hcoeff := C.hcoeff
  parity := 1
  hparity := le_rfl
  hχ := by rw [C.hχ, pow_one]
  amp := 1
  hamp := le_rfl
  cert := rungCert_one_one.2 ⟨C.hL', C.hseries⟩
  hrank := C.hrank

variable {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs] {hD : Int.IsFundamentalDiscr D}
  {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}

open scoped Classical in
/-- **The ladder certificate from an amplitude datum** (`Analytic.lean`): Gross's formula when
`N` is inert, a Heegner system with both directions of Gross–Zagier when `N` splits; the
`L^{(π+2)}` series certificate when the amplitude vanishes; and `rank E(ℚ) = π_D + 2·[t_D = 0]`. -/
def ofAmplitude (A : Amplitude hD f) (hA : A.ClassicalInput) (hf : HasRootNumber f N 1)
    (hL : ModularForm.L two_pos f 1 ≠ 0) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = A.parity) {E : WeierstrassCurve ℚ}
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    (hS : A.vanishes →
      0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk (parityBit hD N + 2) (m * xN (N * D.natAbs ^ 2)))
    (hrank : Module.finrank ℤ E.toAffine.Point = parityBit hD N + 2 * A.ampBit) :
    LadderCertificate where
  N := N
  f := f
  hf := hf
  hL := hL
  D := D
  hD := hD
  hneg := hneg
  hcop := hcop
  E := E
  hcoeff := hcoeff
  parity := parityBit hD N
  hparity := parityBit_le_one hD
  hχ := chi_neg_eq_neg_one_pow_parityBit hD hneg hcop
  amp := A.ampBit
  hamp := A.ampBit_le_one
  cert := by
    cases A with
    | inl G =>
      simp only [Amplitude.parity, Sum.elim_inl] at hπ
      by_cases ht : G.t = 0
      · have hv : Amplitude.vanishes (Sum.inl G : Amplitude hD f) := ht
        rw [hπ, (Amplitude.ampBit_eq_one_iff (Sum.inl G : Amplitude hD f)).2 hv]
        have hS' := hS hv
        rw [hπ] at hS'
        exact rungCert_zero_one.2 ⟨G.L_twist_eq_zero hL ht, hS'⟩
      · have hv : ¬ Amplitude.vanishes (Sum.inl G : Amplitude hD f) := ht
        rw [hπ, (Amplitude.ampBit_eq_zero_iff (Sum.inl G : Amplitude hD f)).2 hv]
        exact rungCert_zero_zero.2
          (G.central_values_ne_zero (ne_zero_of_coeff_one_ne_zero (coeff_one_ne_zero hcoeff)) ht).2
    | inr H =>
      simp only [Amplitude.parity, Sum.elim_inr] at hπ
      obtain ⟨hGZ, hGZ'⟩ := hA
      by_cases ht : H.IsTorsion
      · have hv : Amplitude.vanishes (Sum.inr H : Amplitude hD f) := ht
        rw [hπ, (Amplitude.ampBit_eq_one_iff (Sum.inr H : Amplitude hD f)).2 hv]
        have hS' := hS hv
        rw [hπ] at hS'
        exact rungCert_one_one.2 ⟨H.deriv_L_twist_eq_zero (hGZ ht) hf hneg hcop hπ hL ht, hS'⟩
      · have hv : ¬ Amplitude.vanishes (Sum.inr H : Amplitude hD f) := ht
        rw [hπ, (Amplitude.ampBit_eq_zero_iff (Sum.inr H : Amplitude hD f)).2 hv]
        exact rungCert_one_zero.2 (H.deriv_L_twist_ne_zero (hGZ' ht) hf hneg hcop hπ ht)
  hrank := hrank

end LadderCertificate

/-- **The rule at the level of curves** (STRUCTURES 1.323): for `E` with `L(E, s) = L(f ⊗ χ_D, s)`,
an amplitude datum with its classical input, the series certificate when the amplitude vanishes,
and `rank E(ℚ) = π_D + 2·[t_D = 0]`, weak BSD holds for `E`. -/
theorem weakBSD_of_amplitude {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs]
    {hD : Int.IsFundamentalDiscr D} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}
    (A : Amplitude hD f) (hA : A.ClassicalInput) (hf : HasRootNumber f N 1)
    (hL : ModularForm.L two_pos f 1 ≠ 0) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = A.parity) {E : WeierstrassCurve ℚ}
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    (hS : A.vanishes →
      0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk (parityBit hD N + 2) (m * xN (N * D.natAbs ^ 2)))
    (hrank : Module.finrank ℤ E.toAffine.Point = parityBit hD N + 2 * A.ampBit) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD E.toAffine :=
  weakBSD_of_ladderCertificate
    (LadderCertificate.ofAmplitude A hA hf hL hneg hcop hπ hcoeff hS hrank)

/-- The Heegner datum of a `HeegnerTwistCertificate`. -/
def _root_.TauTrack.RankThree.HeegnerTwistCertificate.toHeegnerDatum (C : HeegnerTwistCertificate) :
    HeegnerDatum C.hD C.f where
  W := C.W
  B := C.B
  hB := C.hB
  β := C.β
  hβ := C.hβ
  h := C.h
  Q := C.Q
  hQ := C.hQ

/-- **Rung `2` through the rule**: a `GrossTwistCertificate` whose vanishing comes from Gross's
formula with amplitude `0` gives weak BSD by `weakBSD_of_amplitude` (inert, `t_D = 0`). -/
theorem weakBSD_of_grossTwistCertificate_of_grossDatum (C : GrossTwistCertificate) (hneg : C.D < 0)
    (G : GrossInertDatum C.hD C.f) (ht : G.t = 0) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD C.E.toAffine := by
  have hπ : parityBit C.hD C.N = 0 :=
    parityBit_eq_of_chi_neg C.hD hneg C.hcop zero_le_one (by rw [C.hχ, pow_zero])
  have hv : Amplitude.vanishes (Sum.inl G : Amplitude C.hD C.f) := ht
  refine weakBSD_of_amplitude (Sum.inl G) trivial (hasRootNumber_one_iff.2 C.hf) C.hL hneg C.hcop
    hπ C.hcoeff (fun _ ↦ by rw [hπ]; exact C.hseries) ?_
  rw [hπ, (Amplitude.ampBit_eq_one_iff _).2 hv, C.hrank]

/-- **Rung `3` through the rule**: a `HeegnerTwistCertificate` (torsion Heegner trace) and
`RankThree.GrossZagier` give weak BSD by `weakBSD_of_amplitude` (split, `y_D` torsion). -/
theorem weakBSD_of_heegnerTwistCertificate_of_rule (C : HeegnerTwistCertificate)
    (hGZ : GrossZagier C.B) : TauTrack.BSDBridge.FormalConjectures.WeakBSD C.E.toAffine := by
  have hπ : parityBit C.hD C.N = 1 :=
    parityBit_eq_of_chi_neg C.hD C.hneg C.hcop le_rfl (by rw [C.hχ, pow_one])
  have hv : Amplitude.vanishes (Sum.inr C.toHeegnerDatum : Amplitude C.hD C.f) := C.htors
  refine weakBSD_of_amplitude (Sum.inr C.toHeegnerDatum)
    ⟨fun _ ↦ hGZ, fun hnt ↦ absurd C.htors hnt⟩ (hasRootNumber_one_iff.2 C.hf) C.hL C.hneg
    C.hcop hπ C.hcoeff (fun _ ↦ by rw [hπ]; exact C.hseries) ?_
  rw [hπ, (Amplitude.ampBit_eq_one_iff _).2 hv, C.hrank]

/-! ### 4. Every rung -/

/-- **The certificate of rung `p + 2j`**, for any `j`: the parity `p` with `χ_D(−N) = (−1)^p`, the
vanishing of `L^{(p+2i)}(f ⊗ χ_D, 1)` for `i < j`, the `L^{(p+2j)}` series certificate
`Σ aₘ K_{p+2j}(m x) > 0`, and `rank E(ℚ) = p + 2j`. -/
structure RungCertificate where
  /-- The level. -/
  N : ℕ
  [neZero_N : NeZero N]
  /-- The weight-two form of level `N`. -/
  f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2
  /-- Root number `+1`. -/
  hf : HasRootNumber f N 1
  /-- The fundamental discriminant. -/
  D : ℤ
  [neZero_D : NeZero D.natAbs]
  hD : Int.IsFundamentalDiscr D
  hcop : Nat.Coprime N D.natAbs
  /-- The curve. -/
  E : WeierstrassCurve ℚ
  /-- `aₙ(E) = χ_D(n) aₙ(f)`. -/
  hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n
  /-- The parity bit. -/
  parity : ℕ
  hparity : parity ≤ 1
  hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = (-1) ^ parity
  /-- The rung index. -/
  j : ℕ
  /-- `L^{(p+2i)}(f ⊗ χ_D, 1) = 0` for `i < j`. -/
  hvan : ∀ i < j, iteratedDeriv (parity + 2 * i) (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0
  /-- The `L^{(p+2j)}` certificate. -/
  hseries : 0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk (parity + 2 * j) (m * xN (N * D.natAbs ^ 2))
  /-- The rank. -/
  hrank : Module.finrank ℤ E.toAffine.Point = parity + 2 * j

namespace RungCertificate

attribute [instance] neZero_N neZero_D

variable (C : RungCertificate)

/-- **`ord_{s=1} L(f ⊗ χ_D, s) = p + 2j`** (`Deriv.analyticOrderAt_L_eq_ladder`). -/
theorem ord_eq : analyticOrderAt (ModularForm.L two_pos (twistChiD C.N C.hD C.f)) 1 =
    (C.parity + 2 * C.j : ℕ) := by
  have h := twistChiD_hasRootNumber C.hD C.hf C.hcop
  rw [C.hχ, one_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  exact analyticOrderAt_L_eq_ladder C.hparity h (one_mem_strictPeriods_Gamma1_map _)
    (coeff_twist_real C.hcoeff) (TauTrack.TwistFamily.abs_LFunction_le_sq C.E) C.j C.hvan
    C.hseries.ne'

/-- **`L^{(p+2j)}(f ⊗ χ_D, 1) = 2x Σ aₘ K_{p+2j}(m x) > 0`.** -/
theorem iteratedDeriv_eq_series :
    iteratedDeriv (C.parity + 2 * C.j) (ModularForm.L two_pos (twistChiD C.N C.hD C.f)) 1 =
      ((2 * xN (C.N * C.D.natAbs ^ 2) *
        ∑' m : ℕ, (C.E.LFunction m : ℝ) * Kk (C.parity + 2 * C.j)
          (m * xN (C.N * C.D.natAbs ^ 2)) : ℝ) : ℂ) := by
  have h := twistChiD_hasRootNumber C.hD C.hf C.hcop
  rw [C.hχ, one_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  have h' : HasRootNumber (twistChiD C.N C.hD C.f) (C.N * C.D.natAbs ^ 2)
      ((-1) ^ (C.parity + 2 * C.j)) := by
    rwa [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  exact iteratedDeriv_L_eq_series h' (one_mem_strictPeriods_Gamma1_map _)
    (coeff_twist_real C.hcoeff) (TauTrack.TwistFamily.abs_LFunction_le_sq C.E)
    (le_analyticOrderAt_of_ladder C.hparity h C.j C.hvan)

end RungCertificate

/-- **The rung-`j` rule**: weak BSD for the curve of a `RungCertificate`, for every `j`. -/
theorem weakBSD_of_rungCertificate (C : RungCertificate) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD C.E.toAffine :=
  weakBSD_of_twist_of_analyticOrderAt C.hcoeff (by rw [C.ord_eq, C.hrank])

/-! ### 5. Rungs `4` and `5` -/

section HigherRungs

variable {N : ℕ} [NeZero N] {D : ℤ} [NeZero D.natAbs] {hD : Int.IsFundamentalDiscr D}
  {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2} {E : WeierstrassCurve ℚ}

/-- **Rung `4`**: for `f ⊗ χ_D` of root number `+1` (`χ_D(−N) = 1`), if `L(f ⊗ χ_D, 1) = 0`,
`L″(f ⊗ χ_D, 1) = 0`, `Σ aₘ K₄(m x) > 0` and `rank E(ℚ) = 4`, weak BSD holds for `E`. -/
theorem weakBSD_of_rungFour (hf : HasRootNumber f N 1) (hcop : Nat.Coprime N D.natAbs)
    (hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = 1)
    (hL0 : ModularForm.L two_pos (twistChiD N hD f) 1 = 0)
    (hL2 : iteratedDeriv 2 (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0)
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    (hseries : 0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk 4 (m * xN (N * D.natAbs ^ 2)))
    (hrank : Module.finrank ℤ E.toAffine.Point = 4) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD E.toAffine :=
  weakBSD_of_rungCertificate
    { N := N, f := f, hf := hf, D := D, hD := hD, hcop := hcop, E := E, hcoeff := hcoeff,
      parity := 0, hparity := zero_le_one, hχ := by rw [hχ, pow_zero], j := 2
      hvan := fun i hi ↦ by
        interval_cases i
        · simpa using hL0
        · simpa using hL2
      hseries := hseries, hrank := hrank }

/-- **Rung `5`**: for `f ⊗ χ_D` of root number `−1` (`χ_D(−N) = −1`), if `L′(f ⊗ χ_D, 1) = 0`,
`L‴(f ⊗ χ_D, 1) = 0`, `Σ aₘ K₅(m x) > 0` and `rank E(ℚ) = 5`, weak BSD holds for `E`. -/
theorem weakBSD_of_rungFive (hf : HasRootNumber f N 1) (hcop : Nat.Coprime N D.natAbs)
    (hχ : fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) = -1)
    (hL1 : deriv (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0)
    (hL3 : iteratedDeriv 3 (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0)
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    (hseries : 0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk 5 (m * xN (N * D.natAbs ^ 2)))
    (hrank : Module.finrank ℤ E.toAffine.Point = 5) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD E.toAffine :=
  weakBSD_of_rungCertificate
    { N := N, f := f, hf := hf, D := D, hD := hD, hcop := hcop, E := E, hcoeff := hcoeff,
      parity := 1, hparity := le_rfl, hχ := by rw [hχ, pow_one], j := 2
      hvan := fun i hi ↦ by
        interval_cases i
        · simpa using hL1
        · simpa using hL3
      hseries := hseries, hrank := hrank }

/-- **Rung `4` from Gross's formula**: `N` inert, amplitude `t_D = 0` and `L(f, 1) ≠ 0` give
`L(f ⊗ χ_D, 1) = 0`; with `L″(f ⊗ χ_D, 1) = 0`, `Σ aₘ K₄(m x) > 0` and `rank E(ℚ) = 4`, weak BSD
holds for `E`. -/
theorem weakBSD_of_rungFour_of_grossDatum (G : GrossInertDatum hD f) (ht : G.t = 0)
    (hf : HasRootNumber f N 1) (hL : ModularForm.L two_pos f 1 ≠ 0) (hneg : D < 0)
    (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 0)
    (hL2 : iteratedDeriv 2 (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0)
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    (hseries : 0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk 4 (m * xN (N * D.natAbs ^ 2)))
    (hrank : Module.finrank ℤ E.toAffine.Point = 4) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD E.toAffine := by
  have hχ := chi_neg_eq_neg_one_pow_parityBit hD hneg hcop (N := N)
  rw [hπ, pow_zero] at hχ
  exact weakBSD_of_rungFour hf hcop hχ (G.L_twist_eq_zero hL ht) hL2 hcoeff hseries hrank

/-- **Rung `5` from a Heegner system**: `N` split, `y_D` torsion, `RankThree.GrossZagier` and
`L(f, 1) ≠ 0` give `L′(f ⊗ χ_D, 1) = 0`; with `L‴(f ⊗ χ_D, 1) = 0`, `Σ aₘ K₅(m x) > 0` and
`rank E(ℚ) = 5`, weak BSD holds for `E`. -/
theorem weakBSD_of_rungFive_of_heegnerDatum (H : HeegnerDatum hD f) (htors : H.IsTorsion)
    (hGZ : GrossZagier H.B) (hf : HasRootNumber f N 1) (hL : ModularForm.L two_pos f 1 ≠ 0)
    (hneg : D < 0) (hcop : Nat.Coprime N D.natAbs) (hπ : parityBit hD N = 1)
    (hL3 : iteratedDeriv 3 (ModularForm.L two_pos (twistChiD N hD f)) 1 = 0)
    (hcoeff : ∀ n : ℕ, (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n)
    (hseries : 0 < ∑' m : ℕ, (E.LFunction m : ℝ) * Kk 5 (m * xN (N * D.natAbs ^ 2)))
    (hrank : Module.finrank ℤ E.toAffine.Point = 5) :
    TauTrack.BSDBridge.FormalConjectures.WeakBSD E.toAffine := by
  have hχ := chi_neg_eq_neg_one_pow_parityBit hD hneg hcop (N := N)
  rw [hπ, pow_one] at hχ
  exact weakBSD_of_rungFive hf hcop hχ (H.deriv_L_twist_eq_zero hGZ hf hneg hcop hπ hL htors) hL3
    hcoeff hseries hrank

end HigherRungs

end TauTrack.RankLadder
