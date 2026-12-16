/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.RankTwoTwist.Curve
import TauTrack.BSDLadder.Curve19a1
import TauTrack.GrossPrime.PrimeD
import TauTrack.TwistFamily.TwistLFunction

/-!
# `L(19a1 ⊗ χ₋₂₃, s)`: the coefficients, modularity and the entire continuation

Let `E = curveT : y² + y = x³ + x² − 4937x + 140415` (`Curve.lean`), `χ = χ₋₂₃` the character of
`ℚ(√−23)` (`chiT`, TauCeti's `fundamentalDiscriminantChar`), and `f₁₉` the newform of level 19
(`BSDLadder/Curve19a1.lean`).

* `varT_smul`: **`E` is the twist of `19a1` by `χ₋₂₃`**: TauCeti's integral twist
  `19a1.quadraticTwistOf 1 6` (`t² − 4n = −23`) is `y² − 23y = x³ − 23x² − 4761x + 179331`, and
  the change of variables `x ↦ x + 8`, `y ↦ y + 12` carries it to `E`.
* `frobeniusTrace_curveT_zmod`: **`a_p(E) = χ(p) a_p(19a1)` at every odd prime `p`**, good or bad
  (TauCeti's `frobeniusTrace_quadraticTwistOf`, `χ(p) = (−23/p)`).
* `LFunction_curveT`: **`aₙ(E) = χ(n) aₙ(19a1)` for every `n`**: at `2` both curves have good
  reduction and trace `0`; at `19` both are multiplicative (`a(19ᵉ) = a₁₉ᵉ`); at `23` the twist has
  additive reduction (`23² ∥ c₄`, `23⁶ ∥ Δ`), so `a(23ᵉ⁺¹) = 0 = χ(23)`; at the other primes the
  Hecke recurrence carries the twist.
* `formT`, `coeff_formT`: **modularity of `E`**: its `L`-coefficients are those of
  `F = f₁₉ ⊗ χ₋₂₃ ∈ S₂(Γ₁(19 · 23²))` (`twistChiD 19 fundT cusp19`, the form of Gross's formula in
  `GrossPrime/Q19GrossPrimeD.lean`).
* `exists_isContinuationOn_univ_ETQ`, `continuation_ETQ_eq_L`: **`L(E, s)` is entire** and every
  continuation agrees with `L(F, s)` on its domain.

The template is `TwistFamily/TwistLFunction.lean` (the twist by `χ₋₈`), with the additive prime
moved from `2` to `23`.
-/

open UpperHalfPlane hiding I
open Complex WeierstrassCurve TauCeti TauCeti.Multiquadratic ModularForm CongruenceSubgroup
  Matrix.SpecialLinearGroup ArithmeticFunction
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.BSDLadder.Level19 (curve19a1 E19Q cusp19 modularity19 Δ_curve19a1)
open scoped MatrixGroups

namespace TauTrack.RankTwoTwist

/-! ### The character `χ₋₂₃` -/

instance neZero_natAbs_neg_23 : NeZero (-23 : ℤ).natAbs := ⟨by decide⟩

theorem hDq23 : (-23 : ℤ) = -((23 : ℕ) : ℤ) := by norm_num

/-- `−23` is a fundamental discriminant. -/
theorem fundT : Int.IsFundamentalDiscr (-23) :=
  (TauTrack.GrossPrime.isPrimeDiscriminant_neg_prime (q := 23) (by norm_num) (by norm_num)
    hDq23).isFundamentalDiscr

/-- The character `χ₋₂₃`, with integer values. -/
noncomputable abbrev chiT : DirichletCharacter ℤ (-23 : ℤ).natAbs :=
  fundamentalDiscriminantChar (-23) fundT

instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

theorem fundamentalDiscriminantChar_natCast_of_eq {D : ℤ} (hDq : D = -(23 : ℤ))
    (hD : Int.IsFundamentalDiscr D) (n : ℕ) :
    fundamentalDiscriminantChar D hD ((n : ℕ) : ZMod D.natAbs) =
      TauTrack.GrossPrime.eulerChi 23 n := by
  have e : D = oddPrimeDiscriminant 23 := by
    rw [hDq, oddPrimeDiscriminant_def]; norm_num
  subst e
  rw [show ((n : ℕ) : ZMod (oddPrimeDiscriminant 23).natAbs) = ((n : ℤ) : ZMod _) by
      push_cast; rfl,
    fundamentalDiscriminantChar_oddPrimeDiscriminant (by decide),
    TauTrack.GrossPrime.legendreSym_eq_eulerChi (by norm_num)]

/-- **`χ₋₂₃(n) = (n/23)`**, computed by Euler's criterion. -/
theorem chiT_natCast (n : ℕ) :
    chiT (n : ZMod (-23 : ℤ).natAbs) = TauTrack.GrossPrime.eulerChi 23 n :=
  fundamentalDiscriminantChar_natCast_of_eq rfl fundT n

/-- `χ₋₂₃(p) = (−23/p)` at an odd prime. -/
theorem chiT_prime_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    chiT (p : ZMod (-23 : ℤ).natAbs) = legendreSym p (-23) := by
  rw [← fundamentalDiscriminantChar_natCast_eq_legendreSym fundT hp2]
  push_cast
  rfl

theorem chiT_sq_of_not_dvd {n : ℕ} (hn : n % 23 ≠ 0) :
    chiT (n : ZMod (-23 : ℤ).natAbs) ^ 2 = 1 := by
  rw [chiT_natCast, TauTrack.GrossPrime.eulerChi]
  simp only [hn, ↓reduceIte]
  split_ifs <;> norm_num

theorem chiT_two : chiT ((2 : ℕ) : ZMod (-23 : ℤ).natAbs) = 1 := by
  rw [chiT_natCast]; decide

theorem chiT_nineteen : chiT ((19 : ℕ) : ZMod (-23 : ℤ).natAbs) = -1 := by
  rw [chiT_natCast]; decide

theorem chiT_twentythree : chiT ((23 : ℕ) : ZMod (-23 : ℤ).natAbs) = 0 := by
  rw [chiT_natCast]; decide

/-- `χ₋₂₃` as a multiplicative arithmetic function. -/
noncomputable def chiTAF : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n = 0 then 0 else chiT n, by simp⟩

theorem chiTAF_apply {n : ℕ} (hn : n ≠ 0) : chiTAF n = chiT n := by
  simp [chiTAF, hn]

theorem isMultiplicative_chiTAF : chiTAF.IsMultiplicative := by
  refine ⟨by simp [chiTAF], fun {m n} _ ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [chiTAF]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [chiTAF]
  simp [chiTAF, hm, hn, mul_ne_zero hm hn]

/-! ### The twist model and the traces -/

/-- TauCeti's integral twist of `19a1` by `(t, n) = (1, 6)`, `t² − 4n = −23`. -/
abbrev twistModel : WeierstrassCurve ℤ := curve19a1.quadraticTwistOf 1 6

theorem twistModel_eq : twistModel = ⟨0, -23, -23, -4761, 179331⟩ := by
  ext <;> simp [quadraticTwistOf]

/-- The change of variables `x ↦ x + 8`, `y ↦ y + 12`. -/
def varT : VariableChange ℤ := ⟨1, 8, 0, 12⟩

/-- **`E` is the twist of `19a1` by `χ₋₂₃`.** -/
theorem varT_smul : varT • twistModel = curveT := by
  rw [twistModel_eq]
  ext <;> simp [varT, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆]

/-- **`a_p(E) = χ₋₂₃(p) a_p(19a1)` at every odd prime `p`**, good or bad. -/
theorem frobeniusTrace_curveT_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (curveT.map (Int.castRingHom (ZMod p))).frobeniusTrace =
      chiT (p : ZMod (-23 : ℤ).natAbs) *
        (curve19a1.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  rw [← varT_smul, ← map_variableChange, variableChange_frobeniusTrace, map_quadraticTwistOf,
    frobeniusTrace_quadraticTwistOf _ (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2),
    chiT_prime_eq_legendreSym hp2, legendreSym]
  congr 2
  simp only [map_one, map_ofNat]
  norm_num

/-! ### The coefficients -/

theorem Δ_curve19a1_eq : curve19a1.Δ = -6859 := Δ_curve19a1

theorem not_dvd_Δ_curveT {p : ℕ} (hp : p.Prime) (h19 : p ≠ 19) (h23 : p ≠ 23) :
    ¬ (p : ℤ) ∣ curveT.Δ := by
  rw [Δ_curveT_eq]
  intro h
  have h' : p ∣ 19 ^ 3 * 23 ^ 6 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  rcases (Nat.Prime.dvd_mul hp).mp h' with h | h
  · exact h19 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h))
  · exact h23 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h))

theorem not_dvd_Δ_curve19a1' {p : ℕ} (hp : p.Prime) (h19 : p ≠ 19) :
    ¬ (p : ℤ) ∣ curve19a1.Δ := by
  rw [Δ_curve19a1]
  intro h
  have h' : p ∣ 19 ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  exact h19 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h'))

/-- The trace of `E mod 2` is `0`: two affine points over `𝔽₂`. -/
theorem frobeniusTrace_curveT_two :
    (curveT.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 0 := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod 2 × ZMod 2 ↦
      equation_curveT_zmod_iff 2 q.1 q.2), Nat.card_zmod, Nat.card_eq_fintype_card]
  decide

/-- `a_p(E) = χ₋₂₃(p) a_p(19a1)` at every prime, `p = 2` included (`χ₋₂₃(2) = 1`). -/
theorem frobeniusTrace_curveT_zmod' (p : ℕ) [Fact p.Prime] :
    (curveT.map (Int.castRingHom (ZMod p))).frobeniusTrace =
      chiT (p : ZMod (-23 : ℤ).natAbs) *
        (curve19a1.map (Int.castRingHom (ZMod p))).frobeniusTrace := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [frobeniusTrace_curveT_two,
      TauTrack.BSDLadder.Level19.frobeniusTrace_curve19a1_two, mul_zero]
  · exact frobeniusTrace_curveT_zmod hp2

/-- **`aₙ(E) = χ₋₂₃(n) aₙ(19a1)` for every `n`.** -/
theorem LFunction_curveT (n : ℕ) :
    ETQ.LFunction n = chiT (n : ZMod (-23 : ℤ).natAbs) * E19Q.LFunction n := by
  have key : ETQ.LFunction = chiTAF.pmul E19Q.LFunction := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ ETQ.isMultiplicative_LFunction _
      (isMultiplicative_chiTAF.pmul E19Q.isMultiplicative_LFunction)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    rw [pmul_apply, chiTAF_apply (pow_ne_zero i hp.ne_zero), Nat.cast_pow,
      map_pow chiT (p : ZMod (-23 : ℤ).natAbs) i]
    have htr := frobeniusTrace_curveT_zmod' p
    by_cases hp23 : p = 23
    · subst hp23
      cases i with
      | zero => simp [E19Q.isMultiplicative_LFunction.map_one]
      | succ e =>
        rw [LFunction_baseChange_prime_pow_succ_of_additive curveT 23 (by norm_num)
          (by rw [Δ_curveT]; norm_num) (by rw [c₄_curveT]; norm_num)
          (by rw [Δ_curveT]; norm_num) e, chiT_twentythree, zero_pow (Nat.succ_ne_zero e),
          zero_mul]
    by_cases hp19 : p = 19
    · subst hp19
      rw [LFunction_baseChange_prime_pow_of_dvd curveT 19 (by rw [Δ_curveT]; norm_num)
          (by rw [Δ_curveT]; norm_num) i,
        LFunction_baseChange_prime_pow_of_dvd curve19a1 19 (by rw [Δ_curve19a1]; norm_num)
          (by rw [Δ_curve19a1]; norm_num) i, htr, mul_pow]
    · have hM' := not_dvd_Δ_curveT hp hp19 hp23
      have hE' := not_dvd_Δ_curve19a1' hp hp19
      have hc2 : chiT (p : ZMod (-23 : ℤ).natAbs) ^ 2 = 1 := by
        refine chiT_sq_of_not_dvd fun h ↦ hp23 ?_
        exact ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp
          (Nat.dvd_of_mod_eq_zero h)).symm
      induction i using Nat.twoStepInduction with
      | zero => simp [E19Q.isMultiplicative_LFunction.map_one]
      | one =>
        simp only [pow_one]
        rw [LFunction_baseChange_prime curveT p hM', LFunction_baseChange_prime curve19a1 p hE',
          htr]
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curveT p hM' e, ih0, ih1,
          LFunction_baseChange_prime_pow_add_two curve19a1 p hE' e, htr]
        set c : ℤ := chiT (p : ZMod (-23 : ℤ).natAbs)
        linear_combination (E19Q.LFunction (p ^ e) * (p : ℤ) * c ^ e) * hc2
  rw [key, pmul_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [chiTAF_apply hn]

/-! ### Modularity and the continuation -/

/-- **`F = f₁₉ ⊗ χ₋₂₃ ∈ S₂(Γ₁(19 · 23²))`**, the form of Gross's formula at `D = −23`. -/
noncomputable abbrev formT :
    CuspForm ((Gamma1 (19 * (-23 : ℤ).natAbs ^ 2)).map (mapGL ℝ)) 2 :=
  TauTrack.GrossZagier.RankinSelbergOne.twistChiD 19 fundT cusp19

/-- **Modularity of `E`**: `aₙ(E)` is the `n`-th coefficient of `f₁₉ ⊗ χ₋₂₃`. -/
theorem coeff_formT (n : ℕ) : (ETQ.LFunction n : ℂ) = (qExpansion 1 formT).coeff n := by
  rw [TauTrack.GrossZagier.RankinSelbergOne.qExpansion_twistChiD_coeff, ← modularity19,
    LFunction_curveT, chiD, fundamentalDiscriminantCharCast_apply]
  push_cast
  rfl

/-- **`L(E, s)` has an entire continuation.** -/
theorem exists_isContinuationOn_univ_ETQ :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ ETQ.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff formT
  rw [strictWidthInfty_Gamma1] at h
  have ha : (fun m ↦ (qExpansion 1 formT).coeff m) = ((↑) ∘ ETQ.LFunction : ℕ → ℂ) := by
    funext m
    exact (coeff_formT m).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

/-- **Every continuation of `L(E, s)` agrees with `L(f₁₉ ⊗ χ₋₂₃, s)` on its domain.** -/
theorem continuation_ETQ_eq_L {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ ETQ.LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos formT) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos formT) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos formT (s := s)
    (by norm_num; linarith)
  rw [strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos formT s =
      LSeries (fun m ↦ (qExpansion 1 formT).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact (coeff_formT m).symm

end TauTrack.RankTwoTwist
