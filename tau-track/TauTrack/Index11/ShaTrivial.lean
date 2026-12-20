module

public import TauTrack.Index11.ShaEleven
public import TauTrack.Unramified.H1Torsion

/-!
# `Ш(11a1/ℚ) = 0`

`torsionBy_sha_curve11a2_eq_bot_of_prime` (`ShaEleven.lean`) gives `Ш(11a1/ℚ)[p] = 0` for every
prime `p`. The Shafarevich–Tate group is a subgroup of `H¹(G_ℚ, E(ℚˢ))`, the first cohomology of a
compact group with discrete coefficients, which is a torsion group
(`TauTrack.Unramified.isAddTorsion_H1`). A subgroup of a torsion group with no element of prime
order is trivial, so `Ш(11a1/ℚ) = 0`. In particular it is finite, and the leading-coefficient
clause of `WeierstrassCurve.BirchSwinnertonDyer`, which is quantified over `[Finite E.sha]`, holds
with no finiteness hypothesis.

## Main results

* `eq_zero_of_isOfFinAddOrder_of_torsionBy_prime`, `eq_bot_of_torsionBy_prime_eq_bot`: an element
  of finite order in a group with `A[p] = 0` for every prime `p` is zero; a subgroup `S` of a
  torsion group with `S[p] = 0` for every prime `p` is trivial.
* `sha_curve11a2_eq_bot`: **`Ш(11a1/ℚ) = 0`.**
* `finite_sha_curve11a2`, `natCard_sha_curve11a2`: `Ш(11a1/ℚ)` is finite, of order `1`.
* `leadingCoeff_curve11a2_eq_bsdQuotient`: the leading Taylor coefficient at `s = 1` of every
  continuation of `L(11a1, s)` is the Birch–Swinnerton-Dyer quotient.
* `bsdQuotient_curve11a2_eq_period_div_five`, `leadingCoeff_curve11a2_eq_period_div_five`,
  `L_curve11a2_one_eq_bsdQuotient`: the quotient is `Ω(11a1) / 5`, the order of vanishing is `0`,
  and `L(11a1, 1) = Ω(11a1) / 5` is the Birch–Swinnerton-Dyer quotient.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.WorkedExamples

namespace TauTrack.Index11

open TauTrack.S48 TauTrack.S52 TauTrack.Kolyvagin TauTrack.BSDLadder
open TauTrack.BSDLadder.Level11BSDConsolidation TauTrack.Unramified

/-! ### Torsion groups with no element of prime order -/

/-- In an abelian group with `A[p] = 0` for every prime `p`, an element of finite order is zero:
if `x ≠ 0` has order `n` and the prime `p` divides `n`, then `(n / p) • x` has order `p`. -/
theorem eq_zero_of_isOfFinAddOrder_of_torsionBy_prime {A : Type*} [AddCommGroup A]
    (h : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy A p = ⊥) {x : A} (hx : IsOfFinAddOrder x) :
    x = 0 := by
  by_contra hx0
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (AddMonoid.addOrderOf_eq_one_iff.not.mpr hx0)
  have hord : addOrderOf ((addOrderOf x / p) • x) = p :=
    addOrderOf_nsmul_addOrderOf_sub hx.addOrderOf_pos.ne' hpx
  have hnsmul : p • ((addOrderOf x / p) • x) = 0 := by
    have h0 := addOrderOf_nsmul_eq_zero ((addOrderOf x / p) • x)
    rwa [hord] at h0
  have hmem : (addOrderOf x / p) • x ∈ AddSubgroup.torsionBy A p :=
    AddSubgroup.torsionBy.nsmul_iff.2 hnsmul
  rw [h p hp, AddSubgroup.mem_bot] at hmem
  rw [hmem, addOrderOf_zero] at hord
  exact hp.one_lt.ne hord

/-- **A subgroup of a torsion group with no `p`-torsion for any prime `p` is trivial.** -/
theorem eq_bot_of_torsionBy_prime_eq_bot {A : Type*} [AddCommGroup A] (hA : IsAddTorsion A)
    (S : AddSubgroup A) (h : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy S p = ⊥) : S = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have hfin : IsOfFinAddOrder (⟨x, hx⟩ : S) :=
    (AddSubmonoid.isOfFinAddOrder_coe (H := S.toAddSubmonoid) (x := ⟨x, hx⟩)).1 (hA x)
  exact congrArg Subtype.val (eq_zero_of_isOfFinAddOrder_of_torsionBy_prime h hfin)

/-! ### The Shafarevich–Tate group of 11a1 -/

/-- `H¹(G_ℚ, E(ℚˢ))` is a torsion group, for `E` the curve 11a1: the absolute Galois group is
compact and the coefficients are discrete. -/
theorem isAddTorsion_H1_curve11a2 :
    IsAddTorsion (ContCohomology.H1 (AbsoluteGaloisGroup ℚ) (curve11a2.baseChange ℚ).PointCoeff) :=
  isAddTorsion_H1 (AbsoluteGaloisGroup ℚ) (curve11a2.baseChange ℚ).PointCoeff

/-- **`Ш(11a1/ℚ) = 0`.** -/
theorem sha_curve11a2_eq_bot : (curve11a2.baseChange ℚ).sha = ⊥ :=
  eq_bot_of_torsionBy_prime_eq_bot isAddTorsion_H1_curve11a2 (curve11a2.baseChange ℚ).sha
    fun _ hp ↦ torsionBy_sha_curve11a2_eq_bot_of_prime hp

/-- **`Ш(11a1/ℚ)` is finite.** -/
instance finite_sha_curve11a2 : Finite (curve11a2.baseChange ℚ).sha := by
  rw [sha_curve11a2_eq_bot]
  infer_instance

/-- **`#Ш(11a1/ℚ) = 1`.** -/
theorem natCard_sha_curve11a2 : Nat.card (curve11a2.baseChange ℚ).sha = 1 := by
  rw [sha_curve11a2_eq_bot]
  exact AddSubgroup.card_bot

/-! ### The leading coefficient, with no finiteness hypothesis -/

/-- **The leading-coefficient clause of the Birch–Swinnerton-Dyer conjecture for 11a1**, with no
finiteness hypothesis: for every continuation `F` of `L(11a1, s)` to a domain containing `1`, the
leading Taylor coefficient of `F` at `s = 1` is the Birch–Swinnerton-Dyer quotient. -/
theorem leadingCoeff_curve11a2_eq_bsdQuotient ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ (curve11a2.baseChange ℚ).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    iteratedDeriv (analyticOrderNatAt F 1) F 1 / (analyticOrderNatAt F 1).factorial =
      (curve11a2.baseChange ℚ).bsdQuotient :=
  birchSwinnertonDyer_curve11a2.leadingCoeff_eq_bsdQuotient hF h₁

/-- **The Birch–Swinnerton-Dyer quotient of 11a1 is `Ω(11a1) / 5`.** -/
theorem bsdQuotient_curve11a2_eq_period_div_five :
    (curve11a2.baseChange ℚ).bsdQuotient = (curve11a2.baseChange ℚ).minimalRealPeriod / 5 := by
  rw [bsdQuotient_curve11a2, natCard_sha_curve11a2, Nat.cast_one, mul_one]

/-- Every continuation of `L(11a1, s)` to a domain containing `1` has order of vanishing `0`
there. -/
theorem analyticOrderNatAt_curve11a2 ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ (curve11a2.baseChange ℚ).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : analyticOrderNatAt F 1 = 0 := by
  rw [birchSwinnertonDyer_curve11a2.analyticOrderNatAt_eq_finrank hF h₁, finrank_point_curve11a2]

/-- **`L(11a1, 1)` is the Birch–Swinnerton-Dyer quotient**, for every continuation of the
`L`-series to a domain containing `1`. -/
theorem L_curve11a2_one_eq_bsdQuotient ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ (curve11a2.baseChange ℚ).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) : F 1 = (curve11a2.baseChange ℚ).bsdQuotient :=
  birchSwinnertonDyer_curve11a2.apply_one_eq_bsdQuotient hF h₁ finrank_point_curve11a2

/-- **The leading coefficient of `L(11a1, s)` at `s = 1` is `Ω(11a1) / 5`**, with no finiteness
hypothesis. -/
theorem leadingCoeff_curve11a2_eq_period_div_five ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄
    (hF : LSeries.IsContinuationOn ((↑) ∘ (curve11a2.baseChange ℚ).LFunction) F U)
    (h₁ : (1 : ℂ) ∈ U) :
    iteratedDeriv (analyticOrderNatAt F 1) F 1 / (analyticOrderNatAt F 1).factorial =
      (((curve11a2.baseChange ℚ).minimalRealPeriod / 5 : ℝ) : ℂ) := by
  rw [leadingCoeff_curve11a2_eq_bsdQuotient hF h₁, bsdQuotient_curve11a2_eq_period_div_five]

end TauTrack.Index11
