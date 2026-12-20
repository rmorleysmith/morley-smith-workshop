module

public import TauTrack.Szpiro.RelaxedDual11
public import TauTrack.Szpiro.StrictSelmer11
public import TauTrack.Szpiro.ShaFive11
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Comparison

/-!
# `Ш(11a1)[5] = 0` and BSD for 11a1 from `Ш[3] = 0` and `Ш[p] = 0` (`p ≥ 7`)

**Theorem.** For Vélu's 5-isogeny `φ : E₃ = 11a3 → E₁ = 11a1` and its dual `φ̂`:

* `#Sel_φ(11a3) ≤ 5` (`natCard_selmerGroup_phi11_le`) and `Sel_φ̂(11a1) = 0`
  (`SelmerDual11`), so `#Sel_φ̂(11a1) · #Sel_φ(11a3) ≤ 5` (`card_selmerGroup_mul_le`); the bound
  is attained: `#Sel_φ(11a3) = 5` (`natCard_selmerGroup_phi11`), the image of `11a1(ℚ) ≅ ℤ/5`;
* **`Ш(11a1)[5] = 0`** (`torsionBy_sha_five_E11Q`);
* **BSD for 11a1** (`birchSwinnertonDyer_11a1`), with `Ш(11a1)[3] = 0` and `Ш(11a1)[p] = 0` for
  primes `p ≥ 7` as the only inputs.

## The argument

TauCeti's orthogonality bound (`relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le`,
the Greenberg–Wiles comparison as an inequality), for `φ̂` and `S = {5, 11}`, reads

  `[Sel_φ̂^S : Sel_φ̂] · [Sel_φ : Sel_φ,S] ≤ ∏_{v ∈ S} [H¹(ℚ_v, E₁[φ̂]) : H¹_φ̂(ℚ_v)]`,

since the dual of `φ̂` is `φ` (TauCeti `Isogeny.dual_dual`). The numbers:

* `Sel_φ̂ = 0` and `#Sel_φ̂^S = 25` (`RelaxedDual11`): the first factor is 25;
* `Sel_φ,S = 0` (`StrictSelmer11`): the second factor is `#Sel_φ`;
* the local indices are `≤ 5` at 5 and `≤ 25` at 11 (`LocalCondition11`: Cassels' formula with
  `φ^*ω₁ = ω₃` and the Tamagawa numbers `c₁₁(11a1) = 5`, `c₁₁(11a3) = 1`, `c₅ = 1`).

Hence `25 · #Sel_φ ≤ 125`. The descent sequences of `ShaFive11`
(`#Sel₅(11a1) = 5 · #Ш(11a1)[5]` and `#Sel₅ ≤ #Sel_φ̂ · #Sel_φ`) then give `Ш(11a1)[5] = 0`, and
`Ш(11a1)[2] = 0` is `Velu11`'s.

## Classical links

* `#Sel_φ̂(11a1) = 1`, `#Sel_φ(11a3) = 5` is the classical `5`-isogeny descent on `X₀(11)`
  (Cassels 1965; Fisher 2001). Its two kernels are the rational cusps `⟨(0, 0)⟩ ≅ ℤ/5` of
  `X₁(11)` and the Shimura subgroup `≅ μ₅` of `J₀(11)` (Mazur 1977).
* `Ш(11a1)[5] = 0` is the `5`-part of the BSD formula
  `L(E₁, 1)/Ω = 1/5 = #Ш · c₁₁ / #E₁(ℚ)² = #Ш · 5/25`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain TauCeti TauCeti.ContCohomology TauCeti.Isogeny
open TauCeti.WorkedExamples (curve11a2 curve11a3)
open scoped NumberField

namespace TauTrack.Szpiro.SelmerDual

open TauTrack.S48 TauTrack.S52 TauTrack.BSDLadder.Velu11 TauTrack.Szpiro.Places
open TauTrack.Szpiro.LocalCondition TauTrack.Szpiro.ShaFive

attribute [-instance] DivisionRing.toRatAlgebra

variable (τ : ∀ v : GlobalNumberFields.Place ℚ,
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)

/-- **`#Sel_φ(11a3) ≤ 5`** for Vélu's `φ : 11a3 → 11a1`. -/
theorem natCard_selmerGroup_phi11_le : Nat.card (phi11.selmerGroup τ) ≤ 5 := by
  classical
  have h := relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le phi11.dual τ
    ({Sum.inl placeFive, Sum.inl placeEleven} : Finset (GlobalNumberFields.Place ℚ))
  have hS : (({Sum.inl placeFive, Sum.inl placeEleven} : Finset (GlobalNumberFields.Place ℚ)) :
      Set (GlobalNumberFields.Place ℚ)) = Sum.inl '' S511 := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  have hne : (Sum.inl placeFive : GlobalNumberFields.Place ℚ) ≠ Sum.inl placeEleven :=
    fun h ↦ placeFive_ne_placeEleven (Sum.inl_injective h)
  rw [Finset.prod_pair hne, hS] at h
  rw [Isogeny.dual_dual, selmerGroup_dual_phi11_eq_bot, AddSubgroup.relIndex_bot_left] at h
  have hs : ((phi11.selmerStructure τ).strictAt (Sum.inl '' S511)).selmerGroup = ⊥ :=
    strictSelmer_eq_bot τ
  rw [hs, AddSubgroup.relIndex_bot_left] at h
  have h25 : Nat.card (relaxedSelmerDual τ) = 25 := natCard_relaxedSelmerDual τ
  rw [h25] at h
  have h5 : (phi11.dual.baseChange (GlobalNumberFields.Place.Completion
      (Sum.inl placeFive : GlobalNumberFields.Place ℚ))).localKummerCondition.index ≤ 5 :=
    index_localKummerCondition_dual_phi11_placeFive_le
  have h11 : (phi11.dual.baseChange (GlobalNumberFields.Place.Completion
      (Sum.inl placeEleven : GlobalNumberFields.Place ℚ))).localKummerCondition.index ≤ 25 :=
    index_localKummerCondition_dual_phi11_placeEleven_le
  have hle : 25 * Nat.card (phi11.selmerGroup τ) ≤ 25 * 5 :=
    calc 25 * Nat.card (phi11.selmerGroup τ) ≤ _ := h
      _ ≤ 5 * 25 := Nat.mul_le_mul h5 h11
      _ = 25 * 5 := by norm_num
  omega

/-- **`φ(E₃(ℚ)) = 0`**: `E₃(ℚ) = ⟨A⟩` has order 5 and `A ∈ ker φ`. -/
theorem range_pointMapHom_phi11_eq_bot : (Hom.ofIsogeny phi11).pointMapHom.range = ⊥ := by
  have hc : Nat.card W3.Point = 5 := S52.card_point_curve11a3
  have : Fact (Nat.card W3.Point).Prime := ⟨by rw [hc]; norm_num⟩
  have htop : AddSubgroup.zmultiples KernelPoint.A₀ = ⊤ :=
    (AddSubgroup.zmultiples KernelPoint.A₀).eq_bot_or_eq_top_of_prime_card.resolve_left
      fun h ↦ KernelPoint.A₀_ne_zero (AddSubgroup.zmultiples_eq_bot.1 h)
  have hker : KernelPoint.A₀ ∈ (Hom.ofIsogeny phi11).pointMapHom.ker :=
    (Hom.mem_ker_pointMapHom_iff _ _).2 KernelPoint.pointMap_phi11_A₀
  rw [eq_bot_iff]
  rintro _ ⟨P, rfl⟩
  have hP : P ∈ AddSubgroup.zmultiples KernelPoint.A₀ := htop ▸ AddSubgroup.mem_top P
  exact (AddSubgroup.zmultiples_le_of_mem hker hP : P ∈ _)

/-- **`#Sel_φ(11a3) ≥ 5`**: `11a1(ℚ)/φ(11a3(ℚ)) = 11a1(ℚ) ≅ ℤ/5` injects into `Sel_φ` (TauCeti
`kummerSelmerMap_injective`). -/
theorem five_le_natCard_selmerGroup_phi11 : 5 ≤ Nat.card (phi11.selmerGroup τ) := by
  classical
  have : Finite (phi11.selmerGroup τ) := phi11.finite_selmerGroup_place τ
  have hq : Nat.card (W1.Point ⧸ (Hom.ofIsogeny phi11).pointMapHom.range) = 5 := by
    rw [range_pointMapHom_phi11_eq_bot, Nat.card_congr QuotientAddGroup.quotientBot.toEquiv]
    exact card_point_curve11a2
  rw [← hq]
  exact Nat.card_le_card_of_injective _ (phi11.kummerSelmerMap_injective τ)

/-- **`#Sel_φ(11a3) = 5`.** -/
theorem natCard_selmerGroup_phi11 : Nat.card (phi11.selmerGroup τ) = 5 :=
  le_antisymm (natCard_selmerGroup_phi11_le τ) (five_le_natCard_selmerGroup_phi11 τ)

/-- **`#Sel_φ̂(11a1) · #Sel_φ(11a3) ≤ 5`**: the named input of round 8, now a theorem. -/
theorem card_selmerGroup_mul_le :
    Nat.card (phi11.dual.selmerGroup τ) * Nat.card (phi11.selmerGroup τ) ≤ 5 := by
  have h1 : Nat.card (phi11.dual.selmerGroup τ) = 1 := by
    rw [selmerGroup_dual_phi11_eq_bot]
    exact AddSubgroup.card_bot
  rw [h1, one_mul]
  exact natCard_selmerGroup_phi11_le τ

/-- **`Ш(11a1)[5] = 0`.** -/
theorem torsionBy_sha_five_E11Q : AddSubgroup.torsionBy E11Q.sha 5 = ⊥ :=
  torsionBy_sha_five_E11Q_of_card_selmerGroup (card_selmerGroup_mul_le τ₀)

/-- **BSD for 11a1 from `Ш[3] = 0` and `Ш[p] = 0` for the primes `p ≥ 7`.** Modularity
(`EichlerShimura11`), Manin's lattice input (`ManinLattice11`), rank 0 (S52), `Ш[2] = 0`
(`Velu11`) and `Ш[5] = 0` (`torsionBy_sha_five_E11Q`) are theorems. -/
theorem birchSwinnertonDyer_11a1 (hsha3 : AddSubgroup.torsionBy E11Q.sha 3 = ⊥)
    (hsha : ∀ p : ℕ, p.Prime → 7 ≤ p → AddSubgroup.torsionBy E11Q.sha p = ⊥) :
    E11Q.BirchSwinnertonDyer :=
  birchSwinnertonDyer_11a1_of_selmer (card_selmerGroup_mul_le τ₀) fun p hp h2 h5 ↦ by
    by_cases h3 : p = 3
    · subst h3
      exact hsha3
    · refine hsha p hp ?_
      by_contra h7
      have := hp.two_le
      interval_cases p
      all_goals first
        | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h5 | norm_num at hp

end TauTrack.Szpiro.SelmerDual
