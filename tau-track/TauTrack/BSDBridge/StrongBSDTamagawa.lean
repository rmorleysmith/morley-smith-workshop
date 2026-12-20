module

public import TauTrack.BSDBridge.StrongBSDCurves
public import TauTrack.LocalTamagawa.Kolyvagin
public import TauTrack.LocalTamagawa.PrimePower

/-!
# Strong BSD at prime level through the Tamagawa number

`strongBSD_of_prime_level_heegner` (`StrongBSDCurves.lean`) proves the strong Birch–Swinnerton-Dyer
conjecture for a curve `W/ℤ` with `Δ = −N^m` from Kolyvagin's theorem at every prime `p ∤ 2m`. Its
local condition at the places above `N` comes from `E(K_w)[p] = 0`, which needs `p ∤ N − 1`, and
from the split-node bound `max(4, v(Δ_min))` on the index, which needs `2m < N`.

Here the local condition at a place `w ∣ N` comes from the Tamagawa number:
`c_w = v_w(Δ_min) = m · v_w(N)` with `v_w(N) ∈ {1, 2}`, and an odd prime `p ∤ m` does not divide it
(`LocalTamagawa.descentClassesVanishAt_forall_of_prime_power_disc`). This removes `p ∤ N − 1`, the
splitting of `N` in `K`, `2m < min 12 N`, the reduction count `#E_ns(𝔽_N) = N − 1`, the local
Tamagawa number `c_N = m` and the condition `N ∤ 2α + a₁` on the node, and it allows either sign
of `Δ` (`|Δ| = N^m`).

## Main results

* `strongBSD_of_prime_level_heegner_tamagawa`: for `W/ℤ` with `|Δ| = N^m` (`N ≠ 2` prime,
  `0 < m`), `IsCoprime c₄ Δ`, a node with a tangent slope in `𝔽_N`, `∏ c_v = #E(ℚ)_tors = m`,
  `L(E, 1) = Ω / m` with an entire continuation, `Ш[p] = 0` for `p ∣ 2m`, `a₂ ≢ 3 (mod p)` for
  `p ∤ 2m`, and a Heegner point of sign `−1` over an imaginary quadratic `K` with `y_K ∉ pE(K)` for
  `p ∤ 2m`: `rank E(ℚ) = 0`, `Ш(E/ℚ) = 0`, `E.BirchSwinnertonDyer` and
  `FormalConjectures.StrongBSD`.
* `strongBSD_curve19a1_of_tamagawa`, `strongBSD_curve17a1_of_tamagawa`,
  `strongBSD_curve11a1_of_tamagawa`: the three genus-one prime levels from the new theorem.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain NumberField TauCeti
open TauCeti.WorkedExamples (curve11a2)
open TauTrack.BSDLadder TauTrack.GenusOneBSD TauTrack.Kolyvagin TauTrack.Unramified
open TauTrack.HeegnerBridge.Instances TauTrack.Index11 TauTrack.LocalTamagawa
open scoped NumberField

namespace TauTrack.BSDBridge

attribute [local instance] TauTrack.Index11.fact_neg7 TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
attribute [local instance] TauTrack.LargeImage.isElliptic_curve11a2

/-! ### 1. The prime-level theorem with the local condition through the Tamagawa number -/

/-- **Kolyvagin's theorem for `|Δ| = N^m` at every prime `p ∤ 2m`.** For `W/ℤ` with `|Δ| = N^m`
(`N ≠ 2` prime), `IsCoprime c₄ Δ`, a node `(x₀, y₀)` modulo `N` with tangent slope `α ∈ 𝔽_N`, and
`a₂ ≢ 3 (mod p)`, a Heegner point of sign `−1` with `y_K ∉ pE(K)` over an imaginary quadratic `K`
gives `rank E(ℚ) = 0` and `Ш(E/ℚ)[p] = 0`. `p = N` is allowed. -/
theorem kolyvagin_of_prime_power_disc
    (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic] {N m : ℕ} [hN : Fact N.Prime]
    (hN2 : N ≠ 2) (hΔ : W.Δ.natAbs = N ^ m) (hcop : IsCoprime W.c₄ W.Δ)
    (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpm : ¬ p ∣ m)
    (ha2 : ((W.baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt (W.baseChange ℚ) v}
    {yK : ((W.baseChange ℚ).baseChange K).toAffine.Point}
    (pts : RingClassHeegnerPoints hK hdiscr σ₀ (W.baseChange ℚ) p B₁ hgood (-1) yK)
    (h5 : ∀ Q : ((W.baseChange ℚ).baseChange K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥ :=
  kolyvagin_over_rat_of_sign_neg_one_of_vanishing hK hdiscr σ₀ (W.baseChange ℚ) hp2
    (fun w ↦ descentClassesVanishAt_forall_of_prime_power_disc W hK hN.out hΔ hcop x₀ y₀ α heq
      hdy hdx hα_dvd hp.out hp2 hpm w)
    (rhoBarSurjective_of_natAbs_disc W hN2 hΔ hcop hp2 hpm ha2) hB₁ pts h5

/-- **Strong BSD at prime level, with the local condition through the Tamagawa number.** Let
`W/ℤ` have `|Δ| = N^m` (`N ≠ 2` prime, `0 < m`, either sign), `IsCoprime c₄ Δ`, and a node
`(x₀, y₀)` modulo `N` with tangent slope `α ∈ 𝔽_N` (split multiplicative reduction). Assume
`∏ c_v = #E(ℚ)_tors = m`, an entire continuation of `L(E, s)` with `L(E, 1) = Ω / m`,
`Ш[p] = 0` for `p ∣ 2m`, `a₂ ≢ 3 (mod p)` for `p ∤ 2m`, and Heegner points of sign `−1` over an
imaginary quadratic field `K` (`discr K ∉ {−4, −3}`) with `y_K ∉ pE(K)` for `p ∤ 2m`. Then
`rank E(ℚ) = 0`, `Ш(E/ℚ) = 0`, `E.BirchSwinnertonDyer` and `FormalConjectures.StrongBSD`.

Compared with `strongBSD_of_prime_level_heegner`: no `p ∤ N − 1`, no splitting of `N` in `K`, no
bound `2m < min 12 N`, no `#E_ns(𝔽_N) = N − 1`, no `c_N = m`, no `N ∤ 2α + a₁`, and `Δ = ±N^m`. -/
theorem strongBSD_of_prime_level_heegner_tamagawa
    (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic] {N m : ℕ} [hN : Fact N.Prime]
    (hN2 : N ≠ 2) (hm0 : 0 < m)
    (hΔ : W.Δ.natAbs = N ^ m) (hcop : IsCoprime W.c₄ W.Δ)
    (ha2 : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * m →
      ((W.baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3)
    (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    (htam : (W.baseChange ℚ).tamagawaProduct (R := ℤ) = m)
    (htors : Nat.card (AddCommGroup.torsion (W.baseChange ℚ).toAffine.Point) = m)
    (hcont : ∃ F, LSeries.IsContinuationOn ((↑) ∘ (W.baseChange ℚ).LFunction) F Set.univ)
    (hval : ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (W.baseChange ℚ).LFunction) F U → (1 : ℂ) ∈ U →
      F 1 = (((W.baseChange ℚ).minimalRealPeriod / (m : ℝ) : ℝ) : ℂ))
    (hsha_small : ∀ {p : ℕ}, p.Prime → p ∣ 2 * m →
      AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥)
    {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] [DecidableEq K]
    (hK : Module.finrank ℚ K = 2)
    (hdiscr : NumberField.discr K ≠ -4 ∧ NumberField.discr K ≠ -3)
    {B₁ : Set (HeightOneSpectrum (𝓞 ℚ))} (hB₁ : B₁.Finite)
    {hgood : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ B₁ → HasGoodReductionAt (W.baseChange ℚ) v}
    {yK : ((W.baseChange ℚ).baseChange K).toAffine.Point}
    (pts : ∀ (σ₀ : K →ₐ[ℚ] SeparableClosure ℚ) (p : ℕ) [Fact p.Prime],
      RingClassHeegnerPoints hK hdiscr σ₀ (W.baseChange ℚ) p B₁ hgood (-1) yK)
    (h5 : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * m →
      ∀ Q : ((W.baseChange ℚ).baseChange K).toAffine.Point, p • Q ≠ yK) :
    Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
      (W.baseChange ℚ).sha = ⊥ ∧
      (W.baseChange ℚ).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (W.baseChange ℚ).toAffine := by
  let σ₀ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  -- Step 1: Kolyvagin at every prime `p ∤ 2m`, `p = N` included.
  have hkol : ∀ p : ℕ, p.Prime → ¬ p ∣ 2 * m →
      Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
        AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥ := by
    intro p hp hp_small
    have : Fact p.Prime := ⟨hp⟩
    exact kolyvagin_of_prime_power_disc W hN2 hΔ hcop x₀ y₀ α heq hdy hdx hα_dvd
      (fun h ↦ hp_small (h ▸ dvd_mul_right 2 m))
      (fun hd ↦ hp_small (dvd_mul_of_dvd_right hd 2)) (ha2 hp hp_small) hK hdiscr σ₀ hB₁
      (pts σ₀ p) (h5 hp hp_small)
  -- Step 2: `rank E(ℚ) = 0` from one prime `p > 2m`.
  obtain ⟨p₀, hp₀_ge, hp₀⟩ := Nat.exists_infinite_primes (2 * m + 1)
  have hrank : Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 :=
    (hkol p₀ hp₀ fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega).1
  -- Step 3: `Ш[p] = 0` for every prime `p`, hence `Ш = 0`.
  have hsha_all : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥ :=
    fun p hp ↦ if hp_small : p ∣ 2 * m then hsha_small hp hp_small else (hkol p hp hp_small).2
  have hsha_bot : (W.baseChange ℚ).sha = ⊥ :=
    eq_bot_of_torsionBy_prime_eq_bot
      (isAddTorsion_H1 (AbsoluteGaloisGroup ℚ) (W.baseChange ℚ).PointCoeff)
      (W.baseChange ℚ).sha hsha_all
  have hfin : Finite (W.baseChange ℚ).sha := by
    rw [hsha_bot]; infer_instance
  have hcard : Nat.card (W.baseChange ℚ).sha = 1 := by
    rw [hsha_bot]; exact AddSubgroup.card_bot
  -- Step 4: `BirchSwinnertonDyer` and `FormalConjectures.StrongBSD`.
  have hBSD : (W.baseChange ℚ).BirchSwinnertonDyer :=
    (birchSwinnertonDyer_iff_of_rank_zero (W.baseChange ℚ) hm0 hrank htors htam hcont hval).mpr
      (fun _ ↦ hcard)
  exact ⟨hrank, hsha_bot, hBSD, strongBSD_of_birchSwinnertonDyer (W.baseChange ℚ) hBSD hcont⟩

/-! ### 2. The three genus-one prime levels from the new theorem -/

/-- **Strong BSD for `19a1`** from `strongBSD_of_prime_level_heegner_tamagawa`. -/
theorem strongBSD_curve19a1_of_tamagawa :
    FormalConjectures.StrongBSD Level19.E19Q.toAffine := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine (strongBSD_of_prime_level_heegner_tamagawa Level19.curve19a1 (N := 19) (m := 3)
    (by norm_num) (by norm_num)
    (by rw [Level19.Δ_curve19a1]; norm_num)
    (by
      rw [Level19.Δ_curve19a1]
      have hc4 : Level19.curve19a1.c₄ = 448 := by decide
      rw [hc4]
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (fun {p} hp hndvd ↦ by
      have hp3 : p ≠ 3 := fun h ↦ hndvd (h ▸ by norm_num)
      have ha2 : (Level19.curve19a1.baseChange (ZMod 2)).frobeniusTrace = 0 :=
        Level19.frobeniusTrace_curve19a1_two
      rw [ha2]
      intro h
      have h3 : (3 : ZMod p) = 0 := by simpa using h.symm
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
        ((ZMod.natCast_eq_zero_iff 3 p).mp h3)))
    5 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaProduct_E19Q card_torsion_E19Q
    Level19.exists_isContinuationOn_univ_E19Q continuation_E19Q_one_eq_period_div_three
    (fun {p} hp hdvd ↦ by
      have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
      have : p = 2 ∨ p = 3 := by
        have h2 := hp.two_le
        have h4 : p ≠ 4 := fun h ↦ by subst h; norm_num at hp
        have h5 : p ≠ 5 := fun h ↦ by subst h; norm_num at hdvd
        have h6 : p ≠ 6 := fun h ↦ by subst h; norm_num at hp
        omega
      rcases this with rfl | rfl
      · exact sha_torsionBy_two_E19Q
      · exact sha_torsionBy_three_E19Q)
    finrank_Kneg2 hdiscr_Kneg2
    finite_badPrimes19Base ringClassHeegnerPoints19Base
    (fun {p} hp hndvd ↦ yK19_not_mem_nsmul hp (fun h ↦ hndvd (h ▸ by norm_num)))).2.2.2

/-- **Strong BSD for `17a1`** from `strongBSD_of_prime_level_heegner_tamagawa`. -/
theorem strongBSD_curve17a1_of_tamagawa :
    FormalConjectures.StrongBSD Level17.E17Q.toAffine := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine (strongBSD_of_prime_level_heegner_tamagawa Level17.curve17a1 (N := 17) (m := 4)
    (by norm_num) (by norm_num)
    (by rw [Level17.Δ_curve17a1]; norm_num)
    (by
      rw [Level17.Δ_curve17a1]
      have hc4 : Level17.curve17a1.c₄ = 33 := by decide
      rw [hc4]
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (fun {p} hp hndvd ↦ by
      have hp2 : p ≠ 2 := fun h ↦ hndvd (h ▸ by norm_num)
      have ha2 : (Level17.curve17a1.baseChange (ZMod 2)).frobeniusTrace = -1 :=
        Level17.frobeniusTrace_curve17a1_two
      rw [ha2]
      intro h
      have h4 : ((4 : ℕ) : ZMod p) = 0 := by
        have : (-1 : ZMod p) = 3 := by simpa using h
        have : (4 : ZMod p) = 0 := by linear_combination -this
        simpa using this
      have hd4 : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h4
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hd4 : p ∣ 2 ^ 2)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2))
    7 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaProduct_E17Q card_torsion_E17Q
    Level17.exists_isContinuationOn_univ_E17Q continuation_E17Q_one_eq_period_div_four
    (fun {p} hp hdvd ↦ by
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hdvd : p ∣ 2 ^ 3)
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2
      subst hp2
      exact sha_torsionBy_two_E17Q)
    finrank_Kneg2 hdiscr_Kneg2
    finite_badPrimes17Base ringClassHeegnerPoints17Base
    (fun {p} hp hndvd ↦ yK17_not_mem_nsmul hp (fun h ↦ hndvd (h ▸ by norm_num)))).2.2.2

/-- **Strong BSD for `11a1`** from `strongBSD_of_prime_level_heegner_tamagawa`. -/
theorem strongBSD_curve11a1_of_tamagawa :
    FormalConjectures.StrongBSD (curve11a2.baseChange ℚ).toAffine := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  refine (strongBSD_of_prime_level_heegner_tamagawa curve11a2 (N := 11) (m := 5)
    (by norm_num) (by norm_num)
    (by
      have hΔ11 : curve11a2.Δ = -161051 := by decide
      rw [hΔ11]; norm_num)
    (by
      have hΔ11 : curve11a2.Δ = -161051 := by decide
      have hc4 : curve11a2.c₄ = 496 := by decide
      rw [hc4, hΔ11]
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (fun {p} hp hndvd ↦ by
      have hp5 : p ≠ 5 := fun h ↦ hndvd (h ▸ by norm_num)
      rw [TauTrack.LargeImage.frobeniusTrace_curve11a2_two]
      intro h
      have h5 : ((5 : ℕ) : ZMod p) = 0 := by
        have : (-2 : ZMod p) = 3 := by simpa using h
        have : (5 : ZMod p) = 0 := by linear_combination -this
        simpa using this
      exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
        ((ZMod.natCast_eq_zero_iff 5 p).mp h5)))
    5 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    TauTrack.S48.tamagawaProduct_curve11a2_eq_five TauTrack.S48.card_torsion_curve11a2
    Level11BSDConsolidation.exists_isContinuationOn_univ_curve11a2
    (fun ⦃F U⦄ hF h1 ↦ Level11BSDConsolidation.L_curve11a2_one_eq_period_div_five hF h1)
    (fun {p} hp hdvd ↦ by
      have hle : p ≤ 10 := Nat.le_of_dvd (by norm_num) hdvd
      have : p = 2 ∨ p = 5 := by
        have h2 := hp.two_le
        have h3 : p ≠ 3 := fun h ↦ by subst h; norm_num at hdvd
        have h4 : p ≠ 4 := fun h ↦ by subst h; norm_num at hp
        have h6 : p ≠ 6 := fun h ↦ by subst h; norm_num at hp
        have h7 : p ≠ 7 := fun h ↦ by subst h; norm_num at hdvd
        have h8 : p ≠ 8 := fun h ↦ by subst h; norm_num at hp
        have h9 : p ≠ 9 := fun h ↦ by subst h; norm_num at hp
        have h10 : p ≠ 10 := fun h ↦ by subst h; norm_num at hp
        omega
      rcases this with rfl | rfl
      · exact TauTrack.BSDLadder.Velu11.sha_torsionBy_two_E11Q
      · exact TauTrack.Szpiro.SelmerDual.torsionBy_sha_five_E11Q)
    finrank_Kneg7 (by rw [discr_Kneg7]; norm_num)
    TauTrack.Heegner.Level11HeegnerSystem.finite_badPrimes11
    (fun σ₀ p _ ↦ TauTrack.Heegner.Level11HeegnerSystem.heegnerPoints_11a1_Kneg7 σ₀ p)
    (fun {p} hp hndvd ↦
      TauTrack.Index11.heegnerPoint_not_mem_nsmul TauTrack.Index11.omega_sq_neg7
        (lt_of_le_of_ne hp.two_le (Ne.symm fun h ↦ hndvd (h ▸ by norm_num))))).2.2.2

/-- **Strong BSD for `X₀(11)`, `X₀(17)` and `X₀(19)`** from
`strongBSD_of_prime_level_heegner_tamagawa`. -/
theorem strongBSD_genusOne_prime_levels_of_tamagawa :
    FormalConjectures.StrongBSD (curve11a2.baseChange ℚ).toAffine ∧
      FormalConjectures.StrongBSD Level17.E17Q.toAffine ∧
      FormalConjectures.StrongBSD Level19.E19Q.toAffine :=
  ⟨strongBSD_curve11a1_of_tamagawa, strongBSD_curve17a1_of_tamagawa,
    strongBSD_curve19a1_of_tamagawa⟩

end TauTrack.BSDBridge
