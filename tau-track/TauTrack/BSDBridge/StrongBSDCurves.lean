module

public import TauTrack.BSDBridge.Main
public import TauTrack.GenusOneBSD.WeakBSD
public import TauTrack.GenusOneBSD.PrimeLevelInvariants
public import TauTrack.GenusOneBSD.CentralValuePeriod
public import TauTrack.GenusOneBSD.ShaThree19
public import TauTrack.HeegnerBridge.Instances.HeegnerBase19
public import TauTrack.HeegnerBridge.Instances.HeegnerBase17
public import TauTrack.HeegnerBridge.Instances.Saturation19
public import TauTrack.HeegnerBridge.Instances.Saturation17
public import TauTrack.Index11.ShaTrivial

/-!
# Unconditional Strong Birch–Swinnerton-Dyer for 11a1, 17a1, and 19a1

Assembles T008 (class-number-one Heegner systems and `(h5)` over `ℚ(√−2)`) and T009 (rank, large
image, local `(h3)`, split-node `Ш[N]` vanishing, `Ш[2] = 0`, `Ш[3] = 0`, Tamagawa numbers, torsion
orders, and `L(E, 1) = Ω / m`) to prove the strong Birch–Swinnerton-Dyer conjecture in the
formulation of `google-deepmind/formal-conjectures` (`TauTrack.BSDBridge.FormalConjectures.StrongBSD`)
for **19a1** (`E19Q`) and **17a1** (`E17Q`), together with a single unified prime-level theorem
covering all three prime-level genus-one modular curves **11a1**, **17a1**, and **19a1**.

## Main results

* `strongBSD_of_prime_level_heegner`: **unified prime-level Strong BSD theorem**: for any
  `W : WeierstrassCurve ℤ` with `W.Δ = −N^m` (`N > 4` prime, `0 < m`, `2m < min 12 N`),
  `IsCoprime W.c₄ W.Δ`, split multiplicative reduction `I_m` at `N` (`c_N = ∏ c_v = #E(ℚ)_tors = m`,
  `#E_ns(𝔽_N) = N − 1`, split-node witness `(x₀, y₀, α)`), entire continuation with
  `L(E, 1) = Ω / m`, small-prime vanishing `Ш[p] = 0` for `p ∣ 2m`, and a Heegner system with `(h5)`
  over a quadratic field `K` splitting `N`, we have unconditionally:
  `rank E(ℚ) = 0`, `Ш(E/ℚ) = ⊥`, `E.BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD E.toAffine`.
* `kolyvagin_19a1`, `kolyvagin_19a1_at_19`, `kolyvagin_17a1`, `kolyvagin_17a1_at_17`: Kolyvagin's
  theorem at every prime `p ∉ {2, 3}` (for `19a1`) and every odd prime `p` (for `17a1`).
* `sha_E19Q_eq_bot`, `sha_E17Q_eq_bot`: **`Ш(19a1/ℚ) = 0`** and **`Ш(17a1/ℚ) = 0`**.
* `birchSwinnertonDyer_E19Q`, `birchSwinnertonDyer_E17Q`: Tau Ceti `BirchSwinnertonDyer` for
  `19a1` and `17a1`.
* `strongBSD_curve11a1_of_prime_level`, `strongBSD_curve19a1`, `strongBSD_curve17a1`:
  **unconditional `FormalConjectures.StrongBSD`** for `11a1`, `19a1`, and `17a1`, all instantiated
  from `strongBSD_of_prime_level_heegner`.
-/

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain NumberField TauCeti
open TauCeti.WorkedExamples (curve11a2)
open TauTrack.BSDLadder TauTrack.GenusOneBSD TauTrack.Kolyvagin TauTrack.Unramified
open TauTrack.HeegnerBridge.Instances TauTrack.Index11
open scoped NumberField

namespace TauTrack.BSDBridge

attribute [local instance] TauTrack.Index11.fact_neg7 TauTrack.Index11.fact_neg2
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg7 TauTrack.Kolyvagin.isTotallyComplex_Kneg7
attribute [local instance] TauTrack.Kolyvagin.isGalois_Kneg2 TauTrack.Kolyvagin.isTotallyComplex_Kneg2
attribute [local instance] TauTrack.LargeImage.isElliptic_curve11a2

/-! ### 1. Unified prime-level Strong BSD theorem (covers 11a1, 17a1, and 19a1) -/

/-- **Unified prime-level Strong BSD theorem**: given an integral model `W / ℤ` of prime conductor
level `N > 4` with `Δ = −N^m` (`0 < m`, `2m < 12`, `2m < N`), split multiplicative reduction `I_m`
with integer split-node witness `(x₀, y₀, α)`, `c_N = ∏ c_v = #E(ℚ)_tors = m`, `#E_ns(𝔽_N) = N − 1`,
an entire `L`-function with `L(E, 1) = Ω / m`, `Ш[p] = 0` at primes dividing `2m`, and a Heegner
system with `(h5)` over an imaginary quadratic field `K` in which `N` splits, we conclude:
`rank E(ℚ) = 0`, `Ш(E/ℚ) = ⊥`, `E.BirchSwinnertonDyer`, and `FormalConjectures.StrongBSD E.toAffine`. -/
theorem strongBSD_of_prime_level_heegner
    (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic] {N m : ℕ} [hN : Fact N.Prime] (hN4 : 4 < N)
    (hm0 : 0 < m) (hm12 : 2 * m < 12) (hmN : 2 * m < N)
    (hΔ : W.Δ = -(N : ℤ) ^ m) (hcop : IsCoprime W.c₄ W.Δ)
    (ha2_N : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 * m →
      ((W.baseChange (ZMod 2)).frobeniusTrace : ZMod p) ≠ 3 ∧ p.Coprime (N - 1))
    (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    (hn_ndvd : ¬ (N : ℤ) ∣ 2 * α + W.a₁)
    (htamN : (W.baseChange ℚ).tamagawaNumberAt (TauTrack.Szpiro.Places.place ⟨N, hN.out⟩) = m)
    (htam : (W.baseChange ℚ).tamagawaProduct (R := ℤ) = m)
    (hns : Nat.card (W.baseChange (ZMod N)).toAffine.Point = N - 1)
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
    (hjac : jacobiSym (NumberField.discr K) N = 1)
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
  have hN2 : N ≠ 2 := by omega
  have hN_ndvd_2m : ¬ N ∣ 2 * m := fun hd ↦ by
    have hle : N ≤ 2 * m := Nat.le_of_dvd (by omega) hd
    omega
  have hN_ndvd_m : ¬ N ∣ m := fun hd ↦ hN_ndvd_2m (dvd_mul_of_dvd_right hd 2)
  let σ₀ : K →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  -- Step 1: Kolyvagin at p = N (via split node) gives rank = 0 and Ш[N] = 0.
  have hkolN : Module.finrank ℤ (W.baseChange ℚ).toAffine.Point = 0 ∧
      AddSubgroup.torsionBy (W.baseChange ℚ).sha N = ⊥ :=
    kolyvagin_over_rat_of_sign_neg_one_of_local hK hdiscr σ₀ (W.baseChange ℚ) (p := N) hN2
      (fun w hw ↦ descentClassesVanishAt_of_splitNode hK W hN.out hN4 hΔ hm12 hmN
        x₀ y₀ α heq hdy hdx hα_dvd hn_ndvd w hw)
      (rhoBarSurjective_of_prime_power_disc W hN2 hΔ hcop hN2 hN_ndvd_m
        (ha2_N hN.out hN_ndvd_2m).1)
      (fun w hne ↦ localCondition_ne_N_of_prime_power_disc W hΔ w hne)
      hB₁ (pts σ₀ N) (h5 hN.out hN_ndvd_2m)
  -- Step 2: Ш[p] = 0 for every prime p.
  have hsha_all : ∀ p : ℕ, p.Prime → AddSubgroup.torsionBy (W.baseChange ℚ).sha p = ⊥ := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp_small : p ∣ 2 * m
    · exact hsha_small hp hp_small
    · by_cases hpN : p = N
      · subst hpN; exact hkolN.2
      · have hp2 : p ≠ 2 := fun h ↦ hp_small (h ▸ dvd_mul_right 2 m)
        have hpm : ¬ p ∣ m := fun hd ↦ hp_small (dvd_mul_of_dvd_right hd 2)
        have hcop_m : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
        obtain ⟨ha2, hcop_N1⟩ := ha2_N hp hp_small
        exact (kolyvagin_over_rat_of_sign_neg_one_of_good hK hdiscr σ₀ (W.baseChange ℚ) (p := p)
          hp2 (rhoBarSurjective_of_prime_power_disc W hN2 hΔ hcop hp2 hpm ha2)
          (localCondition_of_split_Ik hK hN2 hjac W hΔ (by omega) htamN hns hpN hcop_m hcop_N1)
          hB₁ (pts σ₀ p) (h5 hp hp_small)).2
  -- Step 3: Ш = ⊥, hence Finite Ш and #Ш = 1.
  have hsha_bot : (W.baseChange ℚ).sha = ⊥ :=
    eq_bot_of_torsionBy_prime_eq_bot
      (isAddTorsion_H1 (AbsoluteGaloisGroup ℚ) (W.baseChange ℚ).PointCoeff)
      (W.baseChange ℚ).sha hsha_all
  have hfin : Finite (W.baseChange ℚ).sha := by
    rw [hsha_bot]; infer_instance
  have hcard : Nat.card (W.baseChange ℚ).sha = 1 := by
    rw [hsha_bot]; exact AddSubgroup.card_bot
  -- Step 4: BirchSwinnertonDyer and FormalConjectures.StrongBSD.
  have hBSD : (W.baseChange ℚ).BirchSwinnertonDyer :=
    (birchSwinnertonDyer_iff_of_rank_zero (W.baseChange ℚ) hm0 hkolN.1 htors htam hcont hval).mpr
      (fun _ ↦ hcard)
  have hStrong : FormalConjectures.StrongBSD (W.baseChange ℚ).toAffine :=
    strongBSD_of_birchSwinnertonDyer (W.baseChange ℚ) hBSD hcont
  exact ⟨hkolN.1, hsha_bot, hBSD, hStrong⟩

/-! ### 2. Milestone 2: Kolyvagin's theorem for 19a1 and 17a1 -/

private theorem jacobiSym_discr_Kneg2_19 : jacobiSym (NumberField.discr Kneg2) 19 = 1 := by
  rw [discr_Kneg2]; norm_num

private theorem jacobiSym_discr_Kneg2_17 : jacobiSym (NumberField.discr Kneg2) 17 = 1 := by
  rw [discr_Kneg2]; norm_num

/-- **Kolyvagin's theorem for `19a1`** over `ℚ(√−2)` at every prime `p ∉ {2, 3, 19}`:
`rank 19a1(ℚ) = 0` and `Ш(19a1/ℚ)[p] = 0`. -/
theorem kolyvagin_19a1 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp19 : p ≠ 19) :
    Module.finrank ℤ Level19.E19Q.toAffine.Point = 0 ∧
      AddSubgroup.torsionBy Level19.E19Q.sha p = ⊥ :=
  let σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  kolyvagin_over_rat_of_sign_neg_one_of_good finrank_Kneg2 hdiscr_Kneg2 σ₀ Level19.E19Q (p := p)
    hp2 (rhoBarSurjective_19a1 hp2 hp3)
    (localCondition_E19Q finrank_Kneg2 jacobiSym_discr_Kneg2_19 hp2 hp3 hp19)
    finite_badPrimes19Base (ringClassHeegnerPoints19Base σ₀ p)
    (yK19_not_mem_nsmul hp.out hp2)

/-- **Kolyvagin's theorem for `19a1` at `p = 19`** via the split node `(5, 9, 4)`:
`rank 19a1(ℚ) = 0` and `Ш(19a1/ℚ)[19] = 0`. -/
theorem kolyvagin_19a1_at_19 :
    Module.finrank ℤ Level19.E19Q.toAffine.Point = 0 ∧
      AddSubgroup.torsionBy Level19.E19Q.sha 19 = ⊥ :=
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  let σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  kolyvagin_over_rat_of_sign_neg_one_of_local finrank_Kneg2 hdiscr_Kneg2 σ₀ Level19.E19Q (p := 19)
    (by norm_num) (descentClassesVanishAt_E19Q finrank_Kneg2)
    (rhoBarSurjective_19a1 (by norm_num) (by norm_num))
    localCondition_E19Q_at_19
    finite_badPrimes19Base (ringClassHeegnerPoints19Base σ₀ 19)
    (yK19_not_mem_nsmul (by norm_num) (by norm_num))

/-- **Kolyvagin's theorem for `17a1`** over `ℚ(√−2)` at every prime `p ∉ {2, 17}`:
`rank 17a1(ℚ) = 0` and `Ш(17a1/ℚ)[p] = 0`. -/
theorem kolyvagin_17a1 {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp17 : p ≠ 17) :
    Module.finrank ℤ Level17.E17Q.toAffine.Point = 0 ∧
      AddSubgroup.torsionBy Level17.E17Q.sha p = ⊥ :=
  let σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  kolyvagin_over_rat_of_sign_neg_one_of_good finrank_Kneg2 hdiscr_Kneg2 σ₀ Level17.E17Q (p := p)
    hp2 (rhoBarSurjective_17a1 hp2)
    (localCondition_E17Q finrank_Kneg2 jacobiSym_discr_Kneg2_17 hp2 hp17)
    finite_badPrimes17Base (ringClassHeegnerPoints17Base σ₀ p)
    (yK17_not_mem_nsmul hp.out hp2)

/-- **Kolyvagin's theorem for `17a1` at `p = 17`** via the split node `(7, 13, 12)`:
`rank 17a1(ℚ) = 0` and `Ш(17a1/ℚ)[17] = 0`. -/
theorem kolyvagin_17a1_at_17 :
    Module.finrank ℤ Level17.E17Q.toAffine.Point = 0 ∧
      AddSubgroup.torsionBy Level17.E17Q.sha 17 = ⊥ :=
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  let σ₀ : Kneg2 →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  kolyvagin_over_rat_of_sign_neg_one_of_local finrank_Kneg2 hdiscr_Kneg2 σ₀ Level17.E17Q (p := 17)
    (by norm_num) (descentClassesVanishAt_E17Q finrank_Kneg2)
    (rhoBarSurjective_17a1 (by norm_num))
    localCondition_E17Q_at_17
    finite_badPrimes17Base (ringClassHeegnerPoints17Base σ₀ 17)
    (yK17_not_mem_nsmul (by norm_num) (by norm_num))

/-! ### 3. Milestone 3: Unconditional `Ш = 0`, `BirchSwinnertonDyer`, and `StrongBSD` for 19a1, 17a1, and 11a1 -/

private theorem prime_level_19a1 :
    Module.finrank ℤ Level19.E19Q.toAffine.Point = 0 ∧
      Level19.E19Q.sha = ⊥ ∧
      Level19.E19Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD Level19.E19Q.toAffine := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  refine strongBSD_of_prime_level_heegner Level19.curve19a1 (N := 19) (m := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Level19.Δ_curve19a1]; norm_num)
    (by
      rw [Level19.Δ_curve19a1]
      have hc4 : Level19.curve19a1.c₄ = 448 := by decide
      rw [hc4]
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (fun {p} hp hndvd ↦ by
      have hp2 : p ≠ 2 := fun h ↦ hndvd (h ▸ by norm_num)
      have hp3 : p ≠ 3 := fun h ↦ hndvd (h ▸ by norm_num)
      refine ⟨?_, ?_⟩
      · have ha2 : (Level19.curve19a1.baseChange (ZMod 2)).frobeniusTrace = 0 :=
          Level19.frobeniusTrace_curve19a1_two
        rw [ha2]
        intro h
        have h3 : (3 : ZMod p) = 0 := by simpa using h.symm
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          ((ZMod.natCast_eq_zero_iff 3 p).mp h3))
      · rw [show (19 - 1 : ℕ) = 2 * 3 ^ 2 by norm_num]
        exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).mul_right
          ((hp.coprime_iff_not_dvd.mpr fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)).pow_right 2))
    5 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaNumberAt_19_E19Q tamagawaProduct_E19Q card_point_curve19a1_zmod_19 card_torsion_E19Q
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
    finrank_Kneg2 hdiscr_Kneg2 jacobiSym_discr_Kneg2_19
    finite_badPrimes19Base ringClassHeegnerPoints19Base
    (fun {p} hp hndvd ↦ yK19_not_mem_nsmul hp (fun h ↦ hndvd (h ▸ by norm_num)))

private theorem prime_level_17a1 :
    Module.finrank ℤ Level17.E17Q.toAffine.Point = 0 ∧
      Level17.E17Q.sha = ⊥ ∧
      Level17.E17Q.BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD Level17.E17Q.toAffine := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine strongBSD_of_prime_level_heegner Level17.curve17a1 (N := 17) (m := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Level17.Δ_curve17a1]; norm_num)
    (by
      rw [Level17.Δ_curve17a1]
      have hc4 : Level17.curve17a1.c₄ = 33 := by decide
      rw [hc4]
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (fun {p} hp hndvd ↦ by
      have hp2 : p ≠ 2 := fun h ↦ hndvd (h ▸ by norm_num)
      refine ⟨?_, ?_⟩
      · have ha2 : (Level17.curve17a1.baseChange (ZMod 2)).frobeniusTrace = -1 :=
          Level17.frobeniusTrace_curve17a1_two
        rw [ha2]
        intro h
        have h4 : ((4 : ℕ) : ZMod p) = 0 := by
          have : (-1 : ZMod p) = 3 := by simpa using h
          have : (4 : ZMod p) = 0 := by linear_combination -this
          simpa using this
        have hd4 : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h4
        have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hd4 : p ∣ 2 ^ 2)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
      · rw [show (17 - 1 : ℕ) = 2 ^ 4 by norm_num]
        exact (hp.coprime_iff_not_dvd.mpr fun h ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_right 4)
    7 13 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tamagawaNumberAt_17_E17Q tamagawaProduct_E17Q card_point_curve17a1_zmod_17 card_torsion_E17Q
    Level17.exists_isContinuationOn_univ_E17Q continuation_E17Q_one_eq_period_div_four
    (fun {p} hp hdvd ↦ by
      have hd2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hdvd : p ∣ 2 ^ 3)
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2
      subst hp2
      exact sha_torsionBy_two_E17Q)
    finrank_Kneg2 hdiscr_Kneg2 jacobiSym_discr_Kneg2_17
    finite_badPrimes17Base ringClassHeegnerPoints17Base
    (fun {p} hp hndvd ↦ yK17_not_mem_nsmul hp (fun h ↦ hndvd (h ▸ by norm_num)))

private theorem card_point_curve11a2_zmod_11 :
    Nat.card (curve11a2.baseChange (ZMod 11)).toAffine.Point = 11 - 1 := by
  rw [@card_point_zmod_nonsingular 11 ⟨by norm_num⟩ (curve11a2.baseChange (ZMod 11))]
  decide +kernel

private theorem prime_level_11a1 :
    Module.finrank ℤ (curve11a2.baseChange ℚ).toAffine.Point = 0 ∧
      (curve11a2.baseChange ℚ).sha = ⊥ ∧
      (curve11a2.baseChange ℚ).BirchSwinnertonDyer ∧
      FormalConjectures.StrongBSD (curve11a2.baseChange ℚ).toAffine := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have htamN : (curve11a2.baseChange ℚ).tamagawaNumberAt
      (TauTrack.Szpiro.Places.place ⟨11, by norm_num⟩) = 5 :=
    TauTrack.Szpiro.Tamagawa.tamagawaNumberAt_E11Q_placeEleven
  refine strongBSD_of_prime_level_heegner curve11a2 (N := 11) (m := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide)
    (by
      have hΔ11 : curve11a2.Δ = -161051 := by decide
      have hc4 : curve11a2.c₄ = 496 := by decide
      rw [hc4, hΔ11]
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by decide))
    (fun {p} hp hndvd ↦ by
      have hp2 : p ≠ 2 := fun h ↦ hndvd (h ▸ by norm_num)
      have hp5 : p ≠ 5 := fun h ↦ hndvd (h ▸ by norm_num)
      refine ⟨?_, ?_⟩
      · rw [TauTrack.LargeImage.frobeniusTrace_curve11a2_two]
        intro h
        have h5 : ((5 : ℕ) : ZMod p) = 0 := by
          have : (-2 : ZMod p) = 3 := by simpa using h
          have : (5 : ZMod p) = 0 := by linear_combination -this
          simpa using this
        exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          ((ZMod.natCast_eq_zero_iff 5 p).mp h5))
      · rw [show (11 - 1 : ℕ) = 2 * 5 by norm_num]
        exact (hp.coprime_iff_not_dvd.mpr fun h ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).mul_right
          (hp.coprime_iff_not_dvd.mpr fun h ↦
            hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)))
    5 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    htamN TauTrack.S48.tamagawaProduct_curve11a2_eq_five card_point_curve11a2_zmod_11
    TauTrack.S48.card_torsion_curve11a2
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
    finrank_Kneg7 (by rw [discr_Kneg7]; norm_num) (by rw [discr_Kneg7]; norm_num)
    TauTrack.Heegner.Level11HeegnerSystem.finite_badPrimes11
    (fun σ₀ p _ ↦ TauTrack.Heegner.Level11HeegnerSystem.heegnerPoints_11a1_Kneg7 σ₀ p)
    (fun {p} hp hndvd ↦
      TauTrack.Index11.heegnerPoint_not_mem_nsmul TauTrack.Index11.omega_sq_neg7
        (lt_of_le_of_ne hp.two_le (Ne.symm fun h ↦ hndvd (h ▸ by norm_num))))

/-! ### 4. Named headline exports for 19a1, 17a1, and 11a1 -/

/-- **`Ш(19a1/ℚ) = 0`**, unconditionally. -/
theorem sha_E19Q_eq_bot : Level19.E19Q.sha = ⊥ := prime_level_19a1.2.1

/-- **`Ш(17a1/ℚ) = 0`**, unconditionally. -/
theorem sha_E17Q_eq_bot : Level17.E17Q.sha = ⊥ := prime_level_17a1.2.1

/-- **`Ш(19a1/ℚ)` is finite**, unconditionally. -/
instance finite_sha_E19Q : Finite Level19.E19Q.sha := by
  rw [sha_E19Q_eq_bot]; infer_instance

/-- **`Ш(17a1/ℚ)` is finite**, unconditionally. -/
instance finite_sha_E17Q : Finite Level17.E17Q.sha := by
  rw [sha_E17Q_eq_bot]; infer_instance

/-- **`tateShafarevich (19a1/ℚ) = ⊥`** in the vocabulary of `formal-conjectures`. -/
theorem tateShafarevich_curve19a1_eq_bot :
    FormalConjectures.tateShafarevich Level19.E19Q.toAffine = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have h0 : tateShafarevichEquivSha Level19.E19Q ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    set y := (tateShafarevichEquivSha Level19.E19Q ⟨x, hx⟩).val
    have hmem : y ∈ Level19.E19Q.sha := (tateShafarevichEquivSha Level19.E19Q ⟨x, hx⟩).property
    rw [sha_E19Q_eq_bot, AddSubgroup.mem_bot] at hmem
    exact hmem
  exact congrArg Subtype.val ((tateShafarevichEquivSha Level19.E19Q).map_eq_zero_iff.mp h0)

/-- **`tateShafarevich (17a1/ℚ) = ⊥`** in the vocabulary of `formal-conjectures`. -/
theorem tateShafarevich_curve17a1_eq_bot :
    FormalConjectures.tateShafarevich Level17.E17Q.toAffine = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro x hx
  have h0 : tateShafarevichEquivSha Level17.E17Q ⟨x, hx⟩ = 0 := by
    apply Subtype.ext
    set y := (tateShafarevichEquivSha Level17.E17Q ⟨x, hx⟩).val
    have hmem : y ∈ Level17.E17Q.sha := (tateShafarevichEquivSha Level17.E17Q ⟨x, hx⟩).property
    rw [sha_E17Q_eq_bot, AddSubgroup.mem_bot] at hmem
    exact hmem
  exact congrArg Subtype.val ((tateShafarevichEquivSha Level17.E17Q).map_eq_zero_iff.mp h0)

/-- **Unconditional `BirchSwinnertonDyer` for `19a1`** (Tau Ceti formulation). -/
theorem birchSwinnertonDyer_E19Q : Level19.E19Q.BirchSwinnertonDyer := prime_level_19a1.2.2.1

/-- **Unconditional `BirchSwinnertonDyer` for `17a1`** (Tau Ceti formulation). -/
theorem birchSwinnertonDyer_E17Q : Level17.E17Q.BirchSwinnertonDyer := prime_level_17a1.2.2.1

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `19a1`**
(`y² + y = x³ + x² − 9x − 15`, conductor `19`) in the formulation of
`google-deepmind/formal-conjectures`, with no hypotheses. -/
theorem strongBSD_curve19a1 :
    FormalConjectures.StrongBSD Level19.E19Q.toAffine := prime_level_19a1.2.2.2

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `17a1`**
(`y² + xy + y = x³ − x² − x − 14`, conductor `17`) in the formulation of
`google-deepmind/formal-conjectures`, with no hypotheses. -/
theorem strongBSD_curve17a1 :
    FormalConjectures.StrongBSD Level17.E17Q.toAffine := prime_level_17a1.2.2.2

/-- **Unconditional strong Birch–Swinnerton-Dyer conjecture for `11a1`** recovered as an instance
of the same unified prime-level theorem `strongBSD_of_prime_level_heegner`. -/
theorem strongBSD_curve11a1_of_prime_level :
    FormalConjectures.StrongBSD (curve11a2.baseChange ℚ).toAffine := prime_level_11a1.2.2.2

/-- **Strong BSD for all three prime-level genus-one modular curves `X₀(11)`, `X₀(17)`, and
`X₀(19)`**, proved from the single unified theorem `strongBSD_of_prime_level_heegner`. -/
theorem strongBSD_genusOne_prime_levels :
    FormalConjectures.StrongBSD (curve11a2.baseChange ℚ).toAffine ∧
      FormalConjectures.StrongBSD Level17.E17Q.toAffine ∧
      FormalConjectures.StrongBSD Level19.E19Q.toAffine :=
  ⟨strongBSD_curve11a1_of_prime_level, strongBSD_curve17a1, strongBSD_curve19a1⟩

end TauTrack.BSDBridge
