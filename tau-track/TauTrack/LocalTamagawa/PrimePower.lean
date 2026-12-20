module

public import TauTrack.LocalTamagawa.DescentVanishing
public import TauTrack.GenusOneBSD.PrimeLevelInvariants

/-!
# Kolyvagin's local condition for curves of prime-power discriminant

Let `W/ℤ` be a Weierstrass equation with `|Δ| = N^k` for a prime `N`, with `c₄` prime to `Δ`, whose
reduction modulo `N` has a node `(x₀, y₀)` with a tangent slope `α` in `𝔽_N`. Let `K` be a
quadratic number field and `w` a place of `K` above `N`. Over `K_w` the equation is minimal with
split multiplicative reduction (`c₄` is a unit and `Δ` is not), and `v_w(Δ) = k·e` with
`e = v_w(N) ∈ {1, 2}`, because `w³` does not divide `N` (the norm of `N` is `N²`). So for an odd
prime `p ∤ k`, `p ∤ v_w(Δ_min) = c_w` and the local condition `DescentClassesVanishAt` holds at
`w` (`descentClassesVanishAt_of_splitMultiplicative`). At every other place `W` has good
reduction. Together: the local condition holds at every finite place of `K`, for every odd prime
`p ∤ k`, including `p = N`.

This replaces two hypotheses of `GenusOneBSD/PrimeLevelInvariants.lean`: `p ∤ N − 1` in
`localCondition_of_split_Ik` (which proves `E(K_w)[p] = 0`), and `2k < N` in
`descentClassesVanishAt_of_splitNode` (which bounds the index by `max 4 v(Δ_min)`).

## Main results

* `pow_dvd_span_intCast_of_dvd`: divisibility by `ϖ^n` in `𝒪_{K_w}` of an integer gives
  divisibility by `w^n` in `𝓞_K`.
* `rhoBarSurjective_of_natAbs_disc`: `ρ̄_{E,p}` is surjective for `|Δ| = N^k`, `p ∤ k`,
  `a₂ ≢ 3 (mod p)`; the sign of `Δ` is free.
* `hasSplitMultiplicativeReduction_of_prime_power_disc`,
  `localMinimalDiscriminantValuation_eq_mul_of_prime_power_disc`: the reduction type and
  `v_w(Δ_min)` at `w ∣ N`.
* `descentClassesVanishAt_of_prime_power_disc`: the local condition at `w ∣ N` for `p` odd,
  `p ∤ k`.
* `descentClassesVanishAt_forall_of_prime_power_disc`: the local condition at every finite place.
-/

@[expose] public section

namespace TauTrack.LocalTamagawa

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain ValuativeRel IsLocalRing Polynomial
open TauCeti TauTrack.Kolyvagin TauTrack.GenusOneBSD
open scoped NumberField AdicCompletionExtension

section LargeImage

/-- `v_N(Δ) = k` when `|Δ| = N^k`. -/
theorem padicValInt_of_natAbs_eq_prime_pow {N : ℕ} [Fact N.Prime] {Δ : ℤ} {k : ℕ}
    (hΔ : Δ.natAbs = N ^ k) : padicValInt N Δ = k := by
  rw [padicValInt, hΔ]
  exact Nat.multiplicity_prime_pow k

/-- **Surjectivity of `ρ̄_{E,p}` for `|Δ| = N^k`** (`N ≠ 2` prime): if `IsCoprime c₄ Δ`, `p` is an
odd prime with `p ∤ k`, and `a₂(W) ≢ 3 (mod p)`, then `RhoBarSurjective (W⁄ℚ) p`. The proof of
`rhoBarSurjective_of_prime_power_disc` does not use the sign of `Δ`. -/
theorem rhoBarSurjective_of_natAbs_disc (W : WeierstrassCurve ℤ) {N k : ℕ} [hN : Fact N.Prime]
    (hN2 : N ≠ 2) (hΔ : W.Δ.natAbs = N ^ k) (hcop : IsCoprime W.c₄ W.Δ) {p : ℕ}
    [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpk : ¬ p ∣ k)
    (htr : ((W⁄(ZMod 2)).frobeniusTrace : ZMod p) ≠ 3) :
    Kolyvagin.RhoBarSurjective (W⁄ℚ) p := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk0 : k ≠ 0 := fun h ↦ hpk (h ▸ dvd_zero p)
  have hΔ0 : W.Δ ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero] at hΔ
    exact pow_ne_zero k hN.out.ne_zero hΔ.symm
  have hΔN : ((N : ℕ) : ℤ) ∣ W.Δ := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hΔ]
    exact dvd_pow_self N hk0
  have hΔ2 : ¬ ((2 : ℕ) : ℤ) ∣ W.Δ := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hΔ]
    intro hdvd
    exact hN2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hN.out).mp
      (Nat.prime_two.dvd_of_dvd_pow hdvd)).symm
  have hv : ¬ p ∣ padicValInt N W.Δ := by
    rw [padicValInt_of_natAbs_eq_prime_pow hΔ]
    exact hpk
  have htr' : ((W⁄(ZMod 2)).frobeniusTrace : ZMod p) ≠ 1 + ((2 : ℕ) : ZMod p) := by
    rwa [show (1 : ZMod p) + ((2 : ℕ) : ZMod p) = 3 by norm_num]
  have : (W⁄ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  exact LargeImage.torsionCoeff_surjective (W⁄ℚ) p
    (LargeImage.galRep_surjective (ℓ := 2) (r := N) W hp2 hΔ0 hcop (Ne.symm hp2) hΔ2 htr' hΔN hv)

end LargeImage

section Local

variable {K : Type} [Field K] [NumberField K]

/-- **From the completion to the ring of integers**: if `ϖ^n` divides the image of an integer `z`
in `𝒪_{K_w}`, then `w^n` divides `(z)` in `𝓞_K`. -/
theorem pow_dvd_span_intCast_of_dvd (w : HeightOneSpectrum (𝓞 K))
    {ϖ : 𝒪[w.adicCompletion K]} (hϖ : Irreducible ϖ) (z : ℤ) (n : ℕ)
    (hd : ϖ ^ n ∣ (z : 𝒪[w.adicCompletion K])) : w.asIdeal ^ n ∣ Ideal.span {(z : 𝓞 K)} := by
  let Kw := w.adicCompletion K
  let O := 𝒪[Kw]
  have hmem : (z : O) ∈ maximalIdeal O ^ n :=
    Ideal.mem_of_dvd _ hd (Ideal.pow_mem_pow ((mem_maximalIdeal ϖ).2 hϖ.not_isUnit) n)
  rw [w.mem_maximalIdeal_integer_pow_iff] at hmem
  have hcast : ((z : O) : Kw) = algebraMap K Kw (algebraMap (𝓞 K) K (z : 𝓞 K)) := by
    rw [map_intCast, map_intCast]
    exact Subring.coe_intCast _ _
  rw [hcast] at hmem
  erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at hmem
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hmem
  rw [HeightOneSpectrum.valuation_of_algebraMap] at hmem
  exact (w.intValuation_le_pow_iff_dvd _ n).1 hmem

/-- **`v_w(N) ∈ {1, 2}`** for a place `w` above a prime `N` of a quadratic number field: `N` lies
in the maximal ideal of `𝒪_{K_w}`, and `w³ ∤ (N)` because the norm of `N` is `N²`. -/
theorem addVal_natCast_eq_one_or_two (hK : Module.finrank ℚ K = 2) {N : ℕ} (hN : N.Prime)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (N : 𝓀[w.adicCompletion K]) = 0) :
    ∃ e : ℕ, (e = 1 ∨ e = 2) ∧
      IsDiscreteValuationRing.addVal 𝒪[w.adicCompletion K] (N : 𝒪[w.adicCompletion K]) = e := by
  let Kw := w.adicCompletion K
  let O := 𝒪[Kw]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hN0 : (N : O) ≠ 0 := by
    intro h
    have h' := congrArg (fun x : O => (x : Kw)) h
    simp only [Subring.coe_natCast, ZeroMemClass.coe_zero] at h'
    exact hN.ne_zero (by exact_mod_cast h')
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.1
    ((IsDiscreteValuationRing.addVal_eq_top_iff (R := O)).not.2 hN0)
  refine ⟨e, ?_, he.symm⟩
  have hnu : ¬ IsUnit (N : O) := by
    have hm : (N : O) ∈ maximalIdeal O := by
      rw [← residue_eq_zero_iff, map_natCast]
      exact hw
    exact (mem_maximalIdeal _).1 hm
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hnu (IsDiscreteValuationRing.addVal_eq_zero_iff.1 he.symm)
  have he3 : e < 3 := by
    by_contra hge
    have hd : ϖ ^ (2 * 1 + 1) ∣ (((-(N : ℤ) ^ 1 : ℤ)) : O) := by
      have h3 : ϖ ^ 3 ∣ (N : O) := by
        apply IsDiscreteValuationRing.addVal_le_iff_dvd.1
        rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
          ← he, nsmul_one]
        exact_mod_cast not_lt.1 hge
      push_cast
      rw [pow_one]
      exact (dvd_neg).2 h3
    exact not_pow_dvd_span_neg_prime_pow hK hN w (pow_dvd_span_intCast_of_dvd w hϖ _ _ hd)
  omega

variable (W : WeierstrassCurve ℤ) {N k : ℕ}

/-- The base change of `W` to `K_w` is the base change of its image in `𝒪_{K_w}`. -/
theorem baseChange_map_integer_eq (w : HeightOneSpectrum (𝓞 K)) :
    (W.map (Int.castRingHom 𝒪[w.adicCompletion K])).baseChange (w.adicCompletion K) =
      ((W⁄ℚ)⁄K)⁄(w.adicCompletion K) := by
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  exact congrArg W.map (RingHom.ext_int _ _)

/-- **Split multiplicative reduction at a place above `N`.** If `|Δ| = N^k` with `k ≠ 0`,
`IsCoprime c₄ Δ`, and the reduction modulo `N` has a singular point `(x₀, y₀)` whose tangent
quadratic `T² + a₁ T − (3 x₀ + a₂)` has a root `α` modulo `N`, then `W` has split multiplicative
reduction over `K_w` at every place `w ∣ N` of a number field `K`. -/
theorem hasSplitMultiplicativeReduction_of_prime_power_disc (hΔ : W.Δ.natAbs = N ^ k) (hk : k ≠ 0) (hcop : IsCoprime W.c₄ W.Δ) (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    (w : HeightOneSpectrum (𝓞 K)) (hw : (N : 𝓀[w.adicCompletion K]) = 0) :
    (((W⁄ℚ)⁄K)⁄(w.adicCompletion K)).HasSplitMultiplicativeReduction 𝒪[w.adicCompletion K] := by
  let Kw := w.adicCompletion K
  let O := 𝒪[Kw]
  let W_O : WeierstrassCurve O := W.map (Int.castRingHom O)
  have hbase : W_O.baseChange Kw = ((W⁄ℚ)⁄K)⁄Kw := baseChange_map_integer_eq W w
  have : IsIntegral O (((W⁄ℚ)⁄K)⁄Kw) := ⟨W_O, hbase.symm⟩
  have hmodel : integralModel O (((W⁄ℚ)⁄K)⁄Kw) = W_O := integralModel_eq_of_baseChange_eq hbase
  have hNm : (N : O) ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff, map_natCast]
    exact hw
  have hΔm : ((W.Δ : ℤ) : O) ∈ maximalIdeal O := by
    rcases Int.natAbs_eq W.Δ with h | h
    · rw [h, hΔ]
      push_cast
      exact Ideal.pow_mem_of_mem _ hNm k (Nat.pos_of_ne_zero hk)
    · rw [h, hΔ]
      push_cast
      exact (maximalIdeal O).neg_mem_iff.2 (Ideal.pow_mem_of_mem _ hNm k (Nat.pos_of_ne_zero hk))
  have hc₄ : IsUnit ((W.c₄ : ℤ) : O) := by
    by_contra hnu
    obtain ⟨u, v, huv⟩ := hcop
    have h1 : ((u * W.c₄ + v * W.Δ : ℤ) : O) ∈ maximalIdeal O := by
      push_cast
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).2 hnu))
        (Ideal.mul_mem_left _ _ hΔm)
    rw [huv, Int.cast_one] at h1
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hmult : (((W⁄ℚ)⁄K)⁄Kw).HasMultiplicativeReduction O := by
    refine (hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄ O _).2 ?_
    rw [hmodel, map_Δ, map_c₄, eq_intCast, eq_intCast]
    exact ⟨(mem_maximalIdeal _).1 hΔm, hc₄⟩
  have := hmult.toIsMinimal
  have hN_res : ((N : ℤ) : 𝓀[Kw]) = 0 := by exact_mod_cast hw
  have hC : (integralModel O (((W⁄ℚ)⁄K)⁄Kw)).map (residue O) =
      W.map (Int.castRingHom 𝓀[Kw]) := by
    rw [hmodel]
    simp only [W_O, WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have cast_zero_of_dvd : ∀ z : ℤ, (N : ℤ) ∣ z → (z : 𝓀[Kw]) = 0 := by
    rintro z ⟨u, rfl⟩
    rw [Int.cast_mul, hN_res, zero_mul]
  have hsing : (W.map (Int.castRingHom 𝓀[Kw])).toAffine.IsSingular (x₀ : 𝓀[Kw]) (y₀ : 𝓀[Kw]) := by
    rw [isSingular_iff', equation_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h0 := cast_zero_of_dvd _ heq
      push_cast at h0
      simpa [WeierstrassCurve.map, eq_intCast] using sub_eq_zero.mp h0
    · have h0 := cast_zero_of_dvd _ hdx
      push_cast at h0
      simp only [WeierstrassCurve.map, eq_intCast]
      linear_combination -h0
    · have h0 := cast_zero_of_dvd _ hdy
      push_cast at h0
      simpa [WeierstrassCurve.map, eq_intCast] using h0
  apply (hmult.splits_nodePolynomial_reduction_iff O).mp
  rw [WeierstrassCurve.reduction, hC, nodePolynomial_eq_of_isSingular _ hsing]
  refine Splits.C_mul ?_ _
  refine (splits_quadratic_iff_exists_root one_ne_zero).2 ⟨(α : 𝓀[Kw]), ?_⟩
  have h0 := cast_zero_of_dvd _ hα_dvd
  push_cast at h0
  simp only [WeierstrassCurve.map, eq_intCast]
  linear_combination h0

/-- **`v_w(Δ_min) = k · e` at a place above `N`**, with `e = v_w(N) ∈ {1, 2}`, for a quadratic
number field `K` and `|Δ| = N^k`, when the equation is minimal over `K_w`. -/
theorem localMinimalDiscriminantValuation_eq_mul_of_prime_power_disc
    (hK : Module.finrank ℚ K = 2) (hN : N.Prime) (hΔ : W.Δ.natAbs = N ^ k)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (N : 𝓀[w.adicCompletion K]) = 0)
    [(((W⁄ℚ)⁄K)⁄(w.adicCompletion K)).IsElliptic]
    [IsMinimal 𝒪[w.adicCompletion K] (((W⁄ℚ)⁄K)⁄(w.adicCompletion K))] :
    ∃ e : ℕ, (e = 1 ∨ e = 2) ∧
      (((W⁄ℚ)⁄K)⁄(w.adicCompletion K)).localMinimalDiscriminantValuation
        𝒪[w.adicCompletion K] = k * e := by
  let Kw := w.adicCompletion K
  let O := 𝒪[Kw]
  let W_O : WeierstrassCurve O := W.map (Int.castRingHom O)
  have hbase : W_O.baseChange Kw = ((W⁄ℚ)⁄K)⁄Kw := baseChange_map_integer_eq W w
  obtain ⟨e, he12, he⟩ := addVal_natCast_eq_one_or_two hK hN w hw
  refine ⟨e, he12, ?_⟩
  have : IsMinimal O (W_O.baseChange Kw) := by
    rw [hbase]
    infer_instance
  have hval₀ : ((((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation O : ENat) =
      IsDiscreteValuationRing.addVal O W_O.Δ :=
    (((W⁄ℚ)⁄K)⁄Kw).localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange O
      (W' := W_O) 1 (by rw [one_smul, hbase])
  have hΔO : IsDiscreteValuationRing.addVal O W_O.Δ = k * e := by
    have : IsDiscreteValuationRing.addVal O ((N : O) ^ k) = k * e := by
      rw [IsDiscreteValuationRing.addVal_pow, he, nsmul_eq_mul]
    rw [map_Δ, eq_intCast]
    rcases Int.natAbs_eq W.Δ with h | h
    · rw [h, hΔ]
      push_cast
      exact this
    · rw [h, hΔ]
      push_cast
      rw [(IsDiscreteValuationRing.addVal O).map_neg]
      exact this
  rw [hΔO] at hval₀
  exact_mod_cast hval₀

/-- **Kolyvagin's local condition at the places above `N`, for `|Δ| = N^k`.** Let `K` be a
quadratic number field, `W/ℤ` with `|Δ| = N^k`, `IsCoprime c₄ Δ`, and a node `(x₀, y₀)` with
tangent slope `α` modulo `N`. For every odd prime `p ∤ k` (`p = N` allowed) and every place
`w ∣ N` of `K`, `DescentClassesVanishAt (W⁄ℚ) p w` holds: `c_w = v_w(Δ_min) = k·e` with
`e ∈ {1, 2}` is prime to `p`. -/
theorem descentClassesVanishAt_of_prime_power_disc (hK : Module.finrank ℚ K = 2) (hN : N.Prime)
    (hΔ : W.Δ.natAbs = N ^ k) (hcop : IsCoprime W.c₄ W.Δ) (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpk : ¬ p ∣ k)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (N : 𝓀[w.adicCompletion K]) = 0) :
    DescentClassesVanishAt (W⁄ℚ) p w := by
  have hk : k ≠ 0 := fun h ↦ hpk (h ▸ dvd_zero p)
  have hΔ0 : W.Δ ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero] at hΔ
    exact pow_ne_zero k hN.ne_zero hΔ.symm
  have : (W⁄ℚ).IsElliptic := LargeImage.isElliptic_Q W hΔ0
  have : ((W⁄ℚ)⁄K).IsElliptic := inferInstanceAs ((W⁄ℚ).map _).IsElliptic
  have : (((W⁄ℚ)⁄K)⁄(w.adicCompletion K)).IsElliptic :=
    inferInstanceAs (((W⁄ℚ)⁄K).map _).IsElliptic
  have hs := hasSplitMultiplicativeReduction_of_prime_power_disc W hΔ hk hcop x₀ y₀ α heq hdy
    hdx hα_dvd w hw
  have := hs.toIsMinimal
  obtain ⟨e, he12, hv⟩ := localMinimalDiscriminantValuation_eq_mul_of_prime_power_disc W hK hN hΔ
    w hw
  refine descentClassesVanishAt_of_splitMultiplicative hK (W⁄ℚ) hp w ?_
  rw [hv]
  intro hd
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · exact hpk h
  · rcases he12 with rfl | rfl
    · exact hp.one_lt.ne' (Nat.dvd_one.1 h)
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)

/-- **Kolyvagin's local condition at every finite place, for `|Δ| = N^k`.** Under the hypotheses
of `descentClassesVanishAt_of_prime_power_disc`, `DescentClassesVanishAt (W⁄ℚ) p w` holds at every
finite place `w` of `K`: above `N` by the Tamagawa number, elsewhere by good reduction. -/
theorem descentClassesVanishAt_forall_of_prime_power_disc (hK : Module.finrank ℚ K = 2)
    (hN : N.Prime) (hΔ : W.Δ.natAbs = N ^ k) (hcop : IsCoprime W.c₄ W.Δ) (x₀ y₀ α : ℤ)
    (heq : (N : ℤ) ∣ (y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀) -
      (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆))
    (hdy : (N : ℤ) ∣ 2 * y₀ + W.a₁ * x₀ + W.a₃)
    (hdx : (N : ℤ) ∣ 3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄ - W.a₁ * y₀)
    (hα_dvd : (N : ℤ) ∣ α ^ 2 + W.a₁ * α - (3 * x₀ + W.a₂))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpk : ¬ p ∣ k) (w : HeightOneSpectrum (𝓞 K)) :
    DescentClassesVanishAt (W⁄ℚ) p w := by
  by_cases hw : (N : 𝓀[w.adicCompletion K]) = 0
  · exact descentClassesVanishAt_of_prime_power_disc W hK hN hΔ hcop x₀ y₀ α heq hdy hdx hα_dvd
      hp hp2 hpk w hw
  · obtain ⟨_, _⟩ := hasGoodReduction_over_K_of_not_dvd W w (by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hΔ]
      intro hdvd
      set q₀ := Rat.HeightOneSpectrum.primesEquiv (w.under (𝓞 ℚ))
      have hEq : (q₀ : ℕ) = N := (Nat.prime_dvd_prime_iff_eq q₀.2 hN).mp (q₀.2.dvd_of_dvd_pow hdvd)
      apply hw
      let _ := w.finitePadicExtension
      have : Fact (q₀ : ℕ).Prime := ⟨q₀.2⟩
      have hchar : CharP 𝓀[w.adicCompletion K] (q₀ : ℕ) :=
        charP_residueField (w.adicCompletion K) (q₀ : ℕ)
      rw [← hEq]
      exact CharP.cast_eq_zero _ _)
    exact descentClassesVanishAt_of_good hK (W⁄ℚ) p w

end Local

end TauTrack.LocalTamagawa
