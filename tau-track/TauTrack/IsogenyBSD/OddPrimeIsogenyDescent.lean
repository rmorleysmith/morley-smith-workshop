/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TauTrack.IsogenyBSD.Transfer
import TauTrack.Szpiro.Places11
import TauTrack.Szpiro.Tamagawa11
import TauTrack.Szpiro.LocalCondition11
import TauTrack.Szpiro.Reduction11
import TauTrack.Szpiro.SelmerDual11
import TauTrack.S56.Sha27ThreeMuEquiv
import TauTrack.S56.Sha27ThreeRelaxedClass
import TauTrack.S56.Sha27ThreeStrictZero
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Comparison
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Annihilator
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Archimedean
import TauCeti.NumberTheory.NumberField.SUnits.Rat.Structure
import TauCeti.NumberTheory.Cyclotomic.ModularCharacter
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.LocalField.Tame.Character
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# General odd prime-degree isogeny descent over `ℚ`

This module develops general, reusable machinery for descent via an odd prime-degree isogeny
`φ : E₁ → E₂` over `ℚ` with a rational kernel point (`ker φ ≅ ℤ/p`, `ker φ̂ ≅ μ_p`) at a prime
level `N` with `p ∣ N - 1` and `p` not a `p`-th power modulo `N`.

## Contents

1. **General `p`-adic and residue-field arithmetic**:
   * `rootsOfUnity_prime_place_eq_one`: **`μ_p(ℚ_p) = 1`** for every odd prime `p` (via the
     binomial expansion `(1 + t)^p - 1 = p t + ∑ C(p, j) t^j + t^p` and the strict valuation
     dominance `p k > k + 1` for `p ≥ 3, k ≥ 1`).
   * `prime_dvd_of_pow_prime_eq`: **`p^i N^j ∈ (ℚ_Nˣ)^p → p ∣ i ∧ p ∣ j`** whenever `p ∣ N - 1`
     and `(p : ZMod N)^((N - 1) / p) ≠ 1`.
   * `exists_eq_mul_pow_of_mem_selmerGroup_two_primes`: `ℚ({p, N}, p) ⊆ {[p^i N^j]}`.

2. **General Weil duality and local Kummer conditions for prime-degree isogenies**:
   * `kerPoint`, `smul_kerCoeff_eq_self`, `kerCoeffBaseChange_bijective`, `weilDual`, `h1WeilDual`,
     `localWeilDual`, `h1LocalWeilDual_kerRes_eq_kummerMap`, `natCard_ker_dual_baseChange_eq_one`,
     `pullbackDifferential_dual_of_one_smul`.
   * Good reduction (`isElliptic_integralModel_of_abs_notMem`), local minimality, local Kummer
     ratios at `p` and `N`, and local Tate duality indices.

3. **Two linearly independent cyclotomic `ℤ/p`-characters unramified outside `{p, N}`**:
   * `cycChar`: finite cyclotomic character `G_ℚ →ₜ* (ZMod m)ˣ` on `SeparableClosure ℚ`,
     surjective by irreducibility of `Φ_m` over `ℚ` and trivial on inertia at every `v ∤ m`.
   * `projP : (ZMod (p^2))ˣ →* Multiplicative (ZMod p)` and
     `projN : (ZMod N)ˣ →* Multiplicative (ZMod p)` (for `p ∣ N - 1`), jointly surjective via CRT.
   * `card_relaxedSelmer_ge_sq`: **`p² ≤ #Sel_φ^{p,N}`** (the archimedean local condition is
     automatic because `H¹(G_ℝ, E₁[φ]) = 0` for odd `p`).

4. **General odd prime-degree descent theorems (Target 3)**:
   * **Direction A (`ker φ ≅ ℤ/p`, `c_N(E₁) = 1, c_N(E₂) = p`)**,
     `selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny`:
     `Sel_φ̂(E₂) = ⊥` and **`#Sel_φ(E₁) ≤ p`** (covers `19a3 → 19a1`, `11a3 → 11a1`).
   * **Direction B (`ker φ̂ ≅ μ_p`, `c_N(E₁) = p, c_N(E₂) = 1`, `Sel_φ(E₁) = ⊥`)**,
     `card_selmerGroup_dual_le_of_odd_prime_isogeny`:
     **`#Sel_φ̂(E₂) ≤ p`** (covers `19a2 → 19a1`, `11a2 → 11a1`, even when `N` IS a `p`-th power
     in `ℚ_p`, as for `19 ≡ 7³ (mod 27)`!).
   * `selmerGroup_eq_bot_of_sha_eq_bot_of_card_point_eq_one`: discharges `Sel_φ(E₁) = ⊥` whenever
     `Ш(E₁) = ⊥` and `#E₂(ℚ) = 1`.
-/

open WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain ValuativeRel
open TauCeti TauCeti.Isogeny TauCeti.ContCohomology TauCeti.GlobalNumberFields
open TauTrack.Szpiro.Places TauTrack.Szpiro.Tamagawa TauTrack.Szpiro.LocalCondition
open TauTrack.Szpiro.Reduction Rat.HeightOneSpectrum
open scoped NumberField WithZero

namespace TauTrack.IsogenyBSD

attribute [-instance] DivisionRing.toRatAlgebra

/-! ### 1. General `p`-adic and residue-field arithmetic -/

section PadicArithmetic

/-- **`μ_p(ℚ_p) = 1` for every odd prime `p`**: if `ζ^p = 1` and `ζ ≠ 1` in `ℚ_p`, then
`t = ζ - 1` has `v_p(t) = k ≥ 1`, so in `0 = (1 + t)^p - 1 = p t + ∑_{j=2}^{p-1} C(p, j) t^j + t^p`
every higher term has strictly smaller valuation than `p t` (using `p ≥ 3 ⇒ p k > k + 1`). -/
theorem rootsOfUnity_prime_place_eq_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ζ : rootsOfUnity p ((place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ)) : ζ = 1 := by
  let vP := place (⟨p, hp⟩ : Nat.Primes)
  let K := vP.adicCompletion ℚ
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hzp : (((ζ : Kˣ) : K)) ^ p = 1 := by
    have h := congrArg Units.val ((mem_rootsOfUnity p (ζ : Kˣ)).mp ζ.2)
    simpa using h
  set z : K := ((ζ : Kˣ) : K)
  by_contra hne
  have hz1 : z ≠ 1 := fun h ↦ hne (Subtype.ext (Units.ext (by simpa [z] using h)))
  have hz0 : z ≠ 0 := (ζ : Kˣ).ne_zero
  -- Step 1: `Valued.v z = 1`
  have hvz1 : Valued.v z = 1 := by
    have hpow : Valued.v z ^ p = 1 := by rw [← map_pow, hzp, map_one]
    have hv0 : Valued.v z ≠ 0 := (map_ne_zero _).mpr hz0
    have hlog := congrArg WithZero.log hpow
    rw [WithZero.log_pow, WithZero.log_one] at hlog
    have h0 : WithZero.log (Valued.v z) = 0 := by
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      simp only [nsmul_eq_mul] at hlog
      exact (mul_eq_zero.mp hlog).resolve_left hp0
    rw [← WithZero.exp_log hv0, h0, WithZero.exp_zero]
  -- Step 2: `t = z - 1 ≠ 0` has residue `0`, hence `Valued.v t < 1`
  set t : K := z - 1
  have ht0 : t ≠ 0 := sub_ne_zero.mpr hz1
  have hvzO : z ∈ 𝒪[K] := by
    rw [vP.integer_eq_adicCompletionIntegers (K := ℚ), ValuationSubring.mem_toSubring,
      HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hvz1.le
  let zO : 𝒪[K] := ⟨z, hvzO⟩
  have hcard_res : Nat.card 𝓀[K] = p := by
    rw [vP.natCard_residueField_adicCompletion_eq_absNorm, absNorm_asIdeal]
    exact natGenerator_place (⟨p, hp⟩ : Nat.Primes)
  have hres_eq : IsLocalRing.residue 𝒪[K] zO = 1 := by
    classical
    set r : 𝓀[K] := IsLocalRing.residue 𝒪[K] zO
    have hrp : r ^ p = 1 := by
      have hzOp : zO ^ p = 1 := Subtype.ext (by simpa [zO] using hzp)
      rw [show r ^ p = IsLocalRing.residue 𝒪[K] (zO ^ p) by rw [map_pow], hzOp, map_one]
    have hr0 : r ≠ 0 := fun h ↦ by
      rw [h, zero_pow hp.ne_zero] at hrp
      exact zero_ne_one hrp
    have hfin : Finite 𝓀[K] := Nat.finite_of_card_ne_zero (by rw [hcard_res]; exact hp.ne_zero)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite _
    have hfc : Fintype.card 𝓀[K] = p := by rw [← Nat.card_eq_fintype_card, hcard_res]
    have hflt : r ^ (p - 1) = 1 := by
      have h := FiniteField.pow_card_sub_one_eq_one r hr0
      rwa [hfc] at h
    have hsplit : r ^ p = r ^ (p - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    rw [hsplit, hflt, one_mul] at hrp
    exact hrp
  have hvt_lt : Valued.v t < 1 := by
    have htO : zO - 1 ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
      (IsLocalRing.residue_eq_zero_iff (zO - 1)).mp (by rw [map_sub, map_one, hres_eq, sub_self])
    have hle : Valued.v ((zO - 1 : 𝒪[K]) : K) ≤ WithZero.exp (-1 : ℤ) := by
      simpa using (vP.mem_maximalIdeal_integer_pow_iff (K := ℚ) (x := zO - 1) (n := 1)).mp
        (by rwa [pow_one])
    exact lt_of_le_of_lt hle (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  -- Step 3: Let `k = -log(Valued.v t) ≥ 1`, so `Valued.v t = exp (-k)` and `Valued.v p = exp (-1)`
  have hvt0 : Valued.v t ≠ 0 := (map_ne_zero _).mpr ht0
  set m : ℤ := WithZero.log (Valued.v t)
  have hvt_eq : Valued.v t = WithZero.exp m := (WithZero.exp_log hvt0).symm
  have hm_le : m ≤ -1 := by
    have hlt : WithZero.exp m < WithZero.exp (0 : ℤ) := by
      rw [← hvt_eq, WithZero.exp_zero]; exact hvt_lt
    rw [WithZero.exp_lt_exp] at hlt
    omega
  have hvp : Valued.v (p : K) = WithZero.exp (-1 : ℤ) := valued_natCast_place ⟨p, hp⟩
  -- Step 4: Expand `0 = (t + 1)^p - 1 = p * t + (∑_{j=2}^{p-1} C(p, j) t^j + t^p)`
  have hexp : (p : K) * t +
      ((∑ j ∈ Finset.Ico 2 p, ((p.choose j : ℕ) : K) * t ^ j) + t ^ p) = 0 := by
    have hbin : (t + 1) ^ p = ∑ j ∈ Finset.range (p + 1), t ^ j * 1 ^ (p - j) * (p.choose j) :=
      add_pow t 1 p
    have htz : t + 1 = z := sub_add_cancel z 1
    rw [htz, hzp] at hbin
    have hsum1 : ∑ j ∈ Finset.range (p + 1), t ^ j * 1 ^ (p - j) * (p.choose j) =
        (∑ j ∈ Finset.range p, ((p.choose j : ℕ) : K) * t ^ j) + t ^ p := by
      rw [Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum2 : ∑ j ∈ Finset.range p, ((p.choose j : ℕ) : K) * t ^ j =
        1 + (p : K) * t + ∑ j ∈ Finset.Ico 2 p, ((p.choose j : ℕ) : K) * t ^ j := by
      have hsplit1 : Finset.range p = Finset.range 2 ∪ Finset.Ico 2 p := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 p) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      rw [hsplit1, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_zero_right, Nat.choose_one_right]
    rw [hsum1, hsum2] at hbin
    linear_combination -hbin
  -- Valuation of leading term `p * t` is `exp (m - 1)`
  have hv_lead : Valued.v ((p : K) * t) = WithZero.exp (m - 1) := by
    rw [map_mul, hvp, hvt_eq, ← WithZero.exp_add]
    congr 1; omega
  -- Valuation of every middle term `C(p, j) * t^j` (`2 ≤ j < p`) is `< exp (m - 1)`
  have hv_mid_lt : Valued.v (∑ j ∈ Finset.Ico 2 p, ((p.choose j : ℕ) : K) * t ^ j) <
      WithZero.exp (m - 1) := by
    refine Valuation.map_sum_lt' _ (WithZero.zero_lt_coe _) fun j hj ↦ ?_
    simp only [Finset.mem_Ico] at hj
    obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega) hj.2
    have hvc : Valued.v ((p.choose j : ℕ) : K) ≤ WithZero.exp (-1 : ℤ) := by
      rw [hc, Nat.cast_mul, map_mul, hvp]
      calc WithZero.exp (-1 : ℤ) * Valued.v (c : K)
          ≤ WithZero.exp (-1 : ℤ) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [valued_natCast vP c]
            simpa using vP.valuation_le_one (c : 𝓞 ℚ)
        _ = WithZero.exp (-1 : ℤ) := mul_one _
    rw [map_mul, map_pow, hvt_eq, ← WithZero.exp_nsmul]
    calc Valued.v ((p.choose j : ℕ) : K) * WithZero.exp (j • m)
        ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (j • m) :=
          mul_le_mul_of_nonneg_right hvc zero_le
      _ = WithZero.exp (-1 + (j : ℤ) * m) := by rw [← WithZero.exp_add, nsmul_eq_mul]
      _ < WithZero.exp (m - 1) := by
          rw [WithZero.exp_lt_exp]
          have hj2 : (2 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj.1
          nlinarith
  -- Valuation of `t^p` is `exp (p * m) < exp (m - 1)` because `p ≥ 3` and `m ≤ -1`
  have hv_tp_lt : Valued.v (t ^ p) < WithZero.exp (m - 1) := by
    rw [map_pow, hvt_eq, ← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_lt_exp]
    have hp3Z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
    nlinarith
  -- Ultrametric triangle inequality gives `Valued.v 0 = exp (m - 1)`, contradiction
  have hv_tail_lt : Valued.v ((∑ j ∈ Finset.Ico 2 p, ((p.choose j : ℕ) : K) * t ^ j) + t ^ p) <
      Valued.v ((p : K) * t) := by
    rw [hv_lead]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hv_mid_lt hv_tp_lt)
  have hv0 : Valued.v ((0 : K)) = WithZero.exp (m - 1) := by
    rw [← hexp, Valuation.map_add_eq_of_lt_left _ hv_tail_lt, hv_lead]
  rw [map_zero] at hv0
  exact WithZero.zero_ne_coe hv0

private theorem place_ne_of_ne {p N : ℕ} (hp : p.Prime) (hN : N.Prime) (hpN : p ≠ N) :
    place (⟨p, hp⟩ : Nat.Primes) ≠ place (⟨N, hN⟩ : Nat.Primes) := fun h ↦
  hpN (by
    have hgen := congrArg Rat.HeightOneSpectrum.natGenerator h
    rwa [natGenerator_place (⟨p, hp⟩ : Nat.Primes),
      natGenerator_place (⟨N, hN⟩ : Nat.Primes)] at hgen)

private theorem valued_natCast_of_ne_place {p N : ℕ} (hp : p.Prime) (hN : N.Prime) (hpN : p ≠ N) :
    Valued.v (p : (place (⟨N, hN⟩ : Nat.Primes)).adicCompletion ℚ) = 1 := by
  have h := valuation_natGenerator_of_ne
    (v := place (⟨p, hp⟩ : Nat.Primes)) (w := place (⟨N, hN⟩ : Nat.Primes))
    (place_ne_of_ne hp hN hpN).symm
  rw [natGenerator_place (⟨p, hp⟩ : Nat.Primes)] at h
  rw [valued_natCast (place (⟨N, hN⟩ : Nat.Primes)) p]
  exact h

/-- **`p^i` is a `p`-th power in `ℚ_N` only if `p ∣ i`**, whenever `p` and `N` are distinct primes
with `p ∣ N - 1` and `(p : ZMod N) ^ ((N - 1) / p) ≠ 1`. -/
theorem prime_dvd_of_pow_prime_eq_prime_pow {p N : ℕ} (hp : p.Prime) (hN : N.Prime) (hpN : p ≠ N)
    (hp_div : p ∣ N - 1) (hnotpow : (p : ZMod N) ^ ((N - 1) / p) ≠ 1)
    {i : ℕ} {z : (place (⟨N, hN⟩ : Nat.Primes)).adicCompletion ℚ}
    (hz : z ^ p = (p : (place (⟨N, hN⟩ : Nat.Primes)).adicCompletion ℚ) ^ i) : p ∣ i := by
  let vN := place (⟨N, hN⟩ : Nat.Primes)
  let K := vN.adicCompletion ℚ
  have hvp_N : Valued.v (p : K) = 1 := valued_natCast_of_ne_place hp hN hpN
  have hp0_N : (p : K) ≠ 0 := fun h ↦ by
    have := hvp_N; rw [h, map_zero] at this; exact zero_ne_one this
  have hz0 : z ≠ 0 := fun h ↦ by
    rw [h, zero_pow hp.ne_zero] at hz
    exact pow_ne_zero i hp0_N hz.symm
  -- Step 1: `Valued.v z = 1`
  have hv1 : Valued.v z = 1 := by
    have hpow : Valued.v z ^ p = 1 := by rw [← map_pow, hz, map_pow, hvp_N, one_pow]
    have hv0 : Valued.v z ≠ 0 := (map_ne_zero _).mpr hz0
    have hlog := congrArg WithZero.log hpow
    rw [WithZero.log_pow, WithZero.log_one] at hlog
    have h0 : WithZero.log (Valued.v z) = 0 := by
      have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      simp only [nsmul_eq_mul] at hlog
      exact (mul_eq_zero.mp hlog).resolve_left hp0
    rw [← WithZero.exp_log hv0, h0, WithZero.exp_zero]
  -- Step 2: Reduce to the residue field `𝓀[ℚ_N]` (cardinality `N`)
  have hzO : z ∈ 𝒪[K] := by
    rw [vN.integer_eq_adicCompletionIntegers (K := ℚ), ValuationSubring.mem_toSubring,
      HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hv1.le
  let z' : 𝒪[K] := ⟨z, hzO⟩
  have hpO : (((p : 𝒪[K]) : K)) = (p : K) := map_natCast (SubringClass.subtype 𝒪[K]) p
  have hz' : z' ^ p = (p : 𝒪[K]) ^ i := Subtype.ext (by simp [z', hpO]; exact hz)
  let r : 𝓀[K] := IsLocalRing.residue 𝒪[K] z'
  have hr : r ^ p = (p : 𝓀[K]) ^ i := by
    show IsLocalRing.residue 𝒪[K] z' ^ p = (p : 𝓀[K]) ^ i
    rw [← map_pow, hz', map_pow, map_natCast]
  have hp_res0 : (p : 𝓀[K]) ≠ 0 := by
    rw [Ne, vN.natCast_residueField_adicCompletion_eq_zero_iff (K := ℚ),
      natCast_mem_place_iff (⟨N, hN⟩ : Nat.Primes)]
    intro h
    exact hpN ((Nat.prime_dvd_prime_iff_eq hN hp).mp h).symm
  have hr0 : r ≠ 0 := fun h ↦ by
    rw [h, zero_pow hp.ne_zero] at hr
    exact pow_ne_zero i hp_res0 hr.symm
  have hcard_res : Nat.card 𝓀[K] = N := by
    rw [vN.natCard_residueField_adicCompletion_eq_absNorm, absNorm_asIdeal]
    exact natGenerator_place (⟨N, hN⟩ : Nat.Primes)
  classical
  have : Finite 𝓀[K] := Nat.finite_of_card_ne_zero (by rw [hcard_res]; exact hN.ne_zero)
  let _ : Fintype 𝓀[K] := Fintype.ofFinite _
  have hfc : Fintype.card 𝓀[K] = N := by rw [← Nat.card_eq_fintype_card, hcard_res]
  have hflt_r : r ^ (N - 1) = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one r hr0
    rwa [hfc] at this
  have hflt_p : (p : 𝓀[K]) ^ (N - 1) = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (p : 𝓀[K]) hp_res0
    rwa [hfc] at this
  -- Let `q = (N - 1) / p`, `u = (p : 𝓀[K]) ^ q`. Then `u ^ p = 1`, `u ≠ 1`, `u ^ i = 1` ⇒ `p ∣ i`.
  set q : ℕ := (N - 1) / p
  have hN1 : p * q = N - 1 := Nat.mul_div_cancel' hp_div
  set u : 𝓀[K] := (p : 𝓀[K]) ^ q
  have hup : u ^ p = 1 := by rw [← pow_mul, mul_comm, hN1, hflt_p]
  have hui : u ^ i = 1 := by
    calc u ^ i = ((p : 𝓀[K]) ^ i) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (r ^ p) ^ q := by rw [hr]
      _ = r ^ (N - 1) := by rw [← pow_mul, hN1]
      _ = 1 := hflt_r
  have hu_ne : u ≠ 1 := by
    intro hu1
    have hsub : ((p ^ q - 1 : ℕ) : 𝓀[K]) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_pow q p hp.pos), Nat.cast_pow, Nat.cast_one]
      exact sub_eq_zero.mpr hu1
    rw [vN.natCast_residueField_adicCompletion_eq_zero_iff (K := ℚ),
      natCast_mem_place_iff (⟨N, hN⟩ : Nat.Primes)] at hsub
    have hmod : ((p ^ q - 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ N).mpr hsub
    rw [Nat.cast_sub (Nat.one_le_pow q p hp.pos), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hmod
    exact hnotpow hmod
  have : Fact p.Prime := ⟨hp⟩
  have hord : orderOf u = p := orderOf_eq_prime hup hu_ne
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hui

/-- **`p^i N^j` is a `p`-th power in `ℚ_N` only if `p ∣ i` and `p ∣ j`.** -/
theorem prime_dvd_of_pow_prime_eq {p N : ℕ} (hp : p.Prime) (hN : N.Prime) (hpN : p ≠ N)
    (hp_div : p ∣ N - 1) (hnotpow : (p : ZMod N) ^ ((N - 1) / p) ≠ 1)
    {i j : ℕ} {y : (place (⟨N, hN⟩ : Nat.Primes)).adicCompletion ℚ}
    (hy : y ^ p = (p : (place (⟨N, hN⟩ : Nat.Primes)).adicCompletion ℚ) ^ i *
      (N : (place (⟨N, hN⟩ : Nat.Primes)).adicCompletion ℚ) ^ j) : p ∣ i ∧ p ∣ j := by
  let vN := place (⟨N, hN⟩ : Nat.Primes)
  let K := vN.adicCompletion ℚ
  have hvp_N : Valued.v (p : K) = 1 := valued_natCast_of_ne_place hp hN hpN
  have hvN_N : Valued.v (N : K) = WithZero.exp (-1 : ℤ) := valued_natCast_place (⟨N, hN⟩ : Nat.Primes)
  have hN0_N : (N : K) ≠ 0 := fun h ↦ by
    have := hvN_N; rw [h, map_zero] at this; exact WithZero.zero_ne_coe this
  have hv : Valued.v y ^ p = WithZero.exp (-1 : ℤ) ^ j := by
    rw [← map_pow, hy, map_mul, map_pow, map_pow, hvp_N, hvN_N, one_pow, one_mul]
  have hlog := congrArg WithZero.log hv
  rw [WithZero.log_pow, WithZero.log_pow, WithZero.log_exp] at hlog
  simp only [nsmul_eq_mul, mul_neg_one] at hlog
  have hj : p ∣ j := by
    have hZ : (p : ℤ) ∣ (j : ℤ) := ⟨-WithZero.log (Valued.v y), by linarith⟩
    exact_mod_cast hZ
  obtain ⟨k, rfl⟩ := hj
  refine ⟨prime_dvd_of_pow_prime_eq_prime_pow hp hN hpN hp_div hnotpow
    (z := y / (N : K) ^ k) ?_, dvd_mul_right p k⟩
  rw [div_pow, hy, ← pow_mul, mul_comm k p, mul_div_assoc,
    div_self (pow_ne_zero _ hN0_N), mul_one]

/-- **`p^i N^j` is a `p`-th power in `ℚ` only if `p ∣ i` and `p ∣ j`** (already in `ℚ_N`). -/
theorem prime_dvd_of_rat_pow_prime_eq {p N : ℕ} (hp : p.Prime) (hN : N.Prime) (hpN : p ≠ N)
    (hp_div : p ∣ N - 1) (hnotpow : (p : ZMod N) ^ ((N - 1) / p) ≠ 1)
    {i j : ℕ} {b : ℚ} (hb : b ^ p = (p : ℚ) ^ i * (N : ℚ) ^ j) : p ∣ i ∧ p ∣ j := by
  refine prime_dvd_of_pow_prime_eq hp hN hpN hp_div hnotpow
    (y := algebraMap ℚ ((place ⟨N, hN⟩).adicCompletion ℚ) b) ?_
  rw [← map_pow, hb, map_mul, map_pow, map_pow, map_natCast, map_natCast]

private theorem zpow_eq_pow_mul_pow_prime {K : Type*} [Field K] {x : K} (hx : x ≠ 0)
    {p : ℕ} (hp : 0 < p) (z : ℤ) :
    x ^ z = x ^ (z % (p : ℤ)).toNat * (x ^ (z / (p : ℤ))) ^ p := by
  have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (Nat.cast_ne_zero.mpr hp.ne')
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hx]
  congr 1
  have hdiv := Int.emod_add_mul_ediv z (p : ℤ)
  linarith

private theorem set_two_primes_eq {p N : ℕ} (hp : p.Prime) (hN : N.Prime) :
    ({place (⟨p, hp⟩ : Nat.Primes), place (⟨N, hN⟩ : Nat.Primes)} : Set (HeightOneSpectrum (𝓞 ℚ))) =
      {v | (primesEquiv v : ℕ) ∈ (({p, N} : Finset ℕ) : Set ℕ)} := by
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl)
    · left; rw [Szpiro.SelmerDual.primesEquiv_place (⟨p, hp⟩ : Nat.Primes)]
    · right; rw [Szpiro.SelmerDual.primesEquiv_place (⟨N, hN⟩ : Nat.Primes)]
  · rintro (h | h)
    · left
      exact primesEquiv.injective (by
        rw [Szpiro.SelmerDual.primesEquiv_place (⟨p, hp⟩ : Nat.Primes)]; exact Subtype.ext h)
    · right
      exact primesEquiv.injective (by
        rw [Szpiro.SelmerDual.primesEquiv_place (⟨N, hN⟩ : Nat.Primes)]; exact Subtype.ext h)

private theorem prod_two_primes {p N : ℕ} (hpN : p ≠ N)
    (z : (({p, N} : Finset ℕ) : Type) → ℤ) :
    ∏ q : (({p, N} : Finset ℕ) : Type), ((q : ℕ) : ℚ) ^ z q =
      (p : ℚ) ^ z ⟨p, by simp⟩ * (N : ℚ) ^ z ⟨N, by simp⟩ := by
  rw [Fintype.prod_eq_mul ⟨p, by simp⟩ ⟨N, by simp⟩ (fun h ↦ hpN (congrArg Subtype.val h))]
  rintro ⟨x, hx⟩ ⟨h1, h2⟩
  exfalso
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

/-- **`ℚ({p, N}, p) ⊆ {[p^i N^j]}`**: for any odd prime `p` and distinct prime `N`, every class
in `ℚ({p, N}, p)` is represented by `p^i N^j` times a `p`-th power, with `i, j < p`. -/
theorem exists_eq_mul_pow_of_mem_selmerGroup_two_primes {p N : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hN : N.Prime) (hpN : p ≠ N) {a : ℚˣ}
    (ha : (QuotientGroup.mk a : ℚˣ ⧸ (powMonoidHom p : ℚˣ →* ℚˣ).range) ∈
      selmerGroup (R := 𝓞 ℚ) (K := ℚ) (S := {place ⟨p, hp⟩, place ⟨N, hN⟩}) (n := p)) :
    ∃ i : ℕ, i < p ∧ ∃ j : ℕ, j < p ∧ ∃ d : ℚˣ,
      (a : ℚ) = (p : ℚ) ^ i * (N : ℚ) ^ j * (d : ℚ) ^ p := by
  obtain ⟨c, hc⟩ := selmerGroup.exists_mul_pow_mem_unit ℚ {place ⟨p, hp⟩, place ⟨N, hN⟩} p
    (Szpiro.SelmerDual.closure_classGroupMk _) ha
  rw [set_two_primes_eq hp hN] at hc
  have hpr : ∀ q ∈ ({p, N} : Finset ℕ), q.Prime := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  obtain ⟨ε, z, hz⟩ := (TauCeti.mem_sUnits_rat_iff_eq_sign_mul_prod
    (S := ({p, N} : Finset ℕ)) hpr).1 hc
  rw [prod_two_primes hpN] at hz
  let tp : (({p, N} : Finset ℕ) : Type) := ⟨p, by simp⟩
  let tN : (({p, N} : Finset ℕ) : Type) := ⟨N, by simp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hε : ((ε : ℤ) : ℚ) = ((ε : ℤ) : ℚ) ^ p := by
    rcases Int.units_eq_one_or ε with h | h
    · simp [h]
    · simp [h, Odd.neg_one_pow hp_odd]
  have hc0 : (c : ℚ) ≠ 0 := c.ne_zero
  have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hNQ0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne_zero
  have hmod_p_lt : (z tp % (p : ℤ)).toNat < p := by
    have hnn := Int.emod_nonneg (z tp) (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hlt := Int.emod_lt_of_pos (z tp) (Nat.cast_pos.mpr hp.pos)
    omega
  have hmod_N_lt : (z tN % (p : ℤ)).toNat < p := by
    have hnn := Int.emod_nonneg (z tN) (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hlt := Int.emod_lt_of_pos (z tN) (Nat.cast_pos.mpr hp.pos)
    omega
  refine ⟨(z tp % (p : ℤ)).toNat, hmod_p_lt, (z tN % (p : ℤ)).toNat, hmod_N_lt,
    Units.mk0 (((ε : ℤ) : ℚ) * (p : ℚ) ^ (z tp / (p : ℤ)) * (N : ℚ) ^ (z tN / (p : ℤ)) / c)
      (by simp [hc0, hpQ0, hNQ0, zpow_ne_zero, ε.ne_zero]), ?_⟩
  simp only [Units.val_mk0]
  have hz' : (a : ℚ) * (c : ℚ) ^ p = ((ε : ℤ) : ℚ) * ((p : ℚ) ^ z tp * (N : ℚ) ^ z tN) := by
    simpa using hz
  rw [div_pow, mul_pow, mul_pow, ← hε]
  field_simp
  rw [hz', zpow_eq_pow_mul_pow_prime hpQ0 hp.pos (z tp),
    zpow_eq_pow_mul_pow_prime hNQ0 hp.pos (z tN)]
  ring

end PadicArithmetic

/-! ### 2. General Weil duality, good reduction, and local Kummer conditions -/

section GeneralPrimeIsogeny

/-- Good reduction at `v` when `|W.Δ| = n` and `n ∉ v` (covers both signs `W.Δ = ±n`). -/
theorem isElliptic_integralModel_of_abs_notMem (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hΔ : |W.Δ| = (n : ℤ)) (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) :
    letI := isIntegral_adicCompletion W v
    (integralModel 𝒪[v.adicCompletion ℚ]
      ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ))).IsElliptic := by
  let _ := isIntegral_adicCompletion W v
  have hint : integralModel 𝒪[v.adicCompletion ℚ] ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ))
      = W.map (Int.castRingHom 𝒪[v.adicCompletion ℚ]) :=
    integralModel_eq_of_baseChange_eq (baseChange_map_adicCompletion W v)
  rw [hint, isElliptic_iff, map_Δ]
  rcases abs_choice W.Δ with h | h
  · rw [h] at hΔ
    rw [hΔ, map_natCast]
    exact (v.isUnit_natCast_integer_adicCompletion_iff (K := ℚ) n).2 hn
  · rw [h, neg_eq_iff_eq_neg] at hΔ
    rw [hΔ, map_neg, map_natCast, IsUnit.neg_iff]
    exact (v.isUnit_natCast_integer_adicCompletion_iff (K := ℚ) n).2 hn

/-- `c_p(W) = 1` whenever `|W.Δ| = N^k` and `p ≠ N` are primes. -/
theorem tamagawaNumberAt_eq_one_of_abs_Δ_prime_pow (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic] {p N k : ℕ} (hp : p.Prime) (hN : N.Prime) (hpN : p ≠ N)
    (hΔ : |W.Δ| = (N : ℤ) ^ k) :
    (W.baseChange ℚ).tamagawaNumberAt (place ⟨p, hp⟩) = 1 := by
  have hndvd : ¬ (p : ℤ) ∣ W.Δ := by
    intro h
    have habs : (p : ℤ) ∣ |W.Δ| := by
      rcases abs_choice W.Δ with h' | h'
      · rwa [h']
      · rwa [h', dvd_neg]
    rw [hΔ] at habs
    have hnat : p ∣ N ^ k := by exact_mod_cast habs
    exact hpN ((Nat.prime_dvd_prime_iff_eq hp hN).mp (hp.dvd_of_dvd_pow hnat))
  rw [tamagawaNumberAt_eq_tateLocalIndex (place ⟨p, hp⟩) hp (irreducible_natCast_place ⟨p, hp⟩)
    W 1 (s := .I 0) (by rw [one_smul, isTateTerminal_I_zero]; exact hndvd)]
  exact tateLocalIndex_I_zero

/-- Local minimality at `place ⟨q, hq⟩` from `|W.Δ| = N^k` when either `q ≠ N` or `k < 12`. -/
theorem isMinimal_place_of_abs_Δ_prime_pow (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic]
    {q N k : ℕ} (hq : q.Prime) (hN : N.Prime) (hΔ : |W.Δ| = (N : ℤ) ^ k)
    (h : q ≠ N ∨ k < 12) :
    IsMinimal (Localization.AtPrime (place ⟨q, hq⟩).asIdeal) (W.baseChange ℚ) := by
  refine isMinimal_place_of_not_dvd ⟨q, hq⟩ W fun hdvd ↦ ?_
  have habs : ((q : ℤ) ^ 12) ∣ |W.Δ| := by
    rcases abs_choice W.Δ with h' | h'
    · rwa [h']
    · rwa [h', dvd_neg]
  rw [hΔ] at habs
  have hnat : q ^ 12 ∣ N ^ k := by exact_mod_cast habs
  rcases h with hne | hlt
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq hN).mp
      (hq.dvd_of_dvd_pow ((dvd_pow_self q (by norm_num : 12 ≠ 0)).trans hnat)))
  · have hqN : q = N := (Nat.prime_dvd_prime_iff_eq hq hN).mp
      (hq.dvd_of_dvd_pow ((dvd_pow_self q (by norm_num : 12 ≠ 0)).trans hnat))
    subst hqN
    have hle := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hnat
    omega

/-- Dual differential pullback `φ̂^* ω₁ = p • ω₂` from `φ^* ω₂ = 1 • ω₁` and `deg φ = p`. -/
theorem pullbackDifferential_dual_of_one_smul
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine) {p : ℕ} (hdeg : φ.degree = p)
    (hdiff : φ.pullbackDifferential (invariantDifferential E₂.toAffine) =
      (1 : ℚ) • invariantDifferential E₁.toAffine) :
    φ.dual.pullbackDifferential (invariantDifferential E₁.toAffine) =
      (p : ℚ) • invariantDifferential E₂.toAffine := by
  have h := φ.ofIsogeny_comp_ofIsogeny_dual
  rw [hdeg, ← natCast_zsmul] at h
  have h' := congrArg (fun f : Hom E₂.toAffine E₂.toAffine ↦
    f.pullbackDifferential (invariantDifferential E₂.toAffine)) h
  simp only [Hom.pullbackDifferential_comp, LinearMap.comp_apply,
    Hom.pullbackDifferential_ofIsogeny, hdiff, one_smul] at h'
  rw [Hom.pullbackDifferential_zsmul_id_invariantDifferential] at h'
  rw [h', ← Int.cast_smul_eq_zsmul ℚ]
  simp

/-- `|p|_p = p⁻¹` at the place `p`. -/
theorem normalizedAbsoluteValue_prime_place {p : ℕ} (hp : p.Prime) :
    TauCeti.normalizedAbsoluteValue ((place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ)
      (algebraMap ℚ ((place (⟨p, hp⟩ : Nat.Primes)).adicCompletion ℚ) (p : ℚ)) = (p : ℚ)⁻¹ := by
  let vP := place (⟨p, hp⟩ : Nat.Primes)
  have hirr : Irreducible (p : 𝒪[vP.adicCompletion ℚ]) := irreducible_natCast_place (⟨p, hp⟩ : Nat.Primes)
  have h := TauCeti.normalizedAbsoluteValue_irreducible hirr
  have hcard : Nat.card 𝓀[vP.adicCompletion ℚ] = p := by
    rw [vP.natCard_residueField_adicCompletion_eq_absNorm, absNorm_asIdeal]
    exact natGenerator_place (⟨p, hp⟩ : Nat.Primes)
  have hpO : (((p : 𝒪[vP.adicCompletion ℚ]) : vP.adicCompletion ℚ)) = (p : vP.adicCompletion ℚ) :=
    map_natCast (SubringClass.subtype 𝒪[vP.adicCompletion ℚ]) p
  rw [hcard, hpO] at h
  rw [map_natCast, h]
  simp

/-- `|p|_N = 1` at a prime `N ≠ p`. -/
theorem normalizedAbsoluteValue_prime_place_of_ne {p N : ℕ} (hp : p.Prime) (hN : N.Prime)
    (hpN : p ≠ N) :
    TauCeti.normalizedAbsoluteValue ((place (⟨N, hN⟩ : Nat.Primes)).adicCompletion ℚ)
      (algebraMap ℚ ((place (⟨N, hN⟩ : Nat.Primes)).adicCompletion ℚ) (p : ℚ)) = 1 := by
  let vN := place (⟨N, hN⟩ : Nat.Primes)
  have hp_notMem : (p : 𝓞 ℚ) ∉ vN.asIdeal := by
    rw [natCast_mem_place_iff (⟨N, hN⟩ : Nat.Primes)]
    exact fun h ↦ hpN ((Nat.prime_dvd_prime_iff_eq hN hp).mp h).symm
  obtain ⟨u, hu⟩ := (vN.isUnit_natCast_integer_adicCompletion_iff (K := ℚ) p).2 hp_notMem
  have hval : ((u : 𝒪[vN.adicCompletion ℚ]) : vN.adicCompletion ℚ) =
      algebraMap ℚ (vN.adicCompletion ℚ) (p : ℚ) := by
    rw [hu]; simp
  rw [← hval]
  exact TauCeti.normalizedAbsoluteValue_coe_unit u

/-! #### General prime-degree kernel point & Weil duality -/

section PrimeKerWeil

variable {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
  (φ : Isogeny E₁.toAffine E₂.toAffine) {p : ℕ} (hp : p.Prime) (hdeg : φ.degree = p)
  (P₀ : E₁.toAffine.Point) (hP₀_ne : P₀ ≠ 0) (hP₀_ker : (Hom.ofIsogeny φ).pointMap P₀ = 0)

omit [E₁.IsElliptic] [E₂.IsElliptic] in
include hp hdeg in
theorem isUnit_degree_of_prime : IsUnit (φ.degree : ℚ) := by
  rw [hdeg]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)

include hp hdeg in
theorem isSeparable_of_prime :
    Algebra.IsSeparable φ.fieldPullback.fieldRange E₁.toAffine.FunctionField :=
  (φ.isSeparable_dual_and_self_iff.2 (by rw [hdeg]; exact Nat.cast_ne_zero.mpr hp.ne_zero)).2

include hp hdeg in
theorem isSeparable_dual_of_prime :
    Algebra.IsSeparable φ.dual.fieldPullback.fieldRange E₂.toAffine.FunctionField :=
  (φ.isSeparable_dual_and_self_iff.2 (by rw [hdeg]; exact Nat.cast_ne_zero.mpr hp.ne_zero)).1

/-- The rational generator of `E₁(ℚˢ)[φ]`. -/
noncomputable def primeKerPoint : (Hom.ofIsogeny φ).KerCoeff :=
  ⟨E₁.basePointCoeff P₀, by
    classical
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, Hom.pointCoeffMap_basePointCoeff]
    exact (congrArg _ hP₀_ker).trans (map_zero _)⟩

include hP₀_ne in
theorem primeKerPoint_ne_zero : primeKerPoint φ P₀ hP₀_ker ≠ 0 := fun h ↦ hP₀_ne <|
  E₁.basePointCoeff_injective <| (congrArg Subtype.val h).trans (map_zero _).symm

theorem smul_primeKerPoint (σ : AbsoluteGaloisGroup ℚ) :
    σ • primeKerPoint φ P₀ hP₀_ker = primeKerPoint φ P₀ hP₀_ker :=
  Subtype.ext (smul_basePointCoeff _ σ P₀)

include hp hdeg hP₀_ne in
theorem zmultiples_primeKerPoint :
    AddSubgroup.zmultiples (primeKerPoint φ P₀ hP₀_ker) = ⊤ := by
  have := isSeparable_of_prime φ hp hdeg
  have hcard : Nat.card (Hom.ofIsogeny φ).KerCoeff = p := by
    rw [natCard_kerCoeff_eq_degree, hdeg]
  have : Fact (Nat.card (Hom.ofIsogeny φ).KerCoeff).Prime := ⟨hcard ▸ hp⟩
  exact (AddSubgroup.zmultiples (primeKerPoint φ P₀ hP₀_ker)).eq_bot_or_eq_top_of_prime_card.resolve_left
    fun h ↦ primeKerPoint_ne_zero φ P₀ hP₀_ne hP₀_ker (AddSubgroup.zmultiples_eq_bot.1 h)

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- **`G_ℚ` acts trivially on `E₁(ℚˢ)[φ]`.** -/
theorem smul_kerCoeff_of_rational_ker (σ : AbsoluteGaloisGroup ℚ)
    (P : (Hom.ofIsogeny φ).KerCoeff) : σ • P = P := by
  have hmem : P ∈ AddSubgroup.zmultiples (primeKerPoint φ P₀ hP₀_ker) :=
    zmultiples_primeKerPoint φ hp hdeg P₀ hP₀_ne hP₀_ker ▸ AddSubgroup.mem_top P
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
  rw [smul_comm, smul_primeKerPoint]

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- `E₁(ℚˢ)[φ] ≃+ ZMod p` via `k ↦ k • primeKerPoint`. -/
noncomputable def kerCoeffEquivZMod :
    (Hom.ofIsogeny φ).KerCoeff ≃+ ZMod p := by
  haveI := isSeparable_of_prime φ hp hdeg
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (Hom.ofIsogeny φ).KerCoeff = p := by
    rw [natCard_kerCoeff_eq_degree, hdeg]
  have hord : addOrderOf (primeKerPoint φ P₀ hP₀_ker) = p := by
    have hfin : Finite (Hom.ofIsogeny φ).KerCoeff :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
    have hdvd : addOrderOf (primeKerPoint φ P₀ hP₀_ker) ∣ p := by
      rw [← hcard]; exact addOrderOf_dvd_natCard _
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) (primeKerPoint_ne_zero φ P₀ hP₀_ne hP₀_ker)
    · exact hp'
  let f : ZMod p →+ (Hom.ofIsogeny φ).KerCoeff :=
    ZMod.lift p ⟨zmultiplesHom _ (primeKerPoint φ P₀ hP₀_ker), by
      simp [zmultiplesHom_apply, ← hord, natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
  have hsurj : Function.Surjective f := fun P ↦ by
    have hmem : P ∈ AddSubgroup.zmultiples (primeKerPoint φ P₀ hP₀_ker) :=
      zmultiples_primeKerPoint φ hp hdeg P₀ hP₀_ne hP₀_ker ▸ AddSubgroup.mem_top P
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
    refine ⟨(k : ZMod p), ?_⟩
    simp [f, zmultiplesHom_apply]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h2 : a.val • primeKerPoint φ P₀ hP₀_ker = 0 := by
      have h1 : f ((a.val : ℤ) : ZMod p) = 0 := by simpa [ZMod.natCast_zmod_val] using ha
      have hlift : f ((a.val : ℤ) : ZMod p) = (a.val : ℤ) • primeKerPoint φ P₀ hP₀_ker :=
        (ZMod.lift_coe (n := p) _ (a.val : ℤ)).trans (zmultiplesHom_apply _ _ _)
      rw [hlift, natCast_zsmul] at h1
      exact h1
    have hdvd : addOrderOf (primeKerPoint φ P₀ hP₀_ker) ∣ a.val :=
      addOrderOf_dvd_of_nsmul_eq_zero h2
    rw [hord] at hdvd
    exact ZMod.val_injective p (by simpa using Nat.eq_zero_of_dvd_of_lt hdvd a.val_lt)
  exact (AddEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

include hp hdeg in
/-- `E₁(ℚˢ)[φ] → E₁(Lˢ)[φ]` is bijective for every field `L ⊇ ℚ`. -/
theorem kerCoeffBaseChange_bijective_of_prime (L : Type*) [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) :
    Function.Bijective (φ.kerCoeffBaseChange τ) := by
  have := charZero_of_algebraRat L
  have := isSeparable_of_prime φ hp hdeg
  have hdL : (φ.baseChange L).degree = p := (Isogeny.degree_map φ _).trans hdeg
  have : Algebra.IsSeparable (φ.baseChange L).fieldPullback.fieldRange
      (E₁.baseChange L).toAffine.FunctionField :=
    ((φ.baseChange L).isSeparable_dual_and_self_iff.2 (by
      rw [hdL]; exact Nat.cast_ne_zero.mpr hp.ne_zero)).2
  have hinj : Function.Injective (φ.kerCoeffBaseChange τ) := fun x y h ↦
    Subtype.ext (S56.Sha27Three.pointCoeffBaseChange_injective _ τ (congrArg Subtype.val h))
  have hL : Nat.card (Hom.ofIsogeny (φ.baseChange L)).KerCoeff = p := by
    rw [natCard_kerCoeff_eq_degree, hdL]
  have hQ : Nat.card (Hom.ofIsogeny φ).KerCoeff = p := by
    rw [natCard_kerCoeff_eq_degree, hdeg]
  have : Finite (Hom.ofIsogeny (φ.baseChange L)).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [hL]; exact hp.ne_zero)
  exact hinj.bijective_of_nat_card_le (by rw [hL, hQ])

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- **`G_L` acts trivially on `E₁(Lˢ)[φ]`.** -/
theorem smul_kerCoeff_baseChange_of_rational_ker (L : Type*) [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) (g : AbsoluteGaloisGroup L)
    (P : (Hom.ofIsogeny (φ.baseChange L)).KerCoeff) : g • P = P := by
  obtain ⟨Q, rfl⟩ := (kerCoeffBaseChange_bijective_of_prime φ hp hdeg L τ).2 P
  rw [← φ.kerCoeffBaseChange_smul τ, smul_kerCoeff_of_rational_ker φ hp hdeg P₀ hP₀_ne hP₀_ker]

include hp hdeg in
/-- `E₂(ℚˢ)[φ̂] → E₂(Lˢ)[φ̂]` is bijective for every field `L ⊇ ℚ`. -/
theorem kerCoeffBaseChange_dual_bijective_of_prime (L : Type*) [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) :
    Function.Bijective (φ.dual.kerCoeffBaseChange τ) := by
  have := charZero_of_algebraRat L
  have := isSeparable_of_prime φ hp hdeg
  have := isSeparable_dual_of_prime φ hp hdeg
  have hdL : (φ.dual.baseChange L).degree = p :=
    (Isogeny.degree_map φ.dual _).trans ((Isogeny.degree_dual φ).trans hdeg)
  have : Algebra.IsSeparable (φ.dual.baseChange L).fieldPullback.fieldRange
      (E₂.baseChange L).toAffine.FunctionField :=
    ((φ.dual.baseChange L).isSeparable_dual_and_self_iff.2 (by
      rw [hdL]; exact Nat.cast_ne_zero.mpr hp.ne_zero)).2
  have hinj : Function.Injective (φ.dual.kerCoeffBaseChange τ) := fun x y h ↦
    Subtype.ext (S56.Sha27Three.pointCoeffBaseChange_injective _ τ (congrArg Subtype.val h))
  have hL : Nat.card (Hom.ofIsogeny (φ.dual.baseChange L)).KerCoeff = p := by
    rw [natCard_kerCoeff_eq_degree, hdL]
  have hQ : Nat.card (Hom.ofIsogeny φ.dual).KerCoeff = p := by
    rw [φ.natCard_kerCoeff_dual (isUnit_degree_of_prime φ hp hdeg), natCard_kerCoeff_eq_degree, hdeg]
  have : Finite (Hom.ofIsogeny (φ.dual.baseChange L)).KerCoeff :=
    Nat.finite_of_card_ne_zero (by rw [hL]; exact hp.ne_zero)
  exact hinj.bijective_of_nat_card_le (by rw [hL, hQ])

/-- `Q ↦ e_φ(P₀, Q)` on `E₂(ℚˢ)[φ̂]`, a `G_ℚ`-equivariant map to `μ_p`. -/
noncomputable abbrev primeWeilDual :
    (Hom.ofIsogeny φ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ φ.degree :=
  S56.Sha27Three.weilDualAt φ (isUnit_degree_of_prime φ hp hdeg)
    (primeKerPoint φ P₀ hP₀_ker) (smul_primeKerPoint φ P₀ hP₀_ker)

include hP₀_ne in
theorem primeWeilDual_bijective :
    Function.Bijective (primeWeilDual φ hp hdeg P₀ hP₀_ker) := by
  have := isSeparable_of_prime φ hp hdeg
  have := isSeparable_dual_of_prime φ hp hdeg
  exact S56.Sha27Three.weilDualAt_bijective _ _ _ _
    (zmultiples_primeKerPoint φ hp hdeg P₀ hP₀_ne hP₀_ker)

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- **`E₂(ℚˢ)[φ̂] ≃+ μ_p`**, equivariant. -/
noncomputable def primeWeilDualEquiv :
    (Hom.ofIsogeny φ.dual).KerCoeff ≃+ KummerCoeff ℚ φ.degree :=
  AddEquiv.ofBijective (primeWeilDual φ hp hdeg P₀ hP₀_ker).toAddMonoidHom
    (primeWeilDual_bijective φ hp hdeg P₀ hP₀_ne hP₀_ker)

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- **`H¹(G_ℚ, E₂[φ̂]) ≃+ H¹(G_ℚ, μ_p)`.** -/
noncomputable def primeH1WeilDual :
    H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny φ.dual).KerCoeff ≃+
      H1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ φ.degree) := by
  haveI := isSeparable_of_prime φ hp hdeg
  haveI := isSeparable_dual_of_prime φ hp hdeg
  exact S56.Sha27Three.h1WeilDualAt φ (isUnit_degree_of_prime φ hp hdeg)
    (primeKerPoint φ P₀ hP₀_ker) (smul_primeKerPoint φ P₀ hP₀_ker)
    (zmultiples_primeKerPoint φ hp hdeg P₀ hP₀_ne hP₀_ker)

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- **`E₂(Lˢ)[φ̂] ≃+ μ_p` over `L`**, transported along `τ`. -/
noncomputable def primeLocalWeilDual {L : Type*} [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) :
    (Hom.ofIsogeny (φ.dual.baseChange L)).KerCoeff ≃+ KummerCoeff L φ.degree := by
  haveI := charZero_of_algebraRat L
  have hunitL : IsUnit (φ.degree : L) := by
    rw [hdeg]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact (AddEquiv.ofBijective _ (kerCoeffBaseChange_dual_bijective_of_prime φ hp hdeg L τ)).symm.trans
    ((primeWeilDualEquiv φ hp hdeg P₀ hP₀_ne hP₀_ker).trans
      (AddEquiv.ofBijective _
        (S56.Sha27Three.kummerCoeffBaseChange_bijective τ (isUnit_degree_of_prime φ hp hdeg) hunitL)))

include hp hdeg P₀ hP₀_ne hP₀_ker in
theorem primeLocalWeilDual_kerCoeffBaseChange {L : Type*} [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L)
    (x : (Hom.ofIsogeny φ.dual).KerCoeff) :
    primeLocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ (φ.dual.kerCoeffBaseChange τ x) =
      kummerCoeffBaseChange φ.degree τ (primeWeilDualEquiv φ hp hdeg P₀ hP₀_ne hP₀_ker x) := by
  have hx : φ.dual.kerCoeffBaseChange τ x =
      AddEquiv.ofBijective _ (kerCoeffBaseChange_dual_bijective_of_prime φ hp hdeg L τ) x := rfl
  rw [primeLocalWeilDual, AddEquiv.trans_apply, hx, AddEquiv.symm_apply_apply, AddEquiv.trans_apply]
  rfl

include hp hdeg P₀ hP₀_ne hP₀_ker in
theorem primeLocalWeilDual_smul {L : Type*} [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) (g : AbsoluteGaloisGroup L)
    (y : (Hom.ofIsogeny (φ.dual.baseChange L)).KerCoeff) :
    primeLocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ (g • y) =
      g • primeLocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ y := by
  obtain ⟨x, rfl⟩ := (kerCoeffBaseChange_dual_bijective_of_prime φ hp hdeg L τ).2 y
  rw [← kerCoeffBaseChange_smul, primeLocalWeilDual_kerCoeffBaseChange,
    primeLocalWeilDual_kerCoeffBaseChange,
    show primeWeilDualEquiv φ hp hdeg P₀ hP₀_ne hP₀_ker (absoluteGaloisGroupMap τ g • x) =
      absoluteGaloisGroupMap τ g • primeWeilDualEquiv φ hp hdeg P₀ hP₀_ne hP₀_ker x from
      (primeWeilDual φ hp hdeg P₀ hP₀_ker).map_smul _ _,
    kummerCoeffBaseChange_smul]

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- **`H¹(G_L, E₂[φ̂]) ≃+ H¹(G_L, μ_p)`.** -/
noncomputable def primeH1LocalWeilDual {L : Type*} [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L) :
    H1 (AbsoluteGaloisGroup L) (Hom.ofIsogeny (φ.dual.baseChange L)).KerCoeff ≃+
      H1 (AbsoluteGaloisGroup L) (KummerCoeff L φ.degree) :=
  explicitCoeff1Equiv _ _ (primeLocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (primeLocalWeilDual_smul φ hp hdeg P₀ hP₀_ne hP₀_ker τ)

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- **Restriction compatibility with Kummer map.** -/
theorem primeH1LocalWeilDual_kerRes_eq_kummerMap {L : Type*} [Field L] [Algebra ℚ L]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L)
    (c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny φ.dual).KerCoeff) (a : ℚˣ)
    (ha : (TauCeti.kummerMap ℚ φ.degree (isUnit_degree_of_prime φ hp hdeg) a).toAdd =
      primeH1WeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker c) :
    haveI := charZero_of_algebraRat L
    primeH1LocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ (φ.dual.kerRes τ c) =
      (TauCeti.kummerMap L φ.degree (by rw [hdeg]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
        (Units.map (algebraMap ℚ L : ℚ →* L) a)).toAdd := by
  have := charZero_of_algebraRat L
  have hsq : primeH1LocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ (φ.dual.kerRes τ c) =
      explicitMap1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ φ.degree)
        (AbsoluteGaloisGroup L) (KummerCoeff L φ.degree) (absoluteGaloisGroupMap τ)
        (kummerCoeffBaseChange φ.degree τ) continuous_of_discreteTopology
        (kummerCoeffBaseChange_smul φ.degree τ)
        (primeH1WeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker c) := by
    exact explicitMap1_explicitMap1_of_comp_eq (G := AbsoluteGaloisGroup ℚ)
      (M := (Hom.ofIsogeny φ.dual).KerCoeff) (H := AbsoluteGaloisGroup L)
      (N := (Hom.ofIsogeny (φ.dual.baseChange L)).KerCoeff)
      (φ := absoluteGaloisGroupMap τ) (f := φ.dual.kerCoeffBaseChange τ)
      (hf := continuous_of_discreteTopology) (hequiv := φ.dual.kerCoeffBaseChange_smul τ)
      (K := AbsoluteGaloisGroup L) (P := KummerCoeff L φ.degree)
      (ψ := ContinuousMonoidHom.id _)
      (q := (primeLocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ).toAddMonoidHom)
      (hq := continuous_of_discreteTopology)
      (hequivq := fun g y ↦ primeLocalWeilDual_smul φ hp hdeg P₀ hP₀_ne hP₀_ker τ g y)
      (φ' := ContinuousMonoidHom.id _)
      (f' := (primeWeilDualEquiv φ hp hdeg P₀ hP₀_ne hP₀_ker).toAddMonoidHom)
      (hf' := continuous_of_discreteTopology)
      (hequiv' := fun σ Q ↦ (primeWeilDual φ hp hdeg P₀ hP₀_ker).map_smul σ Q)
      (ψ' := absoluteGaloisGroupMap τ) (q' := kummerCoeffBaseChange φ.degree τ)
      (hq' := continuous_of_discreteTopology) (hequivq' := kummerCoeffBaseChange_smul _ τ)
      (by ext; rfl) (AddMonoidHom.ext fun x ↦
        primeLocalWeilDual_kerCoeffBaseChange φ hp hdeg P₀ hP₀_ne hP₀_ker τ x) c
  rw [hsq, ← ha, explicitMap1_kummerMap]

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- **`E₂(L)[φ̂] = 0` whenever `μ_p(L) = 1`.** -/
theorem natCard_ker_dual_baseChange_eq_one_of_mu_eq_one {L : Type*} [Field L] [Algebra ℚ L]
    [DecidableEq L] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure L)
    (hμ : ∀ ζ : rootsOfUnity p L, ζ = 1) :
    Nat.card (Hom.ofIsogeny (φ.dual.baseChange L)).pointMapHom.ker = 1 := by
  have := charZero_of_algebraRat L
  have hdL : (φ.dual.baseChange L).degree = p :=
    (Isogeny.degree_map φ.dual _).trans ((Isogeny.degree_dual φ).trans hdeg)
  have : Algebra.IsSeparable (φ.dual.baseChange L).fieldPullback.fieldRange
      (E₂.baseChange L).toAffine.FunctionField :=
    ((φ.dual.baseChange L).isSeparable_dual_and_self_iff.2 (by
      rw [hdL]; exact Nat.cast_ne_zero.mpr hp.ne_zero)).2
  rw [Nat.card_congr (Hom.ofIsogeny _).kerPointMapEquivInvariants.toEquiv,
    Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y ↦ ?_⟩, ⟨0⟩⟩
  suffices h : ∀ z : H0 (AbsoluteGaloisGroup L) (Hom.ofIsogeny (φ.dual.baseChange L)).KerCoeff,
      z = 0 by rw [h x, h y]
  intro z
  have hz : primeLocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ z.1 ∈
      H0 (AbsoluteGaloisGroup L) (KummerCoeff L φ.degree) := by
    rw [FixedPoints.mem_addSubgroup]
    intro g
    rw [← primeLocalWeilDual_smul, (FixedPoints.mem_addSubgroup _ _ _).1 z.2 g]
  obtain ⟨a, ha⟩ := (mem_H0_kummerCoeff_iff _).1 hz
  have ha1 : a = 1 := by
    have : ∀ ζ : rootsOfUnity φ.degree L, ζ = 1 := hdeg ▸ hμ
    exact this a
  rw [ha1, map_one] at ha
  have h0 : primeLocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ z.1 = 0 := by
    apply Additive.toMul.injective; rw [← ha]; rfl
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  exact (primeLocalWeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker τ).injective (h0.trans (map_zero _).symm)

include hp hdeg P₀ hP₀_ne hP₀_ker in
/-- **At any infinite place `w` of `ℚ` (real), `H¹(G_{ℚ_w}, E₁[φ])` is subsingleton** for odd
prime degree `p` (since `μ_p(ℝ) = 1` and archimedean Euler characteristic gives
`p · #H¹ = #E₁(ℝ)[φ] · 1 ≤ p`). -/
theorem subsingleton_H1_kerCoeff_infinitePlace (hp2 : p ≠ 2) (w : NumberField.InfinitePlace ℚ) :
    Subsingleton (H1 (AbsoluteGaloisGroup w.Completion)
      (Hom.ofIsogeny (φ.baseChange w.Completion)).KerCoeff) := by
  classical
  have := charZero_of_algebraRat w.Completion
  have hodd : Odd p := hp.odd_of_ne_two hp2
  let eR : w.Completion ≃+* ℝ :=
    NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (NumberField.IsTotallyReal.isReal w)
  have hμw : ∀ ζ : rootsOfUnity p w.Completion, ζ = 1 := fun ζ ↦ by
    have hpow : (((ζ : w.Completionˣ) : w.Completion)) ^ p = 1 := by
      have h := congrArg Units.val ((mem_rootsOfUnity p (ζ : w.Completionˣ)).mp ζ.2)
      simpa using h
    have hR : (eR ((ζ : w.Completionˣ) : w.Completion)) ^ p = (1 : ℝ) ^ p := by
      rw [← map_pow, hpow, map_one, one_pow]
    have h1 : eR ((ζ : w.Completionˣ) : w.Completion) = 1 := hodd.pow_injective hR
    exact Subtype.ext (Units.ext (eR.injective (h1.trans (map_one eR).symm)))
  have hker_dual :
      Nat.card (Hom.ofIsogeny ((φ.baseChange w.Completion).dual)).pointMapHom.ker = 1 := by
    have hdual : (φ.baseChange w.Completion).dual = φ.dual.baseChange w.Completion :=
      (Isogeny.dual_map φ (algebraMap ℚ w.Completion)).symm
    rw [hdual]
    exact natCard_ker_dual_baseChange_eq_one_of_mu_eq_one φ hp hdeg P₀ hP₀_ne hP₀_ker
      IsSepClosed.lift hμw
  have hker_le : Nat.card (Hom.ofIsogeny (φ.baseChange w.Completion)).pointMapHom.ker ≤ p := by
    have hd : (φ.baseChange w.Completion).degree = p := (Isogeny.degree_map φ _).trans hdeg
    exact hd ▸ natCard_ker_le_degree (φ.baseChange w.Completion)
      (by rw [hd]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
  have heuler := (φ.baseChange w.Completion).degree_pow_mult_mul_natCard_H1_kerCoeff_completion
  have hmult : w.mult = 1 := (NumberField.IsTotallyReal.isReal w).mult_eq_one
  have hd : (φ.baseChange w.Completion).degree = p := (Isogeny.degree_map φ _).trans hdeg
  rw [hmult, pow_one, hd, hker_dual, mul_one] at heuler
  have hle1 : Nat.card (H1 (AbsoluteGaloisGroup w.Completion)
      (Hom.ofIsogeny (φ.baseChange w.Completion)).KerCoeff) ≤ 1 := by
    have hp0 : 0 < p := hp.pos
    nlinarith
  have hpos : 0 < Nat.card (H1 (AbsoluteGaloisGroup w.Completion)
      (Hom.ofIsogeny (φ.baseChange w.Completion)).KerCoeff) := Nat.card_pos
  exact (Nat.card_eq_one_iff_unique.mp (by omega)).1

end PrimeKerWeil

end GeneralPrimeIsogeny

/-! ### 3. Two linearly independent cyclotomic `ℤ/p`-characters unramified outside `{p, N}` -/

section CyclotomicCharacters

/-- Surjective homomorphism `(ZMod (p^2))ˣ →* Multiplicative (ZMod p)` sending `u` to the
`p`-adic quotient of `u^(p-1) ≡ 1 (mod p)`. -/
private noncomputable def projZModPrimeSq {p : ℕ} (hp : p.Prime) :
    (ZMod (p ^ 2))ˣ →* Multiplicative (ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hmod1 : ∀ u : (ZMod (p ^ 2))ˣ, ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val) % p = 1 := by
    intro u
    let u₁ : (ZMod p)ˣ := ZMod.unitsMap (dvd_pow_self p (by norm_num : 2 ≠ 0)) u
    have hflt : u₁ ^ (p - 1) = 1 := by
      have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      rw [← hcard]; exact pow_card_eq_one
    have hcast : (((u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val : ZMod (p ^ 2)).val : ZMod p) = 1 := by
      have h1 : ZMod.castHom (dvd_pow_self p (by norm_num : 2 ≠ 0)) (ZMod p)
          ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val) = 1 := by
        have := congrArg Units.val hflt
        simpa [u₁, ZMod.unitsMap] using this
      rw [← h1, ZMod.castHom_apply, ZMod.cast_eq_val]
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  have hdecomp : ∀ u : (ZMod (p ^ 2))ˣ,
      ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val) =
        1 + p * (((u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val) / p) := fun u ↦ by
    have hdiv := Nat.div_add_mod ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val) p
    rw [hmod1 u] at hdiv
    omega
  refine
    { toFun := fun u ↦ Multiplicative.ofAdd ((((u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val) / p : ℕ) : ZMod p)
      map_one' := by
        have : Fact (1 < p ^ 2) := ⟨by have := hp.one_lt; nlinarith⟩
        have h1 : ((1 : (ZMod (p ^ 2))ˣ) ^ (p - 1)).val.val = 1 := by
          simp only [one_pow, Units.val_one]
          exact ZMod.val_one (p ^ 2)
        have hdiv : 1 / p = 0 := Nat.div_eq_of_lt hp.one_lt
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
        rw [h1, hdiv, Nat.cast_zero]
      map_mul' := fun u v ↦ by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1
        set a := ((u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val) / p
        set b := ((v ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val) / p
        set c := (((u * v) ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val) / p
        have hmul : ((u * v) ^ (p - 1) : (ZMod (p ^ 2))ˣ).val =
            (u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val * (v ^ (p - 1) : (ZMod (p ^ 2))ˣ).val := by
          rw [mul_pow, Units.val_mul]
        have hnat : ((1 + p * c : ℕ) : ZMod (p ^ 2)) =
            ((1 + p * (a + b) : ℕ) : ZMod (p ^ 2)) := by
          have hc : ((1 + p * c : ℕ) : ZMod (p ^ 2)) = ((u * v) ^ (p - 1) : (ZMod (p ^ 2))ˣ).val := by
            rw [← hdecomp (u * v), ZMod.natCast_zmod_val]
          have ha : ((1 + p * a : ℕ) : ZMod (p ^ 2)) = (u ^ (p - 1) : (ZMod (p ^ 2))ˣ).val := by
            rw [← hdecomp u, ZMod.natCast_zmod_val]
          have hb : ((1 + p * b : ℕ) : ZMod (p ^ 2)) = (v ^ (p - 1) : (ZMod (p ^ 2))ˣ).val := by
            rw [← hdecomp v, ZMod.natCast_zmod_val]
          rw [hc, hmul, ← ha, ← hb]
          push_cast
          have hp2_0 : ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
            rw [← pow_two, ← Nat.cast_pow, ZMod.natCast_self]
          linear_combination ((a : ZMod (p ^ 2)) * (b : ZMod (p ^ 2))) * hp2_0
        have hmod : (1 + p * c) ≡ (1 + p * (a + b)) [MOD p ^ 2] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp hnat
        have hp_dvd_diff : (p : ℤ) ∣ (c : ℤ) - ((a + b : ℕ) : ℤ) := by
          have h1 : (p ^ 2 : ℤ) ∣ (p : ℤ) * ((c : ℤ) - ((a + b : ℕ) : ℤ)) := by
            have := (Nat.ModEq.symm hmod).dvd
            have h2 : (p ^ 2 : ℤ) ∣ (1 + p * c : ℤ) - (1 + p * (a + b) : ℤ) := by
              simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using this
            convert h2 using 1; push_cast; ring
          obtain ⟨k, hk⟩ := h1
          refine ⟨k, ?_⟩
          have hpZ0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          exact mul_left_cancel₀ hpZ0 (by linear_combination hk)
        have hZ : ((c : ℤ) : ZMod p) = (((a + b : ℕ) : ℤ) : ZMod p) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by
            simpa using dvd_neg.mpr hp_dvd_diff)
        simpa [Nat.cast_add] using hZ }

private theorem projZModPrimeSq_surjective {p : ℕ} (hp : p.Prime) :
    Function.Surjective (projZModPrimeSq hp) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1p : (1 + (p : ZMod (p ^ 2))) * (1 - (p : ZMod (p ^ 2))) = 1 := by
    have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    linear_combination -hp2
  let u₀ : (ZMod (p ^ 2))ˣ := ⟨1 + (p : ZMod (p ^ 2)), 1 - (p : ZMod (p ^ 2)), h1p, by
    rw [mul_comm]; exact h1p⟩
  have hu₀_pow : ∀ k : ℕ, (u₀ ^ k : (ZMod (p ^ 2))ˣ).val = 1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ u₀ k, Units.val_mul, ih]
      change (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2))) = _
      have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
      push_cast
      linear_combination (k : ZMod (p ^ 2)) * hp2
  have hne1 : projZModPrimeSq hp u₀ ≠ 1 := by
    have hval : (u₀ ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val = 1 + (p - 1) * p := by
      rw [hu₀_pow (p - 1)]
      have hcast : (1 + ((p - 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
          ((1 + (p - 1) * p : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
      rw [hcast, ZMod.val_natCast_of_lt]
      have hp2 := hp.two_le
      have hmul : (p - 1) * p + p = p ^ 2 := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), sq]
      omega
    have hdiv : (1 + (p - 1) * p) / p = p - 1 := by
      rw [Nat.add_mul_div_right 1 (p - 1) hp.pos, Nat.div_eq_of_lt hp.one_lt, zero_add]
    intro h1
    have h0 : (((u₀ ^ (p - 1) : (ZMod (p ^ 2))ˣ).val.val / p : ℕ) : ZMod p) = 0 := by
      exact Multiplicative.ofAdd.injective h1
    rw [hval, hdiv, ZMod.natCast_eq_zero_iff] at h0
    have hle : p ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) h0
    have := hp.two_le
    omega
  -- Range has order dividing prime `p` and is nontrivial, hence `⊤`.
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by rw [hcard]; exact hp⟩
  have htop : (projZModPrimeSq hp).range = ⊤ :=
    (projZModPrimeSq hp).range.eq_bot_or_eq_top_of_prime_card.resolve_left fun hbot ↦
      hne1 (by have : projZModPrimeSq hp u₀ ∈ (⊥ : Subgroup _) := hbot ▸ ⟨u₀, rfl⟩; exact this)
  intro y
  have : y ∈ (projZModPrimeSq hp).range := htop ▸ Subgroup.mem_top y
  exact this

/-- Existence of a surjective homomorphism `(ZMod N)ˣ →* Multiplicative (ZMod p)` when `p ∣ N - 1`. -/
private theorem exists_surjective_projZModPrime {p N : ℕ} (hp : p.Prime) (hN : N.Prime)
    (hp_div : p ∣ N - 1) :
    ∃ ψ : (ZMod N)ˣ →* Multiplicative (ZMod p), Function.Surjective ψ := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact N.Prime := ⟨hN⟩
  let H : Subgroup (ZMod N)ˣ := (powMonoidHom p : (ZMod N)ˣ →* (ZMod N)ˣ).range
  have hcardU : Nat.card (ZMod N)ˣ = N - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hN]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod N)ˣ)
  have hord_g : orderOf g = N - 1 := by
    rw [← hcardU]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  let qH := (ZMod N)ˣ ⧸ H
  let x₀ : qH := QuotientGroup.mk g
  have hx₀p : x₀ ^ p = 1 := by
    change QuotientGroup.mk (g ^ p) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩
  have hx₀_ne : x₀ ≠ 1 := by
    intro h1
    have hmem : g ∈ H := by rwa [QuotientGroup.eq_one_iff] at h1
    obtain ⟨u, hu⟩ := hmem
    obtain ⟨k, rfl⟩ := hg u
    have hpow : g ^ (p * k - 1 : ℤ) = 1 := by
      have hu' : (g ^ k) ^ p = g := hu
      rw [← zpow_natCast, ← zpow_mul, mul_comm] at hu'
      rw [zpow_sub, zpow_one, hu', mul_inv_cancel]
    have hdvd : (orderOf g : ℤ) ∣ (p * k - 1 : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr hpow
    rw [hord_g] at hdvd
    have hpZ : (p : ℤ) ∣ (N - 1 : ℕ) := by exact_mod_cast hp_div
    have h1dvd : (p : ℤ) ∣ 1 := by
      have hcomb := dvd_sub (dvd_mul_right (p : ℤ) k) (hpZ.trans hdvd)
      simpa using hcomb
    have hp1 : p ∣ 1 := by exact_mod_cast h1dvd
    exact hp.not_dvd_one hp1
  have hord_x₀ : orderOf x₀ = p := orderOf_eq_prime hx₀p hx₀_ne
  let f : ZMod p →+ Additive qH :=
    ZMod.lift p ⟨zmultiplesHom (Additive qH) (Additive.ofMul x₀), by
      change (p : ℤ) • Additive.ofMul x₀ = 0
      rw [natCast_zsmul]
      exact congrArg Additive.ofMul hx₀p⟩
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    obtain ⟨k, rfl⟩ := hg u
    refine ⟨(k : ZMod p), ?_⟩
    have hfk : f (k : ZMod p) = k • Additive.ofMul x₀ := by
      simp [f, zmultiplesHom_apply]
    rw [hfk]
    apply Additive.toMul.injective
    rw [← hu]
    change x₀ ^ k = QuotientGroup.mk' H (g ^ k)
    exact ((QuotientGroup.mk' H).map_zpow g k).symm
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hpow : x₀ ^ a.val = 1 := by
      have h1 : f ((a.val : ℤ) : ZMod p) = 0 := by simpa [ZMod.natCast_zmod_val] using ha
      have h2 : f ((a.val : ℤ) : ZMod p) = (a.val : ℤ) • Additive.ofMul x₀ :=
        (ZMod.lift_coe (n := p) _ (a.val : ℤ)).trans (zmultiplesHom_apply _ _ _)
      rw [h2, natCast_zsmul] at h1
      exact Additive.ofMul.injective h1
    have hdvd : orderOf x₀ ∣ a.val := orderOf_dvd_of_pow_eq_one hpow
    rw [hord_x₀] at hdvd
    have h0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd a.val_lt
    exact ZMod.val_injective p (by simpa using h0)
  let eAdd : Additive qH ≃+ ZMod p := (AddEquiv.ofBijective f ⟨hinj, hsurj⟩).symm
  let e : qH ≃* Multiplicative (ZMod p) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (eAdd (Additive.ofMul x))
      invFun := fun y ↦ Additive.toMul (eAdd.symm (Multiplicative.toAdd y))
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (eAdd (Additive.ofMul (x * y))) =
          Multiplicative.ofAdd (eAdd (Additive.ofMul x) + eAdd (Additive.ofMul y))
        rw [ofMul_mul, map_add] }
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' H), e.surjective.comp (QuotientGroup.mk'_surjective H)⟩

/-- The finite cyclotomic character `G_ℚ →ₜ* (ZMod m)ˣ` acting on `SeparableClosure ℚ`. -/
private noncomputable def cycChar (m : ℕ) [NeZero m] :
    ContinuousMonoidHom (AbsoluteGaloisGroup ℚ) (ZMod m)ˣ :=
  { toMonoidHom := (modularCyclotomicCharacter (SeparableClosure ℚ)
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure ℚ) m)).comp
        (MulSemiringAction.toRingAut (AbsoluteGaloisGroup ℚ) (SeparableClosure ℚ))
    continuous_toFun := modularCyclotomicCharacter.continuous _ }

private theorem cycChar_surjective (m : ℕ) [NeZero m] :
    Function.Surjective (cycChar m) :=
  modularCyclotomicCharacter_surjective_of_irreducible (K := ℚ) (L := SeparableClosure ℚ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure ℚ) m)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))

private theorem cycChar_unitsMap {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (σ : AbsoluteGaloisGroup ℚ) :
    ZMod.unitsMap h (cycChar n σ) = cycChar m σ :=
  modularCyclotomicCharacter.unitsMap h _ _ σ.toRingEquiv

/-- **Inertia at `v ∤ m` lies in the kernel of `cycChar m`**: every `m`-th root of unity in
`SeparableClosure ℚ` maps into the unramified extension at `v` and is fixed by inertia. -/
private theorem cycChar_apply_inertia {m : ℕ} [NeZero m] {v : HeightOneSpectrum (𝓞 ℚ)}
    (hmv : (m : 𝓞 ℚ) ∉ v.asIdeal)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    {g : AbsoluteGaloisGroup (v.adicCompletion ℚ)}
    (hg : g ∈ separableClosureInertiaSubgroup (v.adicCompletion ℚ)) :
    cycChar m (absoluteGaloisGroupMap τ g) = 1 := by
  set K := v.adicCompletion ℚ
  have hp_ndvd : ¬ ringChar 𝓀[K] ∣ m := by
    rw [v.ringChar_residueField_adicCompletion_dvd_iff]; exact hmv
  have hcop : m.Coprime (ringChar 𝓀[K]) :=
    ((CharP.prime_ringChar 𝓀[K]).coprime_iff_not_dvd.2 hp_ndvd).symm
  obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv K).surjective g
  have hσ : σ ∈ inertiaSubgroup K :=
    absoluteGaloisGroupRestrictEquiv_mem_separableClosureInertiaSubgroup_iff.mp hg
  apply Units.ext
  symm
  apply modularCyclotomicCharacter.unique (SeparableClosure ℚ) _ _ (c := 1)
  intro t ht
  have htpow : (t : SeparableClosure ℚ) ^ m = 1 := by
    have := congrArg Units.val ((mem_rootsOfUnity m t).mp ht)
    simpa using this
  -- Map `t` to `SeparableClosure K` via `τ`, then to `AlgebraicClosure K`
  let tK : SeparableClosure K := τ (t : SeparableClosure ℚ)
  have htK_pow : ((tK : AlgebraicClosure K)) ^ m = 1 := by
    have h1 : tK ^ m = 1 := by rw [← map_pow, htpow, map_one]
    have := congrArg (algebraMap (SeparableClosure K) (AlgebraicClosure K)) h1
    simpa using this
  have hfix_alg := apply_eq_self_of_mem_inertiaSubgroup_of_pow_eq_one hσ hcop htK_pow
  have hfix_sep : (absoluteGaloisGroupRestrictEquiv K σ) tK = tK :=
    Subtype.ext ((coe_absoluteGaloisGroupRestrictEquiv_apply K σ tK).trans hfix_alg)
  have hcomm : τ ((absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv K σ))
      (t : SeparableClosure ℚ)) = (absoluteGaloisGroupRestrictEquiv K σ) tK :=
    absoluteGaloisGroupMap_commutes τ (absoluteGaloisGroupRestrictEquiv K σ) (t : SeparableClosure ℚ)
  have hfix_Q : (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv K σ))
      (t : SeparableClosure ℚ) = (t : SeparableClosure ℚ) :=
    τ.injective (hcomm.trans hfix_sep)
  change ((absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv K σ))
      (t : SeparableClosure ℚ)) = (t : SeparableClosure ℚ) ^ (1 : ZMod m).val
  rw [hfix_Q]
  by_cases hm1 : m = 1
  · subst hm1
    have h0 : (1 : ZMod 1).val = 0 := rfl
    rw [h0, pow_zero]
    simpa using htpow
  · have : NeZero m := ⟨NeZero.ne m⟩
    have h1 : (1 : ZMod m).val = 1 := by
      have : Fact (1 < m) := ⟨by have := NeZero.pos m; omega⟩
      exact ZMod.val_one m
    rw [h1, pow_one]

/-- **Two linearly independent `ℤ/p`-characters of `G_ℚ` unramified outside `{p, N}`**, built
from `cycChar (p ^ 2)` and `cycChar N` via CRT surjectivity at level `p ^ 2 * N`. -/
theorem exists_two_cyclotomic_chars {p N : ℕ} (hp : p.Prime) (hN : N.Prime) (hpN : p ≠ N)
    (hp_div : p ∣ N - 1) :
    ∃ χ₁ χ₂ : ContinuousMonoidHom (AbsoluteGaloisGroup ℚ) (Multiplicative (ZMod p)),
      Function.Surjective (fun σ ↦ (χ₁ σ, χ₂ σ)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 ℚ)), v ≠ place ⟨p, hp⟩ →
        ∀ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
          (g : AbsoluteGaloisGroup (v.adicCompletion ℚ)),
          g ∈ separableClosureInertiaSubgroup (v.adicCompletion ℚ) →
          χ₁ (absoluteGaloisGroupMap τ g) = 1) ∧
      (∀ (v : HeightOneSpectrum (𝓞 ℚ)), v ≠ place ⟨N, hN⟩ →
        ∀ (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
          (g : AbsoluteGaloisGroup (v.adicCompletion ℚ)),
          g ∈ separableClosureInertiaSubgroup (v.adicCompletion ℚ) →
          χ₂ (absoluteGaloisGroupMap τ g) = 1) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : NeZero N := ⟨hN.ne_zero⟩
  have : NeZero (p ^ 2 * N) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hN.ne_zero⟩
  obtain ⟨ψN, hψN⟩ := exists_surjective_projZModPrime hp hN hp_div
  let χ₁ : ContinuousMonoidHom (AbsoluteGaloisGroup ℚ) (Multiplicative (ZMod p)) :=
    { toMonoidHom := (projZModPrimeSq hp).comp (cycChar (p ^ 2)).toMonoidHom
      continuous_toFun :=
        (continuous_of_discreteTopology (f := projZModPrimeSq hp)).comp (cycChar (p ^ 2)).continuous }
  let χ₂ : ContinuousMonoidHom (AbsoluteGaloisGroup ℚ) (Multiplicative (ZMod p)) :=
    { toMonoidHom := ψN.comp (cycChar N).toMonoidHom
      continuous_toFun :=
        (continuous_of_discreteTopology (f := ψN)).comp (cycChar N).continuous }
  refine ⟨χ₁, χ₂, ?_, ?_, ?_⟩
  · -- Joint surjectivity via CRT `(ZMod (p^2 * N))ˣ ≃* (ZMod (p^2))ˣ × (ZMod N)ˣ`
    have hcop : Nat.Coprime (p ^ 2) N :=
      ((hp.coprime_iff_not_dvd.mpr fun h ↦ hpN ((Nat.prime_dvd_prime_iff_eq hp hN).mp h)).pow_left 2)
    let eCRT : ZMod (p ^ 2 * N) ≃+* ZMod (p ^ 2) × ZMod N := ZMod.chineseRemainder hcop
    let eU : (ZMod (p ^ 2 * N))ˣ ≃* (ZMod (p ^ 2))ˣ × (ZMod N)ˣ :=
      (Units.mapEquiv eCRT.toMulEquiv).trans MulEquiv.prodUnits
    have he1 : ∀ x : ZMod (p ^ 2 * N),
        (eCRT x).1 = ZMod.castHom (dvd_mul_right (p ^ 2) N) (ZMod (p ^ 2)) x := fun x ↦ by
      rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]; rfl
    have he2 : ∀ x : ZMod (p ^ 2 * N),
        (eCRT x).2 = ZMod.castHom (dvd_mul_left N (p ^ 2)) (ZMod N) x := fun x ↦ by
      rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]; rfl
    intro ⟨a, b⟩
    obtain ⟨u₁, hu₁⟩ := projZModPrimeSq_surjective hp a
    obtain ⟨u₂, hu₂⟩ := hψN b
    let u : (ZMod (p ^ 2 * N))ˣ := eU.symm (u₁, u₂)
    obtain ⟨σ, hσ⟩ := cycChar_surjective (p ^ 2 * N) u
    refine ⟨σ, Prod.ext ?_ ?_⟩
    · have hc₁ : cycChar (p ^ 2) σ = u₁ := by
        rw [← cycChar_unitsMap (dvd_mul_right (p ^ 2) N) σ, hσ]
        apply Units.ext
        have happly : (eCRT (u : ZMod (p ^ 2 * N))).1 = (u₁ : ZMod (p ^ 2)) :=
          congrArg (fun x : (ZMod (p ^ 2))ˣ × (ZMod N)ˣ ↦ (x.1 : ZMod (p ^ 2)))
            (eU.apply_symm_apply (u₁, u₂))
        rw [he1] at happly
        exact happly
      change projZModPrimeSq hp (cycChar (p ^ 2) σ) = a
      rw [hc₁, hu₁]
    · have hc₂ : cycChar N σ = u₂ := by
        rw [← cycChar_unitsMap (dvd_mul_left N (p ^ 2)) σ, hσ]
        apply Units.ext
        have happly : (eCRT (u : ZMod (p ^ 2 * N))).2 = (u₂ : ZMod N) :=
          congrArg (fun x : (ZMod (p ^ 2))ˣ × (ZMod N)ˣ ↦ (x.2 : ZMod N))
            (eU.apply_symm_apply (u₁, u₂))
        rw [he2] at happly
        exact happly
      change ψN (cycChar N σ) = b
      rw [hc₂, hu₂]
  · -- `χ₁` kills inertia at every `v ≠ placeP`
    intro v hv τ g hg
    have hnot : ((p ^ 2 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := fun h ↦
      natCast_notMem_of_ne_place ⟨p, hp⟩ hv (v.isPrime.mem_of_pow_mem 2 (by simpa using h))
    change projZModPrimeSq hp (cycChar (p ^ 2) (absoluteGaloisGroupMap τ g)) = 1
    rw [cycChar_apply_inertia hnot τ hg, map_one]
  · -- `χ₂` kills inertia at every `v ≠ placeN`
    intro v hv τ g hg
    have hnot : ((N : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := natCast_notMem_of_ne_place ⟨N, hN⟩ hv
    change ψN (cycChar N (absoluteGaloisGroupMap τ g)) = 1
    rw [cycChar_apply_inertia hnot τ hg, map_one]

/-- Finiteness of the `{v₁, v₂}`-relaxed Selmer group of any isogeny over `ℚ`. -/
private theorem finite_relaxedAt_two_places
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (ψ : Isogeny E₁.toAffine E₂.toAffine)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (v₁ v₂ : HeightOneSpectrum (𝓞 ℚ)) :
    Finite (((ψ.selmerStructure τ).relaxedAt
      (Sum.inl '' ({v₁, v₂} : Set (HeightOneSpectrum (𝓞 ℚ))))).selmerGroup) := by
  classical
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v₁, v₂}
  set R := ((ψ.selmerStructure τ).relaxedAt (Sum.inl '' S)).selmerGroup
  have : Finite (H1 (AbsoluteGaloisGroup (v₁.adicCompletion ℚ))
      (Hom.ofIsogeny (ψ.baseChange (v₁.adicCompletion ℚ))).KerCoeff) :=
    finite_H1_kerCoeff_adicCompletion v₁ _
  have : Finite (H1 (AbsoluteGaloisGroup (v₂.adicCompletion ℚ))
      (Hom.ofIsogeny (ψ.baseChange (v₂.adicCompletion ℚ))).KerCoeff) :=
    finite_H1_kerCoeff_adicCompletion v₂ _
  have : Finite (ψ.selmerGroup τ) := ψ.finite_selmerGroup_place τ
  let loc : R →+
      H1 (AbsoluteGaloisGroup (v₁.adicCompletion ℚ))
        (Hom.ofIsogeny (ψ.baseChange (v₁.adicCompletion ℚ))).KerCoeff ×
      H1 (AbsoluteGaloisGroup (v₂.adicCompletion ℚ))
        (Hom.ofIsogeny (ψ.baseChange (v₂.adicCompletion ℚ))).KerCoeff :=
    AddMonoidHom.prod
      ((ψ.kerRes (τ (.inl v₁))).comp R.subtype)
      ((ψ.kerRes (τ (.inl v₂))).comp R.subtype)
  have hker_fin : Finite loc.ker := by
    refine Finite.of_injective (fun x : loc.ker ↦ (⟨x.1.1, ?_⟩ : ψ.selmerGroup τ))
      (fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ψ.selmerGroup τ ↦ z.1) h)))
    rw [ψ.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ]
    intro i
    by_cases hi : i ∈ (Sum.inl '' S : Set (Place ℚ))
    · rcases hi with ⟨v, hv, rfl⟩
      have hx0 : loc x.1 = 0 := x.2
      rcases hv with rfl | rfl
      · have h1 := congrArg Prod.fst hx0
        change ψ.kerRes (τ (.inl v)) x.1.1 = 0 at h1
        rw [h1]; exact zero_mem _
      · have h2 := congrArg Prod.snd hx0
        change ψ.kerRes (τ (.inl v)) x.1.1 = 0 at h2
        rw [h2]; exact zero_mem _
    · have hx := x.1.2
      rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff] at hx
      have hR := hx i hi
      rwa [Isogeny.selmerStructure_localization, Isogeny.selmerStructure_localCondition] at hR
  have hrange_fin : Finite loc.range := Subtype.finite
  have hq_fin : Finite (R ⧸ loc.ker) :=
    Finite.of_equiv loc.range (QuotientAddGroup.quotientKerEquivRange loc).symm.toEquiv
  have hcard_mul := loc.ker.card_mul_index
  rw [AddSubgroup.index_eq_card] at hcard_mul
  exact Nat.finite_of_card_ne_zero (by
    rw [← hcard_mul]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')

/-- **`p² ≤ #Sel_φ^{p,N}`**: for any odd prime-degree isogeny `φ : E₁ → E₂` with rational kernel
`ℤ/p`, good reduction outside `N`, and `p ∣ N - 1`, the two linearly independent cyclotomic
characters `χ₁, χ₂` span a subgroup of order `p²` inside `Sel_φ^{p,N}`. -/
theorem sq_le_natCard_relaxedSelmer_of_rational_ker
    {p N k₁ k₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hN : N.Prime) (hpN : p ≠ N) (hp_div : p ∣ N - 1)
    (W₁ W₂ : WeierstrassCurve ℤ) [(W₁.baseChange ℚ).IsElliptic] [(W₂.baseChange ℚ).IsElliptic]
    (hΔ₁ : |W₁.Δ| = (N : ℤ) ^ k₁) (hΔ₂ : |W₂.Δ| = (N : ℤ) ^ k₂)
    (φ : Isogeny (W₁.baseChange ℚ).toAffine (W₂.baseChange ℚ).toAffine)
    (hdeg : φ.degree = p)
    (P₀ : (W₁.baseChange ℚ).toAffine.Point) (hP₀_ne : P₀ ≠ 0)
    (hP₀_ker : (Hom.ofIsogeny φ).pointMap P₀ = 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    p * p ≤ Nat.card
      (((φ.selmerStructure τ).relaxedAt
        (Sum.inl '' ({place ⟨p, hp⟩, place ⟨N, hN⟩} : Set (HeightOneSpectrum (𝓞 ℚ))))).selmerGroup) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let vP := place (⟨p, hp⟩ : Nat.Primes)
  let vN := place (⟨N, hN⟩ : Nat.Primes)
  let SpN : Set (HeightOneSpectrum (𝓞 ℚ)) := {vP, vN}
  let R := ((φ.selmerStructure τ).relaxedAt (Sum.inl '' SpN)).selmerGroup
  obtain ⟨χ₁, χ₂, hsurj, hunr₁, hunr₂⟩ := exists_two_cyclotomic_chars hp hN hpN hp_div
  have htrivQ := smul_kerCoeff_of_rational_ker φ hp hdeg P₀ hP₀_ne hP₀_ker
  let eKer : ZMod p ≃+ (Hom.ofIsogeny φ).KerCoeff :=
    (kerCoeffEquivZMod φ hp hdeg P₀ hP₀_ne hP₀_ker).symm
  -- Map `(a, b) ∈ ZMod p × ZMod p` to the continuous hom `σ ↦ eKer (a * χ₁ σ + b * χ₂ σ)`
  let charOf : ZMod p × ZMod p →
      ContinuousMonoidHom (AbsoluteGaloisGroup ℚ) (Multiplicative (Hom.ofIsogeny φ).KerCoeff) :=
    fun ab ↦
      { toFun := fun σ ↦
          Multiplicative.ofAdd (eKer (ab.1 * Multiplicative.toAdd (χ₁ σ) +
            ab.2 * Multiplicative.toAdd (χ₂ σ)))
        map_one' := by simp
        map_mul' := fun σ₁ σ₂ ↦ by
          change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
          congr 1
          simp only [toAdd_ofAdd]
          rw [map_mul χ₁, map_mul χ₂, toAdd_mul, toAdd_mul, ← map_add eKer]
          congr 1; ring
        continuous_toFun := by
          have hcont₁ : Continuous (fun σ ↦ Multiplicative.toAdd (χ₁ σ)) :=
            (continuous_of_discreteTopology (f := Multiplicative.toAdd)).comp χ₁.continuous
          have hcont₂ : Continuous (fun σ ↦ Multiplicative.toAdd (χ₂ σ)) :=
            (continuous_of_discreteTopology (f := Multiplicative.toAdd)).comp χ₂.continuous
          have hlin : Continuous (fun σ : AbsoluteGaloisGroup ℚ ↦
              ab.1 * Multiplicative.toAdd (χ₁ σ) + ab.2 * Multiplicative.toAdd (χ₂ σ)) :=
            (continuous_const.mul hcont₁).add (continuous_const.mul hcont₂)
          exact (continuous_of_discreteTopology (f := fun x : ZMod p ↦
            Multiplicative.ofAdd (eKer x))).comp hlin }
  let classOf : ZMod p × ZMod p → H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny φ).KerCoeff :=
    fun ab ↦ (H1EquivOfSmulEqSelf htrivQ).symm (Additive.ofMul (charOf ab))
  -- Injectivity of `classOf`
  have hinj : Function.Injective classOf := by
    intro ab₁ ab₂ h
    have hch : charOf ab₁ = charOf ab₂ :=
      Additive.ofMul.injective ((H1EquivOfSmulEqSelf htrivQ).symm.injective h)
    obtain ⟨σ₁, hσ₁⟩ := hsurj (Multiplicative.ofAdd (1 : ZMod p), Multiplicative.ofAdd (0 : ZMod p))
    obtain ⟨σ₂, hσ₂⟩ := hsurj (Multiplicative.ofAdd (0 : ZMod p), Multiplicative.ofAdd (1 : ZMod p))
    have h1 := DFunLike.congr_fun hch σ₁
    have h2 := DFunLike.congr_fun hch σ₂
    have ha : ab₁.1 = ab₂.1 := by
      have h' := eKer.injective (Multiplicative.ofAdd.injective h1)
      have h1a : Multiplicative.toAdd (χ₁ σ₁) = 1 := by
        simpa using congrArg (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod p) ↦
          Multiplicative.toAdd x.1) hσ₁
      have h1b : Multiplicative.toAdd (χ₂ σ₁) = 0 := by
        simpa using congrArg (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod p) ↦
          Multiplicative.toAdd x.2) hσ₁
      simpa [h1a, h1b] using h'
    have hb : ab₁.2 = ab₂.2 := by
      have h' := eKer.injective (Multiplicative.ofAdd.injective h2)
      have h2a : Multiplicative.toAdd (χ₁ σ₂) = 0 := by
        simpa using congrArg (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod p) ↦
          Multiplicative.toAdd x.1) hσ₂
      have h2b : Multiplicative.toAdd (χ₂ σ₂) = 1 := by
        simpa using congrArg (fun x : Multiplicative (ZMod p) × Multiplicative (ZMod p) ↦
          Multiplicative.toAdd x.2) hσ₂
      simpa [h2a, h2b] using h'
    exact Prod.ext ha hb
  -- Every `classOf ab` lies in the relaxed Selmer group `R`
  have hmem : ∀ ab : ZMod p × ZMod p, classOf ab ∈ R := by
    intro ab
    rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff]
    intro i hi
    rw [Isogeny.selmerStructure_localization, Isogeny.selmerStructure_localCondition]
    rcases i with v | w
    · have hv : v ∉ SpN := fun h ↦ hi ⟨v, h, rfl⟩
      simp only [SpN, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      have := isIntegral_adicCompletion W₁ v
      have := isElliptic_integralModel_of_abs_notMem W₁ v (N ^ k₁)
        (by rw [hΔ₁]; push_cast; rfl) (fun h ↦ natCast_notMem_of_ne_place ⟨N, hN⟩ hv.2
          (v.isPrime.mem_of_pow_mem k₁ (by simpa using h)))
      have := isIntegral_adicCompletion W₂ v
      have := isElliptic_integralModel_of_abs_notMem W₂ v (N ^ k₂)
        (by rw [hΔ₂]; push_cast; rfl) (fun h ↦ natCast_notMem_of_ne_place ⟨N, hN⟩ hv.2
          (v.isPrime.mem_of_pow_mem k₂ (by simpa using h)))
      have hd_res : ((φ.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
        rw [show (φ.baseChange (v.adicCompletion ℚ)).degree = p from (Isogeny.degree_map φ _).trans hdeg,
          Ne, ringChar.spec, v.ringChar_residueField_adicCompletion_dvd_iff]
        exact natCast_notMem_of_ne_place ⟨p, hp⟩ hv.1
      rw [(φ.baseChange (v.adicCompletion ℚ)).localKummerCondition_eq_unramifiedKerCohomology hd_res,
        unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1, unramifiedH1_def,
        AddMonoidHom.mem_ker]
      have htrivI : ∀ (s : separableClosureInertiaSubgroup (v.adicCompletion ℚ))
          (m : (Hom.ofIsogeny (φ.baseChange (v.adicCompletion ℚ))).KerCoeff), s • m = m :=
        fun s m ↦ smul_kerCoeff_baseChange_of_rational_ker φ hp hdeg P₀ hP₀_ne hP₀_ker
          (v.adicCompletion ℚ) (τ (.inl v)) (s : AbsoluteGaloisGroup _) m
      apply (H1EquivOfSmulEqSelf htrivI).injective
      rw [map_zero]
      -- Compute the image under `H1EquivOfSmulEqSelf htrivI` on every `g ∈ I_v`
      have hrep : ∃ f : Z1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny φ).KerCoeff,
          classOf ab = QuotientAddGroup.mk f ∧
          ∀ σ, (f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny φ).KerCoeff) σ =
            Multiplicative.toAdd (charOf ab σ) := by
        obtain ⟨f, hf⟩ := QuotientAddGroup.mk_surjective (classOf ab)
        refine ⟨f, hf.symm, fun σ ↦ ?_⟩
        have h1 := congrArg (H1EquivOfSmulEqSelf htrivQ) hf
        dsimp only [classOf] at h1
        rw [AddEquiv.apply_symm_apply, H1EquivOfSmulEqSelf_mk] at h1
        have h2 := DFunLike.congr_fun (congrArg Additive.toMul h1) σ
        rw [Z1EquivOfSmulEqSelf_apply] at h2
        exact Multiplicative.ofAdd.injective h2
      obtain ⟨f, hf_eq, hf_val⟩ := hrep
      rw [hf_eq]
      apply Additive.toMul.injective
      ext ⟨g, hg⟩
      have hmap : explicitMap1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny φ).KerCoeff
          (AbsoluteGaloisGroup (v.adicCompletion ℚ))
          (Hom.ofIsogeny (φ.baseChange (v.adicCompletion ℚ))).KerCoeff
          (absoluteGaloisGroupMap (τ (.inl v))) (φ.kerCoeffBaseChange (τ (.inl v)))
          continuous_of_discreteTopology (φ.kerCoeffBaseChange_smul (τ (.inl v)))
          (QuotientAddGroup.mk f) =
          QuotientAddGroup.mk (cocyclesMap1 _ _ _ _ (absoluteGaloisGroupMap (τ (.inl v)))
            (φ.kerCoeffBaseChange (τ (.inl v))) continuous_of_discreteTopology
            (φ.kerCoeffBaseChange_smul (τ (.inl v))) f) :=
        explicitMap1_mk _ _ _ _ _ _ _ _ f
      erw [hmap, explicitMap1_mk, H1EquivOfSmulEqSelf_mk htrivI, Z1EquivOfSmulEqSelf_apply htrivI]
      have h1 : χ₁ (absoluteGaloisGroupMap (τ (.inl v)) g) = 1 := hunr₁ v hv.1 (τ (.inl v)) g hg
      have h2 : χ₂ (absoluteGaloisGroupMap (τ (.inl v)) g) = 1 := hunr₂ v hv.2 (τ (.inl v)) g hg
      have hf0 : (f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny φ).KerCoeff)
          (absoluteGaloisGroupMap (τ (.inl v)) g) = 0 := by
        rw [hf_val]
        show eKer (ab.1 * Multiplicative.toAdd (χ₁ (absoluteGaloisGroupMap (τ (.inl v)) g)) +
          ab.2 * Multiplicative.toAdd (χ₂ (absoluteGaloisGroupMap (τ (.inl v)) g))) = 0
        rw [h1, h2]
        simp
      simp only [toAdd_ofAdd, cocyclesMap1_apply,
        ContinuousMonoidHom.subgroupSubtype_apply, hf0, map_zero]
      rfl
    · -- Archimedean place `w`: `H¹(G_{ℚ_w}, E₁[φ])` is subsingleton!
      have := subsingleton_H1_kerCoeff_infinitePlace φ hp hdeg P₀ hP₀_ne hP₀_ker hp2 w
      rw [Subsingleton.elim (φ.kerRes (τ (.inr w)) (classOf ab)) 0]
      exact zero_mem _
  have : Finite R := finite_relaxedAt_two_places φ τ vP vN
  let g : ZMod p × ZMod p → R := fun ab ↦ ⟨classOf ab, hmem ab⟩
  have hg : Function.Injective g := fun ab₁ ab₂ h ↦ hinj (congrArg Subtype.val h)
  calc p * p = Nat.card (ZMod p × ZMod p) := by rw [Nat.card_prod, Nat.card_zmod]
    _ ≤ Nat.card R := Nat.card_le_card_of_injective g hg

end CyclotomicCharacters

/-! ### 4. General odd prime-degree isogeny descent theorems (Target 3) -/

section OddPrimeDescent

/-- **Local Tate duality index identity for any prime-degree isogeny `ψ`**:
`[H¹(ℚ_v, Ker ψ) : H¹_ψ(ℚ_v)] = #H¹_{ψ̂}(ℚ_v)`. -/
private theorem index_localKummerCondition_eq_natCard_dual
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (ψ : Isogeny E₁.toAffine E₂.toAffine) {p : ℕ} (hp : p.Prime) (hdeg : ψ.degree = p)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    (ψ.baseChange (v.adicCompletion ℚ)).localKummerCondition.index =
      Nat.card (ψ.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
  classical
  have := charZero_of_algebraRat (v.adicCompletion ℚ)
  have hd : (ψ.baseChange (v.adicCompletion ℚ)).degree = p := (Isogeny.degree_map ψ _).trans hdeg
  have : Algebra.IsSeparable (ψ.baseChange (v.adicCompletion ℚ)).fieldPullback.fieldRange
      (E₁.baseChange (v.adicCompletion ℚ)).toAffine.FunctionField :=
    ((ψ.baseChange (v.adicCompletion ℚ)).isSeparable_dual_and_self_iff.2 (by
      rw [hd]; exact Nat.cast_ne_zero.mpr hp.ne_zero)).2
  have h := natCard_localKummerCondition_mul_dual_eq_natCard_H1
    (Rat.HeightOneSpectrum.natGenerator v) (ψ.baseChange (v.adicCompletion ℚ))
  have hdual : (ψ.baseChange (v.adicCompletion ℚ)).dual = ψ.dual.baseChange (v.adicCompletion ℚ) :=
    (Isogeny.dual_map ψ (algebraMap ℚ (v.adicCompletion ℚ))).symm
  rw [hdual] at h
  have h2 := (ψ.baseChange (v.adicCompletion ℚ)).localKummerCondition.card_mul_index
  have hpos : 0 < Nat.card (ψ.baseChange (v.adicCompletion ℚ)).localKummerCondition := by
    rw [← Isogeny.range_kummerMap, natCard_range_kummerMap]
    have hdeg_ne : ((Hom.ofIsogeny (ψ.baseChange (v.adicCompletion ℚ))).degree : 𝓞 ℚ) ≠ 0 := by
      rw [Hom.degree_ofIsogeny, hd]
      intro h0
      have := congrArg Rat.ringOfIntegersEquiv h0
      rw [map_natCast, map_zero] at this
      exact hp.ne_zero (by exact_mod_cast this)
    have := (Hom.ofIsogeny (ψ.baseChange (v.adicCompletion ℚ))
      ).finiteIndex_range_pointMapHom_of_degree_ne_zero v hdeg_ne
    exact Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  rw [← h] at h2
  exact Nat.eq_of_mul_eq_mul_left hpos h2

/-- **`#H¹_ψ(ℚ_v) = [E₂(ℚ_v) : ψE₁(ℚ_v)]`**. -/
private theorem natCard_localKummerCondition_eq_index_range
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (ψ : Isogeny E₁.toAffine E₂.toAffine) {p : ℕ} (hp : p.Prime) (hdeg : ψ.degree = p)
    (v : HeightOneSpectrum (𝓞 ℚ)) [DecidableEq (v.adicCompletion ℚ)] :
    Nat.card (ψ.baseChange (v.adicCompletion ℚ)).localKummerCondition =
      (Hom.ofIsogeny (ψ.baseChange (v.adicCompletion ℚ))).pointMapHom.range.index := by
  have := charZero_of_algebraRat (v.adicCompletion ℚ)
  have hd : (ψ.baseChange (v.adicCompletion ℚ)).degree = p := (Isogeny.degree_map ψ _).trans hdeg
  have : Algebra.IsSeparable (ψ.baseChange (v.adicCompletion ℚ)).fieldPullback.fieldRange
      (E₁.baseChange (v.adicCompletion ℚ)).toAffine.FunctionField :=
    ((ψ.baseChange (v.adicCompletion ℚ)).isSeparable_dual_and_self_iff.2 (by
      rw [hd]; exact Nat.cast_ne_zero.mpr hp.ne_zero)).2
  rw [← Isogeny.range_kummerMap, natCard_range_kummerMap]

/-- **`[E₂(ℚ_v) : ψE₁(ℚ_v)] = r · #E₁(ℚ_v)[ψ]`** when `ψ.finiteKummerRatio v = r`. -/
private theorem index_range_eq_kummerRatio_mul_ker
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (ψ : Isogeny E₁.toAffine E₂.toAffine) (v : HeightOneSpectrum (𝓞 ℚ))
    [DecidableEq (v.adicCompletion ℚ)] {r : ℕ} (hr : ψ.finiteKummerRatio v = r) :
    (Hom.ofIsogeny (ψ.baseChange (v.adicCompletion ℚ))).pointMapHom.range.index =
      r * Nat.card (Hom.ofIsogeny (ψ.baseChange (v.adicCompletion ℚ))).pointMapHom.ker := by
  have h := Isogeny.kummerRatio_mul_card_ker (ψ.map (algebraMap ℚ (v.adicCompletion ℚ)))
  rw [← Isogeny.finiteKummerRatio_def ψ v, hr] at h
  exact_mod_cast h.symm

/-- **Unramified-outside-`{p, N}` dual classes killing `ℚ_N` vanish**: any class
`c ∈ H¹(G_ℚ, E₂[φ̂])` satisfying the local conditions outside `{p, N}` and vanishing at `N` is `0`,
provided `p ∣ N - 1` and `(p : ZMod N) ^ ((N - 1) / p) ≠ 1`. -/
theorem eq_zero_of_localOutside_of_kerRes_N_eq_zero
    {p N k₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hN : N.Prime) (hpN : p ≠ N)
    (hp_div : p ∣ N - 1) (hnotpow : (p : ZMod N) ^ ((N - 1) / p) ≠ 1)
    (W₁ W₂ : WeierstrassCurve ℤ) [(W₁.baseChange ℚ).IsElliptic] [(W₂.baseChange ℚ).IsElliptic]
    (hΔ₂ : |W₂.Δ| = (N : ℤ) ^ k₂)
    (φ : Isogeny (W₁.baseChange ℚ).toAffine (W₂.baseChange ℚ).toAffine)
    (hdeg : φ.degree = p)
    (P₀ : (W₁.baseChange ℚ).toAffine.Point) (hP₀_ne : P₀ ≠ 0)
    (hP₀_ker : (Hom.ofIsogeny φ).pointMap P₀ = 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    {c : H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny φ.dual).KerCoeff}
    (hout : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      v ∉ ({place ⟨p, hp⟩, place ⟨N, hN⟩} : Set (HeightOneSpectrum (𝓞 ℚ))) →
      φ.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
        (φ.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition)
    (hN0 : φ.dual.kerRes (L := (place ⟨N, hN⟩).adicCompletion ℚ) (τ (.inl (place ⟨N, hN⟩))) c = 0) :
    c = 0 := by
  classical
  set vP := place ⟨p, hp⟩
  set vN := place ⟨N, hN⟩
  set SpN : Set (HeightOneSpectrum (𝓞 ℚ)) := {vP, vN}
  have := isSeparable_of_prime φ hp hdeg
  have := isSeparable_dual_of_prime φ hp hdeg
  have hunr : primeH1WeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker c ∈
      unramifiedOutsideKummerCohomology (R := 𝓞 ℚ) (fun v ↦ τ (.inl v)) SpN φ.degree := by
    rw [mem_unramifiedOutsideKummerCohomology_iff]
    intro v hv
    have hloc := hout v hv
    simp only [SpN, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
    have := isIntegral_adicCompletion W₂ v
    have := isElliptic_integralModel_of_abs_notMem W₂ v (N ^ k₂)
      (by rw [hΔ₂]; push_cast; rfl) (fun h ↦ natCast_notMem_of_ne_place ⟨N, hN⟩ hv.2
        (v.isPrime.mem_of_pow_mem k₂ (by simpa using h)))
    have hd_res : ((φ.dual.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
      rw [show (φ.dual.baseChange (v.adicCompletion ℚ)).degree = p from
        (Isogeny.degree_map φ.dual _).trans ((Isogeny.degree_dual φ).trans hdeg),
        Ne, ringChar.spec, v.ringChar_residueField_adicCompletion_dvd_iff]
      exact natCast_notMem_of_ne_place ⟨p, hp⟩ hv.1
    have hur := (φ.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition_le_unramifiedKerCohomology
      hd_res hloc
    rw [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1] at hur
    rw [primeH1WeilDual, S56.Sha27Three.h1WeilDualAt_apply]
    exact S56.Sha27Three.explicitMap1_explicitCoeff1_mem_unramifiedH1 (v.adicCompletion ℚ)
      (absoluteGaloisGroupMap (τ (.inl v))) (φ.dual.kerCoeffBaseChange (τ (.inl v)))
      (φ.dual.kerCoeffBaseChange_smul (τ (.inl v)))
      (kerCoeffBaseChange_dual_bijective_of_prime φ hp hdeg (v.adicCompletion ℚ) (τ (.inl v)))
      (kummerCoeffBaseChange φ.degree (τ (.inl v)))
      (kummerCoeffBaseChange_smul φ.degree (τ (.inl v)))
      (primeWeilDual φ hp hdeg P₀ hP₀_ker) hur
  obtain ⟨a, ha, hac⟩ := (mem_unramifiedOutsideKummerCohomology_iff_exists
    (isUnit_degree_of_prime φ hp hdeg) (fun v hv ↦ by
      rw [hdeg]
      simp only [SpN, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      exact natCast_notMem_of_ne_place ⟨p, hp⟩ hv.1)).1 hunr
  rw [hdeg] at ha
  obtain ⟨i, hi, j, hj, d, hd⟩ := exists_eq_mul_pow_of_mem_selmerGroup_two_primes hp hp2 hN hpN ha
  have hres := primeH1LocalWeilDual_kerRes_eq_kummerMap φ hp hdeg P₀ hP₀_ne hP₀_ker
    (L := vN.adicCompletion ℚ) (τ (.inl vN)) c a hac
  rw [hN0, map_zero] at hres
  have := charZero_of_algebraRat (vN.adicCompletion ℚ)
  obtain ⟨b, hb⟩ := (kummerMap_eq_one_iff _ _).1 (toAdd_eq_zero.1 hres.symm)
  rw [hdeg] at hb
  have hb' : ((b : vN.adicCompletion ℚ) / algebraMap ℚ (vN.adicCompletion ℚ) d) ^ p =
      (p : vN.adicCompletion ℚ) ^ i * (N : vN.adicCompletion ℚ) ^ j := by
    have h1 : (b : vN.adicCompletion ℚ) ^ p = algebraMap ℚ (vN.adicCompletion ℚ) a := by
      have := congrArg Units.val hb; simpa using this
    have hd0 : algebraMap ℚ (vN.adicCompletion ℚ) d ≠ 0 := by simp
    rw [div_pow, h1, hd, map_mul, map_mul, map_pow, map_pow, map_pow, map_natCast, map_natCast]
    field_simp
  obtain ⟨hpi, hpj⟩ := prime_dvd_of_pow_prime_eq hp hN hpN hp_div hnotpow hb'
  have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt hpi hi
  have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt hpj hj
  subst hi0; subst hj0
  have hka : TauCeti.kummerMap ℚ φ.degree (isUnit_degree_of_prime φ hp hdeg) a = 1 := by
    rw [kummerMap_eq_one_iff]
    refine ⟨d, ?_⟩
    rw [hdeg]
    ext
    simpa using hd.symm
  rw [hka, toAdd_one] at hac
  exact (primeH1WeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker).injective (by rw [← hac, map_zero])

/-- **Target 3, Direction B (general `μ_p`-kernel descent over `ℚ`)**:
Let `φ : E₁ → E₂` be an odd prime-degree `p` isogeny over `ℚ` with a rational nonzero kernel point
`P₀ ∈ E₁(ℚ)[φ]` (`ker φ ≅ ℤ/p`, `ker φ̂ ≅ μ_p`), `φ^* ω₂ = ω₁`, integral models `W₁, W₂` with
`|Wᵢ.Δ| = N^{kᵢ}` (`kᵢ < 12`, `N ≠ p` prime, `p ∣ N - 1`, `p` not a `p`-th power mod `N`),
`c_N(E₁) = p`, `c_N(E₂) = 1`, and `Sel_φ(E₁) = ⊥`. Then **`#Sel_φ̂(E₂) ≤ p`**.

This covers both `19a2 → 19a1` (`p = 3, N = 19`) and `11a2 → 11a1` (`p = 5, N = 11`), without
requiring `N` to be a non-`p`-th-power in `ℚ_p`. -/
theorem card_selmerGroup_dual_le_of_odd_prime_isogeny
    {p N k₁ k₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hN : N.Prime) (hpN : p ≠ N)
    (hp_div : p ∣ N - 1) (hnotpow : (p : ZMod N) ^ ((N - 1) / p) ≠ 1)
    (W₁ W₂ : WeierstrassCurve ℤ) [(W₁.baseChange ℚ).IsElliptic] [(W₂.baseChange ℚ).IsElliptic]
    (hk₁ : k₁ < 12) (hk₂ : k₂ < 12)
    (hΔ₁ : |W₁.Δ| = (N : ℤ) ^ k₁) (hΔ₂ : |W₂.Δ| = (N : ℤ) ^ k₂)
    (φ : Isogeny (W₁.baseChange ℚ).toAffine (W₂.baseChange ℚ).toAffine)
    (hdeg : φ.degree = p)
    (hdiff : φ.pullbackDifferential (invariantDifferential (W₂.baseChange ℚ).toAffine) =
      (1 : ℚ) • invariantDifferential (W₁.baseChange ℚ).toAffine)
    (P₀ : (W₁.baseChange ℚ).toAffine.Point) (hP₀_ne : P₀ ≠ 0)
    (hP₀_ker : (Hom.ofIsogeny φ).pointMap P₀ = 0)
    (htam₁ : (W₁.baseChange ℚ).tamagawaNumberAt (place ⟨N, hN⟩) = p)
    (htam₂ : (W₂.baseChange ℚ).tamagawaNumberAt (place ⟨N, hN⟩) = 1)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (hsel_bot : φ.selmerGroup τ = ⊥) :
    Nat.card (φ.dual.selmerGroup τ) ≤ p := by
  classical
  set vP := place ⟨p, hp⟩
  set vN := place ⟨N, hN⟩
  set SpN : Set (HeightOneSpectrum (𝓞 ℚ)) := {vP, vN}
  have hdeg_dual : φ.dual.degree = p := (Isogeny.degree_dual φ).trans hdeg
  have hdeg_dual_O : (φ.dual.degree : 𝓞 ℚ) ≠ 0 := by
    rw [hdeg_dual]
    intro h0
    have := congrArg Rat.ringOfIntegersEquiv h0
    rw [map_natCast, map_zero] at this
    exact hp.ne_zero (by exact_mod_cast this)
  have hdiff_dual := pullbackDifferential_dual_of_one_smul φ hdeg hdiff
  have := isMinimal_place_of_abs_Δ_prime_pow W₁ hp hN hΔ₁ (Or.inl hpN)
  have := isMinimal_place_of_abs_Δ_prime_pow W₂ hp hN hΔ₂ (Or.inl hpN)
  have := isMinimal_place_of_abs_Δ_prime_pow W₁ hN hN hΔ₁ (Or.inr hk₁)
  have := isMinimal_place_of_abs_Δ_prime_pow W₂ hN hN hΔ₂ (Or.inr hk₂)
  have htamP₁ : (W₁.baseChange ℚ).tamagawaNumberAt vP = 1 :=
    tamagawaNumberAt_eq_one_of_abs_Δ_prime_pow W₁ hp hN hpN hΔ₁
  have htamP₂ : (W₂.baseChange ℚ).tamagawaNumberAt vP = 1 :=
    tamagawaNumberAt_eq_one_of_abs_Δ_prime_pow W₂ hp hN hpN hΔ₂
  -- 1. Local Kummer ratios of `φ.dual` at `p` and `N` are both `p`
  have hratP : φ.dual.finiteKummerRatio vP = (p : ℚ) := by
    rw [Isogeny.finiteKummerRatio_eq_of_isMinimal φ.dual hdiff_dual vP
      (two_ne_zero_adicCompletion _) hdeg_dual_O,
      htamP₁, htamP₂, normalizedAbsoluteValue_prime_place hp]
    simp
  have hratN : φ.dual.finiteKummerRatio vN = (p : ℚ) := by
    rw [Isogeny.finiteKummerRatio_eq_of_isMinimal φ.dual hdiff_dual vN
      (two_ne_zero_adicCompletion _) hdeg_dual_O,
      htam₁, htam₂, normalizedAbsoluteValue_prime_place_of_ne hp hN hpN]
    simp
  -- 2. Local indices `[H¹(ℚ_v, E₁[φ]) : H¹_φ(ℚ_v)]` at `p` (`= p`) and `N` (`≤ p²`)
  have hidxP : (φ.baseChange (vP.adicCompletion ℚ)).localKummerCondition.index ≤ p := by
    rw [index_localKummerCondition_eq_natCard_dual φ hp hdeg vP,
      natCard_localKummerCondition_eq_index_range φ.dual hp hdeg_dual vP,
      index_range_eq_kummerRatio_mul_ker φ.dual vP hratP,
      natCard_ker_dual_baseChange_eq_one_of_mu_eq_one φ hp hdeg P₀ hP₀_ne hP₀_ker IsSepClosed.lift
        (rootsOfUnity_prime_place_eq_one hp hp2),
      mul_one]
  have hidxN : (φ.baseChange (vN.adicCompletion ℚ)).localKummerCondition.index ≤ p * p := by
    have := charZero_of_algebraRat (vN.adicCompletion ℚ)
    have hker_le : Nat.card (Hom.ofIsogeny (φ.dual.baseChange (vN.adicCompletion ℚ))).pointMapHom.ker ≤ p := by
      have hd : (φ.dual.baseChange (vN.adicCompletion ℚ)).degree = p :=
        (Isogeny.degree_map φ.dual _).trans hdeg_dual
      exact hd ▸ natCard_ker_le_degree _ (by rw [hd]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [index_localKummerCondition_eq_natCard_dual φ hp hdeg vN,
      natCard_localKummerCondition_eq_index_range φ.dual hp hdeg_dual vN,
      index_range_eq_kummerRatio_mul_ker φ.dual vN hratN]
    exact Nat.mul_le_mul_left p hker_le
  -- 3. Strict dual Selmer group `Sel_{φ̂, {p, N}} = ⊥`
  have hstrict_dual : ((φ.dual.selmerStructure τ).strictAt (Sum.inl '' SpN)).selmerGroup = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [AddSubgroup.mem_bot]
    rw [SelmerStructure.mem_selmerGroup_strictAt_iff] at hc
    have hout : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ SpN →
        φ.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
          (φ.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := fun v _ ↦
      (φ.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc.1 (.inl v)
    have hN0 : φ.dual.kerRes (L := vN.adicCompletion ℚ) (τ (.inl vN)) c = 0 := by
      have h := hc.2 (.inl vN) ⟨vN, Set.mem_insert_of_mem _ rfl, rfl⟩
      rwa [Isogeny.selmerStructure_localization] at h
    exact eq_zero_of_localOutside_of_kerRes_N_eq_zero hp hp2 hN hpN hp_div hnotpow W₁ W₂ hΔ₂
      φ hdeg P₀ hP₀_ne hP₀_ker τ hout hN0
  -- 4. Relaxed `φ`-Selmer group has order `≥ p²`
  have hrel_ge : p * p ≤ Nat.card (((φ.selmerStructure τ).relaxedAt (Sum.inl '' SpN)).selmerGroup) :=
    sq_le_natCard_relaxedSelmer_of_rational_ker hp hp2 hN hpN hp_div W₁ W₂ hΔ₁ hΔ₂
      φ hdeg P₀ hP₀_ne hP₀_ker τ
  -- 5. Apply TauCeti's orthogonality bound at `S = {vP, vN}`
  have horth := relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le φ τ
    ({Sum.inl vP, Sum.inl vN} : Finset (Place ℚ))
  have hS : (({Sum.inl vP, Sum.inl vN} : Finset (Place ℚ)) : Set (Place ℚ)) = Sum.inl '' SpN := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  have hne : (Sum.inl vP : Place ℚ) ≠ Sum.inl vN :=
    fun h ↦ place_ne_of_ne hp hN hpN (Sum.inl_injective h)
  rw [Finset.prod_pair hne, hS, hsel_bot, hstrict_dual,
    AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at horth
  have hprod : (p * p) * Nat.card (φ.dual.selmerGroup τ) ≤ (p * p) * p :=
    calc (p * p) * Nat.card (φ.dual.selmerGroup τ)
        ≤ Nat.card (((φ.selmerStructure τ).relaxedAt (Sum.inl '' SpN)).selmerGroup) *
            Nat.card (φ.dual.selmerGroup τ) := Nat.mul_le_mul_right _ hrel_ge
      _ ≤ _ := horth
      _ ≤ p * (p * p) := Nat.mul_le_mul hidxP hidxN
      _ = (p * p) * p := by ring
  exact Nat.le_of_mul_le_mul_left hprod (Nat.mul_pos hp.pos hp.pos)

/-- **Helper discharging `Sel_φ(E₁) = ⊥`** from `Ш(E₁) = ⊥` and `#E₂(ℚ) = 1`. -/
theorem selmerGroup_eq_bot_of_sha_eq_bot_of_card_point_eq_one
    {E₁ E₂ : WeierstrassCurve ℚ} [E₁.IsElliptic] [E₂.IsElliptic]
    (φ : Isogeny E₁.toAffine E₂.toAffine)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion)
    (hsha₁ : E₁.sha = ⊥) (hcard₂ : Nat.card E₂.toAffine.Point = 1) :
    φ.selmerGroup τ = ⊥ := by
  have hsub : Subsingleton E₂.toAffine.Point := (Nat.card_eq_one_iff_unique.mp hcard₂).1
  have hrange : (Hom.ofIsogeny φ).pointMapHom.range = ⊤ := by
    rw [eq_top_iff]; intro Q _; exact ⟨0, Subsingleton.elim _ Q⟩
  have h1 : Nat.card E₁.sha = 1 := by rw [hsha₁]; exact AddSubgroup.card_bot
  have hmul := φ.card_sha_eq_card_shafarevichTateGroupKer_mul τ
  rw [h1] at hmul
  have hker : Nat.card (φ.shafarevichTateGroupKer τ) = 1 := Nat.eq_one_of_mul_eq_one_right hmul.symm
  have hcard : Nat.card (φ.selmerGroup τ) = 1 := by
    rw [φ.card_selmerGroup τ, hrange, AddSubgroup.index_top, one_mul, hker]
  exact AddSubgroup.eq_bot_of_card_eq _ hcard

/-- **Strict `φ`-Selmer group vanishes (`Sel_{φ, {p, N}} = ⊥`)**: every class in `Sel_φ` killing
`p` and `N` is an everywhere unramified homomorphism `G_ℚ → E₁[φ]`, hence trivial by Minkowski. -/
private theorem strictSelmer_eq_bot_of_rational_ker
    {p N k₁ : ℕ} (hp : p.Prime) (hN : N.Prime)
    (W₁ W₂ : WeierstrassCurve ℤ) [(W₁.baseChange ℚ).IsElliptic] [(W₂.baseChange ℚ).IsElliptic]
    (hΔ₁ : |W₁.Δ| = (N : ℤ) ^ k₁)
    (φ : Isogeny (W₁.baseChange ℚ).toAffine (W₂.baseChange ℚ).toAffine)
    (hdeg : φ.degree = p)
    (P₀ : (W₁.baseChange ℚ).toAffine.Point) (hP₀_ne : P₀ ≠ 0)
    (hP₀_ker : (Hom.ofIsogeny φ).pointMap P₀ = 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    ((φ.selmerStructure τ).strictAt
      (Sum.inl '' ({place (⟨p, hp⟩ : Nat.Primes), place (⟨N, hN⟩ : Nat.Primes)} :
        Set (HeightOneSpectrum (𝓞 ℚ))))).selmerGroup = ⊥ := by
  classical
  let vP := place (⟨p, hp⟩ : Nat.Primes)
  let vN := place (⟨N, hN⟩ : Nat.Primes)
  let SpN : Set (HeightOneSpectrum (𝓞 ℚ)) := {vP, vN}
  have htrivQ := smul_kerCoeff_of_rational_ker φ hp hdeg P₀ hP₀_ne hP₀_ker
  let sChar := H1EquivOfSmulEqSelf htrivQ
  rw [eq_bot_iff]
  intro c hc
  rw [AddSubgroup.mem_bot]
  apply sChar.injective
  rw [map_zero]
  refine congrArg Additive.ofMul (S56.Sha27Three.eq_one_of_forall_inertia (Additive.toMul (sChar c))
    (fun v ↦ τ (.inl v)) fun v g hg ↦ ?_)
  induction c using QuotientAddGroup.induction_on with
  | H f =>
  have hur : φ.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) (QuotientAddGroup.mk f) ∈
      (φ.baseChange (v.adicCompletion ℚ)).unramifiedKerCohomology := by
    rw [SelmerStructure.mem_selmerGroup_strictAt_iff] at hc
    by_cases hv : v ∈ SpN
    · have h := hc.2 (.inl v) ⟨v, hv, rfl⟩
      rw [Isogeny.selmerStructure_localization] at h
      rw [h]; exact zero_mem _
    · simp only [SpN, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
      have := isIntegral_adicCompletion W₁ v
      have := isElliptic_integralModel_of_abs_notMem W₁ v (N ^ k₁)
        (by rw [hΔ₁]; push_cast; rfl) (fun h ↦ natCast_notMem_of_ne_place ⟨N, hN⟩ hv.2
          (v.isPrime.mem_of_pow_mem k₁ (by simpa using h)))
      have hd_res : ((φ.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
        rw [show (φ.baseChange (v.adicCompletion ℚ)).degree = p from (Isogeny.degree_map φ _).trans hdeg,
          Ne, ringChar.spec, v.ringChar_residueField_adicCompletion_dvd_iff]
        exact natCast_notMem_of_ne_place ⟨p, hp⟩ hv.1
      exact (φ.baseChange (v.adicCompletion ℚ)).localKummerCondition_le_unramifiedKerCohomology
        hd_res ((φ.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc.1 (.inl v))
  rw [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1, unramifiedH1_def,
    AddMonoidHom.mem_ker] at hur
  have hur' := hur
  erw [explicitMap1_mk] at hur'
  have htrivI : ∀ (s : separableClosureInertiaSubgroup (v.adicCompletion ℚ))
      (m : (Hom.ofIsogeny (φ.baseChange (v.adicCompletion ℚ))).KerCoeff), s • m = m :=
    fun s m ↦ smul_kerCoeff_baseChange_of_rational_ker φ hp hdeg P₀ hP₀_ne hP₀_ker
      (v.adicCompletion ℚ) (τ (.inl v)) (s : AbsoluteGaloisGroup _) m
  have h2 := congrArg (H1EquivOfSmulEqSelf htrivI) hur'
  rw [H1EquivOfSmulEqSelf_mk, map_zero] at h2
  have h3 := DFunLike.congr_fun (congrArg Additive.toMul h2) ⟨g, hg⟩
  rw [Z1EquivOfSmulEqSelf_apply] at h3
  have h4 : φ.kerCoeffBaseChange (τ (.inl v))
      ((f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny φ).KerCoeff)
        (absoluteGaloisGroupMap (τ (.inl v)) g)) = 0 := by
    simpa [cocyclesMap1_apply] using h3
  have h5 : (f : AbsoluteGaloisGroup ℚ → (Hom.ofIsogeny φ).KerCoeff)
      (absoluteGaloisGroupMap (τ (.inl v)) g) = 0 :=
    (kerCoeffBaseChange_bijective_of_prime φ hp hdeg _ (τ (.inl v))).1 (by rw [h4, map_zero])
  dsimp only [sChar]
  erw [H1EquivOfSmulEqSelf_mk htrivQ, Z1EquivOfSmulEqSelf_apply htrivQ, h5]
  rfl

/-- **`p² ≤ #Sel_{φ̂}^{p,N}`**: the `p²` Kummer classes `p^a N^c` (`0 ≤ a, c < p`) embed into
the `{p, N}`-relaxed dual Selmer group `Sel_{φ̂}^{p,N}` (unramified outside `{p, N}`, positive
hence `p`-th powers at `∞`, and pairwise distinct modulo `(ℚˣ)^p` by `prime_dvd_of_rat_pow_prime_eq`). -/
private theorem sq_le_natCard_relaxedSelmerDual_of_rational_ker
    {p N k₁ k₂ : ℕ} (hp : p.Prime) (hN : N.Prime) (hpN : p ≠ N)
    (hp_div : p ∣ N - 1) (hnotpow : (p : ZMod N) ^ ((N - 1) / p) ≠ 1)
    (W₁ W₂ : WeierstrassCurve ℤ) [(W₁.baseChange ℚ).IsElliptic] [(W₂.baseChange ℚ).IsElliptic]
    (hΔ₁ : |W₁.Δ| = (N : ℤ) ^ k₁) (hΔ₂ : |W₂.Δ| = (N : ℤ) ^ k₂)
    (φ : Isogeny (W₁.baseChange ℚ).toAffine (W₂.baseChange ℚ).toAffine)
    (hdeg : φ.degree = p)
    (P₀ : (W₁.baseChange ℚ).toAffine.Point) (hP₀_ne : P₀ ≠ 0)
    (hP₀_ker : (Hom.ofIsogeny φ).pointMap P₀ = 0)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    p * p ≤ Nat.card
      (((φ.dual.selmerStructure τ).relaxedAt
        (Sum.inl '' ({place (⟨p, hp⟩ : Nat.Primes), place (⟨N, hN⟩ : Nat.Primes)} :
          Set (HeightOneSpectrum (𝓞 ℚ))))).selmerGroup) := by
  classical
  let vP := place (⟨p, hp⟩ : Nat.Primes)
  let vN := place (⟨N, hN⟩ : Nat.Primes)
  let SpN : Set (HeightOneSpectrum (𝓞 ℚ)) := {vP, vN}
  let Rdual := ((φ.dual.selmerStructure τ).relaxedAt (Sum.inl '' SpN)).selmerGroup
  have hdeg_dual : φ.dual.degree = p := (Isogeny.degree_dual φ).trans hdeg
  let pU : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)
  let NU : ℚˣ := Units.mk0 (N : ℚ) (Nat.cast_ne_zero.mpr hN.ne_zero)
  let wInv : KummerCoeff ℚ φ.degree →+[AbsoluteGaloisGroup ℚ] (Hom.ofIsogeny φ.dual).KerCoeff :=
    { (primeWeilDualEquiv φ hp hdeg P₀ hP₀_ne hP₀_ker).symm.toAddMonoidHom with
      map_smul' := AddEquiv.symm_map_smul_of_map_smul _ fun σ Q ↦
        (primeWeilDual φ hp hdeg P₀ hP₀_ker).map_smul σ Q }
  let classK : Fin p × Fin p → H1 (AbsoluteGaloisGroup ℚ) (Hom.ofIsogeny φ.dual).KerCoeff :=
    fun k ↦ (primeH1WeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker).symm
      (TauCeti.kummerMap ℚ φ.degree (isUnit_degree_of_prime φ hp hdeg)
        (pU ^ (k.1 : ℕ) * NU ^ (k.2 : ℕ))).toAdd
  have hinjK : Function.Injective classK := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    have h1 : TauCeti.kummerMap ℚ φ.degree (isUnit_degree_of_prime φ hp hdeg)
        (pU ^ (a : ℕ) * NU ^ (c : ℕ)) =
        TauCeti.kummerMap ℚ φ.degree (isUnit_degree_of_prime φ hp hdeg)
        (pU ^ (a' : ℕ) * NU ^ (c' : ℕ)) :=
      (primeH1WeilDual φ hp hdeg P₀ hP₀_ne hP₀_ker).symm.injective h
    have h2 : TauCeti.kummerMap ℚ φ.degree (isUnit_degree_of_prime φ hp hdeg)
        ((pU ^ (a : ℕ) * NU ^ (c : ℕ)) * (pU ^ (a' : ℕ) * NU ^ (c' : ℕ))⁻¹) = 1 := by
      rw [map_mul, map_inv, h1, mul_inv_cancel]
    obtain ⟨b, hb⟩ := (kummerMap_eq_one_iff _ _).1 h2
    rw [hdeg] at hb
    have hne : (p : ℚ) ^ (a' : ℕ) * (N : ℚ) ^ (c' : ℕ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne_zero))
    have hq : (b : ℚ) ^ p * ((p : ℚ) ^ (a' : ℕ) * (N : ℚ) ^ (c' : ℕ)) =
        (p : ℚ) ^ (a : ℕ) * (N : ℚ) ^ (c : ℕ) := by
      have hbval := congrArg Units.val hb
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val, pU, NU,
        Units.val_mk0] at hbval
      rw [hbval, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have e1 : (p : ℚ) ^ ((a : ℕ) + p - a') * (p : ℚ) ^ (a' : ℕ) = (p : ℚ) ^ (a : ℕ) * (p : ℚ) ^ p := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have e2 : (N : ℚ) ^ ((c : ℕ) + p - c') * (N : ℚ) ^ (c' : ℕ) = (N : ℚ) ^ (c : ℕ) * (N : ℚ) ^ p := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hq' : ((b : ℚ) * ((p : ℚ) * (N : ℚ))) ^ p =
        (p : ℚ) ^ ((a : ℕ) + p - a') * (N : ℚ) ^ ((c : ℕ) + p - c') := by
      apply mul_right_cancel₀ hne
      calc ((b : ℚ) * ((p : ℚ) * (N : ℚ))) ^ p * ((p : ℚ) ^ (a' : ℕ) * (N : ℚ) ^ (c' : ℕ))
          = (b : ℚ) ^ p * ((p : ℚ) ^ (a' : ℕ) * (N : ℚ) ^ (c' : ℕ)) * ((p : ℚ) ^ p * (N : ℚ) ^ p) := by ring
        _ = (p : ℚ) ^ (a : ℕ) * (p : ℚ) ^ p * ((N : ℚ) ^ (c : ℕ) * (N : ℚ) ^ p) := by rw [hq]; ring
        _ = (p : ℚ) ^ ((a : ℕ) + p - a') * (N : ℚ) ^ ((c : ℕ) + p - c') *
              ((p : ℚ) ^ (a' : ℕ) * (N : ℚ) ^ (c' : ℕ)) := by rw [← e1, ← e2]; ring
    obtain ⟨hd1, hd2⟩ := prime_dvd_of_rat_pow_prime_eq hp hN hpN hp_div hnotpow hq'
    have haa : (a : ℕ) = a' := by
      obtain ⟨k, hk⟩ := hd1
      have ha := a.isLt; have ha' := a'.isLt
      have hpos : 0 < (a : ℕ) + p - a' := by omega
      have hlt : (a : ℕ) + p - a' < 2 * p := by omega
      have hk1 : k = 1 := by
        rcases k with _ | _ | k'
        · omega
        · rfl
        · nlinarith
      subst hk1; omega
    have hcc : (c : ℕ) = c' := by
      obtain ⟨k, hk⟩ := hd2
      have hc := c.isLt; have hc' := c'.isLt
      have hpos : 0 < (c : ℕ) + p - c' := by omega
      have hlt : (c : ℕ) + p - c' < 2 * p := by omega
      have hk1 : k = 1 := by
        rcases k with _ | _ | k'
        · omega
        · rfl
        · nlinarith
      subst hk1; omega
    exact Prod.ext (Fin.ext haa) (Fin.ext hcc)
  have hmemK : ∀ k : Fin p × Fin p, classK k ∈ Rdual := by
    intro k
    rw [SelmerStructure.mem_selmerGroup_relaxedAt_iff]
    intro i hi
    rw [Isogeny.selmerStructure_localization, Isogeny.selmerStructure_localCondition]
    have hsymm_eq : classK k = explicitCoeff1 _ _ wInv continuous_of_discreteTopology
        (TauCeti.kummerMap ℚ φ.degree (isUnit_degree_of_prime φ hp hdeg)
          (pU ^ (k.1 : ℕ) * NU ^ (k.2 : ℕ))).toAdd := rfl
    rw [hsymm_eq]
    rcases i with v | w
    · have hv : v ∉ SpN := fun h ↦ hi ⟨v, h, rfl⟩
      have hv' := hv
      simp only [SpN, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv'
      have := isIntegral_adicCompletion W₁ v
      have := isElliptic_integralModel_of_abs_notMem W₁ v (N ^ k₁)
        (by rw [hΔ₁]; push_cast; rfl) (fun h ↦ natCast_notMem_of_ne_place ⟨N, hN⟩ hv'.2
          (v.isPrime.mem_of_pow_mem k₁ (by simpa using h)))
      have := isIntegral_adicCompletion W₂ v
      have := isElliptic_integralModel_of_abs_notMem W₂ v (N ^ k₂)
        (by rw [hΔ₂]; push_cast; rfl) (fun h ↦ natCast_notMem_of_ne_place ⟨N, hN⟩ hv'.2
          (v.isPrime.mem_of_pow_mem k₂ (by simpa using h)))
      have hd_res : ((φ.dual.baseChange (v.adicCompletion ℚ)).degree : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
        rw [show (φ.dual.baseChange (v.adicCompletion ℚ)).degree = p from
          (Isogeny.degree_map φ.dual _).trans hdeg_dual,
          Ne, ringChar.spec, v.ringChar_residueField_adicCompletion_dvd_iff]
        exact natCast_notMem_of_ne_place ⟨p, hp⟩ hv'.1
      rw [(φ.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition_eq_unramifiedKerCohomology hd_res]
      have hu : pU ^ (k.1 : ℕ) * NU ^ (k.2 : ℕ) ∈ Set.unit SpN ℚ := by
        dsimp only [SpN]
        rw [set_two_primes_eq hp hN]
        have hpr : ∀ q ∈ ({p, N} : Finset ℕ), q.Prime := fun q hq ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
        refine (TauCeti.mem_sUnits_rat_iff_eq_sign_mul_prod (S := ({p, N} : Finset ℕ)) hpr).2
          ⟨1, fun q ↦ if (q : ℕ) = p then ((k.1 : ℕ) : ℤ) else ((k.2 : ℕ) : ℤ), ?_⟩
        rw [prod_two_primes hpN]
        simp [pU, NU, hpN.symm]
      have hkum_unr : (TauCeti.kummerMap ℚ φ.degree (isUnit_degree_of_prime φ hp hdeg)
          (pU ^ (k.1 : ℕ) * NU ^ (k.2 : ℕ))).toAdd ∈
          unramifiedOutsideKummerCohomology (R := 𝓞 ℚ) (fun w ↦ τ (.inl w)) SpN φ.degree := by
        rw [kummerMap_mem_unramifiedOutsideKummerCohomology_iff]
        · rw [hdeg]
          exact (selmerGroup.fromSUnit ℚ SpN p ⟨_, hu⟩).property
        · intro w hw
          rw [hdeg]
          simp only [SpN, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
          exact natCast_notMem_of_ne_place ⟨p, hp⟩ hw.1
      have := charZero_of_algebraRat (v.adicCompletion ℚ)
      exact S56.Sha27Three.kerRes_explicitCoeff1_mem_unramifiedKerCohomology φ.dual
        (v.adicCompletion ℚ) (τ (.inl v)) (isUnit_degree_of_prime φ hp hdeg)
        (by rw [hdeg]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
        wInv ((mem_unramifiedOutsideKummerCohomology_iff.1 hkum_unr) v hv)
    · -- Archimedean place `w`: every positive rational is a `p`-th power in `ℝ`
      have := charZero_of_algebraRat w.Completion
      let eR := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
        (NumberField.IsTotallyReal.isReal w)
      set a : ℚˣ := pU ^ (k.1 : ℕ) * NU ^ (k.2 : ℕ)
      have ha_pos : (0 : ℝ) < ((a : ℚ) : ℝ) := by
        simp only [a, Units.val_mul, Units.val_pow_eq_pow_val, pU, NU, Units.val_mk0]
        have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN.pos
        push_cast; positivity
      set b : w.Completion := eR.symm (((a : ℚ) : ℝ) ^ ((1 : ℝ) / (p : ℝ)))
      have hb : b ^ p = algebraMap ℚ w.Completion a := by
        have hpR0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [← map_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le,
          one_div_mul_cancel hpR0, Real.rpow_one]
        exact eR.injective (by simp [eR])
      have hb0 : b ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow hp.ne_zero, eq_comm, map_eq_zero] at hb
        exact a.ne_zero hb
      have hres := S56.Sha27Three.explicitMap1_explicitCoeff1_conj
        (absoluteGaloisGroupMap (τ (.inr w))) (kummerCoeffBaseChange φ.degree (τ (.inr w)))
        (kummerCoeffBaseChange_smul φ.degree (τ (.inr w)))
        (S56.Sha27Three.kummerCoeffBaseChange_bijective (τ (.inr w))
          (isUnit_degree_of_prime φ hp hdeg)
          (by rw [hdeg]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)))
        (φ.dual.kerCoeffBaseChange (τ (.inr w))) (φ.dual.kerCoeffBaseChange_smul (τ (.inr w)))
        wInv (TauCeti.kummerMap ℚ φ.degree (isUnit_degree_of_prime φ hp hdeg) a).toAdd
      rw [explicitMap1_kummerMap] at hres
      have hpow1 : TauCeti.kummerMap w.Completion φ.degree
          (by rw [hdeg]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
          (Units.map (algebraMap ℚ w.Completion : ℚ →* w.Completion) a) = 1 := by
        rw [kummerMap_eq_one_iff]
        refine ⟨Units.mk0 b hb0, ?_⟩
        rw [hdeg]; ext; simp [hb]
      rw [hpow1, toAdd_one, map_zero] at hres
      rw [kerRes_eq_explicitMap1, hres]
      exact zero_mem _
  have : Finite Rdual := finite_relaxedAt_two_places φ.dual τ vP vN
  let g : Fin p × Fin p → Rdual := fun k ↦ ⟨classK k, hmemK k⟩
  have hg : Function.Injective g := fun k₁ k₂ h ↦ hinjK (congrArg Subtype.val h)
  calc p * p = Nat.card (Fin p × Fin p) := by simp
    _ ≤ Nat.card Rdual := Nat.card_le_card_of_injective g hg

/-- **Target 3, Direction A (general `ℤ/p`-kernel descent over `ℚ`)**:
Let `φ : E₁ → E₂` be an odd prime-degree `p` isogeny over `ℚ` with a rational nonzero kernel point
`P₀ ∈ E₁(ℚ)[φ]` (`ker φ ≅ ℤ/p`, `ker φ̂ ≅ μ_p`), `φ^* ω₂ = ω₁`, integral models `W₁, W₂` with
`|Wᵢ.Δ| = N^{kᵢ}` (`kᵢ < 12`, `N ≠ p` prime, `p ∣ N - 1`, `p` not a `p`-th power mod `N`),
`c_N(E₁) = 1`, `c_N(E₂) = p`. Then **`Sel_φ̂(E₂) = ⊥` and `#Sel_φ(E₁) ≤ p`**.

This covers both `19a3 → 19a1` (`p = 3, N = 19`) and `11a3 → 11a1` (`p = 5, N = 11`). -/
theorem selmerGroup_dual_eq_bot_and_card_selmerGroup_le_of_odd_prime_isogeny
    {p N k₁ k₂ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hN : N.Prime) (hpN : p ≠ N)
    (hp_div : p ∣ N - 1) (hnotpow : (p : ZMod N) ^ ((N - 1) / p) ≠ 1)
    (W₁ W₂ : WeierstrassCurve ℤ) [(W₁.baseChange ℚ).IsElliptic] [(W₂.baseChange ℚ).IsElliptic]
    (hk₁ : k₁ < 12) (hk₂ : k₂ < 12)
    (hΔ₁ : |W₁.Δ| = (N : ℤ) ^ k₁) (hΔ₂ : |W₂.Δ| = (N : ℤ) ^ k₂)
    (φ : Isogeny (W₁.baseChange ℚ).toAffine (W₂.baseChange ℚ).toAffine)
    (hdeg : φ.degree = p)
    (hdiff : φ.pullbackDifferential (invariantDifferential (W₂.baseChange ℚ).toAffine) =
      (1 : ℚ) • invariantDifferential (W₁.baseChange ℚ).toAffine)
    (P₀ : (W₁.baseChange ℚ).toAffine.Point) (hP₀_ne : P₀ ≠ 0)
    (hP₀_ker : (Hom.ofIsogeny φ).pointMap P₀ = 0)
    (htam₁ : (W₁.baseChange ℚ).tamagawaNumberAt (place ⟨N, hN⟩) = 1)
    (htam₂ : (W₂.baseChange ℚ).tamagawaNumberAt (place ⟨N, hN⟩) = p)
    (τ : ∀ v : Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    φ.dual.selmerGroup τ = ⊥ ∧ Nat.card (φ.selmerGroup τ) ≤ p := by
  classical
  let vP := place (⟨p, hp⟩ : Nat.Primes)
  let vN := place (⟨N, hN⟩ : Nat.Primes)
  let SpN : Set (HeightOneSpectrum (𝓞 ℚ)) := {vP, vN}
  have := isSeparable_of_prime φ hp hdeg
  have := isSeparable_dual_of_prime φ hp hdeg
  have hdeg_dual : φ.dual.degree = p := (Isogeny.degree_dual φ).trans hdeg
  have hdeg_O : (φ.degree : 𝓞 ℚ) ≠ 0 := by
    rw [hdeg]
    intro h0
    have := congrArg Rat.ringOfIntegersEquiv h0
    rw [map_natCast, map_zero] at this
    exact hp.ne_zero (by exact_mod_cast this)
  have := isMinimal_place_of_abs_Δ_prime_pow W₁ hp hN hΔ₁ (Or.inl hpN)
  have := isMinimal_place_of_abs_Δ_prime_pow W₂ hp hN hΔ₂ (Or.inl hpN)
  have := isMinimal_place_of_abs_Δ_prime_pow W₁ hN hN hΔ₁ (Or.inr hk₁)
  have := isMinimal_place_of_abs_Δ_prime_pow W₂ hN hN hΔ₂ (Or.inr hk₂)
  have htamP₁ : (W₁.baseChange ℚ).tamagawaNumberAt vP = 1 :=
    tamagawaNumberAt_eq_one_of_abs_Δ_prime_pow W₁ hp hN hpN hΔ₁
  have htamP₂ : (W₂.baseChange ℚ).tamagawaNumberAt vP = 1 :=
    tamagawaNumberAt_eq_one_of_abs_Δ_prime_pow W₂ hp hN hpN hΔ₂
  -- 1. Local Kummer ratios of `φ` at `N` (`= p`) and `p` (`= 1`)
  have hratN : φ.finiteKummerRatio vN = (p : ℚ) := by
    rw [Isogeny.finiteKummerRatio_eq_of_isMinimal φ hdiff vN
      (two_ne_zero_adicCompletion _) hdeg_O, htam₁, htam₂]
    simp
  have hratP : φ.finiteKummerRatio vP = (1 : ℚ) := by
    rw [Isogeny.finiteKummerRatio_eq_of_isMinimal φ hdiff vP
      (two_ne_zero_adicCompletion _) hdeg_O, htamP₁, htamP₂]
    simp
  -- 2. Local condition of `φ.dual` at `N` is `⊥` (product formula at `N ∤ p`)
  have hlocN_dual_bot : (φ.dual.baseChange (vN.adicCompletion ℚ)).localKummerCondition = ⊥ := by
    have := charZero_of_algebraRat (vN.adicCompletion ℚ)
    have hdegN_notMem : ((Hom.ofIsogeny (φ.baseChange (vN.adicCompletion ℚ))).degree : 𝓞 ℚ) ∉
        vN.asIdeal := by
      rw [Hom.degree_ofIsogeny, show (φ.baseChange (vN.adicCompletion ℚ)).degree = p from
        (Isogeny.degree_map φ _).trans hdeg, natCast_mem_place_iff ⟨N, hN⟩]
      exact fun h ↦ hpN ((Nat.prime_dvd_prime_iff_eq hN hp).mp h).symm
    have hprod := Hom.index_range_mul_index_range_dual_eq_card_ker_mul_card_ker_dual vN hdegN_notMem
    have hdual_hom : Hom.ofIsogeny (φ.dual.baseChange (vN.adicCompletion ℚ)) =
        (Hom.ofIsogeny (φ.baseChange (vN.adicCompletion ℚ))).dual := by
      rw [Hom.dual_ofIsogeny]
      exact congrArg Hom.ofIsogeny (Isogeny.dual_map φ (algebraMap ℚ (vN.adicCompletion ℚ)))
    rw [← hdual_hom, index_range_eq_kummerRatio_mul_ker φ vN hratN] at hprod
    have hk := natCard_ker_pos (φ.baseChange (vN.adicCompletion ℚ)) (by
      rw [show (φ.baseChange (vN.adicCompletion ℚ)).degree = p from (Isogeny.degree_map φ _).trans hdeg]
      exact Nat.cast_ne_zero.mpr hp.ne_zero)
    have hk' := natCard_ker_pos (φ.dual.baseChange (vN.adicCompletion ℚ)) (by
      rw [show (φ.dual.baseChange (vN.adicCompletion ℚ)).degree = p from
        (Isogeny.degree_map φ.dual _).trans hdeg_dual]
      exact Nat.cast_ne_zero.mpr hp.ne_zero)
    have hle' : Nat.card (Hom.ofIsogeny (φ.dual.baseChange (vN.adicCompletion ℚ))).pointMapHom.ker ≤ p := by
      have hd : (φ.dual.baseChange (vN.adicCompletion ℚ)).degree = p :=
        (Isogeny.degree_map φ.dual _).trans hdeg_dual
      exact hd ▸ natCard_ker_le_degree _ (by rw [hd]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
    have h1 : (Hom.ofIsogeny (φ.dual.baseChange (vN.adicCompletion ℚ))).pointMapHom.range.index = 1 := by
      have hp_mul : p * (Hom.ofIsogeny (φ.dual.baseChange (vN.adicCompletion ℚ))).pointMapHom.range.index =
          Nat.card (Hom.ofIsogeny (φ.dual.baseChange (vN.adicCompletion ℚ))).pointMapHom.ker := by
        apply Nat.eq_of_mul_eq_mul_left hk
        linarith
      nlinarith
    apply AddSubgroup.eq_bot_of_card_eq
    rw [natCard_localKummerCondition_eq_index_range φ.dual hp hdeg_dual vN, h1]
  -- 3. `Sel_φ̂(E₂) = ⊥`
  have hsel_dual_bot : φ.dual.selmerGroup τ = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [AddSubgroup.mem_bot]
    have hout : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ SpN →
        φ.dual.kerRes (L := v.adicCompletion ℚ) (τ (.inl v)) c ∈
          (φ.dual.baseChange (v.adicCompletion ℚ)).localKummerCondition := fun v _ ↦
      (φ.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc (.inl v)
    have hN0 : φ.dual.kerRes (L := vN.adicCompletion ℚ) (τ (.inl vN)) c = 0 := by
      have hloc := (φ.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).mp hc (.inl vN)
      rwa [hlocN_dual_bot, AddSubgroup.mem_bot] at hloc
    exact eq_zero_of_localOutside_of_kerRes_N_eq_zero hp hp2 hN hpN hp_div hnotpow W₁ W₂ hΔ₂
      φ hdeg P₀ hP₀_ne hP₀_ker τ hout hN0
  refine ⟨hsel_dual_bot, ?_⟩
  -- 4. Local indices of `φ.dual` at `p` (`≤ p`) and `N` (`≤ p²`)
  have hidxP : (φ.dual.baseChange (vP.adicCompletion ℚ)).localKummerCondition.index ≤ p := by
    have := charZero_of_algebraRat (vP.adicCompletion ℚ)
    have hker_le : Nat.card (Hom.ofIsogeny (φ.baseChange (vP.adicCompletion ℚ))).pointMapHom.ker ≤ p := by
      have hd : (φ.baseChange (vP.adicCompletion ℚ)).degree = p := (Isogeny.degree_map φ _).trans hdeg
      exact hd ▸ natCard_ker_le_degree _ (by rw [hd]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [index_localKummerCondition_eq_natCard_dual φ.dual hp hdeg_dual vP, Isogeny.dual_dual,
      natCard_localKummerCondition_eq_index_range φ hp hdeg vP,
      index_range_eq_kummerRatio_mul_ker φ vP (r := 1) (by simpa using hratP), one_mul]
    exact hker_le
  have hidxN : (φ.dual.baseChange (vN.adicCompletion ℚ)).localKummerCondition.index ≤ p * p := by
    have := charZero_of_algebraRat (vN.adicCompletion ℚ)
    have hker_le : Nat.card (Hom.ofIsogeny (φ.baseChange (vN.adicCompletion ℚ))).pointMapHom.ker ≤ p := by
      have hd : (φ.baseChange (vN.adicCompletion ℚ)).degree = p := (Isogeny.degree_map φ _).trans hdeg
      exact hd ▸ natCard_ker_le_degree _ (by rw [hd]; exact Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [index_localKummerCondition_eq_natCard_dual φ.dual hp hdeg_dual vN, Isogeny.dual_dual,
      natCard_localKummerCondition_eq_index_range φ hp hdeg vN,
      index_range_eq_kummerRatio_mul_ker φ vN hratN]
    exact Nat.mul_le_mul_left p hker_le
  -- 5 & 6. Strict `φ`-Selmer `= ⊥` and relaxed dual Selmer `≥ p²`
  have hstrict_bot := strictSelmer_eq_bot_of_rational_ker hp hN W₁ W₂ hΔ₁ φ hdeg P₀ hP₀_ne hP₀_ker τ
  have hrel_dual_ge := sq_le_natCard_relaxedSelmerDual_of_rational_ker hp hN hpN hp_div hnotpow
    W₁ W₂ hΔ₁ hΔ₂ φ hdeg P₀ hP₀_ne hP₀_ker τ
  -- 7. Apply TauCeti's orthogonality bound to `φ.dual` at `S = {vP, vN}`
  have horth := relIndex_selmerGroup_relaxedAt_mul_relIndex_strictAt_dual_le φ.dual τ
    ({Sum.inl vP, Sum.inl vN} : Finset (Place ℚ))
  have hS : (({Sum.inl vP, Sum.inl vN} : Finset (Place ℚ)) : Set (Place ℚ)) = Sum.inl '' SpN := by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  have hne : (Sum.inl vP : Place ℚ) ≠ Sum.inl vN :=
    fun h ↦ place_ne_of_ne hp hN hpN (Sum.inl_injective h)
  rw [Finset.prod_pair hne, hS, Isogeny.dual_dual, hsel_dual_bot, hstrict_bot,
    AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at horth
  have hprod : (p * p) * Nat.card (φ.selmerGroup τ) ≤ (p * p) * p :=
    calc (p * p) * Nat.card (φ.selmerGroup τ)
        ≤ Nat.card (((φ.dual.selmerStructure τ).relaxedAt (Sum.inl '' SpN)).selmerGroup) *
            Nat.card (φ.selmerGroup τ) := Nat.mul_le_mul_right _ hrel_dual_ge
      _ ≤ _ := horth
      _ ≤ p * (p * p) := Nat.mul_le_mul hidxP hidxN
      _ = (p * p) * p := by ring
  exact Nat.le_of_mul_le_mul_left hprod (Nat.mul_pos hp.pos hp.pos)

end OddPrimeDescent

end TauTrack.IsogenyBSD


