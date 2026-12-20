module

public import TauTrack.Corners.Embeddings.LocalGluing
public import TauTrack.GrossZagier.GrossGenusTheory

/-!
# Uniform Proof of Gross (1987) Proposition 6.4 on Any `ClassList`

Given any odd-prime definite quaternion class list `C : MassFormula.ClassList p q₁ q₃ h` and any
negative fundamental discriminant `D < 0` with `χ_D(p) = -1` (including `D = -3` and `D = -4`),
this file proves the exact coefficient-by-coefficient identity of Gross (1987), Proposition 6.4:
for every `m : ℕ`,
```
∑ i, ∑ j, (e_i / 2w_i) * (e_j / 2w_j) * r2 (C.glue i j).L m / 2
  = GrossTraceLocal.grossTraceRHS p hD_fund m,
```
where `e_i = (ternSet (C.glue i i).S₁ (-D)).ncard = Nat.card (OptEmb (C.O i) D hd)` is the
optimal-embedding count into the maximal order `C.O i`.

The proof assembles the coordinate-free ingredients from `BimoduleNorm`, `BimoduleSplit`,
`LocalGluing`, and `GrossGenusTheory`:
1. `jacobiSym_eq_neg_one_of_chiD`: converts `χ_D(p) = -1` into `jacobiSym D p = -1`.
2. `genusChar_CW_eq_chiD_neg_p`: evaluates every genus character on the Atkin–Lehner class
   `CW ∈ Cl(K)` as `χ_P(-p)`, using `BimoduleSplit.cw_odd_prime_isSquare` and
   `BimoduleSplit.cw_even_prime_congr`.
3. `interior_sum_eq_classPairs`: rewrites the interior gluing sum for `n₁ + p n₂ = m |D|`
   as the genus-weighted class-pair sum via `LocalGluing.interior_gluing_q_dvd_n1`,
   `LocalGluing.ramifiedTransport_props`, and `LocalGluing.interior_gluing_not_dvd_flip`.
   All factors of `u = #(𝓞 K)ˣ` (including `u = 4, 6` at `D = -4, -3`) cancel identically.
4. `grossPoint_heightCoeff_eq_grossTraceRHS`: combines `m = 0`, the `n₂ = 0` and `n₁ = 0`
   boundary sums, and the interior sum against `GrossGenusTheory.grossTraceInterior_eq_sum_classPairs`.

Classical (recalled): B. Gross, *Heights and the special values of L-series* (1987), Prop. 6.4
and Prop. 8.3; M. Eichler (1955). No novelty is claimed.
-/

@[expose] public section

open Quaternion Matrix NumberField IsDedekindDomain
open scoped NumberField

namespace TauTrack.Corners.Embeddings

open TauTrack.Siegel TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.TernarySplit.ThetaBrandt
open TauTrack.MassFormula TauTrack.MassFormula.Residue
open TauTrack.GrossZagier TauTrack.GrossZagier.QuadFieldConj
open TauTrack.GrossZagier.GrossGenus TauTrack.GrossZagier.GrossGenusTheory
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.S75.TwistFricke (chiD)
open TauCeti.QuadraticOrder

variable {q₁ q₃ : ℚ}

/-! ## Section 1: Character bridges and `m = 0` norm shell -/

section Helpers

variable {p h : ℕ} [NeZero h] (C : ClassList p q₁ q₃ h)

/-- Convert `chiD hD_fund (p : ZMod D.natAbs) = -1` into `jacobiSym D p = -1` for odd prime `p`. -/
theorem jacobiSym_eq_neg_one_of_chiD {p h : ℕ} [NeZero h] (C : ClassList p q₁ q₃ h)
    {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1) :
    jacobiSym D p = -1 := by
  have hp_odd : Odd p := (hp_prime C).odd_of_ne_two (hp_ne_two C)
  have hcast : (p : ZMod D.natAbs) = (((p : ℕ) : ℤ) : ZMod D.natAbs) := by simp
  rw [hcast, chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym hD_fund hp_odd] at hχp
  exact_mod_cast hχp

/-- `r2 (C.glue i j).L 0 = 1` because `bimodN C i j` is positive definite and contains `0`. -/
theorem r2_glue_zero (i j : Fin h) : r2 (C.glue i j).L 0 = 1 := by
  rw [← bimodN_shell_ncard_eq_r2 C i j 0]
  have hset : {b : ℍ[ℚ, q₁, 0, q₃] | b ∈ bimodN C i j ∧
      qnrd b = nrdScaleN C i j * ((0 : ℕ) : ℚ)} = {0} := by
    ext b
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, mul_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hnr⟩
      by_contra h0
      exact (MassFormula.qnrd_pos C.hc₁ C.hc₃ h0).ne' hnr
    · rintro rfl
      exact ⟨(bimodN C i j).zero_mem, by simp [qnrd]⟩
  rw [hset, Set.ncard_singleton]

/-- Package `P ∈ primeDiscrsOf hD_fund` into the 3-way local-gluing dichotomy of `LocalGluing`. -/
theorem primeDiscrsOf_localGluing_cases {p : ℕ} {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    {P : ℤ} (hP : P ∈ primeDiscrsOf hD_fund) :
    let q := primeOfPrimeDiscr P
    (q ≠ 2 ∧ P.natAbs = q ∧ q ∣ D.natAbs) ∨
    (q = 2 ∧ P = -4 ∧ (4 : ℤ) ∣ D ∧ ¬ (8 : ℤ) ∣ D) ∨
    (q = 2 ∧ (P = 8 ∨ P = -8) ∧ (8 : ℤ) ∣ D) := by
  intro q
  obtain ⟨_, _, _, hq_dvd_D, _, _⟩ := primeDiscrsOf_props p hD_neg hD_fund hχp hP
  by_cases hq2 : q = 2
  · have hP_cases := even_primeDiscr_cases hD_fund hP hq2
    obtain ⟨hPD', hD'_mod4⟩ := even_primeDiscrs_sdiff_mod4 hD_fund hP hq2
    set D' := ∏ Q ∈ primeDiscrsOf hD_fund \ {P}, Q
    rcases hP_cases with h4 | h8 | hm8
    · right; left
      refine ⟨hq2, h4, ⟨-D', by rw [← hPD', h4]; ring⟩, fun h8D ↦ ?_⟩
      obtain ⟨k, hk⟩ := h8D
      have h2D' : (2 : ℤ) ∣ D' := ⟨-k, by rw [h4] at hPD'; linarith⟩
      omega
    · right; right
      exact ⟨hq2, Or.inl h8, ⟨D', by rw [← hPD', h8]⟩⟩
    · right; right
      exact ⟨hq2, Or.inr hm8, ⟨-D', by rw [← hPD', hm8]; ring⟩⟩
  · left
    exact ⟨hq2, odd_primeDiscr_natAbs hD_fund hP hq2, hq_dvd_D⟩

/-- **Genus character evaluation on `CW`**: for every prime discriminant `P ∣ D`,
`genusCharClassGroup {P} (CW C) = χ_P(-p)`. -/
theorem genusChar_CW_eq_chiD_neg_p {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    {P : ℤ} (hP : P ∈ primeDiscrsOf hD_fund) :
    let hjac := jacobiSym_eq_neg_one_of_chiD C hD_fund hχp
    let hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
    (genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
      (CW C hD_neg hD_fund hjac) : ℂ) = chiD hP_fund (-p : ℤ) := by
  intro hjac hP_fund
  let : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
  obtain ⟨hq_prime, _, _, hq_dvd_D, hcop_iff, hq_ne_p⟩ :=
    primeDiscrsOf_props p hD_neg hD_fund hχp hP
  set q := primeOfPrimeDiscr P
  obtain ⟨I_W, hIW_cls, hIW_cop⟩ :=
    coprime_rep_of_classGroup hD_neg hD_fund hP (CW C hD_neg hD_fund hjac)
  rw [← hIW_cls, genusChar_mk0_eq_chiD hD_neg hD_fund hP I_W hIW_cop]
  -- It suffices to show `chiD hP_fund (-(p * absNorm I_W)) = 1`.
  have hp_cop_q : Nat.Coprime p q := (Nat.coprime_primes (hp_prime C) hq_prime).mpr hq_ne_p.symm
  have hnegp_sq : (chiD hP_fund (-p : ℤ)) ^ 2 = 1 :=
    chiD_sq_eq_one_of_coprime hP_fund (by
      rw [Int.natAbs_neg, Int.natAbs_natCast, hcop_iff]; exact hp_cop_q)
  suffices hprod1 : chiD hP_fund (((-((p : ℤ) * (Ideal.absNorm I_W.1 : ℤ)) : ℤ) : ZMod P.natAbs)) = 1 by
    have hmul : chiD hP_fund (-p : ℤ) * chiD hP_fund (Ideal.absNorm I_W.1) = 1 := by
      have h1 : (((-((p : ℤ) * (Ideal.absNorm I_W.1 : ℤ)) : ℤ) : ZMod P.natAbs)) =
          ((-p : ℤ) : ZMod P.natAbs) * ((Ideal.absNorm I_W.1 : ℕ) : ZMod P.natAbs) := by
        push_cast; ring
      rw [h1, map_mul] at hprod1
      exact hprod1
    calc chiD hP_fund (Ideal.absNorm I_W.1)
        = (chiD hP_fund (-p : ℤ)) ^ 2 * chiD hP_fund (Ideal.absNorm I_W.1) := by
            rw [hnegp_sq, one_mul]
      _ = chiD hP_fund (-p : ℤ) *
            (chiD hP_fund (-p : ℤ) * chiD hP_fund (Ideal.absNorm I_W.1)) := by ring
      _ = chiD hP_fund (-p : ℤ) := by rw [hmul, mul_one]
  by_cases hq2 : q = 2
  · have hP_cases := even_primeDiscr_cases hD_fund hP hq2
    obtain ⟨hPD', hD'_mod4⟩ := even_primeDiscrs_sdiff_mod4 hD_fund hP hq2
    have hIW_odd : Odd (Ideal.absNorm I_W.1) := by
      have hIW_cop2 : Nat.Coprime (Ideal.absNorm I_W.1) 2 := hq2 ▸ hIW_cop
      rw [Nat.odd_iff]
      have h2ndvd : ¬ 2 ∣ Ideal.absNorm I_W.1 :=
        Nat.prime_two.coprime_iff_not_dvd.mp hIW_cop2.symm
      omega
    have hcongr := cw_even_prime_congr C hD_neg hD_fund hjac hP_cases hPD'.symm hD'_mod4
      I_W hIW_cls hIW_odd
    exact chiD_neg_eq_one_of_even_genus_congr hP_fund hP_cases hcongr
  · have hP_abs : P.natAbs = q := odd_primeDiscr_natAbs hD_fund hP hq2
    have hq2D : ¬ q ^ 2 ∣ D.natAbs := by
      rw [sq]; exact odd_prime_sq_ndvd_disc hD_fund hq_prime hq2
    obtain ⟨r, hr⟩ := cw_odd_prime_isSquare C hD_neg hD_fund hjac hq_prime hq_ne_p hq_dvd_D
      hq2D I_W hIW_cls
    have : NeZero q := ⟨hq_prime.ne_zero⟩
    set y : ℤ := (r.val : ℤ)
    have hr_val : (y : ZMod q) = r := by
      simp only [y, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hmod_q : (((-((p : ℤ) * (Ideal.absNorm I_W.1 : ℤ)) : ℤ) : ZMod q)) = (y : ZMod q) ^ 2 := by
      simpa only [Int.cast_neg, Int.cast_mul, hr_val, sq] using hr
    have hmod_P : (((-((p : ℤ) * (Ideal.absNorm I_W.1 : ℤ)) : ℤ) : ZMod P.natAbs)) =
        (y : ZMod P.natAbs) ^ 2 := by
      have : ∀ (n₁ n₂ : ℕ) (_ : n₁ = n₂) (a b : ℤ),
          (a : ZMod n₂) = (b : ZMod n₂) ^ 2 → (a : ZMod n₁) = (b : ZMod n₁) ^ 2 := by
        rintro _ _ rfl _ _ h; exact h
      exact this P.natAbs q hP_abs (-((p : ℤ) * (Ideal.absNorm I_W.1 : ℤ))) y hmod_q
    have hy_cop_q : Nat.Coprime y.natAbs q := by
      refine (hq_prime.coprime_iff_not_dvd.mpr fun hqy ↦ ?_).symm
      have hy0 : (y : ZMod q) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mpr (Int.natCast_dvd.mpr hqy)
      rw [hy0, zero_pow two_ne_zero] at hmod_q
      have hpN0 : (((p * Ideal.absNorm I_W.1 : ℕ) : ℤ) : ZMod q) = 0 := by
        have h1 : (((p * Ideal.absNorm I_W.1 : ℕ) : ℤ) : ZMod q) =
            -((((-( (p : ℤ) * (Ideal.absNorm I_W.1 : ℤ)) : ℤ) : ZMod q))) := by push_cast; ring
        rw [h1, hmod_q, neg_zero]
      have hqdvd : q ∣ p * Ideal.absNorm I_W.1 :=
        Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hpN0)
      rcases hq_prime.dvd_mul.mp hqdvd with hqp | hqN
      · exact hq_prime.ne_one (Nat.eq_one_of_dvd_one (hp_cop_q.symm ▸ Nat.dvd_gcd dvd_rfl hqp))
      · exact hq_prime.ne_one (Nat.eq_one_of_dvd_one (hIW_cop.symm ▸ Nat.dvd_gcd dvd_rfl hqN))
    have hy_sq : (chiD hP_fund y) ^ 2 = 1 :=
      chiD_sq_eq_one_of_coprime hP_fund (by rwa [hcop_iff])
    have hchi := congrArg (chiD hP_fund) hmod_P
    rw [map_pow] at hchi
    exact hchi.trans hy_sq

end Helpers

/-! ## Section 2: General interior gluing sum `interior_sum_eq_classPairs` -/

section InteriorSum

variable {p h : ℕ} [NeZero h] (C : ClassList p q₁ q₃ h)

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Interior gluing identity**: for any `n₁ + p n₂ = m |D|` with `1 ≤ n₁ < m |D|`,
`(2 / u²) * ∑_{A, B ∈ Cl(K)} #(GluingSetN (eX A) (eX B) n₁ n₂)` equals
`2^{|T|} * ∑_{C₁, C₂} [IsSquare (C₁ * C₂ * CW)] * c(C₁, n₁) * c(C₂, n₂)`,
where `u = #(𝓞 K)ˣ`. -/
theorem interior_sum_eq_classPairs {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1)
    {m n₁ : ℕ} (_hm : 0 < m)
    (hn₁ : n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁)) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let hjac := jacobiSym_eq_neg_one_of_chiD C hD_fund hχp
    let eX := clK_equiv_EmbClassPos C hD_neg hD_fund hjac
    let C_W := CW C hD_neg hD_fund hjac
    let n₂ := (m * D.natAbs - n₁) / p
    let T := (primeDiscrsOf hD_fund).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)
    (2 : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) ^ 2 *
      ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
        ((GluingSetN C hD_fund (eX A).1 (eX B).1 n₁ n₂).ncard : ℂ) =
      (2 : ℂ) ^ T.card *
        ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
          if IsSquare (C₁ * C₂ * C_W) then
            (idealClassCount C₁ n₁ : ℂ) * (idealClassCount C₂ n₂ : ℂ)
          else 0 := by
  intro K hjac eX C_W n₂ T
  let hd := hD_fund.emod_four_eq_zero_or_one
  set u := Nat.card (𝓞 K)ˣ
  have hu_pos : 0 < u := by
    have : (Nat.card (𝓞 K)ˣ : ℕ) = if D = -3 then 6 else if D = -4 then 4 else 2 :=
      card_units_O_D hD_neg hD_fund
    dsimp only [u]; rw [this]; split_ifs <;> omega
  have hu_ne : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  set S_notT := primeDiscrsOf hD_fund \ T
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_neg.ne
  have hmD_pos : 0 < m * D.natAbs := Nat.mul_pos _hm hD_pos
  have hn₁_pos : 0 < n₁ := by omega
  have hsum : n₁ + p * n₂ = m * D.natAbs := by
    have hmul : p * n₂ = m * D.natAbs - n₁ := Nat.mul_div_cancel' hn₁.2
    have hn1_le : n₁ ≤ m * D.natAbs := by omega
    rw [hmul, Nat.add_sub_of_le hn1_le]
  have hn₂_pos : 0 < n₂ := by
    by_contra h0
    have hn20 : n₂ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn20, mul_zero, add_zero] at hsum; omega
  -- Group `(A, B) ∈ Cl(K) × Cl(K)` by `(C₁, C₂) = (A * B⁻¹, A * B * C_W⁻¹)`.
  have hreindex :
      ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
        ((GluingSetN C hD_fund (eX A).1 (eX B).1 n₁ n₂).ncard : ℂ) =
      ∑ C₁ : ClassGroup (𝓞 K), ∑ C₂ : ClassGroup (𝓞 K),
        ∑ ab ∈ (Finset.univ : Finset (ClassGroup (𝓞 K) × ClassGroup (𝓞 K))).filter
            (fun ab ↦ ab.1 * ab.2⁻¹ = C₁ ∧ ab.1 * ab.2 * C_W⁻¹ = C₂),
          ((GluingSetN C hD_fund (eX ab.1).1 (eX ab.2).1 n₁ n₂).ncard : ℂ) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun ab : ClassGroup (𝓞 K) × ClassGroup (𝓞 K) ↦ (ab.1 * ab.2⁻¹, ab.1 * ab.2 * C_W⁻¹))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    congr 1
  rw [hreindex, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
  set Fiber := (Finset.univ : Finset (ClassGroup (𝓞 K) × ClassGroup (𝓞 K))).filter
    (fun ab ↦ ab.1 * ab.2⁻¹ = C₁ ∧ ab.1 * ab.2 * C_W⁻¹ = C₂)
  by_cases hsq : IsSquare (C₁ * C₂ * C_W)
  · rw [ite_eq_left hsq]
    obtain ⟨r, hr⟩ := hsq
    let A₀ : ClassGroup (𝓞 K) := r
    let B₀ : ClassGroup (𝓞 K) := C₁⁻¹ * r
    have hA₀B₀ : A₀ * B₀⁻¹ = C₁ := by simp [A₀, B₀]
    have hA₀B₀W : A₀ * B₀ * C_W⁻¹ = C₂ := by
      have h1 : r * r = C₁ * C₂ * C_W := hr.symm
      calc A₀ * B₀ * C_W⁻¹ = C₁⁻¹ * (r * r) * C_W⁻¹ := by simp only [A₀, B₀, mul_assoc, mul_comm]
        _ = C₁⁻¹ * (C₁ * C₂ * C_W) * C_W⁻¹ := by rw [h1]
        _ = C₂ := by simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one]
    set G2 := (Finset.univ : Finset (ClassGroup (𝓞 K))).filter (fun g ↦ g * g = 1)
    have hFiber_eq : Fiber = G2.image (fun g ↦ (g * A₀, g * B₀)) := by
      ext ⟨A, B⟩
      simp only [Fiber, G2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨A * A₀⁻¹, ?_, ?_⟩
        · have hB : B = C₁⁻¹ * A := by
            have := congrArg (C₁⁻¹ * ·) h1.symm
            rw [inv_mul_cancel] at this
            calc B = 1 * B := (one_mul B).symm
              _ = C₁⁻¹ * (A * B⁻¹) * B := by rw [this]
              _ = C₁⁻¹ * A := by simp only [mul_assoc, inv_mul_cancel, mul_one]
          have hA2 : A * A = A₀ * A₀ := by
            have h3 : A * B * C_W⁻¹ = A₀ * B₀ * C_W⁻¹ := h2.trans hA₀B₀W.symm
            rw [hB] at h3
            have hB0 : B₀ = C₁⁻¹ * A₀ := rfl
            rw [hB0] at h3
            calc A * A = (C₁ * C₁⁻¹) * (A * A) * (C_W⁻¹ * C_W) := by simp
              _ = C₁ * (A * (C₁⁻¹ * A) * C_W⁻¹) * C_W := by ac_rfl
              _ = C₁ * (A₀ * (C₁⁻¹ * A₀) * C_W⁻¹) * C_W := by rw [h3]
              _ = (C₁ * C₁⁻¹) * (A₀ * A₀) * (C_W⁻¹ * C_W) := by ac_rfl
              _ = A₀ * A₀ := by simp
          calc (A * A₀⁻¹) * (A * A₀⁻¹) = (A * A) * (A₀ * A₀)⁻¹ := by simp [mul_assoc, mul_left_comm, mul_comm]
            _ = (A₀ * A₀) * (A₀ * A₀)⁻¹ := by rw [hA2]
            _ = 1 := mul_inv_cancel _
        · ext
          · simp [mul_assoc]
          · dsimp only
            calc A * A₀⁻¹ * B₀ = A * (A₀⁻¹ * (C₁⁻¹ * A₀)) := by simp only [B₀, A₀, mul_assoc]
              _ = A * C₁⁻¹ := by simp [mul_comm]
              _ = B := by rw [← h1]; simp
      · rintro ⟨g, hg, hAB⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hAB
        constructor
        · calc g * A₀ * (g * B₀)⁻¹ = (g * g⁻¹) * (A₀ * B₀⁻¹) := by simp [mul_assoc, mul_comm]
            _ = C₁ := by rw [mul_inv_cancel, one_mul, hA₀B₀]
        · calc g * A₀ * (g * B₀) * C_W⁻¹ = (g * g) * (A₀ * B₀ * C_W⁻¹) := by simp [mul_assoc, mul_left_comm, mul_comm]
            _ = 1 * C₂ := by rw [hg, hA₀B₀W]
            _ = C₂ := one_mul _
    have hinj_G2 : Set.InjOn (fun g : ClassGroup (𝓞 K) ↦ (g * A₀, g * B₀)) (G2 : Set (ClassGroup (𝓞 K))) :=
      fun _ _ _ _ h ↦ mul_right_cancel (Prod.mk.inj h).1
    rw [hFiber_eq, Finset.sum_image hinj_G2]
    let Uset : ClassGroup (𝓞 K) → Set (ℍ[ℚ, q₁, 0, q₃] × ℍ[ℚ, q₁, 0, q₃]) := fun g ↦
      IntertwineSet C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ ×ˢ
      AntiIntertwineSet C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₂
    -- CRT splitting of `GluingSetN` over `primeDiscrsOf hD_fund`.
    have hGlue_eq : ∀ g ∈ G2,
        GluingSetN C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂ =
        {pair ∈ Uset g | ∀ P ∈ primeDiscrsOf hD_fund,
          ∃ z ∈ bimodN C (eX (g * A₀)).1.1 (eX (g * B₀)).1.1,
            (embRep C hd (eX (g * A₀)).1).1 ⟨0, 1⟩ *
              (pair.1 + pair.2 * alElem C (eX (g * B₀)).1.1) = (P.natAbs : ℤ) • z} := by
      intro g _
      set x₁ := (eX (g * A₀)).1
      set x₂ := (eX (g * B₀)).1
      ext ⟨c₁, c₂⟩
      simp only [GluingSetN, Uset, Set.mem_ofPred_eq, Set.mem_prod, mem_rmul_nat_iff_exists_zsmul]
      constructor
      · rintro ⟨hc₁, hc₂, b, hb, hδb⟩
        refine ⟨⟨hc₁, hc₂⟩, fun P hP ↦ ?_⟩
        have hP_dvd : P.natAbs ∣ D.natAbs := Int.natAbs_dvd_natAbs.mpr (dvd_of_mem_primeDiscrsOf hD_fund hP)
        obtain ⟨k, hk⟩ := hP_dvd
        refine ⟨(k : ℤ) • b, (bimodN C x₁.1 x₂.1).zsmul_mem hb (k : ℤ), ?_⟩
        rw [hδb, hk, Nat.cast_mul, smul_smul]
      · rintro ⟨⟨hc₁, hc₂⟩, hall⟩
        refine ⟨hc₁, hc₂, ?_⟩
        have hW_bim : (embRep C hd x₁).1 ⟨0, 1⟩ * (c₁ + c₂ * alElem C x₂.1) ∈ bimodN C x₁.1 x₂.1 :=
          bimodN_mul_left C (delta_mem_and_props C hD_neg hd (embRep C hd x₁)).1
            ((bimodN C x₁.1 x₂.1).add_mem hc₁.1 (bimodN_mul C hc₂.1 (alElem_mem_bimodN C x₂.1)))
        have hcop_P : ∀ P ∈ primeDiscrsOf hD_fund, ∀ Q ∈ primeDiscrsOf hD_fund, P ≠ Q →
            Nat.Coprime P.natAbs Q.natAbs := fun P hP Q hQ hne ↦
          Int.isCoprime_iff_nat_coprime.mp (isCoprime_of_mem_primeDiscrsOf hD_fund hP hQ hne)
        have hprod := exists_zsmul_bimodN_finset_prod C hW_bim (primeDiscrsOf hD_fund) hcop_P hall
        rwa [primeDiscrsOf_prod hD_fund] at hprod
    -- Cardinality of `Uset g` is `u² * c(C₁, n₁) * c(C₂, n₂)`.
    have hU_card : ∀ g ∈ G2, (Uset g).Finite ∧
        (Uset g).ncard = u * u * idealClassCount C₁ n₁ * idealClassCount C₂ n₂ := by
      intro g hg
      have hg2 : g * g = 1 := (Finset.mem_filter.mp hg).2
      refine ⟨(intertwineSet_finite C hD_fund _ _ n₁).prod
        (antiIntertwineSet_finite C hD_fund _ _ n₂), ?_⟩
      rw [Set.ncard_prod]
      have h1 := card_intertwining_eq C hD_neg hD_fund hjac (g * A₀) (g * B₀) hn₁_pos
      have h2 := card_antiIntertwining_eq C hD_neg hD_fund hjac (g * A₀) (g * B₀) hn₂_pos
      have hcls1 : (g * A₀) * (g * B₀)⁻¹ = C₁ := by
        calc (g * A₀) * (g * B₀)⁻¹ = (g * g⁻¹) * (A₀ * B₀⁻¹) := by simp [mul_assoc, mul_comm]
          _ = C₁ := by rw [mul_inv_cancel, one_mul, hA₀B₀]
      have hcls2 : (g * A₀) * (g * B₀) * C_W⁻¹ = C₂ := by
        calc (g * A₀) * (g * B₀) * C_W⁻¹ = (g * g) * (A₀ * B₀ * C_W⁻¹) := by simp [mul_assoc, mul_left_comm, mul_comm]
          _ = C₂ := by rw [hg2, one_mul, hA₀B₀W]
      change (IntertwineSet C hD_fund (clKAct C hD_neg hD_fund (g * A₀) (baseEmb C hD_neg hD_fund hjac))
          (clKAct C hD_neg hD_fund (g * B₀) (baseEmb C hD_neg hD_fund hjac)) n₁).ncard *
        (AntiIntertwineSet C hD_fund (clKAct C hD_neg hD_fund (g * A₀) (baseEmb C hD_neg hD_fund hjac))
          (clKAct C hD_neg hD_fund (g * B₀) (baseEmb C hD_neg hD_fund hjac)) n₂).ncard = _
      rw [h1, h2]
      change (u * idealClassCount ((g * A₀) * (g * B₀)⁻¹) n₁) *
        (u * idealClassCount ((g * A₀) * (g * B₀) * C_W⁻¹) n₂) = _
      rw [hcls1, hcls2]; ring
    -- Build `All := Σ g : ↥G2, ↥(Uset g.1)` and sign-pattern map `sig : All → (↥S_notT → Bool)`.
    let All := Σ g : ↥G2, ↥(Uset g.1)
    have : ∀ g : ↥G2, Finite ↥(Uset g.1) := fun g ↦ (hU_card g.1 g.2).1.to_subtype
    have : Finite All := inferInstance
    let : Fintype All := Fintype.ofFinite All
    let sig : All → (↥S_notT → Bool) := fun a P ↦
      decide (∃ z ∈ bimodN C (eX (a.1.1 * A₀)).1.1 (eX (a.1.1 * B₀)).1.1,
        (embRep C hd (eX (a.1.1 * A₀)).1).1 ⟨0, 1⟩ *
          (a.2.1.1 + a.2.1.2 * alElem C (eX (a.1.1 * B₀)).1.1) = (P.1.natAbs : ℤ) • z)
    -- Every `P ∈ T` automatically divides `δ₁ * (c₁ + c₂ * α₂)` for all `a : All`.
    have hT_auto : ∀ (g : ↥G2) (pair : ℍ[ℚ, q₁, 0, q₃] × ℍ[ℚ, q₁, 0, q₃]), pair ∈ Uset g.1 →
        ∀ P ∈ T, ∃ z ∈ bimodN C (eX (g.1 * A₀)).1.1 (eX (g.1 * B₀)).1.1,
          (embRep C hd (eX (g.1 * A₀)).1).1 ⟨0, 1⟩ *
            (pair.1 + pair.2 * alElem C (eX (g.1 * B₀)).1.1) = (P.natAbs : ℤ) • z := by
      intro g ⟨c₁, c₂⟩ ⟨hc₁, hc₂⟩ P hPT
      obtain ⟨hP, hq_dvd⟩ := Finset.mem_filter.mp hPT
      obtain ⟨hq_prime, _, _, _, _, hq_ne_p⟩ := primeDiscrsOf_props p hD_neg hD_fund hχp hP
      obtain ⟨𝔭, _, h𝔭_prime, h𝔭_norm, h𝔭_sq, _, _, _⟩ := ramifiedPrimeOfDvd hD_neg hD_fund hP
      exact interior_gluing_q_dvd_n1 C hD_neg hD_fund hjac hq_prime hq_ne_p
        (primeDiscrsOf_localGluing_cases hD_neg hD_fund hχp hP)
        𝔭 h𝔭_prime h𝔭_norm h𝔭_sq (eX (g.1 * A₀)).2 (eX (g.1 * B₀)).2
        hn₁_pos hn₂_pos hc₁ hc₂ hsum hq_dvd
    -- The `sig = all true` fiber has cardinality `∑ g ∈ G2, #(GluingSetN ...)`.
    have hsum_glue_eq :
        ∑ g ∈ G2, (GluingSetN C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard =
          (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      let : ∀ g : ↥G2, Fintype ↥(Uset g.1) := fun g ↦ Fintype.ofFinite ↥(Uset g.1)
      have hfilt : (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card =
          ∑ g : ↥G2, (Finset.univ.filter (fun p : ↥(Uset g.1) ↦
            sig ⟨g, p⟩ = fun _ ↦ true)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Sigma.fst)
          (s := Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true))
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Finset.card_eq_sum_ones]
        refine Finset.card_bij (fun a ha ↦ (Finset.mem_filter.mp ha).2 ▸ a.2) ?_ ?_ ?_
        · intro a ha
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
          rcases a with ⟨g', p'⟩; dsimp only at ha2; subst ha2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha1).2⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          rcases a₁ with ⟨g₁, p₁⟩; rcases a₂ with ⟨g₂, p₂⟩
          have hg1 : g₁ = g := (Finset.mem_filter.mp ha₁).2
          have hg2 : g₂ = g := (Finset.mem_filter.mp ha₂).2
          subst hg1; subst hg2; dsimp only at heq; subst heq; rfl
        · intro p hp
          exact ⟨⟨g, p⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩, rfl⟩
      rw [hfilt, ← Finset.sum_coe_sort G2]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [hGlue_eq g.1 g.2]
      have hsub_fin : {pair ∈ Uset g.1 | ∀ P ∈ primeDiscrsOf hD_fund,
          ∃ z ∈ bimodN C (eX (g.1 * A₀)).1.1 (eX (g.1 * B₀)).1.1,
            (embRep C hd (eX (g.1 * A₀)).1).1 ⟨0, 1⟩ *
              (pair.1 + pair.2 * alElem C (eX (g.1 * B₀)).1.1) = (P.natAbs : ℤ) • z}.Finite :=
        (hU_card g.1 g.2).1.subset fun _ h ↦ h.1
      rw [← hsub_fin.coe_toFinset, Set.ncard_coe_finset]
      symm
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro p hp
        have hsig : sig ⟨g, p⟩ = fun _ ↦ true := (Finset.mem_filter.mp hp).2
        rw [Set.Finite.mem_toFinset]
        refine ⟨p.2, fun P hP ↦ ?_⟩
        by_cases hPT : P ∈ T
        · exact hT_auto g p.1 p.2 P hPT
        · have hPs : P ∈ S_notT := Finset.mem_sdiff.mpr ⟨hP, hPT⟩
          have h1 := congrFun hsig ⟨P, hPs⟩
          simp only [sig, decide_eq_true_eq] at h1
          exact h1
      · intro pair hpair
        rw [Set.Finite.mem_toFinset] at hpair
        refine ⟨⟨pair, hpair.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        funext ⟨P, hPs⟩
        simp only [sig, decide_eq_true_eq]
        exact hpair.2 P (Finset.mem_sdiff.mp hPs).1
    -- Flipping any single coordinate `P₀ ∈ S_notT` via `ramifiedTransport_props` and `interior_gluing_not_dvd_flip`.
    have hflip_le : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card ≤
          (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
      intro ⟨P₀, hP₀_sdiff⟩ σ
      have hP₀ : P₀ ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hP₀_sdiff).1
      have hP₀_notT : P₀ ∉ T := (Finset.mem_sdiff.mp hP₀_sdiff).2
      obtain ⟨hq₀_prime, ⟨k₀, hk₀1, hk₀_eq⟩, _, _, _, hq₀_ne_p⟩ :=
        primeDiscrsOf_props p hD_neg hD_fund hχp hP₀
      set q₀ := primeOfPrimeDiscr P₀
      have hq₀_ndvd : ¬ q₀ ∣ n₁ := fun h ↦ hP₀_notT (Finset.mem_filter.mpr ⟨hP₀, h⟩)
      obtain ⟨𝔭₀, _, h𝔭₀_prime, h𝔭₀_norm, h𝔭₀_sq, _, _, _⟩ := ramifiedPrimeOfDvd hD_neg hD_fund hP₀
      set g₀ := ClassGroup.mk0 𝔭₀
      have hg₀_sq : g₀ * g₀ = 1 := by
        rw [← map_mul, ClassGroup.mk0_eq_one_iff]
        exact ⟨(q₀ : 𝓞 K), h𝔭₀_sq⟩
      have hrep : ∀ x : EmbClass C hd,
          let x' := clKAct C hD_neg hD_fund g₀ x
          ∃ z ∈ bimodN C x.1 x'.1,
            qnrd z = nrdScaleN C x.1 x'.1 * (q₀ : ℚ) ∧
            (∀ α : K, (embRep C hd x).1 α * z = z * (embRep C hd x').1 α) ∧
            (∀ πK ∈ 𝔭₀.1, ∃ t ∈ bimodN C x'.1 x.1, (embRep C hd x).1 (algebraMap (𝓞 _) _ πK) = z * t) ∧
            (∀ (i₀ : Fin h) (c : ℍ[ℚ, q₁, 0, q₃]),
              (∀ w ∈ C.I i₀, w * c ∈ embIdealMulOK C x.1 (embRep C hd x).1 𝔭₀.1) →
              ∃ c' ∈ bimodN C i₀ x'.1, c * z = (q₀ : ℤ) • c') ∧
            (∀ w ∈ C.I x'.1, w * adjN C x.1 x'.1 z ∈ embIdealMulOK C x.1 (embRep C hd x).1 𝔭₀.1) :=
        fun x ↦ ramified_rep C hD_neg hD_fund hq₀_prime 𝔭₀ h𝔭₀_norm h𝔭₀_sq x
      let z_of : EmbClass C hd → ℍ[ℚ, q₁, 0, q₃] := fun x ↦ (hrep x).choose
      have hz_bim : ∀ x, z_of x ∈ bimodN C x.1 (clKAct C hD_neg hD_fund g₀ x).1 :=
        fun x ↦ (hrep x).choose_spec.1
      have hz_nrd : ∀ x, qnrd (z_of x) = nrdScaleN C x.1 (clKAct C hD_neg hD_fund g₀ x).1 * (q₀ : ℚ) :=
        fun x ↦ (hrep x).choose_spec.2.1
      have hz_comm : ∀ x α, (embRep C hd x).1 α * z_of x =
          z_of x * (embRep C hd (clKAct C hD_neg hD_fund g₀ x)).1 α :=
        fun x ↦ (hrep x).choose_spec.2.2.1
      have hz_t : ∀ x, ∀ πK ∈ 𝔭₀.1, ∃ t ∈ bimodN C (clKAct C hD_neg hD_fund g₀ x).1 x.1,
          (embRep C hd x).1 (algebraMap (𝓞 _) _ πK) = z_of x * t :=
        fun x ↦ (hrep x).choose_spec.2.2.2.1
      have hz_div : ∀ x (i₀ : Fin h) (c : ℍ[ℚ, q₁, 0, q₃]),
          (∀ w ∈ C.I i₀, w * c ∈ embIdealMulOK C x.1 (embRep C hd x).1 𝔭₀.1) →
          ∃ c' ∈ bimodN C i₀ (clKAct C hD_neg hD_fund g₀ x).1, c * z_of x = (q₀ : ℤ) • c' :=
        fun x ↦ (hrep x).choose_spec.2.2.2.2.1
      have hz_adj_in : ∀ x, ∀ w ∈ C.I (clKAct C hD_neg hD_fund g₀ x).1,
          w * adjN C x.1 (clKAct C hD_neg hD_fund g₀ x).1 (z_of x) ∈
            embIdealMulOK C x.1 (embRep C hd x).1 𝔭₀.1 :=
        fun x ↦ (hrep x).choose_spec.2.2.2.2.2
      -- Transport properties for each `a : All`.
      have hact_eq : ∀ (g : ClassGroup (𝓞 K)) (X : ClassGroup (𝓞 K)),
          clKAct C hD_neg hD_fund g₀ (eX (g * X)).1 = (eX (g₀ * g * X)).1 := fun g X ↦ by
        change clKAct C hD_neg hD_fund g₀ (clKAct C hD_neg hD_fund (g * X) _) =
          clKAct C hD_neg hD_fund (g₀ * g * X) _
        rw [← clKAct_mul]; congr 1; ac_rfl
      have hg₀_mul_G2 : ∀ g ∈ G2, g₀ * g ∈ G2 := fun g hg ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hg2 := (Finset.mem_filter.mp hg).2
          calc (g₀ * g) * (g₀ * g) = (g₀ * g₀) * (g * g) := by ac_rfl
            _ = 1 := by rw [hg₀_sq, hg2, one_mul]⟩
      let T_pair : All → ℍ[ℚ, q₁, 0, q₃] × ℍ[ℚ, q₁, 0, q₃] := fun a ↦
        let x₁ := (eX (a.1.1 * A₀)).1
        let x₂ := (eX (a.1.1 * B₀)).1
        let x₁' := clKAct C hD_neg hD_fund g₀ x₁
        let x₂' := clKAct C hD_neg hD_fund g₀ x₂
        ((q₀ : ℚ)⁻¹ • (adjN C x₁.1 x₁'.1 (z_of x₁) * a.2.1.1 * z_of x₂),
         ((q₀ : ℚ)⁻¹ • (adjN C x₁.1 x₁'.1 (z_of x₁) * (a.2.1.2 * alElem C x₂.1) * z_of x₂)) *
           qinv (alElem C x₂'.1))
      have hT_props : ∀ a : All,
          let x₁ := (eX (a.1.1 * A₀)).1
          let x₂ := (eX (a.1.1 * B₀)).1
          let x₁' := clKAct C hD_neg hD_fund g₀ x₁
          let x₂' := clKAct C hD_neg hD_fund g₀ x₂
          (T_pair a).1 ∈ IntertwineSet C hD_fund x₁' x₂' n₁ ∧
          (T_pair a).2 ∈ AntiIntertwineSet C hD_fund x₁' x₂' n₂ ∧
          (T_pair a).2 * alElem C x₂'.1 =
            (q₀ : ℚ)⁻¹ • (adjN C x₁.1 x₁'.1 (z_of x₁) * (a.2.1.2 * alElem C x₂.1) * z_of x₂) ∧
          (q₀ : ℚ)⁻¹ • (z_of x₁ * (T_pair a).1 * adjN C x₂.1 x₂'.1 (z_of x₂)) = a.2.1.1 ∧
          ((q₀ : ℚ)⁻¹ • (z_of x₁ * ((T_pair a).2 * alElem C x₂'.1) * adjN C x₂.1 x₂'.1 (z_of x₂))) *
            qinv (alElem C x₂.1) = a.2.1.2 ∧
          (∀ Q : ℕ, Nat.Coprime Q q₀ →
            ((∃ z ∈ bimodN C x₁'.1 x₂'.1, (embRep C hd x₁').1 ⟨0, 1⟩ *
                ((T_pair a).1 + (T_pair a).2 * alElem C x₂'.1) = (Q : ℤ) • z) ↔
             (∃ z ∈ bimodN C x₁.1 x₂.1, (embRep C hd x₁).1 ⟨0, 1⟩ *
                (a.2.1.1 + a.2.1.2 * alElem C x₂.1) = (Q : ℤ) • z))) := by
        intro a
        have htp := ramifiedTransport_props C hD_neg hD_fund hjac hq₀_prime 𝔭₀ h𝔭₀_prime h𝔭₀_sq
          (eX (a.1.1 * A₀)).2 (eX (a.1.1 * B₀)).2
          (hz_bim _) (hz_bim _) (hz_nrd _) (hz_nrd _) (hz_comm _) (hz_comm _)
          (hz_adj_in _) (hz_div _) a.2.2.1 a.2.2.2
        refine ⟨htp.1, htp.2.1, htp.2.2.1, htp.2.2.2.1, ?_, htp.2.2.2.2.2⟩
        rw [htp.2.2.1]; exact htp.2.2.2.2.1
      have hT_mem : ∀ a : All, T_pair a ∈ Uset (g₀ * a.1.1) := fun a ↦ by
        have htp := hT_props a
        refine ⟨?_, ?_⟩
        · rw [← hact_eq a.1.1 A₀, ← hact_eq a.1.1 B₀]; exact htp.1
        · rw [← hact_eq a.1.1 A₀, ← hact_eq a.1.1 B₀]; exact htp.2.1
      let T_map : All → All := fun a ↦ ⟨⟨g₀ * a.1.1, hg₀_mul_G2 a.1.1 a.1.2⟩, ⟨T_pair a, hT_mem a⟩⟩
      have hT_inj : Function.Injective T_map := by
        intro a₁ a₂ h
        have hg_eq : a₁.1 = a₂.1 := Subtype.ext (mul_left_cancel (congrArg (fun a : All ↦ a.1.1) h))
        rcases a₁ with ⟨g₁, p₁⟩; rcases a₂ with ⟨g₂, p₂⟩
        dsimp only at hg_eq; subst hg_eq
        have hp_eq : T_pair ⟨g₁, p₁⟩ = T_pair ⟨g₁, p₂⟩ := by
          have h2 := congrArg (fun a : All ↦ a.2.1) h
          exact h2
        have hp1 := hT_props ⟨g₁, p₁⟩
        have hp2 := hT_props ⟨g₁, p₂⟩
        have hc1_eq : p₁.1.1 = p₂.1.1 := by
          rw [← hp1.2.2.2.1, ← hp2.2.2.2.1, hp_eq]
        have hc2_eq : p₁.1.2 = p₂.1.2 := by
          rw [← hp1.2.2.2.2.1, ← hp2.2.2.2.2.1, hp_eq]
        have hp_sub : p₁ = p₂ := Subtype.ext (Prod.ext hc1_eq hc2_eq)
        subst hp_sub; rfl
      have hT_sig : ∀ a : All, sig (T_map a) = Function.update (sig a) ⟨P₀, hP₀_sdiff⟩ !(sig a ⟨P₀, hP₀_sdiff⟩) := by
        intro a
        have hx₁' := hact_eq a.1.1 A₀
        have hx₂' := hact_eq a.1.1 B₀
        funext ⟨Q, hQ_sdiff⟩
        by_cases hQP : Q = P₀
        · have hQ_eq : (⟨Q, hQ_sdiff⟩ : ↥S_notT) = ⟨P₀, hP₀_sdiff⟩ := Subtype.ext hQP
          rw [hQ_eq, Function.update_self]
          have hflip := interior_gluing_not_dvd_flip C hD_neg hD_fund hjac hq₀_prime hq₀_ne_p
            (primeDiscrsOf_localGluing_cases hD_neg hD_fund hχp hP₀)
            𝔭₀ h𝔭₀_prime h𝔭₀_sq (eX (a.1.1 * A₀)).2 (eX (a.1.1 * B₀)).2
            (hz_bim _) (hz_bim _) (hz_nrd _) (hz_nrd _) (hz_comm _) (hz_comm _)
            (hz_t _) (hz_adj_in _) (hz_div _) a.2.2.1 a.2.2.2 hsum hq₀_ndvd
          dsimp only [sig, T_map]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
          rw [← hx₁', ← hx₂']
          exact hflip
        · have hQ_ne : (⟨Q, hQ_sdiff⟩ : ↥S_notT) ≠ ⟨P₀, hP₀_sdiff⟩ := fun h ↦ hQP (congrArg Subtype.val h)
          rw [Function.update_of_ne hQ_ne]
          have hQ : Q ∈ primeDiscrsOf hD_fund := (Finset.mem_sdiff.mp hQ_sdiff).1
          have hcop_Qq₀ : Nat.Coprime Q.natAbs q₀ := by
            have hcop_PQ := Int.isCoprime_iff_nat_coprime.mp
              (isCoprime_of_mem_primeDiscrsOf hD_fund hQ hP₀ hQP)
            exact hcop_PQ.coprime_dvd_right (hk₀_eq ▸ dvd_pow_self q₀ (by omega))
          have hpres := (hT_props a).2.2.2.2.2 Q.natAbs hcop_Qq₀
          dsimp only [sig, T_map]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]
          rw [← hx₁', ← hx₂']
          exact hpres
      refine Finset.card_le_card_of_injOn T_map ?_ (fun a₁ _ a₂ _ h ↦ hT_inj h)
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [hT_sig a, ha]
    -- All sign-pattern fibers have equal cardinality.
    have hfib_eq : ∀ σ : ↥S_notT → Bool,
        (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
          (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hflip_eq : ∀ (P₀ : ↥S_notT) (σ : ↥S_notT → Bool),
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ !(σ P₀))).card := by
        intro P₀ σ
        refine le_antisymm (hflip_le P₀ σ) ?_
        have h2 := hflip_le P₀ (Function.update σ P₀ !(σ P₀))
        have hinv : Function.update (Function.update σ P₀ (Bool.not (σ P₀))) P₀
            (Bool.not (Function.update σ P₀ (Bool.not (σ P₀)) P₀)) = σ := by
          funext Q; by_cases hQ : Q = P₀
          · subst hQ; simp
          · simp [Function.update_of_ne hQ]
        have h2' : (Finset.univ.filter (fun a : All ↦ sig a = Function.update σ P₀ (Bool.not (σ P₀)))).card ≤
            (Finset.univ.filter (fun a : All ↦ sig a = Function.update (Function.update σ P₀ (Bool.not (σ P₀))) P₀
              (Bool.not (Function.update σ P₀ (Bool.not (σ P₀)) P₀)))).card := h2
        rwa [hinv] at h2'
      have hind : ∀ (s : Finset ↥S_notT) (σ : ↥S_notT → Bool),
          (∀ P, σ P = false → P ∈ s) →
          (Finset.univ.filter (fun a : All ↦ sig a = σ)).card =
            (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
        intro s
        induction s using Finset.induction with
        | empty =>
          intro σ hσ
          have htrue : σ = fun _ ↦ true := by
            funext P; cases h : σ P
            · exact absurd (hσ P h) (Finset.notMem_empty P)
            · rfl
          rw [htrue]
        | @insert P₀ s _ ih =>
          intro σ hσ
          by_cases hval : σ P₀ = true
          · refine ih σ fun P hPf ↦ ?_
            rcases Finset.mem_insert.mp (hσ P hPf) with rfl | hs
            · rw [hval] at hPf; exact absurd hPf (by decide)
            · exact hs
          · have hfalse : σ P₀ = false := Bool.eq_false_iff.mpr hval
            rw [hflip_eq P₀ σ]
            refine ih (Function.update σ P₀ !(σ P₀)) fun P hPf ↦ ?_
            by_cases hP : P = P₀
            · subst hP; simp [hfalse] at hPf
            · rw [Function.update_of_ne hP] at hPf
              exact (Finset.mem_insert.mp (hσ P hPf)).resolve_left hP
      exact fun σ ↦ hind Finset.univ σ (fun _ _ ↦ Finset.mem_univ _)
    have htotal : Fintype.card All =
        2 ^ S_notT.card * (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card := by
      have hpart : Fintype.card All =
          ∑ σ : ↥S_notT → Bool, (Finset.univ.filter (fun a : All ↦ sig a = σ)).card := by
        rw [← Finset.card_univ, ← Finset.card_biUnion]
        · congr 1; ext a; simp
        · intro σ₁ _ σ₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro a ha₁ ha₂; exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
      rw [hpart, Finset.sum_congr rfl fun σ _ ↦ hfib_eq σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, smul_eq_mul]
    have hAll_card : Fintype.card All =
        G2.card * (u * u * idealClassCount C₁ n₁ * idealClassCount C₂ n₂) := by
      let : ∀ g : ↥G2, Fintype ↥(Uset g.1) := fun g ↦ Fintype.ofFinite ↥(Uset g.1)
      have hF : Fintype.card All = ∑ g : ↥G2, Fintype.card ↥(Uset g.1) := by convert Fintype.card_sigma
      have hterm : ∀ g : ↥G2, Fintype.card ↥(Uset g.1) =
          u * u * idealClassCount C₁ n₁ * idealClassCount C₂ n₂ := by
        intro g; rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact (hU_card g.1 g.2).2
      rw [hF, Finset.sum_congr rfl fun g _ ↦ hterm g, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, smul_eq_mul]
    have h2G2 : 2 * G2.card = 2 ^ (primeDiscrsOf hD_fund).card :=
      two_mul_card_twoTorsion_eq_two_pow hD_neg hD_fund
    have hpow_split : (primeDiscrsOf hD_fund).card = T.card + S_notT.card := by
      have hsub : T ⊆ primeDiscrsOf hD_fund := Finset.filter_subset _ _
      have h := Finset.card_sdiff_add_card_eq_card hsub
      change (primeDiscrsOf hD_fund).card = T.card + (primeDiscrsOf hD_fund \ T).card
      omega
    have hglue_nat : 2 * ∑ g ∈ G2, (GluingSetN C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard =
        u * u * (2 ^ T.card * (idealClassCount C₁ n₁ * idealClassCount C₂ n₂)) := by
      have h1 : 2 ^ S_notT.card *
            (2 * ∑ g ∈ G2, (GluingSetN C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard) =
          2 ^ S_notT.card * (u * u * (2 ^ T.card * (idealClassCount C₁ n₁ * idealClassCount C₂ n₂))) := by
        calc 2 ^ S_notT.card *
              (2 * ∑ g ∈ G2, (GluingSetN C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard)
            = 2 * (2 ^ S_notT.card *
                (Finset.univ.filter (fun a : All ↦ sig a = fun _ ↦ true)).card) := by
              rw [hsum_glue_eq]; ring
          _ = 2 * Fintype.card All := by rw [← htotal]
          _ = (2 * G2.card) * (u * u * (idealClassCount C₁ n₁ * idealClassCount C₂ n₂)) := by
              rw [hAll_card]; ring
          _ = 2 ^ (T.card + S_notT.card) * (u * u * (idealClassCount C₁ n₁ * idealClassCount C₂ n₂)) := by
              rw [h2G2, hpow_split]
          _ = 2 ^ S_notT.card * (u * u * (2 ^ T.card * (idealClassCount C₁ n₁ * idealClassCount C₂ n₂))) := by
              rw [pow_add]; ring
      exact mul_left_cancel₀ (pow_ne_zero S_notT.card (by decide : 2 ≠ 0)) h1
    have hglue_c : 2 * ∑ g ∈ G2, ((GluingSetN C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard : ℂ) =
        (u : ℂ) ^ 2 * ((2 : ℂ) ^ T.card * ((idealClassCount C₁ n₁ : ℂ) * (idealClassCount C₂ n₂ : ℂ))) := by
      have hcast : ((2 * ∑ g ∈ G2, (GluingSetN C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard : ℕ) : ℂ) =
          ((u * u * (2 ^ T.card * (idealClassCount C₁ n₁ * idealClassCount C₂ n₂)) : ℕ) : ℂ) := by
        exact_mod_cast hglue_nat
      push_cast at hcast
      simpa [sq] using hcast
    calc (2 : ℂ) / (u : ℂ) ^ 2 *
          ∑ g ∈ G2, ((GluingSetN C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard : ℂ)
        = (2 * ∑ g ∈ G2, ((GluingSetN C hD_fund (eX (g * A₀)).1 (eX (g * B₀)).1 n₁ n₂).ncard : ℂ)) /
            (u : ℂ) ^ 2 := by ring
      _ = ((u : ℂ) ^ 2 * ((2 : ℂ) ^ T.card * ((idealClassCount C₁ n₁ : ℂ) * (idealClassCount C₂ n₂ : ℂ)))) /
            (u : ℂ) ^ 2 := by rw [hglue_c]
      _ = (2 : ℂ) ^ T.card * ((idealClassCount C₁ n₁ : ℂ) * (idealClassCount C₂ n₂ : ℂ)) := by
            field_simp [hu_ne]
  · rw [ite_eq_right hsq, mul_zero]
    have hempty : Fiber = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro ⟨A, B⟩ hAB
      simp only [Fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hAB
      refine hsq ⟨A, ?_⟩
      calc C₁ * C₂ * C_W = (A * B⁻¹) * (A * B * C_W⁻¹) * C_W := by rw [hAB.1, hAB.2]
        _ = A * A := by simp [mul_assoc, mul_left_comm, mul_comm]
    rw [hempty, Finset.sum_empty, mul_zero]

end InteriorSum

/-! ## Section 3: Main coefficient identity `grossPoint_heightCoeff_eq_grossTraceRHS` -/

section MainIdentity

variable {p h : ℕ} [NeZero h] (C : ClassList p q₁ q₃ h)

open Classical in
/-- Reindex the Gross-point height-form coefficient `∑ i, ∑ j, c_i c_j r2(L_ij, m) / 2`
as `(2 / u²) * ∑_{A, B ∈ Cl(K)} r2(L_{(eX A).1, (eX B).1}, m)`. -/
theorem heightCoeff_eq_sum_clK {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1) (m : ℕ) :
    let K := QuadraticAlgebra ℚ (D : ℚ) 0
    let hjac := jacobiSym_eq_neg_one_of_chiD C hD_fund hχp
    let eX := clK_equiv_EmbClassPos C hD_neg hD_fund hjac
    ((∑ i : Fin h, ∑ j : Fin h,
      ((ternSet (C.glue i i).S₁ (-D)).ncard : ℚ) / (2 * (C.w i : ℚ)) *
      (((ternSet (C.glue j j).S₁ (-D)).ncard : ℚ) / (2 * (C.w j : ℚ))) *
      (r2 (C.glue i j).L m : ℚ) / 2 : ℚ) : ℂ) =
    (2 : ℂ) / (Nat.card (𝓞 K)ˣ : ℂ) ^ 2 *
      ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
        (r2 (C.glue (eX A).1.1 (eX B).1.1).L m : ℂ) := by
  intro K hjac eX
  let hd := hD_fund.emod_four_eq_zero_or_one
  set u := Nat.card (𝓞 K)ˣ
  have hfib_card : ∀ i : Fin h,
      {e : EmbClass C hd | e ∈ EmbClassPos C hD_neg hD_fund hjac ∧ e.1 = i}.ncard =
        (Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i)).card := by
    intro i
    rw [← Nat.card_coe_set_eq, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨eX.symm ⟨e, he.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h1 : (eX (eX.symm ⟨e, he.1⟩)).1 = e := congrArg Subtype.val (eX.apply_symm_apply ⟨e, he.1⟩)
          rw [h1, he.2]⟩⟩
        invFun := fun ⟨A, hA⟩ ↦ ⟨(eX A).1, (eX A).2, (Finset.mem_filter.mp hA).2⟩
        left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
          dsimp only; exact congrArg Subtype.val (eX.apply_symm_apply ⟨e, he.1⟩))
        right_inv := fun ⟨A, _⟩ ↦ Subtype.ext (by dsimp only; exact eX.symm_apply_apply A) }
  have hc_eq : ∀ i : Fin h,
      ((ternSet (C.glue i i).S₁ (-D)).ncard : ℚ) / (2 * (C.w i : ℚ)) =
        (2 : ℚ) / (u : ℚ) * ((Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i)).card : ℚ) := by
    intro i
    rw [← classList_natCard_optEmb_eq_ncard_ternSet C i hD_neg hD_fund,
      natCard_optEmb_div_two_w C hd i hD_neg,
      card_units_toSubalgebra_eq_OK hD_neg hD_fund,
      ← two_mul_card_EmbClassPos_ord C hD_neg hD_fund hjac i, hfib_card i]
    push_cast
    ring
  simp_rw [hc_eq]
  have hfactor : ∀ i j : Fin h,
      ((2 : ℚ) / (u : ℚ) * ((Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i)).card : ℚ)) *
      ((2 : ℚ) / (u : ℚ) * ((Finset.univ.filter (fun B : ClassGroup (𝓞 K) ↦ (eX B).1.1 = j)).card : ℚ)) *
      (r2 (C.glue i j).L m : ℚ) / 2 =
      ((2 : ℚ) / (u : ℚ) ^ 2) *
        (((Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i)).card : ℚ) *
         ((Finset.univ.filter (fun B : ClassGroup (𝓞 K) ↦ (eX B).1.1 = j)).card : ℚ) *
         (r2 (C.glue i j).L m : ℚ)) := fun i j ↦ by ring
  simp_rw [hfactor, ← Finset.mul_sum]
  push_cast
  congr 1
  have hinner : ∀ i : Fin h,
      ∑ j : Fin h,
        ((Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i)).card : ℂ) *
        ((Finset.univ.filter (fun B : ClassGroup (𝓞 K) ↦ (eX B).1.1 = j)).card : ℂ) *
        (r2 (C.glue i j).L m : ℂ) =
      ∑ A ∈ Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i),
        ∑ B : ClassGroup (𝓞 K), (r2 (C.glue (eX A).1.1 (eX B).1.1).L m : ℂ) := by
    intro i
    have hB : ∑ j : Fin h,
        ((Finset.univ.filter (fun B : ClassGroup (𝓞 K) ↦ (eX B).1.1 = j)).card : ℂ) *
        (r2 (C.glue i j).L m : ℂ) =
        ∑ B : ClassGroup (𝓞 K), (r2 (C.glue i (eX B).1.1).L m : ℂ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun B : ClassGroup (𝓞 K) ↦ (eX B).1.1)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_congr rfl (fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]),
        Finset.sum_const, nsmul_eq_mul]
    calc ∑ j : Fin h,
          ((Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i)).card : ℂ) *
          ((Finset.univ.filter (fun B : ClassGroup (𝓞 K) ↦ (eX B).1.1 = j)).card : ℂ) *
          (r2 (C.glue i j).L m : ℂ)
        = ((Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i)).card : ℂ) *
            ∑ j : Fin h,
              ((Finset.univ.filter (fun B : ClassGroup (𝓞 K) ↦ (eX B).1.1 = j)).card : ℂ) *
              (r2 (C.glue i j).L m : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i)).card : ℂ) *
            ∑ B : ClassGroup (𝓞 K), (r2 (C.glue i (eX B).1.1).L m : ℂ) := by rw [hB]
      _ = ∑ _A ∈ Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i),
            ∑ B : ClassGroup (𝓞 K), (r2 (C.glue i (eX B).1.1).L m : ℂ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ A ∈ Finset.univ.filter (fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1 = i),
            ∑ B : ClassGroup (𝓞 K), (r2 (C.glue (eX A).1.1 (eX B).1.1).L m : ℂ) :=
          Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl fun i _ ↦ hinner i]
  exact Finset.sum_fiberwise_of_maps_to (g := fun A : ClassGroup (𝓞 K) ↦ (eX A).1.1)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) _

open Classical in
/-- **Uniform Gross (1987) Proposition 6.4 (coefficient form)**: for any `ClassList p q₁ q₃ h`,
any negative fundamental discriminant `D < 0` with `χ_D(p) = -1`, and any `m : ℕ`, the `m`-th
Fourier coefficient of Gross's height form at the Gross point equals `grossTraceRHS p hD_fund m`. -/
theorem grossPoint_heightCoeff_eq_grossTraceRHS {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D)
    (hχp : chiD hD_fund (p : ZMod D.natAbs) = -1) (m : ℕ) :
    ((∑ i : Fin h, ∑ j : Fin h,
      ((ternSet (C.glue i i).S₁ (-D)).ncard : ℚ) / (2 * (C.w i : ℚ)) *
      (((ternSet (C.glue j j).S₁ (-D)).ncard : ℚ) / (2 * (C.w j : ℚ))) *
      (r2 (C.glue i j).L m : ℚ) / 2 : ℚ) : ℂ) =
    grossTraceRHS p hD_fund m := by
  let : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hjac := jacobiSym_eq_neg_one_of_chiD C hD_fund hχp
  let eX := clK_equiv_EmbClassPos C hD_neg hD_fund hjac
  set u := Nat.card (𝓞 K)ˣ
  have hu_pos : 0 < u := by
    have : (Nat.card (𝓞 K)ˣ : ℕ) = if D = -3 then 6 else if D = -4 then 4 else 2 :=
      card_units_O_D hD_neg hD_fund
    dsimp only [u]; rw [this]; split_ifs <;> omega
  have hu_ne : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hu_pos.ne'
  have hcnf : (Fintype.card (ClassGroup (𝓞 K)) : ℂ) / (u : ℂ) = thetaKConstTerm hD_fund := by
    simpa [NumberField.classNumber, thetaKConstTerm, K, u] using
      classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
  rw [heightCoeff_eq_sum_clK C hD_neg hD_fund hχp m]
  change (2 : ℂ) / (u : ℂ) ^ 2 *
    ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
      (r2 (C.glue (eX A).1.1 (eX B).1.1).L m : ℂ) = grossTraceRHS p hD_fund m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- `m = 0`: `(2 / u²) * h(K)² = 2 * thetaKConstTerm²`.
    simp only [r2_glue_zero, Nat.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, grossTraceRHS, ↓reduceIte]
    rw [← hcnf]
    field_simp [hu_ne]
  · -- `m > 0`: split each `bimodN` shell into `n₂ = 0`, `n₁ = 0`, and interior `n₁ + p n₂ = m |D|`.
    have hterm : ∀ A B : ClassGroup (𝓞 K),
        (r2 (C.glue (eX A).1.1 (eX B).1.1).L m : ℂ) =
        ((IntertwineSet C hD_fund (eX A).1 (eX B).1 m).ncard : ℂ) +
        (if p ∣ m then ((AntiIntertwineSet C hD_fund (eX A).1 (eX B).1 (m / p)).ncard : ℂ) else 0) +
        ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁),
          ((GluingSetN C hD_fund (eX A).1 (eX B).1 n₁ ((m * D.natAbs - n₁) / p)).ncard : ℂ) := by
      intro A B
      rw [← bimodN_shell_ncard_eq_r2 C (eX A).1.1 (eX B).1.1 m,
        bimodN_ncard_eq_boundary_add_interior C hD_neg hD_fund hjac (eX A).2 (eX B).2 hm]
      push_cast
      split_ifs <;> simp
    have hsplit :
        (2 : ℂ) / (u : ℂ) ^ 2 *
          ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
            (r2 (C.glue (eX A).1.1 (eX B).1.1).L m : ℂ) =
        ((2 : ℂ) / (u : ℂ) ^ 2 *
          ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
            ((IntertwineSet C hD_fund (eX A).1 (eX B).1 m).ncard : ℂ)) +
        ((2 : ℂ) / (u : ℂ) ^ 2 *
          ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
            if p ∣ m then ((AntiIntertwineSet C hD_fund (eX A).1 (eX B).1 (m / p)).ncard : ℂ) else 0) +
        ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁),
          (2 : ℂ) / (u : ℂ) ^ 2 *
            ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
              ((GluingSetN C hD_fund (eX A).1 (eX B).1 n₁ ((m * D.natAbs - n₁) / p)).ncard : ℂ) := by
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [mul_add, mul_add]
      congr 1
      have hswap :
          ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
            ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁),
              ((GluingSetN C hD_fund (eX A).1 (eX B).1 n₁ ((m * D.natAbs - n₁) / p)).ncard : ℂ) =
          ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁),
            ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
              ((GluingSetN C hD_fund (eX A).1 (eX B).1 n₁ ((m * D.natAbs - n₁) / p)).ncard : ℂ) := by
        calc _ = ∑ A : ClassGroup (𝓞 K),
              ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁),
                ∑ B : ClassGroup (𝓞 K),
                  ((GluingSetN C hD_fund (eX A).1 (eX B).1 n₁ ((m * D.natAbs - n₁) / p)).ncard : ℂ) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hswap, Finset.mul_sum]
    rw [hsplit]
    -- Boundary 1 (`n₂ = 0`).
    have hb1 : (2 : ℂ) / (u : ℂ) ^ 2 *
        ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
          ((IntertwineSet C hD_fund (eX A).1 (eX B).1 m).ncard : ℂ) =
        2 * thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund m := by
      have hB : ∀ A : ClassGroup (𝓞 K),
          ∑ B : ClassGroup (𝓞 K), ((IntertwineSet C hD_fund (eX A).1 (eX B).1 m).ncard : ℂ) =
            (u : ℂ) * RankinSelbergOne.rK hD_fund m := by
        intro A
        have h1 : ∀ B : ClassGroup (𝓞 K),
            ((IntertwineSet C hD_fund (eX A).1 (eX B).1 m).ncard : ℂ) =
              (u : ℂ) * (idealClassCount (A * B⁻¹) m : ℂ) := fun B ↦ by
          have := card_intertwining_eq C hD_neg hD_fund hjac A B hm
          exact_mod_cast this
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        let eB : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
          (Equiv.inv (ClassGroup (𝓞 K))).trans (Equiv.mulLeft A)
        calc ∑ B : ClassGroup (𝓞 K), (idealClassCount (A * B⁻¹) m : ℂ)
            = ∑ C₁ : ClassGroup (𝓞 K), (idealClassCount C₁ m : ℂ) :=
              Equiv.sum_comp eB (fun C₁ ↦ (idealClassCount C₁ m : ℂ))
          _ = RankinSelbergOne.rK hD_fund m := sum_idealClassCount_eq_rK hD_neg hD_fund hm
      simp_rw [hB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hcnf]
      field_simp [hu_ne]
    -- Boundary 2 (`n₁ = 0`).
    have hb2 : (2 : ℂ) / (u : ℂ) ^ 2 *
        ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
          (if p ∣ m then ((AntiIntertwineSet C hD_fund (eX A).1 (eX B).1 (m / p)).ncard : ℂ) else 0) =
        if p ∣ m then 2 * thetaKConstTerm hD_fund * RankinSelbergOne.rK hD_fund (m / p) else 0 := by
      by_cases hpm : p ∣ m
      · simp only [hpm, ↓reduceIte]
        have hmp_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) (hp_prime C).pos
        have hB : ∀ A : ClassGroup (𝓞 K),
            ∑ B : ClassGroup (𝓞 K), ((AntiIntertwineSet C hD_fund (eX A).1 (eX B).1 (m / p)).ncard : ℂ) =
              (u : ℂ) * RankinSelbergOne.rK hD_fund (m / p) := by
          intro A
          have h1 : ∀ B : ClassGroup (𝓞 K),
              ((AntiIntertwineSet C hD_fund (eX A).1 (eX B).1 (m / p)).ncard : ℂ) =
                (u : ℂ) * (idealClassCount (A * B * (CW C hD_neg hD_fund hjac)⁻¹) (m / p) : ℂ) := fun B ↦ by
            have := card_antiIntertwining_eq C hD_neg hD_fund hjac A B hmp_pos
            exact_mod_cast this
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          let eB : ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
            (Equiv.mulLeft A).trans (Equiv.mulRight (CW C hD_neg hD_fund hjac)⁻¹)
          calc ∑ B : ClassGroup (𝓞 K), (idealClassCount (A * B * (CW C hD_neg hD_fund hjac)⁻¹) (m / p) : ℂ)
              = ∑ C₂ : ClassGroup (𝓞 K), (idealClassCount C₂ (m / p) : ℂ) :=
                Equiv.sum_comp eB (fun C₂ ↦ (idealClassCount C₂ (m / p) : ℂ))
            _ = RankinSelbergOne.rK hD_fund (m / p) := sum_idealClassCount_eq_rK hD_neg hD_fund hmp_pos
        simp_rw [hB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← hcnf]
        field_simp [hu_ne]
      · simp [hpm]
    -- Interior sum.
    have hint : ∑ n₁ ∈ (Finset.Icc 1 (m * D.natAbs - 1)).filter (fun n₁ ↦ p ∣ m * D.natAbs - n₁),
          (2 : ℂ) / (u : ℂ) ^ 2 *
            ∑ A : ClassGroup (𝓞 K), ∑ B : ClassGroup (𝓞 K),
              ((GluingSetN C hD_fund (eX A).1 (eX B).1 n₁ ((m * D.natAbs - n₁) / p)).ncard : ℂ) =
        grossTraceInterior p hD_fund m := by
      rw [grossTraceInterior_eq_sum_classPairs p hD_neg hD_fund (CW C hD_neg hD_fund hjac)
        (fun _ hP ↦ genusChar_CW_eq_chiD_neg_p C hD_neg hD_fund hχp hP) hm]
      exact Finset.sum_congr rfl fun n₁ hn₁ ↦
        interior_sum_eq_classPairs C hD_neg hD_fund hχp hm hn₁
    rw [hb1, hb2, hint]
    simp only [grossTraceRHS, hm.ne', ↓reduceIte]

end MainIdentity

end TauTrack.Corners.Embeddings
