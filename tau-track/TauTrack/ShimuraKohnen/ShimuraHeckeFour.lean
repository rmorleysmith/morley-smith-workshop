import TauTrack.ShimuraKohnen.KohnenZagierAveraged
import TauTrack.ShimuraKohnen.LiftHecke
import TauTrack.ShimuraKohnen.PlusHeckeFour

/-!
# The Shimura lifts intertwine `T(4)` and `T₂`

For `λ ≥ 2` even, a fundamental discriminant `D > 0`, the `D`-th Shimura lift
`Φ_D : S⁺_{λ + 1/2} → S_{2λ}(SL₂(ℤ))` (`shkLinPos`) and Kohnen's operator `T(4)` (`heckeFour`):

* `heckeFourCoeff_fundamental_sq`: the coefficient of `T(4) F` at `D e²`,
  `c'(D e²) = c(D (2e)²) + [e odd] χ_D(2) 2^{λ-1} c(D e²) + [e even] 2^{2λ-1} c(D (e/2)²)`;
* `coeff_heckeT_two`: `a_m(T₂ X) = a_{2m}(X) + [2 ∣ m] 2^{k-1} a_{m/2}(X)`;
* **`heckeT_two_shkLinPos`**: `T₂ (Φ_D H) = Φ_D (T(4) H)`; the divisor-pair step is the corpus's
  `conv_heckeStep` (`LiftHecke.lean`), written there for the `D = −4` lift of the odd-`λ` side;
* `heckeT_two_shkLinPos_of_eigen`: a `T(4)`-eigenform is sent by every `Φ_D` to a
  `T₂`-eigenvector with the same eigenvalue.
* `heckeFour_eq_smul_of_lift`: conversely, if one lift is injective and sends `H` to a multiple
  of a `T₂`-eigenvector of eigenvalue `a`, then `T(4) H = a H`;
* `kohnen_relation_of_eigen`: Kohnen's relation at every fundamental `D > 0` for a
  `T(4)`-eigenform.

No hypotheses.
-/

open Complex Filter Topology ModularForm
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

namespace TauTrack.ShimuraKohnen.PlusHeckeFour

open TauCeti HeckeRing.GL2
open TauCeti.Multiquadratic
open TauTrack.ShimuraKohnen.PosPlusSpace TauTrack.ShimuraKohnen.PoincarePos
open TauTrack.ShimuraKohnen.TwistPosAllD TauTrack.ShimuraKohnen.AdjointPosAllD
open TauTrack.ShimuraKohnen.Averaged

/-! ### The coefficient of `T(4) F` at `D e²` -/

private theorem sq_mod_eight_of_odd {e : ℕ} (he : e % 2 = 1) : e ^ 2 % 8 = 1 := by
  have h8 : e % 8 = 1 ∨ e % 8 = 3 ∨ e % 8 = 5 ∨ e % 8 = 7 := by omega
  rw [Nat.pow_mod]
  rcases h8 with h | h | h | h <;> rw [h]

theorem heckeFourCoeff_fundamental_sq {lam : ℕ} (F : PosPlusCuspForm lam) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D) (e : ℕ) :
    heckeFourCoeff lam F.coeff (D.natAbs * e ^ 2) =
      F.coeff (D.natAbs * (2 * e) ^ 2) +
        (if e % 2 = 1 then
          ((fundamentalDiscriminantChar D hD (2 : ZMod D.natAbs) : ℤ) : ℂ) * (2 ^ lam / 2) *
            F.coeff (D.natAbs * e ^ 2) else 0) +
        (if e % 2 = 0 then 2 ^ (2 * lam) / 2 * F.coeff (D.natAbs * (e / 2) ^ 2) else 0) := by
  have hchi := fundamentalDiscriminantChar_two hD
  rw [ZMod.χ₈_int_eq_if_mod_eight] at hchi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hDpos.le
  simp only [Int.natAbs_natCast] at hchi ⊢
  rw [hchi]
  have h4N : n * (2 * e) ^ 2 = 4 * (n * e ^ 2) := by ring
  rw [h4N]
  rcases Nat.mod_two_eq_zero_or_one e with he | he
  · -- `e` even
    obtain ⟨b, rfl⟩ : ∃ b, e = 2 * b := ⟨e / 2, by omega⟩
    have h1 : ¬ (2 * b) % 2 = 1 := by omega
    have hb : 2 * b / 2 = b := by omega
    have hN : n * (2 * b) ^ 2 = 4 * (n * b ^ 2) := by ring
    rw [ite_eq_right h1, ite_eq_left he, hb, hN, heckeFourCoeff_four_mul]
    ring
  · -- `e` odd
    have h0 : ¬ e % 2 = 0 := by omega
    have he8 := sq_mod_eight_of_odd he
    rw [ite_eq_left he, ite_eq_right h0, add_zero]
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨h1, -⟩ | ⟨h04, -, h23⟩
    · -- `D ≡ 1 (mod 4)`
      have hN8 : (n * e ^ 2) % 8 = n % 8 := by
        rw [Nat.mul_mod, he8, mul_one, Nat.mod_mod]
      obtain ⟨m, hm⟩ : ∃ m, n * e ^ 2 = 4 * m + 1 := ⟨n * e ^ 2 / 4, by omega⟩
      rw [hm, heckeFourCoeff_four_mul_add_one]
      have h2 : ¬ ((n : ℕ) : ℤ) % 2 = 0 := by omega
      rw [ite_eq_right h2]
      rcases Nat.even_or_odd m with hme | hmo
      · have h8 : ((n : ℕ) : ℤ) % 8 = 1 ∨ ((n : ℕ) : ℤ) % 8 = 7 := by
          obtain ⟨r, rfl⟩ := hme; omega
        rw [ite_eq_left h8, hme.neg_one_pow]
        push_cast
        ring
      · have h8 : ¬ (((n : ℕ) : ℤ) % 8 = 1 ∨ ((n : ℕ) : ℤ) % 8 = 7) := by
          obtain ⟨r, rfl⟩ := hmo; omega
        rw [ite_eq_right h8, hmo.neg_one_pow]
        push_cast
        ring
    · -- `D = 4 m'`, `m' ≡ 2, 3 (mod 4)`
      obtain ⟨m', rfl⟩ : ∃ m', n = 4 * m' := ⟨n / 4, by omega⟩
      have h2 : ((4 * m' : ℕ) : ℤ) % 2 = 0 := by omega
      have hN : 4 * m' * e ^ 2 = 4 * (m' * e ^ 2) := by ring
      rw [ite_eq_left h2, hN, heckeFourCoeff_four_mul]
      have hmod : (m' * e ^ 2) % 4 = m' % 4 := by
        have he4 : e ^ 2 % 4 = 1 := by omega
        rw [Nat.mul_mod, he4, mul_one, Nat.mod_mod]
      have hc : F.coeff (m' * e ^ 2) = 0 := by
        by_contra hc
        rcases F.coeff_plus _ hc with h | h <;> omega
      rw [hc]
      push_cast
      ring

/-! ### The coefficients of `T₂ X` -/

theorem coeff_heckeT_two {k : ℕ} (hk : 1 ≤ k) (X : CuspForm 𝒮ℒ ((k : ℕ) : ℤ)) (m : ℕ) :
    (qExpansion 1 (heckeTCuspLevelOne ((k : ℕ) : ℤ) 2 X)).coeff m =
      (qExpansion 1 X).coeff (2 * m) +
        (if m % 2 = 0 then 2 ^ (k - 1) * (qExpansion 1 X).coeff (m / 2) else 0) := by
  have h := qExpansion_coeff_heckeTCuspLevelOne ((k : ℕ) : ℤ) 2 X m
  have hk' : ((k : ℕ) : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
    have hg : (2 * j).gcd 2 = 2 := by
      rw [Nat.gcd_comm]
      exact Nat.gcd_eq_left (dvd_mul_right 2 j)
    have hd : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hg, hd, Finset.sum_pair (by decide), hk'] at h
    have e1 : 2 * j * 2 / 1 ^ 2 = 2 * (2 * j) := by rw [one_pow, Nat.div_one]; ring
    have e2 : 2 * j * 2 / 2 ^ 2 = j := by
      rw [show 2 * j * 2 = j * 2 ^ 2 by ring]
      exact Nat.mul_div_cancel _ (by norm_num)
    have e3 : 2 * j / 2 = j := by omega
    rw [e1, e2, zpow_natCast, zpow_natCast] at h
    push_cast at h
    rw [one_pow, one_mul] at h
    rw [h, ite_eq_left hm, e3]
  · have h0 : ¬ m % 2 = 0 := by omega
    have hg : m.gcd 2 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec]
      simp [hm]
    rw [hg, Nat.divisors_one, Finset.sum_singleton] at h
    rw [h, ite_eq_right h0, add_zero]
    simp [mul_comm]

/-! ### The intertwining relation -/

theorem liftCoeffPos_natCast {lam : ℕ} {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (H : PosPlusCuspForm lam) (m : ℕ) :
    liftCoeffPos D hD H (m : ℤ) =
      liftCDPos D.natAbs lam * ∑ x ∈ m.divisorsAntidiagonal,
        (fundamentalDiscriminantChar D hD (x.1 : ZMod D.natAbs) : ℂ) * (x.1 : ℂ) ^ (lam - 1) *
          H.coeff (D.natAbs * x.2 ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [liftCoeffPos]
  · have h : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    unfold liftCoeffPos
    rw [ite_eq_left h, Int.toNat_natCast]

/-- **The Shimura lifts intertwine `T(4)` and `T₂`**: `T₂ (Φ_D H) = Φ_D (T(4) H)` for every
fundamental discriminant `D > 0` and every form `H` of the plus space of weight `λ + 1/2`,
`λ ≥ 2` even. -/
theorem heckeT_two_shkLinPos {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (hlam : 2 ≤ lam) (he : Even lam) (H : PosPlusCuspForm lam) :
    heckeTCuspLevelOne ((2 * lam : ℕ) : ℤ) 2 (shkLinPos hD hDpos hlam he H) =
      shkLinPos hD hDpos hlam he (heckeFour he H) := by
  apply CuspForm.qExpansion_injective one_pos one_mem_strictPeriods_SL
  ext m
  simp only
  rw [coeff_heckeT_two (by omega), coeff_shkLinPos, coeff_shkLinPos, coeff_shkLinPos,
    liftCoeffPos_natCast, liftCoeffPos_natCast, liftCoeffPos_natCast]
  set C := liftCDPos D.natAbs lam
  set chi : ℕ → ℂ := fun d ↦ (fundamentalDiscriminantChar D hD (d : ZMod D.natAbs) : ℂ)
  have hp1 : (2 : ℂ) ^ (lam - 1) = 2 ^ lam / 2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hp2 : (2 : ℂ) ^ (2 * lam - 1) = 2 ^ (2 * lam) / 2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hchi2 : ∀ d : ℕ, chi (2 * d) = chi 2 * chi d := fun d ↦ by
    simp only [chi]
    push_cast
    rw [map_mul]
    push_cast
    rfl
  have hc2 : chi 2 = ((fundamentalDiscriminantChar D hD (2 : ZMod D.natAbs) : ℤ) : ℂ) := by
    simp only [chi]
    push_cast
    rfl
  have key := conv_heckeStep Nat.prime_two (tw := fun d ↦ chi d * (d : ℂ) ^ (lam - 1))
    (fun d ↦ by
      rw [hchi2]
      push_cast
      ring)
    (fun e ↦ H.coeff (D.natAbs * e ^ 2)) (2 ^ (2 * lam) / 2) m
  beta_reduce at key
  have hR : ∑ x ∈ m.divisorsAntidiagonal, chi x.1 * (x.1 : ℂ) ^ (lam - 1) *
        (heckeFour he H).coeff (D.natAbs * x.2 ^ 2) =
      ∑ x ∈ m.divisorsAntidiagonal, chi x.1 * (x.1 : ℂ) ^ (lam - 1) *
        (H.coeff (D.natAbs * (2 * x.2) ^ 2) +
          (if 2 ∣ x.2 then 0
            else chi 2 * ((2 : ℕ) : ℂ) ^ (lam - 1) * H.coeff (D.natAbs * x.2 ^ 2)) +
          (if 2 ∣ x.2 then 2 ^ (2 * lam) / 2 * H.coeff (D.natAbs * (x.2 / 2) ^ 2) else 0)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [heckeFour_coeff, heckeFourCoeff_fundamental_sq H hD hDpos x.2, hc2]
    push_cast
    rw [hp1]
    rcases Nat.mod_two_eq_zero_or_one x.2 with h | h
    · have hd : 2 ∣ x.2 := Nat.dvd_of_mod_eq_zero h
      have h1 : ¬ x.2 % 2 = 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h, ite_eq_left hd, ite_eq_left hd]
    · have hd : ¬ 2 ∣ x.2 := fun hd ↦ by have := Nat.mod_eq_zero_of_dvd hd; omega
      have h0 : ¬ x.2 % 2 = 0 := by omega
      rw [ite_eq_left h, ite_eq_right h0, ite_eq_right hd, ite_eq_right hd]
  rw [hR, key, hp2]
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have hd : 2 ∣ m := Nat.dvd_of_mod_eq_zero h
    rw [ite_eq_left h, ite_eq_left hd]
    ring
  · have hd : ¬ 2 ∣ m := fun hd ↦ by have := Nat.mod_eq_zero_of_dvd hd; omega
    have h0 : ¬ m % 2 = 0 := by omega
    rw [ite_eq_right h0, ite_eq_right hd]
    ring

/-- A `T(4)`-eigenform of the plus space is sent by every Shimura lift `Φ_D` to a
`T₂`-eigenvector with the same eigenvalue. -/
theorem heckeT_two_shkLinPos_of_eigen {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (hlam : 2 ≤ lam) (he : Even lam) {H : PosPlusCuspForm lam} {a : ℂ}
    (hH : heckeFour he H = a • H) :
    heckeTCuspLevelOne ((2 * lam : ℕ) : ℤ) 2 (shkLinPos hD hDpos hlam he H) =
      a • shkLinPos hD hDpos hlam he H := by
  rw [heckeT_two_shkLinPos, hH, map_smul]

/-- **Eigenforms of `T(4)` from an injective lift.**  If a Shimura lift `Φ_D` is injective and
sends `H` to a multiple of a `T₂`-eigenvector of eigenvalue `a`, then `T(4) H = a H`. -/
theorem heckeFour_eq_smul_of_lift {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (hlam : 2 ≤ lam) (he : Even lam) {H : PosPlusCuspForm lam}
    {f : CuspForm 𝒮ℒ ((2 * lam : ℕ) : ℤ)} {a c : ℂ}
    (hinj : Function.Injective (shkLinPos hD hDpos hlam he))
    (hf : heckeTCuspLevelOne ((2 * lam : ℕ) : ℤ) 2 f = a • f)
    (hH : shkLinPos hD hDpos hlam he H = c • f) : heckeFour he H = a • H := by
  apply hinj
  rw [← heckeT_two_shkLinPos, hH, map_smul, map_smul, hf, hH, smul_comm]

/-- **Kohnen's relation for a `T(4)`-eigenform**: if `T(4) H = a H`, then
`c_H(4D) + χ_D(2) 2^{λ-1} c_H(D) = a c_H(D)` at every fundamental discriminant `D > 0`. -/
theorem kohnen_relation_of_eigen {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDpos : 0 < D)
    {lam : ℕ} (he : Even lam) {H : PosPlusCuspForm lam} {a : ℂ}
    (hH : heckeFour he H = a • H) :
    H.coeff (4 * D.natAbs) +
        ((fundamentalDiscriminantChar D hD (2 : ZMod D.natAbs) : ℤ) : ℂ) * (2 ^ lam / 2) *
          H.coeff D.natAbs = a * H.coeff D.natAbs := by
  have h := heckeFour_coeff_fundamental he H hD hDpos
  rw [hH, PosPlusCuspForm.smul_coeff] at h
  exact h.symm

end TauTrack.ShimuraKohnen.PlusHeckeFour
