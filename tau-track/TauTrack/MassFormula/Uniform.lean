module

public import TauTrack.MassFormula.LocalCountWit

/-!
# Completeness for every `p`, from the local counts at even prime powers

Uniform in `p` (no finite checks): for an order `O` with a commutator of reduced norm `p`
(`p` prime) and every `M < p`, the local count `#{K ⊇ O : [K : O] = T} ≤ σ₁⁽ᵖ⁾(√T)` (or `0` at
non-squares) at all `T ≤ M` follows from the counts at the even prime powers `T = ℓ^(2a) ≤ M`
alone (`encard_overModules_le_of_primePow`). The other `T` are reached by

* `T = 1`: `overModules_one` (`LocalCount.lean`);
* `T = ℓ^(2a+1)`: no modules, `overModules_odd` (`LocalCountFour.lean`);
* `T = AB` with `A, B > 1` coprime: `encard_overModules_mul` (`LocalCountWit.lean`) and
  `σ₁(ab) = σ₁(a) σ₁(b)` (`localBound_mul_le`).

Since `8p/π² < p`, Minkowski's bound (`Minkowski.lean`) gives `ClassList.complete_of_primePow`:
**for every prime `p` and every class list `C` of `B_{p,∞}`, the list is complete, `#Cls_L O_0 = h`
and `∑ 1/#O_R(I)^× = (p − 1)/24`, given only the local counts at `ℓ^(2a) ≤ 8p/π²`.** At
`ℓ^(2a) = ℓ², ℓ⁴, ℓ⁶` these are proved in `LocalCount.lean`, `LocalCountFour.lean` and
`LocalCountSix.lean` from finite residue data, which `Complete{p}.lean` supplies level by level.

Classical (recalled): Eichler (1955); Pizer (1980); Gross (1987, §1); Voight, *Quaternion
Algebras*, ch. 17, 25 and 42. No novelty is claimed.
-/

@[expose] public section

open Quaternion
open scoped ArithmeticFunction.sigma

namespace TauTrack.MassFormula

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.TernarySplit TauTrack.TernarySplit.QuatZ
open TauTrack.TernarySplit.General TauTrack.GrossZagier.QuaternionBrandtSystem
open TauTrack.TernarySplit.ThetaBrandt

theorem sigmaN_toNat_of_not_dvd {p m : ℕ} (h : ¬ p ∣ m) : (sigmaN p m).toNat = σ 1 m := by
  simp [sigmaN, h]

theorem localBound_one {p : ℕ} (hp : 2 ≤ p) : localBound p 1 = 1 := by
  have h := localBound_sq p 1
  rw [one_pow] at h
  rw [h, sigmaN_toNat_of_not_dvd (by rw [Nat.dvd_one]; omega)]
  simp

theorem localBound_primePow {p ℓ a : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hlt : ℓ < p) :
    localBound p (ℓ ^ (2 * a)) = σ 1 (ℓ ^ a) := by
  rw [pow_mul', localBound_sq, sigmaN_toNat_of_not_dvd]
  intro h
  have := (Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h)
  omega

/-- **`σ₁⁽ᵖ⁾(√·)` is supermultiplicative on coprime arguments below `p²`** (multiplicative, in fact,
but this direction is what the count needs). -/
theorem localBound_mul_le {p A B : ℕ} (hAB : A.Coprime B) (hA : 0 < A) (hB : 0 < B)
    (hlt : A * B < p ^ 2) : localBound p A * localBound p B ≤ localBound p (A * B) := by
  by_cases hsA : IsSquare A
  · by_cases hsB : IsSquare B
    · obtain ⟨a, rfl⟩ := hsA
      obtain ⟨b, rfl⟩ := hsB
      have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
      have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hB)
      have hab : a * b < p := by
        have : (a * b) * (a * b) < p * p := by nlinarith
        exact Nat.mul_self_lt_mul_self_iff.mp this
      have hnd : ∀ m, 0 < m → m < p → ¬ p ∣ m := fun m hm hmp ↦ Nat.not_dvd_of_pos_of_lt hm hmp
      have hcop : a.Coprime b :=
        (hAB.coprime_dvd_left (dvd_mul_left a a)).coprime_dvd_right (dvd_mul_left b b)
      have e : a * a * (b * b) = (a * b) ^ 2 := by ring
      rw [e, ← sq, ← sq, localBound_sq, localBound_sq, localBound_sq,
        sigmaN_toNat_of_not_dvd (hnd a ha (lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb) hab)),
        sigmaN_toNat_of_not_dvd (hnd b hb (lt_of_le_of_lt (Nat.le_mul_of_pos_left b ha) hab)),
        sigmaN_toNat_of_not_dvd (hnd (a * b) (Nat.mul_pos ha hb) hab),
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    · rw [localBound_of_not_isSquare hsB, mul_zero]
      exact Nat.zero_le _
  · rw [localBound_of_not_isSquare hsA, zero_mul]
    exact Nat.zero_le _

variable {c₁ c₃ : ℚ} {O : Subring ℍ[ℚ, c₁, 0, c₃]}

/-- **The local count at every `T ≤ M < p` from the counts at the even prime powers.** -/
theorem encard_overModules_le_of_primePow {p : ℕ} (hp : p.Prime) (c : Commutator O p)
    (hc₁ : c₁ < 0) (hc₃ : c₃ < 0) {q : ℕ} (Q : QuatGlue q c₁ c₃)
    (hQ : latt Q.b = O.toAddSubgroup) {M : ℕ} (hM : M < p)
    (hpp : ∀ ℓ a : ℕ, ℓ.Prime → 0 < a → ℓ ^ (2 * a) ≤ M →
      (overModules O (ℓ ^ (2 * a))).encard ≤ σ 1 (ℓ ^ a)) :
    ∀ T, 0 < T → T ≤ M → (overModules O T).encard ≤ localBound p T := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  intro hT hTM
  have hp2 := hp.two_le
  rcases Nat.lt_or_ge T 2 with hT1 | hT2
  · obtain rfl : T = 1 := by omega
    rw [localBound_one hp2]
    refine (Set.encard_le_encard overModules_one).trans ?_
    simp
  set ℓ := T.minFac with hℓdef
  have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓT : ℓ ≤ T := Nat.minFac_le hT
  have hcop : IsCoprime (p : ℤ) ℓ := by
    have := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hℓ).mpr (by omega))
    exact_mod_cast this
  set v := T.factorization ℓ with hvdef
  set B := T / ℓ ^ v with hBdef
  have hAB : ℓ ^ v * B = T := Nat.ordProj_mul_ordCompl_eq_self T ℓ
  have hv : 0 < v := hℓ.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd T)
  have hBpos : 0 < B := Nat.pos_of_ne_zero (by rintro h; rw [h, mul_zero] at hAB; omega)
  have hApos : 0 < ℓ ^ v := pow_pos hℓ.pos v
  have hA1 : 1 < ℓ ^ v := Nat.one_lt_pow hv.ne' hℓ.one_lt
  rcases Nat.lt_or_ge B 2 with hB1 | hB2
  · -- `T = ℓ^v`
    have hB : B = 1 := by omega
    rw [hB, mul_one] at hAB
    rw [← hAB]
    rcases Nat.even_or_odd' v with ⟨a, ha | ha⟩
    · rw [ha, localBound_primePow hp hℓ (by omega)]
      exact hpp ℓ a hℓ (by omega) (by rw [← ha, hAB]; exact hTM)
    · rw [ha, overModules_odd c hℓ hcop hc₁ hc₃ Q hQ a, Set.encard_empty]
      exact zero_le
  · -- `T = ℓ^v · B` with `ℓ^v, B > 1` coprime
    have hcopAB : (ℓ ^ v).Coprime B := (Nat.coprime_ordCompl hℓ (by omega)).pow_left v
    have hAlt : ℓ ^ v < T := by rw [← hAB]; exact lt_mul_of_one_lt_right hApos hB2
    have hBlt : B < T := by rw [← hAB]; exact lt_mul_of_one_lt_left hBpos hA1
    have h := encard_overModules_mul (O := O) hcopAB hApos hBpos
    rw [hAB] at h
    refine h.trans ((mul_le_mul' (ih _ hAlt hApos (by omega)) (ih _ hBlt hBpos (by omega))).trans ?_)
    rw [← Nat.cast_mul, ← hAB]
    exact_mod_cast localBound_mul_le hcopAB hApos hBpos (by
      rw [hAB]
      calc T ≤ M := hTM
        _ < p := hM
        _ ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p)

namespace ClassList

variable {p h : ℕ} [NeZero h] (C : ClassList p c₁ c₃ h)

theorem floor_lt (hp : 0 < p) : ⌊8 * (p : ℝ) / Real.pi ^ 2⌋₊ < p := by
  have hπ : (8 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  refine (Nat.floor_lt (by positivity)).mpr ?_
  rw [div_lt_iff₀ (by positivity)]
  have : (0 : ℝ) < p := by exact_mod_cast hp
  nlinarith

/-- **Completeness of the class list from the local counts at `ℓ^(2a) ≤ 8p/π²`**, for every
prime `p`. -/
theorem classOf_surjective_of_primePow (hp : p.Prime) (c : Commutator (C.O 0) p)
    (hpp : ∀ ℓ a : ℕ, ℓ.Prime → 0 < a → ((ℓ ^ (2 * a) : ℕ) : ℝ) ≤ 8 * p / Real.pi ^ 2 →
      (overModules (C.O 0) (ℓ ^ (2 * a))).encard ≤ σ 1 (ℓ ^ a)) :
    Function.Surjective C.classOf := by
  have hQ : latt (C.glue 0 0).b = (C.O 0).toAddSubgroup := C.latt_glue_diag 0
  have h0 : (0 : ℝ) ≤ 8 * p / Real.pi ^ 2 := by positivity
  refine C.classOf_surjective_minkowski fun T hT hTM ↦ ?_
  refine encard_overModules_le_of_primePow hp c C.hc₁ C.hc₃ (C.glue 0 0) hQ
    (floor_lt hp.pos) (fun ℓ a hℓ ha hle ↦ hpp ℓ a hℓ ha ?_) T hT (Nat.le_floor hTM)
  exact (Nat.le_floor_iff h0).mp hle

/-- **Eichler's mass formula and the class number for every prime `p`**, from the local counts at
`ℓ^(2a) ≤ 8p/π²` only. -/
theorem complete_of_primePow (hp : p.Prime) (c : Commutator (C.O 0) p)
    (hpp : ∀ ℓ a : ℕ, ℓ.Prime → 0 < a → ((ℓ ^ (2 * a) : ℕ) : ℝ) ≤ 8 * p / Real.pi ^ 2 →
      (overModules (C.O 0) (ℓ ^ (2 * a))).encard ≤ σ 1 (ℓ ^ a)) :
    Nat.card (LeftClass (C.O 0)) = h ∧
      ∑ᶠ c : LeftClass (C.O 0), (1 : ℚ) / c.unitCount = ((p : ℚ) - 1) / 24 :=
  haveI : NeZero p := ⟨hp.ne_zero⟩
  ⟨C.natCard_leftClass (C.classOf_surjective_of_primePow hp c hpp),
    C.mass_all (C.classOf_surjective_of_primePow hp c hpp)⟩

end ClassList

end TauTrack.MassFormula
