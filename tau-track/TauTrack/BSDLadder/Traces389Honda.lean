module

public import TauTrack.BSDLadder.X0ThreeEightyNineShells
public import TauTrack.BSDLadder.HondaParametrization
public import TauTrack.BSDLadder.Newform389Rank

/-!
# Eichler–Shimura for 389a1 from the weight-20 identity, by Honda's route

**Theorem** (`traces389_of_rel389`). If the identity `Rel389` (`4h² = φ²·F·I` in `ℤ⟦q⟧`,
`X0ThreeEightyNineShells.lean`) holds, then `a_p(f) = a_p(E mod p)` at every prime `p`, for
`E = 389a1` and the theta newform `f = newform389`: that is `Traces389 newform389`.

## The argument, at an odd prime `p ≠ 389`

Over `ℤ_p` write `F = q²F₁` (`F₁(0) = 4`, a unit), `φ = 2q·h` (`h = 1 + ⋯`), and put

  `A = G/F₁ = q²x`,  `B = (θA − 2A)/h = q³(2y + 1)`.

Then `A(0) = 1`, `B(0) = −2`, `θA − 2A = h·B`, and `h_F = F·θG − G·θF = q²F₁²·h·B`, so the
identity `4h_F² = φ²F·I`, divided by `4q⁴h²F₁⁴`, is `B² = 4A³ + 4A²q² − 8Aq⁴ + q⁶`: the curve
389a1 (`b₂ = 4`, `2b₄ = −8`, `b₆ = 1`). The coefficients of `h` are `b(n + 1)` with
`b(n) = R(n)/2 = aₙ(f)`, which satisfy the Hecke relations at `p` (`R_prime_mul`,
`R_prime_mul_prime_mul`, from the Hecke eigenform `newform389`). Then
`HondaParam.frobeniusTrace_eq_of_param` gives `a_p(E mod p) = a_p(f)`; `R(p)` is even
(`even_R`), so `a_p(f)` is an integer. At `p = 2` and `p = 389` the traces are already known
(`traces389_below_62`, `traces389_at_389`).

## Main results

* `R_prime_mul`, `R_prime_mul_prime_mul`, `even_R`: the Hecke relations of `R(n) = 2aₙ(f)` over
  `ℤ` at a prime `p ≠ 389`, and `2 ∣ R(p)`.
* `sq_B_eq`: the ring identity behind the curve equation.
* `frobeniusTrace_389a1_of_odd`: **Eichler–Shimura at an odd prime `p ≠ 389`**, under `Rel389`.
* `traces389_of_rel389`: **`Rel389 → Traces389 newform389`**.

The named input `Rel389` is reduced to the finite statement `Coeffs389` in
`X0ThreeEightyNineCurve.lean` (Sturm); its witness is `coeffs389_le_20`.

## Classical links

* Eichler (1954), Shimura (1958): `a_p(f) = a_p(E)` for the curve attached to `f`; for 389a1 the
  parametrization `X₀(389) → E` of degree 40 (Zagier 1985, `[memory]`). The link reached here:
  the Eichler–Shimura congruence relation for 389a1, through Honda's theorem on formal groups
  (T. Honda, Osaka J. Math. 5 (1968), J. Math. Soc. Japan 22 (1970), `[memory]`), with the
  parametrization written by theta series of the maximal order of level 389.

Lane D of the 8 Dec 2026 push, round 5.

**Update (14 Dec 2026).** The named inputs of the 389a1 strand are theorems: `coeffs389 : Coeffs389`,
`rel389`, `traces389` and the rank clause `analyticOrderNatAt_eq_finrank_389a1` with no hypothesis are in
`BSDLadder/Coeffs389/Proof.lean` (Kronecker certificate to `q⁶⁵⁰`). The conditional statements of this file
are kept as stated; they are the steps of that proof.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.BSDLadder.Traces389Honda

open TauTrack.BSDLadder.Newform389 TauTrack.BSDLadder.X0ThreeEightyNine
open TauTrack.BSDLadder.Rank389 TauTrack.BSDLadder.HondaParam TauTrack.S51

/-! ## The Hecke relations of `R` -/

section Hecke

/-- `aₙ(f)` for the theta newform. -/
abbrev a389 (n : ℕ) : ℂ := (qExpansion 1 newform389.toCuspForm).coeff n

theorem a389_eq (n : ℕ) : 2 * a389 n = (R n : ℂ) := by
  rw [a389, qExpansion_newform389_coeff]
  ring

theorem R_zero : R 0 = 0 := by
  rw [← coeff_phiZ, coeff_zero_phiZ]

theorem a389_mul_coprime {m n : ℕ} (h : m.Coprime n) : a389 (m * n) = a389 m * a389 n := by
  have hm := newform389.toEigenform.qExpansion_coeff_mul
    newform389.toEigenform_qExpansion_coeff_one h
  simp only [Newform.toEigenform_toCuspForm] at hm
  exact hm

variable {p : ℕ} (hp : p.Prime) (h389 : p ≠ 389)
include hp

theorem a389_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : a389 (p * m) = a389 p * a389 m :=
  a389_mul_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)

include h389 in
theorem a389_prime_mul_prime_mul (m : ℕ) :
    a389 (p * (p * m)) = a389 p * a389 (p * m) - p * a389 m := by
  rcases eq_or_ne m 0 with rfl | hm
  · have h0 : a389 0 = 0 := by
      have := a389_eq 0
      rw [R_zero, Int.cast_zero] at this
      linear_combination this / 2
    simp [h0]
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hc (k : ℕ) : Nat.Coprime (p ^ k) m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm')
  rw [show p * (p * (p ^ e * m')) = p ^ (e + 2) * m' by ring,
    show p * (p ^ e * m') = p ^ (e + 1) * m' by ring, a389_mul_coprime (hc _),
    a389_mul_coprime (hc _), a389_mul_coprime (hc _), a389,
    coeff_prime_pow_add_two newform389_χ hp h389 e]
  ring

theorem R_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : 2 * R (p * m) = R p * R m := by
  have h : ((2 * R (p * m) : ℤ) : ℂ) = ((R p * R m : ℤ) : ℂ) := by
    push_cast
    rw [← a389_eq, ← a389_eq, ← a389_eq, a389_prime_mul hp hm]
    ring
  exact_mod_cast h

include h389 in
theorem R_prime_mul_prime_mul (m : ℕ) :
    2 * R (p * (p * m)) = R p * R (p * m) - 2 * p * R m := by
  have h : ((2 * R (p * (p * m)) : ℤ) : ℂ) = ((R p * R (p * m) - 2 * p * R m : ℤ) : ℂ) := by
    push_cast
    rw [← a389_eq, ← a389_eq, ← a389_eq, ← a389_eq, a389_prime_mul_prime_mul hp h389]
    ring
  exact_mod_cast h

include h389 in
/-- **`a_p(f)` is an integer**: `R(p)² = 2R(p²) + 4p` is even, so `R(p) = 2a_p` is even. -/
theorem even_R : Even (R p) := by
  have h := R_prime_mul_prime_mul hp h389 1
  simp only [mul_one, R_one] at h
  have hsq : Even (R p * R p) := ⟨R (p * p) + 2 * p, by linear_combination -h⟩
  exact (Int.even_mul.mp hsq).elim id id

end Hecke

/-! ## The ring identity -/

/-- **The curve from the weight-20 identity**: with `F = X²F₁`, `G = A F₁`, `φ = 2Xh`,
`θG = θA·F₁ + A·θF₁`, `θF = 2X²F₁ + X²θF₁` and `θA − 2A = hB`, the identity `4h_F² = φ²F·I`
is `4X⁴h²F₁⁴·(B² − (4A³ + 4A²X² − 8AX⁴ + X⁶)) = 0`. -/
theorem sq_B_eq {S : Type*} [CommRing S] {X A B h F1 tA tF1 : S}
    (hrel : 4 * (X ^ 2 * F1 * (tA * F1 + A * tF1) - A * F1 * (2 * X ^ 2 * F1 + X ^ 2 * tF1)) ^ 2 =
      (2 * X * h) ^ 2 * (X ^ 2 * F1 * (4 * (A * F1) ^ 3 + 4 * (A * F1) ^ 2 * (X ^ 2 * F1) -
        8 * (A * F1) * (X ^ 2 * F1) ^ 2 + (X ^ 2 * F1) ^ 3)))
    (hAB : tA - 2 * A = h * B) :
    4 * X ^ 4 * h ^ 2 * F1 ^ 4 * B ^ 2 =
      4 * X ^ 4 * h ^ 2 * F1 ^ 4 * (4 * A ^ 3 + 4 * A ^ 2 * X ^ 2 - 8 * A * X ^ 4 + X ^ 6) := by
  linear_combination hrel + (-4 * X ^ 4 * F1 ^ 4 * (tA - 2 * A + h * B)) * hAB

/-! ## Eichler–Shimura at an odd prime `p ≠ 389` -/

section Main

variable {p : ℕ} [hp : Fact p.Prime]

open TauTrack.BSDLadder.EichlerShimura37 in
/-- **Eichler–Shimura for 389a1 at an odd prime `p ≠ 389`**, under the weight-20 identity. -/
theorem frobeniusTrace_389a1_of_odd (hrel : Rel389) (hp2 : p ≠ 2) (h389 : p ≠ 389) :
    ((curve389a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform389.toCuspForm).coeff p := by
  set ι := Int.castRingHom ℤ_[p] with hι
  set Fp := map ι F389 with hFp
  set Gp := map ι G389 with hGp
  set φp := map ι phiZ with hφp
  set F1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 2) Fp with hF1d
  set φ1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 1) φp with hφ1d
  set h : ℤ_[p]⟦X⟧ := C half * φ1 with hhd
  set F1i := Ring.inverse F1 with hF1i
  set hi := Ring.inverse h with hhi
  set A := Gp * F1i with hA
  set B := (Szpiro.Cartier.theta A - 2 * A) * hi with hB
  clear_value Fp Gp φp F1 φ1 h F1i hi A B
  have h2 : (2 : ℤ_[p]) * half = 1 := two_mul_half hp2
  -- the low coefficients
  have hF1 : X ^ 2 * F1 = Fp := by
    ext n
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · rw [hF1d, coeff_mk, Nat.sub_add_cancel hn]
    · interval_cases n
      · rw [hFp, coeff_map, coeff_zero_F389, map_zero]
      · rw [hFp, coeff_map, coeff_one_F389, map_zero]
  have hφ1 : X * φ1 = φp := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, hφp, coeff_map, coeff_zero_phiZ, map_zero]
    · rw [coeff_succ_X_mul, hφ1d, coeff_mk]
  have F10 : constantCoeff F1 = 4 := by
    rw [hF1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hFp, coeff_map,
      coeff_two_F389, map_ofNat]
  have h0 : constantCoeff h = 1 := by
    rw [hhd, map_mul, constantCoeff_C, hφ1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      zero_add, hφp, coeff_map, coeff_one_phiZ, map_ofNat, mul_comm, h2]
  have G0 : constantCoeff Gp = 4 := by
    rw [hGp, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_G389, map_ofNat]
  have h4u : IsUnit (4 : ℤ_[p]) := by
    rw [show (4 : ℤ_[p]) = 2 * 2 by norm_num]
    exact (isUnit_two hp2).mul (isUnit_two hp2)
  have hF1u : F1 * F1i = 1 := by
    rw [hF1i]
    exact Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [F10]; exact h4u))
  have hhu : h * hi = 1 := by
    rw [hhi]
    exact Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one))
  have hGA : A * F1 = Gp := by
    rw [hA]
    linear_combination Gp * hF1u
  have hφh : φp = 2 * X * h := by
    have e : (2 : ℤ_[p]⟦X⟧) * C half = 1 := by rw [← map_ofNat C 2, ← map_mul, h2, map_one]
    rw [← hφ1, hhd]
    linear_combination (-X * φ1) * e
  have hAB : Szpiro.Cartier.theta A - 2 * A = h * B := by
    rw [hB]
    linear_combination -(Szpiro.Cartier.theta A - 2 * A) * hhu
  have hA0 : constantCoeff A = 1 := by
    have e2 := congrArg constantCoeff hF1u
    rw [map_mul, F10, map_one] at e2
    rw [hA, map_mul, G0]
    linear_combination e2
  have hB0 : constantCoeff B = -2 := by
    have hi0 : constantCoeff hi = 1 := by
      have := congrArg constantCoeff hhu
      rwa [map_mul, h0, one_mul, map_one] at this
    rw [hB, map_mul, map_sub, Szpiro.Cartier.constantCoeff_theta, map_mul, hA0, hi0, map_ofNat]
    norm_num
  -- the identity over `ℤ_p`
  have hR := congrArg (map ι) (show 4 * hint389 ^ 2 = phiZ ^ 2 * (F389 * inner389) from hrel)
  simp only [hint389, inner389, map_mul, map_pow, map_sub, map_add, map_ofNat,
    Szpiro.Cartier.map_theta, ← hFp, ← hGp, ← hφp] at hR
  rw [← hF1, ← hGA, hφh, Szpiro.Cartier.theta_mul A F1, Szpiro.Cartier.theta_mul (X ^ 2) F1,
    Szpiro.Cartier.theta_X_pow] at hR
  push_cast at hR
  have hcurve0 := sq_B_eq (X := X) (A := A) (B := B) (h := h) (F1 := F1)
    (tA := Szpiro.Cartier.theta A) (tF1 := Szpiro.Cartier.theta F1) (by linear_combination hR) hAB
  have h4 : (4 : ℤ_[p]⟦X⟧) ≠ 0 := fun h4 ↦ by
    have := congrArg constantCoeff h4
    rw [map_ofNat, map_zero] at this
    norm_num at this
  have hne : (4 : ℤ_[p]⟦X⟧) * X ^ 4 * h ^ 2 * F1 ^ 4 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero _ X_ne_zero)) ?_) ?_
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hhu
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hF1u
  have hcurve := mul_left_cancel₀ hne hcurve0
  -- the Hecke relations of `b(n) = R(n)/2`
  obtain ⟨a, ha⟩ := even_R hp.out h389
  have hRa : R p = 2 * a := by rw [ha]; ring
  set b : ℕ → ℤ_[p] := fun n ↦ half * (R n : ℤ_[p]) with hbd
  have hb (n : ℕ) : coeff n h = b (n + 1) := by
    rw [hhd, coeff_C_mul, hφ1d, coeff_mk, hφp, coeff_map, coeff_phiZ, eq_intCast]
  have hecke1 (m : ℕ) : b (p * (p * m)) = (a : ℤ_[p]) * b (p * m) - (p : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (R_prime_mul_prime_mul hp.out h389 m)
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * R (p * (p * m)) - a * half * R (p * m) +
      p * half * R m) * h2
  have hecke2 (m : ℕ) (hm : ¬ p ∣ m) : b (p * m) = (a : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (R_prime_mul hp.out hm)
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * R (p * m) - a * half * R m) * h2
  -- Honda
  have hell : (curve389a1.map (Int.castRingHom (ZMod p))).IsElliptic := by
    refine ⟨?_⟩
    rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact not_dvd_Δ_curve389a1 hp.out h389
  have : ((curve389a1.map ι).map (PadicInt.toZMod (p := p))).IsElliptic := by
    rw [map_map_toZMod]
    exact hell
  have key := frobeniusTrace_eq_of_param hp2 (curve389a1.map ι) (by rw [map_a₁]; simp)
    (by rw [map_a₃]; simp) hA0 hB0 hAB ?_ hb hecke1 hecke2
  · rw [map_map_toZMod] at key
    rw [key]
    have hc := a389_eq p
    rw [hRa] at hc
    push_cast at hc
    linear_combination -hc / 2
  · have eb2 : curve389a1.b₂ = 4 := by norm_num [b₂]
    have eb4 : curve389a1.b₄ = -4 := by norm_num [b₄]
    have eb6 : curve389a1.b₆ = 1 := by norm_num [b₆]
    rw [map_b₂, map_b₄, map_b₆, eb2, eb4, eb6, hcurve]
    simp only [map_ofNat, map_neg, map_one, map_mul]
    ring

/-- **Eichler–Shimura for 389a1 from the weight-20 identity**: `Rel389 → Traces389 newform389`
(the primes `p ≤ 61` and `p = 389` from the point counts of `Newform389Rank.lean`). -/
theorem traces389_of_rel389 (hrel : Rel389) : Traces389 newform389 := by
  intro p hp
  by_cases hp61 : p ≤ 61
  · exact traces389_below_62 p hp61
  by_cases h389 : p = 389
  · subst h389
    exact traces389_at_389
  · exact (frobeniusTrace_389a1_of_odd hrel (by omega) h389).symm

end Main

end TauTrack.BSDLadder.Traces389Honda
