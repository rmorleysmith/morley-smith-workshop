module

public import TauTrack.BSDLadder.X0FortyThreeCurve
public import TauTrack.BSDLadder.Curve43a1
public import TauTrack.BSDLadder.HondaParametrization
public import TauTrack.BSDLadder.EichlerShimura37

/-!
# Eichler–Shimura and modularity for 43a1, by Honda's route

**Theorem** (`traces43`, `modularity_E43Q`). For `E = 43a1 : y² + y = x³ + x²` and the theta
newform `f₄₃ = (θ_2 − θ_3)/2 = newform43`: `a_p(f₄₃)` is the trace of Frobenius of `E mod p` at
every prime `p`, and `aₙ(f₄₃) = aₙ(E)` for every `n`.

## The argument, at an odd prime `p ≠ 43`

The weight-20 identity `4h_F² = φ²·F·(4G³ + 4G²F + F³)` holds in `ℤ⟦q⟧` (`rel43`,
`X0FortyThreeCurve.lean`, by Sturm's bound). Over `ℤ_p` write `F = q²F₁` (`F₁(0) = 4`, a unit),
`φ = 2q·h` (`h = 1 + ⋯`), and put

  `A = G/F₁ = q²x`,  `B = (θA − 2A)/h = q³(2y + 1)`.

Then `A(0) = 1`, `B(0) = −2`, `θA − 2A = h·B`, and `h_F = F·θG − G·θF = q²F₁²·h·B`, so the
identity, divided by `4q⁴h²F₁⁴`, is `B² = 4A³ + 4A²q² + q⁶`: the curve 43a1 (`b₂ = 4`,
`2b₄ = 0`, `b₆ = 1`). The coefficients of `h` are `b(n + 1)` with `b(n) = aₙ(f₄₃)`, which satisfy
the Hecke relations at `p` (from the Hecke eigenform `newform43`). Then
`HondaParam.frobeniusTrace_eq_of_param` gives `a_p(E mod p) = a_p(f₄₃)`. At `p = 2` and `p = 43`
the traces are point counts (`Curve43a1.lean`).

## Main results

* `R43_prime_mul`, `R43_prime_mul_prime_mul`, `even_R43`: the Hecke relations of
  `R(n) = 2aₙ(f₄₃) = r_2(2n) − r_3(2n)` over `ℤ` at a prime `p ≠ 43`, and `2 ∣ R(p)`.
* `sq_B_eq`: the ring identity behind the curve equation.
* `frobeniusTrace_43a1_of_odd`: **Eichler–Shimura at an odd prime `p ≠ 43`**.
* `traces43`: **`Traces43`**, and `frobeniusTrace_curve43a1_eq` at every prime (43 included).
* `modularity_E43Q`: **modularity of 43a1**: `aₙ(E) = aₙ(f₄₃)` for all `n`.
* `LFunction_E43Q_eq_halfDiff`: `aₙ(E) = (r_2(2n) − r_3(2n))/2`, representation numbers of the
  two quaternary lattices.
* `exists_isContinuationOn_univ_E43Q`: `L(E, s)` has a continuation to `ℂ`.

No named inputs.

## Classical links

* Eichler (1954), Shimura (1958): `a_p(f) = a_p(E)` for the curve attached to `f`; the
  parametrization `X₀(43) → E` (Mazur–Swinnerton-Dyer 1974, `[memory]`). The link reached here:
  the Eichler–Shimura congruence relation for 43a1 through Honda's theorem on formal groups
  (T. Honda, Osaka J. Math. 5 (1968), J. Math. Soc. Japan 22 (1970), `[memory]`), with the
  parametrization written by theta series of the maximal order of level 43.

Templates: `EichlerShimura37.lean`, `Traces389Honda.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.BSDLadder.Traces43Honda

open TauTrack.BSDLadder.Newform43 TauTrack.BSDLadder.X0FortyThree TauTrack.BSDLadder.Curve43
  TauTrack.BSDLadder.HondaParam

/-! ## The Hecke relations of `R` -/

section Hecke

/-- `R(n) = r_2(2n) − r_3(2n) = 2aₙ(f₄₃)`, the coefficients of `φ`. -/
def R43 (n : ℕ) : ℤ := coeff n phiZ43

theorem a43c_eq (n : ℕ) : 2 * a43c n = (R43 n : ℂ) := (coeff_phiZ43_eq n).symm

theorem R43_one : R43 1 = 2 := coeff_one_phiZ43

variable {p : ℕ} (hp : p.Prime) (h43 : p ≠ 43)
include hp

theorem a43c_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : a43c (p * m) = a43c p * a43c m :=
  a43c_mul_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)

include h43 in
theorem a43c_prime_mul_prime_mul (m : ℕ) :
    a43c (p * (p * m)) = a43c p * a43c (p * m) - p * a43c m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [a43c_zero]
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hc (k : ℕ) : Nat.Coprime (p ^ k) m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm')
  rw [show p * (p * (p ^ e * m')) = p ^ (e + 2) * m' by ring,
    show p * (p ^ e * m') = p ^ (e + 1) * m' by ring, a43c_mul_coprime (hc _),
    a43c_mul_coprime (hc _), a43c_mul_coprime (hc _), coeff_prime_pow_add_two hp h43 e]
  ring

theorem R43_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : 2 * R43 (p * m) = R43 p * R43 m := by
  have h : ((2 * R43 (p * m) : ℤ) : ℂ) = ((R43 p * R43 m : ℤ) : ℂ) := by
    push_cast
    rw [← a43c_eq, ← a43c_eq, ← a43c_eq, a43c_prime_mul hp hm]
    ring
  exact_mod_cast h

include h43 in
theorem R43_prime_mul_prime_mul (m : ℕ) :
    2 * R43 (p * (p * m)) = R43 p * R43 (p * m) - 2 * p * R43 m := by
  have h : ((2 * R43 (p * (p * m)) : ℤ) : ℂ) =
      ((R43 p * R43 (p * m) - 2 * p * R43 m : ℤ) : ℂ) := by
    push_cast
    rw [← a43c_eq, ← a43c_eq, ← a43c_eq, ← a43c_eq, a43c_prime_mul_prime_mul hp h43]
    ring
  exact_mod_cast h

include h43 in
/-- **`a_p(f₄₃)` is an integer**: `R(p)² = 2R(p²) + 4p` is even, so `R(p) = 2a_p` is even. -/
theorem even_R43 : Even (R43 p) := by
  have h := R43_prime_mul_prime_mul hp h43 1
  simp only [mul_one, R43_one] at h
  have hsq : Even (R43 p * R43 p) := ⟨R43 (p * p) + 2 * p, by linear_combination -h⟩
  exact (Int.even_mul.mp hsq).elim id id

end Hecke

/-! ## The ring identity -/

/-- **The curve from the weight-20 identity**: with `F = X²F₁`, `G = A F₁`, `φ = 2Xh`,
`θG = θA·F₁ + A·θF₁`, `θF = 2X²F₁ + X²θF₁` and `θA − 2A = hB`, the identity `4h_F² = φ²F·I`
is `4X⁴h²F₁⁴·(B² − (4A³ + 4A²X² + X⁶)) = 0`. -/
theorem sq_B_eq {S : Type*} [CommRing S] {X A B h F1 tA tF1 : S}
    (hrel : 4 * (X ^ 2 * F1 * (tA * F1 + A * tF1) - A * F1 * (2 * X ^ 2 * F1 + X ^ 2 * tF1)) ^ 2 =
      (2 * X * h) ^ 2 * (X ^ 2 * F1 * (4 * (A * F1) ^ 3 + 4 * (A * F1) ^ 2 * (X ^ 2 * F1) +
        (X ^ 2 * F1) ^ 3)))
    (hAB : tA - 2 * A = h * B) :
    4 * X ^ 4 * h ^ 2 * F1 ^ 4 * B ^ 2 =
      4 * X ^ 4 * h ^ 2 * F1 ^ 4 * (4 * A ^ 3 + 4 * A ^ 2 * X ^ 2 + X ^ 6) := by
  linear_combination hrel + (-4 * X ^ 4 * F1 ^ 4 * (tA - 2 * A + h * B)) * hAB

/-! ## Eichler–Shimura at an odd prime `p ≠ 43` -/

section Main

variable {p : ℕ} [hp : Fact p.Prime]

open TauTrack.BSDLadder.EichlerShimura37 in
/-- **Eichler–Shimura for 43a1 at an odd prime `p ≠ 43`**: the trace of Frobenius of
`y² + y = x³ + x²` over `𝔽_p` is `a_p(f₄₃)`. -/
theorem frobeniusTrace_43a1_of_odd (hp2 : p ≠ 2) (h43 : p ≠ 43) :
    ((curve43a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform43.toCuspForm).coeff p := by
  set ι := Int.castRingHom ℤ_[p] with hι
  set Fp := map ι F43 with hFp
  set Gp := map ι G43 with hGp
  set φp := map ι phiZ43 with hφp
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
      · rw [hFp, coeff_map, coeff_zero_F43, map_zero]
      · rw [hFp, coeff_map, coeff_one_F43, map_zero]
  have hφ1 : X * φ1 = φp := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, hφp, coeff_map, coeff_zero_phiZ43, map_zero]
    · rw [coeff_succ_X_mul, hφ1d, coeff_mk]
  have F10 : constantCoeff F1 = 4 := by
    rw [hF1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hFp, coeff_map,
      coeff_two_F43, map_ofNat]
  have h0 : constantCoeff h = 1 := by
    rw [hhd, map_mul, constantCoeff_C, hφ1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      zero_add, hφp, coeff_map, coeff_one_phiZ43, map_ofNat, mul_comm, h2]
  have G0 : constantCoeff Gp = 4 := by
    rw [hGp, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_G43, map_ofNat]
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
  have hR := congrArg (map ι) (show 4 * hint43 ^ 2 = phiZ43 ^ 2 * (F43 * inner43) from rel43)
  simp only [hint43, inner43, map_mul, map_pow, map_sub, map_add, map_ofNat,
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
  obtain ⟨a, ha⟩ := even_R43 hp.out h43
  have hRa : R43 p = 2 * a := by rw [ha]; ring
  set b : ℕ → ℤ_[p] := fun n ↦ half * (R43 n : ℤ_[p]) with hbd
  have hb (n : ℕ) : coeff n h = b (n + 1) := by
    rw [hhd, coeff_C_mul, hφ1d, coeff_mk, hφp, coeff_map, eq_intCast]
    rfl
  have hecke1 (m : ℕ) : b (p * (p * m)) = (a : ℤ_[p]) * b (p * m) - (p : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (R43_prime_mul_prime_mul hp.out h43 m)
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * R43 (p * (p * m)) - a * half * R43 (p * m) +
      p * half * R43 m) * h2
  have hecke2 (m : ℕ) (hm : ¬ p ∣ m) : b (p * m) = (a : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (R43_prime_mul hp.out hm)
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * R43 (p * m) - a * half * R43 m) * h2
  -- Honda
  have hell : (curve43a1.map (Int.castRingHom (ZMod p))).IsElliptic := by
    refine ⟨?_⟩
    rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact not_dvd_Δ_curve43a1 hp.out h43
  have : ((curve43a1.map ι).map (PadicInt.toZMod (p := p))).IsElliptic := by
    rw [map_map_toZMod]
    exact hell
  have key := frobeniusTrace_eq_of_param hp2 (curve43a1.map ι) (by rw [map_a₁]; simp)
    (by rw [map_a₃]; simp) hA0 hB0 hAB ?_ hb hecke1 hecke2
  · rw [map_map_toZMod] at key
    rw [key]
    have hc := a43c_eq p
    rw [hRa] at hc
    push_cast at hc
    change _ = a43c p
    linear_combination -hc / 2
  · have eb2 : curve43a1.b₂ = 4 := by norm_num [b₂]
    have eb4 : curve43a1.b₄ = 0 := by norm_num [b₄]
    have eb6 : curve43a1.b₆ = 1 := by norm_num [b₆]
    rw [map_b₂, map_b₄, map_b₆, eb2, eb4, eb6, hcurve]
    simp only [map_ofNat, map_zero, map_one, mul_zero, zero_mul]
    ring

/-- **Eichler–Shimura for 43a1** (Eichler 1954, Shimura 1958): `a_p(E) = a_p(f₄₃)` at every prime
`p ≠ 43`, for `f₄₃ = (θ_2 − θ_3)/2`. -/
theorem traces43 : Traces43 := by
  intro p hp h43
  rcases eq_or_ne p 2 with rfl | hp2
  · exact traces43_two
  · exact frobeniusTrace_43a1_of_odd hp2 h43

/-- **The trace of Frobenius of 43a1 at every prime** (the prime 43 included) is `a_p(f₄₃)`. -/
theorem frobeniusTrace_curve43a1_eq (p : ℕ) [Fact p.Prime] :
    ((curve43a1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 newform43.toCuspForm).coeff p := by
  by_cases h43 : p = 43
  · subst h43
    rw [frobeniusTrace_curve43a1_43, qExpansion_newform43_coeff_43]
    norm_num
  · exact traces43 p h43

/-- **Modularity of 43a1**: `L(E, s) = L(f₄₃, s)` coefficient by coefficient, for
`E : y² + y = x³ + x²` and `f₄₃ = (θ_2 − θ_3)/2`. -/
theorem modularity_E43Q (n : ℕ) :
    (E43Q.LFunction n : ℂ) = (qExpansion 1 newform43.toCuspForm).coeff n :=
  (coeff_eq_LFunction_of_traces traces43 n).symm

open TauTrack.GrossZagier.PrimeLevelDuality.Level43 in
/-- **The coefficients of `L(43a1, s)` by representation numbers**:
`aₙ(E) = (r_2(2n) − r_3(2n))/2` for the quaternary lattices `I_2⁻¹ I_2` and `I_2⁻¹ I_3` of
level 43. -/
theorem LFunction_E43Q_eq_halfDiff (n : ℕ) :
    2 * E43Q.LFunction n = (g_2_2.lattice.representationNumber (2 * n) : ℤ) -
      g_2_3.lattice.representationNumber (2 * n) := by
  have h := modularity_E43Q n
  rw [qExpansion_newform43_coeff] at h
  have h' : ((2 * E43Q.LFunction n : ℤ) : ℂ) =
      (((g_2_2.lattice.representationNumber (2 * n) : ℤ) -
        g_2_3.lattice.representationNumber (2 * n) : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * h
  exact_mod_cast h'

/-- **`L(E, s)` for 43a1 has a continuation to all of `ℂ`**: its coefficients are those of
`f₄₃` (`modularity_E43Q`), whose series has an entire extension (TauCeti
`CuspForm.hasEntireExtension_qExpansion_coeff`). -/
theorem exists_isContinuationOn_univ_E43Q :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E43Q.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff cusp43
  rw [show ((CongruenceSubgroup.Gamma0 43).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    ).strictWidthInfty = 1 from CongruenceSubgroup.strictWidthInfty_Gamma0 43] at h
  have ha : (fun n ↦ (qExpansion 1 cusp43).coeff n) = ((↑) ∘ E43Q.LFunction : ℕ → ℂ) := by
    funext n
    rw [Function.comp_apply, modularity_E43Q n, coe_newform43]
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

end Main

end TauTrack.BSDLadder.Traces43Honda
