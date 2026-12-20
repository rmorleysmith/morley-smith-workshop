module

public import TauTrack.BSDLadder.X0ThirtySevenBCurve
public import TauTrack.BSDLadder.HondaParametrization
public import TauTrack.GrossZagier.GrossProjections
public import TauTrack.S56.EulerCoeffBad

/-!
# Eichler–Shimura and modularity for 37b1

Let `E : y² + y = x³ + x² − 23x − 50` be the curve 37b1 (`curve37b1`, `E37bQ`; conductor 37,
`Δ = 37³`) and `f_b = (θ_A − θ_B)/2 = q + q³ − 2q⁴ − q⁷ − ⋯` the newform `cusp37b` of level 37
(`S52/Cusp37.lean`).

## Main results (no hypothesis)

* `traces37b`: **`a_p(E) = a_p(f_b)` at every prime `p`** (at `p = 37` both are `1`).
* `modularity_37b1`: **modularity of 37b1**, `aₙ(E) = aₙ(f_b)` for every `n`: the Dirichlet
  coefficients of `L(E, s)` are the Fourier coefficients of `cusp37b`.
* `eqOn_L_cusp37b`, `eq_L_cusp37b_one`: every continuation of `L(E, s)` agrees with `L(f_b, s)`
  on its domain; in particular its value at `s = 1` is `L(f_b, 1)`.
* `exists_isContinuationOn_univ_E37bQ`: an entire continuation exists.

## The argument, at an odd prime `p ≠ 37`

`X0ThirtySevenBCurve.rel37b` is the identity `4h_F² = φ_b²·F·(4G³ + 4G²F − 92GF² − 199F³)` in
`ℤ⟦q⟧`, with `F = −148q⁵ + ⋯`, `G = −148q³ + ⋯` of weight 4, `h_F = F·θG − G·θF` and `φ_b = 2f_b`.
Over `ℤ_p` write `F = q⁵F₁` (`F₁(0) = −148 = −4·37`, a unit), `G = q³G₁`, `φ_b = 2q·h`
(`h = 1 + ⋯`), and put

  `A = G₁/F₁ = q²x`,  `B = (θA − 2A)/h = q³(2y + 1)`.

Then `A(0) = 1`, `B(0) = −2`, `θA − 2A = h·B`, and `h_F = q⁸F₁²·h·B`, so the identity, divided by
`4q¹⁶h²F₁⁴`, is `B² = 4A³ + 4A²q² − 92Aq⁴ − 199q⁶`: the curve 37b1 (`b₂ = 4`, `2b₄ = −92`,
`b₆ = −199`). The coefficients of `h` are `b(n + 1)` with `b(n) = aₙ(f_b)`, which satisfy the Hecke
relations at `p` (`cb_prime_mul`, `cb_prime_mul_prime_mul`, from the newform `newform37b` of
`GrossZagier/GrossProjections.lean`). `HondaParam.frobeniusTrace_eq_of_param` gives
`a_p(E mod p) = a_p(f_b)`. At `p = 2` and `p = 37` the traces are point counts.

## Classical links

* M. Eichler (1954), G. Shimura (1958): `a_p(f) = a_p(E)` for the curve attached to `f`; for
  the two elliptic quotients of `X₀(37)`, B. Mazur and H. P. F. Swinnerton-Dyer, *Arithmetic of
  Weil curves*, Invent. Math. 25 (1974) (`[memory]`). The parametrization `X₀(37) → 37b1` has
  degree 2. The link reached here: the congruence relation for 37b1 through Honda's theorem on
  formal groups (T. Honda, 1968 and 1970, `[memory]`),
  with the coordinate `x = G/F` written by theta series of the quaternary lattices of level 37.

Templates: `EichlerShimura37.lean` (37a1), `Traces389Honda.lean` (389a1).
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.BSDLadder.EichlerShimura37b

open TauTrack.S52 TauTrack.S56 TauTrack.BSDLadder.X0ThirtySeven TauTrack.BSDLadder.X0ThirtySevenB
open TauTrack.BSDLadder.HondaParam TauTrack.Heegner.Level37
open TauTrack.GrossZagier.GrossProjections

/-! ## The curve -/

/-- The curve 37b1, `y² + y = x³ + x² − 23x − 50`, as an integral Weierstrass model. -/
abbrev curve37b1 : WeierstrassCurve ℤ := ⟨0, 1, 1, -23, -50⟩

/-- The discriminant of 37b1 is `37³`. -/
theorem Δ_curve37b1 : curve37b1.Δ = 37 ^ 3 := by
  simp [Δ, b₂, b₄, b₆, b₈]

/-- **37b1 over `ℚ`**: `y² + y = x³ + x² − 23x − 50`. -/
abbrev E37bQ : WeierstrassCurve ℚ := curve37b1.baseChange ℚ

instance isElliptic_E37bQ : E37bQ.IsElliptic := by
  unfold E37bQ
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, Δ_curve37b1]
  norm_num

theorem not_dvd_Δ_curve37b1 {p : ℕ} (hp : p.Prime) (h37 : p ≠ 37) :
    ¬ (p : ℤ) ∣ curve37b1.Δ := by
  rw [Δ_curve37b1]
  exact not_natCast_dvd_of_natAbs_eq_pow (n := 3) hp (by norm_num) h37 (by norm_num)

theorem curve37b1_equation_iff (p : ℕ) (x y : ZMod p) :
    (curve37b1.map (Int.castRingHom (ZMod p))).toAffine.Equation x y ↔
      y ^ 2 + y = x ^ 3 + x ^ 2 - 23 * x - 50 := by
  rw [Affine.equation_iff]
  simp only [WeierstrassCurve.map, _root_.map_zero, map_one, map_neg, map_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- `a_p(E) = p − #{(x, y) ∈ 𝔽_p² : y² + y = x³ + x² − 23x − 50}`. -/
theorem frobeniusTrace_curve37b1 (p : ℕ) [Fact p.Prime] :
    (curve37b1.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 23 * q.1 - 50} := by
  rw [frobeniusTrace_def, pointCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight fun q : ZMod p × ZMod p ↦
      curve37b1_equation_iff p q.1 q.2), Nat.card_zmod]
  push_cast
  ring

/-- `y² + y = x³ + x² − 23x − 50` has 2 affine points over `𝔽₂`. -/
theorem card_curve37b1_two : Nat.card
    {q : ZMod 2 × ZMod 2 // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 23 * q.1 - 50} = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- `y² + y = x³ + x² − 23x − 50` has 36 affine points over `𝔽₃₇`. -/
theorem card_curve37b1_thirtyseven : Nat.card
    {q : ZMod 37 × ZMod 37 // q.2 ^ 2 + q.2 = q.1 ^ 3 + q.1 ^ 2 - 23 * q.1 - 50} = 36 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- **`a₂(E) = 0`.** -/
theorem frobeniusTrace_curve37b1_two :
    (curve37b1.map (Int.castRingHom (ZMod 2))).frobeniusTrace = 0 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve37b1, card_curve37b1_two]
  norm_num

/-- **`a₃₇(E) = 1`**: the reduction of 37b1 at 37 is split multiplicative. -/
theorem frobeniusTrace_curve37b1_thirtyseven :
    (curve37b1.map (Int.castRingHom (ZMod 37))).frobeniusTrace = 1 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  rw [frobeniusTrace_curve37b1, card_curve37b1_thirtyseven]
  norm_num

/-! ## The Hecke relations of `f_b` -/

section Hecke

/-- `aₙ(f_b)`. -/
abbrev ab (n : ℕ) : ℂ := (qExpansion 1 cusp37b).coeff n

/-- `c(n) = 2aₙ(f_b) = r_A(2n) − r_B(2n)`. -/
abbrev cb (n : ℕ) : ℤ := coeff n phib2

theorem cb_eq (n : ℕ) : (cb n : ℂ) = 2 * ab n := by
  have h := congrArg (coeff n) map_phib2_cusp37b
  rw [coeff_map, show (2 : ℂ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul] at h
  exact h

theorem ab_zero : ab 0 = 0 := isWeightTwoHeckeSeq_cusp37b.zero

theorem ab_one : ab 1 = 1 := isWeightTwoHeckeSeq_cusp37b.one

theorem ab_mul_coprime {m n : ℕ} (h : m.Coprime n) : ab (m * n) = ab m * ab n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ab_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ab_zero]
  exact isWeightTwoHeckeSeq_cusp37b.mul hm hn h

/-- `a(p^{e+2}) = a_p a(p^{e+1}) − p a(pᵉ)` for `f_b` at a prime `p ≠ 37`. -/
theorem ab_prime_pow_add_two {p : ℕ} (hp : p.Prime) (h37 : p ≠ 37) (e : ℕ) :
    ab (p ^ (e + 2)) = ab p * ab (p ^ (e + 1)) - p * ab (p ^ e) := by
  have h := isWeightTwoHeckeSeq_cusp37b.prime_pow_add_two p hp e
  have hnd : ¬ p ∣ 37 := fun h ↦ h37 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
  simp only [hnd, ↓reduceIte] at h
  exact h

/-- `a(37^{e+2}) = a₃₇ a(37^{e+1})` for `f_b`. -/
theorem ab_thirtyseven_pow_add_two (e : ℕ) : ab (37 ^ (e + 2)) = ab 37 * ab (37 ^ (e + 1)) := by
  have h := isWeightTwoHeckeSeq_cusp37b.prime_pow_add_two 37 (by norm_num) e
  simp only [dvd_refl, ↓reduceIte, zero_mul, sub_zero] at h
  exact h

/-- **`a₃₇(f_b) = 1`**, from the theta series. -/
theorem ab_thirtyseven : ab 37 = 1 := by
  have h := cb_eq 37
  have h37 : cb 37 = 2 := by
    rw [cb, phib2_eq, map_sub, agree63 0 37 (by norm_num), agree63 1 37 (by norm_num)]
    rfl
  rw [h37] at h
  push_cast at h
  linear_combination -h / 2

/-- **`a₂(f_b) = 0`**, from the theta series. -/
theorem ab_two : ab 2 = 0 := by
  have h := cb_eq 2
  have h2 : cb 2 = 0 := by
    rw [cb, phib2_eq, map_sub, agree63 0 2 (by norm_num), agree63 1 2 (by norm_num)]
    rfl
  rw [h2] at h
  push_cast at h
  linear_combination -h / 2

variable {p : ℕ} (hp : p.Prime)
include hp

theorem ab_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : ab (p * m) = ab p * ab m :=
  ab_mul_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)

theorem ab_prime_mul_prime_mul (h37 : p ≠ 37) (m : ℕ) :
    ab (p * (p * m)) = ab p * ab (p * m) - p * ab m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [ab_zero]
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have hc (k : ℕ) : Nat.Coprime (p ^ k) m' :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm')
  rw [show p * (p * (p ^ e * m')) = p ^ (e + 2) * m' by ring,
    show p * (p ^ e * m') = p ^ (e + 1) * m' by ring, ab_mul_coprime (hc _),
    ab_mul_coprime (hc _), ab_mul_coprime (hc _), ab_prime_pow_add_two hp h37 e]
  ring

theorem cb_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : 2 * cb (p * m) = cb p * cb m := by
  have h : ((2 * cb (p * m) : ℤ) : ℂ) = ((cb p * cb m : ℤ) : ℂ) := by
    push_cast
    rw [cb_eq, cb_eq, cb_eq, ab_prime_mul hp hm]
    ring
  exact_mod_cast h

theorem cb_prime_mul_prime_mul (h37 : p ≠ 37) (m : ℕ) :
    2 * cb (p * (p * m)) = cb p * cb (p * m) - 2 * p * cb m := by
  have h : ((2 * cb (p * (p * m)) : ℤ) : ℂ) = ((cb p * cb (p * m) - 2 * p * cb m : ℤ) : ℂ) := by
    push_cast
    rw [cb_eq, cb_eq, cb_eq, cb_eq, ab_prime_mul_prime_mul hp h37]
    ring
  exact_mod_cast h

/-- **`a_p(f_b)` is an integer**: `c(p)² = 2c(p²) + 4p` is even, so `c(p) = 2a_p` is even. -/
theorem even_cb (h37 : p ≠ 37) : Even (cb p) := by
  have h := cb_prime_mul_prime_mul hp h37 1
  simp only [mul_one] at h
  have h1 : cb 1 = 2 := coeff_one_phib2
  rw [h1] at h
  have hsq : Even (cb p * cb p) := ⟨cb (p * p) + 2 * p, by linear_combination -h⟩
  exact (Int.even_mul.mp hsq).elim id id

end Hecke

/-! ## The ring identity -/

/-- **The curve from the weight-20 identity**: with `F = X⁵F₁`, `G = X³·A·F₁`, `φ = 2Xh`,
`θG = 3X³AF₁ + X³(θA·F₁ + A·θF₁)`, `θF = 5X⁵F₁ + X⁵θF₁` and `θA − 2A = hB`, the identity
`4h_F² = φ²F·I` is `4X¹⁶h²F₁⁴·(B² − (4A³ + 4A²X² − 92AX⁴ − 199X⁶)) = 0`. -/
theorem sq_B_eq {S : Type*} [CommRing S] {X A B h F1 tA tF1 : S}
    (hrel : 4 * (X ^ 5 * F1 * (3 * X ^ 3 * (A * F1) + X ^ 3 * (tA * F1 + A * tF1)) -
        X ^ 3 * (A * F1) * (5 * X ^ 5 * F1 + X ^ 5 * tF1)) ^ 2 =
      (2 * X * h) ^ 2 * (X ^ 5 * F1 * (4 * (X ^ 3 * (A * F1)) ^ 3 +
        4 * (X ^ 3 * (A * F1)) ^ 2 * (X ^ 5 * F1) -
        92 * (X ^ 3 * (A * F1)) * (X ^ 5 * F1) ^ 2 - 199 * (X ^ 5 * F1) ^ 3)))
    (hAB : tA - 2 * A = h * B) :
    4 * X ^ 16 * h ^ 2 * F1 ^ 4 * B ^ 2 =
      4 * X ^ 16 * h ^ 2 * F1 ^ 4 * (4 * A ^ 3 + 4 * A ^ 2 * X ^ 2 - 92 * A * X ^ 4 -
        199 * X ^ 6) := by
  linear_combination hrel + (-4 * X ^ 16 * F1 ^ 4 * (tA - 2 * A + h * B)) * hAB

/-! ## Eichler–Shimura at an odd prime `p ≠ 37` -/

section Main

variable {p : ℕ} [hp : Fact p.Prime]

theorem isElliptic_curve37b1_map (h37 : p ≠ 37) :
    (curve37b1.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_Δ_curve37b1 hp.out h37

open TauTrack.BSDLadder.EichlerShimura37 TauTrack.BSDLadder.FormalES in
/-- **Eichler–Shimura for 37b1 at an odd prime `p ≠ 37`.** -/
theorem frobeniusTrace_curve37b1_of_odd (hp2 : p ≠ 2) (h37 : p ≠ 37) :
    ((curve37b1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp37b).coeff p := by
  set ι := Int.castRingHom ℤ_[p] with hι
  set Fp := map ι Fb with hFp
  set Gp := map ι Gb with hGp
  set φp := map ι phib2 with hφp
  set F1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 5) Fp with hF1d
  set G1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 3) Gp with hG1d
  set φ1 : ℤ_[p]⟦X⟧ := mk fun n ↦ coeff (n + 1) φp with hφ1d
  set h : ℤ_[p]⟦X⟧ := C half * φ1 with hhd
  set F1i := Ring.inverse F1 with hF1i
  set hi := Ring.inverse h with hhi
  set A := G1 * F1i with hA
  set B := (Szpiro.Cartier.theta A - 2 * A) * hi with hB
  clear_value Fp Gp φp F1 G1 φ1 h F1i hi A B
  have h2 : (2 : ℤ_[p]) * half = 1 := two_mul_half hp2
  -- the low coefficients
  have hF1 : X ^ 5 * F1 = Fp := by
    ext n
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · rw [hF1d, coeff_mk, Nat.sub_add_cancel hn]
    · rw [hFp, coeff_map, coeff_Fb_lt (by omega), map_zero]
  have hG1 : X ^ 3 * G1 = Gp := by
    ext n
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · rw [hG1d, coeff_mk, Nat.sub_add_cancel hn]
    · rw [hGp, coeff_map, coeff_Gb_lt (by omega), map_zero]
  have hφ1 : X * φ1 = φp := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, hφp, coeff_map, coeff_zero_phib2, map_zero]
    · rw [coeff_succ_X_mul, hφ1d, coeff_mk]
  have F10 : constantCoeff F1 = -148 := by
    rw [hF1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hFp, coeff_map,
      coeff_five_Fb, map_neg, map_ofNat]
  have G10 : constantCoeff G1 = -148 := by
    rw [hG1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hGp, coeff_map,
      coeff_three_Gb, map_neg, map_ofNat]
  have h0 : constantCoeff h = 1 := by
    rw [hhd, map_mul, constantCoeff_C, hφ1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      zero_add, hφp, coeff_map, coeff_one_phib2, map_ofNat, mul_comm, h2]
  have h148u : IsUnit (-148 : ℤ_[p]) := by
    have hnd : ¬ p ∣ 148 := fun hd ↦ by
      rw [show 148 = 2 * (2 * 37) by norm_num] at hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with hd | hd
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with hd | hd
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
      · exact h37 ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp hd)
    have hu := isUnit_natCast_padicInt (p := p) (n := 148) hnd
    exact_mod_cast hu.neg
  have hF1u : F1 * F1i = 1 := by
    rw [hF1i]
    exact Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [F10]; exact h148u))
  have hhu : h * hi = 1 := by
    rw [hhi]
    exact Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one))
  have hGA : X ^ 3 * (A * F1) = Gp := by
    rw [← hG1, hA]
    linear_combination X ^ 3 * G1 * hF1u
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
    rw [hA, map_mul, G10]
    exact e2
  have hB0 : constantCoeff B = -2 := by
    have hi0 : constantCoeff hi = 1 := by
      have := congrArg constantCoeff hhu
      rwa [map_mul, h0, one_mul, map_one] at this
    rw [hB, map_mul, map_sub, Szpiro.Cartier.constantCoeff_theta, map_mul, hA0, hi0, map_ofNat]
    norm_num
  -- the identity over `ℤ_p`
  have tF : Szpiro.Cartier.theta Fp = 5 * X ^ 5 * F1 + X ^ 5 * Szpiro.Cartier.theta F1 := by
    rw [← hF1, Szpiro.Cartier.theta_mul, Szpiro.Cartier.theta_X_pow]
    push_cast
    ring
  have tG : Szpiro.Cartier.theta Gp = 3 * X ^ 3 * (A * F1) +
      X ^ 3 * (Szpiro.Cartier.theta A * F1 + A * Szpiro.Cartier.theta F1) := by
    rw [← hGA, Szpiro.Cartier.theta_mul, Szpiro.Cartier.theta_mul, Szpiro.Cartier.theta_X_pow]
    push_cast
    ring
  have hR := congrArg (map ι) (show 4 * hintb ^ 2 = phib2 ^ 2 * (Fb * innerb) from rel37b)
  simp only [hintb, innerb, map_mul, map_pow, map_sub, map_add, map_ofNat,
    Szpiro.Cartier.map_theta, ← hFp, ← hGp, ← hφp] at hR
  rw [tF, tG, ← hF1, ← hGA, hφh] at hR
  have hcurve0 := sq_B_eq (X := X) (A := A) (B := B) (h := h) (F1 := F1)
    (tA := Szpiro.Cartier.theta A) (tF1 := Szpiro.Cartier.theta F1) (by linear_combination hR) hAB
  have h4 : (4 : ℤ_[p]⟦X⟧) ≠ 0 := fun h4 ↦ by
    have := congrArg constantCoeff h4
    rw [map_ofNat, map_zero] at this
    norm_num at this
  have hne : (4 : ℤ_[p]⟦X⟧) * X ^ 16 * h ^ 2 * F1 ^ 4 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero _ X_ne_zero)) ?_) ?_
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hhu
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hF1u
  have hcurve := mul_left_cancel₀ hne hcurve0
  -- the Hecke relations of `b(n) = c(n)/2`
  obtain ⟨a, ha⟩ := even_cb hp.out h37
  have hca : cb p = 2 * a := by rw [ha]; ring
  set b : ℕ → ℤ_[p] := fun n ↦ half * (cb n : ℤ_[p]) with hbd
  have hb (n : ℕ) : coeff n h = b (n + 1) := by
    rw [hhd, coeff_C_mul, hφ1d, coeff_mk, hφp, coeff_map, eq_intCast]
  have hecke1 (m : ℕ) : b (p * (p * m)) = (a : ℤ_[p]) * b (p * m) - (p : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (cb_prime_mul_prime_mul hp.out h37 m)
    rw [hca] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * cb (p * (p * m)) - a * half * cb (p * m) +
      p * half * cb m) * h2
  have hecke2 (m : ℕ) (hm : ¬ p ∣ m) : b (p * m) = (a : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (cb_prime_mul hp.out hm)
    rw [hca] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * cb (p * m) - a * half * cb m) * h2
  -- Honda
  have hell := isElliptic_curve37b1_map (p := p) h37
  have : ((curve37b1.map ι).map (PadicInt.toZMod (p := p))).IsElliptic := by
    rw [map_map_toZMod]
    exact hell
  have key := frobeniusTrace_eq_of_param hp2 (curve37b1.map ι) (by rw [map_a₁]; simp)
    (by rw [map_a₃]; simp) hA0 hB0 hAB ?_ hb hecke1 hecke2
  · rw [map_map_toZMod] at key
    rw [key]
    have hc := cb_eq p
    rw [hca] at hc
    push_cast at hc
    linear_combination hc / 2
  · have eb2 : curve37b1.b₂ = 4 := by norm_num [b₂]
    have eb4 : curve37b1.b₄ = -46 := by norm_num [b₄]
    have eb6 : curve37b1.b₆ = -199 := by norm_num [b₆]
    rw [map_b₂, map_b₄, map_b₆, eb2, eb4, eb6, hcurve]
    simp only [map_ofNat, map_neg, map_mul]
    ring

/-- **The Eichler–Shimura relation for 37b1** (Eichler 1954, Shimura 1958): `a_p(E) = a_p(f_b)`
at every prime `p`; at the prime 37 of split multiplicative reduction both sides are `1`. -/
theorem traces37b (p : ℕ) [Fact p.Prime] :
    ((curve37b1.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) =
      (qExpansion 1 cusp37b).coeff p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [frobeniusTrace_curve37b1_two, show (qExpansion 1 cusp37b).coeff 2 = ab 2 from rfl, ab_two]
    simp
  rcases eq_or_ne p 37 with rfl | h37
  · rw [frobeniusTrace_curve37b1_thirtyseven,
      show (qExpansion 1 cusp37b).coeff 37 = ab 37 from rfl, ab_thirtyseven]
    simp
  · exact frobeniusTrace_curve37b1_of_odd hp2 h37

end Main

/-! ## Modularity -/

theorem Δ_dvd : ((37 : ℕ) : ℤ) ∣ curve37b1.Δ := by
  rw [Δ_curve37b1]
  norm_num

theorem Δ_not_dvd : ¬ ((37 : ℕ) : ℤ) ^ 12 ∣ curve37b1.Δ := by
  rw [Δ_curve37b1]
  norm_num

/-- **`a(37ᵉ) = 1` for 37b1**: the Euler factor at 37 is `1/(1 − 37^{−s})`. -/
theorem LFunction_E37bQ_thirtyseven_pow (e : ℕ) : E37bQ.LFunction (37 ^ e) = 1 := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  rw [LFunction_baseChange_prime_pow_of_dvd curve37b1 37 Δ_dvd Δ_not_dvd e,
    frobeniusTrace_curve37b1_thirtyseven, one_pow]

theorem LFunction_E37bQ_eq_ab (n : ℕ) : (E37bQ.LFunction n : ℂ) = ab n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases h37 : p = 37
    · subst h37
      rw [LFunction_E37bQ_thirtyseven_pow]
      induction e using Nat.twoStepInduction with
      | zero => simp [ab_one]
      | one => simpa using ab_thirtyseven.symm
      | more e _ ih1 =>
        rw [ab_thirtyseven_pow_add_two, ab_thirtyseven, one_mul]
        exact ih1
    · have hap : (E37bQ.LFunction p : ℂ) = ab p := by
        rw [LFunction_baseChange_prime curve37b1 p (not_dvd_Δ_curve37b1 hp h37)]
        exact traces37b p
      induction e using Nat.twoStepInduction with
      | zero => simp [E37bQ.isMultiplicative_LFunction.map_one, ab_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two curve37b1 p (not_dvd_Δ_curve37b1 hp h37) e,
          ab_prime_pow_add_two hp h37 e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime curve37b1 p (not_dvd_Δ_curve37b1 hp h37)]
        push_cast
        ring
  | zero => simp [ab_zero]
  | one => simp [E37bQ.isMultiplicative_LFunction.map_one, ab_one]
  | coprime a b _ _ hab iha ihb =>
    rw [E37bQ.isMultiplicative_LFunction.map_mul_of_coprime hab, ab_mul_coprime hab, ← iha, ← ihb]
    push_cast
    ring

/-- **Modularity of 37b1**: `aₙ(E) = aₙ(f_b)` for every `n`. The Dirichlet coefficients of
`L(E, s)`, `E : y² + y = x³ + x² − 23x − 50`, are the Fourier coefficients of the newform
`cusp37b = (θ_A − θ_B)/2` of level 37. -/
theorem modularity_37b1 (n : ℕ) :
    (E37bQ.LFunction n : ℂ) = (qExpansion 1 cusp37b).coeff n :=
  LFunction_E37bQ_eq_ab n

/-! ## The `L`-function -/

/-- **Every continuation of `L(E, s)` for 37b1 agrees with `L(f_b, s)` on its domain.** -/
theorem eqOn_L_cusp37b {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37bQ.LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos cusp37b) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos cusp37b) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos cusp37b (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  rw [show ModularForm.L two_pos cusp37b s =
      LSeries (fun m ↦ (qExpansion 1 cusp37b).coeff m) s from by simpa using hL.symm]
  congr 1
  funext m
  exact (modularity_37b1 m).symm

/-- **The value at `s = 1`**: every continuation of `L(E, s)` for 37b1 to an open set containing
`1` takes there the value `L(f_b, 1)`. -/
theorem eq_L_cusp37b_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ E37bQ.LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ModularForm.L two_pos cusp37b 1 :=
  eqOn_L_cusp37b hF h₁

/-- **`L(E, s)` for 37b1 has a continuation to all of `ℂ`**: its coefficients are those of
`f_b` (`modularity_37b1`), whose series has an entire extension (TauCeti
`CuspForm.hasEntireExtension_qExpansion_coeff`). -/
theorem exists_isContinuationOn_univ_E37bQ :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ E37bQ.LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff cusp37b
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
  have ha : (fun n ↦ (qExpansion 1 cusp37b).coeff n) = ((↑) ∘ E37bQ.LFunction : ℕ → ℂ) := by
    funext n
    exact (modularity_37b1 n).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

end TauTrack.BSDLadder.EichlerShimura37b
