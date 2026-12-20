module

public import TauTrack.BSDLadder.HondaParametrization

/-!
# Honda's route for a general Weierstrass equation, and from a weight-20 identity

`HondaParametrization.frobeniusTrace_eq_of_param` computes the trace of Frobenius of a curve
`y² + y = x³ + a₂x² + a₄x + a₆` (`a₁ = 0`, `a₃ = 1`) at an odd prime from a parametrization at the
cusp. This file removes the restriction on `a₁`, `a₃` and states the passage from an identity of
integral power series to the trace once, for every curve and level.

* `frobeniusTrace_eq_of_param_gen`: **Honda's route for every Weierstrass equation over `ℤ_p`**,
  `p` odd. Let `A, B, h ∈ ℤ_p⟦q⟧` with `A(0) = 1`, `B(0) = −2`, `θA − 2A = h·B` and
  `B² = 4A³ + b₂A²q² + 2b₄Aq⁴ + b₆q⁶` (the curve, for `x = A/q²`,
  `2y + a₁x + a₃ = B/q³`). If `h = Σ b(n + 1)qⁿ` satisfies the Hecke relations at `p` with
  eigenvalue `a`, then `a_p(E mod p) = a`. Proof: over `ℤ_p` the substitution
  `y ↦ y − (a₁/2)x + (1 − a₃)/2` gives an equation with `a₁ = 0`, `a₃ = 1` and the same
  `b₂, b₄, b₆`, and the trace of Frobenius is invariant under a change of variables (TauCeti's
  `WeierstrassCurve.variableChange_frobeniusTrace`).
* `sq_B_eq_gen`: the ring identity that turns the weight-20 identity into the curve.
* `frobeniusTrace_eq_of_rel`: **from the weight-20 identity to the trace**. Let `E` be a
  Weierstrass equation over `ℤ` with good reduction at an odd prime `p`, and `F, G, φ ∈ ℤ⟦q⟧` with
  `F = 4q² + ⋯`, `G = 4 + ⋯`, `φ = 2q + ⋯` and
  `4(F·θG − G·θF)² = φ²·F·(4G³ + b₂G²F + 2b₄GF² + b₆F³)`. If the coefficients `R(n)` of `φ`
  satisfy `2R(p²m) = R(p)R(pm) − 2pR(m)`, `2R(pm) = R(p)R(m)` for `p ∤ m`, and `R(p) = 2a`, then
  `a_p(E mod p) = a`. This is the argument of `Traces43Honda.frobeniusTrace_43a1_of_odd` with the
  curve and the series as parameters.

Classical sources: T. Honda, Osaka J. Math. 5 (1968), J. Math. Soc. Japan 22 (1970); J. H.
Silverman, *The Arithmetic of Elliptic Curves*, III.1 (changes of variables) (`[memory]`).
Templates: `HondaParametrization.lean`, `Traces43Honda.lean`.
-/

@[expose] public section

open PowerSeries WeierstrassCurve TauCeti

noncomputable section

namespace TauTrack.BSDLadder.HondaParam

open TauTrack.BSDLadder.EichlerShimura37

section General

variable {p : ℕ} [hp : Fact p.Prime]

/-- The change of variables `y ↦ y − (a₁/2)x + (1 − a₃)/2` over `ℤ_p`, `p` odd: the new equation
has `a₁ = 0` and `a₃ = 1`. -/
def toShort (W : WeierstrassCurve ℤ_[p]) : VariableChange ℤ_[p] :=
  ⟨1, 0, -(half * W.a₁), half * (1 - W.a₃)⟩

/-- **Honda's route from a parametrization at the cusp, for every Weierstrass equation** over
`ℤ_p`, `p` odd. -/
theorem frobeniusTrace_eq_of_param_gen (hp2 : p ≠ 2) (W : WeierstrassCurve ℤ_[p])
    [hW : (W.map (PadicInt.toZMod (p := p))).IsElliptic]
    {A B h : PowerSeries ℤ_[p]} (hA0 : constantCoeff A = 1) (hB0 : constantCoeff B = -2)
    (hAB : X * d⁄dX A - 2 * A = h * B)
    (hcurve : B ^ 2 = 4 * A ^ 3 + C W.b₂ * A ^ 2 * X ^ 2 + C (2 * W.b₄) * A * X ^ 4 +
      C W.b₆ * X ^ 6) {a : ℤ} {b : ℕ → ℤ_[p]} (hb : ∀ n, coeff n h = b (n + 1))
    (hecke1 : ∀ m, b (p * (p * m)) = a * b (p * m) - p * b m)
    (hecke2 : ∀ m, ¬ p ∣ m → b (p * m) = a * b m) :
    (W.map (PadicInt.toZMod (p := p))).frobeniusTrace = a := by
  have h2 := two_mul_half (p := p) hp2
  have ha₁ : (toShort W • W).a₁ = 0 := by
    rw [variableChange_a₁]
    simp only [toShort, inv_one, Units.val_one, one_mul]
    linear_combination (-W.a₁) * h2
  have ha₃ : (toShort W • W).a₃ = 1 := by
    rw [variableChange_a₃]
    simp only [toShort, inv_one, Units.val_one, one_pow, one_mul, zero_mul, add_zero]
    linear_combination (1 - W.a₃) * h2
  have hb₂ : (toShort W • W).b₂ = W.b₂ := by
    rw [variableChange_b₂]
    simp [toShort]
  have hb₄ : (toShort W • W).b₄ = W.b₄ := by
    rw [variableChange_b₄]
    simp [toShort]
  have hb₆ : (toShort W • W).b₆ = W.b₆ := by
    rw [variableChange_b₆]
    simp [toShort]
  have hmap : (toShort W • W).map (PadicInt.toZMod (p := p)) =
      (toShort W).map (PadicInt.toZMod (p := p)) • W.map (PadicInt.toZMod (p := p)) :=
    (map_variableChange W (toShort W) (PadicInt.toZMod (p := p))).symm
  have : ((toShort W • W).map (PadicInt.toZMod (p := p))).IsElliptic := by
    rw [hmap]
    infer_instance
  have key := frobeniusTrace_eq_of_param hp2 (toShort W • W) ha₁ ha₃ hA0 hB0 hAB
    (by rw [hb₂, hb₄, hb₆]; exact hcurve) hb hecke1 hecke2
  rw [← key]
  simp only [hmap]
  exact (variableChange_frobeniusTrace _ _).symm

end General

/-! ## The ring identity -/

/-- **The curve from the weight-20 identity**: with `F = X²F₁`, `G = A F₁`, `φ = 2Xh`,
`θG = θA·F₁ + A·θF₁`, `θF = 2X²F₁ + X²θF₁` and `θA − 2A = hB`, the identity `4h_F² = φ²F·I`
is `4X⁴h²F₁⁴·(B² − (4A³ + b₂A²X² + c₄AX⁴ + b₆X⁶)) = 0`. -/
theorem sq_B_eq_gen {S : Type*} [CommRing S] {X A B h F1 tA tF1 b2 c4 b6 : S}
    (hrel : 4 * (X ^ 2 * F1 * (tA * F1 + A * tF1) - A * F1 * (2 * X ^ 2 * F1 + X ^ 2 * tF1)) ^ 2 =
      (2 * X * h) ^ 2 * (X ^ 2 * F1 * (4 * (A * F1) ^ 3 + b2 * (A * F1) ^ 2 * (X ^ 2 * F1) +
        c4 * (A * F1) * (X ^ 2 * F1) ^ 2 + b6 * (X ^ 2 * F1) ^ 3)))
    (hAB : tA - 2 * A = h * B) :
    4 * X ^ 4 * h ^ 2 * F1 ^ 4 * B ^ 2 =
      4 * X ^ 4 * h ^ 2 * F1 ^ 4 *
        (4 * A ^ 3 + b2 * A ^ 2 * X ^ 2 + c4 * A * X ^ 4 + b6 * X ^ 6) := by
  linear_combination hrel + (-4 * X ^ 4 * F1 ^ 4 * (tA - 2 * A + h * B)) * hAB

/-! ## From the weight-20 identity to the trace -/

section Rel

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The trace of Frobenius from the weight-20 identity**, at an odd prime `p` of good
reduction of a Weierstrass equation `E` over `ℤ`: if `F = 4q² + ⋯`, `G = 4 + ⋯`, `φ = 2q + ⋯`
in `ℤ⟦q⟧` satisfy `4(F·θG − G·θF)² = φ²·F·(4G³ + b₂G²F + 2b₄GF² + b₆F³)` and the coefficients
of `φ/2` satisfy the Hecke relations at `p` with eigenvalue `a`, then `a_p(E mod p) = a`. -/
theorem frobeniusTrace_eq_of_rel (hp2 : p ≠ 2) (W : WeierstrassCurve ℤ)
    [hW : (W.map (Int.castRingHom (ZMod p))).IsElliptic] {F G φ : ℤ⟦X⟧}
    (hF_0 : coeff 0 F = 0) (hF_1 : coeff 1 F = 0) (hF_2 : coeff 2 F = 4)
    (hG_0 : constantCoeff G = 4) (hφ_0 : coeff 0 φ = 0) (hφ_1 : coeff 1 φ = 2)
    (hrel : 4 * (F * Szpiro.Cartier.theta G - G * Szpiro.Cartier.theta F) ^ 2 =
      φ ^ 2 * (F * (4 * G ^ 3 + C W.b₂ * G ^ 2 * F + C (2 * W.b₄) * G * F ^ 2 +
        C W.b₆ * F ^ 3)))
    {a : ℤ} (ha : coeff p φ = 2 * a)
    (hecke1 : ∀ m, 2 * coeff (p * (p * m)) φ = coeff p φ * coeff (p * m) φ - 2 * p * coeff m φ)
    (hecke2 : ∀ m, ¬ p ∣ m → 2 * coeff (p * m) φ = coeff p φ * coeff m φ) :
    (W.map (Int.castRingHom (ZMod p))).frobeniusTrace = a := by
  set ι := Int.castRingHom ℤ_[p] with hι
  set Fp := map ι F with hFp
  set Gp := map ι G with hGp
  set φp := map ι φ with hφp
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
      · rw [hFp, coeff_map, hF_0, map_zero]
      · rw [hFp, coeff_map, hF_1, map_zero]
  have hφ1 : X * φ1 = φp := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, hφp, coeff_map, hφ_0, map_zero]
    · rw [coeff_succ_X_mul, hφ1d, coeff_mk]
  have F10 : constantCoeff F1 = 4 := by
    rw [hF1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hFp, coeff_map,
      hF_2, map_ofNat]
  have h0 : constantCoeff h = 1 := by
    rw [hhd, map_mul, constantCoeff_C, hφ1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      zero_add, hφp, coeff_map, hφ_1, map_ofNat, mul_comm, h2]
  have G0 : constantCoeff Gp = 4 := by
    rw [hGp, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      hG_0, map_ofNat]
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
  have hR := congrArg (map ι) hrel
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat, Szpiro.Cartier.map_theta,
    PowerSeries.map_C, ← hFp, ← hGp, ← hφp] at hR
  rw [← hF1, ← hGA, hφh, Szpiro.Cartier.theta_mul A F1, Szpiro.Cartier.theta_mul (X ^ 2) F1,
    Szpiro.Cartier.theta_X_pow] at hR
  push_cast at hR
  have hcurve0 := sq_B_eq_gen (X := X) (A := A) (B := B) (h := h) (F1 := F1)
    (tA := Szpiro.Cartier.theta A) (tF1 := Szpiro.Cartier.theta F1) (b2 := C (ι W.b₂))
    (c4 := 2 * C (ι W.b₄)) (b6 := C (ι W.b₆)) (by linear_combination hR) hAB
  have h4 : (4 : ℤ_[p]⟦X⟧) ≠ 0 := fun h4 ↦ by
    have := congrArg constantCoeff h4
    rw [map_ofNat, map_zero] at this
    exact h4u.ne_zero this
  have hne : (4 : ℤ_[p]⟦X⟧) * X ^ 4 * h ^ 2 * F1 ^ 4 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero _ X_ne_zero)) ?_) ?_
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hhu
    · exact pow_ne_zero _ fun h' ↦ by simp [h'] at hF1u
  have hcurve := mul_left_cancel₀ hne hcurve0
  -- the Hecke relations of `b(n) = R(n)/2`
  set R : ℕ → ℤ := fun n ↦ coeff n φ with hRd
  have hRa : R p = 2 * a := ha
  set b : ℕ → ℤ_[p] := fun n ↦ half * (R n : ℤ_[p]) with hbd
  have hb (n : ℕ) : coeff n h = b (n + 1) := by
    rw [hhd, coeff_C_mul, hφ1d, coeff_mk, hφp, coeff_map, eq_intCast]
  have heck1 (m : ℕ) : b (p * (p * m)) = (a : ℤ_[p]) * b (p * m) - (p : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (hecke1 m)
    change ((2 * R (p * (p * m)) : ℤ) : ℤ_[p]) = ((R p * R (p * m) - 2 * p * R m : ℤ) : ℤ_[p]) at e
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * R (p * (p * m)) - a * half * R (p * m) +
      p * half * R m) * h2
  have heck2 (m : ℕ) (hm : ¬ p ∣ m) : b (p * m) = (a : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (hecke2 m hm)
    change ((2 * R (p * m) : ℤ) : ℤ_[p]) = ((R p * R m : ℤ) : ℤ_[p]) at e
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * R (p * m) - a * half * R m) * h2
  -- Honda
  have : ((W.map ι).map (PadicInt.toZMod (p := p))).IsElliptic := by
    rw [map_map_toZMod]
    exact hW
  have key := frobeniusTrace_eq_of_param_gen hp2 (W.map ι) hA0 hB0 hAB ?_ hb heck1 heck2
  · rwa [map_map_toZMod] at key
  · rw [map_b₂, map_b₄, map_b₆, hcurve]
    simp only [map_mul, map_ofNat]

end Rel

end TauTrack.BSDLadder.HondaParam
