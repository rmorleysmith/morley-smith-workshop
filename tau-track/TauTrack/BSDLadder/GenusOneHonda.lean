module

public import TauTrack.BSDLadder.NewformHalfDiff
public import TauTrack.BSDLadder.HondaParamGeneral
public import TauTrack.S56.EulerCoeffBad
public import TauTrack.S48.BSD11

/-!
# Eichler–Shimura and modularity for a curve `X₀(N)` of genus one, from two theta series

Let `N` be a prime, `D : HalfDiffData N` (two quaternary lattices `a`, `b` of level `N` with
newform `f = (θ_a − θ_b)/2`, `NewformHalfDiff.lean`), `P : Params` and `W` a Weierstrass equation
over `ℤ` such that the weight-28 identity `Rel a b P` of `GenusOneTheta.lean` holds with the
cubic of `W` (`GenusOneCurve`): the functions `x = G/F`, `2y + a₁x + a₃ = h/(F²f)` on `X₀(N)`
satisfy the equation of `W` and `q dx/dq = f·(2y + a₁x + a₃)`.

## Main results (for `H : GenusOneCurve D P W`)

* `H.frobeniusTrace_of_odd`: **`a_p(W) = a_p(f)` at every odd prime `p ≠ N`.**
* `H.traces`: `a_p(W) = a_p(f)` at every prime (`p = 2` and `p = N` are the two point counts in
  the data).
* `H.modularity`: **`aₙ(W) = aₙ(f)` for every `n`**: the Dirichlet coefficients of `L(W, s)` are
  the Fourier coefficients of `f`.
* `H.eqOn_L`, `H.eq_L_one`, `H.exists_isContinuationOn_univ`: every continuation of `L(W, s)`
  agrees with `L(f, s)` on its domain; an entire continuation exists.

## The argument, at an odd prime `p ≠ N`

Over `ℤ_p` write `φ = 2q·h` (`h = 1 + ⋯`), so `F = φ³ = 8q³h³`; and `G = q·G₁` with
`G₁(0) = 2(γ − δ) = 8`. Put

  `A = G₁/(8h³) = q²x`,  `B = (θA − 2A)/h = q³(2y + a₁x + a₃)`.

Then `A(0) = 1`, `B(0) = −2`, `θA − 2A = h·B`, and `F·θG − G·θF = 64q⁴h⁷B`, so the identity,
divided by `2¹⁴q⁸h¹⁴`, is `B² = 4A³ + b₂A²q² + 2b₄Aq⁴ + b₆q⁶` (`sq_B_eq`). The coefficients of `h`
are `aₙ₊₁(f)`, which satisfy the Hecke relations at `p`, and
`HondaParam.frobeniusTrace_eq_of_param_gen` gives `a_p(W mod p) = a_p(f)`.

Classical sources: M. Eichler (1954), G. Shimura (1958) for `a_p(f) = a_p(E)`; T. Honda (1968,
1970) for the formal group (`[memory]`). Templates: `Traces43Honda.lean`,
`EichlerShimura37b.lean`.
-/

@[expose] public section

open UpperHalfPlane hiding I
open PowerSeries WeierstrassCurve TauCeti HeckeRing.GL2

noncomputable section

namespace TauTrack.BSDLadder

open TauTrack.S56 TauTrack.BSDLadder.Kronecker TauTrack.BSDLadder.GenusOne
open TauTrack.BSDLadder.HondaParam

/-- The curve `W` is parametrized by the theta series of `D` with the integers `P`, has good
reduction outside `N`, and the two point counts at `2` and `N` match the newform. -/
structure GenusOneCurve {N : ℕ} [NeZero N] [Fact N.Prime] (D : HalfDiffData N) (P : Params)
    (W : WeierstrassCurve ℤ) : Prop where
  rel : Rel D.a D.b P
  gd : P.γ - P.δ = 4
  b2 : W.b₂ = P.c2
  b4 : 2 * W.b₄ = P.c4
  b6 : W.b₆ = P.c6
  good : ∀ p : ℕ, p.Prime → p ≠ N → ¬ (p : ℤ) ∣ W.Δ
  bad : (N : ℤ) ∣ W.Δ
  bad12 : ¬ (N : ℤ) ^ 12 ∣ W.Δ
  trace_two : (W.map (Int.castRingHom (ZMod 2))).frobeniusTrace = D.an.getD 2 0
  trace_level : (W.map (Int.castRingHom (ZMod N))).frobeniusTrace = 1

namespace HalfDiffData

variable {N : ℕ} [NeZero N] (D : HalfDiffData N)

/-! ## The Hecke relations of `R(n) = 2aₙ` -/

/-- `R(n) = r_a(2n) − r_b(2n) = 2aₙ(f)`, the coefficients of `φ`. -/
def R (n : ℕ) : ℤ := coeff n (phiZ D.a D.b)

theorem ac_eq (n : ℕ) : 2 * D.ac n = (D.R n : ℂ) := D.two_mul_qExpansion_cusp_coeff n

theorem R_one : D.R 1 = 2 := by
  rw [R, D.coeff_sub 1 (le_trans (by norm_num) D.nine_le), D.an_one]
  rfl

theorem coeff_one_phiZ : coeff 1 (phiZ D.a D.b) = 2 := D.R_one

variable {p : ℕ} (hp : p.Prime)
include hp

theorem R_prime_mul {m : ℕ} (hm : ¬ p ∣ m) : 2 * D.R (p * m) = D.R p * D.R m := by
  have h : ((2 * D.R (p * m) : ℤ) : ℂ) = ((D.R p * D.R m : ℤ) : ℂ) := by
    push_cast
    rw [← ac_eq, ← ac_eq, ← ac_eq, D.ac_prime_mul hp hm]
    ring
  exact_mod_cast h

theorem R_prime_mul_prime_mul (hpN : p ≠ N) (m : ℕ) :
    2 * D.R (p * (p * m)) = D.R p * D.R (p * m) - 2 * p * D.R m := by
  have h : ((2 * D.R (p * (p * m)) : ℤ) : ℂ) =
      ((D.R p * D.R (p * m) - 2 * p * D.R m : ℤ) : ℂ) := by
    push_cast
    rw [← ac_eq, ← ac_eq, ← ac_eq, ← ac_eq, D.ac_prime_mul_prime_mul hp hpN]
    ring
  exact_mod_cast h

/-- **`a_p(f)` is an integer**: `R(p)² = 2R(p²) + 4p` is even, so `R(p) = 2a_p` is even. -/
theorem even_R (hpN : p ≠ N) : Even (D.R p) := by
  have h := D.R_prime_mul_prime_mul hp hpN 1
  simp only [mul_one, R_one] at h
  have hsq : Even (D.R p * D.R p) := ⟨D.R (p * p) + 2 * p, by linear_combination -h⟩
  exact (Int.even_mul.mp hsq).elim id id

end HalfDiffData

/-! ## The ring identity -/

/-- **The curve from the weight-28 identity**: with `φ = 2Xh`, `F = 8X³h³`, `G = 8Xh³A` and
`θA − 2A = hB`, one has `F·θG − G·θF = 64X⁴h⁷B`, and the identity `4h_F² = φ²F·I` is
`2¹⁴X⁸h¹⁴·(B² − (4A³ + c₂A²X² + c₄AX⁴ + c₆X⁶)) = 0`. -/
theorem sq_B_eq_genusOne {S : Type*} [CommRing S] {X A B h th tA c2 c4 c6 : S}
    (hrel : 4 * (8 * X ^ 3 * h ^ 3 * (8 * (X * h ^ 3 * A + X * (3 * h ^ 2 * th) * A +
        X * h ^ 3 * tA)) - 8 * X * h ^ 3 * A * (8 * (3 * X ^ 3 * h ^ 3 +
          X ^ 3 * (3 * h ^ 2 * th)))) ^ 2 =
      (2 * X * h) ^ 2 * (8 * X ^ 3 * h ^ 3 * (4 * (8 * X * h ^ 3 * A) ^ 3 +
        c2 * (8 * X * h ^ 3 * A) ^ 2 * (8 * X ^ 3 * h ^ 3) +
        c4 * (8 * X * h ^ 3 * A) * (8 * X ^ 3 * h ^ 3) ^ 2 + c6 * (8 * X ^ 3 * h ^ 3) ^ 3)))
    (hAB : tA - 2 * A = h * B) :
    16384 * X ^ 8 * h ^ 14 * B ^ 2 =
      16384 * X ^ 8 * h ^ 14 * (4 * A ^ 3 + c2 * A ^ 2 * X ^ 2 + c4 * A * X ^ 4 + c6 * X ^ 6) := by
  linear_combination hrel + (-16384 * X ^ 8 * h ^ 12 * (tA - 2 * A + h * B)) * hAB

namespace GenusOneCurve

variable {N : ℕ} [NeZero N] [Fact N.Prime] {D : HalfDiffData N} {P : Params}
  {W : WeierstrassCurve ℤ} (H : GenusOneCurve D P W)
include H

/-! ## Eichler–Shimura at an odd prime `p ≠ N` -/

section Main

variable {p : ℕ} [hp : Fact p.Prime]

theorem isElliptic_map (hpN : p ≠ N) : (W.map (Int.castRingHom (ZMod p))).IsElliptic := by
  refine ⟨?_⟩
  rw [map_Δ, isUnit_iff_ne_zero, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact H.good p hp.out hpN

open TauTrack.BSDLadder.EichlerShimura37 in
/-- **Eichler–Shimura at an odd prime `p ≠ N`**: the trace of Frobenius of `W` over `𝔽_p` is
`a_p(f)`. -/
theorem frobeniusTrace_of_odd (hp2 : p ≠ 2) (hpN : p ≠ N) :
    ((W.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = (qExpansion 1 D.cusp).coeff p := by
  set ι := Int.castRingHom ℤ_[p] with hι
  set Fp := map ι (fZ D.a D.b) with hFp
  set Gp := map ι (gZ D.a D.b P) with hGp
  set φp := map ι (phiZ D.a D.b) with hφp
  set G1 : ℤ_[p]⟦X⟧ := PowerSeries.mk fun n ↦ coeff (n + 1) Gp with hG1d
  set φ1 : ℤ_[p]⟦X⟧ := PowerSeries.mk fun n ↦ coeff (n + 1) φp with hφ1d
  set h : ℤ_[p]⟦X⟧ := C half * φ1 with hhd
  set hi := Ring.inverse h with hhi
  set A := G1 * C half ^ 3 * hi ^ 3 with hA
  set B := (Szpiro.Cartier.theta A - 2 * A) * hi with hB
  have hFφ : Fp = φp * (φp * φp) := by rw [hFp, fZ, map_mul, map_mul]
  clear_value Fp Gp φp G1 φ1 h hi A B
  have h2 : (2 : ℤ_[p]) * half = 1 := two_mul_half hp2
  have e2 : (2 : ℤ_[p]⟦X⟧) * C half = 1 := by rw [← map_ofNat C 2, ← map_mul, h2, map_one]
  -- the low coefficients
  have hG1 : X * G1 = Gp := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, hGp, coeff_map, coeff_zero_gZ, map_zero]
    · rw [coeff_succ_X_mul, hG1d, coeff_mk]
  have hφ1 : X * φ1 = φp := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, hφp, coeff_map, coeff_zero_phiZ, map_zero]
    · rw [coeff_succ_X_mul, hφ1d, coeff_mk]
  have G10 : constantCoeff G1 = 8 := by
    rw [hG1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hGp, coeff_map,
      coeff_one_gZ P D.coeff_one_phiZ, H.gd]
    norm_num
  have h0 : constantCoeff h = 1 := by
    rw [hhd, map_mul, constantCoeff_C, hφ1d, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      zero_add, hφp, coeff_map, D.coeff_one_phiZ, map_ofNat, mul_comm, h2]
  have hhu : h * hi = 1 := by
    rw [hhi]
    exact Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one))
  have hφh : φp = 2 * X * h := by
    rw [← hφ1, hhd]
    linear_combination (-X * φ1) * e2
  have hFh : Fp = 8 * X ^ 3 * h ^ 3 := by
    rw [hFφ, hφh]
    ring
  have hGA : Gp = 8 * X * h ^ 3 * A := by
    rw [← hG1, hA]
    linear_combination (-X * G1 * ((2 * C half) ^ 2 + 2 * C half + 1) * (h * hi) ^ 3) * e2 +
      (-X * G1 * ((h * hi) ^ 2 + h * hi + 1)) * hhu
  have hAB : Szpiro.Cartier.theta A - 2 * A = h * B := by
    rw [hB]
    linear_combination -(Szpiro.Cartier.theta A - 2 * A) * hhu
  have hi0 : constantCoeff hi = 1 := by
    have := congrArg constantCoeff hhu
    rwa [map_mul, h0, one_mul, map_one] at this
  have hA0 : constantCoeff A = 1 := by
    rw [hA, map_mul, map_mul, map_pow, map_pow, G10, hi0, constantCoeff_C]
    linear_combination (4 * half ^ 2 + 2 * half + 1) * h2
  have hB0 : constantCoeff B = -2 := by
    rw [hB, map_mul, map_sub, Szpiro.Cartier.constantCoeff_theta, map_mul, hA0, hi0, map_ofNat]
    norm_num
  -- the derivatives
  have e8 : (8 : ℤ_[p]⟦X⟧) = C 8 := (map_ofNat C 8).symm
  have tF : Szpiro.Cartier.theta Fp = 8 * (3 * X ^ 3 * h ^ 3 +
      X ^ 3 * (3 * h ^ 2 * Szpiro.Cartier.theta h)) := by
    rw [hFh, show (8 : ℤ_[p]⟦X⟧) * X ^ 3 * h ^ 3 = C 8 * (X ^ 3 * (h * (h * h))) by rw [e8]; ring,
      Szpiro.Cartier.theta_C_mul, Szpiro.Cartier.theta_mul, Szpiro.Cartier.theta_mul,
      Szpiro.Cartier.theta_mul, Szpiro.Cartier.theta_X_pow, ← e8]
    push_cast
    ring
  have tG : Szpiro.Cartier.theta Gp = 8 * (X * h ^ 3 * A +
      X * (3 * h ^ 2 * Szpiro.Cartier.theta h) * A + X * h ^ 3 * Szpiro.Cartier.theta A) := by
    rw [hGA, show (8 : ℤ_[p]⟦X⟧) * X * h ^ 3 * A = C 8 * (X ^ 1 * ((h * (h * h)) * A)) by
        rw [e8]; ring,
      Szpiro.Cartier.theta_C_mul, Szpiro.Cartier.theta_mul, Szpiro.Cartier.theta_mul,
      Szpiro.Cartier.theta_mul, Szpiro.Cartier.theta_mul, Szpiro.Cartier.theta_X_pow, ← e8]
    push_cast
    ring
  -- the identity over `ℤ_p`
  have hR := congrArg (map ι)
    (show 4 * hintZ D.a D.b P ^ 2 = phiZ D.a D.b ^ 2 * (fZ D.a D.b * innerZ D.a D.b P)
      from H.rel)
  simp only [hintZ, innerZ, map_mul, map_pow, map_sub, map_add, map_ofNat,
    Szpiro.Cartier.map_theta, PowerSeries.map_C, ← hFp, ← hGp, ← hφp] at hR
  rw [tF, tG, hFh, hGA, hφh] at hR
  have hcurve0 := sq_B_eq_genusOne (X := X) (A := A) (B := B) (h := h)
    (th := Szpiro.Cartier.theta h) (tA := Szpiro.Cartier.theta A) (c2 := C (ι P.c2))
    (c4 := C (ι P.c4)) (c6 := C (ι P.c6)) (by linear_combination hR) hAB
  have hc : (16384 : ℤ_[p]⟦X⟧) ≠ 0 := fun hc ↦ by
    have := congrArg constantCoeff hc
    rw [map_ofNat, map_zero] at this
    norm_num at this
  have hne : (16384 : ℤ_[p]⟦X⟧) * X ^ 8 * h ^ 14 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ X_ne_zero)) ?_
    exact pow_ne_zero _ fun h' ↦ by simp [h'] at hhu
  have hcurve := mul_left_cancel₀ hne hcurve0
  -- the Hecke relations of `b(n) = R(n)/2`
  obtain ⟨a, ha⟩ := D.even_R hp.out hpN
  have hRa : D.R p = 2 * a := by rw [ha]; ring
  set b : ℕ → ℤ_[p] := fun n ↦ half * (D.R n : ℤ_[p]) with hbd
  have hb (n : ℕ) : coeff n h = b (n + 1) := by
    rw [hhd, coeff_C_mul, hφ1d, coeff_mk, hφp, coeff_map, eq_intCast]
    rfl
  have hecke1 (m : ℕ) : b (p * (p * m)) = (a : ℤ_[p]) * b (p * m) - (p : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (D.R_prime_mul_prime_mul hp.out hpN m)
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * D.R (p * (p * m)) - a * half * D.R (p * m) +
      p * half * D.R m) * h2
  have hecke2 (m : ℕ) (hm : ¬ p ∣ m) : b (p * m) = (a : ℤ_[p]) * b m := by
    have e := congrArg (fun x : ℤ ↦ (x : ℤ_[p])) (D.R_prime_mul hp.out hm)
    rw [hRa] at e
    push_cast at e
    simp only [hbd]
    linear_combination half ^ 2 * e - (half * D.R (p * m) - a * half * D.R m) * h2
  -- Honda
  have hell := H.isElliptic_map (p := p) hpN
  have : ((W.map ι).map (PadicInt.toZMod (p := p))).IsElliptic := by
    rw [map_map_toZMod]
    exact hell
  have key := frobeniusTrace_eq_of_param_gen hp2 (W.map ι) hA0 hB0 hAB ?_ hb hecke1 hecke2
  · rw [map_map_toZMod] at key
    rw [key]
    have hc := D.ac_eq p
    rw [hRa] at hc
    push_cast at hc
    change _ = D.ac p
    linear_combination -hc / 2
  · rw [map_b₂, map_b₄, map_b₆, H.b2, H.b6, hcurve, ← H.b4]
    simp only [map_mul, map_ofNat]

/-- **The Eichler–Shimura relation**: `a_p(W) = a_p(f)` at every prime `p`; at `p = N`, the prime
of split multiplicative reduction, both sides are `1`. -/
theorem traces (p : ℕ) [Fact p.Prime] :
    ((W.map (Int.castRingHom (ZMod p))).frobeniusTrace : ℂ) = (qExpansion 1 D.cusp).coeff p := by
  rcases eq_or_ne p N with rfl | hpN
  · rw [H.trace_level, show (qExpansion 1 D.cusp).coeff p = D.ac (p ^ 1) by rw [pow_one],
      D.ac_level_pow]
    simp
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [H.trace_two, D.qExpansion_cusp_coeff_eq 2 (le_trans (by norm_num) D.nine_le)]
  · exact H.frobeniusTrace_of_odd hp2 hpN

end Main

/-! ## Modularity -/

theorem LFunction_level_pow (e : ℕ) : (W.baseChange ℚ).LFunction (N ^ e) = 1 := by
  rw [LFunction_baseChange_prime_pow_of_dvd W N H.bad H.bad12 e, H.trace_level, one_pow]



/-- **Modularity**: `aₙ(W) = aₙ(f)` for every `n`. The Dirichlet coefficients of `L(W, s)` are
the Fourier coefficients of the newform `f = (θ_a − θ_b)/2` of level `N`. -/
theorem modularity (n : ℕ) :
    ((W.baseChange ℚ).LFunction n : ℂ) = (qExpansion 1 D.cusp).coeff n := by
  change _ = D.ac n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    clear he
    have : Fact p.Prime := ⟨hp⟩
    by_cases hpN : p = N
    · subst hpN
      rw [H.LFunction_level_pow, D.ac_level_pow]
      simp
    · have hap : ((W.baseChange ℚ).LFunction p : ℂ) = D.ac p := by
        rw [LFunction_baseChange_prime W p (H.good p hp hpN)]
        exact H.traces p
      induction e using Nat.twoStepInduction with
      | zero => simp [(W.baseChange ℚ).isMultiplicative_LFunction.map_one, D.ac_one]
      | one => simpa using hap
      | more e ih0 ih1 =>
        rw [LFunction_baseChange_prime_pow_add_two W p (H.good p hp hpN) e,
          D.ac_prime_pow_add_two hp hpN e, ← hap, ← ih0, ← ih1,
          LFunction_baseChange_prime W p (H.good p hp hpN)]
        push_cast
        ring
  | zero => simp [D.ac_zero]
  | one => simp [(W.baseChange ℚ).isMultiplicative_LFunction.map_one, D.ac_one]
  | coprime a b _ _ hab iha ihb =>
    rw [(W.baseChange ℚ).isMultiplicative_LFunction.map_mul_of_coprime hab, D.ac_mul_coprime hab,
      ← iha, ← ihb]
    push_cast
    ring

/-! ## The `L`-function -/

/-- **Every continuation of `L(W, s)` agrees with `L(f, s)` on its domain.** -/
theorem eqOn_L {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (W.baseChange ℚ).LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos D.cusp) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos D.cusp) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos D.cusp (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hL
  rw [show ModularForm.L two_pos D.cusp s =
      LSeries (fun m ↦ (qExpansion 1 D.cusp).coeff m) s from by simpa using hL.symm]
  congr 1
  funext m
  exact (H.modularity m).symm

/-- **The value at `s = 1`**: every continuation of `L(W, s)` to an open set containing `1` takes
there the value `L(f, 1)`. -/
theorem eq_L_one {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (W.baseChange ℚ).LFunction) F U) (h₁ : (1 : ℂ) ∈ U) :
    F 1 = ModularForm.L two_pos D.cusp 1 :=
  H.eqOn_L hF h₁

/-- **`L(W, s)` has a continuation to all of `ℂ`**: its coefficients are those of `f`, whose
series has an entire extension (TauCeti `CuspForm.hasEntireExtension_qExpansion_coeff`). -/
theorem exists_isContinuationOn_univ :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (W.baseChange ℚ).LFunction) F Set.univ := by
  have h := CuspForm.hasEntireExtension_qExpansion_coeff D.cusp
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at h
  have ha : (fun n ↦ (qExpansion 1 D.cusp).coeff n) =
      ((↑) ∘ (W.baseChange ℚ).LFunction : ℕ → ℂ) := by
    funext n
    exact (H.modularity n).symm
  rw [ha] at h
  exact h.exists_isContinuationOn_univ

end GenusOneCurve

end TauTrack.BSDLadder
