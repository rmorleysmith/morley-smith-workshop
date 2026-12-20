/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.RankTwoTwist.Rule
public import TauTrack.RankTwoTwist.TwistRule
public import TauTrack.RankTwoTwist.TraceTable
public import TauTrack.RankTwoTwist.GridConst

/-!
# Helpers for the instances of the rank-two rule

The fields of `Rule.GrossTwistCertificate` for a twist `E = E₀ ⊗ χ₋q` of a curve of prime
conductor, in the form in which the instances supply them:

* `frobeniusTrace_map_eq_card`: `a_p = p − #{affine solutions}` over `ℤ/p` (TauCeti's
  `frobeniusTrace_def`, `pointCount_def`), for the trace at 2 by the kernel;
* `forall_not_dvd_of_eq_one`, `forall_not_dvd_of_eq_two`: good reduction outside the primes of a
  discriminant `±Nᵃ` or `±Nᵃqᵇ`;
* `chi_neg_natCast`: `χ₋q(−N) = (k/q)` for `k ≡ −N (mod q)`;
* `hcoeff_of_twist`: `aₙ(E) = χ₋q(n) aₙ(f)` from `aₙ(E) = (n/q) aₙ(E₀)` and the modularity of `E₀`;
* `checkPoints`: the grid checks of `GridCert` over a range of points, for chunked kernel checks.
-/

@[expose] public section

open WeierstrassCurve ModularForm UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open TauCeti TauCeti.Multiquadratic PowerSeries
open TauTrack.S75.TwistFricke (chiD)

namespace TauTrack.RankTwoTwist.Rule

/-! ### Point counts -/

/-- **`a_p = p − #{(x, y) ∈ (ℤ/p)² : y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆}`**. -/
theorem frobeniusTrace_map_eq_card (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] :
    (E.map (Int.castRingHom (ZMod p))).frobeniusTrace = (p : ℤ) -
      Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 + (E.a₁ : ZMod p) * q.1 * q.2 +
        (E.a₃ : ZMod p) * q.2 = q.1 ^ 3 + (E.a₂ : ZMod p) * q.1 ^ 2 + (E.a₄ : ZMod p) * q.1 +
          (E.a₆ : ZMod p)} := by
  have hc : Nat.card {q : ZMod p × ZMod p //
      (E.map (Int.castRingHom (ZMod p))).toAffine.Equation q.1 q.2} =
      Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 + (E.a₁ : ZMod p) * q.1 * q.2 +
        (E.a₃ : ZMod p) * q.2 = q.1 ^ 3 + (E.a₂ : ZMod p) * q.1 ^ 2 + (E.a₄ : ZMod p) * q.1 +
          (E.a₆ : ZMod p)} := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by rw [Affine.equation_iff]; exact Iff.rfl)
  rw [frobeniusTrace_def, pointCount_def, hc, Nat.card_zmod]
  push_cast
  ring

/-- A model with `p ∤ Δ` is elliptic modulo `p`. -/
theorem isElliptic_map_of_not_dvd (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    (h : ¬ (p : ℤ) ∣ E.Δ) : (E.map (Int.castRingHom (ZMod p))).IsElliptic := by
  rw [isElliptic_iff, map_Δ]
  refine isUnit_iff_ne_zero.2 fun h0 ↦ h ?_
  rwa [eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0

/-- **`#E(𝔽_p)` as one plus the number of affine solutions**, on an elliptic model. -/
theorem card_point_map_eq_card (E : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime]
    [(E.map (Int.castRingHom (ZMod p))).IsElliptic] :
    Nat.card (E.map (Int.castRingHom (ZMod p))).toAffine.Point =
      Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 + (E.a₁ : ZMod p) * q.1 * q.2 +
        (E.a₃ : ZMod p) * q.2 = q.1 ^ 3 + (E.a₂ : ZMod p) * q.1 ^ 2 + (E.a₄ : ZMod p) * q.1 +
          (E.a₆ : ZMod p)} + 1 := by
  rw [← pointCount_eq_card_point, pointCount_def, ← Nat.card_eq_fintype_card]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q ↦ by rw [Affine.equation_iff]; exact Iff.rfl)

/-! ### Good reduction from the discriminant -/

theorem forall_not_dvd_of_eq_one {Δ : ℤ} {N a : ℕ} (hN : N.Prime)
    (hΔ : Δ = (N : ℤ) ^ a ∨ Δ = -((N : ℤ) ^ a)) :
    ∀ p : ℕ, p.Prime → p ≠ N → ¬ (p : ℤ) ∣ Δ := by
  intro p hp hpN hdvd
  have h : (p : ℤ) ∣ (N : ℤ) ^ a := by rcases hΔ with rfl | rfl <;> simpa using hdvd
  have h' : p ∣ N ^ a := by exact_mod_cast h
  exact hpN ((Nat.prime_dvd_prime_iff_eq hp hN).1 (hp.dvd_of_dvd_pow h'))

theorem forall_not_dvd_of_eq_two {Δ : ℤ} {N q a b : ℕ} (hN : N.Prime) (hq : q.Prime)
    (hΔ : Δ = (N : ℤ) ^ a * (q : ℤ) ^ b ∨ Δ = -((N : ℤ) ^ a * (q : ℤ) ^ b)) :
    ∀ p : ℕ, p.Prime → p ≠ N → p ≠ q → ¬ (p : ℤ) ∣ Δ := by
  intro p hp hpN hpq hdvd
  have h : (p : ℤ) ∣ (N : ℤ) ^ a * (q : ℤ) ^ b := by rcases hΔ with rfl | rfl <;> simpa using hdvd
  have h' : p ∣ N ^ a * q ^ b := by exact_mod_cast h
  rcases (Nat.Prime.dvd_mul hp).1 h' with h1 | h1
  · exact hpN ((Nat.prime_dvd_prime_iff_eq hp hN).1 (hp.dvd_of_dvd_pow h1))
  · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h1))

/-! ### The character -/

variable {q : ℕ} [hq : Fact q.Prime]

/-- `χ₋q(−N) = (k/q)` for `N + k ≡ 0 (mod q)`. -/
theorem chi_neg_natCast (hq4 : q % 4 = 3) {D : ℤ} (hDq : D = -(q : ℤ))
    (hD : Int.IsFundamentalDiscr D) (N k : ℕ) (hk : (N + k) % q = 0) :
    fundamentalDiscriminantChar D hD (-((N : ℕ) : ZMod D.natAbs)) =
      TauTrack.GrossPrime.eulerChi q k := by
  have hnat : D.natAbs = q := by rw [hDq]; simp
  have e : -((N : ℕ) : ZMod D.natAbs) = ((k : ℕ) : ZMod D.natAbs) := by
    rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, hnat]
    exact Nat.dvd_of_mod_eq_zero hk
  rw [e, chi_natCast_of_eq hq4 hDq hD]

/-- **`aₙ(E) = χ₋q(n) aₙ(f)`** from the twist relation over `ℤ` and the modularity of `E₀`. -/
theorem hcoeff_of_twist (hq4 : q % 4 = 3) {D : ℤ} (hDq : D = -(q : ℤ))
    (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs] {N : ℕ} {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2}
    {E₀ E : WeierstrassCurve ℚ} (hmod : ∀ n : ℕ, (E₀.LFunction n : ℂ) = (qExpansion 1 f).coeff n)
    (htw : ∀ m : ℕ, E.LFunction m = TauTrack.GrossPrime.eulerChi q m * E₀.LFunction m) (n : ℕ) :
    (E.LFunction n : ℂ) = chiD hD n * (qExpansion 1 f).coeff n := by
  rw [htw, ← hmod, chiD, fundamentalDiscriminantCharCast_apply, chi_natCast_of_eq hq4 hDq hD]
  push_cast
  rfl

end TauTrack.RankTwoTwist.Rule

namespace TauTrack.RankTwoTwist.Grid

/-! ### Chunks of grid checks -/

/-- The checks `checkPoint` at the grid points `lo ≤ j < hi`. -/
def checkPoints (P D M wl wh A inv : ℕ) (vs : List ℤ) (ns : List ℕ) (boxes : List Box)
    (lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all fun j ↦
    checkPoint P D M wl wh A inv vs (ns.getD j M) (boxes.getD j default) j

theorem checkPoint_of_checkPoints {P D M wl wh A inv : ℕ} {vs : List ℤ} {ns : List ℕ}
    {boxes : List Box} {lo hi : ℕ} (h : checkPoints P D M wl wh A inv vs ns boxes lo hi = true)
    {j : ℕ} (h1 : lo ≤ j) (h2 : j < hi) :
    checkPoint P D M wl wh A inv vs (ns.getD j M) (boxes.getD j default) j = true := by
  simp only [checkPoints, List.all_eq_true, List.mem_range'_1] at h
  exact h j ⟨h1, by omega⟩

end TauTrack.RankTwoTwist.Grid
