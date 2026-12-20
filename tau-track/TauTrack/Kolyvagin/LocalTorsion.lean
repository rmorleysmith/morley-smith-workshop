module

public import TauTrack.Szpiro.Places11
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import all Mathlib.Data.ZMod.Defs
import all Mathlib.SetTheory.ZFC.PSet
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.SetTheory.ZFC.PSet
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.Data.ZMod.ExactDivisor
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.Torsion

/-!
# Torsion over `ℚ_p` read on the reduction modulo `p`

**Theorem.** Let `W` be a Weierstrass equation over `ℤ`, `p` a prime, and `E = W ⊗ ℚ_p`.

* (*good reduction*, Silverman VII.3.1 and IV.6.1) If `p ∤ Δ(W)`, `n ≠ 0`, every prime `q ∣ n`
  satisfies `q ∉ (p)^(q − 1)` in `ℤ` (true for all `q` when `p` is odd), and the reduced curve
  `W ⊗ 𝔽_p` has no nonzero `n`-torsion point, then `E(ℚ_p)[n] = 0`
  (`eq_zero_of_nsmul_eq_zero_of_not_dvd`).
* (*any reduction*, Silverman VII.6.1 and VII.3.1) If `W` is minimal at `p` (`p¹² ∤ Δ`), `p ∤ n`,
  `n` is prime to the Tamagawa number `c_p`, and the nonsingular points of `W ⊗ 𝔽_p` have no
  nonzero `n`-torsion, then `E(ℚ_p)[n] = 0` (`eq_zero_of_nsmul_eq_zero_of_coprime`).

The second covers `n = 3` at a prime of split multiplicative reduction of type `I₅`; the first
covers `n = p` at a prime of good reduction. For `n = 3` the hypothesis on the reduced curve is a
finite check on `ψ₃` over `ZMod p` (`eq_zero_of_three_nsmul_eq_zero`).

## The argument

The residue field of `ℤ_p` is `𝔽_p` (`residueFieldEquivZMod`), and the reduced curve chosen by
TauCeti's reduction map is `W ⊗ 𝔽_p` (`map_residue_integralModel`). Torsion of the reduced curve
is read over `ZMod p` along a field isomorphism (`eq_zero_of_nsmul_eq_zero_of_ringHom`).

At good reduction a point killed by `n` with zero reduction lies in the kernel of reduction `E₁`,
which has no `n`-torsion under the ramification bound (TauCeti
`eq_zero_of_mem_kerReduction_of_nsmul_eq_zero_of_forall_prime_dvd`, from the formal group).

In general `c_p` is the index `[E(ℚ_p) : E₀(ℚ_p)]` on a minimal equation (TauCeti
`tamagawaNumber_eq_index`), so `c_p • P ∈ E₀`. Reduction is injective on the `n`-torsion of `E₀`
for `p ∤ n` (TauCeti `existsUnique_nonsingularReduction_torsion_lift`), so `c_p • P = 0`, and
`gcd(n, c_p) = 1` gives `P = 0`.
-/

@[expose] public section

open WeierstrassCurve IsDedekindDomain IsLocalRing TauCeti ValuativeRel
open scoped NumberField

namespace TauTrack.Kolyvagin.LocalTorsion

open TauTrack.Szpiro.Places

attribute [-instance] DivisionRing.toRatAlgebra

/-! ### Torsion of the reduced curve -/

section Field

/-- Torsion on `W` over a field `k` is read along a field homomorphism `k → k'`: if `W ⊗ k'` has no
nonzero `n`-torsion point, neither has `W ⊗ k`. -/
theorem eq_zero_of_nsmul_eq_zero_of_ringHom {k k' : Type*} [Field k] [Field k'] [DecidableEq k]
    [DecidableEq k'] (e : k →+* k') (W : WeierstrassCurve ℤ) {n : ℕ}
    (hW : ∀ R : (W.baseChange k').toAffine.Point, n • R = 0 → R = 0)
    (R : (W.baseChange k).toAffine.Point) (hR : n • R = 0) : R = 0 := by
  apply Affine.Point.map_injective (W' := W.toAffine) e.toIntAlgHom
  rw [map_zero]
  exact hW _ (by rw [← map_nsmul, hR, map_zero])

/-- **No nonzero `3`-torsion from `ψ₃`**: if `ψ₃` vanishes at no nonsingular affine point, the
curve has no nonzero point of order `3` (TauCeti `eval_Ψ₃_eq_zero_iff_nsmul_eq_zero`). -/
theorem eq_zero_of_three_nsmul_eq_zero {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) (hW : ∀ x y, W.toAffine.Nonsingular x y → W.Ψ₃.eval x ≠ 0)
    (R : W.toAffine.Point) (hR : 3 • R = 0) : R = 0 := by
  rcases R with _ | ⟨x, y, h⟩
  · rfl
  · exact absurd ((eval_Ψ₃_eq_zero_iff_nsmul_eq_zero W h).mpr hR) (hW x y h)

end Field

/-! ### The residue field and the reduced curve at `p` -/

section Place

variable (p : Nat.Primes)

local notation "Kp" => HeightOneSpectrum.adicCompletion ℚ (place p)
local notation "Op" => HeightOneSpectrum.adicCompletionIntegers ℚ (place p)
local notation "R_v" => Valuation.valuationSubring
  (Valued.v : Valuation (HeightOneSpectrum.adicCompletion ℚ (place p))
    (WithZero (Multiplicative ℤ)))
local notation "kp" => ResidueField (Valuation.valuationSubring
  (Valued.v : Valuation (HeightOneSpectrum.adicCompletion ℚ (place p))
    (WithZero (Multiplicative ℤ))))

/-- An integer lies in the prime `(p)` of `𝓞 ℚ` exactly when `p` divides it. -/
theorem intCast_mem_place_iff {z : ℤ} : (z : 𝓞 ℚ) ∈ (place p).asIdeal ↔ ((p : ℕ) : ℤ) ∣ z := by
  rw [Int.natCast_dvd, ← natCast_mem_place_iff]
  rcases Int.natAbs_eq z with h | h <;> conv_lhs => rw [h]
  · rw [Int.cast_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, neg_mem_iff]

/-- **Ramification bound at an odd prime**: `q ∉ (p)^(q − 1)` for every prime `q` when `p` is odd.
For `q = p` this is `v_p(p) = 1 < p − 1`. -/
theorem natCast_notMem_place_pow (hp : (p : ℕ) ≠ 2) {q : ℕ} (hq : q.Prime) :
    (q : 𝓞 ℚ) ∉ (place p).asIdeal ^ (q - 1) := by
  by_cases hqp : q = p
  · rw [HeightOneSpectrum.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ), map_natCast, hqp,
      valued_natCast_place, WithZero.exp_le_exp]
    have := p.2.two_le
    omega
  · intro h
    have h1 : (q : 𝓞 ℚ) ∈ (place p).asIdeal :=
      Ideal.pow_le_self (by have := hq.two_le; omega) h
    rw [natCast_mem_place_iff] at h1
    exact hqp ((Nat.prime_dvd_prime_iff_eq p.2 hq).mp h1).symm

/-- `#𝔽 = p` for the residue field of `ℤ_p`. -/
theorem natCard_residueField : Nat.card kp = p := by
  change Nat.card (ResidueField Op) = p
  rw [HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm, Ideal.absNorm_apply,
    Submodule.cardQuot_apply, natCard_quotient_place]

/-- **The residue field of `ℤ_p` is `𝔽_p`.** -/
noncomputable def residueFieldEquivZMod : kp ≃+* ZMod p :=
  haveI : Finite kp := Nat.finite_of_card_ne_zero (by rw [natCard_residueField]; exact p.2.ne_zero)
  letI := Fintype.ofFinite kp
  (ZMod.ringEquivOfPrime kp p.2 (by rw [← Nat.card_eq_fintype_card, natCard_residueField])).symm

theorem baseChange_map_adicCompletionIntegers (W : WeierstrassCurve ℤ) :
    (W.map (Int.castRingHom Op)).baseChange Kp = (W.baseChange ℚ).baseChange Kp := by
  have e1 : (algebraMap Op Kp).comp (Int.castRingHom Op) = algebraMap ℤ Kp := RingHom.ext_int _ _
  have e2 : (algebraMap ℚ Kp).comp (algebraMap ℤ ℚ) = algebraMap ℤ Kp := RingHom.ext_int _ _
  simp only [WeierstrassCurve.baseChange, map_map, e1, e2]

local instance (C : WeierstrassCurve Op) : IsIntegral Op (C.baseChange Kp) := ⟨C, rfl⟩

local instance (C : WeierstrassCurve Op) : IsIntegral R_v (C.baseChange Kp) := ⟨C, rfl⟩

local instance (W : WeierstrassCurve ℤ) : IsIntegral Op ((W.baseChange ℚ).baseChange Kp) :=
  ⟨W.map (Int.castRingHom Op), (baseChange_map_adicCompletionIntegers p W).symm⟩

local instance (W : WeierstrassCurve ℤ) : IsIntegral R_v ((W.baseChange ℚ).baseChange Kp) :=
  ⟨W.map (Int.castRingHom Op), (baseChange_map_adicCompletionIntegers p W).symm⟩

local instance (C : WeierstrassCurve Op) [C.IsElliptic] :
    ((C.baseChange Kp).integralModel Op).IsElliptic := by
  rw [integralModel_baseChange_self]
  infer_instance

local instance (C : WeierstrassCurve Op) [C.IsElliptic] :
    (integralModel R_v (C.baseChange Kp).toAffine).IsElliptic :=
  inferInstanceAs (((C.baseChange Kp).integralModel Op).IsElliptic)

/-- **The reduced curve at `p` is `W ⊗ 𝔽_p`**: the reduction of the integral model of `W` over
`ℤ_p` chosen by TauCeti's reduction map. -/
theorem map_residue_integralModel (W : WeierstrassCurve ℤ) :
    (integralModel R_v ((W.map (Int.castRingHom Op)).baseChange Kp)).map (residue R_v) =
      W.baseChange kp := by
  have h : integralModel R_v ((W.map (Int.castRingHom Op)).baseChange Kp) =
      W.map (Int.castRingHom R_v) := integralModel_eq_of_baseChange_eq rfl
  rw [h, map_map]
  exact congrArg W.map (RingHom.ext_int _ _)

/-- The reduced curve at `p` has no nonzero `n`-torsion point when `W ⊗ ZMod p` has none. -/
theorem eq_zero_of_nsmul_eq_zero_reduced [DecidableEq kp] (W : WeierstrassCurve ℤ) {n : ℕ}
    (hW : ∀ R : (W.baseChange (ZMod p)).toAffine.Point, n • R = 0 → R = 0)
    (R : ((integralModel R_v ((W.map (Int.castRingHom Op)).baseChange Kp)).map
      (residue R_v)).toAffine.Point) (hR : n • R = 0) : R = 0 := by
  classical
  revert R
  rw [map_residue_integralModel]
  exact eq_zero_of_nsmul_eq_zero_of_ringHom (residueFieldEquivZMod p).toRingHom W hW

/-- `W ⊗ ℤ_p` has good reduction when `p ∤ Δ(W)`. -/
theorem isElliptic_of_not_dvd (W : WeierstrassCurve ℤ) (hΔ : ¬ ((p : ℕ) : ℤ) ∣ W.Δ) :
    (W.map (Int.castRingHom Op)).IsElliptic := by
  rw [isElliptic_iff, map_Δ, eq_intCast, ← map_intCast (algebraMap (𝓞 ℚ) Op)]
  exact (HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff (K := ℚ) (place p) _).mpr
    (by rwa [intCast_mem_place_iff])

/-- **Torsion at good reduction** (Silverman VII.3.1, IV.6.1): over `ℤ_p` with `p ∤ Δ`, a point
killed by `n` whose prime factors satisfy the ramification bound is zero as soon as the reduced
curve `W ⊗ 𝔽_p` has no nonzero `n`-torsion. -/
theorem eq_zero_of_nsmul_eq_zero_of_isElliptic (W : WeierstrassCurve ℤ) [DecidableEq Kp]
    (hΔ : ¬ ((p : ℕ) : ℤ) ∣ W.Δ) {n : ℕ} (hn : n ≠ 0)
    (hnu : ∀ q : ℕ, q.Prime → q ∣ n → (q : 𝓞 ℚ) ∉ (place p).asIdeal ^ (q - 1))
    (hW : ∀ R : (W.baseChange (ZMod p)).toAffine.Point, n • R = 0 → R = 0)
    (P : ((W.map (Int.castRingHom Op)).baseChange Kp).toAffine.Point) (hP : n • P = 0) :
    P = 0 := by
  -- The formal-kernel API fixes classical equality decisions on the completed field.
  cases Subsingleton.elim (inferInstance : DecidableEq Kp)
    (fun a b ↦ Classical.propDecidable (a = b))
  classical
  have := isElliptic_of_not_dvd p W hΔ
  have hred : Affine.Point.reductionHom Valued.v P = 0 :=
    eq_zero_of_nsmul_eq_zero_reduced p W hW _ (by rw [← map_nsmul, hP, map_zero])
  exact WeierstrassCurve.eq_zero_of_mem_kerReduction_of_nsmul_eq_zero_of_forall_prime_dvd
    (place p) _ hn hnu
    ((Affine.Point.mem_kerReduction_iff_reductionHom_eq_zero (place p) _).mpr hred) hP

/-- **Torsion prime to `p` and to the index of `E₀`** (Silverman VII.3.1, VII.6.1): over `ℚ_p`,
with any reduction, a point killed by `n` is zero when `p ∤ n`, `n` is prime to
`[E(ℚ_p) : E₀(ℚ_p)]`, and the nonsingular points of `W ⊗ 𝔽_p` have no nonzero `n`-torsion. -/
theorem eq_zero_of_nsmul_eq_zero_of_coprime_index (W : WeierstrassCurve ℤ) [DecidableEq Kp]
    [((W.map (Int.castRingHom Op)).baseChange Kp).IsElliptic] {n : ℕ}
    (hn : (n : 𝓞 ℚ) ∉ (place p).asIdeal)
    (hc : n.Coprime (((W.map (Int.castRingHom Op)).baseChange Kp).toAffine.nonsingularReduction
      Valued.v).index)
    (hW : ∀ R : (W.baseChange (ZMod p)).toAffine.Point, n • R = 0 → R = 0)
    (P : ((W.map (Int.castRingHom Op)).baseChange Kp).toAffine.Point) (hP : n • P = 0) :
    P = 0 := by
  classical
  set E₀ := ((W.map (Int.castRingHom Op)).baseChange Kp).toAffine.nonsingularReduction Valued.v
  set Q : E₀ := ⟨E₀.index • P, E₀.nsmul_index_mem P⟩
  have hQ : n • Q = 0 := by
    apply Subtype.ext
    change n • (E₀.index • P) = 0
    rw [smul_comm, hP, nsmul_zero]
  have hred : ((W.map (Int.castRingHom Op)).baseChange Kp).toAffine.nonsingularReductionHom
      Valued.v Q = 0 :=
    eq_zero_of_nsmul_eq_zero_reduced p W hW _ (by rw [← map_nsmul, hQ, map_zero])
  obtain ⟨_, _, huniq⟩ := Affine.Point.existsUnique_nonsingularReduction_torsion_lift (place p)
    (W.map (Int.castRingHom Op)) hn 0 (nsmul_zero n)
  have hQ0 : Q = 0 := (huniq Q ⟨hQ, hred⟩).trans (huniq 0 ⟨nsmul_zero n, map_zero _⟩).symm
  have hcP : E₀.index • P = 0 := congrArg Subtype.val hQ0
  have h1 : addOrderOf P ∣ Nat.gcd n E₀.index :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hP) (addOrderOf_dvd_of_nsmul_eq_zero hcP)
  rwa [hc, Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h1

/-- On an equation minimal at `p` the index `[E(ℚ_p) : E₀(ℚ_p)]` is the Tamagawa number `c_p`
(TauCeti `tamagawaNumber_eq_index`). -/
theorem index_nonsingularReduction_eq_tamagawaNumberAt (W : WeierstrassCurve ℤ) [DecidableEq Kp]
    [(W.baseChange ℚ).IsElliptic] (hΔ : ¬ ((p : ℕ) : ℤ) ^ 12 ∣ W.Δ) :
    (((W.map (Int.castRingHom Op)).baseChange Kp).toAffine.nonsingularReduction Valued.v).index =
      (W.baseChange ℚ).tamagawaNumberAt (place p) := by
  have := isMinimal_place_of_not_dvd p W hΔ
  have hmin : IsMinimal Op ((W.map (Int.castRingHom Op)).baseChange Kp) := by
    rw [baseChange_map_adicCompletionIntegers]
    exact (isMinimal_adicCompletionIntegers_baseChange_iff (place p) (W.baseChange ℚ)).mpr this
  have : IsMinimal R_v ((W.map (Int.castRingHom Op)).baseChange Kp) := hmin
  have : ((W.map (Int.castRingHom Op)).baseChange Kp).IsElliptic := by
    rw [baseChange_map_adicCompletionIntegers]
    infer_instance
  rw [tamagawaNumberAt_def, ← baseChange_map_adicCompletionIntegers,
    tamagawaNumber_congr _ _ (ValuativeRel.isEquiv (valuation Kp)
      (Valued.v : Valuation Kp (WithZero (Multiplicative ℤ)))), tamagawaNumber_eq_index]

/-- **`E(ℚ_p)[n] = 0` from the reduction** (any reduction type): if `W` is minimal at `p`,
`p ∤ n`, `gcd(n, c_p) = 1`, and the nonsingular points of `W ⊗ 𝔽_p` have no nonzero
`n`-torsion, then `E(ℚ_p)` has no nonzero `n`-torsion. -/
theorem eq_zero_of_nsmul_eq_zero_of_coprime (W : WeierstrassCurve ℤ) [DecidableEq Kp]
    [(W.baseChange ℚ).IsElliptic] (hΔ : ¬ ((p : ℕ) : ℤ) ^ 12 ∣ W.Δ) {n : ℕ}
    (hn : ¬ (p : ℕ) ∣ n) (hc : n.Coprime ((W.baseChange ℚ).tamagawaNumberAt (place p)))
    (hW : ∀ R : (W.baseChange (ZMod p)).toAffine.Point, n • R = 0 → R = 0)
    (P : ((W.baseChange ℚ).baseChange Kp).toAffine.Point) (hP : n • P = 0) : P = 0 := by
  rw [← index_nonsingularReduction_eq_tamagawaNumberAt p W hΔ] at hc
  have : ((W.map (Int.castRingHom Op)).baseChange Kp).IsElliptic := by
    rw [baseChange_map_adicCompletionIntegers]
    infer_instance
  revert P
  rw [← baseChange_map_adicCompletionIntegers]
  exact eq_zero_of_nsmul_eq_zero_of_coprime_index p W ((natCast_mem_place_iff p).not.mpr hn) hc hW

/-- **`E(ℚ_p)[n] = 0` at good reduction**, on `W ⊗ ℚ_p`. -/
theorem eq_zero_of_nsmul_eq_zero_of_not_dvd (W : WeierstrassCurve ℤ) [DecidableEq Kp]
    (hΔ : ¬ ((p : ℕ) : ℤ) ∣ W.Δ) {n : ℕ} (hn : n ≠ 0)
    (hnu : ∀ q : ℕ, q.Prime → q ∣ n → (q : 𝓞 ℚ) ∉ (place p).asIdeal ^ (q - 1))
    (hW : ∀ R : (W.baseChange (ZMod p)).toAffine.Point, n • R = 0 → R = 0)
    (P : ((W.baseChange ℚ).baseChange Kp).toAffine.Point) (hP : n • P = 0) : P = 0 := by
  revert P
  rw [← baseChange_map_adicCompletionIntegers]
  exact eq_zero_of_nsmul_eq_zero_of_isElliptic p W hΔ hn hnu hW

end Place

end TauTrack.Kolyvagin.LocalTorsion
