/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauTrack.BSDLadder.Curve19a1
public import TauTrack.HeegnerBridge.Instances.GenusOneBridge

/-!
# Modular bridge, Fricke relation, and Eichler–Shimura for `19a1`

Instantiates the generic construction of `GenusOneBridge` for the elliptic curve
`E19Q = 19a1 : y² + y = x³ + x² − 9x − 15` (`Δ = −19³`) over `ℚ`:

* `frickeMat`: the unimodular Fricke Gram isometry `Pᵀ * gB.G * P = gB.A` shared by `19a1` and `17a1`.
* `bridge19 : ModularBridge 19 E19Q`, with coordinates in `IsGamma0Fn 19 (AwayInt 2)`.
* `T19`: the rational 3-torsion point `(5, -10) ∈ E19Q(ℚ)`.
* `fricke19 : bridge19.FrickeRelation (-1)`.
* `badPrimes19 := {2, 19}`, `finite_badPrimes19`, `hasGoodReductionAt_E19Q_of_not_mem`,
  and `hecke19` (Eichler–Shimura Hecke relation at every `v ∉ badPrimes19`).
-/

@[expose] public section

open UpperHalfPlane hiding I
open Complex Matrix PowerSeries WeierstrassCurve IsDedekindDomain
open TauCeti FixedDetMatrices
open TauTrack.Siegel TauTrack.BSDLadder TauTrack.BSDLadder.GenusOne
open TauTrack.BSDLadder.Level19
open TauTrack.BSDLadder.Kronecker (thetaZ)
open TauTrack.BSDLadder.X0ThirtySeven (zN)
open TauTrack.HeegnerBridge TauTrack.HeegnerBridge.Congruence
open TauTrack.Kolyvagin
open scoped NumberField

namespace TauTrack.HeegnerBridge.Instances

/-! ## Shared Fricke isometry matrix and low-coefficient evaluator -/

/-- Unimodular Fricke isometry matrix (`P * (-P) = 1`) satisfying `Pᵀ * gB.G * P = gB.A` for both
`Level19.gB` and `Level17.gB`. -/
def frickeMat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

theorem frickeMat_mul_neg : frickeMat * (-frickeMat) = 1 :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

theorem neg_frickeMat_mul : (-frickeMat) * frickeMat = 1 :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

section LowCoeffEval

/-- Computable Cauchy product of two `ℕ → ℤ` coefficient sequences. -/
def mulF (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

/-- Computable `q d/dq` operator on a `ℕ → ℤ` coefficient sequence. -/
def thF (a : ℕ → ℤ) (n : ℕ) : ℤ := (n : ℤ) * a n

/-- Computable coefficient sequence for `phiZ = θ_A - θ_B`. -/
def phiF (a b : ℕ → ℤ) (n : ℕ) : ℤ := a n - b n

/-- Computable coefficient sequence for `fZ = φ³`. -/
def fF (a b : ℕ → ℤ) : ℕ → ℤ :=
  mulF (phiF a b) (mulF (phiF a b) (phiF a b))

/-- Computable coefficient sequence for `gFrickeZ = α f + β θ_A φ² + γ θ_A² φ − δ W`. -/
def gFrickeF (a b : ℕ → ℤ) (P : Params) (n : ℕ) : ℤ :=
  P.α * fF a b n +
    P.β * mulF a (mulF (phiF a b) (phiF a b)) n +
    P.γ * mulF (mulF a a) (phiF a b) n -
    P.δ * (mulF a (thF b) n - mulF b (thF a) n)

/-- Computable coefficient sequence for `hFrickeZ = f · ϑ(gFricke) − gFricke · ϑ(f)`. -/
def hFrickeF (a b : ℕ → ℤ) (P : Params) (n : ℕ) : ℤ :=
  mulF (fF a b) (thF (gFrickeF a b P)) n - mulF (gFrickeF a b P) (thF (fF a b)) n

theorem coeff_mul_of_agree {A B : ℤ⟦X⟧} {a b : ℕ → ℤ} {K : ℕ}
    (hA : ∀ k ≤ K, PowerSeries.coeff k A = a k)
    (hB : ∀ k ≤ K, PowerSeries.coeff k B = b k) {n : ℕ} (hn : n ≤ K) :
    PowerSeries.coeff n (A * B) = mulF a b n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i A * PowerSeries.coeff j B) n, mulF]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hA k (hk'.trans hn), hB (n - k) ((Nat.sub_le n k).trans hn)]

theorem coeff_theta_of_agree {A : ℤ⟦X⟧} {a : ℕ → ℤ} {K : ℕ}
    (hA : ∀ k ≤ K, PowerSeries.coeff k A = a k) {n : ℕ} (hn : n ≤ K) :
    PowerSeries.coeff n (Szpiro.Cartier.theta A) = thF a n := by
  rw [Szpiro.Cartier.coeff_theta, hA n hn, thF]

theorem coeff_fZ_of_agree {N : ℕ} [NeZero N] (D : HalfDiffData N) {a b : ℕ → ℤ} {K : ℕ}
    (hA : ∀ k ≤ K, PowerSeries.coeff k (thetaZ D.a) = a k)
    (hB : ∀ k ≤ K, PowerSeries.coeff k (thetaZ D.b) = b k) {n : ℕ} (hn : n ≤ K) :
    PowerSeries.coeff n (fZ D.a D.b) = fF a b n := by
  have hφ : ∀ k ≤ K, PowerSeries.coeff k (phiZ D.a D.b) = phiF a b k := fun k hk ↦ by
    rw [phiZ, map_sub, hA k hk, hB k hk, phiF]
  have hφ2 : ∀ k ≤ K, PowerSeries.coeff k (phiZ D.a D.b * phiZ D.a D.b) =
      mulF (phiF a b) (phiF a b) k := fun k hk ↦ coeff_mul_of_agree hφ hφ hk
  exact coeff_mul_of_agree hφ hφ2 hn

theorem coeff_gFrickeZ_of_agree {N : ℕ} [NeZero N] (D : HalfDiffData N) (P : Params)
    {a b : ℕ → ℤ} {K : ℕ}
    (hA : ∀ k ≤ K, PowerSeries.coeff k (thetaZ D.a) = a k)
    (hB : ∀ k ≤ K, PowerSeries.coeff k (thetaZ D.b) = b k) {n : ℕ} (hn : n ≤ K) :
    PowerSeries.coeff n (gFrickeZ D P) = gFrickeF a b P n := by
  have hφ : ∀ k ≤ K, PowerSeries.coeff k (phiZ D.a D.b) = phiF a b k := fun k hk ↦ by
    rw [phiZ, map_sub, hA k hk, hB k hk, phiF]
  have hφ2 : ∀ k ≤ K, PowerSeries.coeff k (phiZ D.a D.b * phiZ D.a D.b) =
      mulF (phiF a b) (phiF a b) k := fun k hk ↦ coeff_mul_of_agree hφ hφ hk
  have ha2 : ∀ k ≤ K, PowerSeries.coeff k (thetaZ D.a * thetaZ D.a) = mulF a a k :=
    fun k hk ↦ coeff_mul_of_agree hA hA hk
  have hthA : ∀ k ≤ K, PowerSeries.coeff k (Szpiro.Cartier.theta (thetaZ D.a)) = thF a k :=
    fun k hk ↦ coeff_theta_of_agree hA hk
  have hthB : ∀ k ≤ K, PowerSeries.coeff k (Szpiro.Cartier.theta (thetaZ D.b)) = thF b k :=
    fun k hk ↦ coeff_theta_of_agree hB hk
  have hf : PowerSeries.coeff n (fZ D.a D.b) = fF a b n := coeff_fZ_of_agree D hA hB hn
  have ht1 : PowerSeries.coeff n (thetaZ D.a * (phiZ D.a D.b * phiZ D.a D.b)) =
      mulF a (mulF (phiF a b) (phiF a b)) n :=
    coeff_mul_of_agree hA hφ2 hn
  have ht2 : PowerSeries.coeff n (thetaZ D.a * thetaZ D.a * phiZ D.a D.b) =
      mulF (mulF a a) (phiF a b) n :=
    coeff_mul_of_agree ha2 hφ hn
  have hw : PowerSeries.coeff n (wZ D.a D.b) = mulF a (thF b) n - mulF b (thF a) n := by
    rw [wZ, map_sub, coeff_mul_of_agree hA hthB hn, coeff_mul_of_agree hB hthA hn]
  rw [gFrickeZ, gZ, map_sub, map_add, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul,
    coeff_C_mul, coeff_C_mul, hf, ht1, ht2, hw, gFrickeF]
  ring

theorem coeff_hFrickeZ_of_agree {N : ℕ} [NeZero N] (D : HalfDiffData N) (P : Params)
    {a b : ℕ → ℤ} {K : ℕ}
    (hA : ∀ k ≤ K, PowerSeries.coeff k (thetaZ D.a) = a k)
    (hB : ∀ k ≤ K, PowerSeries.coeff k (thetaZ D.b) = b k) {n : ℕ} (hn : n ≤ K) :
    PowerSeries.coeff n (hFrickeZ D P) = hFrickeF a b P n := by
  have hf : ∀ k ≤ K, PowerSeries.coeff k (fZ D.a D.b) = fF a b k :=
    fun k hk ↦ coeff_fZ_of_agree D hA hB hk
  have hg : ∀ k ≤ K, PowerSeries.coeff k (gFrickeZ D P) = gFrickeF a b P k :=
    fun k hk ↦ coeff_gFrickeZ_of_agree D P hA hB hk
  rw [hFrickeZ, map_sub,
    coeff_mul_of_agree hf (fun k hk ↦ coeff_theta_of_agree hg hk) hn,
    coeff_mul_of_agree hg (fun k hk ↦ coeff_theta_of_agree hf hk) hn,
    hFrickeF]

end LowCoeffEval

/-! ## Level `19` (`19a1`) -/

section Level19Bridge

theorem frickeIso19 : frickeMatᵀ * Level19.gB.G * frickeMat = Level19.gB.A :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide

/-- **The modular bridge `ModularBridge 19 E19Q`** for `19a1`. -/
noncomputable def bridge19 : ModularBridge 19 E19Q :=
  modularBridge genusOne19 frickeMat_mul_neg neg_frickeMat_mul frickeIso19

theorem isGamma0Fn_away2_bridge19_x : IsGamma0Fn 19 (AwayInt 2) bridge19.x :=
  isGamma0Fn_away2_bridgeX genusOne19 frickeMat_mul_neg neg_frickeMat_mul frickeIso19

theorem isGamma0Fn_away2_bridge19_y : IsGamma0Fn 19 (AwayInt 2) bridge19.y :=
  isGamma0Fn_away2_bridgeY genusOne19 frickeMat_mul_neg neg_frickeMat_mul frickeIso19

/-- Nonsingularity of `T₁₉ = (5, −10)` on `E19Q`. -/
theorem nonsingular_T19 : E19Q.toAffine.Nonsingular ((5 : ℤ) : ℚ) ((-10 : ℤ) : ℚ) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [E19Q, WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
  norm_num

/-- The rational 3-torsion point `T₁₉ = (5, −10) ∈ E19Q(ℚ)`. -/
def T19 : E19Q.toAffine.Point :=
  .some ((5 : ℤ) : ℚ) ((-10 : ℤ) : ℚ) nonsingular_T19

theorem isOfFinAddOrder_T19 : IsOfFinAddOrder T19 := by
  have hy_ne : (((-10 : ℤ) : ℚ) ≠ E19Q.toAffine.negY ((5 : ℤ) : ℚ) ((-10 : ℤ) : ℚ)) := by
    simp [E19Q, curve19a1, WeierstrassCurve.baseChange, WeierstrassCurve.Affine.negY]
    norm_num
  have h2 : T19 + T19 = -T19 := by
    rw [T19, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne,
      WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne]
    simp [E19Q, curve19a1, WeierstrassCurve.baseChange, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY]
    norm_num
  have h3 : 3 • T19 = 0 := by
    rw [show (3 : ℕ) • T19 = (T19 + T19) + T19 by simp [succ_nsmul, add_assoc], h2, neg_add_cancel]
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨3, by norm_num, h3⟩

private theorem coeff_gFrickeZ19 {n : ℕ} (hn : n ≤ 7) :
    PowerSeries.coeff n (gFrickeZ data19 P19) =
      gFrickeF (zN Level19.shA) (zN Level19.shB) P19 n :=
  coeff_gFrickeZ_of_agree data19 P19
    (fun k hk ↦ Level19.agreeA k (hk.trans (by norm_num)))
    (fun k hk ↦ Level19.agreeB k (hk.trans (by norm_num))) hn

private theorem coeff_hFrickeZ19 {n : ℕ} (hn : n ≤ 7) :
    PowerSeries.coeff n (hFrickeZ data19 P19) =
      hFrickeF (zN Level19.shA) (zN Level19.shB) P19 n :=
  coeff_hFrickeZ_of_agree data19 P19
    (fun k hk ↦ Level19.agreeA k (hk.trans (by norm_num)))
    (fun k hk ↦ Level19.agreeB k (hk.trans (by norm_num))) hn

/-- **The Fricke relation `bridge19.FrickeRelation (-1)`** with rational 3-torsion shift
`T₁₉ = (5, −10)`. -/
noncomputable def fricke19 : bridge19.FrickeRelation (-1) :=
  frickeRelation genusOne19 frickeMat_mul_neg neg_frickeMat_mul frickeIso19
    5 (-10) nonsingular_T19 isOfFinAddOrder_T19
    (fun j hj ↦ by
      rw [coeff_gFrickeZ19 (by omega)]
      interval_cases j <;> decide)
    (by
      rw [coeff_gFrickeZ19 (by norm_num)]
      decide)
    (fun j hj ↦ by
      rw [coeff_hFrickeZ19 (by omega)]
      interval_cases j <;> decide)
    (by
      rw [coeff_hFrickeZ19 (by norm_num)]
      decide)

/-- The finite set `{2, 19}` of excluded rational primes for `19a1`. -/
def badPrimes19 : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∈ ({2, 19} : Finset ℕ)}

theorem finite_badPrimes19 : badPrimes19.Finite := by
  refine Set.Finite.preimage ?_ (Finset.finite_toSet ({2, 19} : Finset ℕ))
  exact (Subtype.val_injective.comp Rat.HeightOneSpectrum.primesEquiv.injective).injOn

theorem hasGoodReductionAt_E19Q_of_not_mem (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : v ∉ badPrimes19) : HasGoodReductionAt E19Q v := by
  refine hasGoodReductionAt_of_not_dvd curve19a1 v ?_
  have hq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
  have hq19 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ 19 := fun h ↦
    hv (by simp [badPrimes19, h])
  exact not_dvd_Δ_curve19a1 hq hq19

theorem prime_ne_19_of_not_mem_badPrimes19 {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ badPrimes19) : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ 19 :=
  fun h ↦ hv (by simp [badPrimes19, h])

theorem prime_ne_two_of_not_mem_badPrimes19 {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : v ∉ badPrimes19) : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ≠ 2 :=
  fun h ↦ hv (by simp [badPrimes19, h])

open scoped Classical in
/-- **The Eichler–Shimura Hecke relation `hHecke` for `bridge19`** at every rational place
`v ∉ badPrimes19`. -/
theorem hecke19 (v : HeightOneSpectrum (𝓞 ℚ)) (hv : v ∉ badPrimes19) (τ : ℍ) :
    ∑ A ∈ primitiveReps ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ),
        bridge19.pointC
          (toGLReal (Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero) A • τ) =
      frobeniusTraceAt E19Q v (hasGoodReductionAt_E19Q_of_not_mem v hv) • bridge19.pointC τ :=
  sum_pointC_primitiveReps_eq genusOne19 frickeMat_mul_neg neg_frickeMat_mul frickeIso19
    v (hasGoodReductionAt_E19Q_of_not_mem v hv) (prime_ne_19_of_not_mem_badPrimes19 hv) τ

end Level19Bridge

end TauTrack.HeegnerBridge.Instances
